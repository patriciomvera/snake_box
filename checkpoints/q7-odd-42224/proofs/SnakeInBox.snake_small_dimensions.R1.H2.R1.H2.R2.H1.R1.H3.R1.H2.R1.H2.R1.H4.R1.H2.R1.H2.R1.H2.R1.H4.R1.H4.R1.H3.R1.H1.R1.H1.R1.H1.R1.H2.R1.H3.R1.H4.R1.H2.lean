import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 286739) (lf 1396149973103861782) (lf 62129722712109) (lf 123155772080156)) (node (lf 10805715085) (lf 12953575585) (lf 3252619) (lf 12482895930)) (node (lf 972865490711117960) (lf 14698586323) (lf 3522881) (lf 15033303136)) (node (lf 12148056197) (lf 53332555702301) (lf 3473791) (lf 12148056197))) (node (node (lf 4630814725) (lf 35737953542169) (lf 7449960551) (lf 15033172008)) (node (lf 46732801155093) (lf 98531217821735768159698950) (lf 3260687) (lf 12885737536)) (node (lf 2080595991) (lf 990910679573217428) (lf 3375445) (lf 2080595991)) (node (lf 10920724719606218145800) (lf 1826911) (lf 12886007872) (lf 10920724719606218145800))) (node (node (lf 40133852209157) (lf 16980123829) (lf 137454121795762) (lf 138550008840236)) (node (lf 7822122132367603810436) (lf 1925339) (lf 3326235) (lf 16912449603)) (node (lf 53328528777233) (lf 53332287348809) (lf 3514795) (lf 53328528777233)) (node (lf 12819226795) (lf 12986944728738600517664) (lf 16912539772) (lf 12819226795))) (node (node (lf 385041) (lf 4228341815) (lf 16980599005) (lf 105565330604086)) (node (lf 118209782210711) (lf 778319) (lf 3522869) (lf 835663)) (node (lf 11208532131) (lf 1008925627905638552) (lf 3482023) (lf 11208532131)) (node (lf 12550840499) (lf 1941669) (lf 10201382936) (lf 12550840499)))) (node (node (node (lf 1335429) (lf 104465887019174) (lf 13429788191944845393964) (lf 11543085096)) (node (lf 10134659219) (lf 1630403) (lf 3350935) (lf 123157785346106)) (node (lf 50031738724379) (lf 1744981) (lf 3375433) (lf 16912449648)) (node (lf 56627600613411) (lf 123709890978005) (lf 10201653272) (lf 56627600613411))) (node (node (lf 11074183301) (lf 172627486793770) (lf 16040706222) (lf 98967589650476)) (node (lf 99516339626131) (lf 12101460469257547055112) (lf 3522835) (lf 1597512)) (node (lf 10671579287) (lf 1761367) (lf 3473751) (lf 10671579287)) (node (lf 32438613270563) (lf 53332690001951) (lf 1695751) (lf 32438613270563))) (node (node (lf 40134926082057) (lf 16980025517) (lf 2105561) (lf 12080144436)) (node (lf 30238247673875) (lf 7315529805) (lf 3408169) (lf 14227767368)) (node (lf 53330676293657) (lf 53332287332377) (lf 3424615) (lf 53330676293657)) (node (lf 62125695688749) (lf 141302345490653) (lf 98966247473176) (lf 62125695688749))) (node (node (lf 1433745) (lf 4228309023) (lf 7449862207) (lf 12214460470)) (node (lf 84626873552489231146975240) (lf 1827023) (lf 3473719) (lf 16912449615)) (node (lf 1351717) (lf 14832853203) (lf 3449251) (lf 1351717)) (node (lf 12282388643) (lf 196819964190758) (lf 94568469331996) (lf 12282388643)))) (node (node (node (lf 1335443) (lf 855784546461073558) (lf 16980484269) (lf 12885426216)) (node (lf 1220629) (lf 46734412161093) (lf 3547567) (lf 12885450816)) (node (lf 18143888236565) (lf 121510330785989) (lf 3162443) (lf 18143888236565)) (node (lf 56628540203047) (lf 139103322218709) (lf 1105960) (lf 56628540203047))) (node (node (lf 188423) (lf 12550840493) (lf 1657386792661942320) (lf 13087637548)) (node (lf 117108525703317) (lf 12175328519692063703106) (lf 3408153) (lf 14362001475)) (node (lf 14966579351) (lf 12617996333166656798742) (lf 3277149) (lf 14966579351)) (node (lf 129205167038635) (lf 105784551419033653416149022) (lf 14362001415) (lf 129205167038635))) (node (node (lf 24740957921293) (lf 1564735) (lf 16980598971) (lf 13893009460)) (node (lf 47832447000599) (lf 14832738501) (lf 3522857) (lf 917576)) (node (lf 123708011454621) (lf 14564384981) (lf 3391851) (lf 123708011454621)) (node (lf 62125695672361) (lf 9445746396616225063072) (lf 10201096216) (lf 62125695672361))) (node (node (lf 1695903) (lf 864796144299262110) (lf 210014103650366) (lf 123157516910646)) (node (lf 84628054252200188107210760) (lf 62128917192781) (lf 3391803) (lf 14227914836)) (node (lf 24741763391493) (lf 1810525) (lf 3391869) (lf 24741763391493)) (node (lf 1482805) (lf 7315742763) (lf 105563585773596) (lf 1482805)))) (node (node (node (lf 1089541) (lf 35737953558569) (lf 7584211051) (lf 647208)) (node (lf 29139004497941) (lf 14295801989) (lf 3195149) (lf 13893107776)) (node (lf 10805813397) (lf 121510599237781) (lf 3293515) (lf 10805813397)) (node (lf 89462576903014139050622984) (lf 139103053717709) (lf 12214255623) (lf 89462576903014139050622984))) (node (node (lf 1368199) (lf 16980074669) (lf 2056371) (lf 117659287601196)) (node (lf 99516339626117) (lf 1794255) (lf 3522841) (lf 835651)) (node (lf 53330676293663) (lf 999917878962077846) (lf 3408225) (lf 53330676293663)) (node (lf 11068532859376786292772) (lf 1004422578034032798) (lf 1106022) (lf 11068532859376786292772))) (node (node (lf 9887797121270329483268) (lf 4362592311) (lf 2072701) (lf 12080431156)) (node (lf 118207768879251) (lf 8707854109071898083468) (lf 3375413) (lf 14362001487)) (node (lf 8265006124671624773776) (lf 14564384921) (lf 3375473) (lf 8265006124671624773776)) (node (lf 62126769446953) (lf 1941731) (lf 13892780056) (lf 62126769446953))) (node (node (lf 1140957193) (lf 1441187619047669792) (lf 141304157438144) (lf 105565599039546)) (node (lf 7969714099905612644488) (lf 62128917192721) (lf 3408193) (lf 14362132566)) (node (lf 12148056227) (lf 53332555767885) (lf 3359103) (lf 12148056227)) (node (lf 99517749035156) (lf 16040943787) (lf 10469629980) (lf 99517749035156))))) (node (node (node (node (lf 9518817198302440767492) (lf 1396146674501730326) (lf 68727060930637) (lf 10469818396)) (node (lf 1543675923) (lf 565315) (lf 3285391) (lf 13893058618)) (node (lf 1269787) (lf 14295916691) (lf 3547567) (lf 138553498501216)) (node (lf 810742502000967812) (lf 68725987057693) (lf 3506559) (lf 810742502000967812))) (node (node (lf 10000343173) (lf 31339638497305) (lf 7449960495) (lf 835624)) (node (lf 46732801187861) (lf 113263053914246) (lf 3293455) (lf 12885819456)) (node (lf 4228112411) (lf 972894631594852500) (lf 3391829) (lf 4228112411)) (node (lf 10920724719606218129416) (lf 53332690034775) (lf 1597575) (lf 10920724719606218129416))) (node (node (lf 22541666230281) (lf 16980123821) (lf 1024085) (lf 100067638165556)) (node (lf 7822230220957885309074) (lf 1053962173398220994) (lf 3391773) (lf 16913031292)) (node (lf 53330676293661) (lf 53332287348761) (lf 3539297) (lf 53330676293661)) (node (lf 12819226791) (lf 12986944728738600452128) (lf 85772107743256) (lf 12819226791))) (node (node (lf 9961593105864873607174) (lf 4228341807) (lf 17249050845) (lf 12214362166)) (node (lf 6715326495144419672198) (lf 909391) (lf 3359031) (lf 1695846)) (node (lf 12013838499) (lf 6376087579) (lf 3506545) (lf 12013838499)) (node (lf 12148170915) (lf 1613989) (lf 10201464856) (lf 12148170915)))) (node (node (node (lf 1597573) (lf 104465887019158) (lf 16980484331) (lf 12080021544)) (node (lf 12013707411) (lf 1728707) (lf 3416479) (lf 12483084346)) (node (lf 10404368998033204142098) (lf 51132995510293) (lf 3408201) (lf 10404368998033204142098)) (node (lf 30239724216359) (lf 139103322218715) (lf 10469212167) (lf 30239724216359))) (node (node (lf 13221666949) (lf 172627486793754) (lf 62129856946257) (lf 100067101294636)) (node (lf 117108525670547) (lf 12101460473106039095304) (lf 3277079) (lf 1695811)) (node (lf 12819095707) (lf 1540282755513507910) (lf 3490135) (lf 12819095707)) (node (lf 58827831877675) (lf 6510338079) (lf 1695879) (lf 58827831877675))) (node (node (lf 79791760605864921497911300) (lf 16980025501) (lf 2097368) (lf 13087703092)) (node (lf 47830433718291) (lf 5167947789) (lf 3424553) (lf 14362001480)) (node (lf 53330676293649) (lf 48933972287513) (lf 3457383) (lf 53330676293649)) (node (lf 35737416622121) (lf 9445746397716005191840) (lf 100065759117336) (lf 35737416622121))) (node (node (lf 1695889) (lf 106115691405495) (lf 25636487262) (lf 13893025846)) (node (lf 84628054144109948558278664) (lf 1958095) (lf 3506487) (lf 16913129596)) (node (lf 24741763391523) (lf 16846135515) (lf 3187075) (lf 24741763391523)) (node (lf 12282388627) (lf 196819494158374) (lf 98966515908636) (lf 12282388627)))) (node (node (node (lf 1597587) (lf 35737953558581) (lf 15906480301) (lf 548904)) (node (lf 15944596496403) (lf 46734143692805) (lf 3383707) (lf 13087801408)) (node (lf 51129237020685) (lf 121510330785941) (lf 3195211) (lf 51129237020685)) (node (lf 100617059360931) (lf 123709890928797) (lf 11543830572) (lf 100617059360931))) (node (node (lf 581639) (lf 12550840477) (lf 1657386792527724592) (lf 11543314476)) (node (lf 99516071190661) (lf 1695949) (lf 3424537) (lf 14362894422)) (node (lf 14966841503) (lf 999917878962176198) (lf 3318163) (lf 14966841503)) (node (lf 1417261) (lf 123710025195735) (lf 14362402902) (lf 1417261))) (node (node (lf 24740957888517) (lf 35738356244535) (lf 16846250171) (lf 116560312827956)) (node (lf 47832446984211) (lf 15906480325) (lf 3195179) (lf 16912449608)) (node (lf 123708011454617) (lf 119311441764505) (lf 3441003) (lf 123708011454617)) (node (lf 62126769446957) (lf 1925347) (lf 13087473688) (lf 62126769446957))) (node (node (lf 1695919) (lf 1581121) (lf 17249050849) (lf 12214648886)) (node (lf 84628054252200188107194376) (lf 62128917192777) (lf 3522875) (lf 14227996756)) (node (lf 29139809902597) (lf 53332555817045) (lf 3416479) (lf 29139809902597)) (node (lf 1387139475112755220) (lf 7449960491) (lf 10469531676) (lf 1387139475112755220)))) (node (node (node (lf 2483101701) (lf 35737953558553) (lf 7584211047) (lf 1695784)) (node (lf 46731190542357) (lf 1630279) (lf 3162383) (lf 116561118134336)) (node (lf 8117288054694580748428) (lf 119311307415701) (lf 3342667) (lf 8117288054694580748428)) (node (lf 10920724719606218145828) (lf 139103053717661) (lf 12214919222) (lf 10920724719606218145828))) (node (node (lf 1630343) (lf 16980074653) (lf 1859795) (lf 123156845821996)) (node (lf 117110136348821) (lf 1925327) (lf 3195163) (lf 1597542)) (node (lf 35736342732825) (lf 1777753) (lf 3440993) (lf 35736342732825)) (node (lf 11068532859376786243596) (lf 1843297) (lf 917511) (lf 11068532859376786243596))) (node (node (lf 774704907479523460) (lf 4362592303) (lf 208915598770268) (lf 12080513076)) (node (lf 118208171548823) (lf 1695823) (lf 3391797) (lf 14362992726)) (node (lf 8265006124671490523280) (lf 15101272277) (lf 3408241) (lf 8265006124671490523280)) (node (lf 62125695639569) (lf 1859781) (lf 116558433779736) (lf 62125695639569))) (node (node (lf 5435957257) (lf 1441187619047604256) (lf 3187075) (lf 12482797626)) (node (lf 972865490711134356) (lf 101553310987325458780586000) (lf 3440961) (lf 14362214486)) (node (lf 99517413499013) (lf 68725987057749) (lf 3383707) (lf 99517413499013)) (node (lf 1499191) (lf 9224444023324234498218) (lf 13892812828) (lf 1499191))))) (node (node (node (node (lf 1106053) (lf 11437260579666835849238) (lf 68727060930605) (lf 10469900316)) (node (lf 1812127763) (lf 581699) (lf 3293443) (lf 116560715481146)) (node (lf 32437673631771) (lf 14698602707) (lf 3211591) (lf 917606)) (node (lf 1368103) (lf 68725718556701) (lf 3539327) (lf 1368103))) (node (node (lf 11074084997) (lf 35737953443865) (lf 7449927727) (lf 917544)) (node (lf 99516071190675) (lf 44535120437257) (lf 3326223) (lf 138551351017536)) (node (lf 12819112095) (lf 990909030104334484) (lf 3359063) (lf 12819112095)) (node (lf 1400875) (lf 6510338139) (lf 589831) (lf 1400875))) (node (node (lf 40133852274697) (lf 16980123805) (lf 1024053) (lf 102266661453876)) (node (lf 7822230220957885309060) (lf 5436448837) (lf 3522845) (lf 647240)) (node (lf 35736342700049) (lf 48934106505241) (lf 3359079) (lf 35736342700049)) (node (lf 16040583343) (lf 12986944728738332016672) (lf 10200875032) (lf 16040583343))) (node (node (lf 1187975) (lf 4228341791) (lf 16980484317) (lf 13087719478)) (node (lf 7895918115861830975622) (lf 1712335) (lf 3408183) (lf 917583)) (node (lf 11476983971) (lf 1558297154291458074) (lf 3539313) (lf 11476983971)) (node (lf 12148170899) (lf 129757540286628) (lf 138548666662936) (lf 12148170899)))) (node (node (node (lf 1204359) (lf 100617260679318) (lf 15906726061) (lf 12214255656)) (node (lf 10403111059) (lf 1859779) (lf 3449251) (lf 12483166266)) (node (lf 981871590655615122) (lf 12544200349672429617172) (lf 3424585) (lf 981871590655615122)) (node (lf 56628003282983) (lf 139103053766869) (lf 10470088732) (lf 56628003282983))) (node (node (lf 13221798021) (lf 9224227823600260169882) (lf 1657386792662171728) (lf 102266124582956)) (node (lf 117110136283283) (lf 12101460473106039078920) (lf 3326231) (lf 14227767363)) (node (lf 14966579355) (lf 1540282755513507862) (lf 3539287) (lf 14966579355)) (node (lf 58827831861283) (lf 6376087639) (lf 14227767303) (lf 58827831861283))) (node (node (lf 79174032212100) (lf 16979959965) (lf 16980599019) (lf 12080185396)) (node (lf 30238650343447) (lf 7315496973) (lf 3457321) (lf 15033172040)) (node (lf 106113677910169) (lf 53332287234073) (lf 3506535) (lf 106113677910169)) (node (lf 35737416605737) (lf 9445746397716005126304) (lf 102264782405656) (lf 35737416605737))) (node (node (lf 1302663) (lf 106115691372719) (lf 25636487230) (lf 116560447045686)) (node (lf 84628054252200188107210772) (lf 1712209) (lf 3522871) (lf 117661971955796)) (node (lf 29139809902627) (lf 16846151899) (lf 3219847) (lf 29139809902627)) (node (lf 12550824099) (lf 1612349146650951718) (lf 100066027552796) (lf 12550824099)))) (node (node (node (lf 1597603) (lf 31339772813353) (lf 1135037413930401964) (lf 1597480)) (node (lf 29138736029715) (lf 14295867589) (lf 3178761) (lf 12885491776)) (node (lf 10478164982626875818004) (lf 117112149942421) (lf 3244363) (lf 10478164982626875818004)) (node (lf 95668720124038) (lf 139103322218701) (lf 12080021511) (lf 95668720124038))) (node (node (lf 1122439) (lf 16980074677) (lf 2056419) (lf 13892943916)) (node (lf 117108257235077) (lf 1679555) (lf 3473689) (lf 15033172035)) (node (lf 1318945) (lf 999917878962176150) (lf 3342687) (lf 1318945)) (node (lf 26941055131685) (lf 123710025162911) (lf 15033171975) (lf 26941055131685))) (node (node (lf 42334217805837) (lf 35738356244527) (lf 16846119099) (lf 117659824472116)) (node (lf 84023517546408279781031942) (lf 13758931085) (lf 3309867) (lf 14227767375)) (node (lf 7084274890716363292816) (lf 15101272279) (lf 3309933) (lf 7084274890716363292816)) (node (lf 62125695672337) (lf 1859747) (lf 10201137176) (lf 62125695672337))) (node (node (lf 927837191354318982) (lf 11806208975238511067168) (lf 17249050817) (lf 12214730806)) (node (lf 119307280507029) (lf 53331750363153) (lf 3350935) (lf 138552693194836)) (node (lf 99517413499043) (lf 68725987057755) (lf 3441021) (lf 99517413499043)) (node (lf 12148170917) (lf 1630363545496281130) (lf 13087506460) (lf 12148170917)))) (node (node (node (lf 4630618117) (lf 31339772715033) (lf 62129856897071) (lf 14227767336)) (node (lf 29138736029701) (lf 56630687899719) (lf 3211535) (lf 117660629778496)) (node (lf 4228128799) (lf 121510330671253) (lf 3178833) (lf 4228128799)) (node (lf 10920688686960707141640) (lf 9298167940976811278492) (lf 12483354682) (lf 10920688686960707141640))) (node (node (lf 1122313) (lf 12953493677) (lf 1859763) (lf 11543560236)) (node (lf 117110136283269) (lf 1794243) (lf 3244315) (lf 917571)) (node (lf 53328528777241) (lf 53332287348821) (lf 3473761) (lf 53328528777241)) (node (lf 7449468967) (lf 53332287299617) (lf 1106032) (lf 7449468967))) (node (node (lf 918828891648401540) (lf 4362592287) (lf 17249050875) (lf 138550545711156)) (node (lf 118209782161559) (lf 663631) (lf 3473717) (lf 15033172047)) (node (lf 2617548835) (lf 14564368537) (lf 3441009) (lf 2617548835)) (node (lf 62126769446929) (lf 1859749) (lf 117657945423896) (lf 62126769446929))) (node (node (lf 82209907429036952849055752) (lf 11806208975238511067168) (lf 3195139) (lf 13087752250)) (node (lf 972861642219094152) (lf 101553901283135817486237712) (lf 3473729) (lf 138552827412566)) (node (lf 12148121765) (lf 53332555767837) (lf 3408255) (lf 12148121765)) (node (lf 34638307581975) (lf 1941613) (lf 116558702215196) (lf 34638307581975))))) (node (node (node (node (lf 1204357) (lf 1396149973036613654) (lf 62129722466349) (lf 138548935098396)) (node (lf 1234000593027235859) (lf 1614019) (lf 3326211) (lf 117660227125306)) (node (lf 32437539397651) (lf 14430134419) (lf 3342663) (lf 16912449638)) (node (lf 30239321546787) (lf 105181121517887267174711324) (lf 10200743943) (lf 30239321546787))) (node (node (lf 13221568645) (lf 1531963) (lf 16040935630) (lf 16912449576)) (node (lf 117108257235091) (lf 12101460473106039095364) (lf 3490065) (lf 589891)) (node (lf 14966595743) (lf 990910679573102740) (lf 3424599) (lf 14966595743)) (node (lf 32438747504683) (lf 6510338135) (lf 1105992) (lf 32438747504683))) (node (node (lf 40134926016521) (lf 12148121757) (lf 696373) (lf 105565196386356)) (node (lf 1237015) (lf 6241787981) (lf 3375401) (lf 1695816)) (node (lf 53328528744465) (lf 53332287332425) (lf 3408231) (lf 53328528744465)) (node (lf 26941189365801) (lf 12986944727638820388896) (lf 94568200896536) (lf 26941189365801))) (node (node (lf 1302673) (lf 4228309039) (lf 1153060609606910172) (lf 12214403126)) (node (lf 1253401) (lf 1695943) (lf 3424567) (lf 1695856)) (node (lf 8338730055520019054755) (lf 14967087323) (lf 3252619) (lf 8338730055520019054755)) (node (lf 12550856883) (lf 196819964190790) (lf 10469310492) (lf 12550856883)))) (node (node (node (lf 1335431) (lf 104465886920854) (lf 16980484301) (lf 12482723880)) (node (lf 7748434236364146507923) (lf 1613893) (lf 3482023) (lf 138550948364346)) (node (lf 1286173) (lf 119311307530389) (lf 3457353) (lf 1286173)) (node (lf 56628540153895) (lf 123709890928845) (lf 327687) (lf 56628540153895))) (node (node (lf 73735) (lf 12953542837) (lf 1657386792662171696) (lf 105564659515436)) (node (lf 99516339658901) (lf 876635) (lf 3375385) (lf 14228676692)) (node (lf 12819095703) (lf 1540279456911376406) (lf 3359067) (lf 12819095703)) (node (lf 10994736874783114616866) (lf 6376054815) (lf 14228185172) (lf 10994736874783114616866))) (node (node (lf 24740152582149) (lf 1135012671697289372) (lf 16980599003) (lf 12080242740)) (node (lf 47830836387863) (lf 14027432133) (lf 3506473) (lf 835656)) (node (lf 123705863938201) (lf 123709622509781) (lf 3539303) (lf 123705863938201)) (node (lf 26941055115281) (lf 9445746397715736690848) (lf 105563317338136) (lf 26941055115281))) (node (node (lf 1433735) (lf 106115691372703) (lf 25636356158) (lf 117659958689846)) (node (lf 84628054252196339615170568) (lf 53331750395977) (lf 3359035) (lf 123159530176596)) (node (lf 29140078370853) (lf 14967070875) (lf 3375485) (lf 29140078370853)) (node (lf 12550824083) (lf 7449976939) (lf 102265050841116) (lf 12550824083)))) (node (node (node (lf 873787397950718084) (lf 31339772813337) (lf 62129856929895) (lf 589864)) (node (lf 46730922074131) (lf 13758931077) (lf 3178765) (lf 12885549120)) (node (lf 10478164982626875768844) (lf 121510599237829) (lf 3260747) (lf 10478164982626875768844)) (node (lf 26940786663461) (lf 139103322218653) (lf 12080701492) (lf 26940786663461))) (node (node (lf 1237127) (lf 12550774941) (lf 2056403) (lf 116559775957036)) (node (lf 117110136316053) (lf 1925325) (lf 3490073) (lf 15033983072)) (node (lf 35736342749213) (lf 972895731106496662) (lf 3375457) (lf 35736342749213)) (node (lf 59926672416805) (lf 1008928926708908190) (lf 15033491552) (lf 59926672416805))) (node (node (lf 9887797112474236461060) (lf 4362592315) (lf 1135045110511911098) (lf 123157382692916)) (node (lf 100615582834835) (lf 15906611405) (lf 3391789) (lf 14228774996)) (node (lf 8265006124671624773784) (lf 123709622509721) (lf 3285391) (lf 8265006124671624773784)) (node (lf 35737416572945) (lf 15772442787) (lf 10201194520) (lf 35737416572945))) (node (node (lf 1187857) (lf 1441187619047669808) (lf 17248821441) (lf 138550679928886)) (node (lf 720660063086346376) (lf 62127843385361) (lf 3375425) (lf 123159664394326)) (node (lf 11611185315) (lf 53332555816989) (lf 3473789) (lf 11611185315)) (node (lf 12148056213) (lf 16846266603) (lf 10469572636) (lf 12148056213)))) (node (node (node (lf 2483200005) (lf 35737953542185) (lf 7584210991) (lf 14362001448)) (node (lf 46730922074117) (lf 98530627489893313900199942) (lf 3244303) (lf 123158187999296)) (node (lf 6375612447) (lf 990910679573217476) (lf 3211601) (lf 6375612447)) (node (lf 10920724715757726105608) (lf 9298154428528259072156) (lf 12885426183) (lf 10920724715757726105608))) (node (node (lf 22541666164741) (lf 12953493661) (lf 1728691) (lf 11543642156)) (node (lf 6641530511650192507012) (lf 1925315) (lf 3277083) (lf 1597552)) (node (lf 35736342732817) (lf 48934106603593) (lf 3490145) (lf 35736342732817)) (node (lf 11745452199) (lf 12986944728738600517712) (lf 16912449543) (lf 11745452199))) (node (node (lf 253969) (lf 34638576148527) (lf 16980599021) (lf 102266795671606)) (node (lf 118209782145171) (lf 647239) (lf 3506485) (lf 15034081376)) (node (lf 2886000675) (lf 15101272217) (lf 3457393) (lf 2886000675)) (node (lf 12282405043) (lf 1941701) (lf 123155503644696) (lf 12282405043))) (node (node (lf 9731940489) (lf 1441187618644951072) (lf 3227907) (lf 12482838586)) (node (lf 972865490711134344) (lf 14430150867) (lf 3506497) (lf 15033221216)) (node (lf 11611185285) (lf 68725987057741) (lf 3441023) (lf 11611185285)) (node (lf 1396149973103861798) (lf 68727060930667) (lf 117658213859356) (lf 1396149973103861798))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4a6220822d060204a408647b7871a1eda3ddc39106b60c9a3dcc41b074e10c419585590a4b15ec29247b786020c921d9c3b3060a0cca3dac25904ed1446180831e88f702d4191415b88f61444158415782ae019c0ad47b384c208023d8c4430c391ebe2228626885b106c21645138a260ac23d6c78b04fd1eae22385c88f5302c4256c39b05fe0c82244c4ad0562122428d47a7874e11ba3d2c4470c391e8e22185e48a8b1d742b743a9875215123d0c26b04151e7e22386c88f3b1114303479b8f2e194c3ccc4430cb91e5e22384450de9130e2b984c28f2b111c2ed479388aa08b23c8c4470c8d1e3e223869a8f1b123c26e44c589221312246c48d0a7512ee2b684ba89af15cc26b478b83e61c4427c44d38ada134a398c73109851abe35780168f1316bc36b80748cfb19f42ce80168f0f191c23a865c8ee31d8c13b439d877a112c1ce86c908861b4c1208695049617dc3b882350cfe092431986cf0c2e1b440e6876584ae1d923c1c57904f51dc609d81430baa0d7c366475b84a61c923a8c46b0e931d7429b47298e3a131a2d2c35108950f763a884ae875315ec2ac439d8d520f742d3839d017a005c05d85f7016e17540fb83bd08960cec1ad835106361b34365813d07521b4c12082350d2a169433f44e389c615ec25745a584ae0e9c3ad86d08ae30f54220848b88be0f921d4c6c50d4e16941c183d50d9e0f9430b86d107fa1dc422d8571091614e42ad870d078e0e041e0842f05f20ea420e8417082b018c158849d0ada144a1cec3dd077a169c35487290d2a090411e823f0e9207e421e843f03c6112c00b835b05320f9419282d7082a0b06160839c8e530f742d386a90e52199c0ef87868eff0824106812f01c91ca61de872904361cac2ea4729877a1e2421f872908961cac1a885d50d961dfc3c144938926138a3c4c3dd0b4e1aa43c3c74903f11e160be81f88f07034413c871f0401124e249878189ee09e23bfc13b029217dc366877d86b60e4e1c983208e5f0d6c3be43dd860602b40f281f902fa18cc3978695048208bc11f877706b61b3418183bb07c60f74192844106d60e7415b84568e5f1cbc36980ad0606079439b81f88efb0e44190473787c60f74192846108811cbe0f280ad03f20c0c30b81cd077a112c39583e306b6175419286d10d9a08941b884050292116c397827e8e43086412c872104ed0ef61de86d308861b2439b84450c9a1aa42d38749015a0c0c3bc477b89fe14fe2a0853e8ef311243bbc3e306451dd62b885730a711d0617f83368e6f0ef436986a908861b24222864d0b4e1d040fc80bb0bee02dc2ea86cf0c2e1b443b887750d2a04ec112827f09fa123c2af8777080a18cc118867f04ae1cda3bbc6d10e9e1b3a3bac477047a1b34319841b07061014217877388b61cb42ad477183b2074434a823d0c651dbe27e876d891e157c3a74769885e11ac3b0c75d0ab11d0621f81e503c6005c14c80bd08920c8a1dec3bd08ea1a521dec7610c9a1d041de85d508e61b4436681490c2e089439b4765883609ec3b1c57908d91d861de85d508e611d436886cd0d2a08840a487610e6e1b3c30b818f04ae1d8c33381e70cfd1cde367861708360764236827d0af31cdc2bc4747874e1406280874708dd1d8e110814904a209643338209030a1d863678617083607641f48545092613dc13f43bd88e61b3423a8695077a0944368825904ae199c33f81e70412082c0c280dd0d9e1b2c20d83a708d61d7e3ab83e88a9315a42a44741846a095c33f472983be07843948666877b11d434a84730d9a0ef43a0864d0da21b3c20d846d0af2124c27b875e8e83169c36386a9088e1b241ac82ff0da20a8c3678617066e106c10f80c701ba11b43a0866689db124427643bd8d960e9c2378579092613dc1de87610c9a111c364835d0da21d8c05885f7028609ec0ec86168ec31b2c1de83a708de15fc24685270afa122c2788579092614dc3b286c9067a0cb406387690ec202bc2fb876b86fa050c1e047698da215240ef86670d9e185c3b3c41b0e1d1d961ae80b70ec7118c19047618b4e1aa40fc82350e9219fc047810304550ef61de86d08ebf092412586330bee074c0a1827a877b10fc1d3846f0afe12342a485270af2124c2ac84f70d9e185c20d81d90e1e0fa42188667030a0834063832d077a09ea3aec57b0af11d6e2378579092613dc30b81d90eb3089413e47578a9215a42bf475583be082a3a9c45108811d461d384930a4a0cb23a7c41b085d1d361d383c08e9704ec13f474982f2060400b4747892216123a2c2ff06691d0e1d380d108de1d06100873f8afe139e2b484e68e7b15fc39dc5690a4d1ce618084408e6f15ec27b44e18922138239ac2ff0665136e26d85730961125605383030641012e031804b093615ac24a44a58a0e018c24484a48e670e0c1e047318ae613e2397c4f90e5b15cc2b8472b86ba112a394c2530cfd1c9e2bd85448e4b08640e68723831e09d4390c1ff0e3f13dc38ec57b09c51c6e00b81950112083238cc56909f51c5e08b811500a6041c08287158006018c23e856d09391206001847f890211fa2b3c4910a01148e2b985228a2b000c158847f0ace1452389c39108cd1c462b984da857f0afc00b470f831e0fa20c8c191083a0fa21c0c2f107020f1a386c37707460f02385c1d304ed) (q (ReplayFast.packedGroup 6 0x1afe0c586be84bf1c5c359825f0c0d1c5e359825f0bd609042f846b38cf21a3c120864484bf026c10e833b04be1b4c2df86c10dd2012438b870306aa1acc37e47178092026c10e837d027a1c5a12fc09b0676097c3fd821d102e1ace06886b28ff7034410e86950eb70124359425f86761d6c1aa87fb0ffe097c40bc0490482193212fc13d06fa026c10e80f3095e12c425a84b30e3a130c291848f0a76045c18683c100a20a0c17082410b2a097a3ffc13d06fa026c10e859f0d221a5c34a80490e2f12e425784b1096a1c74261848f022e014412fc69304be1c5a3fdc69f0fd7090432b475b8d3a090432a471b81e61c6c0764631839a087419d86650bde162c2f985f704a6012413b84f709f61c74277875d09661fd42ff83550c02052431880f1012e027c0668725845208ac23781a906c611fa35dc4bd021501062c680410e4a1d6c35d86770b46198235dc21d0d760d2422587db0d4a11dc38147db88ea11cc34f475b8c22168c31347258bca168c2e74589895e12c438e84c303fe162408b818700a21c5a38dc043007e1c7430a46bf830e109a35dc6bb0be2168c30346bb81361afc36986a5089611dc38186bb0e111b0e275850f065d1afe225809b08ea11cc34a869f0d461aee1be813d09721ade17984b30ffd1ace07784af0e3a1eca357c1d108651aa6265855c8d27061c0b5819e8beb0b7c252828480831634020862b0c1a172c2f685f50696199a2fac225039a04ec13f84fb0966026c2d7c0f30092199a020c045008216bc2e1834b0bed16be02285af0b8a0d2c30b45af8b5e171c1a586328b5f07342fa85af0b9917d61a5867f034f04ec1a5875b0d9d011610c821b0b89010602085e90bde179c0e6825304ee13dc38e87bd0c0501062fa86090c1e186430986170b8a094c3ee809b027613dc27d84ef096603b40798041008a069c0d48228834f109c0d382288beb17d4332c09b027618c631882530c5a19fc0e6804904fe192e3e280f28c6309e427b84fb0e3a12cc07680f3007e012402186a70d8a18562c48427030e07fa2fac5c70b9a174e0e685af84a609dc27b871d0f7a17822c6c6850ca61bd42c6866c8b4711d4225458d8c6e163430e459384821a6a2c6c5fd0bb6090434d825302761c943784589831607fa2bdc437064115ce1e984408adb10dc191456b887e0c922b4c34d0fb510a60068428802f16f400b45618b6e15822afc5c10abd154e2c485528aa3166c2a8454b8b42152a2a0c5970a8114ce2d786ae8a5f16cc299452b8b7214ba28cc58d0a55144e2c8851889eb164c28942c38b4e13d2150c5ab05850a261738288850b0b7c142429f85be0a7a142c28505410a7e142829e8587168c1614015802a0b0a005c00b0585004e00982c2802f1afc00b45618d6e005a2afc6c3002d154e2e980168aa3199400b454b8d26005a2a0c64b002d14ce35980168a5f1aec00b452b8bea005a28cc615002d144e318801689eb1aa400b42bd857a005a145c28b002d0ad615a8016850f0a1c00b428d851a005a243c4f5090d130627a84c0856314cc15840638a66018a001c5330005140e2b6851288fb15b423e44998ada126224dc56b0935021e281808689a3140c268450d8ad2143224fc573093d13c62b984f080fb150403e450f8a8214aa254c5610abd129e2b0854a8947158428743658af60d921fac55307e9127e2a883f486cb14bc1b242b18a320ac2043c4a9010d01f6253807c80c7128c031449b8936018a242c49f00c5000e2428002890f121c001442980261c6a213c0310ff50ec61a387ea809700bc02542cf871e0b3a17ec2dd05f90bee17083b0854300cc150429f80660a7a06ac2dd05f5013601880d4806b00d402640e5806e0392071c03701c5065601c8194876f0ba41db42eb85d6109a1dcc2eb08510a8e17483b885130a24151436986d2018a23ec47d000520560c7819e89e7140c27944ef8af613ba23fc10b000611fc25e4001821600040d7455781c2082a250c3af075a10521dac0db076a0ce21e7c2e905ca0f3a1cfc2b305720e7a1b4c557094103f634483a70d0d00f601e80fc866b036419a426f86d20d9c199407584de09b403a4813818e0e8419a43a387460caa408c29d101f0a9c406c32b0a4a1422293c3c1091b1234293480b866e0ce418283b689c7138c078480987d61c9c2b748078e4e131a28dc51b0561201607888038f8a09fa400c1f9087e0c8a3ffc53b078d1ff610d825304ea1c7c3fa47fb819a032438a478d830a0832266c78d09991fe623b87f786aa112a3fac0d104011f3e1a687e089730d343e744b38ad212ca248c4910971127624e80628fe707cc388850a89b707cc26d80f287a30a741f342cf886e0f44167831e8fe313ec27387bc891f123c26647ef8ace09ea38dc4390022022438d820d0386082a3f6c7190345132e2b484ca8fd7026c3e747e983461f9e13e87198e32132a3f2c2f302920ab413e87e38e3214323f0c2f3078d1f7e06f820c8fbb04ec13c47db82921f660ec82250092068c07987d7899a158425a47d581ba0cda3e9c35908951f3e09e87ce8fa30d2c3e7c04901e51f361af844a8f97037410547c9852a0f9228bc1710345120e15884830a2d097e0c5825f03fd12de2a084b68f8f09d43e2c71909651f0e0ef820c8f830bcc15547bf81ba08323dec18f03fd) (ReplayFast.packedGroup 6 0x31c07740e581120392422c1d910871acc32c4841829204ec300483f8c8608940ec824b0bda20f609d809b04fe13ec25987d10ccd209e33580150016004c2a84821844a07640a4882104f90ec6030847508e6209c34686a304ae1b443808149044a196c12582790c0a13ec25983b090730934302482780c2209c41c483b8a4a12ba41cc4750cf211cc3448825829208940ec868b083619fc2b1c2f3086215942ae85630922209241ac82104fd209e0308827106a1e1a41bc0e1076e0cca41ac4750d42106c3ed83490d2a0bcc124824b0c5e17c40e8813d06fa13ae2758430906714fc2b1483183be05e40c0854b01be20c2413c82700c120c6105820d105f070c0ca4827904e20aa416c19500220024060482784ae0764239882709ee20843ae80030dfd20ae0ec86cf1053106c12b846d0af2209a410c4ff0a7e13ec28684b3044a2082413c22504ed208e27b875d000619ca40fc7a70cdd018622380608fff0bb41e683a10ff711ac3adc73d06551c961b983790a351c5e12b82768d67095c1b1c27704a715e400140618b9a172412980610e2e178c22586b30bbe17542ee833b06c6178414e82570836000c2c185810a1e12a419584310e370e8417683cc8d67112c1dd836080c301842e445d385ea0bbc29040618e2e112c1aa80610bc113ae2b1853f078d0186139825700c10d8e0e882490b8d094e2e684750b9e095c23a84730bc201862e785e303b2177c20d80030b0212a402fc43105e61752001c41b08d90006001805f0dea17943478061088e0002066c50d0ab90006352865d0002026c06640018d1e094c38180010e11094e225821d06760d5437e86d301a21d6a000c68f04c21a9432e86e90d8216fc0008363019b08fc303400184c20002030c6a5088e1e1c11f80610136181a030c6a5043a098438480cd08ee1c0c1a4825300c2074437486c10b7e13a427584e7095212dc2bf83cb08de11b420c8521080e0bc421942538d4a11dc38182610e12000610e86e90d8216fc030821d04c203341a484eb0e3a139c25b82530afe0f2c23783ab00c60da426a84bf0001017e001805f0d0a111c359458980161ffa290c3a5075610521e5c043028e03ca1b1c349043a026c09e837d04a6162438d425f8092068a129c37d027a08740668349095e148429b825f07020f041e384e7074a15fc236841907560be420a405f8006017c12982610f1e087422382430c6e05bc17d84e506171ef437842fb8e2207cc12280990bf9097e1a483bb043a04f42e9425384c2094c1b182410ca60bec18586570482087441182410c52139c2bf846f07420f2c122825e8617090432d8241043a208c1208653043a13a427584a3096e14fc392830b0c991c9609e86ad848a17aa29ac0150026002c2a0436384a614d434f82fb0d3608741b1862f0c8e139c2bf846f07421c941e545358c8e1a6c35685350d451c96125825e8a6b087429a46ad827a185612585f08b5f0054009800b0a950bee23a82fb0d4514d61b184e909d6128c25b853f06161a5217dc21d05f60d8e3de86a085f7139c2bf846d08361a82129c249034f090c323400189ca139c278857f045608a4237846d06c60fcc00040cd8316107c0ff873f08d9017e2e7804184821e542e4400380821e5c00184470d09000e022825300061e5406684470b5a1ab436a86370cca05bc27b81f30e3a13bc3ae8099013a017a066c25309b21c4438e84f90f7a199431e4003808a06cc3ca824d019a111c2fe809903e605cc00140cd84a61364388871d09f21ef43ee86028083011402086f50bca1a3c32e85af0c8203340d38606819b043c06685e480bf1ecc064805e819b094c33284f70e3a1fd43ae86150f66207c23780c9019a0d8c08582fb098214d230ac2530cca13dc38e84fb09661d7427786f502920d2437486c10b7e1bd43fd8097013e017e392805f0c291f9602481d90fc916be12985e5008a091c30387dd09ee1c74030c7bd0e0d0106020824d0b5d000e12985ad0d5a1b542fe87dd09ee1c74277875d0f6618540ff822908da0324030818707e6000c26a81ae8b5f16bc02048258a1a14fc1854041808220941258644904b094c022824b0c52199427b871d10471ef432c482182920c2e1a4804905e61f44156830b078d207e0e68277045613c427c48198e3a1ef2332c1cd04ed01060fd8040834f069c33246b7827a0df41a486b70761205e3de872903351856130821d0c2a1eca2d7c045103216bc40b86070d1e026c09d825304f213ec259881b8fa21b4a40bc8171036207612485ea9037094c04d813b0fba13ec25987d10492193240cc5e50492172240bc2490c891ffe00a80130cf9146600a80130a311fee07980ed007e010c30a45d3813603cc076803f0086174c1be83c7061a0b7414186148ba71ad436e86148b5f194c12486f48b1b01241a687c08083163402085af0c16183c30685e70c4e174c318c2410c21174e2e2809b06760114129813b0fba13dc27c84fb09fe1c7429184b30a7e1fd4079861f06aa185c310837d078e0a9418645af808216342d786410c52171c31585d3048218ba2e9c21d0bd20cec33245af808216342e986430cee172c2f685af048219822d7c09b067608940e6813b04fe13ec25985ae8ba7010431885e50b9a17242e987178482173a2e9c0450ba518c62c6863104bd))) (q (q (ReplayFast.packedGroup 6 0x7d4445865f06a21a1c33f81f9087a07940f1867d053215ac44e83e506e21a3c1fe868b0c1e116c0c7829d101107d60c081790cfa0c0c0fa823f0cf21df40be862d0c1e07340c081790cfa0c0c0b486890eee0d742e6867f0292089402485758fda09fa0fac18102f219f4181877903ea1a3c2f7818102f219f4181817d113e1a241c1862d0c1e1694343868b07c60c8c19d835d0b9a19fc024829d0d1a10143e0857508b5227e1ad877683eb05f4120824b03e9227621e856b08ca0f9244dc43f06411cde1cc858883eb05e40c0867d060607d439b824e91330a641434139827209e2325c4a909f902761a88734803702743d6827f0036192a40dc259040109b63138709103609b423b86a509321b4a416c18f04b220b244bc1df0eaa08341288185105b09f41f484a709f91266112888d096613ec3a5426d90360c2408780e70e0e1b4c1a58499096e143c44686a5088e19743fb86fd053a0cbc06380d10cee077c44d8755041a09b441647a183ce1e8224cc81b0fee153436987070dfa0a74384819188360f9a091c1d9031e12bc25a871d0e4e123c0c881a10086109c1014059822a045c091805909321272252c7270ecd0a7e1f483e7031a129414f481b8e06206c33b86270e12087435b86d290371c0c384837d027a0d2404d86271132206c44b489b83be222c3aa820d02c209b40ca489986fa04f404d82230cba077c36987090692012417983c70a6e150c3ae849101d6031c105825100061c1a44bc3c705e61b4a40dc5430922206a44ac4a709d11c560f481eb050d033e06780cb0e29224e0c7821907d6153c27687bc91230e9c235488f843a1d0a28dc1df01e203cc0638091041a222c0c2816903310fc61158085045208ac1f8810b0982146a446c225013604ec3e846c38d86080a3a8c751077d222e0ef81f890c70b7416f8863019a0aaa3a5c1d90e95222610e82250cc11d0e13087428aeb14342ba488784c21cfe3de83658e7e000a084c10906c9215614282aa8173140c05c88550829072e0e5825b04ed2216211846c9107075c0a2827e82430484115488185ba0b841df487f83ca154243ec1d30c1121ee292832e90f321e42408517807e145a43cc16b030e066a43bc1ff0d7e080243ac3d507c905760d1815d034120ae41581a090e7025c28a48718dd6005400580130abd21be0a4827890db113422785ae8f1b031c3c6486b881e1b9c00a800b0026005a134c18507d1099e0e881d90c5d02e61348267093902a605480b90cf921a60a1827890cf0dcc1e04865806200bc078461584821852431c2dd05c610c2430c2c7058a0c3242fc249049617a2146c28b051a110242ec2dd05c20f1212ac1cb04aa09da1b2c373074a0d9208fc11d023e11ba42dc2e305c211aa132c3ab04c921661318855883e11b2000c00110aa189a427c61b109d215e223860a90ab189430787a50c161714318824b0bce04ec12b86230e3616142b3827b10a7074c428c2490c11213e00580150026144a38dc25700050006000871b0e111da612b88490af209e238dc68f0bca1da438d88430d4920d60ec8225029220d2421c1d910a11c6e37a884f0bca1c6c0e888428e37112c19d823f0e0e181c369841b009213ac38183550dfa0a7438d44eb827a0df417984ea909f213c0e881d90c8208f4352484f8bca213c3528851844a1acc383484f8bca11dc3818349047e181c09e837d0da60bcc1e3853d095210c420d8706908708f432047698dea1d86223865c892f106c235426584ca11ba17dc41b0ed1056e20d800300c31d842174001800201842ed866d02b6125c34d86f30ca6090c31b81d102de088c364825f05f6132224bc6850bb6125c379483f84ae199241ec2570fb9125e3298223092d20de379849783b21acc378415b8de61a142ed815b049218dc225833b0482092c0e8869b0bfa089409d827f09f612cc265884700921b220adc47508e61a6c37786f3044a052412b81d904fa13dc3ae80030de10186223806080af06ec0dc80570356056c24b482b830a031c10845af8d3216ba28cc00b0a311ffe26681a2876305bc12f4361906e0cda166c16f0f59041612d825d0909018600083b1020a018432d41a789ee1d74424406180c20904351406180c2069c225833b0492092c31f8605039a04ec112827f09f612cc265884700921b420d3c2250492092c31585ed039a20f2082c3b10002018441582cd0c8e19140d386290896074419d82450bd6041432a83610c9a01243ff8658820b026c19d864f0c920ca41aa8657020a1932166c82b00c209242258241049618bc2f881d1107e0b3433c483f8482092431781d108960d8434a80490482112c34a869d06761a843ffc29d08361c6e38d87ff08611c6e14e85590aba1494286832b0e360aaa262c41b053a153c1f3448989a2124442342cd81361a5c348833b06520d5434f8695020b04f41be804905e60f1c2a1853d098a12442548115022e03ac2198431010a041408482cd009a0fbc244482b80c20764112882b0cbe1914225833b107e13ec25984cb108e012433f483f844a0764125827f027617ba415c061044a076441f882b10852136207840b0a69212e32a884984ae1e9a38bc1d90e2d14d63288534905708940ec844b06761c5c27d84b30996211c024882a908f077c0d181a102d206140fc820d0122) (ReplayFast.packedGroup 6 0x1e0a464c257118f08d400448c5849617b2461c4430de5230634d81d30c6d22fe2228676917b1a6c23a86f48fb71f6c38148bb84421a6a45cc4470c8522de2218702916b0e9c459c37d0e9122c6202862a915f110c32948ad88861a6a455c7031153110c37748a78dfa110c37648a58cee110c336420784c2081a451c149044a227207fc03501fd008e07d802301fd2286450861104421712450c21f0446173a109c7df0c22084c30647df843e085433040a3814602642ed45fb83d61f7a28cc5fb0a31227e0ec821f04ed031614e8341074e031244ec049069a03ca44ac45108aa21c2449c013001602fa419c62b02de18321bbc377074a0f021dfc2f3077d20b606e83530e81209617f83510641204621084148af315e443740e38262038a361c0d1068a1b0a405c89507d50e4e18183929013159c296480382921e9c07884910b091d2623787490781200617f8351013a1d042f7813106421fee1b383b68f8302ec1c9406180c211b223ec097013e11f23ddc4a5098d1ee604880e88efb02c4193477b8eba000a2a2c54500051d9e20d873c875b1a2c1df431b875a106c18d441f84b6097420a4419883e106420a475984f21f14078442d85e610b2153c13d0e65033614882a6808f011c17b8737019a10c23abc41b04b6063439ec0030eae0fb239bc29d05551a2e246832a8d0f02dc0be87768d030eec23c467d8cfa11ba33fc57f08dd19f639e83308c5b0bcc1e245ef866e0ccc098808901c516762a1856704fd155e3bd83c482670ce419b880b087e04cc2ab45898a7a0a9a2b8c2ff063d15a62a4854d8afe000a266c29d0eb513261c683208787026425c431d8af2048a18cc77b04f90c4e179843082c70bcc1a383c6824705243ac40fd87520f9a062c3e70a9a143c19540c38186001c06240a9899a097a004c1230c1e002418e85cd01fa02a40b185ef0d0a110c347867f0482092433c87c10c5903f63228445088e1a3c34280fd086a10ec1ec83d307b61cdc2338449063d03f632284470d0a111434780090c1e048c07e816902de1624316841107ca00ac18a867d0116110207ec6450b3a0a2433f84470d0a1114347868d0c1e048c264862d082215a407e8243049a0dc41898391063219e41e185ee8ad3191433f84450d1e1a3418e85cd0c1e048c048847308ea15a434444c98c8a19fc307831d0b9a088c34681230122074412f84c90e2207ca2b4c5690cf10c760048123063a19142238685016a029c33e431d8012048c05980a50cf9058e0048123015a02f433e40098b3a0024347868b05121a340b1867e861f0d6c22541638c1e110c3428123088a191405b85cd0092106c0b18679047a18b420281d1085e0bec2ac83a10e4e02741f3829d0d0d058e20d84430d0a048c2228645016e173405d85ef0c1e02440ec822502761d2c34084fb0cbe12cc44b80c701d1002633f800908ea19e423986890d1a0bcc0b1868a83ef0d34112880082c7183c0ec841b08621564393875d0ece0fa4236865f030a09440f482088013058c342867f0d16111c322817907aa1a3400480110c1e048c124824b048217bc060867904ce07dc1f283fd061e1f34344430f86fa0bcc1a381430f7507de33f828f08961f3419d83590f71058e346812303ee0f5418780fd06260c7423083e502c6110207ec67f0d16119c21b858908360f8c18f833b06a20d6c34380fd06370a743fd430f8c8a19fc00480110c1e048c048846507be1df420883010c5a0c7c0b7835d06b6173405f86890ad2091433c41f78246078c0fb844b061e0c6c2b848018292076402482f301e612d425984a909f614ec218827d08d20f123f9c18f0836080c44a83e88b131a0c227844d0efa1f242c447378d060e3439b47ed827a03b2091c1230c1d1f9614e88928d03076420d882c83eb143c2a6412383ea1a14221868f088e1914120867902461a243468681104a1732340c1f50d0a111c32284430d1e1a043ecc2410cf11a060fa8685088e1914340865f111606040bc867d01ae1f0c41787548d031a2c346867b8432096439f412383ea1a14221868f08e6048c3e685cc824707d434284470c8a110c347860f049617bc124862d048219e433d8681013604ec112868b0d1a19fc1a5888d0fb205a40b8816b1116048c32f47c182760734446822510051eee1e3883308651ede231844a8e5f0d343f2453d894614f218bc22503b2097a0fac1f50c8a111434787b7051e19fc18b8301071a1cbc190833b06a21a2c34687b98d0e1a2417980fd10210c5e3db867f052a0a3c0fa8645088a1a3c341877d0b12113418b82ff06221a1c233847301fa1a24346834105e6204434543178d061edc14a858903ea1914222868f089a1df433f859d0e5e0a24346860f0f720dc418b839b0bde0f0c2d1867887871a24179821f03b2050c13f84ff0a7e0f1c1e1834107420ccc34347b990020c823dbc1f50c8a111434786830f761edc344877d0fda0f940b4868b0d1a183c33f880907320e6c2c485ef0f720c8c19d835d06a2173434382230092026414e87f30f811ee6179859d05fe0c0c3438341053a226431681d10f7122660bb817f057d20261928327086e200622484668fdb1edc341843b07a61cdc192477d8d06102c20785888d870a74361456b8e3206820fac1f50b3a15ac3bbc1f9100207940f188988ad7)) (q (ReplayFast.packedGroup 6 0x55436f8143070605f417382e9013a1b6c37386e303b201c42ec82250e960ee41a184f909fe19ac396853f1116116c1e380e50856225a0aac6e30dce054c34c81d90b560d6c35982250d0e17620a9c23d00d611d437584770dbe1b9c15c82bb056618d40e88405047e14641c1845b0aee12a4373874f0dc5054621783a90e1d01ae17281510d320a0433582590dce0acc15c82bb02a6146435585a905b601c403587cd0bb2055409d83cf06b61b1c0c586d68503054434c82b305720aec0a9851900e6194414086e703b20e7c2ec813b08960cec13f84fb0966132c42380490d8d0e7e225833b05660ae415d85190dce1f3439586df0dae1b1c0a1837d05e616741e3415382a60b9636f82e50ec61b6a172c6e702a21a640ec828100e6194417382e9013a1b5c225833b06b21b1c2ec8049104205242b1825908d219ac1cf862c82a7054434c828100e619443fb86db05ca053c2ec86c70dce054c024813503b2046446c857485cb0b9417483cf079a0d6c1cb86d708861baa0a9c1df0e4219aa0a8c1530bb213143fb86db02a219ac39086c6898b054c2ec81510cd601cc32886df098a1b9c36381530bb201cc328828105ce0ae415d82e90566027436b86b70ee1131636d888f091308bc004415182a2054c2ec415180e6194415c82bb0566054436f823f0a3204f415982b9057601cc328844b047e146437381510dbe0cec14082e705d21b1c02486b70dae027436d823d074e18d431681d1073f12242a1415180e60544328428180e6194440486df122a17641128699043a19ac0a8c6c7009211f436387f70db60d1437386e3098a1244140813502a10a0617282e9079a090411f839e82a311f436b82b905760acc0a88519013603ac06382810ea9245640487cd0dbd2026039865105ce0ba422587630db602741ac86d70d8e176411286990dce0ae415d82b3047a1b8c31a841b03a213ac3b8c23f0a31054e3e986db02a61b7c3b1c7630d8d1c8648086e280e70b9c1748073013a1c823b1c7630dcd01ce37386db00e61b7c363876391d21b8a039c0730d3211f4390c4470dad01ce37180730dce106c3b1408d843e1dc2039c7210cd601cc12882570012079c22286eb011a0594104464b8c9610c2390c6e30cf61b9a0a9c35f02a508b612c8500842305bc0f94205831e08120a9c153079d06560e68720821b2024195408d83ce114415c807300e208b411d810d011a00440ca82108ffb08543de43b982761ff20e2c1c50771227e48086d090271f1407447638ec6227a3efc7df0c8e086432145558e3a1d7440d8409902611ba158c2b10aaa10223e4c65b03b2182a209c17708261f22489c62103b21c02485c40d1215244634f86a3121f1a54486c8e90d4119f631086170c3e183431185c5074e0a74068867c9217104c00a47e78c42185c30f87e70c4521fe32d80030cb1207e40f86708f5f1ebc3054855888a1a923d6c09902761eb23f3c8e90c490b0613081fe856f0adc1604505871a0e644134127876e019c093803501f112ae0f1887e83df07bc2a84335860e0cd2026c36909560132280c50110dd115e23c844a857f0e0c0a183a706821d220e0c12f0412059c0e08270857b0a3415f82bd08ad11f623b830e83b705cc0b68480831707640248225069609f40ed84fb031e062c0c384b30a1a03cc078809f08fa0344213850505ee21520edc7e70341011e0ed80468e5f08943974717843e1c5a05cc85b017121e610e887890ef087443b44eb869613aa2e9c2e10ba510661718418819f00c4067401b8442006a250c2e109411c8e10c87228a430b842904883844a220a214c0070851240610e89008beb00cc2fa4909882218fa144c039051122562298894920f00ec144416582ca06520cdc1d903351f5e07887d703312416063813501f5153e2a784d10335240e06883430fd9124e24981fe9203063c36148ff853a0d14076887b095d23f632688e90ca91d2e112874a91f70a7443d48f384d6079c10444498eba11aa1bdc0e711da0dec22488a111e61eba47bc09d11ee0d9c1b048f786a20bfc04e8361063e0db41ed82990e2a1ce2479c4750c4623a430f85a50f491dfe46d877e915f110c38346ad888a1c1a224c60b06f723cc47b86ad044623b41a688eb089219442cb82f307761964144841b11d2195409980df115e10ec1ed833306c20e841b38751063e0dec32948af85e623ec17f88ae91f7165c1dd844106660d840f483a106ce0af43a8837b0ca623e614c831e91ef088c2cb88ed11d60eec21b88f30892196414488e90caa0ccc1b6836091e71ab411188f311d923d618985590e4e0fa2479c65911d219542d288ae8d5b088c112864711da1e1c32e865911d219542d286ad0ca523c6393826904111ab620d834d11e213ac35648f183a2090c31448ef8f62189a476c61704461932475c8eb0c86087430548eb842e088c30648e988360312473c4450c8d23961d382a7053a1a2a471c525065504ae095827091c30bd41e2448d891a0cc2266c3a7099a1e9a46fc3a7065504be106812f04110fd620b81ab07e91dd61a682f30ee92376396837108b5236e01b803904191dd609e8383078e1dd422d48d982d207e246bc23b0bd522ee45d865291ab111c37748d384b6109423648d1888a1722467c4430df923362218676919708d4004884904ae) (ReplayFast.packedGroup 6 0x111c3cc415982c20d64125825902b21bb436487e50de1066e223862882b309640ac84470c9a1f9432c41618cda233412588b90cd9054e30b861f099a188a099c18102f2144a092c1810aa1040612c82570cbd00e601b803900da01bc28382bb04e101a62bd83a8805b208431e4025804a115c016869f004a1c0403482350d121bfc38d8581094e1bfc20d86cd120e04cc1e886f680d300b434f865700d21bdc3668621043e1c040ec86ff08360a74417868903ce08e431d816f011a094410481850336201c1f64069804a20a2016c025089600b423c4035853a0d04195402d804a054c01685a90ef900b612581df11b602dc3db823503f20c9c190802d06060a2c0b0812f041209c40928069006a040219ec33d0ed516a60128153046a00241258257120e04cc3f385a90f060e9c3d385830a1e14fc3b681430ed60f1437982f30d911db63b688de8f07095c37c86fb0bfe1c6c0ec81430f05054e0a980250efb241c48881330d39054e433872b08f2219c0a980250efa1f9a0a9c02510ce1df40a9859d87f619621dec6f9105e1bea0a9c21f0e5616740a9800904ae1e9c2c28567107e1c5c43488390c7d054e1d3821f04760ef41a088930e0a054c301489391d216ec35e86e502821812447c6030c0a23a42fb459d843e1be437d86cb03b220bc20d80090b3a15942b3827f028608ec2ff4867804a20a42b4844b077a0fec22386f3109723a4376482f83b21aca414c9070267037409948218c7218cc474863e901302440f94469871a11a23f7c1a502cd04fe4258644826f072c09b8279027e09fa3f0c83f0c711f0e1d387488efb03743b84141868205023b8c9070e811d6e1d288668e67111c2a04699888e14ca0acc4470ca90496092815904e115a632c81bf888e1bc20a0c3a7053a1d6c1d3829d0656050c1d3852d0a4a159c29b827902720ddc0a082c704b610542108890821b093c06b8768804b00941ac80f592221a72012c1bf004a1c0c1ae88a8804b043411a800904ae06fc37f83590dee1b3414e802501ea1f0c0c283eb0ad21c02012c88b030205e42b080d70eaa1f0c0e18024837f043419d81bf0c460d641ae861f0c2e0e9c14e832b0e7615fc4248009046a23ba0dfc10d06760d641ae8771037e1b2437883a7053a1df437a86990e6617f23bec24b049217f431b8143039a232a3b8c33b0ee21df41d387e108861c1c3698607053a050c1be852711bd1f8611980091092110c2c187070da6143c14e88de8efb1dc41ac88ce8ee30cec12582350012095c3b883a71092160c28788df0eda1de60a188b28ee308d4004825704960d6419d85b10d621be436585ff02860df43a482490c72073413d84f709fe1d7429f88d308da0f1c21085d28e67050c345c68b0e651a661d3823300121d6c424410d821a191c1ae878e821b043434c86568edf1c0448986b2821b043432c835907f723f432d410d821a0fea3b4c1e7057620bc10543fb86ba1e5a086c10d043e0fea086c10d07f70d743d2410d86760fec223866b02860d641ae81bf0de21b2414e810d0c6e08e43b48008821b0e9c0a181cd021a09fa335c35d0bf90fee1ac8447037e08ec004835d0cd506fe1ae86ec82cb06fc0b241b183620fea3b6c6030ec70a742fb4331806200cc198474f839a18ea390c1cd04fd00960ef820b046a009413846eb8462121613b8279039a050c2f44025804a07e20a0c14111c104fe0eb8104826f04dc09f84848273097409c46e78eba1e9c35840f78dfa2124347402580ce049407b802500691b8e3f087ef0a851b7e363869a8db70afc37a46d788861b4a363c4430d49054e0a181d902a51aae22287028d330d7446a46838886189a335c8490b0a159c38b8651888e1bca256c25707e3069c43442cd839a0b32090c12107e102ee05d84ac8c9702b405e828c8c6b1a74112861e8bb30e6423dc00b002a176214cc29908f5186e14c817f82fe0f922ecc0130aa516ae1cd877c82b301a40ac45a98b520cf41a386ca8b531bb41a086c88b3b0764189457588160f921a7c5ef06450a861a78571052b0a6414a82a100260054143456387aa11022abc089017d146601b803b066d141e01b8039041d10ae147842a898b031c0c28251041d121e14782ac88d30e642d742cf859e213a215c371064d0f3e36783450df10ee60a4855704f10c4621d831107c90ea619383df08cd038e071833280d701ac485428580d6224a099c06b0265002e035800a802701ac009401580d6005203ac06b00e9062e0c58284873f022c0f68550865b05bc31e42e992121c22173c6f9104a1bc2163c3c1058e0f12172c39b071a0e6428c42db84ae09e215dc1e704190ae623987f68567192c13e428188e6112a0c5c4870a0d01ae035861a80e70a74195406b80d601cc32841558292076411181538b3a18b2038c341065901ae03586e705720aec15981530d32076437180710dd6092c23982350a321b7c34181430ec901c637386e302a61a640ec806b0b560ae415d82b300e208cc11885190c6a10140aa874b0bb2039436b838508b61db42bb40e5816e03920aac76f0dcd01c622c86e70dc6054c34c81d900d616ac34184430dae01c412780bb01ca20a42ec40e586ba1ddc3bc817903020c0c145407188861b5c2d5807106ba1a1a038c2b305720aec123851902a61a6434184430dae)))) (q (q (q (ReplayFast.packedGroup 6 0x2427687b3120a09e207bc0250106096417f80f705fe146433288690bd61a1c2f440d381ca112a041c6770c8617b40a1838301060404118862b039a09fc27c872d08b6101433a4083828602dc2cd827909ee1d743bb881f08de04941d0833480ff017405c8153004a01fc12c808301a6046e1f584f681f31ef437c40d382a6017401280b900fe0964041810f0cca03e4004825504ee04e40eb8141048e096432a85950c9e04fc1d3849d0b0a0cf425d84d309da13cc0c387b3045208ac069811a8283096422b863c81f308cc11b8628810700940a980b900ba01fc12c82ff0a32018c04180f782c613da041c2590f9209da03fc59b0c8608cc0808063103e16142b386650d0e18aa031c0e50b4901760138025117e0964012802700ba22fc05c815300c613dc1f982ff06c9018e434879c80bb009c01280f900fe009c01288bf00ba0fcc27b405d821e199422285bf0dd21bf402e83a7001203dc19e825505b609dc09c8585030e065c0a584e109da13cc0f9836900c6206c114822b010612fc26a811b82160abc0d7405d846e017203fc027004a01fc07cc259117d01fe05c815305fe009c01288bf00fe08dc004836509ee1c5c066c4450e1101fe0ac805d8cca111432040278172054c01281410c1a096401382130c160efc11a861f001221242c285670496179c0a1827b10a2074c3124027804a050430680b902a6033430f860d04b2009c1e885e6804f183412c80b10b560e6c11d8009109216142b384ed09e60b6c40d822b026a031c08180f90236009c03f824d05aa0172066c25905fe1ea406685e682b30d9427b4141804a05640a082190fbe19bc11a80090202092c42485ed0b0a050c2b3827b03b219d20a0c159004a05040f78009020210242318485099a0fc440e44cd84921952242c4570df221241f885850bd2159c41f44638012092c09f85850ace20fc2834457831e1ef419e871d074e13dc3f044098cde190c1f888c483df08d432a864304b208ec3a3839e828305640a0825903de002420483f309ee21a438b86048813002412c83f309ee199438b824d0c7d07be12c823b07e613dc0f743f384b20fae38e875d0f7a1e9c37c414182b200941f58101047617b4339866f0cd2198c2cc81410ccd0fae1f9862b07d609342f643eb87d621a21f9c66507d713dc3ae881e82b302e40a98025077e1f7c0ac43bf816e112c2318824873f21a42f541ef847212120acc0b902a61ea417f802502b209640f7836509ee21a4301436584b215520f7c259031e1ef427484e7094e15fc23783a1013a0a6c1f541598f5217b40f7810102b213dc3ae846f07420c2e483809c83df114417f829903de141441280a7073e158c2a841ef88a20f4c2b981ef03bb07b43a941638e3a1d74204820082b3040443440cd828609e42aa84f6817302e436f80b9004a198406682610cf21a6c11a8790819b02e434d86c701721a6c30880250cc2054c0ac80cd0c8e1a8c0b183a70d3a08d433c86a10742063c20d83650006081c2c080c7094e0ce414d83ec82c70df423785830a7e1a541a383be82b302e406686150c8d03363c780b9804a0564306861d0616111c30586830c3a0df40a1858f0c26189422b83a507560e9c11a80090c2e09641a382f302c614dc2a1853b09de1d742b3850d0452000c236885904f60fcc0ee80b90bea033222bc61d04b21de41a386168617056430e868302b2179c185824b0c150c2e3d2815988ae050c2668259043205642d4830b04f116a610c825908861c1c39f870882b3056410c825910d20c2e27b871d0615056622381590e0a050c12c821906fa076413e84ff0a7e058c3674159843209640c7873f0cb608d4004815910d1133622b80250cda23340a184470c8619d40ec82350202208c13d4457899a115c10c82590c0a1cfc301445782a616a422b433d867a0b022d4c4cd0b5208ec00486f30432221c37845a9899a054c2d4844704760e9c32f824b0ca9197e00482190742197c38e84f7107e15ea32fc21900121ecc0638907067116a6266821904b208ec004846f0b0a159c41f84470af7092c283c24d0c5103ee05780fa899b009433685ed004a233412588b88753063c160433d89ce19fa03dc07b078d054e1ae81528633076418c862c82a700940a986710c421a7c37788d50cae110c38181618dfe063c10c8259046a0924344863b0cca056638f82c082a70cec01281530cc218441ac869d0d2a1a840c7829d11be07d41f5415382a60cec01281590c1a18742f3825906fa050c1ac87c30c3d05660a9833b004a0d640ac8161114a096419e86ed0db61b2219ec14306fa110c3e186fc82c319ac221860682b30d6419d8159043219b42f6866f0cce0e9c19e85370a4a237c14e867282b30d6419d815902c20964080866d088e08d4321416182c20ea437683d18e8e21a21d4c14306fa1d241d386f90e7e1bea0b0c1430cda22d4337415986b217b42ff85f704b21f94301415386ba054a092c1790249054e0a988ab11aa092c32b4153804a056410981530d36191c12586c682a700940ac83590676054c3ef82190cda092c466415986b20cec01281590c22054e306825902a5056601281590d361b1c01281590f1e092c323415986b2058412c81590f36229c1d487a70b0a159c33282470c6d0ea636b8259114e110c3f287068657) (ReplayFast.packedGroup 6 0x1d6c03d886f09ee1d7413284fb099613bc38e86c10c0e19dc04f82470f66190411580c910f21aea000c34900f2110c027816904e60094184888b012221bc0ca816306e2000408c815680a301e42218273004a179402885cb0492092c2e385c3039a050c39185e080a309cc01285d1088617942c3812700ba002403c804f02d2222c124824b029602442e385c309ee13e40a1837d0eba0424261811700a2015408d85e2824f110c139802506120894090c1530bc901762218273004a017202cc23300b101e61398025088601e2075c53f10b901e612b800900bb08d411985e500b309b43034057824e1722027c27306120164221862704e60094184805902661e6422180570bca017400480530c0e01e41b9837902420024075834902921ba436085bf0cca073402784fb0cee12cc265851b00921b4a03cc2730612016422180250bca04cc3cc805700ba0024029860701d61b4c02480790243091c3204079869205243608665039a13ec27f84b3099614fc28d80790ced01761398309026601643cc8443004a179402b80eb00ba08cc30340eb84ae1a3c0f0825104b219dc10481850416031c1a481490da601243eb81cd0462190202bc5e5044a189a026c1df11b607e40c08179057a037c2fd830701d61d52018c0310099013e0e6866509ee13e427d871d09de135c25987b3024200fc0278056813f075c0cb403f813e00fa03cc34902c205241e3875b04fa13dc27d871d0eba132c03c809f032e010c0d1407989f612cc27c852309ee1d740a48349032a01e2093c37b0cb5016609f8059024e04ac4648159044a18820acc621013604ec0ac81cd02bf09d427d84b30fa21b320acc2490c7504ae093805904961802093c059027e0d240a48249046a002412b810b01360df43a482e1074a014c112804b8c12012c312405386fa026c12b80528217092c03d82250bcd01ee125858b0be617e442f82350012095c0a4834904f213dc27f871d09de1d7429f826508da1d6c09385ed0f660b040648229045606f40af81ab021612f425f84c109020da4392809f00f5049e11a800904ae09e427d84cb0966217c12585e7039a146c02485f681d7023c0e1812a80bb0df404d805382920d240d4404b869205241be815903a6017413d84f709f213ec27f875d0986148c259853f10b2045c186812700a60144141811b009600c407541a990d201ec0b1c4ff0a7e05241a4815902c5065e0138876832b05241e581d70f8d01ee27d84ff096614fc03d80f2830f06b424f416386920f1c3ad84f709f213ec3ae8523096601e20b0c14902b101e61a48865004e03cc1868861050601e208ac27f0e62045203cc2a502360582027c1bb0372013c03c81ab035221cc079416185fa147c28e8503110a126a02cc13300b2182a0acc3ab0e91016609f81330cae196c41a864c803b026c11284b10966130c29184fb022e0c3413f82790396220c00e82cb039a01620a9c5c5046a23242ef8459049609240ab85c30b8e00040a1837d039a1edc13d833b09fe14fc1e385d505e6178a09fc025027e178a0a5c24904ee07342e3413f804a04cc2e485df119204fc1be824b0b8504fe01285df027e0d1c2ea41418cf6178209fc133004a177c2e4824b0492170c2e3814300ba175209cc257026f08d42e6413382661e3a08dc46d023611ba099c1330f2d00fe01f80f28267111c37984470dde00942ed814903e222ec099800905b613dc3ae871b0de104ce0f888bb047208ec31b88c10bfa1eb40b7861c822313fc29f84f70eba0b1c08883c0824f0de417883c682370eac20c411182220e1c298848308de11b41d5842306d104461d2846e81ef0f4c2ba40f58602132205cc88f0bfd029e33a866f11d2199a02ec1d30dc5009e17182e108e100960128153004e19c4310869f0b6e017405386570dfe02e4343863a8173063c0ca40a7804e1aac013869f0c42009433886ff043209642da86b50dba063c3de84e50e3a1c4427884f70cca18ec126860104721a2424981370456041c08881db03e5017601386ef116e009c34f8621004a19c402e81610cad017646a8027804e02e40a9805d014e191a069c5830a1e00d2053c5a101a50176013805d10a9020e4128907013a0cdc09887fa80c71a5447486a280bb009c07a80b9004e0094330815305fe020c130867900ba029c05a80f70a95017617f8825071a0e642d7805d05fe0a64031854a81ef0f540ee4083804e1844012815301720efc3ef86610d421cfc351406381b2049c19a405d87ae0772013c0b900ba009401382130c16183412c815300c6187c1d387a70b06143c31180350c2d01fe21f8303026607e2031c2ff0a32018a013c02500ba183412c80b902a6009c2f3886909ee1c743ae82010f4e11bc063861f00e30e843a24027804a01743068259004e02e40a980710c3e1e9c2c2856709da1ebc11980090f6609e4063813501f501c6313815305fe146403184450c15017601380b902a6009402e82190fbe19dc05b80710bda050c03f866f074e19cc3338341053a1a2a03fc2ff104a0c8c15b82d1120e209c1b3809c80e300942cd823300c60404337881f0b0a160c2b3850f00e2091c3154071874e08cc08081cd04f604d407d80c700e2199a02ec0270172054c012805d00fe020c12c80f70236096443485eb0bfe02dc3d386eb0b0a)) (q (ReplayFast.packedGroup 6 0x8240f3864481cb106c39385490ab215fc2178431092e0ffc20182f70941037e21d8437046e04a203fc05f00fe09cc012809b0f2d01fe01e80010ca501e61af802480bf00f42e285c911a2179408585e300f2177c2f0821f03b2106c41785cd00be15942b3827f028608ec2e14079843e00042ed84730722178c2f0882f0b9a079c228846707b2103c205873908f5015617f873501be0f2441288f9046e02fa01ec0e500f209cc093803d00aa009404d862680ab18941ae80550c46151405b859100fe1a1c190860906e2027e202845a80ab0964306403d81ca01e4139803d004a026c027403d81ca049c05b835d00f200f433985b9013e1c1412c87770d0e07640c081790c7a09dc295840509f2237424a403d81ca049c05b835d00f2040409280550cea00f431f85bd0d0d00f60c781cd02c209dc34684f709f6078438e84cb03f208140b480c7007a0662092c67b03b2166c0ad86871161040605b810104b2078433a81f903b2106c118862b080a0494217849511ba156a093c00100f21874378866d0cf61bca072c0790216171203cc1df11b60004072807901761872072c0790b8902ce47485dc80f302cc139807901af026c0124079800201e405981df11b61bd405dc0e50e5502ce00080790bb617942f085e3014a177c0ec80d7016602ec2e181430eca04da06bc3510167177447485d4814b0d6c1404079814a09cc01280a500f200040ef88db0f9a039437840a58bc201e6059827302c6009422c81df000202940fc817902fa060403c816b0bd213d431b835d072502ce087816308b2077c000827311b602940fc817902fa0604127876901ae0a34143853306ba15b2052c273004a077c05b80b3014a14cc379816b0c6e05e41ea82310d92241c0a28685030a064c12b8767053a1bb43e5812704e1058e00081630bb505ae0e6806082c7077c13985e30836076403085c702fa08c444585cd017a02b412b80030aa616041ea8145094e09a2030c41b080a10bc030855904a223c20b0c7f1107d037637e80dd0bc9057e11c813b0e9621f413f4159844a08843054155869a05520abc21f0599054e11087ac829f10041fa414b8686200a0a2c1e903810506130833c811b0734046413f843e1c8209cc8890c1904ae1ea8412824f0d5c1da412183be12aa06ac49b0a3a106c02e842f08620b2406a40458c3e19ec337403f88861902000c001007e011442b82350012189431188530d65046e32d867b0cb1046631f882f0c7900062238001008a00fc086864d0cb61f2432c86b30932235c004410d821a1b3c36881d90d66231a086c24b046a002408681178c0a20bc3014115873a1932086c88d00a31f1441e4001888e000402280510136042e2f181410b950146000804508e61f342e4813900a104260c2854f07d900761a5801c81f712cc2658846803b04ec1c2801d111903a6118860880b301240d04043828a220c02184fb0966132c41580e8808b01142218627009f1c24383867b0ced011634188af008a013c01f81d90d66002422180590ec1032611882330bd1013e027832a80f3005c03c810c809f013c1ce407b83b20d8a027c04f0d05015e221855e809f00fc0ef87a308861c24383882f009e094403d403f807e0894110860b007e0894312803f044a0004139821b0c1a032414084730fee18d419d861703be188c14e805704a203ec10680c7065e1cec2a640fb84a206143b340c9815e00fa02bc1df0eaa0824063818500ad02be1128682812f081c322404588861c2201fc03f008a00041af82810886025a04fc6730432188a04bc627043219da02ac67504321892022c0450b9500fe01f800100aa0d7c140844300a500fe02a803f012d026e23987cc812f0004221808586be0a04383403f800201541af828103be00fc22187090da601ee20d800106be0a040018581094e017437e82690f7d01e61af814f015e03ec44580d702f2060400b4073867e01ca02ac7ab007e110c2f280518bc2178c00084730fee177414085d5053a0cec0ef8051041a031c1978529094e0172028c41b053a061439e403f888600fc02a805080bb0a740c840578836012a02ac00106be0a04029c65d043e189a028c2731142172201fc259088600fc08082350ced00fe221825704a200fc027c1df00121d5411a8209018e03740c286fd0e121c1c20d86d300970cfc14e832f03ea0fb201fc5cd046a1792018c60f0466179a000c0010c42000413980250bbe0c240998657044a00c401f863b039a110c381824b0c02210404d815e807f092445b403184e6000418481330cae095c3448235116d00061398309026600043058273004a0c24099804f0002110c32e803100ae17241a481490c92165401f85eb0af608ec0b8816b10de002427b84fb09fe13bc3ae84b30a7e09943ad804b113a1932025c09708fe08aa01fc349021e026c1be839f032a058a018c0570b92182c12b864504ba096c12c83490292193c3248595047608e42f5862901360df400e8171039a05ac08a83cb01da021406780308003110c02e8009000200fc13980250b8a189c029807a807f000402e80790886013c0b4803f0c4e0d2410d860d02161de41d2800905c2222c0488249009500fe2218273004a0c24090400180ba002403c8443024e01440a4834900a6000443784fb09fe12cc29f8865007e) (ReplayFast.packedGroup 6 0x3c622286288193095c06f886f0a0213dc1d3871d01f219ba042c0850c2e188430f8149074e21242c1853f0c5a1892042c22504ae1114064814910de140427d83a709661b2c32a88a3009202443ac888b018e05a404240c9844a1dbc37f403186a200c419d80e7019219f401880c906a2040406f807f06a200c406f80c901d3040433786f90fe221ba06fc6cd0dee19c448086fe81930cec1a880c581d6096412e825b0c1a199c33185990cde19c40248149006619ca02ec455052900ce1d3829d0252042406282ef05ea2042018c445044e0d44019805d021e00c411980af00fe195202ec03306a20cec4208051015e179c2ff822500fd0146028827909ee13e427d84ff0e5a12cc265853f10ca032402e862081931d74236846f07061b9c3d3845b078e1be436583ef11a6174a02ec6cd0cae0124118874f0a35014613982250c6a185c15f862080670cec1a880eb00a2043c057814904661654324864d0c16195432c8049074e0a7406281290212108417780328063043c112803102b1014612883510676015405785eb0bce032411281cd00a1015612881e700aa01741c180df0c2e187c472862281bf210412d825d04a203ac02881d7039a037c2ca86490c9a195432c83a7053a0eb4062812905de204206fc75504620e74063863d0c72012407883a7053a018647184ae80a32104028827f018e13dc3aa85250c9a195432c83a70069017632b86210eaa08c4063863b039a014202ac273044a18d410586170c42188c1d3829d018e12341534051844a21044028049022900e62228038808b0bfc1d98573054100e600e803d008a002401c80550c16014432c405582020154312862304ae000c359858503a6159c304883d048e179a02ac10104ae0d6c48380510ce61c140ec87b509ee1c743d987f5018e1d0437c4051820220bc48381010cea1b440c78901028206541de4039808a002401e803902b2182c422865a8073002412b801d04e6077c01c86230c4a018420d800302fa1e142c080bd015a129c28983d504d2051201cc90704e600e40ef800904ae007401e822500aa0464123817d0f0a045c05e80ad0fba0af427d83d5099605140c280510d9e1c1402481d90341014612b803d044a1f7427b875d105e11bc36883a10092027402883450df50156112890704ae073441f819709ee13ec368875d0966132c024846f108e0e841a2809d0779011600e803d00aa0114305811b0c85011608080450c4a188c306841b04b211b42c285670f6a074c074404582020d6c02286d10e0a19d40c782590d861bec17f80df103204ec3c04045808a0174118863c80bb19ec118862a808b07640808405008a1b3c37086b90ce609643da84f709f613f438e84cb0952145c21982f710ed011620281d9120e19ec20d82fb0cce10bc1d08559013a1c9c02e8044820309cc10d813880ab007401e816102c6182c3e4864d06b6196c02481e701ce0c3c483865900f605ac12881010c52082c0c280c700aa068432a84c7068a23ea0b1c03d02c2079c11880610326061415d8209018e09440cb86d102c618fc024813b0cca07343f484fb02d212cc3dc888a832f241c0ec807b04ee1b3c27b84fb00921d7407d846f079e06561d0809c80c3018431241938462079c01e819300921b3c368816b0c65064e118819302c618fc09d81cd0ad609fa0c9c1e703b2068426584fb0e9603240b582330c0505860f3822502b2189411880618c4618240e98060815f195c1198600803b00f400e800904ae02bc00081610c3900763cb801d015e110c30e844302c31bcc03d86f0803b094412c801d000219b200ec0af0f62058409d801d02d2000436486530de601243aa888b0e96031c048881282c7196c119860482c3000432982330bf900760b086f30dca1b442dd801c82c300040ec874b0d921c6412f40af844a02bc30e40f581ea0c82075c85b0dba160c0a480ea80670bd420f402f806600bc155414b84b6088406788fe826f219441d8330826b088409d80990f1609e2095c7c701e1048e0ec858d0fc6048a094c3a306ea149a084c3c50a7a0aaa07ac31f11f202ac14340e58c42187c30683a7043608b206fc65b0f821812029c6b10cc6014c35a408583be1d541068251030a09e438c819e80ff0e9c280405f869a0d1437b405384b203440a54051807a04ec44582310122002402880f2807b01fc01e805f00a603941398025088a0212029c05f00fe09cc0128053016b11cc395408d811a183431282590ef613dc13c870b026a18242088713089a113c167408d811a19d436886fb04b2063c3fe829d1015023620d81d90cf620bc004823908a220cc38983fd081e102c21788270aca03d4270880880a700f402f807f01ca09cc03c812900a6189c04686770cf61c22046c5c104e6009448386d30e1220b420d81d90dfa1acc14e800903ce023432080b507120e3c44a80df10e102360b7808d04a204241044129807a017c03f844501c9037e2b9840d0606226418840b5892a079c09280b5024e0bac0e283f901be082a05ac49503ce0494093843b016a10340d840b586020a5419380b5051604ac00a4127863e0f6c2204125886e114c22a810b852a0c7a072c65904e60094072809b0cb90396305865b0c92165420d81d90cf6190c483864d105a195414e875701ca0f9a080c25104ae))) (q (q (ReplayFast.packedGroup 6 0x7606c801c81cb0bfc1a98320808b0d34024804481bf101435740d981b21bfc06f86f108fa034a06cc0d90de2037e0698241115d036606c824101a5036638385b900361a8411f823d0c0618f406c80bb0bc1036638284050eea1b3a06ac14304fd034e00d86a080d701ac43a40c9827a0112062c30701b20cda05fc383013d008e01180fe815f11d439540ab921a1a7204dc41b01fa10ba03ec07d072211cc0188467081e102c1ef84650a2216ba03ec09b0d2a009434f86a30d42241c474807c81371a7c34a86a30d42241c47480850d3902561dd84790d4204cc2d2869d11d21a52046c0991205022e38e820280ff2224308405d88a6017203ec8010d3901c606b80710d4901ee012844301361a92038c5a1088602ec34d406989e613b40ff8229030a1fba030c1b70861017e1c685d880ab105c1f34051886a10dc226886d08d2103c192805107c9014e239813280a301443518611009e191c014809102d2035c2e788a103e61a5426f84dd096e123c02985f1017e12e4045869f00be0d6c1c8803080a700a40b480b10156173c2a5825f02ee099a028c6a511ce013e01480ad02f2152a021c3510ae100f600d84750c5d00e6218843307de0ac2013c36d0545008628482a8803f0d0c3a6401d888a196200dc01d007a039c00f801b0002008430e401b803e007400d803d01ce008615c807f06a202ba00dc03d003a007c15c82250036015400086f30dde076417981490566106c378401f8036007401e80390012007c3f38001014a187200fc01f004e014411280430042193436586cd034e1c5a021c6fb009e1c02010c22500861c5c010882f09ee1d743d386fe804f007c2398225004e0d6c1c880310e260ff42088061105e014c367406188e60d6c1c880310e26102c4358301009b0f7c18f4031886e1134227810a804f000441b401f809a08940188061003e009c36540618df61c04256824b0c09007e02680510496007a018c05100620152026c225021a029441b4039807208d40ac823b0bce188c312825302bd00e611a804d0072193411d823900c100e603480510072196c37d8701074e01c40b7807a80e31b942dd86bd06121164038807b847218fa038c149044a04fc1dc813505ea044201cc06900a2089402180390476210201cc1d9009208943f4816f007100860ec8049044a1ac42d886f702920bcc091872f03ee1fa41598021012a05b420d818a80d31144239823b0e2608e4034864d00c317dc030863280d30ff422c80530cb61814174806182de04d2029c22503b209dc27d84fd099612a418b842f08360cb432c404f8af22122013c1d9014a1b3418e8848803f0124112884100c21fa413e812b09ee13ec27f875d0966132c29f802701e6146c0d0801f00a6013c40f86bf01a20bdc03e86f70bfe044c1e3406183b2244c37d84ad0c09013e31286fb0cea1814024834501a204ec27187b28063013c000861d0dda1bbc112803080ab0004364404f80021bca022c09909b5010e32a865700630e9c0a48318803700f400e82570012039c00d88c9009a00c415c807e80630d4422881e7120e01541c88044803700f400e825700120964464804d009e006c30686670cde00c433883a702aa19d2018c03d003a095c00488c900360964026804f006211cc1ad808d0ce5006e12c88c9009a013c018845101ce079c11d805f108201440f387e700361b4437d87050c0a1c0402483a7053a026403080f280371f9c420805104b609440ec80690d8a1a9c36585f70132054c3a5801b008605b427d80cf096603b2034c1d900a201244318069017202640fb406983b2210437b86b50c021bfc04c81530836011c00d816d0295017e239835b07221c4c207840b07b201a439c8284809f114432181e7009e167432b404f88e60d6c1c88713109a0c04093404d80021874329823b047217f431b813b0132055a01cc239005a18ea018c8c902b1007600e8031007a039c3138039009e002402f82570da601241128703069a052413982790eb213dc27d80c70eba12cc4518091009a1974099846f06a201c2027c0e7009e017e000807f0de9013e00086f506a2015201cc01d00621c0c019c7070dfa1b4c474870880630074313804f003a000437a835b007a1c24421800903ce00c448382ff076600cc1c78871112a15ca019c125008900c636986fd068a1c240248225077600c432e803300f61c1a019c3450e12076402482250b7e1b04374825d04b61c1c20d8047020a00cc18b815d02e6076c067809511f612bc0774033898e132c393855d01a900c60ec8225046603ec30384fb0e95007601c801d007a039c01880330012017c03f80c880bf017c057c907010b0bfc28c88f680bf0144042403381ce00cc02f807f920e200202fc03300a2039c02f867d01be040403f805101ce017c33e80e901bd017e02880c4806700cc02ac2ff0a32079c48380830e8202741b0808906ce11542b888f908820f5414340338fce1114019405180be01543664033815e052402a803300a2039407c83a70f4e1934069865880ab017c1a186ca8067096c12e80af02920894075805501ca0e9c09b80f90c92193432c8049006503e611980b881cb195411985fe80ab043c02a40af8d9a195c057805f046604ec02a8050806300e400e803d06760d440188009010a032608080c901c9) (ReplayFast.packedGroup 6 0x420a40118002109a003c0070022060a018c261031e087440b402987c2004a00ac47500a5004e009801b0016007400a80a30d350056223801388a2002400d800b089e113421b8439086a116401480310f0e213429a86470c1609141f2801d051e0a5c32682430cb618a40e880130fa6112c47e80148027190c305818f0b92030c47580590026131a018c24108a2002400d800b0d36184433086a300f6173c00e8889110d00a6014801b0016113c22684351116117c120824b08520f9406b85af052e0302014c01b0016113c21a84590f0e194c42686470c1609141f2801d089617ac147865b0c9a090c20d862903a200541fd84eb06b2172200ac33b01f602942e4865500920a7415485090e4e0642009c4ef0e3a1ecc13082c1018e08ac1148185020606940b3808f0075002e227844d086a0a54245800b07321134227829500360074018804300a2017c12083fa8017113422782950016004c00a801b0a96017c12085348017113c22684370052002c1cc83248193006c2d7405f81d611342278295003a00c402f80c90c4a213c47483990086187a075c44d089e0a5421a81f101d603b41f2816908ea007401886d10e561754476841b013207cc26c875d0b4a224436540ed889a113c2078013002a002c16140eb848a17da064c031089a113c14a8435048603241728043048a02e2064c34d0092088c08780c9096a05a40b784a907ca18fc1fe842c806303f40798030814703ac073861d0de6091436485fd014602a412186368153088c0e8816f01520842075c05f0bb611d4072c7d30de61b2422580b78dda23a407d405f889e113414a84750e56178c02f85d50062010c05980f2816b006c3174095883a0724218400181de1ba405a80010bae03ac36280950db20d040768618800303ac36280950db20d04000864f05c20b7c16e835d016e203c21583ac812b1b14000864f01d602541a68116812b0d4417f86c50002193c07582df05ba025405b80e506460dc41478589110102562eb86190d8a012436282df05ba02541554117800a175a08ac0f30895044e07a844a81df0004327824101dd044607d844a808b088c022410f84460f0a046c217011904361dd83b6804b0f34012410b87160092084c3c9004904161ca802481ff0e5c01240fd8722009207dc35f004903e623b802481eb0d5401240f386b60092074c4730049025617082e3012902d622186d4812b11242844001888a1ba407486c50002175c1a68345004a0ae436c4001812a1b1407486e9016a1b5419f86d90ff2000204ac6c501d21ba40128095068e0d0436a85a50db103be00d869681d303a422386d48003000434b40ed85c20b7c16e8049101a0aaa074c0e901d7009400d847d0d2d03a607480eb0a6d03a607486e881d71d7442d40e990ba0eec04a80e90bf204f439585d6812b11d404a40e98776091404ac01b0129038e177837f078d025601286a301c60252028c44f089a0a5402840e3804a04cc351807d06a20366487869c80d3098403440bb868a1cda012c0bb004a195a05dc4450175035620281d102b5009605d80251151034e10e83a8804b009437b801b0d3e0074366829d047a18ec05d86210e020744202809a804b241c01240bb8176006c34f40bb8e061fac46a870300361a7c3ed82430c761cac2ef862101761b34024816f048a1804380809903a21ffc10840bb84461cac2ef40a58c8e1fe432b40858f9e14f42c6402586a20bfc04280250bde001600280ba8113001407a4083800a192a03ac005057901be002871480db00143bb4065800a0a3202bc005051500ee00282b4806f001403a40178756047c1e0400f81321fb2006c0e3066d0016007800d000a0b0c007800d000a005c02b8005001e003401b852f010603542b04037807600dc1a8874080af02940078005001a0194037806d0f121ccc0078005001a090402b4083801e0014006808306aa0d7c29782c30aa602242894083801e001400680d301050356474801c8113022448085b881a711dc22540b180922052048c147078d02260488089014a003c002800d08ea11f42d285610b66169c2de88e90b7102260448597001e00340028698814b003c0068005010502462e08089088a165a044c59b000a048446d40838036152a02ac055094100e62f186250df6227c33a401d81b21964356801d0dfe022405286f0803b007404880d4804b0bfc041401d81b2196435680d90cb200742f083bb004a1cac0df401d80720074301813d01b2196404c83710e0a1b3c3e7854309222274311401d803a1c1c01c80d9073615a201cc039003a1c1a01cc0d90cb202442f080390112006c35082450c06026436782e701a602c2048c0890de20eec06c865901221caa069c6cf00720d1c1a082e68073036401c8568811303642238658807300e404485e1069a1b3a044c0890776036432c8091804a1ab2044c0390676112a01cc3bb01b2196401c86f906a20bfc47c84450e0e00c44838337011214ac1ea844103d217bc395802588ea009201cc6cf012200e40588603003a1c1c12280d281ab178438280d906f502c62f0813d0e0a03641d3862d0a8612441bd84b90c4500e638282f30122036432c86e10d7202c4301862301d21a8410f81d9028603540ab84fd09fe1114254853f0e1a0e0401c40e981b2196422280af0e0d)) (q (ReplayFast.packedGroup 6 0x6c2f880b900cd013600d85f0808b106c0a8402d82de04f4022400d8192006c006804d0d350036060809701be032402b801b005a003406785f0801b011c00486a30d4a01c41c1813d009e077c03586610e861a741a8800d053618440428694809f013c0fc4057803600b406780c90d4a17c430883d507061a8c023813d0d2a0d3402487cf0eea0bcc29d80a50a1a121a027c0bd015a01d2016c02d089603cc016805300360324026c0c10d8d00fe4438008805b00b406f8008805b006c02e80f901d21a9402786610886077c07c8089006200b405680bd009a00fc032404f81d203e4352805d011207ec130806b088600c405680bd009e152c0f183d500d2161402b405d812e03e400d808900da03a435281f9087e0174456406d80da025c445406d81f2006c035c07f008d0176079832102120c2c07c888b0036011c34e866104c21fd4273857f00af000c00e404d887e013402e805701a207e202ec43f01ae07e2026c301087e020c18a80d700d500b607c801b0d36007407980f9003610dc308802d07ee01742d7836b0099017616982d7063d00b620d801b008e10d404b83e5005a0a3c02e89070d2a00240368049015a152c07688870cc20514010818501d61a72076c049083610d44448145030a008431a80eb813a0e843af849680430d14010402d8c3600b2070c1b304cd037e118802c81af05d401640d182f600b2067c2470059032611e802c8127230c3844087820e024c043852d065d030e029865280d701ac01640bb8176030c00e40bb88ea02ea061c0bb0baa178c02082410b921e542d280b2818309240164041808202ee00d85ce8083168c0798040814b0ff420283e5012f05f4016408d83120672021c41b05e60be41d383ab0085022600d86a280ef0684354831280e7111c0094055888e1bd2028c4450025012e202877301bd011e03885ce806f110c029401984c208a2009c65b003a006c323801301f2006408a86528033182c02880550caa0ebc32680890b920d2c18d829d0836006c32386490b2a0124480804b008e190c06380210f4200641478291052619143b383ed0a8e152401b40558036004c05240518c9a006c00984970b06143c039808c806f02242e48595018e106c324825104c6082c01d8037087a07ac0f4814f07fa15040bf802c806f00ec0c380508033031c324818503120634106820f03d607a401b854100ee0064028404b80920a741a5841b10f60cbc02585090a52063405d82a9094e0b1417b8054811b029432a40898036191c009806781f20442009c0130b9200741fd8359120e031400d86470c16019c329809d05fe20b43a083a100460a6432180c7092e04342a0818f0b0a0db427680a3012d019e221801b002617243c387d30181004e00986530886019c2f5801b0c8e091432e40678026194c1bd864d0d6e182a009c0c10c9a0d3407382f306a20bfc03380130c8a030c321801d120e106c04e8741074204c43a8810d06e20db4046803f0111030e1bd87b304c2139c2bf887e80cf0d4406387708027006c32380670c8609ac3d088f303ce03841448165013a004c3c9810c80cf019c284801d094a182a033c64d00ce163430540678536182c32682f3069a039c0fd8049055a0a3c03380c191fa0072033c35105fe0d3a011c067029a04c401140b781f2045205ac243005902ae1d2846a815302a4122869a815302a412280f300f902a612286a300fa0d440554013825a004a051c3d503da110201fc1e90ac500f6098810c805b02a401e80a30d0200f4320802d047e03c2016c03f0c6e18fc01e8641014600b42f48383027a18cc3e785370eba007431f80a31042241c0ca8496807f00f401f40a9807a1904054801d01461694410403d816a182422c803d048a17a4051802d0896007419d863f0c660bcc02482410c52088c08784b509461cdc31c85a50d6e18da051c0b7016a028c32080f30c6e09040cd40a3814602de03780b4814703cc054402d805a00f405180a9888618da016c0a90b8e1f4c01640a98222171a051c5c70e56171c01e8445000a18a201ec03d0c81023e130848880430a7402f8020811b23e42ab832080df03e4225402b805601ba02bc30300ad020611a87d880f7190c11f85ec801b10fc0f2800c80bf106c393887b0ef613141f640538de6112c00e86c900361a6c02987d3016d014e11f85fd0d92014c31b86f30c3a074400e85db04821bd4202877502261bb402dc29d0135014e00d823d0d3500c600d869a8023063c02480b100b21a4c0b881c7039e0042014c18f043a02c439481fe804f0d0c04680d107b9009608581050191004e1b7810c8017026405440078036001c318801d0016006c009800700a61a5403d85cf06960124351817d04ce0604226844f01921144004802902d210e420d80310cc220c434e845d08c2092c47483e300be131c284819d01760614176812f05b2009c02d80810049017e14e84390e4e23ec3c683ec80a70904003400b800e006c0058592800f006c00580070ca61a6c051801c800f006c3c8824308a2002400d801302d210e422c8007088e1e1c32386290c1609142f5864d003a196c0e880530b921f4c22583fb01f5014e20d801b01ce0124018864300a613ac05240538caa1dfc14e818507da201c0ce400180021452028c001019d010e000829e8077) (ReplayFast.packedGroup 6 0x2001400480070036000c005800f00a60904004800c801f001c07c400b800e02da004c007000603e405b8036800f0014001800b000e09042f28033001e16941368052800f002c0018009120e11d42f28033000e008c006c26d001d002e00e8009120e0044003800b001a02cc2f1400d801e0e0c00180c9027a013c00686fa8023003c22c80030192024c221803c801b007c01285368013001400880030012090433b4009803a0024008800303e200540c7800d003600c410e81d100260164263871d01a61222006c01d0836000c009800d0482000a006c01d031e1794006821d0092074403b4013800609043694011803a005400480110006004c333800d009a10140e8805b0cdd004e00a80090006003400e8003011e0352004c005002a000c36886750bc6004c1178008802b00540014011800a002c010800f07060044179804b0025004600e800f0706008400580130d7a19d42f1818f043a005c0358059002206dc020845a802f00741a6821d0706131c26787270eba12dc29f80170e1e00742108425070604f4432805d01c60ddc01d4009803a08740c7800901a6098427284e9005213c42478019036a0162010c01d0016003c1c186250026027c202802080270324001400f80ae000a005c39d000700140098003005a00ac013800f0006004c028802f00de002c05b87a4805f004c05b80548057004c05a802b0f2d00b6222801a801f003c015c003016d009e0018013016e1e7a001c013088a000c05d85e4800700b4013802b0006004c017844700161872017c01300de1e5a016c003002602d43cb402b80061e7c00940278006003e328801280070074009890704e6003c003802b004e00b447485dd0d620d341bd80030e221114021806503e605bc01f402d803a009c20d802b120e003c00380130baa1b2c2228043007e22442c2804500dd009e01585e3004e00b4037402b803a241c0078007002602d402f8027819a004a012c01d074e149401a4007813a0bfc1a88007004a0db40158126801f00740098907005e029c01c841b00c2018c01388e905e61774358834d06f602640018711001e011c0f94063803a241c017803900261114037804280c30074483802f0072004c22280b50085009e2ea80270d95017e2228042804300842bb402f85fe0d4401285ef0641000e28585390ab615f400e841b01560bcc216802f08620254203840103aa000c01d8521023a18b202ec2f50121003e00e85590aca1c9c3ae849107d211b40fe800e808f0184216404589c20172020c01d043a063c045856e807b1bd4364804f0bb500b63688625005a196a018c0c9002500ae44d802b0ae100961378007800e0cca011c06900a5006e02085e48003006c0004021895210b2000c0210d4a239c308801d120e1a54351800d004600843528405004a0004018809b05f60a741d087350d39009600e8001006203cc1a880630d39008600080310d4601f41a880d901e5001e01e833680031e4400e80730c22019c34a807101ea1a7414e80470092003401186a308360d2c348859f0636008402f828f05220a4c2638559085e0ff420284010d4a001c07484670102009402280f700da05a4046800080e3003401186a308361a54023844309d601c435240738c22003401186a308361a54023844b0d8e03a4275807080cf1a54023800d00461a8c3308067031e1eec02c404581fe0112038c24b008901be122804480db032c043406b843a02c202ec22300b901a600d88bc80cf040403f406581320284054804480bb02641084057847e0112011c1cd01c21a8a00ac0150c2e003431282410c4e101411f80450046187400285c50eea02da011c6830482005600d8610800b0014184801506b203ec03c802300ae017400e84430085017600a80790482008a02bc2410125008e0398004802b001422180230b46005201fc61711d2187a00ac023000a0c2400d80710c8e0054225402380361a94037870900361a9400e89070da6039c47486fd0046189c06380dd0cee00fc00982150fe500fe0c7841b001a074447a400580ce00fc002801280871b4c47486fc807f019c1ae804300ca168c034806706ba015c021806500ba1c2400e88e9120e1bf417f809d0e8203143ea80db053204341b6855f0cee028c10a803e80d3019c1ae804300ca02bc369406580360192033c043003622f4072801c80af1874021801b06ba015c032c07d0d49015e1ae85a30c4e010e021801b00e2239a021c043088a015a02ec0f90e55015e07c872b0185010e021872b0086007437987d310961b22021c0570de616b422c8681088a004c00684050c3a074400e82fb047e010c05f804480af00140284043883615bc2bb87270952010c218404f880a1dd2026c0f9022501160228607009a112c302804f003617c400e841b0bce02d42fb80b903a20c4c1ac85650b861344120801306f60ec2027c04d009e04542fe404f808a181c00d85f1048201ca026c0450c0e11d40264045803a015c02e86050bce1114009800d080a074400d841b0be210bc08985590bfe013c2e1804500f617dc3b1834500bd017602b80f90099015e30284450026003420285e703a20bec1d083a70bfe241c221809d0bf9008e19b8339060a008c086404f8652)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h58 h60 h63 h64 h92 h94 h114 h116 h122 h123 h124
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u114 Z2675 114) 116) 124)
  have u120 := (R u124 (R u116 (R u114 Z2684 114) 116) 124)
  have u100 := (R u124 (R u116 (R u114 Z2687 114) 116) 124)
  have u84 := (R u124 (R u116 (R u114 Z2688 114) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1364 u25 25) u59 59),Z2757,Z3973⟩,⟨(R u71 Z362 71),(R u94 Z1635 94),Z3322,Z4054⟩,⟨(R Z598 u92 92),(R u121 Z2096 121),Z3619,(R Z4149 u120 120)⟩,⟨(R u114 Z910 114),Z2344,Z3884,(R u114 Z910 114)⟩⟩,⟨⟨(R u1 Z45 1),Z1406,(R u63 Z2817 63),(R Z3992 u84 84)⟩,⟨Z456,Z1791,Z3386,(R Z4074 u115 115)⟩,⟨(R u7 Z716 7),(R Z2166 u122 122),Z3707,(R u7 Z716 7)⟩,⟨(R Z995 u52 52),Z2382,Z3910,(R Z995 u52 52)⟩⟩,⟨⟨Z156,(R u94 Z1539 94),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4015⟩,⟨Z488,(R u101 Z1901 101),Z3449,Z4099⟩,⟨Z773,Z2228,Z3763,Z773⟩,⟨(R u71 Z1169 71),(R Z2458 u64 64),Z3936,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z305 7),(R u63 Z1566 63),(R u94 Z3194 94),Z4035⟩,⟨Z538,(R u37 (R u7 Z1973 7) 37),Z3570,(R Z4122 u115 115)⟩,⟨(R u65 Z840 65),(R Z2271 u100 100),Z3830,(R u65 Z840 65)⟩,⟨(R u121 Z1268 121),(R u116 (R u114 Z2580 114) 116),(R Z3955 u115 115),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1389 u92 92) u123 123),(R Z2778 u50 50),(R Z3980 u84 84)⟩,⟨(R u65 Z415 65),(R u101 (R u65 Z1698 65) 101),Z3328,Z4058⟩,⟨Z609,Z2117,Z3652,(R Z4163 u120 120)⟩,⟨Z921,Z2356,Z3896,Z921⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z2857 u115 115) u120 120) u127 127),Z3999⟩,⟨Z472,(R Z1842 u52 52),Z3410,(R Z4080 u100 100)⟩,⟨(R u71 Z742 71),Z2170,Z3721,(R u71 Z742 71)⟩,⟨Z1028,Z2389,Z3918,Z1028⟩⟩,⟨⟨Z161,(R u94 Z1544 94),(R u124 (R u116 Z3095 116) 124),Z4020⟩,⟨Z496,(R u37 Z1908 37),Z3509,(R Z4105 u100 100)⟩,⟨Z777,Z2236,Z3787,Z777⟩,⟨Z1186,Z2464,Z3942,Z1186⟩⟩,⟨⟨(R u71 Z321 71),(R u63 Z1572 63),(R u63 Z3231 63),Z4039⟩,⟨Z567,(R u101 (R u71 Z1999 71) 101),Z3577,Z4128⟩,⟨Z864,(R u101 Z2307 101),Z3861,Z864⟩,⟨(R u121 Z1276 121),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3961,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1393 u123 123),(R u114 Z2797 114),(R Z3984 u84 84)⟩,⟨Z440,Z1723,Z3339,Z4065⟩,⟨Z653,Z2148,Z3661,Z653⟩,⟨Z935,Z2367,(R Z3900 u84 84),Z935⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 Z1531 94),(R (R Z2884 u52 52) u64 64),Z4004⟩,⟨Z479,(R u37 (R Z1888 u5 5) 37),Z3433,Z4087⟩,⟨(R u71 Z749 71),(R Z2195 u59 59),Z3746,(R u71 Z749 71)⟩,⟨Z1058,Z2404,Z3923,Z1058⟩⟩,⟨⟨Z261,Z1553,(R u121 Z3138 121),Z4024⟩,⟨Z503,(R u101 Z1936 101),Z3515,(R (R Z4110 u100 100) u120 120)⟩,⟨Z800,(R u124 Z2252 124),Z3803,Z800⟩,⟨Z1195,Z2487,Z3946,Z1195⟩⟩,⟨⟨(R u71 Z331 71),(R Z1603 u127 127),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4043⟩,⟨Z571,Z2025,Z3591,(R Z4135 u115 115)⟩,⟨Z876,Z2329,Z3874,Z876⟩,⟨Z1288,(R u37 Z2710 37),Z3965,Z1288⟩⟩⟩,⟨⟨⟨Z35,Z1399,(R u63 Z2808 63),(R Z3988 u84 84)⟩,⟨Z452,(R u114 Z1758 114),Z3373,Z4069⟩,⟨(R u94 Z690 94),Z2156,Z3668,(R u94 Z690 94)⟩,⟨Z991,Z2372,Z3905,Z991⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u94 Z1535 94),(R u121 Z2941 121),Z4009⟩,⟨Z483,(R u101 Z1895 101),Z3439,(R Z4093 u115 115)⟩,⟨Z768,(R Z2221 u123 123),Z3759,Z768⟩,⟨(R Z1098 u30 30),(R Z2434 u127 127),(R Z3930 u115 115),(R Z1098 u30 30)⟩⟩,⟨⟨(R Z270 u5 5),(R u63 Z1560 63),Z3158,(R Z4029 u115 115)⟩,⟨Z523,Z1957,Z3563,Z4116⟩,⟨Z808,(R u124 Z2259 124),Z3826,Z808⟩,⟨Z1200,(R u116 (R u114 Z2568 114) 116),Z3950,Z1200⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1629 u30 30) u64 64),(R (R Z3314 u120 120) u127 127),Z4050⟩,⟨Z594,Z2031,Z3615,(R Z4142 u115 115)⟩,⟨(R u114 Z899 114),Z2340,Z3880,(R u114 Z899 114)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u101 Z2742 101),Z3969,(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1365 u25 25) u59 59),Z2767,(R Z3975 u115 115)⟩,⟨(R u1 Z389 1),(R u37 (R u1 Z1666 1) 37),Z3324,Z4055⟩,⟨Z599,(R u121 Z2100 121),Z3620,Z4151⟩,⟨(R Z911 u84 84),Z2345,Z3885,(R Z911 u84 84)⟩⟩,⟨⟨(R u65 Z63 65),Z1408,(R u63 Z2821 63),(R (R Z3994 u84 84) u115 115)⟩,⟨Z459,(R (R Z1814 u100 100) u115 115),Z3388,(R Z4075 u120 120)⟩,⟨(R u7 Z719 7),(R Z2167 u122 122),Z3708,(R u7 Z719 7)⟩,⟨(R Z996 u52 52),Z2383,Z3914,(R Z996 u52 52)⟩⟩,⟨⟨Z158,(R u94 Z1541 94),(R u58 (R u57 Z2952 57) 58),Z4017⟩,⟨Z489,(R u101 (R Z1904 u69 69) 101),Z3452,Z4100⟩,⟨Z774,Z2230,Z3764,Z774⟩,⟨(R u71 Z1172 71),(R Z2459 u64 64),Z3939,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u63 Z1568 63),(R u94 Z3200 94),Z4036⟩,⟨Z540,(R u37 (R u7 Z1974 7) 37),Z3572,(R Z4123 u115 115)⟩,⟨(R u65 Z845 65),(R u37 Z2291 37),Z3831,(R u65 Z845 65)⟩,⟨(R u121 Z1270 121),(R u116 (R u114 Z2583 114) 116),(R Z3956 u120 120),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1390 u92 92) u123 123),(R u114 Z2784 114),(R Z3981 u84 84)⟩,⟨(R u65 Z421 65),(R u101 (R u65 Z1703 65) 101),Z3331,(R Z4060 u115 115)⟩,⟨(R Z621 u5 5),Z2135,Z3653,(R Z621 u5 5)⟩,⟨Z922,Z2358,Z3897,Z922⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1470 u25 25) u30 30) u61 61),Z2862,Z4000⟩,⟨Z473,(R Z1843 u52 52),Z3427,Z4082⟩,⟨(R u71 Z745 71),(R (R Z2191 u41 41) u59 59),Z3722,(R u71 Z745 71)⟩,⟨Z1032,(R u63 Z2392 63),Z3920,Z1032⟩⟩,⟨⟨Z164,(R u94 Z1545 94),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4021⟩,⟨Z497,(R u37 Z1912 37),Z3510,(R Z4106 u100 100)⟩,⟨Z778,Z2238,Z3789,Z778⟩,⟨Z1187,Z2484,Z3943,Z1187⟩⟩,⟨⟨(R u71 Z322 71),Z1580,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4040⟩,⟨Z568,(R u101 (R u71 Z2000 71) 101),Z3578,Z4129⟩,⟨Z865,(R u101 Z2310 101),Z3866,Z865⟩,⟨(R u121 Z1277 121),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3962,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1395,(R u114 Z2798 114),(R Z3985 u84 84)⟩,⟨Z441,Z1727,Z3341,Z4066⟩,⟨Z670,Z2150,Z3663,Z670⟩,⟨Z954,Z2368,Z3902,Z954⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u94 Z1532 94),(R (R Z2885 u52 52) u64 64),(R Z4005 u100 100)⟩,⟨Z480,(R u101 Z1889 101),Z3434,Z4088⟩,⟨(R u71 Z751 71),(R Z2217 u123 123),Z3756,(R u71 Z751 71)⟩,⟨Z1076,Z2409,Z3924,Z1076⟩⟩,⟨⟨Z264,Z1554,(R u121 Z3149 121),Z4025⟩,⟨Z509,(R u101 Z1937 101),Z3519,(R Z4112 u100 100)⟩,⟨Z803,Z2253,Z3805,Z803⟩,⟨Z1197,(R u121 (R u114 Z2519 114) 121),Z3947,Z1197⟩⟩,⟨⟨(R u71 Z332 71),Z1606,(R u124 Z3302 124),(R Z4045 u115 115)⟩,⟨Z572,Z2028,Z3596,(R Z4136 u120 120)⟩,⟨Z878,Z2330,Z3875,Z878⟩,⟨(R (R Z1309 u25 25) u30 30),(R u37 Z2716 37),Z3966,(R (R Z1309 u25 25) u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1400,(R u63 Z2811 63),(R Z3989 u84 84)⟩,⟨Z453,Z1765,Z3382,Z4070⟩,⟨Z700,Z2158,Z3670,Z700⟩,⟨(R Z992 u52 52),Z2374,Z3906,(R Z992 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u94 Z1536 94),(R u121 Z2942 121),Z4010⟩,⟨Z485,(R u101 Z1896 101),Z3443,(R Z4094 u115 115)⟩,⟨Z770,Z2223,Z3760,Z770⟩,⟨(R Z1102 u30 30),Z2435,(R Z3931 u120 120),(R Z1102 u30 30)⟩⟩,⟨⟨(R Z294 u69 69),(R u63 Z1562 63),(R (R (R Z3182 u30 30) u61 61) u64 64),(R Z4030 u120 120)⟩,⟨Z526,Z1958,Z3564,Z4117⟩,⟨Z810,(R u124 Z2261 124),Z3827,Z810⟩,⟨Z1201,(R u116 (R u114 Z2570 114) 116),Z3951,Z1201⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1630 u30 30) u64 64),Z3318,Z4051⟩,⟨(R Z595 u92 92),Z2033,Z3616,(R Z4143 u120 120)⟩,⟨Z907,Z2341,Z3881,Z907⟩,⟨Z1341,Z2748,Z3970,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1366 u59 59),Z2768,(R Z3976 u120 120)⟩,⟨(R u1 Z398 1),(R u37 (R u1 Z1672 1) 37),Z3325,Z4056⟩,⟨Z602,(R u121 Z2102 121),Z3644,(R (R Z4158 u115 115) u120 120)⟩,⟨Z917,Z2348,Z3886,Z917⟩⟩,⟨⟨(R u65 Z64 65),Z1411,(R u63 Z2824 63),(R (R Z3995 u84 84) u120 120)⟩,⟨Z469,Z1831,Z3390,Z4077⟩,⟨(R u71 Z739 71),(R Z2168 u122 122),Z3716,(R u71 Z739 71)⟩,⟨Z1023,(R u63 Z2385 63),(R Z3915 u100 100),Z1023⟩⟩,⟨⟨Z159,(R u94 Z1542 94),(R u58 (R u57 Z2953 57) 58),Z4018⟩,⟨Z492,(R u37 Z1906 37),Z3458,(R Z4103 u100 100)⟩,⟨Z775,Z2232,Z3784,Z775⟩,⟨(R u71 Z1175 71),(R Z2460 u64 64),(R Z3940 u84 84),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z319 71),(R u63 Z1569 63),(R u94 Z3204 94),Z4037⟩,⟨Z541,(R u101 (R u71 Z1988 71) 101),Z3574,(R Z4124 u120 120)⟩,⟨(R u65 Z849 65),(R (R Z2299 u41 41) u61 61),Z3832,(R u65 Z849 65)⟩,⟨(R u121 Z1271 121),(R (R u114 Z2592 114) u122 122),Z3958,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1391 u92 92) u123 123),(R u114 Z2786 114),(R Z3982 u84 84)⟩,⟨(R u65 Z424 65),(R u101 (R u65 Z1704 65) 101),Z3333,(R Z4061 u120 120)⟩,⟨(R Z647 u69 69),(R Z2139 u41 41),Z3654,(R Z647 u69 69)⟩,⟨Z924,Z2361,Z3898,Z924⟩⟩,⟨⟨(R u65 Z71 65),Z1499,(R (R Z2880 u52 52) u64 64),Z4001⟩,⟨Z476,(R Z1844 u52 52),Z3430,Z4085⟩,⟨(R u71 Z746 71),(R (R Z2193 u41 41) u59 59),Z3724,(R u71 Z746 71)⟩,⟨Z1041,(R u63 Z2394 63),Z3921,Z1041⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u94 Z1546 94),(R u121 Z3136 121),(R Z4022 u100 100)⟩,⟨Z499,(R u37 Z1915 37),Z3512,(R Z4107 u100 100)⟩,⟨Z790,Z2241,Z3791,Z790⟩,⟨Z1193,Z2485,Z3944,Z1193⟩⟩,⟨⟨(R u71 Z327 71),Z1584,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4041⟩,⟨Z569,Z2011,Z3579,Z4132⟩,⟨Z866,(R u101 Z2316 101),Z3868,Z866⟩,⟨(R u121 Z1279 121),(R (R Z2619 u52 52) u59 59),Z3963,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1396,(R Z2803 u120 120),(R Z3986 u84 84)⟩,⟨Z443,(R u114 Z1755 114),Z3351,(R Z4067 u100 100)⟩,⟨(R Z675 u30 30),Z2152,Z3665,(R Z675 u30 30)⟩,⟨(R (R Z966 u84 84) u115 115),Z2369,Z3903,(R (R Z966 u84 84) u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u94 Z1533 94),(R u121 Z2939 121),Z4007⟩,⟨Z481,(R u101 Z1890 101),Z3436,Z4089⟩,⟨Z758,(R Z2219 u123 123),Z3757,Z758⟩,⟨Z1077,Z2415,Z3925,Z1077⟩⟩,⟨⟨Z267,Z1555,(R u121 Z3150 121),Z4026⟩,⟨Z519,(R u101 Z1938 101),Z3524,Z4114⟩,⟨Z805,(R u124 Z2255 124),Z3816,Z805⟩,⟨Z1198,(R u121 (R u114 Z2523 114) 121),(R Z3948 u100 100),Z1198⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1627 u30 30),(R u124 Z3303 124),(R Z4046 u120 120)⟩,⟨Z576,Z2029,Z3613,Z4138⟩,⟨Z895,Z2332,Z3876,Z895⟩,⟨(R u94 Z1319 94),(R (R Z2722 u49 49) u61 61),Z3967,(R u94 Z1319 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1402,Z2813,(R Z3990 u84 84)⟩,⟨Z454,Z1773,Z3384,Z4071⟩,⟨(R u7 Z713 7),Z2161,Z3689,(R u7 Z713 7)⟩,⟨(R Z993 u52 52),Z2379,Z3908,(R Z993 u52 52)⟩⟩,⟨⟨Z141,(R u94 Z1537 94),(R u121 Z2943 121),(R Z4012 u115 115)⟩,⟨Z486,(R u101 Z1898 101),Z3445,(R Z4095 u120 120)⟩,⟨Z771,Z2224,Z3761,Z771⟩,⟨(R u7 Z1148 7),Z2453,(R Z3932 u120 120),(R u7 Z1148 7)⟩⟩,⟨⟨(R Z296 u69 69),(R u63 Z1563 63),(R u94 Z3188 94),Z4032⟩,⟨Z529,(R u37 (R u7 Z1962 7) 37),Z3568,Z4118⟩,⟨(R u1 Z814 1),(R u124 Z2265 124),Z3828,(R u1 Z814 1)⟩,⟨Z1202,(R u116 (R u114 Z2571 114) 116),Z3952,Z1202⟩⟩,⟨⟨Z360,(R Z1631 u64 64),Z3319,Z4052⟩,⟨(R Z596 u92 92),Z2034,Z3617,Z4145⟩,⟨(R u114 Z908 114),Z2342,Z3882,(R u114 Z908 114)⟩,⟨Z1358,Z2753,Z3971,Z1358⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1367 u25 25) u59 59),Z2769,Z3978⟩,⟨(R (R Z410 u25 25) u41 41),(R u101 (R u65 Z1692 65) 101),Z3327,Z4057⟩,⟨Z605,(R u121 Z2106 121),Z3651,(R Z4160 u115 115)⟩,⟨Z919,Z2354,Z3895,Z919⟩⟩,⟨⟨(R u65 Z65 65),Z1447,(R (R (R Z2853 u115 115) u120 120) u127 127),(R Z3997 u84 84)⟩,⟨Z470,(R Z1839 u52 52),Z3397,(R Z4079 u100 100)⟩,⟨(R u71 Z740 71),(R Z2169 u122 122),Z3719,(R u71 Z740 71)⟩,⟨Z1025,(R u63 Z2388 63),(R Z3916 u100 100),Z1025⟩⟩,⟨⟨Z160,(R u94 Z1543 94),(R u58 (R u57 Z2956 57) 58),Z4019⟩,⟨Z493,(R u37 Z1907 37),Z3508,(R Z4104 u100 100)⟩,⟨Z776,Z2234,Z3786,Z776⟩,⟨Z1183,(R Z2461 u64 64),Z3941,Z1183⟩⟩,⟨⟨(R u71 Z320 71),(R u63 Z1571 63),(R Z3205 u122 122),(R Z4038 u100 100)⟩,⟨Z546,(R u101 (R u71 Z1997 71) 101),Z3575,(R Z4125 u120 120)⟩,⟨Z859,(R u101 Z2304 101),Z3854,Z859⟩,⟨(R u121 Z1274 121),(R (R (R Z2615 u49 49) u52 52) u59 59),(R Z3960 u84 84),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1392 u92 92) u123 123),(R u114 Z2796 114),(R Z3983 u84 84)⟩,⟨Z436,Z1712,Z3335,Z4063⟩,⟨Z652,Z2147,Z3656,Z652⟩,⟨Z926,Z2366,(R Z3899 u84 84),Z926⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u94 Z1527 94),(R (R Z2881 u52 52) u64 64),Z4002⟩,⟨Z478,(R u37 Z1885 37),Z3432,Z4086⟩,⟨(R u71 Z748 71),(R (R Z2194 u41 41) u59 59),Z3733,(R u71 Z748 71)⟩,⟨(R Z1046 u5 5),(R u63 Z2401 63),Z3922,(R Z1046 u5 5)⟩⟩,⟨⟨Z259,(R u94 Z1550 94),(R u121 Z3137 121),Z4023⟩,⟨Z500,(R u101 Z1932 101),Z3514,(R (R Z4109 u100 100) u115 115)⟩,⟨Z797,Z2250,Z3792,Z797⟩,⟨Z1194,Z2486,Z3945,Z1194⟩⟩,⟨⟨(R u71 Z328 71),Z1585,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4042⟩,⟨Z570,Z2022,Z3589,Z4133⟩,⟨Z875,(R u101 Z2317 101),Z3873,Z875⟩,⟨(R u121 Z1280 121),(R u37 Z2703 37),Z3964,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1397,Z2807,(R (R Z3987 u84 84) u100 100)⟩,⟨Z444,(R u114 Z1757 114),Z3372,Z4068⟩,⟨(R Z678 u30 30),Z2154,Z3666,(R Z678 u30 30)⟩,⟨Z971,Z2371,Z3904,Z971⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u94 Z1534 94),(R u121 Z2940 121),Z4008⟩,⟨Z482,(R u101 Z1892 101),Z3437,Z4090⟩,⟨Z761,(R Z2220 u123 123),Z3758,Z761⟩,⟨Z1089,(R Z2432 u127 127),Z3926,Z1089⟩⟩,⟨⟨(R Z269 u5 5),(R u63 Z1557 63),(R Z3155 u127 127),Z4027⟩,⟨Z522,(R u101 Z1939 101),Z3528,Z4115⟩,⟨Z807,Z2256,Z3823,Z807⟩,⟨Z1199,(R u121 Z2532 121),Z3949,Z1199⟩⟩,⟨⟨Z334,(R (R Z1628 u30 30) u64 64),(R u124 Z3309 124),Z4048⟩,⟨(R Z593 u92 92),Z2030,Z3614,Z4140⟩,⟨(R u114 Z897 114),Z2333,Z3877,(R u114 Z897 114)⟩,⟨(R u94 Z1331 94),(R u101 Z2734 101),(R Z3968 u100 100),(R u94 Z1331 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1405,(R u63 Z2815 63),(R Z3991 u84 84)⟩,⟨Z455,Z1787,Z3385,Z4072⟩,⟨(R u7 Z714 7),(R Z2164 u122 122),Z3690,(R u7 Z714 7)⟩,⟨(R Z994 u52 52),Z2380,Z3909,(R Z994 u52 52)⟩⟩,⟨⟨Z155,(R u94 Z1538 94),(R u121 Z2944 121),(R Z4013 u120 120)⟩,⟨Z487,(R u101 Z1899 101),Z3446,(R Z4096 u120 120)⟩,⟨Z772,Z2225,Z3762,Z772⟩,⟨(R u71 Z1167 71),(R Z2456 u64 64),Z3935,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z304 7),Z1564,(R u94 Z3193 94),Z4034⟩,⟨Z535,(R u37 (R u7 Z1971 7) 37),Z3569,Z4119⟩,⟨(R u1 Z823 1),(R u124 Z2268 124),Z3829,(R u1 Z823 1)⟩,⟨(R u121 Z1265 121),(R u116 (R u114 Z2579 114) 116),Z3953,(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1632 u30 30) u64 64),Z3321,(R Z4053 u100 100)⟩,⟨(R Z597 u92 92),(R u121 Z2093 121),Z3618,(R Z4148 u115 115)⟩,⟨(R u114 Z909 114),Z2343,Z3883,(R u114 Z909 114)⟩,⟨(R (R Z1363 u25 25) u59 59),Z2755,Z3972,(R (R Z1363 u25 25) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
