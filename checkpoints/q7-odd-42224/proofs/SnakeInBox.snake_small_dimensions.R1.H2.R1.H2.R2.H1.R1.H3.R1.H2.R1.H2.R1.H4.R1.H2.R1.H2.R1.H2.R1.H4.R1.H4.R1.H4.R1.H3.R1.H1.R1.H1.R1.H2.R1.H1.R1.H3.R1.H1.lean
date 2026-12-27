import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2486810 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11745452199) (lf 8265145767599913156766) (lf 3457393)) (node (lf 10805715085) (lf 69823350956087) (lf 62129722662957) (lf 12886376512)) (node (lf 972865490711134356) (lf 12101424440460528091144) (lf 8523833451) (lf 138552827412566)) (node (lf 11476983971) (lf 990910679573102740) (lf 3309873) (lf 11476983971))) (node (node (lf 10000375941) (lf 12953460909) (lf 13134568226422340206660) (lf 3539325)) (node (lf 10182728842672787832836) (lf 105015911309471) (lf 140203907735787) (lf 105565599039546)) (node (lf 121506572181645) (lf 1925315) (lf 141304358887615) (lf 139654889193596)) (node (lf 1368103) (lf 136904298930391) (lf 3227975) (lf 1368103))) (node (node (lf 84122371432581) (lf 1396149973036711974) (lf 127558852591782) (lf 15436144742)) (node (lf 7822230220957683957892) (lf 140750441922736) (lf 141303419363565) (lf 138551351017536)) (node (lf 14966579355) (lf 909391) (lf 141303956250817) (lf 14966579355)) (node (lf 11879620745) (lf 9150593986187708924056) (lf 3490133) (lf 11879620745))) (node (node (lf 95118293049477) (lf 104466155389082) (lf 16712016101) (lf 131951865233436)) (node (lf 7895918115861830975622) (lf 125907571875973) (lf 2040037) (lf 131954818023496)) (node (lf 106113677910169) (lf 132505178546321) (lf 3178761) (lf 106113677910169)) (node (lf 1417261) (lf 9298167940976811344076) (lf 3514795) (lf 1417261)))) (node (node (node (lf 1597573) (lf 16040452263) (lf 1585320401457348640) (lf 3424627)) (node (lf 11879587985) (lf 69823216672815) (lf 132507057873069) (lf 1474639)) (node (lf 10404224882845128286226) (lf 119310502125705) (lf 8389615725) (lf 138553498501216)) (node (lf 11611185315) (lf 1540278906820018198) (lf 3473719) (lf 11611185315))) (node (node (lf 13221798021) (lf 132504104607917) (lf 13134568226422339960868) (lf 3441023)) (node (lf 99516339626131) (lf 140200551833775) (lf 140203773452463) (lf 16644522042)) (node (lf 990879889489084556) (lf 5436448837) (lf 140754602934462) (lf 990879889489084556)) (node (lf 12282290339) (lf 136904298930389) (lf 3457353) (lf 12282290339))) (node (node (lf 110511187370117) (lf 11437260579116744491030) (lf 62129454243941) (lf 16912539772)) (node (lf 47832447000599) (lf 565315) (lf 8892402629997261095088) (lf 14362894422)) (node (lf 1318945) (lf 1958095) (lf 9482770506747171569856) (lf 1318945)) (node (lf 127554490237064) (lf 122060556427418) (lf 3424599) (lf 127554490237064))) (node (node (lf 9961593105864873607174) (lf 3959791645) (lf 16175145161) (lf 12081004588)) (node (lf 13745439023113) (lf 1630279) (lf 2072757) (lf 2031823)) (node (lf 106113677893785) (lf 5839167571) (lf 3244303) (lf 106113677893785)) (node (lf 97318390292645) (lf 53332690001951) (lf 3424613) (lf 97318390292645)))) (node (node (node (lf 1597587) (lf 62126769446929) (lf 8302034753247350751392) (lf 3187075)) (node (lf 10134659219) (lf 106115691405471) (lf 9298240007368015970476) (lf 15033860192)) (node (lf 120409073885339) (lf 8560262138234951729288) (lf 17249050861) (lf 138553766936676)) (node (lf 12148121765) (lf 122609976533143) (lf 3375425) (lf 12148121765))) (node (node (lf 581639) (lf 16174686353) (lf 13208364209916567371846) (lf 11543830572)) (node (lf 117108525703317) (lf 9371806279240076607646) (lf 1974385) (lf 109964048269376)) (node (lf 6375596055) (lf 14832738501) (lf 141304358969569) (lf 6375596055)) (node (lf 15503646887) (lf 136904298930377) (lf 3244363) (lf 15503646887))) (node (node (lf 13490135177) (lf 12752183446) (lf 15638257893) (lf 12080873500)) (node (lf 100615582834835) (lf 1630403) (lf 1007715) (lf 2031683)) (node (lf 53330676293661) (lf 62128917192721) (lf 3195139) (lf 53330676293661)) (node (lf 102816082665643) (lf 53332555767885) (lf 3359067) (lf 102816082665643))) (node (node (lf 1695903) (lf 8389140525) (lf 16040960235) (lf 116559775957036)) (node (lf 88520954929301) (lf 127008023060679) (lf 17249018073) (lf 131955623329876)) (node (lf 123708011454621) (lf 1744981) (lf 3326229) (lf 123708011454621)) (node (lf 792728653582860428) (lf 105785658223678075989245982) (lf 3408231) (lf 792728653582860428)))) (node (node (node (lf 2483101701) (lf 106114751783085) (lf 9445746396616225063072) (lf 3416479)) (node (lf 1220629) (lf 140200686117047) (lf 62129856897071) (lf 2031796)) (node (lf 88521223397525) (lf 1679555) (lf 1720444884832075838) (lf 138553901154406)) (node (lf 15369412773) (lf 999917878962077846) (lf 3522881) (lf 15369412773))) (node (node (lf 1630343) (lf 3691405331) (lf 131407277777063) (lf 13422878792)) (node (lf 99516339626117) (lf 4362477601) (lf 13577312605488510992464) (lf 125357211287616)) (node (lf 12819112095) (lf 8707854109071898083468) (lf 141304358772929) (lf 12819112095)) (node (lf 11879637157) (lf 9150593986187843240136) (lf 3375445) (lf 11879637157))) (node (node (lf 95117487743109) (lf 105015911211163) (lf 136904835915977) (lf 116558702215196)) (node (lf 100615985488019) (lf 55531042086981) (lf 811059) (lf 116561655005256)) (node (lf 53330676293649) (lf 123709085556881) (lf 3350935) (lf 53330676293649)) (node (lf 102816082649251) (lf 68725718556701) (lf 3408225) (lf 102816082649251))) (node (node (lf 5435957257) (lf 35738356244535) (lf 1941613) (lf 138550008840236)) (node (lf 119307817394327) (lf 1646665) (lf 8523849851) (lf 125358687682646)) (node (lf 123708011454609) (lf 1531270608053633044) (lf 3522841) (lf 123708011454609)) (node (lf 3288719399) (lf 123710025162911) (lf 3359083) (lf 3288719399))))) (node (node (node (node (lf 1106053) (lf 12819226795) (lf 9371954918371161129118) (lf 3482023)) (node (lf 10805715081) (lf 69823350956079) (lf 68727060930637) (lf 1474627)) (node (lf 972861642219094152) (lf 12101532526851584983048) (lf 8523833435) (lf 139652339056726)) (node (lf 93469629776035) (lf 1761367) (lf 3359031) (lf 93469629776035))) (node (node (lf 13221601413) (lf 11879686289) (lf 13134568226422340206628) (lf 3359103)) (node (lf 86321931657363) (lf 140200551866551) (lf 140203907735783) (lf 116560715481146)) (node (lf 720662262378037388) (lf 1925339) (lf 140203773386943) (lf 720662262378037388)) (node (lf 56628540137507) (lf 136903762043081) (lf 3375433) (lf 56628540137507))) (node (node (lf 9731907717) (lf 1396149973036711958) (lf 1071984270166769830) (lf 16107233392)) (node (lf 1237015) (lf 140750441922720) (lf 141303419347177) (lf 139650862661696)) (node (lf 12819095703) (lf 1712335) (lf 141303956119745) (lf 12819095703)) (node (lf 96768164659336) (lf 104576584825608357357961242) (lf 3539285) (lf 96768164659336))) (node (node (lf 112711552966797) (lf 4362559533) (lf 15638241481) (lf 16644276252)) (node (lf 7896026205551489900678) (lf 8412670172896167502018) (lf 2040021) (lf 16644636744)) (node (lf 123705863954585) (lf 132506252353681) (lf 3178765) (lf 123705863954585)) (node (lf 26941055131685) (lf 1826911) (lf 3539297) (lf 26941055131685)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 1585320401323032608) (lf 3539315)) (node (lf 14027071633) (lf 69823216672799) (lf 132507057823949) (lf 1695924)) (node (lf 87421711769747) (lf 8560262142083443769540) (lf 8389615709) (lf 126459138850916)) (node (lf 12148056227) (lf 1540282755446259734) (lf 3506487) (lf 12148056227))) (node (node (lf 7231862348606289805445) (lf 132503030833297) (lf 1062977070777794724) (lf 3473791)) (node (lf 117108525670547) (lf 140200551833759) (lf 8855513644349823500462) (lf 138550948364346)) (node (lf 990879889489035404) (lf 7315529805) (lf 140203706269886) (lf 990879889489035404)) (node (lf 15503515811) (lf 123709622493337) (lf 3490121) (lf 15503515811))) (node (node (lf 13490004101) (lf 105015642742935) (lf 57731273498697) (lf 17046757502)) (node (lf 47832446984211) (lf 581699) (lf 9445818464107209818288) (lf 15033983072)) (node (lf 35736342749209) (lf 1712209) (lf 9482770506746634698944) (lf 35736342749209)) (node (lf 127555161342088) (lf 1810525) (lf 3473751) (lf 127555161342088))) (node (node (lf 1302673) (lf 8389091373) (lf 16712016073) (lf 102266124582956)) (node (lf 1261025489527685140) (lf 56630687899719) (lf 1876149) (lf 117661971955796)) (node (lf 123705863938201) (lf 6107603027) (lf 3293455) (lf 123705863938201)) (node (lf 130304007577771) (lf 69825498701855) (lf 3457381) (lf 130304007577771)))) (node (node (node (lf 1597603) (lf 11215908654132681342992) (lf 9445746397716005191840) (lf 3219847)) (node (lf 10403094675) (lf 140200686117051) (lf 1957999) (lf 15302295652)) (node (lf 981871590655615122) (lf 8560262142083443769480) (lf 140754468831452) (lf 139653278580836)) (node (lf 11611185285) (lf 122060287959238) (lf 3408193) (lf 11611185285))) (node (node (lf 1122439) (lf 132504104607889) (lf 13208364209916567371814) (lf 1474567)) (node (lf 99516071190661) (lf 1581121) (lf 62129856913457) (lf 116561118134336)) (node (lf 6375858207) (lf 15906480325) (lf 141304358969537) (lf 6375858207)) (node (lf 127005875298467) (lf 123709622395033) (lf 3293515) (lf 127005875298467))) (node (node (lf 7379382255801213173892) (lf 12282282134) (lf 136905372803303) (lf 102265050841116)) (node (lf 118207768879251) (lf 1613893) (lf 1007699) (lf 2031811)) (node (lf 35736342700049) (lf 101553901283135817486237712) (lf 3227907) (lf 35736342700049)) (node (lf 102815948431523) (lf 68725987057749) (lf 3318163) (lf 102815948431523))) (node (node (lf 927837191354318982) (lf 8389140509) (lf 15906726059) (lf 117659287601196)) (node (lf 84122774184073) (lf 7896134315035445444742) (lf 16712016089) (lf 16644735060)) (node (lf 106113677861009) (lf 51132995510293) (lf 3326231) (lf 106113677861009)) (node (lf 1062946280693907620) (lf 123710025195735) (lf 3424615) (lf 1062946280693907620)))) (node (node (node (lf 10000343173) (lf 12953460911) (lf 6913040483) (lf 3441021)) (node (lf 46730922074131) (lf 140200686117039) (lf 69826572574767) (lf 16912908412)) (node (lf 121506840682651) (lf 1794253) (lf 1720444884831944766) (lf 16644964464)) (node (lf 15369281669) (lf 122060220711062) (lf 3547567) (lf 15369281669))) (node (node (lf 1122313) (lf 12148056213) (lf 130857454854342) (lf 14228185172)) (node (lf 117108525670533) (lf 1441187619047604256) (lf 13577312605488510992432) (lf 126456722931776)) (node (lf 14966595743) (lf 663631) (lf 141304224751857) (lf 14966595743)) (node (lf 11208532105) (lf 8265118743802991411352) (lf 3391829) (lf 11208532105))) (node (node (lf 95118293082253) (lf 12752216234) (lf 16712016103) (lf 117658213859356)) (node (lf 118209782145171) (lf 55531042021381) (lf 679987) (lf 117661166649416)) (node (lf 88521357631641) (lf 132505178579089) (lf 3449251) (lf 88521357631641)) (node (lf 129205167022243) (lf 123709890977949) (lf 3440993) (lf 129205167022243))) (node (node (lf 5436219409) (lf 69823350956091) (lf 68727060930667) (lf 139649520484396)) (node (lf 119307280507017) (lf 44535120453701) (lf 8389615723) (lf 126458199326806)) (node (lf 1335331) (lf 12544200348022960848916) (lf 3195163) (lf 1335331)) (node (lf 7449485359) (lf 140202833862815) (lf 3309935) (lf 7449485359))))) (node (node (node (node (lf 1204357) (lf 16040452267) (lf 1843297) (lf 3359091)) (node (lf 11879456905) (lf 69823350956063) (lf 68726792429645) (lf 1597620)) (node (lf 972865490711134344) (lf 12101532530700077006856) (lf 8523833403) (lf 125359358771296)) (node (lf 1351717) (lf 1540282755446358086) (lf 3408183) (lf 1351717))) (node (node (lf 11074183301) (lf 16174686381) (lf 13134550210374361710628) (lf 3383707)) (node (lf 99516071190675) (lf 140200551866543) (lf 132507192058031) (lf 117660227125306)) (node (lf 8117288054694580748428) (lf 1053962173398220994) (lf 140754603065566) (lf 8117288054694580748428)) (node (lf 56628540203047) (lf 119311441666201) (lf 3408201) (lf 56628540203047))) (node (node (lf 110510650499205) (lf 1396146124410372118) (lf 130857387475110) (lf 2031623)) (node (lf 30238247673875) (lf 1153027620231053472) (lf 141303419117745) (lf 13423370312)) (node (lf 14966579351) (lf 1695943) (lf 141303419248833) (lf 14966579351)) (node (lf 127555161342116) (lf 14832853147) (lf 3359063) (lf 127555161342116))) (node (node (lf 918820095555379332) (lf 4362559517) (lf 136905372803273) (lf 138548935098396)) (node (lf 1253401) (lf 8412634141899923931268) (lf 2039989) (lf 138551887888456)) (node (lf 123708011454623) (lf 8855446076609906966728) (lf 3162383) (lf 123708011454623)) (node (lf 3288703013) (lf 69825498701915) (lf 3375461) (lf 3288703013)))) (node (node (node (lf 1335431) (lf 1450033) (lf 141302345490641) (lf 3252619)) (node (lf 14027202705) (lf 106115691405495) (lf 132507057627309) (lf 14228553812)) (node (lf 102815008792731) (lf 7969930299079227113608) (lf 8389501021) (lf 131956697071716)) (node (lf 15369281699) (lf 122610110881991) (lf 3522871) (lf 15369281699))) (node (node (lf 73735) (lf 12953460881) (lf 1892455) (lf 3506559)) (node (lf 86321931657349) (lf 9371810785588751483038) (lf 9372026984762365821102) (lf 139650460008506)) (node (lf 4228128799) (lf 14027432133) (lf 141304359002361) (lf 4228128799)) (node (lf 12282355879) (lf 136903762026697) (lf 3162443) (lf 12282355879))) (node (node (lf 10268844169) (lf 104465886920854) (lf 62129454243913) (lf 12080840728)) (node (lf 84023517546408279781031942) (lf 811075) (lf 9445818464106941382832) (lf 15436636262)) (node (lf 53330676293663) (lf 62128917192781) (lf 9482770504547611443392) (lf 53330676293663)) (node (lf 127555161325704) (lf 53332555817045) (lf 3490135) (lf 127555161325704))) (node (node (lf 1433745) (lf 8389091357) (lf 9150666052579048063176) (lf 105564659515436)) (node (lf 1261025489527685128) (lf 98531217785703672605851654) (lf 1745077) (lf 125358553464916)) (node (lf 106113677893777) (lf 5704933395) (lf 3326223) (lf 106113677893777)) (node (lf 95119232770189) (lf 69825364451415) (lf 3506533) (lf 95119232770189)))) (node (node (node (lf 873787397950718084) (lf 11216124826914795126800) (lf 9445746397716005126304) (lf 3375485)) (node (lf 10403111059) (lf 106115691372719) (lf 69826572574827) (lf 15436513382)) (node (lf 981886983952621714) (lf 8560262142083443753096) (lf 2089087) (lf 131956831289446)) (node (lf 15369347237) (lf 122060287959190) (lf 3473729) (lf 15369347237))) (node (node (lf 1237127) (lf 3959873587) (lf 13208337187768711561254) (lf 1474695)) (node (lf 117108257235077) (lf 4362592305) (lf 62129856716849) (lf 117660629778496)) (node (lf 10805829787) (lf 13758931085) (lf 141304358904033) (lf 10805829787)) (node (lf 127005875364007) (lf 136904298930329) (lf 3342667) (lf 127005875364007))) (node (node (lf 9887797121271134789636) (lf 104465886920854) (lf 132506789404873) (lf 105563585773596)) (node (lf 100615985504407) (lf 46734412161093) (lf 1007667) (lf 16913031292)) (node (lf 53328528744465) (lf 114912724066449) (lf 3252619) (lf 53328528744465)) (node (lf 129204227498147) (lf 53332555767837) (lf 3342687) (lf 129204227498147))) (node (node (lf 1187857) (lf 8388976669) (lf 16040943787) (lf 123156845821996)) (node (lf 119307280507029) (lf 8486430125394151096454) (lf 141303956185305) (lf 138552693194836)) (node (lf 123705863905425) (lf 1531274456545771588) (lf 3375385) (lf 123705863905425)) (node (lf 1062946280693907596) (lf 140202833862875) (lf 3457383) (lf 1062946280693907596)))) (node (node (node (lf 11074084997) (lf 16174686383) (lf 7181475939) (lf 3473789)) (node (lf 46731190542357) (lf 140200686117023) (lf 110621361574202983892762670) (lf 17047126142)) (node (lf 86322065875085) (lf 1925325) (lf 1720444884026638398) (lf 16913465468)) (node (lf 99517413499013) (lf 136903762043093) (lf 3342661) (lf 99517413499013))) (node (node (lf 40133852209157) (lf 12148048020) (lf 130857454854310) (lf 14362402902)) (node (lf 117110136348821) (lf 141300197744817) (lf 13577312605488510795824) (lf 131954281152576)) (node (lf 10671579287) (lf 647239) (lf 141304224751809) (lf 10671579287)) (node (lf 15637733541) (lf 9150593986187843240088) (lf 3424597) (lf 15637733541))) (node (node (lf 112710479126669) (lf 12752216218) (lf 15638257865) (lf 123155772080156)) (node (lf 118209782210711) (lf 97926681079912863791333380) (lf 1666398938913718322) (lf 125357748158536)) (node (lf 106113677910173) (lf 132506252353737) (lf 3514795) (lf 106113677910173)) (node (lf 1053937981860438178) (lf 123709890928797) (lf 3473761) (lf 1053937981860438178))) (node (node (lf 82209907429036952849055752) (lf 35738356211759) (lf 68726792478821) (lf 12215287862)) (node (lf 88520954912905) (lf 57729259970569) (lf 8389615707) (lf 131955757547606)) (node (lf 6644097059) (lf 1531274456545656852) (lf 3309861) (lf 6644097059)) (node (lf 12819243183) (lf 140202699612375) (lf 3375473) (lf 12819243183))))) (node (node (node (node (lf 1335429) (lf 12819226791) (lf 1585320401457348688) (lf 3391859)) (node (lf 14026940553) (lf 69823216705591) (lf 68726792429613) (lf 13423247432)) (node (lf 972865490711117960) (lf 128107668906183) (lf 2072701) (lf 16644833376)) (node (lf 1315075282931302404) (lf 1540282755446358038) (lf 3424567) (lf 1315075282931302404))) (node (node (lf 13221666949) (lf 106114751766673) (lf 13134568224772871192612) (lf 3408255)) (node (lf 117108257235091) (lf 140200551866527) (lf 140203907735727) (lf 123157785346106)) (node (lf 990879889489084564) (lf 1679437) (lf 140754603065534) (lf 990879889489084564)) (node (lf 11745419427) (lf 136903762043033) (lf 3424585) (lf 11745419427))) (node (node (lf 10268778629) (lf 1396149973036613654) (lf 1908841) (lf 2031751)) (node (lf 30238650343447) (lf 140750441808032) (lf 9445818464107210014896) (lf 14228676692)) (node (lf 14966841503) (lf 1827023) (lf 9482770506747171700960) (lf 14966841503)) (node (lf 1044931881714614408) (lf 14967070875) (lf 3408215) (lf 1044931881714614408))) (node (node (lf 918828892453707908) (lf 8389140539) (lf 16712081641) (lf 139648446742556)) (node (lf 18143619768341) (lf 8412670172895966150788) (lf 2072789) (lf 2031695)) (node (lf 88521223381137) (lf 8265082710607389065360) (lf 3211535) (lf 88521223381137)) (node (lf 7315234853) (lf 69825498701911) (lf 3391845) (lf 7315234853)))) (node (node (node (lf 1335443) (lf 62126769446959) (lf 9445746397716005191888) (lf 3449251)) (node (lf 7674638256168252833928) (lf 106115691405487) (lf 9298240007368016167116) (lf 14362771542)) (node (lf 102814874558611) (lf 8560226109437932765320) (lf 1711436586065690716) (lf 16644866148)) (node (lf 99517413499043) (lf 119311441649815) (lf 3350935) (lf 99517413499043))) (node (node (lf 188423) (lf 16174817457) (lf 61029942616103) (lf 3539327)) (node (lf 99516339658901) (lf 9371810785588483047582) (lf 9372022478413690945710) (lf 13087801408)) (node (lf 4228112407) (lf 15906513101) (lf 141304358969585) (lf 4228112407)) (node (lf 15503581351) (lf 136903762026649) (lf 3195211) (lf 15503581351))) (node (node (lf 13490069641) (lf 12752183462) (lf 62129454227529) (lf 16644243480)) (node (lf 87421443301523) (lf 1614019) (lf 9445818463007429755056) (lf 16107724912)) (node (lf 53328528777241) (lf 62128917192777) (lf 3187075) (lf 53328528777241)) (node (lf 96218878664867) (lf 68725718605909) (lf 3539287) (lf 96218878664867))) (node (node (lf 1302663) (lf 4362444829) (lf 109412288176133265261609002) (lf 13087637548)) (node (lf 1261025489527668744) (lf 98531217821735768159698950) (lf 1135043460841767092) (lf 126458065109076)) (node (lf 123705863938193) (lf 5839151123) (lf 3522833) (lf 123705863938193)) (node (lf 130303739125925) (lf 69825364418591) (lf 3359079) (lf 130303739125925)))) (node (node (node (lf 1089541) (lf 11879702701) (lf 9445746397715736690848) (lf 3391869)) (node (lf 84672462880915) (lf 106115691372703) (lf 69826572574823) (lf 16107602032)) (node (lf 1286173) (lf 12175328519692063703106) (lf 1720444884832075870) (lf 16644882534)) (node (lf 12148056197) (lf 118761685827734) (lf 3506497) (lf 12148056197))) (node (node (lf 1368199) (lf 3691405347) (lf 131407277777095) (lf 12886007872)) (node (lf 117110136316053) (lf 4362592289) (lf 62129722499121) (lf 123158187999296)) (node (lf 10805829783) (lf 15906611405) (lf 141304358904001) (lf 10805829783)) (node (lf 8486322024707295297670) (lf 136903761928345) (lf 3342673) (lf 8486322024707295297670))) (node (node (lf 86321394720901) (lf 1531963) (lf 16175145191) (lf 109961632350236)) (node (lf 118209782161559) (lf 55531042054213) (lf 811091) (lf 17047249022)) (node (lf 53330676293657) (lf 132506252353741) (lf 3293443) (lf 53330676293657)) (node (lf 129205167038635) (lf 68725718556749) (lf 3375457) (lf 129205167038635))) (node (node (lf 3288473609) (lf 1564735) (lf 130857723322538) (lf 16644407340)) (node (lf 88520954929289) (lf 8486466157489704943750) (lf 140754200363224) (lf 139652204838996)) (node (lf 123708011454617) (lf 1531274456545771540) (lf 3408153) (lf 123708011454617)) (node (lf 1062946280693858444) (lf 140202833862871) (lf 3506535) (lf 1062946280693858444)))) (node (node (node (lf 13221568645) (lf 132504104607919) (lf 6778806307) (lf 3506557)) (node (lf 46730922074117) (lf 105015911309487) (lf 132507192090855) (lf 16644489270)) (node (lf 88521223348365) (lf 1794243) (lf 141304358887647) (lf 17047683198)) (node (lf 8412526040113556504708) (lf 123709622509769) (lf 3211591) (lf 8412526040113556504708))) (node (node (lf 9740205138888510980100) (lf 1499191) (lf 1071984270166769830) (lf 15033491552)) (node (lf 7822122132367603810436) (lf 106115624206496) (lf 13577312604388730732592) (lf 16644571200)) (node (lf 12819095707) (lf 778319) (lf 141303956250849) (lf 12819095707)) (node (lf 11879637129) (lf 9150562459341049888920) (lf 3473749) (lf 11879637129))) (node (node (lf 112711552868493) (lf 12550750362) (lf 16175145189) (lf 126454307012636)) (node (lf 6715326495144419672198) (lf 112713432342661) (lf 2072825) (lf 126457259802696)) (node (lf 123705863954589) (lf 123709085524113) (lf 3547567) (lf 123705863954589)) (node (lf 1053944579064422562) (lf 123709890863261) (lf 3490145) (lf 1053944579064422562))) (node (node (lf 9731940489) (lf 35738356211743) (lf 68727060930661) (lf 12483723322)) (node (lf 720660063086346376) (lf 12101532530700077023300) (lf 8389615675) (lf 16644751446)) (node (lf 11208532131) (lf 14564368533) (lf 3178801) (lf 11208532131)) (node (lf 16040468655) (lf 140202699579551) (lf 3408241) (lf 16040468655))))))
set_option maxRecDepth 524288 in
private def p2486810 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x186423745a98bc217322b7c5e10b5515ae30186008ad3180c2fa45578c0616a21e1c62507850cb6312832c89bb182c26e44c18c121372237c60709b90f0e2fc846e865b17441e143178b660c5a03ec56f00f901a62b58068826b15a403440018aae0002062c52108e21304256402f805e0312038c071026900fe3bc832c805b00b401f47b988d2208224ec2d10f8d0d4e11a87b885bb0cec1a942c985920b721f8c34109390bbe19f83f0806300c417742ed80620bb2066c02f0199129622b84a48fa70a8c29547338a7e1ff22d6c3490b590d9e1a387d280a700cc029434386860d9a1b2c34306c9038601a80e081bf00d406f40e3806a038a100c2010e6512ae1a484aa836f00dc0db4403868e100a171c2cf05c50b9616782e4895b0d242564401868e100217bc2d105ed0bce16882f2895f0d2425742f585a20bd207ec03301f91d4601a87508f83125c3e0486786d203241c3480185e220022a8c5510001219602181c28eef02243bb486381b60942430c10f04b91596312856490bf074412d485d83a6096a42dc2d306e921660ea818290af088c0394855808e0412429c3e30725214606e8250909f01cc426c035006e0932425c0750eb5212602680fe908f044c12e43ed87de0fb43ad48458a32143c249847909950bee20382fb0709210e0eb825a8e5f1894397439985e20e62420c3e7103920fe02d812285cf0b3c173445588aa128c266483d809e023a41dc36906ed110e1a48345088520e601280c0906f050c039474f89261d3a41ac099106701440834831852e0a5403942ab845a1dca154c2a9055601ca417c0d7020920b6026808e90570da41c444a9835e12a421e4829849e06b403980d504a1209e0d88254904b030c1ca4823831206ac0e98182894b06bc252843c904308c402781ca903f186c287481d89f2146a40dc4e50d0120660d8843d0a42093a40bc0c3071120561db846b00a20c522e4c4a30875156e204855b0b91204e11082c081fb020c00d80fd00a520462708712901f13dc26f854a8a77119c29d84f6901b13a434e45b58b6a0c5a405c4e50d3920261ca83090735201640281ad04a5201e0d6824e900b01cc09c825090070edc235880180a20c423ffc3d306ed1ff623283b109ed1fee178843a8aab134c1bb40c5818e03142aa47f98342094a3f6c2d70fd91e0e06482428aff0bac21a4219844e08640394213842615fc03445798af210822f5c50f0af31e0c2f5455f8abe15e22b3c56700d11fde17587f5883610c23f9c1b1049d165e2cb840a8fe30d3c20547ef83420ba4220461181b6094a2d8c5b1062d16ee30885ba8fdb106c21047eb81ae0e5a3f4c2d7089e10a23f3c15701d51f6e04a87da8edb0b5c3b647e587aa1f8e16b837c8fc309dc12740f781ee070a3efc1a9049d1f7603181f683bf08040c081de8fb704f408a47d981ae094a2e2c6250b891f5e146825c8fab05cc11682c48fa704ec04480728fa3035403947cf843a01ca3e6c233043e01ca3e5c36100e516b604481ff00e5153e2a785ad062d1f2624b83e70a391f1e17b845d05e51f1612e83c70a551f0e1b483868f83106c21947bf89aa146a3dec05b0f691eee30d85bd8c1e16f23dcc28704851ede23c81f48f6b1eb403987b3821a0a8412e47ad83a21eb23d8c20703951ebe08780968b5f16bc18b47ad853e096a3d5c2630d551ea638482710ce91e9e15282a700e51e961fb85288f4706240e1457383a6097a2acc573062e15642da4291851e0a423c9c3e70a3504d609a825d04be04e43c947a189d21c723cfc2a304a11e7623587948f370a6c14e807282ff072c0bf81cc8f330f4c205479783a607ca3cac3b709ed1e4e10180728f2306340e4478f88f213223c6c1910f1708940e64789836207223c3c2f1072d1e1639c84348f07180c30e4781844206440e6477f8352094a3bec2990a4d1dee00a8779859e0b441884291852201ca3bac1ad0ee91dde0fe813900e51dd614a824c8ee7086c03945e78c32179a3b8c29304b91dbe13a82690d550cb61898311065a0b9a2adc55b0bb51db61b48378838f06540e3457b8c2615ea3abc7570b751dae110819103851b1e36380148ed30d7418947298d8a18e439445e98c1e17a23b3c55b0b7a0df23b2c4e909da1bd23b1c6810d3614f434c4761876e0e9437f475f8c46175a3aec14102251d6e03483170ace184c2d74759849e094c0a180e08b2f165c2efc5e10bbd185e30b87578c3217622ffc73d0bfd1d5631185fc8be7183c2f9475381a209422c6c55f0b19188e31286228ea304f404a80de8e9f0f8c28b474d8c52161e30785868e9706c42204749870e1d1e31487458c1e1722308c6190aed18160c281cc8b830a642e045658c0a13722b0c36907b20dda01fc069007e159430885608e87016c0fb456d80d215642b64733830206da2e0c29d045e01cc02687328abb15742e0474189ca1a1a39fc467099d1cf630c86168e770d8c20a47398bca17be31285ee8b0718942c14555800201a42a886130acd154e00085550aa51cde30185ea8b33157c2cc47358c3216ea399c1cb039a05fc0db473186c608c4266472f8b06090a396c069042a15fe2b286110afd057e0b7815f00e51cae25385268e53062c0cb80148e4f115c0d881ca8e4b139434b432186420052391c0c9071112660d284990865) (q (ReplayFast.packedGroup 6 0x147246ac4e10d7122863e582be8bef125c21985f70be6030c314825104ee1f2243ac6270e7a143a41cc28d0581208e14d872a903311fc20d844908451926272864c869311fc27c86490a1d0d1e1a483470a491e1e039879b058a04ec2944649892e18542f784328bef0f9c24b84330bee17cc2d4862910ea0e1a124c235050e0922219c41b089210ca221c4e309ca1a32206c46b00a207321fac04f03990f0e31284b50785038609e80e0863b0fd429441b38366094a00fc01f05cd082617887870ff60e4c2208649006a0d2410483f9081a0c74039831306160114173430988b606c422184e309ca1d2c21e8253049e00e4105814300e6072418480d101ae013417981cb076e1ddc41c81068393071404281c88613116c0d884e509c21d2c127843d0416110c01c8253028601cc18484f71032138c26f88a1115e23541118823038a072c00e804f05a2036c17948d591aa12b429f87b90ca21a4434e86690d261a3432686870d36121c16b809d09f21d9a46ac32308ea097c04a8112861300e4129838f06121d640e481cb000a003c111819e9143095c0d8824f08b610f4129814309ca2284159865104da1d8a184c30905e522463ab84068c870bac1f3889109a2135c32148d389a620841e442078406081c0c145558aaa143a468c2990581233e1bc84d70841154e0688252883b10742a948cd845a086c418807304ab035412a48cb81aa0412464c107026e040a3e5c16d0f95231e11781c4918b08943ee46a9915e1aa23e5c15d00e5115622a88c30f9522b614c82c3058222b42d648c3894614940a385269183013c18746d3841a072a305c1a103910d9e116821b0a661e6c16183670a51162622486d289070844241860a89b7032417588c10712136c26b82450b1210d2460c5cf0b9616342b4824509b210d245fc157117b0f4c204475f8a361d7c20448bb81920bac41548b98136027c2a846d38c7e125c36946c988421b2417f48b788ce150427b45f18be222d639a8374916709dc0a482be916315a42df487f8bde0f8c43f48af89ca19fa456c13704a11d260b6815d10621d22455c45b0e9522a623384f6914f126c24a875a914b006c01281c89147007c01481c89143148410582ac8f3311fc1a787ed0f32177c2f642fb8bbe0bec1ba47f58892125c3fa47c188921f023fbc4970fed227e27288849127128c2224887910e0e2a3a4c2190581162e1cb8393028a024406f4501896a189428085188b0f162c2c385a90c52224a28ec24f04a609dc06187490a39227617a83a305d91d5e3ab837491370da41c2489985fe10c42f785a2912f00ec10681c28a2f140c28b462586a21892046c08d03992256064878309b60e1a213c4d7084d224e1c384d30f2516ee2dd87e6912310c42fb85f30b5218a41c2887589a621f23b9c88f10ea20c40ae87730581223e0b6888d845a0b1a445c36906ee0e1439a85c68d0b0e1c34280ea9113053c07548878b5217da296c52d0a4d21fe43f8524910b099c33f47cf84621f3a3f0c1a10fc11f4609b80de8b1315a42c441b59062093c12881b50fa1076e0ed8182910708dc11c85509103156c433487f892610c243ec3e70a2d1b2e2e28623070a1b2c28b487b8a7e0d741d8841890f30f4c28786150c36187c2e285bd0bbe039c34e476787a61d9c287487786a205543cc40e787a60da41f387ff070e039c204487590620b0a439c68708b21a523b3c7670c3521c607482448b6302e405485ae8aa716c420f855290d321a415f486f850e1462436c36b06e9178632e80a901721782435c3d70906143a434c74310611de616387790585213e14c825090430f8c28d43cd879a1022196c36b079a0f9419647fd833a08f23e3c27b0c951de614b87cc8eab09dc15f46d7892e145a36ac36b079a0dda369c75509751b3e16382c3052e0862366c38f04a51b2e174849308751b262f385a48d8f141413d879280271a2c00946c5849e094c0a186af81220382342c5c50ae919be28287928c97141431f46498876110410484ac8c87145c3a383848c830b5c212463f892e146231ec1350b420b2a31dc41b086918662d386288013002430c463986da0dda009c013002200242d946378e9a1462318c0b901521742312c34d0eb50c36178830c8c33004c00885d08c27137c272869a8c1f016c0f8460d86c614d420c460b841e11ec3ad460986c614d426746078446085c427460384420afa049c09304b9180615182608bf30a8c12d45f58086023a2e0c3c504bd01c614d85c080df01bc03840158c8600522f0c63f0bf1174e32485f48ba3191c2f045cd8c6e174a2d9c6350ba116be31d86c68b5718f42e6458f8c8216ca24ec64b0b5d0d1631885aa864b18e42c742f7868a1272168c03905a1031610580c4840300dc10042f5868a0bda179c34505e50bb61a282f480630cf401842cb867a0bb2018c2cb00610bb616582ec8027004c192400980120c92008c0110649005636780148bf31b2c00a45f58daa00522f0c6d30029174e35780148ba31a1400a45cd8d9200522d9c6cd002916be36b80148b5719bc00a458f8d8a005218fc31f00290b46168801486330c6400a42cf859e00522b8c58f0ae10c5e2e9831680d3174c03440018ba600022d0c60d0b41166e30985ae8aa3184c2a8407d8b3601f2260c60f0981169e30785a688df) (ReplayFast.packedGroup 6 0x16a431e49638c8600521e1c3c30e191c1638286fc92c3000c023891b042e064c4afc1ad038525763e781cc92b713a438449598316065c2e6495192a21afa4abc18b032e16ba4aac23d12a7062c0cb85aa92a31a64498866309d2253e139871c929b24bc11e494b8cb613a413987008e3313a438c491b808e02b448d4949809a059c07f494784e61a6a48dc0ff02b7056c48d489b8146226a410c4d31041156e175815107aa156c31e494587a6207415b8408907f002c087883f00e5250e10582f69283029405985cc913702b42d9463d87ce226a19ec33d0c7924fe34d82710cd124e633f82630cd105360a684089157221434d4789927206c4455825301ae034407d892f0f12117427683b8927b029405985d0926313a438e80af04e2099c11e86770d52067449847578eae1fc2337c3e70cde1d1c3e1493b87ce1b1c31685a90f861bd41388670927322ac34c42fb86d2189c31687350b520bea49bc0a3015a174a49ac0a3015a16aa499c0a3015a16ba498c64703fa0d542e8816700b6043c091492f8316065c2e8492d81a61eba495c92b0a51216e1e5885a905306c4414492b87fe01ca494c173100a0942493c1b11052072a492c33107c124160b9816100e522ae48288aa924719dc2468489001124861fe8524923f034c081491d874e13da48ac47f1229246e0b380728f471fb411187a30ba1246601b82a90f991e460d48790922f066c02b802a922b113c2bc4855808e21540818777004a070a489c45b08d60bb201cc1b108b622ac40784a500720bcc47487b900e50bde22282f7087924461a584ca8a9b0f4c2a6490d855214a429383ff11e3129c039474985da0e4a367c7490d9d22b63be80371159239e04a825c8d171a2c47848cd8d162432042c68b01090aae34582aa91431a2c47348698d1621a20fec68b03f920c634588a090531a2c466453d8d1614f23b9c68b0ee51d26345874886cf1a2c1b344558d1611523e5c68b0f9506d634581b48f9f1a2c3e747798d161de2367c68b0d9d0046345801084331a2c10c46078d16181a402c68b10611dde345877685531a2c15447a78d161e9a3cdc68b0f351f3634588288f7b1a2c40247b58d161f32369c68b0f790d5634587b485231a2c14840718d1601c2039c68b00e5057e345815e862b011416f83550629161e39b84208a9b1eec3ff43c987b60f22289c51309be15322bec55f0b32094c12780c304ee03b415d803b0da5061e1f38586800300042be8186870b0bac1c248b3834222ca487c2d708fe0dd43ddc7bb0a1d22ce0648246913b064c44e4785832208f2385c3e70f2622cc20446e988360bac3c285c88bd70f4c2f585c88d171ba4272868a8e0b108c34843c38e160f0c38248f1911e0a44478490d91d20a7c039490987620e8417940eb825e03aa42bc0af04791c8e1b4872290a717bc31187f50dae0ba4429430d87460c320fec1fd10b915ce387871b08fe1c720fec00d121207f42b9813f10ad242e15d81570c9924260e9800d0312183c12f8207027e01ca35ec6b70d7a1ac436186430d75241e34b863f0d2924161d383b705e518e604d863892070a4c12d490188ce131a47fc4cd065e131a41bc541106d231622b84ae916308bc15f48a78cfa139434f489d80c207da2aac7350e7a1552432c469068520de11782c68f3307440f8478782220972042c033058e0b0c0fe8085106d1b3602d81f4893f1b3427b42af84ba0abc12f447783ae122424f84768a030ed425b426188e609821e4c11107910cee19d850084130e7c10441e9867607a21a3c3470f0d1136226879886830d044534625867618921f6c33f07d9201601b88048fef11243fb4823891a23123f6c22310c9172622587ec861f118c18745b18a6e208a281c4530b910cb6281832c80df01ac03740bd817a16c2004c6e9001117b601c889c85ef00e417b42f580720bd2176c03905d913763c1858d09b90abe10182ae8adf106c1b482eb05ae10d41bcc8b106f1109617583690836112c16b84250bca17b42e2856f0aba0e241818379018600ec04c810291fb068431d48fb916a1692444c1d704bd038e0a180e28dbb032444444b788ce14fc27b44238d0e190c34743c38dba190c37c41e9896e0f0a08dc41b0896108a00ec059000a00a400e81e903de097404783390236044a47cc22d07e923de146824e90cb064c432430787360c1c1ca48df91be07140c485d0815702ec05585b28c97124c22245f38be618a43254759806e1d62179c03905e51dce418885100e50a7e0d6829f049d1b9626f86e48a7b14f43b948f580860732479c4e10d2523c616082c304361f2a321c44d092e190a3f2c09d0fc923be0d5843c8c77112c31d48ed87c61d7a410c82107351906225841b0c8115fe225841b0afd23ae20d844b05ae22ec472842491d3094c0a1824e8d9b22ac0d880390d9a0bca473c2c705820a6c3e548e58b5217b2471c2770a510e362e484a305e60e342924037806a00dc12948e1812a180246fc1c5003a072a46ec2230086064c0e648db89c61a32187c04b05c20c3a150c2a110a1236634d88d784d619a2070c28d04a21f5c04ac09501c110ce24b847f0892162425d82770bfa093c2f781a1086517fe23f83d3097617fc287474f85e21fec3a783928b1313e423f85888bef01e4016451d86d20f9c2fb84970342))) (q (q (ReplayFast.packedGroup 6 0x13cc00583e1084a143420680330f3a0144235854b044a08740bf8193085616ca019c00b07c2100c21284f30a1a184c44f84e10c26139411881fd0d0e1a4c2d98047015a064c019821d02920f1434b844d0d2914363098271098913ce2728650898b1394334445f89ca24fa21fc00b081110ae051891e884f17a42de842706e910961db83a708120a04309842301121d02211c4e50d1d1026272867c88070f84201894f0d7d100e35f8409080510360c8885688131a640c8823d015e198a201c71d04e219da1f0c4df06750f1622d880e829b0fac0a640698576102c0fd80688787056415d807b08150e663b2868c871713a4347433b89d21a620f6c2170f31048e091812700c607b42e083e0827f096c09f825e85cf19e4133866a85c30b8421542e3889e0b5c47d82fe827f04fc089421581661ff2008c10f11120042034c07b00d20cec2c0821485a3063c3cb4029807e00a418842cf8c46160c17883990186091c12181a109aa192c28c4231814624b2011c02305c906ce286837482a313e4435834081130f9c1e982fb108100e62df84d10b0d00de24981a1087d00ce030812b024600ac1e289248017002c405871f001700e427286bf0072002c01b8033009a13b404481b303621f34474894300e5022601b804d0072002c04480a501a2163a044c00b006e014417687eb00721c1c028804d008e00cc04487170d6217440d488cc8113011c2d5877f01e6255201bc039001613b401b870709da054201bc089001600e41688037059e0bd435e82310e0e1bfc38b870f0de6147438d42318d7a11a4118803f032e0732167c0d709e61fac3bf840881131c1c00582ed0fd600dc01c82cf09d60f0c04483e705c61bbc36f871506d20b5c1a7889107a61c62171c2e30db2147437042e38c861c6a167c2d1059e08c449781cc85a30294068810284631f3c11880d50f7a232a167c71708be111c387808907ce1b8c16782e30132029417380c301aa197c3e782d085cf094c3bf81a10ade16ba171c8c902061f3c06180d10cbe0b460d081c3030a10944ab42cf8166065c46481030f9e030c33081c28113252c05786b912a900e6340800b0d3200e40448690843b119c3c54039806e0b4401c40898d32002c34a84e3011200ec023804d00a20bb43f5821d0ab5022634c80370016138404482f5059e1e742358803101e00fc1898029098a1032167c68d0d1e138434986950d0e108c2ad842508ce0b3c0c280d512b9022627080d70fd6041448982ed0f7a0e5403580890116100c0e68815063600a4173421d80161aec34c803709c20b8c06180d101aa01cc14f88af04f6087440783c3088e0e2c37d86eb0db61bf416b834f0f8e1864182421d853e22bc13d8505035a138429d8467043a07142f5866f127606242d745eb8df61be437586db0b561c040c485eb090e19ca171c77f05c6163e3de810085c7028c49a82e30b1d0e2e1f386c70cde18b437785a907151b9623386e4859f1ae417a81030efe02b449a858f059e200c17142d18362035c3f58611104e1dfc42a82d08d7713cc05186ba8dcb1f3c0e5438b8f860e2c17586d88c7b11a431e46bd80a2118c3c8831306220b843bd80d1020a022c3de46bb81ae13cc3f5877f015a0b4235cc0d10146040a358c6e30de62594354442388461a52192c643064919860d0865f8afe0bac44346578cbe198432186568c7b0d8418941b381ae13cc1cb81b3014a102605982d082a318f437f83e70de624c4331815107aa0da420485d70b8a188c1c380c304a213a413b88410e3918f606b84f3036624f22e6c07506a913ce06b81030202020c3de44358696102a1e6c3e50799002e005880b00161c7a1bcc66709d209cc39040f58312070c10b822300e5002e4a884e500161a4202bc36905ae0de43fb400b92a213944a88789001603d43bf86810d2a0ebc1db83a700ae156c171c3e7013224cc05680a3064a0bac44584df07a624da02bc3a70d1d002e4a883af076e0e9c3c4800b018600d406880d501f6015c35d86b50d621af435983e705d6119c3e787c302fe072c0e685cb0b9a06840cd85690c761ae202bc9510f12015c4b4869480af1e2434a800b01f603540688035018625441d783b70f120b8c1f380570db2190c17586f10716119c3e785cb02fe072c0e685690b5e06840cd857f0dd9015e1f380fb01f20354068803501860edc1d387c30b8e172c2e287450e6a15a42eb86290d8e1aa414f807309e61f7c12781a1086a1c1437283690c8615fc31e805700291c161f3894480af0f0c02b891710b604aa31ec7cf039a137c2e9819b0e2110d6223846108ce0f0c20d851d086a0bac37044f381aa00d406183e70f861d1431480fb04ee092c3e484f303961f3c34b42e381f603540688035076e0e9c27982e30fbe16ac3e688dd0ce609c426f870085c700d412581cb0f9e1c12005c951075e0edc1d3878900161aec35a86b10d660bac31e85cb0ad2094c0d0863b11a9002e4a8878905c61a540058969875e0edc1d3855b8d1e1a1c346865107ce156a289c6430de1002e12981ad00162524039810b8216025a211c4230d2d0b8e3bf85b3008e0b8a198c2650ca10b8e07f89510efe00dc12887bd0eee02042d983af076e25a401581cd08c2119c1718331066607dc289893e92d3064c4b3c4df127d259636382eb0c5a) (ReplayFast.packedGroup 6 0x10f4484820b09ee12b41568073018a11d413886690da6088c0fa415182961394118869a8297139434d8069084a227a098c67d05020ae434a845b04e6194434486330d0609c423f84f90a322074249849509360f8c0a9886b0a1e0f2c1e7859b0b3e052c0fd8211096612d40a883ed02621a3c01882bb0ff61a1a15dc2d70d920bfc26c872f0b4507ee140869500d20aec2c885950b8a15ac0fd844f0d0e0b2c1b941fb88b618d425f8427069610440af81af0879052e0a581fa82a70f8c24d84930cfa0a0434a845b0c661a0c03486150c42186c2cc85a70b7a17a40a982bb042212cc25a8427083e1a1c19e82cf07de1a3a20fc2d70fd20c1421088cf007a107c04d8000884f242421d41538c3617a42de86150cfa0a0434a86890c661a0c034814b02a60cf42b382d7089e1084467841f11710cf62e286330cfa1a1c19e837387620b3c391868e857311fc27c8069092e112420d867d050218fc313862b0bce15a42b585c908421fd425c868705a60ba41a5846b07620c2a118c47f09f210b4224841b084e162448382b90c5e189c31585990abe179c39e85691032108428787c1030a0dcc0d08230884f0a0415a84330cf91096139893f0c9a19441da81fd02d6226c08383f5008e0f342d9435387260e5c1f180c3103a1d341a940378b9e1d142c68629006e091a181c2d706d20bac18185a50e6a179c0d9427b8cca02a413d440382be04a21fac1fd0256049c030810f0b650f361ed83df0021042e06c810a878711a43e783f500e50d462f787f90c750d262728716833b06740c785d0868b11a43b4434186d20e120d9c1b30b910cfe225856e865b11fc2e4431f8646211a16ec753050706440c58197068902ce3a9884d047a02bc0598251049e097412d80d503020c7c0894069850601a4348827112b50a0e034869112b601a414182670d4d0a86199802a850701a43488675032209cc20181fd0bc208f20fdc1530acd01a60fd869900d2184a13dc3cd0cc907ee034807789ca1e82034c2830d320acc28a800b050619340ab86890d0618d431983d309f2141c034827304e21d7c3288885127e0f9c1f583e50d1e138434982dd0d2e119c11282a10cfa01dc27881fb086a0532034c2b30a2a002c14183d300d2061413b827b050219fc33e824f04a2068414f87df03621a54270869306921a5c23388e70c6a214406d87cf00e623d42d942dd87a613e4196886b0c2e0d32142c6310cc50a0e034818509ca09cc1388267047a1aa40fcc67706a2198a034c51505660cfc1f084e500d1053627c84cd099e124c23c88750a3104263a387be80d31a6c1e9800b0c9a055c34486830c6618d40348277050209ec14282830cfa22bc2708251049e0a7c3ef8693018606840d8869506921a5c233814d0bc6157c3f3809d127e19442e68108829b12c40ab86890d0618cc31a88bf07ce1a3c42880db0f9e01cc2d9807500860b740e6819b0d2501a634d83d309f2002c32681570d121a0c319875f04e20f941f5866903f207ec205834b09c21a4c0a6832d0d2e119c11284cf068211e443a806883f71a6c27c86890d0618cc2eb85e30bb2188c2cc873d0a32242c2878493041a11e424189010d2d07e634d84f9001619341e981570ebe0f9c34782730ca222ac13886690d121a0c31986350a96119c150867d09e201de3348225096207f434d84f90c9a055c3af83e70d1e0fac34486830c6607e42eb85e30bb2188c2cc855f0e7a1464485850f03f611e4396807701de03b404c80c30f5e22742d941f9844a12c427c875f07d60f941f1840b0696109448583c300d21cb431781f90b1a209412342a188ce12c427c81570ebe0fac14f84270bae178c31185990a32242c0fd872d00ea0a840394427853e089427c81570ebe0f94205834b084a01a431786270afa1cf40d8850f08f2132425781d70d9a0d52212c4f90b22164c311873d0a32143c249878e86a307f4318433f80160f842a48699067e0d4414082770e3a19dc34f8191047a1f7c31882730cc50f3605c85d2867f0cfc1a8c2710e390cfe32781570c8a1c7427c83d304e6099c33b86a90cc60644275870f067e175c2f185d90c46166439e85190576143c249820d08f215cc3ee84cb098e1d0c432433f8cee1b441e984f90ebe0f9419f840b06960534196871b044a0d0403486270e7a143c23c84cb03e6133c0eb81d111890d0627c85910b26188c39e8844865b13e43af83e5065611fc43a834082130f4c27c85670af60b742eb85d90e6a1cf431c850f0212121423e832d0eb50b762b685b707a613e41e6840b029a1d6c16e847d06530b5c019c0330a1d05362428329103d01a60a68068865708441a8859705750ca6194832b084d108e0d28694868314641a0851a880709cc32e43d186aa08ac3a143c588b6127a1a6c3d1069a102a1a0c3eb06810dde469837680d301a428c423181de225c15d400b80161b0c11887210d3a09cc1388667081a19ea118c80d0017002c11886b70e1209cc32e8691015e1e143d44037806e1462118c00b09d21a42005c00b09da002c27186988113195c32d400b87c2002c35986f504e61964138868d081a19c2005c4030016206a019c4270c35002e201861304e6100c30983d309f2002c212843f050200cc21183e706d20224420875f0c4e052427287350d0e20d43ff40338806)) (q (ReplayFast.packedGroup 6 0x24fc12e88430f5a21743288111021a043c00980730b6601f445e840b0fe20f8c1a586870a560b7c022830d095501f605982730ca21aa413b825d021a18d4283893f0f5a01cc088884300260c9c087885d0b66055c3418689047e178c2ec855f00fa033404c812d80b6010c09640cd87a61cd431c87e70daa1554066847b0ab101f649f86a904ee097408686350f5a01cc02d810f10ba16cc0888843002604bc03e80ed013200ec096c60703260a843ee401d816618d402a82770a5e14a4293890d07fa1284009826706b602cc13b80550c6a141c3548273127e17e412e865103fa12341e8810f003a16ca075c0b30d3101f609680ea80f3015405982770c6a141c1398885127e17e432887ad06aa210c0fe805b10c21e1c0af80130b660f7c1ac83f5004e006c19c81eb011d017634c831d0c6a0a042948527055a1a3c1f184a309421a5417a801300ba194404e83d911160bac34383b10365017634c82810d1e18d41568371022e0f7c0b7887b0d0e0d042e385e700ba11e424585c90d25017634c85310a4e18d418e84a1002619441ef80e500b90156059805504f219f202ac0b30a0e09dc09886a900f21a6433e827d04fe0ad415b827304e224fc42e86510d1218cc341869110c20f4c2d9801702fa135426984fb09fa14240ff86970c4a102c2eb85e30bb217742c187350aaa15ac1ba84bd097e015416c88f280ab1d6c2a783170ac617ec02a83f100fa10bc43841ff8d0618cc34486350a5e14a429383e30942129c440868f07fa0ffc0098073064e212a0bec507127e09cc328885d10c216cc00b869107a619f40ff869704820f4c34186330d1204c430a861b0c3e160c2de85df0c7222f4205834d10ee1fc41f1834b0ada159c29585d50b3a1544441849304620da4064817d098108c6343868f05de0e8c0d282d3059217fc223844904620c2a120c50f08fe23ca0ffc3d30c6a14bc294852707c6128425388bf11021764347873d07fa0ffc287801300e611e41ad82cc80f3090435480b30a0e09dc03c84d3056a0adc139893f0a12142c32886990d1219f442e8861050214c413e827f0b661a3c2948527002e03241f1849310ce173c2e385cb0abe1cd42b580ed06ea12ec25e82fd0bed01e612086a90166141c13b82b5056e09cc49f86990c6a1a2431986830ca219f442e82810a62218413e827f0b661a3c2948527002e01841b480c907c60fec24987c30d0a173c2e385cb0abe16342b580ed059e159c03a807900e612f410281ff0f6d0b3e45c888302fa11ba120c2410d510b363e7873e848302cc13b82b704e609c434c86970c6a194433e82810a620ab40b788e30d1e149c18e83e306d2032425080130d0a0f7c120405d8a6a149c250852907f60c7415687cf00ba1824233800880bb14d429483fb055a1f3c02e860908ce198a02ec3570a6a149c253852907f61e9415687cf02be182402e860d0576119c1df42cb82be0f7c39d42ad8a6a14a429383fb11e102ce15680b285771f3c41e42b9878e1d72157c4e50e3d0ab61388273018909163e987c50eb905f60be8244850314c43d241f989ca07e2062c4e50189090604c865107ea19a20d3c1a7030508e617382710f55061e234818684631a54178868e834b0f3c436418780a21e32017c241048606940d1802e821303241f38108826308c409886988213061c3c18109112904c627482310e3a02cc11881310d31018e0318402826308c4098871c846f1234267423189c6139400f868c80170ed4005421d89da1bca108c44f083d036e06d87ae803b0c6c00e415982b20caa034c27100d107ee22e81fa803b01ac00e406984e601a2104c2cd083903d622586e88007000c48d400d801a03d20fdc3a5100106ce027863c82a705cc424414d815e226a011c335004500d601a80dd00e5052e4418242826309cc13880c58cee07e43c2406984ce01a445540b384ce1aa2034c653081a0b9a01ec2dd016500de42687cc803f138426f801f09ca1a4a00fc613018a052c034853f003e00f427286350cfa1a541398651094a057c01b83a1113e24fc23b814d082e104c1ab8130829b18d40af83f907e601cc009836307be1062098c3db002500de0348635050209cc32884a502be13e4233853f0d1e00dc179835d10f624fc1e58225029900de064843b006e124c31b81f4807b13940988694803f03140a9842d029613e423380690a0214fc28a84e50cfa0a04139865104e2227c49f822503f6007c0d9835d099e13342468489095e004c1058786803f08943198683083610b41b8868f05ea0da426e8237047200f4343835d06160d14267848d003d00f622588eb007a0c0a0fdc3b107421a1c347844b11d60c0c0c2803b043906ce33e8281085a01a428a82b305da0e4c1cb835307f21d4415788ae807b00f4000415380d2139439984b70d0e0e8416b868f06d205442dc85e50365054617585c5102e0d420a5c0690a021922098c4670a7e1ccc24f40c589ca1a5c272869309ca1a6c23f84f902a2052c27280690a2a0dc434186330d121a5422d80c50cfa0a04098862f0c4e18b42c687350bce1cf42d4886b0a1e0f3c0a981f50d1e07ec343820909ed07ee16b844f119e108404d809f083907d61b480c9048e1fbc1c4415389ca24241d0844111661a3a062c45b09ca18d428a82b3061206c43a5824f11d2) (ReplayFast.packedGroup 6 0xbc60cf853c8503067c14042ef833e1dca176c19f068d0b9e0cf836684fb067c13e42e1833e1f2a0dac19f03690b7e0cf87ce85bb067c3bc4219833e086216cc19f0ef50b560cf8320859f067c18c42cd833e2012165c19f0eed0aa60cf82a88593067c3d342bb833e1e6a15cc19f0b590aae0cf87b48523067c1484071833e01c2039c19f00e504d60cf82aa80fb11a41b088c080730f4c22782d708fe00e426984d700f9004e2168012819b10b4066402d805a04d215bc8ef026902262168088856b20a409a42ad8fe604d20fdc1fb02690a864938134851f0bdc09a428b878a04d2144c74f02690a061c6813484ff0c2409a427d88aa04d213cc7fb026909be461813484bf140c09a42418d9604d20dac1b5026908e62528134846f12a409a42318e9604d20d7c1af026906ae0d58134844f0bc409a4225887204d20d8c1b10269087e21b813480e310b4038421d88ae04d2108c4510269083e22d81348403117409a41ff88b204d20fac42d040106de21681b683df111409a41ed888204d20f5c4a30269077621682f483af10b423641c9885a0bb20e3c7270269068e229813480730b5c1e9890f00720dd20cfc63509ca191a0cac2770581057e29b852882af014406b892902ad056623584f681f3241407c877482af0e944174155858e0b0c113829081d7052c0b687cb052203aa0a5c2c3058e08cc14841418f3624aa09ac3490d2903ae10f82c0806b0b1c16182970555004e128803510a20aac15f81790fbe218c3eb825b063e044c15c81dd063603ac00981f6825b11fc22784208247206c35f411b88c60b82069c0d3072d042616382c102e60a42078c4650f2903b62bf8739023503a607880910fa1037e34d826d0ca1033e282886e818f0f64287861f013a15741be40b38f4e0814294814104b901160f5804481530f4c27c83e706d20424064888110ce0a2c14481550b9e171c2b3858d0e6a1ffc04f82ce80fb15e4287407589f611f42874063851e217a02fc4870651017612787b90551011604e86dc800b001400780cf033e029407f40438bde188c3e087e10c7d00c60d4800c805f08e4360866d04d61a82015c02b0022110a015c02b0d3100b60d8889280570874008c13100221a74008813100561ab4133802c80570044098837902620044015802d89d21c82015c131002209c433d81fd0f0a02e4054849c803b19a4137865080270f0c247401187c201dc03189470ca224fc45580130546018c49f88ab0c6a251c32880130f4e088c02d8075054e0a94008868f03fa1a6427086830d1218cc00e867d019200ac17c846b00621a5c017869102ae0f4c440823107d2027c01685830b8a091c0a581f50846159a018c46b0a5e0d8422a82bb036e05f2015c063127e22ac31a89470ca2004c3d3822300b60a94008868f06d21a6427086930d0e0b5c0158697005e1a440ab83d30ead00be0fe86350a62057c02185b3021e01f2015c01105e6018c343868f01921a642708693128e19443418633127e0784455805d0a061a4434a83d30462112c26d88eb0136027c0d18000802707f431a886104b61e1c12e85b303a2075c009810d00c201cc111889d065e0ccc2fa811900550046031893f1156251c32881fd0c6a017c031869909c224fc45589470ca207f431a8371002211ac1d1802f054a1e9c111804f006200a417881b7039500c60278223039900be0fe863510c2096c3c3825d0b6607440eb810d00260c54039401180c619f44a386510c6a1a6449f88ab01ca1a1c0088697005e1a4429883a10f4a0fdc1e48395054e00c406f401183fa18d434c837108ce0894297805d01661e9c02280c7032616cc087801104be0ff449081ef0946133c0ff808b0122048a063c4670a5e18d405987a7008a016c11281f70c1e12240098921094608040e440b383fa218412d87870b66075c00981931045017634c852f00b9018e059807680bf0a8c1aa87b3108621843c3825d0026017c2d9402d82ae03942ba859101da00b44854043832601840f6815f03e207dc0eb848f065e0f7c2fa841507f601ca018c10f079a218400882a500c500be00e83d302b2055c4a386510d0618cc49f81e1115603941a787f10bae178c2ec85db0b0616642af87350bce169c485820d041e00bc12380ed034200ec018869308fe0842018c461038d00be39e834f07a60e0c0fe86830d1218cc06180c7026a15b42b385a1005e00c402185b3113a11e42aa850f01d213ec27e830105aa16d2021c73507a618d43d78043013206543f18692805f0f4c0fe86830d1218d4319844d0d26065402185b3002e220c017404390c21ebc3d380990e8611e42aa402d841e00b2015c043032600aa02ec12d00b908c62dd883a81d70f043a4407780ee03aa096c6350f4e05bc1b182a5054e14d423382cd0e6211c429182cb025a004a102c0730f4e1caa0ffc3950bda0e6a0f5c5770e6a06ce04e856082fb1ddc04181ca825f0f8c1a0412d87b61cea03ec3cd0251017e02f81190259007603e801d01d7184c34c407d89d201f2066c475040a12aa03ec01d00f31a6c272871c80ab0e2c380401d826202cc34e8267016600741c1805504ee039433f825d012a094202fc05f0c0e227419785f4808b0d6c1158236803b099c05980790d1e03ac00e86970d220f4c0ab863500aa141c13b86a904e6)))) (q (q (ReplayFast.packedGroup 6 0x56c0a682a9020203fc00580510719019e08b806680d3154c2d94067866202b433f403d809a05d4082402f807a035c3bf801500ce01a427486c112821e1411e866d005e256413a80db0ca901a603380150d01019e06b877f00d2095c132826704c60304198893900ce25842d940c189d219e413d878480d3035c0608131055e1e7c27480690d55030633f80d7015b1e7c044c1310d390156328814d129100f600a86b5007a09c402a403d8112005435a80ad0d4a0a8c01e868e815b0994131868f0cb6103433940a385e608c2044c0150d6a04c438140678fb206b41dd4057842e257a01ac0cd0a5500961ac81d6802b009401a80150d0e009401a801501ee0c34394403581ee065c028815708d6138c27083b703ba00a2012c0f7036a0c3434c4015802a035c3ba81530efe0c0408280ff074e079a00ac0f700ae03440da8057004a03ec07c80d5026a034417c80f7032e0d141938089006a066c0c68015033e16aa01ac05701aa009407c80fb0112065c09a8327068a0ebc06180f7030a019c01a80ad05d620ac4728640811304d42a0830304960b12033c05701a203dc4a9868e806b1c4c321870c804b0a840128173051d009602b80d5026a009416682be804b03dc083802500ae035409a80d105f2065c0ff80350ba202240bf4035806a07fc07b8107004a015c06a813501a2065c1938203037a23dc3548067015e0bc4051818911b1019e02b80d5026a03dc01280d105f203040c8818b059e019a060c0f7004a015c06884e30181019e1b280671059080e0bf84e509c6028c06041ff916e03dc02b80d1036b24bc34c4035820e015c06a8135036a092c0e580f301ee009402b80d105f2065c0448341006902262e8818d03ad015e3ba830102a6041404486ff03fe0d1c37980f70eea0c040a980ff109e1c7c04c819701e61c6c02b870f03321a620ffc0890eea0c040a980ff05f20dfc1c6408982a60ebc044834482a703dc0dd804d059a0932044c775060203fc044854104310226427819704a6068404486eb015b144c37b408981321dfc0cb80890e060cfc4084089832e0be407b8025014602241ea809902a60bac1f3888a814702b449a80a312c50226044866682a703dc01285ab061a1a3a07bc15301ee00d20cfc325093903de10180f682a7054c0ff81ad0602067c1508104833f07fc0d6830101aa092c0cf41ff83fe070c150c04d051f0b3401b41cd86921c6a0e3c2750e39054e0e382cd057a01340e181cd0352092c27a815303cf24f434c41c781f209440dac0d5033d065e0d882b5032e079c0e1419783ce0ad40e381b1036a01b415082ad061a062c0cb87d905320a3a150c2a1041e1a62147c2d5095a0a3a1adc17502c601ca18ac0a310c20b2415282a702ce20fa10dc35b1065032e1b780cb070d080e10d830081e708bc0798349058103ce1a48202801b1e140c8831503521dfc07980d500190ef60d888f682ab0d040aa42ef859a201c177430d814a034418643bb81a2028c4a4810b00e502b605680a309390ee61a9833907250ed6148825a876711ac19484f687630b04161806f0269080e1668179006904e60fb81f3010204e410143ab86360c8c24743a982ca05e403940bd875207f405e868c87531a8c1338398874b09c41cc439f86b20c5a101c20300e505560aa82c102f20a421a1c221099a23fc1a1808b106d0bde194833905e502f605e878481530e7c0544209873e0822109c39f042507561cf85b4822b07f417b82bf052e0b3402d81f103aa123c18d8337022a04a21cfc39f0dcd0e860c581a90fbe23a41668135009e070a1b3c37301160d9a1cfc4e50d110b8e17184d70d910e6e0d5832a848b0a8c12240d3874a034a1cbc4050a8d0e3620283b8871710141e04389880a0ef21bec40507750d0e202834286cb10141b2437b880a100218bc417062d0de6208831686e7104c18b4367881e0c5a1b1c419062d05d60ba831682f305e418b416382c60c5a0b2c165062d0d7e1ed831682ef05dc18b435d873e0c5a1adc3b3062d0d661b1831686af0d7c18b435587f60c5a1a9c3f7062d0d461ef8316869b0f7418b416b82d60c5a0b7c16f062d0d262a28316868f0eac18b4345876a0c5a1a0c543062d0cf629c831686730e8418b433587520c5a0b8c171062d0cce29883168657089c0f6432987620c5a193c53305320b12111c223042e01ca07bc301035a03dc3ba41c783ce071a190c5bf09a21cdc096431f85ae0dec26b812c863b089c2c540698a0e01a218cc18b0356087446343178d2213943834315800e003c11e84ed017d09f6155827c861b054c166825085bb06c43dc8295859a0ab2144c3d90f7606ca069c22701a507ae0f5852484ab0a4412e4219845e0b7416082950601079e156804d059907960f381e5097507fe15e82550269076643f85b883a7188c1d1885303fe0a220b0c1af00e504260aa810902c208620d3c1d9034d04fe00781d303fa04fa0cfc135057d00d60cf803482af067c0ab40f9833e03e20aac19f02a90c2e0cf86ce81d7067c075414b833e052a0a0c19f0281004e0cf80128167067c059415b833e056a02ec19f00b904260cf810882fb067c0be4205833e0812184c19f07850c0e0cf86e4856b067c15a4301833e2412150c19f05410bfe0cf868a85fb067c45042f7833e21a217ac19f1061) (q (ReplayFast.packedGroup 6 0x138c270868d0d260f4c23f850f0c2a074c006868e80cf0174299869d05661d8c27c83410d2e125c27084430d260f4c23f850f0c2a188c429887d0d1d01760ac868680b30ce401dc0770886138434980390d2e150417c84e31152119c02b805906fa00ec140405980ee110c270869300721a5c2a082f9045e22a42338057050216c403887d505d9015e34e80570c9a01dc22184e10d2600e434b8467045e15041e982f9106e0b040a4827700b21f9432880eb05c219fc105834311ad016627c85b90b7a188c30d85db0a32143c205849308f2244202bc0770d3a13e422184e10d2600e434b8467045e15041e982d7123a1a3c1b483e706ea0bec2de85db0e1500ee2708693088614cc326833907461a1c01c86970b62050411980570ca2053c04e87e50b8616fc2af873701de190401d860480af14cc17e40438a0e037c08b826b0ca2004c110802508fe13fc02186150a1e0f4c46d40438d3a125c311804300ad00961a0802480af1a7406788a680ab14cc17382fc809b13cc3314047855e1a7201bc3e50a2d00d6276869a80630a2c204402f800e1a7a016c0750a1e12140ea4005826a0704002401f8976007c25c402582e20b1a011c34905860b040b282aa803f01ec109400f826a003a00ec2010735004e2628676801b0da41f38240800f1a6400981910cee00c400381ad003a0ea400f802d0019004e0188007003a00bc34c81a90046193c274871d004a1bfc009804d0d51009638f84e90e3a13e427686f309d603cc11e857305120a1200ec699000e06a4018802500460074274871d006a013407086a8806b13a438e86ff03ba06840c28191037606f40cc86770e1e121c07686e309da0e24014401d803a004c3548699000e06a40268191006d004e34c803105de001c0d6801f004a008c14682f510c613ac27684e9057e24bc0408012805f1a6400381a9035a00c400f829909d21c740238035005e218c49788d10a3e013435482f5048a1dc2026c26d050a08f2017c047006a01ac018884f003e001c0d68299001e008c04a837b0ee20c8c0ef802e808f00c414c801f000e06b44278073026e0afa01ac0310532057c03580310d32009414c84e90e3a001c0d48035005e218c497823d12060a1413686a8805f00c434c884f00461abc01787850d5200de0168676805f23843cf400f867a003a013c349001f0ea4162400d857e0a3435440078d3200c400381910cee23dc0174007803e008c0e18007047a13b4318801b017e184436240078062007c0118007038613a438e81c5074223dc02986a9010601fc006826b0ced003600784e9001a13ac44781f70986045200fc0230c9e009c00f86e3004a008c19d80370e3e04d438e82210cee08bc4278297028a04f401a8601007900de09a8037052e094201bc71d045e1c6c1108677026a0a5c10680d901ba04f40ee8037035206e42e884330e1e0c3c08d832f0922098401ec26b0d5100de06e80d90eb1007e34c8025006208bc38d8135052e088433b82f910a21bfc47481bf037213b437984eb003d00c601180270c9d0096011864f004a009e01586be804b008c01280270cee0ef4017c6a9005b09ac00e4027852a12c40138211044206c403687ed04a6093c14c802d0c2217443d1818910b2020c03f8087095a07bc1c8838f03ee0214288848f072e0cdc1bc402d83621b143c28698804f08840d888df0396184412782cd009e0bcc0f640258e3608740d8869911d20b7c0e2892f0c22009435f81310e3e00b402e82f2804b087416e80a2804700544a8401f8dc612c438781d70902182c07a401d86761c72005c027020d000e0178003015a1a4c00e868d004a008c0268175006e00c401e81070016007c04c81a103620ecc19f86868063000c1a28698803f01340358031044605d4068800b0b6606c446e8059003e023a01bc9670d310096098869d00060ccc34c401f86ae009200ec037003e02d405385b3008e035401880b10039011e01b8003068e00f43de8104806f0134011c9190111007e0018347003e0134011807301aa058c0804023803e011c00180ad035a008c00e8069035a06240e781828047011c028834702d60d34080838100460b94092829f06361f6a00fc003068e040c464810701a205ac00f85b30062007200fc003068e041c0b5801f0326007200fc003068e2324083817500e605ac02b801c8007000c34c400b81aa034402687ed006216ca001c4e3000603543468699003e1a740558047015a1a4c005824b05520c0c34b80670d0e0edc23588a502fa041a005c0ad0156011c3468699003e1a7400180d5018600dc0d8827f041e229400540378d2600bc346838303ba00dc34382eb105601542e586970ad223f4181405585ae106c2248039069e015201bc3b708d600dc1898029011902b6270869881571a3434c801f0d3a000c06885b31232013405584610f2102ae00180d10b6606a406a86990d1a007c34e8919009a0c0c34b802f0fbe0e0c34980670d0e0edc3ce846b007e14840ee82b680cf00e4309400b800603443ef85b30016059c01b400b8016093a02ac69b1132124c296400b808e041c3468003018606840d88699005e0edc34382eb1056172c2b4857f11e5000e1288253035a06a400580670ca2015400180ab00e6042c2d9400b84a606a40d6802f07060054033865100aa) (ReplayFast.packedGroup 6 0x324022823c819324f403a40c782560132061c3d300ed0306139804c817b019c02c81df004d000e0018698816b04c435f405f87a6017a059c16b009902c60f183eb03d1007e099801e80f701ec02640ad869a0132052c1710099008e1a480a5004502ae1008051003a034c16c40a783ca206204fc059013d02961488179029502162728084802f005c0e540a3850608f2050c059058d00ae01d86a8802700ac00940218042004a002c1e10009027e0aa8012813702f400940958272004a047c2150025023609f801280c7018c009408b9112004a044c1870025021e0ce8012810b078449f407b83fa004a03ac785002501c6409801280db180c00940698f02004a033c76b0025016e02d801280c3018400940598442004a02bc1f3002501562468012808b063c00940438322004a01fc7250e3500ee1688012806317cc3e0402d83a2004a015c0a50f09009e0f880128043067411e819d05a207dc01085d0804b1394001401782fe06da007c2710d0100361e9850e8007000c34e81310d021a0c31984e109be01dc221869309f2003c32680170d0e00341d1832909e21a3c05488790cfa11fc2438697002608a4185883901be19fa00bc00f0c9a000c34e807709c21a4c22181310d020be400b834100561a5c4548467045e016417b868f004a19440d985b90b0600b4018823903da032401381a104ee091a016c5c506d222ec0a8867c804b000c34e81310d02005c0158697045e0092015c0030d3a04c434080170682110c007864d09c21a4c16b82f900ee13e4319847f018e194417f867f008600c410784f700b20bdc34781ed005603240d085850491006616b84f908fe243c28784d71229005e001869d0262015c340400f89c2000c34e813100321a02001c00f0c9a005c2708002802f003c326802d068a137c00b402d8d0e0edc006401791b6005c34b869b007223ca00cc00300320edc01d8686801f00fc007800d007600b4347800f001a00fc29980170d2e0d4c271868d0a520aec0bc8367062e0f2c1a584e100ee0ee434982e9089e0b5c23f82e2805b110c007803f0a6600b410784f6805b00b433e800f001a005c34b86331176171c2708693005601da016c00f001a00fc29980170d2e0a64270807709ee093c3be869308fe068407a8224801f138401f800f0cfa0a6401683390d1e0ca434383350d1a14cc00b86970c661a4c309802b0b8e0a2c0978528801f00b419c868f06521a1c19a868d002e1a5c31984e10d26184c0158585001d00ae16b83690e6a179c3b68375034a04b404f809b07ae0822007c02d06721a3c1948687066a1a3400b8697001e22ec2e384e10bce0cb4349400f807e00b419c868f019200ac299820f0a5208dc1aa800e805b00b434383ad07461a3c02a867d0d1a011403b4055807e14cc4564045807e011402a8650805b00ec01f402b84ee0a4c12182350cfd005e29788a9002e137c34d4017888600b434380170d02019c1b88069005600b400b868107060df411785b1004d01a60168687002e01a4340402b805a1a1c00b868100561934034c03b068900ae22180170d020a6433e82930cfe08d427f827709c200b4343802b0d260124033c0590d1d012620d836909b900b629784e10d26005c340802b08360eb41d180f108ca1a34347864d00ee0da42d8802d05da0d8426680490a5209dc14c82930cfa19fc27f823509b9012629182c0805b005c1178680805714bc0d185b104de09f414040178a5e019c024801705e6097a00bc52f00921a1c033868f09c21a4c20d82eb089600ac03b84430c9a0da416b8345005a0f4c00b81d906e901261d680f10091019e1ce83a700931a34008864c808308a4009403f80561a0200cc3450007006401f80030d0100fe00a80198d26003433e807708860064340803b068213dc01f820f0d261a5c23f817706820be40e485c90bca010427c84ff0d3a1aa41498529058a0d5409a404188360d04020867f046a15941b4868f0772010a020c10905fe004c13a8650807f19f400c8681001a00ec1a088a88033137c4558041001a04c434e803f08860b5c03b84df00921a5c034868f00ce00641e583d907c60dcc0b5865080d304c434e800d05f20d4c1dc85250392087c27b401980ce0f64328816b00ce0f6432883d7079e0f2c16b863306c60d2c00c876d01320fd449f401988fe113c2dc85bf0b8a155c39b80cb060a04b421480190411019e1b482d706ea0c8448740498886003417c804907c60d4c1aa868f05e608141b4825f06b205d41c283630b8e0f2c45a40498a520a94164835b073d010600681310d3a00fc22182d700ee0be401c83d30d2e00b400b83e303d6149422581c90836124c1c9868f05d60da42f88430805b137c455401789be01dc22181310d3a005c1a580390d2e00fc139893f01661944115805b02ce07f418a808f008216ca00bc3d305ae0394341840711222214139893f0bb2134c1b6836b0ca21cd439e802d03fa0c543f185710b66005c050403f888601dc01f833300721a5a01fc5410a5e0224340400b862600fc188808b0015003603b84df001a1a04098869d113e24fc02481d100bb0a9412d4049801a1a0422180110c9a01dc26f81310d3a1a1c22f82730ca2056c18a81fd029a16cc0248106801b22dc34b82b30d0e0174299876306821a7427c806710e6))) (q (q (ReplayFast.packedGroup 6 0x3ec0988123000a041c3278059013a000c0318023001a0ea401f82890a1e1d5437f86150c36188c2de85e90c7e0c7c00886e2802700d4354400d800204c40918005020e11e423f800b0019003e0008107034200c40d5400d80860164038808f058d002e1a081cc800f009400081310246001402c807709f2141c00581070da21914379802f000e193c05486ff002612c423f8039001e034c00686e30c2a089c311800300ea026416381950a9a03a441040138c8a000436886f30016193c03b802f01521bfc1e981310246001402c84f9007e004c10e800300ea010c18c88c700d20a140d7801b029e02fc0488015071603f41ca875511d9005618488090276051c15f40138c8a000436886f30016193c03b802f01521bfc003800500260be40e4838b0006162c03a4013807e1bcc03b83d3000e00040988123000a016427c86e308d2000c03a8043118e01a404c88f903ea012c013805708f2022402a800d0aaa019430d862701c2036407585bd0eaa0dda007c1070836000427c800508fe112400f800c801701cc002c00309ca03ec03b827500ee041c00580050dc61bcc00080030072141c0988123014a003c00c83cb007a02cc11d82850356069c0c18105045a0afc0e1825900fe0132002c025002e00040988123000a043407d80010262048c0018005014a01dc00584b1000e016c007820104d61aa40088013129a035404b80e304b9004e142823b03560adc0d381db01990046100835d044e0c74195823d037600a2007c0010262048c00584f904d61aa400786230c7e09dc3aa810b04b9003e083800b0892000424b85e50bfa029a002c02501f6000409881230d32041c005848100ee13e4379800d0c3e177c30d85bd0c2a188c2e284b10a0e034c32286d1005e003c10080050c9e039c37f8227003a0a1411e81ed04f206e42498011019e1aa2002c0010262048c06e80af02060404002894c801f000430e856b0c3617a430a86230bde002c27c81070902125c20d844910321b5c24c84bb097200dc058400b807e003c13a800b00260d240844013804a02d4000400f807e002c0008131010e008c1f08349045e1dbc060400b807e01dc13a8003000204c4091807709f2041c24380250016011402e8041005e13b437980c3001a02a430a861b0dfe188c2f4800f06320874142823d030a00cc02f823905a61b8c13c8227092601f406781050d51003e01284ed0de608bc0038107090e17243718469001e005449780d504ba09540278012802b11a4012823d118e23e414281810769004616382c101be0a42007c5070079002e01f83e100f209d400081310246000c06e80af047a061403b800109f2041c2438025002a08bc27688b10eaa1bcc006805f0c2a1b8c311846900a21e4c009800a80030044015800309ca01dc283800f020e13b402c8075005a1bcc04d871b0ae6000413686a901560974049806d004201bc1d580f68003139401c86e307a6026432286d1018a0a14354817b09fe143c3b3854d0c360b6c1b4836d0bd21bfc0008819003900d61368076805b010c02c8071058e02ac05b808f0102020c0138473017900ae1f08003002200ac0168095038d00b60168269005700ac04a871d04d61aa4055825d01ae035409a894d01ca0afa015c02b045a04d405b80ed058500b635480ab076100ae16082c701be02da00bc33b038d004e3d880168023048c008827100ed00460918013002203ec015400f801e032c07c80b70196011c16182c102ca0ae2009c00309ca004c327400f80f6139c03d8035024601ec01684ed001d00b613980ad09da099c016407b87c201ec09180bb010a1c7205dc271024502ce11e80f501aa24ba03dc12300e600ac008804480e7004c001405b816602bc10d402d8cfe00b4064807300b603cc07f80c7017601ec06a85b2821b0d041d9410b81ae04d2083c1070d25042611780c0820f1394387410584aa035c03940f982f22232064c0c901f1040e057823c8183029416340b7818202dc039403d807a1c72080c0dd058d03fe02d804c803f125c30a861d0bde188c2b584990dae007c31f40fb89da000a045c0d5011503e606b825c817f045c05f4065822e019207bc11702250136094804c81eb049c02640f382de0132078c351009903be1af804c81db0574026405b80b60132075c12100990186030804c817702ec02640b981720132072c1190099038608f804c81bf05b402640dd82d20132057c0af0099036e088804c81b3047402640d7821a013206ac10f0099034e28a839681a3145415840cd8a2a12b2023c527008d032e19e804681930a9c02340c1853a011a05bc29b008d02ae1498046813714dc02340958a66011a010c4e5004100160028058804f010c013408f85960252044c0251245004e2728012805700ac359408787c21b0202ec0250c890116012864e80830094368402d805a011a015c3a5005500b6016805c80770094379402b873209cc04d804c804f0164013400b8dfe00741138201127a01443b081fb1192002c05581611145004e00984e9011e00ac04385d110ae13ac026871d04e609b435f86a9011a01641d5803a805713ac38780c909d2011438e8857009a032c04c80b70de6030435f8319008200ac04486e280570f643f185bf0e6e172413684790055030606484e90e3a011442b80c08197) (ReplayFast.packedGroup 2 0x48c009800b047e193c03b84f9001a0294002810700b201d402180b9050a0afc103800f01a2019c0e2806b0286051c02983070402012437f4015818e03d403080d501b602342e84013800204c4091800d014a0014050401186820282006c0010262048c0028013013e00bc03b8013004a08fc1ec800109f2)) (q (ReplayFast.packedGroup 1 0x4c40918005001a0294008802f00ee141c07d8005000204c4091800d001613bc05281f9002a03c407780090116028a005c0030d5208d400082870262) (ReplayFast.packedGroup 0 0x184eb01f6001c00080fb0075000600280730002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486810 : (runProg 6 (evenMask 217) (s2486810,get4 s2486810 0) p2486810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h59 h64 h84 h92 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486810 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1167 71),Z2430,Z3829⟩,⟨(R u71 Z362 71),Z1560,Z2766,(R Z4019 u26 26)⟩,⟨(R Z595 u92 92),(R Z1840 u44 44),(R u57 Z3116 57),Z4145⟩,⟨(R u65 Z849 65),(R Z2165 u105 105),Z3550,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z66 65),(R u84 Z1219 84),(R Z2562 u58 58),Z3879⟩,⟨(R Z461 u26 26),Z1591,Z2834,Z4050⟩,⟨Z696,(R u101 Z1899 101),Z3246,Z4167⟩,⟨Z917,Z2255,Z3645,Z917⟩⟩,⟨⟨Z178,(R (R Z1363 u28 28) u59 59),(R (R Z2644 u113 113) u123 123),Z3930⟩,⟨Z491,(R (R Z1654 u92 92) u94 94),Z2887,Z4077⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),Z3308,(R u71 Z746 71)⟩,⟨(R u84 Z1008 84),Z2275,Z3713,(R u84 Z1008 84)⟩⟩,⟨⟨Z290,(R (R Z1499 u89 89) u125 125),(R u84 Z2688 84),Z3976⟩,⟨Z541,Z1754,(R u122 (R u121 Z2974 121) 122),Z4110⟩,⟨Z790,Z2056,Z3351,Z790⟩,⟨Z1076,Z2376,Z3763,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1174 71),(R (R Z2458 u44 44) u64 64),Z3837⟩,⟨(R u71 Z368 71),Z1571,Z2783,(R Z4023 u26 26)⟩,⟨(R Z620 u5 5),Z1853,(R u30 Z3167 30),Z4151⟩,⟨(R u84 Z891 84),(R (R Z2194 u44 44) u59 59),Z3577,(R u84 Z891 84)⟩⟩,⟨⟨(R u65 Z71 65),Z1223,(R Z2567 u58 58),Z3883⟩,⟨Z472,Z1597,Z2850,(R Z4062 u60 60)⟩,⟨(R Z702 u94 94),(R u37 Z1906 37),(R (R Z3260 u123 123) u125 125),(R Z702 u94 94)⟩,⟨(R u84 Z945 84),Z2261,Z3656,(R u84 Z945 84)⟩⟩,⟨⟨Z182,(R Z1367 u59 59),Z2648,Z3936⟩,⟨Z503,(R u37 (R u1 Z1666 1) 37),Z2908,Z4088⟩,⟨Z758,(R u101 (R u71 Z2000 71) 101),Z3313,Z758⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z2325 u105 105) u125 125),Z3719,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1508 30),(R u84 Z2692 84),(R Z3999 u26 26)⟩,⟨Z548,Z1765,(R u122 (R u121 Z2979 121) 122),(R Z4127 u60 60)⟩,⟨Z796,(R u57 Z2067 57),Z3385,Z796⟩,⟨Z1103,Z2389,Z3778,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1202,Z2483,Z3866⟩,⟨(R u65 Z415 65),Z1582,Z2803,(R Z4027 u26 26)⟩,⟨Z635,Z1868,(R u122 Z3195 122),Z4156⟩,⟨(R u84 Z901 84),Z2214,Z3614,(R u84 Z901 84)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z1227 84),(R Z2615 u59 59),Z3902⟩,⟨Z479,Z1605,Z2859,Z4067⟩,⟨(R u7 Z723 7),(R u101 Z1936 101),Z3296,(R u7 Z723 7)⟩,⟨(R u84 Z952 84),Z2266,Z3665,(R u84 Z952 84)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u84 Z2677 84),(R Z3962 u26 26)⟩,⟨Z522,(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),(R Z4097 u60 60)⟩,⟨Z774,Z2031,Z3319,Z774⟩,⟨Z1051,Z2340,Z3733,Z1051⟩⟩,⟨⟨(R u71 Z331 71),(R u30 Z1515 30),(R u101 Z2729 101),Z4008⟩,⟨Z573,Z1799,(R u122 Z3090 122),Z4136⟩,⟨Z800,Z2117,Z3420,Z800⟩,⟨(R Z1123 u94 94),Z2408,Z3786,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1210,Z2487,Z3875⟩,⟨Z440,Z1586,Z2813,(R (R Z4031 u26 26) u60 60)⟩,⟨Z679,(R u101 Z1890 101),(R (R Z3233 u59 59) u64 64),Z4160⟩,⟨(R u84 Z905 84),(R Z2221 u123 123),Z3619,(R u84 Z905 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1251 57),Z2627,Z3916⟩,⟨Z483,(R u30 Z1620 30),(R Z2880 u64 64),Z4073⟩,⟨(R u71 Z739 71),Z1957,Z3300,(R u71 Z739 71)⟩,⟨(R u84 Z997 84),Z2270,Z3707,(R u84 Z997 84)⟩⟩,⟨⟨Z285,Z1487,Z2681,Z3971⟩,⟨Z531,Z1729,(R u57 Z2927 57),Z4105⟩,⟨Z778,Z2052,Z3328,Z778⟩,⟨Z1060,Z2348,Z3759,Z1060⟩⟩,⟨⟨(R u7 Z341 7),Z1554,Z2753,Z4015⟩,⟨Z579,Z1818,(R u57 Z3106 57),Z4141⟩,⟨Z804,(R (R Z2141 u44 44) u58 58),Z3439,Z804⟩,⟨(R u7 Z1135 7),Z2415,Z3801,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1169 71),Z2432,Z3830⟩,⟨(R u71 Z365 71),Z1562,Z2767,(R Z4020 u26 26)⟩,⟨(R Z596 u92 92),(R Z1842 u44 44),(R u57 Z3117 57),Z4146⟩,⟨(R (R Z859 u89 89) u113 113),Z2170,Z3572,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1220 84),(R Z2563 u58 58),Z3880⟩,⟨Z467,Z1592,Z2837,Z4056⟩,⟨(R Z699 u94 94),(R u101 Z1901 101),Z3257,(R Z699 u94 94)⟩,⟨Z932,Z2257,Z3652,Z932⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z1364 u28 28) u59 59),(R Z2645 u123 123),Z3932⟩,⟨Z493,(R (R Z1655 u92 92) u94 94),Z2896,Z4078⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1988 71) 101),Z3309,(R u71 Z748 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2299,Z3715,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨Z293,(R u30 Z1502 30),(R u84 Z2689 84),(R Z3977 u60 60)⟩,⟨Z544,Z1759,(R u122 (R u121 Z2975 121) 122),(R Z4111 u60 60)⟩,⟨Z791,Z2057,Z3372,Z791⟩,⟨Z1077,Z2382,Z3764,Z1077⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1175 71),(R (R Z2461 u44 44) u64 64),Z3841⟩,⟨(R u71 Z369 71),Z1572,Z2791,(R Z4024 u26 26)⟩,⟨Z626,Z1865,(R u30 Z3168 30),Z4153⟩,⟨(R u84 Z892 84),(R (R Z2195 u44 44) u59 59),Z3578,(R u84 Z892 84)⟩⟩,⟨⟨Z87,Z1224,(R Z2590 u113 113),Z3884⟩,⟨Z473,Z1598,Z2855,Z4063⟩,⟨(R Z704 u94 94),(R u37 Z1908 37),(R (R Z3263 u123 123) u125 125),(R Z704 u94 94)⟩,⟨(R u84 Z947 84),Z2262,Z3658,(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z183 84),Z1384,Z2650,Z3938⟩,⟨Z509,(R u37 (R u1 Z1672 1) 37),Z2909,Z4090⟩,⟨Z764,Z2011,Z3314,Z764⟩,⟨(R (R u84 Z1021 84) u92 92),Z2329,Z3721,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R u30 Z1509 30),(R u84 Z2693 84),Z4001⟩,⟨(R (R Z569 u28 28) u44 44),Z1773,(R u122 (R u121 Z2981 121) 122),Z4132⟩,⟨Z797,(R u57 Z2070 57),Z3388,Z797⟩,⟨Z1106,Z2392,Z3780,Z1106⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1203 u20 20),Z2484,Z3868⟩,⟨(R u65 Z418 65),Z1583,Z2806,(R Z4028 u26 26)⟩,⟨(R Z647 u69 69),Z1869,(R (R Z3208 u94 94) u125 125),Z4157⟩,⟨(R u84 Z902 84),(R (R Z2217 u105 105) u123 123),Z3615,(R u84 Z902 84)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1228,(R Z2616 u59 59),(R Z3903 u26 26)⟩,⟨Z480,Z1606,Z2866,Z4070⟩,⟨(R u7 Z725 7),(R u101 Z1937 101),Z3297,(R u7 Z725 7)⟩,⟨Z958,Z2267,Z3668,Z958⟩⟩,⟨⟨Z189,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2678,Z3964⟩,⟨Z523,Z1712,(R u57 Z2924 57),(R Z4098 u60 60)⟩,⟨Z775,Z2034,Z3321,Z775⟩,⟨Z1054,Z2341,Z3756,Z1054⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u30 Z1516 30),(R u101 Z2736 101),Z4009⟩,⟨Z574,Z1813,(R u122 Z3092 122),(R Z4137 u60 60)⟩,⟨Z801,Z2135,Z3430,Z801⟩,⟨(R Z1124 u94 94),Z2409,Z3787,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u84 Z1213 84),(R u57 Z2490 57),Z3876⟩,⟨Z444,Z1588,Z2815,(R Z4032 u26 26)⟩,⟨Z682,(R u101 Z1891 101),(R (R Z3234 u59 59) u64 64),(R Z4162 u60 60)⟩,⟨(R u84 Z906 84),(R (R Z2222 u105 105) u123 123),Z3620,(R u84 Z906 84)⟩⟩,⟨⟨Z141,(R u122 Z1334 122),(R (R Z2641 u113 113) u123 123),Z3922⟩,⟨Z484,(R (R Z1631 u28 28) u64 64),(R Z2881 u64 64),Z4074⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1962 7) 37),Z3301,(R u71 Z740 71)⟩,⟨(R u84 Z999 84),Z2271,Z3708,(R u84 Z999 84)⟩⟩,⟨⟨Z287,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u84 Z2682 84),Z3972⟩,⟨Z535,Z1732,(R u57 Z2928 57),Z4106⟩,⟨Z785,Z2053,Z3333,Z785⟩,⟨Z1067,Z2359,Z3760,Z1067⟩⟩,⟨⟨(R u7 Z344 7),Z1557,Z2755,Z4016⟩,⟨Z581,Z1819,(R u57 Z3110 57),Z4142⟩,⟨Z811,(R Z2142 u58 58),Z3443,Z811⟩,⟨(R u7 Z1139 7),Z2418,Z3824,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1171 71),Z2435,Z3833⟩,⟨(R u71 Z366 71),Z1563,Z2770,(R Z4021 u26 26)⟩,⟨(R Z597 u92 92),(R Z1844 u44 44),(R u57 Z3118 57),Z4147⟩,⟨Z864,(R (R Z2191 u44 44) u59 59),Z3574,Z864⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z1221 84),(R Z2565 u58 58),Z3881⟩,⟨Z469,Z1594,Z2839,Z4057⟩,⟨Z700,(R u101 (R Z1904 u69 69) 101),(R (R Z3258 u123 123) u125 125),Z700⟩,⟨Z935,Z2258,Z3653,Z935⟩⟩,⟨⟨Z180,(R (R Z1365 u28 28) u59 59),(R (R Z2646 u113 113) u123 123),(R Z3933 u60 60)⟩,⟨Z496,(R Z1657 u92 92),Z2905,Z4080⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),Z3310,(R u71 Z749 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z2311 101),Z3716,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R Z295 u69 69),(R u30 Z1503 30),Z2690,Z3978⟩,⟨Z546,Z1761,(R u122 (R u121 Z2976 121) 122),Z4112⟩,⟨Z794,Z2058,Z3382,Z794⟩,⟨(R u30 Z1087 30),Z2385,Z3775,(R u30 Z1087 30)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,Z2469,Z3854⟩,⟨(R u71 Z370 71),Z1580,Z2795,(R Z4025 u26 26)⟩,⟨Z628,Z1866,(R u30 Z3178 30),Z4154⟩,⟨(R u84 Z894 84),Z2201,Z3579,(R u84 Z894 84)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u84 Z1225 84),Z2594,Z3885⟩,⟨Z477,Z1603,Z2856,Z4064⟩,⟨(R u7 Z713 7),(R u101 Z1932 101),Z3291,(R u7 Z713 7)⟩,⟨(R u84 Z948 84),Z2263,Z3661,(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1388 u89 89) u92 92),Z2653,(R Z3942 u26 26)⟩,⟨Z519,(R u37 (R u1 Z1678 1) 37),Z2910,Z4094⟩,⟨Z768,Z2025,Z3315,Z768⟩,⟨(R (R u84 Z1022 84) u92 92),Z2330,Z3722,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R u30 Z1510 30),Z2694,Z4002⟩,⟨(R (R Z571 u28 28) u44 44),Z1788,(R u122 (R u121 Z2982 121) 122),Z4134⟩,⟨Z798,(R u57 Z2074 57),Z3390,Z798⟩,⟨Z1108,Z2394,Z3782,Z1108⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1205 u20 20),Z2485,Z3873⟩,⟨(R u65 Z424 65),Z1584,Z2808,(R Z4029 u26 26)⟩,⟨(R Z651 u69 69),Z1870,Z3211,Z4158⟩,⟨(R u84 Z903 84),(R (R Z2219 u105 105) u123 123),Z3617,(R u84 Z903 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1248 57),(R Z2618 u59 59),(R Z3904 u26 26)⟩,⟨Z481,(R u30 Z1608 30),Z2869,Z4071⟩,⟨(R u71 Z733 71),(R u101 Z1938 101),Z3298,(R u71 Z733 71)⟩,⟨Z961,Z2268,Z3670,Z961⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1392 u92 92) u123 123),Z2679,Z3965⟩,⟨Z525,Z1723,(R u57 Z2925 57),Z4100⟩,⟨Z776,Z2050,Z3322,Z776⟩,⟨Z1056,Z2342,Z3757,Z1056⟩⟩,⟨⟨Z334,(R u30 Z1520 30),(R u101 Z2742 101),Z4010⟩,⟨Z576,Z1814,Z3095,Z4138⟩,⟨Z802,(R (R Z2138 u44 44) u58 58),Z3432,Z802⟩,⟨(R Z1126 u94 94),Z2411,Z3789,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u84 Z1215 84),(R u57 Z2493 57),Z3877⟩,⟨Z453,Z1589,Z2832,(R Z4033 u26 26)⟩,⟨Z683,(R u101 Z1892 101),(R (R Z3236 u59 59) u64 64),(R Z4165 u60 60)⟩,⟨Z907,Z2252,Z3641,Z907⟩⟩,⟨⟨Z156,(R (R (R Z1335 u89 89) u92 92) u94 94),(R (R Z2642 u113 113) u123 123),Z3924⟩,⟨Z485,Z1641,(R Z2883 u64 64),Z4075⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),Z3303,(R u71 Z742 71)⟩,⟨(R u84 Z1000 84),Z2272,Z3710,(R u84 Z1000 84)⟩⟩,⟨⟨Z288,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u84 Z2683 84),Z3973⟩,⟨Z538,Z1735,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4108⟩,⟨Z787,Z2054,Z3337,Z787⟩,⟨(R Z1072 u69 69),Z2368,Z3761,(R Z1072 u69 69)⟩⟩,⟨⟨Z360,Z1558,Z2758,(R Z4017 u26 26)⟩,⟨Z583,Z1834,(R u57 Z3111 57),Z4143⟩,⟨(R u1 Z827 1),(R (R Z2143 u44 44) u58 58),Z3495,(R u1 Z827 1)⟩,⟨(R u71 Z1163 71),Z2420,Z3826,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1172 71),(R (R Z2456 u44 44) u64 64),Z3835⟩,⟨(R u71 Z367 71),Z1566,Z2771,(R Z4022 u26 26)⟩,⟨(R Z598 u92 92),Z1852,Z3158,(R Z4150 u60 60)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z2193 u44 44) u59 59),Z3575,(R (R Z885 u20 20) u26 26)⟩⟩,⟨⟨(R u65 Z70 65),Z1222,(R Z2566 u58 58),Z3882⟩,⟨Z470,Z1595,Z2841,Z4058⟩,⟨(R Z701 u94 94),Z1905,(R (R Z3259 u123 123) u125 125),(R Z701 u94 94)⟩,⟨(R u84 Z944 84),Z2259,Z3654,(R u84 Z944 84)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1366 u28 28) u59 59),Z2647,(R Z3934 u60 60)⟩,⟨Z499,(R (R Z1658 u92 92) u94 94),Z2907,Z4086⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1999 71) 101),Z3311,(R u71 Z751 71)⟩,⟨(R u84 Z1019 84),(R u101 Z2317 101),Z3718,(R u84 Z1019 84)⟩⟩,⟨⟨(R Z298 u69 69),(R u30 Z1504 30),(R u84 Z2691 84),Z3979⟩,⟨Z547,Z1763,(R u122 (R u121 Z2978 121) 122),(R Z4126 u60 60)⟩,⟨Z795,Z2059,Z3384,Z795⟩,⟨(R u30 Z1094 30),Z2388,Z3776,(R u30 Z1094 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1191,Z2482,Z3861⟩,⟨Z386,Z1581,Z2800,(R Z4026 u26 26)⟩,⟨Z631,Z1867,(R (R Z3179 u58 58) u64 64),(R Z4155 u60 60)⟩,⟨Z895,Z2205,Z3613,Z895⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u84 Z1226 84),Z2601,Z3886⟩,⟨Z478,Z1604,Z2858,Z4066⟩,⟨(R u7 Z722 7),(R u101 Z1934 101),Z3295,(R u7 Z722 7)⟩,⟨(R u84 Z950 84),Z2265,Z3663,(R u84 Z950 84)⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2659,(R Z3957 u60 60)⟩,⟨Z520,(R u101 (R u65 Z1692 65) 101),Z2911,Z4096⟩,⟨Z771,Z2028,Z3318,Z771⟩,⟨Z1050,Z2335,Z3724,Z1050⟩⟩,⟨⟨(R u71 Z327 71),(R u30 Z1514 30),Z2722,Z4004⟩,⟨(R (R Z572 u28 28) u44 44),Z1791,(R u122 Z2998 122),Z4135⟩,⟨Z799,(R u57 Z2080 57),Z3399,Z799⟩,⟨Z1109,Z2401,Z3784,Z1109⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1209 84),Z2486,Z3874⟩,⟨(R (R Z436 u89 89) u105 105),Z1585,Z2811,(R Z4030 u26 26)⟩,⟨Z652,(R u37 (R Z1888 u5 5) 37),(R (R Z3232 u59 59) u64 64),(R Z4159 u60 60)⟩,⟨(R u84 Z904 84),(R (R Z2220 u105 105) u123 123),Z3618,(R u84 Z904 84)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1250 57),Z2626,Z3910⟩,⟨Z482,(R u30 Z1609 30),Z2875,Z4072⟩,⟨(R u71 Z736 71),(R u101 Z1939 101),Z3299,(R u71 Z736 71)⟩,⟨Z969,Z2269,Z3696,Z969⟩⟩,⟨⟨Z284,Z1447,(R u84 Z2680 84),Z3968⟩,⟨Z529,Z1726,(R u57 Z2926 57),Z4102⟩,⟨Z777,Z2051,Z3325,Z777⟩,⟨Z1058,Z2346,Z3758,Z1058⟩⟩,⟨⟨(R u7 Z340 7),Z1553,(R (R Z2748 u113 113) u125 125),(R Z4014 u60 60)⟩,⟨Z577,Z1817,(R (R Z3103 u92 92) u123 123),Z4139⟩,⟨Z803,(R (R Z2140 u44 44) u58 58),Z3433,Z803⟩,⟨(R Z1128 u94 94),Z2414,Z3791,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1217,(R u57 Z2497 57),Z3878⟩,⟨Z455,Z1590,Z2833,(R Z4047 u60 60)⟩,⟨Z689,(R u101 Z1898 101),Z3245,(R Z4166 u60 60)⟩,⟨Z915,Z2254,Z3644,Z915⟩⟩,⟨⟨(R Z164 u20 20),Z1341,(R Z2643 u113 113),Z3926⟩,⟨Z488,(R (R Z1653 u92 92) u94 94),(R Z2885 u64 64),(R Z4076 u60 60)⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),Z3307,(R u71 Z745 71)⟩,⟨(R u84 Z1002 84),Z2273,Z3712,(R u84 Z1002 84)⟩⟩,⟨⟨Z289,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u84 Z2686 84),Z3975⟩,⟨Z540,Z1751,(R u122 (R u121 Z2973 121) 122),Z4109⟩,⟨Z788,Z2055,Z3339,Z788⟩,⟨(R Z1075 u69 69),Z2370,Z3762,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z361 71),Z1559,Z2764,(R Z4018 u26 26)⟩,⟨(R Z593 u92 92),(R Z1839 u44 44),(R u57 Z3112 57),(R Z4144 u60 60)⟩,⟨(R u65 Z840 65),(R u122 Z2159 122),Z3545,(R u65 Z840 65)⟩,⟨(R u71 Z1165 71),Z2427,Z3827,(R u71 Z1165 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486810 ok2486810)
