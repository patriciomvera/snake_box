import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2471449 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16912810024) (lf 286725) (lf 286725)) (lf 3615787041520735256611) (lf 9371810785588751483038) (lf 1049465172316979368)) (node (node (lf 9887797112474236461060) (lf 704591) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128104447402149) (lf 8560262138234951729288) (lf 8523833435)) (node (lf 30238650343447) (lf 35737416572945) (lf 51682952798230) (lf 3227927)) (node (lf 2214846491) (lf 864792845361676440) (lf 141302345474257) (lf 12483354682))) (node (node (node (lf 2508919334607006007301) (lf 105565330604086) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 55528894308389) (lf 106115557171377) (lf 15906726117)) (node (node (lf 1433735) (lf 17046683734) (lf 1433735) (lf 1433735)) (lf 3959775267) (lf 7315529805) (lf 69826438225983)) (node (lf 396334361072549908) (lf 3691405331) (lf 15101272217) (lf 3277119)) (node (lf 12819095707) (lf 103916399665309) (lf 486445941139456036) (lf 15436144742))) (node (node (node (lf 1122439) (lf 12482953274) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 55530236715013) (lf 17114718439)) (node (lf 14026940553) (lf 59376849469452) (lf 15906480269) (lf 17249067201)) (node (lf 7969822186296669536392) (lf 103366442524820) (lf 139103322218653) (lf 3211601)) (node (lf 35736342700049) (lf 35738356211759) (lf 495453140528414758) (lf 123155503644696))) (node (node (node (lf 92919001325701) (lf 13422362691) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360931) (lf 113263121064070) (lf 15906709681)) (node (lf 29139004465157) (lf 12819243183) (lf 12396644407632502292496) (lf 3178761)) (node (lf 51129505521685) (lf 101167352037526) (lf 105785658223678075989245982) (lf 3309935)) (node (lf 106113677893777) (lf 106115691405487) (lf 7047274537) (lf 125354795368476)))) (node (node (node (node (lf 1335431) (lf 105565196386356) (lf 1335431) (lf 1335431)) (lf 93469629776035) (lf 35738356162593) (lf 7449960547)) (node (node (lf 112160656195725) (lf 15301640271) (lf 112160656195725) (lf 112160656195725)) (lf 128104447402121) (lf 745549) (lf 141304224653501)) (node (lf 47832447049751) (lf 12953460911) (lf 1777753) (lf 3244315)) (node (lf 2080595991) (lf 549473243359494186) (lf 9445746397716005191840) (lf 13422362631))) (node (node (node (lf 10000375941) (lf 13893025846) (lf 10000375941) (lf 10000375941)) (lf 55528894275589) (lf 7121298999747529801888) (lf 15906676941)) (node (node (lf 927837191354318982) (lf 139653010145376) (lf 927837191354318982) (lf 927837191354318982)) (lf 102266259726498) (lf 7315628109) (lf 69826371108926)) (node (lf 88520954929301) (lf 29140480991253) (lf 6376104027) (lf 3227973)) (node (lf 14966841503) (lf 139101174472885) (lf 129757943210180) (lf 17046757502))) (node (node (node (lf 1122313) (lf 16912957498) (lf 1122313) (lf 1122313)) (lf 56628003282983) (lf 125907840344261) (lf 140203773485231)) (node (lf 7674638256168252833928) (lf 3288719403) (lf 647239) (lf 141304224555201)) (node (lf 32437673631771) (lf 34638307680279) (lf 139103053652125) (lf 3244381)) (node (lf 87045020344130017658339344) (lf 69823350956063) (lf 131407143297191) (lf 139648178307096))) (node (node (node (lf 110511187435657) (lf 15301640259) (lf 110511187435657) (lf 110511187435657)) (lf 8486285992611741450374) (lf 44535120453701) (lf 17248886961)) (node (lf 86321931657349) (lf 16040452267) (lf 14027399313) (lf 3178765)) (node (lf 414347110381682700) (lf 101717107974313) (lf 1843297) (lf 3219847)) (node (lf 123705863905425) (lf 106115691372703) (lf 57731139051561) (lf 98967321215016)))) (node (node (node (node (lf 1409359877) (lf 13893009460) (lf 1409359877) (lf 1409359877)) (lf 55528088969251) (lf 35738289045536) (lf 16040960235)) (node (node (lf 647199) (lf 2064463) (lf 647199) (lf 647199)) (lf 6789194545579406164104) (lf 876635) (lf 140754468831420)) (node (lf 100615985504407) (lf 12953460881) (lf 5973401673) (lf 3211559)) (node (lf 6375596055) (lf 105016045559979) (lf 6913040483) (lf 1695879))) (node (node (node (lf 13221666949) (lf 126456051843126) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 9445602264933327044768) (lf 1957999)) (node (node (lf 3288473609) (lf 16913317990) (lf 3288473609) (lf 3288473609)) (lf 3288686605) (lf 14027432133) (lf 140754603065534)) (node (lf 88520954929289) (lf 29140413874196) (lf 1810525) (lf 3293511)) (node (lf 35736342749209) (lf 1135012671898730676) (lf 129757741613220) (lf 100065759117336))) (node (node (node (lf 22541666230281) (lf 12885549120) (lf 22541666230281) (lf 22541666230281)) (lf 88858040197222780681601030) (lf 15369609413) (lf 16040960209)) (node (lf 3422740499) (lf 4228243499) (lf 1695943) (lf 3195139)) (node (lf 10404369013426501148690) (lf 34088551858198) (lf 69825498701915) (lf 3277151)) (node (lf 106113677910173) (lf 69823216705583) (lf 127558852591782) (lf 102265050841116))) (node (node (node (lf 7379382255801213173892) (lf 13422420040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786647049) (lf 3837319128084159971396) (lf 1153052362329948336)) (node (lf 10268876933) (lf 8781505959783715651750) (lf 1777861) (lf 3244303)) (node (lf 121506840682637) (lf 101717107875993) (lf 3579091739248066953248) (lf 10470088732)) (node (lf 8265006124671624773776) (lf 105015911309487) (lf 128108608659625) (lf 11274838056)))) (node (node (node (node (lf 2483134469) (lf 126455917625396) (lf 2483134469) (lf 2483134469)) (lf 3557105701) (lf 106115691421873) (lf 1941613)) (node (node (lf 1302673) (lf 15033172054) (lf 1302673) (lf 1302673)) (lf 8560118009301034123400) (lf 1925327) (lf 1153060608667254972)) (node (lf 18143619768341) (lf 3557187619) (lf 53332287234073) (lf 3195179)) (node (lf 10805829783) (lf 104466155389082) (lf 6913024035) (lf 15033491552))) (node (node (node (lf 73735) (lf 12482797626) (lf 73735) (lf 73735)) (lf 1026919682362613922) (lf 811075) (lf 13503584176538449985582)) (node (lf 5436219409) (lf 7315267597) (lf 15906480325) (lf 17249067261)) (node (lf 119309428072601) (lf 101716973625493) (lf 1567303803656044572) (lf 3244363)) (node (lf 53328528777241) (lf 35738356244535) (lf 61029808365639) (lf 109961363914776))) (node (node (node (lf 79790579942186610048679940) (lf 125357211287616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127004935774371) (lf 56630687899719) (lf 17248936145)) (node (lf 29139004465171) (lf 7449600047) (lf 53331750395977) (lf 3285391)) (node (lf 1286173) (lf 105015642742935) (lf 69825498701855) (lf 3309933)) (node (lf 123708011454623) (lf 96111964126363120197550110) (lf 7047274597) (lf 10469629980))) (node (node (node (lf 1155085) (lf 125357748158536) (lf 1155085) (lf 1155085)) (lf 468400752277372936) (lf 128107668906121) (lf 1007667)) (node (lf 12147925125) (lf 35737416622121) (lf 14832836757) (lf 3178773)) (node (lf 8117414157133615939732) (lf 106115288604825) (lf 123710025212121) (lf 12080701492)) (node (lf 2885984291) (lf 140200551866527) (lf 15638241481) (lf 11274993704))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139649252048936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11208532131) (lf 9371810785588483047582) (lf 1925227)) (node (node (lf 86321394720901) (lf 1695830) (lf 86321394720901) (lf 86321394720901)) (lf 101716705222823) (lf 8560262142083443769480) (lf 8523833403)) (node (lf 47830836387863) (lf 11215908654132681310224) (lf 48384350666774) (lf 3277079)) (node (lf 2214846487) (lf 1531963) (lf 123709890896033) (lf 12885426183))) (node (node (node (lf 10000343173) (lf 12214362166) (lf 10000343173) (lf 10000343173)) (lf 3557072901) (lf 106115557105825) (lf 16980484331)) (node (node (lf 1433759) (lf 125359358771296) (lf 1433759) (lf 1433759)) (lf 7181131819) (lf 6241755205) (lf 69827176546398)) (node (lf 396330512580509704) (lf 3959840803) (lf 14564270233) (lf 3350935)) (node (lf 14966579355) (lf 139100906021045) (lf 468429893160960036) (lf 2064391))) (node (node (node (lf 1237127) (lf 123157785346106) (lf 1237127) (lf 1237127)) (lf 30239321546787) (lf 11953832472922519257092) (lf 16040911023)) (node (lf 11879587985) (lf 59376446767116) (lf 8707854109071898083468) (lf 141304358772929)) (node (lf 7969822190145161576584) (lf 101167217803412) (lf 16980353229) (lf 3342673)) (node (lf 53328528744465) (lf 35738356211743) (lf 468430992672604198) (lf 125354526933016))) (node (node (node (lf 110511187370117) (lf 1695811) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298467) (lf 1035941177416278150) (lf 17248919729)) (node (lf 10182728842672787832836) (lf 16040468655) (lf 14027432137) (lf 3211529)) (node (lf 144131132739452940) (lf 855785096552431766) (lf 140202833862815) (lf 3342703)) (node (lf 123705863938193) (lf 106115691405471) (lf 57731273269289) (lf 126454307012636)))) (node (node (node (node (lf 10872733828) (lf 12080144436) (lf 10872733828) (lf 10872733828)) (lf 1351717) (lf 35738289045536) (lf 8255299691)) (node (node (lf 112160656171140) (lf 15302516836) (lf 112160656171140) (lf 112160656171140)) (lf 101716705222821) (lf 876621) (lf 141304224522429)) (node (lf 84022336846697872777953286) (lf 106114751733905) (lf 53332287348809) (lf 3277083)) (node (lf 4228112411) (lf 549473243359494170) (lf 9445746397716005126304) (lf 13422878792))) (node (node (node (lf 11074117765) (lf 12214517814) (lf 11074117765) (lf 11074117765)) (lf 99517145063587) (lf 9445602264933595545776) (lf 16980484301)) (node (node (lf 1187857) (lf 126459138850916) (lf 1187857) (lf 1187857)) (lf 128654538793122) (lf 6241755149) (lf 141304358756543)) (node (lf 84122774184073) (lf 3557179428) (lf 8255152219) (lf 3211591)) (node (lf 1318945) (lf 139101174472861) (lf 129757943210148) (lf 85772107743256))) (node (node (node (lf 22541666164741) (lf 139650460008506) (lf 22541666164741) (lf 22541666164741)) (lf 56628540153895) (lf 15369576645) (lf 9372022478413690945710)) (node (lf 1543675923) (lf 3288719399) (lf 778319) (lf 17248821441)) (node (lf 32437539397651) (lf 30239992635415) (lf 1135030266232406172) (lf 3277149)) (node (lf 87046200935750735069642768) (lf 34638576148527) (lf 130857454854342) (lf 92369446043676))) (node (node (node (lf 110512261177481) (lf 15435874371) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707295297670) (lf 40136939708425) (lf 1153052362330144976)) (node (lf 99516339658901) (lf 12819226791) (lf 15101206673) (lf 3244301)) (node (lf 414348759850450956) (lf 101717107974297) (lf 53332690051105) (lf 10200743943)) (node (lf 123708011454617) (lf 140200686117047) (lf 7047028777) (lf 100066832859176)))) (node (node (node (node (lf 2483101701) (lf 12080300084) (lf 2483101701) (lf 2483101701)) (lf 3557072931) (lf 35738289045536) (lf 15906726059)) (node (node (lf 647215) (lf 2064591) (lf 647215) (lf 647215)) (lf 8560118009301034123428) (lf 12175328519692063703106) (lf 140754468700348)) (node (lf 86871620378758) (lf 864788446912512144) (lf 48934106505241) (lf 3227943)) (node (lf 6375858207) (lf 104466222637226) (lf 7181475939) (lf 704519))) (node (node (node (lf 13221798021) (lf 16912924726) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 9445602263833815416992) (lf 69826438324327)) (node (node (lf 5435957257) (lf 139653412798566) (lf 5435957257) (lf 5435957257)) (lf 2885984269) (lf 14832771277) (lf 140754602934462)) (node (lf 119307817394327) (lf 3557064724) (lf 53332555816989) (lf 3342663)) (node (lf 53328528793625) (lf 1135012671898730652) (lf 1062977070777794724) (lf 102264782405656))) (node (node (node (lf 40133852274697) (lf 13893107776) (lf 40133852274697) (lf 40133852274697)) (lf 88859811084653856798556166) (lf 15369543813) (lf 16040960177)) (node (lf 1220629) (lf 7449468971) (lf 1827023) (lf 3227907)) (node (lf 102815008792731) (lf 30239925518358) (lf 53332690034719) (lf 3318163)) (node (lf 123705863954589) (lf 69823216705567) (lf 1071984270166769830) (lf 105563585773596))) (node (node (node (lf 7379454313395251101828) (lf 13893173320) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 216195324652584968) (lf 3837319124235667931144) (lf 1153052362061512880)) (node (lf 12147957909) (lf 1450033) (lf 1810629) (lf 3260687)) (node (lf 121508719763613) (lf 106115288703145) (lf 436900847076180000) (lf 11274616839)) (node (lf 8265006124671624741008) (lf 105015911309471) (lf 15638257865) (lf 109962437656616)))) (node (node (node (node (lf 2483200005) (lf 16912908340) (lf 2483200005) (lf 2483200005)) (lf 2751766533) (lf 106115691421857) (lf 7315742821)) (node (node (lf 1433745) (lf 15301640278) (lf 1433745) (lf 1433745)) (lf 8560118009301034107016) (lf 15705161932) (lf 2089087)) (node (lf 13745439023113) (lf 3557187603) (lf 6510288921) (lf 3309867)) (node (lf 12819112095) (lf 106115557187765) (lf 106993846205060452603936802) (lf 15301640199))) (node (node (node (lf 188423) (lf 109963645616186) (lf 188423) (lf 188423)) (lf 1026913085091496068) (lf 1613893) (lf 16040943847)) (node (lf 10805715085) (lf 7315169293) (lf 13758931085) (lf 141304359002337)) (node (lf 6789122479188201341064) (lf 103915996881045) (lf 15101305037) (lf 3260747)) (node (lf 35736342732817) (lf 35738356244527) (lf 56631493189671) (lf 10201194520))) (node (node (node (lf 79791760533807327459983364) (lf 126456722931776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100617059377319) (lf 98530627489893313900199942) (lf 16040730801)) (node (lf 15944596496389) (lf 4058562945784431853606) (lf 53331750395921) (lf 3293443)) (node (lf 18143888236565) (lf 855785096552431766) (lf 69825364451415) (lf 3211631)) (node (lf 88521223381137) (lf 96114251527134608856825886) (lf 57731273498697) (lf 13892812828))) (node (node (node (lf 1946296333) (lf 126457259802696) (lf 1946296333) (lf 1946296333)) (lf 468400752277356552) (lf 8560262142083443769540) (lf 811059)) (node (lf 1237015) (lf 4362477609) (lf 120960776175764) (lf 3195157)) (node (lf 8117414155484147122316) (lf 864792845495992488) (lf 123710025212113) (lf 12214255623)) (node (lf 6644080675) (lf 140200551833775) (lf 15638241449) (lf 123156577386536))))) (node (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 11476967587) (lf 9371806279240076607646) (lf 7449976939)) (node (node (lf 112710479126669) (lf 15033172047) (lf 112710479126669) (lf 112710479126669)) (lf 97318121824393) (lf 8560262142083443753096) (lf 8255266875)) (node (lf 47832447000599) (lf 106114751783081) (lf 423386749323493398) (lf 3326231)) (node (lf 4228128799) (lf 34638576050203) (lf 9445746397716005191888) (lf 12886007872))) (node (node (node (lf 11074084997) (lf 109963377180726) (lf 11074084997) (lf 11074084997)) (lf 6778429477) (lf 106115288670369) (lf 139104127639781)) (node (node (lf 1695903) (lf 126458870415456) (lf 1695903) (lf 1695903)) (lf 10994736881380318601250) (lf 7315497029) (lf 69827176546366)) (node (lf 396334361072549896) (lf 3959840787) (lf 123709622395033) (lf 3178821)) (node (lf 12819095703) (lf 139100906021021) (lf 486445941139210276) (lf 2064519))) (node (node (node (lf 1368199) (lf 125356808634426) (lf 1368199) (lf 1368199)) (lf 56627600613411) (lf 11953940561512599404548) (lf 17114718383)) (node (lf 14027071633) (lf 59376849420300) (lf 1695823) (lf 17249050849)) (node (lf 7969822190145161560200) (lf 103366241058964) (lf 14832738461) (lf 3178845)) (node (lf 53330676293657) (lf 69823350956087) (lf 495453140528185382) (lf 126454038577176))) (node (node (node (lf 110512261111941) (lf 704579) (lf 110512261111941) (lf 110512261111941)) (lf 127005875364007) (lf 126457663250566) (lf 15906513073)) (node (lf 10182836929063844724740) (lf 11745452199) (lf 15101206733) (lf 3227913)) (node (lf 414348759850500116) (lf 104465886920854) (lf 123160269275294) (lf 3252619)) (node (lf 123708011454621) (lf 140200686117051) (lf 7047258185) (lf 16912711708)))) (node (node (node (node (lf 1089541) (lf 109963242962996) (lf 1089541) (lf 1089541)) (lf 2751766563) (lf 4362584112) (lf 7449960491)) (node (node (lf 385041) (lf 15435874383) (lf 385041) (lf 385041)) (lf 128104984289445) (lf 745551) (lf 139104127525053)) (node (lf 84023517438318590189256710) (lf 12953460905) (lf 6510288983) (lf 3178785)) (node (lf 6375596059) (lf 549473243359428634) (lf 9445746397715736690848) (lf 1695751))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (lf 125905424130211) (lf 9445602264933595545760) (lf 139104127590605)) (node (node (lf 2214731789) (lf 16913301604) (lf 2214731789) (lf 2214731789)) (lf 128655344124075) (lf 7315496973) (lf 140203773386943)) (node (lf 101715094462613) (lf 3557179412) (lf 8255168603) (lf 3227975)) (node (lf 35736342749213) (lf 139100905971869) (lf 1062977070777794724) (lf 92369177608216))) (node (node (node (lf 40133852209157) (lf 12885450816) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137507) (lf 13490495621) (lf 16040960233)) (node (lf 1812111379) (lf 4228259887) (lf 909391) (lf 3162371)) (node (lf 50031738724379) (lf 34638307581975) (lf 1826911) (lf 3342685)) (node (lf 87046201075363972919820304) (lf 34638576148511) (lf 130857454854310) (lf 98966515908636))) (node (node (node (lf 110512261243017) (lf 2064451) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 44535120453641) (lf 1153052362330144944)) (node (lf 10537345173) (lf 16040452263) (lf 8265082710607389065360) (lf 3162383)) (node (lf 121506572230805) (lf 106115288719529) (lf 53332555735073) (lf 10201653272)) (node (lf 123708011454609) (lf 140200686117039) (lf 15638257893) (lf 102265856147496)))) (node (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 6778298403) (lf 4362469408) (lf 16040943787)) (node (node (lf 9961593105864873607174) (lf 17046683727) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560081976655523119240) (lf 1695949) (lf 1153060608667254972)) (node (lf 100066162565254) (lf 3691421747) (lf 5973401625) (lf 3309863)) (node (lf 3468267126628559306774) (lf 104466222637210) (lf 6778806307) (lf 1106006))) (node (node (node (lf 7231862348606289805445) (lf 139650191573046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 565315) (lf 69826438291503)) (node (node (lf 3288604689) (lf 17047715966) (lf 3288604689) (lf 3288604689)) (lf 3288637453) (lf 15906513101) (lf 1153061708313116862)) (node (lf 119307280507017) (lf 103916265447589) (lf 53332555702301) (lf 3162443)) (node (lf 53330676293663) (lf 1135011022429913244) (lf 1892455) (lf 105563317338136))) (node (node (node (lf 40134926016521) (lf 12885606464) (lf 40134926016521) (lf 40134926016521)) (lf 88859811120685952352403462) (lf 1026932878649892996) (lf 17248936169)) (node (lf 15944596496403) (lf 4228243495) (lf 1958095) (lf 3252619)) (node (lf 10604478619) (lf 34088551759894) (lf 69825498701911) (lf 3342687)) (node (lf 106113677910169) (lf 69823216672815) (lf 130857387475110) (lf 10469531676))) (node (node (node (lf 7379454317793297612932) (lf 13422477384) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 468400752277372964) (lf 3837319128084159971336) (lf 1153051262549885104)) (node (lf 99516339626117) (lf 3288719401) (lf 1810581) (lf 3293455)) (node (lf 6936696433977169445004) (lf 106115288703129) (lf 436900846807679008) (lf 11275395112)) (node (lf 1335331) (lf 140200551866551) (lf 15638257833) (lf 11274936360)))) (node (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (lf 6778331173) (lf 141300197744829) (lf 7315693645)) (node (node (lf 1695889) (lf 15435874390) (lf 1695889) (lf 1695889)) (lf 1400875) (lf 5436448837) (lf 69827243663455)) (node (lf 18143619768329) (lf 3959873587) (lf 5973286937) (lf 3309873)) (node (lf 14966595743) (lf 106115557187741) (lf 1876069) (lf 15301927012))) (node (node (node (lf 319495) (lf 12482895930) (lf 319495) (lf 319495)) (lf 1026919682161262724) (lf 55530505183301) (lf 17114718443)) (node (lf 10805715081) (lf 26391097933836) (lf 15906611405) (lf 141304359002305)) (node (lf 7969714099905612644488) (lf 846777897163456660) (lf 16980386013) (lf 3342667)) (node (lf 53328528777233) (lf 35738356244511) (lf 61029808136231) (lf 13892780056))) (node (node (node (lf 79791760605864921497911300) (lf 16913006656) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338443943) (lf 98531217785703672605851654) (lf 17248919785)) (node (lf 29139004497941) (lf 11879702699) (lf 53331750363153) (lf 3326211)) (node (lf 51129237069837) (lf 104465954168998) (lf 52232909938719) (lf 3244399)) (node (lf 106113677893785) (lf 96114251522628260181950494) (lf 57731273498665) (lf 10469687324))) (node (node (node (lf 1946263557) (lf 16913072200) (lf 1946263557) (lf 1946263557)) (lf 97318121824421) (lf 7969930299079227113608) (lf 8188084274)) (node (lf 30238247673875) (lf 3288670225) (lf 52232641372183) (lf 3277077)) (node (lf 8117414157133615890572) (lf 833265998702641304) (lf 123710025212065) (lf 12214919222)) (node (lf 3422871587) (lf 140200551833759) (lf 128108474212521) (lf 125355600674856))))) (node (node (node (node (node (lf 1335429) (lf 102266661453876) (lf 1335429) (lf 1335429)) (lf 11476983971) (lf 1581121) (lf 7315742763)) (node (node (lf 112159850864772) (lf 15034081376) (lf 112159850864772) (lf 112159850864772)) (lf 128105521160359) (lf 647245) (lf 8255135803)) (node (lf 47832446984211) (lf 11879702697) (lf 51682885550102) (lf 3195163)) (node (lf 6375612447) (lf 279255615845777434) (lf 8302034753247350751392) (lf 1105987))) (node (node (node (lf 13221568645) (lf 12214460470) (lf 13221568645) (lf 13221568645)) (lf 6778298373) (lf 141300197695649) (lf 16980484325)) (node (node (lf 1695919) (lf 16913268832) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 5167947789) (lf 69827176415294)) (node (lf 396334361072533512) (lf 1482805) (lf 123159866572952) (lf 3195205)) (node (lf 14966579351) (lf 106115557138589) (lf 130307766132933) (lf 17046683655))) (node (node (node (lf 1630343) (lf 126456320278586) (lf 1630343) (lf 1630343)) (lf 30239724216359) (lf 13758963909) (lf 140203773485287)) (node (lf 14027202705) (lf 1433647) (lf 663631) (lf 17249050817)) (node (lf 1269787) (lf 1499191) (lf 16980353181) (lf 3195229)) (node (lf 53330676293649) (lf 69823350956079) (lf 495452590436827174) (lf 16912678936))) (node (node (node (lf 92919001391241) (lf 15033172035) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 1646665) (lf 17248886993)) (node (lf 10182836931262867980292) (lf 12819226795) (lf 15101206729) (lf 3326217)) (node (lf 414348759850500108) (lf 106115288719541) (lf 139652943691934) (lf 3187075)) (node (lf 106113677861009) (lf 106115691372719) (lf 7047258153) (lf 139648446742556)))) (node (node (node (node (lf 872488965) (lf 12080242740) (lf 872488965) (lf 872488965)) (lf 29139809902627) (lf 4362584096) (lf 4501501009324950700074)) (node (node (lf 647185) (lf 15436734566) (lf 647185) (lf 647185)) (lf 101716705222793) (lf 876623) (lf 140754468831452)) (node (lf 84023517546408279781031942) (lf 11879653521) (lf 53332287348761) (lf 3244321)) (node (lf 4228112407) (lf 549471593488007194) (lf 9445746396616225063072) (lf 1105999))) (node (node (node (lf 11074183301) (lf 125356540198966) (lf 11074183301) (lf 11074183301)) (lf 125906229436579) (lf 9445602264933595480224) (lf 1135037413930598604)) (node (node (lf 2214731785) (lf 139653278580836) (lf 2214731785) (lf 2214731785)) (lf 3288686629) (lf 3984911095072614285324) (lf 140754603065566)) (node (lf 119307280507029) (lf 29140413874196) (lf 6376087579) (lf 3260743)) (node (lf 53328528793629) (lf 864795044787683484) (lf 127558718357668) (lf 98966247473176))) (node (node (node (lf 40134925950981) (lf 109964048269376) (lf 40134925950981) (lf 40134925950981)) (lf 56628540203047) (lf 125907571875973) (lf 17248936173)) (node (lf 3422724115) (lf 7449485359) (lf 1712335) (lf 3187075)) (node (lf 10404368998033204142098) (lf 34088551858214) (lf 53332690034775) (lf 3211615)) (node (lf 88521357631641) (lf 69823216705591) (lf 1071984270166769830) (lf 100066027552796))) (node (node (node (lf 6198790635083801870468) (lf 17046683715) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663461) (lf 44535120437257) (lf 1071986469257216176)) (node (lf 99516071190661) (lf 16040583343) (lf 1810649) (lf 3211535)) (node (lf 103914386186381) (lf 106115288719513) (lf 436900847076180048) (lf 10469212167)) (node (lf 8264866511433774596240) (lf 140200686117023) (lf 128108608659657) (lf 105564391079976)))) (node (node (node (node (lf 1409392645) (lf 125356405981236) (lf 1409392645) (lf 1409392645)) (lf 55528894275619) (lf 106115691421881) (lf 130857723322538)) (node (node (lf 1187975) (lf 17047347326) (lf 1187975) (lf 1187975)) (lf 8560118005452542083208) (lf 1925325) (lf 139104060407996)) (node (lf 1253401) (lf 3959857203) (lf 6510288969) (lf 3326247)) (node (lf 10805829787) (lf 103366643761306) (lf 7181492323) (lf 15033171975))) (node (node (node (lf 1105927) (lf 105565599039546) (lf 1105927) (lf 1105927)) (lf 125906229436549) (lf 581699) (lf 13503516619794991923246)) (node (lf 5436088337) (lf 7315267621) (lf 14832738501) (lf 140203706269886)) (node (lf 119307280490633) (lf 103916265447573) (lf 12839366271999406604316) (lf 3195211)) (node (lf 35736342732825) (lf 1564735) (lf 57731273252903) (lf 10201096216))) (node (node (node (lf 40134926082057) (lf 123158187999296) (lf 40134926082057) (lf 40134926082057)) (lf 100616656707747) (lf 1630279) (lf 16040927409)) (node (lf 29138736029715) (lf 7449468967) (lf 1712209) (lf 3260675)) (node (lf 12483543195) (lf 105015777091751) (lf 53332690001951) (lf 3195235)) (node (lf 123705863954585) (lf 69823216672799) (lf 1908841) (lf 109961632350236))) (node (node (node (lf 7379454317793767399558) (lf 123158724870216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 468396903785332744) (lf 3837319128084159954952) (lf 1007715)) (node (lf 12147990677) (lf 4362477615) (lf 1613973) (lf 3326223)) (node (lf 8117288054694580748428) (lf 101716973658265) (lf 436899747296051232) (lf 12080021511)) (node (lf 2617548835) (lf 140200551866543) (lf 128108608430249) (lf 13892911144)))) (node (node (node (node (lf 4630814725) (lf 102266795671606) (lf 4630814725) (lf 4630814725)) (lf 29139809902597) (lf 141300197744817) (lf 1639370194860933196)) (node (node (lf 1302663) (lf 2064470) (lf 1302663) (lf 1302663)) (lf 3959808043) (lf 6241787981) (lf 69827243663423)) (node (lf 18143619751945) (lf 3691405347) (lf 15101272265) (lf 3244351)) (node (lf 10671579287) (lf 139101174472891) (lf 486445941139456068) (lf 15435874311))) (node (node (node (lf 581639) (lf 13893058618) (lf 581639) (lf 581639)) (lf 1026919682362613892) (lf 42336097181701) (lf 16040943791)) (node (lf 11879456905) (lf 59376849469476) (lf 14832738445) (lf 17249067233)) (node (lf 7969822190145161576596) (lf 103366442524836) (lf 15101304989) (lf 3178833)) (node (lf 53330676293661) (lf 69823350956091) (lf 495453140528414790) (lf 10201251864))) (node (node (node (lf 92918464454789) (lf 139650862661696) (lf 92918464454789) (lf 92918464454789)) (lf 127005875314855) (lf 98531217821735768159698950) (lf 15906709713)) (node (lf 29138736029701) (lf 11879702695) (lf 12396576851988690042896) (lf 3350935)) (node (lf 18143888187405) (lf 104465954168982) (lf 69825364418591) (lf 3285391)) (node (lf 123705863938201) (lf 106115691405495) (lf 7047274569) (lf 123155772080156))) (node (node (node (lf 5167620109) (lf 139651399532616) (lf 5167620109) (lf 5167620109)) (lf 92919941079177) (lf 8560226109437932765320) (lf 8523833451)) (node (lf 47830433718291) (lf 4362477585) (lf 51682952798278) (lf 3211543)) (node (lf 1302559) (lf 864792845495894168) (lf 141302345490593) (lf 12482723847)) (node (lf 3422904355) (lf 7084410014100092207262) (lf 15638012073) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22de415850d1059 0x22e6286851b0f7d 0x22ee44c851110ed 0x22ec286851710e9) (w 0x14cc2a785729177 0x4242ab8500917b 0x4142878502917f 0x230e118800a9183)) (q (w 0x1704462c67b069d 0x81400548c78496 0x17d412f82989193 0x230e11588c29197) (w 0x23360f181d30151 0x1b7600186df0db9 0x1a3a467c3a90d21 0x1d9439c48d18a7a))) (q (q (w 0x234e00184930da6 0x126a46ac3150659 0xc5c19548d78c56 0x1b4e36a86d291b3) (w 0x1da437746d58006 0x236e00180950da2 0x59403e814b0292 0xc5c19648dd82d6)) (q (w 0x23860e2840e91bf 0xa62471c2210655 0xd3a472c30f00ce 0x89419548e78496) (w 0x23ae10c832a91d3 0x1b7e04a86df0ded 0x19ec1a946f78e66 0xe841a248ed8b82)))) (q (q (q (w 0x23c607b834491df 0x17437687670dc1 0x75421848f3812a 0x178443d48f5861a) (w 0x23e6079834291ef 0x21d247dc22d0015 0x6ac20748fd8a2a 0x8bc11b800a91ff)) (q (w 0x240e0e284129203 0x1742482c24b0b81 0x151c34b490784be 0x242e0db84149213) (w 0x1402486c5550ae5 0x13cc2d8490f8aaa 0x244e017800a9223 0x245607983a90681))) (q (q (w 0x1a4a48bc3c50819 0x69408949198a8e 0x1cda48dc35d06c2 0x25424986ef0ed2) (w 0x247e1e786a6923b 0x19ca490c9010689 0xddc3f74923861a 0x148c0a0492586ea)) (q (w 0xea434c492781e6 0x1fcc2fd88788d33 0x24ae186866c9253 0x1a4a496c0f309f5) (w 0x17f42d4492f8752 0x1aec42b49318896 0x24d63c0800a9267 0x2a49bc78b1185))))) (q (q (q (q (w 0x139c2c749398f0a 0x24f622585a89277 0x202249fc4e70905 0x16ba4a0c37706f2) (w 0x25162fe89438896 0x2a38cc7690e31 0x148c0a149478ef2 0x1c1e3b487069293)) (q (w 0x19d24a5c6110935 0x4f24a6c4e70d96 0x17e44a1494f83d6 0x254e1d4833e92a3) (w 0x8f24aac22b067d 0x255e14d82990406 0xa624acc3050151 0xd6a4adc30504b6))) (q (q (w 0x95c1b0495d87ce 0x2a24b0c00b12bf 0x259617089638336 0x25724b3c25706b5) (w 0xf8c054495d84b6 0x25ae1f586b092d3 0x17642d1496d8d7a 0xc54197496f8b22)) (q (w 0x25ce12b829092e3 0x2a4bac96f10b1 0xa6414d89778406 0x17262e486b692f3) (w 0xd0a4bdc3070151 0xddc079897d9186 0x1cbe3af872e92ff 0xa5a4c0c6410d61)))) (q (q (q (w 0x12dc347498384be 0xff41af49858972 0x2626298868e930f 0x126a4c5c6270b55) (w 0x8b414b498d8c46 0x264617380a8931f 0xa624c9c3b70729 0x96c0544995860e)) (q (w 0x26661ef835e932f 0x266e14c82030535 0x26761f683ef0151 0x204a4c6c62b1319) (w 0xeac349499f8a1a 0xeb434949a18a8e 0x269622584fa9347 0xaf416286070549))) (q (q (w 0x269e076813c8c0f 0xfc41ad49a98a46 0xfd41af49ab84b6 0x26be1d28692935b) (w 0x66c4c849b18a8e 0x26460cb8395072e 0x25a24d9c5550d4d 0xfcc1af496987c2)) (q (w 0x26de309849a936b 0x204a4dcc1df0279 0xf3c42f49bb8aaa 0x26fe3138858937b) (w 0x27061fb83f90151 0x1a3a4e1c2330685 0x2c420a49c58c32 0x272639b8492938f)))))) (q (q (q (q (q (w 0x1a424e5c3b706bd 0xc3421449cd8d7a 0x27461758298939f 0x274e0a983f30729) (w 0x1fe24eac6330d45 0xf3c1a849d78a1a 0x276e33c86a693b3 0x11c24eec6830711)) (q (w 0x104a4efc4730166 0x11824f0c0b1015e 0x1b424f1c4650bee 0x16442d049e58ed2) (w 0x1b3c39a849293cf 0x30c17180a88d9f 0x1cd627480a885c7 0x27a618883090151))) (q (q (w 0x18e031844d0901 0x17324f5c6210b51 0x82c19549ed8c76 0x27c608880a893df) (w 0x19aa4f9c63b0b95 0x27de31e89f58c46 0x16ba4fcc6270d1d 0x250a4fdc23508a6)) (q (w 0x1d9c37c49fd8bde 0x27fe00180e30d9a 0x1c82500c0c30151 0xf74390c6f30ebe) (w 0xe6c19f43dd812a 0x10c2502c3751407 0x281e0f3830b06f2 0x8fa4dbc4bd136d)))) (q (q (q (w 0xe5211cc239000e 0x178c13b423f87be 0x92c13a4a098496 0xf41a94a0b8bba) (w 0x4144504a0d8076 0x284618b88ea941f 0x1cea509c19f02ad 0x1d2c36cc4930db2)) (q (w 0x285610d827a8e77 0x19d250bc25706b9 0x4c41484a198bfe 0x286e02b81268263) (w 0xedc1ae4a1d8372 0x28862a68570943f 0x103a511c04904f5 0x1ce42494a25836e))) (q (q (w 0x289e2f685aa8e73 0x1052514c4bb0b61 0x97c1ae4a2b837e 0x1cfc3b386ec945b) (w 0x55a517c4df012a 0x3dc1a04a318346 0x28d607983409467 0x16fa51bc2fb0829)) (q (w 0x1bbc04a4a398b22 0x146628c8a1c8ddf 0xd4250ec4590b85 0x95c48d4a3b820a) (w 0x28f611089709237 0x28fe08080fd11b5 0x234a520c3150655 0xcf2521c5970b32))))) (q (q (q (q (w 0xee44254a45874e 0x96c1ae4a47881e 0xd7c17589629493 0x137423a496386c2) (w 0x14fc28f84fa9497 0x22a428688a0949b 0x294628a88a0949f 0xee451d4a538f92)) (q (w 0x295e18a835294ab 0xd9252cc2ab0731 0x1cf42494a5b8482 0x29761b9833c8e7b) (w 0x257252fc52709f5 0x18ac347495d86da 0x1a4c4db869094c3 0x298e32085ca936f))) (q (q (w 0x140a372c7650dc9 0x1b414c4a6581f6 0x29a61db834e94cf 0xa394c7650e51) (w 0x13fa366c7670d9a 0xc5c1984a6b8a9e 0xc3c035829894db 0x29c611a85aa94df)) (q (w 0x2a2539c6150555 0xc342184a758f02 0x29e62fc85a894ef 0x29ee26a84cf0ce5) (w 0x32253ec2250f85 0xff40544a7f80ce 0xc2c4ac4a8187f6 0x23de47b87f292b3)))) (q (q (q (w 0x23dc2f585df0ffd 0x2a0e18a88ea91ef 0x2a1611282190ff9 0x2a2543c39d0f9d) (w 0x1402544c3e907ce 0x12f44a54a8b81f6 0x265a4a5c6730cea 0x265e1af835d0222)) (q (w 0x174e26a84d10ba5 0x12de25b84bd0b59 0x10ca2d6c31511c5 0x19043394a8d86f2) (w 0x15544204a8f8be6 0x239a548c8431096 0x82c14a4a93862a 0x13f42e14a958482))) (q (q (w 0x1bce3af86f2952f 0xf6c390c7210129 0x2a6e024813c9533 0x1c3254ec241069d) (w 0x724386c6ed0ece 0x18c42ea4a9f812a 0x15bc23484fe9543 0x1c3638680949547)) (q (w 0x2a962af855b1239 0x29d2553c1550729 0x1141ad4a75907e 0x288c0a24aa98086) (w 0x2aae00686d49447 0x2ab6021804506c9 0x51425f80290115 0x1d6a25fc06714fe))))))) (q (q (q (q (q (q (w 0x124c31b87370ed2 0xc36987088927 0x53e0a7838e8da7 0x16822e4c5c906c9) (w 0x30c4b247098cf6 0x259631885c08e6f 0xa557c24b04ed 0x4141a946d18da2)) (q (w 0x1c8639083d89563 0xc6c18c821f0da9 0x2ad631886b69567 0x279600189e50dfd) (w 0x1402379c6f30129 0x177c41d4ab7820a 0x16442e04ab9908e 0xfac36084309577))) (q (q (w 0x5b60b68154957b 0x1d2539c2e914e5 0x135432540758082 0x159626985648c97) (w 0x9aa2b3c4d30acd 0x114133426b808a 0x9a6022826884cf 0x44a08ac0430229)) (q (w 0x133c27641138086 0x1de020807689db 0x1ba038c04100e1 0x104039406f8082) (w 0xb8e26a82e280e7 0x43255fc3f50d6d 0xec087410d8076 0x138626384e0821f)))) (q (q (q (w 0x117222dc03f08b5 0xfc22f445d807e 0x16601c805888bf 0x17202dc03900b5) (w 0x10d4221405d8072 0x111621a84448887 0x18da2b0c4cb0ac1 0x131c26f4637899a)) (q (w 0x18e6266863889bf 0x94a2cdc4390b35 0xec0854253807a 0x94601e82508217) (w 0x256a12ac03d04a9 0xc744ec495b86da 0x279e2ec89e693b3 0x18a4fbc6b913ed))) (q (q (w 0x17fc53740638a46 0x23d61bc88f494df 0x2642479c03911e5 0x10e45214991814a) (w 0x124e26684929487 0x252a51fc03b147d 0xdc44cb494b94f6 0x2a8e2858aa2932f)) (q (w 0xa36bc6d70005 0x1bc404a40038db6 0x1bb637680948db7 0x166a04ac6f50129) (w 0x1d9c376459b8eae 0x1bc63b486fa8ddb 0x1d1a37ac7690e4d 0x1da436846fb8ed2))))) (q (q (q (q (w 0x1c9e3b489c88da3 0x1cb22cdc7690b35 0x1d94380472d8eca 0x1c4e3b287128e03) (w 0x1cc236bc75f0dad 0x1d4c00147318ea6 0x2563a980948007 0x1c12373c7230dcd)) (q (w 0x1c8c38b47058e46 0x116e21b845a8e2f 0x117a22ec43708b9 0x132422d445f886e) (w 0x1176264845c88b7 0x2a22fc4c908bd 0x134423147238f22 0x1186268846088c7))) (q (q (w 0x2a232c4d108c9 0x11c00547478f0e 0x1d5e01b800a8ea7 0x126a3afc78f0015) (w 0x13444f147658f22 0x1da63c5800a8ecf 0x2a3c8c7750015 0x1e7400549c98f52)) (q (w 0x1dc63b8800a93c7 0x2a560c7a10015 0x1df40054ac38f2a 0x2b1e3b6800a958b) (w 0x2a564c7a50015 0x27c4c84acb8f32 0x2b3618a834e9323 0x4ea567c31506a1)))) (q (q (q (w 0x165433e4ad1822a 0x154439e86dd15a7 0x2b5e1fa839295ab 0x2b6618c831b0da9) (w 0x2b6e03484e90191 0x2b7628d85170f71 0x2b7e288851d0f7d 0x23f656f88fd0f71)) (q (w 0x22e444c85150f81 0x2b1c28a8ac295bf 0x21cc28b888695c3 0x221c28d87bc95c7) (w 0x1d1c3af88da95cb 0x13ac35f858e95cf 0x22143cb88da95d3 0x67c08a4aeb90ce))) (q (q (w 0x228c2f387fa95db 0xc74123834e95df 0x2bce10e827a95e3 0x117e26486f708bd) (w 0x1bde121820d04ed 0x215257ac243147d 0xa7c46d4af7820a 0x2bc61e58af095f3)) (q (w 0x2bd257dc54d0d65 0xa8c2494af5848e 0x276457a834e95fb 0x103257fc3cf063a) (w 0x1d8431b4b0185f6 0x2c163068b03812a 0x2c1e15085990401 0x49c0908051147d)))))) (q (q (q (q (q (w 0x1440e181269613 0x15442ac891c9617 0x2c3e2c885c2961b 0x1172588c24b0bba) (w 0x2c32589c6db0e5a 0x20aa58ac4dd09b2 0x1a0c4d94b179366 0x2c6e414849a9633)) (q (w 0x2c760e281b70fbd 0xd741b081a50225 0x2c8610e85a0963f 0x26ca591c8110935) (w 0x1cfa592c683077e 0x1682593c4df0d9e 0x1b6a594c5910bba 0xcca595c3c70792))) (q (q (w 0x18c42e54b2d8432 0x214c24d4b2f88ae 0x90407d83649663 0x2cd62a685009667) (w 0x1a5a59bc3bf1449 0x9042e64b398c4a 0x17bc2d44b3b84ea 0x112453c4b3d8892)) (q (w 0x2cfe1e986a68893 0x1a9a5a0c3e913d1 0x9045504b43877e 0x2d163fb849a9543) (w 0x2d1e3418559167d 0x1a8a5a4c4390cf9 0x7325a5c4cd0996 0x61c35341cd8e1a)))) (q (q (q (w 0x64459f4b4d830a 0x27940874b3f8d06 0x1b1c35c885e969f 0xbe41dd840c96a3) (w 0x2d56362888496a7 0x2d5e0d883bd081d 0x21425acc2f304e9 0x15d25adc8950d7a)) (q (w 0x22a25aec4c70996 0x217a5afc6b90d8a 0x1b2445449339266 0xd9c1a04b618d7a) (w 0xea41d687d296c7 0xec01c812496cb 0x2da62cc85c296cf 0x2dae5a4831d1045))) (q (q (w 0x2c025b6c05704ed 0x4c13c4b6f877e 0x6fc2074b7184ea 0x2dd618b838a96e7) (w 0x296a5bbc6810d4d 0x63c0904b79876e 0x2df61b3833e96f7 0x1bba108c2110b41)) (q (w 0x1ac25bfc3d707aa 0x3ec1af4b81876e 0x189c3f04b838a02 0x2e1e3138816970b) (w 0x2cc25c4c88b11ad 0xbf413d4b8b8c56 0x2e263138b88971b 0xd425c7c8930935))))) (q (q (q (q (w 0x6c42074b91879a 0xaf425680809727 0x70436d44ad857e 0xd3c57a8350972b) (w 0x28560258a14972f 0xd9c2198b410859 0x2e663158b449683 0x1dea108c5950421)) (q (w 0x46c13b4b9b941a 0x131c265856e973b 0x1cee39d8536898f 0x1a925cfc0b5024d) (w 0xc744734ba1879e 0x2e9610786d09747 0x17325d3c2d91239 0x2eae2f98ba984c6))) (q (q (w 0x2eb617c83c70819 0x24725d7c34d04f1 0x1b525d8c76f0faa 0x2e425d9c7390b2a) (w 0x167a5c8c31d0202 0xb3c2494bb58b26 0x6060c0838a976f 0x2ee616b82cf04e9)) (q (w 0x103a569c32315a5 0x15ca0c0c3bd0302 0x19c25ddc1830322 0xc8433e4bbd8c7e) (w 0x2f062c98b20977f 0x2f0e1e683cb0db5 0x2b125e2c6090cf9 0x1a8a5e3c7cf01ea)))) (q (q (q (w 0x1a8a597c4ff165e 0xe9c3e84bc98aaa 0x2f3612585c29797 0x178c5e6867b11cd) (w 0x2f3e0828354979b 0x2f4618f83210da1 0x2f4e08180ff11b5 0x2f5639c855d0db5)) (q (w 0xd825ebc2a70411 0x186c5e04bd986d6 0xd7c13289f09783 0x27c61b78a8906ba) (w 0xcb25edc6790d49 0x36c0934bdd81ba 0x90450f4bdf8096 0x2f8e21d847c97c3))) (q (q (w 0x2f9618a83c506a1 0xaaa4bdc30f12f5 0x8a41974be7840e 0x2f9e1728be697d3) (w 0x116a261c4e30985 0x103a5f5c6d10e56 0x2fbe1e18bed836a 0xe641c9839d02a9)) (q (w 0x262e2fd898a97e3 0x1a425f9c23314b9 0x2fde3638bf58c4e 0x2fe6118822b1269) (w 0x4825e6c4591799 0xda448d4bfb8372 0x2ffe117894297fb 0x263641f898d0d21)))))))) (q (q (q (q (q (q (q (w 0x159a600c0f91269 0x11642814c03833a 0x301e0828513180b 0x30260f0830b0865) (w 0x15ba605c1c50829 0x82c1a14c0d8aaa 0x30460ce8564981f 0x16fa609c5310d25)) (q (w 0x115c2824c1588b2 0x2ca61108b28982f 0x3066082850f0a01 0xa4260dc6810d45) (w 0x3ac1a04c1d85e6 0x2dde5bb891c983f 0x2f8e2d1804917c5 0x1052610c6811239))) (q (q (w 0x19fc6104c23838e 0x1bb437480809843 0x309e10c827a984b 0xd12614c6410ba9) (w 0x197434b4c2b8416 0x98c1b24c2d8d26 0x15542ab83dc985f 0x30ce065810a9863)) (q (w 0xa5a61ac2410b89 0xcb261bc023005e 0x2472559c3331566 0xcca61cc3c70792) (w 0x27f427d820b01a6 0x2b6433e4c3b8896 0x30fe0cc835e987b 0xcb2620c7090655)))) (q (q (q (w 0x1b6c3688ad901ae 0x2ee431c4c438dde 0x311e18c832a988b 0x31262ab854f1239) (w 0x2472625c3011845 0x10545f783c1038e 0x9bc1954c4d881a 0x3b427d426f869e)) (q (w 0xc54137840c989f 0x31461e28acc84df 0x1b52629cbd106a5 0x2ebc0924c5581aa) (w 0x315e5e886ee975f 0x3166123824311b5 0x247262dc4590a09 0xc5451d4c5d8c66))) (q (q (w 0xedc0d5843098bf 0x1ce40fb86d498c3 0x31960fb832a98c7 0x15d2633c45909fd) (w 0x1ac2634c0b3015e 0x31ae32086af0352 0xb8a531c5ed14c5 0xfac216842b187e)) (q (w 0x31be0ee8a8c98db 0x1cd2638c6230d21 0x19ca39aca8f18d6 0x2a2639c6cb09ce) (w 0x8cc4c54c7583a2 0xc341b9829298ef 0x31d60f08c7498f3 0x31ee2a4862b0d2d))))) (q (q (q (q (w 0x16a263ec2210b49 0x19ec2d14c7f8bda 0x14044204c818656 0x321606c832c9907) (w 0x85c1148ad90da2 0x322633d88e8990f 0x238a645c5111081 0x1ae44c048e38cf6)) (q (w 0x97c1b8835c991b 0xb3c16585c0991f 0x324e56c8c849923 0x212264ac7130db5) (w 0x325e29084fb0a7a 0x34c06e843b0f66 0x28ac42183330b46 0x89441d85e51912))) (q (q (w 0x2e40c986da9933 0x326e16685770ae6 0x212c64ec6b90d1d 0x1ce430288411792) (w 0x326c29885331092 0x325c42181bf081e 0x19e43bf8839107a 0x10f436a87b30c32)) (q (w 0x34c06e80e10876 0x168c2d083190636 0x1dfc41c832b0666 0x89441d85e51912) (w 0x322e41d8c8b1932 0x168c2d084a50885 0xa64088897a992f 0xdc412f806d06c2)))) (q (q (q (w 0x179c2ec87ed108e 0x1ecc3928c970bae 0x374070881f0d9a 0xccc18a83190636) (w 0x1e043bf88390656 0x322c2338c89107e 0x5040cc897a9913 0xdc412f8299028a)) (q (w 0x5140cc81409917 0x326632085cc992f 0x50a64fc3711195 0x3222650c3710222) (w 0xdc44c14c89844a 0x328e30c88d09307 0x329636687250885 0x3640708319094a))) (q (q (w 0xccc19585a10b46 0x119c3bf883911c6 0x1cd2653c5e70442 0x31ac4c089e907da) (w 0x260631e896a8e6b 0x32a646886190b41 0x32ae47182210bce 0x2104551c54f1545)) (q (w 0x2f0439c8533195b 0xc6c070843d0daa 0xcac19985a30632 0x20e441e8cab1086) (w 0x20ec11085e70efe 0x15ba653c8e3194e 0x329a655c5330aa2 0x212464488370d8e)))))) (q (q (q (q (q (w 0x8841994ca78fda 0x32c61128332995f 0x19ec6544cb381ba 0x20dc36482250656) (w 0x18ec46b4ca99912 0x211c1868c73129a 0x175c2f285d91076 0x322441b883f1952)) (q (w 0x207a46bc849194e 0xa6c465820b1482 0x2536186837900da 0x7ba369c6d302a1) (w 0x2a2421883630332 0x97c4658a6f00da 0x1eca639c30d06da 0x207c18a8bdd129a))) (q (q (w 0x20ec42386c718e6 0x1e042eb85e50bb2 0x322441b8159107e 0x253642488d7194e) (w 0x1ce2639c31511d1 0x38465286d5195a 0x129430d83190636 0x279c4b7832b0666)) (q (w 0x1dfc41c883d044a 0xd8a654c8d71086 0x2a2405483638222 0x32b61bc830b060a) (w 0x97c65683791195 0x31cc40f8ca9108e 0x20fc6448837194e 0x2a246474cb58f02)))) (q (q (q (w 0x32a44238cb500ce 0x20fc3c08c73103e 0x1e066538c89106e 0x8a45dd852f0da5) (w 0x5942b983190636 0x146c5ee83330242 0x1e043d980dd0372 0x235c421877f1072)) (q (w 0x1a3c5e48b508da7 0x2b6439c86051082 0xccc2d080e10c32 0x20f433c867b044a) (w 0x14c4644877f1072 0x210c36985350a66 0x23a44a6884911ae 0x1e062c98bb28da7))) (q (q (w 0xd8246bc6c70d1d 0x15442b9494d84be 0x8946204bb38a66 0xc6c06b832e9913) (w 0x147c49d432f8442 0x323e10c87ea9277 0x28a2653c22f067d 0x65c5004a298982)) (q (w 0x32a636389229403 0x1a8a65ac3c50d4d 0x11642aa85bf0cee 0x32e6019800a996f) (w 0x17423edc7db0935 0x1d4e11a822d0ea6 0x32ee14980bf052d 0x32f609f80230285))))) (q (q (q (q (w 0xd8265fc0730285 0x18ec2ea4cc184c6 0x3b429184fa9987 0x67e0cf8112998b) (w 0xe240fc82c911b5 0xa6a663c1c70812 0x134c3574cc980da 0x15643534ccb89aa)) (q (w 0x333e32286b0999b 0xa62668c3df0855 0x2d8a669c041008a 0x1cfc26f4cd5874e) (w 0xd041158bc699af 0x2f1e3e783ad067e 0xd0266cc3a30729 0x8c44e44cdb8742))) (q (q (w 0x8cc4a14cdd8456 0x33861188ac699bf 0x194671c2350535 0xf1c31a86a499cb) (w 0x33a610986d499cf 0x33ae032844f08fd 0x33b612d83fb06b9 0xd82677c0f90015)) (q (w 0x3072678c043008a 0x3e45634c1d8416 0x33d622c87be99e7 0x33de11582311591) (w 0xd7267cc3f50d61 0x13fa67dc361034a 0x11044694cfd8aaa 0x137423b4cff887a)))) (q (q (q (w 0x176c2c88a1c9a03 0x340e26e8574943b 0x341626e81c70aed 0x183a683c5550f7d) (w 0x176c5874d098546 0x342e12c85cc961f 0x10ac216830518e9 0x343e1d286969a1b)) (q (w 0xfc612d83f106b9 0xa5a688c3df06b9 0x256a65dccbb00e2 0x1182689c09b00e2) (w 0x941494461808e 0x256c12d83051a26 0x345631286909a27 0x2a2268bc5f10ba1))) (q (q (w 0x345a68ccd0d1812 0x8141554d1b84be 0x16821f0c3e1072e 0x126a68ec5910bb6) (w 0x8a42d14d1f912e 0x4540a142298882 0x2e8a690c09900ce 0x3845d24ba38772)) (q (w 0x103a5d2c32d0656 0x143c5fd4d238772 0x444ff4d25820a 0x34a611883429a4f) (w 0x12c62b4d2b81de 0xea45fa4c5780a2 0x34be10382689a5b 0x10541dd81c70db5))))))) (q (q (q (q (q (q (w 0x11c2314d31881a 0x1196023846488c7 0x126a3b3c0470ecd 0x2d844994d33907e) (w 0x2d863138c7e9267 0x117a4c8c0991321 0x18a4224445f807e 0x31fe2fe8ce48893)) (q (w 0x2c1a672c5fd19d5 0x1b1c4974b078646 0x34d618b8bdc99d7 0x344a66fc5fd19bd) (w 0x2448d4d1386da 0x1d4e2f887529237 0x2ec24b1ccf112c5 0x1ae439a4bb18fb2))) (q (q (w 0x329621a8ca48e6b 0x2c3268cc36d1a31 0x1d5c5734b0d8996 0x2a962658aa48eaf) (w 0x2f4a573c4cb17a9 0xf462c4bd38076 0x31262658c4897ab 0x2c52618c4cb1861)) (q (w 0x10d467f4b158996 0x315e01c8c5698b3 0x326a645c5f51915 0x132c56a4c9b96ba) (w 0x2ff60048bfc95ab 0x2bca56acb4915a9 0x276c47345e98bd2 0x72e38681ca95e7)))) (q (q (q (w 0x1cca386c36f06bd 0x2e3a373c05b0dce 0x1b5267fc6290c42 0x336a69bc21f041e) (w 0xb9c2004cdb81d6 0x34e667d835d0412 0x20ba69dc0570249 0x2c6a69ec8af078a)) (q (w 0x1a4463d8d3f8c46 0x18ac69f4d418d8e 0x4926a1c6911a7f 0x184c1c94d458196) (w 0x3526076837c9a8f 0x16c26a5c6210b55 0x8dc1a24d4d8c42 0x10b4188899c9a9f))) (q (q (w 0x2543b04d518866 0x70c02881248ec3 0x1a9c16c86a29aa7 0x355e11783449aab) (w 0x20ca6a4c0f71a91 0x34c46f4d419a82 0x356e53c8a5e9ab3 0x12d633984b50cd9)) (q (w 0x357611582311589 0x2b626afc4b109f5 0xc045958d6181c2 0x105420783330656) (w 0x35961e7834e9ac7 0x1a4a525c0551495 0xcca6b3c691097a 0x2c5c4164d6981ba))))) (q (q (q (q (w 0x35ae0828d3a962f 0xd724f2c9e51865 0x4b61318c2f025a 0x35b667d83f10151) (w 0xe7460489691a19 0x34361b989549813 0x162a6b7c2411a21 0x35c636481e50a82)) (q (w 0x35ce26884d50ba9 0x220a6b2c31d1ac9 0x13442e54d758a2a 0x3f41a94d7789aa) (w 0x3e43914d798642 0x17ec1868a7a9af7 0x35fe1db840c9afb 0x360605280f702a9))) (q (q (w 0x41428a8c0510e5 0x29ec147888308fe 0x36041ca84030d72 0xda41bb88290f7a) (w 0x20441d1833f068a 0x279c2cf82250876 0x134405380a50bb2 0x135465485910c32)) (q (w 0x8944f3428f899e 0x360e0828c049b03 0x20a43de851d1106 0xe8c19f836906ee) (w 0x17fc4398d811022 0x174a147c619051e 0xa3c44785d38bea 0x36164f3888e851f)))) (q (q (q (w 0x1fdc10e86191ae6 0xaac5f38205051e 0x12644498b89055a 0x8942d0428f814e) (w 0x1a4c35c84029ae7 0xd1419f816d06d2 0x1c8a6c3c0a7014a 0xe5c6c38d898462)) (q (w 0x17646b988110726 0x36044084d8b8b22 0x363e30c83a31b1b 0xe4c6c3822b1b15) (w 0x361e6c08811072e 0x24bc1b9816d0681 0x20441cb8d870d8e 0x18640528d8f1b02))) (q (q (w 0xdcc6c4833e9b0f 0x16446b94d8b9a1a 0x363c6c588109b1f 0xea46b988109b17) (w 0x135465485d71b16 0x223c2c88619099e 0xabc4f34d738ba6 0x225c3418389081a)) (q (w 0xee41ff86b51b17 0x134c26a8347063a 0x20fc42980a7014a 0x332c200835c9b1f) (w 0x20446c7882906d2 0x29c05286891b02 0x35cc2e9888f0c32 0x20441b4833e9b23)))))) (q (q (q (q (q (w 0x1c8a6c9c20b044a 0xd044aa833f005e 0x1ae4665472386d2 0x1c8c46c88109997) (w 0x1c8e6c8883f1b26 0xc7430c8ccb1b15 0x20a4429883f0772 0x2e246c38d730e46)) (q (w 0x174c447828f0932 0xbdc17f86ee8ba7 0x8cc63c47238e4e 0x35fc1ae4d738bf6) (w 0x174e2e988929b17 0x20fc6c8c3bf0819 0x225c19f83a31b2b 0x29ec179827d1996))) (q (q (w 0x95c6bd83429b2f 0x223c6c38d8f1052 0x101c30c85f50502 0xbcc48b4d7b9b2e) (w 0x17d412f8a7b1052 0x361e11289e7111e 0x29ea6c7cccb112d 0x2042141c2870506)) (q (w 0x18bc6c78d7b1b0e 0x186424c84950b3a 0x2e2467f42878506 0xa3c24c82871116) (w 0x254c6c642878ba6 0x18bc2fa8281111e 0xc346be86731116 0x1354141828710a6)))) (q (q (q (w 0x186424c84cf092a 0x1b1c44942838ba6 0xc741c98d32850f 0x20a420183c5069e) (w 0x29c0528499092a 0x3612052c89710a6 0x904052825f1b26 0x224c5c486b90d12)) (q (w 0xa1c14786190932 0x2963fb85d30506 0x1ad2141c0cb06a5 0x82c4f3428f87d6) (w 0x254e11082768ba7 0x29ee34183170cf9 0x245a6bdc26906c9 0x189c4494d7d85f6))) (q (q (w 0x8746bb8d849b0f 0x2946c3888b0c32 0x134c26a828e9aef 0x220c6b587bc9b1b) (w 0x162c29085090356 0x35ae26784d30b0a 0x9da6c7c2410ba9 0x140427f834d08d6)) (q (w 0x35aa6c9c5551366 0x364c4414d6b8a7a 0x16944398ae30cee 0x279c44785f31642) (w 0x364e10e85d7110e 0x35ac43985f31b09 0x20a466588971b26 0x279a6b5c88b043a))))) (q (q (q (q (w 0x3cc5b14d85843a 0x13fc4414d938752 0xbd417e846b161a 0x1754120827504ee) (w 0x2b8c5e085a5087a 0x1e3426884d5110e 0x2b8e10e887310c6 0x84417a82fd17a5)) (q (w 0x15c2f4812517be 0x144429081ab0f7a 0x1f6c44185850b16 0x21cc5718d710a7a) (w 0x225c6c2888f0be6 0x12544498d6b1b1a 0x131424c84cf09a6 0x175c052861910c6))) (q (q (w 0x2b8e4458d770cba 0x279c4478d8f04e9 0x186426884d505f6 0x214c10e888b0bae) (w 0x35dc052888b15c6 0x1b1c46740a59b0e 0x35bc69944d1814a 0x204410c8a1104ea)) (q (w 0xdbc24c849509a2 0x29426a867105e6 0x175c1438893099e 0x1a54211858a89a3) (w 0x224c29e84cf09a6 0x29426a86cb0ce2 0x3dc66a4423899e 0x1a6266ac7db15c7)))) (q (q (q (w 0x15cc44985310d8e 0xa3a34cc1b9014a 0xa3e26984d50d82 0x126424a869919a9) (w 0xa3c44b85551aea 0x1a661cf8690851f 0x12545088d331126 0xa3c40880a50932)) (q (w 0x221c14387bd1106 0xa3e42984d10846 0x281443980570f79 0x86444588110bf2) (w 0x9d413c820b043a 0x1402211c2f30bae 0x28162aa84d1869a 0x20fa071c6f101c5))) (q (q (w 0x2042211c4231aca 0x222c34883a90b5a 0x108c125888f0bda 0x1b1c3388ccb112e) (w 0x29426784d51126 0xa3e147882910a6 0x1fdc18682870ce1 0x133c26a8853051e)) (q (w 0xdac66d4287814a 0x108e1258354851f 0x1b7a378c3b71601 0x3dc477483f838e) (w 0x332e17d8c0a91df 0x1fda66acad90655 0x9ea6b5c88b0bf6 0x8946b54d6f809e))))))))) (q (q (q (q (q (q (q (q (w 0x35ae18a8a4111d6 0x35c60278ad90db5 0x9ec0e381b505aa 0xbec51b840d04ea) (w 0x1fdc439821911d6 0x1e3426285fb0bf2 0x308a6bac5d710c6 0x35de5958c2385fe)) (q (w 0x2b6439c85510d4e 0x186c55f801d112e 0x1c2469985a30c3a 0xccc46c86790cf6) (w 0x35d444582250656 0x125426a8d6b1052 0x1e34262849909a6 0x134e44385d710c6))) (q (q (w 0x1c2602d86e50db5 0x92400a80af036a 0xbec13a827b082a 0x17fc44787f712de) (w 0x1e3426284670be6 0xaac1c94abf8bae 0xf1412a8d3303ea 0x25444b871516de)) (q (w 0x180416a85b5191a 0x126424a826d04ea 0x175c3c684c5014e 0x362419e4d6b876e) (w 0x35ac3fb837712aa 0x6d43ed83ad01d6 0x103420a8a2b038e 0x2dda6b5c499092a)))) (q (q (q (w 0x2c342628409036a 0xd02262c78d10c6 0xefc699878d8746 0x186c07984c5081e) (w 0x223c4b78d1d094a 0x1ae42fa8377112e 0xbdc17f86710fee 0x21cc6b582f305f6)) (q (w 0x125426a8117157e 0x16740528499099e 0xaaa262c2871126 0xe8c1c9836912aa) (w 0xefc1e28d331052 0x19c43fb86b9112e 0x103c17982fb076e 0x133c24a84d5082a))) (q (q (w 0x218e05280a70932 0xddc19e820b0989 0x6fc3ed80eb075a 0x7143de84950932) (w 0x224c269881110c6 0x1312439c887050e 0x1ef443987f7043a 0x20444438863038a)) (q (w 0x1316143889309a6 0xf14699828f1051 0x1f6c44b87bd16de 0x103451586b9038a) (w 0xc4c17d8671146e 0x131444585fb0fee 0x1264267849509aa 0x101c05280a7013a))))) (q (q (q (q (w 0xa1c2698811110e 0xdac51a42879126 0x15cc2aa8882851f 0x103c0668cc6898b) (w 0x1a0c1c5801b081a 0x2d1c46c88df077e 0xf145b944d3862e 0x20461dc8b728fef)) (q (w 0xa1c05286c511a1 0x28ac3ed42879126 0x12546c88d33074a 0x225c42982f30932) (w 0xdc450b4495910e 0x27424c83130556 0x5f204ec829014e 0x2741c940a78a8e))) (q (q (w 0xbcc20683b7078a 0x214c362866f092a 0x19ac35c88970d8e 0x27626a84cf014a) (w 0x225c34b85310989 0x1ef40e28ae50d72 0x1b1444386c710a6 0x135426780a50cd6)) (q (w 0x1ae43628495013a 0x1354337866b0d8e 0x27614380a5099e 0x365224ac36b0681) (w 0x225c42982f3013a 0x19bc33586c70d72 0xa1c05284cf09aa 0x296179840c813b)))) (q (q (q (w 0xd0a04ec09d1125 0x81c133428786d6 0x1316089835e8933 0x2912267c3ad183d) (w 0x80c58f44d581d6 0x20a6077833c8f7b 0x1252429c3ad1231 0x325412a486381d6)) (q (w 0x21ce6b0833284ab 0x1682441c15902a9 0x774214488791c6 0x28d2447c36f1117) (w 0xf841ca489386ea 0x225e0fb88da87c3 0x236e1a1822b0015 0x20a2522c36d06b9))) (q (q (w 0x1b743994abf8462 0x2b961dc840c8dbb 0x140a431c3ad10c5 0xefc2074b77820a) (w 0x151c2a187da992b 0x1f942a28b8e998f 0x15d2699ccc71a3b 0x1f3a24fc573093e)) (q (w 0x2a6b0c8330a8e 0x3ec4cc444f889e 0x30406382989ad7 0x9e01384549aeb) (w 0x5d224dc09d0935 0x2744664d8782ae 0x2a604e80a8919b 0x27a24b4c09d12d1)))))) (q (q (q (q (q (w 0x2744db49e9813a 0x258e04e8962936f 0x26724cbc09d132d 0x2744e0499d813a) (w 0x2a0604e8a809383 0x2a2239bc09d0e6d 0x2745a04a89813a 0x25ee04e897a9683)) (q (w 0x1cd24f8c09d13e1 0x27463a4735813a 0x322e04e8c8a98eb 0x32b268cc09d1a31) (w 0x2745004cad813a 0x354604e8d509403 0x35b24acc09d12b1 0x2746044d6d813a))) (q (q (w 0x1146228849a813b 0x30262bb85290ac1 0x126a6c4c7550ac1 0x363e3478d8d8a86) (w 0x2cc26c8c1c50249 0x80c1334d958a86 0x36661668c429b2f 0x25aa6cdc18f0249)) (q (w 0x1914054496b98da 0x18ac271866a98db 0x367e35c89f89b3b 0x19aa5c5c6231715) (w 0x2c7a6d0c6410be6 0x139c6d04da384c6 0xc44274894a9b43 0x369e35e89a09b4b)))) (q (q (q (w 0x150c6d4c62d0d1d 0x36b631e849a9b57 0x21e26d7c4df0add 0x126a6d8c5eb0bce) (w 0x36ce6d588d10c4a 0x347a6afcd5f0b1d 0x17d464c4db58a86 0x36e622885ae9b6f)) (q (w 0xd926ddc25b0151 0x1ae43494dbd87ea 0x370631285b09b7f 0x25aa6e1c3ab1a31) (w 0x191c2ea496b8d7a 0x371e2fa85d09b8b 0x37262fa86410b9d 0x1d9e2ea87670b99))) (q (q (w 0x2de62068b7904e5 0x372e03481db0289 0x373611a80830069 0x265a4c7c257131d) (w 0x17426e7ccf11502 0x3402d4dd184c6 0x3756063866c9ba7 0x151c6274dd78cd6)) (q (w 0x373e1b88dce989f 0x232a6ecc37106c1 0x3344ff4ddb92f6 0x377e0ed80a89bbb) (w 0x13b26f0c3b7081d 0x7540544de3818e 0x97c6564de583ce 0x2a3e2748a8e995b))))) (q (q (q (q (w 0x9526f3c5490935 0x14c42b94255807a 0x11cc4ef80589bd3 0x37b65038dce9bd7) (w 0x37be012803308fd 0xda412f822b1a71 0x4e40ed89629be3 0x37d63138a269be7)) (q (w 0x1b6a6fbc3bf16e5 0x10541e481c719aa 0x86417d8bad081a 0x37e60748ac299ab) (w 0xd826e3c25f1b8d 0x11846e34dfb9516 0x98c5ec4dfd8a46 0x37fe077812f1596))) (q (q (w 0x66c09d802500e5 0x1b3437c40738132 0x38060da85728df3 0x3352701c24116b1) (w 0x381641c877f107a 0x35c2703ca111095 0x23ac5bc81b5038e 0x21b417d8219146e)) (q (w 0x29a6b8c8910f46 0xe4c14e82bd00f2 0xccc0d583b701a6 0xbec10c8415081a) (w 0x1a5c3118b98814f 0x382e0538e098a8e 0x3836311862b1645 0x382c707c5470d2e)))) (q (q (q (w 0xbec10c82c49c17 0x5f403c86970c32 0x36c4114884480f3 0x189c41d8e050cf6) (w 0x151c34b8a1111d6 0x2c943fc4e119c16 0x382c7088e138fda 0x201c59288129c23)) (q (w 0x382e7058e111c2b 0xbec10c864f1675 0x151c4018697185a 0x200c43f85eb1232) (w 0x35ba59dce0b103a 0x86441d8e050bd6 0x38167038a1105f6 0x382e7028e131005))) (q (q (w 0x1fa4708cb6f100d 0x2cec1d28e0b103a 0x227c59288489677 0x35c42aa8a8a9c17) (w 0x20045d6887d113e 0x2cec40d88b50a12 0x35c617d82749677 0x28aa70bc2f90825)) (q (w 0x2c943e84e1985f6 0x35bc4ff4e1b8fba 0x1f5c3ea876f0bd6 0xccc18c831b037e) (w 0xbec10c88eb082a 0x21ce439832a9c3b 0x21cc1058df51509 0x105420782ff1656))))))) (q (q (q (q (q (q (w 0x1fc43b987cb037e 0x1f9a6face1d0fea 0x387e4018e1d9c32 0x37d659d81171bea) (w 0x1fa4710ce190f99 0x1f926facb3b1bea 0x38964008e239c32 0x219259dcb3b1bea)) (q (w 0x2c4a6fac43719fa 0x3441964b138992 0x2fb2713cc330216 0xc045174e298792) (w 0x2cea517c49f0aea 0x1cc438a4b3b8a46 0xe942a380788e63 0x1fec51b81ab114e))) (q (q (w 0x2d40e5407981da 0xefc64a8181081a 0x1e442183170d06 0x1e5c442811702b2) (w 0x1e645487fb175a 0x21ca642c31b1909 0x6ec36d4e2b9a6e 0xc045954e2d835a)) (q (w 0x38b420a840f1c5f 0x1f7c6428e2b1c63 0x1e5c3fd8bad00f2 0x2054454888510ce) (w 0x2e2c34b40799676 0x37ca719c5471677 0x124431b4df38266 0x1d363a687630a72)))) (q (q (q (w 0xcac28080cb1a6d 0x72433c870f065a 0x309a046c08d1aaa 0x2a7a0e4c0b500aa) (w 0x60c280408d811a 0x21440e4808d0e1f 0x17ac2aa8783109a 0x72633c88ea811b)) (q (w 0x1bcc6aa86810a71 0x389c37f87030df6 0x63c0e489b29a6f 0x15d426e85011a6e) (w 0x15540468573093e 0x5642918855109e 0x1e0c4288347022e 0x217c3f788090a12))) (q (q (w 0x30ca046c07910ae 0xcb45d285010dfe 0x340a0e4cc850cf2 0x355436d4ba5837a) (w 0x34de6428e2b0392 0x26cc71ac18f0a01 0x2ecc24f87390cfe 0x15545d28d37035e)) (q (w 0x38ac2918855109e 0x215c04687d3190a 0x21343c1885f0fde 0x45c03c880910a2) (w 0x362a03cc509068e 0x1b42fb829905e6 0x3772046c37104be 0x3a44a34d8b8036))))) (q (q (q (q (w 0x38de36988449bbb 0x1e250fca1f081d 0x97c6fd40799bfa 0x37f642a85551bf7) (w 0xdac4318cdb1c15 0x8dc5644e3980f2 0x38e458088029c77 0x1e41b5835d076e)) (q (w 0x38fe5b788429c7b 0x390645487fb19b6 0x38f603c836b1c7a 0x17ac1a1820b1ae1) (w 0x38e4401852310fe 0x90403c80eb06d6 0x1e41b58e411c7a 0x35c603c886310ba))) (q (q (w 0xe8c24a80ef0015 0xd0a71cc36b19e2 0x2dcc70d4e3d80e6 0xd7c66083b71c72) (w 0x28dc7094e4186d6 0xe8c721ce1b037e 0x3894720812f092a 0xd7a712cd7100f2)) (q (w 0x389470f4e419bc2 0xe8c71f4d719ae2 0x38964538e1f892a 0x1fec45480791bfe) (w 0x2c6441b4d719ae2 0xd7c66083b71c72 0x37fe2aa8a8b06d6 0x217c03c850910aa)))) (q (q (q (w 0x35c442e8d7110ae 0x8bc11b89389ae3 0x1d9e17787669c73 0x97c5ec812f050d) (w 0xdac6788d711186 0xc04593407980f2 0x2c9e209849f0aea 0x103c31a81c70de5)) (q (w 0x10526b8ce290d52 0x35dc6b84e4585fe 0x38a471387030e02 0xbe422c84929ae3) (w 0x1324209849f164e 0x35de311849a964f 0xe9463dc69718f6 0x38147084e478a8e))) (q (q (w 0x1412702c5231c8e 0x1fe422c85551ae2 0x1fa43fa87730fe6 0x45c2918e050ffe) (w 0x381603c8509068e 0x1412708ce190fb9 0x38ba724c03b007e 0x3214515840f1c56)) (q (w 0x220443287dd037e 0x1f5a717c8130f26 0x39363f18e4b88b2 0x19fc3408b27037e) (w 0x37d44d98cfd0d52 0x319c3eb4e4f8aaa 0x394628485550fc6 0x1c0421b810b0a09)))))) (q (q (q (q (q (w 0x2d741808b2b1a6e 0x39440df8c851456 0x392472783c9022e 0x1cf269bc5090aaa) (w 0x18cc53586df093e 0x32dc22c8ba5037e 0x203c40c880d0f9a 0xf241e38d371016)) (q (w 0x38bc2aa8e491c9e 0x14241a3852311ee 0x2e9a69bce0500f2 0x103c45e849f0c66) (w 0x1fcc5d28cb71c52 0x6fc2aa852311ee 0x1fc43b987cb0ff2 0x381469b87ff0fea))) (q (q (w 0xf725d3c0790a12 0x9d40da81c70492 0x28445808219146e 0x347a69bc5e105f6) (w 0x34dc4594e058a92 0x225440180791a6f 0x2e9c40e83470f4e 0xefc05a840c974f)) (q (w 0x32545a981810396 0x72a727c683062e 0xf2413d8e51815e 0x2c0410c8a37175a) (w 0x45c0ac8e5385f6 0x22942f08797110a 0x395645488150ff6 0x32147158bad1c61)))) (q (q (q (w 0x1fec72a87df1c63 0x22a444288670f2e 0x2e9e03c8ba7102a 0x395670983a51c11) (w 0x213a72bc6270d2d 0x15542918e5998ce 0x397642d8e5b90aa 0x217c72fc50900f2)) (q (w 0x42a5d3cba710ae 0x35c4280410b8e06 0x319a730c89f0aaa 0x35bc66a4e638aaa) (w 0x398443d82fb0432 0x398c43e4cd59bea 0x31a413d4d6f913e 0x1e42918cd49cc3))) (q (q (w 0x335608b83470a12 0x22344408cb710e1 0x148c47b8cd5099a 0x392266ac079174e) (w 0x142466a87930aaa 0x103416c85c499ab 0x1c0c37982f90492 0x140c52585571c4e)) (q (w 0x148c43f845909fe 0x225445988a10bc2 0xd1c08b8cd50f4e 0x2e9c400850900f2) (w 0x148c633880c99ab 0x207440c88130aaa 0x229c03c850919aa 0x397442b4ba7974e))))) (q (q (q (q (w 0x1e42848ba710be 0x33561728d2e974f 0xe8c24a4d2f86ba 0x218c70d80f31cbb) (w 0x2e9c44f8e659c32 0x2c941d088489ccf 0x3cc24a8e699c46 0x39965d38e651cce)) (q (w 0x399e3f683a31001 0x39ae3fc8495164a 0x39967328ba701e6 0xe8c1ad8203067d) (w 0x2dbc2068843076e 0x3bc0978acb05f6 0x2e9c453836b1c3e 0x396a732ce650ff6))) (q (q (w 0x399442d88570a12 0x218c70e4e5b80f2 0x22a45d38e65916a 0x2e9e72d880310be) (w 0x211c72dc6831685 0x19dc34e85c09cdb 0x2aa46dd835a8d3b 0x377e0e78dde9b77)) (q (w 0x39be03381db0275 0x2a4331865d19a5 0xe9448c89b50d2e 0x11ca331c5471356) (w 0x1844b049b588b2 0x21024b0c3710082 0x3254669c83b1cc6 0x3b44b0813b0356)))) (q (q (q (w 0x1a0c669496186e2 0x198c4b04cd38d4e 0xdc428480ed1cde 0x398c5614961974e) (w 0x2a41f989670ed2 0x26ac020806100ce 0x23fc09d4e7186e2 0x1402738c3711ce2)) (q (w 0x272c7384e279c4e 0x398c4094e7186e2 0x18cc39e4e73901a 0x308436f8bb30d46) (w 0x127c5ae87930fba 0x39de4ed832c9ceb 0x259c3b48c671585 0x34c0788e77076e))) (q (q (w 0x142473983711ce2 0x137462e8cb69ce3 0x20ec420877f1572 0xf1c5ae8575093e) (w 0x38a40df8bb3077e 0x37d47388e1b16e6 0x2e9c03c850912c2 0x3b4737866292c3)) (q (w 0x6fc720466386e2 0x258473686630fc6 0x25865d3837100f2 0x219433184d31521) (w 0x132c5d388130f26 0x290a55cc9610aaa 0x2c5407085770a6a 0x170433d8597065a)))))))) (q (q (q (q (q (q (q (w 0xf1c350835b0482 0x6fc642840f076e 0x219443a87dd0bbe 0x142444e88130f26) (w 0x15542a884cb06e2 0x2e9c03c89611572 0x30844ea891c92c3 0x25824eac3c70172)) (q (w 0x18ac6bb49618a46 0x31763418c829573 0xefc41d8c5b1081 0x316e7368c5d0d4e) (w 0x204c3c9886509a5 0x316c54884cb0aaa 0x103c1e38e7498b7 0x1f740df8ba51c52))) (q (q (w 0x37d42808c5d90ea 0x320c280889c9907 0x2b0c2cc8aaa9907 0xa4412082570b82) (w 0x21943c988730416 0x2aac17f8b2a9557 0x28ac179840f0d42 0x1f742ef81bf190a)) (q (w 0x2274409879310ea 0x391c64184cb0aaa 0x4d4291850918b6 0xdc403c896101f6) (w 0xdc41af4961974e 0xfcc3d280a89c83 0x3b473789ab1c82 0x116443e4e7186e2)))) (q (q (q (w 0x22c46fa8c5d09fe 0x227a738ce0b1ce2 0x14247388e738aaa 0x39c64b08ba700f2) (w 0x227a681c1c71a05 0x3ec739ce730a02 0x14244b085231ce2 0x39041f980a892c3)) (q (w 0xdc40768e6f1356 0x4ec0e780a89ce3 0x39d603080e91cde 0x14242918e5910a9) (w 0x39664b0807910b6 0x258472c855510a9 0xd041d18d6e92c3 0x25845d3837101e6))) (q (q (w 0x90450e4d6f8a12 0xd6c420883b108a 0x35bc66983b7077e 0x3cc1a182330a12) (w 0x334e4b08ba706e2 0x2c9442383a31161 0x15545614d6f913a 0x8ac1188d6f19a6)) (q (w 0x1e407983410686 0x334e4b08ba706e2 0x334a6b7c0d30685 0xdc44be4cd38a46) (w 0x8ac1188ac29cb3 0x10c0978e589cef 0x397c4b08ba719a6 0x8ac118893892c3))))) (q (q (q (q (w 0xe240fc8d8a99a7 0xc5c46c838b11be 0x210c6c5c683077e 0x219c08b81591ce2) (w 0x94272cc7990f2e 0x170c72fc6d10e22 0x19e433d831919ce 0x3214199832b01c2)) (q (w 0x39ee1f989669cf3 0xedc3508c3506b5 0x32440fb8aea986b 0x127400f8a430b86) (w 0x4ec024847508e6 0x103c20681ab0376 0x156c2af8e79186a 0x39643ef8c8509fe))) (q (q (w 0xd1c43b85df08b2 0x219c442837104da 0x148c44c85090f2e 0x95c60e840c9923) (w 0x1f7c5658c351cf2 0x116407680f109fe 0x9b41a388770bbe 0x14243cb886706e2)) (q (w 0x4de64881371132 0x259c1f98a6f0151 0xdc44d5879904ae 0x22942918136983b) (w 0x14246028876826f 0x25ec63f4c919132 0x2d417b81ca9cfb 0x32420e5c40f081a)))) (q (q (q (w 0x205409b80fb0a46 0x215c03c88a5174e 0x8c4565413792c2 0x3cc1a18c918456) (w 0x4dc4b08ba706e2 0x73c6f08dba826f 0xdc4737813b0356 0x37bc274899692c3)) (q (w 0x25ec14c829b06b2 0x37be088806d06e2 0x27fc73fc1f70b85 0x32c2814e819486) (w 0x127400f8e811d07 0x11cc23a88d911be 0x258473880491096 0x21bc3d3811702b2))) (q (q (w 0x258622c87a9112a 0x140c070855713c9 0x19ec2cc832d09fe 0xedc1ad82410b86) (w 0x1f9c0df8c85081e 0xdc41a3811712c2 0x29ac2ef886f0f4e 0x1164532496188b2)) (q (w 0x22cc291887f13cb 0x37844b34e718a12 0x3c43f389c9037e 0x21fc738896101da) (w 0x22cc1b885090a46 0x22a403c8ba71142 0x18e2738c13710be 0x186c3938e818eb6)))))) (q (q (q (q (q (w 0x168c4f382d7087a 0x16445358a1d0b7e 0xd0c1058233115e 0x21fc2ef845901e6) (w 0x22a444a886f0a12 0x39c440e85231142 0x1e45d388b306e2 0x135c2bb4079826e)) (q (w 0x2e9e18086da826f 0x2de454dc1ab1535 0x2de617d8219146e 0x86451b8a9b04f5) (w 0x2a6e03c85e105f6 0x39c620781bf0fc9 0x2cac10f8c931c55 0x224443687a31ac6))) (q (q (w 0x6fc20784150602 0xc6c01c8d269927 0x23ac13d83330632 0x37d4693c2fb0432) (w 0x5646b1c5e1022e 0x14344328d269d0b 0x178408b81591d0a 0x3a1e24f87389d0b)) (q (w 0x3a2607d890f1c5d 0x3a26744850d1c21 0x3a2e2aa850d0a01 0xdac54d8e851d11) (w 0x3a260698b2c9d0b 0x12e45a24e859d0a 0x313c2a386970c46 0x2e42ba4e8d874a)))) (q (q (q (w 0x1e474688009d1f 0x22f44ea4e919d0a 0x38a42078575093e 0x6fc2aa850d082a) (w 0x3a4e3e587f913ab 0x1dcc3f887f51d22 0x391c7104e859d0a 0x206c1b58e850fd2)) (q (w 0x2102710c36b1d0a 0x20f43bf883913aa 0x3a1670d81bf192a 0x56450888391a4d) (w 0x384c2f08e85022e 0xdac70a8e211d0b 0x12946524e219c42 0x3a462fc893c894b))) (q (q (w 0x216274ac50b1cc5 0x1a5c72b86191652 0x2eea74bc3a50a8e 0x72428087390a6a) (w 0x14342aa867f0d02 0x6bc5d98e868393 0x26cc5e483d90c66 0x38ac38f81c91aaa)) (q (w 0x1f4c2868555190a 0x2154743ce971777 0x21344288347022e 0x1fbc1b588090f06) (w 0x388442e83831c42 0x3a6650888369d2f 0x1fbc1b588091d2e 0x237c41b4e219c42))))) (q (q (q (q (w 0x3a6e1d1833e9d2f 0x349a74ecb25100d 0x2d744ea4e9f822e 0x39246fa8d63037e) (w 0x358e3c68e2f0aaa 0x3a540df8a2f1455 0x38a46b1880f0f9a 0x38bc2aa8e49175a)) (q (w 0x28be710878d1c8e 0x10ec44d861918f9 0x313c2a38e570d2e 0x204c7088c7d874a) (w 0x1e42f08a2f0a1a 0x1f2a517ce210f1a 0x3a347494d6393aa 0x28bc3fa87f10ee6))) (q (q (w 0x349c4094a2f80f2 0x5642f081171a4f 0x2a2c54d4e119bea 0x2a6e40d8e110aaa) (w 0x2a6c28688651a4d 0x2a6e2f0811702b2 0x2a6c40d8c930fc9 0x324e286889e9537)) (q (w 0x200454d8cdb1c45 0x29e2517ce21145e 0x11ea53cc44b0c4e 0x204a54dc44b0bf2) (w 0x1f32693c7f9165a 0x3cc0768e191d12 0x1dcc6b14e11945e 0x349c70887f50fe2)))) (q (q (q (w 0x28bc07980ed01a6 0x349e7428e14945f 0x28bc69388631c85 0x3a1a517ca2f1c16) (w 0x21344288347022e 0x215440483830f06 0x28bc42e8a2f0fde 0x349c3c6885c9a4f)) (q (w 0x3982693ca2f1c42 0x22f448e4d6385fa 0x26fc74848bd893e 0x2c641db8b829c23) (w 0x20dc42a85550a1a 0x349e5178e211a4e 0x45c40480ed1775 0x1e0c4268851068e))) (q (q (w 0x3cc4048e970706 0x1fbc69380d310aa 0x32147154a2f945e 0x45c7188e529777) (w 0x17843cb8867110a 0xdac3c688a69a4f 0x38863fd8d27102a 0x2052711ce311c9d)) (q (w 0x38844218e231c4a 0x1e5c4338885022e 0x3cc40a4e218ff6 0x215c71087fb1a4e) (w 0x395c44d4a2f945e 0xe9463e85470bce 0x1f744098079113e 0x2de65458b7898fb))))))) (q (q (q (q (q (q (w 0x391c40d850d0aaa 0x1f32693cc7d00f2 0x15542868d2716f2 0x126a63ec07918fa) (w 0x3a442248d278c42 0x1e4c4328e308893 0x386463e4e219102 0x1e3466d87e498fb)) (q (w 0x31f663e8e1906d6 0x2a44420850d16f1 0x31f470a80791422 0x218c70c8e1a9523) (w 0x388e117800a96f3 0x31f45488b791c15 0x1bcc3818e269523 0x105405c83c716f3))) (q (q (w 0x6fc2ba8e29081e 0xd1c08b8e8d0f96 0x15543b987f500f2 0x1fa43fc850d1c26) (w 0x31f654888011522 0x31f2705c4531c45 0x1f8a548ca911cd6 0x21ac44688191c62)) (q (w 0x38843ee4c7d8f3e 0x1dc4378812c9c43 0x38c2712c0f101da 0x37d471281bf16ba) (w 0x38842aa850d1c92 0x4b2710c0ed18fa 0x251c096c1bf1bc2 0x3c463e8e210f9a)))) (q (q (q (w 0x3cc5488a2f01da 0x4b43c84c7d9522 0x2a4407680f10f96 0x4b663e8a2f0ffe) (w 0x38ca548cc6904f1 0x388642e8c7d874a 0x276c6aa8e3507b1 0x2eec47581c90e3e)) (q (w 0x45c42a850d0aaa 0x1e0c4268851068e 0x3a6471087d30706 0x72609687ef1012) (w 0x215442e850d1bfd 0x28bc096885b0392 0x394c72b8aee825b 0x393c2a38843074a))) (q (q (w 0x221408b8e310fbe 0x215c3fd879710ce 0x4b4453812d102a 0x3cc70f87fa8393) (w 0x4b442b81c9114e 0x313c2d38696825b 0x13fa0e4c3a50a8e 0x4b21ecc4590a16)) (q (w 0x35c462d450b8bf6 0x33c447d45a78efe 0x142c1b889fb1316 0x3a5443c450b825a) (w 0x142e285889b1156 0x2c0748c971cf9 0xdc403685fd131e 0x2a40768dca81d3))))) (q (q (q (q (w 0x21141f883a513a6 0x22243cd886909a6 0x1e428580e9102e 0x3a6096837119e2) (w 0x2ac0338aab1655 0x31741db86a1132e 0x6fc64282f3081e 0x1f7445d85df1456)) (q (w 0x2274440879310ca 0x142e1b8881310ea 0xedc67e8b731c99 0x22ec64180fb06be) (w 0x142e28583710aaa 0x274e096837119e2 0x17f44c7844f0901 0x226a227c06d06e2))) (q (q (w 0x1e6c43487e113aa 0x119422788ab1112 0x33c403c80e913a6 0x25ba074c12d06e2) (w 0x263e44e844f844a 0x132433185a71cd9 0x140427f8b2501f6 0x45c45d898f0aaa)) (q (w 0x313c21d812d068e 0x22ec73145a780f2 0x169c40c880d1026 0xdc4678850b01d2) (w 0x6ac6f040e9825a 0x25e2285c14306be 0x4442ff897b1bde 0x119403683710a16)))) (q (q (q (w 0x4b41b880e919e2 0x17fc24140e980f2 0x169e02081408a17 0x198e22585fd0901) (w 0x18c4bc498f80da 0x25e603685ff12f6 0x155409683711bf5 0x1f740df8a1e93a7)) (q (w 0x274a517c25f06e2 0x1d9c05449d38a1a 0x274c5174aab80ce 0x17c43a9898293a7) (w 0x2aac6ed4a2f84be 0x97c6ec811106e2 0x33c412f837106ba 0x3a609680e906e2))) (q (q (w 0x257c0a080f11271 0x213c545806d06e2 0x21542aa850d18ce 0x2aae096807910b6) (w 0x37f2577c1111bb5 0x3a455588550a1a 0x258a074c12d06e2 0x3b41b8813f1cde)) (q (w 0xfc44bc8c5a9557 0xdc40a281db0152 0x44407d80ed08ca 0xfc462d41db9556) (w 0x76c033806d0152 0x33c455580fb0222 0x76e096837100f2 0x50464b804312f1)))))) (q (q (q (q (q (w 0x76c45d80ed00da 0x1194096837100f2 0xdc44e58e7083b7 0x324c44f85551516) (w 0x76e074812d03b6 0x6ac1f88c951081 0x1b46e581450152 0x444739850d1176)) (q (w 0xdc40768aab01f6 0x1e40ed8cf113a6 0x2174074812d06e2 0x307442140e981d2) (w 0xedc6e5899683b7 0x157c22c81cb10ee 0x396407d85010a06 0x22141b8811701da))) (q (q (w 0x205442b87990f2e 0x4b444c8159114a 0x210a4e5c0e900f2 0x2a40d583f1192a) (w 0x1b46e58c97028a 0x1e44e588bb01da 0x215c3cc812d06e2 0x23fc0a149cb81d2)) (q (w 0x11642ef8a65186a 0x18cc63149d398ce 0x7c52185bf0b86 0x1242398475093a) (w 0x319c73c855b13a6 0x32141a385df08b2 0x2b2c46f81da93a7 0xdc40a080d301e2)))) (q (q (q (w 0x4444bc41db80da 0x274c43b81db83b6 0x9b403c889908ca 0x219c442812d06e2) (w 0x229442b87990f2e 0x11940ed88ba93a7 0x1e44e587df13a6 0x20543cc812d06e2)) (q (w 0x325c4bc41db81d2 0x1d9c50b497980da 0xd840888acb0152 0x1e641b8806100ce) (w 0x2bbc1b0476784be 0x1e640ed825f0ece 0x3a6096837101d2 0x285c69c83910411))) (q (q (w 0x10c46141db84ae 0x1d9e07981410686 0x18402080f311b5 0xdc43b3c76711b7) (w 0x1e409680e91397 0x1e9c44a8d3681d3 0x3a41a3885f1152 0x3a7a096c0e91006)) (q (w 0x274e0ac885f10de 0x290e18c831b13fd 0x3a443f85eb13a5 0x30ec2a388b493a7) (w 0xc6c00e84a49557 0x168c2d08aef8632 0x884471832b0666 0x22bc61ac5e7183b))))) (q (q (q (q (w 0x1e44e984671556 0x22a24e9c0e90f4e 0x274c3f34aab9c32 0x200c42f812d1556) (w 0x4b6074881d01d2 0x200c0968e651151 0x27fa096c0e910be 0x25824e9c01b03ee)) (q (w 0x21fa4b0c45914ca 0x293c232896112f2 0xdc43d488b31142 0x3b44e5881d1152) (w 0x2aae1128c8092f3 0x179445a8c4f0876 0x21fc2308d17115e 0x20744bc825f011a))) (q (q (w 0x217c03c812d1396 0x145c4b0408d81d2 0x259a4b0c9cb103a 0xdc407889c914ca) (w 0x116420783b712c2 0x6fc43f85171142 0x31428549619166 0xdc40a28c9703e2)) (q (w 0x82c4b9450b80da 0x34c07883331392 0x119420a82f30a16 0x6fc1b8896100da) (w 0x207404687e71152 0x217c03c812d1396 0x97c50f407981d2 0x2343f381bf00f2)))) (q (q (q (w 0x4b41b8885f1152 0xc045b8407981d2 0x1bfc3818bd10de6 0x18d421b8559021a) (w 0xc844ed803b099a 0x108c46388c50b86 0xd12046c24b11ce 0xefc40f40e99c72)) (q (w 0x8bc3c8412d878a 0xf14046450b846e 0x1a7c2e0408d8bc2 0x91c24947038cfa) (w 0x19dc61585a28f23 0x133458149618d4e 0x1aa433f8b9b12f3 0x173a50fccb513b6))) (q (q (w 0x3a3a532c6310482 0x188c5a24b03816a 0x108c4628a969857 0x2a5e12585e115e6) (w 0x287a36ec6dd08b9 0x2a145204c3b838e 0xe9469f869698b7 0x151c4158b25103e)) (q (w 0xb6016845498bb 0x1a5c0be84c11aed 0x3b409c837b075a 0x35f462e41398a8e) (w 0xeb45194c5d80f2 0x317662e8e5498c7 0x91c50f81c7164d 0x1aa433f8681069e)))))))))) (q (q (q (w 0x22fc4d98cfd13b6 0x320e6be8832943f 0x317603c8c5d1002 0x4e46318a831011) (w 0x1e462e87ef1042 0x215a09ccc5d10ba 0x317641687fb1afa 0xd5209cc0790272)) (q (w 0x20fa69bc03b007a 0x13643c8483f836a 0x15bc33f8681069e 0x1a9c57989db0d52) (w 0x15545e68a1e8f23 0x1f543ee87d7078a 0x287e28487cf0f96 0x1e429181391c32))) (q (q (w 0x127c1658c2095e7 0xd3c45f8413174a 0xf140df8cb50cf2 0x1fe45e6c7f30aaa) (w 0x1fd43f887730fd6 0x142403c8a1f15e6 0x308250fc5230272 0x4241a782d70a6a)) (w 0x26cc4ed86a90f22 0x1e462aa8ba50a02 0x2bce3c1884d1775 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(19,1026932878649893001),(22,1026932878649893005),(44,9740061028098951421956),(45,9740205143287027277828),(46,9740205152083120300036),(49,1044945627757355141),(55,756688309946753156),(56,900803498022609028),(57,4056954869442127651517530127909012),(58,900812294652502148),(59,900812294652559497),(60,1144037463540818073),(70,314467903397397362131052339224),(74,14942214005766452543494),(78,77378373740823015798841478),(82,11878801470),(83,76471494908656456435146793),(84,95668115996806),(113,14499266955920822910980),(116,8449473580253670703168),(133,14757638469841804517394),(134,10256777031044749778962),(135,10256777044239291965458),(137,10604445847),(138,12215107735),(150,837769594772398143),(152,455615133428830169469295992983),(155,941305654609117216),(156,628941247809623310370453266559),(167,5719941592802364574673127533150226),(182,121506639339669),(192,549474892626935839),(207,10403119255),(228,76473155304806718425505945),(229,237708063994631467303230963718),(230,1947304459941199242945950717706246),(237,628931575370012704659444367523),(264,486445941138989091),(276,3837377684774920298501),(284,125356406538405),(287,869298094726373530),(296,10846928735012546469922),(297,10847144907794660253730),(298,252563344060155608334577418256),(307,819750800968704162),(308,1035923583082487970),(309,1035927981531652258),(311,292768064330965033),(321,247725469846380563),(323,824258248618221716),(327,103366375415961),(369,1076457628526428294),(407,454892702174224403),(433,7010591510957521100953),(492,463924094242054217),(494,2555776747748960717202868393869318),(496,8633945524590796382362),(504,842274297670394025),(529,463904850170945558),(545,1459208065542299652),(546,1459221259950268420),(548,1876169),(551,56631627382837),(552,15705350341),(557,179226167279687),(558,179227241021511),(559,3763523139640452431888),(560,1638599),(561,15436677319),(562,1884359),(585,33551602663466231138893870),(586,846777347407552660),(588,819750801170038951),(589,1917132),(591,436900846807654432),(594,32945885226412326380421124),(598,80999800990782208260308996),(602,1153052362061488304),(603,1044961022464073892),(607,36724304899071363174214820200782700689),(609,8707854107422362206348),(610,855785096552366232),(611,53332488683599),(615,1139511872942481561),(616,3468384250457588424743),(617,314466089307601593394048442374),(618,7121271974300132548761),(623,1513254010118275088),(624,1513262256791060496),(630,1008921229187940496),(645,1031423831745798184),(652,3578997135614385790996),(688,12913288357382577635358),(690,15034212510),(691,17047478430),(717,14499618279578013556770),(723,7969822186296669536391),(726,55529028624425),(740,77077544396103195135762582),(745,90716957892709),(756,454903697760395272),(771,90067113599800497121017868),(795,1648378493627318318),(796,1648386740300103726),(805,1144045712696983726),(817,8449581673792694198408),(844,1153060608667033787),(846,4686026994657910317094),(870,14351864145614343290884),(871,14352044320389790793794),(872,14499438098204019703812),(873,837725059920863261),(874,14647012050793696116740),(875,14794586003383372529668),(876,14794766178158820032578),(877,14610172612439680614406),(878,252561531298705554139634515972),(879,15089787958356128956422),(882,3252489),(883,12064494896574430781444),(886,14351918195407746891782),(887,14462598659850004201478),(888,12818325545),(889,14794640053176776130566),(890,3219781),(891,468404600568045576),(892,10219793473103403728900),(893,3219805),(896,3252503),(897,38387232159456449800847398),(898,3350807),(899,3219739),(900,1582206226354241226135316910358532),(902,869299193969320086),(903,423386749323190303),(905,3252519),(907,3350823),(908,3219755),(912,1582186424452580546205703156662278),(913,2150158270771006118245676060229638),(915,14499618272979467206722),(916,3252549),(918,3252551),(919,3285319),(920,2679079),(922,9408979015304679530630),(923,105015240040582),(924,14610298737421724516418),(925,262472305979671133941301526556),(926,15053020595190753755202),(931,10872717379),(934,123314529237294833723621404),(937,1040457419346722981),(939,401132468977764085492573405188),(943,10872717391),(944,13540261456164526620678),(946,15705145479),(947,972878686729871513),(948,109962035494984),(952,89070911914012),(960,2048768509300306193827614299308036),(966,1139513522411446420),(968,1416229364288332610021645656906376568222490630),(990,828762947824410776),(1005,128656551936028),(1019,572010483352526877),(1032,436884901942714397),(1044,6936804533563036999813),(1055,123616244075262640916799494),(1065,140754468380829),(1073,1139511323186667673),(1081,14647012061240264728582),(1089,10604470301),(1091,3984965149811403989028),(1093,58337681405931764137042073),(1095,58337681405931214381228185),(1097,106115490029721),(1099,12961311711839042777250506621497425924),(1115,123157516853302),(1116,10201342041),(1117,15034024025),(1118,9683530061420153803311046948709507156902007668742),(1119,436897548205482015),(1120,436896997308817433),(1121,99517145063558),(1122,54429986775078),(1123,4058752127206357917737),(1124,94019318235268),(1125,8523224525002375504008),(1126,1013405584475791494),(1127,1153060608667033781),(1128,140754468831457),(1129,2150158270771006118228631549427716),(1130,3691421716),(1131,139104060408001),(1132,3959857188),(1133,828761848581136521),(1134,125236872338649382153830038803065212108806),(1135,3959857172),(1136,53330676531225),(1137,55531981414441),(1138,8560118005452541993105),(1139,463904850171019305),(1140,6778429490),(1141,3557179433),(1142,4058752127205888016406),(1143,102816485245085),(1144,103366241058973),(1145,193140408490553001469529890820),(1146,9445602264932320272537),(1147,126457260343401),(1148,101167217803417),(1149,1031417234474451076),(1150,13423018073),(1151,10805059646),(1152,125906229436550),(1153,436884902143983641),(1154,4058752127208773836841),(1155,1044962120432017577),(1156,139104060145821),(1157,35737349365785),(1158,4685909894469522219040),(1159,572010484896292886),(1160,129757741818020),(1161,90720582148230),(1162,1139516820946329753),(1163,69823350890544),(1164,140754468438173),(1165,828762948092846232),(1166,2150158270771006118235229424582662),(1167,572024229194063927),(1168,1031427680908771462),(1169,9445804950007913652393),(1170,833265447134036008),(1171,7416419879478747119752),(1172,1049448671051579432),(1173,9445804952208547520681),(1174,990910678432129177),(1175,1153060607593291957),(1176,129757741654185),(1177,1157564200911634496),(1178,102265454100538),(1179,900819442619162696),(1180,105563988983872),(1181,1153045214430568608),(1182,129757943210185),(1183,8560302678878136615048),(1184,833258850064269364),(1185,127558718398628),(1186,125907571646628),(1187,98966919217204),(1188,7416419867933875028104),(1189,1153049062788432048),(1190,1040432681274646678),(1191,68010047216041584393093256),(1192,15369576612),(1193,3837377660033761067016),(1194,846777897163497635),(1195,574473093789347045242559332484),(1196,869292046204256390),(1197,8560158545546373832840),(1198,869295345141883030),(1199,828762948092846230),(1200,3813541184515676614527491307503678),(1201,828762947555868816),(1202,1076417492459208742),(1203,7010591510957722460310),(1204,869299743993495686),(1205,77078355922232001445683334),(1206,1148557009173881015),(1207,56631627382820),(1208,30240126828564),(1209,55617340003330373889319048),(1210,8412580045369423429668),(1211,91820294979716),(1212,33551602663442038795665414),(1213,97318121750662),(1214,828761848581095558),(1215,99517144965254),(1216,1153061708111552695),(1217,70126220757662197494259848),(1218,140754468577477),(1219,1148519072331456662),(1220,140754468831325),(1221,139103590228132),(1222,1153060605445750842),(1223,8449581673792694198425),(1224,103366643687583),(1225,103366643630143),(1226,8560118008751278309512),(1227,7010586999660439797894),(1228,869297544769233046),(1229,8560118009301034098824),(1230,1148524020670529670),(1231,98962556788788),(1232,140754468479133),(1233,1153060607593193629),(1234,1031445275444060308),(1235,7969714102104837243016),(1236,7416311779893550694536),(1237,6899911046515867852950),(1238,1148520721666203798),(1239,1153060607593242781),(1240,140754468429981),(1241,572024229395619902),(1242,31435871735624143573909512),(1243,140754468438187),(1244,68010047053911997807755400),(1245,810717758425391156),(1246,9371810715761507786807),(1247,1139541010738348096),(1248,1148522920890466438),(1249,1031425481885687956),(1250,140754468700269),(1251,35736275525641),(1252,139648849444990),(1253,972878136974057625),(1254,1148557009039663292),(1255,7121298999747529744544),(1256,70124745022643749386526856),(1257,163419873577596614360759943174),(1258,2576121064631516142618572262449158),(1259,92365487022120),(1260,69822948237334),(1261,69825297104947),(1262,571991241496346666),(1263,3837319124235667931153),(1264,35738288791561),(1265,125355198283876),(1266,680100174488068169),(1267,59380540940324),(1268,106114751643782),(1269,129208187396292),(1270,129208187412646),(1271,11073396786),(1272,8523265057397478129798),(1273,129208187412678),(1274,9445872507302671352016),(1275,1148557008972873936),(1276,140754468774108),(1277,127558718136453),(1278,127008962584740),(1279,163418362088262686699541282820),(1280,797232802361991302),(1281,869297544769216676),(1282,38386973837479376142655527),(1283,9445602264932320223377),(1284,3800358072196287201288),(1285,3800484172986323378212),(1286,3691397127),(1287,1143983578275848215),(1288,3959857193),(1289,12483518615),(1290,468400752277266437),(1291,855785096552456355),(1292,9445795929614049476777),(1293,3246955742287815188500),(1294,463926292795432998),(1295,5152286702056434158552552391319617),(1296,8227684756621756071968),(1297,4381456084685895986375413943574564),(1298,35738288889881),(1299,129757876101284),(1300,125907840041101),(1301,53330676416541),(1302,1040435979876753577),(1303,8523427186985137283208),(1304,14966800539),(1305,103366442524829),(1306,103366442524825),(1307,4362412064),(1308,495453140528439366),(1309,391847256133091353),(1310,454893802491289620),(1311,1582191373794443236556237485244420),(1312,3691421732),(1313,163424105334474099626738761732),(1314,869299193969451174),(1315,9371783728248738209824),(1316,855785096552505513),(1317,31435650374687562276347921),(1318,1013420430231576724),(1319,139653010145369),(1320,139646433173529),(1321,139648178307161),(1322,3210026235240525479961),(1323,30240126844950),(1324,8633932013241286017178),(1325,104465886789671),(1326,7121289988698977632404),(1327,8265132246904217993364),(1328,140754468700365),(1329,140203236565190),(1330,1044962120431427623),(1331,70125113957525223174881433),(1332,105007051849766),(1333,436899197540294726),(1334,32439150084116),(1335,905324691513983121),(1336,1062977070777573509),(1337,16040419490),(1338,837765198806908986),(1339,9445602264933326987424),(1340,16980418761),(1341,69825565515829),(1342,1026904281481256984),(1343,62870636635070971071570060),(1344,1148522920622030982),(1345,3691421737),(1346,125355600289829),(1347,7121294495598011400220),(1348,869299743725060230),(1349,83019436851287),(1350,77378373745322217379725465),(1351,9445881510651353235601),(1352,257520848090868980952139612177),(1353,463904850171043881),(1354,8560081976653508829221),(1355,4685936913316762279977),(1356,2555776748051376657561661292544006),(1357,1031443075883933894),(1358,91813382119474),(1359,1582186419313723367543556622385158),(1360,127006881472551),(1361,3579082731498989232197),(1362,2576128491667288936085706539925510),(1363,855787295844057244),(1364,104465954168967),(1365,57181383196725),(1366,12752183431),(1367,3837386668332527419400),(1368,391843407506751513),(1369,14647012061240600199174),(1370,140202632265839),(1371,423386749323370521),(1372,2072813),(1373,495453140528439334),(1374,9408708773487305949344),(1375,6936804533563372544133),(1376,126454709911654),(1377,10872717398),(1378,100066430844982),(1379,89070643478552),(1380,16912760964),(1381,123156175028320),(1382,34088551882790),(1383,34088551882774),(1384,55617303037778584380014728),(1385,67076987772963),(1386,172883715272957970601425144716768766377988),(1387,1148521271623344298),(1388,14647012061241271173124),(1389,7416383839136856023180),(1390,109961364119641),(1391,15033630809),(1392,89070643478617),(1393,106115154485405),(1394,35738087776304),(1395,8032096675049588280127517135863814),(1396,9408852908468805566609),(1397,554626153516774707917492453380),(1398,12215083159),(1399,32945885226422773955600390),(1400,32439284391977),(1401,14647579520841768312861),(1402,1582191373794258791633498526580740),(1403,864726316518416407),(1404,12961311744026692613809543955792052228),(1405,140754602672223),(1406,274853519650510837198803550251),(1407,2576059158259343650326785458044932),(1408,4362584105),(1409,436900846807425041),(1410,274853519207653858794623074310),(1411,463903199762612259),(1412,119792354467904463218360025467838519214084),(1413,3579064689608527872017),(1414,2576128492272046993798200480104454),(1415,463926291855884326),(1416,463926291654434857),(1417,30830265051100522454581254),(1418,2576128492272047016320048250077190),(1419,8264961069981236707382),(1420,572010484828979259),(1421,128656552149046),(1422,1008892082800304153),(1423,101167352037528),(1424,486445941139456041),(1425,128656552132660),(1426,572010484829003835),(1427,10140349680523839737973929577654507862107072307232),(1428,486445391383273513),(1429,119688341966159519812812806),(1430,3557105684),(1431,70126220505434775140106327),(1432,128656552230976),(1433,104465885880343),(1434,122601452789782),(1435,571992890763616281),(1436,1139539913710731452),(1437,1139531664890232896),(1438,1062976521022054601),(1439,69822948040727),(1440,77378373745326066475729030),(1441,572024229194113083),(1442,128656552034344),(1443,69825498406943),(1444,8187830322),(1445,8523825231),(1446,69827175915551),(1447,1744450650320982405170890815881220),(1448,141304223744064),(1449,35738087710761),(1450,141304223498319),(1451,35738087579673),(1452,797194311400996900),(1453,1157564200911495232),(1454,53332220174368),(1455,141304223744096),(1456,139103724937412),(1457,869298094457921684),(1458,1139514621720789020),(1459,48380659310599),(1460,468430990793293859),(1461,100063745957947),(1462,3837251552646923583513),(1463,69823350923305),(1464,468400752277372933),(1465,53330676531229),(1466,549473243359518746),(1467,396364600662482969),(1468,127960793234989266823108767329687271768070),(1469,3246910701343672049684),(1470,869298094457921700),(1471,118479416146543790589607942),(1472,140754603065407),(1473,7010591510952688681047),(1474,1139541008322428956),(1475,1139541009933041716),(1476,139104127631460),(1477,139104127287360),(1478,468396903650959368),(1479,16913350860),(1480,32439284260889),(1481,35738288906265),(1482,980472087565787576298069237766),(1483,1582191375910395534341555578077188),(1484,1139541013557477416),(1485,12214222855),(1486,31433584114150981452881941),(1487,3246847647099859902472),(1488,572024230267805751),(1489,463906499706937385),(1490,3579091737048036646929),(1491,980472087565801094244515168262),(1492,1071984270166646947),(1493,1071983718397567139),(1494,69823350825001),(1495,2109588495269298967992738181750792),(1496,386269332112014665571836854288),(1497,4685909893919765954589),(1498,486447590608248900),(1499,33551602663466231138893873),(1500,499956736397221924),(1501,14647012061240600272902),(1502,9445795944457926213807),(1503,67076786413587),(1504,58830852235305),(1505,119686534117683002794442758),(1506,67077659254834),(1507,76471347312199069740744732),(1508,572024230268117079),(1509,7121294495048188510236),(1510,18270643902112524120243051218313098386413971546118),(1511,391847256132993049),(1512,14499438109751106387972),(1513,1764762774112797123438590556241924),(1514,1582191373794258791636246970105860),(1515,1058448727910678691),(1516,824258248752439446),(1517,69826370846771),(1518,29140413816857),(1519,3246811622151735681029),(1520,101167351193639),(1521,4381515518200931344485162485579785),(1522,571992890495377430),(1523,15704875175),(1524,454892702778163205),(1525,212947450041573385342862540804),(1526,53330676531231),(1527,53330676473887),(1528,869299194237894814),(1529,8449478083853298245780),(1530,140754468774076),(1531,139103590424764),(1532,837769047835975738),(1533,3579064683011458121748),(1534,824258248953847960),(1535,1044961021121700003),(1536,837769047366082618),(1537,17047478433),(1538,463919145969852438),(1539,463918595274367001),(1540,7099155351487940967603626408411166),(1541,53330676416537),(1542,4685909894469522219088),(1543,101167217672229),(1544,15034212513),(1545,140754468438109),(1546,4058752127208774099017),(1547,896268008799526934),(1548,436900846740365337),(1549,69826371108955),(1550,3837377670479926861830),(1551,846777897163399321),(1552,2576170576490284032236265043787782),(1553,6510092305),(1554,1582216129874555527191914881269764),(1555,468403501526229000),(1556,140203236311206),(1557,1139541011544211496),(1558,139103859081404),(1559,1040435979809480854),(1560,1967628966458137380985054450286598),(1561,10256632915856673923093),(1562,454903148340125702),(1563,8560118005452541960325),(1564,21103644591356310488466182758950109190),(1565,247746666681922255293065926090143671001118),(1566,119990389043694981643026436),(1567,855785096552390815),(1568,486445941139087396),(1569,12961311729172318836749695477174288388),(1570,110621361574202984026677284),(1571,3557064739),(1572,2150175607069896720337866078683142),(1573,53330676359185),(1574,17614238560734473457059873699916021766),(1575,1139529466135158937),(1576,571992890495377446),(1577,118779396995073917778444292),(1578,982944339723124794798035222532),(1579,1582191373794627758048966672064521),(1580,2150185509078721673959301611405318),(1581,125355600306229),(1582,8265006136217167716448),(1583,391847256133115929),(1584,9445602261634254364705),(1585,139100570427549),(1586,29140413898787),(1587,463922444571959369),(1588,436900846807162889),(1589,140754603008159),(1590,1148549307223376006),(1591,77378373745322217379700889),(1592,140754468823228),(1593,6778445877),(1594,869290396399935622),(1595,139103590326441),(1596,8560158544446459527332),(1597,139102986403997),(1598,1139516271391645760),(1599,8449514110450958409861),(1600,468429891147571236),(1601,1135007170178850857),(1602,3557007379),(1603,983043171880908645190596796422),(1604,59380608049205),(1605,571993586896374400416123781254),(1606,140204712976574),(1607,819747494782476325),(1608,1008905833676054624),(1609,16912228441),(1610,69823350923296),(1611,7969822189595405746312),(1612,140203303690406),(1613,980477830959744093445263982598),(1614,140204713017564),(1615,8523220017553987543176),(1616,65288746528717261757423752),(1617,140754468741229),(1618,22972247214591635689095172),(1619,1031427681110368419),(1620,9335124485565656342697),(1621,4685909893919766347805),(1622,69822587350213336656715910),(1623,55528894308372),(1624,6778429460),(1625,55528894210073),(1626,572024229194113079),(1627,38387453524891685003911241),(1628,108312969625734),(1629,574464631308560197744541761668),(1630,7969822190145161576581),(1631,4381495706021261492624337459609732),(1632,1040432681274597526),(1633,129208120033446),(1634,990902432094724249),(1635,139103926198300),(1636,70125113957525223174865049),(1637,53330676359193),(1638,572024229395415071),(1639,140754602672303),(1640,77378373745328265700499632),(1641,864790645600198720),(1642,126455314186407),(1643,1747441190741540880),(1644,1139515171880214682),(1645,842274297536028825),(1646,1144013822497169534),(1647,125907571744937),(1648,6678482553740465471512),(1649,70126146975193350909526149),(1650,8449545644995675234437),(1651,572024229798092847),(1652,119988322805680797674160132),(1653,139102986444981),(1654,1148519072331587753),(1655,99516675170438),(1656,12349530247),(1657,815240603197677592),(1658,684603773108674584),(1659,138550613188773),(1660,1153061708312830135),(1661,101167352037535),(1662,572010484896292934),(1663,16913375461),(1664,31435650374687562141933576),(1665,3579091737048036941841),(1666,3579082729848782200849),(1667,684616968859017240),(1668,4501501009324950700091),(1669,1071984270166532259),(1670,869298094323605667),(1671,1139540462862295197),(1672,869297544769233062),(1673,70125077104573321095487640),(1674,1153060608600219836),(1675,1040457421292904614),(1676,77378373745326065670398086),(1677,1040457421293019305),(1678,138554170384412),(1679,139653681873022),(1680,65288783480757152201777297),(1681,35738087776288),(1682,3579060193705750372372),(1683,15906676940),(1684,828761848581095557),(1685,828761848581136517),(1686,1153060608197271733),(1687,8486358059002946216104),(1688,980477830443131674390876635142),(1689,15705284636),(1690,32439150026777),(1691,4161200135),(1693,3246955742287815188502),(1694,9371972910221762240575),(1696,869298094390616118),(1697,1153060605445718070),(1698,3246771085906261729288),(1699,1067482317055295675),(1700,833265997897244821),(1701,129208187396260),(1702,129207985799332),(1703,1031427680908771461),(1704,77380661164111953577377926),(1705,3579064689608527888401),(1706,69827176415279),(1707,1031427680908894356),(1708,9999704117),(1709,71335072974976156246933652),(1710,819754649326493750),(1711,77379554481080115515359380),(1712,121508249124892),(1713,31435650401717404431581201),(1714,69822948237350),(1715,140754468577468),(1716,29139474292761),(1717,869297544769232919),(1718,56524071293054690715107462),(1719,101167217803285),(1721,1031430429688012966),(1722,8560230603689764896913),(1723,16980484300),(1724,30239120105491),(1725,69520245214843587771252886),(1726,69823350890537),(1727,12818325552),(1728,59380540940341),(1729,3800425643785031442457),(1730,59380540940329),(1731,56826376431345803499569292),(1732,15053110669932885622814),(1733,314456719652852702304954155014),(1734,16980459741),(1735,140754468831466),(1736,3579064702802667421704),(1737,1139516820879220889),(1738,1139539363417817152),(1739,819750800968704165),(1740,106179065888221067641339624942728562917380),(1741,3246910701343672049672),(1742,9445872507302469804233),(1743,140204712960220),(1744,9445881513402145972425),(1745,1040432681274597528),(1746,9445777922362365714577),(1747,140204712665245),(1748,1153060608197492941),(1749,140754468774093),(1750,17114718412),(1751,831925026319303464896424378384),(1752,125357748199465),(1753,140754468774113),(1754,1144053409278304382),(1755,140203236073638),(1756,128658431582372),(1757,57430765657765662059315344),(1758,1148520721598955670),(1759,140204712886460),(1760,1139539913710534820),(1761,77380587377132908953444486),(1762,1148547113099509926),(1763,127006882062505),(1764,1148544911861424294),(1765,65289410679056260041703569),(1766,567035781593571926162277466245),(1767,1148518521636069520),(1768,1044962120432017571),(1769,9740479889253112872969),(1770,9445804952208547651729),(1771,1153052362330144913),(1772,824251651682672790),(1773,69822255308815611099938950),(1774,6641557535997004259380),(1775,783714856385847430),(1776,12818325536),(1777,1008921229187940529),(1778,869290396399902854),(1779,139103926198429),(1780,995348850271780896),(1781,5354813653491273922465216791248900),(1782,77380661164113053021970585),(1784,628943362507443418936215150755),(1785,977381735259152537),(1786,69825498644547),(1787,572010483352559645),(1788,729669461565677654),(1792,3579091739248066830367),(1793,797228950245154852),(1794,9372085528807869751422),(1795,1144016568389640233),(1796,1139514071093321768),(1797,1031432628711235718),(1798,139104127189044),(1799,1139514071898628148),(1800,9335083936125505273920),(1801,6862945469982849900584),(1802,6862999513178378346548),(1803,292768063793995808),(1804,53330676359197),(1805,6862891426787321454620),(1806,9371648620262064660521),(1809,1031423831544217732),(1812,69825498456095),(1814,119686534126683053747314694),(1816,314460346467232055938534055942),(1817,1139516271458754624),(1818,423386749323436063),(1819,1026922973514604573),(1821,1135033012326801570),(1822,4056954869442607280374245458362516),(1823,8264979084378001383465),(1824,855784545856987286),(1826,4362338321),(1827,16980074653),(1828,51682952798215),(1829,7379400247656378327068),(1832,1947304454500553425822304320954374),(1835,139103590645948),(1837,69825297129531),(1838,9334894775044813299860),(1839,1338772745269375909803418336673796),(1840,257520848090868980952139595793),(1843,851279846650101800),(1844,623978908223101814945350164521),(1847,55616823408919120069165201),(1850,455614528965879823710009999493),(1851,99517145063510),(1853,56524071293054690513903766),(1855,3837386691973973581859),(1856,1765480330611736622),(1857,396364600662204435),(1861,69825498636310),(1864,15839568073),(1866,572013784035156041),(1868,864793387331919913),(1869,1139513522411446436),(1870,56221692011957276891422772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471449,get4 s2471449 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471449 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287269cc4ef1cad 0x18dc5e44d3f8496 0x2cc426c86031842 0x213429885430ade) (w 0x214436f87630aaa 0x2f9c2e74d718f06 0x1a5c32e86230c9e 0x34fc42d8d710d26)) (q (w 0xe8c1c98d3910b2 0x217428488551042 0x20dc36d8af31012 0xedc1e783d707aa) (w 0x213c2aa8ba50f22 0x20843f787d310aa 0x287c428884d0f06 0x118409c850900f2))) (q (q (w 0x4e603c8c5d0a46 0x1aa232ecaa1069d 0x2b023c8cacd1542 0x21a50fc22f046e) (w 0x92c6b24aa18132 0x31761258aba95e7 0x34e634886231645 0x552137c3c504dd)) (q (w 0x2e2c34841a18342 0x37be1d28e569ae3 0x2361e28a970119 0x207c3e783a5014d) (w 0x208c41384d31c62 0x29e6be80790ef6 0x7242f78bcd0f95 0x14343b987f10fea)))) (q (q (q (w 0x18c43ff85cf18b6 0x1aa412084570b7a 0x14347098c5109fe 0x1fac3fc83c50aaa) (w 0x29e03c8139014e 0x29c400826f1065 0x2c542bb40a780f2 0x378c33641c98ae6)) (q (w 0x395c70c8d6084df 0x6fc6b04bcd8746 0x1a0421d8b2709f6 0x2c5c67e89610cfe) (w 0x155445b88230d52 0x313a4b0c5e71056 0x8143be87cf1972 0x25841db8e190726))) (q (q (w 0xe8c1a28bcd105e 0x1e44158b25103e 0x1e43f5880501e6 0x31ea4b0c0a70272) (w 0x35f44b04b178a8e 0x1d8c26d86de964f 0x38225e6c6370926 0x16f45e64c5b875a)) (q (w 0x13fc354857505ae 0x19fc340834f117e 0x15541e28cb50cf2 0x1f2c0df8c7b8a1a) (w 0x1dcc3fc87e918b6 0x258459387f50fe2 0x30ec63d40a7814e 0x283444888bf048e))))) (q (q (q (q (w 0x32d433c8df5069e 0x227c1e285550a1a 0x20044198117011a 0x27fa046c079014e) (w 0x6841cb4017802e 0x3a6440440a78726 0x5647198b65074a 0x68604687ef10ba)) (q (w 0x1e43f78a831041 0x115c32e4961811a 0x13fc4ed86a910b6 0x19762868555152e) (w 0x55401281970279 0xe4c57682050016 0x20dc1d18cd9068a 0x3cc32e83b7079e))) (q (q (w 0x4e442a89611012 0x2343f787851042 0x23442e81a100f2 0x10ec30c85a4811b) (w 0x20b20d0c6970273 0x215c3fd80791afa 0x84c195408d811a 0x34ac562465d95b2)) (q (w 0x25861bb83a312aa 0x2a5e26684cb0d51 0x133a562c377183d 0x39dc19e44cf86ee) (w 0x2bb61bb83ad01d6 0x2afe4aa8abf1271 0x28e2593c5591c01 0x1840a04a398bb2)))) (q (q (q (w 0xb3c5818b78983f 0x209c3bd86a9081a 0x2de6714882b0aaa 0x1c2c0a882b502cd) (w 0x326c05c88730de6 0x321c43940b98aee 0x2c6a0a8c6ef0db6 0x358434b862b1a8e)) (q (w 0x30842fa8b2e8e17 0x209c411877b174a 0x13fa597c555093e 0x20c45978b031626) (w 0x1c2c0df89d5082a 0xedc1e483c7025a 0x20ac45b8b790aaa 0x208c3bd808d022e))) (q (q (w 0x262a385c079104e 0x21cc41789d58416 0x105417f86db02a2 0x6fc41388230ef6) (w 0xf1c09683a50f9e 0x1c2c45b8b790792 0x1c2e0468079022e 0x290445bc0cb13a5)) (q (w 0x37d46288be516e6 0xf1418a8a0d065a 0x45c385850913a7 0x1c2c08b89d2965f) (w 0x2f9445b88d496f3 0x1dbc3ea832b18a2 0x31cc44d48b7862a 0x1fdc45b8c4f0896)))))) (q (q (q (q (q (w 0x1c2c08b850d1176 0x207a385cb79165e 0x20144158961164a 0x2bb45b987dc916f) (w 0xe9474e48bb9026 0x22dc1e288bb1c1e 0x133c046870b00f2 0x1e3470d48bb811a)) (q (w 0x22ec3e680f306ee 0x103a45dc08d0e16 0x1fdc45d4aed878a 0x1c2c0468079116e) (w 0x22de3418cb48e17 0x5123b3c3770ecd 0x324c4e948bb91fe 0x1e440d8833022e))) (q (q (w 0x1df44be49d38e16 0x2122597c37701e6 0x6fc3f28cdb116e 0x224444f855518f6) (w 0x2cbc1bb886d0f46 0x23403c870b13a6 0x22de2f885ae8e17 0x85c4ff8ba502a1)) (q (w 0x1e441ea88b710b2 0xcb4195801b0416 0x1164083810910b6 0x45c27884ff0a02) (w 0x1e0c4268851011a 0x21542868555062a 0x1c2c42780791042 0x1bba3c8c52308c2)))) (q (q (q (w 0xb5c4ff86d1174a 0x1aa40fb81070212 0x6c2aa8acd159e 0x1bbc10986d0916f) (w 0x31f43e98ba5190a 0xf3c1eb83d5106e 0xcb4195801b116e 0x1e0c4268851022e)) (q (w 0x21542868555062a 0x22de38580791042 0x21624e9c0d30659 0x115c3318b2f844a) (w 0x1434195806d09fe 0x213c03c8821062a 0x15540468791116e 0x2162331c70b10aa))) (q (q (w 0x198c42e479191d2 0x1e144bf870b1012 0x2b2a331c08d0e16 0x1c2e1d189551a56) (w 0x1c2a45bc62514e1 0x324419e470b86ee 0x25fe1bb80eb075a 0x6b405a80e115d5)) (q (w 0xcb406581f70596 0x2b3c628840d081e 0x1f7c18a83c51482 0x1e44168e4714e3) (w 0x72a5bcc66310ae 0x56444c8cb50abe 0xf143cb8885022e 0x198c42b8079105a))))) (q (q (q (q (w 0x2de4421868314e2 0x198c03c882d10ae 0x29c62da84648abf 0x2474024843f0041) (w 0xbfc0d5813b15d6 0xac4157814d02b6 0x93407d81070c1a 0x339c352840d081e)) (q (w 0x27644ee838b0302 0x1e5c43388851aca 0xac618e8683078a 0x17d46b28a650d49) (w 0x21dc15888a50d06 0xf14291889908c2 0xddc07987df1086 0x22ea158c97f0e16))) (q (q (w 0x3cc1e282b111b6 0x157c40a885706ee 0x1e4331882d011a 0x2e9a158c663114e) (w 0x225a21fc4151776 0x103c56680b50596 0x308c37740b5881a 0x2d22afc2130da2)) (q (w 0x22fc52081070036 0x2284527832d159e 0xc5444a886f0f4e 0x188c68f46639152) (w 0x1a5c43bc62b0e17 0x22ee42583a5112f 0x217c2a386630772 0x198e1588079106a)))) (q (q (q (w 0x290246dcb731151 0xcb464280e10abe 0x1f9c46d83c30782 0x225443787a70cc6) (w 0x20d442f83151152 0x2f52331c0790562 0x151c44b48db80aa 0x200c70e8897875a)) (q (w 0x217c4548663103a 0x20a44e4497f8562 0x20a61bb895519ba 0x212a527c3771385) (w 0xeb41d187e71022 0x217c454897f1052 0x198c40e8079106a 0x8dc19e40798562))) (q (q (w 0x32c05a466381de 0x22d205ac01b159e 0x313203cc2b100f2 0x1a9a158cbef0e46) (w 0x310a391c6810aa2 0x1a42414c0b10026 0x31a4092497f9aee 0x2bae2a48b3094cb)) (q (w 0x19ba5bcc62d0d2d 0xb542e04ba78c62 0x2c343a18dae9847 0x8ac6704c3b8dbe) (w 0x313e17d85e8989b 0x314631385fb0cdd 0xa4262dc3690681 0x315a63dccfb12f6))))))) (q (q (q (q (q (q (w 0x15245bc4c7d848e 0x321e09b867096f3 0x324e02b85eb04f5 0x338641983691001) (w 0x1bba695c22f0b55 0x8cc2854d618382 0x1f2c11887708a17 0x10dc21c85be9b5f)) (q (w 0x24fe2ff893e9bc7 0x37ee0dd82ff0821 0x5126fec61913cd 0x30dc65d4dff80ce) (w 0x32ee12b8292986f 0x1f4113804d0041 0x38060c180b48043 0x9e2704c05704f1))) (q (q (w 0x167a707c039007a 0x2e52709c4350872 0x15044d74b958362 0xbec10e8a0a8a83) (w 0x386e6b38d76935f 0x6c46b04e1f8d22 0x388601c8e509ac3 0x2902599cb330249)) (q (w 0x2f9420788d51c02 0x38965e883509c03 0x2322713c1bb0829 0xe4c5548e9b01de) (w 0x23261d1836b092a 0xa42715c31b0659 0xb9424c4e2f80ce 0xb625d802c85cb)))) (q (q (q (w 0x135224cc62719fd 0xea468644bb86ea 0x33fe0758ddc89ab 0x2c4a686c6bf1b41) (w 0x1b046a84b13807e 0x17e02f8dcc9aa3 0x31726afc53b1abd 0x1473a45dd8bba)) (q (w 0x2afe1bb8abe98bb 0x1ca6b6ccf11ad9 0x10e43c04073834a 0x36863628e1e8f03) (w 0x38f263dccf118f5 0x13345e64dcd834a 0x862208020979b 0x30ea45ecb5d1179))) (q (q (w 0xb3405c4c3b898e 0x37763638d2c8173 0x76a71cc3a3014d 0x36c01041db845a) (w 0x157e111855e8043 0xd424b0c9611009 0x38f60c18b4d0cf2 0xcf2562c3a51589)) (q (w 0x2f6c51d4e4397f2 0x391e372805c97b7 0xd044aa8aa91225 0x244e1d18369067e) (w 0x28b24a6c3691299 0x1a0c5b54aa986d2 0xf42e14b6b9072 0x176443c4e4d807e))))) (q (q (q (q (w 0x2f8413a4e4f8bbe 0x3bc11b834297c3 0x394e2a1897e9ca3 0x126a72ac1990225) (w 0x236a59ccb3916f2 0x188c5c448db809e 0x42e36b810a96f3 0x289c2d48dd11971)) (q (w 0x3c427d4b898bda 0x389e1808e269ba3 0x27e26e8c4531ba1 0x9841ad4e598d8a) (w 0x36e66a58db884c3 0x14f472c4e638bf6 0x399622084729cb3 0x227a735c0f91591))) (q (q (w 0x3e45654e6d820a 0x39ce31485a89ce3 0x1cfe376873f09c1 0x234273ac1e312c5) (w 0x359c69c4e799572 0x3dc1d683449a73 0x3a1618e8a3a9cfb 0x27e2743c22111b1)) (q (w 0x184c1cb4e898a62 0x3a363628540872f 0x5242ac89db0715 0x15346f44e8f8d06) (w 0x1bc01289429bd3 0x112c240847b0182 0x22f631988bc8903 0x335e24f8cd70ae9)))) (q (q (q (w 0x1a4a749c5551831 0xe8c34b4e979b1a 0x304e60985729d33 0x137a287c50f1219) (w 0x28fa74fc575093e 0xd3c1a8824f049a 0x3a8e0028ac69d43 0x19b2752c5ff0ce5)) (q (w 0x188c3ed496592ca 0x1f446d78e9a9d4f 0x2b140758e429d53 0x2b161bb89551d52) (w 0x3912721c2230665 0x2772754cb2b172a 0x168a755c3230542 0x18545f347818f02))) (q (q (w 0xafc00c80809d5b 0x3d46a740198582 0x1ac42b18c6c8103 0x2dea07ac6bf0d66) (w 0x2ac5894b7b830a 0x353e0f98d8698db 0x361e1068245160d 0x359c34886110935)) (q (w 0x15243474eaf8d62 0xee44194eb18c56 0x3ad611385a09d67 0x1ae46df8de90d65) (w 0x261431685a89bd3 0x2c417d88f2930b 0x3ae666e833e9d6f 0x3aee67883690ee9)))))) (q (q (q (q (q (w 0x11fa75ec3f506b9 0xa7c16d4ebf80d6 0x3ac67588d769d83 0x3b0e18a8317103d) (w 0x3abe1d283f51d5d 0x3d2762c8d51059 0x13a450c40f59502 0x2a44e08cce9433)) (q (w 0x2ba657480f4999f 0x3b1e0bd80bb02f1 0x227a75bc2f71d6d 0x5240ca4ec99a4a) (w 0x8b414941958aae 0x372612f8dc89d97 0x2352739c4511ce5 0x28c42c44ecd81ba))) (q (q (w 0x18a433a4ecf82ee 0x3b4e0c985009da3 0x295276ac2f70819 0x7047224a55863a) (w 0x2e4e1e18b929c8b 0x1d8626687610c71 0xd0a255c4ab0581 0x6146cd4ed799c2)) (q (w 0x3b661b3835c9b37 0x3b6e22c85df0b85 0x3b760f48de500f1 0xa6a76fc20306b9) (w 0x3b8e1198ee18bf6 0x8ec13e827f0191 0xd846788a810406 0x5f4509833506be)))) (q (q (q (w 0x3aec4be427d82ee 0x3dc13fc26d06d2 0xff40cc8d7a866b 0x103c42e4d7b8146) (w 0xeb40ab817a9dcb 0x2a0405d8ee50a8e 0x6ac1db819b07ea 0x2ee02380f715c6)) (q (w 0x119405d8c110b91 0x37cc72a80f7149a 0x1adc32a86b28177 0x31423f856502f7) (w 0x293457181f3017a 0x172605d8df301ee 0x1ba608c5451b59 0x19546bd847f000e))) (q (q (w 0x2ec04c86410cb2 0x1adc3598c1109f6 0xcd407b81cf033a 0x73e60886b68177) (w 0x2ec2e484fb0aca 0x119205dc0f7149a 0x314242847d0be6 0x5c424a8d4f017a)) (q (w 0x293457184fb02e6 0xeb477240bd81ee 0x7cc27781571d8e 0xedc57180bd1be6) (w 0x3dc52683fd07ea 0x7143e340bd8356 0x151c42e8ee5114e 0x15940e783b7092a))))) (q (q (q (q (w 0x31657180f70a7e 0x5d41b2802b12ed 0x73c0ce81a3034e 0x3dc062809f07fa) (w 0x87476b40c591e2 0x1f1a0b8c3470416 0x146c3e241759996 0x2b042ec89e2839f)) (q (w 0x11f61b48d2888cb 0x20022e4c5e10a15 0xedc42e86559602 0x5d440049779dbe) (w 0x5140bac85d114e 0x33c44bb800b004a 0x3dc1a18cf112fa 0x5cc29f854715c6))) (q (q (w 0x5d2062c4ef018a 0x14fc062836906d6 0x228a062cae30a8e 0x5d20b9c7c31996) (w 0x30461b5836915c6 0x36c413a821d02e5 0x87464941739002 0x1fbc3da884f1a53)) (q (w 0x1fea0b9c17310b2 0x353e58087ad11c2 0xd946bdca1302ed 0x5cc20a82410356) (w 0x21746a783b705f6 0x343445841739002 0x10ec2d2896f0c32 0xbec649887d149a)))) (q (q (q (w 0x20043e385e702e2 0xda407b885d115a 0x5c65718c1106d6 0x23bc0408aad1c45) (w 0xd2608c3a107ea 0x55c0b7809900ee 0xd40f1807682df 0x20c07a407782ee)) (q (w 0xda4526816f00ee 0x3dc0408c1106d6 0x1de2298237018a 0x11e424d8a290069) (w 0x114c2d785271a9a 0x114c11b84fb00ee 0xdac06280f70016 0x2ab4378878480ef))) (q (q (w 0x2b8c0b880771d76 0x216c58087fe80ef 0x3d602b89b48103 0x2c043da8855109e) (w 0x2ba43fd416f91fa 0x1eb420788e10356 0x21f20b7c16f0fde 0x20043e3889f01ea)) (q (w 0x37140b7808081eb 0x10ec22584f108c2 0x184c69585b10bae 0xfec1ab8209055a) (w 0xdac1b480c5076e 0x8bc0048ae31822 0x1ac2040c17100ee 0x5be52f86bf0c9a)))))))) (q (q (q (q (q (q (q (w 0x37142ea82e90559 0x27f413184610412 0x126c31485b083c7 0x112c6a642e988a2) (w 0x16c40b785ae86af 0x10ec07a88b082df 0xd5c47e88f702de 0x8bc04081e305d2)) (q (w 0x3dc0b88c1100ee 0x1de1b58369018a 0x2ea040c3ad1671 0x297c0be80bb817a) (w 0xdac07b84b90982 0x268c35d83ad0d2e 0xac55040bd818a 0x3d60bc817d02ae))) (q (q (w 0x268c35d80bb14bd 0x126c3098ad701ea 0x23c405e869706d6 0x2ee07b80c5075a) (w 0xff454081571d8d 0x8ec004820306ca 0x3d472a80bb0066 0x2f424d861315ae)) (q (w 0xeb447886970102 0xdac1b480c501ee 0x1adc2bf86b08103 0x1de04080768177) (w 0xfec4668ddf02e5 0x9f419a823b1dbe 0x2b8c01684550962 0xeb41d08cf1018a)))) (q (q (q (w 0x1dc1a180330682 0x372c089403381ee 0xff4540836109e2 0x3dc1a18edf0406) (w 0xcc65c807719e2 0x3dc03b834319e2 0x33c407b83431c16 0x67c0bb403380ee)) (q (w 0x5da05ec1d3130e 0x2f40ab81131cea 0x35ec09d40bd8a4e 0xac05e80f59be6) (w 0x24044be823b004a 0xcc27d834319e2 0x31403b83410742 0x29340ba40bd81ee))) (q (q (w 0x9401580f5017a 0xeb41d08ae30476 0x240427d897d0682 0xd0c67880c50066) (w 0x25f44bb80f700ee 0xd041a18cf1075a 0xce07b8ae300ee 0x20cc42483b91601)) (q (w 0xe9c67b885d1002 0x336c07b8341075a 0x8743f740778066 0x18400540bd90b2) (w 0x1dc1a140c58082 0x10c2d3407781ee 0x1aa41668c2081eb 0x42458941578d46))))) (q (q (q (q (w 0x21720b7c50109fe 0xd8441041719b42 0x3ec5858bdf15fe 0x36fc42f851b0242) (w 0x6e43f78851109a 0x29c41b885d0f6a 0x34c0b8885709ea 0x81407b87d301e6)) (q (w 0xbc49c833b0406 0x2ada0b8ccd30672 0xb4c35241738aaa 0x1a3a0bac3d10712) (w 0x29bc54041d39716 0x111c24d41e386ba 0x9f61b489c28477 0x1f0a169c31711d1))) (q (q (w 0x8643d7821d1bba 0x1ecc47787aa85d3 0x1ed417d8b6f1456 0x1eb410c87af05d2) (w 0x1f1a174c7c70416 0x1eaa19ac2e913aa 0x1ec219cc20b1cfa 0xda41abcb73078a)) (q (w 0xe340a586d488f3 0x104417b82af0db6 0xefc3418b471bf6 0x6fc23c8e9b0f66) (w 0x1f0c11382150672 0x1eec3db876b18ee 0xba63e382e90416 0x1f0a19cc5471a1d)))) (q (q (q (w 0xba43d78225066a 0xe2c0c686a685d3 0xf14700418d87a6 0xbfc4398b2a866b) (w 0x6fc5b9841505d2 0x1f043db876b0f76 0xba42f28c4088f3 0x395c34b87c30c32)) (q (w 0x1eac3dc87c7074a 0x1eec26987b308f2 0x15fe3e087b70ed6 0x1eac2bf85470f8d) (w 0x2aa43d8447988f2 0x28dc1db83c50f5a 0x1a9a2bfc1bf16e6 0x1ecc34183bf1a0e))) (q (q (w 0x16be2bf87aa8b4f 0x1ebc3e087c70a8e 0x37dc3d946f188f2 0x23361d683a30f56) (w 0x297a2d7c3ad0b5d 0x15fc3d580f70342 0x16bc72b87c30bca 0x1ebc3dc87c105d2)) (q (w 0x6863e386f108f2 0x15ca174cab90d2d 0x151c3d581bf1a0e 0x1f1c3e082e90a62) (w 0x11e446687c688f3 0x33f223ccadf0f82 0x1f0422b87bf15be 0x16be2aa85048aff)))))) (q (q (q (q (q (w 0x1c045598c330f7e 0x312c5d686db1626 0x1eec3db876b1c52 0x68423387c10b6a) (w 0x2b7c1a384790f5e 0x17dc48346f18f5a 0x6862bf81a10de2 0x1eec3db876b1c01)) (q (w 0x1ebc0d087b1078a 0x300c2c241a188f2 0x14f427386c51276 0x27f44fd88fa88f3) (w 0x1f1c34d84788aff 0x11e647e85090342 0x315a378c3a10fa5 0x108c2ee835305b2))) (q (q (w 0x188c57544238496 0x178c70447018fa6 0x1d0426f8570919b 0x241e279868e91f7) (w 0x33e249dc0dd1a49 0xb9c30b49778c82 0x261e3418ba085cf 0x1f4a4dac71504a5)) (q (w 0xc5c06e8837074a 0x310a4e1c32b0666 0x129c2d249d58036 0x39e2162c61d058a) (w 0x3b0c19544a78d8a 0x2a86082889a94bf 0x1f12556c4f512f9 0x63c086447988f2)))) (q (q (q (w 0x32fa086c353069e 0x52c57c4ab3997a 0x1a0c1c589dd0292 0x10ac0f389688293) (w 0x13c23a4ad78866 0x247437784d90da2 0x35c715404f9496 0x2ba61078c469497)) (q (w 0xd4c16c8107009d 0x19ec2cc8597118a 0x3b6c53585c50aae 0x17ac125845907b2) (w 0x15142238cc4809f 0x13fc07f86dc87b3 0x1b1c34844478a02 0x1b7c0a8874c8a8b))) (q (q (w 0x143c1e38b0302ae 0x7144708415093e 0x49a36ec5551c52 0x3740db8151138e) (w 0x223436e889c8e9b 0x22c236ec79f10d6 0x1f8c36e88a51d1a 0x2234435879f0e9a)) (q (w 0xefc42383c70792 0x1d3615b84148dbb 0xc641998829024d 0xcb420a83c9078e) (w 0x20a60db80dd144a 0x9ec0c282d51c41 0x1412575c40d04ea 0x143444e4af99626))))) (q (q (q (q (w 0x229403c81ce95ff 0x95c7178dce839f 0xf4c7474b0b86e2 0x1ef63de8ac09673) (w 0x1ffa5d0c6b91161 0x300e01987e31c32 0x2ae43d08aad0d1d 0x22c44598c0306d2)) (q (w 0x2ab642d88b31742 0x1e345d0cdf7108d 0x300e1b48c630fc6 0x2b041158e9b1741) (w 0x318c3f18c0301f2 0x2e8642d8aad06d2 0x1ffc03c8ccb0f89 0x216c2b4869b1742))) (q (q (w 0x1ffa556c8b1155a 0x211c1d18c5b146e 0x29325d0c1b7166e 0x179c43d8e990272) (w 0x2dbc4558c93108e 0x82c50f87ff05f6 0x1f8c1d6834518b6 0x2294458853d1742)) (q (w 0x4e642d88b3155a 0x2dbc458878d108d 0xdac29089cb0ffe 0x2ab445281390f8a) (w 0x28da09cc85b1166 0x1f8c3ff8a1f836e 0x4e407987c501ee 0x3a6c4584a4d90b6)))) (q (q (q (w 0xda41158b37108e 0x2b043f187c5149a 0x4e407c80f701e6 0x1a3a09cc85b1166) (w 0x14f435d8a4d9572 0x22c409c8aad114a 0x4e46c988b08273 0x10b41f48958955b)) (q (w 0x14f44974b378866 0x2ab43de46c98d92 0xea419f8b63005e 0x4e609c83671162) (w 0x1ef61c989131a5d 0x802556c0f90679 0x8062ca82430542 0xf82150c3090855))) (q (q (w 0x3a6c1f1816d072e 0x3a5c458416d8f1a 0xe5e45886910c46 0x117a1f0c8b10d8e) (w 0xea4458445f8596 0x91c62943e187c2 0x91e22e8b130e56 0x2c4e273851f1535)) (q (w 0x22725d0c3a91c3d 0x2c6444e4c039792 0x28ec44e4c11879e 0x247e341891e9867) (w 0x20c2623c6c71161 0x22ca608c1391822 0xeb42a38c111b7e 0x2dcc42387e31162))))))) (q (q (q (q (q (q (w 0x4e441888470772 0x1692608c3e110b6 0x1d9c3ff85e7043a 0x14f429084fb0876) (w 0x312c51d87c49897 0x22c41dc831d113a 0xf8442d81391062 0x3cc61987c49897)) (q (w 0x20c41dc831d1896 0x30ce1f0885b0272 0x22c46198e591155 0x30464238c11114a) (w 0x30ce45886c51946 0xee42a38b730fc5 0x229409c88311162 0x15da625c3e110b6))) (q (q (w 0x18142498bcd0952 0x7141a786a505ae 0x32d43e285510ab2 0x22cc03c81cf0d06) (w 0x21ac3cf8c4b193a 0x20c445883b9063a 0x216c45286190272 0x211c6088c3307c2)) (q (w 0x103c1e288b28927 0x6fc09c88310d72 0xf8442d85470fc6 0x4e6458853d114a) (w 0x1a421f0c6231161 0x150c24d83e10272 0x4e624988b10746 0x4e474c83e10935)))) (q (q (q (w 0x3a6431588b10926 0x4e624988b10272 0x27ba1f0c6c51149 0x124e09c8819062a) (w 0x304609c8a411031 0x304410c8e630ffd 0x22aa608c1391032 0x20642498c1118e6)) (q (w 0x4c6cc44938272 0x103c20a818f0162 0xccc0e28121024e 0x2a2a608c32d0632) (w 0x2ac44e89ad1862 0xe0c3cf8dcf06e2 0xbec3ff4c319062 0xb3457f84931862))) (q (q (w 0x37a2618ca2b16e6 0xedc61888b1075e 0x101c3f181bf16e6 0x22aa618caff0272) (w 0x1ae42a389f9044a 0x30ce45881391032 0x4e440c88d91862 0x30cc46c4c4b908e)) (q (w 0x1ae47574c33908e 0x30c46258c539162 0x20c2618c4931062 0x1f8c61988b318a6) (w 0x30c43e28c1101ba 0x21ac3cf88b315fe 0x124c09c8819111a 0x22c42a38dee8927))))) (q (q (q (q (w 0x238436e87e31156 0x1e40e787c51052 0x124c269869b108e 0x15a4446886b0f3e) (w 0x73e09c8819080e 0x211c45886270d31 0x20640e7885b062e 0x4e440c88eb0272)) (q (w 0x73c623885a8927 0x18f4259849a8dbb 0x19b433a88b313f2 0x189c0e7885b061a) (w 0x124c3ff85fb1162 0x1a0c60144b38dba 0x19b442386310966 0xc3445886270d32))) (q (q (w 0x1ffc2fd81cf10b6 0x124e45586dd0926 0x3b2a259c0df1c85 0x18467146dd84ae) (w 0xe741ef888e90d7 0x223c1d588b09157 0xedc4d9889c911f 0x211c4598683111e)) (q (w 0xc340ee88ab157a 0x223e0e7885b06da 0x89430282a3057d 0x1d8c38e86370606) (w 0x5d45e486df012a 0x1e7c18b8683168e 0x206424981cf111a 0x334215fc26d0272)))) (q (q (q (w 0x22c43638303873e 0x15545d282bf108e 0x216c1b6830d113a 0x145c44787e3039e) (w 0x1b046f642bf90f6 0x444017813a8e3b 0x1e846f280a91582 0x8f6015823c90f7)) (q (w 0x379411e8adb10f5 0x17fc14d899b12b6 0x124c2ce813900da 0x73c42d836d061a) (w 0x1c7445982bf0f42 0x1a9211ec1cf10b6 0xe240ba818d160a 0x2ac1db888d0f3e))) (q (q (w 0x206418b87a11512 0xf7c42386830272 0x216c11e83eb1166 0xb4c423418d839e) (w 0x4e440c87a1013a 0xc0c423409d86da 0x4e440c88b11a6a 0x73c42d836d061a)) (q (w 0x2743f1818d0f8a 0x311c0e7885b0926 0x124a04ec1cf10b6 0x274418831511d2) (w 0x31ba04ec1391032 0x12d424d418d8756 0xafe1bc8ad6847b 0x216c1cb839f1161)))))) (q (q (q (q (q (w 0xc444b44397839e 0x10bc1ef837c8f3f 0x10b43cf84328f8b 0x31d44b482a08f3f) (w 0xa861ce879f03c2 0x8841cb88d9108d 0x2064249809d0ffe 0x73c42d8c470272)) (q (w 0x4e61cf8692813b 0x25720e7c523131d 0x25ca099cde50266 0x3745964397845a) (w 0x27446888a48927 0x2741f047e39572 0x27bc6a5409d8fc6 0x27445843e18bf6))) (q (q (w 0x1c36088870c813b 0x1f8e24d86230d1d 0x24241c98d470555 0x1ffe0508009074a) (w 0x38c43b881df134d 0xdc43bc87750a42 0x1e3c01b807917b2 0x24e41b080410f0e)) (q (w 0x24002836507be 0x10c0228dbd0f52 0x20c674687a49033 0xedc41888e11595) (w 0xf7c49c88191d46 0x14021804506ca 0x28943b848318012 0xedc40c8ea31062)))) (q (q (q (w 0x141b283df1272 0x29d402180450012 0x1df4050809f012e 0x20c620083649033) (w 0x211e3be836719e1 0x2dca42dc6230ec9 0xd943b8887b876e 0x11402183810102)) (q (w 0x272449c87a50efa 0x1de2040c009000a 0x1140218bd91422 0x9b404088190efa) (w 0x84c17f8c428103 0x2d5c20788d90776 0xcb40e280df082a 0xdc43bc8ea3062e))) (q (q (w 0xdc04087751d76 0x20643be87870f1e 0x20600480051272 0x2043cc84a70f49) (w 0x1df4022804306c2 0x20434d88308103 0x28404f80450086 0x20640c83830efa)) (q (w 0x33c41b68a110ee9 0x20442387790efa 0x14443c540819032 0x172404e43618f2a) (w 0x175c3138b610b66 0x3cc1bb80f48b93 0x11c020893e8efb 0x14343ca436186c2))))) (q (q (q (q (w 0x23543bc47999596 0x7ac4e9813c9033 0xc5428480410086 0x274c07a48318102) (w 0xc54284834706f6 0x20c63bc88310102 0xd86418850906c1 0x6ac3be8a370ee9)) (q (w 0x4f407a83751272 0x14241b0883181e6 0x1400480410086 0x1e64004800515c2) (w 0x15921b0c009000a 0x5ec14a4799813e 0x105420782f3076e 0x1140ee893906f6))) (q (q (w 0x1e640048005068e 0x34c09e81ab01ea 0xcac10580410086 0x5ee0408779062a) (w 0x7c41bc88eb0ee9 0xc5404f809702f6 0x4f407a80810ef2 0xcb4020804301a6)) (q (w 0x5ee0408779062a 0x304a1bdc8d50101 0x3d409e81ab084e 0x1e941cf837b01a6) (w 0x247c53a80410086 0x25c050808106c2 0x1ea403c8555013e 0x14565877902f6)))) (q (q (q (w 0x1e8207ac7950012 0x20c407a417b9852 0x10400480050086 0x4842b5850081eb) (w 0x1aca1bdc081020a 0x1554213c9c90d82 0x2b2c00480050a02 0xedc3ca8009000a)) (q (w 0x25c0f9809f0aca 0xd8404f8795020a 0x20400480f51d46 0x2764213878483e7) (w 0x2400289350772 0x1de2213c3b70102 0x1dc40aa80dd19b2 0x1e6604f8009000a))) (q (q (w 0x5f434b84c1010d 0x109c3d28799074a 0x27c04b856503e6 0xdec06981050a62) (w 0x3a8c04083610f2a 0x240028acb01ea 0xf943c241f3876e 0x5543d2840f19b2)) (q (w 0x1b5c37e80e702b2 0x1de453a81250022 0xc8418e856b1392 0x30647498c5f063e) (w 0x25c3c380371476 0x20408280a1013e 0x240028acb0f2a 0x2b2c3ca837b03e6))))))))) (q (q (q (q (q (q (q (q (w 0x2407a8ea3000a 0x1af449740e786c2 0x7cc2a1885a83e7 0x1e921bdc7a5139a) (w 0x243c3d444278752 0x14565842706f6 0x3a8c040810506c2 0x5ca1bdc00901ea)) (q (w 0x2fa2260c08106c2 0x4436a456b81be 0x70c38f8121024a 0x1e3c01b8a9907b6) (w 0x369c3d243db8f0e 0x272449d87710daf 0x1e141bd87790982 0x3a8c04080051596))) (q (q (w 0x1e621bdc00901ea 0xee453a87a50ffe 0x28404f8097076e 0xb2c37744c18102) (w 0x13041aa8e250826 0x4942bb80110166 0xdec0e288bf0242 0x1e1c3c78037020a)) (q (w 0x3d475180051596 0x39c04083610012 0x5cc04040e78f2a 0x279c00f859e81eb) (w 0xb2e0e18a6482e7 0x1e743c2842717e5 0x25c42d181c50ef2 0x4400980150242)))) (q (q (q (w 0x1e921bdc08106c2 0xd4c18a87790b92 0x1423285b70896 0x11962da80810012) (w 0x27240408ab511d9 0x13061db8009000a 0x356c31084e30ec9 0x70c05985770a62)) (q (w 0xdec2fe88f308fe 0xb542dd824b0eea 0x1043c7844b0982 0x155c2a68467008e) (w 0x3d446084650a02 0x39c29380051596 0x3a8c0408361020a 0x196435b44c18012))) (q (q (w 0x11c020847f0d66 0x186464e87a489c7 0x17fc271843b0b3e 0x70c05985770a62) (w 0x119c3c782d511e6 0xb563ba8591076e 0x1d5c1ed8d61138d 0xc8418e8bd105b2)) (q (w 0xb541a988ed063e 0x108c2c8877506f6 0xdc23284c10f3a 0x3d44e487870f1e) (w 0x14042ab854d1182 0x3a8c08280e70a4e 0x14565808106c2 0x17dc2e842d58012))))) (q (q (q (q (w 0x91a1edc047008a 0xf6c3ba8d530096 0x1e1c01b82d50f42 0x14042ab88c108ce) (w 0x3a8c08280e70a4e 0x14565808106c2 0x1e3c63e42478012 0x1e8216ac0810f0e)) (q (w 0xf6e040824f07b6 0x108e22e873104a5 0x1e1429881f30f49 0x70c4f080b30aee) (w 0x108c232837b0eae 0x1de416a877507b6 0xd5433d831f0642 0x119c1238a3b18be))) (q (q (w 0x155c46080f51392 0x41407385270a02 0x2b2c04083611d46 0x1e120f9c009000a) (w 0x1dc44e481c50dae 0x49400280090372 0x3a8c07a810503e6 0x1404083611596)) (q (w 0x3dc40c40f58012 0x3d40698d250ee2 0x2475180051596 0x117c13b40f58102) (w 0x7ce02b8c931412 0x1e52123c057155d 0x109c44980f581ea 0x4ec03b81f085ab)))) (q (q (q (w 0x1dd4027817a80ef 0x1143c3878f006e 0x1e54291878b008e 0xd8407a807901ce) (w 0xb5400480051596 0xddc03b417b8102 0x3cc16a807902f6 0x27c04b80410086)) (q (w 0x345c3d0407781ea 0x1e743ba8e8308b2 0xf0463988eb0abe 0x22fc196832b016a) (w 0x1e1c3c780371272 0x145658047008a 0x1e54291878b0012 0x1de418a80e701ea))) (q (q (w 0x11e040836100ee 0x1dd41bc830d0521 0x3d4022804111d6 0xc54195820b008e) (w 0x11604080770ef2 0x1143c286c90f49 0x100c3ff8aa6808f 0x14f41d186930d76)) (q (w 0x2041a380a1013e 0x295453a87a5080e 0x25c050809f008a 0x1de04080470f2a) (w 0x28da073c09f02a9 0x1dd402380f58356 0x104021813d0efa 0x1dc3b6852101e6)))))) (q (q (q (q (q (w 0x348c49c4047808a 0x34c09e81ab03d6 0x34d43b6832d0a42 0x10400480050086) (w 0x11c3bc8315008a 0x10c4dc40778102 0x21c767417b8082 0x27240f286c31abe)) (q (w 0x41452a89d90f0a 0x25c3ca817b1d46 0x1dc3b8853f0102 0x1140028009126a) (w 0x1e1436b89c885ab 0x1e540828a5513b2 0x20402285211d46 0x1400480770ee2))) (q (q (w 0x1dc6ac82d480ef 0x1449a80470ef2 0x60c20740778012 0x1db4290894e8307) (w 0x34c020804301ba 0x5ee290817a85ab 0x21c24b82ab17e1 0x3a8c3ca8c5f076e)) (q (w 0x25c29f817d02f6 0x79406980a1013e 0xcb416a8771073a 0x11c3bc8081062a) (w 0x1e140028009008a 0x29cc05d408780ee 0x103c1db80e70732 0x104021813d0356)))) (q (q (q (w 0x272406e876d0a42 0x1e3c01b8787066a 0x243b8832d01a6 0x1de418a8087000a) (w 0x11403b8081008e 0x1e9435d85408083 0x21c02083351392 0x114023877900ee)) (q (w 0x1e3c01b8009000a 0x19d2002c0810f0e 0x272004c30d0bf6 0x232c04e40378bda) (w 0x10e2da84628083 0x272022c5b50c95 0x172c04e40478c82 0x2062e6809c80ef))) (q (q (w 0x272043c5cf0139 0x16d413540978baa 0x2862da8268813f 0x27205dc5f30139) (w 0x16d430040e78bde 0x5ee2fb809c827b 0x272134c5f10139 0x97c04e426b8bea)) (q (w 0xaae31d809c84bf 0x27216ac6470139 0x98c04e431f8c86 0x96612c809c84c7) (w 0x27212ec25d0139 0x27f404e426584ca 0xd862da88f6866b 0x2721bdcba90139))))) (q (q (q (q (w 0x2cf404e43db9756 0x108e4f8809c8807 0x272213ca630139 0x31ac04e445f8e6a) (w 0x11964c1809c88c7 0x272260cb610139 0x289c04e44e3991a 0x16de4f6809c8a83)) (q (w 0x2722ddcc8b0139 0x1d4c04e45c9985e 0x1736661809c8b97 0x2722e7c5b519a9) (w 0x2a3c04e45d19bb6 0x17b6516809c8bab 0x2722f7cda30139 0x37c404e45f1995a))) (q (q (w 0x17d6660809c8be7 0x2722fbca2f0139 0x346c04e45fd9b8e 0x18ee554809c8c03) (w 0x272320c94d0139 0x2e2404e46439a16 0x192e4f9809c8c8f 0x27232ccc9f0139)) (q (w 0x326404e46bb9b92 0x1b5e6db809c8d93 0x2720d0c1a10139 0x15fc04e46fd92ee) (w 0x15fe2da87bc813b 0x10ca005c0050015 0x3afa2dac3a906e6 0x1a4a38fc5ff09d2)))) (q (q (q (w 0x3745fd47318746 0x15645a685728e6b 0x20846a087ce8ab3 0x1d5e01d8b4e8ea7) (w 0x2d5c4ea83bb1da9 0xc5c1958213065a 0x116c5b443bb9c8a 0x1db616f82668ecb)) (q (w 0x25a2054c0050151 0x144f44775800a 0xb8e00282e28ef3 0x26723bec005132d) (w 0x144e04785800a 0x1e2e0028a808f0f 0x2a2239bc0050e6d 0x145a0478f800a))) (q (q (w 0x1e66002897a8f2b 0x117a211c0050845 0x142dd445f800a 0x1e760028d188b77) (w 0x28023d0c0051185 0x146a847a5800a 0x1ef600289588f53 0x17423ffc00519dd)) (q (w 0x146f245d1800a 0x17c600285f09033 0x25f2418c00512d5 0x144904847800a) (w 0x191e002864690b7 0x2b5a446c005199d 0x1465c488f800a 0x78e00281e2913b))))))) (q (q (q (q (q (q (w 0x272452c0051201 0x1476e409d800a 0xafe00282be9157 0xa823cfc0050f3d) (w 0x1409942a1800a 0x22c60028dc28267 0x2452002c005166d 0xc2c53f48b386ea)) (q (w 0xb3405887089183 0x2a4c0c78a0b12a6 0x1c26125831506a6 0xb7c0cc80c30151) (w 0x97405448c3885a 0x60c05a48cb8526 0x60e08880a8816b 0x86457548d198ba))) (q (q (w 0xdc42f648f7882a 0x107c1b187bc9203 0xc443c7441f86f2 0x243e1b7842d0866) (w 0x1c7248ac6190d31 0x1e3c218471d87d6 0x17b4033878e9243 0x10ac1f38818926b)) (q (w 0xb743d2493b921e 0xe4c11f800519a2 0xffa3d2c39f07be 0x6a43c382e10f16) (w 0x1ac4357866d1bae 0x103a49fc04704d6 0x1a3a4a6c3bd035a 0xe94421494f8a8e)))) (q (q (q (w 0x221441483bb0fbe 0x2b7a4a9c79710ce 0x1ae449f495980f2 0x25ae56f807912d3) (w 0x22a403c88290341 0x22142a387df12d2 0x2ae4203879710ce 0x6844a9869692d3)) (q (w 0x25a464e88a900f2 0x2ae44b58ab9080e 0x1f024b4c8a7080e 0x25ae20380791a6a) (w 0x219c4428adf1051 0x9ba4b9c7c10f2e 0x36344fb863d1262 0x189c2fd8d9f1b56))) (q (q (w 0x228a137cb5f1152 0x3744b9826f1962 0xe4430b426f8f82 0x188c31e86910d62) (w 0xe4620380790d72 0x25ce6c68ab91939 0x101c13780790722 0x36fc35c8e5284df)) (q (w 0x9bc42183af12d6 0x9be203832702b2 0x151c35c8eb11939 0x189c6c088a28723) (w 0x254c484496b8c32 0x1e43e0896b15be 0x9bc3ef83911152 0x9be20388a712d2))))) (q (q (q (q (w 0x210c6b483390fbd 0x1a6c03c8a110f82 0x20b2484c219080e 0x18f467c89539506) (w 0xe443488d8d075e 0x24244548b5f193a 0x2ae43fd8407064e 0x2982137c8a704de)) (q (w 0x242642b83918d8e 0x23a41058dc11145 0x1f8a4b4c3151482 0x215c484896b8d8e) (w 0x79c1f3877c9213 0x1e3c3be49779032 0x25dc0a2897b80ce 0x25de1bc84ef09ea))) (q (q (w 0x25f6214868b0861 0x19b20a4ceab0291 0x1b1c18686230556 0x25a4416498384d6) (w 0x24c24b4cd8d12ee 0x25a448449318c4a 0x25ac279890990ae 0x9aa4b4c49710ae)) (q (w 0x1b1c186867512de 0x12e425888a3044a 0x10ec4b4849b08a2 0x1a62258c8571212) (w 0xaac30b49099c36 0x12c44a987fa92d3 0x36324a9c8a704de 0x1a64349896b9a8e)))) (q (q (q (w 0x2844421839f07be 0x1fec4a989778d8e 0x9bc42b88a70962 0x254e4bb88568963) (w 0xc0c3ef8d351085 0xdb4363830d1162 0x1e92181c7c110ae 0xc0c3fd47a586da)) (q (w 0xe4424d430392a6 0x3b124a9c9831b1a 0x215c4d087df01ba 0xc0c42b86c70f82) (w 0x9be453826f0962 0x13545658c911559 0x9bc40a83a906e6 0x39c44234303914e))) (q (q (w 0x2262258c26f102a 0x20b44bbc7c114aa 0xc0c5fe88571086 0x205425889550746) (w 0x387a258c8a704de 0x265e453898f96be 0x9042de826b010d 0x2f6c1aa84570c62)) (q (w 0x267608283c516ee 0x265c1d18a551085 0xc0c42b88a7133a 0xda4416889915be) (w 0x1f0413788150962 0x12c61bb88f88607 0x324413788150606 0x265a181c26f102a)))))) (q (q (q (q (q (w 0x5341c548998d36 0x6b40dd891d0d0e 0xbec1628bc10816 0x22641d687df043a) (w 0x138c23183ff058e 0x219c44280790d72 0x9bc40a88a70f2e 0xe0c1a385e7080e)) (q (w 0x1fec18e83b911ce 0x28ca162c9770606 0x26c2163c40706fe 0xb1c03c869b16be) (w 0xe8c2038303068e 0x9bc40a82c51086 0xe8c4cb42c7914e 0x1a6c1378815114e))) (q (q (w 0x2bb2162c2c51086 0x22a403c87c1163a 0xb1620382c7058a 0x2c5c163cb1d146d) (w 0x1f045b788430746 0x205445388a9011a 0xc0c3fd840704de 0x9bc019881487ff)) (q (w 0xc0c50f87fa8f2f 0x20b41ff87970fbe 0x2f8458043ff858a 0x8742f3879785f6) (w 0x1f041b583030ff6 0x20b4137881507fe 0xdac72842c5858a 0x367c452891087ff)))) (q (q (q (w 0x9bc40a88a70c4e 0xb1a3efc2c51146 0x20541d18e570a8e 0x228c3fd88a704de) (w 0x101c04687c1058a 0x38fc3ef88a90606 0xc0c3fd87df1152 0x2345d08856811b)) (q (w 0x1b1c453826f102a 0x236453808d10ae 0x24ec137c1d50ef1 0xb1e0d4842c858b) (w 0x299a181c1111565 0x29c40e747c186f2 0xde40ee84308fbf 0x205616c86388ff7))) (q (q (w 0x352c2d4822d1139 0x17b2416c5fb0c42 0x97c1b68a6f0f1e 0xfac503877c9087) (w 0x174403684608efb 0xd7a35dc3710d76 0x3cc423485786d6 0x1182442c37510cf)) (q (w 0xddc42348998176 0x10ac0f387849147 0x79c6ff47858f52 0xd0c20b83448f53) (w 0x1b5e12c86d6882f 0x8ac12c826b18f1 0x229e1b3834284b3 0x3322454c3690685))))) (q (q (q (q (w 0xbb404f49118bfe 0x25de0338dce9277 0x290419680b506a1 0xa7417840b5862a) (w 0xc741a783890482 0x28646fe85d485e3 0x10649a8040932f 0x206412d813112b9)) (q (w 0x1e1636087848263 0x24d6504846b1621 0x88c61e49a792de 0x1b6c610859710e6) (w 0xb3429a82ff123a 0x2dcc5158e290172 0x6840df8bb3190a 0x1eec3e4895909a6))) (q (q (w 0x1e404687b70ed6 0x18646c087c28173 0x151c1d286971cae 0x134c3d980b90f56) (w 0x1dac3dd87c90342 0x23403c87b70f8e 0x37c32e8c428173 0xbfc5ae8b671822)) (q (w 0x6860e2851b082a 0x10541668ea91bea 0x2d745b38e2911c2 0x23405c851b038a) (w 0x2d9c1dd88ba89a7 0x23428d81c516ba 0x2e4269854710de 0x6860d08ea88cbb)))) (q (q (q (w 0x38a44708415059a 0x2d9c32e88b510da 0x2e428d81c516ba 0x2d9c0d0465d811a) (w 0x23841668e2916ba 0x6860e2851b082a 0x1f9c43780dd1821 0x2d9c5ae865d09a6)) (q (w 0x23405c81c50a36 0x134e5bd8ccc8173 0x26cc6348d550e41 0x4c26987570aaa) (w 0xccc46a86790632 0x3740dc832d024e 0x292c28d87351a6a 0xe9472b8b2e8027))) (q (q (w 0xcb41998317106e 0x213400987d30a8e 0x21443da885f0f06 0x2e442e808d00f2) (w 0xca44e18e3289a7 0x1e0c42680130fa6 0x1e442887b510be 0x134c05c885d011a)) (q (w 0x1fbc4c5885880f3 0xcac1058219044a 0x1e605c885d00f2 0x16fa05cc54713f1) (w 0x2202194c4c9099a 0x144463344d389fe 0x1d5e6d9808c8cbb 0x2c4a45dc5e10651)))))))) (q (q (q (q (q (q (q (w 0x34d43ec495994e2 0x1f6634c83ab107a 0x1f024c5c3c5152d 0x290441349b9861a) (w 0xa5414c820b06e2 0xa2c4a149c180da 0x8b411a875e8517 0x1b44e0828b052e)) (q (w 0x7145ae428b8bf6 0x27e4448475f8a36 0x1b0404684c70a62 0x146c3af8851112a) (w 0x2564046828b0f76 0x1b1c3ec8bf48517 0x256403c47d98c4e 0x22443ef87bb0fb2))) (q (q (w 0x904438828b0d36 0x132419485c70bbe 0xa2e45d87f5099a 0xca22e3c50d1101) (w 0xa2e14588890bb2 0x2202194c6e300b1 0x22423ecc8710cba 0x16444448e910c4e)) (q (w 0xa2e26587d90516 0x132c26481050a09 0x147402b84748a0b 0x144444047d98bd6) (w 0x109e23084269177 0x6ac217839f1079 0x2d743638683076e 0x250e4488b4b152e)))) (q (q (q (w 0x22ec26584c909a5 0x22ee186842e89a7 0x1e414583f509c5 0x1b42324959894e) (w 0x23643af820b0f76 0xa2c269887102f6 0x2344288959107a 0x134c4388843094e)) (q (w 0x250c44a44658516 0xb4c444445f88be 0x1b1c18682be9087 0xa2c22f42bf873e) (w 0x23428d84d310e2 0xafc3dd830d094e 0x1e6222fc843107a 0x1e1a1fcc4e307f2))) (q (q (w 0xfe427186b90baa 0x129c22f828b00f2 0x23621fcc4d310e2 0x2b941798acd152a) (w 0x1b41fc883d0772 0x117c428875f0f76 0x21c40bd8465104e 0x129c046828b09a6)) (q (w 0x21c40bd809c87f3 0x27614583f909a6 0x24f21fcc62d0805 0xfe424d445f8c4a) (w 0xfe626988710516 0x2d6c5a586790655 0x2743fa8221080e 0x1a3c30c888688cb))))) (q (q (q (q (w 0x179c1108465094f 0x3634232c09d0fea 0x131a2eac3f91112 0x14f404685310b8e) (w 0x11964448465098f 0x134c43885d508be 0x171c07384648b8f 0x119626988710516)) (q (w 0x1a3c03cc6c500f1 0x2ec31184c70d92 0x134c438828b08ca 0x1e635c8078898f) (w 0x129e2f38221094d 0x9d412084c71b19 0x119403c84a70442 0xbec04e87f50bce))) (q (q (w 0x1194428809d0fea 0x39c22f83f8813b 0x21c4145809d1112 0xaac4fa409d89a6) (w 0xfe628f808c81cf 0x2320f2c1e50119 0x1b14046445f8d86 0x131e29e808c88cb)) (q (w 0x23228fc5210119 0x15e404645218d96 0x77e0ef808c8a7b 0x23229fc53f0119) (w 0x14ec04645798d7e 0x1396272808c8a77 0x2322b1c5630119 0x15f4046457b8af6)))) (q (q (q (w 0x139e273808c8afb 0x232275c4eb0119 0x160404645838b06 0x1496292808c8b03) (w 0x2320f5c1eb0119 0x75c04641d983b2 0x7b60f6808c83af 0x2320f4c1e90119)) (q (w 0x1614046458f8b1e 0x16262c4808c8b0b 0x2322c5c58b0119 0x163404645878b0e) (w 0x15962b48564811b 0x149a276c56909d9 0x15a42a545278ad2 0x7c62b481f08a97))) (q (q (w 0x1e20f7c56903dd 0x26c45540798d8e 0x161b680048ad3 0x1ea22c6c1e71181) (w 0x66c61f45c786f2 0x1afe2ff89b88bab 0xb12361c26d1589 0xde402042c586de)) (q (w 0x4c61bc81308083 0x802362c03d1cbd 0x178c1234201842a 0x6160c28e3c848f) (w 0x19ca0bac68302e9 0x178e0548779063e 0x31c2365c4c70d25 0x27440787878752)))))) (q (q (q (q (q (w 0xea436547a98d8e 0x359c3d4849a8feb 0x27440783a90d8e 0xfe43af87ba8f53) (w 0xedc271475f8a46 0x2ec43d48851144a 0x23c3dd86b910a6 0x123424380930122)) (q (w 0x13fa047c895091e 0x8ea048c4cb0992 0x1a3c27d80938c46 0x143435c84c7090f) (w 0x23c07988810122 0x22543d488510ebe 0x132428a84fe811f 0xedc42b448d8996))) (q (q (w 0x262c54b80fb104e 0x1eec26584c90a0e 0x22043d48851091a 0x274407408f811e) (w 0x134c438408f811e 0x132c633408f811e 0x27604788810a22 0x1eec26380f3090d)) (q (w 0xa2c40785090a2a 0x21c404886b9011e 0x159a04ec881013a 0xb1e349857d058e) (w 0x1eec41385150a09 0xea4163837506ce 0x23c440828b101e 0xefc35442c7813a)))) (q (q (q (w 0x132c26683a3107a 0x121e047828b101e 0x225416388510d96 0x24204ecb55013a) (w 0x194435742c78a12 0x225434784c70b0a 0x2d5416386cb090e 0x1b1c3fa42c7898e)) (q (w 0x203c1638851090f 0x220404e808f0516 0x22042868090811f 0x3bc52e408f811e) (w 0x23c44840918462 0x69c3bc894a811f 0xdd40f5813f0b1e 0x126a04ec4e701e6))) (q (q (w 0x14ec2c7428b8556 0x123607988a2858f 0x2c11d82ab0c85 0xc34215448f889a) (w 0x19ec1a58eda8993 0x19ec1a585c28997 0xb16162890e8697 0x62601d81890215)) (q (w 0x282266c1ed0f1d 0x23c46e40a18406 0x141604788f289a7 0x28fa1eec08f07b9) (w 0x23c5844507811e 0x190e04786da8afb 0x2bd2328c08f0e71 0x23c37646db811e))))) (q (q (q (q (w 0x25604780948ddb 0x1bca377c08f0ddd 0x23c36f46f3811e 0x1ce6047873c8dbf) (w 0x1b62393c08f0e4d 0x23c36746d9811e 0x1cee047873a8d9f 0x2dfa39ec08f1239)) (q (w 0x23c595475f811e 0x1eee0478b968f53 0x2f0a0e6c08f0399 0x23c5e947f5811e) (w 0x209e0478c24901f 0x2f5241ec08f1885 0x23c62c4843811e 0x215e0478d3090a3))) (q (q (w 0x38b2438c08f18ad 0x23c54f4881811e 0x1c860478720910f 0x38c241fc08f107d) (w 0x23c6104889811e 0x72e04781ca9123 0xac221fc08f087d 0x23c2af42b1811e)) (q (w 0x54604781508abf 0x236a44ac08f1729 0x23c61c48ab811e 0x236e0478ea09183) (w 0x1cfa3c0c08f0f01 0x23c469473f811e 0x23760478eb691a7 0x9520abc08f02ad)))) (q (q (q (w 0x23c0274255811e 0x23ce0478c10809f 0x20a21ddc08f0775 0x23c3844829811e) (w 0x23de04788f68e13 0x2d20a4c08f0291 0x23c00940b5811e 0x23e05781cc8027)) (q (w 0x1942057cbc71009 0x2476221890f8e52 0xe2a49ec3a914b9 0x1d424a1c31d079e) (w 0x26c4703472f8e5e 0x256603c84930fce 0x262e0a580d502c9 0x21de26388770d1d))) (q (q (w 0x256434883a91039 0x256642f8b510c4e 0x14840f681d90bc5 0x3cc1ba813e8bc7) (w 0xc0e04c83029373 0x270607988a50685 0x188430b82051139 0x270e1558d4b13d6)) (q (w 0x19ca4e3c75d0c6d 0x1ac14a49cd8f32 0xe740f2842e93a7 0xbd417e850693ab) (w 0x91c46686f70436 0x2324f0c24b00ae 0x1ae436549e989d6 0x14e4367874493db))))))) (q (q (q (q (q (w 0x7640f680a88e8b 0x27c6069816293df 0x10021dec3bd17d9 0x234a200c31f008e) (w 0x120a6c14b029a 0x15924f9c78f03da 0x26443de41a38346 0x26461b9842b085a)) (q (w 0x27d611384410b45 0x10ba4fbcbe304f5 0x1de21f1c1d107c6 0xe6c3ca8cd10baa) (w 0x177c60a49fd86ce 0x225400d86d49403 0x237c52582c903f2 0xe24206840f11b2))) (q (q (w 0xf0c43841f9862e 0x1032164c35506a6 0x131c34743558782 0x21c62638a4c8713) (w 0x7e00f801d0665 0x16da504c21511a5 0x1a3a513c26b04be 0x186c5044a2d88ca)) (q (w 0x33ec2e84a098c3a 0x9744ca4a2f84be 0x28ce2b480a8932b 0x1f2251fc1ab0829) (w 0x29a52ec3b9144a 0x14fc3f340a7854e 0xe8c6388db4854f 0x29743f34a61916a)))) (q (q (q (w 0xee43e488e10a7e 0x20d42468a611096 0xee45124a5d90be 0x1f2445a88530fce) (w 0x212c39888b494c3 0x123442f8a5d14c2 0x12345294a5d906a 0xd44630812094a7)) (q (w 0x212c18e88a1020a 0xdcc75c80d30736 0x20d424687c914a6 0xdcc4238a5d061a) (w 0x8cc6a5484794ba 0xdcc1d48eb894a7 0x291e1d18a4694bb 0x4840698cdd0689))) (q (q (w 0x228452381050a2a 0x12343e481c5106a 0x2d7c45a8a5d10be 0x2722423c8b5108e) (w 0x123445480f91236 0x211e66e884706d2 0x22a407c8bfd0015 0xcd62e58334948f)) (q (w 0x1e622e5c4f313d5 0x31c47024a5d99f6 0x212a4d1c9a3075a 0x24641d28a6185a6) (w 0x268c40e8627115e 0x225c40e494f929e 0x51244bc94f00f2 0x1cb43b2494f9032))))) (q (q (q (w 0x41408086430a0e 0x87c06f89708ecb 0xdb412f8d109347 0x24ae290892a94c7) (w 0x48a532c65f0d1d 0x27ca047c121011e 0x148421549f38a42 0x27ce1b6830d13e6)) (q (w 0x2d2533c0790d1d 0x15545814a6f878a 0x14840f5843094eb 0x155453a8a909503) (w 0x117439689c69513 0x26cc354867f09fe 0x15ba396c5550a1a 0x128c3a240b7816e))) (q (w 0x1cb463481bd08ee 0x18c422b80870bae 0x2f342b785750482 0xd3c16b84ff0b7a) (w 0x19fc280810913b6 0x1a0469b8df50d52 0x1cb62aa850d1366 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(2,9445602263833748250784),(4,9445795941159391469737),(5,1327236),(9,314466088864870721826681200646),(11,163418362088262686699541340166),(12,81002014753200038746488848),(15,4630945797),(16,454903696485195781),(19,1026932878649893001),(22,125357748953229),(25,140200014946461),(27,15638241382),(32,7121267467952061620326),(33,13423403111),(34,1144045712696524903),(35,17114718310),(39,2089328376143321511229624991162374),(44,9740061028098951421956),(45,9740205143287027277828),(46,9740205152083120300036),(47,69218235057809073017856133),(49,1044945627757355141),(55,756688309946753156),(56,900803498022609028),(57,495233748711197223085636001940),(58,900812294652502148),(59,130857454583910),(60,17249050677),(64,130857454321766),(67,1071984267951915110),(70,9445732883617782431840),(71,15952520959934340604227994461585702918),(72,7121289988698977542277),(73,139104127361221),(74,1823983139865886726),(75,130855172620390),(78,5192871330118640387263108660535392),(79,819750800901554279),(80,783718705347731559),(82,11878801470),(83,1058449279075770524),(84,11678236816),(87,76471347312192464953442332),(90,2435262985793991778310),(91,3579091739248066568209),(92,140754468774045),(93,15638012006),(94,1026926279431553061),(98,92919605436553),(113,14499266955920822910980),(115,9445872505653202387046),(116,8449473580253670703168),(122,10805059625),(133,1338772741642229448518014897012740),(134,84023517550922875531362322),(135,10256777044239291965458),(137,10604445847),(138,12215107735),(150,837769594772398143),(152,58337423097463289532391577),(153,8006756223334684565657),(155,941305654609117216),(156,1153060607593291963),(158,1049464070926041191),(164,2576029446489474959060962893676548),(166,2150123604822501335320604474130436),(167,5719941592802364574673127533150226),(168,250083837167232510801697964038),(171,2576138394884965890809283632824326),(182,5132036480102766724720566021324981),(183,252568181017997329591599218704),(184,864790645331632192),(185,3984965150914137309189),(186,69822948196399),(189,128106594902118),(192,549474892626935839),(193,824254399589310608),(194,69822679621663),(196,163424406938735201178414628868),(198,77380587377129060662747289),(202,240186664045602386627245875222),(207,10403119255),(208,4685909880174327275545),(209,14966546529),(228,21103644608691702721583541324685246470),(229,29016618026720353885290502),(230,237703832053155936910962720774),(231,1031434828875374745),(233,1153060607593283648),(235,88521357598816),(236,106113677910112),(237,628942758044547122970399940771),(239,88521223381088),(241,9408744802284324855974),(242,106113677893728),(244,88520954880096),(245,106113677860960),(246,106113677795424),(247,5940563246247708852321),(248,7084274890716363227233),(249,17281708413190526589696146536373886992),(252,302077319260012413655057637382),(256,3726508045507269828643),(264,486445941138989091),(276,3837377684774920298501),(284,125356406538405),(285,15705120965),(286,1153052362195927216),(287,869298094726373530),(291,3800358072196287201305),(296,10846928735012546469922),(297,10847144907794660253730),(298,30829600855720030204313616),(300,869294245227552870),(302,96218610196582),(303,100616656707686),(304,7010591510958125113494),(305,100616522457190),(306,100617059360870),(307,819750800968704162),(308,128108473950310),(309,15637749862),(311,106114751668377),(318,1031424932129874068),(319,100617462030484),(321,247725469846380563),(323,824258248618221716),(325,16040689766),(327,103366375415961),(336,1153027620029792413),(339,1144035809843478556),(341,16040943718),(344,262472608100382516163746652166),(351,1139516821147558041),(354,1153027620096893081),(355,9445705857621770371168),(356,1338799982670544652240665023004681),(357,3579091737044815364113),(361,6778478645),(362,140203773485158),(369,131403519107230),(370,100067035119783),(371,1071986469458403503),(372,16980345020),(376,589316889170314816692704206903),(385,534850550051491080441796223129),(399,16040452198),(404,14462427510968596635652),(407,454892702174224403),(410,1031434826929193062),(412,139104060137629),(421,3837386676579804274711),(426,35737819283503),(427,55011733174674518505136152),(432,109962437927015),(433,7010591510957521100953),(445,1071984266945257574),(452,140754468831328),(456,139102986543297),(459,69217792399012145541701768),(477,2435262984144589889542),(478,53330676506655),(492,112713432015001),(493,1071967224515027046),(494,311979932621640291905047756806),(496,1058471817855279154),(497,77378373745328265163432093),(504,842274297670394025),(508,14564270176),(511,1031424932129742981),(512,8818408463377464803430),(513,1062975419899781222),(523,869299743591006356),(527,77680605177708426292412569),(529,869295343665283174),(531,140203102109798),(543,1338799982066081742430052236369926),(545,1459208065542299652),(546,1459221259950268420),(547,16949563710664164343975340509948329988),(548,1876169),(551,56631627382837),(552,15705350341),(557,179226167279687),(558,179227241021511),(559,141304358510688),(560,1638599),(561,140754602418278),(562,17249050720),(572,5608382211641445982232),(574,824258248953725061),(576,70126147119322284827148440),(579,139101174407264),(582,12148088985),(583,1044945627690377318),(585,29139809837081),(586,846777347407552660),(588,1941733),(589,1917132),(591,436900846807654432),(594,32945885226412326380421124),(595,9445872497398072647721),(597,486439892214480938),(598,80999800990782208260308996),(600,99517145055385),(601,3556974597),(602,1153052362061488304),(603,1044961022464073892),(605,869294244891959449),(607,36724304899071363174214820200782700689),(608,139103590449254),(609,8707854107422362206348),(610,855785096552366232),(611,16980353120),(612,9445602264933595545769),(613,3800421132487614685207),(614,869299743725199456),(615,1139510222869733529),(616,3468384250457588424743),(617,15287460736651202085764930530000896006),(618,1139516820744904867),(623,1513254010118275088),(624,1513262256791060496),(625,140204712640614),(626,14027432032),(627,14027399264),(629,14026940512),(630,941364485729419361),(642,21762362033678585266511876),(643,163424709612943488351884935172),(645,125906229436456),(647,4685909894469454659609),(652,3578997135614385790996),(655,14563876960),(656,17248559200),(658,119310501748832),(659,119310434631777),(669,14832738400),(670,122610379333728),(671,14832345184),(672,129757741351014),(674,139104060186812),(677,1135028615823720545),(684,4686022487209253994527),(687,1967557159286397832114633198157830),(688,12913288357382577635358),(689,140202699120736),(690,14966571105),(691,17047478430),(692,139648782508177),(693,454892702778204165),(700,17249067104),(701,122610379268192),(702,14622846728855224093293410681459212292),(703,626455090791652159997217251431),(704,141302076940384),(705,121510061940832),(706,9445732885817342951520),(707,8191345279406278180960),(708,9445732885817342558304),(709,9445732885816805687392),(710,7674714822310257369228),(711,9445723876418527690848),(717,14499618279578013556770),(723,6862873412388811972632),(726,55529028624425),(727,4685909892270431715350),(730,77380587377131809911677088),(731,129208186880102),(733,65288746528713412728389734),(739,7969862727489610219665),(740,855784545454309478),(741,129208187396317),(742,129205905178726),(743,94019519832167),(744,6789226070776260657254),(745,90716957892709),(746,101167351996575),(750,495452590638030889),(753,8560226105037402456160),(756,454903697760395272),(758,855785096552456294),(759,828762947690102886),(760,7121267468501817434214),(761,628931575259327735518048051302),(762,828762947690086502),(763,8449433037409784758374),(766,108863933456486),(768,1031433178601300070),(771,90067113599800497121017868),(795,1648378493627318318),(796,1648386740300103726),(797,855784546662424678),(800,824258248953741414),(801,1783450743219552262),(803,1062975419429871718),(805,129208187142246),(808,1783483732595408962),(810,138549739921470),(812,6752301057431114416230),(814,56631157776457),(817,8449455563656138006661),(844,1153060608667033787),(846,4686026994657910317094),(861,9408663729243017125990),(863,905329639316308121),(865,76471494881641461646311452),(866,163424407381515613989675089924),(868,140203303157862),(869,140754468438112),(870,14351864145614343290884),(871,1751958535203815490),(872,14499438098204019703812),(873,837725059920863261),(874,14647012050793696116740),(875,140199075274854),(876,1806001730732261442),(877,163424709428498565612926271492),(878,70126146975197199670255779),(879,1841997538375368710),(882,3252489),(883,12064494896574430781444),(886,1751925545827958790),(887,1765436344710070278),(888,7084401007450525270044),(889,1805968741356404742),(890,3219781),(891,468404600568045576),(892,10219793473103403728900),(893,3219805),(894,1153061704890245222),(896,9335119975917640220700),(897,38387232159456449800847398),(898,3350807),(899,3219739),(900,141574580498257781551788840026116446011396),(901,1144053409479491710),(902,869299193969369241),(903,423386749323190303),(905,3252519),(907,3350823),(908,3219755),(910,1148524020133863577),(911,905332389907341457),(912,158475367750253137817556353030),(913,69825498669118),(915,1769972933713297474),(916,3252549),(918,4685909891718998056977),(919,2875719),(920,1153060607593242805),(922,3579064696205866115094),(923,12819243169),(924,1837526928123854914),(925,32040076413534073833144348),(926,262470491963644309505084358662),(927,29017208385589903601303558),(931,10872717379),(934,59927746093088),(937,846776789799190556),(939,140754468773984),(943,14462819345579271913478),(944,38085258972452033805811718),(946,1159778958623154567292196497280771460402561028),(947,118759403888793),(948,109962035494984),(950,819752450236145826),(952,89070911914012),(954,106115691405456),(956,12953460894),(958,9445881489759424290969),(960,2109620689871344523598971118075908),(962,9408708775686396313753),(963,1153060608599924917),(965,140200551833744),(966,1139513522411446420),(967,106115691372688),(968,1026926272452141106),(970,9445602263833748349088),(971,6789226035035890851876),(972,11879653534),(974,9445602263833748250781),(975,9445602263834016809120),(976,12148088997),(978,9445872482560438100137),(980,14610393299268996825094),(989,163426825565241273669977767940),(990,106114751733918),(992,70125113998057619821215897),(994,42539210835692791584789666998217080984),(1004,360328107062009881),(1005,128656551936028),(1007,1031434826929086567),(1009,140754468700364),(1018,14610105065593773359110),(1019,572010483352526877),(1021,77378373754329416634441881),(1023,12148031637),(1031,215421515808933400127878594564),(1032,436884901942714397),(1034,1648386740300103743),(1036,106114550341785),(1043,188180789725234124029280960516),(1044,314463368781781092510665482246),(1046,15772459177),(1048,9408978994413086113975),(1054,1338770269389075937576639440928772),(1055,15089873537195483340806),(1057,163424709428498568361369796612),(1059,139650124816510),(1064,262473817026188621641226010630),(1065,140754468380829),(1067,119687235102965002542497798),(1069,125906699329684),(1073,1139511323186667673),(1075,101167217844377),(1077,70126146975193350909665413),(1080,17181941856),(1081,14647012061240264728582),(1083,1153061159563149408),(1085,105009870544925),(1088,14610114065644726231046),(1089,10604470301),(1090,106115020169369),(1091,158470228893074475671022075910),(1092,38385830035745321546653702),(1093,58337681405931764137042073),(1094,1153061704890040464),(1095,77378373745328265700442265),(1096,314473947251642101741538902022),(1097,106115490029721),(1098,14610114065644726198278),(1099,139654956556414),(1100,15637995622),(1102,13221798050),(1105,99517144965268),(1106,15369412773),(1107,869295345544495252),(1108,824258248953856148),(1109,180759195041015678651917811721),(1112,9445872482560169549981),(1113,139101174407321),(1115,9335110974768183320709),(1116,10201342041),(1117,9445602264933595422880),(1118,95042822782034037395177874478382499214066358543319046),(1119,436897548205482015),(1120,2576128490155725788161253572739078),(1121,633883637795520632512555835543),(1122,54429986775078),(1123,4058752127206357917737),(1124,9334908288042853114009),(1125,574459795310133832948575764582),(1126,3800358068347996520473),(1127,1153060608667033781),(1128,455617249233495442757501714565),(1129,262470491963644302907209203716),(1130,3691421716),(1131,139104060408001),(1132,3959857188),(1133,255035597656455968619560566788),(1134,2656623907530002735108),(1135,3959857172),(1136,53330676531225),(1137,55531981414441),(1138,8560118005452541993105),(1139,463904850171019305),(1140,6778429490),(1141,3557179433),(1142,4058752127205888016406),(1143,102816485245085),(1144,103366241058973),(1145,240186966424658276016449552390),(1146,9445602264932320272537),(1147,257520544789345295032733892632),(1148,101167217803417),(1149,7950944753412227528172554579869712),(1150,13423018073),(1151,10805059646),(1152,855784545856987238),(1153,436884902143983641),(1154,4058752127208773836841),(1155,140754468831429),(1156,1153060605781311675),(1157,35737349365785),(1158,4685909894469522219040),(1159,1463728159052103746),(1160,7416419876731041906841),(1161,9334908288042853114025),(1162,1153060605781303405),(1163,69823350890544),(1164,140754468438173),(1165,828762948092846232),(1166,32039854976034099578814468),(1167,69825297080375),(1168,77378373727311667630702736),(1169,9445804950007913652393),(1170,833265447134036008),(1171,7416419879478747119752),(1172,1049448671051579432),(1173,8781713156154108223584),(1174,990910678432129177),(1175,1153060607593291957),(1176,1139539913710575785),(1177,1157564200911634496),(1178,31133566426180300218638372),(1179,900819442619162696),(1180,105563988983872),(1181,1076460377708183655),(1182,9334921795542260678804),(1183,9445881513399528267878),(1184,833258850064269364),(1185,572024226845220890),(1186,125907571646628),(1187,98966919217204),(1188,7416419867933875028104),(1189,1153049062788432048),(1190,35738087579677),(1191,65289115531160426537713800),(1192,15369576612),(1193,139101174308966),(1194,846777897163497635),(1195,574473093789347045242559332484),(1196,76776124629423837822656537),(1197,8560158545546373832840),(1198,869295345141883030),(1199,828762948092846230),(1200,76471457992656913854545972),(1201,828762947555868816),(1202,633896635297553904786826084390),(1203,7010591510957722460310),(1204,129758144053350),(1205,9335119975917507018939),(1206,1148557009173881015),(1207,56631627382820),(1208,30240126828564),(1209,17114833130),(1210,8412580045369423429668),(1211,1148518521636069513),(1212,33551602663442038795665414),(1213,869295344739098761),(1214,76472712420805068958597280),(1215,140754468569276),(1216,1153061708111552695),(1217,1139539911294394470),(1218,1153060608398893261),(1219,69826370822199),(1220,140754468831325),(1221,3394466639534704762899),(1222,1153060605445750842),(1223,139100838412384),(1224,77378373754336014912364713),(1225,103366643630143),(1226,8560118008751278063718),(1227,633902376551498977442360238116),(1228,869297544769233046),(1229,8560118009301034098824),(1230,51081801748077405184385049),(1231,98962556788788),(1232,140754468479133),(1233,247727119315181573),(1234,1031445275444060308),(1235,3800484182882397790244),(1236,7416311779893550694536),(1237,6899911046515867852950),(1238,1148520721666203798),(1239,463926291318890537),(1240,140754468429981),(1241,572024229395619902),(1242,14905428604010761609250),(1243,140754468438187),(1244,7969862734087149789334),(1245,810717758425391156),(1246,9371810715761507786807),(1247,1139541010738348096),(1248,125906430894233),(1249,129208187396198),(1250,140754468700269),(1252,139648849444990),(1253,972878136974057625),(1254,9445804950007913455774),(1255,7121298999747529744544),(1256,70124745022643749386526856),(1257,70125113921492577663877265),(1258,77378373754335464418156640),(1259,92365487022120),(1260,69822948237334),(1261,69825297104947),(1262,571991241496346666),(1263,3837319124235667931153),(1264,257522660704736076456588943383),(1265,125355198283876),(1266,680100174488068169),(1267,59380540940324),(1268,9445732883614561083488),(1269,129208187396292),(1270,140204712624224),(1271,106114550341728),(1272,671053938610618380),(1273,869298094457823328),(1274,468429893161000965),(1275,35893375125102029574022451082675167268),(1276,140754468774108),(1277,127558718136453),(1278,1153027620029784245),(1279,163418362088262686699541282820),(1280,495452590436966473),(1281,869297544769216676),(1282,38386973837479376142655527),(1283,9445602264932320223377),(1284,269901457261869360499969277956),(1285,3800484172986323378212),(1286,3691397127),(1287,1143983578275848215),(1288,3959857193),(1289,12483518615),(1290,468400752277266437),(1291,855785096552456355),(1292,9445795925764081000593),(1293,3246955742287815188500),(1294,463926292795432998),(1295,35736879603737),(1296,8227684756621756071968),(1297,4381456084685895986375413943574564),(1298,35738288889881),(1299,129204898570342),(1300,125907840041101),(1301,53330676416541),(1302,139104060407904),(1303,828762948092624998),(1304,14966800539),(1305,1144009973669544089),(1306,103366442524825),(1307,4362412064),(1308,60480052568134),(1309,391847256133091353),(1310,454893802491289620),(1311,10805059632),(1312,3691421732),(1313,163424105334474099626738761732),(1314,869299193969451174),(1315,824258248953856152),(1316,855785096552505513),(1317,3556974611),(1318,17181941980),(1319,1031423831812808852),(1320,139646433173529),(1321,1058473471150301353),(1322,391848905669009433),(1323,30240126844950),(1324,8633932013241286017178),(1325,104465886789671),(1326,828762948629766310),(1327,102266795630628),(1328,1144016568390033461),(1329,869297544702009446),(1330,1153060608465928401),(1331,139104060407861),(1332,105007051849766),(1333,436899197540294726),(1334,32439150084116),(1335,4685770268035451887622),(1336,1630311),(1337,16040419490),(1338,4685909892270431543313),(1339,9445602264933326987424),(1340,16980418761),(1341,69825565515829),(1342,1026904281481256984),(1343,62870636635070971071570060),(1344,7121298997547969486944),(1345,3691421737),(1346,125355600289829),(1347,7121294495598011400220),(1348,314468205628861285081289113617),(1349,83019436851287),(1350,77378373745322217379725465),(1357,1031443075883933894),(1358,91813382119474),(1360,1026875694313054231),(1361,3579082731498989232197),(1362,2576128491667288936085706539925510),(1365,57181383196725),(1366,846777897163456645),(1368,391843407506751513),(1371,423386749323370521),(1372,2072813),(1373,495453140528439334),(1375,7084396500551558438976),(1377,10872717398),(1379,89070643478552),(1380,16912760964),(1383,34088551882774),(1384,55617303037778584380014728),(1385,67076987772963),(1386,172883715272957970601425144716768766377988),(1388,14647012061241271173124),(1390,109961364119641),(1393,106115154485405),(1394,35738087776304),(1395,8032096675049588280127517135863814),(1396,3557105699),(1398,69823350890528),(1399,32945885226422773955600390),(1400,32439284391977),(1401,572013781484757033),(1403,864726316518416407),(1404,2069038538899434124009431923605520),(1405,140754602672223),(1406,274853519650510837198803550251),(1408,4362584105),(1409,436900846807425041),(1411,463903199762612259),(1413,77075773301490041740353689),(1414,2576128492272046993798200480104454),(1415,463926291855884326),(1416,463926291654434857),(1418,2576128492272047016320048250077190),(1420,572010484828979259),(1421,128656552149046),(1423,101167352037528),(1424,486445941139456041),(1425,128656552132660),(1426,572010484829003835),(1427,4685909894469522038815),(1428,486445391383273513),(1430,3557105684),(1432,128656552230976),(1433,57430728336364073327468552),(1434,122601452789782),(1436,572010482949677085),(1437,1139531664890232896),(1439,69822948040727),(1441,572024229194113083),(1442,128656552034344),(1443,69825498406943),(1444,8187830322),(1446,69827175915551),(1448,141304223744064),(1449,35738087710761),(1452,797194311400996900),(1455,141304223744096),(1457,869298094457921684),(1458,1139514621720789020),(1459,48380659310599),(1461,102266796236867),(1462,3837251552646923583513),(1463,69823350923305),(1464,468400752277372933),(1465,53330676531229),(1466,549473243359518746),(1467,396364600662482969),(1468,16980484196),(1469,396351403905458196),(1470,869298094457921700),(1472,140754603065407),(1473,7010591510952688681047),(1474,1139541008322428956),(1475,1139541009933041716),(1477,139104127287360),(1478,468396903650959368),(1479,16913350860),(1480,32439284260889),(1481,35737819144217),(1484,1139541013557477416),(1485,12214222855),(1486,31433584114150981452881941),(1487,3246847647099859902472),(1489,463906499706937385),(1490,3579091737048036646929),(1491,1062977069368344687),(1494,69823350825001),(1495,2109588495269298967992738181750792),(1497,4685909893919765954589),(1498,486447590608248900),(1499,33551602663466231138893873),(1500,499956736397221924),(1501,14647012061240600272902),(1502,9445795944457926213807),(1503,67076786413587),(1504,58830852235305),(1506,67077659254834),(1508,572024230268117079),(1509,7121294495048188510236),(1510,18445188629502782599727253331441336326),(1511,391847256132993049),(1512,14499438109751106387972),(1515,1058448727910678691),(1518,29140413816857),(1519,3246811622151735681029),(1522,571992890495377430),(1523,15704875175),(1525,212947450041573385342862540804),(1527,53330676473887),(1528,869299194237894814),(1530,140754468774076),(1531,139103590424764),(1532,837769047835975738),(1534,824258248953847960),(1535,1044961021121700003),(1536,837769047366082618),(1538,463919145969852438),(1539,463918595274367001),(1540,7099155351487940967603626408411166),(1541,53330676416537),(1542,4685909894469522219088),(1543,101167217672229),(1545,77380587354567626782867488),(1547,896268008799526934),(1549,69826371108955),(1550,3837377670479926861830),(1551,65288783422201560281809029),(1553,4058752127208773902383),(1555,468403501526229000),(1557,1139541011544211496),(1558,139103859081404),(1562,454903148340125702),(1563,574464631308560197744541761685),(1565,1416241615949024695872086655212401595296907270),(1568,486445941139087396),(1570,110621361574202984026677284),(1572,2150175607069896720337866078683142),(1574,815244452360814616),(1575,454903698901245960),(1576,9335124483916388761769),(1578,982944339723124794798035222532),(1581,846777347407683732),(1582,55617007930405251917725829),(1583,391847256133115929),(1586,29140413898787),(1587,463922444571959369),(1588,436900846807162889),(1590,5350015188124945465374),(1592,140754468823228),(1593,6778445877),(1595,139103590326441),(1597,6789226070776797757576),(1599,8449514110450958409861),(1600,468429891147571236),(1601,1135007170178850857),(1602,3557007379),(1603,633897239908037660842060873760),(1604,59380608049205),(1607,819747494782476325),(1609,328789163828871193),(1610,69823350923296),(1611,7969822189595405746312),(1613,980477830959744093445263982598),(1614,140204713017564),(1616,65288746528717261757423752),(1618,22972247214591635689095172),(1619,1031427681110368419),(1620,9335124485565656342697),(1621,4685909893919766347805),(1623,55528894308372),(1624,6778429460),(1625,55528894210073),(1626,572024229194113079),(1627,38387453524891685003911241),(1629,70124486763723117422739619),(1635,139103926198300),(1637,53330676359193),(1643,117269383594356077916061712),(1644,1139515171880214682),(1645,842274297536028825),(1647,125907571744937),(1648,1135008823070081064),(1650,8449545644995675234437),(1651,572024229798092847),(1652,119988322805680797674160132),(1653,139102986444981),(1654,1148519072331587753),(1657,815240603197677592),(1658,684603773108674584),(1659,138550613188773),(1660,1153061708312830135),(1662,572010484896292934),(1663,729669461565677620),(1664,31435650374687562141933576),(1665,3579091737048036941841),(1666,3579082729848782200849),(1668,4501501009324950700091),(1672,869297544769233062),(1673,70125077104573321095487640),(1674,1153060608600219836),(1678,138554170384412),(1679,139653681873022),(1680,65288783480757152201777297),(1682,3579060193705750372372),(1683,15906676940),(1684,454903697760395289),(1686,1153060608197271733),(1689,15705284636),(1690,32439150026777),(1691,4161200135),(1692,1153060605445701684),(1693,3246955742287815188502),(1694,9371972910221762240575),(1695,3800484190580187258921),(1697,1153060605445718070),(1698,3246771085906261729288),(1699,1067482317055295675),(1700,833265997897244821),(1701,129208187396260),(1706,69827176415279),(1707,1031427680908894356),(1710,819754649326493750),(1713,31435650401717404431581201),(1714,69822948237350),(1715,140754468577468),(1717,869297544769232919),(1718,6899911046515465175184),(1719,101167217803285),(1720,1153060605714202688),(1721,1031430429688012966),(1722,8560230603689764896913),(1723,16980484300),(1724,30239120105491),(1726,69823350890537),(1727,12818325552),(1728,59380540940341),(1729,3800425643785031442457),(1730,59380540940329),(1731,56628808589347),(1732,15053110669932885622814),(1733,314456719652852702304954155014),(1734,16980459741),(1735,140754468831466),(1736,3579064702802667421704),(1738,1139539363417817152),(1739,819750800968704165),(1741,396351403905458184),(1742,9445872507302469804233),(1743,140204712960220),(1746,9445777922362365714577),(1747,140204712665245),(1748,1153060608197492941),(1751,6678464537692284977180),(1752,125357748199465),(1754,1144053409278304382),(1756,15571132580),(1757,57430765657765662059315344),(1758,1148520721598955670),(1759,140204712886460),(1760,1139539913710534820),(1766,495233748711255771530059260052),(1767,1148518521636069520),(1768,1031445275443667077),(1769,9740479889253112872969),(1770,9445804952208547651729),(1771,1153052362330144913),(1772,824251651682672790),(1774,139103590424757),(1776,12818325536),(1777,60480119693379),(1779,139103926198429),(1781,5354813653491273922465216791248900),(1786,69825498644547),(1787,572010483352559645),(1788,729669461565677654),(1789,35738288889873),(1793,797228950245154852),(1798,139104127189044),(1799,57177826205703),(1800,9335083936125505273920),(1801,59380608049219),(1802,6862999513178378346548),(1803,292768063793995808),(1804,53330676359197),(1806,9371648620262064660521),(1807,17181941948),(1810,118779397026608461018873860),(1811,35736879603729),(1812,69825498456095),(1817,1139516271458754624),(1818,423386749323436063),(1819,1026922973514604573),(1820,1139513522210029724),(1821,1135033012326801570),(1824,855784545856987286),(1827,14647039075689861029892),(1828,51682952798215),(1829,7379400247656378327068),(1830,57181517660167),(1831,125357748199527),(1834,10805772439),(1837,69825297129531),(1838,9334894775044813299860),(1840,257520848090868980952139595793),(1842,31435797948640151952490501),(1843,851279846650101800),(1844,623978908223101814945350164521),(1845,138550613131413),(1846,138542156292119),(1847,55616823408919120069165201),(1849,128658431582413),(1851,99517145063510),(1853,56524071293054690513903766),(1854,139100368961693),(1855,3837386691973973581859),(1856,1765480330611736622),(1857,396364600662204435),(1858,391847256401567769),(1859,55529297059881),(1860,140754468773981),(1861,69825498636310),(1864,15839568073),(1865,572010484828921881),(1866,572013784035156041),(1867,140754468815036),(1868,1139540462862295221),(1869,1139513522411446436),(1870,56221692011957276891422772),(1871,101553347939365898644881424),(1874,9445804936813304217769),(1875,1139541011544113180),(1877,69823149596707),(1878,16040419495),(1881,1135007166018084923),(1882,486445941139456005),(1886,1148520721666203814),(1888,4058562951831812956198),(1889,102266795630643),(1892,9297595892551985078292),(1894,30240126771225),(1896,9445777926760882086064),(1897,396364600192524310),(1900,869299193969549478),(1901,463924643527991334),(1903,855785096552423587),(1904,8449437544858776797320),(1905,8449437547608025669768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471449 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ac02c800104a5 0x1b8438a84a308ee 0x1bb404a816f1122 0x2f342eb856f0e5a) (w 0xb5c22b85bd010e 0x18c41a784ff0482 0x42408386810cfe 0x14044d986a913b6)) (q (w 0x15542868d371bea 0x1b1c4fc40019d26 0x1cb6118800a88ef 0x217467b8a031091) (w 0x20dc5fc893c8e8b 0x1eb2455c78d0fda 0x3e456387b509aa 0x22cc3f749c781e6))) (q (q (w 0x148c0a24a038f5a 0x266c49d4a8f80da 0x205a49dc66d00da 0x1ebc3f4880d039e) (w 0xe8c1d488369523 0x2a5615f88089527 0x1ecc1bb80f31155 0xd12455c8070fda)) (q (w 0x2a4c4e38a978f42 0x1ebc54a87e89533 0x2a5454c8a02952b 0x41e283cf1156) (w 0xe4c36389b69157 0x1b1c4844a03873e 0x280c3c84909873e 0x27e44168d949407)))) (q (q (q (w 0x280e501890900f2 0x1a6454acd671855 0x280c3f7839f0d8e 0x15cc74488449407) (w 0x10c43e881ab0da6 0xde418686c70ff6 0x280c3f687b3106e 0x22ac18a85550a1a)) (q (w 0x41e783c5076e 0xc34363818c8ff7 0x1fb43d988370fa2 0x19dc2dc8bc8831b) (w 0x1e45fa88588b73 0x15542dc84fe9157 0xd261a485008b73 0x92c2f085b90e06))) (q (q (w 0x155428687fb0e07 0x15542868ab70002 0x280e29c85728ff7 0x15542868a751cc1) (w 0x42868a049533 0x1c9c5e28156940b 0x221c65585351122 0x37d4236856f0aea)) (q (w 0x155427f85551c92 0x281413b827502de 0xf5c1e28a990ebe 0x392474987fb07aa) (w 0x14342aa80010692 0x86c37b86d0940b 0x15540b7427184e2 0x14d444846f787aa))))) (q (q (q (q (w 0x15bc2ba867d110e 0x9e4368846d03f6 0x41c1a6827116e2 0x1d7c37b850109fe) (w 0x37d41ea83d7078a 0x1bde2aa83491c92 0x437b84d11511 0x14342aa8e930ff6)) (q (w 0x18de302863689a3 0x21a268c4d11409 0x21e120834d182e 0x1bde160820d0549) (w 0x7ec304859b0e55 0x9cc27f867d08ba 0x1fec318869f010e 0x179c2eb80010692))) (q (q (w 0x31a453a84d10bd6 0x1bda043c50d0aaa 0x136c056856f0952 0x1cac38c8727093e) (w 0x13fc1a6845d04e6 0x2f24340867f0a02 0x155453a8c69010e 0x1fec00083d5079e)) (q (w 0x13442f5850d1bea 0x143426885eb02de 0x1fec00083d50aaa 0x2b605b8572810f) (w 0x1fb441b86c70991 0x1ed41b987ac816f 0x26fc2a0416f924a 0x2fdc54241fb90b2)))) (q (q (q (w 0x281c465445d873e 0xde4363830d11ea 0x10bc0d58c128993 0x1eb41cf86c7061a) (w 0x201a268c7b50f66 0x1324549820b1482 0xde415f80b704d6 0x1fec749808709a2)) (q (w 0x41db83c5079e 0x7ea05bc50d0aaa 0x202419588e90416 0x23a445541fb9526) (w 0x132455f88088993 0xd2426880b703f6 0xf3c3fd8e93010e 0x155400083b7078a))) (q (q (w 0x65c3cf40b78a1a 0x249466c8cdb02aa 0x5563f786c7073e 0x5543f4845d0655) (w 0x134405b87ef0fda 0x143474980870692 0xf3c1e283b70aaa 0x2e1c2a240878002)) (q (w 0x55625e849a816f 0x42aa850d0e05 0x7ee1828818832f 0x1f1a182c0871035) (w 0x2f2c41b445d956e 0x13241cd86f08993 0x13461ba888a8993 0xe540a9877908ba)))))) (q (q (q (q (q (w 0x143442e88490fca 0x132404383b70aaa 0x132600083cf078a 0x34c07985190f8d) (w 0xf143a288010682 0x13240438001079e 0xf141cd885c89b7 0xf3c42480870002)) (q (w 0x34ea2a0c0870002 0x1f1c40081050372 0x143442e837506e6 0x13240438001078a) (w 0x15142a084da8a8b 0x3cc69287c689b7 0xb2c57c454181a6 0x1f1c4008105032e))) (q (q (w 0x15041a0837506e6 0x143442e88490736 0xf5c1e783c50aaa 0x136c043800107aa) (w 0x132418242cb860a 0x155422e42cb8596 0x13fa22ec50d010e 0xde44e744c988ae)) (q (w 0x150610c880089b7 0xc541db832b09b6 0xf1442e845d0596 0xa4a2a2c0870002) (w 0xc241bc826b04ba 0x16ba2a0c20b0a82 0x21f422c8edb069a 0x16e440083791222)))) (q (q (q (w 0x82c1848541032e 0xc5428688190656 0xf1442e845d0596 0x21f20cbc0870002) (w 0x20043218945174a 0x86410986d5115a 0x364070820b11d2 0xe74196832b0fca)) (q (w 0x217442481970a8a 0xf5c1e783c50aaa 0x21c436800107aa 0xd1c18a850d1736) (w 0x2e1453340018596 0x65e31687da810f 0x4e609c8a110fa1 0x1a4a22ec4e70cd5))) (q (q (w 0x1f822a0c4c70d8e 0x1b1c09c45458b5a 0x131c0434139898e 0x42a287e50b3a) (w 0x4243b781ca8a8b 0x43e983c517ca 0xa4c2fd87e08b37 0x904195820b05a6)) (q (w 0xde4186818d1aca 0x45c2cd8407057e 0x1f942a287cb062a 0x36bc077893c831b) (w 0x15163e584d50ee2 0x6940398525027d 0x3cc3c6833d080a 0x10cc170854504da))))) (q (q (q (q (w 0xdd40f586c7085a 0x434d83470752 0x1ce0c687cd0fca 0x1f4a170c4c709f5) (w 0x60219ec0731afa 0x1f440e58683063a 0x1dbc11581819d36 0x1dbc0c041cb878a)) (q (w 0x72c6d783c5022e 0x1f4c19e87cb06ee 0x6343e687e500e6 0x1a4a039c001022e) (w 0xe8c00084c708ca 0x1eac08289d90fa2 0x17e4240418180e6 0x6060c087e4831b))) (q (q (w 0x392c4a288e90fc1 0x1f2c10583150a06 0x35c368871104a6 0x23c06f87d503ee) (w 0xf5c1ea876f17ca 0x6043e68acf14ae 0x1cc3d581050a2a 0x4e43f2408f8002)) (q (w 0x4145f287d3011e 0x1f3403987ab0002 0x148445d40738302 0xc54039832a811f) (w 0x162a039c1810f9a 0x35e3ba84eb0ace 0x794186808f07c6 0x10ba047c53f0a42)))) (q (q (q (w 0x14fc0f283e301ae 0x35240bc40d78a42 0x79406b877902a6 0x23c29082a10a7e) (w 0x35e273858e811f 0x1b54440413987f2 0x72e226800a8303 0x94e17f82f70c85)) (q (w 0x215a150c1e90151 0xef410986d504a6 0x29c42fb433d91b2 0x2a20e7c06d039e) (w 0xf5e0f483bd83ae 0x1a5a1f1cafb0a01 0x2dec1ee4481898e 0x4c403389208a8b))) (q (q (w 0x1022cdc3710522 0x3c456440418be2 0x227c602887c8b73 0x3a544e445f181f6) (w 0x39022fbcac30ed2 0x3c42fb4609883a 0x182436385f08c5b 0x17c629180410a12)) (q (w 0x4ec53f80290bed 0xa6c12b83590cce 0x1e143c780670522 0x4cc1b8830d09b6) (w 0x147c29185f10082 0x4ce74a85208053 0x4ce09986c710f9 0xdc420f897b0521))))))) (q (q (q (q (q (q (w 0x171c0c1813e883f 0x2b0a26dc81906e2 0x3c400545f181e2 0x96c01484db04ae) (w 0x14446024029883e 0x136e014877c883f 0x102098c1fb0261 0x2a20fdc4db0bee)) (q (w 0x17de0888359140e 0x18b40fd80610276 0x1041b8825b04ae 0x7ee014813109b6) (w 0x166c3de841906c5 0xa4098800506e2 0x96c01485f6800b 0x7ec00244db800a))) (q (q (w 0x7ec036894883f7 0x7ee26d813106e2 0xdc403382851241 0x1600281310052) (w 0x147a014c5fb102d 0xdc4002814303f6 0x4ea002c13109b6 0x4c61b8895d1032)) (q (w 0x5220fdc02f0ed1 0xd741db878f0156 0x21f436389a10fae 0x21fc4308789001a) (w 0x344441d83170e3a 0xa16002828106e2 0xcc226dcb190a3d 0x1e3c26d85c701a6)))) (q (q (q (w 0xa143b48a17076e 0xdc4688883b062e 0x21d400282810416 0xa16406871d10fe) (w 0xa1226dc0050456 0x1426d87690462 0x7ac28f8144850b 0xafc53d884089b7)) (q (w 0x3a5444d8591113e 0x166e0208005046a 0x166c4508c050081 0x166e28b80fb0e3a) (w 0x166c4098e951039 0xbc098871d09b6 0xa1400283710462 0x3a5402042318082))) (q (q (w 0x171e25f858e8b37 0x2a04290878f09d6 0x7ac002828d06e2 0x14844f4878e8bef) (w 0x32842b381eb1502 0xdc42cd81eb0a3e 0xa3634d8005051a 0x190a2cdc51f0bed)) (q (w 0x186c56a86d5174a 0x279c11480d9087a 0x5d459c833112de 0xc5c341859b0a2e) (w 0x1b1c45888410fba 0x226c2c8889f057e 0x39dc40981f5045a 0xa343c988651586))))) (q (q (q (q (w 0xa142eb80050416 0x3442142c2310082 0xa36002828106e2 0x207414688d91095) (w 0x14105822b0e3a 0xa3438e89c8851b 0x8c62ff8231050a 0x328400587bd1335)) (q (w 0x20641b8852300c6 0xa160208a7112b6 0x1ef4146c3e906c5 0x141b882031336) (w 0x107c099887e857f 0x4cc363889e8267 0xa641ac8a070e3a 0x3ec08887bd0152))) (q (q (w 0xa14005802f0262 0x256c002804106e2 0x164bd8231057e 0xdc412b8a5d0db9) (w 0x10403087688083 0x3c451f813a8263 0x21ac17987990222 0x21e402081310ed2)) (q (w 0x175c2ef85d9109e 0x1f5a099c00506e2 0xc1c515811118ba 0x1da443582f30f32) (w 0x1442783710082 0xcac57789e68463 0x1e241128cb11556 0x8c415fc879050b)))) (q (q (q (w 0x10ec17042318266 0x21e44b7851f10fa 0xa4c14c820b0262 0xdc43cc80a904b6) (w 0x147c09f42e18462 0x8c4170811103ae 0x1e44b242e186e2 0x16444f3861910fa)) (q (w 0x1da4120823510f2 0xa6c4cd82990416 0xafa183c067061e 0x7ea098c1330262) (w 0x50a0fdc29b1336 0x1e6408881d70a3e 0xb84118813103f6 0x4c60998371060e))) (q (q (w 0x7ee12b822b052d 0x1da4077c0ef08f9 0x23e2118c37103f6 0x8c403087690456) (w 0x4c61b88131101a 0x24dc07983710685 0x24a409982848463 0x8c4406813104da)) (q (w 0x2c2c1878dce8263 0x13dc27881448463 0x2dd2142c6130b62 0x2a214bc683077e) (w 0x1b1215fc9ab07e6 0x96c15042e185ae 0x2b0c0308291028a 0x147c1b887990462)))))) (q (q (q (q (q (w 0xc1e03c889e8543 0x9042e0863119f2 0x19ec18b88411d7a 0x193464e433186e2) (w 0x15cc18385310d62 0x227c14d83dd0326 0x6fc5b982f3059a 0x2ac1508a2b0a2e)) (q (w 0x26b41fa8dcf0222 0x1a6c1b883470706 0xa82183c9770f26 0x21943c98099067a) (w 0xc1c42080d901c2 0xcb4069832b0416 0x4cc19881311b9e 0x2b0c2f88c1e8263))) (q (q (w 0x237c15f88408267 0x50c09f806701a6 0x259c1db840f0356 0xfc2099c3710266) (w 0x56c46f42a186e2 0x2a214bcc95052e 0xdc40a282a100ce 0x88c6738180857f)) (q (w 0xcb419986790636 0x7d40d582bf01a6 0x226c2fd86dc8303 0xbfc17b83c902a2) (w 0x60420a840f05e6 0x2104432879306e2 0xfc40544181852e 0x17c403081450ad2)))) (q (q (q (w 0x4cc08881811586 0x228414b884106e2 0x15a42ea8dba8267 0x4ea0c0c371135a) (w 0x259c2f88181018a 0x3161b88b73076e 0x31740548e7b1585 0xdc44d580ed1cde)) (q (w 0x60406287dc8303 0x6060028855018b 0x50409f80670779 0xdc44d581810a3e) (w 0x50c062851e8303 0xfcc05480670ad2 0x26ac0c085f112ce 0x1442a8371135a))) (q (q (w 0x140998854818b 0x95c3ee8ebd0ba2 0x3b4097812b1026 0x4441b880f30be2) (w 0x4cc2fe412f818a 0x1442a806d08c2 0x60409985ba8303 0x21020c0c00510aa)) (q (w 0x604069812f11be 0x60617f8150825f 0x10545b98e29078e 0x1e4c097851f037e) (w 0x1442a88a110ca 0x2b0c2fd886a825f 0xbcc0628135072e 0x147c14b8a2b1082))))) (q (q (q (q (w 0x73c23086010266 0x22841b8812f1136 0xd0a062c00510aa 0x31440980f31cee) (w 0x133c44f40c586e2 0x26c2097c0c50fba 0x210444f813380f2 0x204c43287931b16)) (q (w 0x21544508117025e 0x31606287dd000a 0x373c6fc845300bd 0xdc41fa8a171586) (w 0x31c672412f818a 0x4bc3ee813118fe 0x29c456180ef1026 0xfd46e78901142e))) (q (q (w 0x314002885506e2 0x17c09887dc818f 0x1442a85f108a6 0x204c2308601018a) (w 0xdc4468405f81de 0x31402f8dce81df 0x30c142405f9586 0x33b41048291055a)) (q (w 0x95c11689771b9e 0x31c062837100be 0x30e46c881280bf 0x97a02fc1cf00bd) (w 0x373c0f1871f14e2 0x1aea063c0c506e2 0x4be0628dcf0132 0x32c40f1ca430655)))) (q (q (q (w 0x21943c981170262 0x226c062800510aa 0x39dc409828580be 0x343cc829b0416) (w 0x266033809906e2 0x19c1b8830f1335 0x2b0a156c0c51b9e 0x3146e782ad0132)) (q (w 0x3ba04cc0c7025e 0x2b0c3ee80350106 0x17c445488130262 0x96c12b82890502) (w 0x20e062800510aa 0x204c063c2250509 0x9ac2ff800d08fa 0x3be04c805f1136))) (q (q (w 0x82c73b80c31081 0xdc406282311d7a 0x2b0c2f880ee825f 0x9ac2ff8083025e) (w 0x2660e580838132 0x226a077c4eb0191 0x204a02fc05f018e 0x97c04c805f08fa)) (q (w 0x20c0058031001a 0x25dc44e8c7a8063 0x20c06283710062 0x82c73b80c28063) (w 0x25dc75e884118f6 0x3141b8803104ae 0x1f3467f8e6e8063 0x19c0f4814280bf)))))))) (q (q (q (q (q (q (q (w 0xc474e881c8107 0xfcc519813a8133 0x251c04c806101e2 0x376412b825b06e2) (w 0xe1c33c838c8133 0x19ec33b838a8187 0x166476d40c59db6 0x107c062814b0312)) (q (w 0x3c40a08523101a 0x45c1a38947001a 0x9041db880b0062 0x19c4d6880704be) (w 0x95c04c878b00be 0xd202fc3711bb2 0x390201ac453046a 0x301435d405f80be))) (q (q (w 0x17c08880fb101a 0x2662ff80310a1a 0x120c4a382571ae9 0x19c1b8852300c6) (w 0x904187829880c7 0x29c4031880d143a 0x19c40b803106e2 0x26402f81110d76)) (q (w 0x1e6414c40639b9e 0x17a04cc25b06e2 0x20742aa850d1516 0x1802031c03100c6) (w 0x73c230880d083e 0xc402f80fb00c6 0x18e12b894680bf 0x16740148041128d)))) (q (q (q (w 0x14fc0f480888053 0x37440a280350a76 0xa4030851f01e2 0x30b2014c05f06e2) (w 0x131c01ac3f1075e 0x7a405480991036 0xdc464b814503be 0x22602f851f000a)) (q (w 0x11541d784b90d2d 0x1426384fb0542 0x206c030806d0a3e 0x186044802900be) (w 0xb40bb82a11425 0x77c29f813f09f6 0x184036851f06e2 0x186044805f0052))) (q (q (w 0x2a408881d7027d 0xdc4044806700c2 0x1ce2030c05f0a3e 0x18cc21e82510e2e) (w 0x2c3c2df84730c6a 0x11642888c670ab6 0x17d440e85910bb6 0x19c095880d1b9e)) (q (w 0xd1c136804900da 0x205c405803106e2 0x3c44a381f50052 0x258c0a1402980c2) (w 0x17c28f83710106 0x1401a40838052 0x2a404c881b098e 0x184041811101da))))) (q (q (q (q (w 0xa602f802906e2 0x171c2c386ab0acd 0x13ac28f830f097e 0x4440948029142e) (w 0x3c407689470106 0xa602f837100c2 0x66c6e68523027d 0xdac08880f306be)) (q (w 0x17e2b481f0806b 0x13ec030c43b12dd 0x22610587968107 0xd0c11788af0bce) (w 0x13ea04cc36b01e6 0x31628f84c7113a 0x4a617d80c79456 0x26445a88630fce))) (q (q (w 0xdac40180f30686 0x3cc06383428133 0x9d2063c2fb06d6 0x9041ff88ad0bce) (w 0x101c1d98ebd0016 0xd0c1058a350066 0x4ae17d836b01e6 0x9cc00585eb1ba5)) (q (w 0x1b941ae824104ea 0x6d45808857076e 0x1dbc3e88415038e 0x4ac1d180c5018e) (w 0x82c51a8033022e 0xbec1b580f30686 0x25e23080968067 0x35fc76f40c78176)))) (q (q (q (w 0xd0c17d80330257 0x1f42019c36b01e6 0xd7a097cae51456 0x27bc21841319caa) (w 0x6a42b241438a42 0x339c34e86a88297 0x62631a8249078e 0xfe423284e70b09)) (q (w 0x7a62a68555098e 0x131c1fc81cb09f5 0x3cc48d87fe8397 0x8c61b487a10686) (w 0x9ce50e82e11401 0xc6418d801f0949 0x7e1958c811882 0x292c362831918c9))) (q (q (w 0x67c0518a588503 0x20b422842858226 0x942144c5fb0b52 0xa862df85c305ae) (w 0x18e416c82cf0819 0x90455d825e855b 0xb863608980857f 0x4e2183c25f1489)) (q (w 0x44c4ae433183d6 0x1de21acc1430146 0x230c21541d983b2 0x10b40ec842a86c7) (w 0xea45b141d98a42 0xe362f58b6c870f 0x24121cbc75f0f75 0xc8414143bd8bc2)))))) (q (q (q (q (q (w 0x4400d82768507 0x79c18880c88037 0xc8603c89f883cf 0x23a1f9c54d0cb9) (w 0x14c283408f873a 0xddc547404d809a 0x54093445581e6 0x2f12252c443003a)) (q (w 0x1b441cb44bf8c16 0x133e29384fa872f 0x159435a44f18876 0x253a27bc0a307da) (w 0x1a61ba80f300d2 0xd4a2b4cbdf0af9 0xcfa1a4cbcf0692 0x9743e0457d8f42))) (q (q (w 0x1ac41f7856484bb 0x1b1c48c459b8d5e 0x1b1c4d045bb9c66 0xc1618288128b8f) (w 0xc5c2a383210f21 0xeb440483a5106e 0x1e41c445d18756 0x16ee2e885ba8bab)) (q (w 0x25f22e8c3051009 0x36143f445f1876e 0x98672a82608beb 0x24e22fbc0791011) (w 0xc43fc4609889a 0x209400088748c5b 0x1a7611888208ccf 0x95c0fd86690521)))) (q (q (q (w 0x25d430e891c83f7 0x36145e0851917be 0x1240fd87ef017a 0x6e42ce884d024e) (w 0x6e45d985d90a36 0x7ee2f787b50a36 0x2084148c00110a9 0x24e45a8846503f6)) (q (w 0xcdc07980f902e2 0x1e440487d301a6 0x22a405e41718b76 0xf6c04b41fb8416) (w 0x5413b433784c6 0x1fbc19285bd194a 0x8c433e8c6709fe 0x16444ba89e70c3a))) (q (q (w 0x1e0c5e48631066e 0xa4441086830b3a 0x2154286855503ea 0x17642f987ee87b7) (w 0x20840fd83db0bce 0x16921edc59d0522 0x17ce2ce89750c6e 0x13ec293836b1705)) (q (w 0x1b7c3b185f30876 0x14343c1884f174a 0x2a6440745f390aa 0x140456987ef001a) (w 0x148c118800b0f6a 0x1434341884d09f6 0xedc2f986090aaa 0x2d1c4d98bc91aaa))))) (q (q (q (q (w 0x208434188550aaa 0x8c43f745f38522 0x7ec1ed85f30bce 0x119435c82911042) (w 0x16742dd87d316a2 0x202454983a302e2 0x213a0b8c68b00f2 0x215423086471d2a)) (q (w 0xb2c42a41fb9d22 0x2d4423281fb1042 0x21642fb8689064e 0x3754276417182e2) (w 0x2904452880883f7 0xb2e48385b10416 0x1a3a1edc6270d16 0xf6e31383db02e2))) (q (q (w 0x1a0c1c58eab0299 0x24fc3de866c8be7 0x118e231804704d6 0x1d843ad85530e4d) (w 0x16fc16b8b0d0c72 0x17de2c88e4d161e 0x5ac29780cd1411 0x168c11382bb02ce)) (q (w 0x179472685f708d2 0xaee30e861b0b22 0x10440c986a10ec1 0x2c3c2d182d7056e) (w 0xaec21b84351bc6 0x39340df85770ae6 0x1794682861b0b22 0x39f43ea42bb8a2e)))) (q (q (q (w 0x202c105886d0576 0x164421a85a3044a 0xefc41c42bb8bca 0x327474c8411108e) (w 0x202c15d85310ada 0x87411282b70fe2 0x10d443685a308e2 0x179428b8591086e)) (q (w 0x1d342d142bb8c32 0x15b62c885e50b3e 0x1faa304c2d91845 0x214a057c833015e) (w 0x1ebc3d586378d72 0x22a2323c7c70f92 0x19a63d787ab01ee 0x1bbc344c6090819))) (q (q (w 0x1aae0e381b51c9a 0x1b0a334c0310cd1 0x20ac4098ae5075a 0x23bc57288488d77) (w 0x1aee35d881b1066 0x3cc1bb878d025d 0x1aec3f287cd0f9e 0x1ec448b8646825f)) (q (w 0x4be3fc8669025e 0x1c9c097845914d5 0x15b40df81c50d56 0xadc30d861d0576) (w 0x167c105821d044a 0x16442f285170b46 0x104468288c08577 0x1d2c41f86390a72))))))) (q (q (q (q (q (q (w 0x1c9c36c87390eb6 0x10540e388268823 0x344281456d917e 0x8542b686c5097e) (w 0x186c30689e70582 0x10f421a8e4d0822 0xb5c53582bb0882 0x28742c884590b7e)) (q (w 0x19722b6c5e50a2e 0x254323c5030322 0xb5c72682a10e2a 0x12fa334c4590b7e) (w 0xac437786ab97a2 0x29ac7268669117e 0x145c22c85bf05ae 0x1d2c41f8a028d77))) (q (q (w 0x186c36c87391892 0xbfc35d81f713ce 0x10f421a8e4d0ada 0xb5c53582bb0882) (w 0x28742c884590b7e 0x18e22b6c5e50a2e 0x1b0e393875b19fa 0x10d43618bc10ad9)) (q (w 0xb5c53582bb087a 0x28742c884590b7e 0x1cf22b6c5e50a2e 0xbfc31c8539164e) (w 0x1b64208875b0e96 0x64c20744118e4e 0xa8423485750d87 0x1bc628b81b517de)))) (q (q (q (w 0x1bc42b08d030ddd 0x145c72687110e9e 0x11a435582a08de3 0x1d5438985610ade) (w 0x10d431986df0c86 0x15ca355cd051c9a 0x14e435581b50d86 0x279c10a86f10df6)) (q (w 0x1044319856d0882 0x393415d8435087a 0x186c28b85e50b22 0x10f42c88e4d0822) (w 0x179428b82bb086a 0x6d40e386ee8823 0x15d423482a08d57 0x15d2361c1930786))) (q (q (w 0x341426e86f18a52 0x1d743d486388def 0x19f40fe8b0e8e07 0x15cc2ba852b08d2) (w 0x145c2c885530d86 0x7f415045538bca 0x15d4234867d161e 0x1d84350869f078a)) (q (w 0x393438187130aa6 0x179437b84910b22 0xaec20785538a2e 0xaf40ff867c8d3f) (w 0x4ba0ffc5910c0e 0xefc0ff820b044a 0x154434086a70812 0x1aac3b088270e32))))) (q (q (q (q (w 0x1a7c0da81c7038a 0x164472684110922 0xaec21e856d0882 0x2dbc30341ff8bca) (w 0x1aac3b088270e32 0x11bc2fb8575036a 0x17a42de824500aa 0x8745e082fb04ea)) (q (w 0x179428b8e4d03fe 0x110421e84350b22 0x154460d41ff8576 0x14b4295856e8823) (w 0x7f45e882508b7b 0x6d441f8d888bd3 0x19fc29c85770ade 0x16f637d85bd0e4e))) (q (q (w 0x170422085e90cf9 0x11a42de846b189e 0x10f42b681ff0b7e 0x164472682bb086a) (w 0x4ba2fbc5170bca 0x279c157820b1b22 0x4be2c8861b0c1e 0x190a157c6f10aed)) (q (w 0x1ce415781b5038e 0x1b4418d80d1025e 0x1c4c38b867d03fa 0x10d472685bd0bee) (w 0x17042b68441087a 0x16fc2358c4f08d2 0x145c15d859103fe 0xbfc377412f8bca)))) (q (q (q (w 0x944355841517de 0x1b6430d89e7042a 0x15dc15785390e96 0x313c09787110d56) (w 0x16fc2e0846908d6 0x179428b8e4d03fe 0xaec21e84350b22 0xbdc2c88688825f)) (q (w 0x2012097c5e5025e 0x2be3d880af06ee 0x207a0dac4690b7d 0x7f63f587b112c2) (w 0x15820ffca2b025d 0x11a434f85750d42 0xaec5878a1d0b82 0x1d5409781bf146e))) (q (q (w 0x7fc17f82f70dbe 0x16442f285171c9a 0x11a425f85be8adb 0x1aec1e285610aea) (w 0x186c4f3821504a2 0x1b7c3aa843d0e7a 0x6fc51b856d0bd2 0x190c38986ef025e)) (q (w 0x11040ff82f705fe 0x145c72682bb086a 0x6d22b6c5910bca 0x145c2c882af0aa6) (w 0x12fc39341b58bca 0x1b140b18711019e 0x33e10a82b504a2 0x186c393875b1029)))))) (q (q (q (q (q (w 0x2c3c2df80cf13ce 0x64c0c5857508d2 0x6d42b68e2917de 0x110421e84350b22) (w 0x179428b8a370576 0x7fc17b812f037e 0x6d60fe8832819f 0x28742e086330ac1)) (q (w 0x186c4f3821504a2 0x1c4c36f87550e7a 0x16442f28e4d0c86 0x4bc0678b7283fb) (w 0x4be2f289f4819f 0x7fe30d861d0e4d 0xaee3fc80310f7d 0x31cc1e288471039))) (q (q (w 0x31cc3b3881288d3 0xaec3df882b0a3e 0xe8c2bf42bb8ff2 0x227c31583888aa7) (w 0x15e4358863d0936 0x15fe1d186ca8adb 0x15b61db80cf0ad9 0x15fc3ee88291025)) (q (w 0x227c42084651362 0x21942b688a1077e 0x28dc20782bb0a3a 0x33c2c885e51c9a) (w 0xc6c18c82728577 0x206c1128a410656 0x103a139c59110da 0x16442df86311702)))) (q (q (q (w 0x15e415d85e508b2 0x1fa4067840f08d2 0x131c5164469946e 0x279c30c82730adb) (w 0x105417f8669042a 0x4bc50e80cf08d2 0x28dc2f285110b22 0xbfc33442738576)) (q (w 0x290419584150632 0x287428885e5044a 0x11a62c882bb146e 0x211c2bfc6a118cd) (w 0x119c336813d0d62 0x16f61db86310a22 0x15e4232857f1169 0x16744f386190b7a))) (q (q (w 0x164422c85bf019e 0x11a413982bb0a22 0x179420a82f3081e 0x11a410a866888d3) (w 0x14442f2841505fe 0x164415d8a37143a 0x16442f285a28577 0x1d6c2ae81fe88d3)) (q (w 0x319c55282ad0ec2 0x39342df89e70c36 0x116428885910bca 0x11a421e843505ee) (w 0x16407f8502855b 0x16601c86e50daa 0x144402c8ae718cd 0xe421e843508b2))))) (q (q (q (q (w 0x12fc26585028073 0x19a422c85bf0072 0x17942c88511143a 0x64471287408073) (w 0x1cfc32e84e10326 0x10f4334803908ea 0x287422c8511086a 0x167c2c885e51c9a)) (q (w 0xab41138215056e 0x16442f282fb05ee 0x191c39f4039819e 0x39342cf84710c3a) (w 0x116428885910bca 0x16442df82d7019e 0x277c50e84590bca 0x16622c85110bca))) (q (q (w 0x64633e852d18cd 0x216445685c70fc1 0x11a636387a4855b 0x207444b8d350fcd) (w 0x1442387c91096 0x12fe234836d1062 0x1f72265cd351c6d 0x2ab43b844e180e6)) (q (w 0xb4c3e6452d9b5e 0x2554296455d96ca 0x1b1c216452d84da 0x15fe1d4837503d6) (w 0x16f60568d551875 0xe221c8c5430721 0x2b437745c79c1a 0x145440940ad9aaa)))) (q (q (q (w 0xc741e789dc8bd3 0x205c2f2880c8bef 0x183e0c3870e8c0f 0x27a323c5571c69) (w 0x26c060809f9336 0x12d4334c4ed1aea 0x5544d2467f8ce6 0x130622884c08d13)) (q (w 0x201234fc5431939 0x11942e346bb8052 0xf6459146c39036 0x1b1670c87ac87b3) (w 0x19d22b6c6190ad9 0x14c409bc2f3026e 0x1ebc03c8321082a 0x6fc31385fb18ee))) (q (q (w 0xe8c0c087ae8db3 0x103c1e383bf0f66 0x1dac3db84151c52 0x1a2c6434181837e) (w 0x6043e4468b8a62 0x180419a84608303 0x22e4263433584be 0x1b9610e896e8c03)) (q (w 0xefc47f813911f9 0x1f1c23287310f66 0x18063e386011172 0x1f0c2b6c56d1b01) (w 0x1ebc45c84c70642 0x11e623c87c70c02 0x27e2300c46510e1 0xa5c6c546f188ca))))))))) (q (q (q (q (q (q (q (q (w 0x1bde739849a852f 0x1f1a37dc6010f8d 0x29c67947039572 0x1c3e36286fa814f) (w 0x29c3878c5b06ad 0x3a6419c8d8d0f56 0x1c0c3e383a30df6 0x1a4c4b58690814f)) (q (w 0x60436c87c28673 0x2dcc3d683b70672 0x1e44d887ab1112 0x1dac3db80a70f5e) (w 0x1f1c37d84790d36 0x379a053c6fb0b4e 0x6066df86b918e2 0xedc2318b010f59))) (q (q (w 0x25b43da8ab909c6 0x25ca1abc7c7008e 0x116451c42e185c2 0x11e643887c688c7) (w 0xd5c17080cf0f69 0x7a170c7c708f2 0x17640678357844a 0x1054179868a88f3)) (q (w 0x139c05d85e28b4f 0x1a2e70c86008bc7 0x29c3e486370f56 0x1b6611887ad0c6f) (w 0xcb407080d90679 0xc5c300876b0f6e 0x29f2381c6d90f5e 0x23643e486b913f2)))) (q (q (q (w 0x29c38187ab0a8e 0x274a381c6d90f5e 0x22342ff89970416 0x3af40d383810f32) (w 0x1ee42e082411b7a 0x101c17085d90b22 0x1ac431886b30dfa 0xb8605387c907ea)) (q (w 0xb843e18d8d13f1 0x1b6435c86b10c7a 0x1f2438187b307ea 0x3840a442e1814e) (w 0xedc3c780ab065a 0x1e43ce842b0f56 0x1dac3db8317061a 0x20c43e484690f66))) (q (q (w 0x52617087b506da 0x1b6613689c7070d 0x1ed436c81490f5d 0x22dc563414985c2) (w 0x17ec4fc86dd1b1a 0x1ebc1b6830d00f2 0xb843da81490752 0x1b6416987c28db3)) (q (w 0x1ecc0a483a90f5e 0x52617087b508d2 0x24ba15fc2bf06b9 0x28443d7838709ea) (w 0x1eb417087b50d8e 0x24243d941498292 0x52617087b50292 0x24f2170c0a70f69))))) (q (q (q (q (w 0x1eb426a8cf3189a 0x1b763638e1e8db3 0x1be407247038752 0x1f1a072c01b0506) (w 0x1b7c3a146f98e06 0x1c4667a87b88e1f 0x1be43da86370f8d 0xa0e14189fe8c6f)) (q (w 0xcac10589510e21 0xc5412585e10b8a 0x1f0a31bc6370f5e 0x226a31bc6370bba) (w 0x2dc45f547118a2a 0x2a844764715919a 0x18dc12585e10bba 0x1c6629d8b8e8e2f))) (q (q (w 0x2782378c4c70de1 0x6c5cf471d8bc2 0x1ccc36886df0096 0x40438e845b0e56) (w 0x92c01d8715059a 0x63447e404b8bc2 0x166422b804b0a12 0x378c1de85c5118e)) (q (w 0x17841368d7911da 0x12e31b87170496 0x92c2f0810511d9 0xb2a025c6370096) (w 0x13da0c6c6271a5a 0x10ac40c81d505c6 0x1af41d48375085a 0x1ae41d183388597)))) (q (q (q (w 0xb2c42c83b9108a 0x231c1db85dd0096 0xbc4f142cd8bc2 0x3a6c3c68393040a) (w 0x21644228a9306ea 0xb344578d3d15e6 0xedc2ee804b068e 0x23aa166c5e1118e)) (q (w 0xb3440b83bd0cf6 0x82c5ac42cd8bba 0xce61d384bb09a2 0xb362ee82cd1159) (w 0x2de2ee80b71035 0x329c5fb86631591 0xb3402580b706ea 0x202407980e8816f))) (q (q (w 0x2de166804b016e 0x2032074c04f1025 0xea45c380e91d22 0xec2ee8de307b6) (w 0xb342f0824b11da 0x115e24c82cc81d3 0x227c0278e9110f9 0xec6f180e908ae)) (q (w 0xb342f0824b11da 0xef433d88eb016e 0x3a6000889e816f 0x62166cc090ae9) (w 0x12a425540198c3e 0x6424485610ade 0x1ba4152805b08da 0x1d4438d87590dc2)))))) (q (q (q (q (q (w 0x6637980950dda 0x154166872f08b5 0x9e400c81c70166 0x45c17d8a2b16e2) (w 0xec2e285dd0096 0x166412588ed031e 0xee41e283bd0b2e 0x178446380b70782)) (q (w 0x1b5463486428033 0x335a02acb7104f2 0x15418084090dda 0x64027810709fa) (w 0x63c2cc80b70782 0xef42e288c70076 0x92c2f088ed1bc6 0x226c4a888748033))) (q (q (w 0x178413a820b0bba 0x6428b850d0496 0xfc1e086df0602 0x143422d87330786) (w 0x17842e280190a2e 0xfe2f088c70496 0x254202dc3751381 0x16c40989710416)) (q (w 0xfc44d885510ea 0x1c1408680cb0bba 0x145c2e2845b0e66 0xef433d804b022e) (w 0x178447680190a1a 0x6c38440198496 0x384442e401b8442 0x180201fc59d109e)))) (q (q (q (w 0x11642e240958032 0x16140eb8566816f 0x149423284c70272 0x2a6c456410d89ce) (w 0x21f429284e70bba 0x178404a889f016e 0x29c400c804b0496 0x12e1dc89bc8033)) (q (w 0x2563d581050fb9 0xa0a05bc2fd0ec1 0x237c46c821f041e 0x63e18e83471736) (w 0x75e499845f10b9 0x87e42e8b8b0711 0x7ac4dc85c71035 0x3ec0eb851f043e))) (q (q (w 0x2e8c1258d6506a6 0x15fc40e41d7863a 0x35940eb804b116a 0xc7447383b70496) (w 0x39b43e341d79422 0xa0e57b87b4843f 0xc741a98601043d 0x1a420ebc24b03ae)) (q (w 0x2d441d48d670e16 0x1f2445a8d35103a 0xa961258d651746 0x6431886bd0d61) (w 0xa9418e88e7076e 0xc741258353043e 0x92c1a98ba30506 0x2c0c5d7421f863a))))) (q (q (q (q (w 0x10e42e1428380a2 0x1b0442a42a5886e 0xc741a981051746 0x18340a742cd8496) (w 0x1d8438384910d0a 0xf3418e82830dde 0x9e41388276829f 0x53c0e1811d0dde)) (q (w 0x146c16686b50a9a 0x2bc400c86311af2 0xd1c5cd83531aca 0xc7447383cd076e) (w 0x178412582a503ae 0x369c3e3414f843e 0x87c0a787ab0f6a 0x283c1a9414f9746))) (q (q (w 0x35940a787c9063a 0x22cc40e414f8496 0x359418e88e70096 0x359445a8a110496) (w 0x134a025c14f0496 0xe3c16181ab02ba 0x1a1430686050276 0x2dc17e804901ca)) (q (w 0x2bc413a8277160e 0xf341a38b9b1aca 0xc741a980fb11ce 0x303c08b824b054a) (w 0x206c42e837501e6 0x3962f08ba30032 0x1b5402a82fd0fe9 0x1561e6821b041a)))) (q (q (q (w 0x181436a800f0585 0x358c05b87f50c1a 0x15413a8277160e 0x1534409850d020e) (w 0x18c416586bd0d6a 0xd4c6b28af10032 0xf341db83471736 0xa940eb831d11ce)) (q (w 0x12c0a785e10496 0x2f040c68858801f 0x642f080b716a2 0x2f41ed83448097) (w 0x3cc02582750416 0x202412585e104da 0x35945788ba3001e 0x239c1e683471736))) (q (q (w 0x2844072824b063a 0x16ec3e9400f829e 0x12e5d1800f10ba 0xedc19c818f1025) (w 0x92c152831d11ce 0x14343ee8055822e 0x303c13b40e58bc2 0x13c3eb89270092)) (q (w 0x1f341ba80f30fba 0x3ec1a38b9b031e 0x92c152831d06a6 0x4ee07281170bc2) (w 0x5761ec8603016d 0x9e40ae8117031d 0x3ec6b289a90092 0xd1c5cd83cd054a))))))) (q (q (q (q (q (q (w 0xedc19c81dd15e2 0x92c18e835311ce 0x6360c7880c82bb 0x5740c6804f00a9) (w 0x2e6c00c813b0672 0xc7447383b7068e 0x45c2f0824b054a 0x53c007804b01ca)) (q (w 0x17a43d7400f83ae 0x208401887ee8097 0x156286882a809f 0x2834125801b1479) (w 0x1824760401b862a 0x3965dc82f50492 0x21f209dc0511719 0x53e3e3889f180e))) (q (q (w 0x200a0aec5fb1a95 0x63642f87c9000a 0x1dec3c180050ee5 0x27c14c418f8ed6) (w 0x70e27282c6813f 0x75e216826f111d 0x75c44783110ee9 0x2de434841d78736)) (q (w 0x1dd40f6879e841b 0x3b0c54387528437 0x100a10fc407062a 0x27ac68f8a710c52) (w 0x139c2fc844b1536 0xa9c27d426f87f2 0xfe465880d301ba 0x2a138c26f115e)))) (q (q (q (w 0x200a13cc2ab066e 0x9e441a85ad091e 0x22bc138844d0476 0x10ec227427184de) (w 0xfe42738a7108f6 0x9c6138826f115e 0x175c2ff8c1d1005 0x22bc13884670f4e)) (q (w 0x18642ea426f84de 0x17941128c41116a 0x1202138c26f10fe 0x310445a839f0c32) (w 0x179416982251096 0x1264144880284f3 0x22bc20a82fb0507 0xdb4770429984e2))) (q (q (w 0x286c09388030092 0x235419988350416 0x344c0a142a594a2 0xa9e18685fb06da) (w 0x2cb4401830d0549 0x9c4457826f10fe 0x2752137c29910be 0x23c0a983df0ef2)) (q (w 0x14fc0f2839d02f2 0x9bc06980dd0fce 0x23e14c885f0a42 0xa0a0bcc4e51da1) (w 0x22bc047884b1422 0x32bc457408f84e2 0x1f9c06e8a3712b2 0x20d2137c8b5112e))))) (q (q (q (q (w 0x34d446a884b08d2 0x1f9c137880301ba 0x23cc42f426f912e 0x225c3f380dd04de) (w 0x23c528886f0f4e 0x119443b408f916a 0xe1c41a426f916a 0x313c06986db10be)) (q (w 0x15c50d838d024a 0x8742f3813b10de 0x15da138c8471006 0x153c48e8535093a) (w 0x21bc3d388a1088e 0x225c3f3826f0a36 0x16941088bdf04e2 0x361410e85e71782))) (q (q (w 0x22d444b87e70a36 0x2074423880304de 0x153c47d4283811e 0x129448e86f50a66) (w 0xa9606a81208533 0x153c22340ff81fe 0x25bc2d187810b2a 0x228407f813b0532)) (q (w 0x8742f3886f0f4e 0x211c401851b17be 0x1f9c137861b0c3a 0x207414188b5112e) (w 0x200c5ef8271011e 0x146c047881d108e 0x22d444b87e704de 0x225c70e895884e3)))) (q (q (q (w 0x22bc13788471006 0x22d4047881d04e2 0x21fc13c881c811f 0x1d5c09c892f115e) (w 0x24cc42f81ab098e 0x225c3f381b9036e 0x3243c7408f811e 0x23e04788b48193)) (q (w 0xcc2137c7650591 0x359c75342718a42 0x1f9a13cc6b90d22 0xe8c13c428389c2) (w 0xc7404a835084f3 0x20204ac8670772 0x97c32081a50802 0x1f4404a87cf0bda))) (q (q (w 0x1f9204ac7d304d6 0x14b404a81a58746 0xa6614187ce812b 0x1f5c05d85ef0d92) (w 0x82c0058c930406 0xd0419f87ab01f2 0xb0e17d81a5146a 0x1f845c28e910fad)) (q (w 0x82c13a85e70bd6 0x1ffc1a083430766 0xb0c17d824104c6 0xb1e3e980950f96) (w 0xd72164c62b1d4d 0xedc1dc87cf058e 0x1f4c16187d11602 0x1f7204ac0950f96)))))) (q (q (q (q (q (w 0xd12161c7d114aa 0xb0a163c7ff0e5a 0xb1c3f282c38746 0xddc1b487ab0f9e) (w 0x1f441df87e6858f 0xedc3f283a309c6 0x1f9a165c7d31602 0x2c041db83bf09c6)) (q (w 0x132432542cd8fa2 0x67c0f4836517ce 0x2ec0e5851b0fba 0xdac3d58c930fae) (w 0xbec3ff83c50f9e 0xb3466c82790fce 0x1f5a180c2c70f96 0x1ffc64981c50396))) (q (q (w 0x1f3c00087dc8397 0x1eac46480c5818a 0xe4c18084130396 0x82c13c87e705f6) (w 0xb1c3e582cd068a 0xdac06243018ffe 0xedc20981cb0f56 0xd143f3820b0602)) (q (w 0xbec3ff82cd04f2 0xb2c3f282c70f96 0x1f4c04a82c70f96 0x72e16687e4818b) (w 0xaac3278d331d31 0x1f3c19b8e39136e 0x9e43f387dd00e6 0x1f4c16581cb0fca)))) (q (q (q (w 0x1b5c14c41cb818a 0x3140e587cb06d2 0x1b5c1414095812a 0x1a0c1df81f8818b) (w 0x1a8c0f487e48397 0x1f94699808683d3 0x11840f4867911d2 0x289c1bd86310fba)) (q (w 0x1f9c06287cf0bfa 0x2543e6826b0dae 0x3160e58296810f 0xe0415e8117002d) (w 0x98c104835d053a 0x2a0c18d83b70f9e 0x2cb447582fb1602 0x7d43ea876f0432))) (q (q (w 0x2543e680870f96 0x270c37b40178fa6 0x21c11c81cb806e 0x27fa00bc017012a) (w 0x9ec008831b023e 0x86459688eb146e 0x27fc006800a810f 0x1f9c16483890342)) (q (w 0x1f3c3f280790dfa 0xccc3e883190636 0x1dbc46c832b1482 0x1dc2006c7cd0faa) (w 0x1f2c3f0826913f6 0x5c0068219044a 0x363e980950f9a 0x21a00bc6b90711))))) (q (q (q (q (w 0x34cc190408795d2 0x1f5c22589eb0fca 0x25600685d70bbe 0x1f92043c2fb010d) (w 0x17ec2e5411f8642 0x7a404387ca83d3 0x1dbc04a811f1a66 0x1f9204ac7d30faa)) (q (w 0x8dc3b8411f8de2 0x7a604a87cd045e 0x7a41438ccb0f55 0x1f4c08f827d0f96) (w 0x1f4a0f4c0950f9a 0x1f3407987ab1996 0x257a0fcc11f012a 0x3ec0fc87cb06d2))) (q (q (w 0x1eac0e2851b0242 0x7a406980f30ffe 0x1f4c04a87cd023e 0x1f2c63b87e483d3) (w 0x7e604a87cd03f2 0x8cc3f282c30689 0x14416c826e8413 0x240c50a8baf00ae)) (q (w 0x178417d80190496 0x71428d82090f96 0x47c00687d50ede 0x1f3c3e980950f9a) (w 0xd12028c1f903d2 0x1f4413a820b034a 0x178417d8ba30496 0x1f4c04a87cd001a)))) (q (q (q (w 0x47e0fc81e90f9e 0x1eac08f8a4f0f95 0x2543e681f900a2 0x2560c48b0c80a3) (w 0x1f9408fc2c90d1d 0x32920c4c5310af2 0x16842cf8227042a 0x69430c8c9c834b)) (q (w 0x14343f2850101a2 0x1dbc3ee865d0312 0x14a424485310bb2 0x1443f085910cfa) (w 0x1f92068c52b001a 0x47a0c4c619193a 0x148c4e5411f8d72 0x13ec105806083d3))) (q (q (w 0x18652380f3050e 0x110c39487490a71 0x167c11381f98946 0x17643e980cf0b42) (w 0x1443f0800d0b22 0xa843058bbe8413 0x392c50087130daa 0x14dc23387dd0e92)) (q (w 0x85425181f90e76 0x36142d0859f02e6 0x16442ec87d50ede 0x82402887e1001a) (w 0x34629880d10312 0x1841b4851f163d 0x301c25887aa83f3 0x1f2c10581f90f9e)))))))) (q (q (q (q (q (w 0x36046c285a10f9a 0x9042c885d90312 0x1f8400687dd143a 0x29543d541f980a2) (w 0x1843e880f30f9e 0x10ec1fc83a309f6 0x1f5c3e687cb0416 0x36046c285a10b3e)) (q (w 0x27b40c481f90fba 0x17643e987e5098e 0x1443f0800d0b22 0x47e08f87e480c3) (w 0x15cc24e854f1239 0x11543d541f98aee 0x1f72104c1ab038a 0x12c43d5851b03f2))) (q (q (w 0x47c69986030412 0x1f343e5820b044e 0x36046c285a10b3e 0x1f5c2c885d90faa) (w 0x344030800d019e 0x3463e980510fc2 0x47e28d81c50b4d 0x1f2c5d180330f9d)) (q (w 0x34cc31e811f0f56 0x1f341d187d10312 0x1a44006876f08f2 0x1f9406886190d72) (w 0x1f4c02887e100c2 0x375c64b81f08067 0x17fc1bb845500da 0x11e43e680f30066)))) (q (q (q (w 0x1a4408f87ab0a46 0x62469986b90c7a 0x1f5c3f280d10c32 0x1f4c3b78061019e) (w 0xce02887e1001a 0x11540368c9700bd 0x17e079852306ee 0x2dbc3e78e5d0fa1)) (q (w 0x3cc02f87cb135e 0x1f3401987e70fca 0x1dbc06787d708f2 0x1443f0800d0fa6) (w 0x129439487a880bf 0x1b94481813b0c3a 0x176410e8b2105f6 0x71428d80cf0b22))) (q (q (w 0x1f3c48987d080c3 0x1c8c65a8b43076e 0x1c9436786810aa2 0x11e43e687e50faa) (w 0x17c3d580610f96 0x1f4c00680330fce 0x1f8430d861d0ede 0x1d344b740d180a2)) (q (w 0x33c30e80d1094a 0x146c02887e1001a 0x1f4c02f87ab038a 0x17c60587aa81a3) (w 0x3514093411f8fa6 0x38a437785050da2 0x85408f82f705fe 0x18406885a102e6))))) (q (q (q (q (w 0x17c3d5851b038a 0x17643ea876f019e 0x1443f0800d0b22 0x17e3e980330fce) (w 0xaec39883570f99 0xefc1e284650fa2 0x342ec876f081e 0x1f9c3f2805f098e)) (q (w 0x1f4c02887e10066 0x244c6c287ca80c3 0x131c0068e990c32 0xf143e783b700be) (w 0x1f9c3f283bf0fa2 0x1f4c02887e10066 0x3442b687cc81a3 0x1443f087e5001a))) (q (q (w 0x28043ee40d180be 0x131c09c87d70b22 0x1f843f2800d08ca 0x17c03081ab00a2) (w 0x10f43ec81fc823f 0x16422c855b0382 0x135c3ee87ab00e6 0x61c2c4858b0a3e)) (q (w 0x4e43eb87d50a9a 0x1f843f28465098e 0x1840d587d300a2 0x1f9c08f863500be) (w 0x1f32006c00d0066 0x1b2c3e883a311d2 0x3435389db0d06 0x1f9402f846501a2)))) (q (q (q (w 0x1443f080330fce 0xce04d8068801b 0x146290821b03b1 0x1f2a02cc6c70711) (w 0x1f44508831707c2 0x1b1c69686990f9a 0x17e3f28625001a 0x17c66381970d2d)) (q (w 0xc843e640618fca 0x17c663806116ca 0x17e00684070fca 0x1a4434986231a65) (w 0x1f94034c6c700c3 0x1f942ae8073801a 0x17c3f0800d080e 0x341cf87e480bf))) (q (q (w 0x36039805f0fa2 0x101c1bc89250fd1 0x34674386d280e7 0x47e44f8e851091) (w 0x22cc42f41738f8e 0x386442f41878132 0x131c06886230d32 0x207403c84a71b6a)) (w 0x9b444b800d030e 0x34645a808f0f92 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(1,14942159955973048942596),(2,106115154387097),(4,9445795941159391469737),(5,1327236),(6,1277980),(7,56628808704041),(9,314466088864870721826681200646),(11,140204713017440),(12,60480052191273),(13,257522661737780766182893494296),(15,3837377670479926820870),(16,454903696485195781),(19,1026932878649893001),(20,6752319071829623316532),(22,125357748953229),(24,100616656592982),(25,7969898769482647806097),(26,824258248886706329),(27,15638241382),(28,31133566489232894696235024),(31,125906966872128),(32,8560320675132556468377),(33,13423403111),(34,1144045712696524903),(35,17114718310),(37,98966247776308),(38,180759195041038193900940091401),(39,7084238822330750910504),(40,869298094726381664),(42,100062068416566),(44,139104060186720),(45,125907034874009),(46,9740205152083120300036),(47,10469466140),(48,140754468438044),(49,6752319071830563389492),(52,139101174464540),(55,756688309946753156),(56,900803498022609028),(57,869296443176157224),(58,900812294652502148),(59,130857454583910),(60,17249050677),(64,130857454321766),(65,8117540251322488234020),(67,31434506572961203792084998),(68,6789226068573612941353),(70,9445732883617782431840),(71,17046683673),(72,7121289988698977542277),(73,139104127361221),(74,1416241617112322320978191464731873665345519622),(75,130855306838118),(76,76773541869103832089215041),(78,5192871330118640387263108660535392),(79,574459795531526292528778248295),(80,783718705347731559),(82,11878801470),(83,83571407069208),(84,11678236816),(86,7951019038277249882762584776753158),(87,55012360035185511142490136),(90,2435262985793991778310),(91,311994441502340580533862645766),(92,140754468774045),(93,15638012006),(94,1026926279431553061),(97,34088820228122),(98,4685770268035720323078),(99,130857521430630),(100,515041394060995091872334577800),(103,463926293466521665),(104,1144014919122591785),(107,9445723876418057928800),(113,14499266955920822910980),(114,31435871780644744939773988),(115,9445872505653202387046),(116,138546988720183),(119,6493974569610130817120),(122,10805059625),(127,3247018787734594723859),(133,1338772741642229448518014897012740),(134,1144053407063154784),(135,10256777044239291965458),(137,10604445847),(138,12215107735),(143,1135009364839948313),(148,626447534045895734545518764061),(149,6789226068577572364336),(150,837769594772398143),(151,55531914469381),(152,855785096552390808),(153,139100771557429),(155,633896635297198113818187014176),(156,1153042464376094816),(157,468396903651024913),(158,1049464070926041191),(161,7121298997547969658976),(164,139100503080984),(165,14966841441),(166,2150123604822501335320604474130436),(167,1135017067461533751),(168,250083837167232510801697964038),(170,15906717917),(171,2576138394884965890809283632824326),(174,129207985578148),(182,5132036480102766724720566021324981),(183,833265441161150488),(184,1157564205341581376),(185,1135009370879803447),(186,69822948196399),(188,9445777926760680521824),(189,128106594902118),(192,140204712624285),(193,824254399589310608),(194,69822679621663),(198,9371770217449788866584),(199,288260065650212871),(200,31133455826791098762207282),(202,240186664045602386627245875222),(207,10403119255),(208,4685909880174327275545),(209,14966546529),(210,267426484283635817175838769158),(218,6714876081298968215576),(225,1153040265621274720),(228,21103644608691702721583541324685246470),(229,1876070),(230,237703832053155936910962720774),(231,1031434827868741785),(233,1153060607593283648),(235,9445602263284059644057),(236,869299194305118304),(237,628942758044547122970399940771),(239,88521223381088),(241,163424104781071777415452213252),(242,106113677893728),(243,7674714813513627435144),(244,905324142563500185),(245,106113677860960),(246,106113677795424),(247,5940563246247708852321),(248,7084274890716363227233),(249,17281708413190526589696146536373886992),(253,633897239908289924001361887329),(255,1769974583719051330),(256,3726508045507269828643),(262,140754468438116),(264,486445941138989091),(271,869294787197820956),(276,3837377684774920298501),(280,12282405033),(285,15705120965),(286,1153052362195927216),(287,869298094726373530),(291,3800358072196287201305),(296,10846928735012546469922),(297,1783461189855199238),(298,30829600855720030204313616),(300,869294245227552870),(302,574464933872088024874136838246),(303,100616656707686),(304,57430765657768960929833112),(306,100617059360870),(307,819750800968704162),(309,15637749862),(312,990902431893364832),(313,54405462366841195930746912),(319,100617462030484),(320,163424407639797053169464451076),(322,8633932013240480628887),(323,824258248618221716),(324,15839568041),(325,16040689766),(326,7121271975399778410649),(327,103366375415961),(328,864760953953583159),(338,3246771088105553444883),(339,567036991404983894360278106208),(341,16040943718),(342,125351036977180),(343,436899197540237344),(344,262472608100382516163746652166),(349,3800484182883068985376),(351,57430765657765658837712997),(354,1153027620096893081),(361,6778478645),(362,140203773485158),(368,105563317854232),(369,131403519107230),(370,100067035119783),(371,1071986469458403503),(372,16980345020),(376,589316889170314816692704206903),(385,534850550051491080441796223129),(386,810717758425063476),(387,869299193969451110),(399,16040452198),(400,139103590645813),(404,14462427510968596635652),(407,454892702174224403),(410,125906363687014),(411,130854165962854),(414,240180317295729885810335465476),(420,28413003779744165188018198),(421,3837386676579804274711),(426,35737819283503),(427,468429891416006662),(428,477902285929814555622150176864),(432,109962437927015),(433,77378373754336014710923415),(452,140754468831328),(454,328785315336847385),(456,16980222145),(459,172874409642458299592860310575022950367236),(477,2435262984144589889542),(491,95668317397088),(493,9335083931177501327415),(494,311979932621640291905047756806),(497,9445881488103780835350),(504,842274297670394025),(505,122602459422793),(508,14564270176),(511,1031424932129742981),(520,69826371133531),(523,869299743591006356),(527,56630687899670),(529,869295343665283174),(531,140203102109798),(543,1338799982066081742430052236369926),(545,1459208065542299652),(546,1459221259950268420),(548,1876169),(552,15705350341),(554,905323042246492313),(557,179226167279687),(558,9445804952208547586144),(559,141304358510688),(560,1638599),(561,495452590638293065),(562,17249050720),(564,1139516821147672745),(571,139103590645953),(572,3800484196077208510470),(574,824258248953725061),(579,139101174407264),(582,12148088985),(583,1044945627690377318),(585,29139809837081),(586,846777347407552660),(588,1941733),(589,1917132),(591,436900846807654432),(594,97926238358055094761816089),(595,9445872497398072647721),(598,80999800990782208260308996),(601,3556974597),(602,1153052362061488304),(603,1044961022464073892),(607,9334921799391490941054),(608,139103926263910),(609,8707854107422362206348),(610,855785096552366232),(611,16980353120),(612,109407715917911),(613,1026922973178863641),(614,869299743725199456),(615,8117468220120018092129),(617,15287460736651202085764930530000896006),(618,1139516820744904867),(621,7121271958905895845984),(623,1513254010118275088),(625,140204712640614),(627,14027399264),(629,14026940512),(630,941364485729419361),(632,8117468195930493427781),(642,21762362033678585266511876),(643,163424709612943488351884935172),(645,125906229436456),(647,4685909894469454659609),(652,3578997135614385790996),(655,14563876960),(656,17248559200),(658,119310501748832),(659,119310434631777),(669,14832738400),(670,122610379333728),(671,14832345184),(672,139101174464608),(674,20937125941655522712030134606579761158),(677,1135028615823720545),(681,76471568695647602600222823),(684,4686022487209253994527),(687,1967557159286397832114633198157830),(689,140202699120736),(690,14966571105),(691,17047478430),(692,14622846728855224093293410681727688724),(693,454892702778204165),(700,17249067104),(701,122610379268192),(702,103366442524841),(704,141302076940384),(705,121510061940832),(706,9445732885817342951520),(707,8191345279406278180960),(708,9445732885817342558304),(709,9445732885816805687392),(710,7674714822310257369228),(711,9445723876418527690848),(717,1153061708312879201),(723,5132038960517350127646869281054752),(726,55529028624425),(727,4685909892270431715350),(730,77380587377131809911677088),(731,129208186880102),(732,138549337989269),(733,16979828800),(734,1416263395515990558099913691600062374069125126),(740,855784545454309478),(742,129205905178726),(743,94019519832167),(744,819754096751550516),(745,90716957892709),(753,905329638778912864),(758,855785096552456294),(760,76472712420801769886711871),(761,21103644556690362094476323664372482052),(762,6641584530653377765428),(763,69822948237354),(768,2072672),(771,1026930678283706420),(772,468430992672546863),(775,48384350363679),(790,100615582302248),(796,1648386740300103726),(797,855784546662424678),(800,824258248953741414),(801,1783450743219552262),(803,436897548205547551),(805,129208187142246),(808,1783483732595408962),(810,138549739921470),(812,6752301057431114416230),(814,56631157776457),(819,900819989555847240),(820,38551851406509712621966464366888673377),(831,42540123653067608339101475412367958113),(836,8744810659159710703764),(837,139092583325725),(844,1153060608667033787),(846,864790645599371318),(847,140204713017549),(853,14462684238689358585862),(861,6641589058989466239028),(863,905329639316308121),(865,12080382004),(866,6198790609240445919256),(870,14351864145614343290884),(872,14499438098204019703812),(873,837725059920863261),(874,14647012050793696116740),(876,9334921795541118812184),(878,16980123836),(879,1841997538375368710),(883,12064494896574430781444),(887,1765436344710070278),(892,106115020029976),(893,10201333784),(896,9335119975917640220700),(897,16980123829),(902,869299193969369241),(903,1517738365204692998),(904,125351037181977),(905,3252519),(908,138554170384480),(912,158475367750253137817556353030),(913,69825498669118),(916,3252549),(920,1153060607593242805),(922,3579064696205866115094),(923,12819243169),(926,262470491963644309505084358662),(931,10872717379),(937,846776789799190556),(939,140754468773984),(947,118759403888793),(948,109962035494984),(950,819752450236145826),(954,106115691405456),(956,12953460894),(960,2109620689871344523598971118075908),(963,1153060608599924917),(966,1139513522411446420),(967,106115691372688),(970,9445602263833748349088),(972,11879653534),(976,12148088997),(980,14610393299268996825094),(989,163426825565241273669977767940),(990,106114751733918),(994,42539210835692791584789666998217080984),(1007,1031434826929086567),(1009,140754468700364),(1018,14610105065593773359110),(1019,572010483352526877),(1023,12148031637),(1031,215421515808933400127878594564),(1032,436884901942714397),(1036,106114550341785),(1044,314463368781781092510665482246),(1046,15772459177),(1054,1338770269389075937576639440928772),(1057,163424709428498568361369796612),(1059,139650124816510),(1064,262473817026188621641226010630),(1069,125906699329684),(1075,101167217844377),(1077,70126146975193350909665413),(1080,17181941856),(1081,14647012061240264728582),(1085,105009870544925),(1089,10604470301),(1090,106115020169369),(1092,38385830035745321546653702),(1097,106115490029721),(1098,14610114065644726198278),(1099,139654956556414),(1100,15637995622),(1102,13221798050),(1105,99517144965268),(1106,15369412773),(1107,869295345544495252),(1108,824258248953856148),(1113,139101174407321),(1116,10201342041),(1118,95042822782034037395177874478382499214066358543319046),(1120,2576128490155725788161253572739078),(1122,54429986775078),(1124,9334908288042853114009),(1126,3800358068347996520473),(1127,1153060608667033781),(1129,262470491963644302907209203716),(1130,3691421716),(1131,139104060408001),(1132,3959857188),(1133,255035597656455968619560566788),(1134,2656623907530002735108),(1135,3959857172),(1136,53330676531225),(1137,55531981414441),(1138,8560118005452541993105),(1139,463904850171019305),(1140,6778429490),(1141,3557179433),(1144,103366241058973),(1145,240186966424658276016449552390),(1146,9445602264932320272537),(1147,257520544789345295032733892632),(1150,13423018073),(1152,855784545856987238),(1156,16980123835),(1157,35737349365785),(1158,4685909894469522219040),(1159,1463728159052103746),(1160,7416419876731041906841),(1162,1153060605781303405),(1163,69823350890544),(1166,32039854976034099578814468),(1167,69825297080375),(1169,9445804950007913652393),(1170,833265447134036008),(1171,7416419879478747119752),(1173,8781713156154108223584),(1174,990910678432129177),(1176,1139539913710575785),(1178,31133566426180300218638372),(1180,105563988983872),(1181,348488360658933377165029631386907336450151),(1184,833258850064269364),(1185,572024226845220890),(1186,125907571646628),(1189,1153049062788432048),(1190,35738087579677),(1193,139101174308966),(1194,846777897163497635),(1195,574473093789347045242559332484),(1203,7010591510957722460310),(1204,129758144053350),(1207,56631627382820),(1208,30240126828564),(1210,8412580045369423429668),(1212,33551602663442038795665414),(1215,140754468569276),(1217,1139539911294394470),(1218,1153060608398893261),(1219,69826370822199),(1220,140754468831325),(1221,3394466639534704762899),(1222,1153060605445750842),(1223,139100838412384),(1224,77378373754336014912364713),(1225,103366643630143),(1226,8560118008751278063718),(1228,869297544769233046),(1230,51081801748077405184385049),(1231,98962556788788),(1233,247727119315181573),(1234,1031445275444060308),(1235,3800484182882397790244),(1239,463926291318890537),(1240,140754468429981),(1242,14905428604010761609250),(1244,7969862734087149789334),(1245,810717758425391156),(1248,125906430894233),(1249,129208187396198),(1250,140754468700269),(1252,139648849444990),(1253,972878136974057625),(1254,9445804950007913455774),(1256,70124745022643749386526856),(1259,92365487022120),(1261,69825297104947),(1266,680100174488068169),(1267,59380540940324),(1269,129208187396292),(1271,106114550341728),(1272,671053938610618380),(1273,869298094457823328),(1275,35893375125102029574022451082675167268),(1278,1153027620029784245),(1279,163418362088262686699541282820),(1280,495452590436966473),(1283,9445602264932320223377),(1284,269901457261869360499969277956),(1285,3800484172986323378212),(1288,3959857193),(1290,468400752277266437),(1291,855785096552456355),(1292,9445795925764081000593),(1293,3246955742287815188500),(1294,463926292795432998),(1295,35736879603737),(1296,8227684756621756071968),(1297,4381456084685895986375413943574564),(1298,35738288889881),(1299,129204898570342),(1300,125907840041101),(1301,53330676416541),(1303,828762948092624998),(1304,14966800539),(1307,4362412064),(1308,60480052568134),(1309,391847256133091353),(1312,3691421732),(1316,855785096552505513),(1317,3556974611),(1318,17181941980),(1321,1058473471150301353),(1322,391848905669009433),(1323,30240126844950),(1325,104465886789671),(1327,102266795630628),(1328,1144016568390033461),(1329,869297544702009446),(1330,1153060608465928401),(1332,105007051849766),(1333,436899197540294726),(1334,32439150084116),(1335,4685770268035451887622),(1336,1630311),(1337,16040419490),(1338,4685909892270431543313),(1339,9445602264933326987424),(1340,16980418761),(1344,7121298997547969486944),(1345,3691421737),(1350,77378373745322217379725465),(1351,7416419872882147139732),(1352,59848469349190228232175640),(1353,1139514621720789050),(1354,9445872506749760897064),(1355,103366241099924),(1358,91813382119474),(1361,3579082731498989232197),(1362,2576128491667288936085706539925510),(1365,57181383196725),(1368,391843407506751513),(1371,423386749323370521),(1372,2072813),(1375,7084396500551558438976),(1380,16912760964),(1383,34088551882774),(1384,55617303037778584380014728),(1388,14647012061241271173124),(1390,109961364119641),(1393,106115154485405),(1394,35738087776304),(1396,3557105699),(1398,69823350890528),(1400,32439284391977),(1406,274853519650510837198803550251),(1408,4362584105),(1411,463903199762612259),(1414,2576128492272046993798200480104454),(1416,463926291654434857),(1418,2576128492272047016320048250077190),(1420,572010484828979259),(1421,128656552149046),(1423,101167352037528),(1424,486445941139456041),(1425,128656552132660),(1426,572010484829003835),(1428,486445391383273513),(1430,3557105684),(1432,128656552230976),(1433,57430728336364073327468552),(1434,122601452789782),(1436,572010482949677085),(1437,1139531664890232896),(1439,69822948040727),(1442,128656552034344),(1443,69825498406943),(1444,8187830322),(1446,69827175915551),(1448,141304223744064),(1449,35738087710761),(1455,141304223744096),(1457,869298094457921684),(1458,1139514621720789020),(1459,48380659310599),(1461,102266796236867),(1463,69823350923305),(1465,53330676531229),(1467,396364600662482969),(1468,16980484196),(1469,396351403905458196),(1470,869298094457921700),(1477,139104127287360),(1478,468396903650959368),(1479,16913350860),(1480,32439284260889),(1481,35737819144217),(1484,1139541013557477416),(1486,31433584114150981452881941),(1489,463906499706937385),(1490,3579091737048036646929),(1491,1062977069368344687),(1494,69823350825001),(1497,4685909893919765954589),(1498,486447590608248900),(1499,33551602663466231138893873),(1501,14647012061240600272902),(1502,9445795944457926213807),(1504,58830852235305),(1512,14499438109751106387972),(1515,1058448727910678691),(1518,29140413816857),(1519,3246811622151735681029),(1523,15704875175),(1527,53330676473887),(1528,869299194237894814),(1534,824258248953847960),(1535,1044961021121700003),(1536,837769047366082618),(1538,463919145969852438),(1539,463918595274367001),(1542,4685909894469522219088),(1555,468403501526229000),(1562,454903148340125702),(1563,574464631308560197744541761685),(1565,1416241615949024695872086655212401595296907270),(1568,486445941139087396),(1570,110621361574202984026677284),(1575,454903698901245960),(1576,9335124483916388761769),(1578,982944339723124794798035222532),(1581,846777347407683732),(1583,391847256133115929),(1587,463922444571959369),(1590,5350015188124945465374),(1593,6778445877),(1600,468429891147571236),(1601,1135007170178850857),(1602,3557007379),(1604,59380608049205),(1607,819747494782476325),(1609,328789163828871193),(1610,69823350923296),(1611,7969822189595405746312),(1613,980477830959744093445263982598),(1618,22972247214591635689095172),(1620,9335124485565656342697),(1624,6778429460),(1625,55528894210073),(1627,38387453524891685003911241),(1629,70124486763723117422739619),(1637,53330676359193),(1644,1139515171880214682),(1647,125907571744937),(1648,1135008823070081064),(1652,119988322805680797674160132),(1653,139102986444981),(1659,138550613188773),(1664,31435650374687562141933576),(1666,3579082729848782200849),(1668,4501501009324950700091),(1673,70125077104573321095487640),(1674,1153060608600219836),(1678,138554170384412),(1679,139653681873022),(1680,65288783480757152201777297),(1682,3579060193705750372372),(1683,15906676940),(1684,454903697760395289),(1690,32439150026777),(1692,1153060605445701684),(1693,3246955742287815188502),(1694,9371972910221762240575),(1695,3800484190580187258921),(1697,1153060605445718070),(1699,1067482317055295675),(1706,69827176415279),(1707,1031427680908894356),(1710,819754649326493750),(1714,69822948237350),(1717,869297544769232919),(1718,6899911046515465175184),(1719,101167217803285),(1720,1153060605714202688),(1721,1031430429688012966),(1723,16980484300),(1728,59380540940341),(1729,3800425643785031442457),(1730,59380540940329),(1731,56628808589347),(1734,16980459741),(1735,140754468831466),(1738,1139539363417817152),(1739,819750800968704165),(1741,396351403905458184),(1742,9445872507302469804233),(1743,140204712960220),(1746,9445777922362365714577),(1748,1153060608197492941),(1752,125357748199465),(1754,1144053409278304382),(1756,15571132580),(1760,1139539913710534820),(1768,1031445275443667077),(1771,1153052362330144913),(1774,139103590424757),(1776,12818325536),(1781,5354813653491273922465216791248900),(1786,69825498644547),(1787,572010483352559645),(1789,35738288889873),(1793,797228950245154852),(1798,139104127189044),(1799,57177826205703),(1801,59380608049219),(1802,6862999513178378346548),(1803,292768063793995808),(1804,53330676359197),(1811,35736879603729),(1812,69825498456095),(1821,1135033012326801570),(1827,14647039075689861029892),(1828,51682952798215),(1830,57181517660167),(1831,125357748199527),(1837,69825297129531),(1842,31435797948640151952490501),(1843,851279846650101800),(1844,623978908223101814945350164521),(1845,138550613131413),(1855,3837386691973973581859),(1856,1765480330611736622),(1857,396364600662204435),(1858,391847256401567769),(1859,55529297059881),(1861,69825498636310),(1864,15839568073),(1866,572013784035156041),(1867,140754468815036),(1868,1139540462862295221),(1871,101553347939365898644881424),(1874,9445804936813304217769),(1878,16040419495),(1881,1135007166018084923),(1882,486445941139456005),(1889,102266795630643),(1892,9297595892551985078292),(1894,30240126771225),(1897,396364600192524310),(1900,869299193969549478),(1901,463924643527991334),(1903,855785096552423587),(1905,8449437547608025669768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471449 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x320c3c08f0f91 0x224c3e4418983ca 0xfe42f180d6832f 0x225c70c800c81af) (w 0x200c45a83a3131e 0x2d7c43841e5908e 0x212c44b805f1022 0x26441a88b503ca)) (q (w 0x65a02fc187108e 0x17c42f83a9011e 0x34546da405f916a 0x3de07b800c8133) (w 0x17ac4578a7910fd 0xdc4e141978bce 0x54085850283cb 0x15bc23a84710aae))) (q (q (w 0x1164535865109b2 0x321457481e51142 0x180c748887f0a2e 0x14c40cb808f1b6a) (w 0x1e9c3138bbb0642 0x22d402f881d10de 0x17c40e8321098e 0x344457410b916a)) (q (w 0x1a4a068c8350216 0x225c00640998132 0x32068c8b501a2 0x19c0c1410b81ba) (w 0xfc41eb8145027e 0x60e29f800c827f 0x20d41b8851f027d 0x32c406980d11006)))) (q (q (q (w 0xb4c047884b0f92 0x4fe457805f103a 0x2d7c09f87571169 0x2f74006413f916a) (w 0x63442583ab062e 0x20d42038469097e 0x17c40e80d11006 0x2e408588f2831b)) (q (w 0x17c40e886f0f4e 0x36d46d48d1e8173 0x272411a84531b82 0x2e43e4837103b6) (w 0x207428b80790132 0x344401883500be 0x63442f887f027e 0x22bc067887e8133))) (q (q (w 0x26409f818d10be 0x2dcc1db85ec8173 0x225c3e4800d06e2 0x3444018835011e) (w 0x23e05c885f027e 0x20d4047846914c1 0x26445780d11006 0x2402047c05f103a)) (q (w 0x345b983b708f2 0x217c09f87a7112e 0x3444018835000a 0x22ba04cc05f103a) (w 0x200c41a8099039e 0x22d40c3808f01a2 0x2660658ace811f 0x23c02f8c731039))))) (q (q (q (q (w 0x3464d8800c8173 0xcac105815d1b69 0x2074190808f062a 0x22d405c88af00be) (w 0x200c541808e8173 0x17e02f881d0172 0x90c4b88b9d14ad 0x3b34006408f841e)) (q (w 0x3b6076800c8173 0x32085c4d90e79 0x43fc413f83be 0x39c5cc8388830f) (w 0x1fcc27385d90bae 0x39e40084650bca 0xd0a0c6c2d30fd1 0x1de454041978a16))) (q (q (w 0x341d68800839f 0x43634d810c83b7 0x43402f8623002d 0x1eb407984fb0476) (w 0x1fe428885150fe6 0x275c4008509098e 0x4366fb81da802f 0x1a7c2d3863d1689)) (q (w 0x76c0df8d9f0c4e 0x77e086805f002e 0x1d0c359854d1d3d 0x25345b986df076e) (w 0x28ac17f82f70d72 0x7960df877308ce 0x1fcc067887b09c5 0x76c0ef87fd03ca)))) (q (q (q (w 0x2004086805f002e 0x4360ac83b2802f 0x18041c1840703b6 0x200200bce67002e) (w 0x5e00b87ef0752 0x320edc0330845 0x309c40041df91e2 0xeac05c41e59036)) (q (w 0x1ce0398a808173 0x16820fcc21914bd 0x2a320fec5930c36 0x160c5de420983d6) (w 0x18fc173420f93de 0x17642f087fc8437 0x167c1138a088467 0x21342c885d912ea))) (q (q (w 0x9cc40b42398f06 0x8436a4243901a 0x205a131c3250646 0xc7c33642698bea) (w 0x9ce1e782f084df 0x30da13cc5991cfd 0x45c47e425784ae 0xa0e18181ce84fb)) (q (w 0x21f214bc39b00a1 0xa862f582998c02 0xaf641780011135 0x20ca0edc52303b5) (w 0x32161c89f0002 0x148406b42c795c6 0xb26538847e81af 0x14843ca84cd03b1)))))) (q (q (q (q (q (w 0x13ac33a41d986ce 0x3422165c78f0832 0x1c3c26f42cd8c36 0x75e1ba81d685b3) (w 0x19aa0bec17d0019 0x1b042cd41fb83f6 0x602173c05f008e 0x28ac69e800d074a)) (q (w 0x2b944228347081a 0x22b430088ad05f6 0x3742dd800c8303 0xc0600282bc85e3) (w 0x82618685210411 0x1ea402f857907c5 0xc7e2bc805e8607 0xc9624e84a10b49))) (q (q (w 0xd3c4628eb517a1 0x78e0f183328663 0x23da19cc3a10019 0x33a4129433f85f6) (w 0x29042af835506a3 0xb44256435397de 0x105420681c70d56 0x2b6436886eb04a6)) (q (w 0x1dea0e3c32b0632 0xf601d803d14ae 0xd9c76c836306bd 0x5ac03e814c85a3) (w 0x364469416582ca 0x180444f435581c2 0x1e6c388882886c7 0x15121bdccb310d2)))) (q (q (q (w 0xeec17f82f7062a 0x37420a8a25065a 0xdec3888381836e 0xdee65988690f36) (w 0xe1e41985ad1001 0xeea1c4c515113d 0x22b21d0c8690f36 0x341d088450266)) (q (w 0x11bc55543a186f6 0x1b8402e85750bca 0x71c3668d9b0326 0xbec17f822506f6) (w 0x2d9c525840f082a 0xc6465880df038a 0x1761d0851b11d2 0x17443681331071))) (q (q (w 0xe841bd800d05a6 0x94c4078ed280bb 0xc0a099c2ff05ee 0x4cc20a81c10232) (w 0x23a456c8319076e 0x17430087a310da 0x4661d08cb101be 0x103420781b104a5)) (q (w 0x21b44748ad90232 0x37c02e86010f46 0x180444f83a11962 0x174300838900ba) (w 0x174224827c80bb 0x46636a825281bf 0x3740b582b50665 0x14c42a38415001a))))) (q (q (q (q (w 0x1743008321038a 0x3441483808267 0x37c09987a310da 0x13ec16485268363) (w 0x15d468e84d708a2 0x366c0c9882d0092 0x34c41983dd066a 0x12cc47985fb06a6)) (q (w 0xbdc400840f1496 0x10541dd82fb05fe 0x17408b81c50342 0x4cc43687a301be) (w 0x30120d0c1b102b2 0x174224887d01be 0x182441e41c18266 0xd44109867b0816))) (q (q (w 0x46c0818333065a 0x21b43d181c1023a 0x14c2598a4b0bbe 0x4cc02e844910fa) (w 0x177c44f845908e6 0x174224887d01be 0x267441941038266 0xa84043411b866a)) (q (w 0x17c44f811b1002 0x1e8c06f8103084e 0x6c40ac813310da 0x10ec02e81a10892) (w 0x20042eb808681bf 0x17424c82890b52 0x564099886d0f46 0x204a02ec0df0362)))) (q (q (q (w 0x24b2043c855119e 0x189430b40df8a3e 0x145408283488207 0x47631189688237) (w 0xa32099c0f908f9 0x1468941a186de 0x7061878a188363 0x294a0e3c26b1329)) (q (w 0xe6c4c842898bf6 0x1062fd8040851b 0x123a100c3230401 0x147450d42c982f6) (w 0xc3e1b48a2e8607 0x1faa191c50d14e9 0x179c07340af815e 0xcd621a891c81cf))) (q (q (w 0xe2166c6850599 0xb3c05b403985fe 0xa9e00282a6816f 0x4a165c41d0595) (w 0xe7c0b6401380ba 0x276291809c82db 0x7ca167c05d067d 0x156405641f38bd6)) (q (w 0xcfe2d38600815b 0x17a1a4c6b900bd 0xfd402f43538d82 0xe06356805e86f7) (w 0x17a023c04700bd 0x191402f43898c7a 0xece1f5805e8743 0x17a1ddc3e500bd))))))) (q (q (q (q (q (q (w 0xfec02f43bd87fa 0xf861f6805e87b3 0x17a1f1c3ef00bd 0x192402f43e587ee) (w 0xb5616a805e87d7 0x17a1f6c45f00bd 0x1ad402f43ef8ac6 0xfd6358805e87e3)) (q (w 0x17a1fbc6b300bd 0x1adc02f43fb8d5e 0xff634d856680bf 0x1012022c69b0089) (w 0x54c00644018d36 0x100e2a4800c82a7 0x32042c0850019 0xe9c00640eb81d6))) (q (q (w 0xeae1d5800c874f 0x321d6c3ad0019 0xe94006439d873a 0x10162a3800c874b) (w 0x320eec1dd0019 0x74400641e183c2 0x360bb800c83a3 0xed2045c1590115)) (q (w 0x5642a5417782b2 0x7c60ac81f0876b 0xeba0f7c15903dd 0xe84054415982b2) (w 0x18c42318046875f 0x10761d083f48827 0xfea211c7991d49 0xb5404b414b8296)))) (q (q (q (w 0x100e2018b30812f 0x109e1d282d3106d 0xfda21bc1a300bd 0x2ff449c44398346) (w 0x60c27d44478266 0xdec1fa444d81da 0x11642898472889f 0xdc74881fa88a7)) (q (w 0x19b416e831288af 0x2a8c42842dd9bae 0xcac18d8c8110aa 0xb7405d884f15d2) (w 0x115c42c85e70442 0x2e2c301811d0556 0x1e0c29885431b2a 0x74c03c860104da))) (q (q (w 0x192a0e9c85d00f2 0xbc442e445788c2 0x7a22fc2210666 0x2ec22e44638f06) (w 0x1196300885c88bb 0x1802236c3a50d2d 0x7fc5da44738aca 0x10ca23dc6ef0e7a)) (q (w 0x18223ec37903ba 0x11fe36380618756 0x120636389831d2d 0x1fac00982c50291) (w 0x1b1c24087730fe2 0x56c0e444818c02 0x1a3c14e8531071e 0xe445a28623023a))))) (q (q (q (q (w 0x63c34186010d8e 0x5d45a48953080e 0x132c341831714da 0x7f4240839f0da6) (w 0x16742f2822518e6 0x56e23f86010a2e 0x21a400983010f85 0x18044c184c10f36)) (q (w 0x261415581fa831f 0x18042608627006e 0xab40c787fc806f 0x63e3638037080e) (w 0x4c3dc80050ccd 0x1fcc03088610f12 0x1804363818f02b6 0x1b4c1d5898c82b7))) (q (q (w 0x1b1c62086190d32 0x63c4848844831f 0x56c6d882191422 0xc1a0adc6c7006e) (w 0x261c3528805076e 0x9ac186866d0c62 0x2e944bc41c98d06 0xa7628b86a31aaa)) (q (w 0x14d403f843d095d 0x26ec14e407f8c3a 0x2d1c0e487e91782 0x1ddc40b86831c1a) (w 0xea4403880d0c0e 0x1b1c01b839f0756 0x34e20e4c60102b6 0x1b1c0ad81c9119e)))) (q (q (q (w 0x81c040415b9572 0x2ec24d82ab023a 0x126a0e4c15b0a86 0xe7c0e482a9023a) (w 0x9ba0e4c5430dba 0x1b1c34681c90612 0x72636e815b0176 0x2c64409426f91ae)) (q (w 0x18ac14542ad900e 0x36743f1426f84de 0x56c05d81c904de 0x12d46bb415b8d8e) (w 0x28443d941c98cda 0xa2e3d6826f8f5e 0xfd41f1847307f5 0xc06363815b008e))) (q (q (w 0x365c183c4f5082d 0x11c1a983f507c2 0xed41d381de871f 0x77c273846083bf) (w 0x19cc180820300ee 0xdd445c857680ef 0x10bc21581ab0b06 0x77e33984d70a62)) (q (w 0xed427384570935 0x99c17581df074e 0x1de339830100ee 0x77e27380bb0909) (w 0xfda133c3b307e9 0x11433944178766 0x1e3c1f3841909d6 0x2340d389b888af)))))) (q (q (q (q (q (w 0x199428f847383d6 0x148400b84330ef2 0xc341ac448183d6 0x122618f83fa86b3) (w 0x2732247c4bd1a4d 0xfec1fa857b0352 0x1484491449184d6 0x2a2250c5ff09ce)) (q (w 0x19c251c3e307c2 0x12a61778045013e 0x20ca255c61102a9 0x50a256c8010032) (w 0x198432f89ef0192 0x118458f864b04ca 0x9401581df09b6 0x13bc19b83430016))) (q (q (w 0x12ac1b384f509e6 0x1a0c139402582aa 0x28c3008bf11092 0xae25586011066) (w 0xaa051c3751501 0x46c44f402b85d6 0x234419854d0f8e 0x365c18384ef0146)) (q (w 0x9041c7802b13de 0x1734330865f04d6 0x184c29086010c96 0x2264015c02502aa) (w 0x1de3b680768147 0x13cc0ef809d00dd 0x23403b8da5000e 0x139c2f184a107f2)))) (q (q (q (w 0xac051808108c2 0x9429084ab097a 0x966c288ac800f 0x1be30c802b8932) (w 0xedc0b482b30185 0x14c4454835901a6 0x20ca03bc3730416 0x10f40a680771286)) (q (w 0xa5c424859f0d06 0x843018373042a 0x2004727859113ce 0x1264456887d171e) (w 0x18643e387a310da 0x1c0c1806f097a 0x1804015406f8c02 0x221424080070c32))) (q (q (w 0xff2015c06f06ea 0x7ac292808d08e6 0x2002037c4e70a42 0x180403bc8ad1b0a) (w 0x12ac25080070c32 0x13cc0ef40078892 0xb7c29e8313017e 0x2ec33983fb0102)) (q (w 0x41c128409d89ce 0x1d7428187130daa 0x7dc16b8639044e 0x287422c8a0113ce) (w 0x12442c8889f0a22 0x1e8c436887d1002 0x28e18f86190c02 0x28a05fcc730fd5))))) (q (q (q (q (w 0x12f431786030c22 0x28e30088ad0c02 0x9dc2d2846b09fd 0x25c1fd82410a9a) (w 0x87444f85111b0a 0x21f45c788ad0c22 0x12f430c80a31b62 0x28e2478601063e)) (q (w 0x2162061c3d907e9 0x1da064c82f0302 0x28c30c80bb0bfe 0x23203bc601091e) (w 0xfbc1f8873707f2 0x139c18f88010846 0x139c18f86730c02 0xc7c04e41078146))) (q (q (w 0x41c012826d0146 0xfc204ec6010c32 0xc443bc84a307de 0xc7c03b8673013a) (w 0x1de24780a309ce 0x28c273831f1295 0x1de03b86530c9a 0x22c3ba84eb0b19)) (q (w 0x74c3f7409d82ee 0x11540e383d6820f 0x95208dc06d06ee 0x9d45a68155878a) (w 0x2eb451b8e271602 0x206c015885d05f6 0x2c8433d867711d2 0x200410e8d850422)))) (q (q (q (w 0x22b443e85e500ee 0x180430c84990306 0x60613585b682d3 0x319c50086a10819) (w 0x227c2c885110072 0x606300887d0302 0x1bba0e3ca1d113d 0x103c6fd82f7030a)) (q (w 0x6161e28331081a 0x61441981c7144d 0x1e8c42e81810482 0x180443e85e510da) (w 0xac644881a8303 0x17940c181690302 0x22b403b861910fa 0x180425e8b8f0932))) (q (q (w 0x1e8c233801e8057 0x1264456821d0bce 0x128440080071036 0x12f45c786110056) (w 0x8440aa40078c02 0x6b45d68b0104ea 0xbec4f384150376 0x20ca0aac5e7043a)) (q (w 0x289c40d816998e6 0x167a08dc6010236 0x10ec08d85d90b22 0x12f45c7806d090a) (w 0x20042ff83f909ce 0x1c42e818302aa 0x186403b8499115a 0x1b52015c02b0c02)))))))) (q (q (q (q (q (q (q (w 0x190c0b3816b019a 0xf1c1e482ff056a 0x103c20a8215044e 0x2bb4419411b93ce) (w 0xb840db811b144e 0x60c0aa88010056 0x2e3c456800710ba 0x1dc3d1886d0932)) (q (w 0x14c43008619097a 0x19b42c0866e800f 0x20cc1e280a5000e 0x2e3c155826b144e) (w 0x20ca015c6010a76 0xf14024814506d6 0x9ec40d851f01e6 0x6dc44487c71602))) (q (q (w 0x87417d84150356 0x1e8c015880101ce 0xae300818310da 0x1de1b781a1039d) (w 0x9d412084610b99 0x2122052c21d0bce 0x2a0c6b2881b03ae 0xdbc3c78a8081cf)) (q (w 0xe343e380e71066 0x13ac23085cd0482 0x87405282f30ce2 0x2174290845d10fa) (w 0x14ec5c782ab0056 0x24aa052c601000e 0x2174052880104d6 0x2e3c15580070056)))) (q (q (q (w 0xaa2015c6010a76 0x86c1728207089e 0x11741fa80970c2e 0xaac015831f0922) (w 0x1c300853b171e 0xd9c1f484308057 0xe2404684ad07fa 0x19c4107881b0c62)) (q (w 0x1c4fb82f30926 0x60c27385910bb2 0x87429d8b8f07f2 0x29c430085211002) (w 0x1bc1c440978056 0xbcc00f86711036 0x17643d1800713ee 0x2e3c1fc84e70b22))) (q (q (w 0x1484400821d0a76 0x25c3e3802b14e2 0x1f1a037c60110fa 0x21f2052c601012e) (w 0x87441980a5048e 0x18043e3802b1002 0x83c1658430814b 0x206c17981d906ce)) (q (w 0x2945c7849304f6 0x4f402b853b0306 0x14842ce800710fa 0xac400821d0bce) (w 0x1f1c04b86010f8e 0x119c03740978c02 0x20cc69f889e80df 0x180443e8801014b))))) (q (q (q (q (w 0xdbc165828281cf 0x4f428f80e7058a 0x1674003802b00de 0x1be04b81eb0a42) (w 0x23433883fd0701 0x6ac511408d800e 0x82c2f382fb082a 0x3cc3b383431002)) (q (w 0x18042ce851f115a 0x25c4e088ac812f 0x222416740978c02 0x1e8c11688010542) (w 0x18ec41940e790da 0x5561db83c50237 0x6ac0db84550f8d 0x6160aa840e8303))) (q (q (w 0xb2427d41ad8302 0x1f1c0e283f90306 0x3dc0c281ab08aa 0x1794400887d035a) (w 0x61645685d90bce 0x5cc0d6c3390689 0x8c44198cf7078a 0x6ac57641bb81ee)) (q (w 0x148c4e58455015e 0x9b419381bb022e 0x71e1158cba815f 0x2b220fbc61d0949) (w 0x338409985ff038e 0x10541e282f31066 0x9b40578181081e 0x4840fa804c815f)))) (q (q (q (w 0x13606987ff024e 0x103c3e381b70375 0x102415d4181891a 0x22b40c083c502aa) (w 0x20ca057c0af10fa 0xb40be41558462 0x2bc48b815482fb 0x60670c8338815f)) (q (w 0x3cc24a8e69113d 0xdac64141bb8586 0x3dc0db830283eb 0x15c627420781a6) (w 0x164453889f6841f 0x87452d82748437 0xce20cfc395033e 0x212417d819f1216))) (q (q (w 0xedc1e283bf1066 0x22b432a88010f8e 0x25a0c2c185015e 0x61404bc1bb03ea) (w 0x1fe2057c0af1002 0x180400083c51602 0x13ec0498e98830b 0x28ac5b78405103e)) (q (w 0x3cc24a87eb05f6 0x24e30081850a46 0xeb40c2ce19002d 0x5a049c6010126) (w 0x24c05383ad143e 0x71451b87f8833f 0xb620ddc093014e 0x2dcc19182f70792)))))) (q (q (q (q (q (w 0x14c417441f59456 0x7140dd822b8a1e 0x2bc0cf8093014e 0xd02049c0af0c02) (w 0xedc5b983ad01ee 0x67e30083690bda 0x4b41d1822b1055 0x6ee0e288e1078a)) (q (w 0x101c0dd848d05c1 0x18020cfc601033e 0x115417041bb857a 0x101c20788e10356) (w 0x3dc6ae83448457 0x1bbc0ff89e684a3 0x9ce1a282ff0416 0x49c0b1807d11b9))) (q (q (w 0x9445d9827301a6 0x51c28d81c5082a 0x336441181b50746 0xf1c1e283bf025a) (w 0xc9c714822b076e 0x1644726826d08ce 0x67c30081bb0bb2 0x22a203ec0af0126)) (q (w 0x2ecc3ff81ff0ba6 0xbfc2ff81c70dde 0x1dfc41c841505e6 0xf1c1e483bf108a) (w 0xeb428d81c516e6 0x7a42be80a70746 0x18040cf807d06d2 0x180203ec0af0126)))) (q (q (q (w 0x154c41d8845019e 0xefc1db83690bda 0x169421e88c08127 0x1bbc0ff85e503fa) (w 0xd120b1c3c9078e 0x58c10582b513e2 0x105417f86011766 0x336413e81b7028e)) (q (w 0x1dec41181b50746 0x24c412812d105e 0xedc03e80af064e 0x24e13683bf078a) (w 0xeb407b8c5b04a1 0x24e1e280af0126 0x10140968ab91d31 0x2f9c1428364828f))) (q (q (w 0xe4c74c82051a8e 0x3dc1a28495080a 0x83c422419f875a 0x29c0cf883b0fda) (w 0xeb407b8147092a 0xe320a3c3bf076e 0x29a0cfc0571666 0x1fb20dac0f3040e)) (q (w 0x6ee0a383bf0d16 0x180417f8bb302c5 0x28dc3f887fd082a 0x1fca0b1c1b716ce) (w 0xd141058163146e 0x29c0db827d0746 0x51c1db81bb1192 0x48407d85c882c7))))) (q (q (q (q (w 0x28dc3f987fd0576 0x6dc0b180d30ffe 0x6ec46480a704fa 0x58e0a383c5076e) (w 0xd141bf82050251 0xe8c1c981b50f1a 0x58c41287eb025a 0xedc1e28093028e)) (q (w 0x1f603e80af080e 0x2bc049cb730c01 0x1014174407d80fa 0x2bc03e8129875a) (w 0x2194062881280fb 0x2be00088410f26 0x207c3bd88230189 0x3a2a057c0af100a))) (q (q (w 0x1b4c076814101f6 0xa41b885551cb6 0x148c03680af0062 0x1dfc61a87ec815f) (w 0x3a1c3fc412d900e 0xefc15683bf1632 0x2be23380af025a 0x21a440b80c51089)) (q (w 0x2be03e80af0f36 0xc8c0ab88bd1201 0x127c3fe83b7078e 0x6fc4448b731456) (w 0x155428688690f36 0x4b67148001105e 0x10140a0c3a505d1 0x205c096889a828f)))) (q (q (q (w 0x4b6057814700fa 0x2dcc19183c702a1 0x10546fa8e491c52 0x5460df850d0aaa) (w 0x1e4c01888890ff1 0x20aa0b1c15110ca 0x51c0a881630fee 0x6d651b87e882c7)) (q (w 0x204c00088050052 0x51c0df812d02c6 0x502014c07d015e 0x15d424f853103ea) (w 0x146c40985550a1e 0x119c02e8777038a 0xa4053805d1c2a 0x2932014c60100fa))) (q (q (w 0x1b4a053c079080a 0x180405381bf192a 0x33c155833e815f 0x150c24d88750a2e) (w 0x54455c86910d1e 0x2bc0688079037e 0x17b2057c60100f2 0x20bc1b880311d2a)) (q (w 0x22241db83c50ffa 0xb8403c80d116e6 0x314422840700ba 0x2bc43c88690f36) (w 0x5f422640af8c02 0x55c1358ba6825b 0x28ac71487e905e6 0x127c26b8a37019e))))))) (q (q (q (q (q (q (w 0x202c0df8ba50aea 0x50630085170eee 0x201c0a0840508d9 0x20344098555164a) (w 0x2bc40b8ab90c02 0x312014c07d0052 0x2be40d886d0f46 0x1034179865902d1)) (q (w 0x1f1c2f2887d00da 0x179c40085d900ba 0x240441940c59036 0x3140a0c3b7078a) (w 0x1f1c2f385d91002 0x1962062c81b00ba 0xdc412f8d6d00ce 0x7a0a3c40d05e6))) (q (q (w 0x238c44481e30452 0xd5a0a8c05d0442 0x212420681470072 0x5444008031015e) (w 0x21b40628a6f1066 0x206c02e87c70f46 0x51e3d18356815f 0x51c32e86a11401)) (q (w 0xc405781410b22 0x29bc41981511002 0x206c02e87c7018a 0xa43d1886d115a) (w 0x18d4140402980fa 0x227c2c88a1d1402 0x21b41a380050f8e 0x8a4136802910ba)))) (q (q (q (w 0x22b40b488ad0b22 0x2be002816880fb 0x316456802910ba 0xf5452b80031369) (w 0x28ec082856b042e 0xe52583151482 0x50653182d31091 0x1e8c44f80031066)) (q (w 0x9b4014885d10da 0x1f406287c7115a 0xe45687a306ae 0x1f61cd89551cd5) (w 0x2122062c25d1031 0x1f1c69a87351ad6 0x10c20a3c00506da 0xfd20a8c3b307da))) (q (q (w 0x22b20b1c04706a6 0xa745648bc107fe 0x2c641db83d31dbe 0x17ac341836f0f46) (w 0x227c2aa80051002 0x2d8c1a1887d074e 0x284440d80f303b6 0x5a6002880106de)) (q (w 0x5f618883530861 0x5cc42483b910b9 0x215402e88128377 0x7d602383f483b7) (w 0x2122103c3890935 0xe241fa420f9d66 0x1eec62a87f4842f 0x2bc4100813b0ad2))))) (q (q (q (q (w 0x31542694201843a 0xe2a115c3cb0fea 0x946469814d0d0e 0x210a03fc4d900fd) (w 0x41413b81f31cca 0x3f602b80fd0202 0x1164122827904ed 0x2b22080c10f0daa)) (q (w 0xda4087c133142e 0x279c0fb896e83e7 0x141c46e812483ef 0x1ca40fb8215044e) (w 0x105412ec2ff04a6 0x22b2139c1c50a36 0xf0467b8273128a 0x206c0f988330786))) (q (q (w 0x21b43d187c700ba 0x4520f9c87d076e 0x7a422a89270332 0xd1208ac37700da) (w 0x20045d188490302 0xd0c1b583771066 0x6660dc850e8303 0xd6c0d3841704de)) (q (w 0x40c22841a78342 0x2842d885ab0cae 0x108420c81a70b9e 0x377413687790612) (w 0x28631386910d32 0xd241c4833f0d21 0x188c40481bf0052 0x69e4cf8497076a)))) (q (q (q (w 0xdc19f80950711 0x15cc31186030d22 0x230470b40378a62 0xdc1a48bb3162a) (w 0x34142bb857309b2 0x3a4440685eb0a2e 0x202c40481bf034e 0x188c29886030eee)) (q (w 0x204a01bc497076a 0x2564068517121a 0x155405085f10d4d 0x6e43d7836f1026) (w 0x14c434180950356 0xc0400788050d8e 0x2541d98216812b 0x201c180800f100a))) (q (q (w 0x3a4401b86c70d32 0x25624b83b50c46 0x201c18e8a6907e9 0x201412586230d32) (w 0xc04363838904ce 0x28624b83b5006e 0x15da0d3c4e90ce1 0xbf40de827b0166)) (q (w 0x2ce42f080e51876 0x59400e83348357 0xbd416d41e99766 0xa7c12483d10c6a) (w 0x18740f481bd1876 0x361c59c8d8512de 0x205c10e87771016 0x6f42868086837b)))))) (q (q (q (q (q (w 0x101c298860308ce 0x1a6440380a1012a 0xdc18086230d8e 0x204a043c497076a) (w 0x4f40fd8631196e 0x28404a8087101a 0x188c36383010bc2 0x125c1da826d006e)) (q (w 0x21e2868c0c806f 0xfda04ac5590b79 0x28621887bd07de 0x41a0dec3891645) (w 0x188c03c81fb04d6 0xaac24b885d0c02 0x208451382dc820f 0x47431180790002))) (q (q (w 0x215405d885d0c02 0x41e01482ab020e 0xd7208ec3b707e9 0xf641ae41e99d5a) (w 0x10141a4869284df 0x22b40148273875a 0x1ff2140ce1904f3 0xd7a141c281091a)) (q (w 0x295444d428586f6 0xa7e45683a3108a 0xe4c4c98615086d 0x103c1db83b9108a) (w 0x8c4417829f0052 0x1f0c45685430936 0x6fc14087fd0506 0xe24227428184f2)))) (q (q (q (w 0xa0426388ac8507 0xa7e515851e8503 0xa7c27d812b1139 0xbec064836b050e) (w 0x101c079848d0ffa 0x9e2064c28104f2 0x3243e187fd143e 0x2de41a4868e8257)) (q (w 0x4ae118812a84f3 0x211445683490e61 0xa04095882f14aa 0x226c06487c30052) (w 0x4ae18584a28193 0xb42140c1e10151 0x64023429f8766 0xaae1fa82a18c62))) (q (q (w 0x202156c515156d 0x31e1508081818e 0xd4c1f883ef039d 0xaee1c0858a8567) (w 0x163a019c5230065 0x2de4467408d811a 0x22b406488590d8e 0x1cc40b686988193)) (q (w 0xde449d86be82db 0x8cc727830d000a 0xca423a42338bae 0x36422c80ab0da2) (w 0x135c46a887909da 0x88c10986711222 0x419583890416 0x205c434879b0a1a))))) (q (q (q (q (w 0x45c13680c9092e 0xc0418682331136 0x1640028379105e 0xc5c6c786910756) (w 0x32440b8699108a 0x1645ee87c280b3 0x211418b86910756 0x16606488170d32)) (q (w 0x211402c8a110ff9 0x16606488170d32 0x2c1a119c3bb07e9 0x2de402c42bd849a) (w 0xef42b240598d8e 0x342164c3f507f6 0x180402c88591456 0x2fbc2af8a40859f))) (q (q (w 0x3841a842d1990a 0x235452083c301b2 0xbdc16842d7816a 0x21a43cd80d1059e) (w 0x21640648601102e 0x2644ff42cf80b2 0x236419682230426 0xc5402e88690f36)) (q (w 0x21641dc80c9102e 0xb3c422815900b2 0x26602c80c9041a 0x2164014840504f1) (w 0x29cc1cc427980b2 0x1ff41b88a170346 0xdec22783f7146e 0x20bc13c8159037e)))) (q (q (q (w 0x1743e1820d0132 0x3243008029102e 0x205c03c805910b2 0x28c400640598192) (w 0x3b40964099805a 0x22b2064c1830a3e 0x2794142405980b2 0x16241ce8098825b)) (q (w 0xdbc5404099889a 0x5dc08889988347 0x8361b782c5039e 0x27ba13cc37b06b9) (w 0xa161d9836d1492 0x1ef4167c3ef082d 0xfb40a8c28502a2 0xf9420e428586da))) (q (q (w 0x1a4a16cc0a905a3 0xb4451842db875a 0x13ac1f7800d0152 0x4e42c78589005a) (w 0x60c076851f089a 0x2002006c13f063e 0xfbc16c402d8c02 0xc7c2c7858909d6)) (q (w 0x25bc26485cc85b3 0x161421d823b0a9a 0x9041fc84e709f6 0x1454694827510fa) (w 0xc7c40d80f7113e 0x1bec02e81830c02 0x8742f3846505f6 0x200211dc00d00b2))))))))) (q (q (q (q (q (q (q (q (w 0x1743f48017131e 0x3411d87ef0f5a 0x30e1f580c2801b 0x113c1bd81e90731) (w 0x8ee1de80a883d3 0x16dc22e84b90c5d 0x86c02380bb03be 0x220c0f440bb8092)) (q (w 0xdac01a8495021a 0x16b440d403581e6 0x1b4a0efc0590c02 0x86e18f844f11b2) (w 0xf5c43e87190271 0x18041c483a10826 0x227c10d82dd863e 0x206c11081df1066))) (q (q (w 0x77e02c800d0c02 0xac16883d705b1 0xc7c28f8059135e 0x227410180808437) (w 0x239c01580df068a 0x2124086820f063a 0xa841a380f30436 0x3423281df00b2)) (q (w 0xc7c01a402b8c02 0x77c01586011066 0x174361400d801a 0x28ec44f402b8df6) (w 0x139c05d827a806b 0x9d443e824107f2 0x8742f386fb1a52 0xc7c17d860100b2)))) (q (q (q (w 0x360168465001a 0x8f2040c25b04dd 0x2ee023826b0c96 0x322086cc7300b1) (w 0x60c09c82d90762 0x77e18f851f027e 0x32101c10d1035 0xb4c369421b891a)) (q (w 0x20cc01882dd089e 0x80c35d831f03be 0x119400680590436 0xfbc2c241df8f8e) (w 0x11c22e8423000e 0x2a5a003c4e7063e 0xd120ddc1bb0672 0x6ea101c33919ee))) (q (q (w 0x45c02e881b01ee 0x6ee006846503be 0xc7c17980390175 0xe408e840a8073) (w 0xc7c43e84610826 0x1240924039913e 0x139c0038a710906 0x41401c83f90bfe)) (q (w 0x6ec0db889f0a2a 0x11940ef8059001a 0x1c0aa881a800f 0x119400681df00ba) (w 0x13ac04640078c02 0x7ac1f683e30946 0x70c10b8b44801b 0x23616a83f48073))))) (q (q (q (q (w 0xf8c3bc851f0019 0x2ee37d8007001b 0xdd408ecc731035 0x1bec05d82a10566) (w 0x2ee00380591002 0x162a0ddc3a104cd 0x73c15983ef0cb6 0xecc1b7843100de)) (q (w 0x2ec37d883303d6 0x2ee00383ed00b2 0x227a0e7c017053d 0xeec08f41df855a) (w 0x130a08fc3f7076e 0x124c04286190876 0x944b78b8f10fa 0xe24209881b0152))) (q (q (w 0x113c4fe82d102c6 0xecc1f7821d07da 0x227c03782ad1066 0x16405d88010a9a) (w 0xd9c2624025800e 0x944248a111036 0x227c15688330766 0x45c003854d07de)) (q (w 0x20ca012c0bb1002 0x9420b83ed023e 0x9600383ed0176 0x147c042c3791a41) (w 0xe7421740bb83da 0x31cc3d8411f8312 0x7b6369880682c7 0x1c01283730239)))) (q (q (q (w 0x1bea10bc83300b2 0x227c62f80bb8176 0x28ec05d421b9066 0x212418e83b7113e) (w 0x9425188330776 0x7ac05040bb800e 0x145459a40a187da 0x96e1f68a76847b)) (q (w 0xfc412d83a113dd 0x227c1f68105047a 0x85c05d80a10f8e 0x28600380251066) (w 0x94050836d02a1 0x1e300800707da 0xbe421f8647113d 0x78c0df8a2b16e6))) (q (q (w 0x238c00f85170452 0x16440d82210bce 0x9643687a3000e 0x26bc13a8241018d) (w 0x179c41982fb043a 0x22414340a180b2 0x3cc2f380a106d6 0x217402c87c7004a)) (q (w 0x3f409240259002 0x1a044c5e700ae 0x2004012885d1996 0x18645a8868e804b) (w 0x179c40484051882 0xb6c38086908143 0x28405dcb6516a2 0x2860128059017a)))))) (q (q (q (q (q (w 0x3652063cd8503a5 0x1a4434781590506 0x2084063861916a2 0x232063c80918e6) (w 0xf341a7408d8296 0x641258275016e 0x2a4c6ca831d011a 0x2f045c586910d1e)) (q (w 0x1c4108b510542 0x2f402c85e70f06 0xe241644151804a 0x5c45c5868f1b2a) (w 0x31c0798151092a 0x16400387b50142 0xdc59140a1804a 0x129c706868e806f))) (q (q (w 0x16401284050692 0x28417d80071456 0x7d2063c02504e6 0x31a0a5c0470296) (w 0x28600380a11c32 0x31e0dc8d8702c9 0x32940b382b91a51 0x361c06d80d5029a)) (q (w 0x36144b7861d018e 0x36543018389011a 0x2a4c5c5868f0a62 0x202405d81b91ae2) (w 0x1e0c4268b5108be 0x1640508ccb043a 0x1fb2046c025000e 0x101406882db031a)))) (q (q (q (w 0x11e443d81f48143 0x2a5434840bb8ee6 0x2ec3f48017018f 0x1c02c83490142) (w 0x9604687ef004a 0x152046c349018d 0x3ac45140318062 0x236413c884880ab)) (q (w 0x474419837104be 0x206c11287a308f2 0x1c42e80550143 0x201202ac02500b2) (w 0x8ea05dc7b100ba 0x1ae187863b00d6 0xd1c068c203041d 0x103c1db811b01d7))) (q (q (w 0x206c07b81c5019e 0x3ac207411b80ba 0x17440d80f7038a 0x4760f9840e81d7) (w 0x20cc670808100d6 0x206c08d887d01d6 0x1543e3805d038a 0x9b4003805910ba)) (q (w 0xd245264055804a 0x154040c40500d7 0x1764726847880ab 0x23a41db867b03ea) (w 0x5aa075c3490126 0x7fc2218533003a 0x279c4b7861d0572 0x18e200ec0cf037e))))) (q (q (q (q (w 0x90422185c10916 0x89c15b82950b3e 0x1ca43b1801d0416 0xbfc12986ef0dbe) (w 0x17fc1e083c305e6 0x90c207841500da 0x6fc06785910bb2 0x1ddc003805900aa)) (q (w 0x7601286bb1016 0x3ac00e8de103e9 0x1c02c8055037e 0x52405d401d8692) (w 0x97205dc05d18e6 0x692075c2f71726 0x35424f81c10c32 0x2dec0c982d10152))) (q (q (w 0x90c07583dd02fe 0x7d406785910bb2 0xbfc1c18093076e 0x34e4485815905ee) (w 0x1ebc3bb880b0096 0x941a4801d0176 0x1c02c8055037e 0x1f1c02e881a803b)) (q (w 0x1c02c801d0142 0x274404f401d804a 0x2860e081f08127 0x2ee00e848d0049) (w 0x85423785070249 0x62c066811881ab 0x59c0b58e4d1c26 0x279c10a8227056a)))) (q (q (q (w 0x17642c881bf081e 0x3342988a4c819b 0x52a066c1bf082a 0x150c10340eb8692) (w 0xbcc34781198cda 0x3ac06684150c32 0x3ae2ff81bf0692 0x46e01281150039)) (q (w 0x4760df84670239 0x94c09280db1c8d 0x20cc1e181051a4a 0xbfc5b983b70c76) (w 0x1e8c3e3889f1216 0x6fc136811d1172 0x94075811b08ce 0x1c02c801d00aa))) (q (q (w 0x6a43cc81c881d7 0x9ac02381f507f6 0x326a08dc0250692 0x1a3c0fb85310e52) (w 0x103c30c851b056e 0x3343c487b9082a 0x6fc1a4811b019e 0x3ac003805900aa)) (q (w 0x110406a40cd8176 0x14cc158847b03fa 0x17c2a685730aea 0x1f1c31d88330786) (w 0x2dcc70983b70f46 0x28ac17b82ff00fe 0x33c28b85e5037e 0xabc0c9873c80bf))))))) (q (q (q (q (q (q (w 0x19bc5b984d70aea 0x28ac17982f705fe 0x187430d87a310da 0x9ac023805f0c32) (w 0x33443e8517019e 0x6fc01280590176 0x3ac003801d00aa 0x8942338462803b)) (q (w 0x7402c85d91012 0x217400383490296 0x2e2c050405f803a 0x3cc22a8523192e) (w 0x286136892500da 0x17e012811500bd 0x329205dc5d906ad 0xe1411c82c10c3a))) (q (q (w 0x1640b385710a5e 0x3360dc851b0f06 0x14cc29a84430471 0x2c40598725019a) (w 0x93428286cd00f6 0x3fc092860901b6 0x4147428d251562 0x16440dc884d0f06)) (q (w 0x146c2ec8b91063a 0x9b4410885500b2 0x941a48d711526 0x1ed400380bb1012) (w 0x1543c1846700be 0x94118801d00b2 0x1e0c23380bb1012 0x7442e801d00b2)))) (q (q (q (w 0x1e645c5866c80bf 0xd240fa83fb0352 0x217402385ff0163 0x17e00e802500be) (w 0xdc41bd843903d1 0x5641128a411042 0x249443340b39012 0x9b41a48d710166)) (q (w 0x1c00e805900aa 0x2ce00e885d004a 0x208205dccb30f69 0x215422c844716ee) (w 0x1ed401280070a2e 0x213c05980bb1012 0x7402c805500be 0x11c13580b080ab))) (q (q (w 0x74012805510ba 0x17fc0498430803b 0x11f2012c30d06a6 0x1b1c1d5842d0256) (w 0x5da023c1dd06f2 0x15941f8405585a2 0x24c04f81d50742 0xc341a985ff004a)) (q (w 0x740368379000a 0x2440054025800e 0x24610f88e880bf 0x20640be870d0151) (w 0x6ec049c36f0766 0x162059c3530163 0xd4c05887e9017e 0x16205dc01d004a))))) (q (q (q (q (w 0x1dec00f40bf8b5a 0x16410e85d9017e 0x128c3bc81a6817f 0x279c30c83f507c6) (w 0x336150821d0d8e 0x7405f88051036 0x2c205fc05908ce 0x15416240cf8d8e)) (q (w 0x2fa02ac3530126 0x2ee00e80bb0166 0x2fe00e83a71125 0x2ec00b8a95119d) (w 0x2004012801d06a6 0xcc2514025804a 0xdd450582f30856 0x350a019c6c70752))) (q (q (w 0xea414f80330d8e 0x4240ca40338d8e 0x9d405b81af079a 0x186c3d18849113e) (w 0x176400c824b1b0a 0x2c441940d5843a 0xcc1a981d701aa 0x16405f8025043a)) (q (w 0x9605d801d000e 0x1fa2019c3090861 0xeac02382c50122 0xebc1fa40478d8e) (w 0x2ee36388f5140e 0x128c20d806715a1 0x1b1c4bf80bb07c6 0x741c88379000a)))) (q (q (q (w 0x3566c08058817f 0x186434784f5017d 0x35600e86c701aa 0x31cc06a80b10fd5) (w 0x2c602c801d0d8e 0x79c04f84f914c9 0xf8420d8067010a 0xc3400286c70946)) (q (w 0xe44078808b0176 0x250469c80bf003a 0x101c02380b10fd2 0x11e00e86c700b2) (w 0x1b1c6c2891503f1 0x33c033c059003a 0xe440fd4085803a 0x20146c282a10c32))) (q (q (w 0x9b409e8085019e 0x940038059008e 0x206a023c01d0d8e 0xb12042c801015e) (w 0x21241a98055073a 0x25bc49a8a111066 0x206c042821d10fa 0x9400e8059008e)) (q (w 0x11c459801c808f 0x74442804680ab 0x7fc1278e80808f 0x16440c88edb1472) (w 0x2002042c61b08b2 0x292023c055008e 0x154023887d0166 0x9602c801d004a)))))) (q (q (q (q (q (w 0x10bc1fb819d0501 0xd4c1dd839d05a2 0x10ac0ce82e2808f 0xe7411983f7085a) (w 0x31cc3a940558776 0x27e1d584070292 0x27c052c2f10665 0x34e204fc407044a)) (q (w 0x2c61d580af8d8e 0x5240b1409f813e 0x6f433640bb9966 0x3562ff8e0d017f) (w 0x9440b3807b0455 0x14c4301898b029a 0x202c3bb868f1646 0x1fc706807b863a))) (q (q (w 0x6e436380d5101a 0x20141c887e9061a 0x1ebc4f38215044e 0x1c012809f0176) (w 0x34e206ac01d00b2 0x35406dc807073e 0x9404f80bb0d8e 0xaf206ac059003a)) (q (w 0x2034010807b042a 0x1b1c1c880bf0bfe 0x18643f4830d0372 0x201406a80db0c3a) (w 0x27c05d87af0d8e 0x1c0128059003a 0x99c31882be8043 0x176401083b306da)))) (q (q (q (w 0x27c05d87e90d8e 0x8600e8059004a 0x19a03dc21d0149 0x101c02c807b0292) (w 0x2032033c01d004a 0x1ee10e8935019a 0xe2404fc3911645 0x25bc03d880504ce)) (q (w 0x1b1c010821d00ce 0x8fa010c059003a 0x11c3bc809102a6 0xb4c4248cb3073a) (w 0xc3402340678f8e 0x84033881a80f7 0x86012801d00b2 0x72033c1e10945))) (q (q (w 0x10ca048c0210e06 0x19e1d3842b00ce 0x944235834d0249 0x164416685c10b7e) (w 0x236a052c5db063a 0xfc205dc31d0fea 0xeec14640cd9442 0x128c0e8842c81ab)) (q (w 0xdcc033830b0f7a 0xecc0874067874e 0x19e033880081b7 0xa6c0248d6f024d) (w 0x128c06640498bfe 0x18c405d80ab09ba 0x6e44c580a50daa 0x13ec0698ec8814b))))) (q (q (q (q (w 0x1fc05285310a4e 0x89c21d804910fa 0x279c2cf820b042a 0x1e8c0dc83530b22) (w 0x1764186837310da 0x33dc02440a58a36 0x21f4042889e8157 0x6e418e80a50156)) (q (w 0x2004186837310da 0xd4c03387c70a36 0x2160998ac880cf 0x2122052c37301b5) (w 0x294419806701aa 0x7400383531002 0x1640488021004a 0x11c5c8884880cf))) (q (q (w 0x9d430d82f3016e 0x17643d187c71b0a 0x1d4c1258019043a 0xe9c2038353053e) (w 0x2ae18e8200814b 0x67c07d82a51949 0x20cc1d9836706be 0x25bc2ec8d870156)) (q (w 0x2f7c6c2861d043a 0x20ca055c1b90a36 0x21241dd89fd0556 0x1e8c3e3886d0156) (w 0x2440338353014a 0x1c02c80250042 0x1ef40624021803a 0xa02012ca8f192e)))) (q (q (q (w 0xb9c003406783a2 0x92003c01d0042 0x6a00ec06d02f6 0x6e11085e7134e) (w 0x10bc1ca81530ef1 0xf7c179811e8043 0x10144e289e6804b 0x1d4a048c85d00f2)) (q (w 0x1a052c8330756 0xedc58c40ab8522 0x23946b688370bda 0x2084027825f06e2) (w 0xa43f7826b0156 0x3a405240b7800e 0x1a42066c15b018b 0xa404840d5884e))) (q (q (w 0x1a52048c00700b2 0x3ae1d586c7080a 0x186407580031001 0x1c112809113ce) (w 0x227a001c0590bb2 0x109c34940eb82b6 0x217408380790806 0x3c6003802900b2)) (q (w 0x56c05281411001 0xa402c810d01e2 0x352001c003000e 0x1864014885d00f2) (w 0x35602c80071652 0x3c61d586c70589 0x1de413a82410341 0xe741ef842905e6)))))))) (q (q (q (q (q (q (w 0xdbc0ee80f11092 0x6c06a80a501e3 0x28442f38029022e 0x6e02c8225000e) (w 0x28442f38225031d 0x16447268356814b 0x366c4ed40d58bce 0x9144758b0d107a)) (q (w 0xe3402b812f05ea 0x146c09d80d51926 0x39345e080a50f8e 0x2ca430e85e70b22) (w 0x894003896f086a 0x89400d809100b2 0xa40e9401b80b2 0x332048c01b000e))) (q (q (w 0x2844014822501e2 0x6c02c85e7000e 0x117c17040918122 0x296003802900b2) (w 0xc5404789a3072d 0x56c3d1801e811f 0x1c04880a50036 0x33602c82250bce)) (q (w 0x1bbc108872303fd 0xbd40d982550e42 0x334649838d033e 0xe74047875307be) (w 0x212428d832f0276 0x56c3d1886d0f8e 0x28442f38029044a 0x29400d800700b2)))) (q (q (q (w 0x264064401b8122 0x1484138851f01da 0x4fc136805900de 0x2461d58540811f) (w 0xc00d808f08c9 0x142047c0070052 0x2124179839d0f8a 0x4e443e8a111a52)) (q (w 0x9b4300806f0a42 0x119404786fb0312 0x16401480030036 0x2c44044003800e) (w 0xc00380291036 0x17642f380b68007 0x14cc056401b80b2 0x1944047c6d10aa2))) (q (q (w 0x7f433c831901c2 0x3214195833310e6 0x6c00f851700fe 0x164112884d0f06) (w 0x6e00380290006 0x744ab802f1221 0x1b4291830d06f2 0x179c0ad887d1002)) (q (w 0x1642eb85d90bca 0x1e4c00f401d800e 0xd5200fc50d0a2e 0x1e4a017c0e1011e) (w 0x7c017803b1d16 0xc6418d84350c3a 0x32040fe8c410cf2 0x89400e88e90666))))) (q (q (q (q (w 0xc00d800700b2 0x1e0c00982e08037 0x4c3e3401d909a 0x63a00fc7a310da) (w 0x7c18085d911b2 0x164112801b003a 0x6e00380290006 0x7e00d8305000d)) (q (w 0x116c17e80150dcd 0x545c6402f84ee 0x6ac29983350e7a 0x204a00acb4701ca) (w 0x18744cf80151d2a 0x36145e081ed12de 0xb143f4839f043a 0xc00f8805000a))) (q (q (w 0x1644363880b0eee 0x202440d83010bb2 0x16400d80070052 0x7dc30e890e802b) (w 0x176440589e703fa 0xa4404881b0602 0x18a01dc059000e 0x82c14d829300ca)) (q (w 0xc34406803b0bfe 0x1c014880906da 0x1944131867c8077 0xb32032c59100c7) (w 0xec03f80650c66 0x1ddc23481ed0d06 0x6e45d985911016 0xa4404881b0602)))) (q (q (q (w 0x40201dc059000e 0x49406581ed167e 0x1bfc02b85190d32 0x7fc4b78651066a) (w 0x2f045ef86190c3a 0xec3f48269043a 0x6e45d9801f100a 0xc00a87af0096)) (q (w 0x1764363880b0eee 0xa4404881b0602 0x5602c801b000e 0x16200dc60d0be5) (w 0x7e003868300c6 0x2a041db821b0ee9 0xc341bc860102ee 0xe1a01dc0050412))) (q (q (w 0x832025c0590c02 0x163c275804b0f1e 0x1804290806f0a3e 0xc01d81eb00b2) (w 0x54003802908ca 0x1bec65980588077 0x1b0c01d8003002a 0x26c0f74003802a)) (q (w 0x10ac0b6819b0802 0x101459d40158b6a 0xa4001885d075a 0xe9c034403b800e) (w 0x3dc5b180c48097 0xa401d83a70096 0x11201dc0070006 0x19d4215861105de)))))) (q (q (q (q (w 0x12e18686c71952 0xf3c2fb801b130d 0x3a54027401b863a 0x21342c8812f0036) (w 0x164003807f0f06 0x15440ba8afc8037 0x247c18e85f7130e 0xc3c09a8640809f)) (q (w 0x6c02788211396 0x5c4050884f00fe 0x21741708abf1526 0x9b401d8059109a) (w 0x6e00380290006 0x1b62027c8670f8d 0x9b41d484d500be 0x9b40b7801b009e))) (q (q (w 0x6e00180070052 0x186430e89890129 0x3a5435189e70c66 0x215434185550a1a) (w 0x208424a8a9302e2 0x1e0c42680070156 0x13e02c800301e6 0x16bc054829d18d9)) (q (w 0x3ec08882651782 0xf4c1e8835f06ba 0x15542868b19076e 0x125454988550d06) (w 0x13c055882106d6 0x2f43f780f30bce 0x1643c1885d05c2 0xc00380290076)))) (w 0x4f8036 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,69825498636343),(1,1867956),(2,106115154387097),(3,1867902),(4,9445795941159391469737),(5,1327236),(6,869299741711646816),(7,56628808704041),(9,38386973738381490360885254),(10,23386847504291288668365832865155043829648942964765),(11,103915996905512),(12,60480052191273),(13,125355667759128),(14,58034047723711091374989341),(15,310355132890739022151132782000362651590662),(16,77378373754336014912192540),(18,77378373740822461143195676),(19,1026932878649893001),(20,15301861441),(21,98966247833665),(22,11275075624),(23,17281708410714647027670251596778078232),(24,6235688600989103472694),(25,9445602264933327036576),(26,1134941194649223193),(27,66800678615991598130208797),(28,633890589118893331440200319016),(29,15301615644),(30,12214247431),(31,125906966872128),(32,1031424931324518553),(33,13423403111),(34,1076488965479981159),(35,869297544231895068),(36,4077219946978830127828979188760601),(37,5132024096773364943657273098494055),(38,3671485070991720943480790923345945),(39,125357211263000),(40,869298094726381664),(42,9445602263284059193372),(44,1867876),(45,125907034874009),(46,4362510361),(48,140754468479004),(50,1360489753949801681495127323277467905777934342),(51,106114550341660),(53,16980344958),(55,995401631796076640),(56,900803498022609028),(57,58337681351871520808796200),(58,900812294652502148),(59,7121298996997542584416),(60,17249050677),(61,869297543762133020),(62,76169447921208387429539989),(63,454916893846347805),(64,16979574812),(65,8117540251322488234020),(66,1135007723559395490),(67,572010485164728400),(68,16783288479588879283423548496937164816),(69,112159649464349),(70,1139514071093067816),(72,139101173710876),(73,869295345074643070),(74,172883715272948066174305870556648239022086),(75,9297974248803330957353),(78,343038525085176490254006624308312937332765),(79,1139539361538670644),(81,1067474621144481888),(83,16978976796),(85,1026926274666823735),(87,1139516821214756916),(89,106115154255998),(90,2435262985793991778310),(92,9334921799932655869977),(93,8032089238643607263373544313110532),(94,1026926279431553061),(95,633896635297680047362733490228),(97,1153050709505466494),(99,1153060605445603368),(103,1139516820878991486),(104,623976792603106668564714086428),(107,990902431892947040),(109,76169447907697038791614590),(111,990899682308989024),(113,14499266955920822910980),(115,5111734257110592791432958703050805),(116,138546988720183),(117,106111395741782),(118,10268876828),(119,6493974569610130817120),(122,10805059625),(123,12147925020),(126,141574247927589989680047260240112043352080),(127,3247018787734594723859),(129,1139541563380900010),(133,17614238560735380040744109782501294086),(137,10604445847),(140,77380587570814634455072894),(148,16980025372),(150,463045192032510336915808641097),(152,855785096552390808),(153,100617462030469),(155,633896635297198113818187014176),(156,1153042464376094816),(157,468396903651024913),(158,1049464070926041191),(161,7121298997547969658976),(163,623980117222897557053779648541),(164,139100503080984),(167,1135017067461533751),(170,138550613188662),(171,2576138394884965890809283632824326),(173,139101173964902),(174,129207985578148),(180,623980117222825515953356021819),(184,1157564205341581376),(185,1135009370879803447),(188,9445777926760680521824),(192,623976489744390408809808142401),(193,14831845404),(194,6973684503760251396125),(195,756674562896617512),(203,1031425481885515816),(204,4685909894469454635033),(207,470472526531647616034493693977),(209,7121298996998213673056),(214,842272647127662620),(216,8560190076241860485289),(218,810740296265924640),(225,1153040265621274720),(227,70124486763725866671612067),(229,1876070),(230,237703832053155936910962720774),(231,77378373722806967954554920),(236,869298094457921632),(237,105565196566553),(239,138544773783577),(242,9297969753448497152008),(245,106113677860960),(247,5940563244048148340765),(253,77380034168492422027870305),(254,58830852235300),(255,1769974583719051330),(260,869298093518168160),(263,1135009372893093951),(271,869294787197820956),(291,3800358072196287201305),(299,4706014259680241662268149599502485),(300,869294245227552870),(304,57430765657768960929833112),(307,1153052359444062334),(309,15637749862),(312,990902431893364832),(318,13422501913),(319,100617462030484),(322,869295344738877536),(323,824258248618221716),(324,129207985676457),(325,837768498012946456),(327,103366375415961),(328,864760953953583159),(331,869297544769216608),(332,13422559304),(335,9445602263833748349054),(336,131400095686697),(339,69218382739866198042026080),(342,51682885427225),(349,633897541549340921010334974048),(353,138550679953505),(355,106115154485276),(357,71335183515813066667647072),(359,9445602261083358216288),(363,19949674348098083476447238),(368,105563317854232),(372,16980345020),(399,17248010336),(400,139103590645813),(402,468429892020183076),(410,3911115109379162546180),(412,103916399665180),(414,240180317295729885810335465476),(415,626469599672528091753164054560),(420,17249050750),(421,3837386676579804274711),(425,17248559230),(432,109962437927015),(433,786518),(452,16040943742),(454,328785315336847385),(456,16980222145),(462,106115557187612),(464,16040452222),(466,139100906020892),(467,106115557138460),(469,139101174472732),(473,106115691372670),(474,1135028615823237149),(493,9335083931177501327415),(502,141300197212256),(504,1153052361390276734),(505,122602459422793),(508,14564270176),(511,1031424932129742981),(514,16980353052),(520,69826371133531),(527,56630687899670),(546,1459221259950268420),(548,1876169),(551,1153052359041409150),(552,15705350341),(553,31435871731112847029248008),(555,42540042523427078370521400097104519264),(562,12885688384),(571,139103590645953),(575,16980123676),(579,139101174407264),(580,130856782905440),(585,29139809837081),(589,1917132),(591,436900846807654432),(593,106115691053182),(596,325348827401290810495617364372725725077607),(603,1044961022464073892),(615,8117468220120018092129),(618,1139516820744904867),(627,14027399264),(629,14026940512),(632,8117468195930493427781),(652,3578997135614385790996),(655,14563876960),(656,17248559200),(669,14832738400),(687,1967557159286397832114633198157830),(706,9445732885817342951520),(707,8191345279406278180960),(730,77380587377131809911677088),(732,138549337989269),(744,819754096751550516),(763,69822948237354),(768,2072672),(775,48384350363679),(790,100615582302248),(808,1783483732595408962),(814,56631157776457),(820,38551851406509712621966464366888673377),(831,42540123653067608339101475412367958113),(836,8744810659159710703764),(844,1153060608667033787),(846,864790645599371318),(853,14462684238689358585862),(861,6641589058989466239028),(865,12080382004),(866,6198790609240445919256),(872,14499438098204019703812),(874,14647012050793696116740),(878,16980123836),(887,1765436344710070278),(892,106115020029976),(893,10201333784),(897,16980123829),(916,3252549),(931,10872717379),(948,109962035494984),(960,2109620689871344523598971118075908),(963,1153060608599924917),(967,106115691372688),(976,12148088997),(1007,1031434826929086567),(1019,572010483352526877),(1023,12148031637),(1036,106114550341785),(1069,125906699329684),(1075,101167217844377),(1077,70126146975193350909665413),(1092,38385830035745321546653702),(1097,106115490029721),(1098,14610114065644726198278),(1106,15369412773),(1107,869295345544495252),(1120,2576128490155725788161253572739078),(1126,3800358068347996520473),(1130,3691421716),(1132,3959857188),(1135,3959857172),(1136,53330676531225),(1141,3557179433),(1150,13423018073),(1157,35737349365785),(1176,1139539913710575785),(1180,105563988983872),(1203,7010591510957722460310),(1207,56631627382820),(1234,1031445275444060308),(1235,3800484182882397790244),(1267,59380540940324),(1269,129208187396292),(1271,106114550341728),(1273,869298094457823328),(1278,1153027620029784245),(1280,495452590436966473),(1285,3800484172986323378212),(1288,3959857193),(1290,468400752277266437),(1295,35736879603737),(1298,35738288889881),(1300,125907840041101),(1301,53330676416541),(1307,4362412064),(1312,3691421732),(1317,3556974611),(1318,17181941980),(1327,102266795630628),(1333,436899197540294726),(1334,32439150084116),(1339,9445602264933326987424),(1344,7121298997547969486944),(1345,3691421737),(1352,59848469349190228232175640),(1358,91813382119474),(1362,2576128491667288936085706539925510),(1372,2072813),(1380,16912760964),(1390,109961364119641),(1414,2576128492272046993798200480104454),(1416,463926291654434857),(1421,128656552149046),(1423,101167352037528),(1430,3557105684),(1442,128656552034344),(1448,141304223744064),(1449,35738087710761),(1457,869298094457921684),(1459,48380659310599),(1461,102266796236867),(1463,69823350923305),(1465,53330676531229),(1470,869298094457921700),(1477,139104127287360),(1479,16913350860),(1497,4685909893919765954589),(1499,33551602663466231138893873),(1501,14647012061240600272902),(1504,58830852235305),(1515,1058448727910678691),(1519,3246811622151735681029),(1527,53330676473887),(1535,1044961021121700003),(1536,837769047366082618),(1539,463918595274367001),(1570,110621361574202984026677284),(1576,9335124483916388761769),(1578,982944339723124794798035222532),(1581,846777347407683732),(1602,3557007379),(1607,819747494782476325),(1627,38387453524891685003911241),(1647,125907571744937),(1648,1135008823070081064),(1653,139102986444981),(1659,138550613188773),(1664,31435650374687562141933576),(1678,138554170384412),(1684,454903697760395289),(1690,32439150026777),(1693,3246955742287815188502),(1707,1031427680908894356),(1714,69822948237350),(1720,1153060605714202688),(1721,1031430429688012966),(1729,3800425643785031442457),(1730,59380540940329),(1734,16980459741),(1738,1139539363417817152),(1756,15571132580),(1760,1139539913710534820),(1768,1031445275443667077),(1781,5354813653491273922465216791248900),(1793,797228950245154852),(1798,139104127189044),(1799,57177826205703),(1804,53330676359197),(1812,69825498456095),(1821,1135033012326801570),(1830,57181517660167),(1837,69825297129531),(1857,396364600662204435),(1858,391847256401567769),(1864,15839568073),(1866,572013784035156041),(1889,102266795630643),(1894,30240126771225),(1905,8449437547608025669768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2471449 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x269c588802f1415 0x176410e824b12de 0x1c02c80010ff2 0x5c14787ea805f) (w 0x14c4041405f8f5a 0x18cc30e8523012a 0x3a5435189e710fa 0x1a0c44f85550a1a)) (q (w 0x1e8c436884901e6 0x874003839b0752 0xc449800300b2 0x401780ea80c7) (w 0xe6c424402f800e 0x20cc079816916c6 0xbc02f806302b6 0x1c00d804f0df2))) (q (q (w 0xa4148401b8006 0x1c014869d000e 0x66c0f7402f8006 0x12c2da842b09d2) (w 0xc341b983a90d8e 0x1b1c00a404b8bfe 0x5618683730752 0xdcc1cd807d0681)) (q (w 0x9ac03f8064809f 0x33dc024829310fa 0x35942fb82410546 0x21b402788490d06) (w 0xd1c5b38bb3002a 0x146c08b800700b2 0x12618683730372 0x1d1c0fe807f003d)))) (q (q (q (w 0x4cc600820b0ed2 0x5462d8b7d13fa 0xea436384d50096 0x2ecc2c88e4d022e) (w 0x1c0dc80590bb2 0x5602481550a36 0x56c12c80851065 0x1c0178049002a)) (q (w 0x5600d80030076 0xe3428c824518a9 0x25bc30e8651066a 0x7e2f38bc11b0a) (w 0x3fc29a83350f01 0x119c42a802f8332 0x2ecc2f38bdf0f06 0x146c00381b900b2))) (q (q (w 0xedc58686a88093 0x1fc0cf82f5176e 0x124427804b9a52 0x2ecc0558821003e) (w 0x179c5ef813b1782 0x21343c180bd0fde 0x146c003802900b2 0x5401d801b0372)) (q (w 0x13e36387868093 0x13c67585431689 0x10d400f404f9002 0x39345d98bdf12de) (w 0x146c00385910bb2 0x7e02c821d0372 0x227a031c0e9000d 0x179c5ef8467005e))))) (q (q (q (q (w 0x6e402c8bb30f46 0x21f2017c51b000e 0x18c419802f0096 0x21b409d8bc11766) (w 0x7c2f3815b0f46 0x54024804f043a 0xc00d851b0372 0x5601d800700b2)) (q (w 0x1bc138802701bd 0x3cc0e1814510ce 0x1bec0f583750a3e 0x1194290800300b2) (w 0x6e00a80070052 0x6c18e83cf0069 0x18041b982971092 0x54003802908ca))) (q (q (w 0x180400181550006 0x18040ef401f802a 0xf9c09840278a9a 0x27bc013883306ce) (w 0x139c1fc81390b0a 0x180402c806f0a42 0x119400d8117003e 0xc00a80070052)) (q (w 0x18c4500889e804f 0x34a430c82f30cda 0x9c43e813d13ce 0x87400d85210b22) (w 0x164300801f1002 0x54003802908ca 0x10f419284ae804f 0x2a940af816103fe)))) (q (q (q (w 0xab437781cd0ab6 0x3f4091889f0c1e 0x21b43d180290112 0xbf417a8057043a) (w 0x179c0038bc11a52 0xd9c58f402f80b2 0x9040178833006b 0x9f443e805704ee)) (q (w 0x8742f3802701ae 0x45c00f806f1002 0x119400186010036 0x1c02c80150052) (w 0x21241e781728007 0x61c3f540079066 0x6e2ce8002802b 0xa00fc4490005))) (q (q (w 0x38ec1a2402790b6 0xc1d380f71aae 0xbe02d80028053 0xa01dc339004d) (w 0x112c00140498396 0x13e2fd80028097 0xa02cc5b30005 0x6c222405b8b52)) (q (w 0x1962fc800280c7 0xa034c22f0005 0x8d4001406d846e 0x1f6116800280df) (w 0xa03fc6210005 0x35cc00140839452 0x2262288002810b 0xa047cdc10005)))))) (q (q (q (q (q (w 0x314400140959d22 0x26e6e880028133 0xa050ccdf0005 0x229400140a59dc6) (w 0x2ae4d280028153 0xa056c4b70005 0x27ac00140b187fe 0x2f63ef8002816f)) (q (w 0x2a42062c86b0005 0xa24001401b8036 0x32e6dc80028193 0xa066c3db0005) (w 0xc8400140418082 0xfe01f800281ab 0xa06bc6890005 0xa9c00140df9262))) (q (q (w 0x3a60bc800281cb 0xa075c1970005 0x2400140f182ba 0x3f65ff80028013) (w 0xa07fc1030005 0x39c001410188ee 0x39e034800a8007 0x3dc01d4103914e)) (q (w 0x2c407382868077 0x1f4037800a81cf 0x1f6066882080df 0x272082ca111081) (w 0x3a41048a81018a 0x2761bc8521061a 0x201a062ca111091 0x12440287e9001e)))) (q (q (q (w 0x862128020801f 0x3b404a80b701ad 0x12e032804b0a46 0xdbc04983530065) (w 0x3dc05540338766 0x112032c3f90306 0x2ae402d404585da 0x201c24987ec80b7)) (q (w 0x2ae10580f08127 0xb0a00ac8eb0029 0x2ac04440b788fe 0x13c1cf805b14be) (w 0x2ae16185d10dba 0x3e007839f015d 0x1a641458b6b0025 0x2dc00786c71572))) (q (q (w 0xb0c055800f007a 0xe443348008801f 0x13c3638ab9061a 0x4e1bc8049003e) (w 0x2ae434c8ec30029 0x3c2e880130d8e 0x3a5444f400f8586 0x12400f887d002b)) (q (w 0x404279805a8157 0xe4401b405b809e 0x1fa405783ab0202 0x2ac057c05b006f) (w 0x24e69a8092816f 0x1b1c55c86990516 0x2ac02d80b708fe 0x86446c883a816f))))) (q (q (q (q (w 0x1fcc3638ab90d32 0x41206bc005003e 0x18b43638ab90d32 0xdc02480d71d2a) (w 0x2ac00780b7000a 0x14c2788d00801f 0x1b5407880bb1a3a 0x82c111821301a6)) (q (w 0x212452088d51496 0x7c56e85df00f6 0x14e02487c710da 0x14c4008219048d) (w 0xf400787c71066 0x12440d801f10fa 0x1f1c7668832807b 0x19a01ec03d1036))) (q (q (w 0x13c18684310362 0x152029c01f06da 0xecc023839d0042 0x2844400402186a6) (w 0x8402980479092 0xf41d9881b06a6 0x51c4004021801e 0x8440d87c70926)) (q (w 0x8600f8add007a 0x10c433f83890951 0x7c1bc804f061a 0x206201ec04906a6) (w 0xc3401e867f0742 0xd4c00f8379009e 0x2a0c400403d8092 0x3c40d803d1066)))) (q (q (q (w 0x3c01080b30042 0xf604480588043 0x462029c0af0041 0x2ae4080804f061a) (w 0x2e43d640558d8e 0x1541958219191e 0x1a4434c80531d86 0x8400786c71572)) (q (w 0x27c02d809280a7 0x14c0a482670712 0x1b1c0308ab90d32 0xda029c021001e) (w 0xde01080530026 0x1fe202aca830fe5 0x10ec3718deb08b2 0x2d1406c808f0da2))) (q (q (w 0x88c109839111aa 0xcac3b987f10416 0x45c02a851711d6 0x1a64761801f06c2) (w 0x15602486c71572 0x3b0c02a88eb0fd5 0x18455c8699006e 0x8402980130d8e)) (q (w 0x840078053019e 0x3841118a6c801f 0x115c03f82ca8027 0x7c07289f30092) (w 0x3c1b140218a42 0x1804027809c806f 0xa64603883280a7 0x7c02780210df6))))))) (q (q (q (q (q (q (w 0x2004024800f0c02 0x8601b800f0c02 0xcac1058a9d0525 0x2a04419821f076e) (w 0xc34002837900a6 0x18043618801009e 0xdf2002c00f0042 0xe7402881e5004a)) (q (w 0x206c50885211092 0x15c13685e10122 0x3c37d801f0532 0x124c36140218092) (w 0x8600786fb0042 0x380c03b4025800a 0x2a0c41983df0346 0x8642f0826d008e))) (q (q (w 0x9436180490c02 0xaea002c00f000a 0x13ac00486730146 0xc341f6801f0946) (w 0x23f46c1889e8013 0x24400f887d1066 0x96024800f0df6 0x180401bc8d51065)) (q (w 0x3c37d86c301ba 0xa144004025804a 0x1400780210c02 0x240394021804a) (w 0x7ac136804f061a 0xedc1f983f0804b 0x1444281834b069e 0x11e02485df08b2)))) (q (q (q (w 0x1fa412582a11026 0x7c40683ed004a 0x29da012c049100a 0xfb402783790012) (w 0x147c01c400983d6 0x3454181eb07da 0x3112006c0250012 0x2c6c500875d0c06)) (q (w 0x147c0e1867b1776 0x124411877b11d6 0xe410f88ea8073 0x20943f58c8f1056) (w 0x7c0048361001a 0x12401281eb07da 0x260078021000a 0x64318804706c5))) (q (q (w 0xca006c0490496 0x14010800903d6 0x3a424d4005801e 0x3e02280488013) (w 0x1400f8703029d 0x7c381887c8033 0x1c0c4194021800a 0x9400c8048804b)) (q (w 0xbc0024019800a 0x8200cc019004b 0x1240028703002a 0x19cc0608070802b) (w 0x29413f800f0046 0x3c4042830d009e 0x641b3801f0f42 0x20c045400f800a))))) (q (q (q (q (w 0x8e01480048043 0xe9c01186c7053d 0x227a011c019000a 0x7c363887d083e) (w 0xd9c1d9835f01f6 0x12400a8019000a 0x34ec06d81ce8053 0xea43e3887d0372)) (q (w 0x7c56e8029053e 0xd9c1d9835f01f6 0x540118019000a 0x8c00a80b28047) (w 0x106c07740158032 0x640ec878f0832 0x10c2011c015000a 0x229a014c14304c2))) (q (q (w 0x62017c06d01f2 0x44a019c0050206 0xecc1af83ed059e 0x5400c800506ce) (w 0x641b380288073 0xa600a8521000a 0xd600280350031 0xbcc01a82411199)) (q (w 0x2b2401080230052 0xb1c03a80330676 0x200437d801903b2 0x121c43e8521001e) (w 0x12400f8015000a 0x640178004801f 0x160128039001e 0x1440d805d10b9)))) (q (q (q (w 0x202403c8d70801f 0x101200ac00500fa 0x180440480d5003a 0x6600282e1001e) (w 0xbfc0ab86310131 0x135c714841505e6 0x76c2aa8575093e 0x1743bb880b038a)) (q (w 0x3c300851b0032 0x7140da800505c2 0x3c300801900ba 0x215200cc00505c2) (w 0x7600285310332 0x7417481711499 0xb8400c885d0252 0xf14470401d800a))) (q (q (w 0x259a010c27f1066 0x1341db883319c2 0x28ac07d82f716e6 0x3dc07e887d0242) (w 0x21b401080d30ffe 0x8613681c50a36 0x84011cab90079 0x863d0804f0192)) (q (w 0xb840e28a371001 0x42c2bb4025800a 0xbdc17f8e291766 0x28ac3b987f10fe6) (w 0x126c30180951c32 0x71428d85310a86 0x8401281291572 0x1400e801905c2)))))) (q (q (q (q (q (w 0xa40c282e88053 0x7401080250252 0x76002801905c2 0x8613f82570ffd) (w 0x96002801d08c9 0x2894014c0f70359 0xb844198007078a 0xda40104007800a)) (q (w 0x643d0804f000e 0x9400e801f0c02 0x82c50f8028800f 0x2dbc17d884904f6) (w 0xd8414c802d00ae 0x180400f8025000e 0x12400c82e1003a 0x8141544007800a))) (q (q (w 0x30c047844f01fe 0x1f46ca84f30712 0x145a88d71149a 0x14003885d0033) (w 0x861c48488803b 0x133a007c00f0f8d 0x1c04040258112 0x150c05f4029801e)) (q (w 0x13c017c34900d6 0xbcc17d87e91c1a 0x74003805d1216 0xe2406f81fa8067) (w 0x2ae406a85431b1a 0x1ebc003804f0692 0x6fc0198a370f5a 0x3e00e800f0052)))) (q (q (q (w 0x3e007802b0039 0x28dc400827f01a1 0xa6007801d081e 0x3dc00e81c50252) (w 0x4a43e3402b801e 0x3a015c00f0056 0x5c04640338142 0xd600780071002)) (q (w 0x1e8401280ad0769 0x33840e34025801e 0x943ff804d1066 0x21f451582f305ee) (w 0x13c01981bf10da 0x386400780350192 0x8c00e802b0a36 0xd43d0804f0192))) (q (q (w 0xac007801d1c32 0x3246c6806a8047 0x8c3e3800f000e 0x7401580230d8a) (w 0x2606480088047 0x2124419820f1d09 0x11d424e8062804b 0x22543948a1508a6)) (q (w 0x177c3d1802916a6 0x15c00e82fb08b2 0x9413f88010092 0x23f443e8849113e) (w 0x3dc032803b0252 0x9600e8023001e 0xbcc007804f0011 0x6dc003831f082a))))) (q (q (q (q (w 0x1e0118025003a 0x8c0038a370059 0x1e00e8025036e 0x1e00380230df5) (w 0x2f44274009822e 0x1400380490fde 0x1c1bb80ea801f 0xa1c0348938803b)) (q (w 0x2172011c8210162 0x960028809014e 0x10c43e80a70035 0x1c02480090096) (w 0x157c22c8e828037 0x23545f783c1113e 0x1e8c28b80b51482 0xcf2014c04910da))) (q (q (w 0x236446f82231d06 0x116474a812d1092 0xa4419862d06e2 0x206c3d1886d1002) (w 0x12400d8517004a 0x435d401b800e 0x35403587e91026 0x6c0038025080a)) (q (w 0x1c35d87e88003 0x18b43188cb68037 0x2e2c00a854303f6 0x2f402785df0032) (w 0x3c42e80d500f2 0x1c02488090fde 0x4c19e400f800a 0xdc474a812d1092)))) (q (q (q (w 0x321416b88330c5a 0x2f443e85171456 0x206c3d1886d1002 0x1c0248001001e) (w 0x2dcc1e2802e8027 0x6c0278a2b05e6 0x2ae4000800f0fd2 0x4dc20a40158026)) (q (w 0xe243fb80308037 0x7ec00d850d0936 0x1c0df80bd009e 0x1044460401b8092) (w 0xcfc26c86310712 0x103c28b82ff0aee 0x180c04a87f3082a 0x6c3b987f1168a))) (q (q (w 0x1e429885430d22 0x4c55c801501aa 0x6000800f037e 0x194426c80870031) (w 0x21545dd845914d6 0x3654301803f0a2e 0x217406a8531080a 0x442687831012)) (q (w 0x201a007c0050092 0xba42aa83a51cb6 0x206c202881300d6 0x38c3554013801e) (w 0x9ec18d82490022 0x23ac5968e0f04ea 0x17840098219082a 0x24000800f05f6)))))))) (q (q (q (q (w 0x40078e190092 0x3e00e88008003 0x602008c1290001 0x217400080f30152) (w 0x1402480070022 0x4470c885c8023 0x4079800f000a 0x334013400f800e)) (q (w 0x1c007800101e6 0x40798023000a 0xd22009c005000e 0x17c00b80c70fee) (w 0x3c00880f3003a 0x2400380130002 0x600880131c32 0x2172004c04f0195))) (q (q (w 0x160008601000a 0x1804400806f0011 0x3d42c340098002 0x11642a6847109ae) (w 0x2034409865d0a22 0x7c00485e1000a 0x428f84fb0876 0x2122007c049000e)) (q (w 0xc5c120800317ae 0x153447582750042 0xbec14c889f0cba 0x2c044800f0432) (w 0x1428f809b09f6 0x400f80090bc2 0x1b0a001c0070092 0x113c062400b8002)))) (q (q (w 0xc7c1c4800d1066 0x21b414c8889171e 0x60c29d800b0f46 0x4002801f0006) (w 0xe00086010012 0x34c2dc8041006d 0x206c40080070006 0x2a007c0010c02)) (q (w 0x3c00180d3165a 0x2400280970007 0x39c4194005800e 0x7c18f8299001a) (w 0xc0798001000a 0x430080070012 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h30 h56 h58 h59 h60 h62 h64 h73 h105 h107 h109 h120 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471449 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3997 u62 62),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z833 u145 145),Z1603,(R Z2697 u124 124)⟩,⟨⟨(R Z269 u5 5),(R Z4116 u107 107),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1000,Z1868,(R u57 Z3117 57)⟩,⟨Z499,Z1199,(R (R (R Z2193 u41 41) u59 59) u171 171),Z3425⟩,⟨(R u7 Z707 7),(R Z1446 u124 124),Z2475,Z3908⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4035,(R Z61 u130 130),(R Z61 u130 130)⟩,Z879,Z1643,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z328 71),(R Z4146 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u22 Z1028 22),(R u37 Z1908 37),Z3231⟩,⟨(R (R Z569 u28 28) u140 140),(R u57 Z1251 57),(R u106 Z2262 106),Z3610⟩,⟨(R u71 Z745 71),Z1532,(R (R Z2563 u58 58) u178 178),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4057 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,Z1728,(R u120 Z2837 120)⟩,⟨(R u71 Z367 71),(R (R (R u22 Z1100 22) u30 30) u150 150),(R u101 Z1941 101),(R u120 Z3299 120)⟩,⟨Z596,(R (R Z1337 u89 89) u122 122),Z2371,Z3690⟩,⟨Z775,Z1558,(R (R Z2616 u59 59) u179 179),Z3953⟩⟩,⟨⟨⟨Z181,Z4079,Z181,Z181⟩,Z954,(R (R Z1813 u97 97) u107 107),(R u120 Z2898 120)⟩,⟨Z457,(R u71 Z1163 71),(R Z2035 u56 56),Z3351⟩,⟨Z665,(R (R Z1391 u89 89) u123 123),Z2408,Z3824⟩,⟨Z798,Z1581,(R u60 Z2656 60),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4019,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z859 u89 89) u113 113),Z1614,(R u37 Z2712 37)⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z4120,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,Z1006,(R u37 Z1875 37),Z3199⟩,⟨Z512,(R u120 Z1217 120),Z2223,Z3445⟩,⟨(R u7 Z716 7),(R (R Z1469 u30 30) u157 157),Z2484,Z3915⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,Z884,Z1653,(R u120 Z2791 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4152,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1070 u69 69) u86 86),(R u37 Z1913 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z573,Z1296,(R u37 Z2278 37),Z3635⟩,⟨(R u71 Z751 71),Z1539,(R (R Z2588 u113 113) u122 122),Z3938⟩⟩,⟨⟨⟨Z141,(R Z4063 u62 62),Z141,Z141⟩,Z924,Z1750,Z2847⟩,⟨Z386,(R u7 Z1132 7),(R u37 (R u7 Z1971 7) 37),Z3306⟩,⟨Z602,Z1353,Z2375,Z3745⟩,⟨Z779,Z1563,Z2639,Z3959⟩⟩,⟨⟨⟨Z185,Z4091,Z185,Z185⟩,Z966,Z1819,(R u120 Z2903 120)⟩,⟨Z477,(R u71 Z1171 71),(R u120 Z2056 120),Z3372⟩,⟨(R (R Z677 u30 30) u142 142),Z1422,Z2435,Z3868⟩,⟨Z802,Z1585,Z2663,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,Z868,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z315 7),(R Z4128 u62 62),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1017,(R u37 Z1885 37),(R (R Z3206 u122 122) u125 125)⟩,⟨Z525,(R u120 Z1228 120),(R u60 Z2231 60),Z3500⟩,⟨(R u7 Z723 7),Z1475,(R u57 Z2490 57),Z3920⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,Z904,Z1657,Z2806⟩,⟨⟨(R u7 Z340 7),(R Z4160 u62 62),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u22 Z1079 22),(R u101 Z1932 101),(R (R Z3259 u123 123) u125 125)⟩,⟨Z577,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2329,Z3649⟩,⟨Z764,(R Z1548 u86 86),(R (R Z2592 u113 113) u122 122),Z3943⟩⟩,⟨⟨⟨Z158,Z4068,Z158,Z158⟩,Z938,(R u106 Z1755 106),(R u120 Z2888 120)⟩,⟨(R u1 Z401 1),(R u7 Z1143 7),(R u101 (R u71 Z1997 71) 101),Z3319⟩,⟨(R Z625 u5 5),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2385,Z3754⟩,⟨Z787,Z1568,(R (R Z2644 u113 113) u123 123),Z3964⟩⟩,⟨⟨⟨Z189,Z4103,Z189,Z189⟩,Z982,(R Z1839 u164 164),(R u120 Z2909 120)⟩,⟨(R u106 Z481 106),Z1177,(R u106 (R u105 Z2145 105) 106),Z3385⟩,⟨Z693,Z1428,(R Z2457 u176 176),Z3898⟩,⟨Z808,Z1590,Z2677,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4029,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u22 Z875 22),Z1634,Z2753⟩,⟨⟨(R u71 Z320 71),(R Z4140 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1021,(R u101 Z1896 101),(R Z3210 u122 122)⟩,⟨Z547,(R u57 Z1244 57),Z2241,Z3519⟩,⟨(R u71 Z736 71),(R (R Z1499 u89 89) u125 125),(R u57 Z2503 57),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4051,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z912 u86 86),(R u37 (R u1 Z1678 1) 37),(R Z2830 u56 56)⟩,⟨(R u7 Z344 7),(R u22 Z1092 22),(R u101 Z1937 101),(R u120 Z3292 120)⟩,⟨Z591,Z1328,(R (R Z2354 u42 42) u62 62),Z3665⟩,⟨Z771,Z1554,Z2606,Z3948⟩⟩,⟨⟨⟨Z162,Z4073,Z162,Z162⟩,Z947,Z1773,(R u120 Z2893 120)⟩,⟨Z446,(R u7 Z1149 7),Z2022,Z3324⟩,⟨Z652,Z1384,Z2392,Z3816⟩,⟨Z794,Z1574,(R u60 Z2649 60),Z3969⟩⟩,⟨⟨⟨Z247,Z4108,Z247,Z247⟩,(R (R Z995 u28 28) u148 148),Z1864,(R u57 Z2925 57)⟩,⟨(R u106 Z486 106),Z1187,(R u106 Z2156 106),Z3412⟩,⟨Z701,Z1437,Z2462,Z3904⟩,⟨(R u1 Z817 1),Z1595,(R u120 Z2685 120),(R Z3991 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3998,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z840 65),Z1604,Z2700⟩,⟨⟨Z284,(R Z4117 u107 107),Z284,Z284⟩,Z1001,Z1869,(R u57 Z3118 57)⟩,⟨Z500,(R Z1207 u56 56),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3427⟩,⟨(R u7 Z710 7),Z1447,Z2476,Z3909⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4036,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u22 Z881 22),Z1646,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z330 71),Z4147,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u22 Z1032 22),(R u37 Z1910 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z570 u28 28) u140 140),(R u57 Z1253 57),(R u106 Z2264 106),Z3613⟩,⟨(R u71 Z746 71),Z1533,(R (R Z2565 u58 58) u178 178),(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4058,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z919,(R Z1734 u42 42),(R u120 Z2839 120)⟩,⟨(R u71 Z368 71),(R (R (R u22 Z1101 22) u30 30) u150 150),Z1957,Z3300⟩,⟨Z597,(R (R Z1338 u89 89) u122 122),(R u106 Z2372 106),Z3696⟩,⟨Z776,Z1559,(R (R Z2618 u59 59) u179 179),Z3954⟩⟩,⟨⟨⟨Z182,Z4082,Z182,Z182⟩,Z958,(R Z1814 u97 97),(R u120 Z2900 120)⟩,⟨(R Z462 u42 42),(R u71 Z1165 71),(R u120 Z2049 120),Z3352⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1392 u123 123),Z2418,Z3825⟩,⟨Z799,Z1582,Z2657,Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4020,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z864,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u37 Z2714 37)⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4121,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,Z1007,(R u37 Z1876 37),Z3200⟩,⟨Z514,Z1225,Z2228,Z3446⟩,⟨(R u7 Z719 7),(R (R Z1470 u30 30) u157 157),Z2485,Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4042 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,Z892,Z1654,(R u120 Z2793 120)⟩,⟨⟨Z334,Z4153,Z334,Z334⟩,(R (R Z1072 u69 69) u86 86),(R u37 Z1914 37),Z3247⟩,⟨Z574,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2284 37),Z3644⟩,⟨Z758,Z1542,(R (R Z2589 u113 113) u122 122),Z3939⟩⟩,⟨⟨⟨Z155,Z4064,Z155,Z155⟩,Z926,(R u106 Z1752 106),Z2858⟩,⟨(R u1 Z389 1),(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),(R u120 Z3310 120)⟩,⟨Z605,Z1355,(R Z2379 u109 109),Z3746⟩,⟨Z780,Z1564,(R (R Z2641 u113 113) u123 123),Z3960⟩⟩,⟨⟨⟨Z186,Z4093,Z186,Z186⟩,Z969,Z1822,(R u120 Z2906 120)⟩,⟨Z478,(R u71 Z1172 71),(R u120 Z2057 120),Z3375⟩,⟨(R (R Z678 u30 30) u142 142),Z1423,Z2439,Z3895⟩,⟨Z803,Z1586,(R u60 Z2667 60),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4026 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z869 22),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z316 7),(R Z4129 u62 62),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1018,(R u37 (R Z1888 u5 5) 37),(R (R Z3207 u122 122) u125 125)⟩,⟨(R (R Z541 u73 73) u107 107),(R Z1229 u86 86),Z2232,Z3501⟩,⟨(R u7 Z725 7),(R (R Z1495 u89 89) u125 125),(R u57 Z2493 57),(R Z3923 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4048 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,Z905,Z1658,Z2817⟩,⟨⟨(R u7 Z341 7),Z4161,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u22 Z1082 22),(R u101 Z1933 101),(R (R Z3260 u123 123) u125 125)⟩,⟨Z579,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2333,Z3651⟩,⟨Z765,(R Z1550 u86 86),(R Z2593 u122 122),Z3944⟩⟩,⟨⟨⟨Z159,Z4069,Z159,Z159⟩,Z940,(R u106 Z1758 106),(R u120 Z2889 120)⟩,⟨Z440,(R u7 Z1145 7),(R u101 (R u71 Z1999 71) 101),Z3321⟩,⟨Z628,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2386,Z3756⟩,⟨Z788,Z1569,(R Z2645 u123 123),Z3965⟩⟩,⟨⟨⟨Z190,Z4104,Z190,Z190⟩,(R (R Z991 u28 28) u148 148),(R Z1842 u164 164),(R u120 Z2910 120)⟩,⟨(R u106 Z482 106),Z1182,(R u106 (R u105 Z2148 105) 106),Z3386⟩,⟨Z694,Z1431,(R (R Z2458 u64 64) u176 176),Z3899⟩,⟨Z809,Z1591,(R u120 Z2679 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4032 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u22 Z876 22),Z1635,(R u22 Z2760 22)⟩,⟨⟨(R u71 Z321 71),(R Z4141 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1022,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3211⟩,⟨Z548,(R u57 Z1245 57),(R u60 Z2242 60),Z3524⟩,⟨(R u71 Z739 71),Z1527,Z2511,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4053,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z913 u86 86),Z1712,(R u120 Z2833 120)⟩,⟨(R u71 Z362 71),(R u22 Z1095 22),(R u101 Z1938 101),Z3293⟩,⟨Z593,Z1331,(R u106 Z2366 106),Z3666⟩,⟨Z772,Z1555,Z2610,Z3949⟩⟩,⟨⟨⟨Z163,Z4074,Z163,Z163⟩,Z948,Z1787,(R u120 Z2895 120)⟩,⟨Z451,(R Z1151 u151 151),Z2026,Z3325⟩,⟨Z653,(R Z1388 u89 89),Z2394,Z3820⟩,⟨Z795,Z1577,Z2650,Z3970⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4109,(R u22 Z261 22),(R u22 Z261 22)⟩,(R (R Z996 u28 28) u148 148),Z1865,(R u57 Z2927 57)⟩,⟨Z493,(R u22 Z1193 22),(R (R u106 Z2169 106) u122 122),Z3413⟩,⟨Z703,(R Z1442 u124 124),Z2463,Z3905⟩,⟨(R u1 Z821 1),Z1597,(R u120 Z2686 120),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4017,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z843 65),Z1605,(R u37 Z2703 37)⟩,⟨⟨Z288,Z4118,Z288,Z288⟩,Z1002,Z1870,(R u57 Z3123 57)⟩,⟨Z503,Z1213,(R (R Z2195 u59 59) u171 171),Z3430⟩,⟨(R u7 Z713 7),Z1461,Z2482,Z3910⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u22 Z882 22),Z1649,Z2784⟩,⟨⟨(R u71 Z331 71),Z4148,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1049 u5 5),(R u37 Z1911 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 Z1254 57),Z2267,Z3632⟩,⟨(R u71 Z748 71),Z1536,(R (R Z2567 u58 58) u178 178),(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z921,(R Z1737 u42 42),(R u120 Z2841 120)⟩,⟨(R u71 Z369 71),(R (R (R u22 Z1102 22) u30 30) u150 150),Z1958,(R u120 Z3304 120)⟩,⟨Z598,(R (R Z1339 u89 89) u122 122),(R u106 Z2373 106),Z3742⟩,⟨Z777,Z1560,(R (R Z2619 u59 59) u179 179),Z3955⟩⟩,⟨⟨⟨Z183,(R Z4087 u107 107),Z183,Z183⟩,Z961,(R (R Z1817 u97 97) u107 107),(R u120 Z2901 120)⟩,⟨(R Z464 u42 42),(R u71 Z1167 71),(R u120 Z2051 120),Z3353⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1393 u89 89) u123 123),(R (R Z2430 u107 107) u109 109),Z3854⟩,⟨Z800,Z1583,(R u60 Z2661 60),(R Z3978 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4022,Z35,Z35⟩,(R u22 Z865 22),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z305 7),Z4122,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1009,(R u37 Z1879 37),Z3204⟩,⟨Z515,(R u120 Z1226 120),(R u60 Z2229 60),Z3469⟩,⟨(R u7 Z720 7),(R (R Z1471 u30 30) u157 157),Z2486,Z3918⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,Z894,Z1655,Z2796⟩,⟨⟨(R u7 Z336 7),(R Z4156 u62 62),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1073 u69 69) u86 86),(R u37 Z1915 37),Z3257⟩,⟨Z575,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2290 37),Z3645⟩,⟨Z761,Z1545,(R Z2590 u113 113),Z3940⟩⟩,⟨⟨⟨Z156,Z4065,Z156,Z156⟩,Z932,(R u106 Z1753 106),(R u120 Z2886 120)⟩,⟨(R u1 Z392 1),(R u7 Z1137 7),(R u37 (R u7 Z1974 7) 37),Z3317⟩,⟨Z609,Z1358,Z2382,Z3749⟩,⟨Z782,Z1565,(R (R Z2642 u113 113) u123 123),Z3962⟩⟩,⟨⟨⟨Z187,(R Z4099 u62 62),Z187,Z187⟩,Z970,Z1825,(R u120 Z2907 120)⟩,⟨(R u106 Z479 106),(R u71 Z1174 71),Z2059,Z3382⟩,⟨Z685,Z1425,Z2450,Z3896⟩,⟨Z804,Z1588,(R u120 Z2674 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4027,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z871 22),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u101 Z2742 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4130,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1019,(R u101 Z1889 101),(R Z3208 u125 125)⟩,⟨(R (R Z545 u73 73) u107 107),(R u57 Z1239 57),(R u60 Z2233 60),Z3505⟩,⟨(R Z728 u143 143),(R (R Z1496 u89 89) u125 125),(R u57 Z2497 57),(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z87,Z4049,Z87,Z87⟩,Z906,(R u37 (R u1 Z1666 1) 37),Z2824⟩,⟨⟨(R u7 Z342 7),(R Z4167 u62 62),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u22 Z1088 22),(R u101 Z1934 101),(R Z3262 u123 123)⟩,⟨Z581,Z1325,Z2344,Z3661⟩,⟨Z768,(R Z1551 u86 86),Z2594,Z3945⟩⟩,⟨⟨⟨Z160,(R Z4071 u107 107),Z160,Z160⟩,Z943,(R Z1761 u97 97),(R u120 Z2890 120)⟩,⟨Z441,(R u7 Z1146 7),(R u101 (R u71 Z2000 71) 101),Z3322⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2388,Z3757⟩,⟨Z790,Z1571,(R (R Z2646 u113 113) u123 123),Z3966⟩⟩,⟨⟨⟨Z191,(R Z4106 u107 107),Z191,Z191⟩,(R (R Z992 u28 28) u148 148),(R Z1843 u164 164),(R u120 Z2911 120)⟩,⟨Z483,(R u22 Z1183 22),(R u106 (R u105 Z2150 105) 106),Z3388⟩,⟨Z699,Z1432,(R (R Z2460 u64 64) u176 176),Z3900⟩,⟨Z811,Z1592,(R u120 Z2680 120),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4033,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u22 Z877 22),Z1636,(R u22 Z2772 22)⟩,⟨⟨(R u71 Z322 71),(R Z4142 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1023,(R u37 Z1906 37),Z3225⟩,⟨Z551,(R u57 Z1248 57),(R u60 Z2243 60),Z3550⟩,⟨(R u71 Z740 71),Z1529,Z2541,Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4054,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z915 u86 86),Z1724,(R u120 Z2834 120)⟩,⟨(R u71 Z365 71),(R (R (R u22 Z1097 22) u30 30) u150 150),(R u101 Z1939 101),Z3294⟩,⟨Z594,(R Z1335 u89 89),(R u106 Z2367 106),Z3670⟩,⟨Z773,Z1556,Z2613,Z3950⟩⟩,⟨⟨⟨Z164,(R Z4077 u62 62),Z164,Z164⟩,Z950,Z1788,(R u120 Z2896 120)⟩,⟨Z452,(R u71 Z1158 71),Z2029,Z3327⟩,⟨Z661,(R (R Z1389 u89 89) u123 123),Z2395,Z3821⟩,⟨Z796,Z1579,Z2651,(R Z3972 u107 107)⟩⟩,⟨⟨⟨(R u22 Z264 22),(R Z4112 u62 62),(R u22 Z264 22),(R u22 Z264 22)⟩,Z997,Z1866,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨Z496,(R u22 Z1194 22),Z2188,Z3417⟩,⟨Z704,(R Z1444 u124 124),Z2465,Z3906⟩,⟨(R u1 Z825 1),Z1598,Z2689,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z849 65),Z1606,(R u37 Z2710 37)⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4119,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,Z1005,(R u37 Z1873 37),(R u57 Z3124 57)⟩,⟨Z509,(R u120 Z1215 120),(R (R (R Z2196 u41 41) u59 59) u171 171),Z3443⟩,⟨(R u7 Z714 7),(R (R Z1468 u30 30) u157 157),Z2483,Z3913⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u22 Z883 22),Z1651,(R u120 Z2790 120)⟩,⟨⟨(R u71 Z332 71),(R Z4151 u62 62),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1067,(R u37 Z1912 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z572 u28 28) u140 140),Z1288,(R (R Z2274 u107 107) u124 124),Z3633⟩,⟨(R u71 Z749 71),Z1538,Z2579,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4060,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z922,(R u106 Z1749 106),Z2843⟩,⟨(R u71 Z370 71),Z1129,(R u37 (R u7 Z1962 7) 37),(R u120 Z3305 120)⟩,⟨Z599,Z1341,(R u106 Z2374 106),Z3743⟩,⟨Z778,Z1562,(R (R Z2620 u59 59) u179 179),(R Z3958 u62 62)⟩⟩,⟨⟨⟨Z184,Z4089,Z184,Z184⟩,Z964,Z1818,(R u120 Z2902 120)⟩,⟨(R Z465 u42 42),(R u71 Z1169 71),(R u120 Z2054 120),Z3359⟩,⟨(R (R Z676 u30 30) u142 142),Z1421,(R (R Z2434 u107 107) u109 109),Z3866⟩,⟨Z801,Z1584,(R u60 Z2662 60),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4023,(R u1 Z36 1),(R u1 Z36 1)⟩,Z866,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z306 7),Z4123,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1013,(R u37 Z1880 37),(R (R Z3205 u122 122) u125 125)⟩,⟨Z519,(R u120 Z1227 120),Z2230,Z3471⟩,⟨(R u7 Z722 7),(R (R Z1472 u30 30) u157 157),Z2487,Z3919⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,Z1656,(R Z2804 u86 86)⟩,⟨⟨(R u7 Z339 7),Z4157,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u22 Z1077 22),(R Z1931 u166 166),(R (R Z3258 u123 123) u125 125)⟩,⟨Z576,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3647⟩,⟨Z762,(R Z1547 u86 86),(R (R Z2591 u113 113) u122 122),Z3942⟩⟩,⟨⟨⟨Z157,Z4067,Z157,Z157⟩,Z935,Z1754,(R u120 Z2887 120)⟩,⟨(R u1 Z395 1),(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),Z3318⟩,⟨(R Z621 u5 5),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2383,Z3752⟩,⟨Z785,Z1566,(R Z2643 u113 113),Z3963⟩⟩,⟨⟨⟨Z188,Z4101,Z188,Z188⟩,Z971,Z1831,(R u120 Z2908 120)⟩,⟨Z480,(R u71 Z1175 71),(R u106 (R u105 Z2144 105) 106),Z3384⟩,⟨Z686,Z1426,(R (R Z2456 u64 64) u176 176),Z3897⟩,⟨Z806,Z1589,Z2676,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4028,(R u1 Z40 1),(R u1 Z40 1)⟩,Z873,Z1633,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z319 71),Z4131,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1020,(R u101 Z1892 101),(R (R Z3209 u122 122) u125 125)⟩,⟨Z546,(R u57 Z1242 57),(R u60 Z2240 60),Z3506⟩,⟨(R u71 Z733 71),(R (R Z1498 u89 89) u125 125),(R u57 Z2499 57),Z3925⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,Z910,(R u37 (R u1 Z1672 1) 37),(R Z2829 u56 56)⟩,⟨(R u7 Z343 7),(R u22 Z1089 22),(R u101 Z1936 101),(R (R Z3263 u123 123) u125 125)⟩,⟨Z587,Z1326,(R Z2351 u42 42),Z3663⟩,⟨Z770,Z1553,Z2604,Z3946⟩⟩,⟨⟨⟨Z161,Z4072,Z161,Z161⟩,Z945,Z1765,(R u120 Z2892 120)⟩,⟨Z443,(R u7 Z1148 7),Z2011,Z3323⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1372,Z2389,Z3767⟩,⟨Z791,Z1572,Z2647,Z3968⟩⟩,⟨⟨⟨Z192,Z4107,Z192,Z192⟩,(R (R Z994 u28 28) u148 148),(R Z1844 u164 164),(R u57 Z2923 57)⟩,⟨(R u106 Z485 106),(R u22 Z1184 22),(R u106 (R u105 Z2152 105) 106),Z3390⟩,⟨Z700,Z1434,(R (R Z2461 u64 64) u176 176),Z3903⟩,⟨(R u1 Z814 1),Z1594,Z2683,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4034,(R u1 Z45 1),(R u1 Z45 1)⟩,Z878,Z1641,(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R u71 Z327 71),(R (R Z4145 u62 62) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u22 Z1025 22),(R u37 Z1907 37),Z3226⟩,⟨Z557,(R u57 Z1250 57),(R u106 Z2260 106),Z3609⟩,⟨(R u71 Z742 71),Z1530,(R (R Z2562 u58 58) u178 178),Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4055,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z916 u86 86),Z1725,(R u120 Z2836 120)⟩,⟨(R u71 Z366 71),(R (R (R u22 Z1098 22) u30 30) u150 150),(R u101 Z1940 101),(R u120 Z3298 120)⟩,⟨Z595,(R (R Z1336 u89 89) u122 122),(R u106 Z2368 106),Z3689⟩,⟨Z774,Z1557,(R (R Z2615 u59 59) u179 179),(R Z3952 u107 107)⟩⟩,⟨⟨⟨Z179,Z4078,Z179,Z179⟩,Z952,Z1791,(R u120 Z2897 120)⟩,⟨Z454,(R u71 Z1161 71),(R Z2034 u56 56),Z3328⟩,⟨Z663,(R (R Z1390 u89 89) u123 123),Z2401,Z3823⟩,⟨Z797,Z1580,(R u60 Z2655 60),Z3973⟩⟩,⟨⟨⟨(R u22 Z267 22),Z4113,(R u22 Z267 22),(R u22 Z267 22)⟩,Z999,Z1867,(R u57 Z3116 57)⟩,⟨Z497,(R u22 Z1196 22),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3424⟩,⟨Z705,(R Z1445 u124 124),Z2471,Z3907⟩,⟨(R u1 Z828 1),Z1600,(R u120 Z2692 120),Z3994⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
