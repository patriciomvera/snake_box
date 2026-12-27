import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1856964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (lf 106113677893785) (lf 105015575691422) (lf 136904835915945)) (node (node (lf 42334217805837) (lf 94568200896536) (lf 42334217805837) (lf 42334217805837)) (lf 30239321546787) (lf 13826097346) (lf 70927023595583)) (node (node (lf 46732801122309) (lf 125355869110316) (lf 46732801122309) (lf 46732801122309)) (lf 11068532857727317475340) (lf 12617996333166656897046) (lf 3244321)) (node (node (lf 972865490711134356) (lf 14228676692) (lf 972865490711134356) (lf 972865490711134356)) (lf 3959840803) (lf 123160269275294) (lf 3490121))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (lf 6644097059) (lf 106115489988768) (lf 1941733)) (node (node (lf 1695889) (lf 10201579544) (lf 1695889) (lf 1695889)) (lf 127005875314855) (lf 15906480269) (lf 3260675)) (node (node (lf 117110136348821) (lf 126455917625396) (lf 117110136348821) (lf 117110136348821)) (lf 7449485359) (lf 48934106505241) (lf 3162411)) (node (node (lf 51129505521691) (lf 14362001480) (lf 51129505521691) (lf 51129505521691)) (lf 1499191) (lf 1876069) (lf 3473749))) (node (node (node (lf 1105927) (lf 11543830572) (lf 1105927) (lf 1105927)) (lf 55528357437477) (lf 55531042021381) (lf 131407076245678)) (node (node (lf 10805715085) (lf 126454307012636) (lf 10805715085) (lf 10805715085)) (lf 97318121824421) (lf 123709085556881) (lf 3178761)) (node (node (lf 84023517438318590189256710) (lf 12214845494) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1450033) (lf 123709622493337) (lf 3473717)) (node (node (lf 8117414157133615890572) (lf 16643981391) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1414164371814629402) (lf 61029942616103) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 14227767303) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552453) (lf 40136939708425) (lf 206716776947816)) (node (node (lf 84672462880915) (lf 125355600674856) (lf 84672462880915) (lf 84672462880915)) (lf 58827831877675) (lf 12544200348022960848916) (lf 3326231)) (node (node (lf 84628054144109948558278664) (lf 12885491776) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11879686313) (lf 123709890928845) (lf 3375425)) (node (node (lf 14966579351) (lf 15436873830) (lf 14966579351) (lf 14966579351)) (lf 35738356244527) (lf 66527500755045) (lf 3359079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454621) (lf 1441187619047604256) (lf 16712016041)) (node (node (lf 918828891648401540) (lf 105563317338136) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628540153895) (lf 7315529805) (lf 1720445434923302974)) (node (node (lf 117108257235091) (lf 100067638165556) (lf 117108257235091) (lf 117108257235091)) (lf 103915728511117) (lf 122610110881943) (lf 3178789)) (node (node (lf 1269787) (lf 1835203) (lf 1269787) (lf 1269787)) (lf 169328347856932) (lf 123709622460577) (lf 3244363))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (lf 11476967587) (lf 811075) (lf 1941677)) (node (node (lf 1695903) (lf 100066027552796) (lf 1695903) (lf 1695903)) (lf 8486285992611741450374) (lf 647239) (lf 3326211)) (node (node (lf 7822230218758660702340) (lf 105565330604086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449468967) (lf 66526426865689) (lf 3391789)) (node (node (lf 10477894764999764770828) (lf 16643981384) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1396149973036711958) (lf 13134568226422340206628) (lf 3408215))) (node (node (node (lf 581639) (lf 12214919222) (lf 581639) (lf 581639)) (lf 29140078338053) (lf 125907840311429) (lf 15638077617)) (node (node (lf 14026940553) (lf 98967321215016) (lf 14026940553) (lf 14026940553)) (lf 128104984289447) (lf 6107603027) (lf 3211535)) (node (node (lf 100615985504407) (lf 589882) (lf 100615985504407) (lf 100615985504407)) (lf 35737416605737) (lf 1008925627905638552) (lf 3408183)) (node (node (lf 4228128799) (lf 117661971955796) (lf 4228128799) (lf 4228128799)) (lf 106115557138589) (lf 13208364209916567371814) (lf 3277151))) (node (node (node (lf 79790579942186610048679940) (lf 1835015) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 125905424130181) (lf 99135754527527676485877768) (lf 16712007896)) (node (node (lf 29139004465171) (lf 98967589650476) (lf 29139004465171) (lf 29139004465171)) (lf 96218878664867) (lf 120960776315076) (lf 3473689)) (node (node (lf 10330573015638421438472) (lf 117660629778496) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106114751733905) (lf 15101304989) (lf 3522881)) (node (node (lf 35736342749213) (lf 136354743648356) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956087) (lf 66527500754985) (lf 3539303)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (lf 123708011454609) (lf 11806492703664705503264) (lf 7449960547)) (node (node (lf 647185) (lf 10201194520) (lf 647185) (lf 647185)) (lf 88858040197222780681601030) (lf 14027432133) (lf 211114890608704)) (node (node (lf 86321931657349) (lf 13087703092) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488486564) (lf 122060287959190) (lf 3309863)) (node (node (lf 10404224882845128286226) (lf 15436636262) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 169328347742228) (lf 1013431976446263456) (lf 3178833))) (node (node (node (lf 11074084997) (lf 3277185) (lf 11074084997) (lf 11074084997)) (lf 24741763391523) (lf 46734412161093) (lf 130307497500845)) (node (node (lf 3288473613) (lf 13087506460) (lf 3288473613) (lf 3288473613)) (lf 26940786663433) (lf 1695943) (lf 3424517)) (node (node (lf 30238247673875) (lf 12214460470) (lf 30238247673875) (lf 30238247673875)) (lf 11879702695) (lf 12691900403601361141784) (lf 3359023)) (node (node (lf 103914654638229) (lf 14362001487) (lf 103914654638229) (lf 103914654638229)) (lf 104465886920854) (lf 130307766132901) (lf 3539287))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (lf 88255274378863047984037892) (lf 1026937276495052932) (lf 130857454665904)) (node (node (lf 7674638256168252833928) (lf 11274838056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1044931881915957412) (lf 102157552558725185994768402) (lf 3326223)) (node (node (lf 118209782210711) (lf 14362001466) (lf 118209782210711) (lf 118209782210711)) (lf 11215841098488869093392) (lf 6376087579) (lf 3522871)) (node (node (lf 6375596055) (lf 136353669906516) (lf 6375596055) (lf 6375596055)) (lf 12953559197) (lf 131407277777063) (lf 3195235))) (node (node (node (lf 92919001325701) (lf 15435874311) (lf 92919001325701) (lf 92919001325701)) (lf 125906229436549) (lf 745551) (lf 16712007896)) (node (node (lf 29139004497941) (lf 11543273516) (lf 29139004497941) (lf 29139004497941)) (lf 26941055131685) (lf 990910679573102740) (lf 3244315)) (node (node (lf 88520954929289) (lf 136352327729216) (lf 88520954929289) (lf 88520954929289)) (lf 7084346957107568115856) (lf 1008927826794610844) (lf 3211591)) (node (node (lf 35736342732817) (lf 16644030584) (lf 35736342732817) (lf 35736342732817)) (lf 69823216705591) (lf 57731139051561) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (lf 1335331) (lf 106115557105825) (lf 59930565189677)) (node (node (lf 9961593105864873607174) (lf 15033630744) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 100616656707747) (lf 15906480325) (lf 3195139)) (node (node (lf 117108257235077) (lf 116560312827956) (lf 117108257235077) (lf 117108257235077)) (lf 8707709976289488437388) (lf 48934106603593) (lf 3424553)) (node (node (lf 10604470418) (lf 1597566) (lf 10604470418) (lf 10604470418)) (lf 12617949332) (lf 6778806307) (lf 3195219))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (lf 55528357404707) (lf 46734143692805) (lf 69826438291503)) (node (node (lf 3288604689) (lf 116558702215196) (lf 3288604689) (lf 3288604689)) (lf 89464347790445215167578120) (lf 44535388905489) (lf 3514795)) (node (node (lf 47832447000599) (lf 15033876534) (lf 47832447000599) (lf 47832447000599)) (lf 16040452267) (lf 136904298930391) (lf 3309873)) (node (node (lf 8117288054694580748428) (lf 15301640271) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 104465886920854) (lf 127558718357668) (lf 3359067))) (node (node (node (lf 40133315338245) (lf 1105992) (lf 40133315338245) (lf 40133315338245)) (lf 99517413499043) (lf 98531217785703672605851654) (lf 679987)) (node (node (lf 1812127763) (lf 13892911144) (lf 1812127763) (lf 1812127763)) (lf 1044931881915941000) (lf 46734814781461) (lf 3162391)) (node (node (lf 1253401) (lf 16643981370) (lf 1253401) (lf 1253401)) (lf 11879702697) (lf 51133398294557) (lf 3473723)) (node (node (lf 14966595743) (lf 126458199326806) (lf 14966595743) (lf 14966595743)) (lf 12684992669) (lf 1071984270166769830) (lf 3424613))) (node (node (node (lf 1155085) (lf 1032199) (lf 1155085) (lf 1155085)) (lf 8412526037914533249156) (lf 876635) (lf 15906611389)) (node (node (lf 46732801155093) (lf 13892943916) (lf 46732801155093) (lf 46732801155093)) (lf 59926403964941) (lf 52232641470487) (lf 3473693)) (node (node (lf 119307817394325) (lf 1695811) (lf 119307817394325) (lf 119307817394325)) (lf 3557187603) (lf 12913148743045081579550) (lf 3375433)) (node (lf 123705863954589) (lf 69823216672799) (lf 136904835916005) (lf 3260783))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (lf 123705863938201) (lf 1581121) (lf 16712016101)) (node (node (lf 112711552966797) (lf 98966247473176) (lf 112711552966797) (lf 112711552966797)) (lf 56627600613411) (lf 1679437) (lf 69826438225983)) (node (node (lf 83418980732527781374738436) (lf 126455380754476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11068532859376786243596) (lf 12617969311018801217558) (lf 3277089)) (node (node (lf 972861642219094152) (lf 14362001475) (lf 972861642219094152) (lf 972861642219094152)) (lf 3959840787) (lf 122609909481630) (lf 3539273))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (lf 6644129827) (lf 565315) (lf 15906676941)) (node (node (lf 1302663) (lf 92369446043676) (lf 1302663) (lf 1302663)) (lf 127005875298467) (lf 8707854109071898083468) (lf 3285391)) (node (node (lf 117110136283269) (lf 136351522422836) (lf 117110136283269) (lf 117110136283269)) (lf 3154468903) (lf 66526426882073) (lf 3195179)) (node (node (lf 51129237069845) (lf 1835080) (lf 51129237069845) (lf 51129237069845)) (lf 30239992635415) (lf 57731139264581) (lf 3490133))) (node (node (node (lf 73735) (lf 12080021511) (lf 73735) (lf 73735)) (lf 29139809902597) (lf 97926681079912863791333380) (lf 16040960177)) (node (node (lf 11879456909) (lf 136349911810076) (lf 11879456909) (lf 11879456909)) (lf 92919941079177) (lf 14027432081) (lf 3211529)) (node (node (lf 84023517546408279781031942) (lf 12885426234) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 26941189365801) (lf 136903762026649) (lf 3506485)) (node (node (lf 1302559) (lf 16644694136) (lf 1302559) (lf 1302559)) (lf 1414162721943142426) (lf 61029808365607) (lf 3342685))) (node (node (node (lf 40133852274697) (lf 14228185172) (lf 40133852274697) (lf 40133852274697)) (lf 125905692598437) (lf 99135754527527676485877828) (lf 206716776947800)) (node (node (lf 1220629) (lf 126455112319016) (lf 1220629) (lf 1220629)) (lf 58827831861283) (lf 12544200349672429617172) (lf 3375385)) (node (node (lf 10330573015638421454868) (lf 12885549120) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106114751766673) (lf 15101305045) (lf 3408193)) (node (node (lf 14966841503) (lf 16644833400) (lf 14966841503) (lf 14966841503)) (lf 35738356244511) (lf 57731273498697) (lf 3408231)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 106113677861009) (lf 1441222253865320496) (lf 1117020816129425576)) (node (node (lf 918828892453707908) (lf 10201096216) (lf 918828892453707908) (lf 918828892453707908)) (lf 30239724199971) (lf 6241755205) (lf 14093889002892771967038)) (node (node (lf 99516339626131) (lf 12080070708) (lf 99516339626131) (lf 99516339626131)) (lf 103915460010125) (lf 122609976533143) (lf 3211559)) (node (node (lf 32437673631771) (lf 15301640259) (lf 32437673631771) (lf 32437673631771)) (lf 169328347856916) (lf 1013431976714764496) (lf 3260747))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (lf 11476983971) (lf 1614019) (lf 15906480301)) (node (node (lf 1695919) (lf 10469457948) (lf 1695919) (lf 1695919)) (lf 1384489) (lf 778319) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 12214362166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449600047) (lf 66526426767385) (lf 3440941)) (node (node (lf 10478164982626875818004) (lf 1032264) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1396146124410372118) (lf 13134550210374361710628) (lf 3424599))) (node (node (node (lf 1122439) (lf 475143) (lf 1122439) (lf 1122439)) (lf 55528894341157) (lf 125908377182341) (lf 130857723298000)) (node (node (lf 11879587985) (lf 100066832859176) (lf 11879587985) (lf 11879587985)) (lf 128104447402121) (lf 5704933395) (lf 3244303)) (node (node (lf 118208171548823) (lf 647226) (lf 118208171548823) (lf 118208171548823)) (lf 26941055115281) (lf 1117012018962530456) (lf 3424567)) (node (node (lf 6375612447) (lf 15034122324) (lf 6375612447) (lf 6375612447)) (lf 12953559221) (lf 13208337187768711561254) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 1835143) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 99517413499013) (lf 99135754527527676485861384) (lf 2040040)) (node (node (lf 46731190509587) (lf 100067101294636) (lf 46731190509587) (lf 46731190509587)) (lf 11678351531) (lf 120960776315028) (lf 3490073)) (node (node (lf 88520954929301) (lf 15033958464) (lf 88520954929301) (lf 88520954929301)) (lf 12953460905) (lf 14832804045) (lf 3547567)) (node (node (lf 35736342749209) (lf 15301853284) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956079) (lf 57731273269289) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 7084274890716363292816) (lf 1441222253865205792) (lf 7449960491)) (node (node (lf 385055) (lf 13892780056) (lf 385055) (lf 385055)) (lf 88859811084653856798556166) (lf 14832771277) (lf 211114890559552)) (node (node (lf 99516339658901) (lf 12080185396) (lf 99516339658901) (lf 99516339658901)) (lf 8707655931444491223180) (lf 118761685827734) (lf 3326247)) (node (node (lf 10404368998033204142098) (lf 16643981379) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 1013430876934635680) (lf 3211601))) (node (node (node (lf 13221568645) (lf 10200743943) (lf 13221568645) (lf 13221568645)) (lf 29139809902627) (lf 55530505183301) (lf 15906480301)) (node (node (lf 2214731785) (lf 10469572636) (lf 2214731785) (lf 2214731785)) (lf 26940786647049) (lf 1827023) (lf 3449251)) (node (node (lf 47830433718291) (lf 13893025846) (lf 47830433718291) (lf 47830433718291)) (lf 12819243183) (lf 123709622509781) (lf 3178801)) (node (node (lf 103914654638221) (lf 14362992726) (lf 103914654638221) (lf 103914654638221)) (lf 12752183462) (lf 128108474179749) (lf 3178841))) (node (node (node (lf 1122313) (lf 1105987) (lf 1122313) (lf 1122313)) (lf 95119098552483) (lf 1630279) (lf 129757943038128)) (node (node (lf 1204243) (lf 13087604776) (lf 1204243) (lf 1204243)) (lf 8560081976655523119240) (lf 1744981) (lf 3440913)) (node (node (lf 6715326495144419672198) (lf 1835066) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751783085) (lf 6107586587) (lf 3359035)) (node (node (lf 10805829787) (lf 14228111444) (lf 10805829787) (lf 10805829787)) (lf 103915996946589) (lf 128108608413863) (lf 3228003))) (node (node (node (lf 92919001391241) (lf 15436144742) (lf 92919001391241) (lf 92919001391241)) (lf 6641602578041397330052) (lf 876623) (lf 1941725)) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (lf 26941055131661) (lf 1761367) (lf 3277083)) (node (node (lf 119307817394327) (lf 12885934144) (lf 119307817394327) (lf 119307817394327)) (lf 3691421747) (lf 1826911) (lf 3227975)) (node (lf 35736342700049) (lf 69823216705583) (lf 66527500509225) (lf 3342701)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 2617548835) (lf 106115624304816) (lf 59930162339885)) (node (node (lf 1187975) (lf 125354526933016) (lf 1187975) (lf 1187975)) (lf 127004935774371) (lf 13758931085) (lf 3219847)) (node (node (lf 117110136316053) (lf 117659824472116) (lf 117110136316053) (lf 117110136316053)) (lf 1433647) (lf 66526426882133) (lf 3457321)) (node (node (lf 1286173) (lf 647240) (lf 1286173) (lf 1286173)) (lf 12148048020) (lf 7181492323) (lf 3375445))) (node (node (node (lf 11074183301) (lf 11274616839) (lf 11074183301) (lf 11074183301)) (lf 55528894275619) (lf 55530236715013) (lf 13503516619794991923246)) (node (node (lf 5436088337) (lf 117658213859356) (lf 5436088337) (lf 5436088337)) (lf 10920940888539839889416) (lf 1513254010252525640) (lf 3522821)) (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 12819226791) (lf 123709622509721) (lf 3375413)) (node (node (lf 8117414157133615939732) (lf 15302516836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104465886920854) (lf 129757741613220) (lf 3490139))) (node (node (node (lf 22541666164741) (lf 1695751) (lf 22541666164741) (lf 22541666164741)) (lf 125905692565667) (lf 98531217821735768159698950) (lf 203416228479026)) (node (node (lf 3422740499) (lf 116559507521576) (lf 3422740499) (lf 3422740499)) (lf 1400875) (lf 12544200349672429731908) (lf 3211543)) (node (node (lf 18143619768341) (lf 1032250) (lf 18143619768341) (lf 18143619768341)) (lf 12953460911) (lf 51132995575837) (lf 3506491)) (node (node (lf 12819095707) (lf 136353804124246) (lf 12819095707) (lf 12819095707)) (lf 864795044384964764) (lf 127558852591782) (lf 3457381))) (node (node (node (lf 24740957921293) (lf 1106046) (lf 24740957921293) (lf 24740957921293)) (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 15839494332)) (node (node (lf 29139004465157) (lf 116559775957036) (lf 29139004465157) (lf 29139004465157)) (lf 59926672416805) (lf 47834326425623) (lf 3490077)) (node (node (lf 119307280490633) (lf 1597519) (lf 119307280490633) (lf 119307280490633)) (lf 3959873587) (lf 12913288357382577569822) (lf 3408201)) (node (lf 106113677910169) (lf 106115691372719) (lf 128108608659625) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (lf 106113677893777) (lf 70922862583857) (lf 15638241449)) (node (node (lf 774704907479523460) (lf 100065759117336) (lf 774704907479523460) (lf 774704907479523460)) (lf 30239724216359) (lf 5436448837) (lf 1720445434923434078)) (node (node (lf 86321931657363) (lf 136350985551916) (lf 86321931657363) (lf 86321931657363)) (lf 103915728511141) (lf 12617996333166656798742) (lf 3359011)) (node (node (lf 972865490711134344) (lf 14362894422) (lf 972865490711134344) (lf 972865490711134344)) (lf 1482805) (lf 123710025179297) (lf 3162443))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (lf 87650737709102135901454371) (lf 581699) (lf 15906676909)) (node (node (lf 1433735) (lf 94568469331996) (lf 1433735) (lf 1433735)) (lf 127005875364007) (lf 1695823) (lf 3293443)) (node (node (lf 6641530511650192507012) (lf 12080627764) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468971) (lf 66526426865737) (lf 3309867)) (node (node (lf 51129237069837) (lf 15301640264) (lf 51129237069837) (lf 51129237069837)) (lf 34638307581975) (lf 55531981545509) (lf 3539285))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (lf 55528894308389) (lf 125908377247941) (lf 16040927409)) (node (node (lf 10805715081) (lf 10470015004) (lf 10805715081) (lf 10805715081)) (lf 128104447402149) (lf 15101206673) (lf 3227913)) (node (node (lf 100615582834835) (lf 548922) (lf 100615582834835) (lf 100615582834835)) (lf 35737416622125) (lf 136904298930329) (lf 3522869)) (node (node (lf 2214846491) (lf 1032271) (lf 2214846491) (lf 2214846491)) (lf 11584834533905444192282) (lf 56631493189671) (lf 3211615))) (node (node (node (lf 40134926016521) (lf 14362001415) (lf 40134926016521) (lf 40134926016521)) (lf 99517145063557) (lf 99135754491495030974873608) (lf 206716307046488)) (node (node (lf 29138736029715) (lf 136350717116456) (lf 29138736029715) (lf 29138736029715)) (lf 10994736874783114616866) (lf 121510599237829) (lf 3408153)) (node (node (lf 10330573011789929414664) (lf 13893107776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12953460909) (lf 123709890928797) (lf 3440961)) (node (node (lf 1318945) (lf 1835134) (lf 1318945) (lf 1318945)) (lf 69823350956091) (lf 57731273498665) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 1441222253865320480) (lf 7449976939)) (node (node (lf 253969) (lf 13087473688) (lf 253969) (lf 253969)) (lf 56628540137507) (lf 7315497029) (lf 1720444884026638398)) (node (node (lf 117108525670547) (lf 105565196386356) (lf 117108525670547) (lf 117108525670547)) (lf 130304812884133) (lf 122060287959238) (lf 3227943)) (node (node (lf 32437539397651) (lf 15302418532) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 1013431976714764448) (lf 3293515))) (node (node (node (lf 78582687194285503361908741) (lf 3178881) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 93469629776035) (lf 1630403) (lf 15906676941)) (node (node (lf 927837191354318982) (lf 105563585773596) (lf 927837191354318982) (lf 927837191354318982)) (lf 26940786663461) (lf 909391) (lf 3391749)) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (lf 91277957943850287122169894) (lf 12691760790363645214744) (lf 3457325)) (node (node (lf 10478164980977407000588) (lf 14227767375) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1396149973036613654) (lf 13134568224772871192612) (lf 3473751))) (node (node (node (lf 1237127) (lf 1105978) (lf 1237127) (lf 1237127)) (lf 55528357404677) (lf 954875284410613892) (lf 130857723297968)) (node (node (lf 14027071633) (lf 11274764328) (lf 14027071633) (lf 14027071633)) (lf 128104984289445) (lf 6107619411) (lf 3260687)) (node (node (lf 118209782161559) (lf 1695802) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605713) (lf 6376104027) (lf 3473719)) (node (node (lf 2080595991) (lf 125358553464916) (lf 2080595991) (lf 2080595991)) (lf 106115557073053) (lf 13208364209916567142438) (lf 3342687))) (node (node (node (lf 79791760605864921497911300) (lf 15301640199) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125906229502117) (lf 647245) (lf 2040024)) (node (node (lf 46732801122323) (lf 11543199788) (lf 46732801122323) (lf 46732801122323)) (lf 11678343330) (lf 118761551593620) (lf 3522841)) (node (node (lf 84122774184073) (lf 125357211287616) (lf 84122774184073) (lf 84122774184073)) (lf 11879653521) (lf 14832803997) (lf 3178821)) (node (node (lf 18143888220177) (lf 136354877866086) (lf 18143888220177) (lf 18143888220177)) (lf 69823350956063) (lf 66527500738633) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (lf 8264866511433774596240) (lf 106115691421873) (lf 7181459499)) (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (lf 88859811120685952352403462) (lf 15906513101) (lf 3162371)) (node (node (lf 117108525703317) (lf 12080242740) (lf 117108525703317) (lf 117108525703317)) (lf 8707709976289488486540) (lf 122060220711062) (lf 3375401)) (node (node (lf 10404369013426501148690) (lf 16644595832) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103366241058964) (lf 6913040483) (lf 3244369))) (node (node (node (lf 10000375941) (lf 10201653272) (lf 10000375941) (lf 10000375941)) (lf 55528088969251) (lf 42336097181701) (lf 1957999)) (node (node (lf 3288473609) (lf 10469629980) (lf 3288473609) (lf 3288473609)) (lf 10920688686960707141640) (lf 1958095) (lf 3457285)) (node (node (lf 30238650343447) (lf 116560447045686) (lf 30238650343447) (lf 30238650343447)) (lf 16040468655) (lf 136903762043093) (lf 3244337)) (node (node (lf 103914386137229) (lf 1835087) (lf 103914386137229) (lf 103914386137229)) (lf 12752183446) (lf 129757943210180) (lf 3211609))) (node (node (node (lf 13745036271621) (lf 1597575) (lf 13745036271621) (lf 13745036271621)) (lf 99517145063587) (lf 56630687899719) (lf 811091)) (node (node (lf 1543675923) (lf 11274879016) (lf 1543675923) (lf 1543675923)) (lf 1044928033423917192) (lf 48933972369477) (lf 3490067)) (node (node (lf 7895918115861830975622) (lf 15301640250) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11879702701) (lf 12765570287955625000986) (lf 3391803)) (node (node (lf 10805829783) (lf 15034138710) (lf 10805829783) (lf 10805829783)) (lf 12685058221) (lf 130857454854342) (lf 3375461))) (node (node (node (lf 684626317392527492) (lf 16643981319) (lf 684626317392527492) (lf 684626317392527492)) (lf 8412526040113757855906) (lf 745539) (lf 1941693)) (node (node (lf 29138736029701) (lf 11543314476) (lf 29138736029701) (lf 29138736029701)) (lf 59926672416811) (lf 48934106587159) (lf 3391773)) (node (node (lf 119307280507017) (lf 589891) (lf 119307280507017) (lf 119307280507017)) (lf 3959857203) (lf 69825364451415) (lf 3260743)) (node (lf 10625473221738958618640) (lf 69823216705567) (lf 13282196222757233557544) (lf 3211631)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 2885984291) (lf 106115624304800) (lf 1639370194860933196)) (node (node (lf 1302673) (lf 126454038577176) (lf 1302673) (lf 1302673)) (lf 100617059377319) (lf 15906611405) (lf 3227907)) (node (node (lf 99516339626117) (lf 15033860148) (lf 99516339626117) (lf 99516339626117)) (lf 3288719403) (lf 48934106603545) (lf 3506473)) (node (node (lf 18143888236565) (lf 1695816) (lf 18143888236565) (lf 18143888236565)) (lf 103366241058964) (lf 6913024035) (lf 3391829))) (node (node (node (lf 13221666949) (lf 11275395112) (lf 13221666949) (lf 13221666949)) (lf 29140078370853) (lf 55531042086981) (lf 13503584176538449985582)) (node (node (lf 5436219409) (lf 15033663516) (lf 5436219409) (lf 5436219409)) (lf 10920940892388331929608) (lf 1513254010252525584) (lf 3547567)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 16040452263) (lf 136903762043033) (lf 3391797)) (node (node (lf 8117414157133615939724) (lf 15435874383) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 34638576050203) (lf 1892455) (lf 3178845))) (node (node (node (lf 40133852209157) (lf 1105999) (lf 40133852209157) (lf 40133852209157)) (lf 125906229436579) (lf 963883583311200390) (lf 2039929)) (node (node (lf 82814444134824463330082835) (lf 117659019165736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32438747504683) (lf 12544200349672429731860) (lf 3227927)) (node (node (lf 13745439023113) (lf 12885450816) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 1567303803656110156) (lf 3522875)) (node (node (lf 14966579355) (lf 14362329174) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 130857387475110) (lf 3506533))) (node (node (node (lf 42333143965709) (lf 85772107743256) (lf 42333143965709) (lf 42333143965709)) (lf 8412526040113757855876) (lf 1695949) (lf 70927023726687)) (node (node (lf 46731190509573) (lf 117659287601196) (lf 46731190509573) (lf 46731190509573)) (lf 11068262641749675245580) (lf 52232641372183) (lf 3522845)) (node (node (lf 720660063086346376) (lf 1695939) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691405347) (lf 105785658223678075989245982) (lf 3424585)) (node (lf 123705863954585) (lf 106115691372703) (lf 16712016103) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (lf 123705863938193) (lf 70922862469153) (lf 136904835899561)) (node (node (lf 918820095555379332) (lf 10201022488) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628003282983) (lf 6241787981) (lf 1720445434923434046)) (node (node (lf 99516071190675) (lf 11543756844) (lf 99516071190675) (lf 99516071190675)) (lf 130304007577765) (lf 122610110881991) (lf 3391779)) (node (node (lf 972865490711117960) (lf 1835075) (lf 972865490711117960) (lf 972865490711117960)) (lf 1387137825643986964) (lf 123710025113761) (lf 3195211))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (lf 11208532131) (lf 680003) (lf 1941709)) (node (node (lf 1433759) (lf 98966515908636) (lf 1433759) (lf 1433759)) (lf 6715398561535624495238) (lf 663631) (lf 3318163)) (node (node (lf 7822122132367603810436) (lf 12214288438) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228243495) (lf 48933972287513) (lf 3375405)) (node (node (lf 51129505521685) (lf 15435874376) (lf 51129505521685) (lf 51129505521685)) (lf 1396149973036711974) (lf 13134568226422340206660) (lf 3359063))) (node (node (node (lf 319495) (lf 12214255623) (lf 319495) (lf 319495)) (lf 55528088969221) (lf 117111747289221) (lf 15906709681)) (node (node (lf 11879456905) (lf 94569274638376) (lf 11879456905) (lf 11879456905)) (lf 97318121824393) (lf 5839167571) (lf 3162383)) (node (node (lf 118207768879251) (lf 1597498) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622121) (lf 1117015867454570708) (lf 3359031)) (node (node (lf 2214846487) (lf 1695870) (lf 2214846487) (lf 2214846487)) (lf 106115557138605) (lf 13208364209916567371846) (lf 3244383))) (node (node (node (lf 40134926082057) (lf 14362402902) (lf 40134926082057) (lf 40134926082057)) (lf 125906229469349) (lf 99135754527523827993837576) (lf 1693423836756508760)) (node (node (lf 46730922074131) (lf 11275321384) (lf 46730922074131) (lf 46730922074131)) (lf 10994736881380318601250) (lf 119311307415701) (lf 3424537)) (node (node (lf 10330573015638421454856) (lf 116561118134336) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11879686289) (lf 15101305037) (lf 3473729)) (node (node (lf 18144022470681) (lf 126459138850916) (lf 18144022470681) (lf 18144022470681)) (lf 35738356211759) (lf 66527500755017) (lf 3506535)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (lf 123708011454617) (lf 11806492703664705503264) (lf 7315742763)) (node (node (lf 385041) (lf 10201137176) (lf 385041) (lf 385041)) (lf 56628540203047) (lf 7315628109) (lf 70927023808577)) (node (node (lf 117110136283283) (lf 12080144436) (lf 117110136283283) (lf 117110136283283)) (lf 6936768500368374268044) (lf 999917878962077846) (lf 3260711)) (node (node (lf 50031738724379) (lf 15435874371) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 1013431976714698912) (lf 3342667))) (node (node (node (lf 10000343173) (lf 3211649) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 1613893) (lf 15906676909)) (node (node (lf 1187857) (lf 10469531676) (lf 1187857) (lf 1187857)) (lf 22542605918217) (lf 1712335) (lf 3416479)) (node (node (lf 17044108140563) (lf 12214403126) (lf 17044108140563) (lf 17044108140563)) (lf 11879702699) (lf 12691900403601495359512) (lf 3522861)) (node (node (lf 10478164982626875768844) (lf 14228774996) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 105015642742935) (lf 13134568226422339960868) (lf 3490135))) (node (node (node (lf 1368199) (lf 12885426183) (lf 1368199) (lf 1368199)) (lf 55528894275589) (lf 1026932878448541828) (lf 130857723101360)) (node (node (lf 14027202705) (lf 105564391079976) (lf 14027202705) (lf 14027202705)) (lf 792726454291169416) (lf 5839151123) (lf 3293455)) (node (node (lf 118209782145171) (lf 14227767354) (lf 118209782145171) (lf 118209782145171)) (lf 35737416572945) (lf 6241869851) (lf 3506487)) (node (node (lf 4228112407) (lf 126458065109076) (lf 4228112407) (lf 4228112407)) (lf 12953559213) (lf 131407277777095) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 15301927012) (lf 92918464454789) (lf 92918464454789)) (lf 125905692565637) (lf 630851) (lf 16712007896)) (node (node (lf 15944596496389) (lf 105564659515436) (lf 15944596496389) (lf 15944596496389)) (lf 1417261) (lf 120960574849172) (lf 3195163)) (node (node (lf 119307280507029) (lf 126456722931776) (lf 119307280507029) (lf 119307280507029)) (lf 12953460881) (lf 14832738461) (lf 3227973)) (node (node (lf 35736342732825) (lf 15436071014) (lf 35736342732825) (lf 35736342732825)) (lf 34638576148527) (lf 66527500738601) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (lf 8265006124671624773776) (lf 106115691421857) (lf 1941613)) (node (node (lf 647215) (lf 117657945423896) (lf 647215) (lf 647215)) (lf 96218610196643) (lf 14832738501) (lf 3187075)) (node (node (lf 99516071190661) (lf 13893009460) (lf 99516071190661) (lf 99516071190661)) (lf 8707709974640019669132) (lf 1777753) (lf 3408169)) (node (node (lf 10604478619) (lf 1032259) (lf 10604478619) (lf 10604478619)) (lf 12617949348) (lf 7181475939) (lf 3342673))) (node (node (node (lf 11074117765) (lf 10469212167) (lf 11074117765) (lf 11074117765)) (lf 29140078338083) (lf 55531042054213) (lf 69826438324327)) (node (node (lf 5435957257) (lf 13892812828) (lf 5435957257) (lf 5435957257)) (lf 10920940892388331929636) (lf 1712209) (lf 3482023)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 12819226795) (lf 119311441764505) (lf 3260721)) (node (node (lf 121508719730837) (lf 1835215) (lf 121508719730837) (lf 121508719730837)) (lf 12282282134) (lf 129757943210148) (lf 3227993))) (node (node (node (lf 22541129293829) (lf 589831) (lf 22541129293829) (lf 22541129293829)) (lf 125905424130211) (lf 98530627489893313900199942) (lf 811059)) (node (node (lf 1812111379) (lf 11274936360) (lf 1812111379) (lf 1812111379)) (lf 1044931881915957384) (lf 51132995625029) (lf 3178773)) (node (node (lf 7896026205551489900678) (lf 15435874362) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106114751783081) (lf 1810525) (lf 3440955)) (node (node (lf 12819112095) (lf 125358687682646) (lf 12819112095) (lf 12819112095)) (lf 12685058205) (lf 130857454854310) (lf 3391845))) (node (node (node (lf 756683911430455428) (lf 16644104312) (lf 756683911430455428) (lf 756683911430455428)) (lf 8412490009117514285188) (lf 876611) (lf 1810621)) (node (node (lf 46730922074117) (lf 11543371820) (lf 46730922074117) (lf 46730922074117)) (lf 59926403964965) (lf 52232775720983) (lf 3440925)) (node (node (lf 88520954912905) (lf 1597512) (lf 88520954912905) (lf 88520954912905)) (lf 3557187619) (lf 69825364418591) (lf 3342663)) (node (lf 106113677910173) (lf 69823216672815) (lf 15638257893) (lf 3244399)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 2886000675) (lf 106115624206496) (lf 1639370194860736556)) (node (node (lf 1433745) (lf 136349643374616) (lf 1433745) (lf 1433745)) (lf 127005338443943) (lf 14832738445) (lf 3252619)) (node (node (lf 117108525670533) (lf 125356405981236) (lf 117108525670533) (lf 117108525670533)) (lf 3288719399) (lf 66526426882121) (lf 3522857)) (node (node (lf 18143888236557) (lf 14227767368) (lf 18143888236557) (lf 18143888236557)) (lf 103366241058964) (lf 106993846205060452603936802) (lf 3424597))) (node (node (node (lf 13221798021) (lf 11543085063) (lf 13221798021) (lf 13221798021)) (lf 24741763391493) (lf 46734412128261) (lf 16040911023)) (node (node (lf 82209907429036952849055752) (lf 125354795368476) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 10920940892388331913224) (lf 15101206733) (lf 3383707)) (node (node (lf 84022336846697872777953286) (lf 136351656640566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040583343) (lf 136904298930389) (lf 3424565)) (node (node (lf 8117414155484147122316) (lf 15436734566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1414164371814629418) (lf 57731273482279) (lf 3195229))) (node (node (node (lf 40134925950981) (lf 1695879) (lf 40134925950981) (lf 40134925950981)) (lf 99517413531813) (lf 1035941177349128326) (lf 1693423836756508760)) (node (node (lf 10134659219) (lf 15033761832) (lf 10134659219) (lf 10134659219)) (lf 32438613270563) (lf 12544182333624451366932) (lf 3277079)) (node (node (lf 18143619751945) (lf 13087801408) (lf 18143619751945) (lf 18143619751945)) (lf 97318390276241) (lf 1567303803656044572) (lf 3350935)) (node (node (lf 12819095703) (lf 15302656100) (lf 12819095703) (lf 12819095703)) (lf 35738356244535) (lf 1908841) (lf 3539301))) (node (node (node (lf 24740957888517) (lf 92369177608216) (lf 24740957888517) (lf 24740957888517)) (lf 1368103) (lf 1679555) (lf 70927023726655)) (node (node (lf 46732801187861) (lf 15033794604) (lf 46732801187861) (lf 46732801187861)) (lf 11068532859376786292772) (lf 12617996333166656897094) (lf 3178785)) (node (node (lf 7969714099905612644488) (lf 14227767363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691405331) (lf 123710025162911) (lf 3457353)) (node (lf 123708011454623) (lf 105565935485086) (lf 15638257833) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p1856964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f840468055004a008c0138005000600043a087430d6e1ae43ed87a30b5a183c17287210e461a5c34d87ed0db6050426384e10ab6187a3f0c005000216542cb829305ca1c3c38547758d5e203c332455d89a20234047805500ae2ab41d183a5016a02cc0128023004215743d98775118e2384467838d0e7e1acc37b81af0aae18bc3dac3cf0cf51ece20483870f3328143b147758aba1344046808f00aa015c55683a3074a09fc05a80b300b200940118053071a1cf4357876308121c9e4b089a511ea0d7413182ce8e1f2074391455d80ae01642ae88d48df30f1c1cb455d89a201642ae46a789be1706509880e8abb244c2e084fb91ea13d61ea839685cf023c002872305ce2ac2268c27f011a023c02a8057155a0e941d18001000613440a084f5016a02cc048802500460084003800509f610243b087630d7e1abc40186f50e5206bc181854f0c1e2ac423d869b0f0a1c2c34b82930f7a1fb42ae45f5930200722e2c4c70cb517064898267134913ee13f808d011e015402b8aad074a0e8c000800309a2050427a80b50166024401280230042001c00284fb070e2abc39d873f0f0a1e1c3c686bf0d661a5c34d86a710061bdc39587bd0fda1c2c39281af06060a4c173860f0abb18742ca865b098e1572296c863135e02b227dc12d04fe015402b818900b2014c27d888f122625dc42c88d512c2267c1b5811b059e03844ff44fb80ae0004047800504fe023402a8aad074a0e8c00184d1028213d40298021004e008c0128059016617142a78ab10d361c2c149882f0f6a131c2fa85950cb6200c40286bf0d5e1e6c3ea882509be16ac28b851b0bbe1704450812d09f606140c1852d020e0b544bb885913fd1b6618185ad0e561a4640987d88c7b251c426801c8beb244c46a8961134a0f2c13383968b8b06bc37b86b30f3e14c4489897710b223544b0899f079629f227ac0b50166015c02c8055004a008c0108053003e17d43578763081213d41c3873f0d661bdc39585c48beb1bd439485c5835e123c18144f589061714181872d0d6e1be40d785570ab613d42d0888f122625dc4d1899f089e150408d84f08b8b186c27a44d1811a023c02a8057155a0e8c05a80b3012200940118021000e001400180010db21b6c36e86df0d2e1a6c34f86a30dde1c8c3c387990f8e1fdc387877505262abc173819515620b84046808f00aa015c55683a5016a02cc02c80250046008402984d1035e1bd437c86af0d6e1d8c39684090606186c13f84f48b8314bc34984f70d1113d627a85bf91aa18144d24531898e138227ac4f509f514b6467820f11bd13ee48688c909f30dac16b44f591aa2acc4d244d1905a1ecc046808f00aa015c55683a3074a02d4059805901220094013802100a6001c001848f0ab60c0c39387290e561afc35786b30f4e1f8440188210ec6203c3ec840909f614b432a84d10b5a13e427a85310d1a1a242e085c48a6314c431e85c68a6320b429886910cc514c63f585f48a5b09fc29885790a5a196c2ca85c30b7e1a343328ab511aa269430389a8956b27ac46a89131567099c16a457b86d61942298c57b0a6213dc32d85c30b7e198434686908af713fc2bd865b0b8616fc34385c58cca1a4a27dc08d011e015402b8aad0746016404880070002171422b84fb0cb50b9e23c818f05cd2ac63c386ef012202340038003032a0b8423d4aaf870e1cfc35986f70e5606bc181848f0a9e183c23d4aad800a000c000813f05221b7c555c7fb0e1d29c6538840a9553181c3384aa78a8a268a51cc3df14712a96301866a954728cc38a4aa18a6a19b254fc3f10d112a761d4816315371d1c41186e29533026423d86c9103a1e1a54bc3b3076e077c0aa4a95934e2a4e2fe86689523103451a83a8951f15942754a8d8c0619a2545c53f1513158c2754a878bf219aa542c3e9146f28dc2054a838a8619ba540c10f073129c63438a7110411d4635e875094ff208c4104a7d872e0e6408789fe94f7099c53cc6050b6d29de409881094eb0d240f7841294e70974138801c8e97204c3a547ab904e204c3d54a7190461d82537c52313411d1635e874494db0594535c73d14d3207c3724a67948e1d0a532c10909d5298e10680ac94c3200c32d4a5f845e16da52ec36b03f6107a52dc3df075101b604c806d0d8e206c3604a598eee1b4604c86ab0da1295e11e838894ab07fc10880ac94a71d143328a518d7a2062527c42f09bd1896312826d0b6d29361a08652949718942db4a49848a0e22523c6b90f45291628b853909ba131c4d0422986320c5411482ec9487207c3b14a418a8619b251fca33101928f61e5841a9477208c3f04a3986920a242048a37874e28d63b08a3390461d1a518c01d0552037c1db4a2f801a005c13b4a2d8c1219aa515c40d14532044513c8130ec906ae0d781ab00fe06340c58a258012026434c881d0d91288e0048a218d3e1a7250fc741143b20043ed4a1b86e60e2a50cc409142f1af43b44a158ad61202509c81f0f3928462b38480941f038c1ce4a0d801211ec34e880b0f11282e359873e9413207c4074a07901e281640f873c940702641a886c710361cca500c20703f202b24ffc25504ca00724fec5ff05420b5a4fdc94912aa253c21b84da93f3041c00e49f78ade12024fac9d50a3e268a4f9c3970732041c08b82550039) (ReplayFast.packedGroup 6 0x198a002c553000204b40598059004a008c013802100a6244c00288b315e22bd4578894906ea0e3c3a186b913461e8c29d83a313412ad61ba8952954f18844b649ff87e225ca4f9c253059d208608a856d09d51aae355878e8e7f2ad44b0455380b226a455382e78c1219c2002c1a90dee1acc39f83908003015c02c88d500aa0b9c000800510fa0f5c2a986ef82160e622a9c835111a27fc1cb419190d626240c842e780b2001400088b312ee21640c8c3d713e5000e18188210f3d0006571805515ca220c0018889000a21f40c480010e861ae43d18553112a2264449888d0aca08241e8867b037a1284240400380aa02d4059802500460b9c5694001800a015404680250046000c0008acb071a04fc1ba86dd03221a7c3784553800a01540468023004e000c00083a302821b6c34d86ef0326154c2a784e095c701644898af315c62bd64cf854113452b8e28b8ae30e861ae43d180590046009c26f84c7134614ec4d04af3800a0164459812d00a62bc60c28aef8406268a576c2d7044e0b62574c29d01592b9602c891313520164012802715d219c42ef86070c02269457289a695d716545634ae980aa01644478023004e145c2a1853d133e26842638ae315cf299c26f4ae58b2a16ac3ed86b70e822b8e012802307212b861ac82d695bf299c1c74add8f32104a002c05700b2001446a4adb940e198256cc5ab0fb61adc3a0839095af0f5412c839c95ab096427a46f5903e1bd2569c41315831e641c8400580b20154002888e955f0f543ecc6290cf51c9e1b087268b7f162c2c981d904250b9e34788a0800b015c02c80250046009c17380050fb226a41c887410d6e1f6c2df89f9155d1f6600285df05ce02cc02c8055011a009401180270042000c00086070c0226943ec89a6800b016400282e7016a02cc0128023158226a41c8873d0d5e1d8c209868f1355290e2a286708fb316542d587d90fb61acc35b86f70e8206bc1c7854f06e60dd40ca8a43027d0b9e02c891300b221640c4812d00b202bc029801f12ee2674390899f13460a5c17388f507aa27ca14bc185030607f408380ad003a27fc14b8359059d29f63ed86610e571adc40a4721823629f4390839a85cf001428b8059016a02cc02a808d004a008c0138021000600044d1853b1342131c26f879d0f3e1abc35987630dee1cac0d782fd0ab60b9c34d86db027e2524568c3df08112b3e5148412959b097c27a400580b20154002888e8e4327fc1c980e0800b01640028960872b0a641db422b8e8a0e32003c36105b100160038005033604b402c80af004a008c0138053003e0d744bb899d10b208ac489839513521c844cf8acd125e2b0c05681fb02fa042400e825305320b3a566c373071a1cec35f8747074e0f741e7841a8e4321644ce835d0e42177c567892f158602b40fd8acc959f0dcc1c6873d13461abc107880f030a145c332472190b226741ae82d905ae098c4d28721015a07ec0c289a30a2e14ec4d084c709be1e843d186b70d721f6c3a189f9134e0a844978acb86e60e324fcc5950bc216aa390cab7053e24bc56589a6872b0164029812d13460c3e1078545030908ae1ae872104be0f1c1878395045627e2566c3fd083d2b2e1b985950bc22b261c68ac7943e16aa187c30f062212840434ac58fb620043d04ac3853a2ae2560caa70ce12ad61c28ab4957f0ccc55ec1d701592aee1ac80ac95730fec1d84ab786ae0a7416b4ab38d6e1d0237ec6bd0df91cb6400872c800f01644bb885912c223d40038ab2956b25dc42c8ab392260f2c4f94a0994121f5a558c35701590ef640f87d6800f001405a80b300aa0244046802500460084003800300020e4439d873f0d7e1acc3a386f70e5606bc18182fd0a9e123c307847b05ce1e2c34d86a30db61bcc09f83bd03292ab616c82d7044e09ea528c255072d0ef61bd83bd074d20be13387238c4216da002c05700b2001446a44d1942a19ea1d2c20f02fd0e8e28d808f898e137a002c005011a023c02a8057155a0e8c1d2827f016a02cc02c802500460084029882f0e46008c01280b3016a0234047805500ae2ab41d283a30f6609fc02c8053122623d412f84d08ed31da452886608e4f18a4329472380a600840138023004a015402c8057016609fc046808f155a02d41d283a3000a20bc3918727071a1d0435b87db12c223d41ae82d70bbe16ac2ca8aaf8bfe269a393c0530042008c012805500b2015c059827f011a023c55680b5074a0e8c002882f0e4d292e1318a4a94871b6c4c0c81d0ddd20be4c0882f08120bf43b18729903e1ca24c0c38705fa208439f482f911e244c4bb885912c20dac167882f13fd251e1e58398905f0f2c2ae482190261caa3f0c5c10cc9001602b8059000a23522aec1070731001602a8059000a223a268c361059d0016047805709a215740468055155a0e8c1d280b5016601640128023000a1f843d98820905b290c3eb482191ea244c4cf811b04be0e6a3f0c08f00ae1f8413f8059004a008c01380530e460e343a086b70fb616ac2ef82d70fd70d841b588ee800b023c02b84d10aba1f840468055155a0e8c13f8059004a008c0138053000a0e3439187eb0b56177c16b836111e91fae046808f00aa015c55683a5016a02cc3eb86af0ec61022391c961122623d4390c35d04be0b3a002c08f00ae)) (q (ReplayFast.packedGroup 6 0x149421b8999138e12045bc8b230b4626644e384810906265c43c89c507ae0f5426b88c496f3168c401c0e30735135e4838665101a203c35f86af10061e743eb869d09be138c12682390caa196426484cb16f6135a0cbc1db032d2d1621b85df168a27c42928b7916fa1dd42d183d7118a177c4cc89c70902120c4cb8879138a1a7434fc22f07351a763eb879d16ea16ac07e80eb0caa165c2cc800909b61a742ac869f0f131e2423d4b7f83de10325bec999138e1204591c62716452de64f88b790d5e203c2ef866496f3038c2ef85a31332271c2408483132e21e44e2879d0fae20145ba84df09c6195432c84c90996135c5bc83d5120e093411c8b7b8c3228325bcc7d70bbe2014071879d09be195432c84e309ae185c5bbc4e30aae19ea5bac79d0fae2dc2534ca690f392dbe2d78b6b877a1c5a5a2c66d0b462d143ed86b70f422dbc071839907ae23140798b6b11412d162d18b45045e13d4483824116e728b44734b4d8b2a169a5a2c5df086e2dca2e2c595098e137c2e2879b1046200a4fbc14d0a25168e4cc89c70902189c2d147a3920e2d3446245a392b626644e389250b4627c45a289eb06ea1e8c07f80f9118a22844fb867b07b2241c12583890e821adc3ed89ab086e2dd45b5866896eb241c12585df16e52dc62d5865509bd1e8e4ad89250b4627c41ba838b0e861ae43d18b4516e227aa5b9c5ab0b2a17f44f74b718cda2dbe28b89e50a7226ac4ee8b6d886e023a5b5c54513c92da621b84e296cf27dc5b1c3d10cf52d162d189f1124a2d1407c88a114f227925a2c9e5124a256c1ba8b630712168c5a289f096cb14f43364b458e861ae43d189ab0c0619a45a285170a72137c26389dc96c7168c4f8822f16c3180c2db4b558a4e2bd6033816894f315143364a019332271c57a45a39332271c5aa89f7124a256c1ba84811356168c4f78b530bce203440786bf0d5e1d4c39e8a0115f60e2c11780e3169a29e44834b57829a0ed2500c999138e12043168b570b2a27aa2d1c9ab0a4a2d5449285a3140227725a2c42f086e2d12500c999138e27dc240887b16be19942ef85f313ca239c31384bf0c96194c31f836d140202b42bf858e96bf256c4cc89c713ee0dd4240880d101e1afc35787530e7a2bec1c5822f01c62bcc5a6890714ae092c47389eb0bf616da5a6c3d916992d760a783b696b703e426f4b5987b219ea5abc95b06ea26644e384810c2e18b431989eb120e10dc12585530b4d2d56492895b06ea231407f838b0e7a1abc40789ab0a4a2c965928664969317dc2da4b259332271c24085df0bda17cc4f588e70c5a2c942db85b504c612445a483da96a714945a8c5e70cc92d3e31685b496372c6c3314b4d810606fc18b818905b60f0a2d1c51b09e6256c1ba8999138e12042d180ff118a27dc579867b07b2241c4e3887b133229e439e86af101e19942ef89e5097e26ac22e86530be617b42f388e713d627bc2db82c10bb529e652b838911ce08bc1258a7913d52bce4cc89c715e52d2e1e882010cf612840e045a39332271c24086270b452d261b586528b47256c1ba85a2968f05c416745a3898e146c1c5873b0e7a1d0c35f86af0d72200c40787a30cb619941d185a30bbe10bc5a2c5b513d52d0e319867a96830a641d94b3f9636199a59ec4450b751e2e11f82be8d4711ec351878a9677020c18c469b86f604c409a80090d321a6c364809916730a141f783a6966b019c2958b1f166a059259bc66702c62cd640b8b338f9e1baa598c5ef0cca205435b871b10221acc3b281ef1662102415b83dd04fe256c56883b312812cc61a483d5120d2cbe1db83b3025a0f740b18b2d88122cae51386e696530dd452b4a6383fa298a593c14d076d2c963168b23938e2664590ca1113c92c7e29586669423284433d4b1d85120e9a58dca0707152c66022804707552c5e2f28289056d2a161b98a84962b0a242f582ba96272bd424b84809623281c1c447a781f20e4213ec8230f4d09d613a800f04f92c3e1058369083d1b5e06580ac82070024081869510361b5a585c26f04b60072581c4e9088a120257fc8b1116e22f457f84bf09012bfe57f88b30bda22fc2f988a3117a177c58588ad16062314586c68f0cc52c0e45b88b11072145c28f852b117621f4581836d06b202b42bf814b0a212c0e581865296172bfc45985ed117e17cc45185df06d618843294b09829202b2583c20f0b252c160f2840c9607188c2404b01841a2aec3294aff8cc21994462868f115a22f44598517116e22c4292852b117221f42b1820f09d2164c248848095fb0dbc1ad80ac8f0b13142c846978d2e1e1423d44d78cb6135c2d34afb86ea0e2257cc5950b512bde40e869895eb19ec579c62709012bbe30686110b4d1e7e0ee85808e7f131c28040b788ce02dc231472181f2149c37dc38b0def196426f4553943e0e2214bc5f30ccd085e491824513d1015e409879e80ab0fc41d44027841e1082000c0570002016446a400180aa000402c888e80471e1c23d4021816a104a002c6b90df5000602c80050e7e00142a98001025a02cc02c80af0046009c0108053003e085c0898aef02f9085e42c8977080622cc0d486f70d661e7c14b899f02361c840be818303a6150410b429790b226744bb83a31346268429d829695e3099c1cd4ae58d5e1e7426f4ae3959e) (ReplayFast.packedGroup 6 0x15dc2ba8a98974f2e9c04c4bab8a4a268a5d4c5ed11a92e9e363881b0dfd2e960a5857f0a1d2e8e25984af0b211b363fd86cc89fb13f42e54ba18a5222625cfc24512012e761b98b1c9737146c4ea4b998c56193a5cbc3730bde091459245c1898e146c2e08662972b0e3437682b689b3195426c85aa9727051c2884b91898e13725c7c0e303012ba61da83b302922ba25c6c29d07652e2e1fe83fb01592e26125823d11c12e1e57e864e970b2e142f985e711c52e1646a85e9134d2e0e41e85f310b12e061b48ab096fb09f44064b7980e603425bac4b5095e19425b3c4c70a052d7e1b5841e969b21340564b31825a15cc2884b2184d216da34ac81b0d2a00223b7c80b0edd2c2e09685028d8b202c36245c18b82136a581c35d083505de062802f02ee01d2579ca3b0e291e761c58a6709b9021e24f80868e37198c407881f0f3a03fc38d8b1a8f1f1e3c23d4ad18b2a179458b8b6b0b512b3e0b48a6b07152af61ba838a95670edc1da833b157928ae5158662944f0f741dd4a15898e146421b84df158a169a2cdc59b0b3a2832508c3df06f6102451a86b6928304d40988a24924b091456547d784fe0eda3d1c43716991dd61c6871b8cb21372376cab30e351b9e29c866c8d730a6454b46b782720ea21b1c4550b950d4e1b183530159134640986e682bf271c4cc84d713a62854240895b13ca057c4f5862d088a2c0c2da85bb09a213bc28b853f0bbe08bc1c989f1124a1abe1ba8b2482bf279435b88a1138e266426b89d3142a12044ad815f124a2bcc35784eb1516145c4f889ab159e1dd43d146af81c61ae4357866d13e11abe07186b702be26ac492895b06ea228429586ae8dd717fc39346b982be24944ad837513ca135c4e985170a7e27c44d586af959e2b420afc9e50d6e271c4cc84d713a62854240887b0c4e12fc50883cb07ae0f540af84e909d6296c2df8447021e0e4c04f80cb003a0bac329864f045a1744320415f89ae274c4f28999138e12043138a11160227c435b88a1079625cc1ea890707ae231425f815f142a256c43d85170a6626ac4ee845d159e199440788170d5e1ae43eb86eb0dda13bc217894111ce09045984941873608bc4fc89ef0bfe176c16086528ddb21ec4cc80e3021e048c0b48163003a019c096813911ce250451383b68d7b1af43764b018a7e19b2364c6c9013129ce53581688fb7124432946b7938e266426b89d3142a120435b89730fb62792500c4550b2a171a3edc20f14e51ade26b89d308061f6c4f586b7148227c23edcb21138e266426b89d3142a120443d862d088a134427785bb022a042458583da8d6f2c844928b0111ce100c4e3899909ae274c50a848112b621ec1228afb0e821adc3ed8a010cea279425f854114e6162c27484eb036205ac53181fd085e0f6c1aa858313f2194c32785130b9e27ba580c999138e135c4e98a15160219d45004b01938e266426b89d3142a120443d89e5097e1504539858b09d605ac0fe8b010b0617fc22f85129643271c4cc84d713a6285408d84eb0a82279253dc3491641057e4e3899909ae274c50a848103ca057c53d4b25962219920afc4d713a62c944b981ef118a057c492873d87ae04841cc415f89ae274c4cc89c7090228540f289e514b626ac29f89f1159e2c944b981ef118a14cc4ee851712b60dd4332880f102a2d7c35786b713de1cf43bf84550716038c0af84ef168b10bc2334acf89ae274c4cc89c7090217b4567844513d52c964cc89c70902135c4e98a1513ca079452d853f13e226ac28b895b168a13445b383cb118a2494078837507161cf4357880f16492d164cc89c70902135c4e98a1503ca296c2998675092a10742c781e30b051e8e1ba873d0eaa0e2c1c480f1045e092c3d14ad194a60e2a567c999138e12042ef85ed169e27aa53dc8a113ca29ce2a08a5b8b26124427441dd83ba066218bc7650e962c72041c083062d1cae395871a94631adc38d44d789ae26aa513c27f05360a644f789410bc20dec1ef83a7132f28fc3324879865e0baa408c2a107651f8656786668e8f089c54b4719802e037c51883b706760ed234dc16902c6018434d46bf898e19942e084dc8d67204c38c45a3893616ea26bc999138e120426b89eb0c5a168c4ad887913e214944cb83cb07ae0f544b988c5120e29ec47385f30692204435987650d7e228407981ef00ce1024568816907ba250437483b30d6e09fc38d82bc8d7f168c4cb83d5120e0f2c4b98999138e120426b89eb0c5a21e44f885250cee0f5c462895b14f6239c1a485f310f62d140f287e1045e29cc1c98665101a205435f86b70e8e1c6c15f805302fa04b40a2894106f6296a3f0c9e50b760e6c217849101c6289c4ee87e1074520462f9852510212d162d1899707aa241c1e589731332271c24084d713d618b443c89f10a4a19dc53d88e7069217cc4f284bf168a1d943598811902219925b9c5f70b6d2d164ad89c710f626642048ad107ba25041da814d028a05245398583073605bc2c54b21959e0a5a513c1e503de164c29d88a0932f26644e3848109ae27ac3168b2090f3135c55289ea89af135c2f685f116e627c234eca270e31135e26b89f1168a19aa26bc525086e168c4cc89c70902120c4cb8879138a135c1178b2316ea0f5c46287750d392dd607183990b452c8e3ba8b7489af))) (q (q (ReplayFast.packedGroup 6 0x248c1e58be497af0a145eb4be58cf6189c5f04bc997c62f24453898511592f8e4a1898512152f26079851717c62f945f4813917912f9609c896100ce2f225f1cbe30a722f925f4c067130a244a5f3c3ef12ed2f964b5898512392f8e4b4898512352f7e28b8bdb1472230a5edc3490a2e28e4455837b07be102c3b08a330d6e22ec29c88bc8feb0dec1df83c10d120b7c2a887f497ab26245ed8bdd17be2f54336893e97ab2f54293866d13512f8600d801910012f7e33688e497bb19b44824bdb8cda227a5ecc2dd14492f5e140894097ab19b44ac88c301e626a403389c11326057c54d813917aa276a54dc165153601525eac3f101e60dec033812d0a2215cc344882b104a1d443ae86bd14260e9c4bb83c102d20a040d081ed128210e42714bc982ca1b8c5198bc897a72504142834305792f46140823105752f3e2548a5908b5257e4c4895f11d6232c4428bcd91522f34293892e979b0d240f784130eca13440798bcb82d2019c497495f92be2f2c43e852711652f2e4c8887f0a4e23524c8c9911102149c47a499186922f2c4438991113d2f2e2938949152b07bc293880715292f2602a84d6952b2a544d4495f92be229445588c311460d241bd83df08161d845198b1d1526230259ac5f914df16e42db84990899257e53788c7119a235c46888d510fe0dec1ef8b7f01e607bc3b087650ea613440b1816900ba018c4af8b2b85be0efa4afc37b12be2502537ca39132a227a51cc0f303de26664cc83df11da25241a4806708262cac0b44999881a1d843b28a330ea613440b1816900b6019c0308975133623d44a4897706f6250414083a6932b2204443834913230dec1ef840b0ec228cc58e898d952622724c4c94f1232225446d89d1126a22e447d866d12fa259c4c2c3cb0cf619ac323842092fb07bc1a48a11139214e44e5497b84820afa4bbc37b12bf0b741df492d93be17bc46f4911930e26d44348a2491e72754291889891a70dcc40f838b116328143a4488d911a29bc447488d8a3e14ac44b4863913214ac4d1485f86ee0de4511449d893a1264277406f80de034242ac59914c1208e4518245117d207e1b983a8903b0dcc1d3481b803217d2409c42b09dd202e00c87f88e33004c38c48098be62cd2403c37b14710076435801c900b20d4402480190ee20023fdc8490ff51fe642887f88fcb21143f245f590c617d23e9c8670fa51f4643987d08f9f20e43e747cb90de1f2a3dfc87b0f7d1eee41e87ba8f7321043dc47b790b21eda240c85f09011d7e42e875e885b0144216445d8962117222fc4b108bd1ebe42f87ae88b712a422d44598952116222bc4a908ad116e212845a88b3109422c4457884a115a240c8550901006e00d84808023004424040198032120200ec98900392016446801c9003265400e47fb925a00723fcc95f00391f96488801c8fa7261400e47d1932200723e7c8b100391f2e4c6801c8f7f266400e47bb91a600723dcc8f300391ede4bb801c8f5f25f400e475f92f60072216c42d003911fe23f801c885710ac00e46a98ebe1aa2389c75f0e2511ee3e5847a81331f2c04c40098f960022350c7fb0d411e363fd87f88b3f202c2cf478190161eda386c80b0e191b7640586dc8ee7202c3b946cf903a1b3a011c81d00451a6640e86988ed720743df46bb90361aea016c76b00591c7e3b5871e8e5f1dac39746d590261b52358c8130d611df6409877c8da7207c36946c7903e1b1a352c81f0d491d5640f87548d971f3c36540dd8f9e03723bfc7cf0f5d1cc63e787808d5b2004356470790021f92382c8010efd15564118554865b208c19642259046089232dc8090cb51b56403865a8da7201432d459f8fa6167a367c7d10b3d15563dc85548d971eec2aa447b8f1a11ea196c7310659089638282248d8f1c1c11240dd8daa037205fc6d3017d026636780988d771b1c04c46b58d960262016c6bb00591ac6358802c8d5b1ad401646a58d5a00b2004c6a500111a8635080088d531aa4004471980321c624a0c04512811e1e25687868b3710a42cd46bf8a361afa589c42b162501b6021806c978b14745e24a5b8ac2296a5a5c56f16952be62f08af880ab0dec02a4295808e0a52148c047052104fe022813e8527011c149459f8852167a221c423088518ee256863a8afb12ac2be4579895615e2035c04300d501a6021806888b7012422d44598092116222bc04908ad12f625384bc8977129c25d4143808a050a0a0c04502811136215844c80ef012c03b4075809601d20aac04d02a9054e026815282af01340ab42a9809e0aa2153c04f054d2e6e5cd89ca8b0312cc2c0444f8856113a228c42b08a1160e259858288bb10b422e4641896a190222fc42d08bd05de02581768f3f12cc3cf4bc78b2a17225e2c4c702721402366c6cd01312bde0048af70db51b86370875f0ffd1a6634c8008978701bc1674bc185120aea5dfc6350b912ef640a8a1d0b5d1d763b5875c8d5711ec355871297771cec3a9c8230ea52afe0658abe977317cc3324a6190462982510c5930b1e14ec2c147f58326002451086f08f0f11ec31d8787103a1fd239bca7f10191c0e39b87fb0e052ede0398b79030e127c01a808a82a305441da4315893a127c18a4bb5829a143a5a6c94d16992ece43f824511352ec6249849d0c9d2ebe2f68664975b) (ReplayFast.packedGroup 6 0x226444785fd0c06227444d8455086e165460085ab0faa1f7413e873109fe118c2b984b70b1d3026336853911313006117824109ea22025ffc6b50ee611625fec2890bca2f8e2ca85ca833317c421b8b70803f007c0cc894312b2253c443878d17c623b41b980f9047a0e3439d827d129a254c5f084bf0b1e164c2b9853918012f860088bfe8f1b0f3c4cc4199803e06643c683f113e11e364b889f1113e304c4828bc90796248c594873b14661d4c53f86890f1a1a1a5e4c9c30cf625ce31388b180222f822cec8b107190e1e4e180791811066600f819912e62f241c3422585be16741124387981e0e1c0af47f5869601ec181438786f62ff460b88fb047a0e1c3a488250d6e1a244e48573139614e42c64387935e0e145028755070e1fd407888b8982f26bc1e78bd580f22f525fec37b18262fbc39d8a330ea629fc35b8b1d0d121a1c5fe878d903a0a1402a813506f62c7435b83bf07820b8431d878d0aa21f242bc4c1591f2189c5e5c0111795304e31487b4982300643e54c0f92ce0dec5f7873b14662c744bb896e97d7132c26e497392e62f261f8815e92e725cc4c2891917ca0f445e4866c97cb245c33d8627132b006c00c80110fc925ce4ca897312d6259c1bd8be50d6e2c744b48bdb12dd2f9648688ef0e921d2c1de88270d1215cc2c68bc907ae258433d86170c4225b412084370be216ba5efc01b003200443fc4a398e3e1e0a4cac3071017243448b83cf0f6a01e4319801b00321f92183c3d50cf6202c210830709e9202e33d863312ca01e400d880a833322244c2819907e222820ccc883033222041bd8a570e7628cc58e889d106a2264549853908ba207413f8beb11411fd61e8867b078206240dd81bd006a128400c81288333224c1e78994803f007c4e8889f12b20f7c0cc80f9157a28143b18b7f12be230c3ec89048333007c4ac889f13a21fd4482819917be28e446147f5803e248c4e187f515aa0f541cc8b19823a042c400401f803e0dcc58c894f110e2f944768bef069228143b1840b180f0fa44ad4c01978a25425f2c37313320f645f788ab140a07bc3b1840d07d2135a4ccc94d13312c661b983df16322f946008bef14ae23ea600c3df0e76281451987630d6e2c744af8bfd91fa240c5ed88fe97cb22044af8763140a295a58cc37316321f645f28bef11722fe6078838a97df03e41c54be587be1cec5028a330ec61adc58e8b7f1176230445e8bdb8a722a4a58cc3df06e6225458c887d01fe0e2c39d8a33163a25dc44e4b1991260f644ca43c58d0e0f14192861301321ff431d4a958ae6163241cc259072d022641c8168803f007c3ec8088933301e4600499580f2301a3ecc3d90fb12646377801c92fb04b402a48398dd21c142334089803e02244a687f51215022600f80891106224c3fac3d500f22ff2392c0090e4a0b92044c3df003e19b428b808917fa01e41ea8919114e03cc0f78b7f0e531d942688b551225022625984af135e22dc2c78bf880f319ec3198010803f022400f80790e52242a03cc079033223a4394c3d7023a070401b839c83330f7c4af876114fe1d4c519872902bd007e00f88ab11da253c44381ef17be1fd200fc089003e002c0cc8881112a2fbc4ca41998332229447d81ef17ca1fd60798991133106660af83df12be1d8453f875314660dec02a8b190d1204c409a85730fea06645ed897c833316340cc47f5915e1fd20ccc9cb147222f2044c839152a11f405080a9122e02241eb81c1037a042c0cc4a95952a242c1eb867b0c4e2ffa54aca9500f32204441888b10660f5c1ef895f0ec229fc3a98a3306f6066c33d815f0c2e262402a807901b2073411f87f4952b0f7c1bd866d152a0f5c474895f0ec228cc35b8c0d923614e448e49778bfa19aa394c3df12ee0dec58e80550d0e1a2409881350e512a561ef867b02be2a54519876112be189c5e5c01900361ee254ac3df06f61adc58e8055074e04c409a8285152a23f429c88fe952b257c3b0875314fe1a1c3448729833626241df855105c2064c379878d0c7501e61a48989081606243b181bd0e5201e418149898692102c1e087550ec5257e1a4840a90730e844c488391796257c4498bdb11f120e6420884d107220d45ef8a39952a28e2604c67b0c662f82601c289163a2a8c15b4bf787e20dec5fb805497fb30246068bfd18052fe61ef837b03de2dfc3b08765146613445fc4bfd97fa0f7c07981ef16fe1d942688b55181e0f544894c0f81e62d5433d8633003600643db4c0d92320f545ea4c0b8eca13445aa89a89813220c1ea8c078cf618cc602c01b00322012601c90b07aa300633d863317ff006c00c863c97fb229c1ea867b0c662fee00d80190f9d2fe6079816902c6016c0308987136a2fde5eb83a697ab19ec319881b8036206a5e5cbd51796232446688cb114623945f98bf5930a233a5f9c87f06f60f7c5bf876114661adc5f8c8dd0a72237a5e5cbd513122f2c48288e9110223ac5f2898511dd2f96452851714712f2e5ea898917ca242449f888511522f2c4c28928979703cc28b834903de104c3b284d117952f965ea898917ca221c441889f17de26144444bef87be0dec1a4840b0ec228cc58e889d113214e422e83a704fe2fac26b4bed81fa01fc21c805f047e1a925f5ca7f17d31a1c31a85dc97cb26245ef8bc912e2)) (q (ReplayFast.packedGroup 6 0x28c443b89c31826241411e89e3131227a431088b1097e163c2c989a90a96019c2bf82bf15fa177c32949898e8228743a18a4701f2311c4d4426f825a058a094c3f50d11022644f89d117920f2c1ea83d712e22414461834903de03cc6058412803f007c4a78895011224641ba812912ce19ac60b85df11f608f455285fd139a267c4e7838900ce165439d87410ea628c450e82bf0b520d0417a841f07ba0efa094c94f12320dd444a8129139a09bc1228799071109be4c488fb04de257a40dc011103526264d78bd507b222e43b3c15f09f70f945bf41298806253c48c8375135e180c310867b02be16dc2da83e5007e13ec47d83db04e6262400b801b031204a424d81b889f700fc4d7830504b6194c2fa84910031022644a894f0cd6177c04488fb0c06267c4e6806704821d9c4b383cb09f51d9e04488fb06920afc5188767081609be1f2815e811326bc1ea8bd4803f007c600808904de31143358bdf1893312430187289893177c07c8c490c0617f4336894912aa255c28b84370b2a312e2d587df0fba1d14523838d0cb22d6a624c37517de1cec3a9874316661d045188603143a291c2ef80f91892312c0338527188e0aec0b2893b189b09fc09683b698970d041ba85df11ea26942fe89a7083e16541ee85a905ea0efa624c37517de1d0450e8a310e761d4c3a287430bbe03e415f8b950086016c033806104fe23d44d2892f133625d42fe89a70b2a16ac2d4843d0c2e19ec1e888b307660f7432d83bf099203725efc0f9128623bc594823d0c061d0c3a0896117be25b2622c0f90cd6180c609894312da0dd4122838d12c21d0c3a08bdf8a4e291c50e8198825f108420e83fd06a5037607c837505be0b7417087890f1e288c36884cb031a04bc06e4add92ca2f7a137c0f904de2b7430187290f4e1d0c3a08a47143a31141a4890111ea311e2938198988b180c39487a7140a1d8c3a08a310bbe0afc205806709ae0f944a44add81f2180c56e8c4694d71e9c5358b5498472af41f28c2295bb177c07c81ef0c5219ec1ec88bf10461e9c45987430e82149c21b8a47143a2dc2137c0f904de2b741a08349188a23b43948901157a1d0c3a08669148e287428b819911e9311613780f9188a311e6238955048a1e9c3a18b3316aa2522623c0f9157a28143b18ad3081931160f786290cf60f6461288b70ca612fc5fdc01117f52b761378add12aa09143d389490e82019c2f88b9f94620afa394c23d173d09be39483410692311431785b70b6a08bc3d38a050ec609bc4a687db17c1311647c86210ca616d42488bca84df18bc33d83d902be16dc1f2826f04b610345bf87cf184a22dc00c8999897e194a394c0f90e5207bc56e8953115618844cc866911da145c29c85b5047a254421787a7098e310e3a18a4716b52b7607c8abd140a1d8c2058ad387ca135a52fc04500860592376c6ed057d26661ec89988e532b74394862f14be2b4a56ecadd1579308e3cc840c981b114c31a85d494e31dcc42f8457071a171c405c7070e811ca64768307847a2b4a0adc3eb07da1ad2044c01f18020224485815b10162a94474866d0cd6247c12085170bbe17f4489892100ce10dc2ca85ab0fba1cc423384551819056e183891b0a3a131c39485df0c0617f4489891f1242019c21b859508aa119c3bc87830ef609f451d8a1714260ef428185cb09be16ac0ad82ad08251ca6538891f0e5223a41a48241184531062ca85e50b51308e48d84c70a3a243c421891300ce17c421b82bf0e2e1c745188a13077a1cc43b384df09b616ac235841301ce03dc2438599017612f43cbc6a90f2d1ca65f283d9114e057c0f780f307ca1ca42064a718c42057c2da899507ca124432586530c6a0d045384307932a247425f8c228113300404483070cda19ac28b85df09f60f2c47786030bfa25b44b78595048230d44b4896108aa019c61fc4371873119c2d583bd0ef530d629c896a979b1e8450e85aa89f719ac183867b072e0e6432386270b6200ec210827712ca006a044cc01179a19b433585170bbe30d427d83d507ae180c2fe8c390692240447a88fd114a240c21b806703de03cc22a8088987317f430185df187207bc45288b3117e230403384370b2a090461ecc2f0e8f1f7c2d544fb986a19ac2ef866d0a2e19ec1cb87470732057c11785b107ca13ec1a48c3a89f7102c3b286b3057e0adc033827f09f621640858a96987718a460a4c358cda145c3358539186a0f541eb8c2518720d2447f4c398bbe104c3b284d10d6630a4033860309f530d633685390cd619ec1cb83990b6200ec61a4c378c4e2f8261ac6290c4e09dc4db801a979b30cc1ea83d7179a23aa619c67b1863189c6104c2f8e3e1af461447478cd621344cc867b072e1d1c1cc4c2d8c5a265648b8994985709042d44c29857e0af4117827f07360edc0718c1f825a059227dc8b309f607bc0798c1e984f0ecc1db81df02ab037c0aa4c2583de22f2611c5390b253086499801b002200643fd4c1f856e2cbe13f8b2e983b09f43714c1b876e0cec11382a898330cec1544c0993ae090447e44fb845e244c4d2824109f530064438c0106ea302444b84c7154a226c5d9866b0bbe17f4447889d086e16542d58a610fa9303e21b85aa9803220c6048c008e8f00ec2d88277002e1d1a600c897098e19ac2ef866d0a2e) (ReplayFast.packedGroup 6 0x322645e83d311fd321e295899e990b22f4085811d0039320e02a89068847109c21184da846b166411a4c4594be315c54c48e79372262c4368a98803f007c0d288cd11b621fc29488e7119203e41ba8b1a91cf14a460088cf11ce2c3440c8a170e8a31144678c0117e62322600c3cb180131165f988c911ce13ec62249898842262420e478b80b61e2a118c23105020ada5ebc3a717ae0ea263fc1f30d6931ae02d8247057d28a65148b0c98b70afc10d82bc94eb10f430f41a5803e06944a78a750be6267a53ac8951822316c40c8a170e8a29d448c837516520e2c47d80f107b222e253ac3cb07aa0f5c4b388fb14ea22e262dcb1f133d314653f858d182b15cc3444c118cf62fde313881b935e206a0d2c01f034a2fdc602c5f3111d2fde44388a1154e198440c8a170e8a2fdc441837516520e2c44080ff07b221f25fbc3cb07aa22245c3cc6911012a9e33d86270fc3224c0088c04834b007c29481a5129a2f843318819101e1d1450988090cea1f842f989488fc314a43f0890b01f22cfc3d38659045e09145ad8955085e16ea404c6270cf51f861e583d507ae250c47688ab0edf0d240f787e0834b14a426b86631032285c3a281a50bde17cc3b78bf3122631ac1e584fb12c11dbe33d83f98c4230420d2c5290cc6206450b81a501f203cc3b78c6b07f2229a3b7c0f90cf6110c3b6c6271329110e0718398878b0d2c15f43018c4e2b720d2c5290cc620643a28a17101a29fc32e81a5182a2fcc422891707f2229c27d890d079e23a41e28c7f132a247425f858f0b2615cc2a586850afe18d45c341a58a52198c4078a1318ae206435e8a5f101a29fc6288a150e3e285c60a83cb07aa31ac2aa84fb11de1db464083c512da316c55386c915ba120c01181a50c1a1a144b58573097e163a0d2c5290cc6206435e8a5f101a29fc50a8c5119021c7c55386b50ede1b2450b84fb101e284c2aa8c570e5e1d4c519802305c20c0403f8bf71252110c26f84e30cb206941e144438886019c4048c4d989a0aea62dc5290cc6203c5098c5710321af452f880d14fe314450a8a33045e08fc11885bb17ee10bc26f896115d620221e2c5290cc6206435e8c81101a203c509855518ae297c53f8c51142a0ef438f872f0482311c5b88aa7087a11043648c5b0789320603081ed02d12a9e1f983430d0e0ca415b43c5848229fc50a875315f216a43fa83c48edb14a43318819142e13ec406880f1426155462b86bd14be29fc6288a15077a1cbc3a986170eda2a9a60ac5290cc6203c5098c5710321af452f880d14fe314450a83bd0e5e1d4c33d86170c42304464085550c5230543b6c241188e2dc457c85a90fea10f422083c58cae19542cb80230eda1b240c683f30789320633d86211822185c3148c81182930464dd8627003600446084c818a52198c4078a1318ae206435e8a5f101a29fc6288a15077a1c7c1208af90b5219542cc859718de1a1434483f107e618ec3fb87ff0e1a1b4414a834b056d31fe310891e98fb188448043f987a20f644868c6911d10fde1fc83f70d9131ee1e787a7047a23b211ac2350b5131e6085811d0c7931d61bb8379048631d263bc1ef166d31d6511815a98e701840f98168980b224c6024c7186ea0f02637cc4f09ba318462f4c6d856e009415e4c6b90aa318c634c3e512bd319e190868698cb0114021816698c70f2c1eb88ac890f121c24284e290ab0f541eb88a48edb1e3c34b86a90eda0e0442a844298c3137424584de98bf1a8c3e0855e8f7b313c35d86cd0f7a1f242bc84c707461374245855e98bb1a643854c5b8c32008a2aac4c9031e1564627855498b3313c2bc4c57884e108c26f4c5583d60f8c2064c53868e0f842054c5195a604a40b14c4f8992153426e4bf381f22af2575c4c709962bdc0a1412983a204a2569c1c903961a2250ac4ad09561a1226cc381046a166426c8a60930b110434c401f803e233446d88e5142a261447388cb07be21fc5698c4517e62dfc3b08a7f0d1215cc5754c459146305e1eb8c018cf6189c5fac8d918012b4e46583df10fe232407c88d30272237c37388dc930b233450a88cb119e261447383f111b60dec43f88c901f20e2c469873b14fe1a242b98ad315d7163446f4ad391be04e429c88dc942b236c43f88cd15d6232460b866b0cda2fd42ef86030bfa235447088e3086e165450a8bf115a631125f8c51709be131c5f84c458f4a1e8450b8a1d081e169c2d582fb188928560f788df114614e41eb88dd0cf6185c50a4c45918e08bc27a4c1781c603cc1cc83d711452bae46d887f107a03e457588cf157a1cec3a18a7f148e23542938c17152619a422f860311c210dc5ad84c711ba14340af857307ca1a2260bc8db10fe03e446a8527157a1d0c52388df0a72237426384df085e10dc4708603181718842da4c018022006c00c87ba95d70dd407c88d9107a19ac2ef8bd5118e2a942fe88e117122354471843715d60e3a5eac3cf025d26261fe8afc81131c3414a401f803e256404489f112460dd444f89d101f22f541a08bc9071628143b1898912e20f941a48b7f120a0f64461498981f20dd41c5873b14fe270c6098905047a278c4c489e90c4222c425f858f0c9e15cc31a868497ab248c1ba889f13a203e41c58a050ec62f544b88bdf87ca102a5eac89f13a203e41ba838b0e82)))) (q (q (q (ReplayFast.packedGroup 6 0x17b44a98245119a330c12784bb03de07c444386611032203c50b87451426102c1ee86f712a235344a785410ac6343c3b8c3731022249a37bcc4312b217b433088190e8a212c4a2894b0a761bdc292894f0ac613ac071895b1a2a0e2a37bcc4312b2212c4a2894b0dee253c2b184eb01c6256c68a8b1a8def17b4330880f142603fc21b85a58dee2c6a25dcc4312b21da420940219886256442589450cae16542cc84bb129217b466187950cc2206440b8a170e8a1cc41c5838901d203c407d85a50d321dc43618d5700d207c40104d5788d6119428f845a9987310c66b89588f2b195c2f782451622198225dcc4312b212ec347895a8977310c4ac84bb0dd717b44a444bb9886256442589450cc220643a28d570f2a1bac4a684bb09062f82375c4b70cae310c4ac85ed0dd6145c292894f12a6158c27580e31986256a375cc4312b217b42ca89570cae2c94122824b119a1bac4764d5981d20e2a6abc6570b320e2c07480fb144535561c486570b5535461228d509aa708ec5114d5184960d426a7c24b1649353607f84370745352e12285ae8c4b17dc3124d4998862564586895a9a8f08140fb80ac9a8b2c340af4d43929a2f82100c201084135062f486609a7f2c7414486570b9134f657c8d3b9412199269cc373071134de3c4821b144534d60f2841e98f30e5c12a8c7894db147409c837301f229b45f74d33850a0a045124d31855e0592615c1390a42115469885030cb219541d58c2b0b9534c63d887ad0ea21c1c1d586570b9534be29a8cd10a2607842c04d2d827234ae22a8b669a53039c07b86989a4f04845474d25822a13c2691c24b11d934860f2817c9a3f1c1c3d04d1d81e207bc539ca730721346e36486b50d32217c072838a86a708140fb8b8b06a5312e21b8c4a9a332b9c1c84d1784fe173268ac85f02b5344e06a813e9a230cec0f183fe9a1f0e2c686c0e309d5342e117839c86a70d4c20d4d09929a158c2c984e909222f82621cc4312a533d667a85b49a0f242c12289549a0b131c27f4d0388c6171c51d87789a03044c1cc4cff80a60d041674cfd8caa171a019c11909da00cc0c14cfb9476171a535c0f914d533e630185b509220cd6329864b066a1902620c245188133de32c8bd699eb00fc2264ca98bc616546544cf38c0219aa524c373149132a63d487ad077a1c1438385ab08ce0abc2e54ab199e632a45c581f71562106a679c20506d2108263dc4c709ba13fc624ca130f51310e4a68be10ace20244a68be10ace2c044a78c4307960f4448588ab01fe19ac373866d12a2145c2a28887129218244668c7b18921d0c0f28b3316a93126580894f18860f2c48583d1115603fc3c6806718f61d0c599816502723122678c53f0cd133ae07c88d2958b2b1426d4c43988630de4a68c3699d325346754c4398862c044a74c43954a250c6748c42989703e46254cef8b1633760ec8582988719ac66e8955129a1b9c4a884c70cda145c2a28887129210dc26b8be10906310c26f8b5b01c60e6c4854c43886e1b9c4a884c70bbe212c4a2894b0f4a1af4678895719de310c4554cf18f422874382879b147609f42ca84550b4e13fc2e380b70c1a18e45d64a6994d2058a676ca610e75310e1eb83d9121623b41258c4299d3337455289430cd608bc4aa86e70cda254428b8545098e221c4a4843719da22ac1eb8ce899db1b9c4a884c719da03cc26f49fb898e134c4a4851913f533b63d286bd19de33b44ab4cef8c0219b44a488cd0a8a32cc4434ced8f4228742ef85950b5610dc4a44cdd929a3372675c56717c133a64858c4398861e9a673c10f024618f2672c2670e45130e22a84c299c7188458985b499c3181c3354cdf8eca102266cc94d19b233765f08cdb8ace19ea66cc94d0c5a2f8266bc68f02bd1c8e302872299ab299c1c54cd381c607940c34cd18a6a1432667c4c70996172c34c877108ad32c6127838c978b1adc6588bc495770db455d4ccd8cd217f422f4ccb80ba2892664c52701e607bc0b187210dc9331e1b983e907511c865028a130e41331601d81269897091462586570caa2b9c1c64c4b848a312a52cc5c90b8e0a1c52c84569837306c1da415383aa054a661c68f15b72b6c1c54cc185122c742e68c2b8e0e1d32606c4e909d600f4227405b80b603bc0b44b0997160ecc1da82a516112e6630c8c2a899f13342678a0c826704dc0998a2495a30df41bf86989283090456847e78272148c4cb83ac898717ac26186570caa2c7465884fe89870a242e587e90fce1d443bf8b1d0cb213fa1b3c36709862e6215ec27d14fe13fc6068684847f019c2f58289162a2f441d582bd047e0d2c4a04cbf86ca0f1c2104cbd8bb6175465dc33d054d32e629c8668996f137c5348164996b195426d4cb381e607bc5aa4cb18efe1d3a657c2710f7132b64f086e713b1328e460811d194532ae08e87b6811f14740474b918a3a2e42654cb8b0839329e31a864a994b1cdc3314ca39182042c3e84ca18996137a615c5971855326639b868887c70f8c64c840c993f047408585f4993b0e0c26586d299370ca419082b6993307141e04c9786421e1a64ac5970b4d324e31b85c696730dec59c4c918f1216645114c8f868e0fac205470f8e1e1b2237cc26d0df132361de8a130882091c5b847f187e21a1a23dc47b0fe1322e1a781f30825) (ReplayFast.packedGroup 6 0x36ce07c889e9b63145c0c340898112056a57bcaf71a252c46330837316212cf650489f88c63096c3188b3c9b5f0dcc35b4dad8c66006a6d5c53d08b936a61f883a69b4f03ec42f4da581ee32325f5c0e717d52a5633186890a2e2a52124c24910bd368e21b85250f1908ae11588189867365c6194da1867e193a6cfc5df0c99367650987749b370dac2104d998b76125c2264d978ad224e26cac6cd0dbe050a6c9cd65076608b419b83fe8467090c1198a22974f2e9c0fa4cdf8d66337a4bdc5f112f533e62f285950512249440585ca98df01cc0be442798ae31ba1e6c4270799188e3118cf895d7109c5754ccf896212d42ec47bd89561ef2637c4ab18dd0f3632a8cce811b17fc0464353879a0d4a699c0471a6533de2138cf6826701140994bad89562eb26c8c00f14dd133e21384ce95d7011457541a585560692559cd5d15651ae600a86b89a5b14646964ccd80a233325fcc37517f108961c082248e33003438c426186be09823d1c5e30f45363e28d873e979f01245e74b498c422d2264fc121193d31f63148c7c979723e45e548b1938622c22e9c04f0ba5117e028845e92b3310c4ac4d8d8796338a2cec37301f216741d54d8b8d6e36263a8865a947328e42344d1f8b2a131c22a8519086e172c68f84de9b0f146422a84c70b2a178c21b85ab0faa1f7413e8731148e140c23384df025a014c07181829b0b1fa438f82b69b07045c6c0c265073535fe1ef840c98570a246154d7d8876093c2d54c2b8bd630aa6bdc5950bc616a26b9c3cb07320edc0718d7299fb09f451d8cfd0a0535e61508d74978710dc26f426184c22f0a6bbc11f021a1f926bac5fb0bb535ce0968160952f357454b445d80a211720a8cb8b02a202b2063c0c700ea0b526b8c3d10ade19ea558c3d115612c0e1e78b029adf09fc2ed4d6d8536175a5f1c5e317c51ae600b86b89ad7113c2774d69829e14521b1c5e30b2a0d8a6b3c8950a7e22626b2c3b703be0eca6b1c6410ca135863bf87dc9abf13b42758497089d3576026804f076d1a7e2d580e30d3d356e168803105ad355e15083b69aa3087c1484d4f87d618e43434d4d84d20b6208ec11d1a9309941cf4d3189d613a4087842a9a470f2c4ac83e512e134563108b130b7503d607a805d02d1343e2998a889a130a8c1db4ce980ee0612017c181005e06122e9c5d308bd312e29385f1189509e6006801704f1031e16880c705a92fee07f80f1112922de45b8bfa99332c341f48c98998714cc2b18c0c9923270c31688b08daf074c36b4973938625ca61bc0a9015610022d1c4a10b45301e12e839697c30064008812495b30dcc592495b81fe1afa426cd3107551e3626f86550b4d0f9e32b83e70cc9008601089528e6b0dcc6a746eb8b2e324225dc36906ae2e2c05683b982920ee20cac14d0a6e144a010c4bb0042250c1b5802112861cd462189590dd6199425d884d12ae16543c68887004e23b41258195129e14944a441958a2e06523c6c02112861cd462189590dd6199428b8529129e158c3c68d230329213661b894d0bfe194c25f8be08dd7310c37589588e6b213439a8886909b00844a188190e8a12ec01388ed04960e4407180ff129e1dc62a08a88804f0f3c1ae80268e6b03c439c824b11da33a40108c13128512ee6218959119a17bc12284bb110e03c439a86650e7320643a283908e6b310c4ac84bb110e14ac4a444bb8976233237dc2b70de31cac33244bb988625644a484bb129e00844a18953041e150468444bb848a17bc07f84370a4a2c8a1f3ca090b510cae4a88b57110d02c60a48184811b0a8416b81870306075455d40218042310c4ac89490bda023405885170a4a253c4a981958ac602f627584e901c610bc56c40b1811a310c4ac89490bda00846a48819101e1d141de83910b56038c07f80f1085e253c44389530a82158c278408d988625644a485ed00422134122823b049e12ec2de845f0df6253c0468cc30162198428b851f0a5620644a88887142e27dc603840a8163310c4ac8953109625144a58665101a206451d8a170e8a2b8c20581e903de07c444385410162249c4fb895108aa171c2e5832b05221c3435a40b186e602c41c580e9144502c6571840b03d207c41f386b4811b310c4ac824f047617b401080b10cca023440740b19886256442589451296145c28f852b12a2221c4fb892712b61a3c1f48770811b310c4ac86fb129e093c11d85ed0042212c4a28665101a205c51d8731011a038c07480f10012221c39c80b1017a02d42358469085e11544a8853709d902c60108c4312b217b4332880d14761bdc6a8408d8dee281437a824f07160de442f86f10e6a354404681f1016206a40d7854f03291bee5a980ff086e149440c880f0e8a284c37d47718cc2203440c8a3b142e1d1420681e903e21bdc35a8a2310be356237bc321063e172225dc245119a093c11d822f188625644a485ed109625144a58957198612ec1a086f7101a20645198a170ee203a434c8d0f081a07a40f886c9063e20742ff892705420b42687c957119a0f744088c07980e249a3b8cc4312b21bdc40c8745142e212c4a2838b06e6217c49382a10ee2221c0f7852b166e10340968a268ee30dcc49382a11096252c3b883dd076e0b3c206814900e607a40f88b4d06361ad237bcc430cc2256225dcc4312b2)) (q (ReplayFast.packedGroup 6 0x31063a28388987f01340288512986f013402783b086a70d4c0974beb93be1e8c4f04be1939615a445c4bdf84fe289a5eac4e9085e11aa3c5c5270f152ef62b58adc97472e8c46a85e311c52e8e2f885e5134d2e2e0338ace97032e2439488c6814302845c04b6b81423632589c0a11b591b5e05086d68977028425d4b0981423452558c0a115612bf60508be082a302840a8435381420d4a046c0a101192ba60508d46825f02840974abf8142338a55dc0a116112ace0508aba931302844c44a8581422f52008c0a100210066050801880f3028403c401b8142006a531c0a1171529560508abe944302845104a3d81422ba2512c0a11565271e0508afc9387028458949bf8142298a4ddc0a114a902b605080ac936f1e7c28849b389d200f427549af8192033c16b499d8c0219ba4bccb3302c925965338bee929b31340b249419342272462589d69267159c45849178c0632e247ccb6b0b55236629389a8912715b42b588b690b70f94206478b886e2d6a3bac60913d91afe1ef840a8d371aa43bb457b827233aa286c45509fd12d610d8a24895f369c1c8423187ae3402054c1e5003d028611880a112ca26dc05488930a8a2502054c231096a12bc05480a112ca192c4ce85fd137e26dc37389b308aa182446c850d1376193c1b288f9048216542ef80670a422c0461f89ae814308c405484af096a0284304864a8143100c11880a9095e12d446c864b0bfa15ec49980a10cda245c4db8231133a14344dd8b010a8a26bc62588928af708c425a84af0152192c2fe89bf133a23644db86e7136630ac53c88928aa704b428240ab845e038c0cc40a1815202ac05084af096a193c1b883d50af5143611884b5095e02a4301864a896734a436444a5828a0eda23ec23d072108c611880a9095e12d43254231938608c425780a9096a193c1a085df08fa271c34786611032285c5ef8d4287ef03c41c8423585120eb2118c0a9095e12d44b2823111b20dac327423192ca177c4e180a9095e12cc23e84b5046a24cc4db864f06820d9447c8dbd0aa622dc4e385570ac626bc2868665101a20644078a330d7a1c7c50982310d360fdc449853b13661afc07180ff128e245a1fbc23112f2216c252878b01e62fac64084dd0d320fdc67b469b8aa6158c4d7850d08fa12cc2578dbd116e25e442d84a50b2225040f2889300b603cc34d894c8a1b145c2948a3c89630dec6d4423592ca08d444984b10eea26da258c4b10966145c291850c8eeb12bc05484b50c9e0d9447c82351126177c25884b308fa199440c880f0e8a284c6de88b70aa6155c2b189af01e61afc4d98d690f5e245c11e87748f5f0f2c1cb8cc50731154e25784b30cf610642c742358bbe26dc4a085170cca20643a284af015212d4327836511f211f411a89171652350a11ac0a908fa0f2c33d83970aba0e6401d87af0226046c1138571076e05bc4a040a98c422a140548553137608d44b2862911f209044e189bb136e0d242ef8617095e12cc5d18893133a2dd44d785630a82162a5d1c5df174626bc5ba899c974712bc25985630b16145c4ce80670de225ea11ac9bb150a177c05489c30aa6185c4bc84a5095e12cc23e8c3b048226745ba89af136e36f46618563116e26cc2c5858f0a3e15040f286651126206440780670d7a1c7c1de897b02ce016c11a8343069604ca5bac525086e2ef43324a858152270c2a98621150a26ec2f78617095e12d4328834106ca23e41208ba3137e2be41de880f0cca2dd44db4ba3937617bc667827f136e1bec5bac4af0966145c6e285630b152a162a986290556372a51ec8931283083c5d140a987f2154c30b862911f219ac32385fd137e26744a08a3d0cea19b428b85a1055612c405580a909660e5c1cc803b04ee089c1d983b707fe05bc210889302aa07940338cd11ae626bc37283bd0f4528f64df865d122e31043ef8745165225624a0c5fd137e24cc61b894d06f625046df8916928323e44a08349147a25924a0c933128223e251bc245057515ee1cb826b04b20e6438c87ae8aa718a42a9450d8a1a26ca2a9c8d9145a270c2bd88f90c2e12bc25a8a3712ca0dac6e38651137617fc16289bf129a29f448b824b06ea154c57c4a7d87960e5a51bc57b145a270c1fc88f90c2e271c51b8917049609fc3478a7d137e17fc1508b7512660d045424a37946e0b1433a8396946f11f45ba834105820e5c51b83d7116d28de4e3868f080609fc05580a90736038c4a683ff07ca28dc49982a105320ed44df812d01be17843d78123022e371463b8892946f0dec51b4dc986e60fa41d3457b91f237244df83f90af6374c4998617145a37444e14dd38af602ac05483ff076529f62f08a7c9ba317844a6896506f60f7c4e3868f0cc2203440c880f0ea6285c1de83bf08160bc457c4dcf83de28426e6c74515f515ee4a68dc9137e165430b84af096a15ec1b585df1b9e0f2c6e64dcf929a16546e78dcd9b9a245a6e7ca51147a0e5c1cc8c3704ca0edc06f87ae9b9b0dd412585530b51372e05580a1095e12d41b886509b9317fc6674a7d94fa2be26e3c60506d62dd26e2c9af0a4a26726e1c2451882370650f8afa9b7f09142a98c409b7b08242b4858e9b7714e422e4db9839e058a6dbcaa3162d1c0638081f49b6b195c1d34a718b2a0afc635806114e2056a360c6950d81) (ReplayFast.packedGroup 6 0x38b608381170859389e16d822c9c3f05343cc8d091be9383e50b87450465356640c866098a705644da898710d2237c4b589e30d1e35644a98c53123a041c08b801d1a82206450b8c6915aa23fa6acc68f11be21a44c389b502b2254c629891d1a821a3c70f4c538d1e350440688190ea6285c3a28c530467380c11983791ab1380e6478e0d081a383c2094d21869223b23ccc14d030606040628a248eff1b543ab41978f32216a0bac9e502ea28b43bf41758efe05d40cb814502de1e7c1cd419782ea25ac69081970efd1e7e12a82650039065e4f1868f13c2145c22f89a30bce1e7c4ea854708aa046c1cd825504ca099c00e89df01c2197c4068a3b17c609fc1d88231032d1e7e1ca879f020e364608b801c8f3f1e7c6c0801c82eb25ac69089e10efe24746c8812d029a05240ba8e029c2b103420580b9068a2e9a701c9d512d6278c347891d0a2e198c40c8745101a28ec13e886b1346179c22a85030caa172c13f8ab3059e08bc57d89529b23278c34785170cc620643a289e11b22380c4ea89e30d1e145c33188170e6220643a28a17101a28ec3a98869130e26d415583a11346151c2f38455020622f40748bdf0aea15dc7038d17081a102c0f281f102fa014c2348467090a00ac2cd85cb0dee382e10d89109a2f0f743418d170761381e34780e90cc620643a2880d14fe28ec1c88b2501f6195c1bb8d4f0b961a64385829097bf29fc5ef410389a621a44c381590336254c1f2837515f60f0455e83bf043a040a6c8c68f0a2e198c40c8745142e117c6c88e0381c6381a6c8c3950f3e0074038817d03ca380a6b9c25504ca1fe25efc27d147613fc32a868917be172a654c5e71c5d306661b8d73076120b617a85a88eff27943bf896a905330641db477f9c1638c4716853d13aa150c4e584c71a4227844d1845511be17ac28b83d511fe1dfc55289df0b2a10dc1208ca90b5613fc3ea867d19f51dfe46f8e0b1c6238b41ea88ff069219744ac8231117a34844f0853d13aa268c2f585431396145c70a85590ab61dfc1cd80e3020e045c0b7801d076e09fc68f89df0c0636423bfc9e108aa237c2f5822f105a20a43bf8b67025a306a416c3e510d2261c4da8d4f0d121a1c2bb8637154a2a644ef81f10b2a10dc207882d0b5538567188e0b0a7a27542a189cb098e237c69089e1134617ac28b8e1501c605bc1db827f1a3e389a70ac8df134617ac1cd822f158a277c138825d003a05141da83b706763852562c595086e2b142d54e2d872e0e64083811702de38b400e4e3191be34844f08e0b0a2e278c34785e90cce386640c8a171c36041c08b801d15aa3862717c82714ee197a716c227076d382e7058d21123a278c2a189cb0a7a275426388df13c225641ba8aa513be09142ca8ced99da2bea715c3d90c5219ec714c56f1a01389e55289de9c4b10dc6544e23881610341a78ba69c17382c4b54e21833637ce62989529bdf02cc5d34c5386ea216c62983e3174e0f9405c840a9a43357469082a11bde0eda6f6c2a1076e05346b283b307fe36b619f8dac9a4325ac6f6851713ca237c5868ded13ca1a3c6908df31c3f206450b8e1a9c3b09ac00e4e1b87320f5470cce1111fd385e1a484129c2b0ed41ff8df70735384663489529a4334844b54e0992c211742f68d7512d934867088ded0a2e24744f2868f0cc620643a28d21117a384c29b8e09139534866f689e50d1e145c3318819142e38446908e1388ba37c2690c2a1029a2d746ee8d0907ba0074206811100e23482387c02112a90b9638782e4820700a40814e1192d637b4705c517123a27944da898710d2237c34786631032285c3a28c8f1c1622f407482331c1a2b8c2068e0f869e056a706c1e903e21ad2119c233095d03a61bc80e91635382e4f2868f0cc6206450b88df191e20343a98869136a05640cd895306ea0f9442d83e3081602e45d34e0981fe381e55e89529c0b0f944a94e0390b6254a700c0130016007206dcd13027e036c58d4bff89522ffa6ffc04500922d9c4324dfd86f204fa257c4af071137ee2c085149bf32d24310844d007e2dca6fbc09d03ae05f401880769beb041c08b88009be7041c08b816f1a1200726f8c2a10bfe176a6f7cd6502ea0d7a6f6c97713c5346612284371a311a763c38c8f0d3a326a6f5c82b104a1d141de8d548f331e6457d4de9820a04443e9430786920c1a6b4c23d15f61e64634479f829e03843cf8d689bcf09541328800936f053c4db80e09bcb0a8412a8d92998b005c6624de388ce02dc0344de1849623fa019c14d0a6e0654019842c9bbf15ac3f04ddd85420ec225dc2a10975288651085809bb70a8425d82d69bb3082c0fd80ac9baf09a412b88009aa7215c4ba899b134a354c35a410381ae040a4f9c0110032006c3e5435f956627f2130c26106be27cc4004d258ada34926eac2a30bb5374e1508b269ba301c4017818314aa00ec167466f829a144c337860108bd372e3a983be9b8f17c44d44dc58ac636f622284e8990f14a46434dad88ba17726d4c56f1161369e02984669b1b15ac6804d73853a02b26a3c53314b53456008801900361f4a680c0190022006c00e4cf78be617bc4d24ceb802209ca222c44b088a120400c801b0855338e00c801b00221f42668ca090b55333e06f8124998b0a8c54b4c7780361eda626cbcf08cd))) (q (q (ReplayFast.packedGroup 6 0x23a22a1c45d0e1114f6265879c89db0a245e344e5851212c2123c24709d9130e12e8271100111ee13587ca873b097413887d086fb11ec30f4233800e145c1be84c30a8614dc4da898710d224e446f896b117a278c4ea89a307d21a3c2f98667101a206411a8a170e8a08cc48e811b0a7a15d44b58987136a21a44f1868f0a2e199c40c8a170e8a08cc48e83e912be23fc40783bd101a29fc1ea84e513be36341ce84ef0d0e3404117842f09062bbc34e44e5950618bc13684e50b7514f65ef893889870df428b80071272237c4b588bd168214f44ea89a3146a0fa44bb89e1098611542f5867d1912330251ac51712720fa46d589cb0a7a27542638c8d123a237c51a8b3c8347068c26d4a35934614f44ea82890bd628d465d89df0886347a51ac3e907aa254c47f895f146a12c265dc603157d32364d188df1272272c07f8a1b1a321cec4ef8a330e122e744f04b4191be0df45a088bc98db25ac1f489e30d1e198c40c8a17189a257c47f89b5130e21a4707891d07aa2034519880f18da32343808c8986f6254a636c3e90d1e198c40c8a17189a038c07e80eb1a661832626c34f03e210425efc68f19312d062a3815912d6001c49c886913c61a3c28b89cb0cc6203440c871f130e26d427989a30be6036c1f48a1712be23fc707891d102e1cc43a98a331682277c21b895306f612c459c83e30d7e0d3c1588c4c96830f541368396967f03fc50d43ad808a011c1d6425184ba0942541c44509dd00e601c844e86fb001c4b5837d134614f44ea893911be0fa428b8a8312ee278426184550bd619f46608373167d2a0e5418b3f84622472541c93911be2a0c59ec97713c10df64b589e30d1e145c003893911be198c40c8a17101a1d4c1f48869136a066c0ac837d1be624721bec19b02260df41cc4b3582b225ac43489e30d1e198c40c880d136a285c3a98e208a9b123c2a686ea8e1317e4384469b8d36116257bc56f13292aa65c289ed0bd626a2541c3e9173a28cc3b0895f14df38ac47f460d9a1618324cec43d0b82217e24785ae8c1b1a3c331880d14fe0fa4344868f0cc6203c1de88190e3e203453f8a3307d20e9c6da82b707ce16ac1a783470d0e183421e8bac89fb35bc25842cb8bb617541138cba846b28ec51982890bd20b2c11a8db509f9205611785aa86fb257c64440db947628cc1f48289163a0b2c11a8d3f06fa0dfc0e8863902821b6c36f80db0d311c6e00c80110f6d1c2665e85db001e089c59a4701874e0ea409d8d328cdf18d413f85d889db11042d54485920210dc47a42cb94fe1a22128c2710ff505d61f483e5124d056e5a98437167903a621b89f881b71b341a78c6c800f27940ba8bdf05ce001a019c1110012036a003c96b000e2f7c0ba8033009601cc08880e91c5e0a8451e8d651b5a02b2088c07102360e6c1338d5e81d305d45ef803308be27dc029800701d2278c4f089cb134627544ef868f1736178422a84370cbe119c081c705102903a60388267073605b41db82cb14dd00ce0038bdf02ea002406d8033054230dc6b2835e81b7046c0c1839b1b06013412a842b09d900ce22f817517be001c00489f713c627844e589a313aa1a3c5cd85e708aa197c406827d16ce04b40c183951b21002608381450305001e0ba8bdf0012267455483a1130e21a448e89df13c219bc4ea800700a6268c019802b139500ce22a85e302b2131c28c84371b0e119c11d824f0ef21dec13e8a1316ce13fc26f81d101aa2bda003c17517be002448e80070057182454140079396268c4ce866f13aa2aa44ef89e11b0e08bc12588ff0c12001a004cbdf02ea278c48e800910d63774015896b0d1e21ac71a814906bd00ae150886b00e201cc1db8145029200740568dad168100264f1891d17be05d406d88bd001200ac01989f480572eac4e5400993c2278c4b58869130e26d45ef82ab02ea0e8400489cb006627544d18b0d102e1cc44068a3b0d1e03a41d085e708aa386470385750206014c2338469090a00ac2cd85c70b9618dc69b41038d1e386422a85e7161a206450b880d04fa040c096850319fa19643418b3f19a61032081c819142e203451d8d17160a0612019c14d0f320e54084803280132c344078a1310321d1450b880d14fe28ec34780e901fe1c6c58d83910ab6156432b865906ee353c26f802b0d2a1aa4004885f0e121e3c3888e0d0c6e0a44571840d0b92056c2f0834d04a1036e4f18bdf02ea044406d88211735036e4f1891d12d62c3440688190ea61d14081817517be04444ea89e102ea25ac4f1891d139638dc2bb84c7161a205c3988819142e203451d827d03361a3c1d081591346179c22a8503025a345c71a805308d2103406d80bb0dba1c0271bc68f1c32268a71ac183030a038c0f28c2312a538662f384551c313776150814d13ee2d746ee83951ba210b2088c799020a044270dc1191001386670c865e822305343cc89f7072a04442164c37814602941ff8c369c33154c4064ced80221132629c37519d92f7e62981750cd9154e13e855317bd314e0ba8c5313c2237c4b589e31c6a38bc70c811b0d1e237c70d876514ee27d45864e199c5e1a3c5cd8e19161938d64f1891d12d61a3c46f8e311c6719842f989a29c6325ac4f1868f11be21a44c389b502b2203440c8753142e1d141198df29c5f05343cc85131a12) (ReplayFast.packedGroup 6 0x1d9453b8a2d13c62e843314ac1984a1032537c403000e22642698435123a381408883d511fe0d241eb88bd184a10243b284d11966268a4c8c1f30d91044620184d3086a24740888911845e0e5a312c2db1b9515c612e85b68223100c269811086732c644614045808a36520a7c14f0a2108d62ff8640823b019c2f982be82232b045638235022229bc51688df01e607bc19c811d11fd0ce646f81ef03360f5461e83410c5219ec18ac57104530c5424f8bb1067208a208ec34908121d942688910822308d456388bd07ae29bc0888a51023a2642088c8df158e22f41eb82351582151c1a48625127232ec4a989df06f604444f08a93187a07cc0f58c990a2e21a44c389b5134617c44bd871517ae28cc59c86c8987b10243b286b3187a326603389a297af1c5438b8a331b4a2f5a60ecb67183a059261ec2bf134617c465d89de8c4b237c1a488bd07ae0e641cb8c8504ba277c335866d0bbe17f428b89e1134616540338437187908d65638ac1000e278c3478ba1161a206450b823507ae189445e423593c62b040038ba1161a206450b868f046a189627d8952846b2b1c312823514a232141cc4235846a278a312cac711fe2b543124c79986222a46cb867a97af2b445eb4c6798f20e621c3cda9070d2c466338a02958f10d448e4ac1800e22622b7c3d70fc215bc4044a9187ca221a21ac43512d513762658a60886b272c21a800711322a4426e8e2b184a254c4ce889917e61d0c59980f912232d544d144dd870a23fc26e83da8cdf0d2411e8ac10811137644c80f9033624444a98bf307ca0dd439d874314161d4c5998a470eca0efc1e082dd10d226d45168a8d11be145c1a48c73081207ac36886cd0f861bcc0c9866f09b9064e26484cb03252a46003843519762442537c3e51885267651688de922322644ef8a2d10bf237c62589a28cdf31842a7855e8a8f29bc45e453d8ade1f8225aca051b3910d621a89e289170de429e4435800e1a3c44c89cb1742198c40c874517e6254a208c16919fe10421f1c0b5004a346a07dc48b10bd0356014881f01aa03ea003c00713c90c7e138839e843703b466a8b3483232b1c69c412980ca34ca088cdb7163903ee205840d103a02e418f84b48057177c5764007846604a4003802b13c5001e0038939046603ec48e895306f625ac094811b07d21a3c0c88111030e060c0f2812d1521064634781910236183447f88bd12a60fa428b853713aa11744d1821b13c217fc331880d146629fc258866f0d0d086e347837b07d221a44c389b50bce199c406881914661d4c53f8a17096201541df83c107c6353c343840b081a0a34096813b0c260bcc178818f033a0d340f2817d12222a640298435005903ee0948a4113c6001c49c896b070a04a411989a30a8e086c45e80fb0bbe17b44ef8a4b07b62afa10dc821025103ee347837307d21984588880d103228cc50b8745103e3724205840d0716035410d831f03d202e407d89108da7189c68045478d1e0dcc1f485170a6e198c4ea880d103228cc50b8745103e372409d813d1636102c2068d3900520c7c05c8e0a825308cc2a382e7139625ac003823313c632c448e893912a60dec34783e910d2261c4da82ab1756198c406880f146629fc50983bd025212c402a8c990d0e13cc263813b04fe15d431a832908ba1b4c2e182210c22278414985d90e16177c01186990d9e3184014899c996332c44f14cfd881a071c70a4cb1800e24e41b989cb12d61a3c1f48869136a05645d58663101a28cc6584cd3820e0e6a27eca3309f932265288c891983157400e45478a8e28b41194cbd96421132514c73b14161d4c3b283e31c29151e4f18a2909e6151a514c51712d6001c65e891d12a604a634789390cc6206450b880d14fe1d4c51983e910d226d40ac837b096201543438129065208c445e840d078238340c68a28997b25ac34789cb0a2e001c49c8663101a28cc1f48869136a05641b98cb1903e37243318819142e102c2068b1b063e02e40e380ff174d32862f68aee991b07642c0482f8bfe20ba644c1171a9131b610d829295cf04042208ae718d914f6076853c98db04046584be982f60e6a5f2ca51173737d41cc4b3581da328256bc4ad09561a2a3fdc8a915ae0f5c377825504ca1fea56bc8a907ae0e5a306c3d515ae0e7c5408e1c8467183459a891d023608cc6c684ea966b001c49c896b11be0fa41198b35152627845ce8749140a292454689de966b25ac46f89e31c621a3c719460d8c1a08cc3364b31877a16aa514c6dd0281189645e8c850dde38741cf460d82b226d44c38869000e24e446f896b13c6272c06d89e104662cd448e862513be24b451489d5173618340898be911791836003893911be25ac4f189d5166223fc1ea868f0cc2203453f8159136a261c43480db13c20fa4306827f17c92fa6636857717bd2f964b589e30d1e11745f44b318d1e198440c8a1707d2257a514c96b13c61a3c330880d14662eac4a9868f00aa2cc464c4625939628a431288fe966b26d44c3886911be25ac4f189cb0d1e2eac5868b351032383c45e4a2993c625ac11ac8df046a2eac514423592d6278c3478e1081b71a3c1f485e91a82203440c82350e3e036a5e3cb310d112d06244837c967b07942074af7898e132c0a0469d8d3a2bdc5f24a359526248234ec3d707b2)) (q (ReplayFast.packedGroup 6 0x1e5c45488af106e229437380e711751e5e21b85f10a4e03cc65986e514260ef45b68b710dce3022397c8b70bab159c5a145438c2e30ec1a4824116de25ea15ec3e903de03cc65986e30dca13445198a13077a1d942588c47055a1022073c43700ce149c1a4824112f630a461787170eca1e0c3d287df1b4a1024235808f0b5616bc0f98489097a039c2cc87968573044453c84d302220ae41c28405057a223a202ccbb0c06188448b845d0b6e16d401f844d097e188c3298543060a375413942bd9122222c419811111362ecc2f884371bd61cbc39d87430e82291c5188a1d1a9616ac32b86550b2a227454985fd0a2e36ec29c821b09b62b9c2ed85d5112e153413f8635057a0adc202868c8e5f2bec62142b989fa0ae22b7c3d511e913f653c811085732a940888883110e15bc43e8d4911020d24548888f1122222c201889b0be210dc401888504822f5c44e8a930bfa36ec29c889706f613f420481e503e207a415c86170b5e1f543ef8a330e5e1c0403f8302857334643f085d5097e18fc15c8653013a0dc227ec4fd0ec135261ea86290cf634662b387e097af16541a4824111f22c5a401c89b111e220c4bb8d19113a1b9c5eb8897025a200a69fc56916b12e7e2ac84e094d7019c3d38a6b0e82101c5cf4d378aee1ad2341c3dd08aa17ac28c84c7187a140c341812d077609fc6c285cc9a3f30ac49d4ba783962e9a68cca79076a22740968bd698ff07ac63f4b918f621e94263851d09fe31842ba8b90985313443598c289a1715d40a04c75942e31d2645c3bf043e0a4a5c8c55f172215e263ac74519162fbc63a87a69307071c06a4747918e0f4c3778a6f072d1296647840d0396388a1afc29d0582358a016c07f049a0174016874685ef10dc2ca875505ed05b61508877076e35940b6835e881f30f433e85c682f305e41cd8d0b17362f240bc839b10ee103c70f845d094a0a9415189bf04ee00c40c3440f979205e429d845d081e12961d98d6507fe18fc2ee440f8a762e6c1cd8bc910ee0a9415189bf04ee00c40be8149015a131433b82b98b06163a0bccdf50726103a004c1790736130c0a2839b04e2097431084a505520ae404f807700110ae6154809f06620cf403b864f0b1205f20bcc6211792045c1c98d990b76117c0bc844d13ee12fc15c8982979324cc5e44be58bfe2f941ea8df5053608b443c82d08c4b14640718df516da0a6c11686250f35068e2d3878d0cae19540d183c09a2f15745374be3886e165441588250eba0bde1de83bf0f460bdc2d54aab8a76384a2a9c59508aa131c1d08a3b14fe29842a98be31a9e0ddc36f8aab052134464f685df0bc627a43108ae51642113425f8334981710bc572c60518151f5e51d87d717c51dee2bb8575098e008c5d686db016e344c572877a8aa7131c1d0827d0aa629845b385771bf933fe50983bd098e0e8c26d80e301fa03ac2ad855907361bac40a4199822206642018a791bda27b20ccc1110806066453c89ed19fe0e6c685c4c3028a0edc68583b499ff041c6fa84c3081f0a8c6c94199822229e44f688e513d233fc5cd890504820d2411888c30be210dc4e088751326276c2638519081e16ac5cc85af0cae186c4ac81990f361e943a98a7f142e0efc3438689189a0c945d641998be210dc2d5819909b603f407585590dd5342e6fb82a507fd103e3ef87dd142e291c20784df034e136a67fc53b1c3d12e629d814d0f3212e41ca8e2c993b08c45668c9992ea215c4d289a1116623d42f084c70a36197c4068819101e29fc50b8a130d0e353c344863719262eb42ad843d09b5324e0f88c92930724cc2c544b98a7627da213c5e71932203413e8525074237fc4c18e190aee15d422a84c70bce3264406827d0a4a140c53f8ad7102e1cc440783bd1426206450b86871a9e18dc22a84c70a4a360c25c839b01c6327421344b98a4a179c117825501d2262c3e580d3097204fa64ec4c701c6041c5b68c610f96239c56a81f11202324e1a6840e9307179c64c880d04fa14946ff8a7f15ae203c1de8819142e275c4c18231159a25442ca843713f21e8c45d88fd193a093411c82fb1a9e288c706840e8efb27a421b85e30b2a27044c984c70a3211543be839b045e16ac56287d50ab6156451d8c9300451df628c80e31bea2db458c82190f360a4453f8d4e89731b6c36f80230d9a10c405b40bf82221884269840313b602fc08b810702f2130c2dd8d99089a12fc2c582b98b2607f42c140bf8462230c5cd890511ca0d244e08875132633541cd822f098609c4069814500fa100c38a8761081e07940be805300ee0ae404f809d04fe0ffc1d8407d88aa146426383a104fa29fc2a985030d0e353c2ba8577027e18dc36d86df0dba008c3668e0d00fa12e42188065016e1df405f41798c42045c083816f02f2130c2dd8d99089a12fc1db83b51a22163a5cdc3d515aa2e6a66ac5e70bd62392658c53b17693266292865e987b131c28c850c986f0a846b283b3186e17fc1af8ab31ab60ffc04f807490070edc19d827f05522c64113880297af1b9c3368aa5111e225c28b889b08aa2ec67128b669633178c68f4ac79bce2392560c8a304ca1f3a537ca6f04be095413287b894df231c13582590f75044653788df02221a3c51689e28223044420184d3086a2474003889907ae29bc46f8e051582) (q (ReplayFast.packedGroup 6 0x1b4404c87cd0ffe1c44247882b0ea21d74298448f8d0e1a2431d84790c2618442bc83bf098e1dfa18bc37b14661d4c53f84b1077e1a1c19486130a6218ec0d1c7130ffd06661bd8c690ec21d8c519875314fe1bd402a84b117ce0efc1e086870d1207441408613031a063c31d87870fee1ffc2ad808114461b4407e81f1035d02fe0738111179225641bd83d5120a0f5c46189c110ea02fc4728ce513d226a42ca82f70bc610dc3b18749104a103420580551a9e2b4c70686dd15ee29843ea87a305f616aa05fc37b062e31a203ec0e7113e248c08887fb080625640cc8a710f2e01f40a68b57076e0cec1ff845f0fe501f607389ed0742044426989db00fa0aac4d48ce51a2202fc34487ab187902fe07389e9086e115428c84c71382264c43a889f0aee02fc3b087630ea609f453f8a13077a068c5b38d4f09b6123c30c877a817f039c4e088750816103464983451c1a1b24386877c80fb039c4d480e711ca257c3b187610692276c44f89c1132621d405f8cd513d201f41c182f68333039c2de819913511fee1f289588f030f9445583d718cd06960f281a48d971fec484453186f6322c258452f887e138a21ec1e91c1a1e0421e8a9909921b2a21ec52f0da21f3421e8a988a5f13242ba8c4f09c210dc297443d8af210f42984a71918608c44914a6995ae20dc5344a6b95ae20fc534c35f0d11299e1ea8d1709e90d7e206840b01722e9a077c2c506bd00b6077802c885312ac2144a458bc62b12515c5ed16e9264628f8ca88927124c24a867a85ef178c17b454d945a2f921afc2a106bd00b621d802c885310a42a64983894e2d02375c4290dd525060ef8df6870f002c6e8437987b20e1a10dc379043513b62f284ec922f0f246194803841631ba3f9c53b17491f5e1558aa88f87158c6c647b38796294201cc49b00711e5e4828b9b124503b6076879386f20e2a230ce0f1ab101ae36e86c50a36198440c871f101a09f407e80eb034e344c51185c116ce316c230806a835b156c04081ac8f1b07bc51546f383de03cc0b146e3901a20645198a170e8a331c2068a1b130634e2340c1f315c519fe40c86628cdf14a433144a5894a1a22021c0431bdd183e28c8a1b14ce2db22a1c063159d147629381ef01e629a45b640e7945a039a27ec4c716da1e6c22a827d16161f5a202c1eb13210c1e1b98bee857b14645b640e7954a039a15ac3d50579039e073811111c20ad418388c901f210143a18741148e287446a8527086e2db427188dd0aae14e465c8ccd0bbe144c3c68b71025a185c5c08cc90cf60f64451440597e6310a183c66d01ce044420288a3056a23544708539060e2372202c569182d0c1e21b852703de03cc5f887a50d7a058c0968139119625dc1db88e305c709fc58c42b98ad202a215ac0e709fa21fa073c11109a6039c1c28405056a044407382b918860b8c45983070a0323d41ec86e8860f04444d282450f4e1cec3a983e506ea0efc1e0874510ae266c07c84d30cde0b740f581f30da21b343e687c30de6064c6298595134e2ffc5498b910a722502171c11101ce0ae415a89a5048a1e9c39d875318860f941ba83bf07821d0450e8743148e2ccc42b8975133603e40f7818d031e062c18387b3068e0d3c36886c90fe614045498517148a016c2ad869905c63112280c245134e2e8c2ca8dc30b56183c53a4307856a044415c80e7134a09143d3874114621d0c599873b04fa215c07c84d3069219bc18383eb07da1a0433f85010b7a2a4c28b853918e625045ff8d048a030fac122885712ea266c07c89a7174631ac15f82b714e2018414184c70a3a04cc28042b58222039c15c80f9070a134c2938c4b00ce10146218375159e07bc45f85690fb20ae408880e701f2019c2938c4b09a60e142028c4306ea2b3c0f2815903de22fc2b4801f080e0f945f9873b0ea60efc1e08741146207cc0f589b910da2e044808a6b056a0b7416f82e10bbe17ac63f86cd19721c342cf86f312820a540c98d8a81cf2a9407342bd8c5e09b42ea8ced0b75039e15c811101ce244c62183e509a6310c4d282bd0a8622cc2b4867b0c4e1b922a1c6e902b2310c0cd85430dc624ba374c8f50baa1b9600c801118ed150e0f78349100e373c2a146e392ee0e641cb803b0e32049a15ec3d707aa22cc47a81ef01e60d2412084090ec21d9451986b3057a24bc1bd8dcf163a150e4d08bdb134d0af633585df0cda0adc28b8b2e81cf0444073891f0222310c1f289151086243c26c869d11d2229c15e85d5132913661f284370be2019c2938349048225ec38a87170e3a1acc50983bd0e621d9462385af08d6102426c8d290c3607cc3c984bc857b10dc2f880670a4e100c0cd80f319660f6c37186e50dd20bbc3a98a13077a1c1426f8555034611ac32c8b410c1e0efa073cc4307ca039c15e879707f2336c4f942bd86f60f9403385f1086e0af448b88030ad2150c33d480390061cbc45248038be2019c40149178be2019c1eb885510070d245eb897b11821c545498a330a721adc45d40e782b2039c49d89770dce1e5c1cc83970e32309c01d82270f951e5e1eb83d5117e24040f78cb306922cb2073c06702b217c421b80e70f2e31e41cc839712ee1b9c613822f04fe089c15d8ca30e2e16545984797886e149c0798cb30f2e1b943148a1316ed039e2f883d707aa) (ReplayFast.packedGroup 6 0x2261f58088839f166432a8657086e16bc43a889f1326276c28c82bd0436136c57380ff0d42155c21488c30dbe1cfc1018d130b1a070c2c14191913e17c4122843705ce16642cb86550cae0a3c3a08a1d0b5e282c3b28743148e1cec13e88751326145c29d821b09be136c57389db14461a8407d84290fde1b7c39f861f1a260d240e781c7081101a60cf89e900d224fc0cf80031246227c4e885bd0b2a0b9417f8403000e21dc4d4845f1a2210dc17e819113b6092c3f98905156618a4207873b143603fc21ecd3f1185103e0cf86290006248c201889f000e0fa45198a7f198e04b428785730d1a18d43278303897e22c217fc403000e274429d89a913b6344417ec4370322183c12580ff120a230c179c6291a7d01a60cf89e900d2067c44f82e5055616f400189d11246100c0038875132626a422f8d11086e27dc4ed8d870a321154179824f04761de43cd8de3166a1b02034c19f113e0b9415585950b7a000c4e889230806001c43a89930a2e14ec4d489db1a2210dc22a82f30ef21e6c3ea8467016e2cd46be85ab00d208ec36042f388aa165413e8a3b081e154a173c5ab143e0a3a172c19f0006248c4e888e5048a17942ca828f0e82287436c42d598a62562147cafb12b10a361f48d39032e1cec0f28c50851704a415f8349069e0b92094c05f025106e601c81b8835f1d4c51d8a7f077e0d8c6a78d50833f067c001828b10fe06bc173428b910606bc44c86690bbe2a3407388950ac6263444d82ab176608862ca80bc835f039c6b341ad821a047c402413d8b2a362458e4003870a000c201813d035e274408d81ac835f067c09e41ad8ee2001a0cfc40302f329e4003413d870a000c44a889f1602226205fc123021e2012040c83b0972219203ec5e70bc22692023c11109721a3c2138c9c8087010c15f40098092011c2e540038ff6039c491807d01ce00244f6811117920f54482895907ae230c4e0899310ee21d444f8403000623942ff8ded127e0dec0408341069a101c1a281790eae1d2c02a84b1025a09fc16882d707262b1c03980bf038604f405689db0c7e14ec3288b930b0e060205fc6cd01321b7c38880be82f30dec1df83c105be0b84179818d0316063c04c86b515321c44511855b0a6203f43a486f5035d0206073811117922564201889f13da23946f6893f06f620bc4f485ff07aa24141eb88c31382264c43a80570eae1d643a987550e961cb43b0882500aa12c4204812d04fe07940f4817905ba0a2c194868d0102034c09d8ac713b614ec2a68180810304b44e0899310ea227c040822f049a0b5434c8be90db626a40c086250281020617e82ff010201fc30c8a230d321e2436d8d0a82f307a470686dd0e1a02fe57b829304421b5202bc37b077e0f0416e82df05c206340c5818f00ae10240f88e0d033e2a643868a230c3614c412683030e5a1d3202bc37b077e0b7c16e87610eca28cc02a85310e161c4434c809901fa01fc126844100021ac2001c0e713da04445e483d5120a25641eb88c31382264c43a889f08060aac1a48179127e0dec00185f70c422d242b885b7085e37d411784c301a6015c1df83c105ba0b7c0c480bf0e9228cc509876108120794706819d0342067c51186a509c6014c6d840bf80aa04b4070405786921d5c3a9874b0ec201542588409025a07940f481f102fa34cc02980fd00fe1ac2001c37b01ce24141a489c1132621d44f480030eae1d6c3a987550e96015c0028761104a01542588b39081207a40f88e0d0d9a026436e87c90ffa2bdc36a85970c761a3405f818d01d604ec0d6843d0ab215e205fcaf71a66050407e844109ee137a001c0e7120a27a4120837b069227044c98875077e0f0416e82df05c206340c5818f017e195414681f11c1a06740d0819f1532288c21f861b00061382146c905069227044c984090ec21d8c3b28a330d6612c44d4897b17da04a205fc37b0782062c0c683bf05be039c4f48241069227044c98875051a10240f880be851b0dec4c988750ec21d8c5198a6100aa2bdc36d869f0d3105e60bc8bc88013039c0888bc907aa24144ac83d7118627044c98875113e002449f837b0ef6239467289e9135216542f1843705ee1d2402a84b1051e0a3438987570d221b542d587a30992132c126861b16f51c4e17b8763077e0f040c6818b0efe10240f88e0d0e260934511477f8b2a0d3417a86cd0f461b7c3ea877d95ee29823bdcbc912b20dec1ea890507ae230c4e0899310ea2c7440387490eaa0efc1e082dd05be06347068a230d3f2fb44d440098b7a039c08884d30012239425c89a919ca276c68889e90a3211542ca8437065a284c1de869f05790cb63f187a90b8e19f4682400981ce04445e483d5120a100c26985bd055600244f482410bca165419686d98b5610dc4d4432d97920f5448283490faa1f7c50c8bc912b20f544828349065a1d4c15585bd07ae230c4e0899310ea134c20181e903e200244f485950bca090405f865907020e0c36c47138b2a02fa196c2dd050e18e419646d984821ad451180fd088201fc12386d90fba186c30c8a47173e2a6205fc3bf07820b7416f82e1031a063c0cf86c90d322a6421f861b0db101f607389230ff601f449f80bf01ce04445e4895906f60f5448283d7118627044c988750332184618b87611926103420581e9068a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c3a7875716660efc1e0816702c60b7c0c580d7199503be2b18877027e0e6c2778265089e189c25f80ef076635945598da107fd04fe091810f0d72200207ac95907ca039c01c89e91352000c4ed852113a22f241eb88c301e6147415e812d02721e94509893f142e355c5bf89ed1a22165422a832c81cf00e44f1803901ce26a400188e500ce27a44ed85210ac625641f28bc901ea248c10b82e51a3a0d244618379120903d60338aaf07ae241446181ef0345039e01c88e513d226a443a8993000627440888c4b12462f241ea895909b2241201cca2d01ce00e407a85351526067a07ac28501cf1b9c01ccaa5007101962228b4880731fec00189590446039c01c88d5122626944cf8245134614fc2b18065134e2e8c110403981ce00e446d88df0a7e158c10f8bf48073088c03380f5007224744ef824505ca34741a4854681eb019c11180e7027e03d429f856300ca0694290824303ca07bc2038a5b0b2612dc14a82e5151622fc08f844f09d10b9612285f10dda0b5214ac91f146a0a2c2f88455147225ea121c0e701ea14fc2b18065034a1484033824306ea2a2c0718ace8487158c4ca821f897e33bc52d40f580ce24644e689c9135a25fc1ba82450be20b54290873b0e861d043a98b3314620efc15f82bb063a0d3c203821f01ea04cc0b3413f80ce088c073813f0a7e158c03281a50a42090c0f281ef0b1a15cc344882b142e1d14634828b052a0b544808c7d16b10b561228afa852b208c57d428b8d3a229a121c243081906964eb891b13b209142f88220827f056448c89cd027e09145f081a5032d088e111828b1602268a145c2230516237c0338295184a277c0d188ff0f862aba14ac56d07ae0a3e369867a85172c0411142438ac614fc3b284d11a1a05a2111c24304460a1607389ca8487039c4cf422381ce236c4e68067039e23ec0d181ef11722f841eb8c10839f0f542ea881a83470d2466f897a833f117c69741918d761e4425e416d8246043c00e40398072268a09fc1ef01e2308a07dca7f14662f1c02a408d936634c2032c53f152500e629089d48007100c001819f113e001c032808d027e150454480fb0232158c1178877124627a410b824b11ca241427488b106c2296c01c82e9137d00e601c844f09320c4a07dc1091c3502360b680fb033e227c0328403000e158c2a08a65011905b60cf80fb0006248c0b6893f06e60fa444f80650806001c2b1854114ca2a245e48115023234e433a88010e7613a44ac83db04a61d4c01c8361077e0b6c189408d811a200412b872282db03ec032819f113e000c20180070ac615045328a891792045408c880107b60a641298d92827f158c2a08a65027d03ee0cf889f00ca000c20180070ac6150453280fb027f02344008a89179204541ed863111610236225808c81f7067c4d4800311ca01944918403113e001c2b185411382264c4f485f10ff625641ba8afb017a1cec3a0859715122f243a98a1d022a0f6c1e088c305de13a4458818f085e120c1be85ae811b046427840898bee2dcc2da8dd500d300fc215404387d60fb450b871f1c1e010c20940658006067c4918403113e001c4e0887513a201943108069045e1c8c2dd8b7311ca10bc4f6823d048624141bc895911860f941ba80ff157a1cec3a1874514661d4c53f8a47173a0f0449f818f031a022432d84e10ab6166a044c9d1098e0232034c19f00ca100c44f80070c4201a4302872315ca2c8422684bf0ca6192c19a82c1011203ec6ba4069833e000c491889f0806001c147873b1466019431088e50ff601a449f8b9d13da17dc6fc8b73097e192c165808901f714ec22e40698ff6067c4d480031246227c201800713a20a3c39d8a7f04fa1d4c03285a11382264c1d080fb0cae05b403488b112b2276c24183c1077e14642a7861504461e2435186dd0b3e1f0461e84550abe15dc5b3818d027d05b64d4873b14fe274404686550e86291c39d827d138221d428c848b09b610bc2188439169227b461e85750b3503ee3fd819f0006248c44f8403000e0a3c39d8a7f00ca03ec046c9db00d314ec0a6862113ee144422f85730bee37e434684bf194d01960cf80031246100c44f800700d227b403288e50bfe27a4046824b120a0c0c393408d833e227c00189230806001c034806511ca023449f83e913da17fc147873b1466207413f816d0bae0c0c04440fb833e274426380fa82db000c0cf8923113e100c003806900ca2394046893f07d20a3c39d8a33103a09fc4f685ff0a7611742ed40fb833e000c16a8922811b27b42ff887702da2aac150808d076e01c40a6814508ba37544004065833e01944d4408990ee18fc4df89330b2501960cf8003124627444f48245051e1d04518873b0ea628cc4e08875132617c421b82e70cae165c2cc8065127e0fa440e8cc7050a25641e083bf01b207341454065833e27a40018923113e100c00389d10be2091421b82e70b32165c32a8657051e1d0450e85af0c2e282c3b28a310e86291c398873b14fe09f43a9806910ee270443a8993074206440e7814d00ca24144ac83e5078227dc229843d0b2e195421b82450be216bc07f818f031a13844c180fb08ca017c3754065886e17c41a4897b056e014c0328089081207940bf80e309c2155c2c9858d098a15cc2bf80ad0d1a0c6c31d81a30529) (ReplayFast.packedGroup 6 0x1a3c2018231114612e404088c1084e22ca040c2311bda228a023c0ab102e1cc440c8a17101a29fc13e880f008e244c40b8731101e0ef45098819142e203453f80030d1e08ec206800310861a3c56b81f103d2069c0fa8b10808f000c3478ad708161034040800311aa215c11084b9068a2684706851b0ee6011c22c89a716ce04b46ab4081800617b43478ad7077a284c0d3808103ea299c11a84b9118d07d60f481f1086e14942f681a5068a38345e786c508c6378c0c880fd090d02ae40783bd1426206450b80030d1e07d405588a70ad21f644748c69121502ae11888b30462000c347852501562294111cc69115507d61118819142e000c3478843101a29fc56b88170e62203c1de8a131476244c11d81f5068e10dc00185250d1e31342f7840d1c0607a43b981a708b6118c23381910566122451541a7886e0af40d385c083eb0aac32e85bd0c1607d211dc819142e102a111c80d147629fc40c8a17101e0ef411180030d1e257c2f78a130442149421b80ab107e08ec11f84f3029a000c347880d14fe2b5c40b87311032285c20681e51c061dcc22d8da7030908fe41f8234847720fc29d823481570f5427a80ab073108d621b852515ae23c467f88fc8447000c347895f0b7a0aac001868f0cba182c11081f5081508862b786e883eb0d042ca85ef0f4603a430b82ad177e1932049c40b081a355405c823b049e092c34a86ff0e6607d40498350833f198433185ef0bda146c0cf88d48347000c02b80e70d1e20cc448889b0346220c0d5880d103229fc50b80f510fa15a43ec8881043f3854569840c81eb2fec07a4217942e2244445883300061a3c707895f10fa0bcc44041ab8cc217b444741a380061a3c2018d49110e22040d186611032203c50b83bd081631a443f8c37113a223c0d2c7a305f603a20d1c5e10bde227461b887e833f17b42f089a71ba626820c9c6870816103419080b915a60d4438181f482cf000c34785ef08c10556009800b1009015e1f2894f00ae05d209fc0030d1e03fc077892e80af000c1f283dd01ce1a3c548805712aa242c01088ab0ad21f644768949049617b42928437164a198432b8cd080af000c3478231065622ac28d8663101e284c1de89551096252c02b894913f610dc15e855b0ab2038c07580fd0dd620541cd40f580061a3c44780ef8bda149421b8661101e284c2d240e78806001c08888948087000c34780431ab1018e12287950b55015e2f085ef0bda269c40888d4807f33ec4064039984e029c19d81550769000e01c89e300722f2401c89e301ce00fc2b185331b7a00fc0738d0f01c6158c29984e90072015c491895906ea0f9400181590806330c248838b0b16296c39d85730afe06c41098a7f0d1a0f6c31a8366807f000c01c8057124626a44e088750806274429380f901de23944ac83e506ea2fcc39d87430e82282c3a98a47143a1d941e083bf007e24141ec88c303de062c567840900c60c74501403f92b2248c4e880f91352149c4e0899305de0b841ed819b01ea27a45728723085e00fc5ad84e3089a13242418c5e81eb03e4293824b086e1e2c2718655099216b430d8c5e81df00e402b89230006274407c89a90a4e039c27989c110ea264c0338c4b12b20f941ba8bf3159e1cec3a1874103de07ac0f98a330ea62ccc51888c3077e0f040b283d901b2241417082dd05be1014022823f13021b3c0c98a6080af00e44f180391792039c01c89a90006348c1ea83d7120a230c0f7805719ca23941a484090eca134465989d10ac614cc6de40578072000c1eb88c303de0f544828d2301ce26a40ac840313d203bc47280570ac614cc6878cc309d2296c1c984bf093205dc2df809f06da0b6411a864e80af00e400189a91a4625641ea890507ae230c0f789e901de239407389c110ea264c0ac840313a2149c21b80f300ae0d141a680f50aae138c3cd87a50ea61bf40d5805d87022caa02bc0f3086e149c0f780ef08121d843b187650ea6284c26884df0de605a432c805d07820bdc1df818b00ae0b7c57540f593d227441a0895907aa24141eb8d230cea22c425f86530c9e177c2ff863513da190404f80a7067e084c2df858f0ae6142434683b517c60dec49f40ef80ce068a073c03913c62f2401c80ef1246039c001813f120a18bc1ec88c303de03c407a85631162111425f85bb0616128a07ac959007203bc49183751352000c4ed852101ea2b3c03388e4827f03bc07380390006056420182ef07b615a431088b1097e04fc2a5858b19ba164a09fc445094606d427740f5807203bc491895901ce26a400189db0a4227442638bf301f21d0c5728a47149d03be01c89e300722f244ac83e501ce00e44d4800313b614841ea83d7120a230c0f78ce511ca019c1a484090eca1344659816913a2038c2b18a8281cf00e44f18039179200e400189a913b627a4077892312b20f9407380f506c218a41ec88c301e222c455e84bf0e761c9c3278a3b0bbe17fc3ba8635140103d64d489db13d2248c4ac837508ba270443a890504962bec39d8a330ea61adc1df893f05c20b7c07a8df113d903d61258afb0e8228742ca85e31af6314c6be861b099d03be01c89e301ce00e44d4800313b614844e0887513260564201895907ca03d42b18bc9155e0f5c48288c303de03bc49f837b0272284435b8345069a)) (q (ReplayFast.packedGroup 6 0xc347804315fe206450b82228087018c1a480e7008e188402b80030d1e080c2b4867b07ae010c20587610eca29fc53b8a9480870d2400183e51292252c4258945121617cc11e804280c7015c001804701ce1a3c04985170a3614944d088d51166339439182030ad22524489822f00c60a3449740938006011c073868f0cc603bc076809281df000c3478663008e039c0768819142e000c347840b0682203453f8ad7081a011c3108ad30d0e385431a883b0c0a1932076c3dd07ca05d431088cd15ca1814590844d097e204419a408195ca181465e4063829a0e540c0802f020a1eda02bc00301ce1a3c548808110fe018c02b40819522011c2018ce515ca18144e18a4b0102066c1ed4081808e181452588810e4608bc6728883112220cc001868f110e0dd45148afa80af30143304047808e020445c80e70ad2015c3ec88fa80af000c0238081139a21844d680570d1e267c2f6813f0cc10206023889500ae039c0408003139a03b40b389ad10c2000c3478661101a206453f8a1701dd03b64e6800312fe21844d6868f01da246412580f5103219840b3c5ed133d03d650b87450816103425783451c1903b64e6894f01da24d44cf837b00061a3c2f68661101a20644078753062e285c1de83bf08160bc417a8d7a81db253c46d800310c226b43478403074212e46c189c901ea273c2f08661133e203440c851f01da29fc50b8e191a9e324c3868d3681eb355c6f281450be903b653f8a3b00061a3c6a781af06c60e0414840818006011c4e6897f10c226b402b80e70d1e17bc0b386611232206450b895f039e23ea023c05701ce000c3478047010224ec07688bf0ad21f644d289010a4a067c33140ed8102011c49d805701ce03d448080ed0326069448f40ed9372262c4368193123e000c34786e301d9064e1ea85d513e503d604080570006011c49d80f5137221b44aa81ab03262d4c4d2419386f6000c347880d103228cc53f8a17081610341a281e91c1a1b7402a84b10d0e170c3be40f58006015c347895f0eca29dc07640db914e0bcc474408181ea015c02380db0006039c3478081012619842f680aa8127000c347880d103229fc50b8192810303d40498057008e036c040800301ce1a3c0d1819f0cc2198c57f85df0bc217b428b851b040615a44d3858d0b26268442c857f098a12fc056863f1ada1c6a0cfc0030d1e20345198a7f075a2b5c0cf41a380061a3c46b883b033e2ea4330419f80061a3c09fc80d103229fc50b821e81eb024c02b804701b6000c073868f027e03d433085ed03462cfc0cf40f5901a20645198a7f142e03d209fc09300ae011c06d808101ce04fc0d3899b10ae25240d5c0030d1e0dec30841a78336000c34785e10cc2203453f8a330b7a0bbc22f8689193215cc29d850f12fa252209fc0030d1e17b4330823b101a20644078817146629fc50b8a13077a1cc41d68ad7027d069607f8a1b03471cec5058a3314fe1d9407a413f881a069c0fa40f580061a3c56b83ad01df102c20681f103d22c42049c057008e036c00180e70d1e232c07780f51032203c50b874514260ef449780930d9503be001868f01de1a1c4138a7701eb03d433040ef800603bc07ac5ed125d03be493813f1256211c49880030d1e19844068819101e29fc50b83bd1926102c206832103d21b3404c86c90f921ff4077863b091e2bbc1c18381130903be0d2892e81b7039c06d80ef000617bc3478661101a28cc40c8a7f142e03d2077c0030d1e17bc3308819142e22a42b487d911d631a449340db81ce000c34785ef0cc2203453f8ad71032285c51d8a3312be04fc1d680db0d0e000c34785ef0cc2203453f80ef0d11067e110891281df000c34785ef0cc2203451983ad1032285c6268a7f15ae203c1de8c8f081a07a436680990d921f243fe863b08ee11e42cb8579048e03ba09fc13f11d624241ea85d51841036e00180db084a2ff207ac3ad00061a3c56b84a481df2b4438040818006039c34788331122221404080ef10fa15a43ec888101ea220c1258d390e76282c519876519fa207a07ac3d7154d03be07380ef01ea220a077c0030d1e06ac40783bd1032285c40687531a92221c440837b062e0efc2ca85e108160bc441640818006039c34785ef0cc2018e40c8a17042e220c6a48b87110d011e001805701ce1a3c023886d137203bc406881914fe285c03188bf0ad21f6410f890080c7000c34780e70346011c02b806301de20643a28a17101a29fc4dc898b10da067c48f80ff01020e2c205840d03e207a434383211c1a0924501419f8806000c34780e70346011c02b806311c212e46f689e7084e2692077c6630a4a2692031c0030d1e03b440c8a1700c622fc2b487d912be2402076ccf70cc1018e4dc898b10da000c3478a171c1e257c48f890107aa2b5427a855d08f5011e0d1800300ae039c347819f101a20644078a7f142e1d1450983bd008e018c07680930156000c347840b15ae0d14344885706bd024e001868f0bda149421b8b3501de0bcc4578837012503be6aa824b107e23c404940ed80061a3c07f80810816103407680ef049e07c40f486870642354a031c0030d1e0b5403189488157140445940638bde10dc031408181fe0e42023c819142e203453f80ab008e020445385690fb223a442180030d1e2b5c10f40818006) (ReplayFast.packedGroup 6 0x25dc61382e312dd02ee22a852100ce09142f1859514e60e4439d87430e8228ec59987311462171c0b2846708d204dc21980bb193606420d6c14f111224a42938437098e04e415e8cb70f36019c13e88cf1a5a33cc4b7414f94f225aa05fc00300ae22643478891111620cc15a8563051a198440c8a17029e21fc0d6887d1c1e220c0e480bf0546091c3f0888709360f94634888108160d0411d42a3817e0a8c61341c98ac60ae20d6c05711320a342b182b50392343c66281ac8393000c347866110321d1402b80e302420ab20a7c00300ae2264347828d0cc220643a2888d1a1e038c0a781c90559053e28b80571132158c001888d13660ad468782a10d1e0a34330880d14fe100c0a780171bca04920a7c0030d1e201406f814f077615cc1ee8688855b0ab4441428d856a000c2018c3705190ad600182b5110a0fa43478891111620cc16a86e3110506b60d682b885ab015c44c82b51032158c16a80bf05710b5650b888507d2000c34782d5050a221a16ac25904aa22044af887e8573145c27542b580061a3c330889900ae000c44785ed1136158c13a42ad957a221a146cc0510fd0a161bd875d0ea20e9c1df827f1c4d09e643f83cf079622044418375047a2c9213ac5170a4a36f444a424986ea092c1c4421f8a2e087c2b1808c848710d40af406595ba2ef431684ef00ca16ea01cc039184d08ee1ea825916260c620bcc00313a601ac4504065845e00ec1248243047601940bc896d04ea09e4182830d119e24344b880e30722281440785ef0cca145c428896b050a158c05e8add0b2a296c25f896f137e18fc327417981c60924486822f0476233c03289710722281440781790be625820bcc9710cca145c6e2896a80cb05e44b680650c462b720bcc23b049200ec2d0824304ea09e40bc828587b2049211dc249121a038c117828d04ae25b4142896b047618244b8423b8722281440782ad0e82287411d85ff12dd0a16142897104920a3412b8253048608bc15a811507b50ad6486896d01c622241c88a05101e2584159c52b175d0ab628b82a98cca17b44b0428d85520a344b842a98486092401d87f9021a0f6c124890d045e0424444826312da250c1ba822312c10a561f983bf064a1a1a146c609050b33c44b5424f962619ea124c3930487090c4b542478a6613a2121c563047f0c0433d423b93f210bc11a413b8a36131c11d85750f1228343b9813b08b2140a11dc51b098e363c27f813b0d3508d62b184e8844717b4110c52b1649087e28b89b711e5085e4b688ef0482233a0fac7d10bc21f2a0f8c11b0a82061a0f5c2670c0a0b620f4c2270765073e22a85e70b9507262998d26835f0dec1ef86b6835711145a741a784ae0b420d2c9cb0a6a27520d1c4450b69067e1258d7a8333199451f86b6832714a42f684370cca1c84407416788be145209fc85f13bd04461b98375124d00e601c82a8820b097c1cb40f586ea1e72035c06b09ad039e2f686651412368a06dc1c91b7102e64c98875138222c42418a98815312a468289b0812703dc297406b80061a3c2948663101e284c40c8745142e203453f8753022201ac07380a901ea0f945f98c5515ae102c20686871086243c06d80b90642024c02e84b281eb22ac48582f30f4e23b4117824b0e462552073c0030d1e14a433188190d7a02a40738a5f106e038c07740e780061a3c29486631032285c03580a90f02102c088880d14fe0aac20680b903d6039c1a28ad7101e284c3a984050ed6024c07a846f08ea157c21140f581c634a402e88ab01df0f5c1cc40e795ae2154073883f1621039e179872e8153000c34785290cc6206435e8a1703de1bcc206812d07ba0ed40ba40938f7a1a22035c0030d1e14a433188190e8a285c08884d301260bbc03580a901b62fcc17988aa8153000c34785290cc6203c50988190d7a285c0f780f309f610346328c571216252c63a88cc8127000c3478159012602a445188cd0ad20f94582801e8153000c34780a907ca31a420682b9114902a645588ed0ad202a470b409380061a3c0f784fb08263484466406b80061a3c0ac83d500d60f9427d840d03ca007c2b48567116d01ae2ea8d428087024c021804700ae000c073868f0c4201ac07782b501ea19843318d410bbe17cc28b851b157e16dc4cd885712ea23d44d0894907261e640cc892e81eb039c02380ef056a01ac310809300061a3c406881914fe285c205895f06821a1c31a864f097e2f2a055c999015503be03580030086024c023862101ce03bc34789130a4a198c406881914fe285c343840b0c6a0d0432784bf132901ae00180430126011c31080e701de1a3c1ee83e507d20fb41f581751292252c425894519b2242c19585250be60f5433188ed101a203c1a48a7b04fa284c0f88e0d00d60e8c2178b490b76255c117868281df000c34780ff01de0f9455e873b1416281453f8765101e1a1c20586610c6a0d046cf40ef80061a3c4a4894b109625142928e0f0cfd02ae67a85b68127010c0cd8003008e039c34784030c42020446688d507ca1494331880d103229fc50b8687081618d41a0864f097e2fd2040cce515ca181452583db1385018e31080808087018c00180e70d1e010c05585250cc6203440c8a7f142e323c0498a6901db0f94455409380061a3c2b487d911da0f94535404380c6))) (q (q (ReplayFast.packedGroup 6 0x15fc4e380ab0bbe0bfc3324063808625bc4e789e101b6083c2c6856700c6269c47183798a4a2ee219fc33f139e0dde06d826f13c10d9e56c893c867f269c06d89e106ce290c4f6833f018e248406d89e1148627b44ab837507161d0c5238c0b07450cfe28c80c7067e24821b3c519018e2484301860513da0cfe471823d0e722ee2192ca53167d0c161928902860708343c2404392ae27bc063892101b605644f080030d1e010c2a0856319c613ac52d80e303ca308a12cca5b19c503960f1858281bb0cfc32040db81ba27b444e825901b6273c294830501b60c0c4e740db84b2238c06d8a05101e03744f6889d01ca0c165c2866481b72274063892101b625bc19283051206230411e83f681b72784063892101ba27b444e836712060bcc06d88c086cf031c4908b2912ad0c964f083cf0baa338a12cc32512de0d9c40c874504b2255a1b3c0dd13da057c34780dd13da0d9c3314259818e248444e89e117f22bec460822f05e61c8c12c432593c221cc1bc89bb06ae0c94310860506ed0c964ab8325113a03744f680c7124227842b18c1312060dd44f3824b0446269a1bcc957018e248406e89ed113a366c1e888c117f22814407836b134e14ac159866513ce177c310837795ca194c2488ce286cf227406e80e513d90c964e78325113a01ac4b789e106d61814055c62101550c0e44e80c7124220643a28302864b279c44e80dd13da031c4908193134d0c4e063892106ea255a181cbf312ad037632e830313c20c4c44e89a70a4e031c49080f913c226f44c7887310e20d9c4718c4b00ce279c1bb893d0dce27644ab84c706ea03d45f98acf0aae1cec3a181e5064a1d4c5238a851182023c63089030ab207b40d0843901ba0caa1bbc9e1134e031c490889d06ce238c033852708be03e41bb89d90a72286c3a18b33054605921bbc89d018e29b44904367995a2274063892101f233844f38957057a0dd44b2435b9696338a0b9cdd902e62b0a192c3d106490c161e8856d060908061e88200862f0fc418b435186ea092c111434f80e235320d3c299034d0d1e1b586210c0a19340a28ac30c810cb629b84ea86570dd41e143278ada18845b142fd879e2c2212cc9030496279a063c25912de031c17e41138bda269a063c95713c2031c4f78259022625ba137c5630a8236f2063c25912de031c49e856307be0dec193811b113a0cac4068a330d6e2764299826e865709644b7815f01ca2c32193c25912de031c49e83df06f6343c4ec8771113a1adc2918a33101a351210ac09f014e0852192c67b0c5a338a12cc3cb04b1016602c86ac84b3278412c83058cf6189c67142598ace338a0f7c123073d031e0638873079627840f7898907f626ea102c421083a0ff405041ef883610741ad89ba818f031c4b781ef00d6273c087820513da056400b89ef0d1e21cc12c88c1043e0c1458643019032285c27d425992de07bc035873d139d07be06389ef13c225bc44e81ef008e15042b18a6483df031c44e810715e20c02021c043139d031e4f7896f018e044e4e780ef80d6010a063c20513da25bc4f7868f01de038c091811302361f44460889d03de096412a8299018d0c1640c8a170609031e44e89a7018e14ac2ef8b37163e04b440c83b1142e1af41ee841084b325bc10289ed01de046c44e8113118227bc34783250eca29dc5c280e50ccd03be10289ed12de27bc34789e101de22742a0839b006609641ce88e31206279c2f786611032285c19540ef840a27b44b789ef13c2343c4ec8523064e206450b832501de2302195cc6912ad0c9e10289ed161a25ba192c20513da1a3c182c4fb12ad0c0600b814510520ed2102c65d06060c941828397073200ec335866d060208140cd812701be0edc1628c1a840b0c141cc839710e6230465181e914c608144c44325860a0e5c1cc803b1502046c3e88321844e2a8454b430593c20c14189cb01139d0c1633689e10a8a227403583cb12dd0c0e4f7800312dd0c061cb83990aba00ec0b787d114a2306a17fc525134d044e0908113139e01ac44e425984d609643e8426f84de36f44f3426f9a1e046c44e85a104de206415989a684df343c08d889d01c61af422f89a71986351c295851303ca09ba17ec00313dd0ae65e88bd281b703944de898f10e2036c4f740e58a56269a06dc68f03de03c4586878d16362b8c40c83ed07d60ddc3a286bd07220f8c0b440b381ca1e4a04cc5ed00db053c4b84025827203e41b9879b0f4a28cc13e87450d7a36bc1d58b67071a05940b180db064e213401280b300da026422a871105710bee1ba8a6085ef0f4458442f1828e144a174c3c1077e062c0c68bd885cb2904172402f805e33a2173c3cb08410b9653c89ca817f02fc44e40d7852a00a41df83c10d0e184c10e80d70e49054e0b580df02a50b8e240801b0022006421584e885ab13bc24e8011089d0ae61578c6c856b00a468d40fb87e203ea151c12d0a2506b62ca84370be223e458a414f945a19b461a89610546053c444866b0c0625b428b897712de233c0d6896908aa30ac494839b183604b44b5853f1762259a151c66b0c0625b4467890d054622246258967160225aa156c5eb06c62bcc15d42a38a8a25aa146c50708b908ee2f78664835b25840d6896a83932f3415e41ad829e2c044b38aa512da038c3738969035a) (ReplayFast.packedGroup 6 0x116a027c00b080601ac2fa804f0d1e2064028800b142e01ac23f8c9f0f9e13ec6a1409b8a821f0c171404f8fca056400987f900d617d4027863d06ea036c58d40518f86204a027c00b01c603c44498812809b27dc0a6853b1bf5012e1be82a105a501061f8837b085a28cc53f84b100aa2c7435b827f025a0c6c3e985150c6a00562b9868c8027002c402842b0a2e14a400e82350be9002e009800b002a00741a38141014a028c04d80150016004c02085170a7214fc2a287d30a5a1edc402813900d6131c3fc804f0f76014403387cb086e312c65b87e501c603cc3e783c90731010602780150016004c02080c70fa5010600a800b002601041a387b7009a012c18788050f76050461583f680830054009800b00821fe422dc0030f7d0d1e020887681bb16f406e41678b7a0d1a01cc5bd007102262de81668087022402144599022010a226cd790085112e4178042887f16f43eb443d9c12010a165c2cb008510d66fc8042886325dc02144299a12010a213c4bb008510962de8bea8847375402144139bb6010a208cd5700850cd62de8334881f2dcc02144099692010a203ccf30085101655d804287ef2a4c02143ed8b7a2e121f5c5bd0e310a961528042853f0a7c021429b8536010a1f1c63f00850eb62e8804285430a8402143a58b9e010a1cec5f900850df62ff804286ef17ec02143678c02010a1adc5bd0c150c6e2ee80428627176402143038bae010a169c5db008509662de864083eb16f422f41f193fa010a0bfc5f7008505562fe804281ab2a1c02140c780821b9c43b4051808221dc0a083a100a20aac615870910e5013e02080150016004c02787f9000621ea027c04110ee1824027804b09f1010600a800b0026010400e8567090101060058013002a05543e78041028221ec347885110d6304c06a8845018e05fc50d8a05101e07d433285df03e221bc0d1c621034507d628b8c3f10ce147c42c417f8016004c00a81550f9e211406381410bea05fc0958a1b0e8a2064332851b0a52219c1ad883481ab0f2c06a417f9826014402780150016004c2ef81f516d605fa0fac5df002a002c0f8886f0c4202ac2db836b04e507c62ef804f0096005400585a10bde09ec169883c82ff176c0fa4155802a002c009801d0ad2055406ac0d50cf5055600a800b002601041e887f901b71a3c3df40d58c4e1202063c0e3014a028c04d804b009a03fc078852d106a15041d2404182820c0c06d88450cc620643a280150016004c0aa85f5008221440638b3f0f9d010600a800b002618f40a0830301b6211433188190e8a285c4068a3310a6217402083df15f62af406a881f038e1032063c17f018e082400a8013001605542fa81410606036c422866310321d14025804d060e05f441a417f82820c0c06d88450cc620643a281f082ab005400580130c7a050418180db108a198c40c874502aa05fc0f8c0e3143505560058013002a05041818663101a28cc06385410a6605540f8886682ff031c0058013002a18f40bf8a8f0f9d07c609c80550f7d05fe0a0830301b6211433188190e8a285c1b980c700960054005804d00262fe441a8b1b0a82038c0bf81e5041e35fc3fc40db818e0c0c0a080a50146026c02580150016013400982590a5a036c3318819142e07c441a8541023605fc0f28d7f0c7907c60a0830301b6198c4068a330636219c04d80a5014606bc5a640db8636219c04d80a50146096429680c70282012c00a800b0026214406d880d146607c40aa81390626057a0f8c20f03e10c6e04d80a50146096429680c70a6630fa12cc31b10ce036c4068a7f04b2050400a800b002618f454f857300a2013428a435b8096013429d83a486370c6c1ad83cb10a10d6e18d806b106a050418186631032285c027804b002a002c026801307aa210431e83df0d7e10344af834103ca20f4167839302f90c6e26980150016004c18d87f9067f03bc26b431b863620d4063820f02820e8405280a30802107218dc141002a002c009866f0272203451984d70627015431e40b58df602d415d430580ce2f02169c36b05a50c0e06d815f101a29fc5198517028200540058013187e219c31e8a9f09ee015206dc66100a2013c06d88590bce17b44398d7510dd0bfe302827a85db083c00e4259802a004c00587be8283357442440db97061982063c0151c01018e00d82ec8087010c4b78305018e24840318141139e03fc46080e301b6010c1ad896e82270f74469406381b627840318a7913d9018e031811313b205044e780c71242279c12589a7057a1e943a28313071d05064f080db0a82010c4b7820f04b1044e0318113139e036c4f0853b008625bc10785630b26091c2488cc28227036c4f080c71242018c4f3824b02820bfc22f89a71962044c292836685ff278406d804312de083c439857f138e107a0a0c06313ce27bc06d89e10a7613cc32e82ef008625bc107887305fe15cc2bf89c70282027c26285931ac615a45db860a82830f74063892100c6279c125804312de036c0ac887314c602b449e811112ae0c6c565873b11a61d4c53f83c1077e1a3406c81cd05c218ec370814085ff031c490824b13c2036c021896f10e60c0c531893d134e044c2928ad880c70cfc4ec8377139e278406d804312de1b9c4f680c70a762484439895706ea0e2c502880f00c6)) (q (ReplayFast.packedGroup 6 0xae062896b11320aac000891d0056294412a83d70736254c45e8c2501c6279434784fb0eca1344066893901b233944ef40cd85320edc096886302c500ae062896b113201ac4e58001123a00ac0b680cd12720e6c000891d018a25ac44c83d7117a254c155826713be279406cc68f09f61d843b2831714ee178433040cd80022474062896b113201ac4e5816d00560f5c45e89531b02007444c806b1396000448e89e5043e1a3c1808b0c818b000448e83cb0f6600ac4e58063190a066c049836b05ce106c10a81d7015a031406681eb13be0e5c117836b01b20df4369865281b3056c4d140938002247408b8cc080c700044a3891c80572a0400e879f03dd00060318093027e0c1c47f8001005625ac49c837313c6226406c89e3113234044a986271ae222f45fc8a05101e218c33240d98bbe34040d589df0496088c4d1402b93c623fc4b5802b11be226406c88190e8a04d445e856d12a60dd4124838b13be038c541413597f2254a06cc89906d611bc45e895301e22fe43a18b3310c604d4332402b93c60aac1748a05101e218c06c4001860e23fc09f896b0126018c4f18869130e26d401588df00020ba439d8a050ea6203c06c81a507ba0fec187895308c202bc1ba83e107820efc1e882dd05c222f40c5818f1532120c68041a596ae27d206cc1a511bd000618388ff00c6024c09f802b11be24e41748063012604fc183802b11be1b4c03189e30e7628cc09f896b12a62ce418388ff0e821cb4518875306e608f44348987136a2794258805507e20a041df83c105c203640e68d01090635c445e818f141a1a5c54c87ed0fea00041a5861d0bde0afa209c4b112a50ba65948952805723fc4b589e3005610bc6808445093212444ef824b06d6194c1be89531b8227e2015c96b0056278a0bdc05d05d105be230818480571f0c68084e909de145c0b780e3021205ec08c8345072a24e450d8a05101e0dac0158664860f04fc4b582d9012504c62588055052604c462e42d98f86304a121c0f11715059e28b8b24827f100c031813f13ca278c0b38b0d10321d144068a7f0ea61a3c1778869130e254c1ba8afb07ca035c55e4167800e218c4f1413f8806278c09f800710c504fe47f840310d2261c4da89e5000e226434780a312a5024e121809300c6278c0b388df139603e409f82d910321d1421242d991be272c29481a59772268a049c06313c6059c4e5852901f20dac049893908de22f44a98bf90e862814599880f01b604d609a85e7134504d615081f1076e014c60f40938da603e429481a501b6177c4f2837306d621a44c389b50c9a18d416c89df157e0f3c1e88953060e23fc45e83f10e761d0c2bd88d30ea629fc5238135026201741df868d0aaa0b8462c87c70f8a288c011855b01250b6607c81a50566268a0d2c8190e8a286a0b8c32f08bd059e03189e31132069446f89cb06d610d449c841302ce2c3c52e841f08b230640568173029a05c414e89d5156e0b3c302822f13be361c4d1416786d612041e7895306ea080445e80ff070a0c3c03981f11346059c30289df0b2a10dc23d416786d60c3c03981f105b20b5c57683af100600ec5568167003912061f0841b07f61182209c5df1346179c209847f88b201cc1874479861e107a21ac36b040222f44e58b3f1756281440786650bbe268c2f385ed13be188421a87db0811069603181a513c50dbe210836f061d109655a838c873b1b4c1ce41a5827e272c4a983750712281440789a317562ee209fc22f048a08f44ef82fd11fd02ee2298b4480c702ec03184030485018e05d89cb154a25ac23c8899134603e44ef896b086e149c09f84070b2a178c0d2855709c61e8450e84250b56185c117824b11fe0f3c1ae8b0306320c4424f833700c506962f18595086e310c1ba847b0cf6185c3d181a50fbe23fc3a2824b071d11ee1e78de1159111e64ef8b6513aa11e4621837513460a3c1e783d111fe22f412580ff15be0af223cc9a313be155c6218b6513aa131c21b851909b61e6c17d859508610e766b88d008177197426989e5000625ac23c8a411132268c68084450c5a35c42da88bd01760e7223cc9df133a1974001896b0f86310c1ba84d3086236fc30b867b07a222f452089a3017622620d2c3cf049e01e43da801d0c66006205dc0f1154a277c4ce8869136a02ec0d2866c88ef1b9c48e447582360cb222bc2890b2a0dcc07c859d159633e45ca8139026a1cec3a08457147628c43bb86f7146e0184368420586d22de2005c00b040911be0058ab082e7002c0b9435380160d4a10fc00b043d01a600580688087002c021408d80160232232c00b1025109e005842688c3002c6ec44138016104a050c00b0141117e00586d688b7002c698415180160542215c00b15d104be005812e880b002c20243f780162aca1f0c00b13110d360058a84868f002c2154345801611fa187c00b14c50bb60058a548573002c51e42b58016271a056c00b0159091e28f8b50846f090451541418ac6091a06dc5290cc9031e38f86bd1902019c15c81648147028c1a68680814b17cc11040a386ea198c40c8745071208dc50b8b1b18aa0ad41f083450815026e02787f90cca0bb40094051809e29f43fc404f8016100c0278805000e11fc04d80ef0be9013e005847f02b2014445880130f7e013c58640518cba) (q (ReplayFast.packedGroup 6 0xf2c23e8665102e1cc42318437135a06ae3e181ab0cf511f601789150a2e14ac2928891135a083c3e18434839b11cc048809708da11c404a88e7133600bc48a847d039a258a23ec409088a11ee07789ac88d3046c3e1832c88bf1f0c2754457922a0f2c05582f3101110d61e5838d092602aa214c20f071910962f28456860b17ac182420584160812209c7c317c100062c88000881f163c00043ab8b1a00021cec58b00010e362c98000841b08340004211842200020fcc1f9000107f60fe800083ff07fc000420f841e00021b3c58500010d2e2998000864314ec000431f8b12000218bc4c100010c562628000860f15fc0004301897e000217ec56100010bce2b3800085d31594000420384060002103c20700010afe2b48000851f150400042358a8a000210fc5390001082629f800083e3082400041ab8c4e02aa0aac1f10cc1050625584ad035502ae00d801900221d7a017c02f1389020610f8890805f009c01788d706fa00040aa89c10282145c295851f0a4a22444d889ad0102083c52d80ab198502060aa89c112c61a3c01788d70002208468780e3129602041ba89b902bb17b456d4141805e235c00081551382009c147880d14fe05044b1868f142905060aa89c1004e00bc46b8001051e203440b873110321d1413e837d095612a425380ab137217b42348463085e10dc4d6823502820b6444889b111ee13fc282824b0cb205741c642af888a2b92147c37d0cca2c342f68963137202ae1b58ae5088a02aa081c10308c500be0aa89c10952129c2f982a3112200bc1478463085e0abc4d684371372009c20442af885e08d6000854104690a3e25384a902aa270415188910be6145c28f8525000226c44d6828f10321d1468780e3157a252a147c9b10cc227143478963041e158c52d8dbd198500be25384a902aa270415188910be61de43c1873114fe1d1440b8bb90cc2145c28f8525000226c44d6802f12622714000815513820a3c4b18d0f05b2038c23e88f6805f0aac0a689c50d1e258c2b18b07041e131401742a38be614ac0338469020619920aac66b004e0552140c0031389088e53c80008153292440584ec804f009c4e080a91336088c448852105020002111c001133602a401389c1044626b428c82818dce26c2111c02714822702054c223135a02a446b80271382266c0b68ce1137105b625684a9094e16542f184371a0502a625584ad0952129c14080a90f621eb43a287050e0e266c2f584690b9a05b4157865707110a0601389c10952129c4cd85eb16ca224403384690ef21e0c51d874502da195c5f7422384460002137c4ab0952129c03385eb08d21de413e8a3b09fe08ce32a816c8447009c58089c0843f01ac4d641a5834a2df41234027804e16544dc86570446235c10f8963129609bc00082a3079e23dc52b873b146608cc14088908547188433d85630ace266c5a9881a84df20643a28b2911ee0bf41178afa8447009c2ca89b90cae09bc3918819045e3102013c2a3137217840b68a3b101a1984013822312c5009e15189b90bc205b451d880d0fd21d143328001057e23dc1e782d905e626b445a852901fe2244107802707c2235c4928930857f0a8c4dc85e102da1fa43a2824912950a8e137880d147605b42f3899a84df0004140889113362d4c13789ac851f1a3c1f48ad68503266c127c52b16a108ce2f486650a2e08cc4d6824f1362147c4cd424f83ea0654498837305120a8c1d5423396a6266a10fc21f04471a3c4e2421f9a8207c6256880d095629fc0d5c6851389069628f850c82db12a425685c680cb1114032413f82d205940e38044824b005c007812481b3118414e8b471585035623f81f080c7281c5fc401d829200ba003c4370b890006003800112d6000c4f24001800e278c218800713c6000448e806316ca275400e89df0796322446f816d0aae0e743368a410a2e272c09f89a3098e23fc1208a4480c7001c4f1866d073a22f444c80d9139603cc28b816d0aae000448e800713c60f2c4d1866b0bbe018c303836713be165421b84e30f42287448885aa80c7000448e83cb072e036400389e3000224742a48063073a05b401d812701be035409f8a2e81ab0f2c06a8089191a160409ac1e3083903663e1816c81270f2c1cb8947007628bc13b83210f5d001e0d28e29034a03644b58135000224741e58007027e23fc049893907320f840d581eb042b0fac3d741eb890207ec15a41ab87960e5c1cc803b039a28bc13b87af02d610a209fc3cb0c520d9418a4093800e237c4f281ab0bd20a2409f8665012620320d5c00711be06942ab81351396000448e80d912d607344ef892d13462eac332880f14260ef40d541cd82fe2daa0d5c437048232d42d541a581b225ac0b6c001123a0f2c147413f800e237c06c896b026a272c5d0801d13be090449685950512254c1bd84b107e204f43a484d51661024e5198412803b000448e83cb0aba301c00e8093063d04d6000891d01b225ac1e58d010f86202206cc0d9026a226403589cb027e04d444c806b1396000448e80d90c1a23fa09ac0d9026a23fa09fc001123a23fc1ea816d0f86093a09ac001123a0f541cc88390125036600388df0806279434782331132254c634876514ee268c2f98b1e819b188420740c58d4e1992015c5370f31001e01580c5000d) (ReplayFast.packedGroup 6 0x3361e5855d113e25641f8837b0e2a28cc3a983a9025a0334070818907810336013871d16661c543a987170a4e21d44c980e3067232045f6817a811f0e641f5817e80ff0dec1f88c0280db0f2c01e825d04e2188433d87b700bf0bcc00c405196d6013c4cf803d04ce013c46d83cb04e209742fa855d112a253c40d8621045e057c0bf8d7102da24d42728aa3060900f62d083f9009e00f42dd867b092e33b201ec03d0cea2d82022c1e5071900f6391803d12b201141ba815f0006013c4e88c91116225c447285bb0b6e10bc2488497135201441f983f1127e304c17b8905118608f407f838f0e862ccc523805f019e227a02fc02701fe149c033808f1902086c09f4051807a22c464885bb135210bc2418045009e1c8c472815f13a225645848027000625c443a899306ea0f441e788c3120a03fc11e838f0e761d043a983c1077e01740c7818d05c2283403f805f0d59011601e804514fa00f40af800300d901166168b61124500f6013804f02be00f402280511086242c48c8c2d132a16ec2db8483085e124424b85df1226149433d8d71079e229c066860511d2232403289090cca203440c880f102e1d4c35e8a130e62033c441806701e605a423580c509c632040f381a10322196416e83c2819f083c06b4065932e1392028c5a100a2006400d8011068e0192028c62d0b6e177c2dd8497092210bc022804f00a2033c1c58a05101e199428b8c87071a083c13a888e819f19641ba894f1292149406240518c5a0114027805106ea35c404140518c5a16ec22485b7008a013c0af8b0907a2033c5fd8aff140e0142067c20f0106038c2ef84970922035c08580cf101a199428b838c821722a407f893481af035c0a4814d02c5035e1da83b707fa174c0d140cf8ea628cc02a83f1096204b41e083bf04fe062416d822d01c20d12041c94f01fe22aa028c8b917de21f2022c04f007a1c8c0228add119e24344b389430c5a168c1ba85bb092e25842928bb910321d1459488ef0716038c07f88ad07b22cec04181bf02e20702022c723009e00f40af868f019a0fb4330880d10321d4c53f874501de1a3c48c886112fe253c46d837515f60f9455e8d6901ad00f61cd803d009e011439188da808b0e5c1e5803d009e057c0778723119d00f601380e300a218b42db85df0b7610bc0af804f007a034c0858107072e13d41e58221019e03bc6318961109e25744a188890a4a019c06d80c5101a20644078659098e1d4c35e8bed15ea32040b280c7038e05ec1f980448443259c45c889511f61a3c643876e807b057c02780510c5a16ec2db8491092e00f42ef842f09060d1c10c839709ea0f2c1eb81270442253c4b388fb0d1e0f9463487610eca29fc53b86890cce15cc28b839c8443009c1e580e301de318c4b088ef109e25744a1852517720314406880f0cb2131c26484cb0ea62fb44b48a0d06420b841c683bf041a05ac1f88a251251068e02681638b06103a028c15f0032006c0088050809f1684222804f00cb0fe42dd404f834616c4027856b0cf608cc222804f0ad613bc0718dbd0a2e068c2d8822f0bbe057c1c98163044201943478667101a206453f8a170e8a0e4448583e50d0e102c31a83410602193a110c445009e15ac2778393055e0f44110416382be248c001816312e108ce30181a2809f111411981a30b62057c00c801b009e1fe40b1899507961f0c33d4233807600442b584ee83d72b7400c801b0022013a0b1c4450b420fe42da86050b420fe422285b50c06177c0f58159064e058a0f5c38503d508863e18221088a1f0c2778afd024a18b42dd867b00760f3c1394163888a0e1431085bb045e058c2778c13007604941394215860210a20f5c44503d6180c10a82330f860692119c67704430a3c6de4215888a07ac2ef8887113e377c44781a504ea09e20f5c5b50b7218b431781ab803633aa0d2c6210cf505b610a839882c70bcc4588019003600446a187e10f6e0dd4110415583d60f82081c1e50856058c0968ab8819f220403588ee81570dac20d409583fe02b2048c153073502061338cd2805f0c0417e839c804f025405580cf12c6271423d80cf12c602444e2868f010200bc013891509d211a421788911336179c25484a7163e14ac0814081819e258c048832106960202055c2f30155050610f866c819f00bc0138456812f0bcc33d4095938200bc048899b154a19b455089b90a2e05b44d64091805e26c4013891508e611c42368097012a024425584a9028205544b182331382033c4488523034a26b4682827d101a036c2ef85e116d6239a0d2c02f004e24541e581aa819f00bc25580cf051e266c4d684c70349033e0178027122a05544b183cb041e10742108333095612a421a80010aae1f0c06789ad015a146c0ef8b8f18f508ce4d8814102aa258c0178027122a0f2c1198891046a083c33880010c921082119c02f08e611c42368097012a024433685170412266c4d6826f02da235c67088e682ab0a040aa899a828311f44e289b10466258c347802f133626440a04233805e009c119891488fb27140178027122a000c4b18233879604d62c181d90269055601785e70a3e05540e6c80d048d0556255827d147608cc286402f938a266c01789150952129c0e6847f0bda11f44cd81cd08fe17b40aa447f8862270223ec68f12c6))))) (q (q (q (ReplayFast.packedGroup 6 0x188401e822f009e112413885b50bbe030c001868f0cc203bc40c89191b9a253a061c94312e2259c4868375164a02ee2928960802f005c006815f03d6030c4b883450286233c01e80bb1112013c4b3862102be07ac4b085f30a4a199440b8731101a29fc5198943045e05fc204842f0922034c13f8a4d0df5034e4b0895d01a60b4c181845308ba18d42338147076e24a41f880550962042c0e8868c8177013c4b389610be6149433288170e62206438f803d045e019c15d827f02fe102405d82d282870034027896712e218840af81eb12c214944a1803d045e098c1338377121a16d41ba849709222c943298abf07ee0b041ed843d03f2035a061c00d002e25c40278967128600f411780c3121a2bec502880f16a62582061c03d04da00340af81eb0c420bcc33d830107ae0cd42d984a3010a030c021c09f04b2193a00bc15f001a00f402780170286010c13380ef11b5050e0af80030d1e00f4027814304da03bc4a7899f11f617cc3b48c688287057c027804381de246200bc15f03d6120c01e804f0086000c347822f002e0dd41f28afb01de1cec505897f0ea629fc3b283bf07821a24343840b0aa2184c64b4027804e1092051c027014504ee013813a804b009c0124133804e2832094c0270321042e01381288207009c63f40cf804e0d7a066c027099d031e0138132816b009c52c40a5804e2a62011c0270045026e013878e80f7009c368406d804e1b32034c0270d91014601386b48087057c001868f007a08bc027801715f603bc502880f0cc2179c4cf401781de253a006c03d045e057c028807b0556003402180171a8622c44ca81ab15f617a4008801b00321cec5028a33101e139404d812f1841016607c822b01b501366d989d0808700f400b8019003601a4204401780da003603d82ab009e014401e822f02be0f441e781ab0906005c4ac89d1120a248c461837501fe0e3c39d87410ea6003449f83f1078226a40c68058801b013c0288017124625641ba803d045e0f4446189d101fe0e3c3a18b33079e01ec15581ab001a19dc310804d1352029444f8b5503ca0c04021840f051a0e32052c4050416023e04e83171442103a026c04f00a2005c491895906ea00f411783d11186274407f838f0e7609f403d82ab079e06ac33b808f135207d402689db187a083c2b98301081d023e0278051002e248c4ac8375007a08bc1e888c313a203fc1c7874114621d0c599807b113e03fc4d4843f0a4e019c4a6401780a2005c03d404d96ae0ff40264017804e00f415583cf0356023c48985f3009e246429283d1114e23a4421890f1216057c0068bb9101a203c40b875317da1cc405a8017121201941f8817f08120b2c0bd842f08a602da00bc03d05560f3c0d5808f045e242c027891911d20f4445389130a4a17cc5dc8819101a1d4c4078bed001a02d4063888304fa19dc31080a5044e005a063c0270e3e1af4421890f00ce03cc64081650576031c0bd812d04fe289c48440b5804e00f4117890b009e246448985251772203c5f688190e3e1af4421890f0cae0dec1c0838312121a6436d80b51106019c0798c81023a05a40b2834303ce04cc0a140b5804e244c02789190a4a2ee440c871f101a28ec13e85f31086188401e822f014a09fc11380b5056e01a41a185b508121b242e981cf0386013448d40a592260edc593812d08ba033448d408f87a2013c01e822f011e28144078aff0cee029407f8743148e033c5dc810306ea2522081c04f0cee033c310803d045e2c942ef85b5060210bc32983a308320ad44d080d7860e103a067c517190e149410a888e814b253c4cf8375014a2ee444a8517042902e6180838c811f0e241c8808386ea020a03dc051011e01b403d88e5004e00f41e788c9119a0dd4117804f11b60f4445180ff071e1d0c523873b0ea628cc46388d10cee120c310815f11aa14942aa80b90432033c59288cb0bce0fc425883bf06460a4c17086aa819f00f431080cf0bbe16d42488653082a07a2067c04f11b6235429288cd06ea00f41178b24819b34ac02140b9801a005e1398069006e0c04251400d801a005c139407b819a023a02cc02710ea264c1e083bf00ba062c0c782dd05c202e4506807b08720162066c6210c0a0dac3ed85b4811f188401e801900362fd403486050b6901b6310809680a3014401e826717ea0bcc6004051811e01b40288b6b0bbe0f2c01e825d04e208bc066863d0aba221c03380db103205fc38f8b1501ad0336028806d011e14940af8b6b0bbe0f2c01e822f019e040c085855d019a047439580da819b177c06688848217177c0668250820701b45b5810b00ce040a0aacc57098e31845d6410b80a201b4047852516d6177c08580db185e2062085c10316d5033e29285df02161bc4067413f84220c3a085c15f0bbe0f2c01e8067056219944068a330962042c081c3cb007a099c310804f02fe040c33d410b910a157412841038796055429e816c819f0d041e5803d02be033c06b855d0902094206bc5df079600f41338621009e035c3f0888502fe35c40b640d78a4a0f2c01e8621045e013c06d82bb103209fc35e80d704a20e643d783e101c6040a06bc3cb012e0062067c5250bbe0336032817e811f01b40288b6b079600f4136825d04ce08bc0af84c311ca24142ae889f011e24fc066830502fd) (ReplayFast.packedGroup 6 0x2b2045c0ef133d01be1fb82c71ac9003e14c8257045a069c197836105d5002e105800b029a0c840b7400b801601bc10e80a10435002e007800b028a01bc0da83b0801f05cc037821d014203640078253018e05941878b7903ee0804045400b82e601bc10e80a101b2002c0f38315006d002e005838502e601bc10e80a105ae03641a682fe801705cc05887e50796002a058c5170162035406c822f04ca09a401d891b123e07bc0968215122501be06c82c1032a0ebc0634037806e01ba0cac1cf053a118411581848163065455b8461044202c410285f5028a061411581cf076108ae19081b4839f073c06c4205832a2adc06c803b03de0524102422181b2089c57680a1043b0ff41dc40b1851e2adc230816f0162081605080ad05ae0ebc587419581b20b141668195043a081401d8037041e031c0c3830f02ca2de2102c0d9058a0b342fa8253164e083c063830f08de0c541038204843b05145ae8ac3076211840da8184832b03540fa819501b20b34107828f0162086e2c1820f018e05a4187416f958605ba0dbca2d036d08660e382fb0e7507be561846102f906de0db89a8838f0dd41c741b7836e053456181c708c20c840c241b781b208bc06a81ef025a05140db85170432276c6eb89e9042a0a3c4e84219846a06da10ac45516ce35842ca85e3181d06de105820f036d082e039830f057106de0f781b7061e082a0dbc18703de0524050814504160ebc16b81910c120c54130838d036e2eda105c1490142031a0f7cac308c2071c0c280d9036a0ec40e7c2c1018d06d6187836901b22b0c23081c702fa00ec0c8816516f20c2c0da8206838f03641618073061e0ec206cc0d90016071c14c81cf03de06140be820b06d6107c187832102ca37a45bc803503ee0f3c045420b8416036400581cf03de05f40c28b5f082a0c3c0da81650409082e0f780d90016073c0be818516be105418784f302ca2de401a834d040f022c0fbc49f01c907be0e380d900e60b1c23c41cf838e0a740e741c781b2002c0e380a1082a0ee20e7c149075e2c3c05640d9839e03620f3c30f018d035621380d4838f0b3c06c807308f106ee10681fd0159050e03584d30286135a0d5c2ef07b504ee10680ac822f06c410940e586020394207405585d20a3c08a8a65075607740dd404f809e21f409c8aff101a28cc02a88aa809f013c456868f15fe203440c8a3314fe285c1f48159106e22ac2588a9f0fe20ca40674107851e06aa027c1c7114e0e841e5820f0aba107421083410666013c1558aff101a2064407827d0e3e284c1de813b01c6045c08d87cf11722b54603851b098e0e5c45288bf18c208bc2f78b171732041a09dc39f12821002027c3cb0aba228c3d987cf1582045c0274107838e229c41b88af01c6045c08383a30f9e086460388bf057a110409d41c783ce228c57f88190e8a2034519837302b207bc201820f06d6071c21084b1079e09fc1c488a5045e09241688605117d07be57f8819142e203453f875306e620dc456868f07d222ac14a80cf153d079e0f384d302b219740f781f7001a011c45641f795fe20643a2803d182622fc4528249115507be17988b683cf22e401e8aff10321d1445f892501c60a3c22f41cf86ae11820e3c8cd110e250c455836b0401070e1e58942821f043c0918344837f20e40df41c1851e13aa0c8c36b0322106a0dfca810f9e09ac0f741519212245c4544133861e2e340a840eb853e2b8204dc61b0c3204ca014c5250bda10dc2d38da30b5e325432a8599005203ac26d86a90ab2156c04d4133847204ca019c28f006506ae3e18a648207092c6aa40b386ea203440c8753142e1d141df840b081a2bec55e80b3063a08740818029144500fe2f3824708aa00fa0d1c207015901160228966832f01144b383cb02e32fdc0b84045808a100c085815e808b01144e94191861e0844005418d831a063c099414787c60ffa060c319062203040eb814682ff0f4c1a9417b83fe084405640a38e6e1a12022c0030cba003402389cd0d1e21844bf894f10362fdc33d817b11720f641eb88fb1232092c05181970a2e0c04022417b80061974347894f07ca0034023881b09f61e343b08517060229fc60a839c82e3025c40d416d85e6206a0b4c315000101fe21882e500fd031e107841e80ff01fc1ee80c711720f4420d841d03ee0ad2063ca2d11b6031c4cf407f80fe28b446d4165862a0c7c23c407f912a01fc4cf8169154a27344a78165018e22e20b2c37500ce09140b2893506a623ec5948dbf0e761d043a98a31077e0bd44bd4169818e0f4445c40c7912a01fc5fd816900ce17ac03f897f08aa148455289cd048a165461c8391055a29cc21d8743050e0a0c0f680c712f101fe48c83cb0cd6267c30488db086201fc20d842105ca225409f8935185605a60a089c882cb0a241bd830515460e9a03fc94f0cd6180c4e6860911b6177c21889d306820d9415a88fb048205941f0807e82cb0d0417681d5076a01fe03f8934828f0cdc0564143807a011a085c2f303d5007604e801c81a70f240f883e081870f24377404f87960e7a01ecaa50019005e32e815f0006053a006c03d009e057c00680c3002e097412b825b01a6250c4b8896711de24344678b29140a203c1bc896081a7000c34780ef1232253c46d8d6911f5030e0af800d03d6)) (q (ReplayFast.packedGroup 6 0x24042f6866510321d1450d80e3038100de01885170a3e14ac47e88810f86208419684e9023603446068499092219ec1c6820f07b500ae1bf84dc803b00740158907006e0f741fd830f02f623b406a813311d2105408e403791ea007401b822f005600c407788ed079623a401d8063024504ce1f0802a807700743578030803b00740458030806f00ac01b83dd061e241c476803b082a105c08e8a7d11d1048e2f988c6823b00c400e802b06ea0f44452831501fe0e2c39d8a0514fe203c33285df0ca6194433c80158c6a0054207403b806e00ec09f802a807700ac1b78037803a00ec47480ef023a229407f8036823b0f440154037807623a447683750716281440780310cca177c01b88c7177223d208cc1d5015903be01580df883610740ff82b4807729f4015401d81be0ecc015801d11d20f2c47d801d11d20e641cb82270075037e00e88e901ab00ac1fd817b07960f8200ec8fb003a00ac18783fd07f61f0c0bd831501aa037c1c640d58f8605ec18a840e81a300c432e800c803b23ec01888f500c6231c01580d106820ad400e88810a562ee440c871f023a00f45c0401d805607ec147801c81a300c4463802b083e106c47681e507a20dd445280c9041e2202064c52b0485018e0158031001611bc440845911da2294031824e806f00ac20187eb006e0b42019c34b09d100ae477802b019223ea015c0330056220406888ed06ea00c43e1828f007a13ac48088f501c60572068c0ef11dd00ce477803119ae00ac47688ef006223c441f803301a20f9448340d18166198a019c0310a5623d2015c8f501a223ec47488ef0062241c4768bcb0d1e0f9401580d510aa04640198880823314ac3c6402b8ad600c401588810a561e3445288550242127433d410984ba32ba077c0310d1e241a06aca5100760e62015c031118e00ac47640d191de134c064c0ef120d022e29288f480ef04fc0f4403b9502048c3dc4031920a2f7410488fb043e034401880c911ea01dc463808b02b200f433a867312022f2c625849511d20e641cb8135007628bc20781f1024d03464828031019223d403b88c7011600f44808bcb012e0f2c4748c4b11f6033e104866c819324140188c3b11da2f7410488fb11ea022c01e8901090a2f2c2ca85e3012e35c41e588a511d203c45168b8106ea2b22060c03d12010096012878a815f07c417480a189d23034248838c81172414111888080ef101c482403191de000c483402b8556046c015839b11fa241c1f2868f11ea147c2f98297051e01cc40681e514fe061c34480310ae605a403b405384060a3c17483aa806f0a74026400591ca033c029808b014200dc14e804d113e001406a830e800b248c13f8875132627a40c883d1079e230c482895901e2092c0e3873b044a26a4078824b038e1d0450e8743000a1cec3a983750b2a178c0cf802d02121864246818d07860f0417c83dd1a6a06a204ac34b0a2501360688095083d00de050808b00a6033c47280af124600dc4e8804d076625641ba830f019227a44d485950bc610dc084890515920d341e78629045e0302084c24b159100de47280a1011600dc1d940d18422107a064c6050c4226bc3294037861e0ff40c882110f860f441e780c9059e0c541c680d1006e0d2c10340c98f8603241c6840f01bf0d2c2c140d99366333c27540d58c0a0c5406e8650815f239405083cb0321022e472836b0141000620780010f86152a029c8e50542033c1be805306c2022c4b882d705a2356c03a89af06c20644186865280a723941be82a100a610446b283f705a22b1c06f89470141014e48288e506fa0a840678053011625c41b582d11ab602bc35c845d089a09ea057c34b06fa0a841b5819116ba356c22c841710020edc0998423135e142c000405392460df4150889f10ea2744026806b12e20dac4ac89a905ae0b446ad845906ea149c1db8053045e01d41ee812d071e02bc4f8873b0e861d4c53f8b33148e0f041df8161038a0b74170807b0f9a1ffc31d868d02aa3162067c8e5036e02864b8808b800627c2039c769081901c60c7818b0149003e038800f029a0c84593829d054201cc05681e303ea2ed2039c073041a0612038cb57001d01be00783210016003c0a6839500de1fe4038818516ae0e1c0eb808a80df003c5ae82a103ea0c844fb400f801625a4432815913ba000c347806f0142246c06a89d708ba113400780ce81ab002c4b489dd000603542f689a081ab01bc005896913ba056400180a112361a3c43280cf8cc22544058c37507ca000c347880d10321d4c53f8a170d120a5406740a180de08c445d406f801625a44ee81590162246c037800b12d22bc408d80a08163002c4b489dd000603544eb845d089a003c05840d5801625a44ee8003134217b4058c9dd0d1e19844a8808190321d1450b880d0ea61a3c42d8081033a2af2050c0ef1391022e14e813a81030f94638406f8066011a007c00b0bbe179c2f08961134a003c03780810f6e0d3c1fb8149011607f40be408b8232022a040c5e700162584040808b811626aa040c5e70bc226940a285df00de0424147818280df003c005896100e21edc0408145122626ac037822f05860ec41ee808b021203840c4894906ea0f045dd8afa80df01c400787b71356002c4b0808b028a042407083b500e601bc0ed82d1053a) (ReplayFast.packedGroup 6 0x68439d81e503da01e400f88e7050e04d2066ca2d11c101de1fc8d7113e5017e32e806b029e22cc4ac83d10862215c03f80d1002e030c0a88a7d128e0f8403b805e818709042f28595051213941f8837b0e921d3409e8da50e0e0f3416f86c68157066c00b8223012501264eb8d1f1135009629084c70049009e07c8cf900920914013407986ea1d4c53086150655017e0618caa8073110407b8b70802f19b41048197046a00e400b813b031e05040b88105015601e409f889711ba10c4033805f035a1f4c0668c3b045e00d40a64079802e041409d818f00be1edc03c82f30021017e00b82350412030c02f8148820b04ec1cc40398cda005c0a08209046a00e449b892f027e251a01cc017027605041cc8105007105c6035814f02760e640a080ab007a275c47089a502c2033c0bc866c82c3083c0c3413f80d6053c0bc8171015704ec09f80ab02c210840bd817706760b3a0b8c74702920bcc5fa4149827601e40b88127029200620bcc007043e0aac01c813b072e08bc0c2819701c619ac2ef8431185624ec2ca8124825f04e454d4125886e072201cc13b031e04bc01c8125184d01ae32e80cf0cda08d40bc401d80d60072018c2ef00610656114801c832706fc00e417f82fe0072049c2ef0125064616c801c831f20e400e418d85de085a082c1050039062e3ec801c83132b3400e412f825e00720c3ccbf0039061637c801c83070bbc394407980f200720becc13003905ce177887882e31ed400e416f8e4e00720b4c309003905961aa801c82c30d7400e415d85de09da042c2ef010905561778370829b0c6400e41498c5600720a2c361003904fe12f801c82770f1c00e413588aa09f451d8c3d0cfa1732099c75300a9018603083c4824b0a940bd412386f60fbc1d38323077d04865fc8a0701b5003e494800f119d039e0738882823f21f409c88ba823b0f7c4ff40bf837602e2035c633079e0d941148c1280af0f5400e40079142015c44480bf023e01ac447811d1106221c1ba83d110fa10c43368517043e082444b889517f62a94003889a80d7228402b8889017e0474441806b023e221c44f8c13003a21fc5948a05101e1d0450e800d1136092c1ba85ef164a145c4478379112a13a40508c0d085e12640bd8419060227e41f1864e80d7228402b8889017e04744418c13003a003444d824b113e047c443837507a20dac44785ed164a145c292889509d626cc05e80a1024a05dc2ca817b04f601aa08fc0bf154d04761e58aa6817f0bcc3f040b18c4e07aa02bc7e10c4e221c05f8003007a226c3478057111e17b432f83e5101a29fc34386350d1215cc40c8a170fc21f0c180864f081e0d0459e40818006020405840bf80ae1f0c05f80030cba1a3c02b800d110e226c1f285e10142079403940a18a2e028208ac7c3021b2abc00e410993ae246c4ed8937172e2372083c7c31ad5028e051865e81f70bcc15f88b681df0dec1f883be81cf0344491852b1225034621880d1019e2462068c66b0c122324552891f01ce090406840e792262a9448f84370446220c293866b0c12232403385950bc630e422a81411235034611188831226149c335860911922a9448f828b01e611dc48d8c2b09fa2422066c3650039030603381ac816f0f2c107841c815f0f3c00e406397f21c3a004c51f0012093403140098a3e018c0048a3b0399002622a851f0bda002405b8731102e091a004c36308aa17b42ca85c7065208e428f866508aa147c2ca85ed101a203c40b827d14760ef439880090b8e169c2318ca10c360334094850d03a2140a052c4550a1a141426681370149022e0f5815e80cb065c48c40518b2a17b400480510e1a01ec3e680a50c322be411c829106c6172431b857c80bb17a40324055878201740c6403783f2068a018c031006e0f444b04037811600c402a811f021a00dc3db40318062022e4b383d102e1014e08a856d00a6080c147810703ba06e469240318ada00c41e8808b111204540e0408b803a00c41e8814f07a20f5c486894312e20d44006896c80d70a7c16740558ada069416a867a806f15b433d8627003500c600e80310ada08fa018c56d03e2069402a80311a86006c00c82e3002208244008465024227cc3f083511aed00c62b6867b09261274250840f021a07740de401d806e23ec018808b11ea01ac05788e90062007447580c1172e231c3f5803711f603442f68325114903565038b3e81a300c405788e9006e23ec03588ef007a08044808193110102be01b80af006223ec294806b11de0f2c01e890101a2185c47a8a2b056608bc4078a13141e039a068c097179502be01b888111f601ac47783cb0aba02bc0848901006229bc11788f50a4a17cc2428443164502be0358a7d11dd00de3e18036811b0d2c275406b80d60bcc5e5406b828623ec01bc03711e9011e035804680c7178469d89f8806f23b401880371102034448082b3101a28cc03188e9011a23f440c801d006623aa046c01d11d604e4641403380660d2c2758c0d011a12640af867b07e20e4c1424063806200dc4408901056620643a2880d14662fe44528063120e0074475837b00620fc434786b711de23f41a580ae80c700c401b8881003a23ac159837b101a28cc48383f10d6e23f41a580fa806f00dc474803b8236070201bc03700620074475865d001a))) (q (q (ReplayFast.packedGroup 6 0x251c4ca84b5024200f4683400b809e002c1e5867b012e0afc3e1801100322fd41b582e70732083c093400b809e057c00b800b09060bcc1808d71001a05f4004802f123e242c464836b0ca6193c489837d01ba096419e8595018e001c073802d0766012e421890f121219941f8837b101a1d4c07782e100a900be00b800b05e600340278d71001205f4180802f119a2e241ba8167002e0bcc00688e102fa02e4107800706a22352017c17d002e00341b586530c9e0df406e80c7000e018c502880f0cca093c28b8c87134a165412580bc80172fd44ca836b009e1b9400c80110036012c00580070026093c40c880f0e8a284c01783d11a862fe4004402f8dca19ec017855701f61f0c0b689f301e62da2005c0490016080440d8c210012014606a8b5280970dac02786e50036004400c8347085a10241be804b13e6194c3268c21062a0f8c0bd805900a2012440d84210a4a1cd40574059845e092c0be80af057e021c0a640518022006c00c8013000e0dcc39a80590322206a027c62718760fe400d801100320144009805d00be30c40278bf500d61cd43b6406b86fa0dac173817b042201d4075404f82be014400386270022006c00c801300ba017c61883f91876188430b82410e6a2654035804f17ed01ae00d80110f86116c1a581070dca34540718ce700ce04ba02fc6270022006c00c842d07f230ec310861700962fd40ae824114fa0f9c592876c80bb189c008801b0032014400983f91876185c69e822f049629f44ca40518c4e01245fb805100af14943724051841e189c008801b003210b40af8051132a02dc1e583e1084230c4321864706660dac6a18bf5054e017418940518c4e01245fb83f91876185c125804f94561b92024c7c3051e0b8a020c55701f605b402088b112b62652020c2f31a2900fe06889228007000c4b84033806600fc46680490cba010446d804f00a200344708ba90cca206450b8cd700ae1d9c43f40578f86046c27540518092010446d804f0cba00344708ba90cca206450b828f10fe335c3b3404f809e237428f88d4809f010446d87c308ea21fc29588d480930f5c004404189a60cfc01fc3cb119d00ee15a80c68067005c4724027886e0e3c56487430caa291c5e1402582be16842698047017616840af84d3008e0094502880f055100960af85a109a6011c0ac89610bda199421b85ed109e2574125880f102e284c1de8731166a03a45b885ab0202195c2cc86990d86009452b8de31252233c229804a804b17b439a4009915600f445f801711862bfc40c87450012100c0124009915a231400b88c30d1e012401d880d14fe1a2401988c5007e18e402b81e5115a00f445f8041002e230c024880f004e104c45c88b3077a203451d88af0ae6072c1d5840f06960a3c25b88bb10fa013c00484550aea07cc21982a300a100fe02b81e5115a00f445f88c5002e230c34780490066009c20988b9116600ec4068a7f0b2a1a2c01f857311760d2c1d5403b807622b202bc8ad007a22fc462801711861a3c01985e101da01ca024c01715fe230a020cc3b004e010442a84130cf501064538017118622b457f88af106e22ac024815e8067231400b88c3115a00cc4538aff115e20dc347804111550126347804181020f94059403b808222aa019c027117200cc42a8192806700cc45188ad115600ec020c3e5118900ee1a4801711862bfc40c8a1719ae102a019c8ad06fa22ac01988a908b20a8420881df028e0c0a019c0271172224c225803b002e230c1ef837b15fe203451983a91032009c45c8033023d009e01381431159009e01e8026805f181455f4027915622fc201801711862bfc40c8745004b03ec0be8249114e318c33d8627116d0076086815f021600740b08006803b009401e8115032e057c086801702b2042c00e88b11a8627cc00d8011003214a42f78665101a0104610817f0f5d009661d8057022a065c0a1815f021a009446781eb028a0652012c01d03122fd200fc4e91366113c180802f19ba0e3200bc66d004a01244978223086226ac00f806b029e145c104807f145a215c447865d11aa009c068801701862562024c01f004a10c42ca85a100d6053c32e866d145a033c10f88d500fe268426389590092017c45980ab01a2091410c405f83e20f4415f80df01ca1b92024c06b029e033c03f8025145a235433685171356088c447801f01e603e402f40258cda007c035814f0446082410f807f004a012403b8007086203cc51688dd11960af46248d2c80ef0124012806b029e082403f821f0a2e007c1118007086228b407984fd11b90126012806b029e082403f801f0446012400382ab0b42312c05580d08093007c2f8802500d6053c104807f043e088c0038431189603cc2ca80d1002e09040608125126d0096035814f041201fc012806b029e007c0248223000e10c462580d102a2005c12080c080930aac2d08223000e312c068801701a6024a012c431004a01ac0a7820900fe087c28b801f0446001c51688dd1146034c06880f909f90096035814f041201fc10f801f0446001c516883b11ba228c46582bf004a3004068401f954a19b44d2806b029e19742188077117e03342f582231136019c15589eb0a2e082410f807f13ae012407984c708aa02ac068895906ea307407a8bf3159e04dc2ab855b0ab2) (ReplayFast.packedGroup 6 0x2424084890d035e242a007c00102be0014058800b01160c04329837d002e000c3e1864f07c6003400383a5075a177c33d801d07ae00cc004801100260ecc00a8095111a003a00ac1d502a602340ab401383ae051a008c15f000a02c400587c30cf60f5c004800101160c04329837d0066007400b80030c9e0f8c0068007075a177c01e838d081e02841a580e50b0607841dd800f801e070c4b48929023a0dec0cc400f8d1e1dba006c28f017d002e0af8017000a000c01e8013000207ac08583010016065c0238943001a001c00786530c9e0df431a83ad07c6233c4b081bb0a4a103c0478573015a07841db8929023a2ee439b868c801f057c002803d002607ac085800b032e011c00680070cf60f5c0048943003a120c0008017001e233c0c6801107c60ccc198831b02be000c2f7884f12ba258421b852508ba2d5c4948237023a0dec5dc8b230c320062008c1bb011e0552007c3011b060db404284510945003633d83d7001200144a1801d060200f4000815f002e000c29480f312c2026421b801106fa194c00783f701ae0032008c18d1645003e21b800501320024079815f002e000c2948159109e257400e80010196084c05381d502aa1044155892905662c8c406824d047228cc3a9812302610036002896902be005c001852906020004006840f01ca15cc22c8929023a0dec5e2400d83ca0bb422c8929027204741bd8a9c80170014022800502be00f400b8003008e02ec002803d02be011c48681eb0602005c00180130002002c467837d02de004404c89608017001401e815f008e24340098017000617bc11d824500161ce459280150105000600b800d0001002e0af8013008e0044486400182be005c002800303ea01f40f5810b0c4e0c0433d833506b6002c022800f0042007c28b828f0036062c018868f161a203440c880f14fe285c3a283bd0002096401b864f01ca0d04164840b076605d2000c15f002e0014001868f0316189c33d8301014e0d642c1864f000218d40d9868709460f94217890b0206255200dc1f5000a057c0f5810b0c4e19ec00b800b008a003c0108301066a0d6c0d581450c9e096404f80a7003500861a5808d0a2602e40d8816b01b1003e002815f03d6189c00b800b008a0c0419a835b021619ec00e83d7001e193c12c809f014e006c23a834b0045006e002801f051e084c0b1400f859a0b240b9839b045a043a005c017000a057c0f5862706020cd41ad82ab021619ec001807d03ea134c023801312c2003c486801d07ae002c279801b1b0611442518085041a023a00dc0170a96008a005c62702be042c33d81c318c60f5c00e884f12ba005c001830112d2006c0118021081e0c1c28483f70c9e096406e833d077624a41bd800a8043057c085867b07ae0d9c04481d50041008e180862702be042c05c839d03b200861fb80430425006e4b4806f06420bc405c85131ae60242007c15f002e000c0088015001203fc292843700a2250c0908375000e17140074015857e062a008c02504960044003401392da011c4e64005802e00142ef801312e600541b58653060222c200ac01700260014472803d1b8e27a2009c03d0026001400a8cf711c1005600980050bde2ea2009c005002a189c00983f8802b0dac00285df0ca600f418089f3002717b4372400b8b2a2d4c0ad880d101e0934530802b14260ef4264809b0051001600b800b12e622c417980971ae200340be83cb001227a44ac803f04960dd4002820f017226a428b828f13a203fc0134005802e0bcc00689e9012e0f2c01f895906ea05f41258d710012120c43a899302be001c078838f0e761d0c3a087531666291c50e80150026274400d80390aaa015401183f107e60fd449f80691902001200dc01711b1004e04b89591ae200241e582f302fa005c00683010906100c4d480130a2e02e400f80d90832144c329864f03ea0e92009c03f000e03c41ba801303da150a009c017001a27a401f824b06ea03c41c78741143a00543a187310e7629fc13e875302be21d44c9802d07e20fcc1fa893f0252004c00289db00ce0d2c5ea40158b2e18642d44013805a0fcc036807b175a029441887ff0c761a4c342401181b603e439c400b8016013c0af80170022120c1798301012e35c4006817d079600240098007002a060c031873b0e82281451d8a7f1462203c03086650a2e148c29580b9073a26940bd8417083215cc010864f0c6a0f8c19e80a90d1a16541d9884707ea02d200ac15f000e005c00683cb02fa247c48580e70cca203453f801b07ba105420b80150c9d00b61df83c105ba01c200dc15f0cca206438f86bd0482006c02583b304fe0adc1a0864f067a013200dcc6b00b60d0469a4013802e0bcc006817d0602120c155815f041e02e4207851706420a3c2c180e503c20ed40848013123e243c421890b122601944848237086e131c1bd83f10c320314332801981fa04cc40640138306044459240118016013c00b801b00220064016800d02fa19ec4f983cb0482350c4ca8375164a004c0248057103500b6008801b00160aac00b802d005e0f2c006801d02ba0e5a017c20f0f8605b407d82bf0022006c00c842d002e265409580ff00820c844fb8181184204b40a58113007500b63e1816d01f60afc2ab80190022006c00580070026049c0798665101e)) (q (ReplayFast.packedGroup 3 0x3400780cb05da00041d983b5054a0462007c00d02be0014058800b0f86022c180803d00020e342078517051e0d2c2b9828d0b06001c07280a7013a07841da815f002e000c009864b06360df413f8155001e0434008401382be005c00186350c8a0b4c13f800f0d1e3294342401182ea1a3c5868bdf1256211c48480b3124d003e4b68961128625a44948099023a1f9a006c15f000a02c400587c30cf6022c180803d0002005c00186530c9e177c1be8635075a0e941f1800d000e003c010888d0cca203440c8a330e8a004420780e50ae60ecc051868f12da24344678a49125100461f18017006e004c00483b300c6) (q (ReplayFast.packedGroup 2 0x145c06581e5068219ec00b80030012084c05381d3003613bc0708447068e00740868145003e24344b088cf0222032200fc68f15c500760d5817302aa095414d822c8037139c2518169006a021200cc39d09d6076408b4013801e00340af80050162002c3e1867b007a0a3c02981bb09d6059408d81aa8023) (ReplayFast.packedGroup 1 0x57c00b800500060004058800b09a61f0c045867b060200341a0800f03ca032c0088013000e005400c85170012062c00f80308013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1856964 : (runProg 6 (evenMask 217) (s1856964,get4 s1856964 0) p1856964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h48 h58 h59 h92 h100 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1856964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,Z796,(R (R Z1605 u93 93) u127 127),Z2682⟩,⟨⟨Z267,Z3941,Z267,Z267⟩,Z919,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3221⟩,⟨⟨Z460,Z4011,Z460,Z460⟩,(R Z1101 u30 30),(R Z2193 u59 59),Z3471⟩,⟨⟨(R Z595 u92 92),Z4086,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1253 57),(R (R Z2432 u109 109) u127 127),Z3658⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z827 1),(R (R Z1658 u92 92) u128 128),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨(R u71 Z322 71),(R Z3959 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,Z952,(R u101 Z1941 101),Z3323⟩,⟨⟨Z485,Z4029,Z485,Z485⟩,(R u7 Z1139 7),Z2232,Z3517⟩,⟨⟨Z656,(R Z4106 u100 100),Z656,Z656⟩,Z1341,Z2541,Z3712⟩⟩,⟨⟨⟨Z88,Z3902,Z88,Z88⟩,Z877,Z1732,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u71 Z362 71),Z3975,(R u71 Z362 71),(R u71 Z362 71)⟩,Z997,Z2052,Z3351⟩,⟨⟨Z515,(R Z4049 u127 127),Z515,Z515⟩,Z1182,Z2262,Z3568⟩,⟨⟨Z704,Z4126,Z704,Z704⟩,(R (R Z1470 u30 30) u61 61),Z2601,Z3746⟩⟩,⟨⟨⟨Z158,Z3921,Z158,Z158⟩,Z902,Z1822,(R (R (R Z3074 u28 28) u58 58) u59 59)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3993,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1032,(R Z2142 u58 58),Z3430⟩,⟨⟨Z568,(R Z4067 u100 100),Z568,Z568⟩,(R u120 Z1221 120),Z2366,Z3614⟩,⟨⟨(R u71 Z749 71),(R Z4148 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1555,Z2649,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z800,(R (R Z1627 u28 28) u30 30),(R u120 Z2691 120)⟩,⟨⟨(R Z296 u69 69),Z3945,(R Z296 u69 69),(R Z296 u69 69)⟩,Z926,(R u37 Z1908 37),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z470,Z4017,Z470,Z470⟩,Z1116,Z2203,Z3488⟩,⟨⟨Z599,(R Z4090 u48 48),Z599,Z599⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2479,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z843 65),(R u37 (R u1 Z1678 1) 37),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R u71 Z331 71),Z3963,(R u71 Z331 71),(R u71 Z331 71)⟩,Z966,(R u37 (R u7 Z1971 7) 37),Z3327⟩,⟨⟨Z490,Z4035,Z490,Z490⟩,(R u7 Z1148 7),Z2239,Z3528⟩,⟨⟨(R Z673 u30 30),(R Z4111 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1364 u28 28) u59 59),(R Z2563 u58 58),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3906,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z881,Z1757,(R u120 Z2904 120)⟩,⟨⟨(R u71 Z367 71),Z3981,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1003,(R u57 Z2070 57),Z3384⟩,⟨⟨Z525,(R (R Z4053 u93 93) u100 100),Z525,Z525⟩,Z1193,(R Z2271 u100 100),Z3574⟩,⟨⟨(R u7 Z713 7),Z4132,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1538,(R Z2616 u59 59),Z3754⟩⟩,⟨⟨⟨Z162,(R Z3925 u48 48),Z162,Z162⟩,Z906,Z1843,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z446,Z3999,Z446,Z446⟩,Z1050,(R (R Z2164 u105 105) u122 122),Z3436⟩,⟨⟨(R Z572 u28 28),Z4071,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1225,(R u126 Z2371 126),Z3619⟩,⟨⟨Z761,Z4155,Z761,Z761⟩,Z1560,Z2656,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,Z804,(R Z1631 u28 28),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z306 7),Z3949,(R u7 Z306 7),(R u7 Z306 7)⟩,Z938,(R u101 Z1932 101),(R (R (R Z3288 u48 48) u56 56) u62 62)⟩,⟨⟨Z477,Z4021,Z477,Z477⟩,Z1124,(R (R Z2219 u105 105) u123 123),Z3505⟩,⟨⟨(R Z620 u5 5),Z4094,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2486 u128 128),Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3890,(R u65 Z64 65),(R u65 Z64 65)⟩,Z865,Z1723,Z2798⟩,⟨⟨(R u7 Z337 7),Z3967,(R u7 Z337 7),(R u7 Z337 7)⟩,Z976,(R u101 (R u71 Z1997 71) 101),Z3332⟩,⟨⟨Z496,Z4039,Z496,Z496⟩,(R u71 Z1161 71),(R Z2249 u48 48),Z3536⟩,⟨⟨Z690,Z4116,Z690,Z690⟩,(R (R Z1388 u89 89) u92 92),Z2580,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z887,(R Z1762 u100 100),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z386,Z3985,Z386,Z386⟩,(R Z1018 u92 92),Z2086,Z3390⟩,⟨⟨Z538,(R Z4057 u93 93),Z538,Z538⟩,(R Z1205 u56 56),(R u37 Z2291 37),Z3579⟩,⟨⟨(R u7 Z723 7),Z4137,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u126 Z1542 126),Z2627,Z3767⟩⟩,⟨⟨⟨Z181,Z3929,Z181,Z181⟩,Z910,(R u37 Z1879 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z452,Z4003,Z452,Z452⟩,Z1077,(R Z2169 u122 122),Z3445⟩,⟨⟨Z577,Z4076,Z577,Z577⟩,Z1229,(R Z2377 u109 109),Z3644⟩,⟨⟨Z772,(R Z4166 u127 127),Z772,Z772⟩,Z1566,Z2663,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,Z811,Z1646,Z2760⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3953 u48 48),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z945,(R u101 Z1937 101),Z3319⟩,⟨⟨Z481,Z4025,Z481,Z481⟩,Z1128,Z2225,Z3510⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z4102 u127 127),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u57 Z2497 57),Z3699⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,Z871,Z1727,Z2824⟩,⟨⟨(R u7 Z342 7),Z3971,(R u7 Z342 7),(R u7 Z342 7)⟩,Z993,Z2024,Z3337⟩,⟨⟨Z503,(R Z4043 u48 48),Z503,Z503⟩,(R u71 Z1171 71),Z2255,Z3550⟩,⟨⟨Z700,Z4120,Z700,Z700⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2591 u113 113) u122 122),Z3733⟩⟩,⟨⟨⟨Z154,(R Z3916 u100 100),Z154,Z154⟩,Z895,Z1788,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z398 1),Z3989,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1022 u92 92),Z2126,Z3422⟩,⟨⟨Z546,(R Z4062 u93 93),Z546,Z546⟩,(R u120 Z1215 120),Z2336,Z3594⟩,⟨⟨(R u71 Z740 71),Z4142,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u126 Z1546 126),(R Z2643 u113 113),Z3778⟩⟩,⟨⟨⟨Z247,(R Z3937 u127 127),Z247,Z247⟩,Z914,(R u37 Z1885 37),(R u126 Z3204 126)⟩,⟨⟨Z456,Z4007,Z456,Z456⟩,Z1086,Z2183,Z3455⟩,⟨⟨Z585,Z4082,Z585,Z585⟩,(R u57 Z1245 57),(R Z2404 u48 48),Z3652⟩,⟨Z788,Z1572,Z2675,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,Z797,Z1606,(R u120 Z2684 120)⟩,⟨⟨Z293,Z3942,Z293,Z293⟩,Z921,Z1905,Z3231⟩,⟨⟨Z462,Z4012,Z462,Z462⟩,(R Z1102 u30 30),(R Z2194 u59 59),Z3472⟩,⟨⟨(R Z596 u92 92),Z4087,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1254 57),(R (R Z2434 u109 109) u127 127),Z3660⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z830 1),(R u37 (R u1 Z1666 1) 37),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z327 71),Z3960,(R u71 Z327 71),(R u71 Z327 71)⟩,Z958,Z1957,Z3324⟩,⟨⟨Z486,Z4031,Z486,Z486⟩,(R u7 Z1141 7),Z2233,Z3519⟩,⟨⟨Z659,(R (R Z4107 u48 48) u100 100),Z659,Z659⟩,Z1355,Z2544,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z878,Z1735,(R u120 Z2889 120)⟩,⟨⟨(R u71 Z363 71),Z3977,(R u71 Z363 71),(R u71 Z363 71)⟩,Z999,(R u120 Z2053 120),Z3352⟩,⟨⟨Z519,(R Z4050 u93 93),Z519,Z519⟩,Z1183,Z2265,Z3569⟩,⟨⟨Z705,Z4127,Z705,Z705⟩,(R (R Z1472 u30 30) u61 61),Z2607,Z3749⟩⟩,⟨⟨⟨Z159,Z3922,Z159,Z159⟩,Z903,Z1839,(R (R (R Z3075 u28 28) u58 58) u59 59)⟩,⟨⟨Z440,Z3994,Z440,Z440⟩,Z1041,(R Z2143 u58 58),Z3432⟩,⟨⟨(R Z569 u28 28),Z4068,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1222,(R u126 Z2367 126),Z3615⟩,⟨⟨(R u71 Z751 71),(R Z4150 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1556,Z2650,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,Z801,(R (R Z1628 u28 28) u30 30),(R Z2697 u100 100)⟩,⟨⟨(R Z298 u69 69),Z3946,(R Z298 u69 69),(R Z298 u69 69)⟩,Z928,(R u37 Z1910 37),(R Z3235 u61 61)⟩,⟨⟨Z472,(R Z4018 u93 93),Z472,Z472⟩,Z1119,Z2214,Z3500⟩,⟨⟨Z602,Z4091,Z602,Z602⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2482 u128 128),Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),(R u120 Z2795 120)⟩,⟨⟨(R u71 Z332 71),(R Z3964 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,Z970,(R u37 (R u7 Z1973 7) 37),Z3328⟩,⟨⟨Z491,Z4036,Z491,Z491⟩,(R u7 Z1149 7),Z2243,Z3530⟩,⟨⟨(R Z675 u30 30),(R (R Z4113 u100 100) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1365 u28 28) u59 59),(R Z2565 u58 58),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3907 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z882,Z1758,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z368 71),Z3982,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1006,(R u57 Z2074 57),Z3385⟩,⟨⟨Z526,(R Z4054 u93 93),Z526,Z526⟩,Z1194,(R Z2273 u100 100),Z3575⟩,⟨⟨(R u7 Z714 7),(R Z4133 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u126 Z1539 126),(R Z2618 u59 59),Z3756⟩⟩,⟨⟨⟨Z163,(R Z3926 u48 48),Z163,Z163⟩,Z907,Z1844,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z447,Z4000,Z447,Z447⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2166 u105 105) u122 122),Z3437⟩,⟨⟨Z573,(R Z4072 u48 48),Z573,Z573⟩,(R u120 Z1226 120),(R u126 Z2372 126),Z3620⟩,⟨⟨Z764,(R Z4157 u127 127),Z764,Z764⟩,Z1562,Z2657,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,(R (R Z1632 u28 28) u30 30),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z314 7),Z3950,(R u7 Z314 7),(R u7 Z314 7)⟩,Z940,(R u101 Z1933 101),(R (R (R Z3290 u48 48) u56 56) u62 62)⟩,⟨⟨Z478,(R Z4022 u100 100),Z478,Z478⟩,Z1125,(R (R Z2220 u105 105) u123 123),Z3506⟩,⟨⟨(R Z621 u5 5),Z4097,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1331,(R Z2487 u128 128),Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,Z866,Z1724,(R u126 Z2799 126)⟩,⟨⟨(R u7 Z339 7),(R Z3968 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,Z982,(R u101 (R u71 Z1999 71) 101),Z3333⟩,⟨⟨Z497,Z4040,Z497,Z497⟩,(R u71 Z1163 71),Z2250,Z3545⟩,⟨⟨Z692,Z4117,Z692,Z692⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2583,Z3725⟩⟩,⟨⟨⟨Z141,Z3913,Z141,Z141⟩,Z891,Z1765,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z387,Z3986,Z387,Z387⟩,Z1019,Z2117,Z3394⟩,⟨⟨Z540,(R (R Z4058 u48 48) u93 93),Z540,Z540⟩,Z1210,(R u37 Z2294 37),Z3589⟩,⟨⟨(R u71 Z733 71),(R Z4139 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1543,Z2630,Z3769⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,Z911,(R u37 Z1880 37),(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨Z453,Z4004,Z453,Z453⟩,Z1079,Z2170,Z3446⟩,⟨⟨Z579,(R Z4078 u127 127),Z579,Z579⟩,(R u57 Z1239 57),Z2382,Z3645⟩,⟨Z775,Z1568,Z2667,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z814 1),(R (R Z1654 u92 92) u128 128),Z2772⟩,⟨⟨(R u71 Z319 71),Z3954,(R u71 Z319 71),(R u71 Z319 71)⟩,Z947,(R u101 Z1938 101),Z3320⟩,⟨⟨Z482,Z4026,Z482,Z482⟩,Z1129,Z2226,Z3512⟩,⟨⟨Z652,(R Z4103 u100 100),Z652,Z652⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u57 Z2499 57),Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3899,(R u65 Z69 65),(R u65 Z69 65)⟩,Z873,Z1728,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z343 7),Z3972,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z994 u28 28),(R (R Z2032 u48 48) u56 56),Z3338⟩,⟨⟨Z509,Z4044,Z509,Z509⟩,(R u71 Z1172 71),Z2256,Z3563⟩,⟨⟨Z701,Z4121,Z701,Z701⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2592 u113 113) u122 122),Z3739⟩⟩,⟨⟨⟨Z155,Z3918,Z155,Z155⟩,Z897,Z1791,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z401 1),Z3990,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1023,(R Z2138 u58 58),Z3424⟩,⟨⟨Z547,(R (R Z4064 u93 93) u127 127),Z547,Z547⟩,(R u120 Z1217 120),Z2347,Z3595⟩,⟨⟨(R u71 Z745 71),Z4144,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1547 u93 93),(R (R Z2644 u113 113) u123 123),Z3780⟩⟩,⟨⟨⟨Z261,(R Z3938 u127 127),Z261,Z261⟩,Z915,(R u37 (R Z1888 u5 5) 37),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨Z457,Z4008,Z457,Z457⟩,Z1089,Z2185,Z3456⟩,⟨⟨Z587,Z4083,Z587,Z587⟩,(R u57 Z1248 57),(R Z2406 u48 48),Z3653⟩,⟨Z790,Z1584,Z2677,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,Z798,Z1615,(R u120 Z2686 120)⟩,⟨⟨(R Z294 u69 69),Z3943,(R Z294 u69 69),(R Z294 u69 69)⟩,Z922,(R u37 Z1906 37),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z467,Z4014,Z467,Z467⟩,Z1113,(R Z2195 u59 59),Z3477⟩,⟨⟨(R Z597 u92 92),Z4088,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1288,Z2468,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,Z833,(R u37 (R u1 Z1672 1) 37),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z328 71),Z3961,(R u71 Z328 71),(R u71 Z328 71)⟩,Z961,Z1958,Z3325⟩,⟨⟨Z487,(R Z4033 u127 127),Z487,Z487⟩,(R u7 Z1145 7),Z2237,Z3524⟩,⟨⟨Z661,(R Z4108 u100 100),Z661,Z661⟩,Z1358,Z2551,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z879,Z1755,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z365 71),(R Z3979 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1000,(R u120 Z2057 120),Z3353⟩,⟨⟨Z522,(R Z4051 u93 93),Z522,Z522⟩,Z1184,Z2268,Z3570⟩,⟨⟨(R u7 Z707 7),(R Z4130 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1473 u61 61),Z2610,Z3752⟩⟩,⟨⟨⟨Z160,Z3923,Z160,Z160⟩,Z904,Z1841,(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨Z443,Z3996,Z443,Z443⟩,(R Z1046 u5 5),Z2154,Z3433⟩,⟨⟨(R Z570 u28 28),Z4069,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u120 Z1223 120),Z2368,Z3616⟩,⟨⟨Z758,(R (R Z4152 u48 48) u127 127),Z758,Z758⟩,Z1557,Z2651,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,Z802,(R (R Z1629 u28 28) u30 30),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z304 7),Z3947,(R u7 Z304 7),(R u7 Z304 7)⟩,Z932,(R u37 Z1911 37),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z473,Z4019,Z473,Z473⟩,Z1120,(R (R Z2217 u105 105) u123 123),Z3501⟩,⟨⟨Z605,Z4092,Z605,Z605⟩,(R (R Z1312 u28 28) u58 58),(R Z2484 u128 128),Z3668⟩⟩,⟨⟨⟨Z61,Z3887,Z61,Z61⟩,(R (R Z859 u89 89) u113 113),(R u101 (R u65 Z1698 65) 101),(R u126 Z2796 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3965,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z971,(R u37 (R u7 Z1974 7) 37),Z3330⟩,⟨⟨Z493,Z4037,Z493,Z493⟩,Z1151,(R Z2245 u48 48),Z3531⟩,⟨⟨(R Z677 u30 30),Z4114,(R Z677 u30 30),(R Z677 u30 30)⟩,(R (R Z1366 u28 28) u59 59),(R Z2566 u58 58),Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3908 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z883,(R Z1760 u100 100),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u71 Z369 71),(R Z3983 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1009,(R u57 Z2076 57),Z3386⟩,⟨⟨Z529,(R Z4055 u93 93),Z529,Z529⟩,Z1196,(R u37 Z2278 37),Z3577⟩,⟨⟨(R u7 Z716 7),Z4134,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1540,(R Z2619 u59 59),Z3757⟩⟩,⟨⟨⟨Z164,Z3927,Z164,Z164⟩,Z908,(R u37 Z1873 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z450,(R Z4001 u93 93),Z450,Z450⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2167 u105 105) u122 122),Z3439⟩,⟨⟨Z574,Z4073,Z574,Z574⟩,(R u120 Z1227 120),(R u126 Z2374 126),Z3632⟩,⟨⟨Z769,Z4159,Z769,Z769⟩,Z1563,Z2661,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,Z806,Z1634,(R u37 Z2719 37)⟩,⟨⟨(R u7 Z315 7),Z3951,(R u7 Z315 7),(R u7 Z315 7)⟩,Z943,(R u101 Z1934 101),Z3317⟩,⟨⟨Z479,Z4023,Z479,Z479⟩,Z1126,(R (R Z2222 u105 105) u123 123),Z3508⟩,⟨⟨(R Z625 u5 5),Z4098,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1335 u89 89) u92 92),(R u57 Z2490 57),Z3691⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3896,(R u65 Z66 65),(R u65 Z66 65)⟩,Z868,Z1725,Z2806⟩,⟨⟨(R u7 Z340 7),Z3969,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z991 u28 28),(R u101 (R u71 Z2000 71) 101),Z3334⟩,⟨⟨Z499,Z4041,Z499,Z499⟩,(R u71 Z1165 71),Z2252,Z3547⟩,⟨⟨Z695,(R Z4118 u48 48),Z695,Z695⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2588 u113 113) u122 122),Z3726⟩⟩,⟨⟨⟨Z152,Z3914,Z152,Z152⟩,Z892,Z1773,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z389 1),(R Z3987 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1020 u92 92),Z2119,Z3408⟩,⟨⟨Z541,(R Z4059 u93 93),Z541,Z541⟩,(R u120 Z1212 120),(R Z2299 u61 61),Z3591⟩,⟨⟨(R u71 Z736 71),(R Z4140 u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u126 Z1544 126),(R (R Z2641 u113 113) u123 123),Z3775⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3933,(R Z189 u100 100),(R Z189 u100 100)⟩,Z912,(R u37 Z1882 37),(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨Z454,(R Z4005 u100 100),Z454,Z454⟩,Z1080,Z2174,Z3452⟩,⟨⟨Z581,(R Z4079 u100 100),Z581,Z581⟩,(R u57 Z1242 57),Z2394,Z3647⟩,⟨(R Z780 u48 48),Z1569,(R Z2673 u56 56),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z817 1),(R (R Z1655 u92 92) u128 128),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R u71 Z320 71),Z3955,(R u71 Z320 71),(R u71 Z320 71)⟩,Z948,(R u101 Z1939 101),Z3321⟩,⟨⟨Z483,(R Z4027 u48 48),Z483,Z483⟩,(R u7 Z1132 7),Z2227,Z3514⟩,⟨⟨Z653,(R Z4104 u100 100),Z653,Z653⟩,(R (R Z1339 u89 89) u122 122),(R u57 Z2503 57),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3900,(R u65 Z70 65),(R u65 Z70 65)⟩,Z875,Z1729,(R Z2830 u56 56)⟩,⟨⟨(R u7 Z344 7),(R Z3973 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z995 u28 28),(R (R Z2035 u48 48) u56 56),Z3339⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,(R u71 Z1174 71),Z2259,Z3564⟩,⟨⟨Z702,Z4122,Z702,Z702⟩,Z1461,Z2594,Z3742⟩⟩,⟨⟨⟨Z156,Z3919,Z156,Z156⟩,Z899,(R Z1813 u100 100),Z3052⟩,⟨⟨Z410,Z3991,Z410,Z410⟩,Z1025,(R Z2140 u58 58),Z3425⟩,⟨⟨Z548,Z4065,Z548,Z548⟩,Z1219,(R (R Z2350 u48 48) u62 62),Z3596⟩,⟨⟨(R u71 Z746 71),(R Z4146 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1553,(R (R Z2646 u113 113) u123 123),Z3782⟩⟩,⟨⟨⟨Z262,Z3939,Z262,Z262⟩,Z916,(R u101 Z1889 101),Z3219⟩,⟨⟨Z458,Z4009,Z458,Z458⟩,(R Z1097 u30 30),Z2188,Z3458⟩,⟨⟨(R Z593 u92 92),Z4084,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1250 57),Z2408,Z3654⟩,⟨Z791,Z1585,(R u120 Z2678 120),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,Z799,Z1626,Z2688⟩,⟨⟨(R Z295 u69 69),(R Z3944 u93 93),(R Z295 u69 69),(R Z295 u69 69)⟩,Z924,(R u37 Z1907 37),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z469,(R Z4016 u127 127),Z469,Z469⟩,Z1115,Z2201,Z3479⟩,⟨⟨(R Z598 u92 92),(R Z4089 u48 48),(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1309 u28 28) u30 30),Z2470,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z840 65),(R u37 (R u1 Z1677 1) 37),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R u71 Z330 71),Z3962,(R u71 Z330 71),(R u71 Z330 71)⟩,Z964,(R u37 (R u7 Z1962 7) 37),Z3326⟩,⟨⟨Z488,(R Z4034 u93 93),Z488,Z488⟩,(R u7 Z1146 7),Z2238,Z3527⟩,⟨⟨Z665,(R Z4109 u100 100),Z665,Z665⟩,(R (R Z1363 u28 28) u59 59),(R Z2562 u58 58),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3905,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z880,Z1756,(R u120 Z2898 120)⟩,⟨⟨(R u71 Z366 71),Z3980,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1002,(R u57 Z2067 57),Z3382⟩,⟨⟨Z523,(R Z4052 u93 93),Z523,Z523⟩,Z1187,(R Z2270 u100 100),Z3572⟩,⟨⟨(R u7 Z710 7),(R Z4131 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1537,(R Z2615 u59 59),Z3753⟩⟩,⟨⟨⟨Z161,Z3924,Z161,Z161⟩,Z905,Z1842,(R (R Z3078 u28 28) u58 58)⟩,⟨⟨Z444,(R Z3998 u127 127),Z444,Z444⟩,(R Z1049 u5 5),Z2158,Z3434⟩,⟨⟨(R Z571 u28 28),Z4070,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u120 Z1224 120),(R u126 Z2369 126),Z3617⟩,⟨⟨Z759,Z4153,Z759,Z759⟩,Z1558,Z2655,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,Z803,(R Z1630 u30 30),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z305 7),(R Z3948 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,Z935,(R u37 Z1913 37),Z3271⟩,⟨⟨Z476,Z4020,Z476,Z476⟩,Z1123,(R Z2218 u105 105),Z3503⟩,⟨⟨Z609,Z4093,Z609,Z609⟩,(R (R Z1313 u30 30) u58 58),(R Z2485 u128 128),Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3888,(R u65 Z63 65),(R u65 Z63 65)⟩,Z864,Z1712,(R u126 Z2797 126)⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,Z973,(R u101 (R u71 Z1988 71) 101),Z3331⟩,⟨⟨Z494,(R Z4038 u100 100),Z494,Z494⟩,(R u71 Z1158 71),(R Z2248 u48 48),Z3534⟩,⟨⟨(R Z678 u30 30),Z4115,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1384,(R Z2567 u58 58),Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3909,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z884,(R Z1761 u100 100),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u71 Z370 71),Z3984,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1017 u92 92),(R u57 Z2080 57),Z3388⟩,⟨⟨Z535,(R Z4056 u93 93),Z535,Z535⟩,Z1199,(R u37 Z2285 37),Z3578⟩,⟨⟨(R u7 Z722 7),Z4135,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u126 Z1541 126),Z2626,Z3763⟩⟩,⟨⟨⟨Z179,Z3928,Z179,Z179⟩,Z909,(R u37 Z1874 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z451,Z4002,Z451,Z451⟩,Z1076,(R (R Z2168 u105 105) u122 122),Z3443⟩,⟨⟨Z576,Z4074,Z576,Z576⟩,(R u120 Z1228 120),(R u126 Z2375 126),Z3635⟩,⟨⟨Z770,(R Z4161 u127 127),Z770,Z770⟩,Z1564,Z2662,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,Z808,Z1635,Z2753⟩,⟨⟨(R u7 Z316 7),Z3952,(R u7 Z316 7),(R u7 Z316 7)⟩,Z944,(R u101 Z1936 101),Z3318⟩,⟨⟨Z480,Z4024,Z480,Z480⟩,Z1127,Z2223,Z3509⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z4101 u127 127),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u57 Z2493 57),Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3897,(R u65 Z67 65),(R u65 Z67 65)⟩,Z869,Z1726,Z2817⟩,⟨⟨(R u7 Z341 7),Z3970,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z992 u28 28),Z2011,Z3335⟩,⟨⟨Z500,Z4042,Z500,Z500⟩,(R u71 Z1169 71),Z2253,Z3548⟩,⟨⟨Z697,(R Z4119 u48 48),Z697,Z697⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2589 u113 113) u122 122),Z3727⟩⟩,⟨⟨⟨Z153,(R Z3915 u100 100),Z153,Z153⟩,Z894,Z1787,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z392 1),Z3988,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1021 u92 92),Z2122,Z3412⟩,⟨⟨Z544,(R Z4060 u93 93),Z544,Z544⟩,Z1213,Z2329,Z3593⟩,⟨⟨(R u71 Z739 71),Z4141,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u126 Z1545 126),(R (R Z2642 u113 113) u123 123),Z3776⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3934,(R Z190 u100 100),(R Z190 u100 100)⟩,Z913,(R u37 Z1883 37),(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨Z455,Z4006,Z455,Z455⟩,Z1083,Z2177,Z3454⟩,⟨⟨Z583,(R Z4080 u100 100),Z583,Z583⟩,(R u57 Z1244 57),Z2401,Z3651⟩,⟨Z787,Z1571,(R u120 Z2674 120),Z3821⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,(R u1 Z823 1),(R (R Z1657 u92 92) u128 128),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u71 Z321 71),Z3957,(R u71 Z321 71),(R u71 Z321 71)⟩,Z950,(R u101 Z1940 101),Z3322⟩,⟨⟨Z484,Z4028,Z484,Z484⟩,(R u7 Z1135 7),Z2231,Z3515⟩,⟨⟨Z654,(R Z4105 u100 100),Z654,Z654⟩,(R (R Z1340 u92 92) u122 122),Z2511,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,Z876,Z1730,(R u120 Z2839 120)⟩,⟨⟨Z360,Z3974,Z360,Z360⟩,(R Z996 u28 28),(R u120 Z2051 120),Z3341⟩,⟨⟨Z514,Z4047,Z514,Z514⟩,(R u71 Z1175 71),Z2261,Z3566⟩,⟨⟨Z703,Z4123,Z703,Z703⟩,(R (R Z1469 u30 30) u61 61),Z2598,Z3743⟩⟩,⟨⟨⟨Z157,Z3920,Z157,Z157⟩,Z901,(R Z1814 u100 100),(R (R Z3073 u58 58) u59 59)⟩,⟨⟨(R u65 Z415 65),(R Z3992 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1028,(R Z2141 u58 58),Z3427⟩,⟨⟨Z557,Z4066,Z557,Z557⟩,Z1220,(R (R Z2353 u48 48) u62 62),Z3613⟩,⟨⟨(R u71 Z748 71),(R Z4147 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1554,Z2647,Z3783⟩⟩,⟨⟨⟨Z264,Z3940,Z264,Z264⟩,Z917,(R u101 Z1890 101),Z3220⟩,⟨⟨Z459,(R Z4010 u48 48),Z459,Z459⟩,(R Z1098 u30 30),(R Z2191 u59 59),Z3469⟩,⟨⟨Z594,Z4085,Z594,Z594⟩,(R u57 Z1251 57),Z2415,Z3656⟩,⟨Z794,(R (R Z1603 u93 93) u127 127),(R u120 Z2680 120),Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1856964 ok1856964)
