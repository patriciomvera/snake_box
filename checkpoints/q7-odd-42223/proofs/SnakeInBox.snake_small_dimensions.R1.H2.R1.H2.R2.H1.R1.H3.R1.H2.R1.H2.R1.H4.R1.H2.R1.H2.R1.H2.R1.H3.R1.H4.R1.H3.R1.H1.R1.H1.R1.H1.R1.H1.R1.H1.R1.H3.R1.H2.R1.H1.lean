import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2474453 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139648446742556) (lf 155653) (lf 155653)) (lf 12282290339) (lf 15906480325) (lf 139104127393965)) (node (node (lf 1433735) (lf 138551351017536) (lf 1433735) (lf 1433735)) (lf 1450157) (lf 9076770979996205891734) (lf 17114833147)) (node (lf 84023517546408279781031942) (lf 8389042205) (lf 53332690001951) (lf 3211543)) (node (lf 14966841503) (lf 125908377215173) (lf 1892455) (lf 3187075))) (node (node (node (lf 2483200005) (lf 12214255668) (lf 2483200005) (lf 2483200005)) (lf 127554490237064) (lf 12396576851988690042896) (lf 16040960233)) (node (node (lf 14027071633) (lf 17047249022) (lf 14027071633) (lf 14027071633)) (lf 3959840787) (lf 1008925627771322520) (lf 139105000063196)) (node (lf 17593863946248) (lf 69823216705567) (lf 53332690051105) (lf 3326247)) (node (lf 106113677910169) (lf 8486466157489704943750) (lf 1908841) (lf 1105987))) (node (node (node (lf 581639) (lf 105565330604086) (lf 581639) (lf 581639)) (lf 8707655931444491223180) (lf 14430150867) (lf 1007715)) (node (node (lf 1220629) (lf 16913129596) (lf 1220629) (lf 1220629)) (lf 105015642841255) (lf 53332555767837) (lf 9408965512754617893054)) (node (lf 120407060603027) (lf 35738289045536) (lf 9445746396616225063072) (lf 3227973)) (node (lf 3422855203) (lf 128107668906181) (lf 7449976939) (lf 85772107743256))) (node (node (node (lf 13490069641) (lf 14362001466) (lf 13490069641) (lf 13490069641)) (lf 12819226791) (lf 119311307415701) (lf 1728691)) (node (node (lf 117108257235091) (lf 138553766936676) (lf 117108257235091) (lf 117108257235091)) (lf 4362559517) (lf 139103322218701) (lf 3260675)) (node (lf 4228128799) (lf 1728707) (lf 59930162520101) (lf 3227987)) (node (lf 55528894275589) (lf 1925327) (lf 13429788191944845393964) (lf 94568469331996)))) (node (node (node (node (lf 1106053) (lf 105564659515436) (lf 1106053) (lf 1106053)) (lf 15503646887) (lf 663631) (lf 69826438324271)) (node (node (lf 2214731785) (lf 1695939) (lf 2214731785) (lf 2214731785)) (lf 12953460881) (lf 119311441764553) (lf 17114816731)) (node (lf 118208171548823) (lf 11658900732827557789724) (lf 105785658223678075989245982) (lf 3195163)) (node (lf 53330676293663) (lf 125908377182341) (lf 61029808136231) (lf 10469212167))) (node (node (node (lf 11074084997) (lf 1597492) (lf 11074084997) (lf 11074084997)) (lf 10994736874783114616866) (lf 15101206729) (lf 17248936169)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 3557072917) (lf 14832853203) (lf 69827243663423)) (node (lf 88520954929289) (lf 96114251527134608856825886) (lf 53332488618016) (lf 3178801)) (node (lf 106113677893785) (lf 44535120453641) (lf 7047258185) (lf 1695879))) (node (node (node (lf 1630343) (lf 13893025846) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 14430134419) (lf 811059)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 135802505322647) (lf 51132995575837) (lf 17249067201)) (node (lf 2214830101) (lf 140750441922736) (lf 6778806307) (lf 3211591)) (node (lf 3615787041520735256611) (lf 8560226109437932765320) (lf 4501501009324950700074) (lf 105563317338136))) (node (node (node (lf 95118293082253) (lf 16912449594) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 990909030104334484) (lf 17114783927)) (node (lf 117108257235077) (lf 8389091381) (lf 121510330736797) (lf 3350935)) (node (lf 4228112407) (lf 55530505183301) (lf 486445941139456068) (lf 3244381)) (node (lf 15369281699) (lf 1053962173398220994) (lf 139104127639781) (lf 105563585773596)))) (node (node (node (node (lf 1204359) (lf 11543371820) (lf 1204359) (lf 1204359)) (lf 11208532105) (lf 1712335) (lf 16040943847)) (node (node (lf 5436088337) (lf 14362894422) (lf 5436088337) (lf 5436088337)) (lf 1466419) (lf 119311441666201) (lf 8389615725)) (node (lf 118209782145171) (lf 35738356211743) (lf 123710025162911) (lf 3178785)) (node (lf 35736342700049) (lf 1630279) (lf 495452590436827174) (lf 1105972))) (node (node (node (lf 13221601413) (lf 14227767348) (lf 13221601413) (lf 13221601413)) (lf 128654538801323) (lf 1728595) (lf 15906513073)) (node (node (lf 5570224147) (lf 139651399532616) (lf 5570224147) (lf 5570224147)) (lf 34638307680279) (lf 14967070875) (lf 69827176546366)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 123710025179345) (lf 3277117)) (node (lf 106113677861009) (lf 468418346611163144) (lf 15638257865) (lf 15033171975))) (node (node (node (lf 9739988966106397196292) (lf 138550679928886) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449468967) (lf 51132995510293) (lf 2023651)) (node (node (lf 46730922074117) (lf 139652204838996) (lf 46730922074117) (lf 46730922074117)) (lf 1107986125593821334) (lf 139103322218715) (lf 141304224555201)) (node (lf 720662262378037388) (lf 140750441808032) (lf 15369789603) (lf 3162443)) (node (lf 11476983971) (lf 647245) (lf 9224444023324234498218) (lf 10201194520))) (node (node (node (lf 918828892453707908) (lf 109964048269376) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702701) (lf 47834326425623) (lf 2056315)) (node (lf 1237015) (lf 4362510381) (lf 8265136760400524181660) (lf 3162383)) (node (lf 10805829783) (lf 55531042086981) (lf 486445941139210276) (lf 3244397)) (node (lf 15369281669) (lf 7315529805) (lf 15906676941) (lf 10469629980)))) (node (node (node (node (lf 873787397950718084) (lf 125355869110316) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637815461) (lf 1712209) (lf 17114718383)) (node (node (lf 10805715081) (lf 15302418532) (lf 10805715081) (lf 10805715081)) (lf 3557187603) (lf 123709622395033) (lf 141304224768237)) (node (lf 7896026205551422750854) (lf 34638576148527) (lf 8265145767599913156766) (lf 3326245)) (node (lf 87045020344130017658339344) (lf 98531217821735768159698950) (lf 8781695141208057757862) (lf 1105978))) (node (node (node (lf 1105927) (lf 15435874356) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 6107619411) (lf 1071986469257216176)) (node (node (lf 14161191059) (lf 15033172047) (lf 14161191059) (lf 14161191059)) (lf 34088551858198) (lf 68725987057755) (lf 9445881521099734106302)) (node (lf 972865490711117960) (lf 1144019871287591070) (lf 9445746397716005191888) (lf 3326271)) (node (lf 8265006124671624773776) (lf 119311039013063) (lf 1908965) (lf 15436144742))) (node (node (node (lf 110511187370117) (lf 13422362682) (lf 110511187370117) (lf 110511187370117)) (lf 16040468655) (lf 414377900465750036) (lf 2056403)) (node (node (lf 46732801122309) (lf 125359358771296) (lf 46732801122309) (lf 46732801122309)) (lf 8254873627) (lf 139103053766813) (lf 3187075)) (node (lf 990878240020267148) (lf 680003) (lf 8634112179769926238370) (lf 3293515)) (node (lf 55528357404707) (lf 1679555) (lf 68726792429645) (lf 123155503644696))) (node (node (node (lf 1187975) (lf 117660629778496) (lf 1187975) (lf 1187975)) (lf 1450159) (lf 51682885550102) (lf 8389615675)) (node (lf 47832446984211) (lf 8389140525) (lf 1826911) (lf 3293455)) (node (lf 12819095707) (lf 97926681115943859833552900) (lf 8707908163813707907236) (lf 3285391)) (node (lf 56628540137507) (lf 14027432133) (lf 15906480301) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 11543150636) (lf 286725) (lf 286725)) (lf 15503515811) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 1433759) (lf 139650862661696) (lf 1433759) (lf 1433759)) (lf 106114751766673) (lf 9076798002144061472918) (lf 16980599019)) (node (lf 100615582834835) (lf 8388976669) (lf 69825498701855) (lf 3227927)) (node (lf 1318945) (lf 117111478853765) (lf 61029942616135) (lf 3219847))) (node (node (node (lf 4630683653) (lf 475188) (lf 4630683653) (lf 4630683653)) (lf 127555161342088) (lf 14027432137) (lf 17248936173)) (node (node (lf 14027202705) (lf 13422420040) (lf 14027202705) (lf 14027202705)) (lf 12282388643) (lf 6241869907) (lf 140754468831452)) (node (lf 17593863929864) (lf 69823216672815) (lf 53332622934096) (lf 3195179)) (node (lf 123705863954585) (lf 1646665) (lf 7047274597) (lf 1597575))) (node (node (node (lf 1122439) (lf 12214362166) (lf 1122439) (lf 1122439)) (lf 1062946280693907596) (lf 14698586323) (lf 1007699)) (node (node (lf 29138736029715) (lf 17046683727) (lf 29138736029715) (lf 29138736029715)) (lf 105015642841239) (lf 68725987057741) (lf 17249067261)) (node (lf 119857371906203) (lf 141300197744817) (lf 1859683) (lf 3260741)) (node (lf 6644080675) (lf 119310502109321) (lf 7449960547) (lf 10200973336))) (node (node (node (lf 13490135177) (lf 15033172026) (lf 13490135177) (lf 13490135177)) (lf 16040452263) (lf 990910679573217476) (lf 1126035161941164210)) (node (node (lf 117108525670547) (lf 139653278580836) (lf 117108525670547) (lf 117108525670547)) (lf 8389140539) (lf 123709890863261) (lf 3285391)) (node (lf 6375612447) (lf 1859779) (lf 55531981545509) (lf 3277139)) (node (lf 10773132750418740527108) (lf 1794243) (lf 15906726117) (lf 10469408796)))) (node (node (node (node (lf 1204357) (lf 11543273516) (lf 1204357) (lf 1204357)) (lf 127005875298467) (lf 647239) (lf 69826438291503)) (node (node (lf 3288473609) (lf 14227767363) (lf 3288473609) (lf 3288473609)) (lf 1581233) (lf 119311441764505) (lf 1144052860663447770)) (node (lf 118209782161559) (lf 1564735) (lf 123710025195735) (lf 3244315)) (node (lf 53328528777241) (lf 7822338331541218279556) (lf 495453140528414790) (lf 10470088732))) (node (node (node (lf 13221568645) (lf 13422362676) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609451) (lf 14027399313) (lf 17248936145)) (node (node (lf 3422724115) (lf 125357748158536) (lf 3422724115) (lf 3422724115)) (lf 29140413874196) (lf 14832853147) (lf 69827243532351)) (node (lf 119307817394327) (lf 106115691372719) (lf 123710025212121) (lf 3326257)) (node (lf 123705863938201) (lf 44535120437257) (lf 15638257893) (lf 14227767303))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 1744981) (lf 679987)) (node (node (lf 29139004497941) (lf 125358553464916) (lf 29139004497941) (lf 29139004497941)) (lf 855784546461073558) (lf 68725718556701) (lf 141304358772929)) (node (lf 6241394717) (lf 140750441922720) (lf 6913024035) (lf 3227975)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 16040960235) (lf 10201096216))) (node (node (node (lf 95118293049477) (lf 17046683706) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622125) (lf 990910679573102740) (lf 16577781975)) (node (lf 117108525670533) (lf 3959791645) (lf 139103053717661) (lf 3178761)) (node (lf 6375596055) (lf 55531042054213) (lf 486445941139456036) (lf 3162463)) (node (lf 125905692565667) (lf 1679437) (lf 130307900350637) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 13892943916) (lf 1335431) (lf 1335431)) (lf 15637733541) (lf 1695943) (lf 17114718443)) (node (node (lf 5436219409) (lf 15033172035) (lf 5436219409) (lf 5436219409)) (lf 3691421747) (lf 123709622493385) (lf 8389615709)) (node (lf 118209782210711) (lf 69823350956087) (lf 140202833862815) (lf 3178789)) (node (lf 53328528744465) (lf 56630687899719) (lf 131407143297191) (lf 12214255623))) (node (node (node (lf 11074183301) (lf 14362001460) (lf 11074183301) (lf 11074183301)) (lf 128654538793122) (lf 5839167571) (lf 17248886993)) (node (node (lf 3025491222364862709779) (lf 14227767375) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 30239992635415) (lf 9224371956933029675162) (lf 69827176415294)) (node (lf 972865490711134356) (lf 140200686117023) (lf 141302345474265) (lf 3326269)) (node (lf 123705863905425) (lf 468418346611146760) (lf 1908967) (lf 15033491552))) (node (node (node (lf 9740205138888510980100) (lf 12885426234) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449600047) (lf 50583239802948) (lf 2023635)) (node (node (lf 46732801155093) (lf 125358687682646) (lf 46732801155093) (lf 46732801155093)) (lf 1107989974220062870) (lf 123709890977949) (lf 17248821441)) (node (lf 8117288054694580748428) (lf 1597507) (lf 15772475619) (lf 3195211)) (node (lf 12013887651) (lf 876635) (lf 1941613) (lf 13892780056))) (node (node (node (lf 253969) (lf 12885549120) (lf 253969) (lf 253969)) (lf 106114751783085) (lf 51682885648454) (lf 8523849851)) (node (lf 30238247673875) (lf 4362510365) (lf 9298167940976811344028) (lf 3211535)) (node (lf 12819112095) (lf 55531042021381) (lf 130307497435301) (lf 3309933)) (node (lf 1026915284114751620) (lf 6241755205) (lf 15906676909) (lf 13892812828)))) (node (node (node (node (lf 1409359877) (lf 126455380754476) (lf 1409359877) (lf 1409359877)) (lf 96768164659336) (lf 53331750395977) (lf 140203773485287)) (node (node (lf 11879456905) (lf 15436636262) (lf 11879456905) (lf 11879456905)) (lf 3959873587) (lf 1008925627905638600) (lf 1153060609606910172)) (node (lf 1253401) (lf 34638576148511) (lf 9371954918371161129118) (lf 3211559)) (node (lf 87046201075363972919820304) (lf 127008023060679) (lf 9076843046387410583718) (lf 12885426183))) (node (node (node (lf 73735) (lf 16912449588) (lf 73735) (lf 73735)) (lf 7315267629) (lf 5839151123) (lf 1153052362329948336)) (node (node (lf 10403111059) (lf 15301640271) (lf 10403111059) (lf 10403111059)) (lf 30239925518358) (lf 51133398294557) (lf 9445881521099733975230)) (node (lf 10404368998033204142098) (lf 1144019320927797406) (lf 9445746397716005191840) (lf 3350935)) (node (lf 8265006124671624741008) (lf 114912455614601) (lf 15638241481) (lf 16912449543))) (node (node (node (lf 13490004101) (lf 647226) (lf 13490004101) (lf 13490004101)) (lf 11745452199) (lf 50583239688212) (lf 2056371)) (node (node (lf 83417800140907063963435012) (lf 138553498501216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4501284809600976371738) (lf 123709890928845) (lf 3195139)) (node (lf 990879889489035404) (lf 811075) (lf 1876069) (lf 3342667)) (node (lf 55528894275619) (lf 1794253) (lf 68726792429613) (lf 126454038577176))) (node (node (node (lf 1302673) (lf 123158187999296) (lf 1302673) (lf 1302673)) (lf 12953460911) (lf 9076798002144061571270) (lf 8523833451)) (node (lf 47832447049751) (lf 8389140509) (lf 53332690034775) (lf 3326223)) (node (lf 14966579355) (lf 117111747322053) (lf 1044961022799544484) (lf 3309935)) (node (lf 56628540203047) (lf 14832771277) (lf 139104127590605) (lf 125354795368476))))) (node (node (node (node (node (lf 286739) (lf 100067101294636) (lf 286739) (lf 286739)) (lf 12282355879) (lf 15906611405) (lf 1957999)) (node (node (lf 927837191354318982) (lf 13423370312) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460909) (lf 9076798001593970114710) (lf 16980599003)) (node (lf 118207768879251) (lf 11658630516849915559964) (lf 69825364451415) (lf 3277079)) (node (lf 35736342749209) (lf 125907571875973) (lf 57731273252903) (lf 10200743943))) (node (node (node (lf 4630814725) (lf 12885426228) (lf 4630814725) (lf 4630814725)) (lf 127555161325704) (lf 15101206733) (lf 16040960209)) (node (node (lf 7674638256168252833928) (lf 116561655005256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 6376087579) (lf 2089087)) (node (lf 84122774184073) (lf 69823216672799) (lf 53332622934048) (lf 3309867)) (node (lf 123708011454623) (lf 44535120453701) (lf 57731273498697) (lf 13422878792))) (node (node (node (lf 1237127) (lf 13087719478) (lf 1237127) (lf 1237127)) (lf 1062946280693858444) (lf 14295916691) (lf 1007667)) (node (node (lf 46730922074131) (lf 17047347326) (lf 46730922074131) (lf 46730922074131)) (lf 105015642742935) (lf 68725987057693) (lf 141304359002305)) (node (lf 119857371898002) (lf 141300197744801) (lf 6913040483) (lf 3342661)) (node (lf 2886000675) (lf 8560262142083443769540) (lf 8255299691) (lf 100065759117336))) (node (node (node (lf 7379382255801213173892) (lf 15301640250) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 990910679573217428) (lf 17114783975)) (node (node (lf 86321931657349) (lf 138553901154406) (lf 86321931657349) (lf 86321931657349)) (lf 3959857197) (lf 139103322218653) (lf 3293443)) (node (lf 2080595991) (lf 1613893) (lf 59930430971941) (lf 3342675)) (node (lf 10773348923200854310916) (lf 1925315) (lf 16980484331) (lf 100066027552796)))) (node (node (node (node (lf 1335429) (lf 13087637548) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 778319) (lf 13503516619794991923246)) (node (node (lf 5435957257) (lf 14228676692) (lf 5435957257) (lf 5435957257)) (lf 1450129) (lf 123709622509769) (lf 2072701)) (node (lf 100615985488019) (lf 35738356244535) (lf 140202833862875) (lf 3277083)) (node (lf 53328528777233) (lf 8412634141899923931268) (lf 495453140528414758) (lf 11543830572))) (node (node (node (lf 10000375941) (lf 647220) (lf 10000375941) (lf 10000375941)) (lf 96218878664867) (lf 15101206673) (lf 17248919785)) (node (node (lf 5570207763) (lf 126457259802696) (lf 5570207763) (lf 5570207763)) (lf 1499191) (lf 14967070931) (lf 69826438225983)) (node (lf 119307280507017) (lf 106115691372703) (lf 123710025212113) (lf 3195197)) (node (lf 106113677893777) (lf 468418346611163204) (lf 128108608659657) (lf 14228185172))) (node (node (node (lf 40133852209157) (lf 123157516910646) (lf 40133852209157) (lf 40133852209157)) (lf 7449468971) (lf 51132995624981) (lf 67076786634802)) (node (node (lf 46731190542357) (lf 126458065109076) (lf 46731190542357) (lf 46731190542357)) (lf 1107989974220161190) (lf 105181121517887267174711324) (lf 17249050849)) (node (lf 6241361941) (lf 1153027620231053472) (lf 15504023779) (lf 3260743)) (node (lf 11476967587) (lf 8560262142083443769480) (lf 16846266603) (lf 13087473688))) (node (node (node (lf 112711552966797) (lf 12885450816) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605713) (lf 1761367) (lf 16577781943)) (node (lf 702645114753925252) (lf 8389091373) (lf 139103053652125) (lf 3211529)) (node (lf 3468267126628559306774) (lf 46734143692805) (lf 468429893160960036) (lf 3318163)) (node (lf 11611185285) (lf 5436448837) (lf 139104127639725) (lf 13087506460)))) (node (node (node (node (lf 1597587) (lf 117659287601196) (lf 1597587) (lf 1597587)) (lf 11879637129) (lf 1827023) (lf 17114718439)) (node (node (lf 10805715085) (lf 15033983072) (lf 10805715085) (lf 10805715085)) (lf 3959857203) (lf 123709622493337) (lf 8389501021)) (node (lf 6715326495144419672198) (lf 69823350956079) (lf 140202699612375) (lf 3260709)) (node (lf 53330676293657) (lf 98530627489893313900199942) (lf 9076870068535266394310) (lf 12214919222))) (node (node (node (lf 13221666949) (lf 15033172020) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 6107603027) (lf 1153052362330144976)) (node (node (lf 10134659219) (lf 14228774996) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 1810525) (lf 69826371108926)) (node (lf 972861642219094152) (lf 140200551833775) (lf 141302345441489) (lf 3244351)) (node (lf 123708011454617) (lf 114912455614661) (lf 15638257865) (lf 15301640199))) (node (node (node (lf 9731907717) (lf 548922) (lf 9731907717) (lf 9731907717)) (lf 11879702699) (lf 50583239802900) (lf 2023603)) (node (node (lf 46731190509573) (lf 126458199326806) (lf 46731190509573) (lf 46731190509573)) (lf 4228341803) (lf 139103053766869) (lf 1157564759124213952)) (node (lf 990879889489084564) (lf 565315) (lf 15504007331) (lf 3244363)) (node (lf 8338730055520019054755) (lf 12175328519692063703106) (lf 68726792478821) (lf 116558433779736))) (node (node (node (lf 385055) (lf 13893107776) (lf 385055) (lf 385055)) (lf 11879702701) (lf 51682885648406) (lf 8389615723)) (node (lf 30238650343447) (lf 8389140533) (lf 9298154428528259072156) (lf 3244303)) (node (lf 14966595743) (lf 97926090784102505085681668) (lf 1062977070778040516) (lf 3211631)) (node (lf 1368103) (lf 7315497029) (lf 16980484301) (lf 116558702215196)))) (node (node (node (node (lf 2483101701) (lf 138550008840236) (lf 2483101701) (lf 2483101701)) (lf 127555161342116) (lf 53331750395921) (lf 140203773452463)) (node (node (lf 14026940553) (lf 16912449603) (lf 14026940553) (lf 14026940553)) (lf 3691405347) (lf 1008925627905638552) (lf 140754468946156)) (node (lf 17593863946260) (lf 69823216705591) (lf 9371950412022486253726) (lf 3227943)) (node (lf 88521357631641) (lf 7896134315035445444742) (lf 9076870068535266164902) (lf 12886007872))) (node (node (node (lf 188423) (lf 17046683700) (lf 188423) (lf 188423)) (lf 130303739125925) (lf 6107586579) (lf 1153052362061512880)) (node (node (lf 12013756563) (lf 15302516836) (lf 12013756563) (lf 12013756563)) (lf 34088551759894) (lf 53332555767885) (lf 9445881521099197104318)) (node (lf 10404369013426501156891) (lf 1581121) (lf 9445746397716005126304) (lf 3178821)) (node (lf 1335331) (lf 128107668906183) (lf 1908937) (lf 16912539772))) (node (node (node (lf 10268844169) (lf 1695802) (lf 10268844169) (lf 10268844169)) (lf 12819226795) (lf 119311307530437) (lf 1859795)) (node (node (lf 83418980840616371454885892) (lf 139653010145376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4362559541) (lf 139103322218709) (lf 3227907)) (node (lf 2214846491) (lf 1614019) (lf 57731139264549) (lf 3178833)) (node (lf 55528894341157) (lf 1925325) (lf 59930162339885) (lf 138548666662936))) (node (node (node (lf 1433745) (lf 125357211287616) (lf 1433745) (lf 1433745)) (lf 12953460909) (lf 8191327264458147414166) (lf 8523833435)) (node (lf 84022336846697872777953286) (lf 3557138461) (lf 69825498701915) (lf 3195157)) (node (lf 12819095703) (lf 125907840344261) (lf 1062975421309026468) (lf 3342703)) (node (lf 10846928735012479320070) (lf 15906513101) (lf 139104127590573) (lf 126454307012636))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543199788) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503581351) (lf 14832738445) (lf 69826438324327)) (node (node (lf 1187857) (lf 1597519) (lf 1187857) (lf 1187857)) (lf 11879686289) (lf 123709622509781) (lf 17114816747)) (node (lf 100615985504407) (lf 11658900736126495326236) (lf 69825364418591) (lf 3326231)) (node (lf 53328528793625) (lf 125908377247941) (lf 61029808365639) (lf 10201653272))) (node (node (node (lf 10000343173) (lf 548916) (lf 10000343173) (lf 10000343173)) (lf 1400875) (lf 14027432081) (lf 16040960177)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 3557187621) (lf 14967087323) (lf 69827243663455)) (node (lf 119307280507029) (lf 96111964126363120197550110) (lf 53332622835744) (lf 3326251)) (node (lf 88521223381137) (lf 40136939708425) (lf 7047274569) (lf 1105999))) (node (node (node (lf 1368199) (lf 109963377180726) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 14698602707) (lf 811091)) (node (node (lf 46731190509587) (lf 117661971955796) (lf 46731190509587) (lf 46731190509587)) (lf 135802505322663) (lf 68725718556749) (lf 17249067233)) (node (lf 1286173) (lf 106115624206496) (lf 7181475939) (lf 3162439)) (node (lf 6644097059) (lf 7969930299079227113608) (lf 7449960491) (lf 10201022488))) (node (node (node (lf 95117487743109) (lf 15435874362) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715651750) (lf 972894631594852500) (lf 17114783959)) (node (node (lf 117108525703317) (lf 139654889193596) (lf 117108525703317) (lf 117108525703317)) (lf 3959857181) (lf 139103053717709) (lf 3326211)) (node (lf 6375596059) (lf 46734412161093) (lf 59930162274341) (lf 3178845)) (node (lf 11611185315) (lf 1925339) (lf 15906726061) (lf 10469457948)))) (node (node (node (node (lf 1597573) (lf 109962706092076) (lf 1597573) (lf 1597573)) (lf 11879637157) (lf 909391) (lf 13503584176538449985582)) (node (node (lf 3288604689) (lf 14362001475) (lf 3288604689) (lf 3288604689)) (lf 12953460881) (lf 123709622509721) (lf 68727732019293)) (node (lf 118208171532435) (lf 69823350956091) (lf 140202833862871) (lf 3326235)) (node (lf 53330676293661) (lf 8412670172895966150788) (lf 468430992672604198) (lf 425991))) (node (node (node (lf 11074117765) (lf 1695796) (lf 11074117765) (lf 11074117765)) (lf 129204227498147) (lf 8265082710607389065360) (lf 17248919761)) (node (node (lf 1812127763) (lf 138551887888456) (lf 1812127763) (lf 1812127763)) (lf 34638307680295) (lf 16846151899) (lf 69827176546398)) (node (lf 720660063086346376) (lf 140200686117047) (lf 123710025212065) (lf 3244349)) (node (lf 123708011454621) (lf 468414498119122952) (lf 15638257893) (lf 14362402902))) (node (node (node (lf 40133852274697) (lf 125356540198966) (lf 40133852274697) (lf 40133852274697)) (lf 4228243495) (lf 46734814781461) (lf 2056439)) (node (node (lf 29138736029701) (lf 138552693194836) (lf 29138736029701) (lf 29138736029701)) (lf 1107989974220161174) (lf 123709890978005) (lf 17249050817)) (node (lf 121506572181645) (lf 1153027620231053472) (lf 15772459235) (lf 3342663)) (node (lf 12013838499) (lf 8560262142083443753096) (lf 16040943787) (lf 109961363914776))) (node (node (node (lf 918820095555379332) (lf 13087801408) (lf 918820095555379332) (lf 918820095555379332)) (lf 1369121227842879504) (lf 52232641470535) (lf 16577650871)) (node (lf 954846693886673028) (lf 8389091357) (lf 9298167940976811344076) (lf 3326217)) (node (lf 10805829787) (lf 55530236715013) (lf 486444291670442020) (lf 3178861)) (node (lf 15369347237) (lf 6241787981) (lf 16980484325) (lf 109961632350236)))) (node (node (node (node (lf 1597603) (lf 123156845821996) (lf 1597603) (lf 1597603)) (lf 11879620745) (lf 1958095) (lf 16040911023)) (node (node (lf 14026940557) (lf 15301640259) (lf 14026940557) (lf 14026940557)) (lf 3557187619) (lf 119311307448473) (lf 68727664902236)) (node (lf 7895918115861830975622) (lf 69823350956063) (lf 122610245099679) (lf 3309861)) (node (lf 53330676293649) (lf 98531217785703672605851654) (lf 9076870068535266394278) (lf 475143))) (node (node (node (lf 13221798021) (lf 15301640244) (lf 13221798021) (lf 13221798021)) (lf 7315234859) (lf 5704933395) (lf 1153052362330144944)) (node (node (lf 10403094675) (lf 14362001487) (lf 10403094675) (lf 10403094675)) (lf 34088551858214) (lf 53332555817045) (lf 9445881521099734106334)) (node (lf 972865490711134344) (lf 140200551833759) (lf 123709622460577) (lf 3277119)) (node (lf 123708011454609) (lf 110514274869385) (lf 15638241481) (lf 15301927012))) (node (node (node (lf 10268778629) (lf 1597498) (lf 10268778629) (lf 10268778629)) (lf 12819243183) (lf 46734747664404) (lf 2056419)) (node (node (lf 46732801187861) (lf 138552827412566) (lf 46732801187861) (lf 46732801187861)) (lf 4228341787) (lf 121510733455517) (lf 3162371)) (node (lf 990879889489084556) (lf 581699) (lf 15772442787) (lf 3260747)) (node (lf 1351717) (lf 1695949) (lf 59930565189677) (lf 117657945423896))) (node (node (node (lf 9961593105864873607174) (lf 116561118134336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460911) (lf 47834259308566) (lf 8389615707)) (node (lf 47832447000599) (lf 4362444829) (lf 9298167940976408625308) (lf 3260687)) (node (lf 10671579287) (lf 97926681079912863791333380) (lf 1062977070778040484) (lf 3244399)) (node (lf 30239724199971) (lf 7315628109) (lf 16980484269) (lf 117658213859356)))) (node (node (node (node (lf 4630585349) (lf 139649520484396) (lf 4630585349) (lf 4630585349)) (lf 1044931881714614408) (lf 53331750363153) (lf 9372022478413690945710)) (node (node (lf 11879587985) (lf 16913031292) (lf 11879587985) (lf 11879587985)) (lf 3691405331) (lf 1008925627905540248) (lf 140754468946140)) (node (lf 13745371906056) (lf 69823216705583) (lf 1843297) (lf 3309863)) (node (lf 106113677910173) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 1597447))) (node (node (node (lf 319495) (lf 12214288438) (lf 319495) (lf 319495)) (lf 1062946280693907620) (lf 102157552558725185994768402) (lf 1153051262549885104)) (node (node (lf 7748434236364146507923) (lf 16912449615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 279253416822489110) (lf 68725987057749) (lf 9445881518900173848766)) (node (lf 87421711769747) (lf 4362592289) (lf 9445746397715736690848) (lf 3195205)) (node (lf 2617548835) (lf 114912455598217) (lf 1925227) (lf 17046757502))) (node (node (node (lf 110511187435657) (lf 14227767354) (lf 110511187435657) (lf 110511187435657)) (lf 16040452267) (lf 121510330785989) (lf 1859763)) (node (node (lf 86321931657363) (lf 126459138850916) (lf 86321931657363) (lf 86321931657363)) (lf 4362559533) (lf 123709890928797) (lf 3252619)) (node (lf 2214846487) (lf 1630403) (lf 59930162520133) (lf 3342673)) (node (lf 55528357404677) (lf 1794255) (lf 13429720636300764741676) (lf 139648178307096))) (node (node (node (lf 1302663) (lf 126456722931776) (lf 1302663) (lf 1302663)) (lf 11879686289) (lf 9076798002144061571222) (lf 8523833403)) (node (lf 84023517438318590189256710) (lf 8389042221) (lf 69825498701911) (lf 3277077)) (node (lf 14966579351) (lf 112713432342661) (lf 1062977070777794724) (lf 3252619)) (node (lf 10847144907794593103878) (lf 14832738501) (lf 130307497500845) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xae2474c38108c5 0xc44475c4750c96 0xfa2188c0fb0a02 0x11da476c4d909da) (w 0xf9400c48ef81ee 0x16cc104822287cb 0x1a1c34483e891e3 0x1bc43c0872891e7)) (q (w 0x18da47ac07704de 0xb8c42c48f78502 0x1c37486e691f3 0x10b4146863c8dcf) (w 0x23f61f384f491f7 0xf5436e877f0ea9 0x24061b888ff800e 0x1212481c2930555))) (q (q (w 0x1b7c36e4905888e 0x1bca36fc0070dbb 0x1c03b86db0f06 0x89404e863e920f) (w 0x2162484c5b9051a 0x734119490b85d6 0x212486c2450486 0x832487c1a5036e)) (q (w 0xba442c491183a2 0x1dc37486fa9227 0x163432482ba8dd3 0x1bc43c086ea8df7) (w 0xd3a48ac07700a6 0x11ea48bc28b0342 0x134c1f449198882 0x13ac350491b89c6)))) (q (q (q (w 0x247e220847e923b 0x1492490c4f90d5d 0x16bc2cb492389fe 0x63c29249258a9a) (w 0x110424049278982 0x24ae340869c9253 0x15ea496c4eb0d3d 0x1d4a22ec65d08ba)) (q (w 0x1dc1ea86f30f06 0x24c618e86b2925f 0x18da499c28b0c79 0x1e6400c49358516) (w 0x111405f493790ae 0x24ee07080189273 0x24f63d688b50109 0x24fe2a285a30ad9))) (q (q (w 0x86a446c88d0031 0x1e0c391494184fa 0x250e260845a8e47 0x251624b80e10269) (w 0x251e0f785bb043d 0x20224a4c5fd0d39 0x1c224a5c2810516 0x11fa384c7010f06)) (q (w 0x1b4c31f494d8cce 0x17cc142894f8852 0x254e219845692a3 0x19742a8893b08cd) (w 0xf2c1fc838e9277 0x110c2324955879a 0x25662fb869c92af 0x7ca4adc2eb10d1))))) (q (q (q (q (w 0x257611282230396 0x2124afc68509e1 0x814111496184ee 0xcac165496384ee) (w 0x259e0b9808492cb 0xa8c165496984ae 0x1954169496b8402 0x8144b2832b12db)) (q (w 0x104c1c783c892cb 0x22261eb88890822 0xf2a4b7c293056d 0x644b8c35d06be) (w 0x25d64a5822492e7 0x25de10082a305a1 0x21f24bcc3810af5 0x5cc1a4497b927e))) (q (q (w 0x1b441a8497d86a2 0x260630b863892ff 0x260e1cd866b0901 0x1d324c2c2e11045) (w 0x185435c474d8ef2 0x26261048220930f 0x262e20083ff0d35 0x263614085f70c7d)) (q (w 0x15da4c7c5ef0aed 0x15342ba49918bfa 0x26560f482209327 0x265e14081ef0449) (w 0x266617882f51039 0x2124cdc2790445 0x72c112499d840a 0xccc042499f8446)))) (q (q (q (w 0xb7440349a18662 0x15024d2c2f11347 0x13940d584290932 0x26a634283e8934f) (w 0x197423249ab8d06 0x26be1798984935b 0x1f8c4d8c2dd0fcd 0x26d627f86b29367)) (q (w 0x11924dbc6cf06a1 0x26e607384eb0882 0x86a4ddc4bf08b5 0xb7442c49bd83ce) (w 0x27061738858937f 0x21a24e1c669059d 0x16d443f49c585be 0x27263a983d4938f))) (q (q (w 0x24aa4e5c39b0909 0xe042ba492b8d8a 0x273e1308222939b 0x11fa4e8c277068e) (w 0x181c35749d38862 0x25fe0da897e93ab 0x26f24ebc31d0571 0x96411149bd84fa)) (q (w 0x1914359425984c6 0xebc04683ac93b3 0x2776219847493b7 0x5ee0bd84b10a35) (w 0x277e2e085c30ad1 0x22e04580890681 0xe6c4c1865d0b35 0x17942fa89a893c3)))))) (q (q (q (q (q (w 0xe724d4c6a30d3e 0x1b6a4f1c3a10b6a 0x7e448349e58f06 0xae415b80f903f6) (w 0x27a62a2856a93cf 0x1b6636c875107a9 0x25824f5c42b0109 0x16f431f4961851e)) (q (w 0x261e340898693db 0xf2a4f7c6570d71 0x119a4f8c0590706 0x153c2ba49f381d2) (w 0x2124fbc5e313eb 0x7a42bb427984f2 0x142c223847a93f3 0x27f62f2863493f7))) (q (q (w 0x27fe0f883890af5 0x118a500c44308d1 0x27c0424a03870e 0x7c41104a0582ea) (w 0x1bdc3bc8736940f 0x6c4144834e9413 0x280626a8a009417 0x26a434e83ff1355)) (q (w 0xf401f82ba9357 0xe6c2d6859a941b 0xb42507c54d0cd6 0xac1c54a118216) (w 0x8842bb857b0802 0x27e2509c9ff03e2 0x15aa4fcc54d0b5e 0x5dc0a24a158c82)))) (q (q (q (w 0x28660368244942f 0x1b8e1ea86e30ead 0xb323abc6cd11b9 0x4a410d48dd8402) (w 0x2876145863e9437 0x21aa50fc0d30555 0x20f4400868105ce 0x1b3c4d44a218d02)) (q (w 0x288e06984569353 0x21aa512c5af0aed 0x28a63408a2785ba 0x20f451489a91105) (w 0x1a0c4628a2111da 0x15da476c6811142 0x116a4d4c6570b76 0x42c1674a2186ca))) (q (q (w 0x28ae1b5845a9453 0x28b62b6864708ad 0x35c517c4c11455 0x285e05d8a169463) (w 0x472519c1950239 0x42c2404a358a42 0x28e62a28568946f 0xf5251dc43308a5)) (q (w 0x44416847558eaa 0x28fe2198454947b 0x2862520c2090599 0x15142c54a438c02) (w 0x1bce3798076948b 0x212523c18b0a51 0x163a139c28304e6 0x3dc15c4a498726))))) (q (q (q (q (w 0xaac32584549497 0xd942e9857c949b 0x28e2527c45b0d2e 0x190c22a4a3986d6) (w 0x1152527ca4f14a3 0x18c1e54a53897e 0x295e32782cc94ab 0x259a52cc0d30245)) (q (w 0x259e16882cf04c2 0x119252dc41f0761 0xa4c15d4a5d89d6 0x1d6e3ad83d494bf) (w 0x11a42358441093d 0x298e13e834894c3 0x120424184470a35 0x299e2fa869a94cb))) (q (q (w 0x29a633285550cc5 0x29ae33286150b29 0x294c34b82a91429 0x3c423b4a15897e) (w 0x29be031822294db 0x1d02538c30b056d 0x1b5c00347418efe 0x69c0ad46d78f02)) (q (w 0x19cc3594a7380d2 0x10e427d847294eb 0x29de030822289f7 0x7c42bb4a79851a) (w 0x3c427c847e94f7 0x23ce42b88f294fb 0xd3a53fc7990109 0x15345354a818516)))) (q (q (q (w 0x281e02d8a069507 0x13ce27b83db09e5 0x13de1ec83e309dd 0x114a542c43308ed) (w 0x104431e4a878c86 0x153c2bb4a89882e 0x16e4546c5e31517 0x23f61ee88fc951f)) (q (w 0x1af2548c0d7147d 0x29235ec6bf0c9e 0xe4c23b46bf80ba 0xa241a84a938866) (w 0x2a5e0858136952b 0xcde19a83370109 0x25844d085130d79 0xd741af83c49533))) (q (q (w 0xcb419580849537 0x2a7e3028920953b 0x2a8625484a708f5 0x2a8e18586050d61) (w 0x2a960d481b509e5 0x18fc20285cb07d1 0x8141664aa78c7a 0x2aae2dc857e9553)) (q (w 0xb3c16681071339 0x7bc2a68578933b 0x2ab617488528af3 0x15b2538c1f514e1) (w 0x1932227c647089e 0x285422986910abe 0x1a5a348c2a9089e 0x116c22a85670c86))))))) (q (q (q (q (q (q (w 0x1a4614986911206 0x243c4d086190d79 0x18ea50ac52f036e 0x2a9a557c6130bce) (w 0x16f45444ab18b7a 0x60c1a64ab3850a 0x204c4068ab0956b 0x2ac41478a989563)) (q (w 0x2034269891b0c26 0x2a6621488130f1a 0x2ac62d886150c79 0x215e42b891b0fcd) (w 0x2abc55bc2e90602 0x2acc3698429050a 0xc043f04aaf8da6 0x2a663698aaf1532))) (q (q (w 0x177c1bb87410ee1 0x11541fa855f01b2 0x157e2198a3b0c9a 0x1acc4b0830b0699) (w 0x123429f84f90a22 0x1a5c2df855f102a 0xc043f081af1236 0x10a436983a3096a)) (q (w 0x204c3c6880d1016 0x207c40282930ce6 0xd741c745119532 0x18fc2f38ab6871f) (w 0x10a41428ab30b7a 0x2a6c553455f8da6 0xc2c53a886a8ee3 0x14462af85109237)))) (q (q (q (w 0x2ec042806902a1 0x6406f812f02fa 0x16f44cb81ed1112 0x157c4b788048abf) (w 0x11c4e883470616 0x88c112899f03ea 0x13dc279828b0b7a 0x218227bc68d154a)) (q (w 0x157e431886b09fe 0x22261eb83df09dd 0x18c225851109ed 0x9142e9869689ef) (w 0x293422a81d70c86 0x144625a80c1029e 0x174c2b3857f10c9 0x75c32183650d2e))) (q (q (w 0x34c481845508b6 0x12d417487c7107e 0x18544f78a6a93a3 0x34c0eb8a4c93df) (w 0x13dc2de89d09533 0x2746174879889ef 0x1da37bc7790ded 0x2a6e1948a099412)) (q (w 0x13bc1ee84051219 0x1a428881510956 0x13cc03e81ad0506 0x4ca141c68d0896) (w 0xf7c27a44ef81e2 0xe6c24144f587ae 0x194c2414aa78cd6 0xba43f3447d88fa))))) (q (q (q (q (w 0x13dc55644838602 0x181431b44f785fe 0x17cc0f7857e955f 0x2ae633589249567) (w 0x1c4637887810e21 0x11f20ccc0770332 0x1a4255dc7af09f2 0x16e410e46918b52)) (q (w 0xd1c18582b703ea 0x112c552829303de 0xe942394abd8d1a 0x1c4403b4abf8a46) (w 0x1a4455e88648e23 0xba442c8863107e 0x2af627b8aad096a 0x1a5c560c5d31555))) (q (q (w 0x29340eb84550c86 0x1f1c069845b06ca 0x1a444328abd05d2 0xba442c8863107e) (w 0x2ab413e84b509ee 0x2b0e1748806957b 0x114a55ecabd05fe 0x13bc15c4ac5889e)) (q (w 0xd44185853309df 0x112c5528511068e 0x9f424182930d1a 0x20fa288caad157a) (w 0x1446288853385d2 0xdac432854f149d 0x34c526845b03ae 0xba442e87c710ae)))) (q (q (q (w 0x215e4898147096a 0xdac34b8ac10ff5 0x116c0eb864306ca 0x1fbc0698a4d08aa) (w 0x2af442b83010f82 0x2b0c25a851109ee 0x17cc2bf44f785fe 0x215e0698a4c8a23)) (q (w 0x112c44482831539 0x34c08e42838d1a 0x259407882e90f8e 0x2a940d6819f010a) (w 0x112c34683470306 0xfec202863a9227 0x22241418912949f 0x13dc556868d0896))) (q (q (w 0xa0e55689d104fa 0x6bc27bc6d306a1 0x244e42e8a7e9113 0xa0c556827d1111) (w 0x23f455b84f28507 0x13ce346844b09ea 0x13d620284070485 0x23f63378113059d)) (q (w 0x11ea141c28309e5 0xb403844f389f2 0x17435f8139080e 0xbfc1418ac294ff) (w 0x1d4c3c187748507 0x1c2a3a9c3d50c1a 0x1b7609d80070dba 0x2123bac22f03a9)))))) (q (q (q (q (q (w 0x14e213ac28704ea 0xa1e2878429091a 0x1d443c0876f0bbd 0x44416745df87aa) (w 0x2a9633986968ea3 0x165a55bc6490ad5 0x15440ea4abd8cae 0x27e04f89689583)) (q (w 0xd424b4c4bf1499 0xf9c48686bf0c5e 0x55c317c0df028a 0x1f403d806914e6) (w 0x5e412e833a9587 0x219219dc1570486 0x159c10e8ac78b72 0x12fc4b4845b03ae))) (q (q (w 0x1a4456386389593 0x4cc2488859085e 0xcec0368ac90182 0x7d4078855f0c0a) (w 0xadc15c891b0d62 0xa4c3398aa50ba6 0x12fc174883f10d6 0x218a19dc30b0a3e)) (q (w 0xd4419d86d305d2 0xeb219dcac31342 0xa0c19d469186d6 0x12fc34b433b955a) (w 0x2b0e06089029237 0xd1a563c2e910d5 0x29ca19dcaad0676 0xa0c0ab832d0c5e)))) (q (q (q (w 0xd1c54e80690656 0x26f219dcaad0676 0xba442e462f80ba 0x246a19dc33b137b) (w 0x15410d4a738ce6 0x159c55588649593 0x190c1b2891b0ba6 0x25a4529845b03ae)) (q (w 0x1f1c43180d3097e 0x1a19dc33b05d2 0x81c13346db8db6 0xcec27b8aac9557) (w 0x13de328857c8677 0x1c02504ca09064d 0x1da4f2c00713ca 0xe6c52a46f78dee))) (q (q (w 0x10cc07b847494ab 0x19ac1cd85949597 0x2b3e287853a959b 0x2b4643385a710b1) (w 0xd3a569c5450b19 0x120a56ac32f0d92 0x10540bd433b8676 0xe7e1af839e82f7)) (q (w 0xe7230fc4170c3d 0xd7c1d0439d86be 0x146620a85188743 0x156228ec4150a39) (w 0xd741c6455986c6 0x146e20a851a871b 0x2442106c0470419 0x11408a425b84b6))))) (q (q (q (q (w 0x4660228118822b 0x10ba08bc045022d 0x10c032442f8822 0xe2e1ae838a80cb) (w 0x3fa20ac4151409 0xf408040ff807a 0xe5602083948203 0xe621cbc041072d)) (q (w 0xec02843998082 0x14e01d805280a3 0xde21bac35506e9 0x1034284437986aa) (w 0x1836207860c8a13 0x10821bbc35506ed 0x103c30744218812 0x10fe1ac843e8c1f))) (q (q (w 0x3f20ffc03f03fd 0xfc0fe40fd807a 0x24462db895083fb 0x275a4a8c5b9132d) (w 0xd7c4f149978536 0x278e2d189e893af 0x15e24f8c49713e1 0x16f453c45798b5e)) (q (w 0x278633589e0940b 0x255248ac03b1229 0xd8c49d495592e2 0x25c61ae89aa9277) (w 0x28523a9c40f0ea5 0x3c50949ab8da6 0x1dc654487709427 0x1a370c6e1000d)))) (q (q (q (w 0x1bd403b40078dca 0x1bc637880768dcb 0xf5203bc6f900ed 0x1d8c21f43d58eb2) (w 0x1be63b2843e8deb 0x1d1a21fc761087d 0x1e043b547478f02 0x1bc63c086f08eb3)) (q (w 0x1cb237ec7830df9 0x1e0c39f472d8f06 0x1b6e3c186da8e7f 0x1d2a3b0c7831391) (w 0x1dfc381474b8efe 0x1c763bf871c8e07 0x1c5221fc77f087d 0x1de43a147158ef2))) (q (q (w 0x1b863bc86e08e87 0x1da003c76d000d 0x1db41ea40778eda 0x1bbe39d86ee87ab) (w 0x1c3a383c73b0e0d 0x1cec38c470f8e76 0x1c8639d87208e33 0x1caa393c73b0e4d)) (q (w 0x1cec399472b8e76 0x1ce639d87388e67 0x621b1c3630031 0xf6400c435d86ba) (w 0xd861b0801887b3 0x621a9c3530031 0xf8c00c435f86be 0x1cee3cf801887c7)))))))) (q (q (q (q (q (q (q (w 0x623b1c8870031 0x203400c4765910a 0x1db645080188ed7 0x623bcc8990031) (w 0x226c00c477f8fda 0x1e0e44880188f03 0x623cfc8290031 0x211400c47ed90de)) (q (w 0x1f363e68018901b 0x62414c89f0031 0x541f44019912a 0x3e00783e8802b) (w 0xfa200bc01707d1 0xd5c1ca43e98f46 0xe5e1ab8396872b 0xe521ccc3570731))) (q (q (w 0x102c1cb43958816 0xe662058398872f 0xe721cfc413073d 0x104c1d0439d8826) (w 0x96e023825a8743 0xd7a1a9c7a106a5 0xe439d435f8092 0x1d8e3d387628e77)) (q (w 0x275a1f4c7a907d1 0x1e943b244138826 0x1dae3c6876a8ecb 0x1de23b6c7bf0ed9) (w 0x1e2c3bf47798f6e 0x1e063dc87808eff 0x22323c1c7af0f05 0x1e443cf478b8f5a)))) (q (q (q (w 0x1e8e3ce87ec8f3f 0x1f323d4c7951019 0x1ef441447878f0e 0x663d980188f5b) (w 0x11a23e6c0150f45 0x543c547ed86ba 0x1664328859c901b 0x167614982b88b33)) (q (w 0x462414c66108d1 0x46609c812f0916 0x1932422c65908cd 0x1b8c37a86e70a92) (w 0x21be27e84ff0eb6 0x11a2442c0550149 0x1b7a443c4050802 0x198a446c2970532))) (q (q (w 0x19ac1cf48918a9e 0xd1a44ac47d08fe 0x1d8c483489984fa 0x154c2e8435386a6) (w 0x1964232461b8c36 0xb8417b88069137 0x1f8416f87e6913f 0x1c2c09d489f913e)) (q (w 0x203600b880c9143 0x1dfa483c4f913a5 0x24da4e4c017002a 0x18044e9c017002a) (w 0x1a7c35186830d0a 0x5c00a878693af 0x29e632e847a942b 0x2bc09d870901fd))))) (q (q (q (q (w 0x5400b876a8e13 0x1a14300800e9513 0x2b5e34f86a30d06 0x171c00387250451) (w 0x2b6607889968e4b 0x18324ebcad713ad 0x275a56dc0770ef6 0x5c3e649d790ba)) (q (w 0x18042f6887515ae 0x1f3634f86850d46 0x5c00a800f0f45 0x54007879e95af) (w 0x17d43428add802e 0x20bc351869f0bca 0x2b8621b845495bf 0x2a22571c0150ef1))) (q (q (w 0x204c2fa8a89801e 0x10dc07980b295cb 0x13f4281892e95cf 0x2bae2fb86a295d3) (w 0x28b24e9c00f13a5 0x15142c74aed86d6 0x1b943a5839695df 0x107c20d8ae895e3)) (q (w 0x12dc25e875a95e7 0x26d257bc6e715eb 0x130422a4af98cfe 0x543d44afb819a) (w 0x1ea64248017001e 0x2b7257ec0f1023d 0xc3c4da4add905e 0xec08f4aff8cfe)))) (q (q (q (w 0x3c4e4403b807a 0x2b5e43a8ad69393 0xd441a5832d04e5 0x2036007880c9603) (w 0x2c0e34185e90d41 0x1152582c3210d65 0xd1a583c435096e 0xcb44b04b098616)) (q (w 0x2c3618786b29617 0x2c12587c6050b2d 0x1932582c67f0a06 0x1aba588c35906b6) (w 0x1b72589c40f081a 0x1c440cd4b15815e 0x5840b186b28337 0x12962528b148e23))) (q (q (w 0x10dc4f2c9e50201 0x13fc0804b158866 0x2c662fe86a0962f 0x2c6e36786c31105) (w 0x2c761ac835508ad 0x1c6a58fc14b08a9 0xfcc22b471b8db6 0x10342934b2188aa)) (q (w 0xd8c3314b238812 0xfb422d4b2586c2 0x1b0c3ab4b2787de 0x2ca625b85248eaf) (w 0x210e588829b1085 0x2852595c24b0d61 0x28563e986830d0a 0x1bca596c1690239)))))) (q (q (q (q (q (w 0x2022597c3250646 0x1a1456e47cd8f9a 0x17bc40c4b318d06 0x2cce2f788369033) (w 0x17d400b800f15c5 0x17d456b48bd917a 0x22f62f788bc95c7 0x2cd6341868515ad)) (q (w 0x285259bc5ef0d35 0x1a1434187d3001e 0x203645a880c8fa7 0x1aca45ac6051599) (w 0x543d64a1589f2 0x2ce64608017001e 0xd2a59dc5510af9 0x272a585c3511616))) (q (q (w 0x16b42bb49cb8cd6 0x28343c945ad8a9a 0xd641aa8452967b 0x10242068522967f) (w 0x270e19789c29683 0x1dca304c6090d61 0xc7416d477387aa 0x2d1618e86b09687)) (q (w 0x2d1e17182e91049 0x165a5a1c29b1685 0x2d2633685550416 0x1b244318a7310d5) (w 0xa1419d4b4b8da6 0x1d542a486de969b 0x184c34386b6969f 0x2d4e323858e96a3)))) (q (q (q (w 0x19325aac5470ad1 0xa861508b57886e 0x57e0af816b0a49 0x1b925acc43708ad) (w 0x2be218cc31b0632 0x170c326431b863a 0x15a4323845296b7 0x2d7e142835096bb)) (q (w 0x116c5838367125d 0x2d8e27f86ae96c3 0x1aca5b2c2f51045 0x19742334b678626) (w 0x2dae287891896d3 0x2db61c08b690af5 0x2dbe14e829f0db5 0x2dc615182a506b9))) (q (q (w 0x2dce21c843b11fd 0xe325bac6450d61 0x118c01ac465006a 0x2de621483ce96ef) (w 0xe545bdc74b0ea9 0xa4c18982b896fb 0x2e0633f886896ff 0xaaa13cc28d04f1)) (q (w 0xb8c5b24b8383c2 0xb8e171882296cb 0x1b840b4870501fd 0x2c4450682bb056e) (w 0x2e1e24b8466970b 0x14924c7c5b9131d 0x139c4e94b898abe 0x2e364768b369717))))) (q (q (q (q (w 0x2e3e07884f91129 0x15d25c8c54d0b35 0x17bc34e89710cae 0x2e560c5811c9727) (w 0x2e2e42e84d51715 0x2e5e34e86a30d06 0x2e2a5ccc6850d3d 0x2e6e5cb89d70bda)) (q (w 0x274a5cec68313a5 0x1a8c342868309c2 0x274a5cfc85d0d3a 0x1a0c34e4ba189b2) (w 0x2e960d68a949747 0x1a7426c84ed1739 0x1a725cec85d0d46 0x2e644e94ba78cb2))) (q (q (w 0x2e5c2f285f51716 0x13fc2914b9790ba 0x2eae4eb88069753 0x2eb634284d50d3d) (w 0x11d25d7c3930b15 0x2ec607b8a4b0c96 0x1aba5d9c38313e5 0x13542324bb58cfa)) (q (w 0x2ee6323858a976f 0x24ba5ddc2690435 0x11042314bbd8cfa 0x2f064ec82b6977f) (w 0x7d4104883f0626 0x2f1621984729787 0x23f25dec67b1779 0x120453286610302)))) (q (q (q (w 0x2d408a4bc788fa 0x2f26240847b02fe 0x2f2e35086570aed 0x18b634f862d0d41) (w 0x2f360788183026d 0x3f25e7c6410d2d 0x3ac49b4bd18152 0xdc1104bd381c6)) (q (w 0xcc1104bd58056 0x34c5294bd7804e 0x16fc47f4bd98866 0xe0c222893697b7) (w 0x1f9c5e9846b08ca 0x24ba5e9c4b5098a 0x12d42324bdd862e 0xc2c0c1834697bf))) (q (q (w 0x2f8e329846697c3 0x1b6a5f2c0e708d5 0x11da5f3c0c501a2 0xe4c23c4be98c96) (w 0x2fb603e806497d7 0x11ca5f7c0610791 0x2242934bf196a6 0x60435c4bf3811a)) (q (w 0x2fd630a86650d6e 0x2fde28786c70d6d 0x274a541c5ab1505 0x6a41a84bf989da) (w 0x17242de8aae97f7 0x1b9c3ad8859155f 0x10d41b583710ace 0x89c3218647086e))))))) (q (q (q (q (q (q (w 0x12d411f845508b6 0x75c0ed8aeb0bee 0x215442d8b831206 0x2e6c42f80cd0f2e) (w 0xbcc429827d0526 0x2ffe36889d697fb 0x27ae5588bf513d5 0x21742d48b9310c9)) (q (w 0xbfc4114ab18b42 0x17cc0f785769803 0x30044034c038a9a 0x16a44328c03180b) (w 0x301e2d0885915a2 0x302636984290c79 0x14a404284191301 0x12fc0c1819f035a))) (q (q (w 0x208c42f84830676 0x24442f98863139a 0x1e642a68c05050a 0x2542488c33d10ba) (w 0x7bc31c8511077e 0x251a4c0c28b0be6 0x1b240e8863f077e 0x173c12f861f0466)) (q (w 0x7bc4c08511047e 0xa2c60088070be6 0x74660385a11222 0x5c4335839b1209) (w 0xd344e9855f010a 0x18ac21184290856 0x185c308885d0f32 0x217a482c4f90c2a)))) (q (q (q (w 0xe6c223847b0912 0x218c2af84bf0cd6 0x17e44878aa513a6 0x1e6431f834d0ba6) (w 0x243e27c886b10ba 0x2140cf84831045 0xd1c42e8799012a 0x24144878623121a)) (q (w 0x19cc35786b10616 0x184430b861510d6 0x2f4a482c28b0c0a 0x243e56684890aaa) (w 0x872488cb091369 0x2145558207047a 0xc2c488819f035a 0x1f9c4878861136a))) (q (q (w 0x2a94339885f098a 0x1b242e9886b1696 0x21743cc863d0c72 0x8f61458c0910c6) (w 0x13fc48881830a4d 0x268435c490f8ce6 0x23ce33286c911e6 0x5c442f833b1045)) (q (w 0x145c23d84850912 0x154c10389d3010a 0xe6c56685990cba 0x21ac48788610cd6) (w 0x1064211842b11e6 0x24146048863047a 0xa2c19e885d0f32 0x21942d18867180a))))) (q (q (q (q (w 0x74660385a103a2 0x7460e88b6510a5 0x87211ec19f0109 0x2416429827d0b42) (w 0x274c48684d900dd 0x275c31b86110c2e 0x17dc4c684230856 0x21942d488590d9e)) (q (w 0x9f448281ef03da 0x74443485a110ba 0x67c1a8490590a6 0x21842af8bc4921f) (w 0x2e5c1c8839b10be 0x21430b859911e6 0x1e6421184290856 0x281448948f390ba))) (q (q (w 0x243c479863d0c2e 0x168455888590516 0x201c17e87e70d9e 0x214c0e88869120a) (w 0xa2c1a448f39046 0x214c43489058d9e 0x20fc411896f0616 0x74447981f50412)) (q (w 0x21943678b9291e7 0x214c47988670b46 0x74443485a110ba 0x2f2c2a78ba091e7) (w 0x7bc1408a19131e 0x217417989a50fce 0x21a42d088230bde 0x20fa487c8f303a2)))) (q (q (q (w 0x181410486b10626 0x19ac1cd8acd0b36 0x2446321843310c2 0x166c31582110791) (w 0x2606335839b159a 0x10841cb87470eb9 0x14942918473032e 0xdc44c088610abe)) (q (w 0x2164488845306ca 0x1d1e435886310ce 0x1f9c3aec2f31045 0x1d1c42f84eb1303) (w 0x1d1e36186cd096a 0x1f9c566818f1711 0x12d45c584eb0c22 0x275e36688630d86))) (q (q (w 0x2f0c23983910b31 0x184456688610abe 0x1d743f384d913a6 0x21ac4eb885f1222) (w 0x216442e86cd0d86 0x2e7c4af475d90ce 0x1d745cb8b9d0d3a 0x9143a3898c8ebb)) (q (w 0x101c276889f0502 0x28623a3c75d07f6 0x185c486475d8502 0x2694140806d0c72) (w 0x274c21189811046 0x1d1c35086850d06 0x1d1e433885910ba 0x244642e84d917f1)))))) (q (q (q (q (q (w 0x195c2a986a11302 0x208a3a3c8670e8e 0x168c3a385f7134a 0x23cc48788650b52) (w 0x7462d081d110d2 0x1d1e30885530b2d 0x154e30885531599 0x1a8211ec1ad0479)) (q (w 0x264a479c4ed0bea 0x1b0c34f490f8b56 0x76c36f495f8d02 0x2866366898c93af) (w 0x2aae09c81710269 0xdd2558c107026d 0x201a36bc6d70e7a 0x27aa584c2fd1736))) (q (q (w 0x19944c389610662 0x217a4c3c68117ea 0xaac584864b15f6 0x12d435149eb8196) (w 0x15ac22a85d315f7 0x2c24324864b10be 0x2ffc4294b4b8556 0xdc45ed4b8985e6)) (q (w 0x116c4e98437086a 0x12d427084d108aa 0x21743cb885510b6 0x201c5cd885f1712) (w 0x2d2c0ee81db03c2 0xbcc42986d10196 0x25fe13e897e8f2f 0x25fc5a5c2fd100d)))) (q (q (q (w 0x1f1a5c4c2f310a6 0x2d2a3cbcb890f2e 0x16a442c84291432 0x21a23cbc7970b42) (w 0x24a23cbc7970602 0x2866085866f0916 0x2a74042810705a5 0x2d3a169c28904ee)) (q (w 0x1b3c5844b4b8a8e 0x21a417988531613 0x7d45c24b4f8602 0x18c32184370436) (w 0x75c0ed885908aa 0x28fc481836b06e6 0x218c06b84c11286 0xbf4403827d0f2e))) (q (q (w 0xa4c17988530236 0x2e145a7885e970b 0x28c442f4b4f907e 0xc0443488591612) (w 0xbcc429879710c6 0x10ac54e83489613 0x1b3c2fb85bd0c7e 0x2d3c5848b8584fa)) (q (w 0xc04434885d0f32 0xbcc42982fd100e 0x21743cc8b849613 0xc0417e880710d2) (w 0xaaa3ccc2f310a6 0x86c16881d70522 0x27aa5a7c2090cda 0x218c18088690d9e))))) (q (q (q (q (w 0x214c58487c70f2e 0x12d429449eb85e6 0x163c36783a915d6 0x27ac0eb821b03ea) (w 0x21645a788670a8a 0x9f418088690f32 0xbcc42982fd100e 0x48c025811d01e2)) (q (w 0x218c0c580cb03a2 0x9f658487c70f2e 0x1d5437a867b0c99 0x20fc3678bfc8753) (w 0x201c58487c704fa 0x21a4179885305fa 0x191c2b4427d8602 0x3c076479788ae))) (q (q (w 0x17f449540ed802a 0x24ae36789328f33 0x13fc2c586410d5d 0x25b416549eb8726) (w 0x1fce3f989c88597 0x7c40f4835f0b35 0xa9451e496d8a9a 0xc0417988809393)) (q (w 0x87404d8220947b 0x2d3e151835e9613 0x4da5c2c02b071d 0xb42013c133004e) (w 0x167a5c4c2a30416 0x15f25c5c597077a 0x17bc4b8869d0cae 0x186030822492e3)))) (q (q (q (w 0x11661ac835508b1 0xb3a5cdc0630449 0xa9454e8085021a 0x2e7e28186b2973b) (w 0x1ae25d0cb2f0de6 0x88a5e1c3310c32 0x16625e9c043008e 0x10041c74bdb8c0a)) (q (w 0x2ff6260852497f3 0x16c5ffc1f10449 0xc5430586b0980b 0xba41768802862b) (w 0x3026172881c980f 0xf22603cc071076 0x11da02dc05b070a 0xa8c46e4b5396a6))) (q (q (w 0x302e0f6822491bb 0x303610e80290445 0xcd610283350599 0x303e0c584c50a51) (w 0x3046022804705a1 0x119c23283ff0719 0x2eee0eb8bba9827 0x1aba015c02b0435)) (q (w 0x6042424c158ce6 0xb440be82cc982f 0x26d432184729833 0x15145244c1b89fe) (w 0x107c2934a498b4a 0x107c0cb8528983b 0x11240888484883f 0x30861c68468983f))))))))) (q (q (q (q (q (q (q (q (w 0x28ba577c5a515dd 0x9dc11e4a2f819a 0x89211ec3490696 0x1a8a02ac28900aa) (w 0x1941104c2389da 0x23f40424b099612 0x1944b148fd953a 0x1241ce4c2580fa)) (q (w 0x3094014821c873b 0x9de4b1820504ee 0x2e42612c4b51455 0x2e9454e4b918b5e) (w 0x38c3cf423d847a 0x16ec4fa4ba581d6 0x16ec50349f58702 0x13fc27e8b7c940f))) (q (q (w 0x12141de847e96fb 0x2b260f68ac8877b 0x2e42613c28900c1 0x15da614c2090cda) (w 0x2ee423b4c2b8ca2 0x30b62f686a29773 0x30be2a285a50ad5 0x231400b80150ed9)) (q (w 0xdbc0f0856c9863 0x133c26d80169867 0x30de1c988b0986b 0x1a725cac0f71729) (w 0xe042334c398bda 0x16941b5856c9877 0x3c6184c3d8a8a 0x9942e848c5918a)))) (q (q (q (w 0x30c6327865104ba 0xe821cfc049073d 0x12420943a18092 0x274e42e89d28827) (w 0x2baa544c8131511 0x1a1c30d4c3f8d9e 0x20662fb88188c37 0x154a487c5ef121d)) (q (w 0x19bc60f45538b62 0x272633789c8983f 0x2892572c5f715c9 0x19bc51b4a258a9a) (w 0x2fde3338bf6946f 0x2f0a19ac6690669 0x16ec6024bc38d92 0x16e2dd805a980b))) (q (q (w 0x2b2251cc5a51471 0xa7c573427f84fe 0x27be33289ee9593 0x30023aec5f90eb9) (w 0x16bc4b64ae785da 0x281e5038a1292db 0x2c524b3cc1112cd 0xd645b94a13807a)) (q (w 0x261e3618986962b 0x300a36bc3550dad 0x445ce4b738b56 0x2df62068b7c973b) (w 0xd4a574c40d15d1 0x103457943538e76 0x116622c8b6095e7 0x1662437c40d10dd))))) (q (q (q (q (w 0x2b225b0c0470092 0xd645094ac9818a 0x2df61ab8b7c9427 0x1a6a437cb1110dd) (w 0x125c5b44c0189aa 0x15d2601c9cd0702 0x19742ba4c4196d2 0x17e42f38b389887)) (q (w 0x2c3e0fa8b0e988b 0x311e2f885e31671 0x2c941f283e30d15 0x75412e83388d17) (w 0x1a72624cc19059a 0x17943d44c4b8bca 0x1a744798c4d89b2 0x1a7a627c6cf0d3e))) (q (q (w 0x1a0c6274c5189b2 0x1a8c61184d90f52 0x1a146284c4f8d9e 0x313c2fa85e50f52) (w 0x31461418850989f 0x314e0eb84b510ad 0x1ea2626c4051899 0x13642768c4d1746)) (q (w 0x313619e8c510d9e 0x212c275853310a1 0xa2c1a84533989a 0xd2c14789a0989b) (w 0x1dc3bd4c5186a2 0x14ce299882098ab 0x315e35982530d5d 0x1a8a62cc06b0489)))) (q (q (q (w 0xa2c1a34c5b8bca 0x1b3c176885098bb 0x20fc402828b06a2 0x1e5e1b58796900b) (w 0xc2c53a4c5f8b52 0xba44104c6189f2 0x30fc632c85118c7 0x14ce41f8533100a)) (q (w 0x11a453085b71885 0x18f41fe8636900b 0x310e631883e94c3 0x25841a486cf18c9) (w 0x14cc4248795033e 0x196c5e14849907e 0x318e5be858a9787 0xd146278c4310a1))) (q (q (w 0x2b82299c5331092 0x34c22a4849818a 0x2ade55b82aa9887 0x15f42bb85bb0715) (w 0xada627c65d0886 0x101434f4c65863a 0x17fc00b4c678d3a 0x18042f6801698d3)) (q (w 0x31b61498a4a98d7 0x1b6a634c5eb18d1 0x1aca637cb3f0192 0x192415b4a7d94fa) (w 0x31ce287839c98e3 0xada63ac28310ed 0x136400b4c778c8a 0xa6c6324c7989da)))))) (q (q (q (q (q (w 0xa7c07982ba98cb 0x31f60ee89e298f7 0xada63fc1d713c5 0x20ba640c2930626) (w 0x204e409885d05ca 0xf5c1f082e913a5 0xf7c40985f7188a 0x26f44174813905e)) (q (w 0x26d45f0852490bb 0x11c42c749bd89fe 0x2f860f68c5888e3 0x18ec367885d1181) (w 0x104420b88750516 0x65c37444119026 0x1b64394826e882f 0x204e53c859e8e53))) (q (q (w 0x274a42ec0d31465 0xf7c1f0841105ba 0x1a8a1ebc82f07ae 0x19440ea43df89ca) (w 0x10463378a2887c3 0x11e2417c10305a1 0x15240e4487581e2 0x28a627f89269183)) (q (w 0x2772519c149163d 0x5242924a7989fe 0xe4c2394149829a 0x1c38b81e2963f) (w 0xe9e1d3811e98b3 0xc1a641c6e70e9d 0x35c22a4c858e66 0x32261b58a22990f)))) (q (q (q (w 0x13ac26a84e70fe5 0x13a426b8b389917 0x149a646c8cf0ffe 0x11aa1f7c52507de) (w 0x17cc40e4c8f8702 0xe141ae481d9032 0x324e24488e89923 0x88a64ac4af0cc5)) (q (w 0x2c2264bc09d0146 0x16bc2a6896d140e 0x1ffc17a87e89613 0xbfc4044a3d947a) (w 0x51264cc9991102 0x5160a8815b0956 0x2582042c3d70109 0xf5c53244ab87ae))) (q (q (w 0x259e1eb896692c3 0x267213ac3d704e9 0xf5c4d5499d87ae 0x26861eb89a09357) (w 0x27a19bc3d7066d 0xf5c54e409f87ae 0x5e1eb801694cb 0x52139c3d704e5)) (q (w 0xf5c007401587ae 0x2a761eb8b00801f 0x9e2580c3d71615 0xf5c5c9427987ae) (w 0x261e1eb89869617 0x8f25c9c3d7178d 0xf5c47e423d87ae 0x2e761eb8b9c91fb))))) (q (q (q (q (w 0x25c2076c3d701d9 0xf5c169497187ae 0x2f1e1eb8c3485a7 0x31a261ac3d718a1) (w 0xf5c6354c5187ae 0xf5e1eb8c7898d3 0x137c635c4411925 0x324e2738ad698f3)) (q (w 0x326e0fa830b0595 0x32762a681ef0af5 0xb2a64fc1690241 0x1202650c045008e) (w 0x2cda651c0450092 0x17945714ca58d86 0x329e00b876495c7 0x32a630a85b10c69))) (q (q (w 0x17fe1c385ff0afd 0x1e02655c6c51259 0x32b600a8017001e 0x32be00a801706b9) (w 0x32c61c4838707d2 0x62659c4210a45 0x32d600a800f002e 0x3c00a80170f05)) (q (w 0x32e617387fe996f 0x119a65dc48d0a7d 0xd7c48c40ed81da 0x121c5e3800f002a) (w 0xa945a74bc789b6 0x32f61028084969f 0x322e2258c8b1919 0x32fe1048b4f1721)))) (q (q (q (w 0x2d3a65ac4e71969 0x197c104859b181a 0x214c17387e89983 0x331616e885e9987) (w 0xb7449b4cc790ee 0x332e16e88689993 0x2182666c2e910bd 0x1f92667c8d705d2)) (q (w 0xbcc4d845338a66 0x2202661ccc30fcb 0xbd44294cd19996 0x33466688b47968e) (w 0x166255ecabd17ed 0x334e2d98bf78c2a 0x165a5e3c4cf178d 0x2af2209c59f0826))) (q (q (w 0x220a2cbc6150b66 0xe445ed4abd944e 0xcc10d4bdb83ea 0x15c0138135013e) (w 0x281e2d78a06804f 0x2f5c66ac09f025d 0x82416582d11982 0x69c09c4bd780ae)) (q (w 0x336602f808499af 0x32c202fc05f19ad 0x1f40dc48919122 0x2656100899499af) (w 0x336e60883371339 0x243c1ce83b51951 0x18da1daca830bde 0x13ac5f24a838146))))))) (q (q (q (q (q (q (w 0x32a630e841297cb 0x1de266ec27911e1 0x337e0078015002e 0x212670c1a70109) (w 0x4cc09c810900ba 0x339600a878699c7 0x2124c8c1ef1321 0x28c2174ce7840e)) (q (w 0x2b3431a86371316 0x33a62a685ab121e 0x21247bc5b311ed 0x146a675c1b10342) (w 0xb4a676c4850d0a 0xe244f94cef8412 0x33c610482ca93e7 0x2f5c5c88b4f05a1))) (q (q (w 0x17bc6744b918412 0xed636183b499d3 0x3392679c09d0c71 0x139c672c00f002e) (w 0x8245038cbe99eb 0x16cc5eb4a078cbe 0x33de3d18cbf8012 0x33e61d789db00a1)) (q (w 0x44405f817b183d 0x69c4b34cfb8892 0x37c072878a99fb 0x33f60958cfc99ff) (w 0x28a64698a290ff5 0xb4460c812d19b9 0x19b42d9859b0cbe 0xdc512412d8412)))) (q (q (q (w 0x340648785ef0716 0x2d94681ccd11075 0x341e0c485249a0b 0x28aa1b6c36d08a5) (w 0x1e7a562c36b158a 0xb7c4014cc99992 0x342e4d28d099046 0x266441d82f91005)) (q (w 0x2e263368b889333 0x33fa686c51b0909 0x17dc3504d0f81ce 0x34061ff8d009a23) (w 0x344e3fb8aff0fcd 0x2c1c590867b0ea9 0x62419f8bd1136a 0xa6407e4d158866))) (q (q (w 0x26d42e183170c9a 0x12dc3b0867b16c6 0x1c1c68a852507de 0xe5c3a4874f0e96) (w 0x13fc21989dd08e6 0xbc440a880b1022 0xe5c1f68b7a81fb 0x28ec291867b0cfa)) (q (w 0x170e27f89b51836 0x1d3e1ab8c1b111d 0x2f12405c40b15e1 0xb744314af189fe) (w 0x6360c68c1c96f7 0x39402b8cd50435 0x342c49b81ed0012 0x42c4e48cf11712))))) (q (q (q (q (w 0xa041114c1d8412 0xe8c03185b501fa 0xab408d844b0936 0x2f4a07ec2090b02) (w 0x342c2d9812d0502 0x3f46638497073a 0xb7443582dd183a 0xb3432f841281fb)) (q (w 0x26d4357830b0c0a 0x4b627f82090cda 0x20cc209caff1045 0x2e2465f879e90d7) (w 0x824336810b1392 0x3076072879e97a7 0x2f4e41e8bd310d5 0x9f443240fd81fa))) (q (q (w 0x3f46618bd2997f 0x2f4e5bd883481fb 0x2e2467b40fd81fa 0x824336810b1392) (w 0x214c33f812c99ab 0x220c66a8cf790f2 0x214a07ec0fd10f6 0x13045484cd58cfe)) (q (w 0x1dfc179879e9523 0xb8466188229a2b 0x34662fa8adc9a2f 0x2f4266cc04319b1) (w 0x2ef437b8b210e0a 0x346e3278d1097a3 0x347641982f30fed 0x347e17982f10fc1)))) (q (q (q (w 0x34863fe83930fdd 0x1a82462c4ed1189 0x136428d4d238bde 0x2d8c2c3864c9a4b) (w 0x106c3058bbc9a4f 0x148c35986b50312 0x11ca694c41f0a4a 0xd5c1ac888f09fe)) (q (w 0x223e048819886af 0x315c29285230e22 0x34b61c98af09a57 0x28ce2928a331a55) (w 0x80409780571991 0x19bc1688cfd19f6 0x6746924d2b8216 0x15c035812f02b2))) (q (q (w 0x12146648d0b02f6 0x34ac33082a50546 0x212692c10b0cde 0x15c02e8361182e) (w 0x33ec1008261025e 0x304416782d119fa 0x34a2608c10b0cde 0x15c39d8937061e)) (q (w 0x14945a08183025e 0x19fc5864c17967e 0x2162694c867161b 0x305e6948c17161a) (w 0x112c24d839f1a49 0xb441008cc89a4b 0xa8c6644d2b8cde 0x349406f80e51a56)))))) (q (q (q (q (q (w 0x3496225849b0216 0x20e4695c2f30ff9 0x4bc0b983389a5f 0x33ec6928d1500ae) (w 0x98410080fd073e 0x42c33782cf05a2 0x163267dc44b0936 0x2ba2698c6410d4e)) (q (w 0xc5635883150c0e 0x305c699c4c11365 0xa94151848509f2 0x19bc1cf8cfb0cc2) (w 0x3494225849b0216 0x28542424c1781fa 0x115250ac4310c86 0x28561cf8a151a66))) (q (q (w 0x30450a830f1301 0x19bc07e8d25182e 0x2606225849b0216 0x37c50ac0e51991) (w 0x1ca260bccfd025e 0xbc433d867d0c16 0x1acc35a834107de 0x13fc3f187eb0fe2)) (q (w 0x13fc4938d128e53 0x80460b8cfb9a3a 0x305e248806305a2 0x95e19c82570445) (w 0x32f41654cfd8582 0x16f467e4cbd9942 0x18c0d3819d197a 0x33f450a812e99fb)))) (q (q (q (w 0x33ec15182a500c6 0x28564c08491182e 0x32f416385bd04ad 0x260403181a7033a) (w 0x79c6854257942a 0x16f466482010442 0x95c09780df01ca 0xd0212bc98100c6)) (q (w 0x149c26087290126 0x2f42394c4ff0a4a 0x11d435986b50c16 0x63c3f587890fe2) (w 0x13fc3948189032e 0x12d468d47298866 0x1e2627f85251a3e 0x13fc3c48bfd0fc5))) (q (q (w 0x1ca419f87899a3a 0x46c12b8d1d1a5e 0x260424880fd055a 0x2c344304257942a) (w 0xb74430433f93ba 0x13fc3f5c8330e53 0x95c24880f1067e 0x304212bcd051302)) (q (w 0xbec41d433f81ca 0x28560ce8ce09303 0xbcc4c04bd1825e 0x2ff607889dc9303) (w 0x2c362458b0d10bd 0x305e02e81a7025d 0xeba3f6c3610fd9 0x21845688ce18726))))) (q (q (q (q (w 0x11a433f836510b2 0x25dc18586530d66 0x10c02b87ed12d6 0xe4c60d47ed8096) (w 0x2164430830b19f7 0x4bc0ce82dd197a 0x1fb60738c170fda 0x19fc42c8cfb10c1)) (q (w 0x4fc65e830b0d66 0x21ac3f682a51272 0x126c07384eb182e 0x1fb607e8257161a) (w 0x2c3641882f30fe9 0xfbc5ee4cfb8916 0x182c60d84fb031a 0x169c0c789eb0c0e))) (q (q (w 0x20ac3f188330726 0xfbe3c78827105a 0xbcc35085f70fc1 0x1f941f744fb85e2) (w 0x34a412b87ed19f6 0x33fc60847ed81fa 0x122c24289770cc2 0xb742af4bdd8cde)) (q (w 0xe7c12b8bdd1066 0x1fb427f84f901fa 0x13fc67d8d1c97bb 0x1fb612b87ed17ba) (w 0x125c4638aff10bd 0x95c3f6849117bb 0x19fc23a88608fdb 0x2fac4304c118c86)))) (q (q (q (w 0x3044359830f10b2 0xb744194c119a52 0x2f74608855f09fe 0x3f43f680f10216) (w 0x321a12bcd0504ae 0x1aca2afc7e90982 0x3945e847ed99aa 0x63422c4bdd80ae)) (q (w 0x2f743f484c101ae 0xc7c3d186af0c0e 0x814152867f160a 0x328416582cf10a6) (w 0x25dc43887ed0616 0x1e6c439866f0922 0x214a0c6c0fd10fe 0x37c5e8445995f2))) (q (q (w 0x8143ce8bdd0f46 0x1164185896b0596 0x63443c849b00c6 0x1fb612b88250896) (w 0xc2c16581f517e1 0x214c2d3839315f2 0x122c24b887910e2 0x3f443f87ed10ee)) (q (w 0x63443b47ed84ae 0x2a4443c418d8916 0x1acc64d858e97a3 0x2fc623986430c8e) (w 0x125c43885a70726 0x63443c8bd110ee 0x3f443f87ed0fd2 0x21e20c6c257104a)))))))) (q (q (q (q (q (q (q (w 0x2fac43847ed93ba 0x21e43f68877092e 0x21fc0c680f10216 0x157a0c6c25701fa) (w 0x19842188361067e 0x21dc1cf8485183e 0x42c245849112ee 0x13e427f88790cde)) (q (w 0x95c412879d031a 0x2f4c43d40fd81fa 0x95e13c8c04831b 0x63219fcb7b10f5) (w 0x81410d40fd81fa 0x2f7413881ed0abf 0x232a3f6c00900ae 0xb743f14a299452))) (q (q (w 0x335c19c4bd185c2 0x34b44184bd382e6 0x86a5f5c8331056 0x2af2608c1e704ea) (w 0x2a423b4c8781fa 0x321c41e4c9b8876 0xb7443240fd81fa 0x19845a78a36990f)) (q (w 0x2ca627e8b2899ab 0x149a66bc4190a51 0x16dc6014cfb8126 0x13ac44d86a09807) (w 0x4cc04c896699fb 0x259e337810b026a 0xf125a7c059169d 0xe7a67fc3810b6e)))) (q (q (q (w 0x2e4c4b38135169e 0x28ea4b3c66f0216 0x26ca55fc433157e 0x17dc67e4b4f9a2e) (w 0x13546494cfd81ce 0x2e4e0858b929927 0x2fc2689c42b0799 0x3484578487590ea)) (q (w 0xbc44034bf18fea 0x21ac3948d1f95fe 0x349607e839f1726 0x1d7428880570715) (w 0x33f40f785b912a2 0x21d23aec0fd1a4a 0x34ce2d38d258726 0x237c4558d3589fe))) (q (q (w 0xe7c5c9875d11a6 0x37c09a475d81fa 0xce46504d378206 0x34e603f80811943) (w 0x25cc0728aab04ad 0x18c69b85bb132a 0x25dc072835e84af 0x34ee08589671726)) (q (w 0x1d7412b8c87106d 0x2fc212bcd3901fa 0x34746978beb05e6 0x13fc1f788388ebb) (w 0x11fc20a8c0487df 0xb2c3308cd5040a 0x18c0858137059e 0x42c09b8d3917a6))))) (q (q (q (q (w 0xbcc41b42cf80c6 0x95c5a744158ff6 0x21645688d2484af 0x1ca427f8aff1a52) (w 0xe4c27f88748ff7 0x20e441588330b46 0xe7c5c987fb15a3 0x24da3fdc25701fa)) (q (w 0x3c44bb813501ca 0x13fc57f885f13ba 0x21ac0318d370e52 0x2f941b28570969f) (w 0x25742e885a10ba6 0x27c12e826503ae 0x8144ce80171892 0x2143308443164a))) (q (q (w 0x226c4d6838306f6 0x17c555813908ca 0x39c2758be519fa 0x3f469b8d3b169e) (w 0x18c12b855b1a72 0x2f4c165405f8ff6 0x15142d1858e813f 0x2e4c1c88d2f12bb)) (q (w 0x4dc04f81f504ae 0x42c07e87fb00c6 0x267c4b9425780be 0x26b62de8d12933b) (w 0xf325a7c05f0fc9 0x2f4e29384190b7a 0x20cc3f184ff031e 0x17c12b83a1169e)))) (q (q (q (w 0x17e07e87fb00c6 0x16e453d89950f05 0x13642768cb70bd2 0x216212bc8d31a46) (w 0x1ca457f885f1a5a 0x12d469145e98cde 0x235445684ff157e 0x193c2f488cd11be)) (q (w 0x29722f4c05f0cde 0xe2c2ba47fb81ce 0x34d441948d594f6 0x19bc2f488391056) (w 0x3f402f86530ff6 0xbc44c888068bd3 0x2bfc32888650b76 0xf2c4ca8c9094bb))) (q (q (w 0x297412b4a7b8b76 0x34dc337864f0ca2 0x20da12bc0fd00c6 0x34dc12b879114f6) (w 0xe8407e85e900c6 0x2b4212bc05f0cde 0x21622f4c66f0e52 0x13fc57f88750726)) (q (w 0x219a2f4c5a30bd2 0x2b442f48a5d85ba 0x19bc39445e98cde 0x4d40608a3e94f7) (w 0x277468d80f1096a 0x13fc57f885f1a3e 0x17a403180fd14f6 0x1fec12b866f10d6)))))) (q (q (q (q (q (w 0x95e02f865301fa 0x4dc0c187891619 0x26541c28d150206 0x1d7403185bb0796) (w 0x19bc1d080fd1452 0x34721c2c25700be 0x169c43a45e98cde 0x13fc17987ef1a42)) (q (w 0x20ca514cd2b0bd2 0x28a63378a2907de 0x29ee1c085bb0795 0xe145148063082a) (w 0x17c33783a101fa 0x18c53d438584ae 0x1e245e689dc882b 0x18c68e84ff01fa))) (q (q (w 0x17c33782570eba 0x17a3aec257161a 0x13ea2f4c2570bd2 0x4dc0c18525096a) (w 0x27c44ce44fb80c6 0x41c3c4c5bd04f2 0x18c27d80450206 0x21d41c982f30fde)) (q (w 0xe8469584ff0b46 0x63c0318bd289f7 0x13fc27d87e307de 0x193c07e875d0bd2) (w 0x95c02f866f0742 0x18c3c4405f870a 0x259c06f8d3a84af 0x25dc013835e870b)))) (q (q (q (w 0x42c5c989c919e2 0x24da1f7c2090cda 0x25dc1688027054a 0x190c23a80f119e2) (w 0x1ca427f812d15fe 0xfbc43582090cda 0x9e07e805f1a72 0x19b42d7896d1311)) (q (w 0x257443e405f8412 0x7d45c98391059e 0x3f40318137013e 0xe141cf866f0216) (w 0x21fc07e866f1726 0x4d407287a2813f 0x1fea096cd3712ee 0x277423a88770862))) (q (q (w 0x4b6031812d01e2 0x67465e830b08b1 0x21c40318137034e 0x2ff40cec4ff1a66) (w 0x4b432987fb10ee 0x4b627f8d3310e2 0x4d44a280e90f45 0x95a0d3c06312ee)) (q (w 0x69c167c103020e 0x21c43ce8a9110ee 0x95a0d3c4ff1a66 0x25143d1896b02e6) (w 0xb3c031879d026e 0x194c54888771766 0x21c409687e9034e 0xe8443c84ff1a66))))) (q (q (q (q (w 0x1e7407e887f013e 0xfbc67b409f904a 0x9c3ce809f025b 0x3a41af402781fa) (w 0x2d9441d409f928a 0xb3e0138d04834f 0x28ca1c2c66f0709 0x13fc3398433097e)) (q (w 0xfbc12b887687df 0x34cc081810710e2 0xe8443c84ff033a 0x21cc07e811b070a) (w 0x28f443f879d0f36 0x1e740968881104a 0x63407e8027059e 0x3f603d8338804f))) (q (q (w 0x9c41e80271579 0x4b661e88e2804f 0x636609803708cd 0x67632686a90b19) (w 0x10dc15c80a908a9 0x95e59f86db16de 0x19ec59e840f15b5 0xb3e5b389d90d6a)) (q (w 0x170c3a484bd0ec1 0x102c1cb867b0cfa 0x11b43a78af1136a 0x18140fa85988673) (w 0x94438e81fe870b 0x152463887550d62 0xfdc25b86410a8e 0xdac2b88ac50ada)))) (q (q (q (w 0x23e0478cfa87df 0x95c381800101fd 0x107c0af86f30dca 0x170e1f6845289f7) (w 0x17a637086ff01b5 0x1aa6292888f0a45 0x2bda3aec93f07dd 0xe323c4c5490a8e)) (q (w 0x32c423448758062 0x348c58186590d0a 0xf401f82bc911f 0x257654386b0928b) (w 0x32d220bc189082d 0x1dcc2f0496789aa 0x278c49f83710ee7 0x13e4302881292db))) (q (q (w 0x7d432289d90d62 0x204e33582bd0572 0xae45b7864b06d9 0x251420f84fb0de6) (w 0x2a9c078881286db 0xdc1e544fb8736 0x105c3ad481392aa 0x148c292845307da)) (q (w 0xadc6918251096a 0x19c4321867b0cfa 0xc4c35989d90d6a 0x19ec3538c6292ab) (w 0x65c13683408d4f 0x1ac418a860712da 0x24fc1b583710d4e 0x9b62a285a309fa))))))) (q (q (q (q (q (q (w 0x251435a840f12a9 0x24c47a43158626 0x92c5ba82b68d4f 0x255628186a70492) (w 0x25bc5788bdb0d69 0x26262f28adc92db 0x2b824cec5e51019 0x10dc07f4a298192)) (q (w 0x2ef43584a338866 0x1dce1f88772947b 0x11fa53dc4d51961 0x10743744aa795b2) (w 0x107630687530efa 0x1ad429382510b12 0x19f415b831108e6 0x2d9c32286430cf6))) (q (q (w 0x2c42568c4ff0626 0x1aca56cc89d0ce6 0x29f42ce4adb971e 0x20fe16e883e94fb) (w 0x9c41080271082 0x2bfe0f78c2a95c3 0x20223aec5a90eb9 0xb944294b039346)) (q (w 0x25b42c4887e961b 0x25b627f896f0d6a 0x271a5a7c31d10a5 0x25bc35a896d0b12) (w 0xbc458649c789fe 0x16e45e54b8f9606 0xd0435385289727 0x31bc0fb86f7032e)))) (q (q (q (w 0x57c07f87010e0a 0x3245c984b51682 0x251414982ab01b2 0x2f2e6408b7f0626) (w 0x3fc01282570e01 0x12d4514815f08b6 0x6fc4a282a91726 0x8d42fe81ef1796)) (q (w 0x95e6408b7f0626 0xe64372808b14b5 0x1b6c3a681f703f2 0x3fc38087050e06) (w 0x9bc3958af48e07 0x57c5b383410cf6 0x1d403985030312 0x62618989450e06))) (q (q (w 0xd541ad856d112d 0x8d408d81d10312 0x103c20686b483a3 0x3240e888588e07) (w 0xa4c16e82ab01b2 0x32045bf849108da 0x7920e8c3130e06 0x62400385a90e2e)) (q (w 0x6fc1898703128a 0x6260f08c86800f 0x321a38bc2a91639 0x32421b845706d6) (w 0x8d408d8717000e 0x6244df8c8116fe 0x2e3c08d825703a2 0x1e248846d15c2))))) (q (q (q (q (w 0x74612b84ff0629 0xce4188819713cd 0x36418ac72915a2 0x1d3c1d18293141a) (w 0xc5238bc3130e06 0x74438b89030312 0x2e3c08d874f0e06 0x2b841898293141a)) (q (w 0x1e003849b0746 0x2b5c0e8c54f131d 0x7bc5c984d909da 0x1e242b643158bfa) (w 0x21f42d4836b158a 0x36406487e9062a 0x21b443982ab01ae 0xc5466147178f36))) (q (q (w 0x2e8433d8af48e9b 0x3fc03a807302be 0x1b9c37086db0e0a 0x26fe0648b588f13) (w 0x26fc3c4899710a5 0x21f41b581db03c2 0x124443887170e9a 0x21cc149811b08da)) (q (w 0x271a4f3c79b10da 0x126c43c8af1169e 0x2e3c570800713ce 0x8c4ae4007998e) (w 0x1bf437b80db04a2 0x2a407f87010e0a 0x94437b40db8e06 0x190c51986b10e0a)))) (q (q (q (w 0x36e38180db08aa 0xada37ec0071a11 0x2bc435a89d90b12 0x257618984ff0672) (w 0x279e24d83a31066 0x136427681d115b9 0x7462fe81ef1726 0x2bd41d9808b0dd1)) (q (w 0x9444ef836d15e6 0x2c145b386b1037e 0x1c0c4a2867f18ca 0x208c2d4836b0626) (w 0x74441b836b0eba 0xc4c38186fd0236 0x20ac413846d15c2 0x14a21b6c491000e))) (q (q (w 0x1304493834112aa 0x1c1b687e3031e 0x1c0c4a286fd046a 0x1c4f38ae10626) (w 0x20c4003882515c2 0xbc45814007800e 0x1bf606c8b8286db 0x62606c81891205)) (q (w 0x65c1a080930a51 0x1c140fb86f70127 0x28a40af80ff0f12 0x32045bf8945167e) (w 0x29f20afc3130e06 0x346c68886590ce2 0x95c0c4815f096a 0xc4c003811b06da)))))) (q (q (q (q (q (w 0x9ba0afc46d15c2 0x1cac20b8341011e 0xb3a047c70315ea 0x65c1c9818984a2) (w 0x25741888af10d6a 0x1c0c4a284ff15a2 0x1d3c39481f78626 0xc4c0138c8102be)) (q (w 0x16d44f0415f95c2 0x9be12486a684af 0xd04294824b0d4d 0xb3e2818d068497) (w 0x115422983730bd1 0xae21b6c64b053a 0x20e206dc2b701b6 0x7dc5e0441789f6))) (q (q (w 0x31da0fbc31309fe 0x92c29486b104de 0x7443f1818f0682 0x8d4416878f0626) (w 0x9bc29444fb859e 0x36c0c7826f8682 0xc4c04982cf056e 0xdb40c7824a8127)) (q (w 0x24c322829f0d62 0xc4c16784fb106e 0x8d441688270f1e 0x2d9c483864c8127) (w 0x23a06dc67b0a8e 0x23a03ac0750a06 0x105a047c6b504a2 0x20ac04784f904da)))) (q (q (q (w 0x2a40f1845706d6 0x3fc51980050002 0x2bd4383871900ea 0xadc15c80f101b6) (w 0x20b4413878f0626 0xa6c41140019066 0x1f8c0e888370002 0x24c25a84c11a36)) (q (w 0x209c0fb8d0b046a 0x1a34013811b02be 0x21c2000cae1000e 0x7e438b887f04ae) (w 0x1d60fa8293037e 0x19ec183873315e9 0x240c2b1864d0cfe 0x32421b8a29137e))) (q (q (w 0xc5443e86fd0f12 0x21b4439868d0fd2 0x23e40482930f36 0x240c4a180250f11) (w 0x23c26080d71452 0x21e4586880900ea 0x1e6c43688730236 0x1d62ce80f112de)) (q (w 0xfbc047c1bf03fd 0x16bc57a887d0e42 0x21c42d0887f0d52 0x25b42c4867b04a2) (w 0x26d407d86b5138e 0x1d427f8a9115e2 0x21cc08d896f0b3a 0x2b1203ac79b10da))))) (q (q (q (q (w 0x168c52240938b52 0x36e30385c88153 0x2b840038b4f00e9 0x600088250002) (w 0x622003ccc51061 0x1c43b40758b12 0x332a000c00101ff 0x6260d3815f85ea)) (q (w 0x6240fbccd11049 0xdb6180882484af 0x412b43ef9102 0x105e013883e8003) (w 0x306c35a819700e9 0x32043818ad10622 0xc4c1498a0d0e9e 0x1d616e886109fe))) (q (q (w 0x105c00080270916 0x330c4dc8074832f 0x65c20b8001004e 0xd601a8bbe80eb) (w 0x403a848b10d5 0x1a844798988832f 0x1fec27586590886 0x105c68b87e2882f)) (q (w 0x1d60008075032e 0x1d603a81a719a2 0x330a0cbc6e70df1 0x6000848b1372) (w 0x21e44208b4f08b1 0x603a80270002 0x2eda013c5a913bd 0x2ab444041a78886)))) (q (q (q (w 0x603a88250002 0x60008835067e 0x2af203ac749072d 0x1d4542433f8002) (w 0x105e074893a80eb 0x6000833f1079 0xf43d5885d0f09 0x222c51187ca867f)) (q (w 0x1aca22cc35906aa 0xdda27dc67d09fa 0xeac0ed87010e7e 0x116c5098b270202) (w 0x310c294801d147e 0x2174069884910ae 0x1f1c42f819514b2 0x40600082cf05ba))) (q (q (w 0x9be1678b4104dd 0x320413781950f8d 0x419f81010626 0x2fca080c2dd05e2) (w 0x14c039826f962e 0xdcc36d86ed0e02 0xa5c14c8c891446 0x19ec3b040738c96)) (q (w 0x14c2b186ed0c9a 0x284a2e4cc891446 0x22c2e48643173e 0x654591885d14b2) (w 0x34c15581db0dfa 0x2fcc355864c8bd3 0x284c51185c90ac6 0xaac0ed85e9062e)))))))))) (q (q (q (q (w 0x217452c80730dfa 0x1ce0ca8b2301a6 0xc5e0f785fd1725 0x240c1a081f51775) (w 0x219403983131902 0x2964069804b062e 0x12dc3e389a5032a 0x12d416e8001097a)) (q (w 0x116419f8101198e 0x1ac2039cb7b0002 0x1bb402941018496 0x1cc668424b8db6) (w 0x13b430086a080e7 0x13642f28ce4862f 0xcfe479869f0d3a 0x4ea2e4c37108b5))) (q (q (w 0x243a2f4c435086e 0x87a2fecb371a02 0x1932353c1f50096 0x482354c88d087e) (w 0x7c4f246ab97e6 0x140c2908a59023a 0xa644ec89b51446 0x240c322864b052e)) (q (w 0x1e6c43688570556 0xdcc446429781a6 0x1f2414b887a8533 0xa5e03988770002) (w 0xc1a376c1db1201 0x158c4df46f98e5e 0x1bbc3af45638542 0x2c9c1d5842100a6)))) (q (q (q (w 0x116c2948123011a 0x1b7c38585e88843 0x21f411381db05b6 0x252c2fb874d047e) (w 0x62c42982e51012 0x9435985030842 0x116c42482a70c86 0x75c3cd886d08aa)) (q (w 0x43e4887b01a6 0x158c36e82da8bd3 0x21f4113801d03b6 0x17dc3a6823f0246) (w 0x1acc404894b0a42 0x214c33f82e5160a 0x75c3cd886d054e 0x13043e480d3160e))) (w 0x21dc00082970bd2 0x14bc07310f6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139653010686105),(3,14227767361),(7,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(19,499958389288804420),(21,887305894756647045),(26,564567156804174040833103331528),(29,1677885447),(40,1188963496839159812),(41,1188989885118226436),(42,1044941227429077125),(45,1031438677367636101),(47,1040457420286083208),(48,1044945626281050257),(50,900803498022609028),(57,76775054641742657115136053),(58,14462706768784740909078),(59,14942214005766452543494),(66,95668115996806),(69,35738288791561),(71,1324114368627269669),(73,454914145604149284),(79,527423212600541440821798543496),(84,60480052568134),(109,38387896264766051968630826),(118,4746623654401472823036973610664088),(126,1144019871287591057),(127,14228652116),(128,172883715090393995504348463188691789266950),(138,819742003801809042),(139,963857191877664914),(140,527417468764034219185229938824),(150,76775201828336747751743524),(162,5903669758649777143948),(164,53332622417941),(175,16911966261),(189,139653010940059),(196,2064449),(198,68916741670855888258506900),(203,1825629815405912092242252031639556),(204,1582186419313723367543556622385158),(205,1947304459941199242945950717706246),(206,314468205850267247214774861862),(211,1139531116745236628),(232,1139536611417235508),(251,16913006656),(254,1324087980348203042),(255,1324114368627269666),(262,1035927981531652258),(286,1153027619761135750),(293,178283314187578071569095770116),(299,2064576),(300,131407210209416),(301,126456052408487),(310,11602052032729469454378920938252059027753434120198),(311,5638824335903586373582512766197769),(313,869292046472691846),(314,97318390186118),(315,8560190076241860485272),(316,11879563398),(318,55529229951005),(319,95118897062021),(321,995364242830393397),(323,9445881507354093740233),(331,628950012780160018648576540725),(332,982954919705794484848919207942),(336,549493036313698323),(357,104465886920854),(359,572010485164548127),(361,74356059173768195860537478),(369,8389140532),(392,436896996973273119),(394,9335083931176428347456),(395,1139548158436941981),(396,119686534117683002794442758),(397,572010484828954679),(410,140200014921903),(411,1148522920622030982),(412,38387158345452511361040446),(413,435807185773713844138603446325),(415,9445872513894505971736),(425,3286111874179291240596150509764612),(427,117656267792451),(430,887298196832829572),(431,109412279795844),(432,950348591616016516),(433,1022406185653944452),(438,105561505398813),(442,11953868503918762827780),(443,11953940561512800755716),(444,11953940565911115702276),(450,1044962120431427623),(453,954875284611965060),(454,1026932878649892996),(455,1026937276964839556),(458,179226167279687),(459,179227241021511),(460,179227241136199),(462,14362935495),(463,15436677319),(464,15436792007),(467,2693544428269966901268),(468,4460688068078809726915169061851819083729092626),(474,1148557008704413910),(478,74357535088955371766227094),(490,14942340130748496445506),(491,1139539363417579677),(492,923326993851793540),(495,1153060608667295901),(496,9113493306615820222627),(497,986377388634980484),(498,1058434982672908420),(500,128657491853447),(503,138551350525981),(520,968378385771675801),(521,572010484829003828),(522,8449581680389965529241),(523,567045152502920110435028082822),(526,151102985252886795056965713345359145844742),(527,436899746289295377),(528,29319845709387882234544132),(535,1008921229187940496),(543,14647120165776485146642),(551,3837377677628765667349),(556,116558433640501),(558,8560320693827207323812),(568,31435871780660140518457367),(574,999917878962077846),(577,10470006837),(594,1926992330709070757955680631570436),(597,106114751643782),(631,65287897906425673499992114),(633,9076770979996205891679),(634,995408229403304106),(635,1112518865702125732),(637,69825498669118),(644,12913288357382577635358),(648,1044961020786090148),(652,1008928926708973726),(653,1144037465621479582),(654,1144036915530088606),(665,106115086336028),(681,129208120172745),(684,1053968771944571042),(687,824255500577439880),(689,36875964123387486634549267),(700,1062976521021980845),(715,9408947490108898730150),(716,1071984270166769830),(718,34088551882774),(726,1062976521022021796),(737,414377900465856589),(740,454914145604182036),(751,269902968788186869195566759980),(766,77380587633864480019611848),(767,8560320691627646886052),(772,572024230066503727),(774,1648378493627318318),(775,1648386740300103726),(781,1148547663124029610),(783,1144045712696983726),(790,139105000038620),(791,7121222426457827123345),(837,628949711360208715355773780100),(840,3837377677628564643910),(851,1044931881579372553),(852,540388671385284996306840201641253796888580),(853,3579091706258489786385),(862,1153061708313116862),(863,7674638256168789745804),(875,207996898847158477818741964804),(876,14352044320389790793794),(877,14499438098204019703812),(878,1825580282690812405835944039596036),(879,14647012050793696116740),(880,14794586003383372529668),(881,14794766178158820032578),(882,14610172612439680614406),(883,15089733908562725355524),(884,15089787958356128956422),(886,1182076984553898236176748768062234628299210756),(887,3350793),(888,14351918195407746891782),(889,14462598659850004201478),(890,14757800630218742456338),(891,14794640053176776130566),(892,14610379787920023584796),(893,4058752127205888016406),(894,454910295165779973),(897,8523472958),(899,3350807),(900,27204003916433218269806615),(903,3350811),(904,69827175915551),(906,3285285),(908,3350821),(909,10883876259756947587076),(910,3252519),(912,3350823),(913,3219755),(914,2251510887994791519974630409420804),(915,3350827),(916,117653516066869),(918,3219773),(921,3350845),(924,3350847),(925,89070240825351),(928,3252549),(929,3285317),(931,1108014716520554662),(933,3252551),(936,9076766462650871070867),(937,33551602663466231138893870),(938,14610298737421724516418),(939,141304223744096),(940,3187039),(941,15053020595190753755202),(944,14499618272979467206722),(945,89070240825423),(946,900808995714924616),(949,774708206148550700),(950,1144003375592931454),(952,633895425966095133300089233584),(953,307042076882473918948337795116),(954,71032730632416633300484259),(956,1026909785281298532),(959,729668911339962396),(960,1035916984536039526),(961,963859390498111574),(963,729666712316706840),(965,954852191243370580),(971,3984965149813551734804),(972,1148557008569901229),(975,89070240825396),(977,864780198695960640),(980,1053962173263822902),(982,1134996176338190460),(998,9445872497404179644460),(1001,1139548708125474840),(1010,10469515317),(1013,14362001473),(1014,6752287540035162652805),(1017,1053962173263609884),(1021,9335025395928627650713),(1026,584376917811004681323682136212),(1029,30830265051100522454581254),(1030,1053962173800874068),(1033,574473094970082794893888233608),(1036,139104126533676),(1038,1067479014090506284),(1044,990909029164671124),(1047,9076622340864584392851),(1057,100063745957947),(1058,1130522268021588116),(1060,50583239335955),(1067,414377898519330841),(1077,963840145755742260),(1079,1416263395516071695166875080784786096824303620),(1082,1026932878649893005),(1090,7674638256168252833925),(1091,1067470223769706644),(1092,123708011577501),(1094,14647012061241271173124),(1095,1139536614571810964),(1096,619044377030187124733630783666),(1098,67103352950441143751065734),(1100,106115624181920),(1101,1130524467246309524),(1103,11544002625),(1104,14610226646838981910546),(1114,8560329705974398525551),(1118,1139541013557887076),(1120,3726467505962992566307),(1122,76776124651994073097543806),(1130,71335183677961896250147016),(1134,135252682399907),(1140,8449599696438547857609),(1141,423386197889835030),(1142,16980598910),(1143,391858252256043033),(1144,127005875372168),(1146,23575861470594266571079686),(1147,1153052362330136749),(1148,109959551975489),(1149,1153052362061652113),(1150,64986884071755370049175686),(1151,2150158270771006118228631549427716),(1153,30240126828564),(1154,16980123838),(1156,1153051262348198033),(1157,109955994984477),(1158,8707917141872414662796),(1159,139103724937412),(1160,1139539363417530426),(1161,95668115996730),(1162,23576710020813959689478148),(1163,1153027620230914201),(1164,9076798002144061595846),(1165,563017030879158357),(1166,1139548160517644445),(1167,9076798002144061595798),(1168,122604070322286),(1169,572010485164728352),(1170,1108016365720871078),(1171,436900846606229533),(1172,9076770979996407218326),(1173,1139541563179401409),(1174,1153060609606721693),(1175,2150158270771006118235229424582662),(1176,572024229194063927),(1177,1153052362061512897),(1178,1153052362330144961),(1179,89070240825402),(1180,7859114700806403817619),(1181,567045152502920110435027959940),(1182,954858789118541908),(1183,56631627382820),(1184,869289846979723400),(1185,436895897662758932),(1186,4161200135),(1187,8449514106052710547592),(1188,1153060609606852781),(1189,11878793260),(1190,9408839395470833500310),(1191,8707908161613006905520),(1192,15369347208),(1193,47834460618772),(1195,990912329042010260),(1196,140754468946093),(1197,138546786967581),(1199,17114833116),(1200,628947897159993720095179522198),(1201,1044941228704391304),(1202,106115154436246),(1203,9335106466769972928608),(1204,4612122914324044087316),(1205,104465886896278),(1207,34088551882790),(1208,140754468774052),(1209,574469467638996418572978274436),(1210,1044925282630762540),(1211,135252212474006),(1212,8560320698775009566884),(1213,8412580045369423429668),(1214,140750441808031),(1215,1139534413736288409),(1216,16911966237),(1217,8523368657784919367830),(1218,4362502173),(1219,9408979015304679530630),(1221,1153060609606656197),(1222,1153060608398721197),(1223,139103590695076),(1224,1139538264443338925),(1225,1062977070912282820),(1226,1044961019913592968),(1227,69822948237334),(1228,16912842817),(1229,127555094233224),(1230,9335119974269716103252),(1231,127555161317512),(1232,1148524020670529670),(1233,94562362499116),(1234,11543257141),(1235,9445872500153563455641),(1236,1130533264211648676),(1237,9408852909017017884806),(1238,972888033719361672),(1239,532509),(1240,85766269476892),(1241,10469515292),(1242,572024229395619902),(1243,139101174366368),(1245,563003285440069652),(1246,58337164622344032837402711),(1247,46733808017427),(1248,109955995050013),(1249,1148524020133937302),(1250,138546787131437),(1252,118209782268051),(1253,8523395679382683590806),(1254,8707908163813708046537),(1255,1044940128723001480),(1256,9060720693),(1257,128657491853370),(1258,572024230066839646),(1259,982954919004746136508650536964),(1260,69825297104947),(1261,468414498119122961),(1262,51682885672982),(1263,499958389490360388),(1265,59380540940324),(1268,486445941273698340),(1269,38387453524891685003911241),(1270,1153051260939215024),(1271,9445881511203122495678),(1272,8560248627436069265541),(1273,8449581680390569140357),(1274,1062978720045375689),(1275,129208187396292),(1276,129757876101283),(1277,9076811514592278274246),(1278,9445872507302671352016),(1279,1044961022799683717),(1280,1139531116543770772),(1281,8449599696438547857613),(1282,13490241681),(1283,1108012517295579315),(1284,1582186424452580546205703156662278),(1285,1153027620230865041),(1287,1040457422434017446),(1288,9076766458802244731033),(1290,783714856385847430),(1291,14631002263),(1292,968391031162069145),(1293,6494001601654664929431),(1294,1153051262549885121),(1295,382835108740366361),(1296,108308070047764),(1298,129757876101284),(1299,139646432976949),(1300,50583239565331),(1301,454914145604149268),(1302,3837377677627759034388),(1303,3726679198787327729689),(1304,3726679198787327926301),(1305,10256772556582583205911),(1306,3579096243393221804052),(1307,7969961829224420925593),(1308,486445391383535689),(1309,50583374045252),(1310,21103725691283559320436038315513348102),(1311,50583374045204),(1312,1108012514678333618),(1313,9334975835989278490781),(1315,436899746758762521),(1316,463926292795432998),(1317,391847256133091353),(1318,414377898519330836),(1319,1153052361323290800),(1320,67626139820052),(1321,563003285440184340),(1322,70126220906306276448305305),(1323,1130507972357013670),(1324,382835107532316680),(1326,126450682830901),(1327,30240126844950),(1328,1153052362061488304),(1329,140750441922733),(1330,869299743725060230),(1331,1153060609606779085),(1332,9408965504506401276067),(1333,1148545463832297670),(1334,83018967040070),(1335,1044945626281066649),(1336,105014568083506),(1337,572025879401341013),(1338,69827377741886),(1339,1044945626281066641),(1340,572010484829167638),(1341,9335106469518751998149),(1343,4482947375374627096552869110947985),(1344,140750441922720),(1345,9445804952208547651729),(1346,47834460635158),(1347,67626139820100),(1348,1053962173263740972),(1349,1062978720246833316),(1350,129208187396260),(1351,15772459172),(1352,436896998315434013),(1353,463918596079820822),(1354,140750441676945),(1355,7969961814378463568008),(1356,743144521755697177),(1357,2555776748051376657561661292544006),(1358,9445602261084298018950),(1359,131406605836410),(1360,9076793500193768792262),(1361,131404458352762),(1362,69827377856604),(1363,609133602681357536389220491319),(1364,1107989974220161199),(1365,972864940955304072),(1366,105561505398837),(1367,5192881226988386567067845855559722),(1368,7969817686545936883848),(1369,127558718357677),(1370,1153027620231053345),(1371,3984965149811403948052),(1372,1071983720276877478),(1373,7969885235041178214486),(1375,3579091739247999885385),(1376,8449410519962276364451),(1377,81917307691044),(1378,3837377681477190885412),(1379,139646433468469),(1380,382836206641291283),(1381,423386199433338905),(1382,8781695141208057897161),(1383,77380661308244735987212448),(1385,495453140528439334),(1386,1148524020133920928),(1387,1053962173263904832),(1388,138546988474418),(1389,4381532852081638356040505637715991),(1390,128657491853364),(1391,140754468700212),(1393,1139541012483932224),(1394,1139541013557887020),(1395,1024045),(1396,2576128492272046993798200480104454),(1397,140754468700333),(1398,3837377677628094578708),(1399,463926291855884326),(1400,572010484829167686),(1401,2576128492272047016320048250077190),(1403,17614238568164229386743440200291106820),(1404,572010484828979259),(1405,140754468831325),(1406,83014805782536),(1407,1112518865903722669),(1408,1153027619761160326),(1410,69825498406943),(1411,53332421550100),(1412,74357461333496025029214354),(1413,140754468798693),(1414,105557411668013),(1415,9076843046387409870887),(1416,8187830322),(1417,8523825231),(1418,262469585527588075253608267780),(1420,1139548160047939757),(1421,141304223744064),(1422,5704802324),(1423,463922444504809545),(1424,46734747738132),(1425,6510207008),(1426,75566940325728392431321220),(1428,572010485097603104),(1429,572024227046498351),(1430,283744370790965268),(1431,118479416146543790589607942),(1432,139105066909748),(1433,139104126533684),(1434,1139548708125802560),(1435,1153060609606852828),(1436,1135035763589218428),(1437,1062975419295498403),(1438,12214222855),(1439,6174711875),(1440,6510313551),(1441,4686022466316049661978),(1442,572024230267805751),(1443,12885925941),(1444,1071984270166646947),(1445,2048768509300306193827614299308036),(1446,477897147109416773485173669941),(1448,1153061708850094302),(1449,3837386685926659637270),(1450,486447590608248900),(1451,549493036313624595),(1453,549500184615862322),(1454,3984965149814021595204),(1455,140750441783456),(1456,130857454854279),(1457,572024230268117079),(1458,1024065),(1460,1022435876964696212),(1461,77078097811945552831226054),(1462,70126147119328882098208916),(1463,14499438109751106387972),(1464,887309743919513732),(1465,15504023725),(1466,69826370846771),(1467,68916889258320926755881160),(1468,8560302678878136598664),(1469,123151745294389),(1470,38387305919409498479984711),(1472,138546988941435),(1473,454892702778163205),(1474,1026937276964839561),(1475,7859258841836089974932),(1476,127005875265686),(1477,74357719596934553291792550),(1478,1153060608197492862),(1480,609136625549371930726565593222),(1482,3579060193705750372372),(1483,140754468642874),(1484,140754468700379),(1485,1044945626281050265),(1486,9076667379610173989008),(1487,572024229395415071),(1489,140754468831467),(1490,959355791609077812),(1491,140754468831443),(1492,572010485164728400),(1493,1153060607592185900),(1494,140754468692181),(1495,4058752127208774099017),(1496,423386197889835033),(1497,7969952822025367265413),(1498,69826371108955),(1500,4058752127208035762198),(1502,2576170576490284032236265043787782),(1503,990910679707459780),(1505,1148553157863170223),(1506,51682885673030),(1507,74357571995958167096451285),(1508,609131789255712101706524459157),(1511,68726725304412),(1512,10469515323),(1514,127556570628229),(1515,609136625549164748650830676101),(1516,4612122915425703338009),(1518,6420174086915128082565),(1519,972894631594459229),(1520,1062946280693801093),(1521,1112507869512106132),(1523,118780098020886115820675078),(1524,47833453846550),(1526,900816142943199364),(1527,8560226109437932765329),(1529,53332622319625),(1530,1153061709118496927),(1531,1148545463832068262),(1532,1067478470241067140),(1533,1153027619291373721),(1535,1044961019443609733),(1536,9445872513899808121045),(1537,8707894644217054699668),(1538,125907571703941),(1539,16912842811),(1540,1135001672419336245),(1541,1044931882184147077),(1542,127555161342085),(1543,563003285104205849),(1544,6383321136662450339974),(1545,68916741670855888258367620),(1546,69827377872990),(1547,707149264204234897),(1548,1107986125593821343),(1550,5977452229146031833140),(1551,999917328065290387),(1552,564567156693471053444235296900),(1553,1153060608667132061),(1554,995351048690933780),(1555,1044945627421900945),(1556,127008962560183),(1557,1112518865903722660),(1558,1153060608600146093),(1559,486445391383437348),(1560,1112518866104737967),(1561,3837377684774920298501),(1562,1153061705292710022),(1563,9371846778646071795783),(1564,1153060609606901933),(1565,8449581680390569533588),(1566,463926292661215268),(1567,139102986444973),(1568,71335183677956398759051412),(1569,414377900465627161),(1570,1135037412856406140),(1571,1135037413594972284),(1573,140754468946155),(1574,17181450400),(1575,71335072952453210844725380),(1576,1067479020399337635),(1577,995386233062858777),(1578,13540261456164526620678),(1579,69827176415279),(1580,163423802844805316831514509316),(1581,140754468823260),(1582,12953567392),(1583,486444290798067732),(1584,122608365330557),(1586,69822948237350),(1587,140754468946125),(1588,1139541012483776675),(1589,1031445275377049801),(1590,391847256133115929),(1593,1148541615004516551),(1594,8154415749262129758261),(1596,8449622213886928822429),(1597,30239120105491),(1598,486445391383273517),(1599,90716957892709),(1601,12064467880474358890500),(1602,15089995133836471926812),(1604,3726625153942532038681),(1605,1053963823134769180),(1606,9298212976966775767068),(1607,8449599696438547783828),(1609,9335106465120168443968),(1610,9076816020391130185906),(1611,127557375934609),(1612,138551351410741),(1613,47833453600787),(1614,1044962122512498861),(1615,283744370790965256),(1616,9371810781189899534471),(1617,1108004270019068039),(1618,1148557009979482332),(1619,70730204146716229030150216),(1620,77078097838972648086167718),(1621,9408979025750845300893),(1622,1053968771273293926),(1623,8634058123378244501636),(1624,1053968221517553861),(1625,101553347939368097936900112),(1627,1053962173935091798),(1628,1134992876326314037),(1629,77379554490086765215948960),(1630,855784545118765200),(1631,125348218314781),(1632,9076843046384524746928),(1633,12886179893),(1636,89070240825409),(1637,138546787131445),(1638,116556621840437),(1639,138552827101237),(1640,16913006645),(1641,140203236311206),(1643,114905475416096),(1644,905319193217540233),(1645,9408947463717465038992),(1646,1040432129840840838),(1647,1053967671761666148),(1648,3837386685926861209608),(1649,65289927142855976902885510),(1650,1053962173263577112),(1651,1040423333747884166),(1652,633901773896649346618704527575),(1653,869290396399902854),(1654,42208120937321059761590064915854639254),(1655,74357461171357093333246086),(1657,8781713156152967176329),(1658,76473192162267170082062360),(1660,79792941346134117385961476),(1663,8449581680390435315910),(1665,16913006716),(1669,1409089),(1670,5152341173534742342002605238239382),(1671,729669461565677652),(1672,139104999932077),(1676,1139541013557887028),(1681,139105000005852),(1683,314473646016451012196487979058),(1688,4686026994657910317094),(1689,6752080344761529720905),(1690,6752080344761731047497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474453,get4 s2474453 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474453 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c155829510a5 0x1cc43b80010f92 0x1c163008ad68bd3 0x64c091826f0239) (w 0x158c36d87010de6 0xc5443e81db03c2 0xc7c19082e51012 0x214c661867f063a)) (q (w 0x34c3cd886d10e6 0x1cc43d88770f92 0x9be2f482970002 0x1ba4574875f1965) (w 0x22040698968852f 0xc56000887b0f92 0x3054250839f09e5 0x13dc2e085ab0b6e))) (q (q (w 0xfd443e85df0afe 0x21e421883650ace 0x2f645838a5308b6 0x21b4439891b0ba6) (w 0x12fc17f867301a6 0x75c43d87c910ee 0x21dc1378881062a 0x1f0c039c00100e6)) (q (w 0x17d4351426f8002 0x28f2190c4ed062b 0x18e4401860504d6 0x20dc59985b903a2) (w 0x24c20f84190836 0x209c3c782cf0a52 0x9ae1348835105a 0x2bda0e8c1d11a15)))) (q (q (q (w 0x15242a380d1018a 0xdac2d4856d145a 0xd0413581d1106e 0x65441688270f1e) (w 0xc3c411426b906a 0x402135c26b083f 0xb3c411867f05be 0x13ce41a882d0f1e)) (q (w 0x149c35a85c10ee5 0x2ca44f1826d0476 0x1ac432b88b48477 0x208c685867f1a22) (w 0x8ec41c83391066 0x13cc25a81d1106e 0x209c3c7868d0682 0x20ac2de8835105a))) (q (q (w 0x9bc0ca826b083e 0x10820e8c073106a 0x13044a18123003e 0x7443f180cd0477) (w 0x1cc41a826f032a 0xc24399875a83a3 0x9ae33f867b0cfa 0x9b61358b2b11e9)) (q (w 0x2cfc32185c304d5 0x9b6381826c84df 0x101c527825f1219 0xb3c080430989ea) (w 0x20ac04988368203 0xa0431f85bd0b72 0x26642e985290832 0x65433984bf1236))))) (q (q (q (q (w 0x1a5a167c7c31076 0x175434b43398bb2 0x1acc206810089e7 0x13d617c89c48203) (w 0x1cc0e886d5059d 0x17cc31f41d18002 0xcf422581d0859f 0xc41c541d18d4a)) (q (w 0x149e528810089ef 0x9ac359850304d9 0x22c29384c1097a 0x9b60ca83410246) (w 0x406080826f0a51 0x8e60ca82390681 0x1c0c11c8b1d04d9 0x112c039841e84db))) (q (q (w 0x1932137c6a5067a 0x11340e081c304d6 0x3440808c59097a 0x8e413680cd018a) (w 0x209c416826f032a 0x7445b287c30f1e 0xcf422580730002 0x2c3c35840c58d4a)) (q (w 0x644379410198ca 0x112c03988348323 0x31606286a5067a 0x2ee20e0c66d1481) (w 0x10cc58f41c38d5a 0x8e62e989e283a3 0x4e2135c0df1839 0x184042426d80ba)))) (q (q (q (w 0x2fa030c5bd04f2 0x872086c10d027e 0x16f413c8061040a 0x9be4c5838e827f) (w 0x107e1aa835b0ad1 0x113634186850fe5 0x149e00a800f194d 0x28420c2c1850321)) (q (w 0x131c19c41918cde 0x158e5b782b88673 0x26422e1c05d0435 0x100c43a45e98a9a) (w 0x1c2e2f78c468e03 0x207238bc5f71889 0x13744b3472b8ab6 0x1d362d78c9c8e7f))) (q (q (w 0x2eca3a7c655140d 0x104405475d892e 0x436152810c8ebf 0x313a3c4c6c91869) (w 0x124452a47ab87b6 0x165e33385968f97 0x33ba405c6551981 0x4c608481d8cda)) (q (w 0x21760048bdc907f 0x2f5a43ac5af1721 0xd6c5a548b58012 0x1dce204877286b7) (w 0xa5a20ec40f0839 0xff435142979682 0x1a0465543fb87f6 0x23ce3678b0a87fb)))))) (q (q (q (q (q (w 0x336a3e5c5b50f95 0x19b443a48f58cd2 0x22d633688b490eb 0xae22d7c5af0bd1) (w 0x59e0b3816513b2 0x2c922f4ccc30fc5 0x292a480c00f002e 0xfc2c7490796ea)) (q (w 0x168c45540418082 0x15c60949558b4e 0x31a4350495d80c6 0x25b62fa87d292cf) (w 0xf7a4c4ccb108c5 0xdc1ae43df8bee 0x16f413c899e9373 0x25e420b8b6c938b))) (q (q (w 0x90220bc3810b76 0x906380838d0802 0x3dc48383850579 0x100621c8474870b) (w 0x292a483c6ad0b19 0x1c0423549c797d2 0x19fc56d899693c3 0x279e075815a93cb)) (q (w 0x15d24e3c0f7138d 0x13a42344a078be2 0x1cfe341873e941b 0x196434186851311) (w 0x2bc08e446188c2 0x13fc5d840af8186 0x406287d49313 0x269a508c6a5067a)))) (q (q (q (w 0x243c349a78d9a 0x25b43514a138022 0xe6c419496d8d3e 0x8d46854a239072) (w 0x1f8c1ef8802947b 0x28f44d883df8d9a 0x26c65088189135e 0xb744d884e51755)) (q (w 0x26bc51e86cd07be 0x2c2a1efca110312 0x100c27b49b18b6e 0xa04122851109ef) (w 0x26642dc85f303de 0x13943668aea9423 0x6242f48d0b1483 0x29164d780c5067a))) (q (q (w 0x22fa2b6c35b0ad9 0x2302527cb130ce6 0x71c15d422b8456 0x23060ca8b22838f) (w 0x294e2058bc5116d 0x71e5b781c70c99 0x294a52ac1611659 0x1a044344a53881a)) (q (w 0x172625e85c894b7 0x138e3ff84e311b5 0x115253ec0151201 0xfa453e4abd886a) (w 0x1aea568c31714fb 0x2f444114adb8d86 0x2bd63618aea95c3 0x262e4c585fb1325))))) (q (q (q (q (w 0x28fa4c9ca271079 0x143c65d4af7819a 0xa1a581c6c70852 0x179445e42878d8e) (w 0x186e2f2861a961f 0x256258bc42b13d9 0x17945724b1d8d86 0x12dc228856c95cb)) (q (w 0x1bf4210456d897a 0x2b9416f8910964b 0x257c34e84d90bca 0x29140c488ed0d86) (w 0x6244768b1c85bf 0xb7e16f889f148a 0x264a4ebc1e113ad 0x2daa16fca4505be))) (q (q (w 0x7746174993890e 0x1a0465245db8bb6 0x2c9e3298468948b 0x872595c0f10b39) (w 0x8246694b2d83d2 0x281e6588a069697 0x16f40f783810a21 0x2b3e2438ace969f)) (q (w 0x1b023a8c2a50ea1 0x17ac5454b598cb6 0x70432f859a8bd7 0x339c2cb4a8b8412) (w 0x14e40b8839f085a 0x2d445e38acf050e 0x25343338ca31326 0x165e243850f0882)))) (q (q (q (w 0x25362078c550c1d 0x327a4c9c3f30ad1 0x169c2c7416182c2 0xbb44294acf8726) (w 0x2d9e440880916a3 0x1de25b5c4a708d1 0x2d9a3bcc7810b46 0x1a0435047819332)) (q (w 0x2dd61038ca89333 0x32406c856d1589 0x15b61b585a9145a 0x37405680ab0c99) (w 0x2ae08e81210036 0x20fa167c5b9059d 0x38c3d1483f8402 0x3ec3af4ac581d6))) (q (q (w 0x2a6a5bfc47508e6 0x38c6614b8f849e 0x209401981e70f46 0x70e0e184789723) (w 0x20945c9cb0d1011 0x17ec234857d1722 0x19643418b351926 0x1a04039457d8cae)) (q (w 0xba460445fb91da 0xb3450283369723 0x135467a4ba18cd2 0x2ece27f84789763) (w 0x13ca5dbc42b0c79 0x1cc44144f38cea 0x75c0ee89749107 0x1c162f6870492eb))))))) (q (q (q (q (q (q (w 0x4825ddc0cb1729 0x1932027c04f0326 0x19fc5a24bc18cf2 0x279618e89e4968b) (w 0x13745e3c8ed0d3d 0x20225e5c51f0eae 0xb9c40347058e0a 0x20ec17787e2979b)) (q (w 0x2f4c2418cb897a7 0x27fc0f4835e97a7 0x105620b85bb082a 0x1e743c882f50f79) (w 0xe0c1bd8cae882f 0x26462dc899097af 0x2f6622481050901 0x2f6e2d9880b0381))) (q (q (w 0x193202ac1f100a9 0xe3a5eec2950cfe 0x2018c0310806 0x111c23d89fb0a2a) (w 0x25dc04f813493f7 0x122c337810b1432 0x16d4110409f80c6 0x2f3c2b54be580c6)) (q (w 0x2fa6367869c979f 0x2cea076c4cf01d9 0x17c40074b3b98a2 0x1ac4f34beb8bc6) (w 0x2fc6174886693cf 0xa8c10085c311e9 0x291e2608a468b87 0x1b6428483230c11)))) (q (q (q (w 0xddc39e87590de2 0x23407a801f07da 0x29442928a470756 0x48c08e8943160e) (w 0x32b21bbc4c1019a 0xa1a1d5c6850d06 0x23aa143cb031356 0x3d408e8a5502c6)) (q (w 0x14262e98aa482c7 0x1826214849319fd 0x130c29481930dd1 0x13f4281841d0ea6) (w 0x24c2374c60d0efa 0x16dc4e6473d8cfe 0x1df652e88388eb3 0x17bc498c6cf0d45))) (q (q (w 0x110424584649357 0x308c1d5869c948f 0x20e21d5c5ef0d9e 0xb9c4334a5d97e2) (w 0x297447283ab0ffa 0xeae3be887f1072 0x2ffa581c2011659 0xeac46f4b2d80ae)) (q (w 0x33ac5e188f48757 0x1b2456a86691416 0x297447248df8516 0x29763be887f0d9e) (w 0x13ac46680d31455 0x2fec57587db096a 0xb943fe88e51036 0x20e443382e705d2))))) (q (q (q (q (w 0x21fc52e828b0756 0x2a6411f43ab8efa 0x18dc4668cad0b9e 0x12d427584d909da) (w 0x2fec57585f70fb6 0xb943fe88e51036 0xa2c41c82e705d2 0x16f43be887f14ba)) (q (w 0xeae43383ab115a 0x1d523bec491152d 0x4ac4b247db93ae 0x17b448e412b99d6) (w 0x259467547fd95a2 0x1df6031810b0efa 0x2af451481e10dd9 0x244a376ca4d08b6))) (q (q (w 0x206e03f80790102 0x1dfa41cc2f10f19 0xba43c8486785e6 0x22b640d887f8f7a) (w 0x1e8a466c44307d1 0x4400488e59992 0x18041f44a298026 0x24b43518c2d0d0a)) (q (w 0x13641f44a5d89d6 0x1b3c18b869f1872 0x1dac3bf82d10cb6 0x11400882e505ce) (w 0x1e5402380130012 0x206c5148791115a 0x2a5e173877e9453 0x256632786cf12b1)))) (q (q (q (w 0x1dfc54cc2e70f21 0x206c00980090022 0x1ecc1458888957b 0x2af433787af136a) (w 0x11402382cb0616 0x206c33487bf0cfe 0x1fc65087951452 0x1e540408a290cd2)) (q (w 0x1ef44ac876a8f2b 0x1dfc3c8830105fa 0x146c2538a471a1e 0x24a423e86670002) (w 0x4403f8049008a 0x1ece22580130012 0x1e743de86c51755 0xbcc173830105fa))) (q (q (w 0x222661c83e89037 0x1dac33086530ff9 0xbc43fd81a70d02 0x4c40d487a3082e) (w 0x24022801101ce 0x4c63c880430026 0x139c26a86c51111 0x1e743de8a5b0ed6)) (q (w 0xb9c18082fd1036 0x44098877f05e6 0x4c63c880130012 0x1e543fdc73d1225) (w 0x13fc03f80790102 0x4400c81310f7e 0x1ecc3d780130012 0x28fc55d85248263)))))) (q (q (q (q (q (w 0x1daa3d9c049008a 0x243c882f115ea 0x1e8c00080130022 0x12fc3bf87bd0352) (w 0x1e2c00c84b50982 0x4c00880090262 0x16e455988388ffb 0xf1c3d2836b0f6e)) (q (w 0x1ebc3d18a3b06ca 0x10643bf847d0352 0x149429480d709f2 0x1140c187fd0f66) (w 0x1e4400c80490086 0x4400481310f16 0x10c02281370026 0xf1e362869e8263))) (q (q (w 0x114329865912c2 0xd4a3d2c07f0092 0x1e44481801d037e 0x192c21d82bb049e) (w 0x224290847511d6 0x3dc0b1811f023a 0x1e5400980090022 0x199c3fd87be8f67)) (q (w 0x20403f80791252 0x11423e84f90f2a 0x1b3c34f47fb8092 0x1ef43d28ca30c9e) (w 0x1e2c16f84bf0f3a 0x2400880190ff6 0x1aea3d2c4b50026 0x265c3ce876d0d92)))) (q (q (q (w 0x240088937061a 0x146418587950026 0x1e943d780f700fe 0x4c0988a130f2a) (w 0x1a7c362876c8ffb 0x2b2c3ce87bd09fe 0x1b163c582df097e 0x30425a87fd12ae)) (q (w 0x1e543d287af0f66 0x4400c81311426 0x23b23fec0130012 0x12fc56587bd09fe) (w 0x24008889b0f16 0x206e25a87950026 0x1e4525829b1225 0x20e63ca808100fe))) (q (q (w 0x119436248898f5e 0x206c44487fd0ca6 0x1e943d787b30182 0x240088019096a) (w 0x1e5400981311426 0x28fc06987908d8b 0x4c0988a130d8a 0x1efc18d89128f4b)) (q (w 0x9c2d587b68f67 0x10743af8b61074a 0x2d8c30285890f72 0x11d40c986430872) (w 0x2ecc19289230a46 0x93c3d0803909fe 0x31b407b82930576 0x64c29440278f2a))))) (q (q (q (q (w 0x10e60678b82874b 0x474090801b0dbd 0x2a6c19481930e6a 0x1cd63d087a70072) (w 0x1dfc1fe89d10f79 0x1e44013876d1776 0x2400880190f3a 0x4c450987950d8a)) (q (w 0x1fc3d2893d0026 0x244a3d2c0790102 0x20403f8079061a 0x924379430d8f2a) (w 0xc3415e85630682 0x484294801b011a 0x1e940ca8311023a 0x1e843d3803901ee))) (q (q (w 0x284c00480110032 0x1b143ca80130262 0x146c25381548493 0x10c4621417b82f6) (w 0x4449484810f16 0x1240098009008a 0xc34333817a861b 0x60c0c5877f0f22)) (q (w 0x1ebc23e84f90a4a 0x1fc02480450492 0x284c00480110032 0x5ee36280130262) (w 0x1efc01387fb0f5d 0x284c00480110032 0x9e36280130262 0x2ca124c6670619)))) (q (q (q (w 0x2a6c1a982d70876 0x6fc044801d032a 0xaec08f811d049e 0x1ebc07b816318da) (w 0x240c01386a50492 0xe43c880ef0526 0x2400880190f4e 0x1e5400981311426)) (q (w 0x24da013c0c10d8a 0x4434387bf0636 0x2ce3ca80130012 0x1dfa013c02702f5) (w 0xfa4177837b141a 0x1a0434487bd126e 0x196400980090022 0xeac2c482ba8263))) (q (q (w 0x181423a8b8b0c96 0x1efc5b184ff1766 0x193c33880b30262 0x1e5407b80470cae) (w 0x1ee42da8b608167 0xaec5b185890c0a 0x2ecc23a864b0c86 0x4c63ca80f709fe)) (q (w 0x2d8428c83c116d5 0x1854332807f0d82 0xc2c01387b902f7 0x278c01285688493) (w 0xc360c986aa85af 0x29540b0801b0495 0x1e420b0c7a10072 0x1e5400d801d1206)))))))) (q (q (q (q (q (q (q (w 0x47c06787908497 0xc340b083530496 0xe8c236824903f2 0x9c05981310eda) (w 0x4c00480110032 0xaec127843b0862 0x1e543258a4b01ee 0x1dfc1fe887e819f)) (q (w 0x6540c5879d0652 0x4c00480110eda 0x93c01c86f70e6e 0x6c02941618f4e) (w 0x1bac0b0811d0242 0x93c3d380390de2 0x5ee0bd802680a7 0x277c2b483f71629))) (q (q (w 0x11a41b283810f6e 0x10c43d380391772 0x11a2124c4b50c8e 0x7e412487790702) (w 0x14a425a817b0756 0x474090801b011a 0x140423780530326 0x292c15d830b019e)) (q (w 0x3dc23684310c96 0x2cc098876d0746 0x240088019004e 0x1e4200dc7950026) (w 0x33e15d80538526 0x1e520bdc7950b0a 0x108c46640cf819e 0x12d440284690bc6)))) (q (q (q (w 0xf240c9808d0a52 0x93c12585bb122a 0x10c3d38381019e 0x11d428083a30092) (w 0x2400880190036 0x9c236849f093a 0x4c509879501ee 0x1aec31586c0819f)) (q (w 0x12402183c9164e 0x1a3c4cc87bc8493 0x9241b285690ba6 0x23429484b50b7a) (w 0xabc48a864d0326 0xe8c3ca87a7049e 0x2aa124c5450616 0x1bfc08e8529029a))) (q (q (w 0x1b8439a8185011a 0xa6c5b7825306a6 0x1914149829d053e 0x92c12482bb0df6) (w 0x5ec06787b70a8a 0x112c3d087a70072 0x23bc05981310eda 0x6c23a850109f2)) (q (w 0x9c236849f093a 0x643ca8a1301ee 0x33e00980090022 0x1ee433286150d81) (w 0x4c43b6830b019e 0x6c23a84f90166 0x9c236849f093a 0x643ca8a1301ee))))) (q (q (q (q (w 0x33e00980090022 0x7ec3dc85b517ed 0x5363ca8049008e 0x12d426283c70f79) (w 0x1bfc29480ab0f3a 0x1b840c9808b011a 0xa7c0a6824b06a6 0xaf43228649053a)) (q (w 0xe40678a4b18da 0x4c43b6844b0f42 0x6c23a85010166 0x9c236849f093a) (w 0x643ca8a1301ee 0x22e00980090022 0xaea029c0530f29 0x3dc41c805302c2))) (q (q (w 0x4840c985010f2a 0x3dc00d84750116 0x11b424f8131093a 0x1e5400c8a13004e) (w 0x6e00980090022 0x1ef415d82e9171d 0x1e441fe829318da 0x1dfc0c981950f3a)) (q (w 0x3045ca8163023a 0x1274098876d0036 0xe423680f7093e 0x2400880190f4e) (w 0x1e540098a13004e 0x16f4145821e8037 0x86a01cc0470086 0xba448940538516)))) (q (q (q (w 0x23633384848117 0x2664350864f19d9 0x2ae03f8049008a 0x2ce3bf82e71225) (w 0x1fc03c80ab09d6 0x4c00480110102 0x2ae00d87af0882 0xe340ee8ac31401)) (q (w 0x17bc3c683e90f6e 0x2ac2fb85e50bea 0x12243ca8009115a 0x1e4400d87af004e) (w 0x1e740eb80388037 0x1e54069890305be 0x6c3c584a10f22 0x284c01380090022))) (q (q (w 0x13ac433401b8026 0x257c00980090022 0x4400487a30f22 0x105c00d80010026) (w 0x39c0d481188073 0x1fc02183010efe 0x4c0048011055a 0xe43ca87910036)) (q (w 0x1e41fe87b28157 0x2cc3ca808100fe 0x64040807f00f2 0x1ebc00980090022) (w 0x1e44013801b0916 0x9e05587bd0072 0xe602380431281 0x4c022826b025d)))))) (q (q (q (q (q (w 0x14a055c1a90086 0x4bc060890303ae 0x6a40238043008a 0x1dfc00d87950156) (w 0x11e00480110026 0x6c00086811639 0x1e34178879080a7 0x2400887a300a6)) (q (w 0x105c023c0470026 0x75c01c876a80a7 0x14c04580aa8073 0x1e43bf80470f7a) (w 0x2400d808100fe 0x1eba023c0130022 0x1142188433011a 0x30409740498092))) (q (q (w 0x249c27c804908aa 0x1143d180010372 0x6c03f80790086 0x6402384c1028e) (w 0x4400480270f16 0xbf401c40198026 0x1e543c880d71206 0x24013878b008e)) (q (w 0x6600c80130022 0x1ef43b586d114b9 0xb74174879d05ca 0x1e4400c8a990efe) (w 0x4c0048011126e 0x1ef44bf876a8037 0xb74174879d05ca 0x24dc3c8801901de)))) (q (q (q (w 0x6c00980090022 0x30b45cc83e88037 0x1ef43b5806d09ca 0x1fc17482e5028a) (w 0x4c0048011126e 0x1b443de4027835e 0x1e4400c82e9004e 0x4c0048011126e)) (q (w 0x4466440198036 0x2a5a00dc0130012 0x24dc00d879d0032 0x1e4400980090022) (w 0x4618583488013 0xeaa009c5ab0755 0x16041cf401991e2 0x9e2c0861e8037))) (q (q (w 0xeaa01cc5810741 0x16042ac40438a9a 0x11e30a83aa808b 0xeaa024c5950755) (w 0x16641d540538b36 0x1fe2cf83aa80f3 0x96a040c5810419 0x16c41d5408b8b02)) (q (w 0x2ae33683aa811b 0xeaa059c5b30755 0x19941d540cf8cd6 0x3be10483aa81af) (w 0xeaa08cc5550755 0x18741d541318c22 0x53630b83aa828b 0xeaa0b0c39b0755))))) (q (q (q (q (w 0x80c1d541638416 0x6162c983aa82f7 0xeaa0dcc2070755 0x283c1d542039306) (w 0x8264fc83aa840f 0xeaa105ca6b0755 0x15e41d5420d94d2 0x92e5a483aa8493)) (q (w 0xeaa12dc5ad0755 0x2fd41d542af930e 0xc4648783aa857b 0xeaa18dca250755) (w 0x154c1d543298e8e 0xdee4f783aa86a7 0xeaa1cdcacd0755 0x272c1d5439f96e6))) (q (q (w 0xf0658483aa8743 0xeaa1e3c8750755 0x1f2c1d543e9916a 0x11563a683aa882f) (w 0xeaa1dac3b50755 0x23dc1d5446f99ba 0x153640583aa88fb 0xeaa2a9cce90755)) (q (w 0x24941d545558e9e 0x158e40e83aa8ab3 0xeaa2bccb890755 0x17f41d5405f80be) (w 0x16162d783aa8b03 0xeaa2c9cc290755 0xe141d541c18382 0x40608083aa870b)))) (q (q (q (w 0xeaa2cacab90755 0x2d2c1d545999316 0x167e30d83aa8b37 0xeaa2d5ca8b0755) (w 0x2f941d545ad97b6 0xeae5ba83aa8b5f 0x2cc05580ef00a5 0x16f42158bee8b63)) (q (w 0x42c2478d0c8b67 0x11ea2dac66f146e 0x1c4429245fd8912 0x14cc42046118a06) (w 0x12ae00484aa8c2b 0x24ea042c0090109 0x2413a46178012 0x186e00489a084eb))) (q (q (w 0x299219bc009066d 0x2419d461d8012 0x187e00488948677 0xd821ecc00907b1) (w 0x241f243618012 0x18ae004897287cb 0xd8a1f1c00907c5 0x241ae43638012)) (q (w 0x9ce004827286bb 0x2c02322c0091539 0x2413c46658012 0x19ae0048b7084f3) (w 0x8f2157c009055d 0x2447e423d8012 0xb4e00482d28cdb 0x1a2a347c0090f11))))))) (q (q (q (q (q (q (w 0x241e3468b8012 0x11be004846e878f 0x33aa355c00919c5 0x242b146c18012) (w 0x4fe004813e8ac7 0x2712030c00900c1 0x2448046c58012 0x1bde0048b4c8da3)) (q (w 0x26e220ac0090829 0x244f246fb8012 0x1cd60048ba08e23 0x2f5a39bc0091429) (w 0x2414347478012 0x1d3600488de850f 0x1df2095c0090255 0xa2435f40098012))) (q (q (w 0x26fc06c835a8e9f 0x92c55182cc81b3 0x3dc4cb416382c6 0x1de608380848ed7) (w 0x1d5a3bec0ef0b5d 0x31646488db018a 0x12ac3abc1070595 0x1b3c43d43438686)) (q (w 0x1d32062c8db018a 0xb9c431474d865e 0xa2c5fd87898ff2 0x1e4630e834e8f1b) (w 0x1e562d6805d0c39 0x19941a4832b0d81 0x1e343ec432b8516 0x2abc454478d818a)))) (q (q (q (w 0x89c2a3836b0ace 0x8fc376845b14a2 0x205c61f85f7096a 0x75c4b888d903ba) (w 0x1ec444988b91206 0x5c41a645678516 0x45608a817182fa 0x2bf20bec0d30acd)) (q (w 0x153400c82d10096 0x1e222b3c0ef0156 0x236c0be884d047a 0x5f63c688c9018a) (w 0xed2376cafb1499 0x205a1dac0470aa6 0x236c43182e50bee 0x154c2fd869c8aa7))) (q (q (w 0x3160be88db018a 0x17dc61f873f0d39 0x6c50c417d8d9e 0x5f443d409f813e) (w 0x7fc079871a82fb 0x5f22a9cc65132e 0x31606288db16f6 0x299a0bec2e510c5)) (q (w 0x1b0409b45fb8d9e 0x5f60be88168e37 0x18da20ac4970829 0x1b3c14585e50262) (w 0x3140be473f8166 0x122410140c5906a 0x1e26059807882fb 0xed23c6c0470d6d))))) (q (q (q (q (w 0x2f621dac6810d86 0x684255468182c2 0x2db422e84688f3b 0x15441b1445d8702) (w 0x281430e85ac8f43 0xe723d2c0ef0516 0x166e2cd846f00c6 0x1a3c1a481b10c35)) (q (w 0x9b60d8826c8d1f 0x16ba3d3c29b1781 0x181403f45af82f6 0x1ebe152882e80ff) (w 0x3123d8c5bd1735 0x316431883505d2 0x25923cac7950031 0x1ece36082051436))) (q (q (w 0x185a347c6c90d1d 0x177a3dbc381092e 0x38c47245df8fb6 0x20c0dd89e702b6) (w 0x90c48681cd00fa 0x1ee603684eb1486 0x1a644e987bd8502 0x2eac68886830d0a)) (q (w 0x416e82f11346 0x332c513807309d6 0x2e7a039ccc3168e 0x11842be469994aa) (w 0x1ef2230cd23111e 0x214c17288090e0a 0x1a0c3428b351986 0x1cc4418b471102)))) (q (q (q (w 0x92c562457d8002 0x188c48187e91082 0x77417e89e30c5a 0x1a8434f88090ba6) (w 0x21f4060857d1a22 0x2d1c440888308c2 0x34445c9424b80e6 0x11860398b471102)) (q (w 0x20240b782750f71 0x100c172815b02b2 0x11a46618853110e 0x118432c8683166a) (w 0x2d1c44080010496 0x330a0acc0731106 0x2204441815909d6 0x402039cb4700e6))) (q (q (w 0x103c2c54101863a 0x31e407641598816 0x27dc01c844118d6 0x3b61c086090926) (w 0x124c26d8bbf0071 0x3b607683810c12 0x1fc20b7c2df1166 0xbd417988bf134e)) (q (w 0x253c2b98b9a8497 0x2de412588730516 0x92e2dc849900c6 0x2042201c28b14dd) (w 0x18c4a3846185e2 0x15cc14084608ae7 0x11862dc840310e6 0x15ce45f82e910b5)))))) (q (q (q (q (q (w 0x3145a084b5171a 0x230443988c30d92 0x118606284610fa2 0xb7c529828710e5) (w 0x118412580ed1166 0x1ca076c5b91186 0x5be479887302de 0x5bc12584030001)) (q (w 0x228c07686a5149e 0x5642c885a703ea 0x62dc840f0816 0x445d85a302b1) (w 0x3b62dc8b0a8003 0x56600085451176 0x5be00086411625 0x216a125c799117d))) (q (q (w 0x29042b9428785ca 0xc041258872881f 0x204420787f105e6 0x22ec0b788c3050e) (w 0x22ca125c0010a8a 0xbfc408428785be 0x17bc2f988bf081f 0x151445d85430eb2)) (q (w 0x1b0c0ac44618002 0x148a0acc16f1186 0x22cc0ac88bf097e 0x314206840908c2) (w 0xbfc0f241598496 0x11a438c80c10556 0x22cc1bc84410e8a 0x102429184b5097e)))) (q (q (q (w 0x7c1b283d1081a 0x148c25a8a4483cb 0xeb41d881e5117e 0x228c2d38b1f116e) (w 0x230c12580c502b2 0x15142a588bb02de 0x102400086490c8e 0x167a000c40d0816)) (q (w 0x1d8c106801703a6 0x139c26a80e101d2 0x230c4768bbf08ce 0x1fc20acc4410916) (w 0x1314235816f81ce 0x56445f8523096a 0x56620684090916 0x12d40a5816f08d1))) (q (q (w 0x103420485231646 0x74e25f8b4082df 0x40e98311117d 0x22ec2d4869083a7) (w 0x74e205840903a6 0x5ba0f2c3fd0ae5 0x56445b84730862 0x79443988c10fa2)) (q (w 0x22cc205814b0fe2 0x148c00088c303a6 0x52e591840d0812 0xd9420584090759) (w 0xe7c207414b8296 0x16a445d83b5117e 0x230c28f80010296 0x1b3c1858ab48297))))) (q (q (q (q (w 0x56652787031646 0x52c35280730516 0x19fc42d414b8a3e 0x31cc35e416f9626) (w 0x74e363804706f6 0x7963638597050d 0x195c0dc82bd0109 0x7941ce820b00f2)) (q (w 0x23ec0e9861b10e6 0x5bc46180470d8e 0x3141d180010166 0x4157414b8296) (w 0x74e0a588a31186 0x22cc0e982df10e5 0x58402941d39796 0x5bc0e94053819e))) (q (q (w 0x74e16e885a82df 0x415781591185 0x5bc062814b1146 0x74c43940018516) (w 0x1b3403940018002 0x4c44fe40738d86 0x5be24980c482b3 0x3120d7c1af0189)) (q (w 0x1b3406241d38d96 0x82e26e80c483cb 0x312106c4950189 0x14ac062424b8da6) (w 0xabe27280c4850f 0x3120d5c1ab0189 0x1b1c06242bd89be 0xdee27080c486f3)))) (q (q (q (w 0x3121d8c4db0189 0x143c06243b5884a 0xff628680c487a3 0x312204c5130189) (w 0x14bc062440b8a5a 0x103e21480c4881b 0x312212c5350189 0x14dc0624429885a)) (q (w 0x118629880c4885b 0x312249c4990189 0x123c062448d891a 0x121e24380c4891f) (w 0x3120dac1b50189 0x13440624495899e 0x133e26980c48933 0x312268c50b0189))) (q (q (w 0x68c06241a5834a 0x6de0db80c48347 0x3120d9c1b30189 0x14e406244d38a82) (w 0x137629d80c489b7 0x31226fc53d0189 0x147c28c40c58a7e 0x139628f851a89c3)) (q (w 0x127a217c51f085d 0x147c278449f8a3e 0x6ee28f81ba89e3 0x128224ec51f0939) (w 0x147c24d44a18a3e 0x142e28f86d48937 0x2aca039c6cf00e5 0x6c43a7450d8b72))))))))) (q (q (q (q (q (q (q (q (w 0x144e24886808a1f 0x281a201c5bd0805 0xcf437b451987b6 0x52e0a5856c8a37) (w 0xdda28fc0b30acd 0x53431e43778316 0x6dc295c0850956 0x14b626d84d302ea)) (q (w 0x3a297c6831895 0xf2e1e683cb07f2 0x14e08c817b00a5 0x18fa000c0011059) (w 0xdec351417b881e 0x14d60b085fc8a63 0x15ca01ac4410069 0x212000c82d0002))) (q (q (w 0x12b464a45378c32 0x19241598ace895b 0x1924159858e8a73 0x5c0078cc88567) (w 0x14f656b853b802a 0xcc00784e708d1 0x14fe34286830cb2 0x14c22a0c657131d)) (q (w 0x16e42ba45318d9e 0x15d41ff89308a97 0xffe2dc85ef0cae 0x5400b86fb0a95) (w 0x150434286830cae 0x27241ce454b8bde 0x152a2b3c59301de 0xed426943ff87fe)))) (q (q (q (w 0x104419685b48a97 0x15b60f78d0a8823 0x1b922b9c0011229 0x43aa457d8002) (w 0x165e00086f08b23 0x1bca03bc00100ed 0x43ad459f8002 0x182600087608bfb)) (q (w 0x1b6230dc0010dc5 0x41ea46238002 0x18b6000892e87ab 0x66a324c001165d) (w 0x418c419b8002 0xea600083a88633 0x28220ccc0010331 0x41ad46818002))) (q (q (w 0x1a460008bbc86b7 0xdda363c00111fd 0x437443778002 0x36600080d88d97) (w 0x1502000c0010bbd 0xb94412456d8ada 0x214c2a081ef1012 0x15d21ffc3ff0ada)) (q (w 0x2240cd45419442 0xdd43a085908113 0x33c22085348337 0x15b606b878c8a6b) (w 0x177e221849511d1 0x92c0db81a50a55 0x1602366c40f0a57 0x14f2369c3ff03ca))))) (q (q (q (q (w 0x183236ac49906f6 0x9e431e46d98eee 0x5ee2de817a8dc7 0x2032372c25d0109) (w 0x1e42374c5f90bce 0x312216c429085a 0x103c1e646f18852 0x1bde2de86368de7)) (q (w 0x1c0e26686230ecd 0x2cda382c5f51339 0x6dc042474587fe 0x584550474f834a) (w 0x5cc3724755819e 0x91411f80950dcb 0x1d6614089ec812b 0xd241a581a50955))) (q (q (w 0x18740db86648eb7 0x3e607c84768ec3 0xd223b1c2ed10bd 0xdec40647678c3a) (w 0xff42b6478d8932 0x15d41fc86348adb 0x1e662d38bae8f23 0x17e1e3810300bd)) (q (w 0x37c60b810d0109 0x76436347b98206 0x10d421b80d5089e 0x253206ac45308b6) (w 0x3bc19447bd84a2 0x132c22d47bf8166 0x12ec26485fc8f97 0x8406384530dce)))) (q (q (q (w 0x15c45aa86470a92 0x16a41b585690f2e 0x12ee0dc899a818f 0x5ac12889df1299) (w 0x2a14524858b13b6 0xe4c2a2836b03a2 0x13261258b5e82d7 0x19b2216c24b0859)) (q (w 0x19b6337861d1552 0x2312373c5bb12f1 0x20f40398bc709b2 0x1f46476869c8f2f) (w 0x23523cbc7970bca 0x1cc41e47d98b72 0x17cc23e47978f2e 0x1f6e125893488fb))) (q (q (w 0x22608e8089023d 0xd223b0c24b0ec1 0x1d8614587610496 0x1fc612581b5069d) (w 0x11cc1cb874b0db1 0x26d435a86430cf6 0x24429146d989fe 0xecc1f987528123)) (q (w 0x1e42d086d917e6 0x148c0fa86050722 0x190c2398589083a 0x3ec4ec82b704a2) (w 0xd5c35a867b11d6 0x26d433e894508da 0xc0ff46d989fe 0x1c7c1f983b300a2)))))) (q (q (q (q (q (w 0x1dc5bf86910dd6 0x168429186d90b2e 0xe442c48079083a 0xadc23981f504a2) (w 0x190c33e867b0c0a 0x26d435a89d901f6 0x11b44a2835711d6 0x4e2028c98909fe)) (q (w 0x3b207dc063092e 0x17945d840ed8d9e 0x19042c38b6286af 0x676238819c87e7) (w 0x13fc32383f308e5 0x6760ce82ba87e7 0xac632582b108e9 0x14920a4c1491205))) (q (q (w 0x241442940918122 0x1441858313063a 0x11c625a8508883b 0x349c5e280910ebd) (w 0x10cc25f82b115e2 0x144191832509fe 0xc7441144738ce6 0x1004316450980a2)) (q (w 0x17040cc841b01ee 0x2a9429280910a46 0xc8c192831309fe 0xc4c429440180a2) (w 0x1f7220dc051063a 0x6722c3cacb097e 0x1d7c1f985830b12 0x13fc1588323064a)))) (q (q (q (w 0x13fc07b830d08f2 0x32342df860c833b 0x30404789028563 0xe8c24f82b108ca) (w 0x1dec5b1819d0b12 0x1dc21886430e3e 0x297c23a8479119e 0x3dc5658bbb061a)) (q (w 0xc9427f846d0fba 0x2cf420e80510646 0x23e28482ad0526 0x47c324804d0db5) (w 0x11d421d830d033a 0x6fc52f42b189fe 0x240c3e380f70562 0x2b64028831d0182))) (q (q (w 0xab41498b3d083a 0x142404784ff182a 0x10c424f8bde8563 0x67423a83a30802) (w 0x2b64028846d01ee 0xab41498b3d083a 0x13fc0478c150602 0x1f1a0cec2b10a12)) (q (w 0x6760ce8051063a 0x13fc2c38abf08e5 0x1e22158c08f083a 0x11e40fa83910b12) (w 0xac43ea80f714be 0x23c60a8605033a 0x217a047c50909fe 0x14418e8401097e))))) (q (q (q (q (w 0xa4c59e841d15b2 0xc0427f8c15055a 0x6a462e419d8a12 0x67423988770fea) (w 0x144189830b0602 0x31720cec08f0a12 0x1ffc0d482b18616 0x220428488cf1522)) (q (w 0x10740288313033a 0x664292419d811e 0xac444044018122 0x11ce0288313083a) (w 0x9ec05981b90439 0xad45d9447583ae 0x1ec44578393159e 0x75c13d847507e6))) (q (q (w 0x6a436087ff0292 0x2204047850909fe 0x11cc20e80510626 0x334415880508293) (w 0x1f9a158c509083a 0x23c158841b0352 0x5241808051063a 0x92c54040518a12)) (q (w 0xac664285fc8293 0x147215ac31d1495 0xf6c1da84df0302 0x5bc20784d28627) (w 0x11141c1836087e7 0x106e572869c8707 0x21220ec44506c1 0xeb2239c1b30346)))) (q (q (q (w 0x11721d6c3f507e2 0x158c3ca43f18b76 0x11d6174886488bb 0x17430e87b3068d) (w 0x158c10a82d28ac7 0xb041a342d38caa 0xb4c145821b0f66 0x2b3c323847685a7)) (q (w 0x129c27045638726 0x1d9469a876c89c3 0x161e07085838f06 0x12b22c4c28b0f61) (w 0x307c2da83e7008a 0x6c24d868b0172 0x6c50c8586808b 0x1afc01680450173))) (q (q (w 0xb1c2dc8633025e 0x86c1128201058a 0x1b3c30e832d00ba 0xb4c1458c5d0d1e) (w 0x92c2c4845d0256 0xb4e30e8346808b 0x1ecc10d84ad80ba 0x1de409943438686)) (q (w 0xb4a136c6c104da 0x11409b805d042a 0x1161a182050d82 0x1b0410ac2c5068d) (w 0x81402281070956 0x1e743d940458686 0x1632022c0450cca 0x16e441b42d38c82))))))) (q (q (q (q (q (q (w 0x1c420383128687 0x17430e82ca80e3 0x4ba108c0450422 0x1c6a189c9650d82) (w 0xbac3f7458792ca 0x22bc29f86cf125a 0xdc0f6880f05fe 0x203a2c4c04510b2)) (q (w 0x16243b281e705ca 0x11410988590f5e 0x39c4e087ee8b13 0xb2409583468b2f) (w 0x194c2cb8313031a 0x4ae02282190b12 0xb2608180e10625 0x7a4095c12b1055))) (q (q (w 0x7c40954589808a 0x229416485890eca 0x83409c412b808a 0xb944304589836a) (w 0x286469a8597902a 0x117402281ed0036 0x2d4c3de8bb88b6b 0x1b3c2ed88e68c67)) (q (w 0x238c40f85db8656 0x7c43a681ed0b6a 0x20f22dac45d008a 0x16242da88331a6a) (w 0x4ac02280330e9a 0x16d622e801b1432 0x134a320cd3508b9 0x1874214864794fe)))) (q (q (q (w 0x8640f387f10496 0x187232ac1b5008a 0x6d43f8824b0de2 0x19541f1851d0d17) (w 0x8342c48ab101ce 0x11410c8641036a 0xb2422e801b1432 0x79c2cb45898d4a)) (q (w 0x1142c487831066 0x117400d8a190256 0x20f22c4c5b50592 0x1d3440f88e30bb6) (w 0x117402281e703d2 0x176e3a6876c8b2f 0xb242da85890b2e 0x34d43b045898256))) (q (q (w 0x27244e188c711a2 0x165e22e82a50206 0x8f421480710a1d 0x6d43f8824b0c3a) (w 0x231c3a688d11a6a 0x1e2c0e781e70322 0x114109821908ba 0x187421686be80e3)) (q (w 0x34d40da87f10272 0x1d3408588d1118e 0x1c4019802f0626 0x117409585890b2e) (w 0x16f402282130432 0x18ac255899e80e3 0x1b0424b89f11562 0x27c01c82c912c6))))) (q (q (q (q (w 0x7d42b1412b88ba 0x267c11187650f06 0x161c55880f10956 0x117404f89630d82) (w 0x2e20e7c12b0592 0x158c07883130e9a 0x117404f87830eca 0x83411181f50592)) (q (w 0x27e145812b039e 0x12ac05cc32d0ead 0x4ae02281cb133e 0x41c25582150445) (w 0x11404f80330626 0x27e09589630d82 0x10940e5c5b30935 0x88c44282c51416))) (q (q (w 0x42c25580850072 0xbc189826d020e 0x11422e80370066 0x1c404f89630d82) (w 0x84e1078346839f 0x37c3fa82e710bd 0x1e2c08188310626 0x1c4095809f039e)) (q (w 0x814360821280e3 0xb9c434409f808a 0x2f4a0e7c7ff0257 0x80413588230d9e) (w 0x1b3c24181ce8427 0x10440e58760839f 0x1bec1af83e306c2 0x199410981cf01be)))) (q (q (q (w 0x27c30e832f0582 0x11418981370066 0x1b0410080710896 0x1b041a3409f840a) (w 0x83c04f82c5040a 0x126c3b0409f808a 0x27c038844b0806 0x187421484d28397)) (q (w 0x1fc4125851d094e 0x12ac0da874d0d16 0x73e0e5809f0172 0x4b2107ca791161) (w 0x99a096c20f1a6a 0x229a107c6c1068a 0x30da109c8d315da 0x3041098a8514f2))) (q (q (w 0xcac314820f0272 0x168422e81d70e9a 0x27c05c84ab0446 0x73c0e5858701e2) (w 0x1140f481cd00e2 0x2e425582230b7a 0xbf440a41cd813e 0x7b409688330fee)) (q (w 0x75c201874d0b06 0x3c404f845d008a 0x1c40e785870206 0x72c09c81a9039a) (w 0x1e0c548877e825b 0x6a409681f10f3e 0x161c08180450272 0x73403881cf0396)))))) (q (q (q (q (q (w 0x1e0c53c85da825b 0x73c0e6812d0066 0x72c2c380f10206 0x1392038c071008a) (w 0xcc247832f07c6 0xb2c4bb8661090a 0x272400d83130b0e 0x24085866f0322)) (q (w 0x117404f80b900e2 0x4a42564009808a 0x11400482170422 0xa0454682308013) (w 0x7a45608b0304aa 0x212022c2a30402 0xbc44074071840a 0x2e602b8c0a813f))) (q (q (w 0x2443881e7013d 0x1d940f6809e8253 0x24438882b0252 0x241788870813f) (w 0x22bc2fb8be08253 0xa0417982f50fde 0x244388129101e 0x13ac0398aea8253)) (q (w 0xbd43f7880f115e 0x22c41ef82f305e2 0x4a6094882a825b 0xa8c2e1828d11e9) (w 0x27c0948765025a 0x24438811b1056 0x4a6138855e813f 0x64422482050f71)))) (q (q (q (w 0x1ca443c412d854a 0x28c02d41919066 0x240c8405b980a 0x1f8c1358c168147) (w 0x4b43f689368397 0x25dc4118d0b0fca 0x1e7a0e6c66f0216 0x2f44685812d0fda)) (q (w 0x42c4bb81cd05ba 0x1fb43d141cd8cde 0xb946618809025a 0x19bc08589770012) (w 0x244128853039a 0xe442c7410b839a 0x28e08580a2825b 0x42e02e81b3026d))) (q (q (w 0x7b4094885d15c1 0x1ee20e6c0571a16 0x2b720e7c7af0ca6 0x5e40c083170966) (w 0x19a407e4179810a 0x193c3ba83d702f2 0x25dc0f386510ca6 0x6240e7879f0546)) (q (w 0xf8207ec00915c2 0x5e6151897703ce 0x50429e85ed1861 0x194c32780bf062e) (w 0x1e7c13582a50f5e 0x26bc0c485e902f2 0x342c00480fd04ba 0x18c24d40bf839a))))) (q (q (q (q (w 0x9ac07ec133025e 0x11b44d787e30e6e 0x2fc10082050146 0x1e7c222810c82f3) (w 0x72c42e8ba5010a 0x5e44d7810d8fc6 0x2fe05f82050402 0x3f20bcc4131079)) (q (w 0x1cdc13580a308da 0x8144d787e3021a 0x2fe05f896b0596 0x19e427c8adb1075) (w 0xeac2a2864d13ba 0x197c148865b1046 0x20dc41e8669066a 0x3c4236811b07be))) (q (q (w 0x28c4188433017e 0x19a453c883c81fb 0x2a4c2c9410d9062 0x72e236839d1056) (w 0x7c402d80710441 0x17c4ca80390f3e 0x11b40e580630b76 0x41c08180f10146)) (q (w 0x21419b80fc80b7 0x16c1ef883d020e 0x1c608d80bf1062 0x166c04f85a502d5) (w 0x1e3c23682c30e6a 0x16c41b81070206 0x27e41e80bf0146 0x3f62d9803700c1)))) (q (q (q (w 0xe42d1816b1056 0x41c3c7846d0b36 0x16c1ef883d106e 0x46c05f88310146) (w 0x23743cf807100fa 0x28c078810d0206 0xb1404f405b817e 0x2fc08d83df00b6)) (q (w 0x2d6447a405b9062 0x31fa038c669066e 0x174319821b0b82 0x13e42808071010e) (w 0x7d45dc84790c0a 0x166c13c8a490726 0x3c43c7846d1056 0x1a9441b80bf020e))) (q (q (w 0x27e2de80a30b42 0xf343cf8201192d 0x43602e849713e2 0x29240fa828d0445) (w 0x11b401c810d1056 0x28c02d80bf0206 0x11b42cd805d106e 0x27c05180bf020e)) (q (w 0x11a42708070821b 0x15c0748bd504b2 0x81446e86610f3e 0x434042833711ea) (w 0x28c2368669013e 0x16c05f81070206 0x1e7a02dc0a302f2 0x1c613c8045165a)))))))) (q (q (q (q (q (q (q (w 0x40c083805b0b72 0x794585405b817e 0x18c24986f2813f 0x27e04f8a10817f) (w 0x6ac0d184950285 0x111449c813308ca 0x2fc04f820d01c2 0xd0c022879f054a)) (q (w 0xf1c01c855b00b6 0x1c2022c0a308da 0x11408181070686 0x254468540458ab6) (w 0x227a022c04500ae 0x6cc04281ab0252 0x16c1068aab0272 0x1c40f6889e80e3))) (q (q (w 0x16c10681390356 0x27e41f889e80e3 0x40c0d580710f3e 0x83409a8aab0272) (w 0xf6c50b407180b6 0x11ac380838d02a6 0x8340d582bd0266 0x2da2086c05700c6)) (q (w 0x79c11681d50482 0x20c13a82050546 0x1e7c222895c8253 0x114086889f0252) (w 0x15c031805b041a 0x68c099405780e2 0x17402b8085020e 0x15e02d820d00e2)))) (q (q (q (w 0xda40fe87210bf9 0x162c1d7860b0c0e 0xe4c699850515de 0x15e441e85450b4a) (w 0x174092882b11ea 0x28c156804b00c6 0x6f40228837104e 0x3a4070879f0546)) (q (w 0x68c04f407180ae 0x39c02d820d026e 0x15c07480e10f3e 0x41c04f410d80e2) (w 0x39c3cf8071021a 0x15e02b80e901c2 0xf7c41e805b06f1 0x14da038c11b00ae))) (q (q (w 0x196c35c86bb0812 0x19a402d88f5066e 0x46c02b83df107a 0x53c269409f80e2) (w 0x17405281390c8e 0x7d43d7410d8366 0xb452489770f3e 0x4ba016c0a3024e)) (q (w 0xe4c086802d14da 0x29401885b31056 0x166c13c84290072 0x20c4219883708da) (w 0xf7c41e86690146 0x1c4022811b00ae 0x27c0d9805d00f6 0x10a4052403180b6))))) (q (q (q (q (w 0x6cc081879f00ce 0x17403d883f04ea 0x10a401680a480cf 0x20ac033812f0b36) (w 0x28c41b846d0926 0x15c1ef883d0cd2 0x6cc02e80450236 0x1ec018827500b6)) (q (w 0x19c085402d813e 0x16c04f8031005a 0xc614087b0805b 0x29da022c5bd017d) (w 0x15e196861d0956 0x12ca015c0370055 0x121c494405b82ee 0x1d3c1a740678222))) (q (q (w 0x3dc21f40718496 0x604270409f8162 0x2443088198814b 0x13f433e8b2918ae) (w 0x40e2a886e6817f 0x11aa029c08d00a5 0x2694401410b8706 0x9440fe410d9012)) (q (w 0xe54092c58b0b1e 0x7d456980ee824f 0x4d660388068253 0x15a0a1c24b02f5) (w 0x200a02bc0ef011a 0x43440386cf1722 0x53e125875a821b 0x92c0a9c1b506a1)))) (q (q (q (w 0x5de14f8b5682d7 0x5e633a86770b21 0x1d120cccbcd1005 0x4c2bd41a380e6) (w 0x1c742be41ab8086 0x1a5c2ec85fc8367 0x2cac09741cb89e6 0x8c00f8122825f)) (q (w 0x140c0b6401f86ea 0x1a7207ac0f502ce 0x174c34e416780e6 0x1b6c4eb822a82db) (w 0x5a42cf857d0e46 0x5a61498a5f12de 0x177a0e6c5c516b5 0xf9c57241cf82de))) (q (q (w 0x82c36683f283ab 0x252c37b41ed8d9e 0x124c0da8138841f 0x1a7c3428ae48423) (w 0x1a0c20d42138d46 0x84c26c84ed1512 0x61c19280f48427 0x6660cc87e081eb)) (q (w 0x4d40cc810d0425 0x2bc0ae813c821b 0x17f4564870f05b2 0x2c941bb40af8d8e) (w 0x62c26080d30526 0x15ac261835a826b 0x57615480c3179e 0x4020cccc250d45)))))) (q (q (q (q (q (w 0x2c3441241018cfe 0x8560dc821a8427 0x85e41085091065 0x212a10cc2e510bd) (w 0x4320cec8c7033a 0xc5210cc8310432 0x1a8a10dc6cf09d6 0x8861ed84eb15c6)) (q (w 0x884115c0731049 0x1f5a10dc2190436 0x40a047c7df011e 0x1d1c234410383d2) (w 0x88632c86830d0a 0x2b7a118c6cf0455 0x1a0c34289d305ca 0x43410d8231125a))) (q (q (w 0x10ba10cc21909d6 0x121c388421b9506 0xdac59f80d48463 0x9062ee85d70b52) (w 0x1b1a127c24f03f9 0x9562298437086a 0x2ed212cc4b708a5 0x121c48c425d89fa)) (q (w 0x9ae1738cbe84cf 0xa5a118c4410461 0x1f8a136c09118ae 0x139c2fd4271974a) (w 0x9e62f28d1884eb 0xf02148c2850219 0x43214bc56701de 0xffc2c042c18c8a)))) (q (q (q (w 0xb16288810c8587 0xb2662b80910b3d 0xb2e2fe8739064d 0xb6641b85a91055) (w 0x209217ac4730189 0x15540e0431385f2 0x2ce415787f28383 0xc5c1bd84e2862f)) (q (w 0x2064cf8080862f 0x10bc64b807d013a 0xc960f7810c813b 0xd8a193c3ff1291) (w 0x541af41198232 0x1b42195c017001e 0x19842228443080a 0x43219acc3b191e))) (q (q (w 0x2541a441eb83d6 0xb0a04ac2850bee 0xc46188874514f6 0x1d607b8be700e9) (w 0x7be2dd81ef1735 0xbd219bc5b915fd 0x125456e42f5881e 0xdde2f9810c869f)) (q (w 0x1f0a1c1cb190219 0xce21c6c7c705ba 0xe6a19cc371150e 0xdec67243ab811a) (w 0xf062f88790875f 0x1a721d7c499075d 0x17941bd87d303ca 0xdee0f2896d075e))))) (q (q (q (q (w 0xebe207808d0a55 0x193202bc0570381 0xb9c3e041c18536 0x1f243e38073047a) (w 0x1f2211ec7c3071a 0x7d403f43c7871a 0x30fa03fcc650d62 0x180436782850612)) (q (w 0xc82142c7d30d06 0x2d52190c7d30d9e 0x16a41b580d50482 0xc8417587c081ab) (w 0xa16142810d0f8e 0x1b3c4b683570d39 0xee44954321850a 0x3c430283bd090a))) (q (q (w 0x1a9404789970d62 0x8f43e2831d0cfe 0x129c553837b0942 0x1b3c4b68c6709e2) (w 0x8f43e2808f050a 0x13c21abc37b0d4a 0x25b46338357088e 0x23c14286cf067e)) (q (w 0xdec352823d0f8a 0xdfc137408f8642 0xa1659d810c84df 0xc8632e875d0f6d) (w 0x6d419fc4c90219 0x4dc05a813886af 0x28cc38385fc816b 0x28c4204137886a)))) (q (q (q (w 0x944129896e86ff 0x20c0d086aa8773 0xc9e193810c8343 0xbfc1dec51b0219) (w 0x2c8401280ae87af 0x34c321867b08ae 0x296400e8420804b 0x2be0698969097e)) (q (w 0xe1209ac0510269 0x4321c2c9c70722 0x79c08642818502 0xf7e2fb810c83cf) (w 0x4321f0c5f90219 0x91408643f38bce 0x8fe11f810c848b 0x4320f9c23503e5))) (q (q (w 0x1b408644118c02 0x90e121810c80db 0x432209c90d0219 0x8d4301406b80d6) (w 0x8be117810c8837 0x432116c22d0219 0x251c086406980d2 0x10964c6810c8843)) (q (w 0x432216c9510219 0xcec08644498c5e 0x115e61f810c8677 0x432139c2730219) (w 0x2d7c086445d9132 0x123e531810c88e7 0x43213fc27f0219 0xe7c086449b8e2e))))))) (q (q (q (q (q (q (w 0x12b62ff810c873f 0x432264c2351931 0x2d3c08644e38b0a 0x1406286810c89e3) (w 0x2d9a281c5eb0219 0x8d43c04505846a 0xb3e167810c8a13 0x432286c9670219)) (q (w 0x2644086450f907e 0x146e4ac810c8a23 0x43228ecc390219 0x115408642498492) (w 0x14ae3ac810c88ab 0x43229bc6e90219 0x8d4603447d88fa 0xc26184810c8aab))) (q (q (w 0x862018c0310219 0x2e40864219846a 0x25604a810c8173 0x4320f7c1ef0219) (w 0x1a0c28e410d866e 0x42e0858464846b 0x174219bc1930c91 0x1bd2117c557045e)) (q (w 0x243cd451d815a 0x2fe22abc7850f26 0x1ec58b85b301fa 0x206040822280f7) (w 0x233a07ec6df0631 0x10fc2c8431985be 0x31040198616887f 0xce1bb82c50aea)))) (q (q (q (w 0xd22afc0ab0f7d 0x8fa01ac487092a 0x9dc03845638b9e 0x1a72038c28b0b72) (w 0x200417e856787be 0x239c039879711da 0x1f6a2bcc83d158e 0xa2c28f45818262)) (q (w 0x7ae0f582848b07 0xba41de81a90f8d 0x215c437428585fe 0x184430482c90002) (w 0x18322c2c591111a 0x1a043bd816903f2 0xb2404880770db6 0x13ec27e825d04a6))) (q (q (w 0x1f8a03bc6110b0a 0x113434e416985ca 0x8d414883df0612 0x1f9a129c6cf08ae) (w 0x26cc3f4825302d2 0x94e24187e282d3 0x2be05781830675 0x5a60b482530ffd)) (q (w 0x18c02985130c55 0xa440f74053811a 0x5f6220817c83df 0x5a20d7c1af02d1) (w 0x8640b44253857a 0x33c029421985fa 0x2e1a12ec49100a7 0xe0420a80e1088a))))) (q (q (q (q (w 0x8661788218857b 0x5a219dc3ff0705 0x16cc04240e781ce 0x14c4fd83ca8707) (w 0x16f41a980cf02c2 0x15e2029c49100c6 0x90406343cb8ada 0x2e12120c4c1018f)) (q (w 0x9be1e283cd04de 0x7ae1c081cf03d5 0xf3622084891875 0x2202189c3131075) (w 0x313220ac82518ea 0x2b720dac1b503ca 0xf7c2e989e903ba 0x12ea222c5f5117a))) (q (q (w 0xebc3a781b700ca 0xebe059828b136e 0x17d400781b5088a 0x11160668a2a836b) (w 0xc5c105878d19be 0x1a3435180ed096a 0x794145817b0a4e 0xa2c0da815306f6)) (q (w 0x54e0da853103ca 0x15aa0dac0d30dd9 0x5ea18bc5470bae 0x153c3ec444d8516) (w 0x14ba298c5e507ba 0x54e0a9856d83ca 0x22ac1da85310a4d 0x168c587844d0c7e)))) (q (q (q (w 0x54c2d081e50b4e 0x16a429345318516 0x1b4c1da8cdf0b0b 0x16840f2844d0c7e) (w 0x14c439f828b02a6 0x1d9402283ae8b0f 0x3c00a835f0b52 0x161c2fa88bd002e)) (q (w 0x1160a985310e7e 0x1a8c2fa85851179 0x54c2d0873f03da 0x7b60f280450416) (w 0x168c587844d1155 0x82c3a281ed0b4e 0x1160a981e5008a 0x15b429e86d50629))) (q (q (w 0xe72022c04503ca 0x2cc31f4153819e 0x11424c8b9883db 0x32c418404583ca) (w 0xec450140cb819a 0x197433f807e83cb 0x135c0b4407f8ca6 0xebe02288ae862b)) (q (w 0x288a226c4d902d1 0x214224cc82100a2 0x18e226bc8d700a2 0x13540d143bf877e) (w 0x46c142848289b3 0x123426880c4850b 0x5341308078818b 0x5a2130c27b0692)))))) (q (q (w 0x1254232415b82b6 0x18d213dc443041a 0xa2c0b5421b8436 0x110e32d8a5682d7) (w 0x2c421e8c3d10af1 0x792232c679052a 0x27dc19585190cba 0xe0420785b719fe)) (w 0xe7c1cf02de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18112881600839644942529369742768226310),(3,14227767361),(4,12953510041),(7,128657491853445),(8,140750441807935),(9,15638241382),(10,128657491853459),(11,128657491853475),(12,100617126215782),(13,13423403111),(15,97926090784102505085403161),(18,1416264753986758792032865923985313460941692934),(19,1144045712696524903),(21,108313707856005),(22,100615582130228),(24,110511925698604),(25,70126147119328881762574380),(26,68916852360329179306721376),(28,14362927207),(29,1677885447),(32,57181517660167),(33,15369789542),(34,2072672),(35,17114718310),(36,9076870068534930620518),(39,436889297707253777),(40,69825498636343),(41,968384433689403494),(42,1044961020584534149),(43,1031434828539945062),(45,75566055071195379098968215),(47,1031424930250555494),(48,110512596877470),(50,900803498022609028),(51,74356870965626973914816608),(52,86321394720812),(53,86321126219820),(54,112710479093804),(56,69218382739866198041886816),(57,17249050677),(58,16949421726364764853336067889973862406),(59,52250896814489412900045337314082421482343903393508802447131328516),(60,1071984267951915110),(61,633894216708157554252724945041),(63,63778142467338109878493239),(64,8560109002102114680935),(66,11678236816),(68,1947269792179342745701316231856134),(69,100067035111527),(70,15638012006),(71,76473634757987859889086488),(72,53332622934033),(73,454914145604149284),(74,9445872482558894415916),(78,574467352129663713993913327713),(79,119989208389033215431745559),(81,12282175574),(82,1004424227301351521),(84,60480052568134),(85,16577388646),(87,435792676339368005382110019609),(89,1908838),(90,972865490711109768),(92,1044931880841945132),(95,2576106207840035049013672077885446),(98,77379333097628834548940896),(99,250091696365773243590967009286),(101,116550178906133),(103,16577650790),(106,2048751176628525123498387334995974),(107,17114783846),(108,2048768509300564448245748093591558),(109,38387896264766051968630826),(115,117108257234972),(118,16980418753),(119,12282290278),(122,572010482681241625),(124,391858252256043027),(125,959377232287178900),(126,1338795032119645340191328261160964),(127,14228652116),(128,74357498213433237096063031),(129,125908377215139),(133,8117540287063193305236),(134,135805525598252),(138,77378373718300618474578066),(139,963857191877664914),(140,124804368728166),(146,88859885128367218314625058),(147,6612793470969416142468034628861986),(148,824250548412547173),(149,138546787033117),(150,896273507364388902),(151,48362678154879237913763893),(152,16040943718),(154,2576106205723492392370349476618246),(155,262468981064669255241939746839),(159,110513200857246),(161,1062960025931481184),(162,140203772993638),(164,106115624075360),(165,30528955996465790372315142),(166,16040452198),(167,12953567328),(169,135803109433446),(172,9445872505653202387046),(173,990879888884989980),(174,170159130148033020083452654309792408453124),(175,16911966261),(176,118210990497894),(177,609136623778254805072591405158),(179,139105000063029),(180,1277980),(181,12953264224),(182,140754468946029),(183,119311307448416),(184,1153027619291390103),(187,549493036313665555),(188,1783494180170465346),(189,1153051260469248096),(190,968391031363125350),(194,131404995551334),(196,2064449),(198,68916741670855888258506900),(200,14362869846),(203,1825629815405912092242252031639556),(204,77380587570742607315804180),(205,262470492258837264976979705860),(206,7896161326732772384852),(208,7969961819875954598036),(209,139103590645813),(210,106113677910112),(211,1139531116745236628),(213,125907236061286),(215,106113677393948),(217,1328587180855132166),(218,77380587570733809074995225),(219,106113677795424),(220,11745419366),(221,7084274890716094791777),(224,549493036112371767),(225,38387232159450402956763158),(227,7971289056390106629433195319312388),(229,123315045836205289259089986),(230,61030076661810),(231,125908377215072),(232,463922444504834121),(233,141304358510688),(234,139104127639596),(242,8449581680390569566304),(243,11074297900),(245,8449568162991462678572),(246,1153051260939010150),(247,1031434828539699244),(249,1026911435622481965),(251,16913006656),(254,1324087980348203042),(255,1324114368627269666),(257,7969961829224621981798),(259,1031442525658071142),(260,129757741342822),(261,139103053717600),(262,119311307055200),(263,9445804952206466089004),(264,7416460396481895006304),(265,12885426221),(266,792729752691605606),(267,963870384339034164),(268,139093858492461),(269,77380034168492422027870305),(272,9335183025764078002324),(277,141304224284736),(278,96218744381484),(279,9224444023324233981996),(280,64987622018051469314842679),(282,140754468823084),(284,130299040931876),(285,3579051173862111911956),(286,139100503080984),(287,1062946280492531756),(288,250093207523047761877435392006),(289,1062946280492335148),(290,1062946280089681964),(292,1062975419294990380),(293,17248559200),(295,1324092928687398946),(297,121510329843740),(298,2150163224646783453100124716187652),(299,2064576),(300,436899197338927172),(301,1062975419631042662),(302,968384431071985766),(304,9445777909717444976742),(307,9076798001594171441248),(309,15301255197),(310,172883715272948066174305816511253284372486),(311,42540427933787177558455062218501857478),(312,959355791071412252),(313,106114751643692),(314,1139548158974075073),(315,8560190076241860485272),(316,139104127500340),(317,986405426651365472),(318,55529229951005),(319,91269196980268),(320,1450028),(321,995364242830393397),(322,869278849111334965),(323,122610379333728),(328,12953460780),(331,9076829518543212183654),(332,982954919705794484848919207942),(336,549493036313698323),(343,139103053258848),(344,2515281261344770776888861727752220),(345,3837386676579804274711),(346,4685864840329091760153),(350,1031448573777617049),(352,1153027619761160236),(353,9445872502353325260902),(354,1044961020786016300),(356,970583378695953354829416611846),(357,17614096549201299575182042068188250142),(359,1153047412648312876),(361,554003234286264358),(363,3984965150914137309189),(364,125357748199476),(367,696385),(369,8389140532),(378,77379443782593026330927200),(388,77379960372502880687882284),(390,436900842579345425),(392,9445872505103245181030),(393,138551350427693),(394,121510733455388),(395,481942341511651364),(396,138552693194817),(397,129757741351014),(400,1031449123533430937),(402,15369281580),(403,140754468773932),(404,1108014716520022118),(405,128657491853511),(410,5071211539049734932918414081597588),(411,970583377773463007312172228614),(412,563005484933226573),(413,139103590645804),(415,106113610285100),(417,15637184564),(423,8634071639125398388788),(425,129207046316134),(427,106113140523052),(429,30529029805961730265759748),(430,108312768168068),(431,109412279795844),(432,116009349562500),(433,124805442584708),(438,105561505398813),(442,11953868503918762827780),(443,15906676780),(444,17249067104),(445,139098422247448),(447,864775246866546742),(449,905332389907382430),(450,70122383470058209267867673),(453,954875284611965060),(454,10201079832),(455,1026937276964839556),(458,179226167279687),(459,179227241021511),(460,179227241136199),(461,8781695138458540515430),(462,14362935495),(463,15368765484),(464,8191322758109136601190),(466,436899746758729745),(467,2693544428269966901268),(468,544517586435401577992574348369483201396754),(469,1071980970558169190),(470,490949539156009030),(471,109959485063240),(472,121510330736736),(474,14027432032),(476,61026586763311),(478,7121163857117447626796),(479,71939794175218854493814921),(480,9445804950009323208909),(483,12886147096),(485,9445858986051112845408),(486,1031442526463664276),(488,122609975935072),(490,1824016129241743426),(491,869282697402032181),(492,112710814679172),(495,16980484140),(496,15906480172),(497,120407396073604),(498,129203489095812),(500,8560113493055747694694),(503,138551350525981),(504,8449599694788474732692),(505,15906725932),(509,140754468610253),(510,140202699612256),(511,16980599013),(512,1967626492089252924174547663650822),(513,110513871962265),(516,140202699120736),(517,122610379268192),(518,122610378874976),(519,14027399264),(520,139104127393836),(521,8707917141872414392364),(522,1135028616360886336),(523,968384433957838950),(525,9298226494919463764013),(526,117112149655684),(527,59380608049219),(528,8449514106052240539692),(530,1153060608398721068),(532,14026940512),(534,15369044012),(535,941364485729419361),(540,454892702778204165),(543,262470492332660276116620591122),(545,138001461469350),(546,3726656680789190877209),(548,7121190899610496933932),(550,139103053766684),(551,3837377677628765667349),(554,125907235553324),(555,139102986444844),(556,116558433640501),(558,106115624075308),(560,122610110832736),(562,68723973513269),(567,100615918256230),(568,130306959990909),(569,140750441676844),(570,125352714993717),(574,1153052361859317804),(579,119311441764448),(582,119311441666144),(583,140750441922604),(585,119310501748832),(586,121510733455456),(588,60755865059501410446221364),(589,130306758639660),(590,977398781111894113),(591,977398780306587745),(592,977397680794959969),(594,1926992330709070757955680631570436),(597,12953460894),(598,8560320691627646812204),(605,127555093987430),(612,138551350435885),(615,121510732996704),(616,122610245099616),(617,9445723876418527690848),(619,9298122883533953269857),(620,1139536614504702005),(621,9445732885817342951520),(622,9445732885817342558304),(623,9445732885816805687392),(624,1004424227301081185),(625,139103589679148),(626,1144036915529629793),(631,65287897906425673499992114),(632,125908377215020),(633,68726658211932),(634,16911966253),(635,116561655931021),(637,69825498669118),(640,15369535532),(641,1058473471150161964),(642,138551350525997),(644,16913006637),(645,1157564759123951713),(646,9335178522164785864748),(647,824248352610779180),(648,139103590694956),(649,9076766468696171503718),(653,139104798384172),(654,14757800630218742456341),(655,824255495677354004),(659,1053962173263970376),(661,1153051260939214892),(662,633895425929192633554361434208),(663,17181941995),(665,106115086336028),(666,999917329072070758),(667,1067472972682002476),(668,3800421132487614685207),(669,128657491853377),(670,128657491853504),(671,9335183021914646159493),(672,71335183677961888196108308),(677,9445723876418326364256),(678,1044935730877825126),(681,21103563402291030823589724152878120964),(682,16911917101),(683,35187996164103),(684,1108016365586137190),(687,15772082278),(689,8818606645949653876780),(691,140754468945964),(697,2656538328690782707716),(700,2080894),(702,1783450743219552262),(704,8707921676259642097760),(705,869295340241756180),(712,1783483732595408962),(713,125907370434662),(714,1071982619825324134),(716,77380587633865029775368294),(718,34088551882774),(725,9076843028243052683366),(726,104465887002726),(727,905313695994945638),(728,124258102992998),(729,110514207752337),(740,454916894383251476),(772,1769972933713297474),(775,1648386740300103726),(776,572024229395660831),(778,100059853537308),(781,1806001730732261442),(782,106115691372688),(783,8191327264458147430550),(785,1751958535203815490),(789,70125667436400930001584260),(790,262470491963644309505084358662),(804,14462819345579271913478),(818,140750441865376),(821,108314177724548),(822,968380035039117456),(844,4686022487205159837716),(851,1044931881579372553),(852,540388671385284996306840201641253796888580),(853,7969961809430661243028),(862,1153061708313116862),(864,106114550341785),(866,110511858630792),(867,262470491963644302907209203716),(869,172884213834880818874759836638673818034182),(875,207996898847158477818741964804),(877,14499438098204019703812),(878,1825580282690812405835944039596036),(879,14647012050793696116740),(880,14794586003383372529668),(881,1153052362061512862),(882,105014837387408),(886,77380587570733809074995220),(887,3350793),(892,14610379787920023584796),(893,108312969625746),(894,454910295165779973),(896,125357748953229),(897,307041169708493863709141647388),(898,1139541012484096084),(900,27204003916433218269806615),(901,130307497607292),(903,3350811),(904,65289927305007551975219255),(906,3285285),(908,3350821),(910,3252519),(912,3350823),(914,2251510887994791519974630409420804),(915,3350827),(917,130307496837164),(918,3219773),(921,3350845),(925,89070240825351),(926,69825297080375),(927,139103993077862),(928,3252549),(929,3285317),(930,140754468774108),(931,1053962173867958469),(933,3252551),(935,106114550341728),(936,1108003718585311379),(938,8154447287659701805158),(944,12953509984),(945,116556621840429),(947,1153027619761291408),(949,572004985391734809),(952,633895425966095133300089233584),(953,37480722275692617059024940),(958,905324141422518374),(963,729666712316706840),(964,130855172620390),(972,495452590436966473),(975,89070240825396),(976,125909316288644),(977,864780198695960640),(978,110513872101478),(979,563003834994483255),(980,1053962173263822902),(981,8707894647516260761732),(982,1134996176338190460),(984,110512731095193),(997,562996687229132820),(998,9445872497404179644460),(1000,140754468831358),(1001,1139548708125474840),(1005,1071986469257093216),(1013,14362001473),(1016,869299193499557984),(1030,1053962173800874068),(1033,574473094970082794893888233608),(1036,139104126533676),(1044,990909029164671124),(1057,100063745957947),(1058,1130522268021588116),(1060,50583239335955),(1067,414377898519330841),(1077,963840145755742260),(1079,1416263395516071695166875080784786096824303620),(1094,14647012061241271173124),(1096,619044377030187124733630783666),(1104,14610226646838981910546),(1130,71335183677961896250147016),(1134,135252682399907),(1142,16980598910),(1148,109959551975489),(1153,30240126828564),(1155,38387232159456451948437542),(1156,1153051262348198033),(1157,109955994984477),(1160,1139539363417530426),(1163,1153027620230914201),(1165,563017030879158357),(1166,1139548160517644445),(1167,9076798002144061595798),(1168,122604070322286),(1169,572010485164728352),(1173,1139541563179401409),(1177,1153052362061512897),(1179,89070240825402),(1183,56631627382820),(1185,436895897662758932),(1189,11878793260),(1193,47834460618772),(1194,125357748199527),(1195,990912329042010260),(1197,138546786967581),(1198,68916741670855885104251017),(1202,106115154436246),(1207,34088551882790),(1210,8559901795280186941477),(1212,8560320698775009566884),(1213,8412580045369423429668),(1214,140750441808031),(1216,16911966237),(1218,4362502173),(1225,3984965149814424313933),(1227,69822948237334),(1231,127555161317512),(1236,1130533264211648676),(1237,139103590645953),(1238,972888033719361672),(1239,532509),(1240,140754468774089),(1245,563003285440069652),(1246,58337164622344032837402711),(1247,46733808017427),(1251,391851654649405465),(1252,118209782268051),(1254,8707908163813708046537),(1255,1044940128723001480),(1257,128657491853370),(1258,572024230066839646),(1259,119989614136321549866778630),(1264,68916889258320926084333709),(1265,59380540940324),(1269,38387453524891685003911241),(1273,8449581680390569140357),(1274,1062978720045375689),(1275,129208187396292),(1277,74357018553099709329178777),(1279,1044961022799683717),(1280,1139531116543770772),(1282,13490241681),(1294,1153051262549885121),(1295,382835108740366361),(1301,454914145604149268),(1302,3837377677627759034388),(1303,3726679198787327729689),(1304,3726679198787327926301),(1306,3579096243393221804052),(1308,486445391383535689),(1309,50583374045252),(1310,532525),(1311,50583374045204),(1315,990910129816936596),(1316,463926292795432998),(1317,391847256133091353),(1327,30240126844950),(1328,1153052362061488304),(1336,105014568083506),(1337,572025879401341013),(1338,69827377741886),(1342,9224480051020600803506),(1346,47834460635158),(1347,67626139820100),(1350,129208187396260),(1351,15772459172),(1352,436896998315434013),(1354,140750441676945),(1359,131406605836410),(1360,9076793500193768792262),(1362,69827377856604),(1366,105561505398837),(1371,3984965149811403948052),(1380,382836206641291283),(1381,423386199433338905),(1383,463924643527991334),(1387,1053962173263904832),(1390,128657491853364),(1391,140754468700212),(1393,1139541012483932224),(1394,139104127500332),(1395,1024045),(1396,2576128492272046993798200480104454),(1398,3837377677628094578708),(1401,2576128492272047016320048250077190),(1403,414379000178384921),(1404,572010484828979259),(1405,140754468831325),(1409,1044961019913699491),(1410,69825498406943),(1411,53332421550100),(1414,105557411668013),(1415,139104127500388),(1421,141304223744064),(1430,1044961019443748997),(1432,139105066909748),(1433,139104126533684),(1436,1135035763589218428),(1439,6174711875),(1441,4686022466316049661978),(1442,69826370822199),(1443,12885925941),(1448,105561505398829),(1450,486447590608248900),(1454,3984965149814021595204),(1457,572024230268117079),(1458,1024065),(1467,68916889258320926755881160),(1470,38387305919409498479984711),(1472,138546988941435),(1483,140754468642874),(1485,1044945626281050265),(1486,9076667379610173989008),(1489,140754468831467),(1491,140754468831443),(1492,572010485164728400),(1493,1153060607592185900),(1494,140754468692181),(1499,9445804950007443751057),(1500,4058752127208035762198),(1508,609131789255712101706524459157),(1516,9076770979995400216723),(1518,572011034249224245),(1521,1112507869512106132),(1524,139105000063169),(1525,130307497607301),(1526,900816142943199364),(1536,9445872513899808121045),(1537,8707894644217054699668),(1538,125907571703941),(1542,127555161342085),(1543,563003285104205849),(1546,69827377872990),(1548,1107986125593821343),(1551,999917328065290387),(1552,564567156693471053444235296900),(1555,1044945627421900945),(1557,1112518865903722660),(1561,3837377684774920298501),(1566,463926292661215268),(1569,414377900465627161),(1574,17181450400),(1577,995386233062858777),(1579,69827176415279),(1580,163423802844805316831514509316),(1581,140754468823260),(1582,12953567392),(1583,486444290798067732),(1584,122608365330557),(1586,69822948237350),(1589,1031445275377049801),(1590,391847256133115929),(1597,30239120105491),(1598,486445391383273517),(1601,12064467880474358890500),(1604,3726625153942532038681),(1605,1053963823134769180),(1606,9298212976966775767068),(1611,127557375934609),(1613,47833453600787),(1624,1053968221517553861),(1627,1053962173935091798),(1630,855784545118765200),(1636,89070240825409),(1638,116556621840437),(1639,138552827101237),(1640,16913006645),(1643,114905475416096),(1644,905319193217540233),(1647,1053967671761666148),(1648,3837386685926861209608),(1650,1053962173263577112),(1657,8781713156152967176329),(1660,79792941346134117385961476),(1665,16913006716),(1688,4686026994657910317094),(1690,6752080344761731047497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474453 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c221bcc3790af1 0x2cc05c416582ca 0x1b0c2bc44838502 0x1e16f80068a33) (w 0xaac51682990b21 0x297c3c94299960e 0x1a01ec03d007e 0xfe34181d5123a)) (q (w 0xfc48880731755 0xbcc0b482dd05e2 0x7540b3403f82be 0x756039869a82bf) (w 0x57c29d841109ce 0x13541ef81d482bf 0xff42bc415f82be 0xb76172886883ab))) (q (q (w 0xe72126c24d0e49 0x28e051859308da 0x2dda15ec3210579 0xbc6329840b08c2) (w 0x1d42179c0451101 0x33c28943218cde 0x4361bb810c87fb 0xb3a13bc00904ed)) (q (w 0xdc29f42cf8502 0x118605984ba8823 0x16aa0a1c28b0285 0x19cc35844bb8156) (w 0x96621a82588a27 0xbd209bc359026d 0x1b3c04a42f58926 0x66e1aa819a812b)))) (q (q (q (w 0xce214bc0a3052d 0x240384339898e 0xc261ee830880e3 0x1ea16bc54505ad) (w 0xa8c0b1407b851a 0x22601d808882c7 0xb2212acb3f04a9 0x122448f428d8c22)) (q (w 0xd6633485788593 0x15e221ac6670af1 0x1a242bc44c78d0e 0x35e06b85788a63) (w 0x15e229fc6c90af1 0x184c2bc4047808e 0x161630c85788adb 0x15e2197c32f0af1))) (q (q (w 0x14542bc4145828a 0xcc619885788a2b 0x15e2199c3330af1 0x10242bc41d383a6) (w 0x161e35e85788813 0x15e22c4c6b90af1 0x1adc2bc458b8d76 0x9e35280268af3)) (q (w 0x142a272c6a509c9 0x5040b4450b8d4a 0x13b627681688283 0x5a2274c4e902d1) (w 0x38c0b4406d80da 0x37e06f816881c7 0x5a2275c4eb02d1 0x6b40b441a98352))))) (q (q (q (q (w 0x3ae0758168835b 0x5a2072c0e502d1 0x1a40b4406b80d6 0x67e0cf816880d3) (w 0x5a2267c4cf02d1 0x5540b442af855e 0x55e0ab816882ab 0x1ba0a8c15102d1)) (q (w 0x2cc024406f828e 0x5a62268ad6828f 0x16602c80e50271 0x13920b4c4ed02d1) (w 0x164e24084e582fe 0x255a2cbc50d0839 0x3ac3d1459b862a 0x12544ab459f81c6))) (q (q (w 0x16ae075841c8b4b 0x56a2dac0e7148d 0x3c41d045c380d2 0x1a40ab45c589f2) (w 0xe624880388ba3 0x19fc16d84a50d65 0x129614585ac85b7 0x9122edc08d176d)) (q (w 0x24c06a81d70522 0x1a8c25a840709da 0x9e406ac3eb0d9e 0x20c456e882b106e) (w 0x1a8a1f5c78f104e 0x17d4518840789da 0x10ba276c0450d9e 0xf7c2128245012e)))) (q (q (q (w 0xa2c0a581d703ba 0x54007873b0166 0x11436784ed002e 0x1b3c14881ec812f) (w 0x7b620383fb05fa 0xb0c04b8b0f19be 0x1c140f640978d9e 0xb0c1f58097101a)) (q (w 0x17d40f640978d9e 0xb0c1f580970a4e 0x2cc08040978d9e 0xfae0598a1c83db) (w 0xd4204bc73f012d 0x113434f43fb8352 0x13b634286cf084b 0x1f3c04c897510ad))) (q (q (w 0x26619e86c1010a 0x1f4132842f1255 0x5cc27684c10132 0x1141ed83510692) (w 0x22ac452828b0166 0x20ac36782c3012e 0x75c04a83508133 0x20dc1458093018e)) (q (w 0x1b3c2608b3f0f1e 0x1a143678425008a 0x20c404c80970586 0x1a145f440958d9e) (w 0xbf42124099812e 0x2641ef86850d9e 0xfea04ac097012a 0x4c410d40978516)))))) (q (q (q (q (q (w 0xc442f780130b32 0x862009c04507fe 0x2e5a04cc0950896 0x115c11a8c8b05ce) (w 0x1b3c04a868d0132 0x2cc413c869c8133 0x31e56f84e709aa 0x25636780950132)) (q (w 0x32dc02885b10f51 0x118c19584890133 0x1d1c2fa86570cb2 0x11462d86a30d3e) (w 0xb9c0634235975a 0x8d42758b970d9e 0x14d211ac6cf012a 0x1120bec17d09ca))) (q (q (w 0x5d41a640998132 0x21408a84850302 0x16c42d9828b04ba 0x26406783ab029a) (w 0x4641af835d07b2 0x254367836107ca 0x5d62fa83ea8133 0x5d400742c38846)) (q (w 0x56604686cf02b2 0x564211852f001d 0x26604a86cf0132 0x1b3c29782c3002d) (w 0xb0c00a4159812a 0x26404a86cf0a5e 0xe3c1c1409982b2 0xe8408a800b021e)))) (q (q (q (w 0x9bc3d28403093a 0x1e40a686270c4a 0x2544d8808d008a 0x12a434e83db046a) (w 0x1b3c342869f094e 0x5c4042400b8132 0x9ba03cc28b00f6 0xd3424e818319ae)) (q (w 0x12d44d88045122e 0x43e14586cf0d3e 0xd42047c08f0f8d 0x1b3c342810f02e6) (w 0x1ec042410f8516 0x6e403c8485021e 0x8d404a89b1011a 0x1a1434f84a70952))) (q (q (w 0x2e00580990d9e 0x10ac318897d0109 0x12743608c4c80f3 0x1a74130807904de) (w 0x234022800b019e 0x8d404a86cf1362 0x212005c0990d0a 0x1ee0a68185140a)) (q (w 0x18f41dd846100f1 0xd240b9808d00f6 0x254367828b06a2 0x1a14367869d0016) (w 0x5fc02d400b8132 0x17d4213863a80b7 0x5408c814680f3 0x1e439f800f0656))))) (q (q (q (q (w 0xccc2558331010a 0x11c06b88ed0b12 0x1a7a007c6cf0016 0x23b42bc800f094e) (w 0x1b3c005804701ae 0x131c1958048801f 0x1e606b86570a62 0x1ee434876b11ad)) (q (w 0x2561ac832f0b15 0x337a04cc3590af1 0x161a087c531098e 0x3bc10e41158b0a) (w 0xde404c41198166 0x102c0c086e28133 0x2cc06b85790b12 0x103c1258932828f))) (q (q (w 0xcc4042414d8b7a 0x6bc1a841598666 0x20402e815882e3 0xcfa0b9c265004e) (w 0xbec18c41758e9e 0x103408a874e82ff 0xde40a341158496 0xf4421a82668303)) (q (w 0x7f421d80f8830b 0x77c3bb871d0dbe 0x278c0df82510c1e 0x235c52483930f32) (w 0x51c00d8545030a 0x1143dd889d115e 0x172c18183790ba6 0x101420d85bf0b9a)))) (q (q (q (w 0x238207cc253008a 0x94c02280f90606 0x126c17789d281f3 0x125420280f907e6) (w 0x10d42bc40f984a6 0xdac5ae41fd87a2 0x22bc47088cf0b52 0x98618084ce846b)) (q (w 0x20c40ee826f8a6e 0x174c25a8b5d0ae2 0x20c417f826e8587 0x3e411a82c306d6) (w 0x9be02284b50ba6 0xb0e29884c70a4d 0x172c29382611055 0x12d42e98235080a))) (q (q (w 0xc4607c826f008a 0x151442387a710b1 0x149c25383cb0132 0x12d421985d3046a) (w 0xc440fe88a7114a 0x9bc1bc84050586 0xa0a161c04501f2 0xfcc415831185f2)) (q (w 0x8d413788a50586 0x11425a85d301f2 0x11c03c814684df 0x101413785a112aa) (w 0x5e434b414786f2 0x14e415b81f90dbe 0x161c04c830b109e 0xe4c27c84771936))))))) (q (q (q (q (q (q (w 0x8c1b3818103a2 0x234c51f84331476 0xde42e984b503fa 0x174c11a88970f6a) (w 0x232c4558045096a 0x10140a3810f01f2 0x337c13088368047 0x8d40a380230b96)) (q (w 0x174c25a804501f2 0xc0c2674023880a 0x2641888adc8133 0x8c2f18377080a) (w 0x20ec17e84ce8133 0xbfc1bb40f98e16 0x43c1a78830821f 0x101402280f90132))) (q (q (w 0x8e01185e306ee 0x26c2c381590a79 0xd741e283c9050e 0xcac00b80150c7a) (w 0x10142f185b717d6 0x56011840f06f2 0x103c31e82910a79 0xde4202841b0b7a)) (q (w 0x5602280150046 0x5e3a783310229 0x142204cc5bd0045 0x161a04dc3f3008a) (w 0xa3c25581590812 0x5404c863d0136 0x56011840f06f2 0x105204cc14d0045)))) (q (q (q (w 0x133c04c80451302 0xa0a00ac015092a 0x2b740b7880d0a76 0x10140228b390ee2) (w 0x1884011840f06f2 0x26600a86270b96 0xa0c4198af70f85 0x10cc621409b896a)) (q (w 0x235c41d87dd01f3 0x233a04dc4b50136 0x26c087c8310602 0x103c20a8017018a) (w 0xbd42678495008a 0x16140118099094e 0x133c0bf8379002a 0x560228099092a))) (q (q (w 0x11400bc12b1075 0x174c25a8aa5099e 0x11c400a4023802a 0x1e240a98328802b) (w 0x256c12940998166 0x126c2e984b5046a 0x11401180150e16 0x2ce42e5814c8137)) (q (w 0x1142028023002a 0xbdc129409b8136 0x126c04d8881000e 0x8e0228023002a) (w 0x104a04dc75502f9 0x1432062c6a10d06 0x14f208ac0e7034e 0x1a8c5d6868309ce))))) (q (q (q (q (w 0x13ac34f41478d3a 0x55c05b815a82a7 0x8b420881bb07b2 0x90c122807d0106) (w 0x6541a08269018a 0x13ac350833d071a 0x208c598830f00da 0x28f4041c4eb0d42)) (q (w 0x261405bc4eb0b6a 0x316022886b008a 0xfc0628a3d07bd 0xfc41d40c5800e) (w 0x27840ad40c5818a 0x94c24381af02af 0x163c028839482f3 0x4fc0dc88510a8a))) (q (q (w 0x1860fa88af00c2 0xc2c196896f10a1 0x7d4030819f068e 0x75c45785bd043a) (w 0x6a2030c1dd0522 0x235c24881390256 0x304031821100a2 0x5fe00488511206)) (q (w 0x144467848b11ad 0x3c4099816b0296 0xa4c3dd830b0572 0x2442889030182) (w 0x6a462e817f115e 0x37c3d641818256 0x1ac072815a81bf 0x11c29f858881cb)))) (q (q (q (w 0x1240fe839c832b 0x6ee0238588834f 0x3fa0e8c3950151 0xfc19e82df018e) (w 0xb8404141fd8312 0x1141ef81fd0a32 0xcf416f80ff0236 0x28f401f88230312)) (q (w 0x56403c81948107 0x22420cac0d7008e 0x7f622f83890cd6 0x9b2108c9eb1065) (w 0x1dac41142358c22 0x1f0c07b847884c3 0xbc03742699042 0x2082017c243047e))) (q (q (w 0x3dc41b830b00e2 0xe4c5dc80a90a26 0x20ac022883b0b4e 0x1cc059821a80e3) (w 0x2ab444080450bca 0xd4c01f813107ba 0x1442af88408437 0x2ab443c8881008a)) (q (w 0x138210dc03f0436 0x172c2bc85890666 0x9b614481588487 0x2120dbc1b71529) (w 0x9cc3b3426f835a 0x9ce160819f035a 0x18f453084290329 0x93416d4283808e)))))) (q (q (q (q (q (w 0xc00280dc849b 0x13a4036815a81bb 0x12e427e823480db 0xa2c0b842878ce6) (w 0xa26342869c82e3 0x2192147c6851801 0x337c203883705ce 0x2b2a144cba30512)) (q (w 0x3e607b80f9146a 0x2192144c8190511 0x1cc41b828905ca 0x11d441b4289906e) (w 0xa0a144c28911c2 0xa0e14580b303a6 0x45a00ac01509b5 0x110c152809507a2))) (q (q (w 0x1d3c1028965059a 0x74c0048359034a 0x2560e98665065e 0x65208bc5d30285) (w 0x14fc04685db14c2 0x188c38981e2834b 0x2d54010854901b2 0x16a462f85710ad2)) (q (w 0xdec3ee40d986d6 0xabe157869e854b 0xa9e15386930c99 0xbcc161cb471049) (w 0x103c00a817a85b7 0x5ee0fc86c6802b 0x20ec170cb6505b5 0xb6e02282db007e)))) (q (q (q (w 0xd3217ac3b10a95 0x74c0db430f835e 0x208a0dbc2db02b2 0x53c16d41d384fa) (w 0xa4418741b7836e 0xc3e2aa886885b7 0xc4607180eb1991 0x2b9218cc1690d45)) (q (w 0xca634e869f089a 0x1f0a196c0470755 0x35c0dd415f82be 0x6ec05285788377) (w 0x2eb457140a5808e 0x14c43c432f8d3a 0xcce0ae8ab68663 0xada19fc37116b9))) (q (q (w 0x76c0fc81c905aa 0x24fa15bc5450526 0x20a20f0c37303c2 0x23b4194402b8056) (w 0x2c6c1ef87d08653 0x12f406c434184ae 0x3661b5825916ba 0xd044d785190651)) (q (w 0xcc4438432984ae 0xd0628483288663 0x54e476851902a5 0x1b121a0c341000e) (w 0x80610082a31832 0x84e19483410425 0x6d64f185d30369 0xa8e10982f70651))))) (q (q (q (q (w 0xf221a0c9cf0101 0x72201cc3cf0072 0xbf441241c983f2 0xa8c1098329069b) (w 0xd2c13683fa8427 0x3ea136c1a90d9e 0x8e431b40fb81ce 0x1ec404081d70b0a)) (q (w 0x24145853f0b7a 0x206144821300c6 0x8964ae818d0449 0x1b3c0b68c7d0511) (w 0x20c20b6c21311da 0x1e3c4138241018e 0x6dc136890b02da 0x84c36782890102))) (q (q (w 0x14fc17e80968103 0x20ec181809682db 0x84c040853f02da 0x5b617287c68103) (w 0x7740b681b50431 0x113413c416d8d9e 0x2b720dbcadf0d3a 0x1b3c0db42398ada)) (q (w 0x8e20b6c16d11da 0x208a11cc637051e 0x5b417e824185d6 0x20604082890426) (w 0x208a0b6c2ff05b9 0x9e641d826d85da 0x20604082a382da 0xd241a881ad02b1)))) (q (q (q (w 0xbae004884a835b 0x11c0d2c28b0349 0x11c0d288ae85db 0x9be0cf826e834b) (w 0x4e425582150d81 0x122c0c6895d0342 0x6540508350831b 0x2cc1458a610c7a)) (q (w 0x84c040853f008e 0x65614883fa8103 0x1be20d0c2910359 0x37a0d6c295111a) (w 0x7d4097844904fe 0xc2c0ac896f00ba 0x20ec004845d10a2 0x14fc0d040df8352))) (q (q (w 0x5660408213025f 0x84c47686cf0acd 0x5e0ac80170102 0x2e6a008c01118d9) (w 0xba43e34081811a 0x74a109c7c30343 0x5c14481d385de 0x3a43cf401782b2)) (q (w 0xbbc41140e181c2 0xc54258815481d3 0x566191857282ab 0x34c210ac09f0b21) (w 0x193429180bf02f6 0x240c064844f08a2 0x168c0f085450526 0x2ea20bdc289002e)))))))) (q (q (q (q (q (q (q (w 0x10640bd837f15f6 0x21c42de80630072 0x175c4bd8c3d06ca 0x7744f185d30bba) (w 0x21b43cd82890236 0xe600b804500e6 0x34d434d822110e1 0x14442089e30ba6)) (q (w 0x13ac07385b510f2 0x114039803901fe 0x31414481dd1102 0x7243634039802e) (w 0x3242288237017e 0x175c2ee82931206 0x7842a2804113c6 0x5c2d1893f06aa))) (q (q (w 0x60205fc28903ba 0x3140ee80bf0432 0x2fe144811b002e 0x2fc04bc24b012d) (w 0x31401c80090c2a 0x52c10c4039802e 0x14443c805310e2 0x1e6c14481dd002e)) (q (w 0x11bc08383e880a7 0x1df4031820103e6 0x2be205fc0ab0166 0x2fc1ce84bb0616) (w 0x21041bf846d10a6 0x31444080b300a6 0x5fc4574053802e 0x1eec00b82890296)))) (q (q (q (w 0x11042458224817f 0x2fc46780e701f6 0x14414580b311ae 0x6a4004800b0c2a) (w 0x31414481dd00a6 0x220201cc039002e 0x31401c8045012e 0x51c07f4039802e)) (q (w 0x278c03985d3036a 0xa240628881078e 0x1f4c34e4053802e 0x25e3678407036a) (w 0x25c3ee80d30531 0x17742eb804108b2 0x77422589e30ba6 0xc3a04bc5a30a8a))) (q (q (w 0x77402980970432 0xb7201cc2890072 0xb7201cc039008a 0x31458640538016) (w 0xe400b8053002e 0x5f40aa85348073 0xe617f803880a7 0x18142918b7d0151)) (q (w 0x16f431f86370832 0x174c2ee882b15f6 0x1b3c4f18c3d062e 0xa2400785a3008a) (w 0x6da04bc28b002e 0x742064c6cf0ce2 0x1b6c36387490c0e 0x1e3c064810782ee))))) (q (q (q (q (w 0x31c4188545104e 0x314412800f0d9e 0x20ec02280510512 0x12dc11a40c9802e) (w 0x3241e9867d09fa 0x31c41888270f1e 0x209441d80450d9e 0xcfa064c017018a)) (q (w 0x9520a3c4bd0bba 0x28e42e985d715f6 0x5560ef81d906d6 0x2084332819f027d) (w 0x77c0aa882b0192 0x1e3c04b81d703b2 0x168c0638831028e 0x1b3c1448045001e))) (q (q (w 0x5c06288251076 0xe601c826d0072 0x9740408037082d 0xde14485a305b2) (w 0x3cc0ff804f0365 0x1e9416c408198f6 0xe204bc2890b46 0x90401c40c985fa)) (q (w 0x2c408e40398192 0x1c3409e8ac88193 0x171209ec61b0d8e 0xc7439e899700fe) (w 0x51e080885280ff 0x1fa0aac2f90a09 0x62c11d417b82c2 0x19fc0e0417d819a)))) (q (q (q (w 0x606079819682ff 0x3ea0b8c24b02e1 0x192453a40fb8352 0x6c4372802e8317) (w 0xc240ca848f08e6 0x9a017c4570d9e 0x204c10f41b184be 0x2a42c6839103ea)) (q (w 0x16f4248820f0c0a 0x21e41ef807300c6 0x1c01c888110e2 0x6ce14485a30a8a) (w 0x25d41a48073017d 0x216403185bd0682 0xab401c894b0512 0x2c140fc824c817f))) (q (q (w 0xc7442182a1132e 0x19fc1738c65168a 0x252c2a281b3017e 0xf40288039000e) (w 0xa2400b86fd055a 0x97445740bf8526 0xcc4007848311ae 0x1440038039017e)) (q (w 0x75c2b140bf802e 0x83c0d9c6a302d2 0xf7c0398135036a 0xa244408871078e) (w 0xab400b803d0072 0x1f7428d808e836b 0x41a047c039002e 0x172458381db004a)))))) (q (q (q (q (q (w 0x23c0698135143e 0xf40288545036a 0xa2400b86fd055a 0x4d418c41078526) (w 0xf1c10d83df00e6 0x5c01e80391102 0x5dc4eb41b5855a 0x4f4012872f0a8e)) (q (w 0x2c1c03f81db060e 0x3d40b089030b92 0x235c45780d3026a 0x41c0da800f011e) (w 0x1c4a580bf08b2 0xab401e80510072 0xa4c14480170dfa 0x12d41548a2a817f))) (q (q (w 0x52c44080730d46 0x41e14482ad007a 0x594434867f1685 0x1cc18582270b3a) (w 0x6a40ca8347047e 0x28c40288039020e 0x52c0eb836b04b2 0xa241568017007a)) (q (w 0x107c06c41358236 0x36614485a90072 0x9418386dd1685 0x89c397808f01ea) (w 0x4d422c823f0dbe 0x76c06c85d3020e 0x52c12c89bf03ae 0x1bf405f836b1462)))) (q (q (q (w 0xa241568293007a 0xe400b80071296 0x7d416986ae804b 0x6411186050b46) (w 0x18c2de84ff041e 0x21041bf83df00e6 0xa2401c888110e2 0x16f41a040bf802e)) (q (w 0x1b3c005848f00c6 0x2fc0048851108e 0x1bb205fc039002e 0x34c0be820f0366) (w 0x21c41e383df00e6 0x41e01c894b1102 0x5c33d867f0561 0x10dc64141358072))) (q (q (w 0xaac32681db00c2 0x168c0398135035a 0x2c1c0f082730a8a 0x160c01d84590b92) (w 0x23c069817d0c2a 0x252c14480bf020e 0x9401c8017000e 0x1cc57d8a3a8077)) (q (w 0x1852047c88106fe 0x3642e9808f0012 0x28c41b5811b0aae 0x34c0cc408f8512) (w 0x22041e383df00e6 0x11ea05fc0390512 0x433786071242 0x4d421888d70036))))) (q (q (q (q (w 0x254c28f8aed0b92 0x1f7406c80d31912 0x185413980730f76 0x23c2508459017e) (w 0xdac5188259137e 0x9401d83a30b52 0xa2400380391296 0xf7c0174001802e)) (q (w 0xbe412883b004b 0x19942be81fb1041 0x60c0c981870e96 0x16345d48529072a) (w 0x14ac30284190152 0x1e3c3e1882b041e 0x2c25a85450b46 0xa241ef84570d9e))) (q (q (w 0x209441d80170072 0xee01c894b005e 0x6da017c039005d 0x1f0c06a80cd1662) (w 0x1514020845b167e 0x115c367800b096a 0xdac2d4803907be 0x209441d80170512)) (q (w 0xe44a5803b005e 0x92000c0070002 0x199442540258522 0x217c2948b450306) (w 0x83c29586050832 0x12d41ef8017000e 0x3fc367803908ae 0x2a842c9847a805f)))) (q (q (q (w 0x212c0c182c08077 0xec46380511246 0xbc00d84a1174e 0x1b3c00584b5004a) (w 0x3fc1ef84570a36 0x5c01c8001119e 0x2e39983048003 0x9600080070585)) (q (w 0xdc2a2812d1025 0x1e7c41983fd0922 0x2e44cf81f500a2 0x18c20180311042) (w 0xa4400b82890b7a 0x20aa017c0090072 0x241c1cc4031850a 0xa340df8cf9057e))) (q (q (w 0x182462c86ef0e92 0x8432581370396 0x28ac229825902ee 0x209c41086111476) (w 0x15842ea85d90f1e 0x16a41b580931236 0x24142802f0062 0x19cc14480390236)) (q (w 0x9400084bf002e 0xc605781a0805f 0x2d0a01bc0390522 0xc1430581f90452) (w 0x1ccc054858f0276 0x72c5be870f0e4e 0x168c0208287046a 0xce433980390a8a))))))) (q (q (q (q (q (q (w 0xa2425f8b3f002e 0x1fc00581ca811f 0x1e3c4198499050e 0x14415686730072) (w 0x5c55285d50672 0x23c14484bf167e 0x5f407a85d51092 0x5c14487c3154a)) (q (w 0xdc4158037097e 0x2ba420c83a48017 0x2a4302860b0c72 0x10459f823516fa) (w 0x246c2e985d50bb2 0x19cc14485450b46 0x208203fc4bf002e 0x16f43e1807f0f4a))) (q (q (w 0x2c41580390522 0x4012802f006e 0x444410400b800e 0x1ac30f8b430f3e) (w 0x6f427c813b060a 0x20cc0f1828d145e 0x1c64399878f0f86 0x10c40e586090e1e)) (q (w 0x28ec11380ad0042 0x2cfc515845304b2 0x1764122823f0c22 0x246c0eb85d30baa) (w 0xe8c1b580930942 0x1c01780370016 0x12fc00b86730512 0xe401282910002)))) (q (q (q (w 0xc846308c1e8017 0xbe6668830804b 0xae201bc00b0002 0x2df404f80a90d5a) (w 0x176414382350b22 0x15143268aa509e6 0xa4c00b86730512 0x3cc51a8c1480ff)) (q (w 0x76c0cd86d70c0e 0x1a544f1815d0ad2 0x168c03f84b90986 0xa2414984390a8a) (w 0x4446b407f802e 0x8c24d84db09a2 0xa44207816f0286 0x214401c883b0496))) (q (q (w 0x2f22008c0450ec2 0xbd426e84d305e2 0x9ac12981af02f2 0x1104243801b0496) (w 0x292c3568478811f 0x235c07b83930f32 0x22bc1498545011e 0x20ec3ee8851002e)) (q (w 0x2ce2047c289008a 0x14b2049c045006a 0x2a612583b1076a 0xd4049849b0b01) (w 0x2cc01c84870152 0x2144008808f00f6 0x11400b87dd0ec2 0x5c06282f302d6))))) (q (q (q (q (w 0x137424388608023 0xc2c53a8c6d09f2 0x94c16d81af05d2 0x5c12580390602) (w 0x1d841808614806b 0x440d0833d006a 0x5c1188822806b 0x1ec130883280f7)) (q (w 0x1f0c3b08821002e 0x2a7c00a4035806a 0x19cc01a816f029a 0xe414080170022) (w 0x44170816b0496 0x38c07587ac8023 0xd6034861c802b 0x1ee18f860b0a25))) (q (q (w 0xbcc008800706d9 0x9f2047c011000e 0x11441d409385ce 0x23c01c83568153) (w 0xa2404980a8815b 0x1f0c222882a8127 0x2e626582890602 0x5c05c81171549)) (q (w 0x23c05680930996 0x5d4132814c811f 0x1140874093829e 0x23e0b8808f0022) (w 0x2b6008800705e6 0x44003808f0585 0x112c0058011815a 0x186c27e828c8017)))) (q (q (q (w 0xc142ec87310e5a 0xe41448aa509e6 0x23e00b86730022 0x2b6274831519c9) (w 0x1aaa05cc0370021 0xcac09880990372 0x14c0ab83150076 0x5c2458441019e)) (q (w 0x6a4073806d0022 0x14405c8ccf0072 0x632029c0170022 0x39c41980fb0882) (w 0x5c02880530172 0x14e19e86150022 0x14c04cc2130fb9 0x4540854053801e))) (q (q (w 0x39c27584970442 0x11a432c8596817f 0x39405f87011402 0xe40d480e702b6) (w 0xbac3ea40bf89d6 0x35602982ad0016 0x1e1c16880bb0ba1 0x2b42a6861d068a)) (q (w 0x2cc252802903ce 0x9cc00c81190abe 0x354004829101de 0x6602980ab0072) (w 0x10fa014c0090479 0xc2c15c84fb0162 0x2a9427985d908ba 0x1440d4800b096a)))))) (q (q (q (q (q (w 0xe41448011002e 0x39407d8c2080a7 0xa4c326843100a6 0x6a4073806d0a8a) (w 0x5c33982890072 0x11044ae813880a7 0x39c0d488330916 0x122c18584ee80db)) (q (w 0x14c14988d708ba 0x39c299805100da 0x5c01c80110352 0x6604c80190172) (w 0x6400880bf006d 0x14e2758456806f 0x2c00c80370faa 0x26400480198072))) (q (q (w 0x15a200cc0190052 0x2c144835b0dae 0x47c0c981588053 0xde079811d0b3a) (w 0xa600880170052 0x233a036c6e10751 0x2c418800b199a 0xa60ed80288133)) (q (w 0x182408e83370b39 0x1dc14380c301e6 0xe455284f30bb2 0xa4c21c82e90ce6) (w 0x2b614480170022 0x1a540ae80290665 0x3d405684b90986 0x5c14480110872)))) (q (q (q (w 0xc8c2ce40298526 0x5c00280f30102 0x176403b40818022 0x19cc01c8aa509e6) (w 0xa2400b801105d2 0x76c4eb806c80ef 0x130c34a833306b6 0xa404080770972)) (q (w 0x10e407a80510016 0xa2400b80110526 0x159406189028053 0xa4c21c8aa500ee) (w 0xdd2036c289002e 0x1aa42b783a90e86 0x2c48180c306b6 0x44149843900a2))) (q (q (w 0x65a040c289002e 0xaa42ae864d006e 0x19cc005808103b6 0xa4c21c80f500a2) (w 0xa242d480170022 0x1b425c84c30d2a 0x18b2014c0110052 0x31ec21e804f03f6)) (q (w 0x13cc03b85d901e6 0x1fc21c80f5154a 0x442a2864d0016 0xa4c00b86730512) (w 0x14844ea862c806f 0x31ec08e804f03f6 0x5740ed819701e6 0x12e4261869513c6))))) (q (q (q (q (w 0x168c03f864d006e 0xa4c21c80290a8a 0xa24005805101ea 0x185400b80110ce6) (w 0xa600c833d007a 0x319439e82510d95 0xde00b8011168a 0xf614484f3011e)) (q (w 0x3cc5a1809f1141 0x265c01b85c7039a 0x19cc005829b168a 0xde00b801101ea) (w 0x62a010c0210245 0x4400b81930a42 0x27c28e811c80db 0x12e401b882280ff))) (q (q (w 0x640148011007a 0x740904037867a 0xe5400f82b3127e 0x5c00880510016) (w 0x24fa00ec2890b46 0x741b7804d0042 0x193414e829f0dbe 0x1d043a5806d00fe)) (q (w 0x2c30d85910c12 0x151400b80510ce6 0x4426184b90512 0xc1438a8730803b) (w 0x16345a281c503c6 0x181c06d89e305ae 0x5c33980390baa 0x7e14485a30a8a)))) (q (q (q (w 0x265c3d384fb0429 0x2a9404785d9063a 0xdc2a2801f003a 0x64014833d0016) (w 0x14cc00b80110512 0x164200ec0290f1e 0x15ac35483ad0b82 0x16a42a481bf0722)) (q (w 0x13e44578553090a 0x13ec1dc80f101e6 0x31944cb873d02f6 0x21a433f831d168a) (w 0x11043dd800b019e 0xa4c21c805111ae 0x214441d80170022 0x641448099003a))) (q (q (w 0xadc27d8180803f 0x5c18e899702fe 0xa242a2800b0022 0x1443dd801f10d2) (w 0x5c00882930872 0xa2400e88511076 0x2ec168401d8032 0x9c43cf806902a2)) (q (w 0x303430e83450a9a 0x3bc2d680b302c6 0x9cc14880170156 0x2df4092401f8072) (w 0x474027830d01ba 0x11740cf8cbd01e2 0x64c37f871f0c3a 0x18b430d83d5010e))))))))) (q (q (q (q (q (q (q (q (w 0x4415680390016 0xa242a280170032 0x36c16a85128043 0x5c33985d50c0e) (w 0x82014c2890a8a 0x1ec58284b90986 0x4404b88230052 0x60c22e4037802e)) (q (w 0x13f427d85250616 0xf60088039002e 0xdc55285d90042 0x208c582807b0052) (w 0xa243c78097003e 0x7400b86730022 0xd1406085c2803f 0x9cc25285830c3a))) (q (q (w 0x3240cb40218072 0x5c00584ff0a42 0xc544e940298022 0xba4010855f09d2) (w 0xde00c801f003a 0x29d462b86070595 0xa9c34c80290d5e 0x278c16b815d03b6)) (q (w 0x19cc25c84c30d2a 0x15142d1804105d2 0xa614480170022 0x15140018c33024d) (w 0x44c28789368007 0x914242804b00d6 0x2c40eb8391023e 0x30c32682ab024a)))) (q (q (q (w 0x1dc44680a7000a 0x110433784f90006 0x2184390874b051a 0x26f40e585910c12) (w 0x10414882e9007a 0x13cc01c85450b46 0xa434b85d90ba6 0x64339833d055a)) (q (w 0xdc14480170022 0x2c017801d003e 0x7e1fb89928007 0x2d8c12780050d51) (w 0x181c38e858d0d62 0x7c26687030ed2 0x15142d18bdd0946 0x1eec15684b50042))) (q (q (w 0x21a414a84390cfe 0x2c41d80170022 0x641448003003a 0x49405883a6803f) (w 0x168c0308bdd0ad2 0x30c28f82ab0a8a 0xa342f0886f000a 0x18243b7871f0e96)) (q (w 0xab431183d50b22 0x10e433f82910f76 0xf41448869052a 0xc005883b003e) (w 0x7400b80110032 0x1e9445740058072 0x322a014c5a30b52 0x2c46780210abe))))) (q (q (q (q (w 0x117401a82448043 0x14a449f818303ae 0xa242e9877307ea 0xd601c82910022) (w 0x13e41648113027d 0xfb41b48523115e 0xd44f1856903ae 0x235c337803d000a)) (q (w 0x233c148801f137a 0xa4434867f0016 0x151400880170072 0x6400e80030042) (w 0xac3d640058512 0x272416688dd002a 0x323435881290616 0x8400285bf0c0e))) (q (q (w 0x26f446b866f0052 0xa44434867f003e 0x7400588cf0512 0x4400c80030072) (w 0x14c0004003802e 0xc34680110072 0x209c23288548003 0x14c000889d0002)) (q (w 0x2c000888b0072 0x5c06288808003 0x1600088248007 0x13ac062822b0f99) (w 0xb8c00240118d1a 0x466880010006 0x3fc01c80170022 0x31a000c00b0002)))) (q (q (q (w 0x74c41d40038d9e 0x209400182890002 0x2001c00b1062 0x4aa001c00304d6) (w 0xc0445740058602 0x417d80c48017 0x156c000c003002e 0x461cf80008007)) (q (w 0x21a200bc83b04da 0x15c14b40198202 0x200ec0010156 0x16ec000401f9212) (w 0xa61c080008043 0x2015c37d0001 0x16e400040358bde 0xe61bb8000806f))) (q (q (w 0x201ec54f0001 0x15fc00040418aa2 0x13e2bb8000809b 0x2029c5750001) (w 0xe1c00040578712 0x1ae0f8800080c3 0x2036c1e90001 0x178c00040778af6)) (q (w 0x1fe210800080f7 0x2040c42d0001 0x27fc00040879352 0x25e1628000811f) (w 0x204cc0031665 0x2734000409f8e8a 0x2ae6028000814f 0x2056c9790001)))))) (q (q (q (q (q (w 0x1c2c00040b19856 0x2ee3d580008173 0x205fc9f50001 0x31ac00040c18e56) (w 0x31665880008187 0x2063c9f30001 0x2a3400040c99806 0x36646a800081ab)) (q (w 0x206dc4f10001 0x140c00040dd8a02 0x15602a800081cb 0x2077c2cf0001) (w 0xc6c00040f38a22 0x3ee581800081eb 0x2083c2070001 0x824000410b84b6))) (q (q (w 0x10e02180008223 0x2089c5590001 0x26c400041158b2a 0x4664fb8000822f) (w 0x208ecb2d0001 0x1504000405f80be 0xe0018342823f 0x2090c3f10001)) (q (w 0x3b4000412388fa 0x4961e0800081db 0x2093c3ff0001 0x6ac00041038206) (w 0x4b60d180008253 0x2098c4550001 0xcd400041358676 0x4ee2568000826f)))) (q (q (q (w 0x2086c10d0001 0xc9c000413d8492 0x52e2718000827f 0x20a7c1ef0001) (w 0x7ac0004151864a 0x5661e6800082af 0x2019c0330001 0x2a3c000415b857a)) (q (w 0x28e051800082bb 0x20b1c1cf0001 0x794000416589b2 0x5d64d5800082e3) (w 0x20bbc7a10001 0x7f400040138026 0x4417f80168003 0x4416e801682f3))) (q (q (w 0x26c061401782f2 0x50428a84b28137 0xc542cd83e3093e 0x542061c41d0a62) (w 0x1a340bc417d85fe 0x20c007882482f3 0xf1a0bfc44b0432 0x5c0a5817f001e)) (q (w 0x5fe28c80128297 0x6060a5815b0145 0x4a089c1b90225 0x13ac09a401380e6) (w 0x208438888228307 0x122c04d84410026 0x4a04dc0170296 0x26c10b814b02b6))))) (q (q (q (q (w 0x26e00b8045002e 0x16d20a5c15b0295 0x52c0bf415b89d6 0x26e0c080170136) (w 0x9120a5c15101e9 0x25e04b817f89ee 0x16e28b805b08fd 0x13e43578c151701)) (q (w 0xe6c05e86050966 0x14c06c806b06ba 0x26c05980f50222 0x10c223866307b6) (w 0x297c42840bd819e 0xe840fa80f105fe 0x10c05980d9020e 0x2f425782790136))) (q (q (w 0x2f60a583db088e 0x3d610b82ff09ad 0xe405ec14b017a 0x20c4539883a8223) (w 0x6600c88508303 0x33c059818105fe 0x2f42e9811101ea 0x6205ec09b0086)) (q (w 0x33c13c82ff0166 0x66021814b01ea 0x116c0eb83650251 0x233c3ee80d310ae) (w 0x642e98181154a 0x6604d80bd096a 0x2084067804303d9 0x4f408e838a817b)))) (q (q (q (w 0x2f605e88228223 0x42466c89ad0109 0x584083820304c6 0x10c248808d0736) (w 0x2cc1488110811b 0x641ed814f0136 0x10c05980d8820f 0x111c04683db0136)) (q (w 0x2f60b680bc811b 0x64083808d01e9 0x67453984d68033 0x36601c8018811b) (w 0x174c06c80bd0119 0x4f200cc09b0032 0x26c0a8829102fe 0x2a9425f880c811b))) (q (q (w 0x174c1f083f30936 0x6600c809b0296 0x6600c80f5017a 0xbfc48d85d30295) (w 0x62444088250ce6 0x3c00c809b01fe 0x10c05981468033 0x21040288879019e)) (q (w 0x6604d8019000e 0x233c04d87630021 0x9bc1de40518136 0x29c40dd40bd8602) (w 0xa2c5308079022a 0xa4c05980470a7e 0x4c206cc01104f2 0x20cc25f8a3b06ca))))))) (q (q (q (q (q (q (w 0x51408941079076 0x34c07c410981ae 0x235c54880df0fba 0x37e0848107017a) (w 0xe8c1ce80470091 0x37c13c82ff034a 0x36405980d70086 0x2f2024c01900a2)) (q (w 0x212c428882105fe 0x26c00c81090092 0xae015804c8093 0x246a007c00f0091) (w 0xd942e984bf150e 0x2cc0a88077009e 0x3fc021888105fe 0x3c04d8007104a))) (q (q (w 0x4b419680a48093 0x49c06b80431636 0x4c04d8007104a 0x12404d8007104a) (w 0x1d2007c00f0032 0x2243a480d1038e 0x2a142838323072e 0x10cc07b8acb070a)) (q (w 0x640bd88328033 0x26c41883a30f86 0x66339878f104e 0x2cc00c8279029d) (w 0x66411883b067a 0x235c15282b510d1 0x8c296848d05fe 0x92c207814301de)))) (q (q (q (w 0x16ba024c2930166 0x2d402c862b00da 0x6bc059849300c6 0x6600c882080a3) (w 0x12442583d710a1 0x3c0d780510032 0xb7c41240198136 0x334404d80ff0093)) (q (w 0x95c176801900a3 0x40406788328033 0x1f0c411831d070a 0x4202cc0431042) (w 0x1640bc886905ca 0x144007816b0166 0x11c1bc812280a3 0x11c1bc81a680b3))) (q (q (w 0x1e203ac0d70086 0x10c0238379024a 0x2cc00c805100ea 0xe431f4019801e) (w 0x10e125840f0522 0x10c55285d30119 0x209441884cb001e 0xc0c059809b05f6)) (q (w 0xa0a021c0191076 0xc4c02c4047801e 0x10e021800f008e 0x10c00c82fd0021) (w 0x6601c80968023 0x10e3678127055d 0x3e00780450021 0x18c02f4011803a))))) (q (q (q (q (w 0x864418401d8146 0x1a84629810a808f 0x5c586812707be 0x8f4009809b01fe) (w 0x1c412800f002e 0x3c00e809b0022 0x38c1748936801f 0x484075801504e2)) (q (w 0x195c32f8a7d062a 0x2b409d80e50ca2 0x46081802102a2 0x484234806b0839) (w 0x56410b853e8027 0x4417f810304e2 0x4a00bc011061e 0x42009c1030052))) (q (q (w 0x1734121401d95ce 0x4c07a8c8b017e 0x5c00e801502b2 0x2e2008c0110206) (w 0x7400a8013062a 0x840088651014e 0x19445ce40118206 0x2b46138363040a)) (q (w 0xa440a880ab043a 0x9b400bc1030042 0x2fa00bc01705fe 0x4c64583150172) (w 0x40c0088017002a 0x197c01e8a7c8023 0x5632880138cae 0x54401083e10055)))) (q (q (q (w 0x4401788ce802f 0x2440fc80fc8023 0x3c427c82bb0572 0x344218848108f6) (w 0x114c1e183b71066 0xd9403f8a3b1376 0x8fc02680b10116 0x212433c891b0ba6)) (q (w 0x1e3c3e188230536 0x2cfc0a880211042 0xcf4018800f097e 0x97c1df401d8522) (w 0x8fc045823300fe 0x54401080dd0072 0x16a015c3e7001e 0x12d403f80850786))) (q (q (w 0x22c116806911ae 0x91405d895308b6 0x4341b28087047e 0x340a880dd0072) (w 0x34c148802b001e 0x22c1df807e801b 0x2ce411f804d0b9e 0x1f7441d800d0936)) (q (w 0xa440a88017003a 0xa8c008800f0042 0x1874137845c801b 0x54410e8c27040a) (w 0x3600680210522 0xc3c00682ff04f2 0xa2c1a0400d801a 0x3c010806318ba)))))) (q (q (q (q (q (w 0x21145f181368023 0x125c07380c90232 0x6a400840178052 0x5e01080168023) (w 0x3600680090021 0x4600682790125 0x55c23585ab08c5 0x76014816f04a6)) (q (w 0x3400882ff0125 0x9c13281488023 0x2e403d84df03aa 0x92c0a1814d0046) (w 0x440d7800f081e 0xc04074400d801a 0x32011c00d0023 0x36011883b0256))) (q (q (w 0x125c01480210065 0x14c14780148043 0x49c367803504ea 0x343678116802b) (w 0x22c032821e801b 0x91402b823f00d2 0x3401c80dd02a2 0x9b4011c00f0516)) (q (w 0x5740d840298006 0xe40a88639047e 0xa460783030832 0x3c14580030f86) (w 0xecc57984008053 0x12c12386110b7e 0x12d42748add06ca 0x166c23381390d56)))) (q (q (q (w 0xcf407381a90b6a 0x20ac2d3878f104e 0x122c08d8441001a 0x174037402b801e) (w 0x54409d82450102 0x131455283030ba6 0xa2c014811d0056 0x20ec33982170006)) (q (w 0xdc0b680228007 0x1600180050006 0x25bc0fa817d0439 0xcf430a8c5d0616) (w 0xa614580370352 0x2c4082806d0df5 0x119c01d81330172 0x110424585b50b36))) (q (q (w 0xa401b80e709ae 0x3c0d4800d0036 0x8fc045821c8053 0xae007803902a2) (w 0x1600280290005 0xdc14582fd0055 0x62001c0050006 0xa44002c151006e)) (q (w 0x233c3b18019801a 0x19b2001c0ed0006 0x1e7c02a808f0cbe 0x20ac69a8833004a) (w 0x3ec006801b1076 0x9600780370516 0x15c032802719e5 0x374040803902ba))))) (q (q (q (q (w 0x5b4014c00f02a2 0x9401b828b04ee 0x96001800d0012 0x233c41882ff0009) (w 0x1600680250516 0x9602081e7009d 0x4302866f0421 0xa2c00a8637051e)) (q (w 0xdc04c86cf02ea 0x3c006882b024e 0x3c006882b0b4e 0x325c1638346805f) (w 0x18fc000842f0142 0xa2c0b28275002a 0xdc367803502ea 0xc0178127001a))) (q (q (w 0x11c09f4001800a 0x600080050d9e 0x4001c44b0031 0x1641d826d0003) (w 0x3b4002816d0001 0x1601180188003 0x40974015806e 0x7c09d842e8033)) (q (w 0x3401b815101de 0x4087853f0072 0x9e4000c0030032 0xc0b680008007) (w 0x1874002400181da 0x10a401b819505b6 0x1f2a001c24b01de 0x13e413388310196)))) (q (q (q (w 0x20ec33987c30d5e 0x1fc40ae8172800b 0x181400180050012 0x4340a887db06ca) (w 0x3400d803901ba 0x3c1458045006e 0x140228278800b 0xa002c0011066)) (q (w 0x3400540038002 0x12c0404009808a 0x3bc1b284190766 0x169c005c24b01ba) (w 0xc00080090033 0x644574009801e 0x7e0078045001a 0x5b2004c0090009))) (q (q (w 0x240008005008a 0x3400c882a800b 0xc0400f4009801e 0xe00080090006) (w 0x271c13486ad00e1 0x20ac3e188210726 0x2617f800f001a 0xe4c14981c31495)) (q (w 0xebc42880f70b4e 0x1d84004883b054a 0x3c0008045001a 0x40b58003000a) (w 0x9b4000800a800b 0x3c006882b0b4e 0x52001c00305fe 0x10c41d886905ca)))))))) (q (q (q (q (q (q (w 0x7a004c0010006 0x400180a905fa 0x404a40038012 0x40b58003000a) (w 0xa041fc809c8003 0xdc06d80ef01ba 0xfc4384003801e 0xa002c0011056)) (q (w 0x4346850b15ce 0x2f242d280128007 0xe40868151009e 0x5c401b81630036) (w 0x5540078441090e 0x2600080030d1a 0x2041b2804b19c1 0x554005c00f01ba))) (q (q (w 0x169c34680090322 0x40018163000a 0x46814003801e 0x15c5f680288013) (w 0x374140808101b6 0x1cc197400d806e 0x400ac127104a 0x2dc17b800c8033)) (q (w 0x6401f8035042e 0x2402280030012 0xa0405740038006 0xdc140802a801b) (w 0xc07f804905fe 0xd40b340198002 0x8e004801f824e 0xc07f80490032)))) (q (q (q (w 0x1f401340038002 0x1840ae8637085e 0x3740a8828101b6 0x3c01b803901de) (w 0x9e0008b508033 0x1a342858ae70031 0x1a9c56740198002 0x150c033819119c2)) (q (w 0xd9402b804f06ba 0x4340a88281004a 0x169c00d803901ba 0x3c01b8163000a) (w 0x45a880298002 0x1a34001802909ea 0x5400440038032 0xa60008003002b))) (q (q (w 0x28f401f89850305 0xe00180090052 0x3601180270019 0x1240068aad05e5) (w 0xf1c00180ff000e 0x75425940038002 0x5dc18a80c30282 0x3142cf86570cba)) (q (w 0x394012804f00ae 0xdc0a880dd01b6 0x3600080390006 0x116c25a812d19a1) (w 0x3741b2882501a6 0x43e4800d01fe 0x2c6c0b28238801b 0xdc09d82810072))))) (q (q (q (q (w 0x39429e83ef02a2 0xdc00680030276 0xbca011c00102a2 0x3344a1845b0996) (w 0x3741b2802301fe 0x36000800d0f92 0x141458d84eb013d 0x8e000800d0006)) (q (w 0x22040938b1b065d 0x3401180010606 0xf408f40238006 0x4b401a84b502d2) (w 0x2094013800901a6 0x341a680370002 0x401180ff0f92 0x31418880c2801b))) (q (q (w 0x36c06a802500ae 0xc01b815101ba 0x2a011c039001a 0x644005c00f0b4e) (w 0x14001801b030a 0x40078023003a 0x1417d800c800b 0x49c041815e800b)) (q (w 0x160028009001a 0x27a00ec00d05f2 0xc0a940238a32 0x32001c01d0012) (w 0x1c002800305ee 0x41614003801a 0x15b4263822e800b 0x166c233835d018a)))) (q (q (q (w 0x110424580c717b2 0x8400d8039086a 0x23e2004c00f0006 0x1fac00580030042) (w 0xbec00280190012 0x1600282f9000a 0xc002801101cd 0x2204275812c800b)) (q (w 0x260008005104a 0x322c00585b511ad 0x22bc01b815101aa 0xc00b80050306) (w 0x4b44358022801b 0xc004815b09d6 0x24264883a8013 0x260008005001a))) (q (q (w 0x3600080050029 0x2c46b848b13f5 0x54402780610026 0x22bc01b810d01ba) (w 0x8400d80050182 0x2e00780030002 0x135452382170045 0x94030801301c2)) (q (w 0xdc08680dd01e6 0x3400280c1005a 0x3ba002c0030016 0x1cc25a85290832) (w 0x63c0058005025a 0x32002c009001a 0x16004800505ee 0xcc0a8815d0189)))))) (q (q (w 0x260018005041a 0x4d2005c00103ed 0x112c005820b0432 0x2e0008825000a) (w 0x9ec01b85090011 0x1140008003000a 0x26040054009800a 0x114001800901ce)) (q (w 0x412b4003800a 0x1c00f8824800b 0x18001000a 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h90 h92 h93 h94 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474453 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3979,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z945 84),(R u101 Z1937 101),Z2799⟩,⟨⟨(R u71 Z328 71),Z4077,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u120 (R u84 Z1221 84) 120),Z2220,(R u121 Z3132 121)⟩,⟨Z519,(R u30 Z1519 30),Z2389,Z3424⟩,⟨(R u71 Z751 71),Z1752,Z2594,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4017 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u84 Z1020 84) u92 92),(R Z2034 u56 56),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z369 71),Z4102,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1254 57),(R Z2275 u124 124),(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1569,Z2439,Z3506⟩,⟨Z790,Z1817,Z2647,Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4035,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1125,(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨⟨Z440,Z4129,Z440,Z440⟩,Z1378,Z2342,Z3263⟩,⟨Z632,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2487,Z3635⟩,⟨(R u1 Z819 1),Z1858,(R u37 Z2703 37),Z3939⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4057 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1172 71),Z2158,(R u121 Z2944 121)⟩,⟨⟨Z470,Z4156,Z470,Z470⟩,(R u30 Z1503 30),Z2369,Z3323⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1703 65) 101),Z2548,Z3701⟩,⟨Z884,(R u101 Z1896 101),(R Z2777 u56 56),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z952 84),(R u37 (R u7 Z1962 7) 37),Z2821⟩,⟨⟨(R u7 Z339 7),Z4084,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1225 84),Z2251,(R u121 Z3143 121)⟩,⟨Z526,(R u30 Z1525 30),Z2408,Z3443⟩,⟨Z768,Z1758,Z2613,Z3897⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4021 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1046 u5 5),(R u120 Z2054 120),(R u120 Z2890 120)⟩,⟨⟨(R u1 Z389 1),Z4107,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u30 Z1305 30),(R u101 Z2307 101),Z3226⟩,⟨Z577,Z1577,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545⟩,⟨Z796,Z1825,(R u60 Z2661 60),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4040,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1135 7),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨Z450,Z4133,Z450,Z450⟩,Z1386,Z2347,(R u120 Z3299 120)⟩,⟨(R u30 Z664 30),(R (R Z1654 u92 92) u94 94),(R u57 Z2497 57),Z3644⟩,⟨(R Z833 u145 145),Z1867,(R Z2722 u181 181),Z3945⟩⟩,⟨⟨⟨Z287,(R Z4063 u93 93),Z287,Z287⟩,Z1182,(R Z2168 u122 122),(R u121 Z3038 121)⟩,⟨Z481,(R u30 Z1507 30),Z2373,Z3328⟩,⟨(R u7 Z722 7),Z1724,(R (R Z2562 u58 58) u178 178),Z3745⟩,⟨(R u84 Z894 84),(R u101 (R Z1904 u69 69) 101),Z2784,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z999 84),(R u101 (R u71 Z1988 71) 101),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z343 7),Z4088,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1235,Z2258,(R u30 Z3167 30)⟩,⟨Z535,Z1559,Z2415,Z3469⟩,⟨Z775,Z1765,(R (R Z2620 u59 59) u179 179),(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4025 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1073 u69 69) u93 93),Z2064,(R u120 Z2901 120)⟩,⟨⟨(R u1 Z402 1),Z4113,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1353,(R u101 Z2317 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z594,Z1588,Z2466,Z3602⟩,⟨Z801,(R (R Z1843 u44 44) u164 164),(R u120 Z2679 120),Z3925⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4048,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1148 7),Z2135,(R u121 Z2936 121)⟩,⟨⟨Z455,Z4139,Z455,Z455⟩,(R Z1391 u92 92),Z2358,Z3306⟩,⟨(R Z699 u94 94),(R (R Z1658 u92 92) u94 94),(R u121 Z2523 121),Z3661⟩,⟨(R u65 Z849 65),(R u37 Z1873 37),Z2748,Z3949⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4067,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1209 84),Z2185,Z3105⟩,⟨Z493,(R u30 Z1511 30),Z2377,Z3382⟩,⟨(R u71 Z736 71),Z1729,(R (R Z2567 u58 58) u178 178),Z3813⟩,⟨(R u84 Z906 84),(R u37 Z1908 37),(R u120 Z2791 120),Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1009 84),Z2011,(R u120 Z2841 120)⟩,⟨⟨(R u71 Z365 71),Z4092,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1245 57),Z2267,Z3186⟩,⟨Z545,Z1564,Z2430,Z3496⟩,⟨Z779,Z1791,Z2643,(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z4029 u90 90),Z88,Z88⟩,(R u30 Z1087 30),(R u57 Z2076 57),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z422 65),Z4118,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2332,Z3259⟩,⟨(R Z598 u92 92),(R Z1603 u93 93),Z2482,Z3612⟩,⟨Z808,Z1849,(R u120 (R u84 Z2686 84) 120),Z3930⟩⟩,⟨⟨⟨Z182,(R Z4053 u93 93),Z182,Z182⟩,(R u71 Z1165 71),(R (R Z2142 u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨Z460,Z4147,Z460,Z460⟩,(R u30 Z1457 30),Z2365,Z3318⟩,⟨(R Z703 u94 94),(R u37 (R u1 Z1677 1) 37),Z2537,Z3668⟩,⟨Z871,(R u101 Z1890 101),Z2770,Z3953⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4071,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u120 (R u84 Z1215 84) 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨Z509,(R u30 Z1515 30),Z2382,Z3388⟩,⟨(R u71 Z745 71),Z1737,Z2590,Z3823⟩,⟨Z932,(R u101 Z1932 101),(R u120 Z2795 120),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3999 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z947 84),(R u101 Z1938 101),Z2804⟩,⟨⟨(R u71 Z330 71),Z4078,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1222,Z2221,(R u121 Z3136 121)⟩,⟨Z522,(R u30 Z1520 30),Z2392,Z3425⟩,⟨Z758,Z1753,Z2600,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4018 u90 90) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1021 84) u92 92),(R u120 Z2049 120),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z370 71),Z4103,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1276 121),(R u37 Z2281 37),(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1571,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3519⟩,⟨Z791,Z1818,(R u60 Z2649 60),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4036,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1126 u94 94),(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨Z443,Z4130,Z443,Z443⟩,Z1379,Z2343,(R u120 Z3292 120)⟩,⟨(R (R Z649 u69 69) u93 93),Z1641,Z2488,Z3637⟩,⟨(R u1 Z821 1),Z1859,(R u37 Z2712 37),(R Z3942 u90 90)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4058 u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1174 71),(R Z2164 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z473,Z4157,Z473,Z473⟩,(R u30 Z1504 30),Z2370,Z3324⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1704 65) 101),Z2551,Z3703⟩,⟨(R Z885 u20 20),(R u101 Z1898 101),(R u120 Z2780 120),(R Z3962 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,Z958,(R u37 (R u7 Z1971 7) 37),Z2824⟩,⟨⟨(R u7 Z340 7),Z4085,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u120 (R u84 Z1226 84) 120),Z2253,(R Z3155 u93 93)⟩,⟨Z529,Z1553,Z2409,Z3445⟩,⟨Z771,Z1760,(R (R Z2615 u59 59) u179 179),Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4022 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1047 u5 5),(R u120 Z2056 120),(R u120 Z2893 120)⟩,⟨⟨(R u1 Z395 1),Z4108,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3227⟩,⟨Z579,Z1584,Z2462,Z3551⟩,⟨Z797,Z1831,(R u120 Z2674 120),Z3921⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,(R u7 Z1139 7),Z2117,(R u57 Z2928 57)⟩,⟨⟨Z452,Z4134,Z452,Z452⟩,(R Z1388 u92 92),Z2348,Z3300⟩,⟨(R u30 Z668 30),(R (R Z1655 u92 92) u94 94),(R u57 Z2503 57),Z3645⟩,⟨(R u65 Z840 65),Z1868,(R u101 Z2729 101),Z3946⟩⟩,⟨⟨⟨Z290,(R Z4064 u93 93),Z290,Z290⟩,Z1184,(R Z2169 u122 122),(R u121 Z3039 121)⟩,⟨Z484,(R u30 Z1508 30),Z2374,Z3351⟩,⟨(R u7 Z723 7),Z1726,(R (R Z2563 u58 58) u178 178),Z3750⟩,⟨Z897,Z1905,Z2786,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1000 84),(R u101 (R u71 Z1997 71) 101),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z344 7),Z4089,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1239 57),Z2260,(R u30 Z3168 30)⟩,⟨Z538,Z1560,Z2418,Z3488⟩,⟨Z776,Z1773,Z2639,Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4026 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1075 u69 69) u93 93),(R u57 Z2067 57),(R u120 Z2902 120)⟩,⟨⟨(R Z410 u137 137),Z4114,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1355,Z2325,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z595 u92 92),Z1589,Z2473,Z3604⟩,⟨Z802,(R (R Z1844 u44 44) u164 164),(R u120 (R u84 Z2680 84) 120),Z3926⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4050 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1149 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z456,Z4141,Z456,Z456⟩,(R Z1392 u92 92),Z2359,(R u120 Z3310 120)⟩,⟨Z700,Z1659,(R u121 Z2525 121),Z3663⟩,⟨(R u65 Z854 65),(R u37 Z1885 37),Z2753,Z3950⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4068,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1210,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z496,(R u30 Z1512 30),Z2378,Z3384⟩,⟨(R u71 Z739 71),Z1732,Z2586,Z3816⟩,⟨(R Z915 u90 90),(R u37 Z1910 37),(R u120 Z2792 120),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u84 Z1017 84) u92 92),Z2022,Z2843⟩,⟨⟨(R u71 Z366 71),Z4094,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1248 57),(R Z2270 u124 124),(R Z3205 u122 122)⟩,⟨Z546,Z1565,Z2432,Z3500⟩,⟨Z782,Z1799,Z2644,Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4032 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u30 Z1091 30),(R u57 Z2080 57),(R u120 Z2909 120)⟩,⟨⟨(R u65 Z424 65),Z4120,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2336,Z3260⟩,⟨(R Z621 u5 5),(R Z1605 u93 93),Z2484,Z3613⟩,⟨Z809,Z1851,(R u84 Z2689 84),Z3935⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4054 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1167 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨Z461,Z4151,Z461,Z461⟩,(R Z1473 u157 157),Z2366,Z3319⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1678 1) 37),Z2541,Z3670⟩,⟨Z873,(R u101 Z1891 101),Z2771,Z3955⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4072,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u120 Z1217 120),Z2217,(R u57 Z3116 57)⟩,⟨Z512,(R u30 Z1516 30),Z2383,Z3390⟩,⟨(R u71 Z746 71),Z1749,(R Z2591 u122 122),Z3824⟩,⟨Z935,(R u101 Z1933 101),Z2796,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z948 84),(R u101 Z1939 101),Z2806⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4080,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u120 Z1223 120),Z2222,(R u121 Z3137 121)⟩,⟨Z523,(R u30 Z1521 30),Z2394,Z3427⟩,⟨Z764,Z1754,Z2604,Z3895⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4019 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1022 84) u92 92),(R u120 Z2051 120),(R u120 Z2888 120)⟩,⟨⟨Z386,Z4105,Z386,Z386⟩,(R u121 Z1277 121),(R u37 Z2291 37),Z3211⟩,⟨Z574,Z1572,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨Z794,Z1819,Z2650,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4037,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1128 u94 94),(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨Z444,Z4131,Z444,Z444⟩,Z1384,Z2345,Z3294⟩,⟨(R (R Z651 u69 69) u93 93),Z1642,(R u57 Z2490 57),Z3641⟩,⟨(R u1 Z823 1),Z1865,(R u37 Z2714 37),Z3943⟩⟩,⟨⟨⟨Z189,(R Z4059 u93 93),Z189,Z189⟩,(R u71 Z1175 71),(R Z2166 u122 122),(R u121 Z3036 121)⟩,⟨⟨Z477,Z4160,Z477,Z477⟩,(R u30 Z1505 30),Z2371,Z3325⟩,⟨(R u7 Z716 7),Z1712,Z2554,Z3706⟩,⟨(R Z887 u20 20),(R u101 Z1899 101),(R u120 Z2781 120),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u37 (R u7 Z1973 7) 37),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z341 7),Z4086,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u120 (R u84 Z1227 84) 120),Z2254,Z3158⟩,⟨Z531,Z1554,Z2411,Z3446⟩,⟨Z773,Z1761,(R (R Z2616 u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4023 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1050,(R u120 Z2057 120),(R u120 Z2896 120)⟩,⟨⟨(R u1 Z396 1),Z4109,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1341,(R u101 Z2313 101),Z3231⟩,⟨Z581,Z1585,Z2463,Z3599⟩,⟨Z798,(R (R Z1839 u44 44) u164 164),Z2676,Z3922⟩⟩,⟨⟨⟨Z156,Z4043,Z156,Z156⟩,(R u7 Z1145 7),Z2124,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z453,Z4135,Z453,Z453⟩,(R Z1389 u92 92),Z2354,(R u120 Z3304 120)⟩,⟨(R u30 Z671 30),(R Z1656 u94 94),(R u121 Z2516 121),Z3647⟩,⟨(R u65 Z843 65),Z1869,(R u101 Z2734 101),Z3947⟩⟩,⟨⟨⟨Z293,Z4065,Z293,Z293⟩,Z1196,Z2170,(R u121 Z3040 121)⟩,⟨(R Z487 u90 90),(R u30 Z1509 30),Z2375,Z3352⟩,⟨(R Z728 u143 143),Z1727,(R (R Z2565 u58 58) u178 178),Z3756⟩,⟨(R u84 Z902 84),(R u37 Z1906 37),Z2788,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1002 84),(R u101 (R u71 Z1999 71) 101),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z362 71),Z4090,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1242 57),Z2262,(R u30 Z3178 30)⟩,⟨Z540,Z1562,Z2420,Z3493⟩,⟨Z777,Z1787,Z2641,Z3906⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4027 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R u57 Z2070 57),(R u120 Z2906 120)⟩,⟨⟨(R u65 Z415 65),Z4115,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1358,Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z596 u92 92),Z1597,Z2478,Z3609⟩,⟨Z803,Z1845,(R u84 Z2683 84),Z3927⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4051 u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1158 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z458,Z4142,Z458,Z458⟩,(R u30 Z1449 30),Z2361,(R Z3313 u124 124)⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1666 1) 37),(R u121 Z2529 121),Z3665⟩,⟨Z859,(R u37 (R Z1888 u5 5) 37),Z2758,Z3951⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4069,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u120 Z1212 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3110 57)⟩,⟨Z499,(R u30 Z1513 30),Z2380,Z3385⟩,⟨(R u71 Z740 71),Z1734,(R Z2588 u122 122),Z3820⟩,⟨Z917,(R u37 Z1911 37),(R u120 Z2793 120),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4015,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u84 Z1018 84) u92 92),Z2026,Z2850⟩,⟨⟨(R u71 Z367 71),Z4099,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1250 57),(R Z2272 u124 124),(R (R Z3206 u94 94) u122 122)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1566,Z2434,Z3501⟩,⟨Z785,Z1813,Z2645,Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4033 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1109,(R u57 Z2083 57),(R u120 Z2910 120)⟩,⟨⟨(R u65 Z430 65),Z4121,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2340,Z3261⟩,⟨(R Z623 u5 5),Z1606,Z2485,Z3632⟩,⟨Z811,Z1852,(R u120 (R u84 Z2692 84) 120),Z3936⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4055 u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1169 71),Z2145,(R u121 Z2942 121)⟩,⟨⟨Z465,Z4152,Z465,Z465⟩,(R u30 Z1501 30),Z2367,Z3321⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1692 65) 101),Z2545,Z3689⟩,⟨Z882,(R u101 Z1892 101),Z2772,Z3958⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4073,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1219 84),Z2218,(R u57 Z3117 57)⟩,⟨Z514,(R u30 Z1517 30),Z2385,Z3413⟩,⟨(R u71 Z748 71),Z1750,(R Z2592 u122 122),Z3825⟩,⟨(R Z938 u20 20),(R u101 Z1934 101),Z2797,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4001 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z950 84),(R u101 Z1940 101),Z2817⟩,⟨⟨Z334,Z4083,Z334,Z334⟩,(R u120 Z1224 120),Z2250,(R u121 Z3142 121)⟩,⟨Z525,(R u30 Z1524 30),Z2401,Z3430⟩,⟨Z765,Z1755,Z2606,Z3896⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4020 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,(R u120 Z2053 120),(R u120 Z2889 120)⟩,⟨⟨Z387,Z4106,Z387,Z387⟩,(R u30 Z1293 30),(R u101 Z2304 101),Z3225⟩,⟨Z576,Z1574,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨Z795,Z1822,(R u60 Z2655 60),Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4038,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1129,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z447,Z4132,Z447,Z447⟩,Z1385,Z2346,(R u120 Z3298 120)⟩,⟨Z652,(R (R Z1653 u92 92) u94 94),(R u57 Z2493 57),Z3642⟩,⟨(R u1 Z827 1),Z1866,(R u37 Z2716 37),(R Z3944 u93 93)⟩⟩,⟨⟨⟨Z285,(R Z4060 u93 93),Z285,Z285⟩,Z1177,(R Z2167 u122 122),(R u121 Z3037 121)⟩,⟨⟨Z479,Z4167,Z479,Z479⟩,(R u30 Z1506 30),Z2372,Z3327⟩,⟨(R u7 Z720 7),Z1723,Z2560,Z3742⟩,⟨(R u84 Z891 84),(R u101 Z1901 101),(R u120 Z2783 120),(R Z3964 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4005,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z997 84),(R u37 (R u7 Z1974 7) 37),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z342 7),Z4087,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u120 Z1228 120),Z2256,Z3166⟩,⟨Z532,Z1557,Z2414,Z3449⟩,⟨Z774,Z1763,(R (R Z2618 u59 59) u179 179),(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1056,Z2059,(R u120 Z2899 120)⟩,⟨⟨(R u1 Z398 1),Z4112,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1352,(R u101 Z2316 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z593 u92 92),Z1586,Z2465,Z3601⟩,⟨Z800,(R (R Z1842 u44 44) u164 164),(R u84 Z2677 84),Z3924⟩⟩,⟨⟨⟨Z159,Z4044,Z159,Z159⟩,(R u7 Z1146 7),Z2126,(R u121 Z2935 121)⟩,⟨⟨Z454,Z4138,Z454,Z454⟩,(R Z1390 u92 92),Z2356,(R u120 Z3305 120)⟩,⟨Z696,(R Z1657 u92 92),(R u121 Z2519 121),Z3651⟩,⟨(R u65 Z845 65),Z1870,(R u101 Z2742 101),Z3948⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4066,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1205 u20 20) u56 56),Z2181,(R u121 Z3041 121)⟩,⟨(R Z490 u90 90),(R u30 Z1510 30),Z2376,Z3359⟩,⟨(R u71 Z733 71),Z1728,(R (R Z2566 u58 58) u178 178),Z3810⟩,⟨(R u84 Z903 84),(R u37 Z1907 37),(R u120 Z2790 120),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4010,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1008 84),(R u101 (R u71 Z2000 71) 101),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z364 71),Z4091,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1244 57),Z2264,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z541,Z1563,Z2421,Z3495⟩,⟨Z778,Z1788,Z2642,(R Z3907 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4028 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u30 Z1085 30),(R u57 Z2074 57),(R u120 Z2907 120)⟩,⟨⟨(R u65 Z418 65),Z4116,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2330,Z3258⟩,⟨(R Z597 u92 92),Z1598,Z2479,Z3610⟩,⟨Z804,Z1848,(R u120 Z2685 120),Z3928⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4052 u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1163 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨⟨Z459,Z4145,Z459,Z459⟩,(R u30 Z1450 30),Z2362,Z3317⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1672 1) 37),(R u121 Z2532 121),Z3666⟩,⟨Z864,(R u101 Z1889 101),Z2760,Z3952⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4070,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1213 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨Z503,(R u30 Z1514 30),Z2381,Z3386⟩,⟨(R u71 Z742 71),Z1735,(R Z2589 u122 122),Z3821⟩,⟨Z928,(R u37 Z1913 37),(R u120 Z2794 120),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4016,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1019 84),Z2029,Z2858⟩,⟨⟨(R u71 Z368 71),Z4100,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1251 57),(R Z2274 u124 124),(R (R Z3207 u94 94) u122 122)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1568,Z2435,Z3505⟩,⟨Z787,Z1814,Z2646,Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4034 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1124 u94 94),Z2086,(R u120 Z2911 120)⟩,⟨⟨Z436,Z4128,Z436,Z436⟩,(R (R Z1367 u59 59) u155 155),Z2341,Z3262⟩,⟨Z626,(R u30 Z1609 30),Z2486,Z3633⟩,⟨(R u1 Z814 1),Z1857,Z2700,Z3938⟩⟩,⟨⟨⟨Z185,(R Z4056 u93 93),Z185,Z185⟩,(R u71 Z1171 71),Z2148,(R u121 Z2943 121)⟩,⟨⟨Z467,Z4153,Z467,Z467⟩,(R u30 Z1502 30),Z2368,Z3322⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),Z2547,Z3696⟩,⟨Z883,(R u101 Z1895 101),(R Z2776 u56 56),Z3959⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4074,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1220 84),Z2219,(R u57 Z3118 57)⟩,⟨Z515,(R u30 Z1518 30),Z2388,Z3417⟩,⟨(R u71 Z749 71),Z1751,(R Z2593 u122 122),Z3854⟩,⟨(R Z940 u20 20),(R u101 Z1936 101),Z2798,Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
