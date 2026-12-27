import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 855787295844155546) (lf 123710025212065) (lf 3408255)) (node (lf 1237015) (lf 97926681079912863791333380) (lf 7315497005) (lf 126456051843126)) (node (lf 14966579351) (lf 44535388905489) (lf 25502253148) (lf 126459138850916)) (node (lf 8707709976289488437388) (lf 1008925627905540248) (lf 3408193) (lf 8707709976289488437388))) (node (node (lf 24740957921293) (lf 34638576148527) (lf 15772459235) (lf 105563317338136)) (node (lf 84122774184073) (lf 5436416071) (lf 132507192090799) (lf 116561118134336)) (node (lf 123705863938201) (lf 5839167571) (lf 9408965512754617893054) (lf 123705863938201)) (node (lf 35737416622125) (lf 6241869909) (lf 3260753) (lf 35737416622125))) (node (node (lf 5436088337) (lf 140200551866551) (lf 131407143526599) (lf 10469629980)) (node (lf 12550643867) (lf 12175328519692063703106) (lf 132507191877809) (lf 126457259802696)) (node (lf 1876133) (lf 121510330671253) (lf 3449251) (lf 1876133)) (node (lf 16174686353) (lf 1008927827197329564) (lf 3342687) (lf 16174686353))) (node (node (lf 1728663) (lf 141300197728417) (lf 7449976939) (lf 117659287601196)) (node (lf 8117414157133615939732) (lf 15906480325) (lf 2056403) (lf 17047347326)) (node (lf 11812503688) (lf 9076798002144061571222) (lf 3490073) (lf 11812503688)) (node (lf 105015642742935) (lf 123710025162911) (lf 3359091) (lf 105015642742935)))) (node (node (node (lf 73735) (lf 12953559227) (lf 123709890896033) (lf 10469212167)) (node (lf 10256777044239291965446) (lf 125908377247941) (lf 132507057823949) (lf 12482797626)) (node (lf 53328528777233) (lf 62128917192721) (lf 210015244632126) (lf 139653412798566)) (node (lf 7449600047) (lf 14967087323) (lf 3195205) (lf 7449600047))) (node (node (lf 112160656195725) (lf 69823216672815) (lf 6778806341) (lf 116558433779736)) (node (lf 119307280490633) (lf 119311039013063) (lf 140203773485287) (lf 126456722931776)) (node (lf 106113677861009) (lf 14698586323) (lf 141303419248833) (lf 106113677861009)) (node (lf 11216124826914795126800) (lf 6510321693) (lf 3391829) (lf 11216124826914795126800))) (node (node (lf 11879456909) (lf 9371810785588751483038) (lf 1108016365720846502) (lf 123155772080156)) (node (lf 18143888187405) (lf 1794255) (lf 1153054011731837104) (lf 14228774996)) (node (lf 12282355879) (lf 990909030104334484) (lf 3162383) (lf 12282355879)) (node (lf 12684927125) (lf 1826911) (lf 3490145) (lf 12684927125))) (node (node (lf 46730922074117) (lf 1153027620231053472) (lf 16846266603) (lf 131952938975276)) (node (lf 6375612447) (lf 15906480269) (lf 17114783959) (lf 126458065109076)) (node (lf 58826892337187) (lf 123709622509781) (lf 3522845) (lf 58826892337187)) (node (lf 135252682399894) (lf 140202699579551) (lf 3449251) (lf 135252682399894)))) (node (node (node (lf 1122313) (lf 12953559197) (lf 9445746397716005191840) (lf 14362001415)) (node (lf 100615985504407) (lf 1630279) (lf 1080994218401956012) (lf 117660227125306)) (node (lf 88521357631641) (lf 114912724066449) (lf 141304358887615) (lf 88521357631641)) (node (lf 11745452199) (lf 14967070931) (lf 3293511) (lf 11745452199))) (node (node (lf 647215) (lf 106115691405471) (lf 125909316706469) (lf 126454038577176)) (node (lf 972865490711134344) (lf 972891882211819716) (lf 9372022478413690945710) (lf 15301640259)) (node (lf 8264866511433774596240) (lf 1794259) (lf 3195139) (lf 8264866511433774596240)) (node (lf 16174686383) (lf 123709890978005) (lf 3408215) (lf 16174686383))) (node (node (lf 14026940553) (lf 4362592289) (lf 7584145509) (lf 139648446742556)) (node (lf 103914386186381) (lf 5436448837) (lf 1153054011597390000) (lf 15034081376)) (node (lf 11879637157) (lf 1540282755446358038) (lf 3293455) (lf 11879637157)) (node (lf 1343636) (lf 53332690001951) (lf 3309933) (lf 1343636))) (node (node (lf 1253525) (lf 680003) (lf 16040943787) (lf 12214362166)) (node (lf 6375596055) (lf 778319) (lf 16577650871) (lf 125358687682646)) (node (lf 128655344124075) (lf 123709622509721) (lf 3457325) (lf 128655344124075)) (node (lf 532535) (lf 1843297) (lf 3391869) (lf 532535)))) (node (node (node (lf 13490069641) (lf 69823350956091) (lf 1859683) (lf 85772107743256)) (node (lf 14429905047) (lf 126457663258823) (lf 69826572574823) (lf 131953878499386)) (node (lf 123705863954585) (lf 132505178546321) (lf 9445881521099734106302) (lf 123705863954585)) (node (lf 16040452263) (lf 16846119067) (lf 3457357) (lf 16040452263))) (node (node (lf 1433759) (lf 140200686117047) (lf 129757741613220) (lf 100066027552796)) (node (lf 50031738724379) (lf 972891882211803272) (lf 141303419363565) (lf 116561655005256)) (node (lf 3422904355) (lf 1531274456545771540) (lf 3318163) (lf 3422904355)) (node (lf 16174686381) (lf 123709890928797) (lf 3211615) (lf 16174686381))) (node (node (lf 1237141) (lf 141300197744829) (lf 843849) (lf 11543273516)) (node (lf 121506572181645) (lf 14027432133) (lf 2056439) (lf 15436734566)) (node (lf 96768164659336) (lf 119311441649815) (lf 3227927) (lf 96768164659336)) (node (lf 4228309043) (lf 105784551419033653416149022) (lf 3285391) (lf 4228309043))) (node (node (lf 10537345173) (lf 42336097181701) (lf 7315742765) (lf 116560447045686)) (node (lf 14966595743) (lf 1827023) (lf 16846119099) (lf 125359358771296)) (node (lf 11068532859376786243596) (lf 119311307448473) (lf 3359031) (lf 11068532859376786243596)) (node (lf 1414164371814629418) (lf 1585320401323032608) (lf 3506557) (lf 1414164371814629418))))) (node (node (node (node (lf 4630618117) (lf 1126004373065261210) (lf 141302345490593) (lf 3441023)) (node (lf 47832447000599) (lf 117111747322053) (lf 110016382146554406048989228) (lf 131953610063926)) (node (lf 14966841503) (lf 62128917192781) (lf 25502253148) (lf 131956697071716)) (node (lf 3288719403) (lf 1008925627771322520) (lf 3522881) (lf 3288719403))) (node (node (lf 24740957888517) (lf 69823216705591) (lf 15772475619) (lf 109961363914776)) (node (lf 119307817394327) (lf 5436416069) (lf 140203907735783) (lf 117660629778496)) (node (lf 106113677893777) (lf 6107603027) (lf 141304358904033) (lf 106113677893777)) (node (lf 35737416605713) (lf 6510321749) (lf 3342673) (lf 35737416605713))) (node (node (lf 5436219409) (lf 140200551866527) (lf 135805726941383) (lf 13892812828)) (node (lf 14698373275) (lf 1695949) (lf 141303419347121) (lf 131954818023496)) (node (lf 15369347237) (lf 990910679573217476) (lf 3514795) (lf 15369347237)) (node (lf 132504104607889) (lf 1008927827197264028) (lf 3375457) (lf 132504104607889))) (node (node (lf 115459056910484) (lf 869299194305052832) (lf 7449960491) (lf 123156845821996)) (node (lf 1302559) (lf 13758931085) (lf 1859795) (lf 117661971955796)) (node (lf 1400875) (lf 9076770979996205891734) (lf 3195163) (lf 1400875)) (node (lf 135802505322663) (lf 140202833862815) (lf 3391859) (lf 135802505322663)))) (node (node (node (lf 188423) (lf 12685107373) (lf 141302345474209) (lf 12214255623)) (node (lf 10671562903) (lf 116561924391109) (lf 132507057823917) (lf 109963645616186)) (node (lf 53330676293661) (lf 101553901283135817486237712) (lf 210015244501054) (lf 139654083887216)) (node (lf 11879702695) (lf 14832853203) (lf 3227973) (lf 11879702695))) (node (node (lf 112161730035853) (lf 69823216672799) (lf 7315693637) (lf 117657945423896)) (node (lf 720660063086346376) (lf 119310502125705) (lf 140203773452463) (lf 131954281152576)) (node (lf 123705863905425) (lf 1745107) (lf 141304291786976) (lf 123705863905425)) (node (lf 11216124835161333678096) (lf 6241820749) (lf 3424597) (lf 11216124835161333678096))) (node (node (lf 14026940557) (lf 9371806279240076607646) (lf 1071983720075411622) (lf 125354795368476)) (node (lf 10478164982626875818004) (lf 1925327) (lf 1085498367919390896) (lf 14362001487)) (node (lf 15503581351) (lf 990910679573102740) (lf 3211535) (lf 15503581351)) (node (lf 12617810068) (lf 53332690034775) (lf 3514795) (lf 12617810068))) (node (node (lf 46731190509573) (lf 1153027620096835744) (lf 15906726059) (lf 139649520484396)) (node (lf 2080595991) (lf 8707854109071898083468) (lf 17114783927) (lf 131955623329876)) (node (lf 58827831877675) (lf 119311441764553) (lf 3178785) (lf 58827831877675)) (node (lf 135252212498582) (lf 8265145767599913156766) (lf 3187075) (lf 135252212498582)))) (node (node (node (lf 9740205138888510980100) (lf 12684992669) (lf 9445746397716005126304) (lf 15033171975)) (node (lf 118208171548823) (lf 98531217785703672605851654) (lf 1067481769849749676) (lf 123157785346106)) (node (lf 106113677910173) (lf 132506252353741) (lf 141304358756543) (lf 106113677910173)) (node (lf 12819226795) (lf 16846151899) (lf 3195211) (lf 12819226795))) (node (node (lf 9961593105864873607174) (lf 140200686117051) (lf 129757741859012) (lf 131951596797976)) (node (lf 972865490711117960) (lf 936859236700815496) (lf 1974385) (lf 15435874371)) (node (lf 8265006124671624773776) (lf 1744981) (lf 3227907) (lf 8265006124671624773776)) (node (lf 132504104607919) (lf 123709890977949) (lf 3424599) (lf 132504104607919))) (node (node (lf 11879587985) (lf 1441187619047604256) (lf 843877) (lf 100067101294636)) (node (lf 121508719730843) (lf 6241787981) (lf 811091) (lf 15301640271)) (node (lf 11208532105) (lf 1540278906820018198) (lf 3326223) (lf 11208532105)) (node (lf 12617810068) (lf 69825498701855) (lf 3211631) (lf 12617810068))) (node (node (lf 14295441557) (lf 811075) (lf 15772442795) (lf 109963377180726)) (node (lf 10805829787) (lf 909391) (lf 17114816747) (lf 126458199326806)) (node (lf 1417261) (lf 119311441666201) (lf 3522861) (lf 1417261)) (node (lf 450585) (lf 1585320401457348688) (lf 3416479) (lf 450585)))) (node (node (node (lf 13490135177) (lf 69823350956087) (lf 6778806307) (lf 94568200896536)) (node (lf 118209782210711) (lf 126458200178887) (lf 110620845065368920025317422) (lf 109964048269376)) (node (lf 123708011454623) (lf 132506252353681) (lf 9445881521099733975230) (lf 123708011454623)) (node (lf 16040583343) (lf 9224371956933029675162) (lf 3490125) (lf 16040583343))) (node (node (lf 113261375897744) (lf 140200686117039) (lf 1892455) (lf 102265050841116)) (node (lf 1270064574955225115) (lf 647245) (lf 132507192107217) (lf 117661166649416)) (node (lf 1351717) (lf 1531274456545656852) (lf 3326211) (lf 1351717)) (node (lf 132504104607917) (lf 123709890863261) (lf 3277151) (lf 132504104607917))) (node (node (lf 1269909) (lf 141300197744801) (lf 925797) (lf 109962706092076)) (node (lf 121508719730829) (lf 14832771277) (lf 2023651) (lf 16107044943)) (node (lf 11812520100) (lf 122609976533143) (lf 3277079) (lf 11812520100)) (node (lf 3691405335) (lf 140202833862875) (lf 3309935) (lf 3691405335))) (node (node (lf 117108525703317) (lf 55531042054213) (lf 7584194661) (lf 117659958689846)) (node (lf 12819095707) (lf 1958095) (lf 25502253148) (lf 126458870415456)) (node (lf 130304812884133) (lf 123709622395033) (lf 3178809) (lf 130304812884133)) (node (lf 1414164371814629402) (lf 123710025212121) (lf 3539325) (lf 1414164371814629402))))) (node (node (node (node (lf 4630683653) (lf 1126003273486385306) (lf 123709890961617) (lf 3506559)) (node (lf 10256632915856673923078) (lf 125907840344261) (lf 132507057873125) (lf 139650191573046)) (node (lf 1318945) (lf 53331750395921) (lf 2089087) (lf 139653278580836)) (node (lf 7449485359) (lf 6107586587) (lf 3547567) (lf 7449485359))) (node (node (lf 42334217805837) (lf 69823216705583) (lf 128658297356515) (lf 10201194520)) (node (lf 119307280507017) (lf 114912455614661) (lf 132507192058031) (lf 123158187999296)) (node (lf 123705863938193) (lf 12470404365078758056002) (lf 141304358904001) (lf 123705863938193)) (node (lf 62126769446957) (lf 53332555767837) (lf 3195219) (lf 62126769446957))) (node (node (lf 9731940489) (lf 140200551833775) (lf 131407143297191) (lf 116558702215196)) (node (lf 981886983952629915) (lf 1794253) (lf 132507057660081) (lf 139651399532616)) (node (lf 1368103) (lf 990910679573217428) (lf 3547567) (lf 1368103)) (node (lf 3959873587) (lf 995415378645057692) (lf 3408225) (lf 3959873587))) (node (node (lf 1220629) (lf 1153027620231151792) (lf 16040960235) (lf 125355869110316)) (node (lf 2214846487) (lf 15906611405) (lf 137455464104146) (lf 123159530176596)) (node (lf 32438747504683) (lf 9076798002144061472918) (lf 3244315) (lf 32438747504683)) (node (lf 104465886920854) (lf 140202699612375) (lf 3424627) (lf 104465886920854)))) (node (node (node (lf 319495) (lf 12685107357) (lf 9445746397716005191888) (lf 12885426183)) (node (lf 12282175639) (lf 125358017413317) (lf 132507057627309) (lf 13893058618)) (node (lf 53330676293657) (lf 123709085556937) (lf 1720444884026638398) (lf 53330676293657)) (node (lf 12819243183) (lf 16846135515) (lf 3162439) (lf 12819243183))) (node (node (lf 647185) (lf 106115691405495) (lf 6778560549) (lf 123155503644696)) (node (lf 972865490711134356) (lf 119311039013061) (lf 8855513644349823500462) (lf 139650862661696)) (node (lf 123708011454617) (lf 14698602707) (lf 141304291655872) (lf 123708011454617)) (node (lf 11879702701) (lf 6241820701) (lf 3490133) (lf 11879702701))) (node (node (lf 10805715081) (lf 1581121) (lf 1108012517094375590) (lf 126454307012636)) (node (lf 10478164982626875768844) (lf 1925339) (lf 9445818464107209818288) (lf 14362992726)) (node (lf 15503646887) (lf 1761367) (lf 3244303) (lf 15503646887)) (node (lf 1540260) (lf 69825498701915) (lf 3228003) (lf 1540260))) (node (node (lf 1243008891927830532) (lf 565315) (lf 16040943843) (lf 102266795671606)) (node (lf 6375596059) (lf 663631) (lf 16577781975) (lf 139652204838996)) (node (lf 128654538801323) (lf 119311441764505) (lf 3211553) (lf 128654538801323)) (node (lf 1107989974220062870) (lf 9371954918371161129118) (lf 3219847) (lf 1107989974220062870)))) (node (node (node (lf 10268844169) (lf 864795044787617948) (lf 9445746397715736690848) (lf 15301640199)) (node (lf 118209782161559) (lf 127008023060679) (lf 1080994217999302828) (lf 125356808634426)) (node (lf 123705863954589) (lf 132506252353737) (lf 140203773386943) (lf 123705863954589)) (node (lf 16040452267) (lf 14967070875) (lf 3293515) (lf 16040452267))) (node (node (lf 1302673) (lf 106115691372719) (lf 129757741858980) (lf 139648178307096)) (node (lf 1269787) (lf 972888033719779464) (lf 7584211053) (lf 13422420040)) (node (lf 8265006124671624741008) (lf 46734814781461) (lf 3252619) (lf 8265006124671624741008)) (node (lf 12953460909) (lf 121510733455517) (lf 3490135) (lf 12953460909))) (node (node (lf 14027071633) (lf 106115691421873) (lf 6913040457) (lf 102266124582956)) (node (lf 88521223348365) (lf 7315497029) (lf 679987) (lf 15302516836)) (node (lf 11879637129) (lf 1540282755446259734) (lf 3277077) (lf 11879637129)) (node (lf 12617810068) (lf 69825364451415) (lf 3244399) (lf 12617810068))) (node (node (lf 1286293) (lf 1613893) (lf 1941613) (lf 12214460470)) (node (lf 10805829783) (lf 1712335) (lf 17114816731) (lf 131955757547606)) (node (lf 11068532859376786292772) (lf 123709622493385) (lf 3178801) (lf 11068532859376786292772)) (node (lf 532505) (lf 1585320401457348640) (lf 3441021) (lf 532505)))) (node (node (node (lf 109961364504713) (lf 69823350956079) (lf 106993846205060452603936802) (lf 100065759117336)) (node (lf 1253401) (lf 1646665) (lf 132507192090855) (lf 12885549120)) (node (lf 88521223381137) (lf 8855446076609906966672) (lf 9445881521099197104318) (lf 88521223381137)) (node (lf 8781505959783715651750) (lf 1810525) (lf 3178833) (lf 8781505959783715651750))) (node (node (lf 1187857) (lf 140200686117023) (lf 6913024071) (lf 105563585773596)) (node (lf 1270064576834289691) (lf 745551) (lf 132507192107185) (lf 123158724870216)) (node (lf 1417381) (lf 121510599237829) (lf 3350935) (lf 1417381)) (node (lf 12953460881) (lf 121510330736797) (lf 3293535) (lf 12953460881))) (node (node (lf 1728661) (lf 106115557105825) (lf 827465) (lf 11543371820)) (node (lf 6936696433977169445004) (lf 15906513101) (lf 2023635) (lf 16107823216)) (node (lf 11141415048) (lf 9076798002144061571270) (lf 3293463) (lf 11141415048)) (node (lf 4228309015) (lf 123710025195679) (lf 3342703) (lf 4228309015))) (node (node (lf 14295441557) (lf 55531042086981) (lf 7584194605) (lf 123157516910646)) (node (lf 14966579355) (lf 1712209) (lf 3113068) (lf 131956428636256)) (node (lf 6936768500368374268044) (lf 1008925627905638600) (lf 3309881) (lf 6936768500368374268044)) (node (lf 1414164371814563866) (lf 123710025212113) (lf 3359103) (lf 1414164371814563866))))) (node (node (node (node (lf 4630814725) (lf 1126004372998013082) (lf 141302345474265) (lf 10200743943)) (node (lf 10256777031044749778950) (lf 125908377215173) (lf 132507057873069) (lf 105565599039546)) (node (lf 53328528777241) (lf 62127843418129) (lf 210015244632158) (lf 131956831289446)) (node (lf 7449468971) (lf 12765570287955625000986) (lf 3178821) (lf 7449468971))) (node (node (lf 94568470151309) (lf 69823216705567) (lf 1876069) (lf 13892780056)) (node (lf 88520954912905) (lf 110514274869385) (lf 140203907735727) (lf 125357211287616)) (node (lf 123708011454621) (lf 14430150867) (lf 141304358772929) (lf 123708011454621)) (node (lf 62125695672337) (lf 6510321741) (lf 3375445) (lf 62125695672337))) (node (node (lf 10805715085) (lf 140200551833759) (lf 1108016365720846534) (lf 117658213859356)) (node (lf 1286173) (lf 1925325) (lf 1153054011731837136) (lf 14227767375)) (node (lf 10847144907794593103878) (lf 972894631594852500) (lf 3178761) (lf 10847144907794593103878)) (node (lf 3959840803) (lf 1008927826794610844) (lf 3440993) (lf 3959840803))) (node (node (lf 46731190542357) (lf 1153027620231151776) (lf 15906726115) (lf 126455380754476)) (node (lf 4228128799) (lf 14832738445) (lf 17114783975) (lf 125358553464916)) (node (lf 32438613270563) (lf 9076798001593970114710) (lf 3277083) (lf 32438613270563)) (node (lf 135252682399910) (lf 140202699612319) (lf 3252619) (lf 135252682399910)))) (node (node (node (lf 581639) (lf 12953559213) (lf 8302034753247350751392) (lf 13422362631)) (node (lf 14429659287) (lf 125358554316997) (lf 1080994218402152620) (lf 116560715481146)) (node (lf 87045020344130017658339344) (lf 132505178579145) (lf 141304358887647) (lf 87045020344130017658339344)) (node (lf 16040468655) (lf 14832853147) (lf 3227975) (lf 16040468655))) (node (node (lf 647199) (lf 106115691405487) (lf 13134568224772871192612) (lf 125354526933016)) (node (lf 972861642219094152) (lf 119310502109321) (lf 9372026984762365821102) (lf 15033172035)) (node (lf 123708011454609) (lf 1761491) (lf 141303352131776) (lf 123708011454609)) (node (lf 12953460911) (lf 6241755165) (lf 3359063) (lf 12953460911))) (node (node (lf 11879456905) (lf 4362592305) (lf 1108016365720617126) (lf 131951865233436)) (node (lf 103914654638235) (lf 128657491869900) (lf 1153054011731607728) (lf 15033172047)) (node (lf 126456052433063) (lf 1540282755446358086) (lf 3260687) (lf 126456052433063)) (node (lf 1540244) (lf 69825498701911) (lf 3424613) (lf 1540244))) (node (node (lf 10537345173) (lf 581699) (lf 16846282987) (lf 105565330604086)) (node (lf 4228112407) (lf 647239) (lf 16577781943) (lf 123159664394326)) (node (lf 128655344107691) (lf 123709622509769) (lf 3227943) (lf 128655344107691)) (node (lf 4362526745) (lf 9371950412022486253726) (lf 3375485) (lf 4362526745)))) (node (node (node (lf 110511187435657) (lf 1564735) (lf 9445746396616225063072) (lf 15435874311)) (node (lf 12282224791) (lf 117661570236615) (lf 1957999) (lf 126456320278586)) (node (lf 106113677910169) (lf 123709085524113) (lf 9445881521099734106334) (lf 106113677910169)) (node (lf 12819226791) (lf 14698569883) (lf 3342667) (lf 12819226791))) (node (node (lf 1433745) (lf 106115691372703) (lf 125909249589412) (lf 94568469331996)) (node (lf 32437673631771) (lf 972891882211819656) (lf 62129856716849) (lf 13893173320)) (node (lf 2886000675) (lf 1531274456545771588) (lf 3260675) (lf 2886000675)) (node (lf 11879686289) (lf 123709890928845) (lf 3359067) (lf 11879686289))) (node (node (lf 7674638256168252833928) (lf 106115691421857) (lf 925799) (lf 105564659515436)) (node (lf 121508719763613) (lf 100344827939109294114897932) (lf 203416228479026) (lf 15435874383)) (node (lf 11879620745) (lf 122610110881991) (lf 3211543) (lf 11879620745)) (node (lf 1499191) (lf 69825364418591) (lf 3260783) (lf 1499191))) (node (node (lf 1745045) (lf 46734412161093) (lf 7315742821) (lf 13893025846)) (node (lf 12819112095) (lf 1695943) (lf 17114816699) (lf 139652339056726)) (node (lf 11068532857727317475340) (lf 123709622493337) (lf 3309873) (lf 11068532857727317475340)) (node (lf 171528109342744) (lf 1585320401457250336) (lf 3473789) (lf 171528109342744)))) (node (node (node (lf 1155085) (lf 69823350956063) (lf 15504023779) (lf 102264782405656)) (node (lf 10330320810210796666888) (lf 44535120453701) (lf 140203907735787) (lf 13893107776)) (node (lf 106113677893785) (lf 1728595) (lf 9445881518900173848766) (lf 106113677893785)) (node (lf 1450033) (lf 53332555817045) (lf 3244369) (lf 1450033))) (node (node (lf 5435957261) (lf 105015911309487) (lf 7449927751) (lf 109961632350236)) (node (lf 10671595675) (lf 876623) (lf 141303419363505) (lf 125357748158536)) (node (lf 15369347237) (lf 121510599237781) (lf 3416479) (lf 15369347237)) (node (lf 16174817457) (lf 1008927827197329612) (lf 3318163) (lf 16174817457))) (node (node (lf 1269911) (lf 141300197728433) (lf 925769) (lf 116559775957036)) (node (lf 8117288054694580748428) (lf 14832738501) (lf 2056419) (lf 17046683727)) (node (lf 11812520072) (lf 8191327264458147414166) (lf 3408153) (lf 11812520072)) (node (lf 11437260579116744491030) (lf 140202833862871) (lf 3482023) (lf 11437260579116744491030))) (node (node (lf 14295474325) (lf 55531042021381) (lf 7315693613) (lf 125356540198966)) (node (lf 12819095703) (lf 53331750395977) (lf 3113052) (lf 139653010145376)) (node (lf 8707709976289488486564) (lf 977398781112287384) (lf 3359035) (lf 8707709976289488486564)) (node (lf 138001528627387) (lf 141302345490653) (lf 3383707) (lf 138001528627387))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ca26bc5e909ad15462f985508a9b172c2a645958b9616d216bc5df05ad0e1e2ff838689af179426b45518bc6135a20ec5cd08390e1e2db8386864b169419242d78b320b5a2a6c59b05ad0b062ca82c08067154401945498a9200ca29bc54d0065000629b80008b271e94420401385e6164a004c009002512ae27384aa8ef704b43e3471b80361dea0a3c45d0e3502160058084801b00340a3432584e20c9220ec27308390c2e176830a850309b4140449b85e6126a1ecc2f107b10a4e00782928113002c04440878016021a415c2fb105520a6120885a8fbb0bec3ee47e985f21fa2256c2fb09590fb617c83ec895f0bec25743ef85f20fba1f5c2f907d512c617d84b0832b065441440fd85f203f242fc2390a4a09a242ec4ed052a111a408c2951021153e2a780328f8f14a43e3485b89d613dc290419d82960672298c531000121661e786cc8aff17fc2bf47a380a61e8a3a0c09903d11306260851c8acb17fc3a045338176000429985648b270b0424d85930bda174a3a1c7430a3d215e278809b03d1215640384fe90a7006c0594851852a1aa22b5c5250946132214fc3f3053e0d3a087c033021e15242f5856a909f122c09f843886cb12a428c435f86be13741b2454f8bb2153a426c4a3099d212e06383c490930c8419c47bd83d2079c04887bc908f02340554845906e079a421c14903cd210626784d105ca1194167483f88ae117c360483d842e125c284483b87160e241ae483985be0b6c1584837846e08d401d479b837a1e6a237c4eb0a3a146c17d846f03ce05342564835848a091c01d451f802a015a28ec51f09b21472395c2c70e551e9617d82f5099d16b62d687a50a0520ce148883186420d4a417c47f08fa1c0a255c14b095611221e3c41f088d0f061e382c5078120b620f85f09057107c21084b0905311c40b648278382209600c815e8b17179c2c54823829a162600d815e8adb043c2c485ed0ad917c627384a3088d14fe29f85f0814f0134053801c90430ea427f45978b2e0b0240fc077068d2076193836b06891e860f581e9032e1e8240dc2a7068d20661b082ab06cd205e0f2815303a1203e40787d78fae13fa40ac2110395204e26c81e69023006c15a480f87460ce2406c141086d202e10981cc90131404403c7d70671201608383f88ac31e942b0480380ee0d122a5c54b0065009e26881c1004d200603f81ce8fff0c3c26847fd80ca07423fdc09903d51fe619083368fef02540f447f5832205c23a2c1190e891fce04a81ea8f8b088c3e284fc8fe3142c3e184fe8b5f17fc2d747ef845a080a3f6c129037a09a23f5c20903991fa607c805300751f9e0a0864a8f57107c3d547538ea615fa3f2c1b100751f8e251814d089106ce0e181b300751f8618c803a8fbf023c1b047dd80a6063c01d40fd81fa0e541f6435186420d423edc4a70362133a3ecc199031e057a3ebc5f50b5717a42d547d580b6073a3e9c4f103d11f4614a83668463164c16041d380ea074a117c22f04611f3e1e7850a8f9b09040f447cb829208fc0f247c980ea073a3e3c31506f6105a3e2c50b0f8717f42f747c1847608f401d47bf845a07a23dec14900751eee0d8815e8f7304f40dc81608ad313ac12381e8863b15a415a82b7050a0c723dbc13d0e911ed627b82068f670a5427683628f6311fc27e47af80e202aa3d6c4db086915c60bc857109f91eae14384368f5308e427585188f4f083c0e64231846200ea3cfc1490f3d1e962e585f88f4706343d0c0f700751e7e11a81e48f3b06bc0a4815e8ad30bd417b82b68a8b15142b445718bee177c2b8479b835e00ea2aec071039514fe29f85c507f114e629c855c8f330adc15a82d9051d1e5e18a852909a11e5614a844c8f270e9419d47918aae158e2f685628f1f1e3c0da81b90d551e3e32b81bf0cd11e360da813d02b11e2e09e86648f130c5415b478780fa1e1619580628b9f17a42e74783828207320eac14103a915062a085ab06751e060df86a68eff06fc264477d80fa0de4057477b828205723bcc07d06891dde2fe85c28eeb01f40e747738446142a3b8c0330582152c2f685928edf0b341e1476d82821afa2e4c5cb0b911dae1fa85f10be617123b4c32706c51d9e0a0876580ee07423b1c08d03d11d8631f875f874a042c1fa45fd8bfe17f23aec077039d11ce23984248eb7107c2244759879e0fd23abc14d03ce11342278423033612ba3aac6030b6717a42d945e189ae13fc2f087538bfe17ba3a8c4530e961afa3a7c0730e9b0cac1a2474b82821d2603881d08e8f0eb427f4745825600ea394c2390e511d0e173802a8e83178426b473f86420eb419c4547837e045c13440138066004c2a485eb0a8d154e19783668a7b00cc29e85528e7b0ea41fa473b802a188a39cc11b025e00ea394c23d037e00ec00a87288a87150c2d645818b021cde2f985f08e6b05040e84733884a13922bcc5ff0af11cc602c81ea8e5f02340f5472d800200cc29885ed0a9514d600085338a6a14ca2c1c5450b0516a62f985a88e570b341e24729829e057a393c14108691c9616085970a77000429e853a8e4706e42644721841e1c7e09e81cc8e3b049408a803a8e37114c0a686c08e3305340af471788ae1a0a38ac28706851c4e388870108ae1c0a388c45b08a61c1a387c67f08b61a0a386c071039d) (ReplayFast.packedGroup 6 0x1b6425f841f088e19dc27682230f9e1b323d2c1410da20bdc16482cb05f20b0c00d862703e619dc0e682110c86154c42c889c84071b6425f867681431b7405089130d3d028636e80a10f4a05440fa87490c4d028636e82cb0586124c0a082cb0586124c488869f040605740f8867703d60744050891583ea189a488c1411175080e10181411221080e489869f03ea189c0a0871b03a201f41014913837e1e92488c4c302b5243e22c86b691d3053424a423f91fe08fc01d45eb8bd619f23b7c2c70edd0b7626782dd099107f60b281fc91430e8c19d4877837e098a0c4c50b0312141a3efc26b04ce070c3e0459d837e09aa2c6c4850869156e19787de8113153c2ad80888a6f01e447444f9802a02aa24cc4eb09f1125617b82fb08950a7e1d184ff0bde17f443b85af06420f3c1a785f50b560cdc2fc85c9053e1f3c0c4835101de0bcc00583f507e6010429b858d04de0b442a4859d09320c2a247c48f058e12521abc4e706ad0c0e17683028a1f139c28744f9848e2282061c4f9018523ce27588f2921b107c21a47fb89e21fea2a9c4f10aa516f621185bc92170dec43e420580b202c2101c4db0b7d05b614383468187030c166820302da0812403c14d09de201a422c1bd06951e562778795037a06bc4834795829a1e5426d814d1089242610b87ce8f3b00dc00e879c920f20dc42b803a847f052411f81e6920b1ec43e187ce897f053422584bf02b5240e195834890b709d421b436790b60d9a480c32f09c923fe0f580ff03cd23f626888d5099d23ee19088e683df19e40f786a086af17c4251829706ae145a47cc87f0c3514fe1d4810b0a7d2206440834691ef01d40e848f5820e0ea429f48f3829209140f348f188fa13f2477c2e109a1220e08583a5110523b623a84fc91d701640f448e9841a073a473c06711bd2396128876a91c70b8414748e1892e112a468c8d10c0121160af80191089237e1d6880882db064c0b648db8642019c1d688da91a70f3c469450188fe140246ec5ab0bea22ba46dc47f101110be1e9850a866b13ec2fa85cf085e0cd42f0488391060fd246cc3cf0b5e17f41a881dd0f9d235e46b862a919b20dc46648d783a2019440748cd919a00ea2b0c561013d235623284b091a70ea4083876a91a31cdc3d848cf838a088c0ef48cd812e07a2465c7370e8d232600d8160869700640b0407b80f60de41a548c787921fc2027c15b009e0572462c3a90ed51cf608383cf0e79190e32182ce86630cc402d839a83db06f40d78837007602440f648c3811a1df2460c0b301ea02ba45fc14d09de079a0b8c18102fa121c0b841138246044a45ec49d0846217245dc1bf02b522e624e84230891044e089803a916b14a418a84ce8fc3213445a87e0916f047c13547dd847213ac133826511421f7245ac4a309ce145c081851891670bf426748b180320aca29fc53f0a0522be1d184fe915b00dc00e48ab84221f22287c2950a1d22a6285877707e9229e0348530914b107c0a748a3810207aa450c0f503d1203e19083a3101d1dae3b584fe913f2004347489d820e1cf244dc3ad0fae212244cc7370a05225e0a682988aa702642a948839106171244ac5c511271cdc27f48918b920a7c19b488f85be0a3a25bc4b70a1122360a681ea911702c402c80b28ef30c9c3bc488986420d3a443c3270685221621184e486070c2418144d389a610ba441c5a9067122061a282df0519201e20f844c89af135c2fa458180ce0eb44038746834b069423e82530b0213f2175c30f05d506460c8816c8fcb07043f2487f827a082c0e6487d862a0ae243dc287086e138c1a34879842218ea43bc3cf0a0d150603383ad0a821d1a43ac1bb041e09aa439c211039d21c643684fe90cb219c432486f8f9218da074c0b901d115062a085f490db17d42d5833681e301d432640e581ca03c41fa486b8ba6126a2ccc3d9093616642dd4869893e13cc28b45d182861e9a241c2230a110b0624182c10ba1219e108820f0c6d21960e781cd028601d431b427185da0bc41f9426d84e209b419b48638da61ac430a87708fa313b43e8479184d61e44133486189d608e40f4485b8792142a420c6c9059d0fde08483f884e709cc0e28670873f0e7c1fa42d385a60b4419d438785da0bc41fb42d585aa0cea074c323073e0f341c340e781ce03a428547c785e60bc4283427384e209cc2b2475787a61d5a3dac2190a151e4611b81b28eaf089c2854755816a0f241cd472d843a087c29b472984321f3a2ffc677059d17ce03383a5067117b603084e48bd71f3c33d45e9888e11340cc84ae8bcf141c3aa834e831f063c25645e58a6e163413745e38d3e0b3a287c35f06c6143c271844686070c0c3b845df81761e4404345d9852a111c271835c8baf0f241fa45cd82ca1cb22e5c41f0b7f10dc21a82e1051516f627384a9088d16de1af836109da0a4a2dac42109c9169612087b4889f0b941708348840713e406182028897112c26d844e8b4308ec394429b89de1d5a14cc2f705350a5e17b829685270bdc14c426f85de09bc14942c18b7e0b02019c5bf0065166e2df85bc8b2316fc2c840018bb200022ccc5d90bad163e2ec85a0883b179c20e456f8bce15ba2acc5e70ab116362f3858e864b17b419242318bda08c2298c5ed0a6115262f585488b0b17ac2c645738b0a)) (q (ReplayFast.packedGroup 6 0x2be05786ad01de07c434240af815e1a9407781f10cf912de39a86f8815f02bc2e7807d0656155435185eb068a0e741e7807d0ed6041425b45eb80fa0de434d81d10282117435345cf815e03bc2aa81f100fa19ec2e7832b079e0de41a2839d00d9173e33d8673079e231431c8537122617ac30084590e6e1a0427e847508ba19fc0a0890c8aab01f41b68327068e0d142aa82df039e035c1e18389060516de0e881411101155603e84b7920e02ca182c28d110d02be05786a101de06160f88678815f1c3407781850cde0e8c14f84ff0d4617bc2bc855506e6006c25b8145015e0c140b080710b9d02be10680790d0e02bc04088ce8aab1a6c22e84590d4e155435441858b6e07c41d1829f0cf6061403645cf8166230402981328b6f0a7c2db83730b9707c433d45b783e219cc22e84590cfe1a042aac1410b95134e2e785ab09a60cda25bc01b0e361a9c3cc845310a10c160e48828830b0f24181404387f20614021430380e20cbc04780af003616da0d4c3030936004c2ee83050a7901b647287f08087010c01984b70aee06a2000c0010aaa01b213dc66504f6196a489c21b043219b2487c7b5120f006c441c07d109b07440a082c881df213400a80ef11061374038808d00c602b40e780f3019e04ca441c84d002a03bc038808d07ee02b2426c0ef0f691fde0a085be8f6b01c43fb428780360a1c15a477780360adc04680b100aa0fda3afc319056d18ee03885388afb0a1c158453989e20254286c0af015a01341fb434f85fa0fe2088c3cd073d03be03880ef11361c240e8814108a61c12077c07101de226c37d81d1028203f622986f881df023407e889b0d52143435181e300e20de4350832100360f3c0eb809d01560414088863d074a0fd42e1834f0b5e0d4407781f7010a14e42be4111803614dc088450d91361aa41b981e388b21a6a07ec08d01f906361e4876a81fb226c07e890706f20634379829f0dd1063607e818d079e114c3a586f0831b006c1bc8453122604440c6850d03c61d2c37341e383c61ddc3af450d8e96192a0f1c3210c761ca444189150d29063648786910f6a170a088c0790fc202ac088884d0a1a078c0c649138a6e244c14f88c50c8924560a087fc92271b8c323890f074a2252487c6e30ebe191a483c0fd11360df403e81d102821d863b086c10edb1174380476188b2114c3b640fd913613c41b6837303d20a4c07e876111ef0f242a94761842e1d8437488e988b21ae23b0c7610c9a042c1d288a88ec3142c30285c908b21d8207ec07901f91f8600a811d01551ed62fe87b48f4304443f0450d8f4207920c6c249031a057a1a7c5c30b5e17f41a7843f0a190d9e18f836691c30f3c462c10b1189067e0cf88b2919b0f3c44445e585de1792308c00b001e20c4308463b8c8e1ca431d40a5829a13bc0f588ff014a1f7a44dc14d09de1cba448c3210c0218142d485951121216606080dc909b04741fb40fd865e026403180fd0aa520de0a681e48ad30c644264091812215a21b2c4f306c907b60a681ed02bd045e09481170075012602480de906b13d41f285169053023c057450f86e6023c28747e5802a00ea3f0c11d00751f7e36a87188b4313d414445878d6e168200bc0170075161613785850b0d1f76413803a8f830a4447047bd8946112a2dac4f30b691eb620f84e48f4b1e9438187a988ba1b0a3d2c45f08b61afa3d1c4f3093e14823d0c14900750a2614482ce8f37128c263479589ee13923c8c29306b908fe3ee87a88143028411f474581421e5239cc0a10f351c7605087de83db02840f646e18142233236ec0a1120d1b6605087e08227028408946d581421f92368c0a10f210b3e05082ce8d9b028441b46c981421e8a35bc0a110691a7e05087c08b4302843de43f781421e820d9c0a103650f1e05087448613028439c422f814208ba17dc0a10b410a6e050829a8077028401d42f981421c7212dc25b03d10bde18483f68597082438640a181420be2164c32b1101028605082f68587050447b40a182820b2434f80a109660b2c16187ad0ba2124217cc6d508b60282164c2c90f490bde05082f705f6115c1e386d885931adc36a814103a20b2416582c311ee190c03282f705f201dc2a986c911361b320acc01d02b11ade05088e908a21b6233bc05f03c9189e08f82628b5b0c841e7888286bf16b419b42f580f2205212fc5af01020d52050c0a10dba0bd417d84cb04be189c0fa86d084bf0bec17a80a10dba131c265825f0a521a7c1af837b0d6e07c433b88e908b21b621afc69f05ee0be437086cd06be02543d2c1f10ced1b8634f82c905960b0c0f886770dc2190c3d2806500fa226c36447a58f4a1fde04680ae8f4b055c0e846e1824201e404680ac84bf0bec17a80a10dba131c265825f0cee07c4368c1bf0d3d097e17c82fb0e1a097c29684eb1052097c0dc821500f207440a8872e8d1b13c43fb44bf827a072a24ac07f10e5080e03c887281431b7405084bf09161b5424a8202897f1b74050848b0daa12fc33b845d03e61adc3dc801b0c4d053e21d814e897f1b540a6820388a61b62050c6dd014212fc26182cb0586124c0a0869f0d1a1adc0a082f708b207c4101468d9192245225fc4c308ea0bdc16582c305f6149429484930dc21b440a087eb02c21a3427e85ef0bf217f42e487a5121e) (ReplayFast.packedGroup 6 0x7e00f862881db089c07681fa844b13ac0f388270d6d061e11281f9030e14220f0c9090d45037e16282cd0925036e04587ae81a713ac3f140d18d4e1ec432b40cf8cfa07c4352404980fe034c48184eb00fe0744069804908620cac06d404980fe07440e784eb01a6125406f828311e6033c1958097068a00ec1b582af06ea0ab4024814d02a21ccc02b80d10f0a208c0f082cf0f462042024c1eb02be017c02440df80fe0744069834b051a0b6406780de81b70d242da85a109c9034e195880101a60ef41da83b909d601fc1c08097059e1e14279813501321394399846d0a42036c19e82f887030ef41da84eb0b6a0b3a17cc07f1002034c1de83b5077213ac24a8881012e0b3c3c288f309e6026401d84e505321ccc296852f08da145a06dc24700fe0cac35b8349068e036c17c80990f0a034c0e742f980fe073c1dc807f01a61e14046838081b701fc1958349077a0ed416784eb09e6139423683b9068e1254067836b07d6145c29783191002036c2b3413589e62212067c07f092a13ac0e788f3019e035c3d082f906560d141a48785012e026409a838100a60134141815f03c20534399881110461e8c167482389ea0e6a408c52f08dd1cce1f58393059a1cca06fc4eb01be017c0f481eb0d6e05440a98056901705040b047bd8256045c057467788f61b9a144c2890ced1e460a687bc87070e0c3c847fd80ce1cfa3fbc31909a11fce13a82b287cf0f9c28d47cd8912131a0cac17303291f2e1c884e48f830c8c19c458f85e2163a3dcc4f30f6f13d4167458f85de222436545678daa1eda238c58f0acd0646238819082cf071c0b381f88f6f006402b47ad892e13222cbc74b0085058e14285968087007c31480430dce07c433c845d02c61ae23cac45b0dd5010e282824d015e010c314478980361ee23b6c14100ee21ea3afc32b10051cb614182ce8e3b138c4014597891210e223cc48108f2165a387c3a106462152344c13d0ec919de24484328b6f01dc2db45eb841a20022c6c07710991086210858c8bcf17f40c445e580362202075c45908a61afa005c0eb001509ce13986888bb313bc44640ed81da142a0f6c4ef03d9172e275858683530bcc0d445ad89de1eb22c1c373102115c6292871c801f003c2f2452d80321d7a27cc4eb0f2912fe09484f880db13c4036442589d220d220dc4eb0f990d962738364870b083c25f434b85c60a3214dc71310461e920d6c1ad007509ee27887f284a7119c21242058d960c8417782f305e2179a09bc137001908060fa801e817f1b54044814902b5025e04b80bf00c5022636a834b0075007e00f8205034a07c4021833304a6093c1008141083e02243fb420184a6093c021867f08ba082c1bd801b0f12242c14a82750b960c8413d82010c71022600d837b02c2057436a8089118109ee09080790165094e021845f04160dec00d82530e36052c1e380890165094e259870e843b13b42ec4205803e081410e825183e21a0210ec74b0439093e0f88682843b07c410e421f812602c210ec4530cfd082e0f88672840b007c0d2c1f10c39007e00f81a5040a226c02181630d8108163a5889b0ed908061d6886d0e8d069600f84590e96010c22986bf02c70dec00d87b48273192c0778664803f007c09c863109de05340f588ff0102058c31986d50ff6056c3158141027a18bc30d87b10bde16bc2fe88310f8214220b1c4ef029a07ac04085050966117c311829b05220a5431588310b66180c22d85090c5e125c3ad4139803e010c09c84f108b2188c1b784530c5e05040e880750c320eb4463806c827318ac19084530c5e05040e8806510aa0eb42f5408982960f1c102401f8112093c10d804302c60694489860b0cea19c43a4813b028219fc03887b108fe17ec2b88573003e05d409c8639041a048442c4139843e08741d68023004a00843968535083605a409c8771064617820d2c1630e1a058c0448219042e010c12681a50ec613bc0a08201041a1a542298696840307240b98215011a07943e58153078e02aa0d2c74902c7086c10b861d02c605043178453117e18c20b1c2190c3e02240b1820d0c320eb427f85f50b5617ec2a287fd0c4a181c128821f043a086406680cb0042152c2b18339017b0e1405e41638432187c10d861d049e085c0e6813b028218bc3d8847f0bf615cc0ba845302c618c4100814d0ced022610d82190112069412989130416194a129c21904a61edc32a4253842e010c105820d0c6e0eb427f85f50b561a34330832110aa0cdc032827503a20504046866504f620dc388837b003621f20d2c61f0416186a044c70d043223e430f40438086141412680af03ea18b2021c505049a010a005c00b0111067e24584d080db0cbc04c8360808702bc0218217043607d430e829f10a218aa021c1f5008614b405783a303e20a7c27f861d0c5617bc2fd85f90bfa160c2e48509092e01b40858619033e083403a84f1065e1fec04c8063029207a405f8248833f16b40e7406d834a094c1fc819f0c65010e0fa80af0c360e8c03683d3027a010c085880b0c31010e1d186070c4a13fc2f785fb0bf217f42c185c90a12010c129485189e21d023f8c7c309f51e6614985528b5b01940e6814100ea18bc30c85ad0c561fec0a684530c6117ae03a86188b9f0c8c05d4555879a142a077c2130e19))) (q (q (ReplayFast.packedGroup 6 0x11162de8048833b0674024444389560122220c7ab009110c63d980488297052c024442f888a012214ac2950091108e2528048883f12a402443d7893a01221eac441009105360a68048878f139c02443bd89da01221d7c4ef00910e8621d84ac8707112c0244381889201221b3c44d00910d662238048869f10ec389433d8946012218ec44300910c1e21180488603107c024429988760a6217dc43b09610a4e21d8292858f1c6402442ad890a131a143c1bf09a109e61d087c084b7066c2584251867a0d04059421f84ce09ac0e1822e834f0c6401b84cf11aa1fda024c1a70d52012412841a784b60844107864d0cce09e4383847d034e087c156812d09fa17d42d5834d0532116c380883f06f6006c14380b30dd2019439f42ad843e069c13c870704b6082434b80490d02071410786670422193437d83590bde17d42d582ad075220fc22d83790e021ba419081410aca0cdc20c885a855b087c0d3834d053209e4383883f08b61c040a0801b108a0c7210fc2c70c61069e12d82790e0e012434086f3107e116c38081f30c62050400d837302c2097410f8738800f088c23e81c509fa1f1421885ef0bf617e405b80b90afe17f42b983d903f2059c0c385b90b7617040b5853b0462153c01183af034e0c1c2a6800702f109e612d82090d2e012434081c5041e199c108864d09660b1c318834f0df604b413c86f306e20ab4384822305f617bc3a384ff0dd20e743bc42fb8afe17f40fc80ed030e07ec285850902d602e42cc42ad87be0ab213cc34f0df60b1c31882790e1206fc294812d05f609a213cc34d05320d3c37d8529058e18c4096825b041e199c10882090d2e012434083670e0209e418a837b0ef620e42be841507120f1213cc0490d02096c1048697042219341078667069e1bec1118529058e18c40e282790c021cdc3a384ff0dd20e741bb875e84f31b0425986d70d66185c285850907aa0f5c24b82790afe17bc27e84750efd09e628481f902ce061c0b5801309360ebc01284810baa177427f85350a7a17dc13c830105ad0d9e11187b10bde17f40df850908ba125c45a86c0869f096c108864d058e18c4107866704121a5c0248681104217e42e485ef0bfa15fc1d484b3038a1b5c359861706121c24111842f03f2142c0c3850902d60f3424d81a90bba0fe4084853c861306fc17d85250a8e1fb4134803b020a0d3c3ed42c7809207cc34042ad8a52105418d869f098209a212dc0490d0207cc297411384121fbc10487d481e309ac13382370e7101862d582ac8093096c3798049070217d42d5806101e2117438886c1037e058400d82c70c621ff41b340f184b61bcc02487010f061cd410880650c9a1cfc03b86e880c304f41c085f50bf217242d585ef0bfa096c379804902821c4c3b081bf070618c4089806100ee03c43fe86e88227096c379804910be1c2408982170f9e142437d84971169044e024885f0e12096c379826304d20844294864d0e7a1bea030c049070618c40df86670e0211fc12d86f3022600dc01c879f00c221cc32681310ffa22d43cb86e90942113c249411384b61bcc024830902261bec326889d11ea1ff41e483cf05fa1ba4384832b09d608e4292851b09a2113c3dc4383811a01c400d879f022e02aa1c0c381027a050433387b10e010e06163874706cf1d9437442c780921934078881484b70d9c31883810dd2012436b86b30c2e096c0e781d110e60824107864d0d2e199c1d68851042e1b3401e84ff0b0215042f784d50afe05040b3870104fe0be212dc0f104b60e0437483ad0092224c300885104721c2410b86cd0a1621141e4879884b703c41b3838109e201240e4874101321fec10b823704721b3411a873902a61c7c3c1870104b609ac16386fb0a521c42163c709065e031c31886e909e20fc41d2810711520f241c1806d0aa60aa402b802b05d20b1c25884cb08b61c1a12dc25b00aa23f4389438187020da437d8049092a19341d483670c62041c1b5829311ee1daa1c0c077064e012424a81cf068e0d1410782df0056026427881e90ed21b3412a825705260a94153805686cf0d9c374836d00fa14e21b3c63b06e21bec1b9804907021c2434686cd042e13c404a82030c9a0e8c14988210bde17d42fe85ab06ce0ce403284be80931aa40fa8631077a012437d88f30b960f1c00a84f980e2211a239c08d08350ef635481f50e12012437d86a90c6214840218377121d012635483f10092141405783bc80931c243548049077b07d431840498a861aa41d485cb002a1d2409d8141027a012438086670dd211fc3da85030a7e17d417e84d304ea1d841de82b2809301240a0813d0eba0cac10a841b09f2017c23985a48a87193403c846c8a5f1c3431845218e9618c2236c08d0fc2172a218c1fb0ea613f21dec37305310a0627f85e70bdd00160028280826b139c09a415d80360572171c2e3051d0ed6197808f06c50e0611c868c86b30ea401f434b84721d8a1a4c26b04ca04a411742f983f607e405b85cc85a70eb427d85f900ce150c19d42ad8b8e1d62113c0110c79027e106863c807f11f42814011875a1f5c03383ad0676041c27f85fb0a8a033400188930b8a0fe401f82750ffa1a8c16982fd0abe07cc151866f0d3600442ec86a908ae114c18582810b16167a008c081013e004415c83590565) (ReplayFast.packedGroup 6 0xae403e832b036d04363b386d308b61b6c229807b0dbe07cc175407b854e0bc417985070c0a172403d8625113a043432084950d3901ee1538271054e0e741d4807b0c81012602487b709c90c76180880c854f0a9c18e83a70af90c7634e852906ee12da153c43b0ece1b4c2b8845d08a61b6c35a8315054e0f5c26786d503720f8c32e86df11a21f1a153c5a5062a0d9c21d831d099e1b540d883dd054e1cb415c431d8b4a0c541b3843b063a108c1ea82a705721cb41c8c3930f950a9e1b3843b00320a9c01d839101f20b3c1db840a8b4b0c541b3843b0a5a0ac415b82830b3a108c1eb803b07ba0b3a2cec4cf02aa0e0a041c2f105de16bc2fe83550f8e020404186df10c219d21c8c38907220d0a21dc57d087616742d285b5059d16962d2857d0b83050421045b586520ec440145ad87620b3a2d2c5a508a61b4a2d2c57d087616742d28315081a001c1ce83b1059e164c1eb86c9098e147423a86df0fe21f1a212c33d084a0b3a2d2c4490d69167618983b7081910ee2be836906ee0d9c36586250d6a0a5c21d844988ba1b4a21dc45905e20bbc18084490dbe1f1c302859506aa020c21d86748afb1b6c2b8c57108b61b4a2b8c4570882117c35a4441828211021aec29506b9159e22b845f052a1ad2294c1f103ea14a2295c31509a114a633a890f0c49149e2ce812d023604bc31281b303e6099436686748a470de425bc1f50c490b1601d81b30846133a144c2c5051110e601a8566882f0c3c3e643098a4a0c2220ac0370f790fc61f8852a86fb0fc41be413187e204c2099c3f102650f0e1f883c2877f0fc41df43ed87e20fb21f5c3f107d50f061f883c0800f1054003440f881e001a209c413000d10462088006881b1034003440b882e001a095c12b000d04be0978006822b045400341198232001a08dc11b000d0ece1d980068813102c00343b18762001a096c12d000d0da61b4800686e30dc4003436f86de001a1bdc37b000d101e2048006880b1014003431b8636001a18bc317000d0c5618a80068803100400343fd87fa001a1f0c3e1000d100e201800687c70f8c00343dd87ba001a1edc3db000d0f7e1ef800687ff0ffc00343138626001a1dbc3b7000d0eee1dd8006861b0c3400343fb8a46001a1dcc3b9000d04860908006824b049400343e787f6001a1d3c529000d0e1e203800686ef0ddc00343758a4e001a093c127000d0d9e1ba80068693080436342ff877a0a541b3413f827e112a175c0d30ce90b1e1d18270821b04341c342a9837e1622152c2ff074e0fe20dbc2a9054a0d1a0d6c52505d505be0db81ac800f0f9c163800702dd0b1e1a483e681fb172c0db85a4819f15f41634007800e03f41f3400787ce001c06781b5027a174437c845d11921af21f3c62d000e07d439086a482e3011c0b84331836a083c13241ed89ea0f9a07ec45308ba07b435e4007800e18b407e81f50d4903f607e84b7000e18b402c853b0b5903f607e878301fa16d437282110c920eb4003862d096e01942e685c70bea16ac19d827504121a4c47d86ef0b8218041e081c90ae210dc210843909be1224167805906620f241f286ff0a161dcc10b87d30cf917361088649096e0724003862d0b6a1b94331847508fe1be421c82750a81170639b85c08947149425145c7842219242e0c3ad0a0516d603b84b7896e114c2b880070c5a117435e85990b5b07cc33e45718ae21bf40a0845b0df115c637e80070c5a07cc0fa867d0d4a13b622b814d09de013c366400780e21cd437c800709da0d222a3c1c50ac913b6229845d08b61af437e801b0a4a06fc0af84ed02961a7c2a3803a869316d406742eb8ae20994094869e833b08241a440af837e0d22013c489050a0c3c01382ea800f02bc00382030c91001e00386bd08ba05be3a586f8800f16b400d8007018e16d433e80af0b8201f41958379068a02cc0e7876f04ae045c12e820902de1f640ce45c18dde1b941d6832110aa21c403281cf03a208240a086930df2071421485e0800f001c1de85c1076b0dcc1da45c18d7a16ec22e86f90b7b050418085be8b770db44414007800e116435e4007869a03f433185b50cfa02bc37f86cf0d5e184c0a087eb11921a4c0df80070df916d62d080af09d61cbc0a685ad8e9603f22d2c01502c1168604680710f3e12fc08b86cd102e02aa0f6c01b03d9167e2a184e700360a5a2ccc14d104e1b3427742db85be0b6c15c458b878e0cf428c43b5852a0ed22c1c33d0a2d10c61b584308187030c12543e78d3e0f9c01d435b86b602c2258c32b09610be60b382f88afb13bc00a86cc8ad705340ae418b907a079a029c267031603d4029803a8ad301dc227448f82e6123a2afc6770dd5039e1e980e707e90d761b5835c8a9f0c64458443b875e05341b34309894e08ec28e425b8876096a0d3c43b034d063e21d818e826b10ec1844049826a0122069c0d30091150e3c88048843b087402442538876094a29dc5d9009114be4038048814b0294024450f8a1e0122290c75b009113be45f804889db15a402444e78fbe01221b2c365009113063cd8048896316b402444ad8be20122255c583009107b60f6804889531d1402444a58fa201221abc3570091128e36c804889432174024449d8bd2012223ec8bd0091113645c8048889724340244449905a0122223c56b0091)) (q (ReplayFast.packedGroup 6 0x15642b7800d119e021c22e83cf02fd0d260f986790b320f52194c1f503e218a402186790dda0a9e048853b012a167a0d3c1c1034d08d622986e683271b3409780f0827f02e415340f784ca099c08d87388127116c373402981ee21fc01480930ba205c42af40938d42024c07b8475027e024c0a180288303108c19e8248828704f40a681b902b5024e04986eb03ea18a43c488e8812703dc259855f028607d404981d082ff0c5435c40298cf207c401486a0827f04fc2af41378ade04da07bc23501ee0d2437540f790fe1a3c01486a109fa17bc2fe8235037207d431487890d7203dc37682190f5a142207bc459067a1c8a014c329046a0f7401486ea81ab06040bf804701ed00a60dd820f027a0e140c08875008e035401440f781ee064a194c32907bb08d41a4c45b08ae04fc3734329846a1bac19486e70286112c4278459050a1ae2194c45d0d7206e43ff4235846a050c3d380f38d4203cc39a4235846a08fe3ca86e6846b0ca433c8349046a1bb427a823f07ba1a8211fc20f047d0f7637381f50c521e241eac45d0d7108d643f83d502e306e409e820f0da20cc4366823502e10f56350839983ea010a194c1b907320ca437643b783e618a2053c0a704d50e660f9862900861c3410786a0872f046c097803a87270c040a0871b0b7d0d7618a82b686970e9c43a4349891a121c420432983e207cc3508629041e06b20c9c19300750c3e2758161002a161a17cc4d10a22132a179c6d5099d0bc62428489108104361d7810c85df01f444042ed872a0fb2162c3a7025e046c16242eb86520ec438a42c78b22176a156c3d705590b0e1e3858285830f2415fc3bd064e0d7215ec3b7076217fa016c02d05f10aee0168478854f00b4392400b805a002a087c02d021d0a0e016877084e300b41604231805a08c20dec02d0a7906de016854a806700b40194135805a1522004c02d001104360a6852081e707d4049c0710c5102261cb839909c901ce30d81f50cad012634f823b047201240a0814f009d01262298459069e1afc0a78826806306f4422873b02c1009e01382390d3e116422986730cfe050442240278092009c01840498e2e08e40138783069d009e01383210422012422b86830c9e13ac2c0834b0c6501261088027064214940df807304d2202c082804d009213ac47986e080e70e8c27f85f50bf2114c2d585c90c9617cc09a862e809324441d1876b07920c240a740318a4a06fc132402f82821e2a013c02f0cf622ac19983c108b2114c38b86730cfe14940df8141066209a44648421108a009c09885ff07d203cc1968822805f23cc22c845708a6214435d86f10dea05040df885f09320222016c2ed005e1a7417782f1021a0124363802d0d9622242d8873700e6115c3a386db0c820844293402f821a0bbc17880490d8e00b436588890b66180c3e386df053207d431281f108b219d435a84eb06f61dda016c09307be1b7c3e386010e6e00b4138869c805b043415f802d00620aec15e802f08a6218c02486c70e8e1e0c10886408127024c35a84590219024e0db8675012607c434e427180920d22049c36f021a01cc02486c7057e0af415d8031005e00b410280930d3e1b7c3e386010e6e1d1c22986410586218a049c073036e19d404981f30c49024e1b7801b025a02c413480930e71081618b812f000d06de1b7806c821b06dc3698283036e1b4c086820500e6012436382f105e60c3c18a82c70b8616bc2fe858f0a0e11f421286de840b012436382eb07261ad4138873707aa1b7c3e382050c0a0a9c2e482c687ab01cc47684c0872706dc22442eb85d60bb602486c70746225416342eb836e012414781b70da601cc02486c705be0b8426384d1067a108c36f820508ba1ad41b7840b0fd21032158c3e30a390a9e14a836f056109c602486c70b6217142c782c704bf0a541b78315056106de3a5862503ea1a740f98675010705043c184ef029a09540ad407b877a0ed2039c0490d8e0afc15e82bb006200bc016807b0d6a06dc04186db08b6218c03983750dbe081422b8567077a0c0424e84a108ca1c9a039c69d00f61ad40db80830db601cc0fa8625057e00b401882bb057a00bc22d886308ae053438d41b780f61ad402486c7058e170c2d785fd0b1e1f1c36f81b70d3a07d40f886250cea1a341b9851300d906de02486c7058e170c2fe87c70dbe16bc2c7807b0d6a149436d84570a1e12a431281f30ce9034e1b8855a80f701ec041845f0db5020e02486c707f60e9c36f82010d3901ee02486c7057e0af415d8031005e00b416385c30bfa11743e3845f08b2218c36f86db06021494069869d00e707c433a40498ece1b4c08680490ece1b4c03d86cb05d606dc22983070e5a01cc31281f501061a720dbc2a70092138c17882ed0b8606dc1f94073854e0bc4177837900e61d3c1ce838f04e21e1412f85c285d70a9c03d86cb0092138c0db807704e20d1c2e1852306f21a74041862480f70124271836b103e01243b386d308b61b6c229836b00f61c72141c45b0db501ee1de829508fa20ec396404980f61d9c36982a705e20bcc22e84530d6a0a0c19581b704e2170c2fe85070dbe0f1c02441b7854e0e741d4864100fe12541a285230d3901ee3b386d30ae21b6c03d810d88ba1ad203dc10d0c4a0de403d86df0ece1b4c22984ad0036) (ReplayFast.packedGroup 6 0x7ac3e98071029214e41b982930a720dc404a832f0052018c2a980fb072a0bb420d80c48087010c275872f0e9201543a580430b96005412982d905c213ac04681e9029a1bc40a882f908a21bd2129c28d11860a3a044c4eb0e5d01561ad83b70e96010c2e5803508ae1bd436a801509d6023423987b500e207a423680ab025601541be82f90f0a094c04480c4876f010c27583b686b70d6c37a874b0de2010c2758451076f0534397435b8086172c11288970a9d010e2d086a30dee02741ad80430de2243c1bc845d0d750d6e2d086a30e6a01f410086e286af11643a843558c8e0a7c32843498e86102a194c01b06f602c218bc3a90a050c3e095811900750bc618b803a85a304ac18b8006858f104c208831506fd038603c826704d6038407d81b285430c54205421b843609be0f98618847f1e0c325421b800a07c4038863d025a08a410d863e845706fc405422986f6214a10dc74b05e1077618a84c683b308243c14005847e08ac10d83cf054208a4137832103e607640ee83510b6216bc2e185a90746154402083f50ada0012137c229047e088c10d82c703e609ba163c09f058e1dd432242c78a6e227a137c6290c3e17ac30c4229847e0774150822904560f3c1d482d10b8617142d785fd0e6e0d5428384fb08c212d421f826f058e126a168c3a9079e010416885af0bfa0d54283843f001d0b462f784fe85430b4411f83cf075220842f785f903ba0a82168c23f0446086c04f82d10f060bc622e864a85a308fc111821b0f92027e1688209013d0b4643c8686854316bc2e4835505420fca020c04107e908fe11f832105a20f3c3e786010c0a16541a888cd03b610f42a842d1847e0c841e787cf11b2180430285a70b8616541a888cd03b615441d1832111221614002c339066e0fcc21482d10009098600d8379016508fe0f981f1047e01dc0e8813d028207c413086a7120a195a130c07703a205043ae83cf1156142c3008737104213f4433847f0c9508fe31486a10e421d2c32f89050dcd07be0b58165050505c6386862e808301041f94113874e04b413440f3837e03cc1d3826481e70e9c0c9404b86260a2a022c04b008a0aca04bc42f099501be037863503ea1ab445586ad012e03cc104811309b2073c02c87be8227044c04b40f38d5a194411f809704c21c2c1d3817101e607bc37b42c38636134212dc4f10d9a210c36e41ef84b6025c03781ef06361e7436e41ef84b60e9c0df809700de07bc2e080830f3a0bec26741ef83de1b12079c2610e1608fc1d3866b01e6096c362806f0c6a23ec3768765028207ba079c1bf01e5096e1d381bf012e01bc31a8599062a14ac267847508ca096c17d82650072052405f81e71222072426e84f109261bdc22788fb0dd908fe130870b012e20842fa85ab047e1b1416186f708b205343fd42c38d8a0d3422e829708b214bc382423f80de18d404b859908a61c140a08735122221140a486dd00ee08fa130c09708ae020c130423f8dda1ff437b40f388ea11fc382814101e62442101c3150b25030e1808436812f01bc31a81f30d0901be037823f0d8901be3a5870508a6030c1d78685012e1944038806e812f080c04b406f8186074409d83af0d0a0ca438587890cd6006c16f82f106f601bc376874b0e0a0e9423f82c30bea16ac2698275061d0ca63a5826188b61c1206ec07104c1030e11f86c500361d2c382806f0dda03742d585f505e20dec22d84530e160ac416f87890d0a19ac0f886ad022e01c4055847f0586017c061865085870e942814263862a0ae206ec23f0d8a0bc411f86c506f60b0c13a801b0e961c1422d845308561c2c3c482b105be1a14187865100f21e84055805f012e030e3d0807900de08440df80e101ba098c17380ff01860efa187c06f0dda0dcc37b832106f6006c1d2884900ca140c0f885ef0d5a16bc08b80ab01b6020401d83530522153a161c23f0d8a01bc37682c305e3006c3a5870508a6116c38582df00e22304059841500750b7e0a587ba85870dec1b983a30ff21bda158c14d11fe139a130c01b06e620a211fc74b03df1174382419d829a1132037c74b0e0a01bc0c7c08d08a614ea037c68500de025e0f886ac80df1d2c382845d0d8a006c03e832b0e961c143868749042211743628379068e1d3c16f813d0efa022c0598739025a045c13083c308b6037c38587d9099100a6046806f0fc2025c01d400d801a1bac22b802882ff063c1588738819f049401d400d833a19e40bf86a1019e1bb400681f50c5205042e581c1061d06b621982d9098d06760ce86290e9600320cec1d703de05fe006817f0cf21d2c1db417f801a033c3768239037e09a40bf804d101505fe06786ed037e08e4134849911e600ea067c02911d200342828141019e24440df80f305e200a446481a70c521e0c0e881f30422016c02e867900b21b3405f826903d2046c07c84d907820e6a079c4350992066441540cf81e60032014c00d00521d2c314408787b60b0a014c00d03ea07cc35080830cf1003611f8235001a0ca4350400d8052197c373823f046a0d2431481bf019e067433c868f001a1bb41e3833d035a111c16e849308ce11a4434844506ca110c34f8257094600541ab835b052d00360e284b304461ec42f785790afe17f40c3816703f21dcc24180ed02d6125c24d84cf0baa)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc32783a50b560bd40328385005a1d2c381882f03a204ec18642f581de193c39f87930dea09d4255831d0f4909460f581f3040b0e441a7417f825a0dd4102869f06b61044395817e83d703f434181eb03a904461ba811083d71bac34180fd01de193c2d086330b020c8437a825b0282020c42284590d85044611c88f3022211ba0eac7a5069e07aa07ec6ab01fa1c340fa863281fb075437586ab04021c2c35581f50c6603bc10a813d03e203f434141d58d120854077c0ef0c6622ac0fa86aa831f05443d240ef80f2063c35585a10d06047c12880ef04220bd401681d502761c0c417875d02ae1bac31388b7066a08a43d4433587460fc422e82330d861a641b981c509fa1bd440785f5061b0c3419a418f849e07440a0818f0e050946128874b0e050946213839d0dd60cac1a383450bca094406b875c873b109c1ce80b300361e921cec333084e047c3d086ab07321c2c479824e87231d2c319417d82fa00b21a5c12d058b0d2c01642b9837a168a15ac01f0c410a2618a82c485070a0c0a8421985720dbc14c41ad891206b200fc289003e07c430e8689005a0ad43b3861f0c5e08642298905029a1fec3154289803e0a241c0c68900590a26144861f056b007c0f8861d0ece18bc22d84530c6605341d780a1104e117431142898512114c1ce862e8513069410c83b70c66007c0a683af051218bc3d885ef0bfa142424b845d05620e041c1862300ee0aac271881a85130ebc0a6844d060214bc14482cf056a0e4414b836900d90ede478845708b617bc0f8862f0bfa062c30e439d8ece007a192c48b00590c2618a830881c30e741d6864b04220382177c371064e0bba152c0050446071427f85ef0bf2116422f857f0bfa17240b381f903f603b42aa8509030e05ac009849b054a17542e985dd083a158c0de85650212173c19243ab8712001a1cac09f039d0c3621484d2850b0dec1878285061a0ae400383e3002d0df60fa862e86bb07d4315418b821a0ebc0a6818a86b704b41ba826886130c3c00342f9838a088c0fc411187c604420ddc1bb00590bb622d864a827f07ec0b3813e819f0454067404b862a012a16ac53b01321a8a022c14b0b1100b6016804483a7071411181fb0eaa1dca017c3a9100900b60e9802d0ca60b54017865a84f320ec40e41d385da074c33482790cae00b432981f30c361db413882a90cca0bc608b845302950bb6016865306f20b52175c3970822102c1f182f0856b0d9c1754279805a07c4329427180fa0982022c0450cbd074e22d845708821992062c08f015900be017845d0cc901ce1bb8882805f01f4213802f03a10116016865304e20bb403980670c36031412687470bde16bc02240c5922a01ce016865300e603141d188990b6207cc0f8861b0e96011632b83330cca116c22e84530cd2196c00d82df022e01c406d80ab0076020404783190872198417188330089055e39c815701b50316062866900e600b432981d3075a140c2fa845f08ae07cc2d5845b0cb6186c424833b0cca006c1bd871b0cc209d418082b5085e12820e9c0c50cd20be413c863710ce074a17cc45b005d0316062866b05f2080432b42f9818a19ac039802d0ca619640df83a705f209a413582170412219c27e870f119619541d685ef0bea18040e284830ee620242bf85ab092e0c840fc80ed0676133c23183d9062a16e432d827704610be601682f90ca50316016865304f2031417cc12d05ab07cc30d40c584f206fc062866106420fec039826b11be219a13cc02d04e2194a062c02d0ca60314138c1f10cad03161fd83df005a194c0df8309072e07cc134861b0d3e0dc418d80c481c304841d380e080e701cc23d866508ea115c17c407380e611dc33282d50e96186a039c66905aa186c23a802d0ca619640f886570f1e09e41d3812d069209ac32d88670e1e1d1c2fa85ab08ba01cc13842798cb2237413c8073114210ac13842f9805e112a16ac02d03e6194a039c3ab05a900b601683950cb500b6039802d06b613ba039c35d00e506261d3826705f20992016c18900e600b410b82390d9a19ac0e6825504b2219c3a385ef0bfa142424b837d09da19a21bec4cf00a20582016c02d0399014e029826485f3046c0d9402d80e600b4277807308ae19a40df82f8834f075c01381a685f301cc0c488670b02116419081610cb6198400c825a834f23cc14741898cbe0624277845305f10626039865f04721b340c4825906fa0e5432d836b02a21db40d3866508a219a21cac07308ba1164041866486fb01cc1ae865b052e117422c852f0cc90d763668151108a0d6e229802e82a305340a84349874e14aa146c45709dd044639c828c80e7195c039811085f31d9c33241898eba197a039c1890cb601cc32f807d03a2117401741898cae01cc32f8089022307d430d408986f2243a039c073011201c439a866508a60532044c0730cae0804044866a821f0f3408881890082039c08742ed90ce21ba016c5a10c35008e0118021038a00b216cc22d10a10a361ba828c851f0e9c146c39704d10a0e3668259034d094e18c8438844b041c2b0882083d70ebc0a681e702a308dc3668739104904ae2a18225052d0366148829910620ebc45140c58256005402b80b306920364205409580360dec1ae4055817202dc1414043808600a627880950a76) (ReplayFast.packedGroup 6 0xc0a0dec1f30cdd06de021852f069a0a5a067c0cf004d026e278809b07c20d82029c1e700a607a20cbc31311dd04ae40185b70762080a066c067020e0332049c12b0e96024a0c2c20d004d024e0c28093008604ae0fa86288127024c077801f00de0d3411a814d025504de3e48026803f07d42cb801e81770fec037406989ae13f2005c3df00dd002610d862f009e03cc0eb85050dce185435883cd0de2096c00482d90d29002601e83a309fe17d42d585f90b9217bc2fe80e70afe000c013812310ee085c2aa800909aa071c19c88a700ca01a40db82f50a6607f2004c187017607ea001c3a309fe17e42e485ef0bfa039c2fa85ab0bf615142bf85410b02019c08384d5026e032c06681870016000c004404f84361b9c1cc84b30c2a1ac410880fd0412009c34a87470b0217bc2fd84d506460c842bf85fd0ae603b40c386f104b600f401a8135037a15d415d81ab004a04ec05f804f01d6053209fc67f04360e9c3738321042e06fc13b862f027e1afc154801b043e065c1ce427783e619fa09fc21b037e0e9c37381ff00d718543588209069608440708695004e13fc4388855038a01ac2f782770afe17f40fc813f08c614220bec0fd036a05f2142c2e3056509be21181970705095615c830a83df1b3412a82c2804b05e40ba802503dd093e21b81d104ea01944504031841200c211fc24f036a1fd40be42278cf219ec3fe861c844b0c54267421f862a025400d84cf085e057a10dc3990d4d07fe096826a80ab07e40fd816500a907b61db869a834f0d74351407f80fe009a0b6c32706d605b2004c0090449062e2ea85db0a6a166c035884907b10626032807910920e940134001838e00020bfc5ab0fe60cda09bc3a5119617141fc82a30675021e043806e824f04840134111802a222a041c3b9004d0126093802680630e9c10f8188804f009c32280310106186403e81110c9e0124325845d0c7e0aa41788260822304dc041c03103e618e4088864f05da115c041411183e618e401880490c96114c2cc8110818b0b7410940318062069c024c0270ece1912018c63d0092009c322875d018a00c432783af09de05340ff80a10962209c325811188ba18fa062c63d004e19143ae8031041e0312087c32708610316327802d009100c6013864508b6117c32584410c7d009e06280270062043c31c81110c3208fc1134111821e062c31c410f82fe0312018c0c5004e0ccc0878651078e044431c81f103e618f430c837505da117c18081410c7e110c018828506f60bac0f683c48223043c32880c50966062c30c81f5022218f20c5c0c5004e0ccc0a6839305d9043e06282010c7a043c300873711e22194176410f818a043c31c817f83e604de30c874b05d9043e062802703160bb2062c0c50c7a07d430c80270c9e080432882a700910316013864f037e0314328833d0a4a0b7426783550d3e014418c863f08ba1f9c0b040c586b618e410d864702fe1864087812d06e201c4062410f82fe18641ad86390436191c013826f049a043c04f87830c9611741da863e821f009c1d1817f06b618e410d824d0c12071411188af0bde17e42bc857f0bfa172417c81fb021e120c3ab818708c6177c24d88cf026e17520bfc35b02fd0d9624b84230a12085c147435b8c9e06fc013814d0b3218fc0ad845d0fcd0d562c5836509ea190a137c3c7077a194410d8646847f020c176422b87960e7a048c1b90a55009e013863d03ea1864100865103e218e422b80910c9e114c1ab87e7017d01260f88638804f012430c802702ff07cc31c4027804e05fa0d3c4530c9505fe229823e804f009c28284530c96115c0a084590c9e22ec31f81bf05060524422828f0dba0d52013c0270c32012622b864f08b2114c31f864b003608aa013c651009207cc0134049809205fc088863882ff09bc024864f06660bb422f81410c7e23241bd873907c605fa024c04906b6069c31c435b837e0d6c13741a7847206fc0d343d5832e053a05dc0bb0ac606da10fc22f025e087a057c209015d0f3614f8704877f010c33d435f86420d7a1dbc1f50c450e760a7815e87231fdc471854e870b181c30585a10c190d061a0888e868f114c22d802d01dd01860308848844f07d41134343827a1d22198c37d0d4d050e17082e5068500b60a1802c81ab0354016416f82de00b20b9c3310059037e0b980de833f067c01640d182e6034219ac84f005906460b98190863b1e2401642f5870a00b2165c7a70059094643a802c849f1e34016402b82e600aa10ac1730921084e0b98492836b06d4016420f82e608520bdc17b005906e60dc802c827b04f40164205842600b207ec20f005903be07e80ef0c6503f607e820505961aac12886eb04021c2c127824109dd094612886c305961aac1bc82f484a30c74375807d04a10c7614e8205066611742de870285eb243c12742cb859603f2102c0ef040907ae390802c81df07ac38180fd01de193c0fa81f30d561a0c104822d0fd604f43ae8851005a1bac46d86f483d703f40fa81d90d5503f60f580fd0eba0bd4319807d03a20504381845d08a61b0c186c271022e097402242f583e61a0c0f580fd0ece0752128c73508ba1c0a0f5c1eb04a207cc319425184a203f4038812d04521cd43d2425181fa094434c81eb038a1bac077864f0e8e17d40f986330dd6)) (q (ReplayFast.packedGroup 6 0x5bc1d74191848a079a0bdc19103cd05661c0824d06620564381815b063a00b40b7c4590d7d05660ac815b83e219fa0acc159049a086c1238331096605bc14d4159849a086c14187630661047603c833082370aec08080570235028e051811d07ed053e003848e82870c0415d844b042a0bc4153812f86b2029414b411b85b20b0c189411184720bd41344045808a045a086c369028503fe03f81ce815b01fc05640f3830a073a056c36701061d32054c01b04e20b7c18740a580160a8c037408b85060c12003c2e5014a022c25c8465097a12ec08c815b02c20664086821301fe030c079830f000e01e405483ab1095001e04584bd05ca119408c815b0332029425c84bb021a084c07f80c3061e03cc0e5802710960e240038159015904360b0815b0e92030c2d683970092212c1c48007114a10dc15785be815b053c16c408b815a022c05282e50222046408683a7098602ec4648194821b0b940568111021a04bc1a5410d82220b94056811902f6232404580a50236065418483890219065617280f3012608040f1417b85ca02b40bd811082370b940568111023605ee0dc812f8e96084a08dc08b05ca02b408c80a507aa056a08cc141042604f2088c0ad014a0b9406183a7037e044420384ce822303ec0df83a7058a084c0a0812e80930124108826a820308f411d803a815b029424280ad01d6022a056c0fb018602b405840fb862a0d32058c37b0161030e09081a50c4102b608c8409080e0bca045c0a5018602b41d380bb070e102409082b5011602c600d82290682098a045c121056a044404540ad81f611a416680c3014a0b9408d80b1098a101c18d8405062a022c13582110b1a212a045c121056a01c4056808b011e00ec14b814b070502c626781bf03621b5409082b5061e0564003810107c20ca405882970b39056609082b506ee0dec10d8155873204ae22e869a82370aec037831307fa040c17940fb85ca021c06182e5042606e4052813d02b6052c07d80ff872e0b1207dc12101e6086c1cc8621013e1572079c3b101e60af2061c14105ca121404380a50236030c1d38121059e0ec404982010e921882061c15b02960c0404384cf0186101c18d831504d200ec07f80fb025e1e1c2df40878176015c04382ce8237121405282e5037e06c436a84c301860c0c15d837081870484061810d8bfe03ce0f885e281870e241d8809304021884061821f05150296172812b014a06740ac81b9097a043410940a582360294079812b05ca11d40bd8325090a0b3c1c6838f07160ec41ad8093039a031c0ca8155003e188447d86a308b21a6c04dc0bf06de026a0cac485064a12f40ad81950292081c17d824082f7029407984530661055605d82b8825f133c0b0831b0039046e17283ff07120ff41f382cf090a067423284cf0daa040c08083e103ca0a640aa82b701d503ce09580a5037e03cc0bd811b046e08340ac8293025e0e241f3833909e20264197836282b305340ad412f81e60294095811b04ae1b3418d83a7000e0834149855306fe0cfc0e8411b837e0e9c134828f025e046c0a480bf02b105ee1d3823904d20a3c20082eb061104ae0db80f302f60b940958141042504ae0db80f305ca0b34095884b042104ae0db8465037e0e9c195834d080a04aa1a6c1bf074e133a0dbc0a505ca04f40a082130662114c0ce40a585ca02941a681b7027a050406f884b00e2023409380ac869b029448741b785ca0d34016856b033a06dc109434d80860d3414c809506ad02961bd835701490dc602b806e85730a0c0374285850608e419b405785720a9c1674017806a045c00b828500ad0d26211842f0fb9043e0878349057d0d4e111857f0bfa061c17c8167090605ac298886a864f0b641c1430584820c4a0a1c32702860c121a4c10106910866190800f06a5083e181803a824b0494209835d0bc50496092835b0825065e18a803b0daa083c00c81970431083e36a81970a9d028641380a0818f031c1074131818e04c2099c0c702650d8606383c2840b031c1e0402b818e00aa013c205004d045608a8026824b0494013435d8776009a1adc3b3004d035e06b80268247048c013411d823a009a08fc11f004d0846108802680eb01d4013407980f2009a060c0c1004d0d5628283f084931414124424b8a0a092a1a4c50507d90bee28282fa867b141425743398a0a0fba037c51700dd0cde28d806e8627146403743098a3a01ba181c3e300dd0bd61ba806e85e3107c0374243848601ba11ec23d00dd08ee11d806e848b09140374247848e01ba176c3e500dd08ce119806e847308e403742eb894e01ba171c49f00dd0b6619e806e85a314540374241848201ba161c52500dd0aee1e3806e857313d403742a789e601ba151c4e900dd0a0e275806e846b13dc03741c183820e4206cc34d01b103861d180e083df09640f7401183ea0042066c3a50199087e1bd8308841b08e4141417d827a05f2101c1bf069107f61bd82d081ab1b2406a419f8372067a0e3c5a10f3906761d7819c824307d40de409381261a8204fc66f0d42027c09081f30c41027e013820508ba027c34d4121875a117434d81210d46114c03d412180360014190837b10e2116c13a82630d55027e0f98621004e027c03c81c7000a048411441c78f6217bc2fe8773079207cc31086a306e6) (ReplayFast.packedGroup 6 0x11fc1d1845308ba0aec34d801b00f60ac4351866f0642140c2f785f50b561fe42148547072902361388379068a020e06b8774807b09c41bc80d7068900b607283d106a1005600a800900c603bc22e834704160c7406140158012005403180ef08a600b40de401586861882005c00b0012018c07781bf0029009617580fa802b114c00a401785760a9c178831280170094005800908ba0edc061845b01de02ec18a84530506053416c88ff05e5002e00580250012005c045830f08b603bc05d8053016200f2029c29706ae014a00bc45b01de02ec00b806b88ba082a02fc86d0a0100e622e83b68017002c15180d2804b0024048802500720294035875d006700cc063402580720294012806b0012024c22d86ab00be028c36a808c80bf188446d86a2807300e4041800900fe0cac1a28367025500e601c80bb0077018c0774039814a018c355805f001600e404580cf014600ec18d81248147091c42b408b8506022a02fc02500c61aac052808f062a028c02f86d505e602fc29582e305d60b640cb811880bf045418182c68067047402f8032814b009406140a380d60d6c1ae814f0bc60b8c263402580120094048c0bb08b603ba012c06b0012023c012845b0d56005e18a80950532005c1a482f2804b013c00581fd02a6002c1518235014a009419b408f82560022046c0bb08a6117416c82250d35022e0a4819080d7002409e80630d5602ec03580c30506022c34d8315012202fc0038303048e07a407a841281171154016406b80c61e3c004813d119204aa031c45b0011014e0a68326809f049c03c8228807f091c01d4033850608d4019824102f6081a01cc2a705c6029200bc039002d00f61bd82a0806708d404540258336090c01d40178606087a00ac2f500a5003e23384650941002600786e7011a1a9c004862f002a1c0c22f86bf08ae0c34386400f801218bc00a870308be1afc22b804f00f6005438180250746023435380090c5e1c3410880fd007e17e42e482f70bea16ac2f785af0af2082434a86bf003619fc19986f1000a0c840c482bb0a8e106400780330b1201140a580ab01b6020401d85ed1062015c1488311002d00ce12e8156801f071400d88c902ba1ce412e814501c602ac040883103be08840074025801218bc038808d0d4e0024317812d002a1c0c114845f0d7d005604686a700660e9c00a81bf0091005604686a7001218bc019812d004a00542d0803d0de204fc02ac07d04e20ddc164403d811a1a9c004862f006600c434a85a10cfe07140df83a703fe0d2c0128217002a12cc358861501ba1afc17786e701c21d1c03585ef0bea0c8c075857f0bfa16ac17c8167030e142c28480ed02d6062c24d4033802a023435380090c5e1ac430a85a10cfe00143788033042201e409c80dd0d7e023c3ae832f00c61b9c06083a3054a1a52019c08d0d4e07ac1d48015011a1a9c004862f0b4219fc00286f1004a1ac430a80dd0d7e0a9434a822f00e2023c25f4025802a0024317808d0d4e1ac430a8025022600cc07e820904221a541d485a10cfe001415286f101ba1afa019c00902e100960468780802b023435381bf002a002431780a3011a1a9c16180f1104217e42e483a904d2041408b82eb0bae0c2200ac0090c5e028c04686a7058602bc34a80f1104217ec2b985ef0afe12cc3588615042e08e4080867f007a04a40e181c504a207e40fd801502d6059405c80b700aa00cc240857702c206ac09d802481e30b0c108811f04ce09ac11e81b28147023435382c301e2040405181c3009103c604686a7037e044a051c08d0d4e04b41a582c30202070c18d851f00560ba417384cd00db0b44209404f811a07543534009811a1a9c004804f074e1c0c0f9867f051a0234353845708be054435f4009814601b43ae81f30cfe013c1aa809d0011028e05181d103e619fc141808d0d4e08e447540a383e619fc04686a7014603c411c828311d503c60278355014607240f9867f013a1d7400440a383e619fc02780a300da073a051c08d0d4e0b0c11c828d0e05013e0f9804e80a70b6426782dd0636046a027c67f01e2028c029808d0d4e03dc277834f01d606fc027852b06ce0cac003880281ef023435380f7069e063a07bc08d0d4e08dc366825701fa013c10681ef0636053c06f8413021a0ce2078c0a3011a1a9c11c828303ce13bc0a4839702b20442051c08d0d4e014c108809d0752041c410876b0bf20f242e481f3005e19fc17e806d050a08e414184e1054e015c4098309033207a404686a709de0e840df80eb04d2134407a856902620704428829880db0234353821104121a540f9867f020e0ea43b583c911a61bc412d803d00061b9c036809906d603ac29d4053811a1a9c0ad80530d2a08b413b405383e6056c04686a70cfe1b3401e8053014603c409188d3000603da0adc08d0d4e09940f9867f09de05660df834e80a70234353827704720a0c02940a3814609da07bc75d0dcd028e04686a701ee02340c986a6811b0564051824d066202340a9c0c70e1902360ad824d02a60cc410d808d0239054e0a9837d06ee07c4487867e82a70df40518159049a01f40f8867f039e010c063808d11c20476141824103d1028e1268331049a04740b781f10cfe0744046872f0a1a054c05184f882df09340b7821b0506056a0b7c15b0112))) (q (q (ReplayFast.packedGroup 6 0x6e244800080330c94000401582820002009c74b000100363b38000801318a40f986788003000409e82cb001a000400483470185003e422825a801b0d0c000c00908b60002001c4a1001e0bfc0cc833c800303bc004847f000600040068013074e005427e84530bde17f40f9845d037e19cc1b2819d0075005600480010026000c00a4013801a004c0fa808e8027003401c801302420ebc0a68731039e028406340138006004c056809280270034004847f000607d401c801311f60b4c351827504bd004e01c8001002600641d784ef029a0ac447f80a10556010a00cc1210019004e001800d0072006c0098018803707d41ae835b0bc60674090401380060024000800d066607d401c8013019e100c0a58423043a0e0c3518075039e1ec404f85ef0b5e036200cc003000200340fa8039062a103c1e4812109de085c28587c301a1004e01c800d000607d418a80130032102c20981f30cde0ebc277814d0562040c05082ab0302167200cc039001a07d4001814f06ba0d6c0ee83d70bc5004e18a80cf022a108c179400d8006004c006800900021174311801588a60012006c0090002004c00183a7037e01243d885ef0bfa00c409685a10226085c284849701f6005402a800c802b000400487b10bde17f4285850904e617d42d5857f00060eb422e860f0d1619cc0b381c505f207ec076818702d602e40c584530935004e00082b50006004c00a807301250056000800906660552009c0390002002423f8003009e02a41bd80950036024c1cc829504c60eb4351827506bd001601881bf074e0c5414480fb0406166413480070846104c081824a800703bc01e80030026002400088210bf2172422e800511a607cc229889d0792005400c86bb0ce6051c3fd40198b320afc33d40158d72166433c4005802609340048001104217e42e485ef0bfa0ea422e8015007201dc00c8005079e0e140fb82810082039c09a857a80330cac00080190c4600b435d4019805218ac1b583bd021e0a5413c40158002002431486b900320014229802880270004049801500260ad200ac009000220842fc85c908ba07d4469869b08a6227416086a280270004004845d006e1a6c2dd88e10d75000e01e800100120e94009810700ce1174030847f10420b4c473876b11ea07cc2fd827d07a6151406680cb0042000c18584710179004e023803d074a0004004847f1042117414f84530bde17d42fc85fd0b561724073826d002a181c311862b09521874009861f0412073c14a83a500ca22844048275063e153c11788770262016407c84a4802717f42bf83a500020024074822305f2120c0e2802302ca118c1a981a9002609fc2a640158e1a00040048453053e117402385a100e2005433d80350ce5005601e83a50002002422e829f08a6011c0388209104217d42d5826d0bf217242f785fd01ce15fc2bc85f708fe005434580e904460be4241816508c6004c3078023035209f416b4015837e0aa400d8045002a051405583730102233c348404780020ccc1cc803d0012117434d8011053e114c15a807b0d45010e1378248807b00fc023809301fe00e400080090f6217bc2fe803d056a07d4061853b09de02640f0403d800200243d8845d0bde17f40c2803d0d36082c3458729008500f603f832b0079011e0048453007e01d40e7800106660e64004809f053e0b5201fc211026d00ee06284c8801704f40da80fd02e609ac119810101aa011c026817d08d608fa000c00b03d60002005c00b007500b61b68880805300b401486e3006b0dcc00ac01b002a02ca016c07d00f61b8a014c261022e06bc022400b800200e415d800b05860b640df84c905ba037c02b8213023601bc183803512020faa00cc5a10cf10056460873900890006014808f0012116c077800100720062000c0ef053a00240148001002a002c00d803900f6014c351866f00e200dc049847f0752140c19085ef0bf617d42fc85af0ae616ac2e4802d10921fe413a8429085a00fc1fc82fd05660a4441881db00d100fe0828109019202ac0bc81770102060c10c403988a60022014c00908b600a400480ef00720024229803f00a70aec15884ef0116091c3f2403f801201ac014c00908b6002407780290012002c00a800101de00dc049847f007d00de00d807d04e202241bc88c10e9e0b6c36a813306c2057c01b83190a5a037c1ce8096807f006c04e80ef053a042c1d28453057601ec15881f10c1619c41df83170a7e0c842f785fb0bea17e417e805f02fe16bc2b985c904fa09fc148822b005a20c401f8085085a155c0ba853102d208c201fc1a103460952000c00900c603bc0488001007200a622980198576030c15884ef0116006401f40018012002c00a806301de024403c800101260cac04680530012018c077845d0051014e004800b002a018c07780910002024c029827106f2020c3a7405383ae00240358090800311fc22e83a30a0217bc2fa85af03e2114c01485ab0746000403d83bf085a1fe2014c6730052014a000c2bb0b5609b403c809d09a609fc21480a3003601ec15883bf0c220c8442480f30cda000403440a38ce6051c13d80528123018c0778009012218840f9866f0506022c229814d064e23fc3fd87dd052d0246005806301de002400a80790122024c195870d08ba00f434d409180f2) (ReplayFast.packedGroup 5 0x2c0028621000e1aac0908015039a000c0068009017600cc018804b006d00260028621001a024c00180050021001e00c8005001a001c15a8093002a000c2c0801702420c7c19081ed0136069a003c005001a024c15a80110005001600485a1000a00640078006800b002c07780050016003c1d380ee801f003c0048283047207a402c803a801f003c2d08008801f006c00f4005800a00540298029037e00e400784cf00a2007200fc0010012001401f882108ae005c2fc86230d8617240e3801500a606fc01782fb1165006e0028009007e005c311802311a6096442886ba800f00140df8039000e22b41474007858606fc01c801b04ae001a00dc005014e073a007c00f00010026004801788b20002004c0050ce6001400981f30c45001e0df82f502020c6c14384cf000e01b2002c0170002115c07780050406001c0044017802e006600580ee802f00140008043005203ec007c19905f50026002831500320bd401f802504060e5c00d802b0826094c10740058026001400680150012235c3144009807e00341028015108a0ea408380090076002c07780430052017c0a4805d0dc2016c16784d9031a0e6a005c457000100160028015001d00160028001009a005401f820500121874314861f0e8e17bc2fa84570afe17f42d580ef008606fc02f8039059e0cb40e8805500b2136c26f881903a60bb2004c001002a08141d48107001207cc03387470a8216042fd876b04ea0c7c2a2871707920084065804300be137c05a839b0bfd001603b8048800300041d7814d0e6200ea001c0750075000600980610006030c020803d002a0084170803505ea002c0008845002e0852001c04108ea01840068045003e00b433c866f075a001427d80ef0bea117c2d586730006013c04e8226805b07cc0168013056900b602383ad03e6005401e800d000a00b4027c015007a008413a80410006004c315832110e1001600a803d001a00140164047801a004c004404580c2003401f8045003e19ba022c015001a00f4016804f03e60ad201ac2d90176011c18a8035008a021a00bc101002d00661d3831503760064268404780c600f416c80bb008e015a031c2bb007a0b6405d812e80c3018400980c280c3004c01e801500460844020800d08ea0ea428180090bea16ac02a4041802a0102001c03d000500060a1800080bf058c0004055849e0002029c421000101360ec8000809305b40004047835a0002022c2ad0001010e2e080008083112c000403d8602000201dc735000100e64058000806f067c0004035882e0002018c335000100b62df80008053244400040238f060002010c4370001)) (q (ReplayFast.packedGroup 1 0x400380150186073401d8003018e016408e4001800a000400a81cd004e00240fa800d01261d1c2fa85ab075a00ec032833b08ae09d401886328013) (ReplayFast.packedGroup 0 0x13000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h30 h44 h58 h59 h60 h61 h62 h64 h73 h84 h90 h92 h122 h188
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R Z1494 u89 89),Z2465,Z3882⟩,⟨Z493,Z1735,(R u62 Z2773 62),Z4045⟩,⟨(R u71 Z749 71),Z2024,(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),Z4153⟩,⟨Z1128,(R Z2274 u124 124),Z3615,Z1128⟩⟩,⟨⟨Z261,Z1564,(R u121 Z2519 121),Z3945⟩,⟨Z574,(R u52 Z1824 52),Z2836,Z4070⟩,⟨Z797,(R u57 Z2067 57),Z3263,Z797⟩,⟨Z1184,(R u62 Z2335 62),Z3692,Z1184⟩⟩,⟨⟨(R u7 Z343 7),Z1592,Z2632,Z3969⟩,⟨(R u73 Z631 73),(R u37 (R Z1888 u5 5) 37),Z2895,Z4109⟩,⟨(R u90 (R u84 Z905 84) 90),Z2161,Z3333,(R u90 (R u84 Z905 84) 90)⟩,⟨(R u84 Z1227 84),(R Z2378 u126 126),Z3757,(R u84 Z1227 84)⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z1648,(R u37 Z2703 37),Z4009⟩,⟨Z701,(R u101 Z1937 101),(R u121 Z2940 121),Z4131⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2219,Z3437,(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1384,Z2415,Z3833,Z1384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u90 Z1527 90),Z2476,Z3897⟩,⟨(R Z519 u9 9),Z1755,Z2791,Z4051⟩,⟨Z773,Z2031,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4161⟩,⟨(R u7 Z1149 7),(R u101 Z2304 101),Z3633,(R u7 Z1149 7)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1571,(R u52 Z2544 52),Z3951⟩,⟨Z587,Z1849,Z2843,Z4074⟩,⟨Z801,(R u121 Z2096 121),Z3310,Z801⟩,⟨(R Z1205 u20 20),(R u62 Z2345 62),Z3708,(R Z1205 u20 20)⟩⟩,⟨⟨(R u71 Z363 71),Z1603,(R Z2642 u116 116),Z3973⟩,⟨Z663,(R u101 Z1895 101),(R Z2907 u116 116),Z4115⟩,⟨(R u84 Z948 84),(R Z2168 u122 122),Z3382,(R u84 Z948 84)⟩,⟨(R u90 Z1331 90),Z2382,Z3762,(R u90 Z1331 90)⟩⟩,⟨⟨Z455,(R Z1657 u92 92),(R u101 Z2734 101),Z4013⟩,⟨(R u7 Z714 7),(R u101 Z1941 101),(R u121 Z3037 121),Z4135⟩,⟨Z1030,Z2250,Z3458,Z1030⟩,⟨(R (R Z1390 u89 89) u92 92),Z2427,Z3861,(R (R Z1390 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨Z141,(R u90 Z1538 90),Z2484,Z3923⟩,⟨Z525,Z1765,(R Z2803 u126 126),Z4057⟩,⟨Z785,Z2050,Z3246,Z785⟩,⟨(R u71 Z1167 71),(R u101 Z2313 101),Z3649,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z316 7),Z1582,Z2577,Z3955⟩,⟨(R Z597 u92 92),(R Z1865 u116 116),Z2858,Z4091⟩,⟨Z806,(R u121 (R u73 Z2109 73) 121),Z3319,Z806⟩,⟨(R u84 Z1215 84),Z2356,Z3718,(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 Z367 71),(R u28 Z1612 28),(R u52 Z2648 52),Z3979⟩,⟨Z686,(R u37 Z1906 37),(R Z2911 u116 116),Z4119⟩,⟨(R u84 Z997 84),(R (R Z2193 u44 44) u59 59),Z3388,(R u84 Z997 84)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2389,Z3816,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z4036⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1973 7) 37),(R u121 Z3041 121),Z4141⟩,⟨(R (R Z1075 u69 69) u81 81),Z2256,Z3531,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u60 (R u28 Z1401 28) 60),Z2435,Z3874,(R u60 (R u28 Z1401 28) 60)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1557,Z2488,Z3939⟩,⟨(R u73 Z535 73),(R (R Z1814 u67 67) u97 97),Z2811,Z4061⟩,⟨Z791,Z2056,Z3259,Z791⟩,⟨(R u71 Z1174 71),(R u101 Z2322 101),Z3675,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1586,(R (R Z2593 u116 116) u122 122),Z3963⟩,⟨Z609,(R Z1870 u116 116),Z2887,Z4105⟩,⟨(R u1 Z828 1),(R (R Z2140 u44 44) u58 58),Z3326,(R u1 Z828 1)⟩,⟨(R u84 Z1221 84),Z2368,Z3752,(R u84 Z1221 84)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1636,(R u60 (R u52 Z2655 52) 60),Z4003⟩,⟨Z696,(R u101 Z1932 101),(R u121 Z2935 121),Z4123⟩,⟨(R (R u84 Z1017 84) u92 92),Z2205,Z3425,(R (R u84 Z1017 84) u92 92)⟩,⟨(R u28 Z1342 28),Z2404,Z3823,(R u28 Z1342 28)⟩⟩,⟨⟨(R u90 Z478 90),Z1725,(R u62 Z2762 62),Z4041⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z3150 121),Z4147⟩,⟨(R Z1102 u30 30),Z2264,Z3572,(R Z1102 u30 30)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z2461 u44 44) u64 64),Z3878,(R (R Z1469 u30 30) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z1496 u89 89),Z2471,Z3883⟩,⟨Z503,Z1749,Z2776,Z4046⟩,⟨(R u71 Z751 71),Z2025,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z4154⟩,⟨(R u7 Z1132 7),(R Z2275 u124 124),Z3619,(R u7 Z1132 7)⟩⟩,⟨⟨Z264,Z1566,(R u121 Z2525 121),Z3948⟩,⟨Z579,(R u52 Z1830 52),Z2837,Z4071⟩,⟨Z798,(R u57 Z2070 57),Z3298,Z798⟩,⟨Z1196,(R u62 Z2341 62),Z3696,Z1196⟩⟩,⟨⟨(R u7 Z344 7),Z1595,Z2637,Z3970⟩,⟨(R u73 Z644 73),(R u101 Z1889 101),Z2900,Z4110⟩,⟨(R u90 Z908 90),(R Z2164 u122 122),Z3337,(R u90 Z908 90)⟩,⟨Z1228,(R Z2379 u126 126),Z3758,Z1228⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R Z1653 u92 92),(R u37 Z2716 37),Z4010⟩,⟨Z705,(R u101 Z1938 101),(R u121 Z2942 121),Z4132⟩,⟨Z1023,Z2220,Z3443,Z1023⟩,⟨Z1385,Z2418,Z3835,Z1385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u90 Z1531 90),Z2477,Z3905⟩,⟨(R u73 Z520 73),(R (R Z1760 u66 66) u97 97),Z2792,Z4053⟩,⟨Z774,Z2034,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4164⟩,⟨(R u71 Z1161 71),(R u101 Z2307 101),Z3635,(R u71 Z1161 71)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1572,(R u52 Z2553 52),Z3952⟩,⟨(R Z593 u92 92),Z1853,Z2850,Z4075⟩,⟨Z802,(R u121 (R u73 Z2100 73) 121),(R (R Z3311 u124 124) u126 126),Z802⟩,⟨(R Z1207 u20 20),(R u62 Z2346 62),Z3710,(R Z1207 u20 20)⟩⟩,⟨⟨(R u71 Z364 71),Z1605,(R Z2643 u116 116),Z3974⟩,⟨(R Z675 u30 30),(R u101 Z1896 101),(R Z2908 u116 116),Z4116⟩,⟨(R u84 Z950 84),(R Z2169 u122 122),Z3384,(R u84 Z950 84)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2383,Z3763,(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩⟩,⟨⟨Z458,(R Z1658 u92 92),(R u101 Z2736 101),Z4016⟩,⟨(R u7 Z716 7),Z1957,(R u121 Z3038 121),Z4136⟩,⟨Z1032,Z2251,Z3469,Z1032⟩,⟨(R (R Z1391 u89 89) u92 92),Z2430,Z3866,(R (R Z1391 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u90 Z1543 90),Z2485,Z3925⟩,⟨Z526,Z1788,(R Z2804 u126 126),Z4058⟩,⟨Z787,Z2051,Z3247,Z787⟩,⟨(R u71 Z1169 71),(R u101 Z2316 101),Z3663,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1583,(R (R Z2588 u116 116) u122 122),Z3956⟩,⟨(R Z598 u92 92),(R Z1867 u116 116),Z2859,Z4093⟩,⟨Z808,Z2117,Z3321,Z808⟩,⟨Z1217,Z2359,Z3719,Z1217⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1630 u30 30) u64 64),(R u60 (R u52 Z2649 52) 60),Z4000⟩,⟨Z688,(R u37 Z1907 37),(R u57 Z2926 57),Z4120⟩,⟨(R u84 Z999 84),(R (R Z2194 u44 44) u59 59),Z3390,(R u84 Z999 84)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2392,Z3820,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u73 Z470 73),(R u37 (R u1 Z1678 1) 37),(R u101 Z2745 101),Z4038⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1974 7) 37),(R u121 Z3142 121),Z4142⟩,⟨Z1076,Z2258,Z3534,Z1076⟩,⟨(R u60 (R u28 Z1404 28) 60),(R (R Z2456 u44 44) u64 64),Z3875,(R u60 (R u28 Z1404 28) 60)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z1560,(R u57 Z2497 57),Z3941⟩,⟨Z538,(R (R Z1817 u67 67) u97 97),Z2829,Z4067⟩,⟨Z794,Z2057,Z3260,Z794⟩,⟨(R u71 Z1175 71),Z2325,Z3677,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1588,Z2594,Z3964⟩,⟨(R (R Z621 u5 5) u9 9),(R u37 Z1873 37),Z2888,Z4106⟩,⟨Z864,(R (R Z2143 u44 44) u58 58),Z3327,Z864⟩,⟨Z1223,Z2370,Z3754,Z1223⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1642,(R u60 (R u52 Z2658 52) 60),Z4005⟩,⟨Z698,(R u101 Z1933 101),(R u121 Z2936 121),Z4124⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z2214,Z3427,(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u28 Z1344 28),Z2411,Z3824,(R u28 Z1344 28)⟩⟩,⟨⟨Z479,Z1726,(R u62 Z2764 62),Z4042⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z2000 71) 101),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4148⟩,⟨Z1120,Z2267,Z3581,Z1120⟩,⟨(R (R Z1470 u30 30) u61 61),Z2462,Z3879,(R (R Z1470 u30 30) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z1498 u89 89),Z2472,Z3885⟩,⟨(R Z514 u9 9),Z1750,Z2780,Z4049⟩,⟨Z758,Z2026,Z3211,Z4157⟩,⟨(R u7 Z1139 7),(R u37 Z2294 37),Z3620,(R u7 Z1139 7)⟩⟩,⟨⟨Z267,Z1568,(R (R Z2537 u81 81) u97 97),Z3949⟩,⟨Z581,Z1845,Z2839,Z4072⟩,⟨Z799,(R Z2086 u9 9),Z3299,Z799⟩,⟨Z1197,Z2342,Z3699,Z1197⟩⟩,⟨⟨(R u71 Z361 71),Z1597,Z2639,Z3971⟩,⟨(R Z649 u69 69),(R u101 Z1891 101),Z2901,Z4113⟩,⟨Z917,(R Z2166 u122 122),Z3339,Z917⟩,⟨(R u57 Z1248 57),(R Z2380 u126 126),Z3759,(R u57 Z1248 57)⟩⟩,⟨⟨Z440,(R Z1654 u92 92),(R u101 Z2729 101),Z4011⟩,⟨(R u7 Z710 7),(R u101 Z1939 101),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4133⟩,⟨Z1025,Z2221,Z3445,Z1025⟩,⟨(R (R Z1388 u89 89) u92 92),Z2420,Z3837,(R (R Z1388 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u90 Z1532 90),Z2482,Z3909⟩,⟨(R u73 Z522 73),(R (R Z1761 u66 66) u97 97),Z2795,Z4055⟩,⟨Z777,Z2048,(R (R Z3236 u59 59) u64 64),Z777⟩,⟨(R u71 Z1163 71),(R u101 Z2310 101),Z3642,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z306 7),Z1580,(R u52 Z2557 52),Z3953⟩,⟨(R Z595 u92 92),Z1855,Z2855,Z4078⟩,⟨Z803,(R u121 Z2102 121),(R (R Z3313 u124 124) u126 126),Z803⟩,⟨(R u84 Z1209 84),(R u62 Z2348 62),Z3713,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z365 71),Z1606,(R Z2644 u116 116),Z3975⟩,⟨(R Z678 u30 30),(R u101 Z1901 101),Z2909,Z4117⟩,⟨(R u84 Z952 84),Z2170,Z3385,(R u84 Z952 84)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2385,Z3769,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R (R Z461 u9 9) u26 26),(R u37 (R u1 Z1666 1) 37),(R u101 Z2738 101),Z4034⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1962 7) 37),(R u121 Z3039 121),Z4139⟩,⟨(R (R Z1072 u69 69) u81 81),Z2253,Z3470,(R (R Z1072 u69 69) u81 81)⟩,⟨(R Z1392 u92 92),Z2432,Z3868,(R Z1392 u92 92)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z1550 u126 126),Z2486,Z3927⟩,⟨Z529,Z1799,(R Z2805 u126 126),Z4059⟩,⟨Z788,Z2054,Z3257,Z788⟩,⟨(R u71 Z1171 71),(R u101 Z2317 101),Z3668,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1584,(R (R Z2589 u116 116) u122 122),Z3959⟩,⟨Z599,(R Z1868 u116 116),(R u52 Z2860 52),Z4103⟩,⟨Z809,Z2126,Z3322,Z809⟩,⟨(R u84 Z1219 84),Z2362,Z3722,(R u84 Z1219 84)⟩⟩,⟨⟨(R u71 Z369 71),Z1634,(R u52 Z2650 52),Z4001⟩,⟨Z689,(R u37 Z1911 37),(R u57 Z2928 57),Z4121⟩,⟨(R u84 Z1002 84),(R (R Z2195 u44 44) u59 59),Z3417,(R u84 Z1002 84)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z2394,Z3821,(R (R (R u90 Z1340 90) u92 92) u122 122)⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z1712,Z2753,Z4039⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1988 71) 101),(R u121 Z3143 121),Z4143⟩,⟨(R Z1098 u30 30),Z2260,Z3545,(R Z1098 u30 30)⟩,⟨(R u60 (R u28 Z1413 28) 60),(R (R Z2458 u44 44) u64 64),Z3876,(R u60 (R u28 Z1413 28) 60)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1562,Z2511,Z3943⟩,⟨Z546,Z1818,Z2833,Z4068⟩,⟨Z795,Z2061,Z3261,Z795⟩,⟨Z1177,Z2329,Z3689,Z1177⟩⟩,⟨⟨Z334,Z1589,(R u52 Z2597 52),Z3965⟩,⟨(R (R Z625 u5 5) u9 9),(R u37 Z1879 37),Z2889,Z4107⟩,⟨(R u90 (R u84 Z901 84) 90),Z2154,Z3328,(R u90 (R u84 Z901 84) 90)⟩,⟨(R u84 Z1225 84),Z2373,Z3755,(R u84 Z1225 84)⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1646,(R u60 (R u52 Z2661 52) 60),Z4006⟩,⟨Z699,(R u101 Z1934 101),(R u121 Z2937 121),Z4125⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z2217,Z3428,(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u28 Z1347 28),Z2412,Z3825,(R u28 Z1347 28)⟩⟩,⟨⟨(R u90 Z482 90),Z1729,(R u62 Z2768 62),Z4043⟩,⟨(R u71 Z746 71),Z2011,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z4149⟩,⟨Z1123,(R Z2270 u124 124),Z3586,Z1123⟩,⟨(R (R Z1471 u30 30) u61 61),Z2463,Z3880,(R (R Z1471 u30 30) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z1499 u89 89),Z2473,Z3895⟩,⟨(R Z515 u9 9),Z1752,Z2783,Z4050⟩,⟨Z771,Z2027,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4158⟩,⟨(R u7 Z1145 7),(R Z2299 u61 61),Z3632,(R u7 Z1145 7)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1569,Z2541,Z3950⟩,⟨Z583,Z1848,Z2841,Z4073⟩,⟨Z800,(R u121 Z2093 121),Z3300,Z800⟩,⟨Z1198,(R u62 Z2343 62),Z3707,Z1198⟩⟩,⟨⟨(R u71 Z362 71),Z1598,(R Z2641 u116 116),Z3972⟩,⟨Z652,(R u101 Z1892 101),(R Z2906 u116 116),Z4114⟩,⟨(R Z940 u20 20),(R Z2167 u122 122),Z3351,(R Z940 u20 20)⟩,⟨(R u57 Z1253 57),(R Z2381 u126 126),Z3760,(R u57 Z1253 57)⟩⟩,⟨⟨Z453,(R Z1655 u92 92),(R u101 Z2732 101),Z4012⟩,⟨(R u7 Z713 7),(R u101 Z1940 101),(R u121 Z3036 121),Z4134⟩,⟨Z1028,Z2222,Z3446,Z1028⟩,⟨(R (R Z1389 u89 89) u92 92),Z2424,Z3854,(R (R Z1389 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u90 Z1537 90),Z2483,Z3915⟩,⟨(R u73 Z523 73),(R (R Z1763 u66 66) u97 97),(R Z2801 u126 126),Z4056⟩,⟨Z779,Z2049,Z3245,Z779⟩,⟨(R u71 Z1165 71),(R u101 Z2311 101),Z3645,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z315 7),Z1581,(R Z2566 u58 58),Z3954⟩,⟨(R Z596 u92 92),Z1859,Z2856,Z4089⟩,⟨Z804,(R u121 (R u73 Z2106 73) 121),(R (R Z3316 u124 124) u126 126),Z804⟩,⟨(R u84 Z1213 84),(R u62 Z2349 62),Z3716,(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 Z366 71),(R u28 Z1611 28),(R Z2645 u116 116),Z3976⟩,⟨Z681,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2910 u116 116),Z4118⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2191 u44 44) u59 59),Z3386,(R (R Z969 u67 67) u81 81)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2388,Z3778,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u73 Z467 73),(R u37 (R u1 Z1672 1) 37),(R u101 Z2740 101),Z4035⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1971 7) 37),(R u121 Z3040 121),Z4140⟩,⟨(R (R Z1074 u69 69) u81 81),Z2254,Z3501,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u28 Z1400 28),Z2434,Z3873,(R u28 Z1400 28)⟩⟩⟩,⟨⟨⟨Z185,Z1553,Z2487,Z3929⟩,⟨(R u73 Z531 73),(R (R Z1813 u67 67) u97 97),Z2806,Z4060⟩,⟨Z790,Z2055,Z3258,Z790⟩,⟨(R u71 Z1172 71),(R u101 Z2320 101),Z3670,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1585,(R (R Z2591 u116 116) u122 122),Z3961⟩,⟨Z602,(R Z1869 u116 116),Z2869,Z4104⟩,⟨(R u1 Z823 1),(R (R Z2138 u44 44) u58 58),Z3323,(R u1 Z823 1)⟩,⟨(R u84 Z1220 84),Z2366,Z3733,(R u84 Z1220 84)⟩⟩,⟨⟨Z386,Z1635,(R u60 (R u52 Z2652 52) 60),Z4002⟩,⟨Z694,Z1931,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4122⟩,⟨(R u84 Z1008 84),Z2201,Z3424,(R u84 Z1008 84)⟩,⟨Z1341,Z2401,Z3822,Z1341⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z1723,(R u62 Z2758 62),Z4040⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1997 71) 101),(R u121 Z3144 121),Z4146⟩,⟨(R Z1101 u30 30),Z2262,Z3550,(R Z1101 u30 30)⟩,⟨(R u28 (R (R Z1415 u20 20) u26 26) 28),(R (R Z2460 u44 44) u64 64),Z3877,(R u28 (R (R Z1415 u20 20) u26 26) 28)⟩⟩⟩,⟨⟨⟨Z247,Z1563,(R u121 Z2516 121),Z3944⟩,⟨(R Z568 u44 44),Z1819,Z2834,Z4069⟩,⟨Z796,Z2064,Z3262,Z796⟩,⟨Z1182,Z2330,Z3691,Z1182⟩⟩,⟨⟨(R u7 Z338 7),Z1590,(R u52 Z2600 52),Z3968⟩,⟨(R u73 Z626 73),(R u37 Z1880 37),Z2894,Z4108⟩,⟨(R u84 Z903 84),Z2156,Z3331,(R u84 Z903 84)⟩,⟨(R u84 Z1226 84),(R Z2376 u126 126),Z3756,(R u84 Z1226 84)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1647,(R u60 (R u52 Z2664 52) 60),Z4008⟩,⟨Z700,(R u101 Z1936 101),(R u121 Z2939 121),Z4130⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2218,Z3433,(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R Z1367 u59 59),Z2414,Z3830,(R Z1367 u59 59)⟩⟩,⟨⟨(R u90 Z485 90),Z1732,(R u62 Z2771 62),Z4044⟩,⟨(R u71 Z748 71),Z2022,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z4152⟩,⟨Z1124,(R Z2273 u124 124),Z3589,Z1124⟩,⟨Z1477,Z2464,Z3881,Z1477⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
