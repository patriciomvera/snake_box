import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123157382692916) (lf 286725) (lf 286725)) (lf 125906229436579) (lf 6241755205) (lf 7315742821)) (node (node (lf 1302663) (lf 15436734566) (lf 1302663) (lf 1302663)) (lf 4362477615) (lf 122610110881991) (lf 16577781943)) (node (lf 47832447049751) (lf 4362510365) (lf 139103322218701) (lf 3326211)) (node (lf 10671579287) (lf 55530236715013) (lf 1876069) (lf 12214255623))) (node (node (node (lf 4630585349) (lf 139650191573046) (lf 4630585349) (lf 4630585349)) (lf 15503581351) (lf 1827023) (lf 61030076833839)) (node (node (lf 2951695242168969035784) (lf 125359358771296) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1482931) (lf 123709622395033) (lf 2056427)) (node (lf 2147688470) (lf 69823216672815) (lf 69825364451415) (lf 3326235)) (node (lf 53330676293661) (lf 8412670172895966150788) (lf 61029942616135) (lf 15301640199))) (node (node (node (lf 581639) (lf 14227767363) (lf 581639) (lf 581639)) (lf 1044936279761125512) (lf 8265082710607389065360) (lf 16040927441)) (node (lf 1466515) (lf 34638307581975) (lf 14832853147) (lf 69827176546398)) (node (lf 10671595675) (lf 17114325151) (lf 1843297) (lf 3162443)) (node (lf 106113677893777) (lf 468414498119122952) (lf 9076870068535266164902) (lf 13892780056))) (node (node (node (lf 13490069641) (lf 116561655005256) (lf 13490069641) (lf 13490069641)) (lf 1433647) (lf 50583239802948) (lf 67076786634802)) (node (lf 12147990661) (lf 12416639157) (lf 53332555702301) (lf 141304359002305)) (node (lf 14832345229) (lf 9445602264933327044768) (lf 9445746397716005126304) (lf 3318163)) (node (lf 12013838499) (lf 876635) (lf 1908937) (lf 116558702215196)))) (node (node (node (node (lf 1106053) (lf 139650057355316) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 14832738501) (lf 7315693645)) (node (node (lf 1695919) (lf 17047347326) (lf 1695919) (lf 1695919)) (lf 12953460911) (lf 9076770979996205891734) (lf 8523849851)) (node (lf 118207768879251) (lf 8389140509) (lf 121510330736797) (lf 3326217)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 468429893160960036) (lf 1597447))) (node (node (node (lf 11074084997) (lf 12885549120) (lf 11074084997) (lf 11074084997)) (lf 11879637157) (lf 53331750395921) (lf 13503584176538449985582)) (node (node (lf 10805715081) (lf 126459138850916) (lf 10805715081) (lf 10805715081)) (lf 12282388643) (lf 1008925627905540248) (lf 68727664902236)) (node (lf 10805780631) (lf 12953575599) (lf 123710025195735) (lf 3227943)) (node (lf 53330676293649) (lf 98531217785703672605851654) (lf 495453140528414790) (lf 16912449543))) (node (node (node (lf 1630343) (lf 15033172035) (lf 1630343) (lf 1630343)) (lf 7181033515) (lf 5704933395) (lf 1153052362330144976)) (node (lf 10537345171) (lf 34088551759894) (lf 14698569883) (lf 141304358953151)) (node (lf 14698143899) (lf 1581121) (lf 436900847076114464) (lf 3342667)) (node (lf 123705863905425) (lf 114912455614601) (lf 57731273498697) (lf 125354526933016))) (node (node (node (lf 112710479126669) (lf 126457259802696) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 121510330785989) (lf 2023603)) (node (lf 810733705035399300) (lf 12416639129) (lf 105180088500219139439820828) (lf 17249050849)) (node (lf 4228128799) (lf 581699) (lf 6913040483) (lf 3285391)) (node (lf 15235113123) (lf 1794253) (lf 8255299691) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 12214460470) (lf 1204359) (lf 1204359)) (lf 56628540137507) (lf 14832738445) (lf 139104127639781)) (node (node (lf 2214731789) (lf 126458065109076) (lf 2214731789) (lf 2214731789)) (lf 12953460881) (lf 119311441764553) (lf 8523833435)) (node (lf 118208171532435) (lf 1024029) (lf 9298154428528259072156) (lf 3244303)) (node (lf 18144022470681) (lf 112713432342661) (lf 125909316706469) (lf 1105999))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (lf 11879637129) (lf 123709085556937) (lf 16040911023)) (node (node (lf 14027071633) (lf 139653412798566) (lf 14027071633) (lf 14027071633)) (lf 1482805) (lf 6241869907) (lf 140754468946156)) (node (lf 119307817394327) (lf 106115691372703) (lf 123710025162911) (lf 3277119)) (node (lf 106113677910173) (lf 8486430125394151096454) (lf 495452590436827174) (lf 85772107743256))) (node (node (node (lf 9739988966106397196292) (lf 15435874371) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 128654538793122) (lf 14698586323) (lf 1153052362061512880)) (node (lf 14295474323) (lf 135801968320663) (lf 68725987057755) (lf 9445881521099734106334)) (node (lf 2214830107) (lf 106115691389105) (lf 123710025212121) (lf 3178845)) (node (lf 8264866511433774596240) (lf 8560226109437932765320) (lf 128108608659657) (lf 98966515908636))) (node (node (node (lf 647185) (lf 14228774996) (lf 647185) (lf 647185)) (lf 16040468655) (lf 14832804037) (lf 1859795)) (node (lf 1237015) (lf 12953526425) (lf 139103322218715) (lf 1157564759124213952)) (node (lf 4228112407) (lf 1630403) (lf 6913024035) (lf 3187075)) (node (lf 6778298403) (lf 1794243) (lf 15906726115) (lf 105565196386356)))) (node (node (node (node (lf 1597603) (lf 123157516910646) (lf 1597603) (lf 1597603)) (lf 11745419427) (lf 778319) (lf 139104127590605)) (node (node (lf 5435957257) (lf 125358687682646) (lf 5435957257) (lf 5435957257)) (lf 3557187603) (lf 119311441666201) (lf 2072827)) (node (lf 7895918115861830975622) (lf 35738356211743) (lf 53332690034719) (lf 3211543)) (node (lf 18143888220177) (lf 125908377247941) (lf 1044961022799544484) (lf 14362001415))) (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (lf 12416589961) (lf 15101206729) (lf 16040960233)) (node (lf 5570224147) (lf 1499191) (lf 4501428942933745877018) (lf 2089087)) (node (lf 1269787) (lf 12819292335) (lf 8265145767599913156766) (lf 3227973)) (node (lf 123708011454623) (lf 40136939708425) (lf 9076870068535266394310) (lf 10201096216))) (node (node (node (lf 110511187370117) (lf 17046683715) (lf 110511187370117) (lf 110511187370117)) (lf 303117) (lf 14698569875) (lf 1007667)) (node (lf 14295474329) (lf 9076626847213796245654) (lf 53332555767885) (lf 9445881518900173848766)) (node (lf 10537361549) (lf 869299194036617376) (lf 123709890961569) (lf 3162463)) (node (lf 3422871587) (lf 647245) (lf 15638257865) (lf 13087506460))) (node (node (node (lf 9961593105864873607174) (lf 15034081376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 51682885648454) (lf 17114783975)) (node (lf 47830836387863) (lf 137451705614490) (lf 139103053766813) (lf 3227907)) (node (lf 10805829787) (lf 46734412161093) (lf 15772475619) (lf 10469212167)) (node (lf 6778298373) (lf 1679437) (lf 15772442795) (lf 12080242740))))) (node (node (node (node (node (lf 286727) (lf 125356405981236) (lf 286727) (lf 286727)) (lf 12148056197) (lf 7315628109) (lf 8389501035)) (node (node (lf 1433735) (lf 16912449615) (lf 1433735) (lf 1433735)) (lf 4362477585) (lf 9076798002144061571270) (lf 16577650871)) (node (lf 84023517438318590189256710) (lf 8389140533) (lf 123709890863261) (lf 3350935)) (node (lf 12819095707) (lf 55531042086981) (lf 59930430971973) (lf 12214919222))) (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (lf 15503646887) (lf 1958095) (lf 69826438324271)) (node (node (lf 9731940489) (lf 126458870415456) (lf 9731940489) (lf 9731940489)) (lf 12148170915) (lf 1008925627905638600) (lf 2056411)) (node (lf 1677901832) (lf 69823216672799) (lf 69825364418591) (lf 3178785)) (node (lf 35736342700049) (lf 1630279) (lf 61029942616103) (lf 15301927012))) (node (node (node (lf 1122439) (lf 14228676692) (lf 1122439) (lf 1122439)) (lf 1044936280432230536) (lf 1728595) (lf 17248919785)) (node (lf 1728659) (lf 34088551858214) (lf 14967070931) (lf 69827176546366)) (node (lf 120407194837147) (lf 140200551833775) (lf 53332690051105) (lf 3195211)) (node (lf 123705863938193) (lf 468418346611146760) (lf 9076870067985174806694) (lf 116558433779736))) (node (node (node (lf 13490135177) (lf 117661166649416) (lf 13490135177) (lf 13490135177)) (lf 3288719399) (lf 6174711890) (lf 2056439)) (node (lf 14295474309) (lf 101717107974297) (lf 68725987057693) (lf 17249067233)) (node (lf 990879889489084556) (lf 1153027619828400288) (lf 9445746397715736690848) (lf 3342687)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 1925227) (lf 117658213859356)))) (node (node (node (node (lf 1204357) (lf 105565330604086) (lf 1204357) (lf 1204357)) (lf 1026919682161262724) (lf 15906480325) (lf 8389501005)) (node (node (lf 927837191354318982) (lf 117661971955796) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460881) (lf 9076798002144061472918) (lf 8389615723)) (node (lf 100615985504407) (lf 434205) (lf 139103053717661) (lf 3178765)) (node (lf 14966841503) (lf 97926681079912863791333380) (lf 486444291670442020) (lf 1105987))) (node (node (node (lf 13221568645) (lf 13893107776) (lf 13221568645) (lf 13221568645)) (lf 11208532105) (lf 53331750363153) (lf 16040943847)) (node (node (lf 11879456905) (lf 138553766936676) (lf 11879456905) (lf 11879456905)) (lf 12282388627) (lf 1008925627771322520) (lf 141304224768237)) (node (lf 10268893321) (lf 12953575583) (lf 140202833862875) (lf 3309863)) (node (lf 87045020344130017658339344) (lf 98531217821735768159698950) (lf 495453140528414758) (lf 16912539772))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 11745452195) (lf 6107619411) (lf 1153052362330144944)) (node (lf 12147957907) (lf 105015642841239) (lf 9224371956933029675162) (lf 141304358756543)) (node (lf 14698111123) (lf 4362592305) (lf 53332622934048) (lf 3178833)) (node (lf 123708011454617) (lf 128107668906183) (lf 7047274569) (lf 126454038577176))) (node (node (node (lf 112159850864772) (lf 138551887888456) (lf 112159850864772) (lf 112159850864772)) (lf 11879702699) (lf 14295916741) (lf 2056419)) (node (lf 954848893111255172) (lf 12953526453) (lf 105181121531399715726917660) (lf 17249050817)) (node (lf 6375612447) (lf 680003) (lf 7181475939) (lf 3309935)) (node (lf 8338730055520019054755) (lf 1925325) (lf 7449960491) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 13893025846) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 15906480269) (lf 16980484325)) (node (node (lf 5435957261) (lf 138552693194836) (lf 5435957261) (lf 5435957261)) (lf 1466419) (lf 119311441764505) (lf 17114833147)) (node (lf 118209782145171) (lf 1423205656265392156) (lf 1826911) (lf 3260687)) (node (lf 35736342749209) (lf 125908377215173) (lf 130307497435301) (lf 1695879))) (node (node (node (lf 1351813) (lf 125357211287616) (lf 1351813) (lf 1351813)) (lf 15637880999) (lf 14027432137) (lf 17114718383)) (node (node (lf 14027202705) (lf 139654889193596) (lf 14027202705) (lf 14027202705)) (lf 3557179428) (lf 8255152219) (lf 140754468946140)) (node (lf 119307280507017) (lf 140200686117047) (lf 140202833862815) (lf 3350935)) (node (lf 123705863954589) (lf 8486466157489704943750) (lf 131407143526599) (lf 98966247473176))) (node (node (node (lf 9740205138888510980100) (lf 15436636262) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 352293) (lf 14295916691) (lf 1153051262549885104)) (node (lf 14295670931) (lf 7010591510958326464662) (lf 53332555816989) (lf 9445881521099734106302)) (node (lf 6241394717) (lf 106115691389089) (lf 123710025212113) (lf 3195229)) (node (lf 8265006124671624741008) (lf 8560262138234951729288) (lf 15638257893) (lf 100066027552796))) (node (node (node (lf 385055) (lf 14362001487) (lf 385055) (lf 385055)) (lf 11745452199) (lf 990910679573217476) (lf 1859763)) (node (lf 17044108140563) (lf 16845889707) (lf 123709890977949) (lf 3162371)) (node (lf 6375596055) (lf 1728707) (lf 15504023779) (lf 3219847)) (node (lf 55528894275619) (lf 1925315) (lf 16846266603) (lf 12080144436)))) (node (node (node (node (lf 873787397950718084) (lf 125356540198966) (lf 873787397950718084) (lf 873787397950718084)) (lf 12282290339) (lf 909391) (lf 1135037413930598604)) (node (node (lf 3288604689) (lf 126458199326806) (lf 3288604689) (lf 3288604689)) (lf 3691405347) (lf 123709622493385) (lf 17114816747)) (node (lf 7896026205551489900678) (lf 69823350956087) (lf 69825498701911) (lf 3227927)) (node (lf 35736342732825) (lf 125908377182341) (lf 1062975421309026468) (lf 14362402902))) (node (node (node (lf 73735) (lf 13423370312) (lf 73735) (lf 73735)) (lf 828759099600830600) (lf 123709085524113) (lf 17248936173)) (node (lf 369322658980085779) (lf 34638307680295) (lf 14967087323) (lf 69827243663455)) (node (lf 1270031589472165906) (lf 12819292319) (lf 9371954918371161129118) (lf 3211591)) (node (lf 88521223381137) (lf 44535120437257) (lf 9076870068535266394278) (lf 13087473688))) (node (node (node (lf 13490004101) (lf 17047249022) (lf 13490004101) (lf 13490004101)) (lf 892965) (lf 8043744303020015894674) (lf 811091)) (node (lf 12147957893) (lf 9076653869361651826838) (lf 68725987057749) (lf 9408965512754617893054)) (node (lf 14832345243) (lf 1153027620231119024) (lf 9445746397716005191888) (lf 3211615)) (node (lf 3615787041520735256611) (lf 876621) (lf 15638241481) (lf 109961632350236))) (node (node (node (lf 1187975) (lf 15301640271) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 51682885648406) (lf 17114783959)) (node (lf 47832447000599) (lf 137451705548954) (lf 123709890928845) (lf 3252619)) (node (lf 10805829783) (lf 55530505183301) (lf 15504007331) (lf 10470088732)) (node (lf 55528894275589) (lf 5436448837) (lf 9224444023324234498218) (lf 13893009460))))) (node (node (node (node (node (lf 286739) (lf 126455917625396) (lf 286739) (lf 286739)) (lf 15369412773) (lf 14027432133) (lf 68726792429645)) (node (node (lf 1433759) (lf 16913129596) (lf 1433759) (lf 1433759)) (lf 12953460911) (lf 8191327264458147414166) (lf 1144050110474928310)) (node (lf 84023517546408279781031942) (lf 532509) (lf 139103322218653) (lf 3178761)) (node (lf 14966579355) (lf 46734412128261) (lf 486445941139456068) (lf 12885426183))) (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (lf 127005875298467) (lf 1712209) (lf 69826438291503)) (node (node (lf 11879456909) (lf 138553498501216) (lf 11879456909) (lf 11879456909)) (lf 12148170899) (lf 1008925627905638552) (lf 2072701)) (node (lf 17593863946248) (lf 11732696719620923834398) (lf 105784551419033653416149022) (lf 3326241)) (node (lf 53328528744465) (lf 56630687899719) (lf 61029808365639) (lf 15435874311))) (node (node (node (lf 1237127) (lf 14362001475) (lf 1237127) (lf 1237127)) (lf 1044936280432214152) (lf 5839167571) (lf 17248919729)) (node (lf 10403111059) (lf 34088551858198) (lf 16846151899) (lf 69827176415294)) (node (lf 10537361555) (lf 140200551833759) (lf 53332689952801) (lf 3244363)) (node (lf 123708011454621) (lf 114912455614661) (lf 1908841) (lf 117657945423896))) (node (node (node (lf 7379382255801213173892) (lf 123158724870216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 5704925252) (lf 2023651)) (node (lf 14295670941) (lf 12953526455) (lf 68725718556749) (lf 17249067201)) (node (lf 1302559) (lf 1597507) (lf 9445746396616225063072) (lf 3211631)) (node (lf 15235080355) (lf 1695949) (lf 7449976939) (lf 123155772080156)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 13758931085) (lf 15906726117)) (node (node (lf 1187857) (lf 123159530176596) (lf 1187857) (lf 1187857)) (lf 1581233) (lf 9076798001593970114710) (lf 8389615707)) (node (lf 118208171548823) (lf 1024053) (lf 139103053652125) (lf 3162383)) (node (lf 8191210140627843104918) (lf 117111747322053) (lf 486445941139210276) (lf 1597575))) (node (node (node (lf 1155205) (lf 116561118134336) (lf 1155205) (lf 1155205)) (lf 15637733541) (lf 12396576851988690042896) (lf 17114718443)) (node (node (lf 14026940553) (lf 139653278580836) (lf 14026940553) (lf 14026940553)) (lf 1466531) (lf 1794139) (lf 139105067180253)) (node (lf 14563877015) (lf 17114341567) (lf 123710025195679) (lf 3326247)) (node (lf 87046201075363972919820304) (lf 127008023060679) (lf 468430992672604198) (lf 17046683655))) (node (node (node (lf 40133852209157) (lf 15301640259) (lf 40133852209157) (lf 40133852209157)) (lf 15772016811) (lf 5839151123) (lf 1071986469257216176)) (node (lf 14295441555) (lf 105015642742935) (lf 1810525) (lf 140204310388959)) (node (lf 981871590655615122) (lf 4362592289) (lf 53332622835744) (lf 3211601)) (node (lf 123708011454609) (lf 8560262142083443769540) (lf 7047258185) (lf 138548666662936))) (node (node (node (lf 112160656171140) (lf 139651399532616) (lf 112160656171140) (lf 112160656171140)) (lf 11879702695) (lf 14832836821) (lf 2056403)) (node (lf 954862087250788484) (lf 106115288703129) (lf 105181121517887267174711324) (lf 141304224555201)) (node (lf 2080595991) (lf 811075) (lf 6778806307) (lf 3342703)) (node (lf 1351717) (lf 1794255) (lf 4501501009324950700074) (lf 139648446742556)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (lf 10846928735012479320070) (lf 663631) (lf 15906676941)) (node (node (lf 2214731785) (lf 139652204838996) (lf 2214731785) (lf 2214731785)) (lf 3691421747) (lf 123709622509769) (lf 16980599019)) (node (lf 118209782210711) (lf 1564735) (lf 53332690034775) (lf 3293455)) (node (lf 53328528793625) (lf 117111478853765) (lf 1062977070778040516) (lf 14227767303))) (node (node (node (lf 1613957) (lf 126456722931776) (lf 1613957) (lf 1613957)) (lf 11879620745) (lf 15101206733) (lf 140203773485287)) (node (lf 7674638256168252833928) (lf 12416622771) (lf 6376087635) (lf 139105000063196)) (node (lf 10805780617) (lf 140200686117039) (lf 140202699612375) (lf 3178821)) (node (lf 106113677910169) (lf 1646665) (lf 135805726941383) (lf 100065759117336))) (node (node (node (lf 9731907717) (lf 16912449603) (lf 9731907717) (lf 9731907717)) (lf 401445) (lf 14698602707) (lf 1007715)) (node (lf 10537345157) (lf 9076653869361651925158) (lf 68725718605909) (lf 9445881521099733975230)) (node (lf 414348759850500108) (lf 141300197744825) (lf 123710025212065) (lf 3244381)) (node (lf 1335331) (lf 8560262142083443769480) (lf 15638257865) (lf 105563585773596))) (node (node (node (lf 647199) (lf 14362992726) (lf 647199) (lf 647199)) (lf 12819226795) (lf 1761367) (lf 1728691)) (node (lf 30238247673875) (lf 104465551409306) (lf 139103053766869) (lf 3187075)) (node (lf 6375858207) (lf 1859779) (lf 15772459235) (lf 10200743943)) (node (lf 3557072901) (lf 1925339) (lf 15906726059) (lf 13087703092)))) (node (node (node (node (lf 872488965) (lf 126456051843126) (lf 872488965) (lf 872488965)) (lf 15503515811) (lf 1712335) (lf 1957999)) (node (node (lf 5436088337) (lf 138552827412566) (lf 5436088337) (lf 5436088337)) (lf 3691405331) (lf 123709622493337) (lf 17114816731)) (node (lf 1253401) (lf 69823350956079) (lf 53332690001951) (lf 3277079)) (node (lf 53328528777241) (lf 7822338331541218279556) (lf 1062977070777794724) (lf 15033171975))) (node (node (node (lf 188423) (lf 1597519) (lf 188423) (lf 188423)) (lf 1044936280432230564) (lf 14027399313) (lf 16040960209)) (node (lf 1237139) (lf 34638307680279) (lf 14832853203) (lf 69827243663423)) (node (lf 1270064574955225115) (lf 17114325175) (lf 9371954918370892693662) (lf 3227975)) (node (lf 106113677893785) (lf 468418346611163204) (lf 8781695141208057757862) (lf 109961363914776))) (node (node (node (lf 10268844169) (lf 13422420040) (lf 10268844169) (lf 10268844169)) (lf 892941) (lf 1744981) (lf 811059)) (node (lf 14295441541) (lf 9076653868811560468630) (lf 53332555767837) (lf 17249067261)) (node (lf 121506572230797) (lf 1153027620231119008) (lf 8302034753247350751392) (lf 3244383)) (node (lf 11208532131) (lf 745551) (lf 1908965) (lf 10469629980))) (node (node (node (lf 1302673) (lf 15302516836) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 47834259308566) (lf 17114783927)) (node (lf 30238650327059) (lf 137450900242586) (lf 139103322218709) (lf 3260675)) (node (lf 12819112095) (lf 55531042054213) (lf 15772442787) (lf 12080021511)) (node (lf 12148056227) (lf 6241787981) (lf 1941613) (lf 116560312827956))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138550545711156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369281669) (lf 15906513101) (lf 8389501029)) (node (node (lf 1695903) (lf 17046683727) (lf 1695903) (lf 1695903)) (lf 1450159) (lf 9076798002144061571222) (lf 2056315)) (node (lf 100615582834835) (lf 1024065) (lf 139103053717709) (lf 3211529)) (node (lf 12819095703) (lf 55531042021381) (lf 486445941139456036) (lf 12886007872))) (node (node (node (lf 1122437) (lf 109964048269376) (lf 1122437) (lf 1122437)) (lf 8486322024707295297670) (lf 53331750395977) (lf 13503516619794991923246)) (node (node (lf 14026940557) (lf 139653010145376) (lf 14026940557) (lf 14026940557)) (lf 1499315) (lf 977398781112287384) (lf 8389501021)) (node (lf 2147688456) (lf 12953575607) (lf 105785658223678075989245982) (lf 3211559)) (node (lf 53330676293657) (lf 98530627489893313900199942) (lf 61029808136231) (lf 15436144742))) (node (node (node (lf 1368199) (lf 14362894422) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 6107603027) (lf 15906513073)) (node (lf 14161240211) (lf 30239925518358) (lf 14967070875) (lf 69826371108926)) (node (lf 14698127515) (lf 9371810785588483047582) (lf 53332622934096) (lf 3260747)) (node (lf 106113677861009) (lf 110514274869385) (lf 7047274597) (lf 123155503644696))) (node (node (node (lf 9887797112474236461060) (lf 125357748158536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468967) (lf 6174711876) (lf 2023635)) (node (lf 14295670917) (lf 106115288719513) (lf 68725718556701) (lf 141304358772929)) (node (lf 2214846487) (lf 565315) (lf 1859683) (lf 3244399)) (node (lf 12013887651) (lf 1679555) (lf 7449960547) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 109963377180726) (lf 1597573) (lf 1597573)) (lf 30239724199971) (lf 15906611405) (lf 16980484331)) (node (node (lf 1140957193) (lf 125358553464916) (lf 1140957193) (lf 1140957193)) (lf 1450129) (lf 123709622509781) (lf 8523833451)) (node (lf 118209782161559) (lf 8389042205) (lf 8265136760400524181660) (lf 3211535)) (node (lf 1318945) (lf 125907840344261) (lf 130307497681093) (lf 13422878792))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (lf 12416589991) (lf 12396644407632502292496) (lf 17114718439)) (node (node (lf 11879587985) (lf 138553901154406) (lf 11879587985) (lf 11879587985)) (lf 1466515) (lf 6376104027) (lf 1153060609606910172)) (node (lf 88520954929289) (lf 106115691372719) (lf 140202833862871) (lf 3277117)) (node (lf 88521357631641) (lf 7896134315035445444742) (lf 495453140528185382) (lf 17046757502))) (node (node (node (lf 40133852274697) (lf 15302418532) (lf 40133852274697) (lf 40133852274697)) (lf 15771984035) (lf 14430150867) (lf 1153052362329948336)) (node (lf 12147990675) (lf 135802505322663) (lf 53332555817045) (lf 140203773386943)) (node (lf 1286173) (lf 35738289045536) (lf 53332488618016) (lf 3342673)) (node (lf 7084274890716363292816) (lf 7969930299079227113608) (lf 15638257893) (lf 139648178307096))) (node (node (node (lf 253969) (lf 14227767375) (lf 253969) (lf 253969)) (lf 12819243183) (lf 14564368581) (lf 2056371)) (node (lf 954862087519223940) (lf 12416622745) (lf 123709890978005) (lf 17248821441)) (node (lf 6375596059) (lf 1614019) (lf 7181492323) (lf 3252619)) (node (lf 3557072931) (lf 1925327) (lf 16040960235) (lf 100067638165556)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 10847144907794593103878) (lf 647239) (lf 16980484301)) (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (lf 3557187619) (lf 123709622509721) (lf 16980599003)) (node (lf 6715326495144419672198) (lf 35738356211759) (lf 69825498701915) (lf 3326223)) (node (lf 53330676293663) (lf 125907571875973) (lf 1062977070778040484) (lf 14228185172))) (node (node (node (lf 13221798021) (lf 138551351017536) (lf 13221798021) (lf 13221798021)) (lf 15637815461) (lf 14027432081) (lf 9372022478413690945710)) (node (lf 3422740499) (lf 101167217918116) (lf 8255168603) (lf 140754468831452)) (node (lf 7969822190145161576584) (lf 140200686117023) (lf 122610245099679) (lf 3195205)) (node (lf 123705863954585) (lf 44535120453701) (lf 131407143297191) (lf 105563317338136))) (node (node (node (lf 10268778629) (lf 16913031292) (lf 10268778629) (lf 10268778629)) (lf 892977) (lf 14430134419) (lf 1007699)) (node (lf 12147990681) (lf 9076653869361651925142) (lf 51133398294557) (lf 9445881521099197104318)) (node (lf 10805813403) (lf 141300197744817) (lf 123709890961617) (lf 3277149)) (node (lf 2617548835) (lf 8560262142083443753096) (lf 1908967) (lf 10469531676))) (node (node (node (lf 647215) (lf 15033172047) (lf 647215) (lf 647215)) (lf 16040452267) (lf 47834326425623) (lf 1126035161941164210)) (node (lf 30238650343447) (lf 137451705614506) (lf 121510733455517) (lf 3195139)) (node (lf 3468267126628559306774) (lf 1613893) (lf 15369789603) (lf 10201653272)) (node (lf 6778429477) (lf 1053962173398220994) (lf 16040943787) (lf 109963242962996)))) (node (node (node (node (lf 2483101701) (lf 138550679928886) (lf 2483101701) (lf 2483101701)) (lf 12282355879) (lf 1695943) (lf 69826438324327)) (node (node (lf 5436219409) (lf 139652339056726) (lf 5436219409) (lf 5436219409)) (lf 12282405043) (lf 119311307448473) (lf 2089211)) (node (lf 18143619768329) (lf 69823350956063) (lf 69825498701855) (lf 3277083)) (node (lf 53328528777233) (lf 8412634141899923931268) (lf 1892455) (lf 15033491552))) (node (node (node (lf 319495) (lf 1695939) (lf 319495) (lf 319495)) (lf 1044931881714614408) (lf 15101206673) (lf 16040960177)) (node (lf 1269907) (lf 30239992635415) (lf 16846135515) (lf 69826438225983)) (node (lf 1270064574820999186) (lf 17114325167) (lf 9371950412022486253726) (lf 3342663)) (node (lf 123705863938201) (lf 360328107062231048) (lf 9076843046387410583718) (lf 10201194520))) (node (node (node (lf 110511187435657) (lf 13893173320) (lf 110511187435657) (lf 110511187435657)) (lf 486415150853947404) (lf 51132995625029) (lf 679987)) (node (lf 14295670937) (lf 106115288719541) (lf 68725987057741) (lf 141304359002337)) (node (lf 10805813389) (lf 1153027620231053472) (lf 9445746397716005191840) (lf 3277151)) (node (lf 11476967587) (lf 876623) (lf 15638241481) (lf 13892812828))) (node (node (node (lf 1433745) (lf 15435874383) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 51682885550102) (lf 16577781975)) (node (lf 47832446984211) (lf 532533) (lf 123709890928797) (lf 3285391)) (node (lf 14966595743) (lf 46734143692805) (lf 8634112179769926238370) (lf 12080701492)) (node (lf 15369281699) (lf 7315529805) (lf 68726792478821) (lf 117659824472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x32c06d81fd0035 0x11ca45ac669056e 0x13842a748b78726 0x11ec32f82c489c3) (w 0x40428e83191173 0x13e428683f69177 0x22fe07d847c917b 0x9441f9c3f30035)) (q (w 0xdf423048c183be 0x175c11182429187 0x7f4101801a918b 0x70c0d9808a918f) (w 0x232e358886a9193 0x209a466c3410115 0x1c0c38048cf865a 0xa3c3284701800e))) (q (q (w 0x77411348d1887e 0x233a469c243048a 0x235e36b88d5860e 0x232a46cc1c706c5) (w 0x1dbc3a248cb91ae 0x236e00383e30df2 0x13c435948dd8706 0x232c307861707ee)) (q (w 0x235c435885f1076 0x11cc06f84a89197 0x133423148df89ea 0x218422286b311c3) (w 0x7dc1bb87f711be 0xfdc2b485870b0a 0x184c307861710ce 0x218c42f883b0bfa)))) (q (q (q (w 0x19ec33388cb0d62 0x21ac368867910d2 0x13f422048cb91ae 0x81c202828f073a) (w 0x1654357864b0c92 0x171c43386130b2e 0x235c43588cb0b8a 0x1b44332867910d2)) (q (w 0xfda465c85f1076 0xaca46bc4f10a02 0x184c35848df852a 0x18bc43485c710ce) (w 0x7dc43348e39196 0xa5415986b10c26 0x1c37d86f891cb 0x1bdc3b9870e8df3))) (q (q (w 0x194a37dc00700f2 0x17741478245015a 0x1f6c18288ce91cf 0x18b442f883b117a) (w 0x116622c8676917b 0x232c36a88bd0d65 0x1ef407d8122917b 0x8f411f82ef0096)) (q (w 0x16ac2c3820d03da 0xbac1ad48cf8ad2 0x18e4467886291d3 0x17f430988670c7e) (w 0x1fda467c61d0d62 0x19f440788cf11ca 0x21a447188bd0cf6 0x158245ec8cb0c5e))))) (q (q (q (q (w 0x13ec1fb48cf887e 0x181c2c348e389de 0x19f419e86d491cb 0xa3c02e824291d7) (w 0x23be1bb846491db 0xa34045805d11a5 0x22a469c2f1066e 0x1fda478c1b9039a)) (q (w 0x23ce45e886b061a 0x22a47ac4e30a95 0x177443348f7838e 0x1e4381871691f3) (w 0x219c2b488e48e07 0x21a411d81ed040a 0x15a447c82448e2f 0x83411385ab03fa))) (q (q (w 0x2396434878f0e2e 0x23e62d5865d058d 0x1ef447dc0fb0241 0x63c05488e505de) (w 0x129a47ec28f101e 0x233c21f856311c6 0x3ec09081a710ca 0x218c42f883b023a)) (q (w 0x17417788e491c7 0x238c3de48e5851e 0x23a441388fd11ca 0x238e4078863051e) (w 0x66c3ed814105f1 0x1dc438248e58242 0x23a603c80530e1a 0x1c5c0c7804b0249)))) (q (q (q (w 0x209c14682eb06c2 0x3ec47c820d11ca 0x6d41b0471790d2 0x139c23148e5851a) (w 0xbbc45a48f9888a 0x238c04587170f7a 0x19a43c7885f1076 0x1b5433d880f10c6)) (q (w 0x18b4319861d11aa 0x21ac465862f11d6 0x234a38bc8f3117a 0x23dc1b0480f8666) (w 0xa34178880f11ca 0x203e2e2878f10be 0x1fda45ac1c90115 0x22f443582ef0606))) (q (q (w 0x18bc38b880f104e 0xada469c8cb0c66 0x238e10288d58542 0x209c46983030fee) (w 0x22f44358633101e 0x18bc43485c710ce 0x120a38bc7171196 0x142c35a480f889e)) (q (w 0x232e2278486917b 0x45a469c51b0a95 0x19da472c181018a 0x6842a548eb8d32) (w 0x113c24448f389ba 0x23f634986b091ef 0x46247fc50b0d65 0x240616a82d9030e)))))) (q (q (q (q (q (w 0xf8c38787730e85 0x6140a6490380f2 0x241e1468650920b 0x177c17782050481) (w 0x242e37685649213 0x231a486c6df1061 0x6a463c83b0f1e 0x21c4045490f819a)) (q (w 0x19c423949118f2e 0x15a42e385889227 0x210e421801a922b 0x245e17782f10fe1) (w 0x121a48cc4dd08cd 0x1bbc329491b8cf6 0x1114232491d8872 0x243e2bb890e923f))) (q (q (w 0xf541e984050741 0x248e15182b69243 0xbe2492c2ef056d 0x7f415b4927865a) (w 0x90c0ee820a9253 0xa14045492b848a 0xa1410f8242925b 0x24c619782d2925f)) (q (w 0x9bc499c17d0115 0x86c15482d2926b 0xb6e33482da926f 0x24c610f8931065e) (w 0xada49cc32b0115 0xa54161493b853e 0xdbc1b883d2927b 0x1b4a4a0c01b127f)))) (q (q (q (w 0xbe24a1c3330cfa 0x86411d49458d32 0x86c15482d8928f 0x252e1c985989293) (w 0xd6a4a6c9151065 0xbe24a7c36302fa 0x254e16b89518cc6 0x25561d6867f0911)) (q (w 0x1b4a4abc5e10fed 0x1a4c35749598c5e 0x2576111824092b7 0x257e20584090d5d) (w 0x16524b0c6130b2d 0x7fc12049638ae6 0x259e13a808a92cb 0x22a4b4c2870485))) (q (q (w 0xc9c16b496b843e 0x90c0ee824492db 0xcd419b808a92df 0x10e4250856492e3) (w 0xfda0dfc505037e 0x25d634a89738d2e 0x25de10f833905a5 0x259a4bcc33d05ad)) (q (w 0x259e17c82fd02fa 0x146c362497b82f2 0x24e6194893892fb 0x254a4bfc5e10485) (w 0x254e15381410676 0x22ca4c0c34705f1 0xbe44c1c6990d3e 0x1b524c2c3150636))))) (q (q (q (q (w 0x1b7c4c3c52f0cf6 0x262e14683589313 0xcfc466498d9272 0x263e33e82d6919b) (w 0x16fa4c8c3071149 0xf8a4c9c3ad0cfe 0x15dc2cb49958e86 0x26661d6848c932f)) (q (w 0xb5a4cdc6e111f9 0xe4c2ca499d8d06 0x268613c8242933f 0x268e0a0833b05f1) (w 0xef24d2c6590d89 0x11ea4d3c3c10132 0x131c29d49a9888a 0x179c2c249ab830a))) (q (q (w 0x2541a749ad8bca 0x185c4b949af812e 0x25ce35b86b30c1e 0x26c61d985d9075d) (w 0x161a4d9c7730ded 0x1d041f149b58ad2 0x9c404546f58dea 0x10f40454271815e)) (q (w 0x26de17883608e83 0x194a496c2911259 0x1a4c4ac49b98bc2 0x26ee33586d292b3) (w 0x16602c839507a5 0x18344dec5750b29 0x2706143808a937f 0x120a4e1c45108e5)))) (q (q (q (w 0x16e24e2c52908aa 0x19224e3c62b0af2 0x272e31689c98c1e 0x121a4e6c32d0da5) (w 0xe6c2cc49cf821a 0x17442cc49d1840e 0x22a4e9c5730726 0x275e0bf89d5815e)) (q (w 0x1cc24ecc2070481 0x26da398c7130ed2 0x5324dbc1c70516 0x277605f89db8982) (w 0x277e153832705f1 0x25cc358840912e9 0xf401f82c692e7 0x27862e9823c92eb))) (q (q (w 0x19fc1d685d10b7d 0x43c16c49e38ae6 0x22d60db88b493cb 0x1664205802b0739) (w 0x274410382410b2e 0x27a6078812093cf 0x1aba4f5c3970b31 0x235e335857511ae)) (q (w 0x1bfe1f186ff0e8d 0x1ba445347478eae 0x27be10d82d493db 0x194a4f8c12f0475) (w 0xba416b49f3851a 0x174c2cb49f5821e 0x27e61bb846693ef 0x247a4fdc37d08cd))))))) (q (q (q (q (q (q (w 0x196c23249fd86fa 0x13744fd49ff8b12 0x280e0d381209403 0x1222502c5430241) (w 0x15a42c24a07821e 0x282e22284609413 0xb623a2c74507c5 0xbac15b4a0d8226)) (q (w 0x118a508c205141f 0x88c16a4a13888a 0x285e17082b6942b 0x1e250cc5690b51) (w 0x6742a7470f8e1e 0x28761d285ac9437 0x240250fc0fb0589 0x197c23149018436))) (q (q (w 0x166a511c2b31443 0x119c35483770bfa 0x28261be8a08944b 0x289e07b80f50df5) (w 0x2894514c65708c5 0x28ae26d8462944b 0x15c62b7857111b5 0xada516c06307a5)) (q (w 0xdf42324a2f8cd2 0x28ce33182d49463 0x24ca51ac5f70c99 0x24ce16c82d704f2) (w 0xb1a51bc4f50995 0x17f435a4a39852a 0x28f62f786509477 0x14ea3a4c74907c5)))) (q (q (q (w 0x28fe244848b08aa 0x1aba498c2e51261 0x290e3318a418c2e 0x291633c862f0b71) (w 0x90a523c0f50245 0x1dbc39c4a4980c6 0x1dc437980068e73 0x292e34486c48de7)) (q (w 0x2936225851508f1 0x293e14780610485 0x165a528c1ed11bd 0x17dc1284a53840e) (w 0x3c4289848694ab 0x2966146836094af 0x276252dc5731489 0x176c2ca49d980b6))) (q (q (w 0x297e222847c94bb 0x1942530c65708c1 0x165a531c423083a 0x1774532c60d0aea) (w 0x29a6178836294cf 0x1b5e36c86630dad 0x11f236cc05d0169 0x29b62228a6b874a)) (q (w 0x4da537c28b06c5 0x284c4174a71821e 0xd0c1a2808a94e7 0xdbc1b883cc94eb) (w 0x29e633686d094ef 0x29ee198832f0115 0x120a53ec0f108f5 0x3ba53fc4bd0976))))) (q (q (q (q (w 0x17bc1fb4a818066 0x2a0e3288653081e 0x25aa542c21f05a9 0x25ae16b82d50216) (w 0x1aa2543c61d0ca1 0x18cc36b4a899452 0x15540e688f112e2 0x2a360a785109517)) (q (w 0x1942547c18f06bd 0xd7a548c5d50c5e 0xc541af4a93865a 0xe861b783a0952b) (w 0x24e253bca771505 0x2a0e18a8a4b0f5e 0x2a5e25f84c105f1 0xbd617d866f05e9))) (q (q (w 0xbee31789bb1489 0x1c4a4ddc1ed1445 0x1cc403c47138ed2 0xeb42454325864a) (w 0x199c24547318cfe 0x1dc43914485890a 0x1e40d5848b8e1a 0x1e6c28984848e47)) (q (w 0x151c1db84789533 0x122e24580789537 0x19a41568a550da5 0x24b40a082f505f2) (w 0x1a7c19682890dca 0x2a7e2ee8652953b 0x2a4a550c66905ed 0x2a843694a93953a)))) (q (q (q (w 0x2a7635085ef0bea 0xa9c022804705a5 0x12fc25d86d49543 0x2a9633786d49547) (w 0x456341811505ad 0x2a9e19382e506b5 0x1b2554c2e706b1 0x2aae36c8411005a)) (q (w 0x189c3a187730ec9 0xddc23043e387c6 0x2ab635082f68e87 0x14bc21c84950ab5) (w 0x2ac608982d6955f 0x161a559c6890d51 0x19ac2dd4ab58cba 0x2be0578934956f))) (q (q (w 0x1aa249ac37d0779 0x2aee3448ab989b6 0x8ea55ec5fd1571 0x1bdc0034abf80aa) (w 0x1c4d987188def 0x1c4e38980789367 0x28b2560c6ef0fc9 0x3ec23d4a2d875a)) (q (w 0x16e2562c4451587 0x157a563c67f075a 0x15a42d54ac98a5e 0xccc37283609597) (w 0x239602288e4959b 0x27724d5c4211355 0x9dc52a49dd82b6 0xec61b883b084ef)))))) (q (q (q (q (q (w 0xeba31bc4230c6d 0xdc41d943af86e2 0x14f6210853c8767 0x14fa29cc4210a71) (w 0xdd42bf453f8842 0xe7e1b7839e8aff 0x14ea22dc37308b5 0x11c113453b8842)) (q (w 0x46e022811a844f 0x46208bc045022d 0x10742204119808a 0x19602180648883) (w 0x275a1cec36f0739 0x108c13849d78842 0x40e01e810284e3 0x10ba082c03d0209))) (q (q (w 0x1041d3442f882a 0xea602083a8874f 0x1421d5c0410755 0xec02940518076) (w 0xe261b3838880a7 0x149a292c4190a49 0x106c31345278832 0xe2e1b3838a8c4f)) (q (w 0x18a2216c4150859 0xfc10b46298836 0x85601f8214842f 0x24ba484c0631211) (w 0xa9c4bb492f85ca 0x26c61b889b092ef 0x272a52ac5c71369 0x127c02c49cb8dba)))) (q (q (q (w 0x28de2288a3680b3 0x235a527c5e1149d 0xec47448d786ea 0x248649f892091d3) (w 0x25ea487c375121d 0xdbc4b9493f810e 0x15c61b6857092e7 0x2a2a1f1c41b07c5)) (q (w 0x3c4f3497b8dde 0x289e01e8a2693cf 0x25aa53bca6314ed 0x1bf4003496b85d2) (w 0x1bf63888078800f 0x1e2386c70d00f1 0x1dc43ac40798e2a 0x1c363b8870c8e23))) (q (q (w 0x1d4a38ac7730e6d 0x1dcc37b47378ee6 0x1d4e3b989948def 0x1c6a39ec76f0e79) (w 0x1dbc394471b8ede 0x1e3b480068e53 0x1c2203cc76100f1 0x1ccc39047098e66)) (q (w 0x1c9639987248e43 0x6a396c7330e59 0xdbc00d437586ea 0xf9e1f3801a86df) (w 0x6a1b9c3730035 0xdc400d436586ca 0xfc61f8801a86e3 0x6a399c7890035))))) (q (q (q (q (w 0x20fc00d4759907a 0x1da641d801a8ec3 0x6a3b7c85b0035 0x1f6400d4771909e) (w 0x1e26429801a8ee7 0x6a3ecc8470035 0x209400d47f58fea 0x2036406801a904b)) (q (w 0x6a3ddc7bb0035 0x212c00d483b90ae 0x5e00b83f68037 0xfda007c00f07ed) (w 0x1e341fb40198032 0xe9e1b483a687ef 0xeaa1d4c3690751 0x105c1d343ab86d2))) (q (q (w 0xea620b83a8874f 0x1d821d5c4170755 0x107c1d847618f26 0xebe20f83ae8763) (w 0xd921d9c41f0765 0x1241b843658f16 0x1cce01c873286e3 0xfda3acc7910eb1)) (q (w 0x107c4d843f78f26 0x1e4e34b8a368f1b 0x1dba3b4c78f0ed1 0x1e8c3b8476f8f5e) (w 0x1dce3bd87728ee3 0x1f623bdc7a70f11 0x1e5c42147898f36 0x1f663bf87f48f2f)))) (q (q (q (w 0x20323fac7871049 0x1ddc3dd480d8f06 0x20963d5883a8f77 0x24fa00dc79f0035) (w 0x1b94549483b8102 0x20fe00b8796907b 0x1702421c14b07e1 0xb122dec5bd0cca)) (q (w 0xab417e4847852a 0x22c0a082f49097 0x19a44a8484f9272 0x215e34f892690a7) (w 0xbe242dc69f05ed 0x1be2493c6a31086 0x2d249fc2970532 0xfc24a8c05f087a))) (q (q (w 0x19da4cac2af055a 0x19fc1d849b18aea 0x132a51bc485090e 0x1d6437d4a8b8d46) (w 0x1c0c3b1436586ca 0x10fc37185648df7 0x19e431a85b89527 0x165c205839c8c6b)) (q (w 0xdfc2334acf8b32 0x20fe00c883e86ff 0x2b4600c80170ee5 0x2b4e00c80170f75) (w 0x209256ac6710905 0x1dac3134ad78546 0x3c3fa4ad980f2 0x1f6256dc019002e)))))))) (q (q (q (q (q (q (q (w 0x2b7600c8017001e 0x1acc30786170d2e 0x118a56fc7fb0d6e 0x5c3b84ae18892) (w 0x112407a80ba95c7 0x145c28f89028177 0x2b9e1be89fe95cb 0xea2574c5690b59)) (q (w 0x2b92575c6fd0e7a 0x1d22576c42b084e 0x27aa577c4cf09b2 0x13742314af18412) (w 0x3c00b880c95e7 0x1f9257ac8130032 0x46257bc1a70336 0xb5416c8187017a))) (q (q (w 0x2b763fd8adc95f3 0x1bf257dc6190c22 0x48a57ec31d063e 0x194a57fc03d0076) (w 0x3c5684b01886a 0x2c0e2228af295a3 0x226a56dc82b15b5 0x3c41f4b059606)) (q (w 0x1a5430886b4907f 0xe3c2e88594960f 0x29761c78a5c9613 0x2c2e22384cf08c5) (w 0x1532586c00d01d9 0xe1c37b4b0f885a 0xdb43304b1188ca 0x10643604b1386d6)))) (q (q (q (w 0x122c0d64b158836 0x5a40b586c48917 0x1194200838a962f 0x1cd437b844908c6) (w 0x41258cc70d0e1e 0x111422489b39366 0x133c28b84b89637 0x12bc2314b1d888e)) (q (w 0x5cc0904b1f888e 0x1d6c2924b218326 0x1bac36e88389647 0x2c9e3748876964b) (w 0x2ca61b5836708c9 0x118a595cb1f0a49 0x10042754b2d82a6 0x1494222891f08c6))) (q (q (w 0x1c3438987510ebe 0x1d5c2754751963e 0x100423244eb8dfe 0x10642a64b2f88c6) (w 0xdd433b4b31882a 0xfec2334b3386e6 0x1b744f64b3587fa 0x2436486883893db)) (q (w 0x2cde37086ed114d 0xee01e803b0249 0x1eea59cc4cf0a95 0x13aa59dc0cf01c2) (w 0x2c7c23184eb965e 0x1a5434b8ad2967b 0x68c0934ad38f82 0x2d060cd8120967f))))) (q (q (q (q (w 0xada0b8c1710241 0x1c3a5a1c29f05be 0x5da5a2c3230642 0x289c387851f032a) (w 0x3c416b4b47968a 0x1a5434b8adc9693 0x2d3630987e69697 0x200a5a7c4390ac1)) (q (w 0x3c5714b518c26 0x2b8e43e86170032 0x2b6a5a9c4350ac1 0x184c5714b558c2e) (w 0x1a5434b8ada95c7 0x2d6630986ae96af 0x1a543e0800f15a5 0x21c441f4ad38d2e))) (q (q (w 0x2d6e28986c4907f 0x6400780171049 0x3cc0904b5d910a 0x2cfe4d78b3e81e7) (w 0x19da4ccc67f1331 0x1e844814b5f88aa 0x165a5b0c87b109a 0x166a5b1c5730ba2)) (q (w 0x1a9e2fe86a713f2 0x11823c0c9750f01 0x151a4bac36b06ce 0x6a5b2c4150832) (w 0x2d9e3f280cf01c2 0x13a24c7c333131d 0x188c36147478e8e 0x15ec11285ba96d3)))) (q (q (q (w 0x3dc0904b6b8d02 0x1a6c3684b6d962e 0x196c2d64b6f8c5a 0x2dce224866096e3) (w 0x2dd607080cf0f2d 0x59e0b381730a95 0x19825bbc5131495 0x11242324b79853a)) (q (w 0x1fa4067877a96f7 0x2dfe30e86c096fb 0x25525c0c5e70cc1 0x20325c1c11308ae) (w 0x2df25c2c7d301c2 0x11825bec7e901c2 0x1b025c3c5850cb6 0x18742d44b898a36))) (q (q (w 0x2e3618d86c49717 0x1c1a5c7c52f101d 0x1bda38ac3890e2a 0xdba5c8c29b053a) (w 0x236a5c9c2a90556 0xb625cac44b089a 0x1b0a5cbc29f05c6 0xd41cf4b998cb2)) (q (w 0xf5a5cdc473073f 0x5ec08b4b9d8872 0x48452b854a973f 0x2e8639e874494af) (w 0xa9c4b64ba3874e 0x2e9601980ea92db 0x2e9e14a831b0589 0x9424e0c28f1381)))))) (q (q (q (q (q (w 0x51417c4ba983c6 0x7ec1594bab855e 0x2ea61398ba883f7 0x2d625d6c5dd12c1) (w 0x15cc2df4baf8d32 0x2e2e5c586d09763 0x1ac44b9866b0b29 0x6740904bb38c26)) (q (w 0xa8c1708900976b 0x2ede34a86b09203 0x151a537c1c114dd 0x13d43594bb98a36) (w 0xe942d44bbb8d2e 0x2efe1d1847e977b 0x2f0623d865712f9 0x3ec50f865f08f5))) (q (q (w 0x2f162bc86769787 0x8ea5e3c65b0b51 0x240a5e4c04b04fe 0x113c2394bcb8d22) (w 0x2f3e4d282c2979b 0x2f2a5e8c44508f1 0x1c2c0334bcb8d1e 0x62c08a40678e1a)) (q (w 0x12142448a3f0cea 0x62405e81168e17 0x165a5e9c4890906 0x1ad25eac6b50cd6) (w 0xb5a5ebc6b30c86 0x19543544aa5954a 0x2f6e10685ae97b3 0x9025eec19d11e9)))) (q (q (q (w 0x28aa5efc0270066 0xc7c4814be1888a 0x2a925f2c31d17c7 0x2e2a552c17b02fe) (w 0x63c1ac4b8b8a26 0x3ec5364be7862a 0x2fae32f847c97d3 0x11fa5f6c189022d)) (q (w 0x1841e84bef874a 0x2fce2f0865097e3 0x2fd604c80950a99 0x19e4368818b0da5) (w 0x1b8c3684bf78c5e 0x173c52d4bf98a5e 0xd6c552827094b7 0x9c6199867d06ba))) (q (q (w 0x1d065488bf70e81 0xf42552c1b10115 0x15e42dd4bfb8456 0xbac11e4bfd8c56) (w 0x15e45634bff851a 0x7045524c018c56 0x300e30b86b4954b 0x173c4b14c058a1a)) (q (w 0x1a4c36e86b2980f 0x1b7433c89589813 0x30362eb8a449817 0x303e174810b026d) (w 0xe224aec2e912b9 0x1d02379c6f30e6a 0x19e44ac892d066a 0x1ada3a0c69317ee))))) (q (q (q (q (w 0x124c47b4959899a 0x152a608c10f0d06 0x1612269c4d30a2e 0xd6a609c4650cb6) (w 0x3a260ac6e50666 0x248a60bc017001e 0x29e424649238402 0x107c21084230cf6)) (q (w 0x1a7433d8b5e8843 0x1a643518b5c94f3 0x195c5ad84ca96bf 0x136c5124c198886) (w 0x17641d685c0944b 0x5e44ea45c18cfe 0x306e375890693ab 0x146c2d486550d81))) (q (q (w 0xb6c1694c1d874a 0xb6e3ef8ad085a7 0x16fa3efc2a105f1 0x15cc10381ff06e2) (w 0x28361558a0c95a3 0x307e1878301106d 0x2ae11e80ab0481 0xe82610c2a906e1)) (q (w 0x9c09b402b8056 0xaa411282d89847 0x309e0c08118984b 0x25cc358866b0b35) (w 0x18412249738c26 0x30ae03182449853 0x1b12616c5ef0c6d 0x30be5a2870f0a3e)))) (q (q (q (w 0x30c619a86330da5 0x1f52619c32706b5 0x94261ac311019e 0x34c1b74c3784ea) (w 0xeb41e94c3988e6 0x30f620583a09877 0x258261fc4cd0d65 0x1a643ef4961840a)) (q (w 0x310618a86c48fbf 0x310e3b880cf0fcd 0x1dba494c2a31251 0x34c622c1fd0406) (w 0x31262058652988f 0x16c625c2070489 0xc7431286c2989b 0x3160628c26989f))) (q (q (w 0x309e02d839707a1 0x11f2628c43d07a1 0xaa44f74b7196e2 0x8f4014824293df) (w 0x11402382d898a7 0x7f4101837298ab 0xd6c19a8aa498af 0x3846214c5986c6)) (q (w 0x1a243604c438fce 0x317601a839c98b7 0x317e16c818705a9 0x146c4be865708f1) (w 0xdec1c088da98c3 0x28762b48a1c98c7 0x10ac2a64c658b92 0x10ac0d4854e98cf))))))) (q (q (q (q (q (q (w 0x115c089848c98d3 0x2ba62e48ae898d7 0x31b62bd821d0b75 0x16641368573044d) (w 0x9c5ef8035048a 0xa145524c6f801a 0x31ce1ad835d18e3 0x91263ac0d10fa1)) (q (w 0x120a02ac28b00aa 0x2f41ba4c778cea 0xb5263cc473006a 0x31ee153821f0672) (w 0x31f605580650481 0x31fe53d81150115 0x320603f8065125d 0x8f21d7c049075d))) (q (q (w 0x87c1428c810052 0x13344fd4029925e 0x2ec62e98bb09903 0x320e6398a6f14f5) (w 0x321607180d10fb1 0x1ad24dec5df1379 0x177c4ec4c878d0e 0x146c28b8ba293b3)) (q (w 0x12341e584869747 0x322634180c48797 0x322e19382a705a9 0x30a255fc28b157d) (w 0x1a045d84c8d8516 0x2f1c23e4c8f8446 0x249c61b82fc978f 0xabc00a800b07ea)))) (q (q (q (w 0x77c128414b8296 0x14ea493c32905fa 0x161a61bc18b0986 0x1dba648c5690b92) (w 0x324e4448019002e 0x325627784fb0031 0x2b3a5dac0fb1769 0xdf42c44c978cca)) (q (w 0x282264cc5690b92 0x326e33186b10bfa 0x324e444800f1925 0x19a45d588c105ed) (w 0x1241d84c9d8cc6 0xece02483b28763 0x2d7a3c6c0490f19 0x15e431a4b5f8d42))) (q (q (w 0x243659b890c8c6b 0x2dd259bc0d71675 0x184c6034b3b81ca 0x30062ea8c0096eb) (w 0x2832603c68318d5 0x1f441d4a0d8d06 0x31ae30a8a5c9077 0x2c72584c5731611)) (q (w 0x15cc4fb4b1d8d22 0x281e3418a0693ef 0x30c25fcc67b17f1 0x177c6264c318dca) (w 0x309e2ef8c26989b 0x52a504c5c91411 0xa7405d414b8d46 0xbee33c82fa8177))))) (q (q (q (q (w 0x2b42014c2e50051 0x27644f34ad18ba6 0x24ce62a893293b3 0x2e524f3c03d1635) (w 0x544804b1b86d6 0x1d0636e87409203 0x320a379c3670de5 0xc1c61a4b9585ca)) (q (w 0x19c63388c78986b 0x2b925d1c4191745 0x1ccc1b24ae58832 0x1cce20c8aec86cb) (w 0x2cf2576c36718c5 0x10643a84b3d8832 0x2c665948b188ea3 0x318e20f84230b79))) (q (q (w 0x31e602380490b79 0x279a0a5c0110295 0x4c48049e786d6 0x2e8e1b48ba29203) (w 0x1aba59ecb291679 0x2a2a641c69909ea 0x14dc4c04c9f828e 0x2d7229bc1470a6a)) (q (w 0x1ac24c0c6150c1a 0x183c57a4ca18c1e 0x1ac460284f91947 0x2bd427c86b2994b) (w 0x1a6437586170c1e 0x329e37586990d62 0xbe2556c5f51559 0x32ae3518ca9828e)))) (q (q (q (w 0xd8a425c6a11095 0x19ac36a4cad851a 0x32c61758362995f 0xd8c1ae829112e1) (w 0x32d6101880c9967 0x1a84194824d05ed 0x32de303881a849b 0x1b023b5c0790ed5)) (q (w 0x32ca65cc6c504d2 0x31663728c5918e2 0xd7a638c60f0d6d 0x204c4c64cbb851a) (w 0xbac3f7498d8f06 0x51c0b14cbd861a 0x330618687ee997f 0x32f66538cbd103d))) (q (q (w 0xdf4609498d931a 0x193a662c5cd1987 0x93c4254cc78c5a 0x332618a8a4a9097) (w 0x32dc55c4ccb8a26 0x33c40688151246 0x1a2466080e101ca 0xd8c41086ef1032)) (q (w 0x329c40f8cbd18b2 0x263414887831026 0x192a62cc157131b 0x2e12203c651080e) (w 0x207c660814f019e 0x92c65e835b0dd6 0x24b45528c5905ea 0x263440987830362)))))) (q (q (q (q (q (w 0x329e3038ab898b3 0x16a2618c66f1861 0x24e462c4cb79746 0x1e0c409898d0382) (w 0xadc1518b84931b 0x32f6221846298b3 0x1414660c6990d65 0x333e19482f4999b)) (q (w 0x2bd242dc32d10b5 0x1aca668c4f50a0e 0x287a669c6b1081e 0x1a6447f4cd5852a) (w 0x33660f6858699af 0x22fa66dc65d0585 0x14bc1d748bf888a 0x317c63d808a99bb))) (q (q (w 0x29bc49c8c7299bf 0x3386175892898e7 0x338e28684f90031 0x2204631c5d718c5) (w 0xa7407a82c699cb 0x33a6073876099cf 0x1fec16d80e510e1 0x1aa4186831109b6)) (q (w 0x1a241f683ef07ca 0x1b94377888910f2 0xa345314ceb8bfa 0x33ae6758ced8bba) (w 0x33ac677c3071055 0xfbc1f288850c36 0x12c0d3812699d7 0x1914374823f10f2)))) (q (q (q (w 0x20ac04389dd0d66 0x33c620e84231836 0x217c535c65f14d5 0x21d41e88a1f01f6) (w 0x1b7453184210472 0x33c417c8985068e 0xbbc40987c1022e 0xddc3fd82b705c2)) (q (w 0x171c52a858503ee 0x17f420f8089010e 0x15a400a86990d4a 0x10742118c1b1056) (w 0x306e0fb8a54930b 0x21d450f80fb14d5 0x45c18a83470842 0xbbc17c88130f82))) (q (q (w 0xadc67089dd05c2 0x217c60d87fb17ae 0x21c4c286430bc2 0x5434c85fd0112) (w 0x2ea40f381df19ca 0xfbc6758ae304a2 0x161a0f3c3ed0112 0x1b741a3442183ee)) (q (w 0xadc4ee82e10d66 0xbf466c8089010e 0x10843fd82a105ee 0x108634c85690b8e) (w 0x108437589dd0d65 0x306c3fd82a105fa 0x10862fe80870d32 0x29523b0c0bd0ec1))))) (q (q (q (q (w 0x285c3fd498583da 0x3366170893a94d7 0x33960f681f70ff6 0xadc16c80330ec1) (w 0x1d86170829f1252 0xfb41f7842115c5 0x318e631888103ce 0x2ffa675c30d0ff5)) (q (w 0x33ac678c5dd040a 0xf9430d888519de 0x28ba631cc6307de 0x16e41134cf38452) (w 0x108c339829f0546 0x33cc15b841f0112 0x220220fca630452 0x107c210c5d70842))) (q (q (w 0x8cc1178a62883f 0x107c17f87fa94c7 0xfbc1f285810c36 0xc1c4c0441f94c6) (w 0xfbc20f887d15c6 0x107e63181e707da 0x194443e84210c35 0x107c415828d19da)) (q (w 0xfbc20e83e50846 0xc34442441f83ce 0xbac46a44218dd6 0x1fec676c20514c7) (w 0xf94375861b0842 0xa4c17b442187de 0x204c1a3831b0586 0x22244158089010e)))) (q (q (q (w 0x339452a888099e7 0x1aac1068cf30446 0x33bc4428ae30dba 0x79c2fe83ed07de) (w 0x79e631841f0842 0x163220fc0f10919 0x2f9c2a5442186fa 0x2d0a355c51b12fa)) (q (w 0x11dc2d64881974a 0x2f9e26d89fa974b 0xbac069892919d1 0x20ac5f3887119d6) (w 0x1bbc3758879110a 0xa3443e885f0c9e 0x108c41585dd0bc2 0x1c0a42fc1e7083a))) (q (q (w 0x2b542e148718352 0x2b56183885e90fb 0xa8404389dd05f1 0x1d8411682b697cf) (w 0x2f9c1a3868305c2 0x69c2a5851b10ea 0x133444480d70f82 0xa8435886b50dba)) (q (w 0x1fec18282db0d32 0x21c1f783e505fe 0xd240f383ed0112 0x217c56a888510f2) (w 0x1d8606b82da810f 0x1ac242fc34d0d89 0x1a6435848758dba 0x21c0f386e917cf))))))))) (q (q (q (q (q (q (q (q (w 0x1fea043cad5110a 0xf9417f83050ec2 0x1bac41583ed07de 0x79c20e84230c92) (w 0xbfc0ef8a6a87cb 0x20ac04483ef04a2 0xc6c40982a705ee 0x1f040d3834f062a)) (q (w 0x20ac13f869907ca 0x1b7437488791112 0x108c32686490dd6 0x22604381e7083a) (w 0xb621f2c28d19dd 0xf9432643ed820e 0x108c20e81e7010e 0x2eb2043c089110a))) (q (q (w 0x3c423f4089840a 0xf9634c86b483cf 0x97a1f7c51b1351 0x6f41ac441d8bfa) (w 0xb4a3b0c2e70847 0xbe23e0c2d51912 0xe9423c47fb924e 0x1a0c15389f49027)) (q (w 0x21e61bb83d09057 0xb62442c29f1421 0x141c16d4889854e 0x2d72493c50b09ea) (w 0x224c3f5850909ee 0x152c1fe854c93eb 0x29ae22a8c9e87fb 0x90a45bc491116d)))) (q (q (q (w 0x31f2056c0ad0166 0x2b562b98ad113b2 0x318e239895f073d 0x2b52644c03508e5) (w 0x2b444f04ad58ba6 0x3c1fb8b3293c3 0x327e0438a97002e 0x307c3f583030fa9)) (q (w 0x33961868836983f 0xc344594ce985fe 0x16c1c88c3a99d7 0x232604388c89877) (w 0x24e2045c0870115 0x21c4b34939810e 0x23c604388f092cf 0x235a45ac0871169))) (q (q (w 0x21c49648d7810e 0x28fe0438a3e925b 0x25aa499c0871265 0x21c541496b810e) (w 0x20f6043883c9507 0x25c24bdc08712f5 0x21c4664971810e 0x29d60438a74919b)) (q (w 0x29ea057c087015d 0x21c00c4a7b810e 0x213e043884e8033 0x3a00bc087002d) (w 0x21c4e0400f810e 0x2ece0438bb29383 0x2a923a0c0870e81 0x21c3854aa5810e))))) (q (q (q (q (w 0x2e560438b948e17 0x305a63fc08718fd 0x21c4b94c17810e 0x275604389d492e7) (w 0x32ca64ac0871929 0x21c66f4cb3810e 0x31ce0438c7299bf 0x22da043c08719c5)) (q (w 0x338e27f88b7889e 0x149a5f6cbed0905 0x141c56d4cef8ec6 0x33d631785ba99e7) (w 0x33de106831505a5 0x33e644685050fc1 0x1222138c2711285 0x2d624a1c0450092))) (q (q (w 0x183c5aa4cfb8dba 0x33f6153867696ab 0x33f267fc0190ed1 0x17543244cfd8d3e) (w 0x340e21c8d018c5e 0x2fe24bcc2a712f1 0x1b8447f4d058c5e 0x64007877a91ff)) (q (w 0x641b74d07802e 0x342e1fb8d09802e 0x151a686c39b0732 0x6400d4d0f885a) (w 0x1e22688c017001e 0x344e00780170032 0x203a68ac4950ac5 0x3254007801706e2)))) (q (q (q (w 0x308264ac4fb091e 0x115c33b4c218556 0x141c27a8c929a2f 0x2b9e2e68ae69a33) (w 0x22a68dcd0d0b31 0x249c4fa4d1d843e 0x30845d8492788ba 0xa9c16e4d1f8446)) (q (w 0x141c6884d21867a 0x274468f86769a47 0x308268fc5d30ae6 0x19cc11185bf18a6) (w 0x3496308859a98a7 0x9c2693c98d0fa5 0x2fe2138c6e10d26 0x18bc2de4ab7956e))) (q (q (w 0x13bc64a4d298bae 0x170c3c685ba992b 0x18bc2eb8ab68b87 0x1a4c36f86d08f1b) (w 0xc0406c87ec956f 0x3243fa4d2b9072 0x2bc019823a9a5b 0x2f7a611c0571846)) (q (w 0x22a697c2e90446 0x26c4686405f80be 0x259610d89649a63 0x25ae62a8a7512d5) (w 0x3402112c2250b7d 0x184c5ba83af078a 0x2cc3254d0194b6 0x231269ac6491a67)))))) (q (q (q (q (q (w 0x643b848c59382 0x22a69bc00f002e 0x5c3dd4d398376 0x34f61c785989a77) (w 0x110269fc2210115 0x1924325895f0166 0x15cc2e78b75158e 0x1a7429a86d09a83)) (q (w 0x71c0da808a9a87 0x123434b853a9a8b 0x352634f8baa9a8f 0xb4a6a5c43d1521) (w 0xb626a6c2e90446 0x88c6978bb11842 0x184c6a04bb185d2 0x340636e8d009a5f))) (q (q (w 0x34ea6a0c4cd0a95 0x166269dc00f0032 0x141c69d4d4f806a 0x9e44e7808a9aa3) (w 0x1e3446886d70cda 0x18bc2eb86e31a0a 0x2cca4e7c4970a5e 0x8926a9c0d301ce)) (q (w 0x3543cb42258af6 0x3544124d558192 0xf8c3604d578192 0xdc4fb4d599972) (w 0x356e5ba8613073a 0x201a6aec1970a95 0x30926afc2ff060e 0x10246ad4c258d02)))) (q (q (q (w 0xea41fd8ba08813 0x282c2a3868f0d22 0x2e8628d897d18c2 0xf40208a5f0f31) (w 0xda463088449ab7 0x2bae20b8aea9ac3 0x1d4a6b1c51b17a1 0x35962a583fd099e)) (q (w 0x319a6b3c14716a9 0x4cc462419f833e 0xa9c4448c5518be 0x4ce17482230d02) (w 0x187416a86730b85 0x1a044be86c1062a 0x22222e1c51b0446 0x170e2e1865714fa))) (q (q (w 0x170a53ec0d50fb1 0x20bc28d82230d02 0x32c06d8b328b87 0xa7c62a8c678d32) (w 0xfbc4494d6985c6 0xc143e84d6b913a 0x1c6e38d8afc9adb 0x17a6b7c61715b9)) (q (w 0x2cbc5e5405f8086 0x93c60280189ae3 0x1a6417c82f7028e 0x35d60a380189ae7) (w 0x1ffc6bbc3010fc5 0xf4020847e9af3 0x35f61d287da9af7 0x14346494d7f8fd2))))) (q (q (q (q (w 0x360e30986b49b03 0x36165c485a50cc1 0x65c21386251795 0x152c2a386c50d8e) (w 0x2f2c3304d8798d2 0x211428d84789b13 0x152a6c5c36906d6 0x1c8a6c6ca4b069a)) (q (w 0x152c2a38b17013a 0x136c6c64d8f9972 0x183c27c8d109b1b 0x7746b44d9199a6) (w 0xa7c15b812d172e 0x2cb46c74d6985c6 0xcec29d4b2d8a96 0x86c1b983f1091a))) (q (q (w 0x1a0c62a82d705b2 0x363e06480d5054e 0x128c08783b105d2 0xc043f44d9388ba) (w 0x1f6a6cbc8051b2b 0x2b926ccc7f70602 0x366e3618c4f0c3e 0x110c32b8b5b0919)) (q (w 0x367634c8d8296b7 0x133426e837d0fce 0x36645ad846308ca 0x1a0c16b83150762) (w 0x364c17484a3021e 0x364e153845d0266 0x32406a86991665 0xbfc3e84d9998aa)))) (q (q (q (w 0xddc2f08c509b3f 0x35e419d808b123e 0xb6410d82791b32 0x18c1748c5505ae) (w 0xb4a628c4990766 0x314268ecaa11a3a 0x31466c98133054e 0x2400982ff0fb1)) (q (w 0x25dc0458d998022 0x368e2f082409b43 0x36964d282b303da 0x4c6d3ca4f0115) (w 0x36966d287d91b53 0x86c1f98ba905ed 0x198c3348047059e 0x146c6d487889b57))) (q (q (w 0x25dc4a98dab1b4a 0x3540648c510932 0x36961748d9300c6 0x198c5d580d51b55) (w 0x369418a82e905a6 0x13746cf4c5198a2 0x35c26d2c51b0a96 0x1f7436286c70c4a)) (q (w 0x6a40d087d70ef2 0x111428d8da5032e 0xd346d28d789ae3 0x31446bc8d971ae2) (w 0x31466c984990266 0x25bc122802f0f11 0x18c2f089c112a2 0x22a4a8c9a9005f))))))) (q (q (q (q (q (q (w 0x2546174895118f6 0xba463d802f0115 0x3142017c9510a36 0x355c60f4951825a) (w 0xc5410d8a4b100e 0x1a0c174882b1112 0x11742518951021e 0x35c6184880698a3)) (q (w 0x2ccc06a8c1f0fa2 0x301c33a866d18aa 0x25246288513091a 0xec42518683021e) (w 0x254422e82e90266 0x364e18187d898a3 0x1eaa6d2cd5701aa 0x364e00480131b26))) (q (q (w 0x86c49b833b1b4d 0x34e26d4c9771b4f 0x36a46d24d39835e 0x364e0648d9305d2) (w 0x36963e883030fd5 0x36946b8c3011ae1 0x1ffc181889c9b4b 0x36b607889a89b57)) (q (w 0x36946d5851b1b26 0x25464a88c510932 0x1a0c24989491aa9 0x3642514c5185d2) (w 0x1f82628c95118a2 0x124c3fe8d938602 0x67c1fe8be29b4b 0x187c3128c61149a)))) (q (q (q (w 0xe942e581a1183a 0x1fe43fb87d10ffe 0x367a1fec77d0fe6 0xbfc1fe4be38602) (w 0x36ae4a88c511b4a 0x201444880d91b29 0x36564a881331b56 0x314428d8da51af1)) (q (w 0x293a628c9511b2a 0x254c4888d550436 0x1ff46c982e912ee 0x25464a88c51093e) (w 0x11fc628c3011afd 0x35566cb83fd1aee 0x34b24a8c12d12a1 0x1a0c4a48d2d81aa))) (q (q (w 0x2bcc3ea4d7785d2 0x1a0c5ad8d771b27 0x35de09984990762 0x35de6bb83151055) (w 0x24ac21e86130c99 0x3544a989c10116 0x187441b89770bc2 0x1e1c17486c71496)) (q (w 0x24dc696492b80c6 0x35dc251892b062a 0x254e4a882e908ba 0x25444a980d91059) (w 0x124c6bb882c92a7 0x35de581882e9a5b 0x196c3628cf70b59 0xe9467bc4790cae))))) (q (q (q (q (w 0x20b424f88270b96 0x1f54696882f1aee 0x4cc41a82e912a6 0x26a4417495392a2) (w 0x127c5f788269a5b 0x43c4178d2d105a 0x4cc41a895301e2 0x3546c9495392a2)) (q (w 0x1234603844306e6 0x12644a4882d0762 0x20bc341810f0926 0x1e1c4a985130a36) (w 0x2546174813312a2 0x21ac3f584dd1b0d 0x106c52588550f52 0x22ba4a9cd690d8e))) (q (q (w 0x254c36286891ad2 0x138c6b4889292a7 0x21043ca886f1b0e 0x254c44888610fc2) (w 0x36c1b94795862a 0x1e54289848d180e 0x315416b83b101ae 0x1a0c24984991292)) (q (w 0x1e5614f82e90266 0x1e544a9c0df0945 0x23cc3cb4bef92a2 0x24a406580db0ee6) (w 0x36343f54d2d85d2 0x35c6964d6991e6 0x36c3c44d2d893e 0x146c17489290196)))) (q (q (q (w 0x25445f787951a5a 0x7f410187888f2b 0x7f4101879697df 0x1e5609687949a5b) (w 0x1f5426e8b5b08c5 0x20b41d8831501ae 0x1a0c249849905ae 0x35de099829f05d2)) (q (w 0x20b422280d71b25 0x35dc4178953093e 0x1fd23cac79512a2 0x1e524a8c1fd0406) (w 0xc043f24795825a 0x354064801a9aef 0x1a0c4a48d879aee 0x1c9c10a4d8d85d2))) (q (q (w 0x3646bb4d938dee 0x1e7c6d34d778946 0x35dc6c382e912ee 0x20c4400812d1b1a) (w 0x36c00d479f8f2a 0x25246c3c0cb1aef 0x36364a982e90d06 0x36560fe82030035)) (q (w 0x365400d821b1b45 0x363403180cb01b6 0x4b43cf879505d2 0xc046c787ec8f2b) (w 0x1e7e08782e91012 0x301c6c6c0db0edd 0x35c3f688f30a26 0x252444a83b10f3e)))))) (q (q (q (q (q (w 0x1a0c08784930932 0x1dba3cfc8a705d2 0x4b406a80c91b52 0x117418084a30fda) (w 0x4cc3cf87af05d2 0x22526c7c7951072 0xc043f64da381b2 0x1e5441c8d8f1b46)) (q (w 0x35c57987ec9b1f 0x254c24f8895088a 0x227c4538d8f1012 0x1e5409988390f3e) (w 0x19d46108a068267 0x1e7e28b8b388f2b 0x254e32684250a9d 0xf32503c09f0a99))) (q (q (w 0x23aa579c3930bb6 0x222462a8b3303ca 0xa9c341810f089e 0x2c0c41641e58d32) (w 0x2ce606b80df0faa 0x282a610cc3705f1 0x200a61bc4451536 0x118c1be84cd1b06)) (q (w 0x132422d4d8f88ca 0x368e06d83708993 0x43c3858c250196 0x33ca612c2e30d02) (w 0x43c3854cf389ea 0x369621e83d48e17 0x33da6d3c44308f1 0x144c62041e783ce)))) (q (q (q (w 0x81c0838b329883 0x6ec4b78245026e 0x268c04589c100ba 0xa9c63d869918aa) (w 0x33de09985dd05d2 0x36a62e583a503cd 0x36be4338dab8a36 0x33dc6d8c8991152)) (q (w 0xba409983b10e16 0x114023888899ef 0x259406a89409b67 0xba403180c90bbe) (w 0x252406a83709b6b 0x36de174810f0e16 0x4dc44780f1005d 0x268c04581bb01b2))) (q (q (w 0x36dc1538c7b0d32 0x33dc03180c91b6a 0xbe1748db30266 0xb5c18a8c5118c1) (w 0xa9c28d8d5501e2 0xff44024c5185d2 0x35e462883fd8a36 0xba409983b10e16)) (q (w 0x1644061867699ef 0x313412283d701de 0x20ac49980af0162 0x43c09b82a70d32) (w 0x3be2ef82e900c6 0x87c24389d71899 0xb5c16986750f2a 0xba4031810f026e))))) (q (q (q (q (w 0x313406681e48b23 0x36cc2c880af01de 0xba4031810f026e 0x1f9c180880281df) (w 0x164609980ef03cb 0x41c09b80b11265 0xf4c1cb89411726 0xba42ef896507aa)) (q (w 0xecc0f2879580c6 0x4cc0178cf70b22 0x27fa017c2e91b66 0x222c2e5837d03ee) (w 0x2f020f2c8631136 0x27bc18a81e50a36 0x4dc06a80f11666 0x22c02e81bb0192))) (q (q (w 0xa9c63d86991346 0x146c0f3459185d2 0x1ffc5e0c5c7074a 0x164467bc8050fee) (w 0x1c2c6d980d905d2 0xba401781330762 0x16446288d788b23 0x4cc1d8870b19ee)) (q (w 0x24822c8c02f05d2 0x18c2c080d50bc2 0x3246db80d90766 0x31462c8802f0266) (w 0x35562b485c70b59 0xbc38583a31b2e 0x43c0998889041a 0x2502017c2e918a2)))) (q (q (q (w 0x17846d24d9792de 0x2f8e6288be29b4b 0x153421285e107a9 0x1f4428d81a11b6b) (w 0xbc1d98be30ffe 0x4cc2c8806318a2 0x294c4b28788805f 0x143468986110bba)) (q (w 0x164644c8d8309f2 0x26a423f83a510c1 0x19a44d18da097c7 0x4cc09b81bb0cc6) (w 0x2f8c0788c5185d2 0xba406485910a36 0x368634186630cca 0x268c045812b12ed))) (q (q (w 0x10c331866905d2 0x36866d08db980ba 0x146c61b84cd1b05 0x2244454889b10d2) (w 0xbc34186631b42 0x294c1ce85949b43 0x368606c8da0873b 0x184c52989651281)) (q (w 0x1144d4888f0bbe 0x3243328c5101e2 0x146c09982e900c6 0x1a0c33186650b22) (w 0xba403180c901b2 0x33da2c8c02f1b42 0x79634182e903ca 0x2f8c0788db918a1)))))))) (q (q (q (q (q (q (q (w 0x21a20f2c1e50a36 0x224444d8be393fa 0x79634181e519ef 0xb442f089c10485) (w 0xba462889a3008a 0x79403186630cd2 0x79601780d90b22 0x79a168c6831af1)) (q (w 0x79e3ed8d7f0b96 0x18c1c985df07a5 0x794168802e8b23 0x270402c8d9685a3) (w 0x18c6da4c518bc2 0xbfc3e883fd0342 0xecc09982d10a36 0xbe0f2802f0d06))) (q (q (w 0x36da0f2c06318a1 0x308c1b842d18192 0x1c2c5068d4d1292 0x88c34082e9021e) (w 0x317c02e88c487fb 0x1a0417482a719be 0xba43408db30446 0x2b444ae402f805e)) (q (w 0x257611186810ba6 0xe8c0778d551065 0x4cc444820d0e16 0xec41748683021e) (w 0x4cc341870b05a2 0x24aa077c83505d2 0x6ec0d78d1d062a 0x36a44138063026e)))) (q (q (q (w 0x36b40d7c2e90a36 0x6ee28d80d9105a 0x24ae083810b03c9 0x1fd449b817d03c9) (w 0x1e1c1748137019a 0x20b406e892b00c6 0x209c0dd87d51606 0xecc417851b1b52)) (q (w 0xba4099883501de 0xff42e140ef8f0e 0xbc3c380ef0377 0xdc2017c2e90266) (w 0x357a077c0cd01ba 0x1a0c16843fd805e 0x111426d8b2c85a3 0x20b2495c51b0d12))) (q (q (w 0x42c413892b03ca 0x146c0d78da9020e 0x47416883b3105e 0x1e1441482e90266) (w 0x1fc460f88350f0e 0xff43c381bb106e 0xbe1748133005e 0x20040d7c2ff1061)) (q (w 0x36bc44c402f805e 0x35c50087e28377 0x34b20f2c88b10c6 0x83411d81ed1932) (w 0x2e5c1068a1c85a3 0x31944e082d087fb 0xba406583fd0216 0x1f6c479886085a3))))) (q (q (q (q (w 0x79428d80d705a2 0x17742e282e90376 0xb465f188908377 0x17740dd8cf71151) (w 0x42c4998c0e8377 0xff617489c1051e 0x1dec3b88bc10ed1 0x25bc101820517de)) (q (w 0xa7c0dd83fd048a 0xada0ddc2e90196 0xa7c174892b840a 0x36cc0dd802e926f) (w 0x4cc17483b10e16 0x3c44a48d768377 0x219444b83a514be 0x1c2c0dd88a3111a))) (q (q (w 0x4cc174802f0196 0x177464b41bb8762 0x2fbc0f2889901b6 0x2b3a50ec6830196) (w 0x2cb610285dd01b6 0x2f0628d82e91b51 0x218447980d703cd 0xba40f3cbc10a36)) (q (w 0x2f8c16888a897c7 0xb463328a1d165a 0x287606b88f30fb5 0x6ec1688d95056d) (w 0xba401780cb053e 0x1c2c4a48da28377 0x912168c2e9021e 0x17841fe89210406)))) (q (q (q (w 0xff63ca829f05d2 0x32c6d982d10766 0x6ec09982e9005e 0xe5c023836e8f2b) (w 0x2484174890912ca 0x36c2f080cb07a6 0x6ec3ca86830766 0x23120ddc133005e)) (q (w 0x1a041118db318be 0xa7c17480df0376 0x4ac4a441bb805e 0x4ae02b82e90f12) (w 0x146c1748da91439 0x1dec10d8cde872f 0xe5e14f82e9072e 0xe5c4488da910c1))) (q (q (w 0x10c095851b05d2 0x4ae031805d00ae 0x171c1d2837d0781 0x223443288971142) (w 0x24dc09583979146 0xec4385804b005e 0x4cc17481bb00c6 0x2cb2095c02f0196)) (q (w 0x1dea3cac66500c6 0x36c40f281e71252 0x12c3ca839705d2 0x32c341806300ae) (w 0x4ae0dd802f0256 0x4ac340822319bd 0x6ec021805d01be 0x4ae017829f05d2)))))) (q (q (q (q (q (w 0x146c6d483fd104d 0x1e1c16883b3105e 0x32c09588351062 0x6ee09982e9005e) (w 0x6ec3418b39105d 0x6ee0958831005e 0x36ac41786830e15 0x6ec03188270762)) (q (w 0x20c41748133106a 0x30942e141bb8256 0xba401781330376 0xbc06f812b1062) (w 0x4ae17f8838805f 0x35c40441bb805e 0x79e34182d083cb 0x13740f38a13113d))) (q (q (w 0x32c45381e50fda 0xbc0dd88090266 0x2022099c02f112a 0xbc09980df1a56) (w 0x4ce2d386c6805f 0x6ee33086bd0b55 0x1a3c3c0841b15b1 0x7965c689a50d8e)) (q (w 0x1d4a0f3cb910585 0x1a445d0873b09b2 0x25f420b83a90d1e 0xb4623a8d611ac6) (w 0xe5e30e820d0b79 0x1b0c1338729042d 0x15ac2b68cdb0e8a 0x162420184cf0caa)))) (q (q (q (w 0xff61be858d13f6 0x23aa04dc09b140d 0x1a1c36144038542 0x1c2e6ce88368b87) (w 0xb221fec91507f9 0x21c201ec03d007e 0xa846334795832e 0x225e27a8d2290e3)) (q (w 0x3082490c66918ed 0x1cc44aa89ab0cea 0x144c30e887c926f 0x83432c89a50d86) (w 0x21f633f82c9058a 0x1dea38cc7190205 0x21f2503c2010412 0x1cc61d6873101e2))) (q (q (w 0x1b0c2c485e515d9 0x197414d829d156a 0x1e542a5487d8cb2 0x182435a8749099a) (w 0x32da50eca550bfa 0xd3a35dc68f0d76 0x366c55ac1a90506 0x24541be83830d76)) (q (w 0x1c2a35dc5690b8e 0x20fa385c4cd09b6 0x1ac427c8ad98c1e 0x1162596c6b319a6) (w 0x60c0a64459855e 0x111422481029673 0x2f8e5e586c29743 0x1c0a610c4f51a19))))) (q (q (q (q (w 0x189c1f1876d0852 0x153413385a70853 0xb0c45d84790d8e 0x196432b868f0d22) (w 0x1db628d831b171a 0x308e2bd82ad11d5 0x2ce617b8b3905f9 0x2c4e42a86891625)) (q (w 0x12e2612c30b0fa9 0xbfc40544b98896 0x1f4c0678c5898a3 0x33c0fe8cb498b3) (w 0x203262cc7d318b2 0xbbc49480db0196 0x31460178c50901b 0xbc628880d0fdd))) (q (q (w 0xff62e683fc901b 0x2eb452981ff0fe9 0x2b6c2ba86110bba 0x3246c184f90a1a) (w 0x294e18587d50d32 0x237a628c37d07f9 0x294c4198c6783ee 0x31de40682ff14a7)) (q (w 0x1b1a5eac5dd17a9 0x2bba64bc41b0832 0x1bc0b38c2f0d1e 0x1bdc38e810300e6) (w 0x1f62003c701000e 0x81410381ff0192 0x1a644708d828207 0x1c0618d82c50cbe)))) (q (q (q (w 0x1b0c38e82670e25 0x325c23186571742 0x1c7451082c28e3b 0xc6c01e8167156a) (w 0x1a5c4928afa82cf 0x13346c18bd50cde 0x474380810302ce 0x59e177892a8207)) (q (w 0x40c6b687018542 0x200c2e6887c8207 0x96c2c2487d8fee 0x21f42e6837d11c3) (w 0x325c01e87f71006 0xb144d285170cba 0x1a43ec0d70636 0xff40f881f916f6))) (q (q (w 0x1fcc3fb880306fa 0x21f406b8c97007a 0xff623a831b023a 0x32c23184dd0ee5) (w 0xbbc06d865f1252 0x2496182877290fb 0x24a446a82030196 0x40c1fe8d6d05de)) (q (w 0x203463b84990207 0x26942d382c287fb 0x146c1688d630d8e 0xc143f1492b8636) (w 0xed449587ff01ae 0x203463b83fd0946 0x32c06d87f487fb 0x245c3f884a39252))))))) (q (q (q (q (q (q (w 0xff663b83fd16f7 0x24a406580db0f2d 0xff43fe8ba185de 0x27c2a743fd98ee) (w 0x1b1a04fc1a9069e 0x79263bc4d907c6 0x1b1c0d483a504ce 0x1db449588bb1ac6)) (q (w 0xc6c64b803d0a36 0x1db628f8d5c83cb 0x1c76161871d0589 0x1df408e876d1442) (w 0x3672495c31b156a 0x1cc44024cb5899a 0x19644d28d9b0a26 0x1cc63f9877d0636))) (q (q (w 0xe1c65bc1f91229 0x24dc4028211000e 0x1fe43f9877d0d32 0x3622003c0f108ea) (w 0x28b249bc5690426 0xddc49b88050bb2 0x1c22480fd08ca 0x200c39882c3058a)) (q (w 0x40c49584d9196a 0x1fe43f9877d023a 0x2f3a003c31b156a 0x3f618d851b03ca) (w 0x40e04f876d0e39 0x1fcc07e80070ffd 0x20341fe802f05fe 0x79606b887c800f)))) (q (q (q (w 0x40e18d803d0205 0xff63b9820311a9 0xbbc065892901ae 0x79408184dd0e3b) (w 0x1e4068007023a 0x28620f2c1d7042d 0x187c2f647318b8e 0x1c529880c90fb)) (q (w 0x24ae2b98960901b 0x1e003880d16f5 0x2e84406c2ff0ff9 0x1fba003c007105a) (w 0x357a49bc30301ae 0xc1c3f5496181ae 0x22724b0c9611433 0x33a45bd4a2d860e))) (q (q (w 0x40e510810294a7 0x207a510c4dd023a 0xc243e94937926e 0x24de405881f126e) (w 0x294c49b8a2112c1 0x1ff2017c007005e 0xc243f0830301ae 0x1c017882d1126)) (q (w 0xbe1cf8bcc800f 0x35b21cfc5d71255 0x24ae17f80df01b2 0x99c5e54937800e) (w 0x294e2e689ac9443 0x1c5e7c0d91849 0x1e49b87f1126e 0x1c251c2ef0945))))) (q (q (q (q (w 0x24a46c34007926e 0x336e2ba8d24926f 0x24da67bc007035d 0x1c67b880105de) (w 0x32406a876e800f 0x4ae003812a926f 0x3632487c0dd121d 0x33de17789290196)) (q (w 0x1e003812b1012 0xdac1b384651081 0x49c5e4834e8257 0x195c3478b3c86d7) (w 0x1bdc38380529083 0x34763078d3a9793 0x143a691c38308cd 0x13e465f4d25952e))) (q (q (w 0x1acc6698d24997f 0x2d642048b749a4b 0x2cb634c8b2c8813 0x34ae106804b047d) (w 0x26ca6a6cbf50249 0x150c09381210042 0x26944be84650a3e 0x196432f82970532)) (q (w 0x208c51182b311be 0x1c3db88310f0a 0x2b6a14bc2ff105a 0x237214cc50d09f2) (w 0x178c66d883303e6 0x7b43c288231052 0x20ca0f9c02506ee 0x7cc14c48dd83ee)))) (q (q (q (w 0x7cc6c188dc83e7 0x1c243a741f38d32 0x2cd41dd842d00a6 0x119c2a781270132) (w 0x6740f987d49367 0x119c57080251366 0x1edc0f9c8311616 0x1c2c46e4cdb800e)) (q (w 0xa5c66d883111bb 0x193214bc2ff105a 0x17b42198cdb8c3a 0x17842f1860115b6) (w 0x2d5449f88270e8a 0x51c4e0838706fa 0xbe44d18833048e 0x119434c870b05ee))) (q (q (w 0x196432e865f1016 0x1f5415988df0526 0x288c26e84d9099e 0x1e1c3c288231052) (w 0xc5417f882d1062 0x9942d54297852e 0x1edc46e81f28e17 0x20c44168007052e)) (q (w 0x1d3c68741f385fe 0x339214bc70315ca 0x1ec20f9c2ff03e6 0x2c640d081d5166e) (w 0xde459a83850a9e 0x2dd43e58d9b189e 0x1dd43dc87bf0b02 0x1b1423383770eda)))))) (q (q (q (q (q (w 0x2f521c2c4630cae 0x1b123a7c613040a 0x295435d85fd190e 0x7f410187ba91bb) (w 0x88c16187b4927f 0x1ef43e585c1041a 0x1f144fd86bb0c3a 0x11143e486c50d86)) (q (w 0x118c1c2865f0cae 0xe163ba87b9013e 0x31443e289930f79 0x8742bd87b501fa) (w 0x24a43e582e10bae 0x1ec43e48b3711ba 0xe1426684dd0e9e 0xe163ba87b90f7e))) (q (q (w 0x1f7c15b80bf127d 0xc6c3da829f05c2 0x1ecc3e38385062a 0x1ada1c2c00703e6) (w 0x24a459b47758c2e 0x18741408be2927f 0x200c5a885dd0c9a 0x27ec6348425084e)) (q (w 0x1fcc3be876d0a9e 0x264e13f88010ff2 0x367458ccae71005 0x69c1a78993099a) (w 0x301464f49939002 0x178c6c18683010e 0x146c39988030ffe 0x20042a5854f13f6)))) (q (q (q (w 0xa9c34c87f30efa 0x13346c18b1897ab 0xc743f7869917aa 0x69c4c983150636) (w 0x195c3a149939002 0x187456e86c3137a 0x3674326850d09f2 0x29aa3a1c5e10c26)) (q (w 0x301456e49bd89f2 0x3004535c699137a 0x1d0c40186bb100a 0x144c28d84250ffe) (w 0x1fcc3be854b0a9e 0x1aee400834f04fe 0x51c5d4867305f9 0x18ec56e85c1158e))) (q (q (w 0x1ad460288050c1e 0x1df440088dd15be 0x170634c85e10fe6 0x1ffa3a1c25714a9) (w 0x200c3a182d10b82 0xd3c35d84cd1b3a 0x28d2168c7f71002 0x1ffc53585c18c1e)) (q (w 0x152c2a7851b084a 0x1a644d189c10bc2 0x1ad235dc77f054e 0x133434c8a6b0c1e) (w 0x109402d83d4946b 0x35cc2a683a30fb2 0x1ffc252851b1ac6 0xbe44d586bb146a))))) (q (q (q (q (w 0xa9c34c8bab05ee 0xb4418a831b0fde 0x1c4c987f70bc2 0x7cc4008385034e) (w 0x49c01089b285a3 0x1f4435dc4dd1232 0x20041c281a705a2 0x1a3c5b442d183e6)) (q (w 0x1d343a587530e1a 0x35943a64993885a 0x1534362842d0d1e 0x1774326474d9662) (w 0x301469b4a358c26 0x29ae44c8699137a 0x178c361861d146a 0x9fc14087331796))) (q (q (w 0x325c4fd834f12ea 0x146c2898c690eda 0x153c21384250a96 0x1cce1c281a70076) (w 0x325c4ba8b351325 0x69c2a7876d0f3e 0x69c01d809f813e 0x2222399c3850e66)) (q (w 0x2ea444c82e10d06 0x3c407c8275068e 0x51c0bb87df05fa 0x1c8469b80f3027e) (w 0x240c5778a1d02ca 0x13640a781a707c6 0x1a1c3638c97099e 0x3ce15086c50d1e)))) (q (q (q (w 0x3e61b3858b1099 0x301435a860f01e6 0x1d3c36286870caa 0x3e45e540f3899a) (w 0x17342c2413f8caa 0x178c2f38a6b06fa 0x147c2898c971206 0x3e2390c6c30a36)) (q (w 0x4fc390836d86da 0x95c14080f30a3e 0x133c26c803b156a 0xb4439984cd0e9e) (w 0xe140d3834f192e 0x1d3432a80f881e7 0x23a409340f98d8a 0x29ac2c5c58b070e))) (q (q (w 0x2b92390c5e30bce 0x4fc361872106da 0x3e4289851f0a36 0x3cc55a82570502) (w 0x69c01d8c97069e 0x13343a784d9070a 0x264a079c2d10e66 0x366c3f440f98776)) (q (w 0x109c3f38bcb073e 0x152c2a7809f13f6 0x1f5c64b81a70eda 0x13645728c76813f) (w 0x147c2e6858a827f 0x1a3c2b586c50b0e 0x1f9c46e813f827e 0x1f5c04f84cd0e9e)))))))))) (q (q (q (q (q (w 0xc1412b82810506 0x325c01d80f305a2 0xe140d3879f069e 0x41404c871a813f) (w 0x153c28d8121024e 0x69c5708b310a96 0xec04f831f0636 0xeaa079c385034e)) (q (w 0x4161df83c30b96 0xbdc35a82470839 0x19a1b6c6990542 0xc54093836d003a) (w 0x1374266831d063e 0x760d38b3109b2 0xdb2033c2e11251 0x69c00e8127011e))) (q (q (w 0x3cc1a584cd062a 0xe140d382d10076 0xd9c07c401d813e 0x325c0938467166a) (w 0x17e45d4408f8076 0x4841708b48813f 0x270411d40f38d06 0x26bc3a840f998be)) (q (w 0xdb62758a288697 0xefe170892916cd 0x845c6865708c9 0x75407b8a270ea2) (w 0xa0c5b381270242 0x21dc352834f0502 0x206418d879d1092 0x2cbc51086c68507)))) (q (q (q (w 0x196432b88410586 0xb0c32f8b3c883b 0x1b143a882670c46 0x68c0c9841d0d86) (w 0x206418d81938506 0x21dc16886a5077e 0x741c2879d1092 0x1814354401d860a)) (q (w 0xb462ff86a88507 0x153a1c2c3070f99 0x69c3cf876d011e 0x366c10e88ae811f) (w 0x12c5e5823f0d8a 0x280c093882501ee 0xb8406780e1103e 0x69c10285dd056e))) (q (q (w 0x4fa20ec88310aa 0x136420e88ab0e86 0x9fc1408257011e 0x2ad41a7879f0542) (w 0xec3f588551106 0xe140d38305060e 0x4fe0708824811f 0x1a0c16b80f11405)) (q (w 0x327220ec2e1053e 0xb5c4bb8a2f0066 0x35ac28d80f11ad2 0xa7c170841d113a) (w 0xe1418387ab103e 0x357c04783150636 0x121a047c007003a 0x23a20ec4570226))))) (w 0x23e35c834908ba 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,139653010686105),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(14,5152358504695070872769140565221412),(20,8560190076241860485272),(21,1026937276964839561),(23,68916889258322026468835528),(29,2147688455),(30,4161200135),(40,1188963496839159812),(41,1188989885118226436),(42,8560158546095391252613),(44,8560248627436069265541),(47,905319193217540233),(50,900803498022609028),(51,12282405027),(60,14942214005766452543494),(67,1139539363417579677),(68,139103590695093),(69,95668115996806),(71,8264713355506573910052),(77,53332622581777),(79,15235113127),(85,1044936279761125521),(86,1044950024864448657),(87,105015240040582),(93,382836206641291283),(98,117658147291287),(119,117111344349337),(121,64986773391292577326825497),(124,609122116668419431174245515398),(126,450648561273711394740486283319),(129,38386973855492675274727448),(130,12027664489611946131464),(138,7932955736791659724959),(139,819742003801809042),(140,963857191877664914),(141,963870386419859607),(149,1736771),(153,4685936917165657014311),(159,9297974253753147211900),(165,1794195),(179,125906229543065),(184,34636764012569),(201,12706227164632360929002006353810492479016523514251573803032582),(207,436900845800628241),(215,123158187999285),(221,314468205850267247214774861862),(223,9445872500153563455641),(242,1324114368627269669),(243,118779397026608462092615684),(249,9371954912322101698613),(253,55528894382085),(266,1324087980348203042),(267,1324114368627269666),(274,9076843046385531412643),(275,1035927981531652258),(294,129205569732783),(312,9408978994412817670278),(315,16040419490),(321,563017030409355341),(331,1416241615949024671113285869504796097314422790),(332,9335106465118758871104),(360,563017030812082268),(361,855785096552431766),(365,1053962173263609884),(378,12752076954),(381,9445881511203122495678),(402,311984466314865308045613858822),(421,168796006655774278669228028077543606263814),(434,3286111874179291240596150509764612),(437,55616712759931490785296409),(438,20605528933519751054439308646318358556),(439,887298196832829572),(440,109412279795844),(441,950348591616016516),(442,1022406185653944452),(447,50583239729157),(450,138548666179608),(452,11953868503918762827780),(453,11953940561512800755716),(459,1044962120431427623),(462,71335183677961896250147016),(463,139103724937397),(464,1026937276964839556),(467,179226167279687),(468,179227241021511),(469,179227241136199),(471,14362935495),(472,15436677319),(473,15436792007),(479,1008906933992423452),(485,74357535088955371766227094),(497,33551602663466231138893870),(498,16980476124),(499,923326993851793540),(502,74355727132375418844422291),(503,572010484829167638),(504,986377388634980484),(505,1058434982672908420),(507,128657491853447),(510,6789217059728581083164),(513,1139545960823275701),(515,1153052362061488304),(516,77380587633864480019611848),(526,9076798002144061350035),(527,9076798001593970114583),(528,3984965149813551734820),(529,7121298997547969519769),(532,151102985252886795056965713345359145844742),(534,1513254010118275088),(535,1513262256791060496),(544,1008921229187940496),(556,1126035161941237907),(557,981902380739747986),(578,999917878962077846),(581,1947304459941199242945950717706246),(593,105565264224320),(604,4501428942933745917978),(612,963886882651070610),(617,572010485097168925),(624,436893149487693853),(658,12913153249393756520478),(659,12913288357382577635358),(667,5071154588367060474233256213332125),(668,1008928926708973726),(669,1144037465621479582),(670,1144037465621446814),(671,1144036915530088606),(696,255045572327589054522597621764),(703,1053968771944571042),(712,8449581680389965529241),(734,1071984270166769830),(736,9335110974766774091947),(737,137997233012798),(787,1648378493627318318),(788,1648386740300103726),(794,1148547113166889158),(795,1144045712696983726),(824,68614657803417266240544902),(851,8449626689443103350869),(853,477900472245684997228256264279),(861,436895895246839833),(875,1153061708313116862),(876,7674638256168789745804),(889,207996898847158477818741964804),(890,14352044320389790793794),(891,14499438098204019703812),(892,14647012050793696116740),(893,12949965645805820968966),(894,14610172612439680614406),(895,14794766178158820032578),(896,15369412761),(897,15089787958356128956422),(900,3350793),(901,4058752127208773902383),(902,14351918195407746891782),(903,14462598659850004201478),(904,3187039),(905,14794640053176776130566),(906,9777152703221035737092),(907,77380661420835825108852808),(908,14462634679850527547410),(910,12147957788),(913,1582186419313723367543556622385158),(914,3350817),(916,3252519),(918,3350823),(920,60480052568134),(923,3219805),(924,3252549),(926,3252551),(928,9408979015304679530630),(930,14610298737421724516418),(931,2150173130585465956269840052797468),(932,15053020595190753755202),(936,2515256504055474295104290727002118),(937,14499618272979467206722),(940,89070240825423),(944,7121298996998213705881),(948,900808995714924616),(949,13540261456164526620678),(951,1144003375592931454),(952,1026909785281298532),(953,729668911339962396),(954,140754468700365),(957,1035916984536039526),(960,12214222855),(964,963859390498111574),(966,9408947490108898730150),(969,1139532766214004890),(970,123616244075262640916799494),(971,954852191243370580),(975,572010485097603104),(989,729666712316706840),(992,57430765657770610398552216),(1004,810737003167514676),(1007,139100973080730),(1018,864780198695960640),(1021,9224425985282399314074),(1030,116560312827969),(1031,9076798002144061595846),(1033,463922444504809545),(1042,1134996176338190460),(1045,118210252169369),(1053,137450900168863),(1054,1148524018590261382),(1055,1053962173800874068),(1057,986377389238960260),(1059,34088551882774),(1061,15771918490),(1063,7121226932256075022470),(1065,16577446042),(1067,140200686010522),(1069,140200686010538),(1071,572024229194113057),(1080,9335160486322041462918),(1082,140204713132268),(1084,8560226109437932273733),(1086,38387896264766051968630826),(1088,64080189707046046227693714),(1090,125907034890421),(1092,1107986675685179542),(1099,9335106466769972928608),(1114,1013405584475758726),(1115,1031445275377049801),(1116,423386197889835030),(1117,436896996973273119),(1118,1139548160517644445),(1119,391859901523484697),(1120,6420237143906712600708),(1121,454914145604223049),(1122,8523224525001167274118),(1123,900819442350571592),(1124,1013405584475791494),(1125,9076798002144061595798),(1126,140200551514246),(1127,9445746397716004733073),(1128,1153052362061652113),(1129,572010485164728352),(1130,12349513892),(1131,9445872506202757030113),(1132,9445602261634255102097),(1133,2150158270771006118228631549427716),(1135,3691421732),(1136,468429893160960037),(1137,15369437365),(1138,100065961246871),(1139,9445795941157780619409),(1140,23576710020813959689478148),(1141,1139545960823275698),(1142,1044936279761035409),(1143,13221142610),(1144,1013416030708703366),(1145,436900846606229533),(1146,563003286043754525),(1147,9076770979996407218326),(1148,68725315903517),(1149,47832447057945),(1150,140754603188460),(1151,9408979025750845300893),(1152,9076761955202818662552),(1153,2150158270771006118235229424582662),(1154,1004422574141300882),(1155,1153052362061512897),(1156,1031434827734499481),(1157,76472860116369143835926688),(1158,1157564200911634496),(1159,1031449123533037702),(1160,954858789118541908),(1161,1022438076189417668),(1162,56631627382820),(1163,101715093749812),(1164,53332018757661),(1165,9408839395470833500310),(1166,8707908161613006905520),(1167,5839167556),(1168,999917878962077875),(1169,125906430894243),(1170,729668911339962433),(1171,1053963823134769180),(1172,12349513891),(1173,14295441473),(1174,106114751643782),(1175,1044941228704391304),(1176,106115154436246),(1177,74355727132375418508853392),(1178,3837377677628564643910),(1179,1144003376331300990),(1180,106115691053190),(1181,101167352160420),(1182,34088551882790),(1183,101167217745944),(1184,574469467638996418572978274436),(1185,1108004270019068039),(1186,139100973056154),(1187,6789194548877806821512),(1188,1107986675685154966),(1189,8560320698775009566884),(1190,8412580045369423429668),(1191,1153027619828400287),(1192,864790645331607616),(1193,71939794175205103886893088),(1194,8523368657784919367830),(1195,128105184821300),(1196,140754468831325),(1197,1153061709319864540),(1198,8523427186984063484040),(1199,1153060609606656197),(1200,138548733288476),(1201,1062977070912282820),(1202,8560320675683251806344),(1203,9224173766109469737094),(1204,1044936280365121672),(1205,77078097627279823683657872),(1206,1107991623554752662),(1207,1044936280432205960),(1208,1148524020670529670),(1209,140754468774052),(1210,6174711875),(1212,1148553157259223190),(1213,9408852909017017884806),(1214,572024229395619902),(1215,905324691983745160),(1216,1135037413594972284),(1217,16845357180),(1218,90716957892709),(1219,9445881521098324631742),(1220,9408979025751650787518),(1221,106115624272032),(1222,106115087179830),(1223,9408708773487305965718),(1224,138553498271809),(1226,120408536825988),(1227,1062977070777532579),(1228,8523395679382683590806),(1229,140204713017537),(1230,7932955736791659724950),(1231,8707908163813708046537),(1232,8560149538896942063752),(1233,1126000524103245981),(1234,69825297104947),(1235,468414498119122961),(1236,51682885672982),(1237,139653010940059),(1238,499958389490360388),(1240,9224480051571094864050),(1241,3579082728196762968068),(1242,486445941273698340),(1243,1153027620230865041),(1244,1153051260939215024),(1245,90715884003381),(1246,1139532766214021277),(1247,129208187396292),(1248,11879563398),(1249,990912329042010308),(1250,9076811514592278274246),(1251,1108014716520554694),(1252,9445872507302671352016),(1253,1148557008972873936),(1254,9445881521099734106305),(1255,77078097838972098397282438),(1256,1044961022799683717),(1257,1040457422299799716),(1258,797232802361991302),(1259,1004400035360940166),(1260,8560320698773063123077),(1261,995382389537726610),(1262,14832353435),(1263,137451906982042),(1264,74357461333487229607395474),(1265,1040457422434017446),(1266,74356870835014338048475289),(1267,25692736069540179337207812),(1268,10133700633),(1269,8560320698774203957381),(1270,141304223744096),(1271,1107989974287311011),(1272,55617081703874596701413527),(1273,1153051262549885121),(1274,9298212976966775767068),(1275,129757876101284),(1276,13221199957),(1277,55531511914569),(1278,55531176370249),(1279,468429892288544804),(1280,454916894383218717),(1281,53330676228118),(1282,436901396898586646),(1283,8486533697737938059366),(1284,486445391383535689),(1285,50583374045252),(1286,968375087236694163),(1287,106115020243108),(1288,125907034874034),(1289,6174728277),(1290,9076838520244976148658),(1291,100617462104228),(1292,138548934615068),(1293,436899746758762521),(1295,391847256133091353),(1297,50583239565348),(1298,8449626689443103252565),(1299,1582191373794443236556237485244420),(1300,8255144021),(1301,68725986992210),(1302,138552827101249),(1304,55531042127945),(1305,9261121310098747441318),(1307,67103352950441143751065734),(1308,30240126844950),(1309,139104999932013),(1310,9445800448059164459184),(1311,628947897159993720095179522198),(1312,1153060609606779085),(1313,1153060609405452493),(1314,1148545463832297670),(1315,30238247641096),(1316,8560194574893215695001),(1317,69827377741886),(1318,53332421566534),(1319,110513267982481),(1320,11073413173),(1321,499958389288804420),(1322,59380540940324),(1323,609131789255712046175146475545),(1324,1153027620231119008),(1325,140203236565190),(1326,1062975421309100233),(1327,47834460635158),(1328,67626139820100),(1329,12953493668),(1330,129208187396260),(1331,15772459172),(1332,1153027619291398297),(1334,463918596079820822),(1335,1153027619828244625),(1336,65289927187904618030112904),(1337,963875879548264512),(1338,1148522920622030982),(1339,633895425966095133300089233584),(1340,1148542164492017842),(1341,869299743725060230),(1342,6641557535997004234804),(1343,9076793500193768792262),(1344,954862088123285650),(1345,9371815289185559879774),(1346,9076653869361651925167),(1347,1153049061915754607),(1348,68726725247061),(1349,999920078253867162),(1350,9298154428528259072029),(1351,1153027620231053345),(1352,9445881510651823202480),(1353,9408852908468805566609),(1354,1153027619291398207),(1355,121510733267122),(1356,7969885235041178214486),(1357,29319919527919614859747397),(1358,1153061708246114494),(1359,1153051262348558512),(1360,104465954168967),(1361,9445881518899032973502),(1362,869290396399935622),(1363,140750441865392),(1364,7121298996998213730457),(1365,66800826171964430893654161),(1366,130307900031154),(1367,9445881507354093740233),(1368,74356870862036485904154771),(1369,69827377856604),(1370,53330676531217),(1371,9408979023553500029150),(1372,563017030879158357),(1373,572025879401341013),(1374,1067421839351619669),(1375,7121271966053795242117),(1376,1157531217576067100),(1377,423386199232012313),(1378,423386199433338905),(1379,8781695141208057897161),(1380,77380661308244735987212448),(1381,495453140528439334),(1382,9408708773487305949344),(1383,70126147164364328548991108),(1384,9076838541684244783250),(1385,1139548708125474840),(1386,609136323243999446935868211346),(1387,9297974263098257735804),(1388,9335119974269716103252),(1389,1053962173263904832),(1390,1053962173263806516),(1391,1153060607593185332),(1392,6174711827),(1393,1139541013557887076),(1394,2576128492272046993798200480104454),(1395,55531042054180),(1396,463926291855884326),(1397,30830265051100522454581254),(1398,2150185509078721673959301611405318),(1399,123314344747336099095494722),(1400,8560320698774204096645),(1401,8449581680390435315910),(1402,1053962173263822902),(1403,1008892082800304153),(1404,74356833941526190629372056),(1405,9335119980317432512564),(1406,119688341966159519812812806),(1407,204807),(1408,9445795942809799860400),(1409,53332153114653),(1410,8486466100308254302237),(1411,139103993372892),(1412,1062976521022054601),(1413,6510305365),(1414,954862087989035154),(1415,101553347939359301575114768),(1416,973051399391569989443606691846),(1417,138546988474418),(1418,8523825231),(1419,69827175915551),(1421,262469585527588075253608267780),(1422,572010485097603098),(1423,6376087637),(1424,52231164649497),(1425,14462679751585358856222),(1426,141304223744064),(1427,141304223498319),(1428,696387),(1429,12913153249393488076830),(1430,1153060607056126036),(1432,6510207008),(1433,75566940325728392431321220),(1435,99516675235864),(1436,9224353919441487233170),(1437,99516675235924),(1439,35738288857105),(1440,35736074264598),(1441,106115154485412),(1442,118479416146543790589607942),(1443,35808206343969747867618013822442468038230304407556),(1445,1139548708125704244),(1446,1139541008322428956),(1447,9445746397716005068960),(1448,1139541009933041716),(1449,9445746397716005101728),(1450,1139541012483932224),(1451,1139548708125802560),(1452,1153060609606852828),(1453,74356870898046587466571838),(1454,1135035763589218428),(1455,16845996156),(1456,564532698138107373520033136656),(1457,1062976521022021796),(1458,6510313551),(1459,1008905833205727260),(1460,572024230066503727),(1461,1071984270166646947),(1462,572024226576588825),(1463,1153061708850094302),(1464,3837386685926659637270),(1465,549493036313624595),(1466,139103724937412),(1467,122604070346814),(1468,549493036112338963),(1469,105563384447028),(1470,1035927430969999388),(1471,131400163344478),(1472,549500184615862322),(1473,8523368657784315240595),(1474,6715430083433071034396),(1475,3984965149814021595204),(1476,572024230268117079),(1477,5192928283521803164900276073914438),(1478,572024229194113079),(1479,77078097811945552831226054),(1480,14499438109751106387972),(1481,887309743919513732),(1482,1153027619761135750),(1483,9076622342513851834518),(1484,69826370846771),(1485,68916889258320926755881160),(1486,8560302678878136598664),(1487,819743653069250706),(1488,116560380502100),(1489,38387305919409498479984711),(1490,31435871780660140518457367),(1491,571992890495377430),(1492,15704875175),(1493,137451705442451),(1494,139103590695076),(1495,140754468774108),(1496,74357498236007315762520214),(1497,140754468798693),(1498,436896996301971481),(1499,140754468831467),(1500,572010485164728400),(1501,140754468692181),(1502,4058752127208774099017),(1503,109407715909654),(1504,55314001523069623900758089),(1505,423386197889835033),(1506,9224480051571229081778),(1507,4058752127208035762198),(1508,178283314187578071569095770116),(1509,2576170576490284032236265043787782),(1510,990910679707459780),(1511,959372284014362677),(1512,51682885673030),(1513,74356907868128918665347224),(1515,139105000038620),(1516,68726725304412),(1517,752161617890566214),(1518,563003286043729945),(1519,127555698212997),(1520,68725987008597),(1522,21103644591356310488466182758950109190),(1523,17181941996),(1524,3800421139085892444185),(1525,47833453846550),(1526,4990007617582793537179848369430674),(1527,963869837133758550),(1528,8560226109437932765329),(1529,1153052360450842800),(1530,53332622319625),(1531,1153061709118496927),(1532,1148555359906701527),(1533,70125372288515545213755557),(1534,1108014716520554662),(1535,1044941228570099876),(1536,129208120172745),(1537,139104999932109),(1538,139104999809181),(1539,999917328065290387),(1540,17114833116),(1541,140204712976574),(1542,140203236540614),(1543,7969817686545936883848),(1544,968391031162069145),(1545,486445941139349572),(1546,1148524020201087152),(1547,8634058123377103831192),(1548,75565981279679744934830142),(1549,59380540940341),(1550,38387453524891685003911241),(1551,138551351279669),(1552,9335106469518751998149),(1553,1139545961158820003),(1554,105563585773621),(1555,1031438677367636101),(1556,8560194574893215678609),(1557,8560194574893215678617),(1558,1144045712898310318),(1559,7951019038277249810684646955024390),(1560,1148553157863170223),(1561,1153027619828457648),(1562,105565264175229),(1563,3579091739247999885385),(1564,544758907139085341769740632196),(1565,70126220906306276716781701),(1566,1067478470241067140),(1567,140754468946013),(1568,122608365330554),(1569,1026920231715242012),(1570,1144013822228578430),(1571,1144031415488520318),(1572,9445777915215808602288),(1573,8560320675682781823109),(1574,1031434827935907973),(1577,74357498235982576751108272),(1578,1107986675685277831),(1579,950359038251647110),(1580,828762399141445660),(1581,69827377872990),(1582,116561924391109),(1584,572010484829044798),(1585,5192923331760982463072209833967816),(1586,463926292795432998),(1587,6778445877),(1588,436899746289295377),(1589,125909249663177),(1590,1108016365787996323),(1591,8560320675683184705669),(1592,140754468823260),(1593,1153027619828244614),(1594,959365686541844508),(1596,130857454854279),(1597,135252279746735),(1598,70125077064031577861980292),(1599,532372554352735999789439778950),(1600,121502813560905),(1601,1153060608667246805),(1602,959365687549337652),(1604,990910679573217413),(1605,1107991623554752678),(1606,8560194579841554874513),(1607,127008962560183),(1608,486445391383437348),(1609,1144042962843959422),(1610,74357571995958167096451285),(1611,8523472958),(1612,463926292661215268),(1613,633901773785365329449044320329),(1615,619044377214668071320463753378),(1616,140754468946155),(1617,9335119974269179052086),(1618,77380587633858979306905654),(1619,563017030409396309),(1620,1126020316118007965),(1621,120409275383965),(1622,140750441873568),(1623,9445881518899435651262),(1624,1153027619627073696),(1625,9445881489759491326086),(1626,16980418653),(1627,56631627382789),(1628,69827176415279),(1629,140750441922720),(1630,14160724053),(1631,1139531112986681484),(1632,17181941980),(1633,486445941139349577),(1634,59380406591561),(1635,9445881513402414268592),(1636,105011884302430),(1637,122608365330557),(1638,140754468741277),(1639,106114617524378),(1640,9335106465120168362038),(1641,140754468946125),(1642,391847256133115929),(1643,140754468642973),(1644,12282405028),(1645,1062977069368344687),(1646,1148541615004516551),(1647,74355727132375418844348550),(1648,12953493667),(1649,8449622213886928822429),(1650,138551350526005),(1651,30239120105491),(1652,16913006645),(1653,139654889193525),(1654,15369511093),(1655,15053110669932885622814),(1656,125907034874022),(1657,9335106465120168443968),(1658,9408947490659057287334),(1659,139650124685438),(1660,9335047913369357680668),(1661,1148557009979482332),(1662,1148553160078016695),(1663,70730204146716229030150216),(1664,1148557008704413910),(1665,9445881513402145972425),(1666,1148555359436939479),(1667,1053968771273293926),(1668,8634058123378244501636),(1669,1053962173263945860),(1670,1053968221517553861),(1672,1053965472738410592),(1673,1053962173935091798),(1674,77379554490086765215948960),(1675,9224480046622352752787),(1676,9372085528807870210174),(1677,70730720768154582065520804),(1678,9335119974269178806296),(1679,75566940564456010818404535),(1680,1148553157191975062),(1681,55531511914573),(1682,633901773896586285775943254172),(1683,106115086336028),(1684,140203236311206),(1685,1044931881579372553),(1686,954862637879017556),(1687,633901773896649346618704527575),(1688,619044377030187124733630783666),(1689,9445804952208547651729),(1690,1153052362330144913),(1691,1053967671761666148),(1692,783714856385847430),(1693,1053962173263577112),(1694,8560320698774472695972),(1695,1040423333747884166),(1696,121502545199136),(1697,9445881518900173824215),(1698,869290396399902854),(1699,42208120937321059761590064915854639254),(1700,140200484511891),(1701,9445881510651353235601),(1702,3579091706258489786385),(1703,1044961022799282309),(1704,76473192162267170082062360),(1705,75566940483364826897465478),(1707,1134996177076559996),(1708,314473646127153998485709750338),(1709,14361993223),(1711,16912908353),(1713,572010484829167686),(1715,9335119959972373553216),(1718,98966516015156),(1719,9335119983066211582004),(1720,138550545227805),(1722,1053954473930760347),(1725,6308945927),(1726,7379400247656378327068),(1728,76776124651994073097543806),(1729,139105000005852),(1730,314473646016451012196487979058),(1731,1008905833206194272),(1733,117656267792451),(1735,76473782273356817750368308),(1736,633901773896644839170249039968),(1737,163424407381511107640194809860),(1738,1008905833407463520),(1740,12080701505),(1742,16980418780),(1743,98966516015132),(1746,972888033719361672),(1747,116004785676358),(1749,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed2275c1ed11a9 0x162e1a4800705c2 0x26ca2ffc2e1103d 0x2ab46ba471b834e) (w 0x1ad43e98b850c2e 0x7c38d84cd09ba 0x1a6405f82e1024e 0x162c0d385ff0fbe)) (q (w 0x13ac18d83150542 0x162e35c808f060e 0x24a409fc13f0fd5 0xbf2390c7eb019e) (w 0x51c29b82f904ea 0x185c3078d3b137a 0x40c26686990d6a 0xb843da80fd0f8a))) (q (q (w 0x1ec43dc893f056a 0x1c18387cd060a 0xd3a07ec3490d72 0x3f4081c1a704aa) (w 0x1c6a07ec08f0b16 0x13740aa89190046 0x178411f4023834e 0x234045828704e6)) (q (w 0x279c6c787f711d2 0x13346c1880303e2 0x49c025801f0e36 0x8c3e889a30242) (w 0xa9c17c82f70272 0xc7418f87ef0d32 0x23c0f683150636 0x1fe43bf8307100e)))) (q (q (q (w 0x7cc00387b3034e 0x3f435c834908ba 0x23c07e87b30206 0xd2422e81f3000e) (w 0x8044cb40238d72 0x3f60ad884a811f 0x72081c309077d 0xb8408188a509d6)) (q (w 0x7cc400831b1032 0x8c35c834908ba 0x55618287e48207 0x235417081931031) (w 0x53c424879d10ee 0x229400e81ed02aa 0x11740f98801060e 0x1ae400387c70206))) (q (q (w 0x285200ec0230692 0x80c3b940238d02 0x64e35f8bc68207 0x204a139c8790b09) (w 0x7f4412431d888a 0xefe2fe8a54863f 0x1652275c0c914f9 0x1ba42ee861311ae)) (q (w 0x162e5ef8c7c8a6f 0x22a38dc21b0479 0x1cce2f089c11852 0x2704399821f0479) (w 0x183c31b47438bc2 0xe823a6c6510ca6 0x8a43a6474f92be 0x32a45ae474d843e))))) (q (q (q (q (w 0x23240b1476d96be 0x1fac067813e8f73 0x210613383e2827f 0x1844278830505b5) (w 0x212635886b319a6 0x34ea43cc4f105b5 0x1acc669860f09e2 0x35b246ec6990d62)) (q (w 0x1a5c16d4977999a 0x3c67f49938d2a 0x33344244997802e 0x17f450448498d32) (w 0x26be2f8857e9347 0xa0a4f2c68313c9 0x195c1b6428389ca 0x20921b6c68f0d22))) (q (q (w 0xb124f3c0db0196 0x2bec35a4a159722 0x26063098980943b 0x25e2112c6810449) (w 0x19f469049798cfa 0x28be33d8d429443 0x107244bc4fd112d 0x35c275441d8d06)) (q (w 0x19c6022867089d7 0x340a51ac67d19f9 0x1846d24a6b8dc6 0x2bae0208aea94fb) (w 0x30ea57dc6e51965 0x19ec3c64b198bb2 0x2cbe3348c528f1b 0x2cb24b5c2e912d5)))) (q (q (q (w 0xb8c49d4b3599ae 0x2cf61038c6e9277 0x2ec25a4cc5519bd 0x19ec4e74b858ba6) (w 0x2ec63408d1e939f 0x3e246ec6e911b9 0x106c21440f998aa 0x1d36111874c8853)) (q (w 0xa5a1b6c68906d9 0x1a4c47f429796ca 0x2f563758bb291ff 0x2d224b5c67d12d5) (w 0x1a045c24b49854e 0x10862e68420970b 0x326a3a6c22d0e99 0x24a40814be38b92))) (q (q (w 0x5b44d282c49853 0xbbc62c416d82de 0x17c1e7416f8fde 0x30ee6a78ace879f) (w 0x313e00780191665 0x287a264c0c70991 0x2ea41694b999732 0xb844ce4c5185c2)) (q (w 0xcc05f83f2933b 0x314415b89291542 0xa8417b87df05c2 0x7a42bf4c518d32) (w 0xcc599457f8bf2 0xadc4948aa10226 0x17e6170899d0d06 0x2676340822305b9)))))) (q (q (q (q (q (w 0x106020803f0b59 0xc7a599c307027d 0x171c433431f8406 0x34c3dd4c538b96) (w 0x185c5694c5981ce 0x31be30b8ca298bf 0xdba63bcd0d08e5 0x1ba45ac4c87806e)) (q (w 0x17844e0896e9937 0x177c487894a993b 0x2e641cb82c8921f 0xa8c59d439781f6) (w 0x112c23d4b99856e 0x3224068836e9947 0x322461c4ca988e6 0x2fae5f58a1e9873))) (q (q (w 0x32ce06980e71049 0x34325f5c0fb17d5 0x1a8c33b4cdf8d46 0x39c069801a99fb) (w 0x340e30a859499ff 0x10be386874b085d 0x1d224d8c6a11361 0x285a687c60b0c06)) (q (w 0x167250bc2a7040a 0x23942654d1f8c2a 0xabc1b848e5891a 0x1a5c63b48eb91d6) (w 0xbf263bc66d0d2a 0x308c4754d218bea 0x31de2378c7691d7 0x342a6a0c5131a81)))) (q (q (q (w 0x342e6448473071a 0x23a25e1c51b1785 0x152a474c0970502 0x289a61fc699187e) (w 0xb0c16282130422 0x1d4c5918d589a87 0x743e14b23962a 0x353e35c8349000e)) (q (w 0x210c628810b0299 0x1f7c065892901b6 0x210e1718aa101ae 0x1eea0dfc6e9037d) (w 0x21e26aac0110012 0x334c35988798c1e 0x13342334d5d8d62 0xdf466285fd0d6e))) (q (q (w 0x353c46e83849ac3 0x1acc62f86b6870b 0xe14182896091bb 0x317e2788a7692c3) (w 0x359640283ad0ffd 0xbfc374871d12ed 0x353c4b08305070a 0x347e1c78d1e92c3)) (q (w 0x326a66dccdb0d81 0x2eca64dc69709e2 0x2c041ce4d4f8bb6 0x7437488489603) (w 0x19ac6358b5e9093 0x35ae13387509ad3 0x13cc0a38c1908c9 0x16644c08d6906ee))))) (q (q (q (q (w 0x4fc2bb808f159e 0x81440f831b01c2 0x11743f58a170bba 0x21241828307003a) (w 0x1ee2424c8491abe 0x1ba44bb4a1784ea 0x25de6af82ff003a 0x6412585030f71)) (q (w 0x212c0098cab05ea 0x199c22a89008f73 0x1fc03e8a8b068e 0x1932545c06b0032) (w 0xadc0f58233045e 0x8be150866b05e6 0x186a119c6a11a41 0x2a2a179c2330826))) (q (q (w 0xa8435c876d1882 0x68c6b5476d9096 0x63407881210592 0xc6c5c686c30a26) (w 0x22c15b81650bfe 0x1ea415082f50496 0x2154441836d0f56 0x25dc0fe801d0a82)) (q (w 0xb2407d8b2282cb 0x1b0c31282670c46 0x17fe59f8750831b 0x22c19d881f031a) (w 0x2c7c11782fd04ea 0x1b0c362861d1642 0x10d40348165062a 0xdb40fe876d07f2)))) (q (q (q (w 0x47409f815f02c2 0x220c00e85410692 0xc1c3d587a910aa 0x21244bb82a105e6) (w 0x285a0afc97701c2 0x2d7c5ae82fd09e6 0x9841a541658f56 0x58c0c788c9024e)) (q (w 0x1b1459081650a06 0xdb442587b9062a 0x1ea43d5815f027e 0x1504183888310aa) (w 0x57e4bb82a1003a 0x33120b2c2e10e41 0x1840c6886b0c12 0x23421f80b50ea2))) (q (q (w 0x2154441836d0f52 0x17fa0c6cb1f0a82 0x2c840c6808b04c2 0x59440f831b171a) (w 0x27040ab815906da 0x21543d488ab0f56 0x57c0a083071106 0x25dc424801d0a82)) (q (w 0x1ba4666415f9432 0x35720b2c15f003a 0x57c34c81650dd2 0x8640f5415f803a) (w 0x57e182815e82cb 0x1acc6698ccd10f1 0x63637486990d62 0x7ae58a86891105))))))) (q (q (q (q (q (q (w 0x2b12117c2e10fa5 0x17dc5d442618a26 0x9dc0f4867685e7 0x2eac36982f708b6) (w 0x240a1a5c69f1956 0x25e21fcc8450f32 0x33c3b7445b93d2 0x131c48245f781c2)) (q (w 0x1c860d38b308bff 0x2f44439475190ee 0xfe23ccc4170edb 0x5a40b843f990e6) (w 0x5c623a8d5a82d3 0x344a3ccc4190f31 0x302430787b989e2 0x261c44e8cd30d62))) (q (q (w 0x348a422c69f0dc6 0x183c689484989b2 0x302466986b1152e 0x22743ff86dd0542) (w 0x69c01d48778d3e 0x17d43dc403b8f3a 0x334c35886b305ee 0x1e76150889d0dbe)) (q (w 0x1ee63588a9d15b9 0x229243cc5351379 0x313a482c7eb0a06 0x2a8c2874977802e) (w 0x285e4c4867b19a6 0x25da545c6df1999 0x2a5c57a497787ee 0x302466986b10bea)))) (q (q (q (w 0x133450945f585ee 0x17d633485f4953b 0x2c8607d8b410319 0x21c29c82770dad) (w 0x1f7c17b8aad0282 0x2c8e35984f90d62 0x2cfe34c845d1a49 0x25da5afc1a711f5)) (q (w 0x1ac427c8bab8bde 0x310636986b319a6 0x2a8c6698bab0d61 0x256a551c6d30d66) (w 0x11925d5c6170a1a 0xa7c2fc4d218042 0x110c6908a269a47 0x7a40458677011a))) (q (q (w 0x48409381d50496 0xbdc17c8141027e 0xc5440f83170542 0xc1c42a88830f56) (w 0xd3418a8d23029e 0xc1c44e88070cf6 0x149c04c86fa9a43 0x1bee58588f30a9e)) (q (w 0x211618383151089 0xc5c18c86fb024d 0xc1c44187a902be 0x3cc40f46fb89ba) (w 0xa8442288a50df6 0xd3418a8d210fd6 0x1a7c183889d100e 0xc1c47d881e81e7))))) (q (q (q (q (w 0xb7404f8a348df7 0xbdc17c80c50992 0x47437d829f0cfa 0x11d41a6831508ba) (w 0x1a7c0798307100e 0x1a644c4879c813f 0xa8436e8c4081e7 0x1bee18a809f0d32)) (q (w 0xc1c37d867b10ed 0x1b7469246fb862a 0x1bec22e83150d32 0x27c18a830701e6) (w 0x350436a40f38542 0xd3437dc6dd1812 0x1ffc4c488010cf6 0x3cc18a809f0d32))) (q (q (w 0x1e7650b86b281e7 0x1a6418a86dd1645 0x27c0798a8b08ea 0x2cfc59085f4908b) (w 0xc5436e8aa30cfa 0x27c07988450d32 0x2eac3dc40f38542 0x3cc34c8cab0dba)) (q (w 0x1bea2fac315013e 0x17d454588010cd2 0xc541a6809f0d32 0x27e0798d6d01e6) (w 0x27a079c34919d1 0x185c16d409f85fe 0x257c30c89628beb 0x1ee617f88088df7)))) (q (q (q (w 0x56c422c3050fd9 0xc1c45983150fbe 0x1a6435a809f02be 0x57c04f83071166) (w 0x21de04f815f0f72 0x32ac55686171925 0xc1c45983150542 0x211443b809f02be)) (q (w 0x57c3dc815f013e 0x311415b409f813e 0x21de14f82e1019e 0x18b44bb850316a5) (w 0x129c2af495f8da2 0x17844684989969e 0xa7c1708c54942f 0x257c27988ce946b))) (q (q (w 0x18542ed8648919f 0x2a8e19e82d492bf 0x233a4d1c9a31131 0x1b5431988cd1192) (w 0x233e34f82a10da2 0x2c86027804d1a85 0x1b8c21c852f1a29 0x2abe3718aae9647)) (q (w 0x15c42d585eb03b5 0x15c63078ae283b7 0x239259fc60f1a21 0x26ba472c4550a6a) (w 0x163e2c78c3d001a 0x29da5a7cb21024d 0x12542f0891b08aa 0x3c45a7886b155e)))))) (q (q (q (q (q (w 0x14bc0cd809f1682 0x2d025a9c8551106 0x19742e585ab057e 0xf5c2c78a788cbb) (w 0x1784030865314ee 0x19744358aaf092a 0x11744e08b530526 0x22bc5fc861d0682)) (q (w 0x1eac466843f1a0a 0x272a2c7c69f130e 0xf2c1d8465d8bc2 0x10f44dc43cb891a) (w 0x272e3678a169373 0x15842af843b094d 0x2d4e4f68ccc942f 0x233c5fcc3070f55))) (q (q (w 0x2a4c4664c418a5e 0xd2c19f8bf91192 0x2a4e62082a108ba 0x17c411984c90ced) (w 0x193c5fc89c08be3 0x18b429985530be2 0x140c279897716de 0x23344e588ce8be3)) (q (w 0x3104150834b17f2 0x31042f88a93094e 0xd2e150845d023a 0xd2a2f8c307103d) (w 0x55c4c4434b8dc6 0x285a467c67b10a6 0x233c19f88cd1192 0xee45e448c98cf6)))) (q (q (q (w 0x48c48f808d0042 0x2fac05d808b06d2 0xbdc09c81410496 0x75446486c910a6) (w 0x5c45628b330a26 0x53c04f845d023a 0x28b407d8bf90542 0xc1c18f41398cf6)) (q (w 0x19f409c85f082e3 0x2ccc42580188273 0x140c279814f02b6 0x289a09cc34b0272) (w 0x2ca423280210502 0x1d441a78a03024e 0x56e4c881a7013e 0x10942a680fb0a4d))) (q (q (w 0x5640ab8763016a 0xbdc17e8703119a 0x19dc16181e904c6 0x12c0ad84430cbe) (w 0x2c2c13f809701ee 0x1d441a78a03024e 0x24a417085f10076 0x27c0af8b3303aa)) (q (w 0x69c5fc82a1029e 0x2d7c2f8403b9322 0xec33d867d145a 0xee6af81391322) (w 0x25e28184f307ed 0x4e612a82570b0d 0x1fac07d858f1139 0x2d0401d83070dc6))))) (q (q (q (q (w 0xec183881f0fd6 0x55c35d88a482af 0xec18387eb0336 0x201c170845a82af) (w 0xc1c3f5819b02ae 0x1a7c1a4803b183e 0x841be88e88077 0x13e435884670ae2)) (q (w 0x3dc60486dd099a 0x1a643a881270242 0x32920abc03b1516 0xd3a0accc090dba) (w 0x1a6404f815902ae 0x364435841578076 0x183c17f8adc82b3 0x1b745d584f90d62))) (q (q (w 0x56e01d86991812 0x1aca131c01f00a5 0x1a6454586dd02b2 0x55e01d8157034e) (w 0x56601d83050319 0x10943f48a910fb5 0x2d342a78a5513f6 0x1b7460486b1099a)) (q (w 0xc1412a82570fca 0x1a6404f834f04fe 0x5660ac81570076 0x2bda1a5c3051b3d) (w 0x55c0ac819b031a 0x31462841578076 0x31615382f90bf2 0x1a640ab833d023a)))) (q (q (q (w 0xd2c0ad803b8076 0x15045a9403b8076 0xec0af83071166 0x149c26c8b0e82af) (w 0x1343af874b08ce 0x289c389870d0042 0x2c2c0ea80fb01ee 0x1eb42fb8121024e)) (q (w 0xd3c1408859110e 0x55c45381a7156a 0xec0af8821013e 0x21140af803b10ee) (w 0xec3dc815f0076 0x123c5c7403b82be 0x181c0fb8c90813f 0x56612882fc82af))) (q (q (w 0x8f20adc69319f5 0x88c694415f83fe 0x116e6868d0286d3 0x2ac22c7c48f1591) (w 0x19bc36d45f18556 0x1b2602780a08bf3 0x224a36dc6150ca5 0x1e323a8c03b060e)) (q (w 0x5ec1d8843f1a7e 0x32542c78aaf0ab6 0x19ec4a1809f16de 0x123c297844f1236) (w 0xc1407287ea813f 0x163e3a883071abe 0x1d4620d876b0c51 0x1dae14f82df05a9)))))))) (q (q (q (q (q (q (q (w 0x1e361d285cb0b59 0x1eb60e48d45000d 0x1ee60ee81e105a9 0x211610285dd0489) (w 0x2f12425c69d0995 0x1a4c35a48778d36 0x19fc6118d52914f 0x3443fa48c98542)) (q (w 0x40457548cf81c6 0x2542474c47b08f2 0x123c5e6491b81a6 0x26461328324923f) (w 0xbe24e5c6a11671 0x19ac2ba825104ea 0x1fd40688c249407 0x246c3f8803303fe))) (q (q (w 0x64e0c9847e942f 0x28b62eb867919e9 0x2a2e48d8bcf0fe1 0x1a6435a8d6705f9) (w 0x7840748ce90a16 0xcc105801503be 0x2a2c48d87f1142e 0x2d5c30c859b002b)) (q (w 0x293c53a420b8cd6 0x2ada48dc67d05aa 0x1bac4b94a178a56 0x2a4e07287b09517) (w 0x2a8a558c4f51aa1 0xc143d84aa38cfa 0x2adc0728384956f 0x2ade28d847e870b)))) (q (q (q (w 0xe161c282ff0f65 0x1942564c6a10ced 0x1a2c1684af7887a 0x2c3e3508cde85a3) (w 0x2ca606789230fe9 0xbe2599c51b1589 0x7cc41c4b4d817e 0x1f54307829883e7)) (q (w 0x2ca60708b288533 0x492240c481075d 0x1aa25a9c04f034a 0xdcc2394b5789ce) (w 0x64007801706de 0x13f46604b5f87ee 0x2eae2a089ed171f 0x1eaa486c90d0d65))) (q (q (w 0x2f163c3877f0606 0xe561ca838d1a11 0x4a609480bd173d 0x24e25cfc6e11981) (w 0x2f261b1835b038e 0x42622b81090911 0x2cbe2eb8b2f0045 0xe825e7c20700a9)) (q (w 0x1a018c031081a 0x115424189c50a6a 0x30444a480ee881b 0x3be1748683021e) (w 0x21da5eccbd90b0d 0x1ba459a48778cf2 0x305e2778c16983f 0x31063068615001d))))) (q (q (q (q (w 0x2df615b82a316f9 0x35c448803b0f95 0x36c3bd4c5181ca 0x36c0fe877a98ab) (w 0xadc64ac0cb1923 0xec3e582e3053e 0x80c069877a994b 0xc541b54cdf83fa)) (q (w 0x1f2c09080f105a6 0x1dec3e5821b0336 0x337c07380df01a6 0x20d407287e905c2) (w 0x66c65288908337 0x2ddc246419b906a 0x2dde073877a86d7 0xd8c1ae83311259))) (q (q (w 0x1bb427e86b2994b 0x210c34c80c499bf 0x41c648893a99eb 0xb7c14f82d30f82) (w 0x24ee0cd89df064e 0x235410180bf1181 0x24ec10f88c185be 0xa7c3d389df05ee)) (q (w 0x1dea49dc19b064e 0xb5c3dc8033017a 0xc9c49d866311aa 0x66e14f819b05be) (w 0x286a135c26b04a1 0x248c62a42d789ba 0x2df40678a0685bf 0x2dda3dcc8a90fd2)))) (q (q (q (w 0xd6a49dc0d31252 0x251c3bd4a078512 0x325406d80cb026a 0x262c3d38d45050a) (w 0x1fc37781d0826b 0x1dec0678947810a 0x4d44c5820303fa 0x251c0a78b7c8ef7)) (q (w 0xd6c3bd81351316 0x119c1c389b28ef7 0x23c43f488a309ba 0x63c3d3877b154a) (w 0x1f2c49d88911316 0x281a09ac28d026a 0x1dee3d388f10dde 0x1bd4293832116d1))) (q (q (w 0xe2c39a87110e1a 0x26407b802107f6 0x28a42a582d70776 0x49c09089191616) (w 0x2c1423a82d789ba 0x21443d2877b1146 0x63c0cd881d10fe 0x1ee449d88911316)) (q (w 0x32c16f438b826a 0x4d4454838b0f96 0x32c4948c54826b 0xcb445842df8f96) (w 0x1e9c49c438b8d12 0x2ae42c184668777 0x21a41068a4e8b07 0x119c32f837d0586)))))) (q (q (q (q (q (w 0x4d418a83bb08c6 0xeee273819b103a 0x1bd636182d11081 0x18436583cb0485) (w 0x19ec4b8892d14de 0x83437a88b1066e 0xb14161886901e2 0x197c223838306fa)) (q (w 0x118c233889b0886 0xc5442887a71426 0xeec3f481350716 0x22c21e5c19b103a) (w 0x1d6c1968525134a 0x3d407d829b1622 0x1e9416482c301ee 0x85a292c31510a2))) (q (q (w 0xcb445886c304ce 0xa6c14e8b110e4e 0xe2c18a88510f4a 0x149626d84d50a4a) (w 0x3d446d838708c9 0x1984162856d0ad6 0x21fc42887a50a4a 0x1354272838b062a)) (q (w 0x117c3038c128a4b 0x207409a83cb0a4a 0xd8a1e5c2df0336 0x160a22fc1c50dde) (w 0xa3422f88a309b6 0xe2c1dd87e90796 0x24ec448438b826a 0x1a54650438b8716)))) (q (q (q (w 0x14042788d070777 0x1a5430b8d068797 0x117e35986b70d2e 0x1fea1e5c6ed0796) (w 0x235419589dd0466 0x22bc35885258542 0x22bc34c81350716 0xe2c45786eb0716)) (q (w 0xe2c22f88ae826b 0xe2c45786eb026a 0x1a5c34a8d06826b 0x117e3078d068717) (w 0x160e15b86731875 0x1b2e49180d316ed 0x1ac435b85010715 0xc44457438b8c26))) (q (q (w 0x22a43dc86ef0716 0x2ed416b438b826a 0x67443f88510f4a 0x66c40e838b1146) (w 0x1b2c44887b905be 0x2aba09ac1351152 0x32ba0cdcb2312f6 0x1b9c4c342df8cca)) (q (w 0x4821c5c32d0d3e 0x22e20c8c0f70322 0x3dc090816902d6 0x1b2e2fe8ab282d3) (w 0x1bd621c849b15e5 0x1c4603f808503a1 0x1fa209ac2eb0269 0xc1441a473598a2))))) (q (q (q (q (w 0x4d441a8735026a 0x4d417f8804826b 0x143422f86b08e6b 0x1114461445f89f2) (w 0x4d418688048ef7 0x1ee63758be68f4b 0x1e9445787cb8c26 0x57a40ec735106a)) (q (w 0x15c625415f8436 0x1d8619387609083 0x25aa40ec81d1151 0x19f44db8d451862) (w 0xb9414686e5159a 0x194461689b890a3 0x21fe21e807f0bc2 0x22ba44dc28d1829))) (q (q (w 0x20d437587a58f4a 0xc2c3f448a98e6a 0x4d44028aa50fd3 0x22c63d38735106a) (w 0x117e34c845f1981 0x117c457c30d115d 0x1c4409a88051152 0x20d417885411162)) (q (w 0x335c3f4445f8e6a 0x20144578135100a 0x96c66148af826a 0x1734457889115ce) (w 0x24e212dc8a9103a 0x117c1af883d10fe 0xa3412d886918e6 0x1e9c39a88351152)))) (q (q (q (w 0x4d609a88050fd2 0x29c212dc2911271 0xbc4122445f8932 0x127c2c847e980c6) (w 0x351409889308b23 0xc9c15382f68263 0x117c4988d44900b 0x2c0240ec063021e)) (q (w 0x21a630988d7123a 0x18cc31e88b50ac1 0x2246278852b142e 0xbc45e4825b06b9) (w 0x1cd41e5883484b7 0x4d63d281351146 0xf2e54b8aad07ed 0x1e9655082e90eed))) (q (q (w 0x22f417b8aad04a1 0x2f1441ac0830026 0x20c040803b1222 0x4400487f500f6) (w 0xc043b948a38026 0x243fa877f1146 0xa9c17080130022 0x1e963d28aa10cc6)) (q (w 0x1e92451c6ed1999 0x1e963c18aa105ca 0x1e5c454c03b12c1 0x22be00980090022) (w 0x4400483050fe9 0x3946cc48b18026 0x20403d801d1222 0x4400487f50106))))))) (q (q (q (q (q (q (w 0x1dcc0c687af0026 0x4c00880091162 0x22c61848772831b 0xc9c3fa818d17f1) (w 0x4c00480110f4a 0x1e0c02280471442 0x1a9451a8bc4831b 0x11402382dd064e)) (q (w 0xba444447a5854e 0x307a45ac045008e 0x1fd445a8d550076 0x11402382dd064e) (w 0x4c0088009054e 0x161a45ec7a50f56 0x31e439a85c704aa 0x190c3d18655069e))) (q (q (w 0x6c6c1897d034e 0x1ebc3cd8315117a 0x1ad431d85fd1442 0x244466b86990a16) (w 0x1fd445a8d550076 0x11402382dd064e 0x4c0088009054e 0x1eac03d80830102)) (q (w 0x28d43bf47358f4a 0x1fd439a87730602 0x2415382dd064e 0x11402380130022) (w 0x14ec1fa81588e6b 0x113c247848d1356 0x355401d891111ee 0x1ec0248699116a)))) (q (q (q (w 0xc9c3fa80830102 0x4400482a705ba 0x1140238a210026 0x113c1b541598e6a) (w 0x2e5c6aa803b1222 0x1cd40ac87ab178a 0xb7418a83270fea 0xa9c51087af031a)) (q (w 0x4c00480450022 0x20403d8049008e 0x1ac20acc7830106 0x183c1fb418d877e) (w 0x1e9c2e98c7885bb 0x174e185877286d7 0x4c004801101b2 0x1dca3c1c77f0e6b))) (q (q (w 0x37c3c147a581b2 0x284c242879a8f07 0x1dcc47984dd0a26 0x12402287f509d6) (w 0x243c187970036 0x22d615880130022 0x1145098a990a95 0x1dcc26e88bd8092)) (q (w 0xbb409b818f037a 0x6c0218045116a 0x4400487830f2e 0x22d63fa8d990026) (w 0x6c26e8773037a 0x4400487830f2e 0x6c0c788bd0026 0x4400487830f2e))))) (q (q (q (q (w 0xbc445a47838026 0x10c0228783026e 0x1e0e00980090022 0x22d656280fb1409) (w 0x19b451f86e10d65 0x20402480450cce 0x7c0eb8364917b 0x99459d877f11be)) (q (w 0x22e432f844d058e 0x1dcc04a854308f6 0x5a445a81230242 0x2400880fb176a) (w 0x214a00fc1590026 0x198c60c8543862a 0x184c2c287a2916b 0x19541f285a30bfa))) (q (q (w 0x1b1436387ab0586 0x26ac2a18a4b134a 0x19ec1bb81350f5e 0x56447b8bcd0cfe) (w 0x12402284850a26 0x168e37586b28a87 0x1eac45e89430cc6 0x1e5c01d84db0f0e)) (q (w 0x24008801b0a86 0x1e6a45ec4cd0026 0x4400d88bd003e 0x4c3c18d550012) (w 0x22f62e787a2803f 0x2bac63c83b714a6 0x18742d387a70852 0x69432b844b1712)))) (q (q (q (w 0xc8c469854708f6 0x1e2c01c851b156e 0x3ec14a82c704ca 0x1e5a225c15919aa) (w 0x23dc24488c3997a 0x4c00480450022 0x12ec2a148d78092 0x112c3cd84850a76)) (q (w 0x20402480450f5e 0x355400480110036 0x112e00f80130f06 0xc922a1c67b11ad) (w 0x4841328095034e 0x5a466a82c70246 0x1ae42a1879b01f6 0x1dfc07682950896))) (q (q (w 0x4400d87910072 0x4c3c18d550012 0x1dca076c01f02b2 0x445da8a131676) (w 0x112e0ac80130012 0x4447b88c317a5 0x1240098009008a 0x22d22a1c1590572)) (q (w 0x26ac29d84630976 0x1dcc33d8b3b0f5e 0x144c2a5819d0a86 0x3b4225879b090a) (w 0x6c0408049008a 0x1e0c6aa80090022 0xb1a00fc01f0026 0x176463c40ed8b4e)))))) (q (q (q (q (q (w 0x2e242d3861d0f4e 0x11ec32f8657058e 0x56407d851b156e 0x295401285848897) (w 0x17660d28d4c8a87 0xa5466a8991058d 0x6940d38b3b0efe 0x2ed40b481210ee6)) (q (w 0x12a4252845d0896 0x1e4401c847501f6 0x7c00480110036 0x5a60ac80131aaa) (w 0x4ec5598b1d1a1d 0x6740d3878b064a 0x994389871f0e06 0x6543c881a50072))) (q (q (w 0x237a09dc4db15c2 0x1c140ac812304c6 0xc4c3c880390e1a 0xed424887970276) (w 0x69c0b4879b003e 0x994389872f033a 0x35540d28039032a 0x4c00480110036)) (q (w 0x3943b9413b8f22 0x6c189c19d04c7 0x112e00480110026 0x1e4401c86b90649) (w 0x1cbe18687aa864b 0x1e0e3348663106a 0x14ec17a83f504a1 0xc943c1848d1356)))) (q (q (q (w 0x12ac227844b0efe 0xb1c18a82650276 0x2040248045058a 0x1e6c0ac801f0106) (w 0x69c0ca81a502d2 0x6c6aa819d0ee6 0x4ee00480110026 0x11b41f4806b02c5)) (q (w 0x2419289ab0a76 0x1cba132c08100f6 0x994190876f11fe 0x4c3c380090022) (w 0x1e9a132c01f02b2 0x1e8c0fd8d430bae 0x5643c587910bba 0xb16146823e83f7))) (q (q (w 0x11c021826503f6 0x1e1c0ca81a5031e 0x6c0ce8773034e 0x237c0f680090022) (w 0x7ee0ac80131aaa 0xf0c1e085450265 0x1e4449e8d43004a 0x960d281590f16)) (q (w 0x172c01283150f05 0x19fc33d81350f5e 0x12443c781fb091a 0x7c0248045089e) (w 0x6743b981690f36 0x47c00480110036 0x4c6aa813b11be 0x1784162402582b2))))) (q (q (q (q (w 0x12ac08fc0470086 0x7c46f81ed004a 0x6c0d3878702b2 0x4c6aa80090022) (w 0xbac146897e804b 0x4ce3c380470086 0x24008801b034e 0x943bf80131aaa)) (q (w 0x7c07284aa8277 0x4400d819d0ee6 0x4ec0098d550012 0x8ea012c0250efe) (w 0x2c8409a413b851a 0xd6412183150bae 0x1e4409382eb051a 0x9402380430f16))) (q (q (w 0x1e6c00f84910f1e 0x4c0ac8d5502d2 0x7ec07281d083f7 0x23920fdc08100f6) (w 0xc6c3b7869f0cf6 0x12400980090022 0x3552132c1590572 0x8fa162c013024e)) (q (w 0x1e4459087a70bae 0x56402380430f16 0x7c248878f058a 0xd3c13f81690f36) (w 0x243fa8d55004a 0x1e8a162c0130022 0x32fc3b94325840a 0x440b8830500d6)))) (q (q (q (w 0xfa403d80130012 0x1fd40e98265058a 0x44040807b03f6 0x5a43cd80130012) (w 0x98a0b8c01f08da 0x30240e9c7ab17ba 0x98e24685130a76 0x20402480450cfe)) (q (w 0x4c00480110036 0xc6c5a74265889e 0x1e2c3c8867b0f5e 0x99409a826302b2) (w 0x6c0408049008a 0x113c00980090022 0x1e3c0128d5508da 0x5a43cd801f0922))) (q (q (w 0x4400487f502e2 0x1dfa0b8c1fb0026 0x19ec24641fb8e5e 0x7ee0b881fa84c7) (w 0x229c35a86631a8d 0x9960408049008a 0x19ec42986eb068d 0x144c34a848d0d62)) (q (w 0x141c2a5814d07ee 0x99426684f50a16 0x20c0408049008a 0x24008801b0572) (w 0x1e6c22781590026 0x319c3d1414d82d2 0x5640fd814d0c26 0x5360b8877f004a))))))))) (q (q (q (q (q (q (q (q (w 0x1a640b8c2eb0a49 0x1acc5f38cd30796 0x1e1c37586990542 0x35540a687970076) (w 0x7ee00980090022 0x240088b9f0edd 0x27e41e842658026 0x136c02480430bc2)) (q (w 0x1eac26d854f084a 0x7c255802503f6 0x4400d814d0f2e 0x47a012c0130012) (w 0x237c01d878703da 0x12ac012877f02b2 0x24008814d0f2e 0x960098d55003e))) (q (q (w 0x1174255803b0265 0xa543bf8d55003e 0x47e0098159004a 0x13c361862506c9) (w 0x48409382bd009a 0x196400980090022 0xc4c0ac829d0536 0x12343c7867f026a)) (q (w 0x47c488844f0922 0x12402285130a3e 0x7c00480110036 0x5a43cd80131aaa) (w 0x56401282950efe 0x47e040807b0106 0x1e3c23284911221 0x1ec091804d0042)))) (q (q (q (w 0x17641b280830102 0x32e43628323057a 0x24008801b023e 0x1e6c0098d55003e) (w 0xa6c32f865902d2 0x47e0ac8025053a 0x1eaa099c4cd1811 0x28ac3c384cd04ca)) (q (w 0x17fa0a6c03b08c6 0x152a0fdc85711fe 0x7ec3fa81a70266 0x144c00980090022) (w 0x1234289829303a6 0x1dbc33d8045089e 0x244402481690f36 0x355432f811f029a))) (q (q (w 0x4c00480110036 0x56401282950efe 0x96040807b0106 0x1cd4012411f81be) (w 0x13aa08fc11f0efe 0x7b409d41338026 0x4cc023804311be 0x94178802502b2)) (q (w 0x2400880130ee6 0xbfc38e877e8277 0x2400887f5004a 0x1e6a09dc13b0026) (w 0x114221844504c6 0x23cc28984630092 0x137401287f5000e 0x47c3cb801b0276))))) (q (q (q (q (w 0x53600980110012 0x12643c78a010649 0x7c15b8a130f36 0x47c3cb813b09ba) (w 0x6c0a6802505da 0xa8400980090022 0x7c185877e803f 0x1bb4660401f8276)) (q (w 0x23e423187ab099a 0x16f2012c445003e 0x10e41e8411f8c56 0x1e9a09dc0490086) (w 0x4ec3c78be9023e 0x11e0ac8049008e 0x2fa41be88bd0f4d 0x17843c7411f82b2))) (q (q (w 0x282c1bb8047023e 0x4cc6aa84cd012e 0x4c00480110ee6 0x11e00f82b1004a) (w 0x11d422e8989003d 0x4c6aa8ac50a26 0x11c0e286ef02b2 0x943b982b10266)) (q (w 0x7c00480110026 0xc2459b8772804b 0x2401287f50076 0xb72023c0130022) (w 0x1ac43598cd309e2 0x7c3b786990dbe 0x1eac00980110012 0x943fa88af008e)))) (q (q (q (w 0x117400980090022 0x72c1768136804b 0x10e0218045092e 0x1174008814f01d5) (w 0x943cd80430012 0xbac1ae4047803e 0x4c3b981c50dde 0x11c00f80090022)) (q (w 0x1e8c30f836a812f 0x4141bc837d0ea6 0x1e440278127013a 0x1e3c30e8b1f0f16) (w 0x1142898485092a 0x1d6c00f879b0092 0x79a082c75d0e7a 0x1c4c0938267009a))) (q (q (w 0x1d8c3928105035a 0xe4595875b0ebe 0x1e2c1b681590d86 0x12543c785410f22) (w 0x1240228513090a 0x292c5b6801f0f36 0x25c45183150f56 0x15043c5879106da)) (q (w 0x943cd80431aaa 0x11c3b98159003e 0x1e1c00480110026 0xe41c5876e8073) (w 0x4c00f80250f36 0xe63c380090022 0x121429788af0f5d 0xe401d8777092e)))))) (q (q (q (q (q (w 0x11422e80250f36 0x1eaa012c01f0092 0x2e341a386890fbe 0x144c0ac82b90692) (w 0x12402284850bfe 0x19ec3d7801101ca 0x2444247844f1286 0x1ec0418081004a)) (q (w 0x2a0c4294039803e 0xe43c38cdf0f56 0x198c33d85130bfe 0x113c2478943090a) (w 0x124022801101ca 0x2040128911003e 0x1dca01cc07b0106 0x2400880130622))) (q (q (w 0x204012891101ca 0x2e3a021c07b0106 0x1e1c02187ab0dda 0x2040128911003e) (w 0x1dca021c07b0106 0x1b7c1a388351682 0x4427e86991982 0x20c04080130012)) (q (w 0x1161a481590572 0x4445880131675 0xa8402287ab0026 0xe43cd80fb0012) (w 0x94488804302b2 0x7c03d80830102 0xe406f87768073 0x20c04080251222)))) (q (q (q (w 0x228c397402580f6 0x1e1c012877f003e 0x4c00480110ba6 0x946cc80250efe) (w 0x461468a9e8013 0x1a12009c60d0c91 0x173c09a401f8b3e 0xe62cf83b0804b)) (q (w 0xeca021c59f0c6d 0x15cc09a40458b3e 0x1262bc8134808f 0x4d203dc5b50269) (w 0x16e409a40818c5e 0x25e2df81348107 0x4d2082c5bb0269 0x167c113411f8b7a))) (q (q (w 0x4ee2ea81348267 0x4d20a6c5d10269 0x175c09a41598d02 0x6b633f813482d3) (w 0x4d20e9c6790269 0x15ec09a41e78446 0x88e2d9813483f7 0x4d2113c62b0269)) (q (w 0xeb409a42638c62 0x87610e813484cb 0x4d2149c5b70269 0x255409a42218442) (w 0xb764f18134858b 0x4d2189c9d30269 0x2a4409a4325948a 0xdae31a813486cb))))) (q (q (q (q (w 0x4d21bccb6b0269 0x2c2409a438b96c6 0xec65c18134875b 0x4d21d9ca5b0269) (w 0x2fdc09a43cb8e82 0x112e5ba813487ef 0x4d2236cc0b0269 0x2ff409a44ab93ee)) (q (w 0x15e660081348ae7 0x4d22bdc9630269 0x2b1c09a42fb85f6 0x16d656881348b67) (w 0x4d22dbc9990269 0x278409a45b995aa 0x16f658c81348b77 0x4d22dfcb850269))) (q (q (w 0x273c09a4225844a 0x174668081348b9f 0x4d22e9cbb10269 0x231409a45d594d6) (w 0x17fe6a581348baf 0x4d2315cd2f0269 0xe7c09a462f92ba 0x10262048134873f)) (q (w 0x4d2318cc230269 0x8c09a4635991e 0x18de2cf89ae8047 0x4d232ccc6d0269) (w 0xe5c09a4679933a 0x19fe4e38134872f 0x4d2340c8eb0269 0xda409a46858df6)))) (q (q (q (w 0x1bee464813486d3 0x4d2389ca2d0269 0x21dc09a472f965e 0x4d660681348e6b) (w 0x21fa2bfc59f0afd 0xcd436b459f8b3e 0x2fb424447418c66 0x5640f380968ebb)) (q (w 0x10f45f8475f82d2 0xbfc3fa47778bc2 0x2d7a3c1c7d90eff 0x1e1e2a0849d112e) (w 0x1e0c01d8b3b1249 0x1e1c4b047838692 0x1c1f383f107e6 0xd243c187bb0d72))) (q (q (w 0xc043d247878012 0x1f623c5c7830f76 0x1e0c3dd878b01be 0x1e3e24884828f17) (w 0x1e4628f8b170a95 0x247a3cdcd271015 0x2449647a389fa 0x22e004808a8f4b)) (q (w 0x259a3d3c0091271 0x244eb47ab8012 0x20d6004883c8f5f 0x233241ec00912e1) (w 0x2453a48578012 0x2be00480ae90ef 0x28da43fc00914f5 0x2442748a38012))))))) (q (q (q (q (q (q (w 0xf9e00483e6909f 0xfca1b9c00906e5 0x244a043f38012 0xfc600483f0915f) (w 0xdba1bac00906e9 0x244ca436f8012 0x22d600489c09163 0xf2a45ec0091725)) (q (w 0x245ca43cb8012 0x23160048c7e9187 0x2752464c00918ad 0x2457d48cd8012) (w 0x23960048c7291af 0x173a475c0091aa5 0x242eb45cf8012 0x23c60048d448baf))) (q (q (w 0x21c2138c00904e1 0x243a148718012 0x23ce0048c388e87 0x3272399c0090e65) (w 0x2448748f78012 0x23fe0048ca891f3 0x2f22487c009189d 0x2437d49118012)) (q (w 0x247e0048c868df7 0x34e248dc0091235 0x241ca49258012 0x1eb600487ac872b) (w 0x66a460c0091181 0x24428419b8012 0x4c6004813090a3 0x224240ec0091039)))) (q (q (q (w 0x2412d48918012 0x260048ca484b7 0x19da496c1ed141d 0x1b6249cc44f035a) (w 0x92c0b246d98516 0xba40114165855a 0x229400e89ec9277 0x42c169401d911a)) (q (w 0xbc41ab87a51283 0x74375883086af 0xb9c004401d914a 0x251e2fe8be69287) (w 0x2442428c33310a1 0x25561788911851a 0x250c1ad832f11e1 0x2282197c2f1051a))) (q (q (w 0x237c0f6897303ee 0x25763d382f89287 0x5ee0c3817b06bd 0x2a9c40c4963822e) (w 0x74452828d1286 0x20664ac8a22803b 0x1746040862b0ba1 0x5a43698d3510ad)) (q (w 0x740d7462b8102 0x1a4c0e9862a803b 0x66451341af8dba 0x29020ccc1270246) (w 0x23c409b462b8dd6 0x20c434c862a9287 0x1bac59f86ae92cf 0x259e418869912ce))))) (q (q (q (q (w 0xa3430782270c95 0xc2c3f249718dd6 0x5a44b8497b8a16 0x259e4bd896692e3) (w 0x1a5402482270bf5 0x25fe1c9844a92f7 0xbfc45289670039 0x225e44b8d0a92cf)) (q (w 0x277c1ae82851199 0xb9434c8c33064e 0x1844012857a850b 0x23362488bcc8af7) (w 0x13d44c3c6970b45 0x7417f89671062 0x361c400401d914a 0x4cc0b44967803a))) (q (q (w 0x3ac6ca8055157e 0x2d9c0a78cff1102 0x20041758ce112ce 0x293c4324055803a) (w 0x2cfa440c1331932 0x5a432986170296 0x22c14686eb1102 0x21945f182d89103)) (q (w 0x9c42eb859f0e9a 0x2f415b81ed1102 0x21144508055054a 0x5f404580a90162) (w 0xa34658835b0e22 0x2d9c0a789670dd6 0xbac6708cff111a 0x156452801d1002)))) (q (q (q (w 0x20c2138c5770111 0x2004072805502aa 0x1f1c01d888d003a 0xb1202ac0551062) (w 0x5a408f41558922 0xbbc494896685b3 0x7602a801d1002 0x12aa02ac0810da1)) (q (w 0x1b742e8459f8c26 0x99408445d18d26 0x6d60da87a48213 0x6e15182a50035) (w 0x2922388c0470ced 0x15dc1ba474d85e2 0x81c06688ae8f8f 0x220603188f903fe))) (q (q (w 0xa34527887f0e5d 0x2072397c1e705ca 0x18c1d742e785ce 0x207617483690bae) (w 0x72452c30d0039 0x28bc1d748f98622 0xd6c0e3883c92cf 0x87438948d791ae)) (q (w 0x5a45ff471383f6 0x1f924c4c1fd043a 0x229440088f901ca 0x2844013801a91f3) (w 0x2004175828d108a 0x864427401b914a 0x17846468bff03c6 0x1f945b3886503da)))))) (q (q (q (q (q (w 0x15a41888cc30b0e 0x6c45086070b8e 0x23e4446801d05d6 0x2d9a00dc8a51002) (w 0x6c00e89890622 0x322a00dc8a51002 0xc1c00e421982b2 0xfb200dc01b1062)) (q (w 0x1784615401d8556 0x6b41328bd287db 0x26e41df85fe8fcb 0x87c4f889309003) (w 0x1b9446b483191e2 0x213e35f854a908b 0x82a364c42b0d91 0x20da105cd8318ee))) (q (q (w 0x219617f830d0d32 0x1f544058379119d 0x29545eb863b11be 0x1acc2fe81f70616) (w 0x82c41988650d6a 0xbfc186883703e6 0x82c2858c248417 0xc3417f883703e6)) (q (w 0x105c20d85a883e7 0x22dc6718c168417 0xe4c37a89bf008a 0x13ec5e6804486f3) (w 0xde41c986f50936 0x1bd601d886f06f3 0x1f72432c31b192d 0xc0c1808883037e)))) (q (q (q (w 0x24742c987e8837f 0x2e740df8829051a 0x6fe2ee84a100c6 0x20a22c9c28d0e99) (w 0x17742c9874d85fe 0x67441a87dc8fd3 0x106420a854d031e 0x221c3df801b111b)) (q (w 0x1fa43df87211052 0x66c41447e98036 0xde4437803b0f32 0x221c3f481bf0f7e) (w 0x7ca0cdc5dd0562 0x1efc5ea88290dea 0x164c00343798562 0x1ae40f58379037e))) (q (q (w 0x172c106885d0336 0x106c20b820b0b62 0x171c10540078bba 0x2c52003c00710f6) (w 0x1f720cdc0070caa 0xc341858883199a 0x6fe0cd88870dc6 0x22021bcc03b10dd)) (q (w 0xc3444145b1893e 0x151c266815a8deb 0x6fc00d830d1106 0x15a443d819b110e) (w 0x1e20c8415000e 0x11e40adc65b0415 0x10542e489348337 0x3643ee41bf882e))))) (q (q (q (q (w 0x151c3f4cb3102a6 0x2d92440c419082a 0x112c44148a189b6 0x24d2452c0071142) (w 0x229443d88b78b9a 0x1efa452c417082a 0x20d441487211102 0x229443781530fba)) (q (w 0x106420a8547110e 0xef20a9cb31031e 0x54c1bb8417082a 0x21ec2e886f482a7) (w 0x150400381530b9a 0xc545474153910e 0x7ac64b8b310dd6 0x1ae40f9828d0ba3))) (q (q (w 0x34320a9c54102a6 0xa3443485371936 0x7dc32f82b28a6f 0x21bc3d1887308f2) (w 0x17341de837706fa 0x10544b8853710f6 0x7ac0b48419082e 0x14de00381530036)) (q (w 0x307c3d1803501d1 0x1efc089803b10de 0x21cc153882b0cf2 0x325c32b831508f2) (w 0x20a44328811162a 0xac40f58b270a6e 0x6c0038419082e 0x337436b40e982a6)))) (q (q (q (w 0x44e371808105f6 0x173c04f83790f7d 0xfdc045409f8dc6 0xc9408f866b0442) (w 0x20f4414809f075e 0x20437188d10226 0x1c0b480e9110e 0x27e0a9801b076a)) (q (w 0x217444380070795 0x3c61e40e9813e 0x2e7430788910c2e 0x1efc25080630baa) (w 0x4ec07488290076 0x221c36f800703a6 0x27c42e8bab10de 0x6b4132809681d3))) (q (q (w 0x1a5434b8896812f 0x72c12d41138cda 0xc2c3ee41538dda 0x317c48542fb838a) (w 0x4ec17d8439051a 0x1bb4003809f10ba 0x2174003872e85f7 0x2b144374325813e)) (q (w 0xbec24a849b10e6 0x54c3df83251022 0x54e04f885d0832 0x1243ac85bd121d) (w 0x25c1d889c5044a 0x21cc1538265092a 0x195c0ac81e708f2 0x219458a88110d0e)))))))) (q (q (q (q (q (q (q (w 0x105c07481531052 0x27c42e813b0832 0x174444340e9800e 0x1bac4aa41538796) (w 0x2174003815285f7 0xa34074801b013e 0x11b41a088b482a7 0x1b742ff8856864b)) (q (w 0x1c0f9832508da 0x27c42e80e902a6 0x54e5e8886e81d3 0x6400b800f0eb1) (w 0x15ec00b8758864b 0x274428384f503fe 0x11c09d83130726 0xeb630c83ac86f3))) (q (q (w 0x13342788b650035 0x18444dd838a8763 0xde443783b1064a 0x217407483ad099a) (w 0xc921bcc007013e 0xeb41bc8b07130e 0x1c04f885d01d2 0x1b0444340e98e9a)) (q (w 0x106420d86870d26 0x1b7437481f286f3 0xe2e11389c883e7 0x6a1d6c49b0035) (w 0x1b9c00d41c5838a 0xf2e374801a8763 0x6a1fbc4fd0035 0x1bbc00d446d893a)))) (q (q (q (w 0x12762a8801a8937 0x6a27ec5050035 0x13fc00d41c38386 0x1416371801a89ff) (w 0x6a218c4310035 0x140c00d45018a02 0x13ee27d801a8a07 0x6a21ac4350035)) (q (w 0x14ac00d452f8a5e 0x14b6296801a8a57 0x6a299c5330035 0x154c00d45318a62) (w 0x15462aa801a8a6f 0x6a21cc4390035 0x10fc00d443b8876 0x154e2ab801a887f))) (q (q (w 0x6a250c4a10035 0x125c00d4495892a 0x123e247801a892f 0x6a0e5c1cb0035) (w 0x13bc00d45558ab2 0x13c6278801a89df 0x6a279c4f30035 0x6e400d45298a52)) (q (w 0x6de0db801a8373 0x6a0d9c1b30035 0x72400d41cd839a 0x155e2b2801a8393) (w 0x6a2acc55b0035 0x158400d455b8abe 0x15762ae801a8abf 0x14f200dc5630035))))) (q (q (q (q (w 0x150429c453d8a82 0x14ee2a0853a8a73 0x12a2220c5410881 0x150428744a98a82) (w 0x7462a081d08a1f 0x1bc2252c5410949 0x1bac0f945418a82 0x15861fb8cf883e7)) (q (w 0x1d022b1c07f0f59 0xeb408945658dca 0x15ee219895e8227 0x1b62004c2e50011) (w 0x126408441c7838e 0x164e2f085928213 0x3122e7c2f11061 0xfa422d40c59086))) (q (q (w 0xfe01f8d9288b7 0x76a16bc19d05ad 0x98c3284005800a 0x7340edc08b0f4a) (w 0x17462ac855702fe 0x44c2eac3f70d65 0x184629786d08bff 0xc92360c6eb0775)) (q (w 0x1acc66986d989e2 0xc9428087748dbf 0x1bac36086df0d2e 0x151c26687748d83) (w 0x105434a8697064a 0x13342a346df8832 0x105437586df0d66 0x1efa360c4190d82)))) (q (q (q (w 0x1b7e24f83ad0e42 0x1b8e36087211051 0x1efc37186dd0bfd 0x3a2ffc0df110e) (w 0xf4e1ea83d3080a 0x25e0fd821d012d 0x32c06d87590f32 0x17fc437803b0f7e)) (q (w 0x22a22ffc6c11052 0x1b0441486e788ba 0x1f9411287828dd3 0x37c3df80e701a6) (w 0x21bc36f8265089e 0x1b0441485ff0dd2 0x44c6d386768dbf 0x1efc15181fb0e42))) (q (q (w 0x39c06980df0f0e 0x1b044148419082e 0x21cc2ff86e910de 0x219440841138dbe) (w 0x20a40e98159110e 0x4ec08945ff8d82 0x3a43fc41138bfe 0xe7c3fc40e98226)) (q (w 0x2d84074885d013e 0xf6403b807500e2 0x23aa089c3df07ba 0x6b4227839f8c62) (w 0x11e41be83f910de 0x106420b8415077a 0xf6403b807500e2 0x27c3fc83df07ba)))))) (q (q (q (q (q (w 0x44c074885d0b9a 0x1fe2089cb150cae 0x44a2ffc09f0542 0x3a442e85ff06f2) (w 0x13d430783248227 0x105c20a88b686f3 0x221c34984088bff 0x21bc2ff8b610226)) (q (w 0xf7403a80e910ba 0xf7c038807707b2 0x3a608988870dba 0x1b0608986dd110d) (w 0x334c35883790d65 0x221c34980e90d82 0xec3df40e98226 0xadc5a182e31052))) (q (q (w 0x56c4094113853e 0x172c439815b8832 0xde621c865285c7 0x66e20c84170335) (w 0x1f720adc5cb02b5 0x1c840d087bf01ae 0x3a400387f91662 0x1b0606d87588343)) (q (w 0x6844148ce10196 0x3a607480070ff2 0x3a607486e30f7d 0x1b620d0c5010d6d) (w 0x330236cc0e90a02 0x1b6236fc0e9164e 0x3a459386df0776 0x156c058855881d3)))) (q (q (q (w 0x1b7e132878e8db3 0x1d6419282a30e69 0x39c06984fb09de 0x11c4cf46e388e6) (w 0xddc37146e9829a 0x1bb60f588868dc7 0x56e0ad80e90766 0x20420cdc5cd0335)) (q (w 0x7ac07d888706d2 0x21ec0cdc19b08fe 0x1efc42e83af02b6 0x123c23683ad10e6) (w 0x56e0748419082e 0xef422186e3110d 0x105c20a847903d6 0x27c3fc80e90832))) (q (q (w 0x1b8e0ad85cd06d3 0x1bbe21a84fb0ab1 0x13bc1928b6f0dd9 0x1b8c1fc81ad005e) (w 0xf6403b807500e2 0x3a437783df07ba 0xbe42e887b02b6 0x89c05786d70dd9)) (q (w 0x6c277832514ee 0xbc09d84390ab2 0xbe074815b0dde 0x171c057c5690415) (w 0xbe43d802f0417 0xc92371c0e903d5 0x176c2ac89bf09de 0x56c37784390726))))) (q (q (q (q (w 0x92c42d402f805e 0x3940bc81cf0116 0x1b6426582a301be 0x1144277855b11e6) (w 0x19ec17146f18d3a 0x1bc41928b6f03a6 0x56c37786e3110e 0x29920adc02f10ba)) (q (w 0x56c3fc42e3840a 0xbe017885d013e 0x83410e85cb0b5d 0x37c069858b0eb2) (w 0xed420d841701ce 0x56e04f87f9040a 0xbbc414858f0f7d 0x27c3fc80e905d6))) (q (q (w 0x11ca0adc5dd02b6 0x31aa2c5c4bb0986 0x162c19284fb1226 0xeb41c985db137e) (w 0x163c0ad885c8b1f 0x22d41b2415b805e 0x1b8c4438533015e 0xbc0ad887b0872)) (q (w 0x21741058368815f 0x21cc0ad887b015e 0x1efc0cd885c815f 0x2bc23683ad0902) (w 0x3a420c841710e6 0x2be017815b10f6 0x2bc29786e3110d 0x8c408f40af805e)))) (q (q (q (w 0x14b4192419b8ca2 0x66c13182270116 0x29f41e683d5071a 0x66e21c83ad005e) (w 0x5fc19284fb0aad 0x1841e3808b0b16 0x23da1b4c3ad005e 0x14b433b88f3056a)) (q (w 0xe5426284bb0986 0x98c111836907ae 0x10e41d6802f00f6 0xe541eb42238336) (w 0x22d4143852d06d2 0xeb401782230ca2 0x1bb20cdc19b0872 0x89c32888b50a66))) (q (q (w 0x171c42e84390336 0x3a405785c50b9a 0xbe017815b10f6 0x2be074828d19d1) (w 0x10e405783650dd9 0x1fe404f800710ba 0x221a017c0e9005e 0xbc057c6e30a0a)) (q (w 0xba0adcb65005f 0x2234414419b8fd2 0x1b8c443802f0e42 0x1efc0cd815a805f) (w 0x2284437402f805e 0x56e0748883005e 0xbc0a940af815e 0xc920a9c4170832))))))) (q (q (q (q (w 0x115422b83730b7a 0x221c1b5852f0906 0x8740ad84950dc6 0xfe40d6826505ba) (w 0x1dc03a807102a6 0x5341ef83dd07b2 0xecc4b38c4082a7 0x165c37188870102)) (q (w 0x2bc0128205159e 0x27c3fc802f008e 0xf3204fc15310ba 0x21ba0a9c265092a) (w 0x27c43d802f0bfe 0xa3418388288337 0x2bc074888306ca 0x3a40cd885d0dda))) (q (q (w 0x66c0ad84388337 0x66c45b885c8337 0xbc4378417082a 0x21ba04fc09f10f6) (w 0x1c3fc802f0226 0x10e400d4113813e 0x125424280af0252 0x115c46441138226)) (q (w 0x7ac443867b0906 0x27c00387f901d2 0x1b02089c4950226 0xb84341810f1292) (w 0x4a604f80070ff2 0x66e21d81cd0035 0x231443f821f0ed5 0x1efc01d88290336)))) (q (q (w 0x1a0c20e82e10252 0x2bc017886f053e 0x125404f80070ff2 0x10c40dc801a8253) (w 0x1a742438325022e 0x221c36a866d0d36 0x4a424a80af0dc6 0xd8408687a483d7)) (q (w 0x125403181cb026e 0xc96319808a8447 0x7ac33684870222 0x221c33d86d50dae) (w 0x1fe417582230dc6 0x12540cd809f000e 0x1eb815e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1193231442701663504209699769335614898807291908),(3,6912860213),(4,140750441865376),(7,128657491853445),(8,1153051262348558529),(9,9445804951658792001744),(10,117110874611776),(11,128657491853459),(12,128657491853475),(13,9445732883617782431840),(14,9076626847212990832787),(15,1144050109400924263),(17,855785096552530022),(18,15638241382),(20,8560190076241860485272),(21,1026937276964839561),(23,1744975),(24,125358554259597),(28,13423403111),(29,5704785945),(30,4161200135),(31,19949268479188367631859716),(32,57181517660167),(33,1144045712696524903),(34,14362927207),(35,15369789542),(36,15772442726),(40,1188963496839159812),(41,1188989885118226436),(42,9445881521099733975142),(44,8560248627436069265541),(47,905319193217540233),(50,900803498022609028),(51,12282405027),(60,14942214005766452543494),(61,135805726679142),(64,17114718310),(65,9076870068534930620518),(67,1139539363417579677),(68,139103590695093),(69,11678236816),(71,1062977070777671843),(75,1044953324540158054),(77,53332622581777),(79,835663),(85,1044936279761125521),(86,1044950024864448657),(87,2105423),(93,382836206641291283),(98,1139548157430390965),(116,2072655),(118,4095641094161493803030),(119,118211795673241),(121,16911966261),(124,74355727132375418844512392),(126,129207448658077),(129,6678464537692285845532),(130,9076870068534930358374),(132,9076766468696171503718),(137,8191322753161132507215),(138,7932955736791659724959),(139,819742003801809042),(140,963857191877664914),(141,963870386419859607),(143,1071984267951915110),(148,8191322753160125874255),(149,1736771),(152,977387234293719193),(153,819750800901554279),(154,140202900766822),(156,57181383442481),(157,15638012006),(159,1135006622772330524),(165,1794195),(166,128108474212454),(169,70125630574459423805980768),(170,7933059333877948137574),(171,563006585048735797),(172,16577388646),(173,794703),(175,8560320675683251912867),(178,124256559333539),(179,125906229543065),(180,1908838),(182,571991241227755547),(183,819739248445259804),(184,9224439511475451060405),(189,1153027619291390103),(198,9445872513890881675300),(200,30238650376217),(201,38387232159450402956763158),(204,1582191373794443236558436642652164),(205,77379443782593027605930080),(207,436900845800628241),(208,1153060608667132000),(214,16577650790),(215,140204713017446),(217,88521357631584),(218,106114751668377),(219,88521357598816),(220,106113677910112),(221,314468205850267247214774861862),(223,463926292661264457),(225,88521223315552),(226,106113677893728),(227,936854835633987724),(228,88520954880096),(229,106113677860960),(230,106113677795424),(232,5940563246247708852321),(233,17114783846),(237,77379812681441304382668902),(242,1324114368627269669),(243,12282290278),(245,67103315993893255028408399),(249,17249050677),(253,15235047526),(261,6913040463),(266,1324087980348203042),(267,1324114368627269666),(268,869295895434543206),(270,11208515686),(272,11745419366),(274,1044943977483362406),(275,16040943718),(279,833265447335280668),(281,130307899932826),(294,129205569732783),(301,140750441676953),(304,1004350551364132889),(305,16040452198),(306,118210990497894),(309,128654740119714),(312,139103590326435),(313,4706034071859358215387355275894882),(315,16040419490),(321,563017030409297997),(322,140754468479159),(329,131404995551334),(331,172881056634402425068398018199786461724678),(332,9335119975917640220700),(354,7969961829224621981798),(360,68726658211932),(361,855785096552431766),(363,16617317553994381932070272602103554054),(364,130855172620390),(365,1053962173263609884),(366,1031442525658071142),(367,1153061707574919358),(369,129208187396277),(371,968384433756758169),(377,16040419495),(378,12752076954),(381,16980123801),(393,1031441426146426982),(398,463922444504834121),(399,1135006622973837436),(402,140203772854416),(407,140750441865369),(421,12080873537),(427,9482495749231985606809),(434,9445881498006969516134),(438,38387933104198907553398812),(439,108312768168068),(440,109412279795844),(441,116009349562500),(442,124805442584708),(444,9445795942808189010016),(447,50583239729157),(450,83571407069208),(452,11953868503918762827780),(453,9445872505653202387046),(458,1053962173867958469),(459,574464024742419781414476505113),(462,71335183677961896250147016),(463,626473226818885799868974383206),(464,1026937276964839556),(467,179226167279687),(468,179227241021511),(469,179227241136199),(470,119311307448416),(471,14362935495),(472,141304358510688),(477,17181941995),(479,130299040931876),(485,17249050720),(487,534852968530387177594783252633),(489,579426064126848921316006887557),(497,33551602663466231138893870),(498,16980476124),(499,112710814679172),(502,905324691983728793),(503,572010484829167638),(504,120407396073604),(505,129203489095812),(507,139103053717600),(510,6789217059728581083164),(513,1139545960823275701),(515,1153052362061488304),(516,77380587633863379367034982),(518,74357018553099709329178777),(527,9076798001593970114583),(528,486444290798067748),(529,7121298997547969519769),(532,18445188629502782599727253331441336326),(534,1513254010118275088),(535,237708971168674583382570696710),(538,14027432032),(540,14027399264),(543,14026940512),(544,941364485729419361),(549,139103590449254),(556,1126035161941237907),(557,8634121187518869840077),(559,64987179224166896868991112),(566,119311307055200),(581,1947304459941199242945950717706246),(583,119311441764448),(586,119311441666144),(587,119311441272928),(589,17248559200),(590,122610379333728),(592,119310501748832),(593,105565264224320),(594,977398781111894113),(596,977398780306587745),(597,129757741351014),(604,4501428942933745917978),(612,117661972979867),(617,572010485097168925),(624,436893149487693853),(629,89070979194932),(631,121510733455456),(632,139103053766752),(633,121510732996704),(637,121510330736736),(638,139103053258848),(639,121510330343520),(640,139103053652064),(641,121509793472608),(642,17249067104),(647,8154442781860312612961),(658,75566608478006895086862517),(659,12913288357382577635358),(660,122610245099616),(661,140202699612256),(662,122610244640864),(663,140202699579488),(664,122609976205408),(665,140202699120736),(667,122610379268192),(668,1004422578033639521),(669,1144036915529629793),(670,1144036915261194337),(671,1144036915530088606),(672,1157564759123951713),(673,3984965150914137309189),(680,122610378874976),(681,121510599204960),(682,121510598811744),(683,9445723876418527690848),(684,9445732885817342951520),(685,9445732885817342558304),(686,8191345279406278180960),(687,9445732885816805687392),(688,1139532208202743836),(689,139648782508177),(690,140202632290479),(696,139104127500388),(697,1108014716520022118),(700,129207046316134),(701,1153052361860161737),(703,125359560679527),(705,70126147101307335622434980),(712,1031441426146705561),(713,110513871962265),(719,139103590187110),(721,139104999932097),(728,1044961021927170201),(729,8781695138458540515430),(730,9076829499850306502758),(731,8191322758109136601190),(732,609135717711106415855544713318),(733,74357387343844552819753062),(735,1031424930250670182),(736,9335110974766774091947),(737,137997233012798),(743,7121267467951726141593),(744,633895425929192633554361434208),(745,9224403478281526370406),(746,1153060609606721632),(747,828762947354427494),(748,436900842579345425),(760,9076766462650938220691),(762,9335119983066211385372),(763,1144013822027341950),(764,9408947493956987895987),(776,77380661420849021799030880),(787,1648378493627318318),(788,1648386740300103726),(789,1139548159443837121),(791,8449433028613221974118),(792,1139545959749148774),(794,125907370434662),(795,1067478471247413351),(812,1108016365787439206),(814,1148557008972677321),(824,8375812720143709257879),(828,855784546460942438),(831,1108014716520284262),(832,76473634906638538261954662),(834,77380587633865029775368294),(851,8449626689443103350869),(853,477900472245684997228256264279),(861,436895895246839833),(868,29319144566479895058849804),(869,130300651741276),(875,1153061708313116862),(876,9445732885817342435424),(877,9445777926760882086064),(879,74357129229059453252870246),(883,8523522113),(884,1062975420436652134),(886,17047715919),(887,9445732883618118344800),(889,207996898847158477818741964804),(891,14499438098204019703812),(892,14647012050793696116740),(893,76473782431053182043332710),(894,14610172612439680614406),(895,14794766178158820032578),(896,15369412761),(897,15089787958356128956422),(900,3350793),(901,4058752127208773902383),(902,14351918195407746891782),(903,14462598659850004201478),(904,9224480048271284650086),(905,17114095718),(906,9777152703221035737092),(907,77380661420835825108852808),(908,14462634679850527547410),(909,8560118013149794566307),(910,12147957788),(913,1582186419313723367543556622385158),(914,3350817),(916,3252519),(918,3350823),(919,110513872101478),(920,60480052568134),(921,905324691849511070),(923,3219805),(924,3252549),(926,3252551),(929,905324692453490846),(930,14610298737421724516418),(931,2150173130585465956269840052797468),(932,15053020595190753755202),(935,77380587633862829611196548),(936,38085258972452033805811718),(937,14499618272979467206722),(942,609131789255712101706524459154),(943,124258102992998),(944,869295345208893593),(948,900808995714924616),(950,963822003008692294),(951,1144003375592931454),(952,1026909785281298532),(953,729668911339962396),(954,140754468700365),(955,110514207752337),(957,454914145738465353),(959,864780198695960629),(960,12214222855),(961,729663412841750553),(963,9334782164709875376193),(964,963859390498111574),(965,959355790870741057),(966,463924643527991334),(968,572024229395660831),(969,1139532766214004890),(970,123616244075262640916799494),(971,954852191243370580),(973,100059853537308),(974,633902378470293652773843484828),(975,572010485097603104),(978,12953460894),(979,12953575568),(981,1125997774183284880),(983,122607426191521),(988,16980476097),(989,729666712316706840),(992,57430765657770610398552216),(995,125909316288644),(997,16980418753),(1004,810737003167514676),(1007,139100973080730),(1018,864780198695960640),(1021,9224425985282399314074),(1024,77380661200134150908846116),(1026,137451906982058),(1030,116560312827969),(1031,9076798002144061595846),(1033,463922444504809545),(1036,9445872506193091928100),(1038,9408803348528047005798),(1042,1134996176338190460),(1045,118210252169369),(1053,137450900168863),(1054,140200686117008),(1055,1053962173800874068),(1056,8560320675682781962373),(1058,1148524020201029785),(1059,34088551882774),(1060,55531847458893),(1061,9408839397670125191322),(1063,4685972947613352714272),(1064,140200686051481),(1065,16577446042),(1067,17114325136),(1071,572024229194113057),(1080,1139545957802983577),(1082,140204713132268),(1083,140200551833744),(1084,1148557007898992797),(1086,38387896264766051968630826),(1087,106115691372688),(1090,125907034890421),(1092,1107986675685179542),(1101,140200686059703),(1105,8191327264458147430550),(1107,140204713017564),(1108,116556756066369),(1111,70125667436400930001584260),(1112,14698307716),(1114,1450142),(1116,423386197889835030),(1117,436896996973273119),(1118,108314177724548),(1119,391859901523484697),(1120,7121267470701176381595),(1121,140750441865373),(1122,64986884076261718724296848),(1123,900819442350571592),(1125,9076798002144061595798),(1126,990910129817329860),(1129,572010485164728352),(1130,12349513892),(1132,9445602261634255102097),(1133,2150158270771006118228631549427716),(1134,1153060607592955928),(1135,3691421732),(1136,468429893160960037),(1137,15369437365),(1138,140750441873565),(1139,9445795941157780619409),(1140,252568180981081323446043262992),(1141,9224480039473245470882),(1142,1044936279761035409),(1143,13221142610),(1144,106114550341785),(1145,8117540287063797440674),(1146,563003286043754525),(1149,47832447057945),(1150,140754603188460),(1151,8117540287063797285021),(1152,9076761955202818662552),(1153,2150158270771006118235229424582662),(1154,9298154421375527026716),(1155,1153052362061512897),(1156,1031434827734499481),(1158,9335178522158611300416),(1160,140750441873561),(1162,56631627382820),(1163,101715093749812),(1164,53332018757661),(1165,9408744802284324929702),(1167,108312969625746),(1168,999917878962077875),(1169,125906430894243),(1170,95668317429913),(1171,1053963823134769180),(1172,12349513891),(1173,14295441473),(1174,106115020242981),(1175,1044941228704391304),(1176,106115154436246),(1177,74355727132375418508853392),(1179,1144003376331300990),(1180,9224389968582357172326),(1181,855784546460967014),(1182,34088551882790),(1183,101167217745944),(1184,7010591510957521100953),(1185,65289115531160426537730184),(1186,139100973056154),(1187,17181941869),(1188,1107986675685154966),(1189,8560320698775009566884),(1190,8412580045369423429668),(1191,1153027619828400287),(1192,864790645331607616),(1193,71939794175205103886893088),(1195,128105184821300),(1196,140754468831325),(1197,1153061709319864540),(1198,1126006021661343888),(1200,116556755902488),(1201,77378373718300618474578066),(1202,8560320675683251806344),(1204,1044936280365121672),(1205,1148518522240049296),(1206,1107991623554752662),(1207,1044936280432205960),(1208,139103993077862),(1209,140754468774052),(1210,6174711875),(1211,9224480051020600803506),(1212,140200082071702),(1213,1139540463868788838),(1214,572024229395619902),(1215,1139536614101950566),(1216,130307497607292),(1217,16845357180),(1218,90716957892709),(1220,106115020120166),(1221,106115624272032),(1222,106115087179830),(1223,9408708773487305965718),(1225,1139548708125507612),(1227,1053962173263970376),(1229,140204713017537),(1232,8560149538896942063752),(1233,71637267491291341035053129),(1234,69825297104947),(1235,468414498119122961),(1236,51682885672982),(1238,499958389490360388),(1240,1108014716319056050),(1241,3579082728196762968068),(1242,486445941273698340),(1244,1153051260469248145),(1246,1139532766214021277),(1247,129208187396292),(1249,990912329042010308),(1253,8670951597230200684690),(1254,9445881521099734106305),(1256,1044961022799683717),(1260,8560320698773063123077),(1261,995382389537726610),(1263,137451906982042),(1266,7932928714643804045465),(1267,1135006622772568188),(1268,10133700633),(1269,8560320698774203957381),(1270,141304223744096),(1271,1107989974287311011),(1273,1153051262549885121),(1274,9298212976966775767068),(1276,13221199957),(1277,55531511914569),(1278,55531176370249),(1279,468429892288544804),(1280,454916894383218717),(1281,8449631200742399557786),(1284,486445391383535689),(1286,968375087236694163),(1288,125907034874034),(1289,6174728277),(1290,118779397026608461018873860),(1292,138548934615068),(1294,76473782494107425654079540),(1295,391847256133091353),(1297,50583239565348),(1298,8449626689443103252565),(1299,1582191373794443236556237485244420),(1301,68725986992210),(1304,55531042127945),(1305,9261121310098747441318),(1308,30240126844950),(1309,139104999932013),(1310,9445800448059164459184),(1313,1153060609405452493),(1315,30238247641096),(1317,69827377741886),(1318,53332421566534),(1319,110513267982481),(1320,11073413173),(1321,499958389288804420),(1322,59380540940324),(1323,609131789255712046175146475545),(1324,1153027620231119008),(1326,1062975421309100233),(1327,47834460635158),(1328,67626139820100),(1329,12953493668),(1330,129208187396260),(1331,15772459172),(1332,1153027619291398297),(1334,463918596079820822),(1337,963875879548264512),(1339,633895425966095133300089233584),(1340,1148542164492017842),(1342,118760746303633),(1343,9076793500193768792262),(1344,954862088123285650),(1346,9076653869361651925167),(1347,1153049061915754607),(1348,68726725247061),(1349,139103590424740),(1350,9298154428528259072029),(1353,959366236633006104),(1354,1153027619291398207),(1355,121510733267122),(1357,29319919527919614859747397),(1358,14831771733),(1361,1148519072331612326),(1364,7121298996998213730457),(1365,66800826171964430893654161),(1368,9335106465120168116248),(1369,69827377856604),(1370,53330676531217),(1371,572010484829044758),(1372,563017030879158357),(1373,572025879401341013),(1374,1067421839351619669),(1376,1157531217576067100),(1377,423386199232012313),(1378,423386199433338905),(1380,1108014716117729458),(1381,495453140528439334),(1383,70126147164364328548991108),(1385,1139548708125474840),(1387,9297974263098257735804),(1388,9335119974269716103252),(1389,1053962173263904832),(1390,1053962173263806516),(1391,1153060607593185332),(1392,6174711827),(1393,1139541013557887076),(1394,2576128492272046993798200480104454),(1395,55531042054180),(1396,463926291855884326),(1397,3763460089245669244944),(1398,2150185509078721673959301611405318),(1399,123314344747336099095494722),(1400,8560320698774204096645),(1402,1053962173263822902),(1403,9445804950007443751057),(1404,74356833941526190629372056),(1406,119688341966159519812812806),(1407,204807),(1409,53332153114653),(1413,6510305365),(1414,954862087989035154),(1415,138004078960837),(1417,138546988474418),(1421,262469585527588075253608267780),(1426,141304223744064),(1428,8449473578054647521344),(1430,1153060607056126036),(1433,4685909891720541560857),(1434,140754468184148),(1436,9224353919441487233170),(1437,99516675235924),(1438,1044961019980857477),(1441,106115154485412),(1442,118479416146543790589607942),(1443,35808206343969747867618013822442468038230304407556),(1444,1107986675685179536),(1445,1139548708125704244),(1446,137451705614483),(1448,1139541009933041716),(1449,436889297707253777),(1450,1139541012483932224),(1451,563017030879059997),(1452,1153060609606852828),(1453,74356870898046587466571838),(1454,1135035763589218428),(1455,8634067138275356352716),(1456,564532698138107373520033136656),(1464,3837386685926659637270),(1465,549493036313624595),(1468,549493036112338963),(1469,105563384447028),(1471,131400163344478),(1472,549500184615862322),(1475,3984965149814021595204),(1476,572024230268117079),(1477,5192928283521803164900276073914438),(1480,14499438109751106387972),(1484,828761848245624916),(1485,68916889258320926755881160),(1488,116560380502100),(1489,38387305919409498479984711),(1490,31435871780660140518457367),(1491,571992890495377430),(1492,15704875175),(1494,139103590695076),(1495,140754468774108),(1497,140754468798693),(1498,436896996301971481),(1499,140754468831467),(1500,572010485164728400),(1501,140754468692181),(1502,4058752127208774099017),(1503,109407715909654),(1504,55314001523069623900758089),(1505,4685909891718998056985),(1507,4058752127208035762198),(1509,2576170576490284032236265043787782),(1510,990910679707459780),(1511,8560320680631121092741),(1512,51682885673030),(1513,74356907868128918665347224),(1516,4612172464368527310884),(1517,752161617890566214),(1519,127555698212997),(1520,68725987008597),(1522,21103644591356310488466182758950109190),(1523,17181941996),(1524,3800421139085892444185),(1525,391851654649405465),(1527,963869837133758550),(1529,1153052360450842800),(1530,53332622319625),(1533,70125372288515545213755557),(1535,1044941228570099876),(1537,139104999932109),(1538,139104999809181),(1539,999917328065290387),(1540,17114833116),(1543,7969817686545936883848),(1544,968391031162069145),(1548,75565981279679744934830142),(1549,59380540940341),(1550,38387453524891685003911241),(1552,9335106469518751998149),(1554,105563585773621),(1555,1031438677367636101),(1556,6789217061377848524828),(1559,7951019038277249810684646955024390),(1562,105565264175229),(1563,3579091739247999885385),(1565,8560320698774942449828),(1566,1067478470241067140),(1567,1153060599338090528),(1568,130307497607301),(1569,1026920231715242012),(1570,1144013822228578430),(1571,1144031415488520318),(1572,9445777915215808602288),(1574,1031434827935907973),(1577,125357748199527),(1580,959366237305110552),(1581,69827377872990),(1582,116561924391109),(1584,572010484829044798),(1585,5192923331760982463072209833967816),(1586,463926292795432998),(1587,6778445877),(1588,436899746289295377),(1591,1139541012483850294),(1592,140754468823260),(1594,959365686541844508),(1597,135252279746735),(1598,70125077064031577861980292),(1600,121502813560905),(1601,1153060608667246805),(1602,959365687549337652),(1604,990910679573217413),(1609,1144042962843959422),(1612,463926292661215268),(1615,619044377214668071320463753378),(1616,140754468946155),(1617,51683154124822),(1619,563017030409396309),(1621,120409275383965),(1622,140750441873568),(1624,1153027619627073696),(1625,1135024216233754748),(1626,16980418653),(1627,56631627382789),(1628,69827176415279),(1629,140750441922720),(1631,1139531112986681484),(1632,17181941980),(1634,59380406591561),(1635,9445881513402414268592),(1636,105011884302430),(1637,122608365330557),(1639,106114617524378),(1640,9335106465120168362038),(1641,140754468946125),(1642,391847256133115929),(1643,140754468642973),(1644,12282405028),(1645,71335183583358810579746910),(1648,12953493667),(1650,138551350526005),(1651,30239120105491),(1652,16913006645),(1653,139654889193525),(1654,15369511093),(1655,15053110669932885622814),(1656,125907034874022),(1657,9335106465120168443968),(1658,139100973097141),(1659,139650124685438),(1662,1108009767845642418),(1671,15053106174029839581250),(1673,1053962173935091798),(1675,9224480046622352752787),(1676,9372085528807870210174),(1677,70730720768154582065520804),(1678,9335119974269178806296),(1679,1044961021390299300),(1683,106115086336028),(1685,1044931881579372553),(1686,954862637879017556),(1688,619044377030187124733630783666),(1689,9445804952208547651729),(1691,1053967671761666148),(1693,1053962173263577112),(1694,8560320698774472695972),(1697,2089281327771814240621441486815236),(1700,140200484511891),(1703,140754468774089),(1707,1134996177076559996),(1708,314473646127153998485709750338),(1711,16912908353),(1712,1153060599606452297),(1713,572010484829167686),(1714,7416487432919978786868),(1719,9335119983066211582004),(1720,138550545227805),(1725,6308945927),(1726,7379400247656378327068),(1728,76776124651994073097543806),(1729,139105000005852),(1730,314473646016451012196487979058),(1733,117656267792451),(1742,16980418780),(1746,972888033719361672),(1749,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66c0f5883d0dd9 0x66e24a80af01d2 0x7ae01788a910dd 0xe3c1e285110ab1) (w 0xa8c2bb8a790b32 0x914136813301ae 0x3a410285df1212 0x4a40898495015e)) (q (w 0xec3df82ef00c6 0x1c3fc802f10de 0x20a40f58887013e 0x82c04f40af8336) (w 0x44c0578b608227 0xf6403b807500e2 0x59a057c3df07ba 0xec3df84971242))) (q (q (w 0x21740df8b610072 0x1d4017886f015e 0x1c403b83d907ba 0x27c00387f907be) (w 0x105c5ed8cf08227 0x172c00387f90836 0x21bc04f81bf16c2 0xf641ee8075005e)) (q (w 0x20a41ef807100ee 0x1e057885d0226 0x3a4003852f0dd9 0x1064017886f0eda) (w 0x226a003c15b082e 0xc443e9402f85d6 0x1a4c3ce4071931a 0x2634038881f0dc2)))) (q (q (q (w 0x2f84017845d102e 0x24a4099402f865a 0xcd419982eb0156 0x1e1a038c205107a) (w 0x2b6c00b8019001e 0x1de37581a080eb 0x18d40f38a0d075d 0x2ae21a8556813f)) (q (w 0x1bf2057c007144d 0x1c3a240e9800e 0x4a6003870c8227 0x1c3a03cc00700f1) (w 0x1c381415b800e 0x68600387488337 0x1bfa0dfc0070ea5 0x1c3a341eb800e))) (q (q (w 0x88e00389028417 0x2bf21b4c0071689 0x1c5a3436b800e 0xece003848a871b) (w 0x30ba1e2c0071635 0x1c57743c7800e 0xf760038aec87b3 0x1e521efc0070e45)) (q (w 0x1c5e543f9800e 0xdb6003836c882b 0x350a20bc00717c9 0x1c2174419800e) (w 0x107600388da8837 0x12217c0071a1d 0x1c16b4005800e 0x1e003819885af))))) (q (q (q (q (w 0xeca0ccc9f90b29 0x1be40744095812a 0x20fc07e8b3a8767 0x1c5402940fd8ffa) (w 0xe2439c81128863 0x6b422786de8877 0x1560e980548903 0x12160e6829106bd)) (q (w 0x19da009c2270025 0x324a243c29f02b2 0x346a245cd191806 0x6e40ed44c394ca) (w 0x10e40edc49b039a 0x52c07e850e898b 0xf2c20440fd87ca 0x140403a45118d32))) (q (q (w 0x1584359458b89e2 0x16be3b386268b1f 0x19422dec1cd0f4d 0x18411f45ff916a) (w 0x19ec29786d48c4f 0xde62f083788d83 0x295236fc43907a9 0x276456746e18c0e)) (q (w 0x11c10280251212 0x163e36e858e8dc7 0x222a376c6dd1669 0x21e40d3812101f6) (w 0x53c40a83470b1e 0xb843e186990692 0x104c035883f00fa 0x77c1f282b701ae)))) (q (q (q (w 0x9d41288087001a 0xbfc3fe82a105fa 0x3618388930d32 0x3413ac24f1675) (w 0xbfc3fe82a105fa 0x3618388930d32 0x9d63fe827505f9 0xadc17086ed068d)) (q (w 0xd2413a825103be 0x224c17e807d00fe 0x9d618382ff0ffa 0x3413a87ab197d) (w 0x360a38cab0d46 0x22a13ac61715b1 0x15621a3c1b9039a 0x6e43d24413892a))) (q (q (w 0xbac376c35b06ba 0x2e640678d2c8de3 0x21fc0e680088deb 0x1e940e683628dfb) (w 0x9aa37fc337107a 0x5e435082f51252 0xd6c1ae87a51076 0x1aca381c2eb0542)) (q (w 0x1c3634c8be70a4a 0xa34422470f9126 0x3fe07f847c8e2b 0xd6a390cba10f85) (w 0x1c3e175828d0e1e 0x224c1828b350fc1 0x13c4280883e8e47 0x1c3c391882c8e6b)))))) (q (q (q (q (q (w 0xc4447287e08e1f 0x20b2391c70f05d6 0x1c3e3878723060e 0xd82391c52b00a9) (w 0x1c62ee828d00e2 0x10162ca84050c91 0x2ef23a0c1c30115 0x22d432747458b96)) (q (w 0x16fc083862e8e8f 0x18be1fb86ae8b7f 0x1d42357c1f10839 0x79c2b9474984ce) (w 0x1804357457382d2 0x8844b446af8c12 0x43c2b189328e9b 0x10e41eb445f88be))) (q (q (w 0x26b43a847538bc2 0x16a44d3817304ce 0xdf418e8a5f18ca 0x17da3acc3a50ad2) (w 0x20e42fbc2eb1252 0x1dae67b87cf0076 0x137445986991219 0x1fb423384cd09ce)) (q (w 0x33dc3e7803b0ed6 0x139c3038a888ed7 0xec41c85f70fda 0x22ca3b6ccf70f9e) (w 0x1f3c01d876d164a 0x107c090478f99ee 0x107e287819d0976 0x12540a985370905)))) (q (q (q (w 0x54e0d68265083e 0x2f7c122826d0265 0xadc060876f004e 0x11740a98a5503da) (w 0x334c670837705d6 0x118c22186b10bfa 0x17dc3f68a13113e 0xdf443686b3099a)) (q (w 0x20e434c878f0ed6 0x178467b87cf0076 0x9e3b5837d10da 0x9e013876d1165) (w 0xec41c8ced1159 0xb5a0a9ccf70f9e 0x9c0a9426d976a 0x54e62388d4804f))) (q (q (w 0x110e013841f912a 0x346427a824f1395 0x143c18488b28a1f 0x34c07387ed0f06) (w 0x9c44a82b501ca 0x20e415accf70f9e 0xc2441c450f8886 0x17dc07287ec8bef)) (q (w 0x22cc2fbc027112a 0x54a287c50f1982 0x2254287815385d6 0xad41f2450f804e) (w 0x54c41c8443056b 0x1bea3b5c027112a 0x1dac2fe825514aa 0x1f3c0d3844f069e))))) (q (q (q (q (w 0x22540a9883919ee 0x7c4003476b804e 0x171c2b485430096 0x1bec3f6823f14aa) (w 0x2ea40a58cab188a 0x190c322860f0916 0x225422788590bfa 0x1f3c410850f004e)) (q (w 0xad415082f719ee 0x260c3b58315062e 0x54c41c8443115a 0x20844598027112a) (w 0x1e459850f13da 0x9c4332867311d5 0x1c1028699175a 0x1e4598027112a))) (q (q (w 0x208400388fb113d 0x20e467b87cf034e 0x27b4013889502a6 0xd242fb88b30a1e) (w 0x1c0a98838800f 0x2312003c027112a 0x9e341887f150a 0x20143e0821f1181)) (q (w 0xa7c1938cf713be 0x31120a9c00705c2 0x198c46a896d017a 0x20e400382e102a6) (w 0x2f401d841e817b 0x1c1708cf70f9e 0x2f62ef894a800f 0x7cc66084f91b01)))) (q (q (q (w 0x54e1dd80071012 0x202215ac5dd0739 0x54c0f98317800e 0x107e1528d1682a7) (w 0x862221c6a519d5 0x48a10cc2e503ce 0x1f5204ac121012a 0x9aa245c03b1582)) (q (w 0xbe41ad82f50d42 0x1f542458cad0b7a 0x126c37e426b8076 0x143e3448ca68917) (w 0xa34245849b06b5 0x146c04d448b85ca 0x126c0e583608137 0xea439e85ae8b7b))) (q (q (w 0x1b1c32b868f08f2 0x151a2d7c51b12fa 0x24c2a6409d813a 0x10041f140918122) (w 0x17142d78bf50786 0x83430e83a3023e 0x11e42d384290a8e 0x269416182670cae)) (q (w 0x1b1c34788b90202 0x1a4401e84751b16 0x85a049c51b12fa 0x10041e180510002) (w 0x23a420a87050e56 0x151c049812900f2 0x169c08f84290b8a 0x11e410682670746))))))) (q (q (q (q (q (q (w 0x1a44347861d0586 0x1b1c4d281010cae 0xf46c588b912fa 0x65e1851b08ea) (w 0x167c3e687011abd 0x14618f88d4807b 0x39c3dd8ce10f6d 0x24fc3d8409381be)) (q (w 0x164440141018e3a 0xf0e3fe87b30fee 0x20cc45582fb0f91 0x171c1e185c711c6) (w 0x23ac44745918b96 0x1a6446a8929040a 0xbbc3db45af8542 0x16be2d785f785d6))) (q (q (w 0x190e3d982fb0fe1 0x24c26445af8b5e 0xbdc2bf8677018e 0x24e34c82a10fbe) (w 0xc542d785810c86 0x1ae415c8475003e 0x3092063c0010636 0x13260f9882d19ae)) (q (w 0x2f9c660860f1561 0x132417d87c30dd6 0x31e000831b018e 0x132632a85a51711) (w 0x15fe0f98bb31065 0x1bac17d8bb30f91 0x28443db45a58afe 0x190c150809302ce)))) (q (q (q (w 0x6ec2e285c70b4a 0x358c15e82c10992 0xc6c18a851b1352 0xae423a801f0002) (w 0x7e06384450d72 0x11e2049cba50375 0x31e28d865b0992 0x11ea049c093058d)) (q (w 0x2e220b3c65f057a 0x11fc16386570b4e 0x7c07d816708f6 0xb6200fc0010a36) (w 0x11ec32b8b890c3a 0x59c163820d003e 0x3ec23f83a30002 0x2efc08f41bb8a36))) (q (q (w 0x152a15ec20d0582 0x3045a6409d813a 0x169610e83f08183 0xa341af818f187d) (w 0x23a22d7c7b70dd6 0x27422284611536 0x6ec17d85ae8cab 0x146c00083150636)) (q (w 0x5a4633857e8df7 0x6ec2d786fb16f6 0x418a831b003e 0xc4463a401f8a36) (w 0x11c4e881ff0fb2 0x7c4038313029a 0x11fc0768b888377 0x1141e180fb02ce))))) (q (q (q (q (w 0x1a24000851b08ea 0x1b2a076c01f100e 0x3b40dd43c3899a 0x3b62c083b508ba) (w 0x2baa0ddc9171315 0x358c6c28bd1013a 0x146c22284db02ce 0x1a2400083210646)) (q (w 0x27430282968aff 0x1eca2d7c2d11566 0xaf416380fb01b2 0x18740b3861f0276) (w 0xb042d3847e8c0b 0x59c06385c70126 0xf8a365c51b0002 0x1b2c3f983210c0a))) (q (q (w 0x138c26884df0fa2 0xc8c28d8b890b5e 0x200c34480010642 0xed42bf87fd01da) (w 0x1fcc3be801f100e 0x109c25c822281db 0x2acc2a381510bca 0x146c27188f5033e)) (q (w 0x328c11141518d12 0x17941ef842701f6 0x2acc2a5809d0a8e 0xc84191831b0a36) (w 0x5a415e419f8002 0x88c07d861f058e 0xc84191831b07be 0x18740b3877d0fe6)))) (q (q (q (w 0x6940dd87b2857b 0x1fc418a818f057a 0x137c268851b0636 0xc8c1908151033e) (w 0x1fdc3448b890002 0x201c3f9877d01da 0x6f40dd419f803e 0x23ec3d941bb8fe2)) (q (w 0xc6c18a819f0376 0xc8c19081510fa2 0x1fdc3448b890002 0x201c3f9877d01da) (w 0xbb421140ed803e 0x67c56187cc833f 0xa8417c81410f4a 0x1a1c32b88370fd6))) (q (q (w 0xc5428d8b8918b6 0x67e000831b003e 0x20b441984db0ef5 0x7c41b80e51652) (w 0x1c3a0ddc0010636 0xbbc3db8b3301ca 0x1ae42a087d50376 0x6ee000801f0636)) (q (w 0x136c3e642bd85d6 0x6f435586f5158a 0xc5428d898b051a 0x40cf86bd003e) (w 0x67e07282bd0376 0xf8e0698c2911a9 0x1f9c28784238fc2 0x67c3f582a11422)))))) (q (q (q (q (q (w 0x67e00f81bb057a 0x146069831100a1 0x1420a8c15118b5 0x23d2028c19f003e) (w 0x20b4449898b031e 0xc6c18a851b00a2 0x1460cf801f0002 0x35ec23a8d8b02a1)) (q (w 0xbac41b41518a36 0xc84191831b02a2 0x5460cf801f0002 0x146c02884dd186d) (w 0x1982028c151033e 0x151c26483fb082a 0x2f4432a8461013a 0xc84191844509ba))) (q (q (w 0x59c6bd84751b16 0x24a0a8c51b0002 0x2bac06385a10b4e 0x146c0b383210646) (w 0x1f3417685908127 0x2acc02285ad106e 0x10b41ed83ff0852 0x11e452682c10cb6)) (q (w 0x7c18d8093156e 0x54423a8d8b00a2 0x1d2c2a5819d0a8e 0x35ec190809d0252) (w 0x4191851b01da 0x1f3406f88928253 0x152c0ce812918b6 0x3b40a8801f0a36)))) (q (q (q (w 0x37c5da87cc8253 0x54409484e31126 0x224a094c0ed003e 0x97a0a8c7eb01ca) (w 0x1cb42f585e503ca 0xea439d873f037e 0x44a0cfc2c70b4e 0x13242f383a90e7a)) (q (w 0x13440cf84770cc2 0x274048809b09be 0x3b402883210126 0x59c23a8d8b0d12) (w 0x14628d8c5b0002 0x1f82048ca930f85 0x26e06b809381be 0x24407d8051156d))) (q (q (w 0x3b400f81510136 0x35c3e640918252 0x7c5e880510fd6 0x24456280ed0252) (w 0x79446f40518a36 0x195c3958b890b4e 0x28e423d847f00f2 0x146c3e680fb0bb2)) (q (w 0x7c00083210646 0x14415c82950f02 0x142048c051061a 0xbc44c5409b861a) (w 0x6f4076c31501af 0x20dc4498b030fd6 0x7c000831b0136 0x3b441b409b8122))))) (q (q (q (q (w 0x244000831b003e 0x5a4110823c81db 0x4a60f6828905e2 0xe943c682c1156d) (w 0x31c17883ed10d6 0x237c0f682890252 0x20dc048805111e2 0x3b400f80010636)) (q (w 0xbd2000c051061a 0xbfc3ea401f8292 0x2440e5825a8123 0x1faa063c00103e6) (w 0x31e06380ed861a 0xd2424d8cad0fa9 0x1f4400082ed0396 0xc1c3ea4129818e))) (q (q (w 0x1e1a0a4c7eb0252 0xbbc49480cb01b6 0x1f440a481290faa 0xf2c66040c7818e) (w 0x1ec4000803b0ac2 0x284c2b04129818e 0x1f5437586b3099a 0x4a600086990252)) (q (w 0x34c05f826b0fc1 0xbac49488d50206 0x1f5400082a10f62 0x4a43f58307018e) (w 0x4a624d8cba8207 0x211c19183210129 0x3ec08187d1174e 0x43bc80c70f62)))) (q (q (q (w 0x157c0c5853e818f 0x155a081c3e9086a 0x1e9a0a4c3ad0872 0x10e42534167887e) (w 0xdca0cfc55f0ab6 0x6dc04541bb88a6 0x196c23e41b78392 0x14e20f2c3a50f1a)) (q (w 0x36ac3b7425b8976 0x304406687890ed2 0xc9c06b425f8072 0x21fc1ac41318262) (w 0x8ec15ec05d04d7 0xb1e17483570b9e 0x4dc02e823104d5 0x87c47882e90262))) (q (q (w 0xb341ac4231858e 0xba408587a511e2 0x8c6163821f0462 0x8c400481b50b9d) (w 0x9ae2ee88028463 0x1b603684110205 0x8ac02e887f05a5 0x250a081c23105d2)) (q (w 0xbec435422b9262 0x7f4163c7f7061a 0x80c16343578462 0x218406683570ed2) (w 0x1d245e342c78462 0x55c459435796e2 0x8c20abc32f0dd6 0x2f0410c432f8066)))))))) (q (q (q (q (q (q (q (w 0xf6e55585568753 0x16f424d887f087e 0x72c118823705d2 0xea61d4846d01b2) (w 0x1ffc18682fb1139 0xb1c11883a917de 0x33410c80391822 0x22b40ab88088753)) (q (w 0x8c40ff81fd10a2 0x21443b741578432 0x33419783a902ae 0x36ac2454157858e) (w 0x28344c7888b112a 0x86417482ab020e 0x10fc03681c68753 0x16f424d887f1186))) (q (q (w 0x214444a8dab0396 0x1e5c0f089e51116 0x8b411b821905d2 0x55c1d480330462) (w 0x1b6118822d058e 0x1b20abc2e90455 0x1e944b7406d8bc2 0x127c02c8c0f115e)) (q (w 0x33449788f105d2 0x71e10c80ef008a 0x1da43c4820d03c9 0x3c43d2896f0486) (w 0x23c41748157181e 0x33410c80ef125e 0x214412f40cd838e 0x334236821905d2)))) (q (q (q (w 0xcc44a040cd838e 0x7744b787a5038f 0x3320eec23105d2 0x3360ee82310066) (w 0x8c40f0c2291551 0x1e5c083832705a6 0x23c40ee80cd065e 0x1b6174806d125e)) (q (w 0x8c410f88f103c1 0x17843b440cd864e 0x177c536876883bb 0x71c3d282430432) (w 0x41c07880cd05d2 0x78603682310066 0x7843b88c9903b9 0x90c03681ed0f12))) (q (q (w 0x86406681c70f4a 0xba40198157020e 0x2a020eec2310262 0x41c22e81fd0ec2) (w 0x71c3d2823102ae 0x77403680cd05d2 0xfc429d406d8262 0x123401984970666)) (q (w 0x55c16989490cea 0x1a0c4f28a0d0072 0x71c03682e7021e 0x8c410c82e9019a) (w 0x40c09782bc80db 0x8c4036823505d2 0x42c19d82d280db 0xba410d815f116a))))) (q (q (q (q (w 0x40e10f808a819b 0x2582097c2ff0fed 0x25ac436813181be 0x1b4413811d00ba) (w 0x19f407c4157853e 0x25843b480070436 0xba408e80df01b6 0x55c14f806d104e)) (q (w 0x1b4413812f118e 0x1b4180882e81f3 0x4bc09887fe825f 0x1b4417889f023a) (w 0x4c606c8960825f 0x227c036882f023a 0x20ba097c12f0fc6 0x309a0abc7ff05fe))) (q (q (w 0x2a8a059cc4d0166 0x4bc17482a90436 0x1ffc438889c838f 0x19f40e382ff060e) (w 0x4be036882f025e 0x24da0e3c4eb0fa1 0x32406a8d570f0e 0xba4341810f1292)) (q (w 0x1f8437387ec8193 0x43c07789790192 0x53c1a540c985d2 0x71c18180c883bb) (w 0x1a0c087894903ba 0x25e400340c985d2 0x47406480df12c2 0x20da003c10f05d2)))) (q (q (q (w 0x28ac2318833196a 0x209c24b8b5b1462 0x20b422f81370072 0x22c077805d0ac6) (w 0xcec18a883903ce 0x20ac4bc8c7b1112 0x43c03682e9054e 0x1e09780070d06)) (q (w 0xd2c4bc81311011 0x1f62064c2e9023a 0x32143e840ef81ba 0x202433e8c7a821f) (w 0x4be174811d12c2 0x1ff433e83ef1011 0x1fdc53686348263 0x90209bc475075e))) (q (q (w 0x1f6410380b30206 0x177c2df8965008a 0x11d4174813700c6 0x42c08380f1000e) (w 0x42c097808a8167 0x17243ac41038192 0xb2c48d881d01f2 0x41c3be847505d2)) (q (w 0x1c05988030216 0x1cca07cc8090192 0x1fdc01bc777006e 0x207402285c70eb2) (w 0x42c3be847505d2 0x2cc4b088091006 0x47406487fd000e 0x27bc3ec810300fe)))))) (q (q (q (q (q (w 0x3c4098810705d2 0x3e2059c0c9000e 0x4744b080b3059a 0x25aa059c7fd0192) (w 0x3e633e88770bf2 0xd5c11d85e51309 0x147407c808d00ba 0x2f1c23f861d0a26)) (q (w 0x22d463283a5041a 0x11d417487f7103a 0x32408580f10efa 0x1c2e286b91006) (w 0x86c05640f98bc2 0x127c02c83d50fb2 0x90a02cc05d05d2 0x1fdc632820d051e))) (q (q (w 0x11d4174804500b2 0x1c05980c9020e 0x207402cc05d1006 0x1c064810b08ea) (w 0x27bc07740f981f2 0xba433e80f910ee 0x2ce05980c9020e 0x87c17488b50485)) (q (w 0x1f646d5822481df 0x18c02b83af0fee 0x1c23a82e901de 0x24ec6d5895681df) (w 0x3bc153833901f3 0x324085810705d2 0x3be00380b31012 0x1b14153831501f1)))) (q (q (q (w 0x3c4174847b0cae 0x2cc404851b0192 0x1642eb40b3800e 0x3bc045805d0166) (w 0x166064810b05d2 0x22d406688410fb1 0x42c02c85dd05d2 0x2eca02cc0c9020e)) (q (w 0x128436f40b38796 0x2cc6af40c980c6 0x2ce2c0805904d6 0x1412066c0d90695) (w 0x3344b0880900b2 0x14cc19240ef823a 0x21dc33786d30daa 0x202433e805912d6))) (q (q (w 0x3bc08e80cd12c2 0xf6c0b0855681f3 0x40e0e4805d016a 0x25243ec820d0039) (w 0xba4096802d18ca 0x1ddc3fb8103000e 0x10fc02280b50062 0x200c23a881d116a)) (q (w 0x2584404867d000e 0x3bc059811d019a 0x3e40e4805d00fa 0x13c42af401d80b2) (w 0x1784064402d8a56 0x1760c084ca80b3 0xd82059c7c110a5 0x912064c49b068e))))) (q (q (q (q (w 0x1bac65840cd8bbe 0x3e627a89c281df 0x13d434b845118c5 0x41e0c5825a8207) (w 0xf7a024c0491591 0x1e7c65c809d0f22 0x1b02085c5170d22 0x15dc05e412d8a0a)) (q (w 0x25e09d8096817b 0x16a42d682670429 0x4c62828364825f 0x79a09bc48f1799) (w 0x157a0b0c20d1596 0x6063728565068e 0xde20e3c6eb0ba9 0x126c37641dd8936))) (q (q (w 0xc601883d683c3 0x2dca0f2c6990e21 0x128400d421b853a 0x1e9454a42258872) (w 0x8ae2738ab28453 0x292c28981670abd 0x7cc5d74167862a 0x8c62898812845b)) (q (w 0x166211ac8b10ced 0x19da11bc047004a 0x3a211dc577055a 0x1341e042418e52) (w 0xeac14d86f907ba 0x189439e8ce70586 0x145c361811304ce 0x17340008ae50642)))) (q (q (q (w 0xbbc03180cc8227 0x5b428f8176819b 0x7cc35840f781ee 0x5de2fe86b082db) (w 0x2e0212dc4f11981 0x13140a4425f8bd2 0x14e2154c6eb07ee 0x4820c2c4c7030a)) (q (w 0xc8c07b42bd831e 0xca417c40f7832a 0xb1e64086b6832b 0x1463f780510ffd) (w 0x26e445809b1029 0xb2e41686eb1659 0xb2a166c1f30fe1 0x7fc05e42e781ca))) (q (q (w 0xb9c37582cc8607 0x1102165c2cb19ae 0x6cc3a042cd9a66 0xc8e134870a85cf) (w 0x118422484470839 0x17344708588864b 0x31a420b432f8ad2 0x11f40b988128663)) (q (w 0x1cac226807902e7 0x99c020812f007e 0x97a03cc3a50b52 0x95452a4339889a) (w 0x213c630435784ae 0x1d5c1fc862909da 0x6fc0f581a10eca 0xb0455a815a86cb))))))) (q (q (q (q (q (q (w 0x113437b803f1176 0xfe1d2881308fe 0x1d5415d83390df1 0x31a40d484ed069e) (w 0x99c393815b042a 0x97c14e80788577 0x1bdc276844d18d2 0xfc28e82bb0e6e)) (q (w 0x29540f8838106ae 0x319413383650c02 0xdec1d285a9149a 0x104197836706fa) (w 0xfe18385cd0ad2 0x1e62158bf50141 0x2e4450a80b904bd 0x33ba05cc3b7025e))) (q (q (w 0x152c1a781750336 0x149c05c854684bf 0xfe407487630e52 0x31a412f834d032e) (w 0x10439b86f709da 0x56a05cc61f06ce 0x4ba12fc1970352 0x5d418c854d076e)) (q (w 0x56c293807882eb 0x1d6c12f834f02ea 0x7c412c80b90e4e 0x104300861f14aa) (w 0xc1c1ab83810ad2 0xdf401f85cd06f6 0x13b41984079865e 0x97c3ab8629069e)))) (q (q (q (w 0x1e40df81eb0eca 0xdf42b4804106ae 0xcbc1b3837b060e 0x12bc2a640798b9a) (w 0xa76634842b0173 0xaee3b3836b0c51 0xedc33081d915d1 0x152c2a684b30962)) (q (w 0x17342b4851902ea 0x2ba40ec812e8583 0x153425883b70cc2 0x1afc35e831b0a96) (w 0xaec39482c10ea2 0xa741f085690082 0xd5c1a7429d8b9a 0x217a14ec32f053a))) (q (q (w 0x6a43a885170d22 0x1e41f0829d032e 0x1e62e685690082 0xa7625b84b30a8d) (w 0x7660ec8b910429 0xaee25a84b10a8d 0x151c0cb83f919dd 0x1a2c34784ed0a9e)) (q (w 0xa7639b829d037e 0x18042f6825314a9 0x198415d81bf0583 0xa742d5838103b2) (w 0xfc03c85a9076e 0xcbc1b3837d06f6 0x7662e685690082 0x153a15dc5690581))))) (q (q (q (q (w 0x6a407440b98172 0xaec0d080b9032e 0xa740ec87290e5a 0xdec1be83670082) (w 0x1e42d483b7007e 0x65e2e6832f0ad2 0xd3c050817502b5 0x29540f8835704b2)) (q (w 0x13b43ab81eb0c02 0x97c2a780b9060e 0xedc1dc81970e4e 0x173402080790b52) (w 0xdec1be83670ad2 0x5bc3da4079865e 0x1f0c54987b28143 0x2dc5c887188173))) (q (q (w 0x28410982c90586 0x10417f80b9000e 0x69c039838106ce 0xa042b48323069e) (w 0xcbc1be803f00f2 0x149a01fc3050b9a 0x85463285ab0c3e 0x88c3008a5503e2)) (q (w 0x3a4394819b0ec6 0x1ce2b485cd0082 0x106a03cc48f101d 0x294c30483c502e6) (w 0x1042d48585077a 0xfc1d285690b9a 0x15a42d4826703e2 0x269c63283a50b9a)))) (q (q (q (w 0x32dc48a83a50b9a 0x2de32188068143 0xa5a05cc6eb0509 0x1b4a04ec09d1972) (w 0x141c31540e984de 0x5be3078d6e82b7 0x27320b9c03b0f65 0x2e2c18e41758d3e)) (q (w 0x79c2dc4197874a 0x1a64204409f813e 0x200c2e687f68337 0x6a60db801a8343) (w 0x76621c85050ab1 0xb6a12fc3070fe1 0x2412137cb5d09fa 0x4ca137c26f0a02))) (q (q (w 0xec445428192de 0x7ec1ba42858f8a 0xa7601d87c8852f 0x64007801706e1) (w 0xb06148864c8577 0x112c5d78c210335 0x7e195801e8633 0x92631082490bd9)) (q (w 0x6a2191c507114d 0x5415b41a98872 0xebc2da80bc802b 0x2f622784530376) (w 0x1d2197c3cb16b1 0xa0a198c60f0c2e 0x27aa141c38314c2 0x16ca0a6c209029a)))))) (q (q (q (q (q (w 0x140469d43398276 0xd9630a8404869b 0xe94398436b804a 0xd36278834c8703) (w 0xea61eb84950089 0x23f21d5c2051a79 0xede1e5834d0c1e 0x30221dcc4350e8d)) (q (w 0xf2c35843b7876e 0xd34307850115a6 0x76a1a6c3cb11ba 0x1bc20edc4390276) (w 0x7b431343bd8dfe 0x24621e0c5e11002 0xe143db43c586ee 0xef61d883bc87b7))) (q (q (w 0x1a646698ca11a75 0x7a412843df8dd6 0x2a5c20182fd0652 0x12f41fa86990542) (w 0xf7c34c85a30982 0xe461c8874e87bf 0x7621f7c70f0ff9 0x1f8a1fcc4f10a56)) (q (w 0x1b121ffc7b101f6 0x126c28985310452 0x100e003880a8453 0x24f2202c5df0b61) (w 0xef2134c26704d2 0xe8c1cb43bd85d6 0x1a6417b440997d6 0x105633d86108823)))) (q (q (q (w 0x65a14ec29d1065 0x37c62c41978ad2 0x106e3c187ba882f 0x27fa213c017001e) (w 0xa744474429870e 0x205401d87b4853b 0x13c456d442b9016 0x1864280895a885b)) (q (w 0x109e00c8426888f 0x26e43bb80371879 0x10f4543403780fa 0x90e14082428897) (w 0xa063de803b10c1 0x224a018c0310169 0x109a05ac7cd0076 0x32b2191cc830646))) (q (q (w 0x117e3d38453839a 0x1e6a23bc46f0b31 0x15ca23cc349052a 0xa4064447b82b2) (w 0xa614685dd05ca 0x1fb223ec4350db5 0x110c45981530616 0x14a42534153862e)) (q (w 0x2a5a18bc5570abe 0x334c30782db02e2 0x1bac66082a117ce 0x7dc15941718d32) (w 0x5c43e880b908f2 0x3b40b8c7cb0fce 0x3b41de87d081db 0x3b417587d085b7))))) (q (q (q (q (w 0x23c04281328887 0x177467888e703a2 0x1f9c3728071040a 0xae454485fd0c0e) (w 0x1fac26d80ed0fa2 0x110c3f682db02e2 0x3b43e8802f023a 0x1fb416d81710fd6)) (q (w 0x110c38a87ec805f 0x1dca017c02f0f62 0x1c649180cb01b6 0x1c40e8c6070fcd) (w 0x5c43f580ed0fa2 0x5c430387ea80e3 0xadc339859a8573 0x284216dc033006a))) (q (q (w 0x117416d80eb054a 0xae43f380ed0fa2 0x782038c5fd00e2 0x1fac01786891572) (w 0x1f6a017c07102e2 0xca419581ed0e66 0x1f9c0178a551412 0x3b43e882a11422)) (q (w 0x3b43e882eb00e2 0xd2c1778100805f 0x1f54038c03b0f62 0x1f8a017c02f01db) (w 0x1fb402480c7035a 0x30c05f832d0ff6 0xbac67083fd0182 0x12634c82a114c6)))) (q (q (q (w 0x7b454581f70fcd 0x1243e882950566 0x12603887d5005e 0x6b43f680c70fc5) (w 0x8643ea40bf83a6 0xbc02487d300e2 0x10fc3d381e08093 0x322038c49b0ca2)) (q (w 0x187413186c3062a 0xbc0b480710d12 0x1c602487eb051a 0x1c4175830d0fa1) (w 0x742038c0490fd6 0x1f4402487eb19da 0x1a240388ab9061a 0x5d2024c0490fd6))) (q (q (w 0x1fb40e980810dca 0xbe076802f0092 0x18c04b8109115d 0x113c0aa40498276) (w 0x306017842280e3 0x34c073878318b1 0xbc3f080c381be 0x170c49c40c98faa)) (q (w 0x31c32c87e30c3a 0x1f4c3f680bf0636 0xa8c17081690e26 0x1f8406080c903f6) (w 0x1f5205fc7d5005e 0x18ba05fc0bf0696 0x9c43f540c18dba 0xbc3f080c3060e))))))))) (q (q (q (q (q (q (q (q (w 0x2463ea80910fa2 0x3264ad860f0be9 0x17f430388a70fd5 0x322076c0910fce) (w 0x1f5450c80c98dba 0x30a080c4ad099a 0x30e33e80df1202 0x1ce43aa830709d9)) (q (w 0x7e4084c4010712 0xbc01f85870b0a 0x2fc2b485c70faa 0x2de20aac0910fce) (w 0x1be409785e9089a 0x1d546be87450e52 0x82c27483b50fc6 0xddc2008109026e))) (q (q (w 0x161c2c2854303e2 0xbc3f087d70ef2 0x2fc2b485c70faa 0x55426680910fce) (w 0x3b6266810101da 0xc1c3f586930b1d 0x322080c7d5005e 0x1fac01787e101f2)) (q (w 0x171c2c28377060e 0x2443f380bf0ad2 0x26421840c98faa 0x69c092854f07f6) (w 0x32424f87b107fe 0x1614076802f0fc2 0x15a42e3858703f2 0x1f9c05f803f0fb6)))) (q (q (q (w 0x32608087d50122 0x1f8406480c30fa5 0x2fc60d87d1005e 0x23343ea80910fce) (w 0xbc3f0803f0fb6 0x1f54080858506ee 0x1f9c05f85690b8e 0x69c52b40c38122)) (q (w 0x113c33d80df0f62 0x10ea064c02f0fc2 0x153c2a583fb0a2a 0x69c06f87b08213) (w 0x322092c02f0fc2 0x49408487e30922 0x7e406189270bc6 0x306c2c385850fa2))) (q (q (w 0x1f6c2b485c70fae 0x40418380bf007e 0x1f5404887e701da 0x21d2061c02f0fc2) (w 0x1fac34980c30bfa 0x1f42061c7d5060e 0x1f5401782ff0126 0xc6c11783e28127)) (q (w 0xbfc3e887e1069e 0x1fb404987b1034e 0xd5c01787d50186 0x24e04887e7017e) (w 0x2443f38357017d 0x1fac67a834a8193 0xc6c3e98315060e 0x3b606187ed0faa))))) (q (q (q (q (w 0x3263ea80c9069e 0x144c3f1848f0ab5 0x3b42b486c70e8a 0x15843f081490fb6) (w 0x1fac05f83cb005e 0x1f9c06187ed060e 0x3240c787d50122 0xdec03941018126)) (q (w 0x31c05085210346 0x123c23687e30f62 0x1f5c289816b0ab6 0x15843f081490fb6) (w 0xc1c3f583cb005e 0x63c3ea80910fce 0x40431280930192 0x1ce05f80c30fda))) (q (q (w 0x1cc36286870ba9 0xf2c076802f0fc2 0x1fb418387eb0126 0x782039c7d50186) (w 0xf8a048c49b08be 0x178457b409385d6 0xbc04987e0817f 0x249c3ba409380e6)) (q (w 0xbc3f086951326 0x30e03987eb0dd6 0x1ac4359860f124d 0x1bac01787e10186) (w 0x1f42017c0730fd6 0xbe017830d0126 0x13fc0174073838a 0x174c4e880bc8127)))) (q (q (q (w 0x940f3804702b2 0xb2c01740bd8c6a 0x6b402440c38616 0x30a063c4990093) (w 0x6ec47f40c385fe 0x36401740c9805e 0x3b63bb808a81b3 0x994024840d07a5)) (q (w 0x18c2f08579035a 0x2b9c41340498932 0x42639181528203 0xaa092c4390261) (w 0x4be1e683d50722 0x1fc2072c0e5005d 0x4de6af813199ca 0x19cc11081690209))) (q (q (w 0x97c40341558cd2 0x556131815482d7 0x5aa0b8c6eb1981 0xc3443540f381e6) (w 0x68e18687fc82eb 0xc3441282fb0efd 0xabc15680d50fb2 0xc343f841d18542)) (q (w 0x290c07487ae83c3 0x185c280864f0156 0xf2c65040ab8796 0x1404689420b8d26) (w 0x268c453422f89e2 0x8ba15cc69316b2 0x105402a82b90416 0x1d1a15cc3cb0d26)))))) (q (q (q (q (q (w 0x183c1e585330a6e 0xee2165c60f114e 0x10541658d130c2e 0x14ac29983cb0d26) (w 0xb6e142882e8597 0x2ac32784a10f4a 0x14cc2958d130c2e 0x10e41e58693082a)) (q (w 0x20bc25082848157 0x8bc055818103b2 0x10e41e58693082a 0x2ae22e84390cba) (w 0x2ac43182cb0571 0x2ae1e58693082a 0x209a050c37d0141 0x111c21641818502))) (q (q (w 0x82c34983cb065e 0x13c42808ada83b3 0xba142cc090503 0xb417382b9860a) (w 0xf2c1058617084e 0x1ada165c85700fe 0xf2c16583230e6a 0x1cd42af42cb8416)) (q (w 0xf2c165846d0392 0x2ce2165c8570416 0xc0456e82a104a2 0x9bc00b80190d26) (w 0x157c01684fd0a02 0xb2c01d834d0392 0x1fc1e5820b0d4a 0x13420c42cb90ae)))) (q (q (q (w 0x12542d58827057e 0x3ec055882f0c3a 0xcf42158121024e 0x208c046831508ba) (w 0x76441985c70ad2 0xedc34983cb00aa 0x1342ea882c809b 0xa042af818f0392)) (q (w 0xf2c10588570596 0x2a4139404d8d26 0x5e43a2808b104e 0x2b6c2fe86391096) (w 0x290c4ad85690b8e 0xa04419882f0abe 0x154022820b03b2 0x187433386930796))) (q (q (w 0x155460440a98c66 0xc043ef8adc8157 0x1404137801713b6 0x2ac2af802d09fa) (w 0x2a410586a500fa 0x4b41e586d50dae 0x34da055c693009a 0x2b743a280890ad2)) (q (w 0x109c25083010e2e 0xb4280826f045e 0x15410586a50abe 0x109a016c6930796) (w 0x6dc0bc8a430996 0x2ac045802d0aaa 0x199c30e86330152 0x4b436a86d705be))))) (q (q (q (q (w 0x82c34983cb009a 0x1360508d36805b 0xb601685531811 0xf2c016849d0d6d) (w 0x9d402681348143 0xdc4250846d132e 0x5c689842706ea 0x185c5aa8019001e)) (q (w 0x14ac24e8b590142 0x1a4c1e5802d0a5e 0xdc409a402d8416 0x64007801706ea) (w 0x1a4c1e580550a56 0x3022050c6170416 0x184c1058d3709e2 0x17f452a80a98c2e))) (q (q (w 0xdc402c40ab8142 0x640078017084e 0x4d610583f9025b 0xec50487170699) (w 0xf2c295810307de 0x28243cb41038d26 0x3c00b89970f16 0x7dc09a81030032)) (q (w 0x17f4016820b0156 0x28405486170c26 0x229a050c20b050a 0x229a054c0a109e2) (w 0x165469b40ab8142 0x6c2e581970c82 0x8bc0d481b7132e 0xb436884830c66)))) (q (q (q (w 0xdbc1b98adb084e 0x6400b837106ea 0x284060883f001e 0xf2c02a820b0152) (w 0x132081c0ab0d26 0x3c00b83750112 0x9bc1808add0032 0x265a026c83f0d4a)) (q (w 0x19ec117804d025a 0xf2c02a80ab0206 0x1a4c05080c115b6 0x1d1a026c20b0152) (w 0x28429983cb0d9a 0x193a02ac04d0a6e 0x8c2074c63301d2 0x20fc2978d13088a))) (q (q (w 0x3a41e789970182 0xf2c34980a100aa 0xdc402685330a6e 0x5c00c800f06de) (w 0x2a40168adb084e 0x229c05081af0416 0x1404055402d8142 0x1364cd802d805a)) (q (w 0x9bc18583bd15b9 0xb410584f10d4a 0x1a4c359804d0c2e 0x11b45af402d8796) (w 0x12841e6404d87ee 0x26d44cb84390276 0x2b8c2fe81f70842 0x3c00b836f06e2))))))) (q (q (q (q (q (q (w 0x185c02682750032 0x2b741768cac809b 0x72c30b83cb009a 0x7140e380ea809b) (w 0xa3415b80ef0cde 0x7b40fb8add05d6 0x13457185fd136a 0x15630b800f002e)) (q (w 0x5c1b883750ebd 0x28630b800f0032 0xd1c0e680650e99 0xa3417580ef03b6) (w 0x319c0b7406582d2 0x1540508c6f00ca 0x185c571800f009a 0x1560e58a68809b))) (q (q (w 0xfdc39a89fb1a6d 0x265c35b87cb099a 0x1341e5828d06f2 0x161a026c04d00ee) (w 0xde203bc56b0c02 0x15d415a40a1851a 0xeea054c60f07d6 0x13602680ab8796)) (q (w 0x219c21a80a9132d 0x171c2b880a10ca6 0x1342e283cb0b96 0x17344cb40a9851a) (w 0x144421a8d370183 0x17141e580a10ca6 0x2a44b8828d009a 0x319c03287d881d3)))) (q (q (q (w 0x1da43af805918de 0x5c14b83710b9a 0x185c5718019001e 0x134054897101d2) (w 0x185c0608ae280b3 0x17144b882a90d6e 0xf2c02c83f7009a 0x15c4050886680cb)) (q (w 0x2ebc03285cb0b8e 0x1341e5805907ee 0x1d42c58774809b 0x54c02683cb0156) (w 0x7e4357402d805a 0x171c4a68585009b 0x1663c288230ad2 0xb2032cb7f02a5))) (q (q (w 0x3312016c3cb04b6 0x14a420940a18bfa 0x10fc148864e8153 0x30605a88368157) (w 0xba013c2e5004d 0xb443540e989ee 0x3be1538cfc81d7 0x19c2081c4f9005d)) (q (w 0x10f4160412d83f6 0x1fbc0008d64826b 0x2274000881e82f3 0x65e27a822c831f) (w 0x6be2bb82011295 0x6de24a85290035 0xc9c6608cd3193d 0x1b0a0e2c699054e))))) (q (q (q (q (w 0xc543d383510896 0x98c13c811e838f 0x24420e4c28906b6 0xb3432441d985da) (w 0xa3424d805483b7 0x2acc2fe80aa80ab 0x157c36184cd0c3a 0x7342428229062a)) (q (w 0x2ae344849b087e 0x736272860b0d51 0x54a0fdc66f1465 0x19432642018a5e) (w 0x54a032c439024a 0x30c3fe41258a0a 0xcc44de82b88417 0x144c28d83e51116))) (q (q (w 0x69c2a7854d099a 0x224c1a48961005a 0xc6c06288148453 0x3164498699062a) (w 0x9c430980fd0f0d 0xae460282b101c2 0x170207ec8930d32 0x1d41ab897b02d2)) (q (w 0xd3c13f800d0662 0x30140d380fd111e 0xa840628ba1070a 0x8a421286990692) (w 0xb440688930572 0xfba006c3071126 0xc1c44986dd05fe 0x1ff2006c00d02a6)))) (q (q (q (w 0x3543d940c5861e 0x331a06ac00d0076 0x3f61fa86dd02de 0x17ec0a2857d06e9) (w 0x3f4403422985fa 0x22c05380a5060e 0x3401d896102a6 0x1fdc36e83c081fb)) (q (w 0x13ac17e89fd03c6 0x2b7443c81470ffe 0x2584401815301fa 0x74418388070d32) (w 0x1a4006803b0f66 0x3672034c08b014a 0xc1c403824f010e 0x3401d87b309d6))) (q (q (w 0x51c0ae8a1c810f 0x1a64034808705fa 0x1ecc0e88307100e 0x1f62034c00d0076) (w 0x21e2088d490496 0x1fc4b0815310ae 0x3401d87b303a2 0x258442b8152814b)) (q (w 0x1a403e8141128a 0x7441838807014a 0x354006803b0f66 0xc1c453880680d3) (w 0x3401d896102a6 0xc1c403850d0c2e 0xc1c3078806814b 0x57612784ea81fb)))))) (q (q (q (q (q (w 0x25840a9862d0451 0x57407e800d0076 0x35434c80a515ba 0x7440348925197e) (w 0xec18388070f66 0xcfc0434069801a 0x201c4b0815300d2 0xec3d981d1060e)) (q (w 0xbfc15c80d5001a 0x21e1f5845a80d3 0x54a052c4351891 0xb9c01740d58a56) (w 0x18d423a83ae81fb 0x177c1d54007800e 0x746016883682bb 0x320f1c00d1059))) (q (q (w 0x1a0c2f842299152 0x8c62ed8d1e845f 0x1d32127c28f1371 0x1774171425b82d2) (w 0x4e012801284df 0x3320eec28d03b9 0x11c0a640cd840a 0x2fe14780be829b)) (q (w 0x280a138c6a308b1 0xbbc37141e983d2 0x9fe34486c284e7 0xdaa0d4c4a10351) (w 0x15bc1244281808e 0xa161b3843a8493 0xa0a04fc007013d 0x1b4014428389ca)))) (q (q (q (w 0xa262b485428053 0x25201bc28f006d 0x25d4192409595fe 0x19609d8064851f) (w 0x54a001c0030009 0x124446540058d26 0xaa634f81528523 0x54a15ac67d02a5)) (q (w 0x1a6c0a942b98cf6 0xb0634e8152857f 0x54a0e9c1d302a5 0x1b940a942cb8dba) (w 0xb7e19e8152859b 0x54a171c6cf02a5 0x18b40a940818102 0xbee319815285cf))) (q (q (w 0x54a180c33302a5 0x14d40a9431b865a 0xc961a281528647 0x54a194c34302a5) (w 0xcdc0a9432b866a 0xcbe1a08152865b 0x54a199c33f02a5 0x14cc0a943358762)) (q (w 0xcf636b8152866f 0x54a19fc6d302a5 0x1b440a943418daa 0x10e35c804282a7) (w 0x14ea1a1c6b90a79 0x51401743458d72 0x5060a0802e828b 0xba0a1c143005d))))) (q (q (q (q (w 0x14340174147828e 0xd5e284802e8697 0xba067c0cf005d 0x142c01740d181a2) (w 0x6f60de802e86cf 0xba0e0c1c1005d 0x38c01740e181c2 0x6c60d8802e81c7)) (q (w 0xba1b5c4f3005d 0x70c017437b8a06 0x6ce0d9802e8387 0x73a017c163005d) (w 0x293c5a4414f829e 0x22d451e839482c7 0x17842ac817f01aa 0x22a0e7c4390292))) (q (q (w 0xe04040438985f6 0xbec19f43818c3a 0xeae45a8a768723 0x20a1d8c8b517e5) (w 0x2943bb43b782d2 0xea21dcc8b50bc2 0x22d41dc8061014a 0x2962f084390116)) (q (w 0x144c100831d105d 0x99445f882e863b 0x40c56d43a38746 0x38406787f48753) (w 0xef630e833c8773 0xd121d4c34b0751 0xf0624483458312 0xcfa19dc33b0685)))) (q (q (q (w 0x77c313434385be 0x1120efc2f304a2 0xa4445140458932 0x113c24782b90402) (w 0xbce04082d88523 0x360a1e5c02d19c9 0xf3e34c806909ea 0x22c2077c15901dd)) (q (w 0x24e42488bd301ba 0x5e400087ff035a 0x1a6407787ef005a 0x4b4038417988a2) (w 0x4b624884f502f2 0x15a42e38a3b0b09 0x124407c8377025a 0xb400087ff09ea))) (q (q (w 0x106a07cc6991006 0xc14318814b01c6 0x2e6c01f8493035a 0x43ff80f90fee) (w 0x13d422883e9005a 0x4e41a740f99006 0x27a433c412d834e 0x1ecc0d3812d062a)) (q (w 0x12a2096c48f0926 0x3bc2b3812d003a 0x1fbc153802d007e 0x200c07c81a11736) (w 0x11441f487f7079e 0x4ec57b401d89ea 0x5bc37582c6807f 0x3be3fe87f71006)))))))) (q (q (q (q (q (q (w 0x2b9a07cc34b0d6d 0xc2c07c412d83ee 0x4b42b88d370273 0x4e2096c6eb0336) (w 0x3bc096883f04ea 0x4e2096c6eb0336 0x3bc09689970c2e 0x2f9a077c6eb0336)) (q (w 0x27ca096c6eb0c2e 0x35844cb413982d2 0x3bc387812d1a6e 0x3be4b886eb0336) (w 0x4b617881bd06c5 0x1bac0bcc1030d65 0x7dc51142758d2e 0x2184016827509ba))) (q (q (w 0x1bac0cd80ef10ce 0xbac292835a84eb 0x1fdc35986b1058f 0x1a5c375828d04ea) (w 0x40c35b427581de 0x1ac414682c68697 0x1bac07786970d66 0x2804050834a858f)) (q (w 0x3bc0cd82c71006 0xb413a86eb07de 0xbf458682508143 0x66e1fa81470296) (w 0x1a5c375830b02f1 0x4b2050c0ef0142 0x89c0ed40ef851a 0xc6430980250d0a)))) (q (q (q (w 0x30a0bcc02d0d32 0x1ac213ac0a108ba 0x141c27a8b4b02de 0xa8449c42c795be) (w 0x121c66880010f12 0x330414b81bb0d5a 0x183c00b800f0032 0xb1c01687b90c2e)) (q (w 0x2eec37580a104ea 0x2bd2050c6eb0142 0x6ee68980010ebe 0x19b423982bb0922) (w 0x1acc1ca86170cd6 0x2eec0168c710d6e 0x1c41a2848084eb 0x33440ac81c48633))) (q (q (w 0x6418c8d130002 0x141c34c86b10c1e 0xb43758bbb04ea 0x6ec01641c58142) (w 0x62c0bf835e8377 0x31c0458963091a 0x98c3af8777051a 0xf9c0dd81ad0672)) (q (w 0xfcc14b837106de 0x31e05086eb06e6 0x10cc09cc6170271 0xe2c09c800e8377) (w 0x3a09cc13b0dd6 0x31c09c84330776 0x62063c0a10dd6 0x28437583bb0376))))) (q (q (q (q (w 0xeec0dd80168273 0x4e406380a10dd6 0x4441d080ec818f 0x16dc005c9630016) (w 0x4bc3978593094a 0x47c131863f0c7a 0x2846a7813b005a 0x12f435883e9038a)) (q (w 0x1bac34b86b30976 0x126400540ed818e 0x2e14683e914fe 0x1f401b82f10235) (w 0x1f40bd808a80fb 0x7a005c28d0016 0x129203ec3f51752 0x22c01b8a7d05e2))) (q (q (w 0x884005848d00fa 0x2846a7802d0e5e 0x1acc25d84bd038a 0x3b406386eb0d2e) (w 0xf3401583d48017 0x4bc21e895c8057 0x4ec01682f1094a 0x19a40e280a11a9e)) (q (w 0x2c35984c1035a 0xde06386eb0d2e 0x10f4323894f0115 0x12944788cac80fb) (w 0xdc0e4807d025e 0xb400581ad0d62 0x2843758d4f0276 0x2e0638697038a)))) (q (q (q (w 0x98c1498a4f0115 0xf2412d807c806f 0x5f409d80370ca2 0x1bac146836306b6) (w 0x1bac358800b0142 0x7a01bc0c70d2e 0x7e1fa808504a2 0x1f65d482770209)) (q (w 0x2a5c4ae8351007d 0x19a403d86b30982 0x2fa03dc6970dd6 0x257417e807f03be) (w 0x1304359407f851a 0xfd4375813b00fe 0xd4c018407f8d2e 0x130404582f5087a))) (q (q (w 0x1acc02d801f00fa 0x19cc0aa88b1055a 0xa3417884a500fe 0x353c09d802d00f6) (w 0x1a5c1fa81c50dd6 0x2840058265018e 0x62402e400b806e 0x185c21b864e8063)) (q (w 0x5c14b83b6806f 0xdc4b8800f0576 0xcb43d2832b0116 0x2040e98005067e) (w 0x1aca01bc6eb0016 0x140a980370976 0x1bac005808103a6 0x17615d8082806f)))))) (q (q (q (q (q (w 0x74c33582c1057e 0x1f6175809080f7 0x1fe15a83010681 0x34da042c2b502a5) (w 0x2b6a050c2c1057e 0xbec19e40c7884e 0x216092808481db 0x1ec08481d300b9)) (q (w 0x62c2ff405d824a 0x74c0a9833f0a6e 0x126c483410582d2 0x22a084c5e10872) (w 0xd8a088c32d0656 0x81430d411b80e6 0x37c3e38ace823f 0x9141f680cb00ae))) (q (q (w 0x4be559883680af 0xc2405a41398452 0xb408f805682ab 0x186c31f85ef0c72) (w 0x47e20785ef005a 0x5c3e382050985 0x186c31c84ef001e 0x3e2f7802d081e)) (q (w 0x5ee0638a8d0235 0x5f61ed803b025d 0x5ec0c4c31106d5 0x3c20785ef0c7e) (w 0x304016811f0c76 0xb408f800f0122 0x1c3c54480c0801f 0x133401680c709de)))) (q (q (q (w 0x17bc31d840f0bfa 0x3c175800f05de 0x15e2ee8056801f 0x126c2a880ed068d) (w 0x47e15a834281db 0x1e610082b900f1 0x1be410a844d01fd 0x18a40fc87670e52)) (q (w 0x1d1452a81d704ce 0x1e444e8c65074a 0x21ac08280390ad2 0x17f401687a910aa) (w 0x17cc2f78311024a 0xb4207861b0bc6 0xc6c19e40798126 0x1e418888aa81ff))) (q (q (w 0x54a03cc093005a 0x2e1a0bdc2010572 0x22ac44985cd06fa 0xc3c1b541bb90d6) (w 0x16340fb83ee838b 0x7262fe84cd170e 0x7241be830d07dd 0x17f403c81bb024a)) (q (w 0x265a0e4c02d099a 0x1fda0ebc2c1057e 0x17bc0078997038a 0x13342fe81bb081e) (w 0x77e03c81c9005a 0x5ec4318a9d10c1 0x49420781d703be 0x4120e4c0790392))))) (q (q (q (q (w 0x1714629808100f6 0x416092840f0392 0x13340bd8a131131 0x28403c888f024a) (w 0x200a050c40f020a 0x17bc0078d37038a 0x1e40dd81050142 0x103c2fe84cd005a)) (q (w 0x2861868adc80f3 0x1e4306840f0312 0xc2c1b54105801e 0x4140c4c981100e) (w 0x41603c802d001e 0x13bc19e831b03c5 0x71608281250976 0x24a0e4c02500b9))) (q (q (w 0x18340e2883f0622 0x224a0e2c40f00f2 0xb40e2898109de 0x284c44e41c580f2) (w 0xdac0bd831103af 0x494266802d097e 0x2b6a0efc1c5020a 0x204c183851301fe)) (q (w 0x7140828125088a 0x77c4cb802d16ba 0x3fe03c860d081e 0x61c0638301022d) (w 0x120c2468497067a 0x5c15d82010572 0x344c07f81c8822f 0x5c1ba8373022e)))) (q (q (q (w 0x4140ef8c410032 0x49420780790c1a 0xd1c19580ec802f 0xcdc197833c80f3) (w 0x5c21c81250762 0xb40508b5c81db 0x3b400785ef081e 0xc3450987fe8143)) (q (w 0x3fe26681d7099a 0x3fc1f7830f1125 0x10e40988079036e 0xdac277802d001e) (w 0x49407680170142 0x13bc1b581a902aa 0x3b417d80a10976 0x3e0168125002e))) (w 0x361c2803b0019 0x3ccab31125 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(1,17780534069264881301672475809391337476),(2,16980598910),(3,1031434278112796774),(4,140750441865376),(5,139101173964902),(6,116558434132033),(7,130306959982688),(8,1153051262348558529),(9,1153050712592744550),(10,7859177767695942041664),(11,1067474621144481888),(12,128657491853475),(13,9445732883617782431840),(14,626463856426240114336584966196),(15,120409476579487),(17,855785096552530022),(18,15638241382),(19,968380035039117456),(20,8449509611800073003104),(21,574473094970082798742581878982),(22,2072672),(23,990879889287643164),(24,9224362949183414722711),(27,16980123750),(28,13423403111),(29,5704785945),(30,8449347444274429960216),(31,9445804932963335544934),(32,57181517660167),(33,1076488965479981159),(34,977391633413906535),(35,15369789542),(36,968384433689403494),(38,32946955232161787170406406),(40,7896026217644439642164),(41,1188989885118226436),(42,12953264224),(43,8449437547608025628825),(44,564558690153959099783505772562),(46,589330189420595642534363709536),(47,905319193217540233),(50,71334039741081364019806302),(51,12282405027),(52,14228553793),(54,12953510041),(56,968391031363125350),(57,106113677393948),(58,9335106463470297022591),(59,58830852235300),(60,9298113846096853434452),(61,9261337509270549151846),(62,12953493600),(63,9445858987704877244542),(64,16040050790),(65,9076870068534930620518),(66,9224444015624162623584),(67,1044961022799683789),(68,139103590695093),(69,11678236816),(71,1062977070777671843),(72,12953518176),(73,121510329843740),(74,29016581061174612428267542),(75,118210990202982),(77,7896161326732772384852),(78,172883715272948066174305816511253284372486),(79,9076829518543279546470),(82,77378816525725681314488416),(84,77379370009135229238321248),(85,7932969226146306564192),(86,1044950024864448657),(87,163424709612943488351884935172),(89,74658179952714309864571032),(90,1135023664531472449),(91,810716106943004696),(92,16980123831),(93,382836206641291283),(94,1126025815219691622),(95,140753461911697),(96,1135023667216056444),(97,16979230773),(98,954862085438341149),(99,1053962173263904920),(100,8117540287060575813660),(102,1031434827734581401),(103,12147908636),(104,14295392284),(106,122610244370528),(107,106115624075417),(108,14295441436),(112,12147793948),(113,14295277596),(114,14295670812),(116,121510733455388),(117,109959485063240),(119,140750441619484),(121,138551351476289),(123,572010482681241625),(124,1153060608667131932),(126,95668316930076),(128,7379562376143317762084),(129,139103053766684),(131,1004424227301351521),(132,130855374168160),(133,2576106207840035049013672077885446),(135,959365687548477468),(136,106115691053182),(137,11602029736067659326807038243826720089420366741510),(138,7932955736791659724959),(140,963857191877664914),(141,9445602261634254635036),(143,1153058959533727870),(146,17248010336),(148,106115624075360),(149,1736771),(150,1153027619291340828),(151,9298023774104306024512),(152,138551351476288),(153,819750800901554279),(154,8781713156154645291153),(155,16913006772),(156,9298113881832256536668),(157,15638012006),(159,1135006622772330524),(160,10671579164),(161,120407194820636),(162,10403078172),(163,14698111004),(164,9445723874768790487136),(165,1794195),(166,1031434827734229094),(167,7084274890716094791709),(168,1135006620221866012),(169,9445859000902036996222),(171,117660630548566),(172,16577388646),(173,1139548158974075073),(174,1031448573240746165),(175,8560320675683251912867),(176,824250548412547173),(177,1107996021601263782),(178,124256559333539),(179,633891798155496993303129202784),(180,1908838),(181,138551351476276),(182,139105000063029),(183,1139541012483833908),(184,16980345025),(185,810731501515186228),(186,138551887462453),(187,140754468946029),(188,1153060608197328998),(189,9445858996502446194784),(190,76169410870062912071499861),(192,954873085051469896),(194,122609909063777),(196,76171071423858399117279328),(198,9445872513890881675300),(199,9298122883533953269857),(200,30238650376217),(201,38387232159450402956763158),(202,1126006021661515930),(203,1139536614504702005),(204,8707908163813707055189),(205,619036216153544271450866909212),(207,633892403614634591978979000416),(208,1026930678283706420),(209,116560313163860),(212,9445732875369163464800),(214,16577650790),(215,8560320691627378516131),(216,106113677910044),(217,88521357131804),(218,106114751668377),(220,106113677910112),(221,76170739305892330049732700),(222,106113677860892),(223,1769972933713297474),(224,106113677795356),(225,88520417607708),(227,633895425228112766615583449210),(229,106113677860960),(230,68727664713805),(231,5192883708612338930402480419225696),(232,105561438552128),(233,16576921702),(236,140750441848985),(237,77380034168492422027870305),(238,129755862540384),(240,105565196886080),(241,14228652116),(242,9335160512713541959782),(243,12282290278),(244,1031449121184374938),(245,1806001730732261442),(249,17249050677),(253,1130507972424163494),(256,122609975935072),(261,139102449467476),(267,1324114368627269666),(268,12953509990),(269,549493036313665555),(270,11208515686),(272,11745419366),(273,262470491963644309505084358662),(274,9445732875368223940704),(275,16040943718),(276,14228119617),(277,572025879401242653),(278,139103590645813),(279,968378385838825619),(280,125907840344228),(281,130307899932826),(282,9224480046622621450372),(283,125907236061286),(285,1126035162142490787),(288,1328587180855132166),(289,70124486759219518130684007),(292,549498535348592687),(294,129205569732783),(295,140753327693969),(303,105565196886068),(304,1004350551364132889),(305,16040452198),(306,118210990497894),(308,61026586763311),(309,128105185050676),(310,247617327444445470081857822726),(311,15772459189),(312,135255098613907),(313,8449563648396920823910),(315,16040419490),(319,69827377872958),(320,1153052361860161638),(321,68726255427661),(322,32039855012065095822385156),(324,486445941273698309),(327,262471096758640558237613604868),(328,968391027940376672),(332,9335119975917640220700),(334,1026937276159164516),(340,2056318),(346,16577388670),(348,16577650814),(350,10804731926),(351,16846250110),(352,16846119038),(354,7969961829224621981798),(355,1153060607123423284),(357,17249050750),(358,17248559230),(360,68726658211932),(361,855785096552431766),(363,2028481146727829771642927361236998),(364,130855172620390),(365,963886881375977558),(366,1031442525658071142),(367,12819292286),(369,131406606360702),(371,16040943742),(377,108862792253542),(381,16040452222),(384,106115691372670),(385,125908377215139),(393,1031441426146426982),(395,5192841618348624176098336503431264),(396,65894390228326215200850017),(397,12953575550),(398,552179290609664534924084453440),(399,1135006622973837436),(401,122610245099646),(402,105015642677374),(404,105015642808446),(406,106115691176062),(408,1139541012483932287),(409,12819226750),(410,141300197212256),(411,122606217838688),(412,1071980970558169190),(413,8228211732210359722081),(414,1153052361390276734),(415,9445859000902036734078),(416,9445859000900962992254),(419,106114550341728),(422,139098422247448),(427,121510330736668),(434,9445804950009323208909),(435,139103053717532),(436,14462819345579271913478),(437,121510732496924),(438,4686026990258655608860),(439,108312768168068),(442,124805442584708),(444,1153051260469248096),(445,121509792972828),(447,50583239729157),(448,1076429586952806473),(450,83571407069208),(452,131402243899518),(454,4371118938472626196593694367759398139850702852),(456,9445859000898815385726),(459,574464024742419781414476505113),(462,71335183677961896250147016),(463,626473226818885799868974383206),(465,497712046936257836510888779801),(467,179226167279687),(468,9335106465118758109212),(469,633895425966095133300089233566),(470,119311307448416),(471,14362935495),(472,1153052360450842782),(473,163421989087109479419942584324),(476,864790645129609244),(478,1153043563149246575),(479,130299040931876),(480,4990024949650259334720143267717217),(481,130306959990909),(482,108308405592093),(483,970583378695953333385852747782),(485,105559559241781),(492,15053020599040051159106),(493,105563317854232),(494,262473817026188621641226010630),(495,9335160492920386289688),(498,16980476124),(499,112710814679172),(502,905324691983728793),(503,140751716122676),(504,120407396073604),(505,129203489095812),(513,864775246866546742),(514,125908377215129),(515,1153052362061488304),(516,70122383470058209267867673),(523,117110136389656),(524,255035597656455968619560566788),(525,729666712316706881),(526,262470491963644302907209203716),(527,9224480046622352777363),(531,1053962173263577153),(532,468429892288282629),(533,954868686333870134),(535,1837537374759501890),(540,14027399264),(543,14026940512),(544,941364485729419361),(553,1153027619828146272),(571,8560320698775278100644),(572,869294787197820956),(573,15772082278),(574,9445777926760680521824),(581,12953509984),(583,119311441764448),(586,119311441666144),(589,17248559200),(593,105565264224320),(597,129757741351014),(609,8560320698775345209508),(617,572010485097168925),(624,436893149487693853),(631,121510733455456),(637,121510330736736),(659,12913288357382577635358),(660,122610245099616),(662,122610244640864),(684,9445732885817342951520),(685,9445732885817342558304),(686,8191345279406278180960),(687,9445732885816805687392),(696,139104127500388),(700,129207046316134),(701,1153052361860161737),(705,70126147101307335622434980),(713,110513871962265),(719,139103590187110),(722,986380137414033510),(729,8781695138458540515430),(733,74357387343844552819753062),(735,1031424930250555494),(744,633895425929192633554361434208),(763,101716972797976),(787,8560194570494498078865),(795,1067478471247413351),(831,1108014716520284262),(832,76473634906638538261954662),(851,8449626689443103350869),(861,436895895246839833),(868,29319144566479895058849804),(876,9445732885817342435424),(880,68726389776420),(884,1062975420436652134),(887,9445732883618118344800),(889,207996898847158477818741964804),(891,14499438098204019703812),(896,15369412761),(897,140750441922741),(900,3350793),(902,9445872482560706543797),(909,8560118013149794566307),(910,12147957788),(912,116560379936792),(914,3350817),(920,60480052568134),(929,905324692453490846),(937,972888033585070176),(940,311992325771710000214114377734),(942,609131789255712101706524459154),(952,1026909785281298532),(955,110514207752337),(968,572024229395660831),(969,1139532766214004890),(971,954852191243370580),(973,100059853537308),(975,572010485097603104),(978,12953460894),(979,12953575568),(995,125909316288644),(997,16980418753),(1004,810737003167514676),(1018,864780198695960640),(1021,9224425985282399314074),(1036,9445872506193091928100),(1042,1134996176338190460),(1055,1053962173800874068),(1056,8560320675682781962373),(1059,34088551882774),(1060,55531847458893),(1065,16577446042),(1086,38387896264766051968630826),(1090,125907034890421),(1111,70125667436400930001584260),(1112,14698307716),(1114,1450142),(1118,108314177724548),(1129,572010485164728352),(1132,9445602261634255102097),(1135,3691421732),(1136,468429893160960037),(1142,1044936279761035409),(1143,13221142610),(1144,106114550341785),(1145,8117540287063797440674),(1162,56631627382820),(1164,53332018757661),(1167,108312969625746),(1172,12349513891),(1173,14295441473),(1174,106115020242981),(1176,106115154436246),(1180,9224389968582357172326),(1182,34088551882790),(1187,17181941869),(1190,8412580045369423429668),(1192,864790645331607616),(1193,71939794175205103886893088),(1196,140754468831325),(1198,1126006021661343888),(1207,1044936280432205960),(1209,140754468774052),(1210,6174711875),(1211,9224480051020600803506),(1215,1139536614101950566),(1216,130307497607292),(1220,106115020120166),(1221,106115624272032),(1227,1053962173263970376),(1232,8560149538896942063752),(1240,1108014716319056050),(1241,3579082728196762968068),(1247,129208187396292),(1256,1044961022799683717),(1267,1135006622772568188),(1268,10133700633),(1271,1107989974287311011),(1274,9298212976966775767068),(1277,55531511914569),(1279,468429892288544804),(1280,454916894383218717),(1284,486445391383535689),(1288,125907034874034),(1289,6174728277),(1295,391847256133091353),(1298,8449626689443103252565),(1308,30240126844950),(1315,30238247641096),(1320,11073413173),(1322,59380540940324),(1324,1153027620231119008),(1326,1062975421309100233),(1328,67626139820100),(1329,12953493668),(1330,129208187396260),(1331,15772459172),(1337,963875879548264512),(1348,68726725247061),(1369,69827377856604),(1372,563017030879158357),(1373,572025879401341013),(1374,1067421839351619669),(1378,423386199433338905),(1383,70126147164364328548991108),(1387,9297974263098257735804),(1389,1053962173263904832),(1390,1053962173263806516),(1391,1153060607593185332),(1392,6174711827),(1395,55531042054180),(1400,8560320698774204096645),(1404,74356833941526190629372056),(1409,53332153114653),(1413,6510305365),(1415,138004078960837),(1417,138546988474418),(1426,141304223744064),(1438,1044961019980857477),(1441,106115154485412),(1444,1107986675685179536),(1448,1139541009933041716),(1449,436889297707253777),(1450,1139541012483932224),(1451,563017030879059997),(1454,1135035763589218428),(1469,105563384447028),(1475,3984965149814021595204),(1489,38387305919409498479984711),(1492,15704875175),(1497,140754468798693),(1498,436896996301971481),(1499,140754468831467),(1500,572010485164728400),(1501,140754468692181),(1507,4058752127208035762198),(1510,990910679707459780),(1511,8560320680631121092741),(1516,4612172464368527310884),(1524,3800421139085892444185),(1525,391851654649405465),(1533,70125372288515545213755557),(1535,1044941228570099876),(1539,999917328065290387),(1548,75565981279679744934830142),(1549,59380540940341),(1550,38387453524891685003911241),(1562,105565264175229),(1565,8560320698774942449828),(1569,1026920231715242012),(1582,116561924391109),(1587,6778445877),(1597,135252279746735),(1598,70125077064031577861980292),(1601,1153060608667246805),(1604,990910679573217413),(1612,463926292661215268),(1619,563017030409396309),(1622,140750441873568),(1624,1153027619627073696),(1625,1135024216233754748),(1632,17181941980),(1634,59380406591561),(1636,105011884302430),(1637,122608365330557),(1639,106114617524378),(1641,140754468946125),(1642,391847256133115929),(1644,12282405028),(1645,71335183583358810579746910),(1648,12953493667),(1650,138551350526005),(1651,30239120105491),(1652,16913006645),(1654,15369511093),(1657,9335106465120168443968),(1678,9335119974269178806296),(1683,106115086336028),(1685,1044931881579372553),(1688,619044377030187124733630783666),(1691,1053967671761666148),(1703,140754468774089),(1708,314473646127153998485709750338),(1711,16912908353),(1720,138550545227805),(1729,139105000005852),(1746,972888033719361672),(1749,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4050c30b100d 0x1e40be8ab301db 0x3c2fe84cd005a 0x62203cc36b09de) (w 0x6ec182883700fa 0x13bc2fe84cd005a 0x17f42668ab306d6 0x72c11240ff801e)) (q (w 0x12ec016883701fe 0x1e400784ef0452 0x3c2fe84cd1566 0x1e424d812e80f3) (w 0x133401684ef0452 0x3a03cc00f0bfa 0xc1441b40ff8786 0x6ec04980ed005a))) (q (q (w 0x3fc4c085fd099a 0x422076c02d00f2 0x1e407f8b5d0bde 0x1e6076802d081e) (w 0x20dc11483050125 0xb400780ff00f2 0x1e62388c5c801f 0x1c6a076c30501c9)) (q (w 0x3b411440ff83fa 0x45e4958228820b 0x51c3c9833b05f1 0xa9c18286b50662) (w 0x234c00084cd0fde 0xbfc0d383490ffe 0x238448a412f8d32 0x3c403885c70ad2)))) (q (q (q (w 0x12445e683770242 0x3c6182836680e3 0x200c09781a700e2 0x41408b838505fe) (w 0x1d2038c02d0452 0x1adc5dd86950a0e 0xd9c35940758d62 0xc141b383e4822f)) (q (w 0x4bc00e8330825f 0x8a41a4807105fe 0xbfc403401d820a 0x207a00ec105003a) (w 0x207a038c2950432 0x556036810591be 0x207a0c3c9291965 0x62618a832719aa))) (q (q (w 0xa9c10f80b318f5 0xc0419a83608167 0x204166833e834f 0x20c0bd83ae836f) (w 0x3c41658cc08377 0x7161a4803b03c6 0xd2401d80f103c5 0x19bc0e2801d1b06)) (q (w 0x20419f40f18d4a 0xabc15687d8838b 0xec07181e28393 0xbfc0e48d710692) (w 0x77e1d3873083af 0x3c615080f103ad 0x2b5a0ebc3370f49 0xc1438e4215854a))))) (q (q (q (q (w 0x11240268cc4844b 0x173426b89ff08ca 0x21ac45589fb06fa 0x21543d483ed00ae) (w 0xc7c06f88930e3a 0x20dc177828d0196 0x2bc410a404d844a 0x1ec0db40578ce6)) (q (w 0x8560e980810222 0x11a41cd88bd1a61 0xc0415a833e844b 0x94660e87fe848b) (w 0x96e212854519b5 0x4a204ec7910139 0x99e039816700e6 0x1fbc3d980fb08fd))) (q (q (w 0xc5401487ee84eb 0x1cc413f80fb1006 0x201c2e583a5178e 0x76a014c7f7005a) (w 0xb430781f302d2 0x89c1f5830d106e 0x202a113c57905fe 0x20dc016800108f6)) (q (w 0xbfc113830d105e 0x1c74072829c844f 0xca416a42938692 0x80c0fe8770852f) (w 0xa4e18282928407 0x1dc214ec28b0221 0x34c15b80e70546 0xaee0e0808a854f)))) (q (q (q (w 0xbd614987031065 0x1e9c18881c11959 0xbd6149883305ea 0x852184c5130779) (w 0x2043288407087e 0x20cc24d82f4863f 0x50404542f58526 0x34c447414192ba)) (q (w 0xcc5da877105ae 0xbd442687a11886 0x310c136888e8067 0x21343d08033054e) (w 0x310a019c92905ea 0x20cc5a181fd0622 0xce019881b0526 0xcf419f82b90309))) (q (q (w 0xbac01941858552 0x762019c2931066 0xb8c2af41d9859a 0x1f24188871c83fb) (w 0xa3408d40338066 0x4cc1018bfe84db 0xdc0a982fb0c72 0xa7c15182a50cd2)) (q (w 0x1acc35885710976 0xa4c41986eb0cde 0x1f22153c0331156 0xa9c00082d701b6) (w 0x1dc42b884f5111e 0xa8c35886b31036 0x1e84337829f054a 0xa4c41986eb109a)))))) (q (q (q (q (q (w 0x206a153c0331156 0x137450982d70172 0x32c06987c9111e 0x1e8417582b70406) (w 0x22ac1498833109a 0x236205cc2a70066 0x338462142038f4a 0xb405c82931066)) (q (w 0x1ac2019c0331156 0xc2c40140b98d2e 0x2e469b80f90066 0xc6c1a040b9976e) (w 0xa4e18d833e81f3 0x2e42b881031981 0x7cc01988030616 0x22aa05cc0331006))) (q (q (w 0xcc40180b9061a 0x5a419a831e8067 0x73c3a940b9851a 0xa9e19b855e839f) (w 0xaac03f82010231 0x87c49882d503f6 0x1b415a81b9068e 0x466180833505ca)) (q (w 0x101c10a41b98012 0xfe166813b007e 0x7ee15483330721 0x55a08fc2a9023d) (w 0x5ec18a880b19aa 0x204154833f023e 0x4943db8a5503a6 0x38420d411f8562)))) (q (q (q (w 0x8561a687cc82af 0xaae15f82e702f5 0xc42ad86d9029d 0xaac06382c109de) (w 0xa44227848f0dde 0xafc21340318402 0x87c14b42918582 0xe040f382d8843f)) (q (w 0x209c1d785cd0eb2 0xa5e23a80330f0a 0x20433f840715b5 0x2dea155c1d302d2) (w 0x181c66242d58796 0xeaa17ac1d105c7 0x6c2ac81b306d6 0x80424a85e10872))) (q (q (w 0x2b6c17386488037 0xdac1bd831f801e 0x70c1c483b08653 0x984194819f0366) (w 0x6c41785e10872 0x202c0f182f5104e 0x6e01982d50f6e 0xe1c0f8868d0839)) (q (w 0x2e1c5ec82d10d52 0x70e141860715c2 0x2a2200dc1250035 0x20dc303801b09ce) (w 0x6e016803303c6 0x11fc45a83a50555 0x986289833701aa 0xb241d2820d05b1))))) (q (q (q (q (w 0x98419e831517d6 0x3ec41383af0702 0x3943f84261905e 0xb400d8ce50507) (w 0x13ec277831e8557 0x1840e7824e8593 0x5242ac8337029e 0xeb42f084390592)) (q (w 0x1edc019803104c2 0xaac00d82d51016 0xcdc0cf401b824a 0x29430d40318366) (w 0xde417382fb0102 0xca401888b50762 0x20bc14b85e10872 0x6e0f1801b05aa))) (q (q (w 0x1562018c2e303c5 0x178421c84950652 0x6c1008031104e 0x87a00dc8370066) (w 0xc9408a4031856a 0xb4092801a80c3 0x181c0fb811e8037 0x6c16a8283106e)) (q (w 0x74200dc02d0066 0x20da00dc01b0622 0xb8400a40a58622 0xc1c00d4015853e) (w 0x4540268d5e822b 0xc1c10a411f8036 0x6c08f81e30076 0x394403411f805a)))) (q (q (q (w 0x6c17f81150293 0xb400d8305023e 0x3e615480f88037 0x6a08ac07306bd) (w 0xc44039411f8636 0x53e00d811f0252 0x6ce14683350229 0xbac403811f0616)) (q (w 0x44208fc14f0036 0x47c00d833508a6 0xcd40e58a58839f 0x1e9415e8360843f) (w 0x2962130c335066e 0xbec1a34283866a 0x984141c33d0506 0xa0a130c33501f6))) (q (q (w 0x1f34130889d0402 0x207c08f81cf043e 0x6e400d814f066a 0x6e016801b066a) (w 0xcd403f81d7034d 0xaa415082f680ff 0x1acc14c86b0823f 0xce20a7c005164a)) (q (w 0x33c0ab41a78102 0x6e60e981c482af 0x2040dc810702a5 0x1ac45dd8b54820f) (w 0x73e06c81e2838b 0x4c20ebc383170d 0x60c17e421f8e3a 0x8845d4808b023e))))))) (q (q (q (q (q (q (w 0xe8c179867f0eee 0x11842e3837703a6 0x195c41381c30bc2 0x208c3c28ab905c6) (w 0xa8415484db0c0e 0xb7c4f783b8823f 0x47c40582b505c2 0x20dc3db8ce90fe2)) (q (w 0x33a43f880e503c6 0x47e00d8033043e 0x3ce08f871d01e5 0xc1c05a82ff0291) (w 0x45a05ac11f01e6 0x2d403480050596 0x140c640f38e3a 0x22a08bc2cb03ee))) (q (q (w 0x2fc0a9818b0666 0x74c04080bf8372 0x145738827022e 0x1fc405a82cb03ee) (w 0x3640f1803301e6 0x31a079c0f30946 0x334c35881030c1e 0x2d400282cb0d66)) (q (w 0x17f440c40b581e6 0xc1405a40f394aa 0x47e4d08242822f 0x1161eb804507a1) (w 0x2d40a4c30b0fe1 0x45c2514183822e 0x2642a441838306 0x1c1c3ad80530a4e)))) (q (q (q (w 0x7c410880028133 0x197c04c86f7037e 0x64457084631616 0x202c1c18387024e) (w 0xb84001cb031232 0x1fc42e3819d1046 0x62e26e87850616 0x67441187850005)) (q (w 0xe3db84dd0b8e 0x25441278637083d 0x22d43a1808b01fe 0x142f0811700c2) (w 0xa7c01882b50596 0x13740c5800314e6 0x1edc00d830b0fe2 0xcc05a83b50306))) (q (q (w 0x7140f14003822e 0x1416580030063 0x45c05a80a5022e 0x1416580be8007) (w 0xc052808103a6 0xdba001c117016a 0x280401940618546 0xc41380b50036)) (q (w 0x141658031022e 0x2d41888837022e 0xa740964003822e 0x6f417886eb06ba) (w 0xbec1df864a8063 0x17841f6824303da 0xbc4036828d059a 0x296019800300c6))))) (q (q (q (q (w 0x2d619682030221 0xca05fc30b0fed 0x1437581771836 0xb1c3fe40ff8006) (w 0x2fc07f8a01022f 0xcc052801b0062 0x3ba018c0030dd6 0x3ba052c2cd0616)) (q (w 0xb3405288070622 0xd72018c0030062 0x29605a835b036a 0xc600181d90061) (w 0xd7c1a0817f0575 0xb34154831b03f6 0x2fe4a38a54816b 0x4b60fb80ff8dd6))) (q (q (w 0x2b7c358810302dd 0x4b400286eb02df 0x64437b8098825b 0x2ed45708b0b024e) (w 0xb1c1f784dd1402 0x1bac52a81f103f2 0x1ecc0ce87f30efa 0xc4096830b0fde)) (q (w 0x251c019801b0006 0xb4a04cc0030dd6 0x91430e816113d2 0x171c04c830105ca) (w 0x1ecc0ce80050dd6 0x6c018812d0616 0x9da002c0030066 0xbdc0c281410496)))) (q (q (q (w 0xd7c33488530382 0xb3418d82a9016a 0x2661858031851a 0x26440383110061) (w 0x16001801b000a 0xc166831b0e05 0xfa002c0050133 0x5d205ac081051a)) (q (w 0x6dc19687a5007e 0x6a01fc08103a6 0xa4a00dc0030062 0xc2c00d412d8552) (w 0x1401b800282c3 0x160d882ba8007 0xc0bbc311100d 0xe04c801b02c2))) (q (q (w 0x28e200dc06f00a5 0x14e05781231a56 0x2ee2037c2cd0149 0x109446f840312b2) (w 0x209c2f08063008a 0x17f44a68c9906ee 0x7cc01981f714aa 0x20dc0e78003005a)) (q (w 0xca022c003003a 0x126c077409998ce 0x1b404c879a814b 0x116001801d008a) (w 0x1244138ae70185 0x7dc0018001105e 0x23b45a440498066 0x202c0f3815905d2)))))) (q (q (q (q (q (w 0x7441b81690092 0x2c0aa40498006 0xc01981f70092 0x29441b4045808a) (w 0xc00e8045005a 0x3cc03a81e2808b 0x20dc52a81f30bfa 0x1260018033003a)) (q (w 0xc9c05980051315 0x2643cd807585ca 0xc00e81f70092 0x1d72022c033008a) (w 0x99424883190296 0x3302024c44f035a 0x20dc11381f30752 0x1e6a052c003003a))) (q (q (w 0x7404c80a50432 0x11618680450006 0x18742a38ba30e61 0x1784329864b084a) (w 0x17f430487f712b2 0x1bac52a8c9900ee 0xcc01b85c7005a 0x5ba04cc28d0006)) (q (w 0x77a052c6eb0d0e 0x1bdc20e873b0c3e 0x1fcc3be80a50436 0x1bac16387fd0ad2) (w 0xcc00e87f1006e 0xc403802d0002 0x145c267809c814b 0x1df405283e10d22)))) (q (q (q (w 0x1bac16387fd0fe6 0x743f88807005a 0x18240eb409d8006 0x256414740a589b2) (w 0xdf450485fd0c02 0x1d0a059c1f903e2 0x1fbc00482e50362 0x7e405987f7013a)) (q (w 0x1df404c81ed03e2 0x171c16387fd014a 0x1bac019802d006e 0xc00e87f1100e) (w 0x3643fe4009808a 0xcc30386891572 0x26602280090006 0xcc2e380490341))) (q (q (w 0xc3f780010ffe 0x84c5a9838c813b 0x1c7c67380f5027a 0x7ac0df8285083a) (w 0x16140f8825310fa 0x2ae42b486e10512 0x2acc26f84d10d12 0x2ce01986070006)) (q (w 0x3be08980f516a5 0x16342b68d5907ba 0xc019858700ee 0x3564077841c81e7) (w 0x902077c0030066 0x339c07a821716a6 0x48e0d286c88227 0x17b431181130765))))) (q (q (q (q (w 0x94c07781230ad6 0x7c40fc825504b2 0x2cc02487f701e6 0x407b87ff013a) (w 0x1ff43f9877d0fde 0x137c26886891572 0x11404c87b31566 0xcc00486070006)) (q (w 0x2412f809900ea 0x13340b34049808a 0x1fc403981290936 0x181c0228ab3060e) (w 0x12400180090066 0x2da022c30b0013 0x114001811d003a 0x67426e89b28093))) (q (q (w 0x1ecc37581f9022e 0x1fc440380090092 0xc0198045003a 0x201c01b86eb017e) (w 0x114001801d0fe2 0x12600483110066 0x124022802d02ed 0x1c341ad40098012)) (q (w 0x12625183da808b 0x266001801d0012 0x347204ec71d0011 0x1acc66986b10206) (w 0x2743e686eb0d32 0x4f405d409d8132 0x2ce0f5841d0e3e 0x1de01980770852)))) (q (q (q (w 0xbdc300824710f9 0x1a3c30f86c3062a 0x1dc0fc86990166 0xee458581d50546) (w 0x15a407b87851046 0xcc00185c7014a 0xee404b8100816f 0xc0198001105e)) (q (w 0x180405940bb816e 0x212404b8827198a 0x1e1441183b91616 0x4417803301ee) (w 0x2ec0f881f90006 0x78a05bc033016e 0x336205bc0b701ca 0x19c1dc40bb83da))) (q (q (w 0x20dc04e80b70f36 0x2de0048003003a 0x2dc07f81ed14c5 0x1da05fc0090066) (w 0xcc00180a501ee 0x1dc033879a80ef 0x21542b48041003a 0xcc00185c71616)) (q (w 0x24b4004813f03aa 0x2405b813f0546 0x4fa020c0bf013a 0x10400580091312) (w 0xfba005c003016e 0x54415886eb01ca 0x2e00480b70016 0x2c3448ca70065)))))))) (q (q (q (q (q (q (q (w 0xc1c251400b8006 0x78c07280088083 0x1e5a03bc00b00cf 0x39406780e11252) (w 0x2403b82eb0016 0x117411480488017 0x1aea024c0090006 0x2c0248077833a)) (q (w 0x265c13c85928093 0xfc41f388f11402 0x32c658835b07e6 0xa3417686eb19c2) (w 0x32c457409d81b6 0x1784031849912de 0x2804000886b113a 0x1b406d809d103e))) (q (q (w 0xbb40018033051a 0x276024800b0012 0x29540f685f7056d 0xdc35886690bfa) (w 0x1f3434c83df0dd6 0x8a40048033013a 0xc44024800308ba 0x12600580770016)) (q (w 0x1c8404c8ce1082d 0x138204cc0090092 0x12441eb86f3084a 0x2761bb83b50bc2) (w 0x18043478249078d 0x27441383dd009e 0x75402c80210dee 0x49c3fa80f50096)))) (q (q (q (w 0x78c06980e70242 0x441787851046 0xc0ce803309a6 0xa8434c839e8043) (w 0x20bc2278021035a 0x2c04c80090002 0x7441b804903c6 0x5440540218006)) (q (w 0xc00e81e30042 0x11200ac0090092 0x8614682eb0dd6 0x8444982eb030d) (w 0xc440048049002a 0x1f40e8400b8016 0x2c0048003003a 0x540208008802b))) (q (q (w 0x46a00ec00307b6 0xbac24d828d0622 0x5400e800b0012 0x86c05d880a803b) (w 0x1354272887d083a 0x2acc12981f103f2 0x181c004856914aa 0x1e1441180150d12)) (q (w 0x7400180330076 0x5640f381628043 0x3f42ae404185c2 0x193403282630a26) (w 0xf341ea840b0472 0x10ac26683a30056 0x10e408e82e10272 0x178401d800308ba))))) (q (q (q (q (w 0x20bc04b83b88057 0x117408e842b158a 0x332401140458076 0x15742898045053e) (w 0x74010802b0872 0xcc30380030d12 0x2400580150d4a 0x8f461a89508047)) (q (w 0x178407e82870442 0x7401d80210056 0xcc30380030d12 0x2400580150d4a) (w 0x474266817c8057 0x12401580228093 0x1a940198607003a 0x252011c003002a))) (q (q (w 0xe8c1cb802b8642 0x10ac02280fb0a46 0x842f0811d0012 0x1254417800308ba) (w 0x7401d800b0046 0x2d5c01080090082 0xc34480330c0e 0x541888067002a)) (q (w 0xec17188268007 0xc00e80150066 0xc18880668007 0xbac1364003802a) (w 0x2c00180090936 0x120a001c0150622 0x332c60340098782 0x38c412400b845e)))) (q (q (q (w 0xb4403401581a2 0x8605587a6803b 0x105a011c0e5021d 0x160400140339312) (w 0x19dc3518adc8083 0x274467681c91362 0x113c0d680458006 0x21c00080e50ffe)) (q (w 0x1260018047004a 0x12424d809304cd 0x204166812c8093 0x349c024804b83a6) (w 0xc6c0d940498622 0x16618880e4809f 0x20a024c04902d6 0x74c02380250102))) (q (q (w 0x1e447940658006 0xe6423b821d08d6 0xbac2cc831318fa 0x11c01289d1040a) (w 0x9453240678006 0x474033407d8006 0x3b441b4067900e 0xe641488938812b)) (q (w 0x1942cc8313075e 0xc0238025040a 0x201c033809480cb 0xafc56e40498092) (w 0x21c02240678582 0x43ff844f035a 0x1540018025008e 0xbc403740958fde)))))) (q (q (q (q (q (w 0x1ecc0b5809500df 0x12401940958092 0xa940304033812a 0x274410280650b32) (w 0x1edc0018047004a 0x25401980df07b6 0xce10c80258092 0xa024c80704be)) (q (w 0xe4c00140618bbe 0x2561c7800280cb 0xa04cc2050005 0x1774001409d8c26) (w 0x2de2ba8002814b 0xa05dc5770005 0x165c00140bf8b3a 0x3962ca800281a3))) (q (q (w 0xa073c39b0005 0x82400140ef8c2a 0x3d6103800281e7 0xa07fc1ff0005) (w 0x183400141018b32 0x43e4e880028207 0x2d42089ca110005 0x1a9c00141178082)) (q (w 0x4865d980028237 0xa044c0890005 0x25cc0014127967a 0x4e65128002825b) (w 0xa09ec9810005 0x2b3c001413f8b76 0x23e047800282a3 0xa0aacc3b0005)))) (q (q (q (w 0x15ec0014161873a 0x59e5e7800282c7 0xa0b7cb0f0005 0x12ac001417d83d2) (w 0x57e0af800282ff 0xb5a0c1c2dd0005 0x160c00141858082 0x11e0238002830f)) (q (w 0xa0c5c59f0005 0x2974001418d910a 0x6766a780028323 0xa0d0c9bf0005) (w 0x210400141a5880a 0x6ce13980028363 0xa0dac5bf0005 0x10413541998332))) (q (q (w 0x6de13780028083 0xa009c0130005 0x360c00141b98986 0x70e3e580028383) (w 0xa0e7c3650005 0x1c04001403d807a 0x75e374800283ab 0xa0ecc1e50005)) (q (w 0xc0c00140cd819a 0x79611b800283bf 0xa0f4c23b0005 0x53400141eb845a) (w 0x27e04f8002829b 0xa0aec15d0005 0x11f400141f18502 0x2f605e800283ef))))) (q (q (q (q (w 0xa0fccced0005 0x4400141fb94ce 0x6be0d780028023 0xa003c0070005) (w 0x65c00141ff92fe 0x21e0438002832f 0xa101c2310005 0x1f1c001405780ae)) (q (w 0x5e60bc8002840b 0x402001c2250005 0xfc2079c0e701e6 0x6bc0d080c701a6) (w 0x5a4079808700ca 0xb8404f4065808e 0x37c032809f82b2 0x9601280490066))) (q (q (w 0xba019c6a303d1 0xc340124049828e 0x6b40b7823480cb 0x11440238001113a) (w 0x11bc2e840d381ce 0x51c024895d014e 0x1cc24d816f1162 0x207c22e89f501a6)) (q (w 0x40407381b900fa 0x1941858169008e 0x294440f407d804a 0x1f6012806500fa) (w 0x92069c25b0a8d 0x1f603e80e799d2 0x192079c2ff106d 0x62c03e40658d4a)))) (q (q (q (w 0x3c401b87f082df 0x11c34c87ff1272 0x117400080c30132 0x3c406187ee81e3) (w 0xf6a061c09908ba 0x1f40b780c3006e 0xfa061c07d005a 0xbfc41b813d0582)) (q (w 0xeba01fc3b503ae 0x54c041813d0646 0x5a40f8807b03b6 0x74c02382cd0102) (w 0xbfc41b80c3007e 0x20dc05c8065004a 0x30c032802505fe 0x7fc1658178807f))) (q (q (w 0xfe061803f00cb 0xbfc1868219106d 0x2f2012c025007e 0x9601f80250d32) (w 0x1a01fc09902fd 0x1f4041c025034a 0xcc06e83f080fb 0x92019c45104e2)) (q (w 0x1be073807d00de 0x124c0d686810011 0x5e2004c025008e 0x374004407d83e6) (w 0x11c0d6844f0066 0x1f2004c06f004a 0x240288025034a 0xb401280df00de))))))) (q (q (q (q (q (q (w 0x20c037806500de 0x5fc07a88b08013 0x6b402384550cee 0xc340c740258d46) (w 0x51c0ca403380a2 0x9401940658336 0x1ff455d8806804b 0x22c401a81e480df)) (q (w 0x7b400486a300ca 0x1f3403880770566 0x17f4037830d1126 0x22a012c009004a) (w 0x9ec086805f1b4a 0x16cc1328183058a 0xd602384990276 0x24023816902c1))) (q (q (w 0x169409f405f87d2 0x17a032c1690362 0x940198455006a 0x26c55d818e806b) (w 0xbc4146806480bf 0x17f402f81ad0296 0x960048025006a 0x2542198bfb0405)) (q (w 0x9940c1857915ba 0x83c161403582d2 0x88c05983690536 0x34c3cf405f837e) (w 0xa3402fc05f0a2e 0xd43fb812306fe 0x1ecc3f7877d02d2 0xc3412b860304ba)))) (q (q (q (w 0x73455c89750f22 0x1a2418881a309b6 0x7b40bf40358012 0xd440f880711be) (w 0x6ac4a94035804a 0x1e9c13f808d0c3a 0xd2406b828d062a 0x1a243c881bd023a)) (q (w 0x5a4032c42f0e4a 0x136c55c83110216 0x243fe87f30efa 0xc34344811d0692) (w 0x24f410688ec80e3 0xbc406b83150f4e 0xc2c0de81690107 0xd4038881f100e))) (q (q (w 0x2ae40858064806b 0x136c344811d0692 0x1bc186813c80cb 0x9401a85fd0012) (w 0xce01f80258066 0x19da01ac0570225 0x15e22a86a30542 0x2ae40778103107e)) (q (w 0x9400480470d12 0x1c601985fd035a 0x6b402380570279 0x94019807100af) (w 0x2acc2fe803e8067 0x26c0c7807189b6 0x9601280330012 0xce00480690261))))) (q (q (q (q (w 0x240f180710181 0x78a04ac0250066 0x1c6019800900e2 0x5a402b808f13cd) (w 0xcc04a8071031e 0xde01b8025804a 0x1ac0458143005d 0x115c15781d8805f)) (q (w 0x62c07f80f50fea 0x6000882f035a 0x15e0b481f30241 0x9403480011015) (w 0x222000c009006e 0x940008037808e 0x612012c04b0003 0x49c1b7404b976a))) (q (q (w 0xbac0898929054a 0x136c5308ab880d7 0x40406883770bfa 0x22e012803280e3) (w 0x2c940f581a7020d 0x1fc434c81d3008e 0x1fc403e800900d2 0x4045800900d2)) (q (w 0x1c40604001804a 0x1f600481e3008e 0x8741b7814d030d 0x2417781b30196) (w 0x5a402380990202 0x940b4809900fa 0xdc00040258002 0x960ee8001804a)))) (q (q (q (w 0x244094849b038d 0x148c01540378d12 0xae07d8ac50812 0x1cc0b48037100d) (w 0x62410a40378002 0x174424a830d113a 0x4a424d800f0872 0x9401b805502d2)) (q (w 0x2d409b800100e6 0x2ac3ff4025826e 0x4a418a87a70812 0x1fbc40387b302d2) (w 0x2ba01bc00100e6 0x211c361808d04d2 0x7bc09483150f4e 0x1cc46f836d03ea))) (q (q (w 0x215410a881f00fb 0x2401b830d1126 0x4dc00080550002 0x22e0b987f0806f) (w 0x11c04081250375 0x73c03d408d83a6 0x2340238081024a 0x5a4012803700f7)) (q (w 0xde0bb80258002 0x9601b830b0049 0x10e40b1801300b9 0x2040b4812500f6) (w 0x25c4174013808e 0x128c1ed83b90056 0x240f18169060e 0x5a4004804702aa)))))) (q (q (q (q (q (w 0x754215402b8132 0x4004806b0056 0x26402381690202 0x126c1f7402b804a) (w 0x17f411582b103c6 0x40158009007e 0xec01e402b804a 0x5a4080806b106e)) (q (w 0x244498099008e 0xee2012c0250056 0x94009402b82ae 0x6000802d0002) (w 0xca009c0c51125 0x2012c0010432 0x18c0da40338432 0x60c57c4007800e))) (q (q (w 0x5640f3809f05c2 0x940008037853e 0x1fc402b8001000e 0x26004803300d2) (w 0x40048007006d 0xc340ef80228003 0x25da003c1df002a 0x19943358673016e)) (q (w 0x1ff418688928013 0x1e0fc8007002b 0xa2c3138ba905f9 0x2ec0b282ad0282) (w 0x51c35183f500c2 0x4cc5d48cce804b 0xfc43d2805b047e 0xfd40308025003e)))) (q (q (q (w 0x7e00081470296 0x7c07f80f507e1 0x2dc038401f8296 0x7c101806115ba) (w 0x6c5234025861a 0xf6420e80b30e12 0xddc080401b89b2 0x7bc0fa801b08ce)) (q (w 0x178c05b88df1616 0x6c1018b5c8037 0x21543e68807103e 0x1841da80250f52) (w 0x9dc09a401b803e 0x934119814105fa 0x2af40c840258d42 0x2b743fd866b0d0e))) (q (q (w 0x1f640e48145004a 0x3fc00f8061061a 0x414403402581ea 0x1c00d81ed004a) (w 0x3841ba401b80ea 0x1c2012c0cf0176 0x18404c81130ce6 0x9601280708067)) (q (w 0x1ac08986730201 0xd201bc0610132 0x1c00d803300c2 0x35c146811e800f) (w 0x403082f100c6 0x1e003806d037a 0x40c077801f15b9 0x1c245800703ba))))) (q (q (q (q (w 0x9f4094401b861a 0x40c2af80d50086 0x774084800f027a 0x1cc00084390936) (w 0xda003c0070036 0xc44003c007031a 0x1e0508006801f 0x1df43d9804b0fdd)) (q (w 0x4e009830f0fe6 0x1e0fc800f000d 0x3e08c82e500fd 0x56c0728c830011) (w 0x2634c86eb013a 0x1e00386eb0339 0x9dc0e4814505f9 0x6e08780ff123e))) (q (q (w 0xbe40518355023d 0x1e402481470282 0x4040dc80050cc6 0xab40b28087008a) (w 0x113c01180bb01fe 0x1c020828d00a2 0x6c0ed401f8002 0x2dc0fd81a10d42)) (q (w 0x3a45598add0bfa 0x6e02084cd06ae 0xbc02480a70ca1 0x7ec0dc80050086) (w 0x2ec07f8165010e 0x7c00d80e30046 0x41468041000e 0x14a002c8070622)))) (q (q (q (w 0x95409184190642 0x7b40fa81ef04b2 0x21ac00dc00111be 0x2c4c052828d061a) (w 0xd243cd800708f2 0x7c18687cc803f 0x364002830b000a 0x7c1858004803f)) (q (w 0x9a002c1c3002a 0x1f640b3810f0ce6 0x1fdc6d587ff0016 0x57c0038039100e) (w 0x405282e5051a 0x1403680748017 0x54002800b0616 0x187434182508017))) (q (q (w 0x243258c830006 0x45c3758171051a 0x1c3fb8699014a 0x1c3fb85cb0002) (w 0xb3c1ac40158002 0xc22080b1015a 0x65c0ad80090ca6 0x1bac04e8171051a)) (q (w 0xb9434c8007014a 0xe0058005002a 0xe001820b0015 0x180c12e812300bd) (w 0x29414681cd04ae 0x4c07b837f0bfa 0x1ecc037868909b6 0x1df440387ef0fee))))))))) (q (q (q (q (q (q (w 0xc22e80070fe6 0x294146801a800b 0x5d440f87cd08f2 0x14095830d0616) (w 0x16001845d000e 0x14403831100e9 0x2418580748013 0x2940324005800a)) (q (w 0x136c55985fd0622 0x263f9877d100e 0xc2c0de80a50105 0x1b4004830d103e) (w 0xc40e180050006 0xc18581768007 0x3fc0dc40038386 0x156c06485290176))) (q (q (w 0x123c22780931912 0x126c0108114800b 0xc44146802d100e 0xc3ff802d100e) (w 0x122c03e879a8013 0x4ac18687cd1126 0x294002802d0692 0xc00480730936)) (q (w 0x2272002c0090616 0xb40048005061a 0x1600180550006 0x2fac13a86bf0051) (w 0x1fdc3d987ef074a 0x261868001000e 0xe9414a8193143d 0x3ac40f80fb0b96)))) (q (q (q (w 0x122c0048807042a 0x4001802d000e 0x160018055000a 0xcd410082b901f1) (w 0x2f1c18a83088013 0xe9407d8beb04ea 0x3c3f780090ffe 0x29414681f700ce)) (q (w 0x1c3fb87b30b96 0x40018005066a 0x194400b81fc8013 0x1c088843f0022) (w 0x22003c28d066a 0xc0274009861a 0xc2c00e400b800a 0x2600580030012))) (q (q (w 0x294178800714b1 0x2400281cb066a 0x46c54440038006 0x1606780e1040a) (w 0x5aa001c1f90005 0x1e00186a5061a 0x2600180f3100d 0x1a643f881f30389)) (q (w 0x274097400b8006 0x1e00380090016 0x1c0f1830d0115 0x2740b6400b8006) (w 0x2c004800f8d32 0xc00381e30116 0x4600181e08017 0x702009c0590015))))) (q (q (q (q (w 0xc34c81b719e6 0xc009800b106e 0x5600580ed0027 0x26418884db0009) (w 0xc00a81e30016 0x1a641d481c0800b 0x2c0db80770006 0x30400681e307b6)) (q (w 0x160018015000a 0xc540808c1911dd 0x51c17e82f902fa 0xdac04c82a10d46) (w 0x76047802a8037 0x78c00d80c701de 0x2940db8015000a 0x74418880030016))) (q (q (w 0xc00a800d000a 0x22d407e82a6800b 0x2dc0cc400d850e 0x7ac04e84cd0752) (w 0xc3f880110012 0x26401288368013 0xc0528009029e 0x78c00281490013)) (q (w 0x2fa008c0030026 0x2940088099078a 0x241888837013a 0xc002801303c6) (w 0x36092800c8013 0x35405480fd033d 0x194408180c705f6 0x10e4006865303ee)))) (q (q (q (w 0x360018005024a 0x46001802d0261 0x34101836b018d 0xc00e400d8006) (w 0x18f407e83168037 0x1400b812505f6 0x202c5f482da802f 0xb0400b808502f6)) (q (w 0xc7400d80ef018e 0x6dc04c800d0302 0x78c3db80a50022 0x1400481250026) (w 0x74418880030002 0x618380030012 0x30404c82cb0259 0x5400580050002))) (q (q (w 0x37c00340018006 0xc0f140058002 0xc09b4007800a 0x1a400787f08013) (w 0xe00280030012 0x542003c139000d 0x32c0004005800a 0x2e06d80008013)) (q (w 0x2006c0cd0001 0x134000400f8352 0x64296800e8003 0xdbc0038287116a) (w 0x4006815d0c8a 0x22400280d10202 0x2940fd800b040a 0x180090132)))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h22 h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h120 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4027,(R u1 Z6 1),(R u1 Z6 1)⟩,Z899,(R u37 Z1910 37),(R u22 Z2760 22)⟩,⟨⟨(R u71 Z327 71),Z4123,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u22 Z1184 22),Z2201,(R u121 Z3040 121)⟩,⟨Z512,(R u30 Z1512 30),Z2369,Z3327⟩,⟨(R u71 Z742 71),Z1728,Z2541,Z3905⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4049,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z950 84),(R u101 (R u71 Z1999 71) 101),Z2819⟩,⟨⟨(R Z360 u136 136),Z4147,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u121 (R u93 Z1268 93) 121),Z2267,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1571,Z2394,Z3449⟩,⟨Z774,Z1763,Z2600,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4085,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1020 84),Z2059,(R u120 Z2891 120)⟩,⟨(R u74 (R u65 Z421 65) 74),Z1358,(R u101 Z2311 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u93 Z628 93),(R u93 Z1595 93),Z2435,Z3661⟩,⟨Z798,(R (R Z1842 u44 44) u164 164),Z2645,Z3950⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4105,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u74 Z483 74),(R u84 Z1422 84),Z2344,Z3294⟩,⟨(R u74 Z696 74),Z1657,Z2485,Z3756⟩,⟨(R u65 Z845 65),(R u37 Z1885 37),(R u120 (R u84 Z2692 84) 120),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4033,(R u65 Z19 65),(R u65 Z19 65)⟩,Z910,(R u101 Z1936 101),(R u22 Z2772 22)⟩,⟨⟨(R u71 Z332 71),Z4131,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1217 120),Z2220,(R u57 Z3106 57)⟩,⟨Z523,(R u30 Z1516 30),Z2373,Z3359⟩,⟨(R u71 Z749 71),Z1734,(R (R Z2565 u58 58) u178 178),Z3912⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4068,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z997 84),Z2026,(R Z2830 u56 56)⟩,⟨⟨(R u71 Z365 71),Z4153,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1276 121),(R Z2274 u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u74 Z573 74),(R u93 Z1581 93),Z2409,Z3501⟩,⟨Z778,Z1788,(R (R Z2615 u59 59) u179 179),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4089,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u22 Z1027 22),(R u57 Z2074 57),(R u120 Z2906 120)⟩,⟨(R u74 Z467 74),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3244⟩,⟨(R u93 Z641 93),Z1606,(R (R Z2457 u44 44) u176 176),Z3670⟩,⟨Z802,Z1851,Z2650,Z3954⟩⟩,⟨⟨⟨Z288,Z4109,Z288,Z288⟩,(R u7 Z1149 7),Z2148,(R u121 Z2938 121)⟩,⟨(R u74 Z487 74),(R u84 Z1428 84),Z2351,(R u120 Z3304 120)⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3823⟩,⟨(R u65 Z856 65),(R u101 Z1891 101),(R u37 Z2714 37),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,Z932,(R u101 Z1940 101),Z2784⟩,⟨⟨(R u7 Z336 7),Z4135,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u120 Z1228 120),Z2251,(R u57 Z3117 57)⟩,⟨Z532,(R u30 (R u22 Z1520 22) 30),Z2380,Z3385⟩,⟨Z759,Z1751,Z2577,Z3919⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4072,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1002 84),Z2048,(R u120 Z2839 120)⟩,⟨⟨(R u71 Z369 71),Z4161,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1288,(R u37 Z2281 37),(R (R Z3206 u94 94) u122 122)⟩,⟨Z579,Z1585,Z2415,Z3610⟩,⟨Z787,Z1814,(R (R Z2620 u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4093,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1072 u69 69) u86 86),(R u121 Z2096 121),(R u120 Z2910 120)⟩,⟨(R u74 Z473 74),Z1387,Z2332,Z3258⟩,⟨(R u30 Z655 30),Z1637,Z2462,Z3742⟩,⟨Z806,Z1867,Z2676,Z3962⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4115,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1165 71),(R u74 Z2161 74),(R u121 Z2942 121)⟩,⟨Z493,(R u84 Z1437 84),Z2358,(R Z3313 u124 124)⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57),Z3866⟩,⟨(R u22 Z871 22),(R u101 Z1898 101),(R u101 Z2732 101),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4043,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z944 84),(R u37 (R u7 Z1973 7) 37),Z2796⟩,⟨⟨(R u7 Z341 7),Z4141,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1245 57),Z2258,(R u121 (R u93 Z3138 93) 121)⟩,⟨Z541,Z1559,Z2386,Z3424⟩,⟨Z769,Z1755,(R Z2591 u122 122),Z3923⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R u84 Z1013 84),(R u120 Z2054 120),(R u120 Z2886 120)⟩,⟨(R u1 Z402 1),Z1341,(R Z2299 u173 173),Z3211⟩,⟨Z599,(R u93 Z1590 93),Z2430,Z3635⟩,⟨Z794,Z1822,Z2641,Z3946⟩⟩,⟨⟨⟨Z182,Z4101,Z182,Z182⟩,(R u30 (R u22 Z1093 22) 30),(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨(R u74 Z479 74),Z1391,Z2340,Z3262⟩,⟨(R u74 Z683 74),(R Z1653 u94 94),Z2474,Z3750⟩,⟨(R u1 Z825 1),(R u37 Z1873 37),(R u84 Z2683 84),Z3967⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4119,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨Z500,(R (R u93 Z1496 93) u94 94),Z2365,Z3321⟩,⟨(R u71 Z733 71),Z1723,(R u121 Z2525 121),Z3897⟩,⟨(R u22 Z883 22),Z1905,(R u101 Z2745 101),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4028,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u84 Z904 84),(R u37 Z1913 37),(R u22 Z2762 22)⟩,⟨⟨(R u71 Z328 71),Z4128,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u22 Z1196 22),Z2217,(R u121 Z3041 121)⟩,⟨Z515,(R u30 Z1513 30),Z2370,Z3328⟩,⟨(R u71 Z745 71),Z1729,Z2553,Z3906⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4065,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z952 84),(R u101 (R u71 Z2000 71) 101),Z2821⟩,⟨⟨(R u71 Z361 71),Z4148,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1270 121),(R Z2270 u124 124),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1572,Z2401,Z3469⟩,⟨Z775,Z1765,Z2601,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4086,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1021 84),Z2064,(R u120 Z2896 120)⟩,⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2313 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z629,Z1597,Z2439,Z3663⟩,⟨Z799,(R (R Z1844 u44 44) u164 164),Z2646,Z3951⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4106,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1135 7),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨(R u74 Z484 74),Z1423,Z2345,(R u120 Z3298 120)⟩,⟨(R Z702 u94 94),(R Z1658 u94 94),Z2486,Z3757⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),Z2700,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4035,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z915 u86 86),(R u101 Z1937 101),(R u22 Z2773 22)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4132,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1225 84),Z2221,(R u57 Z3110 57)⟩,⟨Z525,(R u30 (R u22 Z1517 22) 30),Z2374,Z3372⟩,⟨(R u71 Z751 71),Z1735,(R (R Z2566 u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4069,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z999 84),Z2029,(R u120 Z2833 120)⟩,⟨⟨(R u71 Z366 71),Z4156,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1277 121),(R Z2275 u124 124),Z3186⟩,⟨(R u74 Z574 74),(R u93 Z1582 93),Z2411,Z3505⟩,⟨Z779,Z1791,(R (R Z2616 u59 59) u179 179),Z3936⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,(R u93 Z1060 93),(R u57 Z2076 57),(R u120 Z2907 120)⟩,⟨(R u74 Z469 74),Z1379,Z2325,Z3247⟩,⟨(R u93 Z644 93),(R u30 Z1608 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨Z803,Z1852,(R u60 Z2655 60),Z3955⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z4112,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u71 Z1158 71),(R u74 Z2152 74),(R u121 Z2939 121)⟩,⟨(R u74 Z488 74),(R u84 Z1431 84),Z2353,(R u120 Z3305 120)⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57),Z3824⟩,⟨Z859,(R u101 Z1892 101),(R u37 Z2716 37),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,(R u101 Z1941 101),(R u120 Z2790 120)⟩,⟨⟨(R u7 Z338 7),Z4138,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1235,Z2253,(R u121 Z3132 121)⟩,⟨Z535,(R u30 (R Z1523 u29 29) 30),Z2382,Z3386⟩,⟨Z764,Z1752,Z2586,Z3920⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4073,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u84 Z1005 84),(R u120 Z2049 120),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z370 71),Z4167,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u37 Z2284 37),(R (R Z3207 u94 94) u122 122)⟩,⟨Z581,Z1586,Z2418,Z3613⟩,⟨Z788,Z1817,Z2632,Z3942⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4094,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u30 (R u22 Z1081 22) 30),(R u121 Z2100 121),(R u120 Z2911 120)⟩,⟨(R u74 Z476 74),Z1388,Z2333,Z3259⟩,⟨(R u30 Z668 30),Z1638,Z2463,Z3743⟩,⟨Z809,Z1868,(R u84 Z2677 84),Z3963⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4116,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),(R Z2164 u122 122),(R u121 Z2943 121)⟩,⟨Z494,(R u93 Z1488 93),Z2359,Z3317⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3868⟩,⟨Z873,(R u101 Z1899 101),(R u101 Z2734 101),Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4044,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z945 84),(R u37 (R u7 Z1974 7) 37),(R Z2804 u86 86)⟩,⟨⟨(R u7 Z342 7),Z4142,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1250 57),Z2260,(R u121 Z3142 121)⟩,⟨Z544,Z1560,Z2388,Z3425⟩,⟨Z770,Z1758,(R Z2592 u122 122),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4080,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1017 84),Z2055,(R u120 Z2887 120)⟩,⟨(R (R Z410 u10 10) u137 137),Z1352,(R u101 Z2304 101),Z3225⟩,⟨(R (R Z620 u5 5) u29 29),(R u93 Z1591 93),Z2432,Z3644⟩,⟨Z795,Z1831,Z2642,Z3947⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4102,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u30 (R u22 Z1094 22) 30),Z2112,(R u57 Z2926 57)⟩,⟨(R u74 Z480 74),Z1392,Z2341,Z3263⟩,⟨(R u74 Z685 74),(R Z1654 u94 94),Z2482,Z3752⟩,⟨(R Z833 u145 145),(R u37 Z1876 37),(R u120 Z2685 120),Z3968⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4120,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨Z503,(R (R u93 Z1497 93) u94 94),Z2366,Z3322⟩,⟨(R u71 Z736 71),Z1724,(R u121 Z2529 121),Z3898⟩,⟨Z884,(R u37 Z1906 37),Z2748,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4029,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z905 84),(R u101 Z1932 101),Z2770⟩,⟨⟨(R u71 Z330 71),Z4129,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1213 84),Z2218,(R Z3050 u124 124)⟩,⟨Z519,(R u30 (R u22 Z1514 22) 30),Z2371,Z3351⟩,⟨(R u71 Z746 71),Z1730,(R (R Z2562 u58 58) u178 178),Z3909⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4066,(R u1 Z45 1),(R u1 Z45 1)⟩,Z958,Z2011,Z2824⟩,⟨⟨(R u71 Z363 71),Z4151,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1271 121),(R Z2272 u124 124),Z3158⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1577 u29 29),Z2404,Z3475⟩,⟨Z776,Z1773,Z2606,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1022 84),(R u57 Z2067 57),(R u120 Z2900 120)⟩,⟨(R u65 Z424 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2316 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u93 Z631 93),Z1598,Z2444,Z3665⟩,⟨Z800,Z1845,Z2647,Z3952⟩⟩,⟨⟨⟨Z189,Z4107,Z189,Z189⟩,(R u7 Z1146 7),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨(R u74 Z485 74),(R u84 Z1425 84),Z2346,(R u120 Z3299 120)⟩,⟨Z705,Z1659,Z2487,Z3820⟩,⟨(R u65 Z853 65),(R u101 Z1889 101),(R u37 Z2703 37),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,(R u101 Z1938 101),(R u120 Z2780 120)⟩,⟨⟨Z334,Z4133,Z334,Z334⟩,(R u120 (R u84 Z1226 84) 120),Z2222,(R u57 Z3111 57)⟩,⟨Z526,(R u30 (R u22 Z1518 22) 30),Z2375,Z3382⟩,⟨Z754,Z1749,(R (R Z2567 u58 58) u178 178),Z3914⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4070,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u84 Z1000 84),(R Z2034 u56 56),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z367 71),Z4157,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 (R u93 Z1279 93) 121),Z2276,Z3192⟩,⟨(R u74 Z576 74),(R u93 Z1583 93),Z2412,Z3506⟩,⟨Z782,Z1799,(R (R Z2618 u59 59) u179 179),Z3937⟩⟩,⟨⟨⟨Z156,Z4091,Z156,Z156⟩,(R u93 Z1064 93),(R u57 Z2080 57),(R u120 Z2908 120)⟩,⟨(R u74 Z470 74),Z1384,Z2329,Z3254⟩,⟨(R Z647 u69 69),(R u30 Z1609 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨Z804,Z1865,(R u60 Z2661 60),Z3958⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z4113,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R u71 Z1161 71),(R u74 Z2156 74),(R u121 Z2940 121)⟩,⟨(R u74 Z490 74),Z1432,Z2354,Z3306⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57),Z3825⟩,⟨Z864,(R u101 Z1895 101),(R Z2722 u181 181),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z938 u20 20),(R u37 (R u7 Z1962 7) 37),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z339 7),Z4139,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1239 57),Z2254,(R u121 Z3136 121)⟩,⟨Z538,Z1553,Z2383,Z3388⟩,⟨Z765,Z1753,(R Z2588 u122 122),Z3921⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4074,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u84 Z1008 84),(R u120 Z2051 120),Z2843⟩,⟨Z386,(R u74 Z1317 74),(R u37 Z2287 37),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u74 Z583 74),Z1588,Z2420,Z3632⟩,⟨Z790,Z1818,Z2637,Z3943⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4099,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u30 (R u22 Z1087 22) 30),(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨(R u74 Z477 74),Z1389,Z2335,Z3260⟩,⟨(R (R Z674 u10 10) u142 142),Z1639,Z2465,Z3745⟩,⟨Z811,Z1869,(R u120 Z2679 120),Z3965⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4117,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1169 71),Z2170,(R u121 Z2944 121)⟩,⟨Z496,(R (R u93 Z1494 93) u94 94),Z2361,Z3318⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1704 65) 101),(R u121 Z2519 121),Z3895⟩,⟨(R u22 Z881 22),(R u101 Z1901 101),(R u101 Z2736 101),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4045,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z947 84),(R u101 (R u71 Z1988 71) 101),Z2806⟩,⟨⟨(R u7 Z343 7),Z4145,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1251 57),Z2262,(R u121 Z3143 121)⟩,⟨Z546,Z1562,Z2389,Z3427⟩,⟨Z771,Z1760,(R Z2593 u122 122),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4083,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1018 84),(R u120 Z2056 120),(R u120 Z2888 120)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1353,(R u101 Z2307 101),Z3226⟩,⟨(R (R Z623 u5 5) u29 29),(R u93 Z1592 93),Z2433,Z3645⟩,⟨Z796,(R (R Z1839 u44 44) u164 164),Z2643,Z3948⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4103,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u30 (R u22 Z1096 22) 30),Z2117,(R u57 Z2927 57)⟩,⟨(R u74 Z481 74),Z1393,Z2342,(R u120 Z3292 120)⟩,⟨Z687,(R Z1655 u94 94),Z2483,Z3753⟩,⟨(R u65 Z840 65),(R u37 Z1879 37),(R u120 (R u84 Z2686 84) 120),Z3969⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4121,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨Z505,(R (R u93 Z1498 93) u94 94),Z2367,Z3323⟩,⟨(R u71 Z739 71),Z1726,(R u121 Z2532 121),Z3903⟩,⟨(R u84 Z892 84),(R u37 Z1907 37),Z2753,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4032,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z906 84),(R u101 Z1934 101),(R u22 Z2771 22)⟩,⟨⟨(R u71 Z331 71),Z4130,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u120 (R u84 Z1215 84) 120),Z2219,Z3105⟩,⟨Z522,(R u30 (R u22 Z1515 22) 30),Z2372,Z3352⟩,⟨(R u71 Z748 71),Z1732,(R (R Z2563 u58 58) u178 178),Z3910⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4067,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z969,Z2022,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z364 71),Z4152,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 (R u93 Z1274 93) 121),(R Z2273 u124 124),(R u30 Z3178 30)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u93 Z1580 93),Z2408,Z3500⟩,⟨Z777,Z1787,Z2613,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1023,(R u57 Z2070 57),(R u120 Z2901 120)⟩,⟨(R u65 Z431 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2317 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u93 Z635 93),Z1604,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3666⟩,⟨Z801,Z1848,(R u60 Z2649 60),Z3953⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4108,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1148 7),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨(R u74 Z486 74),Z1426,Z2348,Z3300⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1666 1) 37),Z2488,Z3821⟩,⟨(R u65 Z854 65),(R u101 Z1890 101),(R u37 Z2712 37),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,(R u65 Z23 65),(R u65 Z23 65)⟩,Z928,(R u101 Z1939 101),(R u120 Z2781 120)⟩,⟨⟨(R u7 Z335 7),Z4134,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u120 (R u84 Z1227 84) 120),Z2250,(R u57 Z3116 57)⟩,⟨Z529,(R u30 Z1519 30),Z2377,Z3384⟩,⟨Z758,Z1750,Z2573,Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4071,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1001 84),(R Z2035 u56 56),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z368 71),Z4160,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 (R u93 Z1280 93) 121),(R u37 Z2278 37),(R Z3205 u122 122)⟩,⟨Z577,Z1584,Z2414,Z3602⟩,⟨Z785,Z1813,(R (R Z2619 u59 59) u179 179),Z3938⟩⟩,⟨⟨⟨Z159,Z4092,Z159,Z159⟩,(R u93 Z1067 93),(R u121 Z2093 121),(R u120 Z2909 120)⟩,⟨(R u74 Z472 74),Z1385,Z2330,Z3257⟩,⟨Z652,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3696⟩,⟨Z805,Z1866,(R u120 Z2674 120),Z3959⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4114,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1163 71),(R u74 Z2158 74),(R u121 Z2941 121)⟩,⟨(R u74 Z491 74),(R u84 Z1434 84),Z2356,(R u120 Z3310 120)⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57),Z3854⟩,⟨(R u22 Z869 22),(R u101 Z1896 101),(R u101 Z2729 101),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z940 u20 20),(R u37 (R u7 Z1971 7) 37),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z340 7),Z4140,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1244 57),Z2256,(R u121 Z3137 121)⟩,⟨Z540,Z1558,Z2385,Z3390⟩,⟨Z768,Z1754,(R Z2589 u122 122),Z3922⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4077,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1009 84),(R u120 Z2053 120),Z2858⟩,⟨(R u1 Z401 1),(R (R Z1336 u94 94) u122 122),(R u37 Z2290 37),(R (R Z3210 u94 94) u122 122)⟩,⟨Z597,Z1589,Z2421,Z3633⟩,⟨Z791,Z1819,Z2639,Z3945⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4100,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u30 (R u22 Z1091 22) 30),(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨(R u74 Z478 74),Z1390,Z2336,Z3261⟩,⟨(R u74 Z679 74),Z1641,Z2472,Z3746⟩,⟨(R u1 Z814 1),Z1870,(R u120 (R u84 Z2680 84) 120),Z3966⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4118,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1171 71),Z2185,(R (R u121 Z2945 121) u122 122)⟩,⟨Z499,(R (R u93 Z1495 93) u94 94),Z2362,Z3319⟩,⟨(R Z728 u143 143),Z1712,(R u121 Z2523 121),Z3896⟩,⟨(R u22 Z882 22),(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z948 84),(R u101 (R u71 Z1997 71) 101),Z2817⟩,⟨⟨(R u7 Z344 7),Z4146,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1265 121),Z2264,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z551,Z1563,Z2392,Z3446⟩,⟨Z773,Z1761,Z2594,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4084,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1019 84),(R u120 Z2057 120),(R u120 Z2889 120)⟩,⟨(R u74 (R u65 Z418 65) 74),Z1355,(R u101 Z2310 101),Z3231⟩,⟨(R (R Z624 u5 5) u29 29),(R u93 Z1594 93),Z2434,Z3651⟩,⟨Z797,(R (R Z1840 u44 44) u164 164),Z2644,Z3949⟩⟩,⟨⟨⟨Z185,Z4104,Z185,Z185⟩,(R (R u22 Z1099 22) u150 150),Z2122,(R u57 Z2928 57)⟩,⟨(R u74 Z482 74),Z1421,Z2343,Z3293⟩,⟨(R u74 Z689 74),(R Z1656 u94 94),Z2484,Z3754⟩,⟨(R u65 Z843 65),(R u37 Z1880 37),(R u84 Z2689 84),Z3970⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4122,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨Z509,(R u30 (R u22 Z1511 22) 30),Z2368,Z3324⟩,⟨(R u71 Z740 71),Z1727,Z2537,Z3904⟩,⟨(R u84 Z894 84),(R u37 Z1908 37),Z2758,Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
