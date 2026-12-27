import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359011) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 55531042054213) (lf 13134568226422339960868)) (node (node (lf 3288473609) (lf 3244363) (lf 3288473609) (lf 3288473609)) (lf 127555161325704) (lf 15906513101) (lf 62129722466349)) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (lf 11216124826914795126800) (lf 999917878962077846) (lf 132507057856721)) (node (node (lf 10477894764999764770828) (lf 117659958689846) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12953493661) (lf 69825498701915) (lf 141304224555201))) (node (node (node (lf 10000343173) (lf 3457325) (lf 10000343173) (lf 10000343173)) (lf 29140078338053) (lf 954875284611965060) (lf 13208364209916567371846)) (node (node (lf 5570207763) (lf 3424597) (lf 5570207763) (lf 5570207763)) (lf 1053944579064430763) (lf 62128917192721) (lf 132507057627309)) (node (node (lf 963870386419851410) (lf 3449251) (lf 963870386419851410) (lf 963870386419851410)) (lf 3691421747) (lf 1794139) (lf 811059)) (node (node (lf 4228128799) (lf 125357748158536) (lf 4228128799) (lf 4228128799)) (lf 69823350956091) (lf 122610245099679) (lf 3416479))) (node (node (node (lf 1188989885655097348) (lf 3506487) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 15369281669) (lf 12101532526851584983048) (lf 128108608659657)) (node (node (lf 15944596496389) (lf 3318163) (lf 15944596496389) (lf 15944596496389)) (lf 15906218149) (lf 5839167571) (lf 13503521126143666995246)) (node (node (lf 720660063086346376) (lf 3539327) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228309043) (lf 68725718605909) (lf 8523833403)) (node (node (lf 14966841503) (lf 131956697071716) (lf 14966841503) (lf 14966841503)) (lf 140200686117051) (lf 123710025212065) (lf 3244303))) (node (node (node (lf 95117487743109) (lf 3473729) (lf 95117487743109) (lf 95117487743109)) (lf 127005338427555) (lf 876635) (lf 16040960235)) (node (node (lf 99516339658901) (lf 3506533) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 121510599237781) (lf 62129856946257)) (node (node (lf 87421711769747) (lf 100067101294636) (lf 87421711769747) (lf 87421711769747)) (lf 34638576050203) (lf 123709890977949) (lf 1720444884832075838)) (node (lf 87045020344130017658339344) (lf 9371806279240076607646) (lf 9445746396616225063072) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 46734412128261) (lf 129757943210180)) (node (node (lf 82209907429036952849055752) (lf 3440973) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 58826892337187) (lf 15906611405) (lf 68726792233005)) (node (node (lf 10256632915856673923090) (lf 3408241) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16174686383) (lf 123709622509769) (lf 132507057660081)) (node (node (lf 10478164980977407000588) (lf 105565599039546) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16980123805) (lf 69825364451415) (lf 1157564759124213952))) (node (node (node (lf 11074117765) (lf 3211569) (lf 11074117765) (lf 11074117765)) (lf 10773132750418740527108) (lf 56630687899719) (lf 13208364209366475784230)) (node (node (lf 82814444134824463330082835) (lf 3359063) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 59926672416811) (lf 123709085556937) (lf 9298240007368016167084)) (node (node (lf 1677910025) (lf 3391869) (lf 1677910025) (lf 1677910025)) (lf 3959873587) (lf 6376087635) (lf 2089175)) (node (node (lf 4228112407) (lf 138551887888456) (lf 4228112407) (lf 4228112407)) (lf 69823350956063) (lf 1144037465621446814) (lf 3490053))) (node (node (node (lf 13490004101) (lf 3277113) (lf 13490004101) (lf 13490004101)) (lf 1368103) (lf 128107668906181) (lf 15638257865)) (node (node (lf 46732801155093) (lf 3440993) (lf 46732801155093) (lf 46732801155093)) (lf 3288719399) (lf 5839151123) (lf 132507192090799)) (node (node (lf 972865490711117960) (lf 105563317338136) (lf 972865490711117960) (lf 972865490711117960)) (lf 11437260579116744491030) (lf 68725987057749) (lf 1711436586065690716)) (node (node (lf 35736342749213) (lf 1884262) (lf 35736342749213) (lf 35736342749213)) (lf 140200686117039) (lf 123709890961617) (lf 3408145))) (node (node (node (lf 918828892453707908) (lf 3178821) (lf 918828892453707908) (lf 918828892453707908)) (lf 15637733541) (lf 1925339) (lf 1941613)) (node (node (lf 117110136316053) (lf 3424615) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 120960776315028) (lf 13577312605488510992464)) (node (node (lf 102815008776339) (lf 116559775957036) (lf 102815008776339) (lf 102815008776339)) (lf 12819325099) (lf 139103322218709) (lf 17114718399)) (node (lf 106113677910173) (lf 4362477601) (lf 7181492323) (lf 3326235)))) (node (node (node (node (lf 1089541) (lf 3260711) (lf 1089541) (lf 1089541)) (lf 11208532131) (lf 11953940565911115702276) (lf 129757741613220)) (node (node (lf 14026940553) (lf 3211601) (lf 14026940553) (lf 14026940553)) (lf 10994736881380318601250) (lf 1712209) (lf 132507057873069)) (node (node (lf 118207768879251) (lf 3506545) (lf 118207768879251) (lf 118207768879251)) (lf 16174686381) (lf 123709622493337) (lf 8892402629997261095088)) (node (node (lf 14832378013) (lf 109964048269376) (lf 14832378013) (lf 14832378013)) (lf 864793395117523100) (lf 12913288357382577635358) (lf 3219847))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (lf 15369281699) (lf 14362935495) (lf 15503777959)) (node (node (lf 84672462880915) (lf 3490135) (lf 84672462880915) (lf 84672462880915)) (lf 59926672416781) (lf 132506252353737) (lf 1957999)) (node (node (lf 84122774184073) (lf 3506557) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 104576584825608357357961242) (lf 1761463)) (node (node (lf 10805829787) (lf 1736788) (lf 10805829787) (lf 10805829787)) (lf 69823216705583) (lf 1585320401457348688) (lf 3383707))) (node (node (node (lf 900803498022609028) (lf 3440955) (lf 900803498022609028) (lf 900803498022609028)) (lf 1324087980348203042) (lf 8560262142083443769540) (lf 16175145161)) (node (node (lf 46732801122309) (lf 3539297) (lf 46732801122309) (lf 46732801122309)) (lf 7449468971) (lf 46734814781461) (lf 131407411994799)) (node (node (lf 32437539397651) (lf 100066027552796) (lf 32437539397651) (lf 32437539397651)) (lf 12282290327) (lf 68725987057693) (lf 208915598770268)) (node (node (lf 35736342732825) (lf 139654083887216) (lf 35736342732825) (lf 35736342732825)) (lf 140200551866543) (lf 123709890896033) (lf 3162391))) (node (node (node (lf 148437157003280) (lf 3342663) (lf 148437157003280) (lf 148437157003280)) (lf 11879620745) (lf 6241787981) (lf 68726792478821)) (node (node (lf 117110136283269) (lf 3359083) (lf 117110136283269) (lf 117110136283269)) (lf 62125695688749) (lf 1761367) (lf 13577312605488242360368)) (node (node (lf 837756402579759250) (lf 1409068) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953542813) (lf 139103053717709) (lf 141304359002353)) (node (lf 88521223381137) (lf 17248559295) (lf 57731139264581) (lf 3473693)))) (node (node (node (node (lf 4630585349) (lf 3309867) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 117111478853765) (lf 57731273482311)) (node (node (lf 7674638256168252833928) (lf 3277139) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129204361715875) (lf 53331750395921) (lf 132507057823949)) (node (node (lf 100615985488019) (lf 3424627) (lf 100615985488019) (lf 100615985488019)) (lf 16174817457) (lf 1008925627905638552) (lf 1007715)) (node (node (lf 14832345229) (lf 131954281152576) (lf 14832345229) (lf 14832345229)) (lf 1135012671294636188) (lf 140202833862871) (lf 3285391))) (node (node (node (lf 40133315338245) (lf 3359031) (lf 40133315338245) (lf 40133315338245)) (lf 11611185285) (lf 44535120453701) (lf 57731273498697)) (node (node (lf 46730922074131) (lf 3162463) (lf 46730922074131) (lf 46730922074131)) (lf 11068532859376786243596) (lf 1080987069898653896) (lf 62129856897071)) (node (node (lf 119307280507017) (lf 3408255) (lf 119307280507017) (lf 119307280507017)) (lf 1387137825643986964) (lf 1810525) (lf 8389615707)) (node (node (lf 10671579287) (lf 125359358771296) (lf 10671579287) (lf 10671579287)) (lf 96114251522628260181950494) (lf 1585320401457250336) (lf 3178765))) (node (node (node (lf 42334217805837) (lf 3350935) (lf 42334217805837) (lf 42334217805837)) (lf 15503515811) (lf 8560262142083443769480) (lf 7315742763)) (node (node (lf 99516339626131) (lf 3375461) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 1531270608053633044) (lf 1080995317913796782)) (node (node (lf 50031738707987) (lf 126454307012636) (lf 50031738707987) (lf 50031738707987)) (lf 4362526745) (lf 68725718491165) (lf 2089087)) (node (lf 53330676293661) (lf 7084410014100092207262) (lf 8302034753247350751392) (lf 3326231))) (node (node (node (lf 11678236816) (lf 3457353) (lf 11678236816) (lf 11678236816)) (lf 127555161342116) (lf 7315628109) (lf 62129722662989)) (node (node (lf 7822230220957683957892) (lf 3539307) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62125695672337) (lf 1540282755446259734) (lf 132507192107217)) (node (node (lf 18143888236565) (lf 116560312827956) (lf 18143888236565) (lf 18143888236565)) (lf 16980074677) (lf 9298167940976811278492) (lf 141304358904001)) (node (lf 123708011454621) (lf 1153027620231053472) (lf 13134568226422340206628) (lf 3522847))))) (node (node (node (node (node (lf 286725) (lf 3391779) (lf 286725) (lf 286725)) (lf 7084274890716363292816) (lf 46734143692805) (lf 130307766132901)) (node (node (lf 5435957257) (lf 3260747) (lf 5435957257) (lf 5435957257)) (lf 1400875) (lf 14832738501) (lf 68726792429645)) (node (node (lf 47832447000599) (lf 3309935) (lf 47832447000599) (lf 47832447000599)) (lf 11879702701) (lf 123709622509781) (lf 132507057856689)) (node (node (lf 85837127537679366701088780) (lf 125356540198966) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 16980123829) (lf 69825498701911) (lf 141303419248833))) (node (node (node (lf 11074084997) (lf 3522861) (lf 11074084997) (lf 11074084997)) (lf 55528894341157) (lf 1026932878649892996) (lf 13208364209916567371814)) (node (node (lf 1812127763) (lf 3473749) (lf 1812127763) (lf 1812127763)) (lf 1053944578930204834) (lf 12396644407632368042000) (lf 139104127590605)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 6376104027) (lf 679987)) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (lf 35738356211743) (lf 140202699612319) (lf 3449251))) (node (node (node (lf 9731907717) (lf 3522871) (lf 9731907717) (lf 9731907717)) (lf 125905692565637) (lf 12101532530700077023240) (lf 15638257893)) (node (node (lf 29139004497941) (lf 3342687) (lf 29139004497941) (lf 29139004497941)) (lf 15906218125) (lf 6107603027) (lf 13503584176538450182190)) (node (node (lf 972865490711134356) (lf 85772107743256) (lf 972865490711134356) (lf 972865490711134356)) (lf 4228309031) (lf 51133398294557) (lf 8255266875)) (node (node (lf 8191210140627843104918) (lf 1867876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691372719) (lf 123710025179345) (lf 3260687))) (node (node (node (lf 774704907479523460) (lf 3506497) (lf 774704907479523460) (lf 774704907479523460)) (lf 1035927981531652258) (lf 181426532859980) (lf 15906726059)) (node (node (lf 117108525703317) (lf 3539301) (lf 117108525703317) (lf 117108525703317)) (lf 16040452267) (lf 119311307415701) (lf 62129856913489)) (node (node (lf 120407194837147) (lf 102266124582956) (lf 120407194837147) (lf 120407194837147)) (lf 11585104751532957909034) (lf 139103053766869) (lf 1720444884831944766)) (node (lf 87046200935750735069642768) (lf 1581121) (lf 6913040483) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 55531042021381) (lf 129757943210148)) (node (node (lf 14026940557) (lf 3457357) (lf 14026940557) (lf 14026940557)) (lf 58827831877675) (lf 14832738445) (lf 110016382146554406048989228)) (node (node (lf 10256777031044749778962) (lf 3441009) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132504104607919) (lf 123709622509721) (lf 141303419117745)) (node (node (lf 10478164982626875768844) (lf 131953878499386) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12148121757) (lf 69825364418591) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3309873) (lf 13221601413) (lf 13221601413)) (lf 10773348923200854310916) (lf 179226167279687) (lf 16040911047)) (node (node (lf 10134659219) (lf 3408215) (lf 10134659219) (lf 10134659219)) (lf 24741897609229) (lf 132505178579145) (lf 9298240007368015970476)) (node (node (lf 2214797333) (lf 3416479) (lf 2214797333) (lf 2214797333)) (lf 3691405331) (lf 8255168603) (lf 2089143)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (lf 34638576148527) (lf 1144036915530088606) (lf 3514795))) (node (node (node (lf 10268844169) (lf 3309881) (lf 10268844169) (lf 10268844169)) (lf 30239724199971) (lf 119310502109321) (lf 132506789388489)) (node (node (lf 29139004465157) (lf 3473761) (lf 29139004465157) (lf 29139004465157)) (lf 4228259887) (lf 12470404365078758055954) (lf 140203907735783)) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 53332555767837) (lf 208915598884972)) (node (node (lf 53328528793629) (lf 138553901154406) (lf 53328528793629) (lf 53328528793629)) (lf 140200686117023) (lf 141302345474265) (lf 3490065))) (node (node (node (lf 253969) (lf 3227973) (lf 253969) (lf 253969)) (lf 11879637129) (lf 15705260236) (lf 62129722712165)) (node (node (lf 99516339626117) (lf 3457383) (lf 99516339626117) (lf 99516339626117)) (lf 8781505959783715651750) (lf 118761551593620) (lf 13577312605488510992432)) (node (node (lf 120407194820755) (lf 123156845821996) (lf 120407194820755) (lf 120407194820755)) (lf 104466155389082) (lf 123709890928797) (lf 17114587327)) (node (lf 106113677910169) (lf 1441187619047604256) (lf 6913024035) (lf 3375389)))) (node (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (lf 11476967587) (lf 117111747322053) (lf 1062977070777794724)) (node (node (lf 11879587985) (lf 3244369) (lf 11879587985) (lf 11879587985)) (lf 96218878664867) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 100615985504407) (lf 3539313) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607917) (lf 119311307448473) (lf 9445818464107209818288)) (node (node (lf 10537312397) (lf 116561118134336) (lf 10537312397) (lf 10537312397)) (lf 1135012671697354924) (lf 123710025195735) (lf 3227907))) (node (node (node (lf 7231862348606289805445) (lf 3473717) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565667) (lf 15436677319) (lf 1071984270166769830)) (node (node (lf 1220629) (lf 3539287) (lf 1220629) (lf 1220629)) (lf 11068262641749675245580) (lf 123709085524113) (lf 62129856929895)) (node (node (lf 119307280507029) (lf 3539325) (lf 119307280507029) (lf 119307280507029)) (lf 3557187621) (lf 14967087323) (lf 139653413519542)) (node (node (lf 10805829783) (lf 138552693194836) (lf 10805829783) (lf 10805829783)) (lf 69823216705567) (lf 12986944728738600452128) (lf 3178761))) (node (node (node (lf 1155085) (lf 3506491) (lf 1155085) (lf 1155085)) (lf 1324114368627269666) (lf 7969930299079227113608) (lf 1080992019110461640)) (node (node (lf 86321931657363) (lf 3228003) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 51132995510293) (lf 140203773485231)) (node (node (lf 50029725442067) (lf 102265050841116) (lf 50029725442067) (lf 50029725442067)) (lf 104465886920854) (lf 68725718556749) (lf 17249050845)) (node (node (lf 53328528777241) (lf 2064508) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866527) (lf 141302345474209) (lf 3211543))) (node (node (node (lf 1302673) (lf 3375433) (lf 1302673) (lf 1302673)) (lf 15637717129) (lf 7315529805) (lf 59930565189677)) (node (node (lf 6641530511650192507012) (lf 3391851) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446959) (lf 1540282755446358086) (lf 13577312604388730732592)) (node (node (lf 981871590655615122) (lf 100067638165556) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980123835) (lf 121510330736797) (lf 141304359002337)) (node (lf 106113677893785) (lf 141300197744817) (lf 59930162520101) (lf 3490077)))) (node (node (node (node (lf 4630683653) (lf 3375405) (lf 4630683653) (lf 4630683653)) (lf 29140078338083) (lf 125907571875973) (lf 61029942616135)) (node (node (lf 1204243) (lf 3342675) (lf 1204243) (lf 1204243)) (lf 129205167022243) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 118209782210711) (lf 3506547) (lf 118209782210711) (lf 118209782210711)) (lf 16174686353) (lf 977398781112287384) (lf 1007699)) (node (node (lf 8117288054694580748428) (lf 1572928) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1564735) (lf 123710025162911) (lf 3293443))) (node (node (node (lf 40133852209157) (lf 3408183) (lf 40133852209157) (lf 40133852209157)) (lf 15369347237) (lf 57729259987013) (lf 62129454243913)) (node (node (lf 29139004465171) (lf 3211615) (lf 29139004465171) (lf 29139004465171)) (lf 11879686315) (lf 1008921229187940496) (lf 69826572574767)) (node (node (lf 88520954912905) (lf 3441023) (lf 88520954912905) (lf 88520954912905)) (lf 12148056213) (lf 53332555817045) (lf 8389615675)) (node (node (lf 12819095707) (lf 1835104) (lf 12819095707) (lf 12819095707)) (lf 106115691405495) (lf 1585320401323032608) (lf 3244301))) (node (node (node (lf 9887797112474236461060) (lf 3375425) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12282355879) (lf 8560262142083443753096) (lf 7449960547)) (node (node (lf 117108525670547) (lf 3391845) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 12544200348022960848916) (lf 1144046262788374702)) (node (node (lf 10404224882845128286226) (lf 131951865233436) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362510361) (lf 105181121531399715726917660) (lf 69827243663455)) (node (lf 35736342700049) (lf 9371810785588751548590) (lf 9445746397716005191840) (lf 3375385))) (node (node (node (lf 1187857) (lf 3490121) (lf 1187857) (lf 1187857)) (lf 1044931881714614408) (lf 100344827939109294114897932) (lf 62129722662957)) (node (node (lf 7822230220957885309060) (lf 3309933) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 62126769446929) (lf 12617996332616565440534) (lf 132507192107185)) (node (node (lf 15944730714125) (lf 131953475846196) (lf 15944730714125) (lf 15944730714125)) (lf 16980074669) (lf 9298154428528259072156) (lf 141304358772929)) (node (lf 106113677861009) (lf 1613893) (lf 107598382910851810972958756) (lf 3178785))))) (node (node (node (node (node (lf 286739) (lf 3457315) (lf 286739) (lf 286739)) (lf 8264866511433774596240) (lf 55530236715013) (lf 128108474179749)) (node (node (lf 5436088337) (lf 3293515) (lf 5436088337) (lf 5436088337)) (lf 32438747504683) (lf 15906480325) (lf 68726792429613)) (node (node (lf 47832446984211) (lf 3342703) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849709) (lf 119311441764553) (lf 141303419347153)) (node (node (lf 10478164982626875818004) (lf 1490998) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12953428125) (lf 53332690001951) (lf 1157564759124345056))) (node (node (node (lf 13221568645) (lf 3522863) (lf 13221568645) (lf 13221568645)) (lf 55528357404677) (lf 1026937276964839556) (lf 13208337187768711561254)) (node (node (lf 3422740499) (lf 3490133) (lf 3422740499) (lf 3422740499)) (lf 1417261) (lf 12396716465226405969936) (lf 139104127590573)) (node (node (lf 1677910037) (lf 3219847) (lf 1677910037) (lf 1677910037)) (lf 3557187619) (lf 6241869907) (lf 1666398938913718322)) (node (node (lf 2080595991) (lf 131954818023496) (lf 2080595991) (lf 2080595991)) (lf 69823350956087) (lf 1008928926708973726) (lf 3457285))) (node (node (node (lf 10268778629) (lf 3178809) (lf 10268778629) (lf 10268778629)) (lf 125906229436549) (lf 114912455614601) (lf 132506789404873)) (node (node (lf 46731190542357) (lf 3375457) (lf 46731190542357) (lf 46731190542357)) (lf 8707655931444491223180) (lf 5704933395) (lf 132507192090855)) (node (node (lf 972861642219094152) (lf 94568200896536) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228309015) (lf 68725718605853) (lf 8255135803)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 123710025179297) (lf 3293455))) (node (node (node (lf 918820095555379332) (lf 3522881) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879637157) (lf 1794253) (lf 16040943787)) (node (node (lf 99516071190661) (lf 3359079) (lf 99516071190661) (lf 99516071190661)) (lf 12819226791) (lf 121510330671253) (lf 62129856716849)) (node (node (lf 102814874558611) (lf 105564659515436) (lf 102814874558611) (lf 102814874558611)) (lf 11585104751532957909018) (lf 121510733455517) (lf 1720444884026638398)) (node (lf 87046201075363972919787536) (lf 4362592305) (lf 7181475939) (lf 3277083)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (lf 3422904355) (lf 11953868503918762827780) (lf 1062977070777794724)) (node (node (lf 10805715081) (lf 3490125) (lf 10805715081) (lf 10805715081)) (lf 58827831894059) (lf 15906480269) (lf 132507057873125)) (node (node (lf 87421443301523) (lf 3457393) (lf 87421443301523) (lf 87421443301523)) (lf 12953460909) (lf 119311441666201) (lf 9445818464107210014928)) (node (node (lf 10805813403) (lf 1523770) (lf 10805813403) (lf 10805813403)) (lf 16980025517) (lf 12913153249393756520478) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3375413) (lf 11074183301) (lf 11074183301)) (lf 11611185315) (lf 179227241021511) (lf 16040911015)) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (lf 59926403964965) (lf 132506252353741) (lf 9298226494919463764140)) (node (node (lf 10330320810210796666888) (lf 3441021) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959840803) (lf 6376087579) (lf 1892567)) (node (node (lf 6375858207) (lf 125358553464916) (lf 6375858207) (lf 6375858207)) (lf 34638576148511) (lf 1843297) (lf 3522821))) (node (node (node (lf 13490069641) (lf 3359035) (lf 13490069641) (lf 13490069641)) (lf 56628540137507) (lf 128106595131529) (lf 16175145189)) (node (node (lf 46731190509573) (lf 3490145) (lf 46731190509573) (lf 46731190509573)) (lf 7449485359) (lf 1744981) (lf 132507192058031)) (node (node (lf 17044376608787) (lf 1245208) (lf 17044376608787) (lf 17044376608787)) (lf 12819292327) (lf 68725987057741) (lf 208915598884956)) (node (node (lf 35736342749209) (lf 1966192) (lf 35736342749209) (lf 35736342749209)) (lf 105015911309487) (lf 123709890961569) (lf 3391763))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (lf 15637815463) (lf 1679437) (lf 68727060930667)) (node (node (lf 117108525670533) (lf 3506535) (lf 117108525670533) (lf 117108525670533)) (lf 1450033) (lf 120960574849172) (lf 111225344864161882050265136)) (node (node (lf 120409073901723) (lf 125355869110316) (lf 120409073901723) (lf 120409073901723)) (lf 12953542837) (lf 139103322218701) (lf 140203773386943)) (node (lf 123705863954585) (lf 12953575601) (lf 13060772241828668530722) (lf 3391773)))) (node (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (lf 11476983971) (lf 125907840344261) (lf 1892455)) (node (node (lf 14027071633) (lf 3195219) (lf 14027071633) (lf 14027071633)) (lf 102815948431523) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 118208171548823) (lf 3359091) (lf 118208171548823) (lf 118208171548823)) (lf 132503030833297) (lf 123709622395033) (lf 9445818464106941382832)) (node (node (lf 121506572181645) (lf 125357211287616) (lf 121506572181645) (lf 121506572181645)) (lf 1135012671697289372) (lf 140202833862875) (lf 3252619))) (node (node (node (lf 1122313) (lf 3506485) (lf 1122313) (lf 1122313)) (lf 125906229436579) (lf 15436792007) (lf 1908841)) (node (node (lf 15944596496403) (lf 3359067) (lf 15944596496403) (lf 15944596496403)) (lf 11068532859376786292772) (lf 132505178546321) (lf 69826572574827)) (node (node (lf 88520954929289) (lf 3359103) (lf 88520954929289) (lf 88520954929289)) (lf 3557187605) (lf 14832853147) (lf 8523849851)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 69823216672815) (lf 1585320401457348640) (lf 3211529))) (node (node (node (lf 24740957921293) (lf 3522875) (lf 24740957921293) (lf 24740957921293)) (lf 11745419427) (lf 8560226109437932765320) (lf 1925227)) (node (node (lf 99516071190675) (lf 3309923) (lf 99516071190675) (lf 99516071190675)) (lf 91277957943850287122169894) (lf 1531274456545771588) (lf 140203773452463)) (node (node (lf 50031738724379) (lf 105563585773596) (lf 50031738724379) (lf 50031738724379)) (lf 4362526773) (lf 51132995575837) (lf 16980484317)) (node (node (lf 35736342732817) (lf 2080894) (lf 35736342732817) (lf 35736342732817)) (lf 140200551833775) (lf 123709622460577) (lf 3227927))) (node (node (node (lf 1433745) (lf 3408201) (lf 1433745) (lf 1433745)) (lf 15637815433) (lf 6241755205) (lf 68726792478765)) (node (node (lf 7822122132367603810436) (lf 3441003) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416605713) (lf 1540282755446358038) (lf 132507192107241)) (node (node (lf 981886983952629915) (lf 105565196386356) (lf 981886983952629915) (lf 981886983952629915)) (lf 12550840493) (lf 139103053717661) (lf 141304359002305)) (node (lf 123705863938201) (lf 12953460897) (lf 59930162274341) (lf 3522845)))) (node (node (node (node (lf 4630814725) (lf 3391789) (lf 4630814725) (lf 4630814725)) (lf 55528357404707) (lf 125908377247941) (lf 61029808365639)) (node (node (lf 1543675923) (lf 3375445) (lf 1543675923) (lf 1543675923)) (lf 837765199746654370) (lf 53331750363153) (lf 139104396091597)) (node (node (lf 963857191877664914) (lf 3539315) (lf 963857191877664914) (lf 963857191877664914)) (lf 132504104607889) (lf 1008925627905540248) (lf 1007667)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (lf 35738356244535) (lf 140202833862815) (lf 3326211))) (node (node (node (lf 40133852274697) (lf 3424567) (lf 40133852274697) (lf 40133852274697)) (lf 12148056197) (lf 57729796874309) (lf 62129454227529)) (node (node (lf 46731190509587) (lf 3244383) (lf 46731190509587) (lf 46731190509587)) (lf 15906250925) (lf 1080978823225868432) (lf 69826438324327)) (node (node (lf 119307280490633) (lf 3473791) (lf 119307280490633) (lf 119307280490633)) (lf 12148048020) (lf 68725987057755) (lf 8523833451)) (node (node (lf 12819095703) (lf 138553498501216) (lf 12819095703) (lf 12819095703)) (lf 106115691405487) (lf 123710025212121) (lf 3162383))) (node (node (node (lf 9887797121270329483268) (lf 3408193) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15503581351) (lf 745549) (lf 7449960491)) (node (node (lf 117110136283283) (lf 3424613) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 1531274456545656852) (lf 1144045712696983726)) (node (node (lf 10404368998033204142098) (lf 1277980) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 171527438237720) (lf 123709890978005) (lf 69826438225983)) (node (lf 53330676293657) (lf 9371810785588751548574) (lf 9445746397716005126304) (lf 3490073))) (node (node (node (lf 3288473613) (lf 3162443) (lf 3288473613) (lf 3288473613)) (lf 127554490237064) (lf 14027432133) (lf 68727060930637)) (node (node (lf 1237015) (lf 3211631) (lf 1237015) (lf 1237015)) (lf 11215908654132681342992) (lf 122610110881943) (lf 132507191877809)) (node (node (lf 51129237069845) (lf 1474612) (lf 51129237069845) (lf 51129237069845)) (lf 16980074653) (lf 1826911) (lf 141304224686305)) (node (lf 123705863905425) (lf 46734412161093) (lf 13134550210374361710628) (lf 3211553))))) (node (node (node (node (node (lf 141839281831940) (lf 3178789) (lf 141839281831940) (lf 141839281831940)) (lf 8265006124671624773776) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 5436219409) (lf 3342667) (lf 5436219409) (lf 5436219409)) (lf 32438613270563) (lf 13758931085) (lf 59930162339885)) (node (node (lf 47832447049751) (lf 3375473) (lf 47832447049751) (lf 47832447049751)) (lf 12953460911) (lf 119311441764505) (lf 141303419347121)) (node (node (lf 10478164982626875817996) (lf 138550679928886) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 16980123821) (lf 69825498701855) (lf 1157564759124345024))) (node (node (node (lf 10000375941) (lf 3178801) (lf 10000375941) (lf 10000375941)) (lf 55528894275589) (lf 1630279) (lf 13208364209916567142438)) (node (node (lf 3422773267) (lf 3539285) (lf 3422773267) (lf 3422773267)) (lf 26941055131685) (lf 12396716473473078755344) (lf 130307497500845)) (node (node (lf 2214797335) (lf 3375485) (lf 2214797335) (lf 2214797335)) (lf 3557187603) (lf 6241869851) (lf 2089191)) (node (node (lf 6375596059) (lf 1638472) (lf 6375596059) (lf 6375596059)) (lf 69823350956079) (lf 1144037465621479582) (lf 3482023))) (node (node (node (lf 110511187370117) (lf 3211577) (lf 110511187370117) (lf 110511187370117)) (lf 8412526040113556504708) (lf 114912455598217) (lf 16175145191)) (node (node (lf 29138736029701) (lf 3408225) (lf 29138736029701) (lf 29138736029701)) (lf 1433647) (lf 6107619411) (lf 140203907735787)) (node (node (lf 972865490711134344) (lf 102264782405656) (lf 972865490711134344) (lf 972865490711134344)) (lf 3691307031) (lf 53332555767885) (lf 2072701)) (node (node (lf 18144022470681) (lf 131956831289446) (lf 18144022470681) (lf 18144022470681)) (lf 140200686117047) (lf 123710025113761) (lf 3326223))) (node (node (node (lf 918828891648401540) (lf 3547567) (lf 918828891648401540) (lf 918828891648401540)) (lf 11208532105) (lf 1925325) (lf 130857723322538)) (node (node (lf 117108257235077) (lf 3408231) (lf 117108257235077) (lf 117108257235077)) (lf 16040452263) (lf 120960776315076) (lf 62129722499121)) (node (node (lf 120407060603027) (lf 109962706092076) (lf 120407060603027) (lf 120407060603027)) (lf 11585104749883086422042) (lf 123709890928845) (lf 14093884496544365527102)) (node (lf 88521357631641) (lf 4362592289) (lf 6778806307) (lf 3293467)))) (node (node (node (node (lf 10872832132) (lf 3227943) (lf 10872832132) (lf 10872832132)) (lf 87650737709102135901454371) (lf 11953940561512800755716) (lf 127558718357668)) (node (node (lf 11879456905) (lf 3178833) (lf 11879456905) (lf 11879456905)) (lf 10994736874783114616866) (lf 8707854109071898083468) (lf 139104396091627)) (node (node (lf 100615582834835) (lf 3482023) (lf 100615582834835) (lf 100615582834835)) (lf 11879686289) (lf 123709622493385) (lf 9445818464107210014896)) (node (node (lf 10537361557) (lf 138550948364346) (lf 10537361557) (lf 10537361557)) (lf 16980025501) (lf 12913288357932669026334) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (lf 12148056227) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 10403111059) (lf 3473751) (lf 10403111059) (lf 10403111059)) (lf 59926403964941) (lf 123709085556881) (lf 9298240007367613317292)) (node (node (lf 88520954929301) (lf 3473789) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 6107586587) (lf 1892535)) (node (node (lf 86441664369572614550798358) (lf 131955623329876) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705591) (lf 53332689952801) (lf 3547567))) (node (node (node (lf 13490135177) (lf 3391803) (lf 13490135177) (lf 13490135177)) (lf 56628540203047) (lf 128107668906121) (lf 15638241481)) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 51132995624981) (lf 140203907735727)) (node (node (lf 32437673631771) (lf 138548666662936) (lf 32437673631771) (lf 32437673631771)) (lf 12819292311) (lf 53332555702301) (lf 1711436586065690716)) (node (node (lf 53330676293663) (lf 138554572243056) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309471) (lf 141302345474257) (lf 3424531))) (node (node (node (lf 385055) (lf 3293511) (lf 385055) (lf 385055)) (lf 15637733513) (lf 5436448837) (lf 62129722712109)) (node (node (lf 117110136348821) (lf 3539303) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622125) (lf 990910679573102740) (lf 13577312605488510795824)) (node (node (lf 120409073868947) (lf 131952938975276) (lf 120409073868947) (lf 120409073868947)) (lf 12953542829) (lf 139103322218653) (lf 1153061708313116862)) (node (lf 123708011454623) (lf 12953575585) (lf 1876069) (lf 3440925)))) (node (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (lf 93469629776035) (lf 125908377215173) (lf 61029942616163)) (node (node (lf 14027202705) (lf 3227987) (lf 14027202705) (lf 14027202705)) (lf 102816082649251) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 118209782161559) (lf 3391859) (lf 118209782161559) (lf 118209782161559)) (lf 12953460881) (lf 1008925627905638600) (lf 9445818463007429755056)) (node (node (lf 14832345237) (lf 126456722931776) (lf 14832345237) (lf 14832345237)) (lf 1135009372759752860) (lf 123710025195679) (lf 3260675))) (node (node (node (lf 13745036271621) (lf 3522869) (lf 13745036271621) (lf 13745036271621)) (lf 12148121765) (lf 1646665) (lf 62129454243941)) (node (node (lf 29138736029715) (lf 3277149) (lf 29138736029715) (lf 29138736029715)) (lf 11068532859376786292748) (lf 132506252353681) (lf 69826572574823)) (node (node (lf 119307817394327) (lf 3383707) (lf 119307817394327) (lf 119307817394327)) (lf 3557072917) (lf 122060556427418) (lf 8389615723)) (node (node (lf 14966595743) (lf 1753174) (lf 14966595743) (lf 14966595743)) (lf 69823216672799) (lf 12986944728738600452128) (lf 3227913))) (node (node (node (lf 24740957888517) (lf 3244351) (lf 24740957888517) (lf 24740957888517)) (lf 12282290339) (lf 8560262138234951729288) (lf 7449976939)) (node (node (lf 117108257235091) (lf 3342691) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 1531274456545771540) (lf 1144046262788374758)) (node (node (lf 32437673615379) (lf 125354795368476) (lf 32437673615379) (lf 32437673615379)) (lf 3691421721) (lf 68725718556701) (lf 140754468831452)) (node (lf 53328528777233) (lf 140200551833759) (lf 9445746397716005191888) (lf 3277079))) (node (node (node (lf 1433759) (lf 3424585) (lf 1433759) (lf 1433759)) (lf 96768164659336) (lf 7315497029) (lf 68727060930661)) (node (node (lf 7822230220957885309074) (lf 3457387) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 62126769446957) (lf 1540278906820018198) (lf 141303419363565)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (lf 12550840477) (lf 8265136760400524181660) (lf 141304358904033)) (node (lf 106113677893777) (lf 17248559265) (lf 13134568226422340206660) (lf 3440927)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3440941) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894275619) (lf 125908377182341) (lf 61029808365607)) (node (node (lf 1812111379) (lf 3391829) (lf 1812111379) (lf 1812111379)) (lf 1053937981860438178) (lf 62127843385361) (lf 139104396091565)) (node (node (lf 963870386419859607) (lf 3252619) (lf 963870386419859607) (lf 963870386419859607)) (lf 8855301943827497320592) (lf 1008925627771322520) (lf 811091)) (node (node (lf 2214846487) (lf 116561655005256) (lf 2214846487) (lf 2214846487)) (lf 35738356244511) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 1188963496839159812) (lf 3473719) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 15369412773) (lf 12101532530700077023300) (lf 132506789404901)) (node (node (lf 46732801122323) (lf 3277151) (lf 46732801122323) (lf 46732801122323)) (lf 11611185293) (lf 1080987069898653840) (lf 69826438291503)) (node (node (lf 119307817394313) (lf 3506559) (lf 119307817394313) (lf 119307817394313)) (lf 1499191) (lf 53332555816989) (lf 8523833435)) (node (node (lf 14966579351) (lf 126459138850916) (lf 14966579351) (lf 14966579351)) (lf 106115691405471) (lf 123710025212113) (lf 3211535))) (node (node (node (lf 86321394720901) (lf 3440961) (lf 86321394720901) (lf 86321394720901)) (lf 15503646887) (lf 876621) (lf 109412288176133265261609002)) (node (node (lf 86321931657349) (lf 3457381) (lf 86321931657349) (lf 86321931657349)) (lf 11745452199) (lf 121510599237829) (lf 1974385)) (node (node (lf 10404369013426501148690) (lf 98967589650476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1531963) (lf 139103322218715) (lf 1720444884832075870)) (node (lf 53330676293649) (lf 9371810785588751483038) (lf 9445746397715736690848) (lf 3522841))) (node (node (node (lf 2214731785) (lf 3195211) (lf 2214731785) (lf 2214731785)) (lf 127555161342088) (lf 14832771277) (lf 68727060930605)) (node (node (lf 47830433718291) (lf 3244399) (lf 47830433718291) (lf 47830433718291)) (lf 11216124835161333678124) (lf 14430036119) (lf 141303419347177)) (node (node (lf 51129505521685) (lf 102266795671606) (lf 51129505521685) (lf 51129505521685)) (lf 12953493677) (lf 53332690034775) (lf 141304224686273)) (node (lf 123708011454617) (lf 55530505183301) (lf 13134568224772871192612) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac00b800104fa0b6418f87f10bde25c44be8a6514f229b44e9833d01aa0de4007898d04b205544e485e314fa1a1c339846310fe1e443e9810b09e2130421a8aa30a2a26b23f8c9711386299430586690d2e0ae44e988210aae1e9c3f8818a92ef09fc140821112f225dc4d9800e92f30a0413f8211151e25e44f2899713b6145453589bb09822a4a4edc28113b605124f2c281047e25f24bcca8112f227940a245fb806e17ec4a649a38572268c3a54ab7921e24ba559c9e9067602c22fdc5fb133509ee116830304aa09ea2fdc0390bf6269a527c5fd132b265446f45fb806a03f453a85fb061a01ec0088a4f13762acc5408aaf028e08b40f58277156b095403c4ab380fe005c00a8019002625a2558c9250fa52abe54789b0955b29d4555c96913750efe1df8078949f00d42fd80830102005c00c8a85149d2aa646f890f11452a1631a86510c92193c4e4897d138627342f185fd0706236c4e987a10cee2a12527c30d050208dc4be45fb8bf62aa24d4c25b149d267e31a8383133e26a2554c039134d2a7e12b83529513233c49849938662264a2fdc9710bf6266a53dc2db036a01e2230c7e1010201fc0358017002a0064009800112ca149c2aa84608bf7004c00c8017010217ec32886490c9e257a527c3c306a5257e4ce89c28bf700d407e80110026006400a801700f600e403f80810106052c2fd895f0bde265c1838a75137625f44b48a81145b051c4d5c1eb00f1257e01a80fd0022004c00c8015002e01ec01c807f0102020c0a585fb12bd2696183825b04fd1186230815f05660c8c410899586721e9c419495f938629d44be89bb12be25a62a5896583161fbc3d1883111420ce439184da92bf2a040a381eb136201e45468307001e08c414045fb8bf6257c4b247f58f5e1fd22fdc969132a269431a86510c9217ea4d2c969135626524d1c92f1343243c410499f94f6269433f86f305722074484499392ee0e0c4d48993134229e4342899f14fa03a42f18141134607ac12e8078934326845278a2c9493105c307496b860e01e24afca7512d60cc4524895e939724244ccc92b11b5265e140827f0422091a2fdc9cb133217ec4cb49cb8706272a542c9090de5272e4e58a7b8d0a0ae453d86009397272c2fd89ce94f31a142ab8a9f057126ae4d589bd93d226ce06a80b0935b136454289ba935709f4140833d01aa003c12c899b063226764e685fb139125a6327823f14da0cc430586690572207c41087a30f4e22843f8818b133a25a44d583830aa226ca4ceca690c9e08fc14082d91512155c4ce831f07060fd453c89bc933b0c6434b899c932b29b44ca8a4913592a9e3d08aa5918e16ea551c45908ae11f42124a499512152c5244aa18982136254fc18b1042243c3f84a9d8aae1d3a54dc54b03152a663e98a97924a1f8240ec92b10392a5606e80b094df152c5378a498b762836524889e932709f413f89e9060e035403c81eb028125d650688da92bf257c4b3496f92de0c34188899892df259418c896e92d325d4536899292bf257c536896895271364542c54b15092a46417885c951b144c5464a8f8a26003c546c0d702892a2e11d82769513152c26e4817924a205a543c5970a6d2a1645087a30fde062a532c97d14da26c2230c06d0006205c2308a6494c701ac0368037068e298a4f2c22f13c92a0e2588458949f293c4bb4a818a2626c253fc4b10bc117ee2f1867b0c6e0ae453d85fa94fb0ae42ff8a7b903e26e649088dc932b26e44ca8a798a2a051a53bc64f0c1126564ca81ff137126ae53689ab132629d628a81ff028d29ce3d188a109b929c618c870e934b26944d04a6f8982136a536c0e90a260512535c50d136d29a6327823f04f9299e18c871488c311840aa829094cb21fc3f0806b0002057c145846294c7000c000810914c309443eb88119202204252fca3707d529763af8a5b947e231252cc3af0ec5295e35c86b314ab01c423187bf124a21fa529c56b09d129462b484e8949f08fc4d048cd919e2332526c5b5149724a4524c92b118d291e5048908948b28fc48349a58c9a269251bca37126923a649088e890871ebc4214a438a9607642da4a4191b228fe49b8934947b23a4490893a947724ec41ec921107928e649d88ad924222b251bc93710b520de3d78836946b1c943a68915146724dc4934a31941e20d2517c0d709d128b619e80e914570394513c60f144e182a514c5570e99289e2428420944b07f403c4a23922a1c92510c4c10aae135a50fc31903d60fe23e3c0710f3e1f1a50ec5510b69286e1248276943308541314a17863209e250ac31b009609fa509c4c10e4928464f9892c941f1eac4524a0d92562172505c85d141324ac4944a07847e0cf2502c8d9140724dc4724839926e20e2500c18b030a015c0a8814f0f77001c038878f124a1efa02ec18b030a01740a887bb13ff001c3c9c7950f2527f648788de90cb1ebc43249fb9256227a4fcc07300ea0f624fbc00708c61e4c48f888093eb15a43ab49f38f4620c24f8c4b706361c523cec0070f3e1e724f7c73b0e9520be495882e93db0c4438749eb80e20c04413c7bd1246209a4f4c22f047a003a4f3c64704be09fa4f2c0d5001d278e12786b90c45278624b854f0b75277e29f857f0b69277620b84e693b7035407289d9845e003a4ebc35512f9) (ReplayFast.packedGroup 6 0xc2c03c496981260b7403c478d8f1a21f423149678d6e160c3b2495f89421bca4a5c7350e952526191833914221d2a4a1c4c109e922862208083087d227e124825f1392215e2f18622908b1d041b1481f8e3a1d8a3f9c73b073a1d3450583ea8fdf24b43f6c92111411f8618681828fb31c743a647b185ca09fa3d5c4170c111e8635b86e88f3f059405847958d0a268a1dfc87f08c500de194839d06c9000601b800112990ef63d587f287731e8444f84d886c30c8c19c427b87a20f4c03c4183845a09da0adc0e30aea13a203fc7d908c61e7c4434017877a0efa00ac5830ec5004e18180788003056c07e8083010201fc01c807b002e005400c8013006a004400087e101fa257413d818313220dfc4b3899f1325060e4ae833114ca266c1bf8a85070625c44e9855714f2060c4e187ef047e1e8c14088a1060e0d84516427b934e03f44ae833114ca06043f787a311420d840a280d504f6003a1b0c51509ba152c4dd427b81fa06043f687a110ba0fac1cd834504f5000601c89a7006a006400a803900fe020c1b08177000229d2035c18f06d500061b080fd006a2aac1b0897d136200d407e8a8f1376020c040807f006e01ec036806b002e005400c801100020d5408489850faa1e5442b87b114d625dc44f88a50f421eac42e88c7106a0fac2dc83390b060c8c1dc47b1828e05140f380d300f2003c54f839b079a0f5439883eb131a27544db885b0e82160c3d889350ec50d8601c8361134d1f4612d83cd06a51e46190833886c3020c040807f007201ec00b80150032004c01a801106c229d407e897d0f221334289814713362abc0f58079060e095455982770ca21924327822d12be25c23c8c0fd13622ab44cd436192ba056c07e808100fe00dc03d806b002e005400c8013006a004400081810fda1e8442e83eb07360d1408487d10f1a21141ae8a93028e05141b080f9001a2abc4c2896906a626ec12d89ac86c31334557827b953e26120adc037154a01fc07e814b02b609ec4a18081002e004c502894b0f22227c45087a10f46217440f837707160e044a3894512920d841594a0581de2812552c0350032005401c807f010603f413d815b12ba1f860708141028a07d44d38a81137625dc1c7889f13a61e842a48aa48f2309ec01b806b002a00640008aa102161f4c3c887e102ba14bc29384da82b709ec041807f007200dc00a8019006a056c53a894c95771d8c558ca3f124d29d607e89a712ba266c0f98a75028e26ec5408977113e1e844638ab10712274a55cc3c9079601e2559c27f04220a02558c5490b75056e01c89a7006e056c4a64aab8a26038c0a24a9b861209fa0adc27b01fa00d40ad8513028a2a66071895c951f14540fa814694fb28c419c415b84f600dc0358017002a0064000897d13ae04243e987910fc205740ad852f0a4e0c8c19c8835119e26c445284da94c708c413e46a58d4a182a4f2c92b0fd9271e334871093831a5c30549bf8cd214e43ab49bd86221a7c38b436186c20faa4b2c23711bb0c4414047f1890a120c3ab45fb84be09f213dc037129a00e44d387f100fe00dc0358017002a0064009800104f618d4324864f1392270c2f185fd11ba237c3d187a70fde20cc0c583390a4e0c84191815f08c32a64084427b806a004c00c8015002e01fc3f885fb1526004423083e302ee03f403d8147151e09ec10381b5153e239216dc25711c909ee008803501fa118454780130032005400b807f0fe217ec5498147137a0cc403d81ed00f209ec12a899705b60d4c472c3551309118601a80130032005400b807f0fe22a4c198817701fa01ec0088147028a118447280f90476003413e828105b20c4403c81ed12ca18c453e496588ae116420a84be91cb118407e80350026006400a801700fe1fc45498145066200440bb80f9001a051c531803700f601ac0008aa3084e2a6c0f68079060609fc4f2825d086a13c408587d30f221f8443f8aaf00fe01ac00b80150032004c00089650a4e15540af846306460ce44168833106a1ec43d387ab11ca237c45284d90e3e26fc2ff866b0cae18a44e349bf938226fc359862895372a4c0a2833102ee03e40068aab155d11860098019002a005c03f87f10bf62a4c01b806b00022a6c230897095370cc4008817701fa00d40a280f9001a2aba549c51515562a0253ec4350e62098a230c35508c22ac40844a6f85ae085a536c0d506792816559833c93cb2a8c258845b084a119c24287170e221ddc173862f0db9276e39a86850e9525d64ba8600937b144c20b8a49046226ce00780d709d526b60f68078933b2814312482187360daa3f8c083010201fc01c807b002e005400c8013006a00443f88821134d25e62ab88db8e761d32410c63501fa1944324864f1392270c4be8a650bc626742fe897111b6237446f87a10f461e9c46387ef114625dc0a38821060601e40f689bb0a9616ea4bbcaa114d5208611b8277028e051406a800f04aa01e40f68a9b13751fc653180fd010601fc01c8017002a006401a80110fe2269c4be8a65046e09f41408311139a20844bb851514d629bc4dd4977938629b40a28aa301aa109c00782591392178c31b8625140a17f2410c2bd0c151fc601c89a701fa052c3f889bd12f91fc600880350026006400a807b007201fc07e814b0bf625dc1f18081006e)) (q (ReplayFast.packedGroup 6 0x29525c4c4410bfa2e1e4cc8874970b238c2fe4b8393fa17e25c0c741074200525bfc6610db12df6055811c96f727ec26e4b7993961baa5bbc74100292dd63a08ad096e71d7c5b8ca3909e52dbe16e86d896db10042fe4b6b893a124c49b4ad18d6e1d82543c5e30c4925260dd81c10a6d24de2c0858714a9083e14385eb041d24ae26284d6924b14b40ae49238e860d8a075c0eb01b2003a490c49714a9247e32e891d800e2064147491b947e1d823ddc2850f75246617b86f2922f015424e87bc921f15440ec8184921b06e4057812092030bcc3368a5491f31f1c4614295852a08b412b821691ef035c08788b902821f4447ac04b00f123ce280872d086523c606b8ad091d7113c27548d78086026246ac16d0aba2a1a469c5e50629233e2c08583110e1e643fc879d1183179c18a48b9821a05a405848b5829205042838120900f1e2c4ff880711021a0c11548598e76252240ac8591029202e42c880a8fd321643f444639182118a038c8c100e1001e46080068fcf23043f3486f918221ba3cbc9010f2d201648f88048997247c265480f923e203a3eac91f0fa921b648f886c8fef24943fb43bf924a0efa3c7c9250f1d1eb649187ac90cf248c45c42d590ce0b520d7c867035d007e433801e9047219c411489592422252054c921015121de4908876911b24ac4464825925620923e4c92b0f911f0649587c0909f24ac42747cd919e1f323dec8cf0f791e6e467879a9163233c458487b919e21ea442c90f11091f3e48787ce8f97243c3e547a5921e1e9244dc90f1219226648788ea90f3243c43c488b926e222a298c9370a61083e49b820e8e4b246c3924897923a1c9244ac9190e49223648b87248cbf23d432f488b91e2197a444c8f90cbd221647b865e904b23cc32f45ed91aa17b2402c8d30bd9200e46b85ec8a6322d429844cb912e132a400c89b09951fe644c84ca8fef2254265447b911211ea3e7c88b08f51f36446847a88c7221423142d5904a0b52107c801041d1f2e402820e8f93200c10741af8ff206ba3e2c7f7035d02a63e780a88f831f3405440898f9202223dec7cb011101c63e280708f5b1ef403847a98f8201c200fc7ad003d1e963d2801e8f371ea400f40078f36001a3cbc797000d2bd61fe8af492ef25dc5404b178ca22c5a4c9c513132528ce3b88a3294d3013c5344a1985be286258dc2e316352da61e3877907f1215e35b885696cf2bbc3a647c38f8601c25b2c6430c1d1e3e3c7800696c719343874b61808609da5afc84f125624e25aec36510ab219c42a484d926e213253dc09314f5004e187801294471c842fc4315926e288a182c315060a01e25adc10d01612d661fd84d48f2703441eec15d000e1e4c3f143db87ba01dc1ed487f88c61b0443f892511f92d5e022814696ab012c59481490916009c0344b538d9e1c4a5a8c1170a012d3e08780b0969b11fc24487129697012c0a04b498c9a1c5a5a3c58b0b1229523fdc24904fd10e62d8843909e5078603881e10f7a248c3fd460d8d3618323e1c9010f852d162c18b0e968708e4140457b82ee15ea5a0c04d01312cfe3488712967b04340a14b3b8e6a1d3259cc71f09a217f2306c23b0c192cde1fd80b309b52cd626084d696671c5438b84890cc211aa598c02d01f12cbe241847f08a12cb6027814892d70f141e1807887af0c5c4b543d587aa0f5c03c4b2b822e051a594c04b01312c9e3268a898d1a182a452c8a515121d42592c4c109ed2c8e24d86f29643192c3044b1f86320fe258ec4c115590cd6391833509b12c6e332829e963309043054b1786362c56026827e96270d2c13f4b11898e15fc2794b0f8e6a1d8a3c5c9230f16001a435c91f10d52c36027827e8f6f247c3db4aa78d3a1d5a494caa7125104ee046802102760142585ca03124d2c2639d8b078aa21d32443c88708c52c162b1853696070d4c133833c96031524260873b15c72b8c5784aff804a11340284afd8e3a1c843a78afb91be17e257cc4c10802136455485f695ef013c22b4af58c76100c57986250c42093435989f695e717a42f589f695e3152426b4aef8e36135a576c23f0c1d284e2008a1295d70fec574c6690c212b9e2608ae589ae2b8e45288cf12621d32570c74f15bf1fbc26b4add8e962b6e52386f2904f10a431242fd85fa209c0384ad991be17da55bc1d30b75237e55b88de8fbb2a243ee47df8cee1d2a3d7c7af0fbd1efe3df807095af10a42f1862095ab13b41fd844095a721941f54ad1822202c2567c2d705412b3631f860a9597126c2dd4ac984320cf2440c88108c52b1e26084d49427178c2fb49158bc6130426c8a13113a24dc48a4ac5880218f43004ac3819e2af2560c57d0b652afe2008aa0957b152c55dc40109b92abe11d860a955b032426c488386321c5a09ac13504ed20c620e86108f33118c3cc88828f4f106c30747a3906220cc3d187a7125a237c3a787190bf128960f68a2495571cec1d78abb0e952a96321827890fb1d8c558874c8f7317e438c874a80b7125c250846300b621f449187b89527158c27648a9926e22a2542c1fb062e0fe253cc09300f129d620e84e68c83105c320860e94cb090420f860e94671b1c347870c945b28cc4264935926a24dc4164a05861201e24d6c68d0c11267e07384ea9327011c20c84569323194438b431d863a) (ReplayFast.packedGroup 6 0x335e66b893898ff19dc63f8ce299f31c7419c4cf78e4632fe65f8338989b160c6268bf9128533d649c8a090e9133ce1d78b7499e313a4677c0dd001d33b646288a9128533ae26080c50aae33a63428ae099cf1cd42c18cd899cb152461b4ce38cee337a670cbab0f7e161c3b144d18e9224b44dc85ff09a228d266fc5e30c6e17e2601cc030b693376334871699ab19dc39a8cd498df31bc44e4a3b82060ebc6698a3b0029335666a87488fbb1f740964cdb8cc21b7266cc55103a6293266bca0913b5335635b89271406333a07dc5830d6e333c47688e9116224ec07d84f499a70ca41d7834899a319dc585c6b71616333e2f186370c45333602682808dcb2484372888a8fcb1f0c3f28a5502ba1d0c1b24ccb86f20e0c4c683a113353326395873113aa331e2c189b6998b06e408e428d91020a343d44cc3852e085a48dc7350d6e252c523892707ca246a511ca23067133060128424997f20d44f98a0f125a2d9a047c279011e09f265ec5831977076465cc7350aa22932583c735160d32de39a86770c7a2e4435a86bb0e96311c4938495093e28fc5a38762996b23a449d88ed116213cc38d875e97ff10a42c18bff0e321c7c5b94baf8d262eba53cc1b114f132ce34e868f08d532c6056853694ff143c53f4caf95de1d22656c7370ce21d2a655c4d919531c7c2fb4ca78a7e16042da4ca5822e23ca651c49b0b612ef62f28bbc98cf043c5464afb95f6276a2a2c54518cd328629f85810b6121a63c588690819327e0898146993b05240d981449937100426c4c99809e0a0264bc04f08b126f63be89bc992b087c4ff4c9381761e3a0fbc63f0c1107a60fb81e8992304340a041e983d201e2557c69b155d020604080830de5323e3288714991b013422a492992521d42645c13b06793226176827e990f1cdc33a874a990b07141fc4c8380460142640c677129531fe46f894a98fb01d40284c7b9176163a121c3130d3618243058717048611f42104c798806136263bc83f0c4931d63b18a5b0b69294e0778a5297232e443b04c73816a27fa638cad10d6e2e42637ca3f17b531b65588ad098d703a42754b878bee2e1c21f4c698e722c44630cc610e992b663a8871f15b1319e39c874c98cb1d343a584790a7a2202621c6b71885318e0df812098c328244554c5f8b0a15fc52a4c5d9132228a62dc55115b5316629c84e895b72b6c3a84c578cfe1d4262ac4c70b121adc2148b72807b00f461f4a4b949616c2629c66d18a52406179890114aa314e39b874a98a3105c3094c4f8d761ad452a4ae3898215245714c4d898203245784a4d949a1d32525ca4b0e99312e010802d04f9312624d863b0f4128760e98a1c9807300c4634c478cee18f456e4c459562252a621cad1147a189a620c67715ae2c2e585894a813b02740844c3f8c7610a42214c3d919a10e426a4c3b8e92292c2d84c398faa042242bc63710ad2b5e35b8ad6986f237c3a84c3581d20cf2619c45318630fec2fb4c2f8a921d42616cbf309f117d644b8315106e2274493833909b617d43a74c2b89061092614cad10e321882613c6e512421cf43b04a0d941a16d2612c14901560482611c49b0b71308650684d498331cf460c4c1f898213ca60ec0fd028d306e35b8ad10eca1cf449b4c198e7e295260bc3ff0bed305638f86209827039c2758025028930462b184e8981f1cfc3af4c0d8832267a490c4a11241302e38f85fe981323642f18a030c41301e38b870d05ba1b72569c6970c12182c3f880310841234656988d0980b19ec3754c0393f6135a600c5830b612ffe31088ed11d222c449d84f301f71c6c5ed40f781ee002407d4bfd8a962fee26084d709e62fe64fd88aa97ef17dc554caa909a92fd6241861297e722c447649c18c9a27025f8c51309d505ce1b5837102e52fbe44a892c97db07140a44adf91362182505c0c50aae2b7c4bc42df85ee19fc1f58a0b0e95085616f8215053d281618d8a0497d715f42ef4be98962116a5f3c56b01c613a241fc899107d2f9627384e917c700bc2114be1898e13244fb429b8536085a5efc72309e5254e1c08952948f252c52386ea97bb27f4497874a97b7160c3af4bd98e96291c3744bd789ba2e541fe8a5494e703142ab8a7312f12f562fb871f09a91fa61b280a306c60d9432c815d0fd2221a5e9c4c30a822f465e4874c94bb29742d84bcf94e61d225e6c14f038e061252bc6f30dd6128424b8a5697970eb41d587a894e729cc4964bc9925a1fb426a4bc7898a13620cfc19f035616d25e2c8fd0d812f0e166887e978317942fb4bbf8d7a18825dec8810bce27fa5d0c3bf17562e8452a48fb875e1d82345c68b08c623ea5ddca9702b92ee635a8760976f06941b24bb58d661882433c64b0841164643488670b212ece24885d897631a5c3ab4baf8d4611aa5d6c4b10bb92eae1db83b50f7d2ea60eb85ba8ab7148c26b84750ab514ee29d85b49183221c3c6879d10d20cb4460840e916f125c2a385b088eb135c23a84d88ab71e6445b855a8cb7196c3af4ba78b1a148e261852309ad2e960d081a30ec52e8e3a083b117431aec3b04b9f927a22643104b9d912a24ea5cdc3a116e92e662be8b978d6e1d7a335c66b0bca17e25cac4c30a76135a590c41516412e4e35b8b75172329143754b8f874e0ea43d44b8d894a1e344474b8b8516))) (q (q (ReplayFast.packedGroup 6 0x1a9611d86a49bcb10543074de38286052408a88f49bc307c403c4ddf8aca37325b0c1f102820c3e06f80d3001d060e5b0830f0306003a6eec0970e1d376e2a489b10a0e37526ecc56708d5298e12b8a629baf01d41034dd58a72154454c84e881db036c0764dd38d2618426e8c25b00f1373e3078dcd883a11aa6e5c53911b51a9e20e86a70c25372605580f2883310642774b83906619a45c14dc781fa3716124839b06a5370e0aa8a548cb319643454dc187f613ba6dfc025084536f6273802f09d136ee2b1857108d52f8e27384e90fe22f8a6dcc9fd0bed36de048809704fd36d601784529b67106c00744718b6a11c42dc4d65885235926d8c6b511092ea62508ba89b5f130406784d696b313045ac4809816e031c3ce422994122cea003c007101208a26d6c6b7148d36ae35b82f70cfe291a6d4c05104ed369e21484f29b4b19f42ac87509b4719fc3a54cc5998a0d4a6d0c71b172d297e52f8b749b3f100433b8d9d89aa1fbc3a44d9b81fa13e26ccc23f1381365e138833c8c0b13b4274860500621124211499d8bc610a44ce8a129b2b193411f8a169b270bdc5bcc67b1ab218dc5bc47b9906627cc4fe892d0f713646064894c9063270c4e6867713a508ce11986a71061363e33b86009b1b27544dd87771399362e06484d6817302e449544818e2a12043874d898d1a1b1c3894d878a921372169c76305a61d7a69ac6851a69219e308860b0906219a573c68504461cec1b08a110e9d24062a881d90b0631d2436c55715cd1abe331836a8873158c3ab41a98a921cd43a68927147e2f6c45484c10b0613cc49687ed09aa24c44668439002a0b4c4a181a90b6a16c404287a910da10b423787ad111e1adc25246a98d52119c35742fb85f62402672c63919c928ee3a08a3a955f18fc5574c558e7e315248bc1d7122d2b5e31b8ad697a71ce45e9420f865a083a5b0c30f16c1284e31c8a129a2f193c68b4d0f8c9e343a590c69916412f9e2888be683ef1a5c0fb48b981ae22e25dac2e105d2199a438c51517d110ae26184c50f3a21c4443842b1769361629985aa9b07178c26084290802189462ecc5d09b113de21484c10bc618e420085fd11b22384454887b141e13dc22084d901fa00d405981449b030c5446c4d7f81ca08f419e4d7d866e17f26bdcc9d024135e65018a869aef07645654d718aa21d426b2c49b0c7610fa6b0c67f1a41342e039804b0242051a373c405044e17f2372c6e70dc9305623e84bc963b178c31c85f894ef18ec21484bf9152280c60a84f68257355c3988d5712fa04ac4c6835b133635844e185ad0dbe1d644db8d650b061cbc4e484350d6e12fc49c8d370f0b0dcc4e944bf8c9e26dc1dd812313f628246bc8b1d097e1e1453b85191a1611423c2c2410462003c32783bb0f5619a4685845504ce0d4c68d853906e61d444e944bf862e013422a809507f20dcc3c2412b92fa355c6b089c30b5a1b7c09187411ae235d44db8d650c9e1cbc4e484350d6e2e5c4a08939127e20dc4fd8a09119a35e41188241001e2c74095804d08ae115428c849114ba16e429c81d309da036c4ae412b848208c4007821906b6266c39784350c9e0c8c2d6812312d629dc6bb84bf08aa1144133851906a6346c29c85b502560ce258ec3fb082e2c744d84d798c9e26dc524860f13620fec58e4d778cd21a8c4a589d29acb26dc6b289a69aeb1cc46ab4d73862e33326b8ccc91aad35be4a08d6d90aa2112076c0ed001d35ae42688449ad30bb43794d678e6226da6b2cd551ac71cbc4e44b6184722d826b0c35b1336332439789c90d6e358446288d91ab225c41c2838712ba28744e94d61947e1d7c69b874113a6357e1b9898c998b1cc46624d5d9a3a09e4116800e938b19fc4e24d5b934a096c1838d5b004609e24e5c67b1ab2272c3d04d5b80ea01444d2408f811e014413e4d59844619ec66f4043862e010c1404d5792fa0d5c4c24d558c761adc5ff4c61805e183a558cab116e91f9614287e4950f18e454341278a72049c6304d538516222a630cc6109f1049e39a81271499354621184ec9a9f22a42794b6d8c72178c5b64d4d893a077c2dd4d4b893a16e2413c6390bc6209a6a4c23d1a8f03c419e4d458492334a6a1c3470c4935061ff840513ed34fe2c180150e3613ca69ec02f084134ee20084291a7318e42f18b869907320c13c4d378e6a1d7a69ac40117a91f2619485e3049a0a1c10e86250f92239a699c4f71a6322c4392465f8d660a2c32f4d2f8982155c0628ae09a5b22c44704c7798ee0d22695c67b0446265466f4bd58e9e24b43f689b917a934a611183389a4f1cec5ee49298aa207644944c3789d613a41fd8539186e17da692c4eb09d2120c2114d2189363482691c0d9067934860e9855112512b2631c85e308021fb44dc8abb0bfa02cc5644ce599ca284a68fc67717ba338a68ec279004609fa68dc0ab09d9346639d8ae09a2f012420d845499ef33dc5724d158cfe252a662c0af198932fe19180c90a9232fa2dbc75d0b6d344e10582509a230e9c35f87609a1f0124686c2410501342e24084be95e3152419b87510fde2bc2684c4850e2d300e0ec854b1805341635b86371a09341e1d78b769a0b19dc52348a5818a155c45284d69a0703142ab8ae49a030e3c4a84cff925a26e42ff4cfd87ce293267dc4850849) (ReplayFast.packedGroup 6 0x3f40d489b101c6160c39a8dd51676293449381c51152052427c804f0852269a0d7c1a9136206bc0f38939131a37540a6ca0911b5000e4cd872f034a1cc421a87fb133e25f44e489b712ba33245db8003134e013c0a6810f02260d4440989cd0d6e30340078a431b2625c2409c04f18b905360278a8d1826051c0078a9f102606d414a820712e2277c4e680a58d6e364a001c33f024602940a68003131931763288a05132631724cfc7fb0e6210d40d2897d1392270c4db8cc9176e267c6e289a7009e2e726e2c95d067e048c6aa80a5029a27344c680fd138208c400780d711ee22e40a2804b040d2e7620b864f08ad1fee39881a502b61fec4be89c9136e26c42f184c106fa2e726d9c651140a09fa3fdc731086a06943fd804f1872366e4e1864f08ae352e5318db28ff706940ad8731139226dc1be87fa9a7f2c64653c4210c11277e32889de98d3039c0074c5d9566003a5cec98d0e820c8c5ce8b80800703f40014c39821e034c0a247fb934e26c43fd898c88c322a46cd8460985b209c2148c2c97fb0f3403c49df896a11623cfc79f1acd11c623889df14a92ede5db895c97bf160429d4ad5912a21420d2c1a513a9290e116801304ed0c0e12b822d052a09dc18183de92ef13042008c5d15ad207e0678bfc902706d46eb83de8ff72e04214893f1162386a0d2c1a5137511e63c7880d04a1118651f8460834b266c0d28479021e04cc7094479834a1cbc23c478d9996274a23cc479150229ac2c1879f12ba290c4628a3f170226341bc878c8f3f0e3c3c6c1a913a511e64e489a70e6226dc28b8583085203a419e823f13d2270c058863902962ffc35e86bf08f225743c689d306f2332c4c68b770e82250449f885511622f7c1b2478d8aa231a223cc0e9067a08fc4e1823712e20e3c4e98cd7035d06960d2899a88c322a450184f30e361c7c3b18dc50c490b2602280df1bc10696397897712fa27244d88a810a0e269c4db84290b06069407e84f9115622a44568a09118a24ec5c0898d029a25741be89d30e6a252c59d8b0f1a6e344423c853d0752352a0a6c4290b0613e4456893b029906964d88507136e160c39789c91502269c21481a513a61cd465d895d035e250449c893f10aa2824458894b167613e458884f308f21c8c0f3898d07421fa20f3c0e303e21f443cf81e7079e01e20d7c0e30b062e045878e25131906964d88507136e1cbc4e48a81134e10a419f8123034a25740528003131902960ec858308521d041d08b81064631d44a0893f127a153c29f886510aa22c4466889907d60d9427c84f31c3e053c051871f035d000e0ec858308520cfc09187d1014a250449f893d10ca20dc43d88b1119a226427c8b1109e6387c2da85b908e21c8c38f84c90a72124400183eb075230e2001cd55139a10a419f812305da06bc037819d00f2012c16486b10d7a000a164c42917fe18a431a87fa835f04243e987d7077e1f0c35e82c90c5102963e88d55139a160c214833f024605340d7839b07520e9c54f8353049202943eb87c300f6387c03c88c51172280c0078a87138609044e040a58852027408480a5099213cc45988af106e226419c8a87043227044e141af83b235544e6858308520cfc3b1881f0eca34fc38c873d0e7e1ac435f88b3115e22a4432883710f2226446283eb1c3e16d42dc847105da14e4248800388c61e3441588130f660c040d7862500060944059821b067106be31a86390e221a5c4e14003867e18941288003007e2b520a6c1d90b06355421484f9116622a44628ca71c3e16d4238814d075211820a6c83710ca1d8c40f876507d61cf435f846314aa220441581af029a0c040be8339043608844ff4461874e295460c86bd17b506962c1833f024605dc1be898d0e820e845c08323128224fc42a88b106ca13e458880a3034a11840ae4d4b8d7a29540ef8d4a9c4b0e6c3cf81e783e22a7c6e881e70282388e022800e83e3012c0f8814092ef25dc4e98e0f8352359a6f0c14103ce37824bbc4cd1c4625dc07e8a6b0b062edc4a1895d115a24ec5c0837d131925de711804f099a1cbc4be89c914d633242608bb712ba38940a080b301a6037c0078a9f07360df44c6874106462e047078941127220dc42a89fb111a0ce41b28977172a11d4051801d15e5389602781f103ce374403c834d14f61f4413f898d0c9e1d041918b81138624e42f1888c9ba337441a94e23899a1cc428b4e218ec2344435e89369553178c2008aa90bf931a639a8583167629346348931039e077c4668a55092616c261ccc39171d36be2a58dae9c3f075c6a54e1d839207543d44e1b8b06307a70cc327021138562418e149c2f073c2da4e1583ee1a5c21080311599384e4f4833c9c230354072800e92031cd44804e0f8b062ddc51c89429c071cd44364c3d898224e449f89fb116230f251bca3717012ede4be89b10982380a3cfc10f0f3d1fa65db87e89c1b0cf411e8d249c17008c01884549c1300d40a04e078882228401f4e05808a09da701c0cf1805380621f88a1094d267e20f899e9bff0dc44c64dfd808a013c6924dfb81ce37e602281489bef13646fac035016605024d5c1fb135537ce27580251a4927b632389ec8d4325c4350869108d537c634c868d08d537be04b80789bdb191c4e44deb822205126f4c401170d379e1208231001d)) (q (ReplayFast.packedGroup 6 0xdd44b0496387420e6c6058963046e0cf406a80e5001e095c54f81130262290a605c37512e125164a3837512890c0618089ba96d70a0c6b54acb846a182a180c75907c621f44be830118162b2c0ee89d306b22fb44c28741071e25742a58b6a98170c041d08bed93a62f5e1bc898c805700ac2104bbb81d62572180cacb0a920c041ac8cc913092b2e1f1875915952e2e39a87150e2e1ac43348cf50ec12dee34d8716938f1cd442d885d147e28243b087490d62271a48cc40112321d2247cc8f90b192dae6648c7496170e344b84acb8002253243ec87d133528c635887109303131418a49738cee09245854921976238540fb4901880e1372472c547092e16ea43ec00106b625323f4c79d11850bce3df82f3189e1baa3cfc2191381120e39f85810ec5000600089d484531adc5018a3f185101c621486390bc6223469988e71a8500064dd899b00021e7c0388a31090626143f489d3074a26dc5a28dd5045224e23f4c51313a61cd41d289b7134e160c4808b45060225744a08939127e153429e83770716210c42a8a09116226344b8894b06521fa46438845069213e463282cf041610a465d448381d2141c27584e91302120c0c885790a6624823c4c8e50f11056e07489d880e300043cf8071146225cc1d28acb06f2056c4db895d131a160c0ec838d0e820ca45c08971128224fc4328855119a0fac422836505ea0bbc43e4acb81d213a42b18981124206dc2d349d9867a08fc706498181d2304c0a4497381d20de46808c5d12fe07643a089731302160c62c8c7492e703a4274853906f225fc3a08d0103b2317463a857d124337144ec485f9afe108a3c4c9d712e501c603880010f3e141c2898985074a26dc2c1878903b225f44d3838d06f225c44c6874106522e0463a8941127e153c29f886510aa23341f58365108a387c177814f17151e264ae879f130a0e3c4eb407186aa375a000c9b100021e7c3c4807113351f5e0a287d581fa334a038c9d3035224843ea8985136e152459d8927147e0e9458785810e6a1d840278931119a217c4998865159607641f585bb13ae0b3420487d700e12b2e1d2804f0a922cec49988651596275c204897112ba1f5c0708bed07d524864e981a914d61f564e98549167624c4466885f0e6a249c51f893310ca26141d28b0f0ec2160449082a5159607643ea83ea9597275c551c38b12b924862a48b3b124e28fc39a83a50ec21ac45878931119a24cc43289d7124207641f585bb134e25c4176808705ee124424989cd1c4228e66f687149243152459d8927147e0e9458785811262233442f8735125a1fb442689a712e225746a68377131a0ca44228365050a0a2c4904919923224b2490cbd719c2027c5dd491993721fb460584d490fb0a2c0a78470856318f433d849b123100064d8899b0562375c3cf8a31071e25741bc838d07b6263400089708faf0bb417b82810ca22732204c9e9067637aa085c72d04fa2724328808995a22732000c7410a9607641d28c750afa160c4db8dc513d2022441c8000811327a43f5885b07d60bd41778d7f001e0cf410480b3140100062a58741074a076463a85830b0e16041948123109a28fc1b288450ec205441418285050e0a2c358887d0492334c08587d30fae0efc3c787c300b21024066800105ea12645bd808890fb160c4db85870b0215f443e83eb10c623342dd8b6b1242269c4e6804f0ca209f243ec2ed05ee09dc13c82eb139a012c02780790c8e21f2518c9d71bad217e2c38e168fab16ec16680708e4b28c426e42b19362266c71282b1071a25f2158cdd7074a275c4b8838f12ba07642a58379131a1d041588cc718e90ac61bc898d06521d041c7895d0a9607641d281230a1a269c56589cd1b32270c2008a390b0e0ac4713885f049238ac669872507d6216c431884d1c511c9617682f505de0a043d486470faa272455185e309aa283c3924e2b907621044278e29919a21142dd828515930a2c5b5485f934e09dc13e82ed0c8e0fac4e48ac910bd389e09e833c856308644f4833b022202c40a5836510a2214c42687ed13720ef442d84d5030e0fac38f82b10bfd2b2e17b88d191a22b2a5e3c0bf178d38966eb8de186aa266a5bcc6b716f1375e3cf89849b8b03540888145009e23ca651c583194536e62188632920b2484360887f120a12643e34cfd8ac63732613c0d115e5106e20d8612951b1adc5464c21989e30643b04aa389821314085492b817e24aa51ccc750b6a1c6c610487d88660454280482b94721d92180c73519fa1cd443e4071810e01c4613882b0601115e551803108ad368611a8245001d364e0be84d4987b160c2a48c3d1689352e45187191b7132ee407825298bb0e941d0897e9807349401884ea8f3f000c4ea41a598261fec4ec40039336000c0d28c030f3e304e027804501d20cf411f8d248f3f300c0258003034a1e7c06a810f0162050c0d8818d040d1e7e398879f1375300e00181a50ff6300c4ecc0e9067a35fc4ec4c03834a000c39889bb0ff61e7e4db858313d226c43cf895d067a13040598c02976f1fec22b8d4b15452a365018a3f0c461c645cb4a2b847e19344cfca2b0679204e6aa89cc8ff70354087814483cf09245214003800626ea0d7cda109e9000e4cd8003034a1cbc4e989c90e6226dc2c181af197625720d7c9d3035e) (ReplayFast.packedGroup 6 0x1cd44a6833f00d60c044548a3f07ca2c943b085890b161af430b81e300fd1f664e48335099a0c044a6850b136e029c4e6864d08521cd421b8433077221cc4938a291296257433481f50c1618244a7823107f6003c220810f01a638221dcc42909821cd44a6833f00d60c044548a3f08c22c9468887610b12162c35e81e30772154c5e843b98b16162426083bf168e1f4c450809d077221d20f1c4cd086e10cc1fd83fd0c1e0efc4a782310ff901fe18a81e3064e1f64084855300fd1ff63e9800f01360422053c42909821cd403583010b5a029a19ac35d0602253428589b7085225f439a85ad1386178c1cc8639080225b45e986710d060efc3e9889105f621cc70042fb89820cfc4548461062a2c942c58e1883c7249c49683150fda0cd2053c6b70c76246c62a80a704522dcc33e87fd10b6241c493858b14520bec1f586f1010a078a199c4f7066e0ccc48a435d86ba358a0bfc8e311c2219450783eb09b205fc26a48118aae2f2451447fb880219dc5ee8d8e86bb25340358301099a258c1ae87fa83ab075440847fb8c2a274c4d3838d0a2a25c44d18731009e35fc17b84350ff62edc1bc8d9b0c6a263433d8b92908f1d045eb475b8eb61882408c2f507d50d7621b89630662253419f806b099a274c1ae838f071a211c424884b12ba25c44088379131a1d0439889b71306263c31d82f718aa31c4337868108c5260e4e184010c72178c260842913060cf410c85fd155223642aa854314062efc1df49838166384455f8951041222741288a3f1a21258e30a894d00d60c044b18983134526d63288a829347269c4e68515009e194425884590e6210d24c1c06b129a258c26684371306263e51589cc93071cd4198894d067e01ac18089c306ba212c4c18a2913b625624c3c38b12e1260e30a843708661cd4493892d147e26e45878761142615f435e86831306118c2c489b69307142c5a8496d8e9624b44dc8a131385258e39a8ad1127228245148d1512b10e6631b839892af255c1c5896c92b32a8c4b843e58982369a1ccc6771235029e39a863b15a2246c49c867d0cda28241df85410e9901ae1d2898507320e84053898d07ca0ea41d3839b0602253439889b700d60d4c39780fd021e044c21a897d13a627244ac89a70a2a013c6cd801312e22de46d989cc80270d4c087898d052a004c11c800e92b313042148b25115622bc4fd8899113625644e6877d06fa257406784d7157e14e45d889c292b310a435b863b18aa1bc4375862108e6127c2f48a5482d314e45d9406b87360e844c683e50602274c03581688f2b043c007406b8602095c12d873104be10d43a989a7139209244db84cd016625444e1879504d200b4035823b015a0dac10a84670cc6329a3cac95113861e544e089cc92a318e46c147958852130435b89770c76189c4e188e7140627ec48384d915d61baa3a9ca250a2a013c64f8149028e01e405584b31b6a003a1ccc3a5130a1d1c1d080a7131a0e6c18084cd07c62534398875304321e541a9872f021e10d4035894f001e0a5411889470a2a013c1cc81f50291253e10c8735004608e412089470a2a115c32889c91386347c4e649479392269c4b889c313b61a1446f8b1c80d700b407c800f042601aa3cac753129a0c0412d8267144a1e544a34753814e25341d0898d07360c043a9894502d3095c12d8a2502d2003c022894786a205024a2c98d06a61cbc08781130026230c022804b001e330c03c48c384ee09f45028635139225c46d589cc80270d4c089810f131a0a540098e05001d05a60878141009602c40b480788ea71d4c4c647958166095c18787310cb626da3a9c7470eb20f8c39889b70ea60d4c0898133025e04c413b8013140a0e643c3819700d6178416b8dee8ea7130405987350f2a034c3a9479584ae13040598735001e037c3a9cae50aae257232dce0312b9054e33f8dac814f0e94053815318ba0de44c34153814e0e84180865b02a60e6c19d89e9021e0d4c133825b12c5196e0538945054a0e840a9839b07420c043ac83e30cb6263c19e8d7f01aa003c12b8a9f0e6204cc089812f0262085c13b8a05159e0b5c18f809708d216ac2ec87530bbd196e1bc833d0e62039406a800f04ae2a7c0998113025e04c410b8277052e281418f8787012e177c6c285e0841b10a45928bf30c4d054e4a38379129d029e4a283e5074a1cd44a6879518ba029c10c823f13d2260c04d89db0d0a24cc4d18823056a054c1bb895082a71cd41d483a70aae015c02c8055171e27fc2f38289041a29542618a34814f0f9c19e83a50e6a0ea41d383010b5a02cc07080e501aa2544007855704121d344938933125a28fc3fa87ed0316061459a805700b201545c787c713fe230c2628153014e29542c6865b14691e5639a894507ca0ea41d383a507421e544ac4963944a05023cac219066226341ae837712ba08fc42489c30f8601543ca4959929a1d1c4a282a507c625641ca80e1067925664a6894506ee258c19e839b01ca03540078257153e044c098827704fa281431a895892c725344a283e7067a1cd42ab874d125a1fb449987f507520e9c05980e501aa062c0c2805700b2015459a87310e5e003c4da8209171e1f1c4ff84c502a6029c44385e9146925664ad872f0cfe246c4ac4961804200bc5f44945874a0e844a2896318ba)))) (q (q (q (ReplayFast.packedGroup 6 0x42e1bc810b13190ab6180800713a605a44e6877d130a270c200843706f226341948741071e25742858431136e130415689e906760af43588761128224e442a89fb06ca364c55f42bd8c8e27c4319825d04ce28946488078855b191c713827d04b205fe708833c82d310dc4c2800713a60de44c683290e820e344b8838f12ba270c180863d05ee19ec5c886b102d205fc1f581c5021627a419d8149028609cc13381111b71042e396810a82ff1d045c8885b10c2213451f889b06ca1d8c3798155034e127c24a8c4e8217042c4db416988020ca428589b7098205fc562821902170cf40598e11157e096410b8b6b1139001e1808735000e269c28a8649009e0af44ae8a2912662194084814901aa38444f4825904f904260e28a2507d609746444007930a270c30a83010802001c4e68647021225740fa80e102d2050c0858de30222097418489e904f1042e4c289c30802001c084895d0c2a042a0b4c3010a16042e4db84c10e6a270c1c5897106ee276c5e9898d124e24b4194884d147e1fb418a88450ec213542f282d10aa621fa084c73502d20ab2003c7350e8e270c19883e306021d6436f86770f0e042c35d8109000e25740fa838b12e20ddc17b898d188e2aac2488bea800f18f433b84011452155c49687fb0fda26e42fb871f0bce136c06680bd000e27fc70e82de82131cd4200850b021226dc4ae838b12e20bdc65b42bd83ea03840a442ad8e5a26da0f3c23f0c86267a0e4cca909b5042e39a8c450ec10276002806b129a27243c48301013a2734085823f0392269c28a804f03ce08ae21a89b48393133421b898e821702744e683010eb213340e4810b134e274c02785150ca212c44da877d10e210d40f3823d19f610942338c0683cf1944027851503ce09f2085c1c9134e013c1808515013a1cd44e189cd0bc619444da896510e210d44b883fb13b61a14493892d147e26e42ff82190216079e14082d9140a28940f1c115028d072604e83010eb2133421b84330392274c4c289c3139a0594423877d06f20e344c689710652079c0f189b704561d8c2be85011b8a04546bf800f13d2281419e812f0262177c13b84b7156908ae20085e3128224e442a8999108a284c15685fc83cf142c4db81e3898201c20e4c3010e6a26144e18401014e25c411b838b12ba28a44938839147e1d8c2be810902d226dc2808dc501fa04541ba8d7f067a2634007813103ce334a0b4c4c1102104262858811098226da04ec3e306021b7c0b489a70a2a013c04e8a69047e193c14082d9144a098c0a3800d15960af418f8d0b096613fc22c409d813a274c4e18637021105a635b863b02d2274c1bc8985071e26344ae838d0e822dd41948971128224f417b886510aa226c37583eb03aa21141b2866f0d0207241428dc282d318ec39a891b15a219fc49c8a0914522562084c38d12e20bdc33d884718e1027639a809c814f276c342892d1372284a04ecad1127228241cc8a291a2a255a044c04b029101fe17b8c04800b1cbc1ae894d00d60c04002897d1392269c28a804f00fe274c39889b7086a13044da89cd013a02243a0898d014a0dec4b840898a2a013c4da89cd15a224e449e889901110276027851507c6270c6cd864f001a043c61c86a50ea61f441c840899332145402789b5139a1adc4be875907c6178c31b8d59113e22344b88323002626341a783cf06061f443a9407f809e14544e4873500da2a3c4ae8731145210d449389b5147e0222036c04f0a2a272408b810f086a366c4da8399139900161ae894d067e01ac18085ad0eb2133421b897d139201fc4e98165013a1cc44db84c1085201b438e87190e7a1cfc3a081e3131a20b442d8873113a236448380a713860c944e686b70c4223b465a88b10afa162c59280fd000a1f4421f84d5144a05a2036c429098213341ae897d086e0cfc035806d060102764e984cd06ba25f421b894d067e01ac18085ad0a1626dc260842905f61c7438c873d0e7e1d040f1898d105a216c439889d11b2241c05389c3064a273435b862111da32d4458858b164a03f43e88a25000a37dc220400587f6100c1fe83bf110e1f4c405809d02120ce42ad8005043208ac0ea82f285f70d74180894d0a1626dc21484c1099a25f421b833f00d601b617d89c3064a273435b8ad118aa08a45b9893d105a21cc44e89070b162264310862700da10fc26c8bc7092a309a036c5eb0bd21c841fd840307fa0efc579880d017e094419c806d04320bce57482f2864b1df43268ad285f70bec44e88d9014d0bee2f1842909820cfc5018a3f062a0bec5438d11064a29820f1c71914061d6c2304165939210dc31a86390c76270c4e6877d0d2e059458c842108ce12b460341658c9a1a5c30440a78bc610046be8abe80ff13341ae89c912fa10dc219894d06021cd40b28731136e029c4e681e313861934199807f124e28a44a5895d0cd207d4305894f0462003c08780d302850cce4e484cd06ba25f4180894d086e10cc0b28731136e029c4e6873503c6270c3268429077221cc4938a2912962574334860b0c12253c11883fb001e110401a8c3883c71004199416586ba25f439a8747099a272421b8433129a0c041f1850b136e0cd405389cd0c9a1f6403f89271452252c4ae86690c16253c118823b001e043c06980b102ca0e4a03fc4290982) (ReplayFast.packedGroup 6 0xf8c00080050a221f444ed874d12e214e46b185e30c721cc44db8679131a004c3e9829504b6236451285fd11ee0fec00787d981ce13ba3e8c94d067e270c3ae89a713a61cd4001897d0eb20f8c00080050a22249c51f8b0f0afa1f443e9820b931a358c31c820a8fa72534002875907c6000428889d30eba28fc587857d0fa2280c4e189a706be1cbc4e48947104e092400947d1994a26da3aec7950eb91e7628884e88f2b25341d28985074226341cd89d30eb20f8c00080050a221d6e3ce875b0f3a25141a982410f291e7612b823112891e1e35b863b0c411d761cd83a1131a0e944c2894d0e5e274c3ac83e3000200142888947052a004c3adc25b144a23dc6fd800e8ea700c4007422b8a2a013c398872f04551aee3ae8620800b00144d8466d8d6e1cd450188e9120e24ec37586f1172e19b433e849f168d1a960b288808cf31cd41058b3b0a72252c3418cad13b60c8c2f185451102203c33c88d90dce1a9410f880717c205445ae88968d4b236441683610bfa02cc6e04679909a280c51f8363104e3444689420b8646178c493892d109a280c51f831513720d8c4138d1109921b9c105847885f730443be8cb313e9000e003875907c625344d880e9000214440018a5113a5000e4a680071362000c4c283a501d2281c3ac83e30002144407484e90a721cd44e18dfd02921d340e285d30ba2249c4998a3f10ca1d841f586b105da0bec4e68b8b0e2618d432389c90cd2178c61b42fb8e6a0b7c0d2c2fb12e1000e003875907c625344d881a50a22000a32fccb30ead19660788cee848b0394122833c8ab71a0c2fb44ff86b625f222fc53916690ade2a581d911a10a4622f868100b20a4415b41c9880e19e40e444db8c861a92215c4c10855007e060801e884b18e455443db8cde0f6a00fc405003d102631d8c4087cf18e44ce43db8e86197a1dcc24118c10e4e31b89ca86bb144c6064335809a277a199c1fb16950cbe321860a864b154c341874886031fbc5564165901e0942094cad1147a2b5a06cc20b04a501ae39a83630cb2252a003c30107c600141ad835912fa26140358129134e03641c7895d03a21cbc3be838f12ba03143a3878d096219446cc884702461d642668007067a08f40b28b170e6210d41818455006a09c438a871703ce1ac43aa807705d2374410180fd175a04b42be87db147e1d9a0b2c25b04ca079a003cd99138627242f1877d071e25740628379131a1d1c3c684cd09621944423838d12e2048c3ac833b05e601dc0b280f5013602ac39889b7086a13040f3830308aa09ac1a981c1036a2eb429c856d0abe1d5459a846b0e1a227445386550d6228fc18a87f50ece0cb40c58589000d0c0e3f8842483cf1c5438b868f0db9059601784b10ca201244b084550a1210d206cc00506b2261403589cd1ac60d6c4be838d12e20bdc3a380d8825300141ad897d06b22614035830103ce27346cc89c3071e257439780c508021d6426689c902ca1cc44db8429157e227445188a910f22c940948440803f015c112803b003e2e120f3c35b12fa0d644c2838d12e20bdc3a3872f139203665f6838f12ba0744053c3a114bd0276010827680d700141ac898506b625f44e9873500d62734053823f0c9a0cf405987310c16183c4db866907f602743a540a7800a0d644c2872f000a270c1ad897d1392029c06c81e705f708dc19e41e7939203644e981e712e10bce3288a05055a096c13c41618232058405842ad8ca22814666807883cf1cd400289c913b6249c51f892d13721a142f18359130a0d6c4be833d043227a42ff809b080e102c39889b70982340c44a895d06ee26341d0832d0ec21d8c3ce86bd0b12221a06cc0b30602001403589cd134e12c432889d30e6a0d644c2835b12fa03641528237062225941ba8279009a26341c5825b0742257403c81d11452155c0ce89271266271c51f87f507d634440c5807d13d5036600289d312e2276c49687ed124e02cc03589cd134e19442f1873506b226141ad897d0e6226dc2608aa1166a340c44a8475081615044ae80d901d627a412b821706ee09e4567898d0caa0cbc46040a79392274c002835b12fa270c20080a712e20dd41c5898d14e62572035c00513a60d644c283010b5a079c4d382ad0c9e358c1ad897d047e0cf4059873500d61d2c4938933125a28fc3fa87ed17362b445cb8d11131a0ea41f3837506ee25c44ae8557030a062c59a852d00aa23e2035c7350cd219fc565897101d60dd403542ad800a274c1ac898513860e646b141e7800a0d644c28d63000a274c39a835b12fa18ec48d867f12e20dd41c5806b931a01ac4ae41699896023a085c63d0ff5042633b84010e9624b43f689b9195502763f78aa080d728a41d08ab0800f015c02c89f6800b01ac002809d129a1e2418084cd000e079c0b48a68800f261418084cd1386001c4e9838f12ba0de41c6898d12e21d04194810b134e1454324804f02d209f413f821913d2115c19d840905da109c15e8145029226dc163830901fa042426089cd10b6217433d88a9062a207415c84fb0bca016402a8b4682d3013c28a825d04b2289470881488217261400389d306f22634194875907c60f6c1c689c3060205a44e686470efa0ab4085822f13d20cec15e825d0d9a0c24175870f0d1e0a8a15eca250292050c025810d00f1)) (q (ReplayFast.packedGroup 6 0x178c31c8d11104e2c7435e85f7043a0ffc352422b93a6269c6b380db8e5e272431c85e308520dd44b889db124e280c35d846080db1eb444784a680d71a6430440278bd21882002c00509d1004e6de8cf0800b36f406d800e80071a1457d40018eb20f8c001897d129a00040028013004e2734035822b138601b411184b112e219444de422b8ad208aa035c027139a004c10c800500d60a4414ac4170c96183a148c06b000625f401389cd002608644a689c30446060e4b8804f0ca22372035c027139a004c10c894d0eb20f8c00080050a2201ac3268a8904a20ea4305818304f21c1c3848a0503da17820c1c00305b625f2035c0030f12060c4c683a11386269c4e9894d000625f43ac83e300020014288833f0e6201ac6b189b712ba18e433c42518aba37620c1c003129a25f43ac83e30002001400982191386088c4b88027139a0c443c48511052a02943ad825b1bfa09da052c0d718d1009e0098219000600140138183012e270c05287888307009c0098219129a000c00289d3009e025c4e183991392275c32485fb1309025e3278a48804f2534001875907c60004002851106fa009c2b483a903060df44a68005000625f43ac83e30002009c009821906f625c411082f7012e1e242b4837b12e214441d48209134e1cc412b89b7042e1cbc14b89c9144a1adc31d84290452241c37886eb06d2124424a866f04a22a7a04bc37d129a00143ac83e30002144401385690752269c0098219074a26143988257136e085c6b184290c76025a013c00313a6009c4c682b30a722cec4938a3f17360a42159c027000600141be894d0eb20f8c00085110752060e3c4800312fa263419183a10026086412b821705060acc6b1402793a61cd4001837d0f2a009c29c8b3b124e28fc5688290804f000c3c4894d000a1d641f180010a220df451789d30e5e060c01343a9841628bc007437d8026000c4be89c3044625c41be837b131a0e843c4898d0e82269c3988419136d0df600189c313a60e64148c9c913ae1cbc4c2401380061e244a680050eb20f8c00080130ad214445178291057a013c007837d074e273405289c30c9e298a1d3c651140a2aca052c94d009e0014001897d0eb20f8c00085690a2228bc15e800f04ae0df452180a486fb07b464f4291929a0014001897d0eb20f8c00080130ad2144451789a70e6226dc1e6820b0e5e003c4e48257046210a44e08217139a0a0c31d80970522263419182b39ade2e6a148c0130eb20f8c4a68001079a00142b48511145e082c0078231138227344d38731136e1cbc4e484290c76095c10b80970452241c40d86b70506082414a829712e2289417b82b505660df437886810cde0da44ae8491153e015c128c5d901fa2f842be882b09f5025e35b82570412253419f80050eb20f8c00085690a220e6c1d083a9074e1e7454f898d01c6044c098812f052a0a5c4ae827712e201e4176809700f617645c787bf0afa203c40b82510c4e2a34474881b12760a4460c875e879b004c002894d0eb20f8c1e783cd13990f3e000806d8a2201b21e6c013079a270c39889b7134e0f3c4c68741083304a46b143cf929a00143ac83e30002004c2b4879d1386004c001897d129a00143ac83e3000214442b48a2f01ce003c14a80a592e202946b143cd93862534002800312fa1d641f180010ad2144451783a1131a01b4397879d139a272407380a5001e0a544b842bd81ce1062115c77d1761082e20f87d880db15a43be8be28027000c3c4894d0026013c4e98735000625f43ac83e300020014288820b082e193c22d84b304562634191806d0e9a14e44ee422b804e0f3c5fe420b93a6004c10589c280db2534009804f13a6000c4be875907c600040028511126620dc19c80b3028a1cbc036420b929a1d641f1800104561cbc4e683991391004e002875907c62534009895d00d72f9c000401380061e24009894d000a000c4be875907c6000428887310e5e27244db85ef0eba274c39a820b057a1d3429c8a2f03062634191806b105a0ce405984e8830725344e9875907c600040028511079e0f3451280790096051c0a4834b01ce060c007823111850af64a68735000625f43ac83e30002001428889271266213451f8865106e2b444e6864d0fa22634191836506c2052c059817907d60bb415e8d1d04f208c45a7800e857b096c12b834b144a0af45ab800e8fa30f3c1e68a05144a01e40258b13028d082e009894d000a000c4be875907c60004398872f139226dc2f7875d13a6009c4c6820b11b614e4035882d06c202cc3ce406b91b615642a283230e6a213451f836506c62c3c3b08ad11a2205f432e806b168e0d8454881d48417000c4be8323129a1cd43ac83e30002001428889271266213451f8865106e1d8456886b1139a19341b2836306c205e414180b307d60bb4105825b04ae1d6e51282bd1c460522105c35305d609fc08988f4804f14441af875a8027000c3c4894d000a000c4be875907c600042888731136e0cfc4e1875d134e274c009820b1296276c41889711ac60c4431c8679131a0f3c1e68295144a01e447b804b096e2ca400780270291082e001897d0e6226dc19f89c30eba269c4e9873504162534002875907c6000428883cf079a289403c804b069e051a009c33f13861d744d389d30e6a000c4be894d0eb2) (ReplayFast.packedGroup 6 0x1e5639d83148f1b16140a784f9115a1f123b2c219044625bc140476386ee25523aecbef0e9d1d6e012858e8e5f21ac449472193f628245b34707896a1c5236cc58309f11aee1d98365034e1d8a352c6851231009e35980268d2b0da4170829c8d130ec41b182d10ec119e633b8d1f0f7233e233ac46508d21ab2323c009001a043412380d502810b2e3af8765059630622fdc64d16f5163e6bd81448b1706cc08e454791be180227fc23f0c9a0a0227dc495093e3082253c0ab09d5121e34c871688e313ac6ef84e888971a54305414d8a720532035cdcd00d5107e11882788837122435544198d0a0fa61118b1c87bf0bdc03f89c50dd50f3e1138c94879b101c62f43a990e61102084c6770c7a2be438c8108874b031451043a1896a26421ccc4c11acd0e2e1118ac486fb151c480437586420c8c4bf435f836a0f620d5c1ab0b1d0d6e3f886a30c110cb633282e30db10bee26184d685b7152c0c24251940a2d020eac00106f605a639589d481b72ef42fe40a7865a0a1c422407d84aa085a015c4870055001e518875e8003001c4c283590001001e00084ff01b601f400380a703aa0e3c4ae81690d2e077632587aa83ab15a428789dc814f000405384fe83a31c842ff40a780fa029c0c3c38f12b9029e4e18001014e13fc03e8b0b02d226ec00081d103aa01f400380db19960de4328898d0e821cc44db8583030e31d4176853906b608bc00941d5800e036c28289b70b061b7c00081d100fa10dc6658379030e19444c682ed05ea1d045c0835b18ea24fc49e833b0a72153c29f88cd0b7213b4252844b1122279c1df89c90bca19cc14586bd110905a64dd89cd00fa05a400081d11ace061e03e8ccb06f20fac51b898c814f000403e800701b615a428780a7139a0bec3be84b114fe175c0db84ff01b60cec17940a7800213fc03e800103a205a41bc898d014e358a0b4c2f7161501f600084ff000e036c0ea8001138613fc000837b05b609444b88001030e26ec0ee89d30e6a0dd41c5898d046e2574584833d0aa2249c49980b3147e21943fa818b07d62f3403e872f02d2272216dc9d3030e26ec4ed8927147e094414dcb451acd09464e9818713760e844c6837712ba32f46b3418785b625f40c380db000e075620b864f15d9061e00084ff1386001c4e980db00020d644c2818712e208dc39789c907322734328831106b5061e00380db0a1e294c1f182a5072a274c000800713b624b44dc89330fea21944938a3f0d0a0a6c1ac898501b6143c39a835f06ee25740e881d505be0fac4e682ed05de19441ad821913d20cec04d84e909d614e412883fb0caa17fc0c3872d0bc627220c3c9b7161e16242c587c70f7e2a5c0af818700b2221a1adc33d04f203c406e8257001d0a6e0008359130a001c4e980db0a1e0e843978731131a272421a83750bc60e644b889cd0d0a276c2588651136a24b4228804913720fec20985ff04320cf417980dd11aa003c2358257053508ae5658da10836003a094c07d0315036e06d800106b21cc44c240db8456263406d812900020d641ad898512fa08fc397838d071e27244b8895d03a227044e682f7014d08ae06d800106b60de44be4129800213fc4e189a7000226dc06d8747025226ec0ee878d06f20e341c7898d12e225745c08941127e0d6443288b1119a26140ea83eb05de358c2c1863908522ffc27c86bd020211c2094c0db0002048c115800702520dec3be856906fa0cf4276823d154e108a1bec77d071a03c406e833b001e095c10b808f13ea198c38182a118fa09da094c22b131a27341d089a70e82270c4db812900020d64148cd631309001e00389b084570de406dc00106f61cc400080db09fd05a65688d1113d5036e06d89a7045626dc3ac872f1392001c4d884290002048c1f1823f067a03c406e80ef001e257412b81d102d218d432689cd0452216c1f582ed05ee25c41ba837c84571cc41d0898d0736036c000812307c60d6c003897d136208fc1ba833d01e203740078257153e05a410b811d0c9a0a5c0398051063e09da0edc6890cea221a0e6c54109862b9206dc00106f61cc44e980db131a0e8400089a7039a26ec09189b70a3a32f41ad8c3d12ba25f44d880ef13b1036e39880db1386000414884fe81b71cc400089a713a6270c4db80db09fd07364e989c307c60004091822b131a0e8400389b106b226141ad897d0e620e944b8868513b624b44dc83950ad603bc27683fb067a08642ff8721047a108c23689e9013624cc4118927147e21344db83a903a207340ed83e9161e0ad42c487e48753270c115898d000e26c4000835b12fa0d644c289d307421cd44d3812307c626dc1d28971072a1a144ed82df0ad603bc4938933125a0cf451f8865137213b410c823d161e1d841f583fb084617fc58e858908da17945e143a5936e269c3ac837d05da0c4465b89cc86fb08dc19e80f101ba003c12b8277042e0144149807307be2df454f422b800208ac1bdc359130908ae11589c285b70d6c000422b800208ac27f42b38446000a115c9d30e6a0004091822b0522001c4d8850314a627641ba895d01e203744b881d1001e27a434289db05be095c14d8169125a273412886350c8e27244dc84e70bc630c2148c33f13a61cd44d389b706ea25c434289db124e24b45018a3f13722c3c3b085891ac6))) (q (q (ReplayFast.packedGroup 6 0x2b4e3428750959f0b6413146e189221b846194acd8ca212c422d4a9b84ba2a6a562c9fb1332135426e84c3098a033459c81f1843a27da06ac0d5021e267a0b0c10f01a607c40b08078956b10a4493892d115221dc3f68b25187e2cd407e8df4897f15a43ab42298d6e280c25f82291b8e189a557ca050e252ab61e2811906a527d618e83ed13e9166e0f7859b0bbd2aa618d8896954b0b5c3334aa38ca20c645994aa18bb611fc2ef4a458ada1d5a3d0c7a1148a2dd254bc49f0dd92a461588adf07d52a3e42687ba951b05440aa89f6950f06fc2ed4a838a12175a182c3050e2529fe0f78a63840201e2530c4b108b1297e25b85de94b312dc2ea896e939719444e54a53940a1c5247fc8ff0d8129460748e0c93831e0c10081ef138129265448dce948715744ee40b582a202d40c249c7882e271c549846a947b21ac4404a37910a28bc2c74a2d9b2226c2515c4ad0bc128a62a48c56944b1ae417886f0944307bc03c4a198a12013c0ff814707f204541eb4a17896608042ef49f58b3a1dba4f8c23f14d927b60ff814293d7096413e49e7847e2a224efc4b7157127662b485d709621a5c5f149cb89621c5a4e0c079063a1b3438a49bb8a2a07fc2f0478d83961e3240dc73b10351a263a086888d771d0435d406b88ca01aa1c5c67b07150946039825092ab19444e048dd83f6255243ec77911b91836326860c857b144c15e45ad8efe21f228bc5ad0a2d147e2d6851e8a3316b428c42058b5a0812103c5ad040d15e62d685788aef16b42bb451d8b5a147225dc5ad097512e62d684b88b4f16b42d345a58b5a16922d4c5ad0b51177e2ef89ba8bb317644dd45dd8bba26ea2edc5db1375175e2eb89ba8bc317844dd41fd83fa26ea100c201137507b60f689ba83df07bc4dd45938b2626ea2b0c5611375157e2af89ba8ba7174c4dd455d8aba26ea2e6c5cd137507fe0ff89ba8b8b17144dd45038a0626ea285c50b1375142628489ba8a2b14544dd45cf8b9e26ea2e1c5c3137517462e889ba8b9317244dd45d58baa26ea257c4af137512de25b89ba8b8f171c4dd44b3896626ea258c4b1137517062e089ba8b7f16fc4dd459b8b3626ea2cec59d1375165e2cb89ba8b2b16544dd45998b3226ea256c4ad1375159e2b389ba8adb15b44dd44a9895226ea3bbc777137515ae2b589ba83eb07d44dd456f8ade26ea2dec5bd13751e0e3c189ba8b97172c4dd45118a2226ea2b4c56913751df63be89ba8ee71dcc4dd477b8ef626ea0fcc1f913751e063c089ba8a1f143c4dd49c989122fd243ec7710efa21f24e3c6930f552676289899c938b0f5c1fc49c186322c32450c5bb0b6a021c62f468b91421a2a079c00d001603ca3d1cafd0f4504d64d5825b026a26a240bc8a30e3227f440b49bd85ce098a4dac651193126ce1fd8a72934728244fd8557195d1cbe11782591bda285a251c22f06791036237840d0e5e128a408c25910211e9e32787a68f2b0ca43ca408983f602224cfc9a9066626ac4b58b030281230e2f18d8116391186214863b0cfe1cd44a586b71b5a249c5ec82f105f2280c23084951185267620b8097046209044d947a38f460ce24c8c4e30679263e34b88f8930737b43bf83190d1e1b1438747bb814e1eea4bfc77f154d25be4b583f892db0fcc1eb896582260d4a4b1c11300f125861a3862692b3097403c495781d222123f7c429164a34b450942978e820ec435f87ee80fb0a5c03e4955862e2ca2354c2a50d51253e12c8632928f161c5d285b4928b194425a8c8c91bb1b3c1e4876e8e3b1c743918ae0913f152431e84010cee2b6446e46158c2a227a44bc615112d248630a8b6e865b1854196432f865e2722408c8111391246e30a8b7e83cf18540f344db89b6272248ccb651391245649089c8920f27b44e448fb955e272247ccacd139107de0fb89c88c8319044e448f7954a2722130c2611391097612e89c88c5f18bc4e4425984b22722217c42f13911b3636689c88dab1b544e446c58d8a2722368c6d11391097e12f89c88c6318c44e447278e4e2722396c72d1391190e32189c88c9319244e446458c8a272247ac6151431098e30a82628c6718cc4e446d78c2a1b5a365c6cb139118b631689c88c5718ac4e444358c2a10d236ec6150db9194e30a865288671854219463f8c7e2722399c6150e65237620085491b3e23566a584d491a30c645a442fb8a820bea461c027168d230639d8da2913f0ba436e4117809e045c44f89a9135516e626f84e502910b2e24d8ca11946160c2a785b91c3e072c62782cb0de104de4d58137135122861e78880913f143459541cd8e72073244bc4b500ea194438a8cdb074122460168140910f0114686441f84ae107a442c50709d121fe3b8875690e31d0452c47a580721e92425c5571a6921260a78364908f152c55b482b8cd20fec300481b86ca28b43a548178cee18f42fb4811809e192413e480b8e820a2c6d8480786461d0418a47fd8aa2315a3f7c7ef0ece1c7c5b847bb8e820d94422814f02a21eea3fdccd716891d6e69284eb00121d6a3f8cb4512722824583455b8992131c5f08d410ab51fbe5cf87668fcb088c527833907fe10144168be11a9d08d6005823510cd1f6e06e89d88827104c23547d98f12266a3e9cd5712991f462f18a4e835f22a451f81ae8f8b1ac43cec74111f5) (ReplayFast.packedGroup 6 0x7cc0ff810f003a358c4db89e912ba25f421484370e5633244ea881f1aaa26c44e6864d1805008e09a810f086e007410c8d63004604c44db800f0462270c69284f71361064e00e8149005a04d408983d7021e10dc6b18293055a003c0c98ab2855b052409a811307ae2da46b1801d005a02cc09a811307ae043c07e8219067e26dc4f4800f13aa10a44be8209045a08c455985830db225c44e18635115622bc2f18c2d133222642fc86e70c42195c35f87e5064e11e2149c135069e04ca0c9c00f0462194a099c01d029200b408983d7021e08646b1813315f61e043bd89cd13a627540078c7f0462270a09ac9a9135604d40a3801d135226ac09a81410166358c4db872b13aa0a4c28889b103260d4c124826512a22bec1fc89c3139a1e0411d89d308c225c20c9c9b7052614444d884c1003a26a44d5813502821cac4ea80b30432358c1cd896b077601ec4c68193139a25dc4e1823f047608c44be897116c20c8c4ae8339105a20d44268a0f18f21eea0c9c96b062e00744d489ab026a0504016878314b22ca415f819307e50a4e00e89a9135604d40a0872b13aa26dc21b8d630a2e355427080a501c6035c4e6822d04622a7c4b889c307360f141dd87fb0b5205c44e98b050efe197a09ac01d04ce012c4b58352803b00746b3406194d6269a019c34d07f1007609a8293059205040598147055a09240198d6300c206bc288834b07da0a0400e83cd139a269c326895113850fce034848b16710f3616481350526051c03085111361007616481350526051c030851113620b2401981351ac61cac15682930282051c03081af0a220d2c1f682810c6a0eec4b5839b0166095c12484c113aa269c7088b61131a1adc214897d12ba1d04313832311de239c41b885513f6223419c836509b211d42f585e9003a2a321a5c0b304920fe41368b7f138626c44a889a685930ab409a8033009609ac4b741af809e14540a340619ac60a4c1568257006604d43958061035e013c0a381410a260b241fc831913a226bc26081a9139e0c3c1c1837312b625ec4c58b6f1b5d0b264b583ed112e27320d7c4f1052604d40d782c912d6012c28b814685930a4c156813500662a141fc8dd104d6145c64f41af835e0ab2149c2ad04b600cc14942ad80662d741eb83ed12c906be019813504b6095c05281af008a0504149c11306962a1403c41af80c204d401989cd001e043c18c833312dd018609a8033035e0fe4030896a835f04d41eb811300660fb41a9826b0282327c54f872b09e2358c4ea80a50d6e06bc28b4135963204d2099c13307f106be027813715020fe41eb811303522a7c0a089d31c220c3c1b9897d12ba26346d7874118dd01866b1872b13aa35544d3804f00660c5c5b88a8480671cac4ea803300c2095c12d80fb0e6226dc05981af0f022d9c187865b13a506be019806104ae096c07d89ab0e6226dc6b1858305260e0c3bf897d16ce0c3c4e6895d1aaa36bc4d3889d009e30740d7429393a600cc030825704b603ec39889b702c306a45b34133993e0f5a07dc9ab0112258c0a1406192da09dc025896b06a6044c03c8131067a043c6b187310e5601140278033134e26dc4ea800f00fa085c149829900c2274c3bf88130f0101864b8804f134e358c3a3839700be26c42388dfc80bf06a423080438f062732019c161009e00cc4b68276806705845408a6b0982358c28a804f026e092412d8257059203f408781130266003c15683d700f2343c02189cd00f6270c22480fb0066275402f80610eea25744b889d30a961ff4493892d1152280c3f684f5199e135435986b907990b2612b84c11ac61cac0a089d51c220c3c4be895d1b5e227430e8807131a06a43c2416182c225ac1f98b7a82c32e041a88b8104ae096c1248731059204dc6b1872b13aa269c28b89b7085202946aa814106662734022826f00f21dfc00789d302c202c44ae816b160e29244938d7913850b2609b8d630a161dec3c185110f02269c4db89d5139a26c44e984290e6a18ec35b8229113a286c5c0824904b6095c10680fd059202cc4cf814112fa0114067800f02c22572164c9b10982269c55f84d71386155c4ae830f02820b241378a26970325b41a9813904ed286e6b1839b12d60fcc621804b14352dfe6308a2696f7012c5b8c34d04ed2dbe3a08323113a187418a4b6b8a6616925b3c0a513611c862ab872096032a044c689b71602274a5b2c97d131a274c418885896bb09dc09a804b12dd2d462778c1501220522239c47708e610fa5a7c1fd03da01e21c8c2a507212d2e0fe84b30bbd20ae415875696930bd417787a8968f17742ed84b10a352d0628784b10bc12ce623284ad0bba07042d54b338a2215a45174b2d8a2a2cb2595c089002d2626264810509e9254e1858ded04ba09e23b1c95306da1d8a4a9c95313112c6618389aa95fb190c532894f001d1e9e12087a68b6b2bf42da461d947e22a42c1871f09e61c6430e8bda937b0c644aa877f0e1e013c55989bc9627013c2898148961f1dfc5d84b0385160a1452a4afd810a16c257dc78303fe0fe257cc0b31a512bce3c18a70891b026438b848d00d12bb63218201138207bc25880790d9a0974575c63315d31cb42184adf8c9a34fa56cc009001a037400984ed0a1e108a52cc78314b12b5e38b87131bda1ac42148c091639)) (q (ReplayFast.packedGroup 6 0x25ac1dd83ef162e12dc1cb89a70ad618e42ee8ad70cea16aa132c35307f2162c10081b300120034123827705e601420dcc77b0f0627540b2cc7f139903ae0ca81191ac60b244a6872b13aa03ac10c8237047e27a4117897113861cc42f189b702ca26c41c0865912ba0db41c1898d13a61d043428c7f139a06e43a7892d126226e446685ff163a0fec4d384eb0a1e332450e41b993860e0c4e9838112ba14e42a884e909da1e0c56c850f14b212144d3863915ad05960ca80eb0e6226dc11f89c3046e25c439589d505922534260838112ba03141b68383131a274c2ab874119d1054e1c189d281d7065408c8d63059209dc0a9833d089226c41c189d30e5627544a680eb1776008407a8731155a02ac4db89a906a613041d2807907362274026808d012222a451f83f1134e146c6d38b450afa177a0a9c19507061cac164800d00161cc410b837f067a0db41c080f502a60a8403b811d1351054e39889b70412002c0068119032a09dc13c89d51ac611a4331866502a62a7c1e2896b07de0fc42d5804d0122269c38989cd0ca6355430884e30bbd054e4b8873113a6046413b82791ac60b2419f811d00e6067457f80510c22194422789c3139a054c27382f905e214e43d4816519a9046e0e987dd160d04660ca811b134e0bb46b182c906320c341eb89cd12e20c040dc825704ca09b41c1897d06a2270c3d3800f0232182c04b8baf02d602c41c480f686a32de40b441b98592358c08d89a706020f5c1e2830d12e20c644e682ed155a0d4c0df81b90e5627541c1897d16f2270c3278de70c162ebc3aa8536860305a44e983d7078a0c3418c82ed129a1cd41a8835304ca09b420a89c30e620c044db441593a634144e64301878a2a7c4b889cd13a619fc04b87a70c1e26c400783fb098234bc4ae83711a4626344be830111810d4618c830d07ae0bb41a881538232274c4e68d051386379c327827d0092182c007860f042e105433186aa82370bb46b182c9086e065418c830d07ae0c5c4e68971078a18ec238897d08e62ab41a980fd023606fc0d989b70e56275435b8d5514ee23646ac89c31bce054c3c0848b182a12f43518610891717742ef85690a3511ce18c830d12e20c5c1eb82ed0492099413689cd0c7610dc39889b7085211cc39589d51aaa1adc3c081ef0c4e239c4cc8d591386122c60a84bd0d46184a245c60b0eaa2ebc2cb85dc88e7273431d89d30cfe36b40b444719ac6065418c89cd0c760c344b882ed1ac61cac4ea838302a7054c4e944498cb20cf21e6c3c512d60f5c58a434b938625f44c6832313aa1b7c4e9834b12962d942f38927018e02dc4268a3f13fe1a2435d87a8869f04ac4ea434b93861b7c4e988311a4e17e2193c3110f060b0438b430f9b5e033c53e41618ca20582164c011032b06544cd42bf8b2a157c2ee42ad836202c20cac00102d1038e0fe804b0132052407181950bc104be259812e852711d42918193877e31ea0b0c04f0a2a298209cc9ff019a280209bc155029e295209ac04b03fa051a099c0d7016104c60228b42825f12dc32940298052235a08bc73519ed043e1918d2a81f707fc59640e396aa178206ac3ff0d0e2e1a00ec1ff0a220522008c011134e03ec0f9801d01c62c4a00ec0fb003a03544f4897d1bce270c6b185e30022269c08b89b713621304087830f042208b44aa8971139a356446c812f078e0eec4ea8807131904be6b1801d01aa27a44be8de7138603ec4d8810f061e08b44b88011134e08444aa89cd1ab223644548117136e130454f813101fa332427a410f81f607cc6b1801d01aa379c4e185e313d225f400889a704322cb41b8898d0646043c1c4838513a625c42a4873b0d0a1342087c0fb0022269c027837103e60524596811707122c0207dc01d01aa27a44be8de71386358c2f18011134e045c4db804f04322574087898d01f626c459884c1019e04d41b0882d106a201c50789d51b5e0f1c09740fb803a03544f4897d0646379c4e18011134e358c26680fb01662d9c108822d12aa25c469589cc81f700444d38513003a03546f389c313d225f46b18b1301f607fc12d8955139a0d74007872b045a275466489710e8235645208b96821f035400889a7003a043c3a9800f026600b45f84133803a03541dd895d13d200444d3804f166204d40998168826b26a44d58140826700444d38117136e26c4260801d01aa27a44be80fd0262160c6d78bf909e904c6027812f83fe1454099410f803a03546f389c30022269c10c8d63042225543958373139a275463f89d281ab00444d38117136e013c00e8219001a0354633810f12fa26c439589a913aa26ac0d7814102c202cc06989d312ba36bc089c8a7106e008e1b08d5e80231cc421b801d0432358c19f813501fa043c08983d7004604dc09c89b713d210a44be8de71386178c31c812f13621444008800f041208b455989710ca62da44ea85830db230b445588af133221e444c85f908321b9c23986210ce6274c35f8be107120dcc23c895d131a0c9c05d81510f8100460b4801d047225c400880231ac6086409a80fd136e043c6f389c3025e26c428889e912fa10a409b811307ae355436c89cd116622ac42a89990832274c3bf838906e60fe44ae898d073625ac191807b0f7504be2148b251a5a2db2011c023032626ac4d28135025e) (ReplayFast.packedGroup 6 0xee08c81950592358c0758029136225f4516805f12d625340a6839b078e0eec4c6838712e201ec037897d0646275419c882d106a0e24426895d0f76015c201803b0f3501be6b18119032a03ac4be802913620b24516805f129a053408089cd0c760e6c1e383bb131a275435b8741064625ac03d833f043209dc0468091070e25c4110821b02561e041c4895d0f76214442787ed12721d9c2be85dd00de14e438f8d8a80df23a444a86230982130c26289ff08f222f4037858c852f27344be810f040904061dd898d064625ac0808b171386269c2f1863908020474102c38712e105364be83bb131a0c8c1e3896b0736274c10289a7052e0a6c4e185e30c7210045278219029a09e214dc64d06a209e410c8cbe852f274c4ea89cd082a2dd44b889390e42071a102c3bb12d601ec1e383cd162e013431a864f139a09dc4188219069503ce31c82b280bf253439889b70982017c1b7898d070e274c1c28a0b12b9017e39889b70982253439589d5198a25f44b8805f01e608140e285391b160e241b9889d114e25744c68807106e1fd42f585e906c2062c0c282210473016454642299a06257202fc72b13aa274c39a835301fa25f44a68731136e31344b884c1198a08a41fc878300be340c4e689a712ba19fc1b8898d021e21644e182190c9e09e2114c97113a625344db858b03f20fdc006895d072e34bc675836b0cd219fc4e18b1b16c62732102c7310e560d4c4be894d01e606cc2c5837307ee1d5c1028bb104ca32cc2d48536840b26340068971139a043c4e18baf0d2614dc15186d70b520bac531414d934e18d44e185e3080204744b8838713a602142ab81c6823b088c52740858e76269c31a89c30ca6178c57384010dbe17d45ea8a4f0986131433886830d1500a607581950232358c164894d010a274c014811d06a6253439880f30366162c03c8b7d001205346ad805104ee08143c08569097e346c2428604840b06cc1c4820481e71cac4ea897d07f216b40798780829b0d4c055814d04f209dc22688ea829b0d4c055800d001205341c382470f561a8c4e3414d8c9e0e1c123411d929a00a44e9897d025e047458b89cd0e560d3a08ec9d3025e01cc1a989a7029a1cc428e8b7d023a0024692414d825e04044e687310e5626dc6aa89d4825f08043c083f8820316b4097402993a625f41cd896b078e0eec03d89d5131a00a408085ad162e0e244d3895d070e25c408d89c3025f193434b8db70e2d046e06183230bc6088c31c8339003e2a3c4164101878e03fe4ea80f382562732014c3bb131a0c8c1e389d50e8225ac1cd82010f0215a41c4838712ba25c406180f304ee09fc01489cd021e270c30184be805312dc2f080990052140c1f940f38ad22754048804d0bc217744d385030afa26dc25f8669013a27345d889c3044626541f4409d88521adc3b3893f127a22c444c829b09e50216075897d032a0f8c08c8d630592253408d8971013a0e6c1e2896b078e0f0c1dd807b13aa263439a814d01e608041f8838512ba04bc2ee80c30bc215f4281850f136e16ac4d384690852021436e80ff020208a413c8635052e1ea417e82390bf6273435b866d16e60a6e38f8786847318d44e186530bc60f3c3898b8306c108a611d82c113860c1420489cc825f36dc0488a8b025d03ce4b880f30aa2071e1c2895c829b0eec1e38971073614e40798539078e275439a83bb131a25ac1cd85670aba11ac46d8927147e0bcc3b089cd0d621e0c25b8b3e81e726344ea88db124e28fc14d409d92fa046c4b8836f131a0c8c1a9894d0e621cac4db89d5070a25740618ce7013a03cc0b284eb07f605340e341658b9617341fc414d87f6137c012814d088e113420b8279064e270c10c8164829b00d44d38d25047609e4326822881e70d4c04e897d129a257406189b706de2634191814d0a1e269c27683fb01e600240e3803500a202341fc87830453273431d842904520ea20e3c27704fe086411d86350fa2270a079cd5d023a162c03983f915fe1e0c13b823b0ca5027607980ab001e08e404e414d9b7a3724274408599ce030c39d8323085213e445988af115a20dc3d7887912760ce410c827904ee18d401a829708861104096808508de071c5cb806c82371d1c4be894d054a0a844e18731136e05341dd872b06a633144ea837112ba030c08d89cd08c2269c32787ab012e105c3578de70836346a08dccc506d60d4c07e872b13aa253432682791a3a09fc20f8de7006a02ac14f8051082e13ac08d850e853f2c6c03a8db7053e1abc388414d8542270c39889b7131a05341cd896b078e275420a89cd0c9a2c5c1a8841f0a3a2d143f8893912ba28246e5800486a31e0c1a84415956223021a8c64d096e1c5438b86610c2905361a980fd131a0a844e18731136e25f41528747129a0d4432682791a3a09fc20f82191bce1cac4ea8415134e0144214808d07f21e0c1cb851d0db200140a688aa882b1eac59084170cd21a3468d885908d6030c1d2c56512b90d461a9873b136e27344608927147e1cac4ea86b717b611844d380970a1e105c2538de685e70e6c1e38b7513a90a866b3897d05420bcc1a980fd02d20c0634285e30b060acc4a58927115228fc27c861b1a6d0bce1cd83c70ff62752150c72b12fa088c0dc84f10d0a17bc152874713aa31fc4e68265078a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87c113891c871b09dc13c804f0ca50dfe39e8bb88157051c055814885af0dfc4b842358efa1b1c3338379071a08d414e869505ae1dbc2df8d8888e7124c06a44719a6213ca230c329062911762c985da84af0be412b414d896219144e040f781ee0532227c23f1bc90476191811c88931a6c4b844478e5a26da221c50f0ad23542166c6f3059a1ba21d9c4b1076508ee327823b193107963e187ff03c911060fb8bb119fa245220fc3af0ecd0dbe1d7836f1319106e1d787fa882b12c44dd44118e6a1a143a744098abe100e2b6846a87e737c43d586091b9a0fc63628aea87d3088c18743db941a36ba1e6c23b12e10f1e38a8481078b12ec6db807501220f0e5598262877b17a41ed43bb89621ddc2eb43b3969e177a1d8c329075e21121d4c5490e910e6633b8b2286270c4c4b843878ae225fa1c2c36f12e10d9e260840109aa205c6cf43538f1e2eaa1a8c5e30802101c215434f875e10521a6ca3d08210d2e45484c7062a14ac6d3432b93fe041c3d443278ce61a1c1df43018a5214942d842f38b02303a175c4c5098627da157c74106ca029c54642a39bba12ea150c8371332288a14fc2f912bd0a6e002829786621f4a14ac25d04ed09a6002898484bf088c3004257893e1bca128c3d7161908e612e8b0c8453154455b420f8e3e156a0f4c1d703960bf20f3c64d135907762878a42838f03a4589403b809e00ea0dcc80f0f5106de30786110c7e1aaa0cacb510bc1021e37580870dd106061958980829b097c32483cc824f1e0c4e54087810e0bf2092c77910fa29fc2ee41198a06139a080c5810e7e2f7c16985b5128e078207fc36d131903ce2b18be281db14444f640c380ae015404ac3290f7501be03783650a4e14bc3ae406f90a2213444a89270a4a1d3a014c6bd051635b444440059ac604640ca802904b6001439589d500de29fc04a8219046e099c134823f047a270c0a981b918fe0fe44e6896b070212dc2464095832a00a4395800504ae0b244a68d6713aa0e0c4e98735089226c42608381045101be39589d5000a06541648731136e160c1c189d30e6a0e0c4e9894d070233644ae403d8efe079a01dc64f05010016395800480670d844c640058592358c08c8195005201bc4d8897d04ae096c4a689d5007a00cc326803b134e0d34063809501861cc44db84290009030e2d68bb103ce15c425d4095818e269c32689d50e6226dc21480050b5a0fe404a81e6800b274c39a894d136e14742c18ce712ba049c002403b8c9a01bc4d88417007625ac02684b5128a017e22d8505086900ee03789b1082e193412d8731086a0a540ee82670d2e2e7422a89d30a1e1c1407683f8806727544d8897d04b609244e1803313a616b41c4838706e625744b8898d0186088c3a08361105a20d410783bd00be269c32880f7112e079c01d83f900f212ac0e981b703622c14659846b0eae195429c80b78316061402b823880bf030c1118361106627f441a83bd105a213419185e30c720fa400f811d0ce611dc546836706ca0abc1cd8c85030100ce2f189d504b6092405b89a70066017c07980ea80671e0c53f8032816f03dc05b80c78f0629fc1fc40b7886e275405b80c712b903de4b583f11551031e02f89d4816f178c1b88385131a25c44ed86850446249c4968859041e049440389b9018e02dc40483010bfe200422e886881db25340f4805f12b9032625a825080bf074c6648cb8807b0b246b18119032a00a4124825b04ae01bc01e805f13a50216095894c807b27344ea89b10e6a00f41dd8cd113860dbc4b8867f0e96249c51f8085172e269c32784170e6226dc21a858314fe143c1fc89dd0b9e1142042c4611acd00f64e689d5136225f44a6898d064633444e1808512ba030c01e8927126620dc1b08219012e03b44d3403d93aa273466889c30e6a26c43a588c1160e314c6d285450cd225c411d803d134e193c628403d877e22ec4ea89cd0e6a1adc31d80ed10e6032447788e910aa24ec34486bb172e29542c6849f007902164ea89cd19a2270c4d88085134e03b449388c1070a25c2076c9cd0c76275435b8a030193189c2148d66810b03b420b84ed025615aa037c97d129a01bc4e98085139a1cac4ea80ff0192073407b895d070a25c46ff867f0e6a1adc0648415021e23041d883b310b2249c496892f0442086c51f87ed11362e5c0808553029a220452a89f710d60be45e3840f0c761baa0a6c5e91015040659a80b90fd22e9a07bc7350732340a042c72b00de274c04287831c1e2752042c9d500de274c4a6897d04b6383c4ea8735019229fc1fc896b07760d4455484b7131a270c4d383230bc618e42008085023a155c075c1c712e102164e189a7080218e4191808519ba2f52037c4cd12fa096c4a6806f071203dc1c38971020200ec1e380ea82031cac080411b861e26da080c0c90b5a0dcc4c6838712e204041c4895d099a096c07581e707f2025403c81b30236270c34b860b055a379a08dc32304460c3c6b34101864618d4328864d134e270c2f18401023903ae4ea85ad06e626341c4895d073625ac03d8aa9134e046c4e1864d17621a5c0f3847f1a7d01be395805f929a096c1a689cd13aa04ac01dc781025e28841fc4029832a04646b182c9129a03ac4be8029136228b402f83bb131a05340808297138600ec4d3864f0799) (ReplayFast.packedGroup 6 0x355c2588033031a1df42af818f070608145d8806d063219446b180f7007a084e12d82648067063c1c480328227270c4db8d3b134d00ce089850b0efa06342af818f082a0e0c09f8205176225744e1897d136e269c4d88223019e2afc4538213106e00ca109c373031d044e3be818d0abe2ec40c78205070604fc0ff841508ba0e244ae89c312fa26dc4d389b10446033c0898abe827f063c3be818d0abe2ec409f84150a2203ca09fc13f031d080e6f684b102c2013c38a862f04fd07f6143828b13ed07d612c821683cf2ba44a7418d831a063e036869f13a906363be818d0c6a32cc18c818f0e2e269c256846b1306191c31c81e7138506361c4818d12b9079e347846715bd06360c68d5e831f0c644e5418d8efa0634347838312fa0c8c32389b1019e1d5c1028539031e270c1118691134e12c4551418f8646033c3cf8339106a283c26e83fb03cd06363be846b0ada0e245d8820506e60e0c4ae89c3131a25f41118323027e07fc20a8a2b134e14444d880cf0d2104fe1c18137929a04960028d5681ab179433985f881270d8c1b28285026d020e14582ae80db020c0368595196501b606a806d0efa04944ef809281ab020c2af8cb2810703540c6806d027e07fc06a877d057e100c3be806d010604fc092859d063a01e4389876d150904fe036861b0efa063c0418a7f03ea049409f859d063a049a0fac18f0efa01b40418a7f057e0354201418f81aa0636256887f0abe11aa09fc1250bc2166428d408386162d4a036c06d010615b443f408381aa11ac036855f10fd01b6036877d196616542af89d90776175c4d889a7092204fa036c0d500da1654041869d08d5020e03685bd10fd01b60368491096217240418511134e26c409fc77d17621c9c3ab86a50cd210a44e185e30c7237a2049c76f011b1be43ab40838e5201b425680d508d61df42e48bb1096e17545a3861b09c62c1437c87090e021dbc13d81bb00f20b940418391031e34742214083871e04fa036c0d50efa01b43b786cf011a01e404185cd03622a9c29b846a81071df406a8082811b1df406a808300da1df43b786cf0e561c9c2e68093011a1d5c37a84e4827f0de456c817080db266c036877d01aa07544a681fd0107177415f840280db03543be806d136215a430d85110bba1a740da8203031a2c14235406d81aa10243be8727133607544a68515134e0f5413d8bb10bba29ec1af81f5027e1da438982c705ca257435287150cd218d413b8219138610a426086df0bc610043f7842517122e1c2aa8083130a041c036419d8fde0d1c1f340d58efa1b1c347861b04261d5c06a85c9146626c40ce8651134d0356363877d04261dbc06a865b1571035639589850efa084c39386c70d1e186c3b7866706d226c43528bb50e560d7c2ef84b1134e10a424887570ade257429c865513360d544be8b0b046a270c20085e30c72035421f8ac510e9084e34786c70d4d06763be868f0e262a9451986350caa1a942608759099a1c9c3b784290e5627d4333875706d20aec14e85390ade0f64005821307220674433833d016626144c689c30652135c5fd84010bc622745fb834b0d0e064a353c87f0d1e1df42ce85bf155d1a9639489b689fb05240a084fd18c51a7e000899a81df03bc4ae41db8e762144496836306ca1d3c1428155029e076a34dc0b301c22af44ae46958e4e27522f8c71f0be21362348c4010672293c41a871f141e326a169c2d311fd19e62a486a488c7118c40c467583ea25721edc2a70b0e1b921dac5830d6e36bc1ed81d7113a1fb40e58a3f11922f6c4b388b7076a30620d6c04b0156342a043c1ad010d19b6334867f079a182a332c5e11b0a177a22ec55f08b915ae2b5895c83c318dc33c41a3987616ec0d181e08cbf155c06787a283f307e44ae465b8402297a32bc6510e0d191e3c084be8c3b105c2898c6a8c371dcc25f423b861a08ea30ac0e51bf118463a188d28a7715fc29d460d8f061052125c24b0f9518163628af2890f12b424346038a0615745f241db8f8e076a2fdc4010d0a34e22f9c9910c1d07461118685114e228c41b89fd03a234a22dacc8304fd163617283f885d7100417544e389c612fa2c5c9ff179513961e1827e85d7033c17540a181421fe2017c4e5005e30aa1b7c4c5017a135a1a8c40b06a108ee11d8970854b0dbc4b84131826225c2071c2a501c506de15281b684cb0a941324305860a25c22c0c90712e1159615286948ab70a943234545854a19d2225c44b12e114be306897089b7136c4b8452b8d4e25c2293c8fb12e108ce11989708487090c4b84215854a0852292c7e112e1148e152899685770aec4b84069854a01a2282c2a50d550b0e161897089ef0a94356430d861a25c2031c2a500c5019e1528066863f0a9418f429d854a0a72162c2c512e1091e1528246872b0a941ca4397854a0e5a279c69112e1138e34f897085830b044b8422d845a25c2188c31112e108de11b8970803b37f400e44df8a16176a175c73b0aae137445387ed106e24b4175836089ab2f2c3c687a8898702fc3c944b58bbe129e2ed847f09790bae17585f315390bae3f6892d113a087c113873b06462a7418a86710d060baa14cc2550532085a246c07703d6378a040c6e9077e295447e8081187e1b0a245c50708f328bc6de800e87b7152c2c183da88ef)) (q (ReplayFast.packedGroup 6 0x37b413c825904ba0a0434a80330e2a1a7c2e884b709620fe403c81bd037606dc0128051144e04cc007429186321a7c34a40518e2a0a0425b805083ef13dc16b409593a626dc4a687351a5d02364c689b714762532011c6950efe008c322808d012a32cc5384095811a008c322877f012a0c74369871500f2191412e8633088a0e8204ac1f712920e0c3bf8d63143e1f4a046c77f03ee023404a416b88d605ac5ad4095812a008c322862b0522144c64b42919ac60a5c36b40958706008c6b180950c5e25543e9409580460c9c37d869d03ee2c3c1c182050c8a00cc14880951932013c7058522864f1dfc36a41f783ee158c2b8898308d507de1c1838906e60c9c4c781f704320fec29c89b1131a25f4067872506c10c9e39689b707060e2410283730066270c4d8898d12fa0c8c1f442a98d9a18bc58b8078852311446608458812b1cb428c402380461b5a018c6870a9e01641ff87ce80471dfc151802300661b7c4e189a706e608141c4898d04460c8c04a863505220c644c18dbb055211943ab8669064e0ce40598a93084600940188280864f14841d78741105a20cc4268a3f13420ec41b280c3014e0a2c142814b02a2053c15c8d41160a15f43b38bc3120a153c3e742a9930636ec1b9898d075e0c641918741040a088c1c480330efe32cc23586d50e1e11b423e86b109da02cc19c882d1066213451f83b106ca030c053876705160a140a88155151a24dc6a087a4812b008c3bf82a31386269c1488373131a0c8c1028223071200cc3bf833f00720ce405980bb019637b418c89831b76025414b8885136d025605983af0e8200cc36f858301aa231446c8095109e24e43b386b10e1e1b746594095875e1d041b2809502f205f406dc49d0b6503561d78741109a28fc1d880a70ece0a2c142835a80730ebc3a0882d106a20cc42689fd07620d9405380d5050a05440a781551a82180434382a901b60c9c01c891688830ebc4268a3f0d120ec4053879d05160d6e3c78bc4854700cc22086970c7e0d6c36282a28dbb158c4158a928db7088c0678a7d15791b5e1c1897c80470e0c01146d59bda220a011c9a712fa26c43bf89151386081401983891586229c41b80cf0446008a193c7bf14aa0c9c5e046d38c8a1c1a367c50d08691b2e2888a990ad613a2363ca991109021e35b8927125e280c51f889b13c62e5c0438ad08d8723043fe8762808f011c06f8148810335941fe80808d7f167403c46af940a323a1cac61b0e250206166808082ef05dc1ca420782ee081a2bbc1770aed15e60bb8578872f05dc1cb40f582ee03d207cc17701f101a60bb806880cb05dc032406382ee018a0bac17702e905c60bb81708337066c4ae45618ac225720ccc19912b906460c8895c81bf037c4ae4197832e25720f9c1f312b915d62ba895c86e30dc44ae4389871225721c0c38112b9034e069895c81c303844ae45738ae625720b1c16312b9059e0b3895c87c31d641f046ad8eb21cca2d3c7590b4d16a63ac85a88d571d6436e46a78eb21b6a2d5c7590b551a963b789d48b3b16744ea46918ef627522d1c5a313a91a3e36989d487a30f444ea43d387a627521e5c3cb13a90f261e489d48b3f167c4ea46658daa27521e0c3c113a9196e3b589d48caf1b3c4ea461b8d8e27522fdc6cb13a917563b489d48b331db44ea45958ef227522c9c77113a915be3ba89d48adb1ca44ea442b8e3e10aa28dc6e30dc101be39c806e80531d0c01444c3819e130a23bc22308ed10562a58414857f1d0c15f43998c7a0e621d9c5150765138e2a58d7686370c6c32b403b847e00ea093c319024d137e28a8b4a897f19344f343a19bda2a6a167c31b0741036616780d886f70dec4cd444f8c9e113a256c9c3134e37844a6842912fa17ec0d244a98d26199a1c7c03313990ad601989cd0cf617bc4cd82f7071e35fc1bc895d131a0ca41ce84a9043227a459989b10982337c46c88e3109a184441182b4895329b4007825514de0e3215ac21913d20ae415a809b00aa016402b828701261d144fb42d185a2247a1cfc39f1091118e2ca89d488bb1dcc4ea4443819602ec4fb443f830a062c02b8a8c882f12b4684408386520ebc496885105ae0e0420883b112ba15640414415818a074c0c5406b88ce01aa201c4f1086e013c0308c9903c70f5c0f581e287eb23d4162437786ee25721f3c77713a90f660ee84170c9626b4035846a87ab2fbc3a543bb8b322752151c2a30e190e46288813e834b069407489b11616274c4c3895d05ae302c4c6873b0d3e2754059872910da26da164c98d0e762a042608369059226121b4c32911290d7e36682e50c650c2e29c8410857f19cc6a942bb9b42085c007405f80be115214ec36b13190a3e15c82b500b22c0a132cbaf097d08d62b38a7484271b142c0418f8bae12a4235418d86c60d94147815508c504fe2ae84e880db1b7c3c1869f1b1900f62c984de8067063409f803d006608d428d818f00da1df403984b7040219920c6c235031a00cc4a6818f0706084c4b58d56831b00cc09f818f031a157c3be831d07ea165c5a34213846a00cc0c6877d0abe063c1c182051762099453f8213006625340c7827b8706355a132c77d07f2063a12dc25d0c6508d60c78033129a0e0c6ba403d831a157c3be84b1007a03de2c98a82807b00cc4a6818f0706) (ReplayFast.packedGroup 6 0x145461281ae8213130436f89c30d0a19d40708b2d134e08dc20083b302122f4c2a98377131a0ca439d839d1036042c1ea809f044a2ef21f4c3e913350b0e25882c313950fa61f4842383aa25321f4c16907a306943ec42a98b820f4434786a485432a64589427591660a8445541618962058421a827505521aba0cec19d0d290f9e2fd85808787159c06343b389821a1420088d51a690d7621a845284eb01dc13a432785ca01e2017c02f0c19038e28880e28243167409042c3808a175a13ac59d076509ce2aa805907fa11d424a87ed08f509c62af81ff007909be328835d009e148a135c5990bb909761e483f8848f07fc3c185de848b1a440ff804b07920fe418c83d7060e09d4138859d0d4a246c3054007892216bc0034031892600c2120c9f7151a1d141b2423987562f2c6398a00846f27344e1863d134d080e0058c4b159e221a0fbc239135506fe28780e9009e2ccc2c741b7808a1c3c2e7871081c72bec1cb8017096e038a0ccc3af0125064e1cb8069002e12dc46e40f58b3a1a92058c1070325011602286f50df600cc2448661016208dc13c82e7000a11ac2ae8561033217ec131800d001606dc27b8a07144e00ec07a41b7834a0b5c1ad41998cc21bd437d8033046e09e40b2c2e70d5618b2058c0450df21bec33086f70dea001424480330fa61f6457d82e9016211ac2b089a702ca237402582c3050213dc120806882cb25f401989d305d207fc37c86f7002e01e40e085df0a220e5c224898d036e26c2099c2e90d56139402583c88163255402783c30405011600280450fb208f40998005008a1f4c019848901621f6418c8afb0cd2274c4c2846b134e25f4190855d0ac226c406781650e6a2a74499892d106e26e419c8a13138619344438219144d059601983c107920e5c25b82c311b901160368033091202c411b8165033226d402282d709ee193461a8887144d011624480b1008a1a7c352853308d506660198489016208dc0b2831106121c0c27b82450c1e30d4210846b0a660eca022c1f700661224058823702ca011418883090e06281438484f7038209141d985df0a22289a022c033091202c40b281bf02ca00cc24480b1046e26d4140804508d615745138198846f08fc27b823683ef059405884890066091c0dfc64d033313dc0d24165816204cc002848900660d6c3c1831902ca174438a864d03ed059611e83190f0600cc1fc82d709ee193411f8d9500a20b940058262818f157423540b182660014244803308d213cc0df80b10fa60d6c3c18319070201a42bd80c70b9a17240b2850309c21c5419e82730d5a02641e440c7800a02c41ad83190f061f4c346825d037e198c27984890ad61f6c034800f045e014410b82990e0209bc0638a7f0132177c0e0807881631a34244800504ba13cc2348133006602c437f87030e02066413586750b9a0c9a135c48908d21a34002825d026613cc05886ff0e061c040cc83e700660fa42ef84890cd21a7c4d389c3077609ac0ad89b7028626c407e87ee87d3122433485110a1626c42bd8197067a09cc0a080fd134e270c3f789b687cf00cc1c0837b0a2215ea0ccc005091214e401987d915f607fc1f385110af6066459483a107930f2c1e4807887cf07fc2ef80e303820f9a058c0050d1a097427984690266122429c803301621e0c18c8afb03fe1c5425b85c9002e0dec1cb8197028606f41f3c07907920e864e989a7138625f420888df08310dee1c0832794a215ea058c06d000a1a343ec8123091206fc12e8469026600cc05884910b7e1724193800f0fb637144d889d3130a12b44db4327845e0cf4135c15b0af60382058c247037e198c234848900661c5450283270b7a144434f857b0d4a06f40dd80b1032e0502058c26b04e204f410b80b1001d0c9e2ef869f0b390976328823d06b60974017423d8ca212c43c18a66805f14540278b2d005e2b320dfc3270e021bfc0048469000a1224019823d06b601141bd81bf0b7a1444285869f0af61a9406f8141037a04820dfc35b0012177c5ab81bf02421a7c1dd437b86b6011400486750b9a15ec073858f0d3e15b211ec133064e1c0c37f8469000a1224019823d03f207fc2bd8d490fa508f6005800507f20e84131823d008a0dec13b81bd112108f60028469091200cc11e43a188d20014244803300ee0b941bd823d8fa60e0411e8d470af50dee004804504ee00b40a481410a160482193c00b02660014193878306321c5468e85d10b1a098a193c469000a1224019835b008a0c9c2e685c90b7a172c288869f0e2a1a942bd8a0501be06f40a0435b86f62532193c69f07ce091c30a87d8852337844c2424783da091a12ec1ed0ba6091e2e88a52826701b414884f308d204cc6f68005091200cc34a83270e12174425b85c90962079c34f83f9002e0974007835b0fa6091c1cb895301a62cf403c435b87021f6c2bd425d9a3a097403c81bd16ae1f4c1c0823d0af60a040788df284b7050c086811100f210c412d43279bda1c5418c869e85231a540998033091213dc1888ded000a0b0413c825d04b21a7c3c1838514fe031c38a83e105ae172425881bd01d61f4c0a189d316ce269c4c6897d036f0bac4e141339bda122401984490d1a1a54099823f0d3e1e0c18c8aed07f21c5425b8017072e1584235413389121a34224829100da))) (q (q (ReplayFast.packedGroup 6 0x135c44e88a70c221fd405b412581d2004c4e68063000a0de4092869d1966217c54941258eae10e40c88dbb00e627e430d812483231d5c2b88dbb09760e520c3c7b109c905661f4804f0ca209fc13e8a05067627a4156855a81df03bc0c3819e81df00141ad89c300260fa44cd80ef13a609a44eb80e1040205640e38513032213a20acc3e9133609a44e1801313ae0ddc4c6839d06521cec34289ef124e21341b1892d1372269c0ac82a704f5056613489d706ee26341ce83290e761a144f78927109a0d8c143828b050a24b44dc893310ca206c49883eb03be073c3d4827b044a0aac4ff815914aa153424983ff0f9909ee58e86948403266c4e9826913ae03844e689b10a922b4c493892d126220e442687ed119a0ddc4c6839d06521cec1b18285051608044d3804f0ca209ec3f982ed050227a415889b700c237aa158cac7080e228213dc98d06520e740e281df039e05240a087a900c20b2407e880f0bc603641a442018a922b4c493884d06521cec1ce8363050e1a1440d892d0fda100455d867917a6027c11282a707ba073c3f941d584920d22077c269067e0d6c0cf81d501de0fa44e1867b1336004c1bb898d073a274c4f7873b125e0b7c44d81c505622c4c4d341d5933607544a689c31362067c4cd83e905ee19ec00980e106ee26341ce832913a627bc2a4889f0e76249c49687f3134e20e442681c503be073c027836302920504142828700c203f43d482c90692203c2f18252833f25f46f08268833b0f4c1b5418f8d4a15b45b540df8ada26da069c0df01a6003a092c6a501db15b42d240e5833e16144a140638b262732009c0e50026018c0b4827a80c7039400989c30d2225341b98389131a07fc10280110dae018c4d885110ad2176c2ce83bb138a06b41e4406380662734067810f0d29004e00989d28093080428881ac8027039434889c30026012435280ed00c615b44db812505ae0db4342898d0e7633ac4d883550a1e06744e6835d03de29fc3478367031e11aa1b3c55d027e32c40b8853686bb1a4435286b107f2176c2ef82ed0a7212443a7892f0d2a226c31b86ec86ab270c072869105ae1a1413489b70206048c352835503de29fc10089690cca0b9c32b86530b690d5634886a506da263439d83f906320c5c4e6835508ce248434a435984b219621aac9a70d4a1ac425e85dd0a721d3c4938a770d29076e062855708022f3a031c0ed01ca0014031419d86320b0a076c04913860394009800504d21a444a681ff07f2271418683190d0a27340ce89b703b603b41b6898d06aa26c428880e9038e2a842ed813f06f50d5639d84c10aae1d3c49387950553178c34a40ed8d0a1a44352897d072e0c841118695065a356431b836b11c6197c486883713622be407641db939a07fc4e18371070226344be81db134e0aa44d885110ad6176a154c2230e76042a0edcb2d0a2a065c2ed419d83fe0fe418c8a850a16166c50c84a68093270c0728013000a09a4348839b07820f2c1e4898d07ae01ec100873b065201242b689b70206018c6ab82d70d0a33ac4d88175069209240ce85390ace076c3a780c71372249c32a884d01260aa42878a168553269c34a85e30c72305a0cec5dd095e024456c819c83730d8c1b2828501b2053c0dc42918bbe1f6c048819d93d209da0bac73b107620f442781db06c615640ce411f8d0a0ca439d80c50aae076c3a787ed124e21341b1828b1202024a031c3811aad012607283c1131a1cec1e482010796270c00980050d22253426f89a70ada26dc0d685111362130420080490522155c4be8d9d0d0a0b5a024c9c3134e130413480e507822634194873b01d60e04342897d0446230c34a401382d20aa409180e50b3a0f5c23183bb13861a4408f865b07f207e453f82010b8217142e389b71aae0b5c1b68685131a05d439d8d2f13622a544f48355056a1aa402482550025012613b8279009211340318cf1091e0a6423543558246004c6de82551b510ad632b823c8553167407286910cb627140ff894c852311140d68511136206fe17589a6831f159c0c7419d8516024a0b0c567145504262ce85da81cb09a44cd80e506b22532072c33f01ca04242b4851102c203a44ab81bf0eb505864eb899a821309a4084833f06b504260728511000a0f44148897d01d213a427586cb1bfa0f0c2dc8177169e174c15440e58ada04244cd81d5129a00144c2816108ba270c4db835512fa0de44c68329073a067428a804f01ca0c0c1ae8695056a266c0ea8109129a117426f8161006627344e18b4f00f20c7c59681af067603f40de838d0d4a09243588349107e333a15ac2b513090d760278515000a167422285c706ba1a52072c00901ca163a0cec109136200144c28033139a05844db89c30cf606744d34161933607544a681a5022700143c441099336108c4d883e90ada00144e989c3021227346c68985052225f4089855706ce05844d34367876626da089c9b70982270c342867501c22cb44d3836707be0ecc29c85dd0922044c34a43b3876618e434a43df8afa16742e18a0506ee2634194873b07be178c214847087bf17ec51c4367828603f43f786948213266c4e1829112fa26dc4c281090aae0d9c4d38515009e0f7c31b869487bf270c569892f113624b44dc82f70d0a2b6c1ef86950bc610d428d4445809e) (ReplayFast.packedGroup 6 0x18e42f1801f125e00c449689b9163a087402686b11262233427b8713092208a2026ca03109a0ca42f182bf0c460d0c1204035802600dc2ca83190702074c13480050ca205cc32b84e5006a01341e4807907f206cc0d8856d152a26dc4f48103067a02cc096411f8aa2074c342873b0e9e24cc3fa80b51262233449687ed124e03140ed82fb1b0e10541be8bcd134e102c02a817303fa047c358888b075629520b9c3190b2a194418d87150792124456086a482d3139c276851d016613c40c281550ff1056601b838301e504e60b487d2824b05a46ab40f3826e01fe4e18013006e01fc079812507020db44d389d30aa22634342873b0e9e24b44dc8b1d1426086461a89b0824b03cc1c18036821b088c2a586db0e461092079c97d0026270c0798d59137224b408687fd13a600dc4be80f3021a270c6ac89b91216238443d88d900220dcc4c68375021e0ef405980cf017609a44e186370cf601fc00989a7093635a44d886df00fe194c4d389c30c6e178c00981250a0e26dc2148d6506961f246a041259bfa300c140410d938635644dc892d0cf600dc08689d313de046e1b8898c8227269c1cc89d2821b0e2401b40f3938625f403f80370026269c4e682690b2a043407989d30d0a10642a888d9137222a4496874f0e361cec4c683c1143e2a1403c86570d4a15b42be8da7136d03ce4e1897d00260c8401b83190b2a043436d89b10022088c03f8373070e26340798b1d0cd2064421c875700e607ec542804b08d6186c06f84f1016e138445a8667001a1592079c9c300260c8401b810d0db626c431c822300fe178c46c88e3109a280c41b87910166032c05d80f30a0e26dc2148827069611cc3e4834313ee07f449140f3806e165418c8013011203cc6598190821b0e244e983710d0a1064693898c81df03f40ea40b7802207ec0d6407f938602dc4e686370cf6004c01b807f0022178c4c280ef12fa1b5c4e987fd124e24b450189b919be17dc10c821d186a26c41a8879501fd03be008898500fe013c1118d590642238c4dc8837125a0ce43fe80b3019e274c4d88a810ade2c4c0448a37193a26ac1e48dbb0d1e063a05bc9c3002600dc03f804f00220c64328895500c6061c27288f503d600dc2ca86570d4a0c64328870f002602dc1c1854501d902de01b8011130a165432b86a50632194438789b50432013c009897d0a460c8400480b7072e15140b940b78eaa32cc15e859f023626c203fc3890022013c0f98063139a274c03f838112f901fe33d82231ab226e40f0892d016630bc58989b080c70c642ca8651030e0fe202cc059092611ea01bc99b022603bc1f480131386018c01b807e815f1b7c11b89a713a6126c62d407f800a0d6c4e986851ae224b44dc89a700fe26c4074833d0552086449485f9087a17fa03fc6851ae224b44dc8a130d2900de2118063022603bc1f48013138600dc33d807f136203a45f889d307f60cf41548d71043233fa03fc3e9006e0bdc00989c30cf6018c07781d904d2274c6b88927126624b44978a0310ca26e444d83eb06820e8c34a867b0bc618dc67185f714ae08741a8873907a900de027811300c603bc1f48013139a00dc4d88a8101d2071c64e8177040e281458b8335015e18c201bc01313860fa403189d30d0a03bc6b8892d0fda24cc3fa8865124e21342a88269139a1944027811303b201fc01b898d016e1a544e68651009e02bc502870b193a077c5ac8a6a815f00144e68651009e26d413f84e5030e27a447a807500ee0dac10380af028102de34a811307d203bc00981d904d2018c4e989c30aa21a146b88927109a24cc3fa8037131a013c4e6865110ca01fc002810d061228140ac80b7193a23d4286836b121a29e40a0410d800a2734328804f030e073a01bc73b0fe60ca41ce8363006e0e7c17782f5050e054409c8b4880ff274c2a8800504d207640598e1105b608bc559814b04fa0bb412c88f50fe60fac410898c80c7108c08980ef07d2004c0ec89c300c60bdc03f837904d2269c4c6839d152101fe1f4806305ee004c4e1867b022603bc0ec807f136203a41bc826917e226341fd833d073a086434a83eb0c6e25d203fc2f7138619ec0ec854b04d20de44c68329073a0fac42d885d10c622a440e89fb119a01fc22384c101ca2b1c29d8ba911ca0dbc308840b03e20a3a03fc2f703b20e741f58861113621744cc89e510b6280c42683290a9619ec2f18cdf0c6e278c2fb821d044a01fc14f84070d66280405e824080c7044c4e68063036a26c40748125140a365c1f4833d13d2156c08682ac836b018c4d3801302260de434a898d01de0fa40ec89c30a9606d419e89c30432109426080de836b152c0598e110d36082445388a30fea27f40188a130ce610fa05bc1bd036a0502031c063139a044c0778013009e02dc4d88a8101d2071c6088c9d19660b3c10340b7939a194402780130226018c00283790d2a263407781d9099a02dc0e78309140a0564131800b0606077c25586fd0e121a943ab85a30aed077e22d86cf08a90566328804f02b209f408689e8839f152c328804f000a26d4272833b13d201d403b8657040e1abc35280ab028212442be8a6b01fa33b42d940b781de004c2a589c30ca2013c1348329000a044c1f481d9030e0c245028a7b037a051c0ac814114d6098c05984c10412)) (q (ReplayFast.packedGroup 6 0xcc436b405380060136009803980020e044cd40358cba0aba016c6bd1049000e00287d30072270c4be8035005a004c39a8269064200dc4d880011336273418c8747009a004c000899b13861cd401b89b10d0a088c5838551124e24cc496892f126228fc41b89b9119a34a405980cb017603fc4d3803100a6000c1ea85ff087a30ec4a383010b76160c0e281d7136e132c3d48507058e378a029ca3f0026270c2f285e7177a233c4ff82d305e500e601a802d002609a400289cd0002266c09b89c312fa004c39a8321006e26c418c8747007201363c180e28073270c2f1897d00261cd4190803713620c64342874704462c1c2a88003124e24cc4968931074218d441c8a03106e26e44668a81009e25542728d290bfe148c124807701660fec4c98009028a017c21381c501fa124431485b7069100de34280cf153a2844694402d93a6004c000899b005a0dcc4c689b1000a1f4c0098269075e00044cd89cd063225f419187411386008c2f18033006a088c13789a70c7200e43c880b3019600dc3438673055e21444dc88950bfa0fec2758507136e10a43e48be0806f004c3a089c30bc600a458e88d9137221341b282af02fa0ffc02c402d93a6270c4e6803312fa00d400980011336008c08689a7019e088c134800506421e44187882d136e20e43e986510632004c1b98061009e2554201898d0a46092401687d6806b004c000899b139a001401b806d03f200d44d8856b16821f4c2888a9902c213bc6df8148806b004c000899b006e07e44e6806d12fa00d44e9873513861a141348321063200143e983f906e20e6c4c6804d165a269c029805d11b2238c4dc884d106e24b442280a71a520c943a7828b017e03442a089f680bb270c0098001133607e459689a7080201b418c8371131a0fe41cd87350d0a0c8411185ff0bca179c02e80bf01a227fc3f1806f124e0c943a78541110101be42680d506ca069c492405d8446100434285ff04be07442f84053938610044be82230026178c1d086391186133c08e404d80da07e43e9897d0166065c0698d290c1a20d441989a7141e27f420c8abf1bda09644db83f10a1600f4515846a806f25f401a89d300261cd413483210002266c00289c30446276c3e98927126624b40f9884d147e20dc4dc8d29006e26c415089a70832046c1d783b10d761e74344836509060a2c360809f02ba1f9c48140378166004c39a89c30d0a152433c84d10352269c2f18061009900d600980010712266a009c037006a0b5c092817312fa25340c8803702b200d400989c300a600d401b81b3006e00d400981590aa2270c33b875112622334497889b0e8e0f8c191805d136201bc03889a70226126c16681e90b7501c64d8832315020fdc02782690e760c342a886770ea224b44dc89330fea249c501883907c62c4c0a380b3014a03f4116852502d209242f186250c460d244f184270a360eb456e82fd03ae04a202ec1590e7600dc01a830d002615444e186770ea224c4466892f113624b44dc89271406213441c874704d226c4037805d134e044c24d82cd0dd21ac403883f90d4a0714560407187c60e6c1e4836500f6053c17e405d93620c340278a8100ba07140fd89ab079201c432481f680e3178c671821904ee092417386250c461a94213851b158101761868b1300ba06c2037c037006a0c3436f89c30c6e08dc0b480ff00bb08b40524053939a09a4002859506260e144c68053038a07ec4d581eb07de195c352857d00de18d46f68651134e0174334871309761194076405d8bc61cec2a8874f126624b449887f51372233437385f70bf20ffc10f833701b60172037c70f0e2a120416081830975014e2ca8385131a1cec1908313136215441fc839b079201ec025818f0c6a37b432885e3134e01bc33486710d0606d43f5882d11b21b9c02980b302920ccc28380fd136e10a40388c77049a083a029c3390432087c13b8a8d11ea062402982c4836b178c39d884d14061e541b2836302a205540a7828d14aa132c127882680df1cec3a7806f124e24b442689b906ca0d8c2fb85f902a2053c1ff83cf051906464a68035006e06440d9c385131906460ac8013138600d401b8191139a19dc617892d13721fb44938a03019e216410f82270432227c191873b0aa20c344d38c990c6a07240b485e3085617d20d8c3f907360f24025827701de051a0c8c5950626001417589a7009e19444da86950582139432b870e831f061c14082c107cd05ce01a80eb006d05a63248c9882b3274c01a8205006d04b62838c031bfa12340a483d7052a26aa026c04f0c9201340a440ff8c922c4c4d5830703ed03ce19481b90691039e04f853080ff013c3248a811626013664e83d703ed00d601a86948013002407388b4806b0564079807f006e004c4e18035139a0e044a6804d01fd047e1de88e9004d01360e986370cf6178c4e982690ffa154439d8329124e24cc4978d1f14061fd444d821d044a278c05a829f04721e3c40d814f0f7d00d601b80f301fe03cc4e18013006e178c03f894d02b2274c134859506320e0408f89b10aa2074c342873b0e9e24cc3fa80b5124e1e5449888cd125a26e43d7892f006a269c31c801f163a00c42fb821d07f61e5c0b4804d0d622d3409684690af104b64e189d30aa21a1439d874f124e074c49987f5016a) (ReplayFast.packedGroup 6 0x72018c02904d2000c009873513861d1c00f89a70dbe08dc000899b0cf6126c01c897d07021b0c1b680af124e24bc5ec898d05f2213401886b50652066201cc0030936004c39a89c30cf6088c159832112961ee4623871f0bca179c493892d1a520bc417c8a3f1372338430083ff080a24dc1df878f0a7a039a014c03713a6007c00180130002266c4e18269000a0e0c4be802904461f4c2b4800113361e0419086df03fe14441b985e10bb626342be8039067202cc5a84039905a28fc4384029803e269c001849b002609a401b86df046e270c33d897d04460c841c98055129a00a403b86010bf219ac1ff84050e321c7c2f3807f0072160c041853f177a110c13a89888107004c2c18003002a328c46288a9068a13d203fc0b3067220b441a88330e5a28fc466889b059626da03bc2690642004c4d386df046e236447188e1137228fc41b88cd12160ce405982cb0073004c000899b025a26da00ac01514b6328a01bc9c30006007c4d389b1006e004c39a86df046e212c01b89c30006007c4d389b100261cd403b803912f901de111810a806f274c009800113360e0c0098001133609a44d8801f134e000c4e1897d04460e2c19088e3106e0ce40678388803f00dc266808300261cd400189c3003e1f7c4998823124e28fc4268839086e00044cd867b04d201dc04a807f01720db44a6898d075e0ca41b28ba30186029c3968151136e040c0798cd305f2094c15c880d044a1e3a04ac0130e6a000c4e187df125a26e433d86b70bc618dc68f8d0517b217dc11282f9081901de134808300261cd400189c30fbe00044cd807700fe0db44c6841b088d01fe0418269000a00dc26680130e6a000c4e187df126620dc000899b12fa1f4c1908af900fd00de00f80831362004c39a89c30002266c1348095006e25f405080b9129a33ac22340b98c9207fc28a804f0c2a02ac00789e913d5028600987350006270c3ef8927147e178c68f8d0515a2060410e822505f20d4a01bc321006d025613489b10106004c39a800313861f7c0d48077088d020e4e980130002266c1c18083000a09a44e980130002266c00189c312fa02543c083730ad2263405083570a1e25340ff872d035e2a1c22240a1821e1f4c05980fa812b25f4134835704d225f404a80130642270c11184cd0002266c4a6872d00fe26dc0598339105a28fc6838d5e812b004c00189c307262de46ac84a1092e0bc446c8a03147e215c1a18c1a8107004c4e9800113360e0c4d8800504d2274c00f80130002266c00189c312fa088c19080cf067220b4419883913fa356432480830fa607fc28a804f06e62cb40d780ab131a03e407e8d451895020e00189c312fa007c1348321044626c40678339106627f46ac830f088d013617186a6803f004c000899b0702004c000899b003e07e400180290e6a270c3ef8933106e25f4134813706422be4596401f803e004c000899b00ba0e0402a401f809a007a03bc013125e226c49689b9124e28fc50180030e6a270c33d86b70bc618dc6718b9713c61bac37482f307b5007e4e180030cf6004c014873513620ea449689b912fa35640d489b7085e04dc324801e80bb25340f982a080ab000c09580128053004c000899b0712274a00fc4f1002600044cd8a6b0806013c22b4003939a02540018055016a02844d8801f0051014e2ac83ff0a8e1d3a014c783063237b439786591c1a00a402285c90da900a632c84ed082e0cf456c8752803f014c4e1805d012a269c2f180770c72007c0098003014226c405a87350d0a0154134836d131a0ca41d78083005226e444a8b1d0bee08741fd83ff041e0abc4db884d0232249c18540a1812a269c03b801300ba1cd44e1868503b6014a04ac0b5012a02844d8409580aa12c405a878300ee048c009805d0e6a270c34287470006014c2ab80950e9e14242cd8927063a28fc13482c3047a15f41b686b1083e263203bc0b5129a000c02a81ff017201dc4d840b980aa02ec4d38003070201740ff80130e6a270c34284010aae104449689b914261cbc06080b9136d0306708850b02861854088800e817718340228126817313046ce40b58d3e004a050c0550f0600cc00984b1047a049c022850f0a8a19845a085d7082607bc08c85aa813f0db418c87830962053411e81271ac60fe402286cd0bba07041f040778a2203a40a480e91bf901c61c789d280df1d04230403586520ebc1d880350f3901660fe83b080ab270c009805d00a6276c49987f5124e28fc4268059129a339c2a881d30002266c001826900aa0db44c683af016a120c06180a70316030403687970bc602843ca40558026270c02e805313b624c4466892d0fda24cc3fa8927147e24bc2a88059129a074c39a8685018a22940ed8415108e2f7c05c89470e3a0df438f805700aa12945c68893111e27fc3d6821d0512092a036c98d0652110202ec0130006274c0008383133501664e6826900a601644e980130aa21cd43a68927147e00044cd800300ba1cbc708806d136201fc1b6812d136e341c4c6406d8006004c000899b00b2274c02985510e6a1d344938a3f00ba017e0d4844680bb0c6400989c30d0a01744d880e906da263420d8871136e15f42838dc51c25017600989c3035233944db8061134e194402789b5156627a47088dea80b3004c000899b0006)))) (q (q (q (ReplayFast.packedGroup 6 0x27344c2820302d205e410089a71296249c4988a3f119a007c2a88ca3088d007e39689b71a0e046a009c0c3029e0472003c735040600a419886df1bda01ac4c28321007a007c10c801302f20c640d9809b01ae022c5838927126624c451f8837119a0ce4065806d000e15e429a84690e5a111c21887f117b60e6c358836b042a18ca003c5510e6a22142768007136d022e6f681f301160e940e381b50416021a045c72d136e160c0f981b301ae0c640bc80131bda036c4c2806b09da023c07781b508d6099c36281410e22243425d808b033503be0f980d706e2059c4c6819b075e21c403389410666285442180ee807b07fc3c1803d00261b2c288831903662bec06b8b2b072d00f60f485111bda05640c7804508f217842ed803d096e1be42cb843100f209843194007811e160c60080071971082e13385b8803f0c646f680db00d6007c13c828112a60964025800f00f2035c0b54203852e00a2000c2030001081e1228000840319b400041fd854600020fbcb0f000101ae035800083e308d400041ef84ca00020f4c3d900010786254800083bf0aec00041dd91a200020edcb270001075e243800083ab17cc00041d18c3a00020e7c3cd0001072611d8000838f37c400041c589b600020dfc52b000106e62278000836b0fcc00041b39bce000201dc03b0001000e001834c83632bb400041af83ba00020c8cafd0001063e5248000831712fc0004097812e00020c1c9f1000105f63d3800082f7221c0004179933a00020b9c9c9000105a6321800082c30cbc000415d91ee00020adc9190001056647c800082ab281c000415189fe00020a7c44b000105362978000829334fc000412d84560002095c20b000104a65658000824b374c000411d9b9a000208ccd950001044e5138000821f08cc000410d975e0002085cd17000103fe1dc800081f7366400040f384860002076c0031009039e00185ec81c7000c40140db94ca000206aca690001031e34980008187183c00040c18462000205cc64b000102d6001840e815f1a6400040a18d46000204ac41d0001023e3038000810f182400040838c16000203fc613000101de224800080a7193400040418d2e000201cc23f000100c63278000805325f400ec01d000203a43218a6513e2128c007401d803a000200fc0010c7e2a2200ec64314ca08fc320833d06b2023a009c5270001000e2f78001800a2614009869f0006081401c897d0642270c01485e3002601dc00e801f13a61cd45838927125a213451f89b90002269c31c86e700fe26341d7868907621e7443883650d7a054423b8053119d000601c897d00ee274c4e1801f00262c1c499883706ae249c51f884d12620c842a887350052178c51a8001003a000c21b807f131a0ebc34483b116ee1e74568836509061af40a887f70ff200c43da882919c21e64065817902f6010417f84990f7900a64c280130052004c03b801f160e249c51f807f131a341c223403980261a7c00182d6805f0d945af8d06803b133400e801f805e26c401c80130002266c001801f000606944be89c3002600044cd826900ee033c03f898d0106273405d81be8107004c1d78321138619dc640881b124e24cc4268a3f106e0ec4344837f006101fe001801300020e144cd40778006004c00080eb133501c61ab894c80c312f42ee40538d06014a02ac105065500c61b0815108ed00be01780310072004c34f804f0006004c4e181ff165a007c052805512e61492018c0b5005e1b7c01c82370a22000c00989c30062056c102883104d2269c4e9897d06421cd46408927125a213451f89b900c226341d783b11746206c1bf815102aa11dc5b280530bf2032c5de406180060e1201cc0130002000c01c899a805f004c34f8003139a01c43c180610a2207fc0b0802f04d2269c03f8077018e021a03fc9c30f06000c07582d7070a2634194802f12fa0c440ff83f90736004c28881610e6a178c31c807f136e10a404188d9124e1b9c04385390e9e19c43418095104e31dc47380fd111a050c107820901490256194824f049a06345f08ad4810f14445f240838852270c31c85e30652004c39a8003109a280c18a8845104e188426484c70cba093c12682d108ee35040658a4e80ff00bc3c1851103fe0584001831107f20e1400880130c061a84235807f010623cc5da811507c1020e0018013038216fc1f082e9060901fe0b08be4805f07fc017407789e6084a030c003007300144a682d71aad007600980011336000c00e82d712f9007614d8013007200044d8805f000606944be82690642152400987351386178c030801d0802339459d8a3517a619c4341892d098a26e43458b6c80c3270c2f180130e6a000c33b8637010e0ea200ec9a7009e000c0d2897d04d20c842a4899b061a004c4e189cd12aa19444da821103522cec0988765001e018449980ab106e00740f9405584b2149201cc01300530004014899a806f0d8449a879c8063000c07540298006007e10289d2803b033c19c40038006004c01487351386007c4d386df046e00044cd867b04d200741c0836d12962634493892d075e0ca44268a3f1372206c1b180a706fe1aec344815102aa13ec6a08c47054e363a00ec031005209a400280030026270c01b801f0dbe08dc000899b0cf625f43e98223064214443dc8d290166) (ReplayFast.packedGroup 6 0x26f2012c1790035007e00a878100da06bc00f8646803704dc1c1801593a6001c00d8015004a07fc02d81d1009a0b5c1b6856d136210d42ab8035139a19fc4c689b70e7613043a7892d0fda14545968b3700a50136012805b03a2069402b804c80b7009402d81790049016e0088007003607fc28a8015000300c4000405380622bda026c00700362734021803500a610d2000c04f165a000402f40358036145400a860d096202e459782470a6615ea012c015006a04dc4d8894d018a009402689b70982155c1b682d7131a19fc68c404d809a15b2012c0070036013434889cd00a610d400d8127008a0092026c137009a0b5c02bc00704d20db41a7898c809b04dc00d804d1399014e05c84b10a12166c18e8717008a03dc0e3404d800e062c08c823d05ce1aaa012c01b096200943488015056a049c0858a7f015e01a42ee80c90d7d00d602681368037274c00d8015006a26dc02b81d1136213042a8836d131a1cec0e889b1006200e40c1812d0cd2014c6ce405792fa09a40bc803103920c844d8830f1b5e08643f68c99125a0c643fe89cc806b274c00d8035002a006c0bc89b112fa033c018840304d20864190833913e624b4583856c806b143402781e30075006e4e9813700360054018803906da01344a689b1136e263439d8d2f0cd2020a00dc9d30e62016c00d84f1002a10dc1b6894d130a26c44c6873b018a074c2a8897914e629340e68721124e24cc4638939109a1fd416b8847082a2f342378057006a164405a405b8036013601c809680371cc43e94015803600544e9804d0d2215b428a81f9000a2cb42228197021101360e4800704d202ec4e6802f869e046a014ccf3000d009603b812680370e0400a89d312fa00940028985005207cc01789cd06e2263401e8007145224b439d84c106d217ac57187ed0a922b1c00d8931119a249c454892b01ca01344ff82f905e21ea201ec04f006226dc535803c809b001c514892d0e7613041b485eb15c61fb42a48ac7003624bc44d867f12560134375829f13fe1ae43d4404d800e1cec514892f113624b43f689331046249c454867f0a9213045638ae306d22bc400d85e90c32185c15c8b1100b61bba01ec0ab0366100a017c007009e00c418c8063193206a40d98a6b015500a6091805d136100960e48014804700c41284015870204da007c1ab1649001e6b18695002a001c34f800f0f0201b40118025021a00a2012c023134e005434f800f040a0e241c1897d000e26c4067898506421f4c01989cd0f0214842af827106e61d5c4db898d0cd213041398025105a227419c84d904320fec0ad4025875e2134017806e8047005434f800f07061f4c1c481ff00d5003e007869f002a05a401c803d0186009424282d70a0a198c043802302fe2532011c00f0d3e0db44c681690072030c1c08007136226cc4e9400f92fa274c39a869f130a001c4d8804d001e022c4c687d3004625e4508807080470ebc1908735004619fc4608aab1036249c499852d034e20e44268a3f106e0ec4053837f09860ce411083dd0146060466980e3102a0362045c97d0e6a1a7c3e983850cfe1d2c499883706e201c60b489850642001c4d88015019e21b419c89b70432142c038848d01fe044a038c16907ae0a040ae804b12b1003e34f80150fa607fc035800e809b05a44be869f002a273402183190362075c045804d011e01c43e983f9008e05ec396856108620d7c1f080730b2e058c03385db0336034c09e8ab2811f05a400a8043139a0c640eb846b038e1812038c98512fa00544e6808b009a05a4038804706e1022e4e68015130a02ec0384087807207d2036c0a1148901ae003817d0a2a013c596805f815603e2012c03902d2030c003809f0632044c0128150809b05a4003878301e5011e3c1831903ae2bec0bd8192804705a4003830d039e04c4089400f83f2145402780ab008e003c0608810802b1a54026869f070601ac4c68741130a0ebc00389b100be269c026869f00462734036854b002a111a036c69f07120132017c3b1014e0a2c017405f80be26144be8321000e26c421b806b131a111c3a083af0982341c4a08939127e215444688b10762029c70d828b085a21bc073406b809a0dcc34f405f838a0136026869480a70fec061404d93a6001c02f89b0807b00e40b0402f81da2202014c169029100764a481eb022a16840b681c2800f358c34a8029000e007401785690a2204ac01e897d00a62ccc34f878103de09c4218806c805f1a544c2802f000e1a7c0868389007a25f402989cd0642269c0358169010e04743968655136e0dcc2c1898d0e820ebc6838015128224fc2a78855119a387c049402f930a1cb40b480db007a10c4234800712fa014c1908029005e0964060894f009a085a017c9b708d21194052800f02d616a4582814b02de26343a083af005d02262ba86c680db05a4234800f0322096406086a705ba09e2035c1c5000d014e2d681fc800f1a546b18006807b05e4014cd630405007e063846a8027014c4e640078d3e274c1018007130a273400f851103fe05a4100894b124e28fc00980290d621e744c6803d018206cc05288b9072202240f880790da211aa01ec16902c2030c33080950a0900a60bc816901b6079c00780a50112096a009c1cf02d20c34009827907220964052401f800e)) (q (ReplayFast.packedGroup 6 0x19fc0058927125a291c24f8495147e1fb41788ad10ebe0edc0f287c3117e00744d880cf10da2e9a00ec0070e6a34544938a3f15a22eac1db86b70ebe24cc3fa892d0642144400e85390ace15742358655174214a42968895030a17ac0658c928033006c4c2820513a60c8400c89b10aae2cec4938a3f070a00a44c64019800e073c186820513a61cd435b8511070a26341d7879d128224e4421885514120ec4629894b1b9636941418669025611e41628209021e0634032824f0faa04d2008c003026e006c4e680190021006e00389850712274c00d802f01d5006e003801b03fe000402189cd0022004c18c8afb02f6075c0c384210096019c01680d3032e04f406085db04f20704193402d800e0c6457d81870096075c1b881ff005a06cc019819b008a15840db81dd08d61b242e483e1037a050a019c1bb02ce01e40e382e915e500b603f8279008a071c172819b02c60f82008c0111399006e003838913a607fc00089a70a22006c54c856b027e00b431d801d01d500b60ff8043139a176c2d581c1143d00ae2888a990ad60652013c1ff0d22004c4e68b1f00470c6434883c9096e077438a804504d50046003831300ee1e0c008401f8f0209c40f7401d800e1adc39a867f0016252c24889270bb228fc5cc40198066004c023401183fe004c0e780110e1e00641fc401b8ad61b1a00cc1db026500561d68036801b001c214863b12c229da004c0cb003d000e0038269004600342b7838912fa006c1b9898d0646081400a8001134e18ec01684f10852000c2668daf0a2e228c3f68a0f016e226c46483c9004e00d2001c00706e626341028001134e18ec214811f04d200141c48123093626c400488c51192232c454887711362c4461f8d65144a00640018681053e0072004c007040a18ec214811f0ade048c24d86df000200944888a25004e00d41cd83cb07920f5c02581fb001200dc01585b118be11b425c8069013100de083878c806b001c31d849b1222289408f80350d621a942be85b1184614fc2a781cb14a900d6003891110a623b408f86210c4e1ba438c83430d02024a016c00d01bd00ae29f854f14a9009e14f89bf17510096003863b0852047c24d887b116230fc6b28b110032000c2a789e11752072c01f87b30f6e1eb45e582f1050a1ae4512824f05aa244a011c015003600044d3897d001a274c0118027004a1ff2013c02313a600044d38385131a2c24012c927125a24bc4988a0310ee1fb444d88cd000e1544091849b0c7616ec2d88ba90396037c6d78429187e35942bf80270032000c01f867d0f660b343d64023800e274c075867f0002269c24d863b07c609a41b8898d11821cec493893100162b7445488cd0d721acc17c80070246068c6ed853d0a9a26dc52a8c5f0852041c27c401f84420d8200ec03f0f661edc3d6810709a9006e00a8011002a00344e68017800e165400080130632005c1e386571355005e00385950002004c18c83f9078e186c099401582720036006801712fa005400e8011000e00044d38205003627ec427882f13ca126c35b898506420e24067854b06720dbc26e84d715de2e54110821b07fa1c7c52e805913fe27dc2c387e30cde00b40af82ab0311006e003863b118e242449c801a803b021400ac017002a04da00dc0070d6e0bcc24d8c490de22894340866f05f2306c52a89370342308a00ac0110029005e003800113a6269c39a80170d6e18ec24d800b000a2614003873501d60a946368b06802f00344e9897d002e00140038549167624cc41b8001134e273414d892d0fda24ac49888cd124e28fc501884d0e6a261400983190036033c08b81cd15ca361c10c822104361c7c1fe827913ee092435e86290876188a00dc3210246251c1f1810106e226341d780a706ca130c1ee82210671005e0068137002213340038001139a004c18c81cf029a01dc13c802b07e90036002800d0fa625f40038001002a1adc4d389b1130a18ec6aa849b040a0c844db808906e626341d7874100521e844a0893d0d0219bc42a889b03320be43784015800e00044e680130efe01040fb83190e2e11fc1e2400d9362001c000800d002a1adc4e989a7130a1cd4583849b0c76249c0058a3f054a2b4200ac007001a1f4c00089cd00260c644e98985160e249c51f8015072e263403b81cf037e1e741e28a30802b261400089a713a6006c4db8507002a06cc45c811111e228bc47985350b4d005600389cd0632004c0ed828104f2012c47a8017002a05cc2bc853506d5006e0038b07124e22a421487f1068a1b6200ac5070916139c03e811d003a01e2006c007001a03ac1b8898d13a60d3c4c2400d800e1f4c00089cd00260c644e9898506e2263400685390ae60e9446d83c5038e249c3888a3f0f89003600386c70d59002e33f8bd8800300541c1801b0022001c00d800b03fe145400f801500020e22005c0150706006c008800712fa008c01a802513621b7c00a856f130a0c8400d8031009e0e242b689b7061e086464c8d7304fa0f5c18383c904c607ac006800b010603e448d84fd0d49008e003897d006a261401289b1002a008c4db83b50711008e003801b009e00c401a86b7130a00944d884f10a1a100c01e8219036607cc4d581eb0222033c1838023028a00dc0c388f5015a0a7201ac01b139a001c05c80150082) (ReplayFast.packedGroup 5 0xc004800106320f1c0a88039067a04ec2ea83f8803300242b6400f800600240008595129a27344d38d210cfe0b5a005c5950006000401c8013063205440058c8b07f1002e1f780228013000c1c189d30006002400c805703490026003800d0e6a000c000800906da26344d38985065200a431d8941127224f442a8a0911360ec46d282d70cfe0a2c12b8198801300240018001139a1e0c01c801303b6046418c815102ca014401081548013001c005800f001a15440048019800600e400080131afe044c008c0e902a9003e003800b001a15440088009801e315c33f80088023003400589cd001e26144a6800703a6154439a8003000210cc01c836d00260464124898d011a0ebc63a857d0022334c07e850103aa147a008c1d30e6a15441d78c75065220ec420883d109e233449d83b10d122b24114400f85ae000a006c3810005002e00089a6801324bc44d8c48800700140038137001625f400089a7000626141908011004e18ec00c801b1362033c00e89b70852130400f89d306e6263408f800d105a227419c8009166a11d410d85430f322a344fb88bf020a003c3e088aa801b001c214863b023e130406786911152280c0068b2507ca1ac435c8107068e15f435282930c4a0f2445385eb00f620dc0048054803f001c26084290cfe155c4d1827315c22fec45587370e7202c4592401d801615b200dc0070002009c36f81ff0d2215b428882070092051c055812109690066008820513a600644d880cf0aae15b44db8b350fda24b41c28979131900662b681ff0d220124186825c8023001c4c2832103fe1a4400089a70712274c01386df0c7603ac33f8011136215b44db84290982081c1b8898d0e76047c00c8ae10a82154c3cc88bf001e22cc45588af106e210c4fd888d1132226c1b084d904322bd408287c102ae006c124824f0c3e09dc52a82ed152d006e0038691069208341cd86b101ea2712007c00f183d006600384c10852048c05980d1017e050407e8b251a6622ac45785eb141221e43c5874f0f66134c703401183fe0004015400b800a001c00183e30002269c09b81ff130a25f400d80110032002c4e9878100da1adc36f8373131a1d041d7801d1362033c016801f097a12d42be8767127200bc2f089fb08be26da017c78106e601b40ff827108d6166c4e283e105d20b840f0401f862e007c097402d800e033c1d787410c761adc190850b136e10a4260809d023e1624016882d113a00241b0847504360abc4fb8a8d10a20414054402d9406003200fc07500e60f8200ec78100da07fc0008511003e15a402484bd0bc1002e003897d0c761adc09187351a2a))) (q (q (ReplayFast.packedGroup 4 0x138c0074033969e0022017c03b001100b626f80088057060c004402983da0022013c5150011001e47a8006804b0adc00740239afe0022010c00d0225007670880088037035400440198a96003a00bc04f00110056000831e80231374007c9b1001b002c0088008801700040cf4009800200141ad40038d3e0006002800700060004004800b034a00340ff8381134e26141b6801b131a0ca439d800f139a18ec33f856d136e10a408f80151362155c260874f003e36744938ab5019a02f41fe884d062a127c04985eb0b15005600180110015003e005800d00121b7c013400d930a006c003800300160694091800900020e044d3836d0aa2263439d8019136e10a400a800d139a126c33f87fd0c76292c496892f1262047c2bf8877113623340408024801b002400586df002d002e4c2801b0002002c4e6894d001a00240078691000600e41b682d7131a19fc39d8019136e040c69789b1067a00741cd83c907da0fbc32d807b00420924148827709c202442ee4021865205d41a4401d800600e419e865901e203740048691003a1a94231859d07ae0fe453f85c5053207c4235401d800e000c01c832d03be095453f891b07f209b4041400b8012003c36f800a801f003c00dc1530005003e0018001001a003c16b894d134e35844e68013000e) (ReplayFast.packedGroup 3 0x6e409680150a0a00242598469077600ec2ec4001800a000401b800b002e0bdc00f801903b22614003898d073a00941f589a710ba00e401889fb018605541fd80b30021001e01b80010016005c17b801f03b20de40aa89d301661ff4499893110ca1fd446683eb121e00d41cd814b134e0dac003801a802f0014009c00b006e273400f801301f600fa009c00b0006273401e80390026008c00e81290042071c00d8017074e001c0b6819c803f007c005403d82aa002a01bc0370015007e01e8154801f007c007400d801a34f2004c1ad00110006000899a807f00040bb403d81c2002201dc00d0af500de0d28008806b)) (q (ReplayFast.packedGroup 2 0x4c36f801f000e00fc004845d00da00e43ab8409024a00340aa4009801600dc001800108ba00ac018801b005e04b416c8015021a118c0164007801600dc0008003003e004c4c2837902aa274c0598007134e003c06f4007801600dc0018001007200ac0aa801d00fa00cc1bc801f00261b7c018802f004e) (ReplayFast.packedGroup 1 0x1400580370006000400f80130dbe00ac003803f08ba01b4004800d021a1d54231853702e201cc0148060801b00dc00580010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h84 h92 h94 h122 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3477,(R u1 Z5 1),(R u1 Z5 1)⟩,Z804,Z1726,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z340 7),Z3665,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1934 101),Z2769⟩,⟨⟨Z500,Z3823,Z500,Z500⟩,(R Z1205 u20 20),(R Z2218 u105 105),Z2897⟩,⟨⟨(R Z673 u30 30),Z4042,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u94 Z1538 94),Z2385,Z3306⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R u65 Z63 65),(R u65 Z63 65)⟩,Z881,(R Z1760 u97 97),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z396 1),Z3710,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1073 u69 69),Z2031,Z2795⟩,⟨⟨(R Z545 u67 67),Z3861,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u57 Z1239 57),Z2276,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z713 7),Z4108,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1557,Z2421,Z3331⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z3578,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,(R u84 Z906 84),(R Z1842 u44 44),Z2676⟩,⟨⟨Z451,Z3756,Z451,Z451⟩,(R u94 Z1120 94),(R u57 Z2067 57),(R Z2829 u39 39)⟩,⟨⟨(R Z593 u92 92),Z3886,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u28 Z1342 28),Z2335,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z751 71),Z4154,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1583,Z2465,Z3385⟩⟩,⟨⟨⟨Z285,Z3617,Z285,Z285⟩,Z956,(R u37 Z1885 37),(R u101 Z2729 101)⟩,⟨⟨Z478,Z3782,Z478,Z478⟩,(R u71 Z1169 71),Z2156,Z2862⟩,⟨⟨Z626,Z4000,Z626,Z626⟩,Z1461,Z2359,(R (R Z3233 u59 59) u64 64)⟩,⟨Z779,Z1605,Z2487,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,Z1730,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z360,Z3674,Z360,Z360⟩,Z1030,(R u101 Z1939 101),Z2773⟩,⟨⟨(R Z514 u3 3),Z3827,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u84 Z1215 84),Z2254,Z2901⟩,⟨⟨(R Z677 u30 30),Z4050,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u94 Z1542 94),Z2394,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z885 u20 20),Z1773,(R Z2620 u59 59)⟩,⟨⟨Z410,Z3716,Z410,Z410⟩,Z1080,Z2048,Z2801⟩,⟨⟨(R u28 Z554 28),Z3874,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u57 Z1248 57),(R u37 Z2287 37),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u7 Z722 7),Z4112,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1563,(R Z2433 u103 103),Z3336⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3585,(R u84 Z183 84),(R u84 Z183 84)⟩,Z917,Z1858,(R u84 Z2683 84)⟩,⟨⟨Z456,Z3760,Z456,Z456⟩,(R u7 Z1135 7),(R u57 Z2080 57),Z2836⟩,⟨⟨(R Z598 u92 92),Z3945,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1367 u59 59),Z2341,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z761,(R (R Z4159 u60 60) u124 124),Z761,Z761⟩,Z1588,Z2472,Z3393⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3632,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1000 84),(R u101 Z1901 101),Z2753⟩,⟨⟨Z482,Z3787,Z482,Z482⟩,(R u71 Z1175 71),(R (R Z2166 u105 105) u122 122),(R Z2880 u64 64)⟩,⟨⟨Z637,Z4008,Z637,Z637⟩,(R u94 Z1475 94),Z2367,(R u123 Z3255 123)⟩,⟨Z787,(R u28 Z1623 28),(R u57 Z2499 57),Z3449⟩⟩⟩,⟨⟨⟨⟨Z35,Z3503,Z35,Z35⟩,(R u65 Z840 65),(R Z1737 u33 33),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z367 71),Z3690,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1049 u5 5),Z2011,Z2783⟩,⟨⟨Z523,Z3831,Z523,Z523⟩,(R u84 Z1221 84),Z2262,Z2908⟩,⟨⟨(R u94 Z694 94),Z4067,(R u94 Z694 94),(R u94 Z694 94)⟩,(R u94 Z1547 94),(R Z2408 u39 39),Z3320⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z894 84),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u123 Z2640 123)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3722,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1092,Z2054,Z2806⟩,⟨⟨Z574,Z3878,Z574,Z574⟩,Z1288,Z2299,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u71 Z733 71),(R (R Z4137 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1568,(R (R Z2456 u44 44) u64 64),Z3341⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3593,(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R Z938 u3 3) u20 20),Z1865,(R u84 Z2692 84)⟩,⟨⟨Z460,Z3764,Z460,Z460⟩,(R u7 Z1145 7),Z2126,Z2845⟩,⟨⟨Z605,Z3963,Z605,Z605⟩,(R u123 Z1387 123),Z2345,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z770,Z4164,Z770,Z770⟩,Z1594,Z2476,Z3422⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3651,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u84 Z1008 84),(R u37 Z1907 37),Z2758⟩,⟨⟨Z486,Z3801,Z486,Z486⟩,Z1186,Z2170,(R Z2884 u64 64)⟩,⟨⟨(R Z646 u69 69),(R (R Z4014 u60 60) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u94 Z1529 94),Z2372,Z3292⟩,⟨Z795,(R u94 Z1636 94),Z2544,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3524,(R u1 Z39 1),(R u1 Z39 1)⟩,Z864,Z1753,Z2597⟩,⟨⟨Z386,Z3703,Z386,Z386⟩,Z1062,Z2026,Z2791⟩,⟨⟨Z531,Z3837,Z531,Z531⟩,(R u84 Z1226 84),(R Z2272 u124 124),(R u57 Z2923 57)⟩,⟨⟨(R u94 Z698 94),Z4075,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u94 Z1552 94),Z2414,Z3324⟩⟩,⟨⟨⟨Z154,Z3572,Z154,Z154⟩,(R u84 Z902 84),Z1819,Z2650⟩,⟨⟨Z444,Z3750,Z444,Z444⟩,(R Z1102 u30 30),(R Z2058 u103 103),Z2813⟩,⟨⟨Z581,Z3882,Z581,Z581⟩,(R (R Z1313 u30 30) u58 58),Z2329,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z742 71),Z4147,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1579,(R (R Z2460 u44 44) u64 64),Z3372⟩⟩,⟨⟨⟨Z267,Z3613,Z267,Z267⟩,(R u84 Z947 84),Z1869,(R u37 Z2710 37)⟩,⟨⟨Z472,Z3775,Z472,Z472⟩,(R u71 Z1161 71),(R (R Z2141 u44 44) u58 58),(R Z2855 u103 103)⟩,⟨⟨Z618,Z3975,Z618,Z618⟩,(R u28 Z1400 28),Z2349,Z3211⟩,⟨Z774,Z1600,Z2483,Z3430⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3656,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1913 37),Z2765⟩,⟨⟨Z491,Z3809,Z491,Z491⟩,Z1198,(R (R Z2195 u44 44) u59 59),Z2888⟩,⟨⟨Z653,Z4025,Z653,Z653⟩,(R u94 Z1533 94),Z2379,Z3299⟩,⟨Z800,(R Z1657 u92 92),(R Z2563 u58 58),Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3479,(R u1 Z6 1),(R u1 Z6 1)⟩,Z805,Z1727,Z2580⟩,⟨⟨(R u7 Z341 7),Z3666,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1023,(R u101 Z1936 101),Z2770⟩,⟨⟨Z503,Z3824,Z503,Z503⟩,(R u84 Z1209 84),Z2250,Z2898⟩,⟨⟨Z674,Z4044,Z674,Z674⟩,(R u94 Z1539 94),Z2388,Z3310⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3534,(R u65 Z64 65),(R u65 Z64 65)⟩,Z882,(R Z1761 u97 97),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z398 1),Z3712,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1074 u69 69),(R Z2033 u39 39),Z2796⟩,⟨⟨Z546,Z3866,Z546,Z546⟩,(R u57 Z1242 57),(R u37 Z2278 37),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z714 7),Z4109,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1559,Z2424,Z3333⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3579,(R u84 Z179 84),(R u84 Z179 84)⟩,Z909,(R Z1843 u44 44),(R u84 Z2677 84)⟩,⟨⟨Z452,Z3757,Z452,Z452⟩,(R u94 Z1122 94),(R u57 Z2070 57),(R Z2832 u39 39)⟩,⟨⟨(R Z595 u92 92),Z3939,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u28 Z1346 28),Z2336,(R u57 Z3123 57)⟩,⟨⟨Z754,(R (R Z4155 u60 60) u124 124),Z754,Z754⟩,Z1584,Z2466,Z3386⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3618,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z969 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2736 101)⟩,⟨⟨Z479,Z3783,Z479,Z479⟩,(R u71 Z1171 71),Z2158,Z2865⟩,⟨⟨Z629,Z4001,Z629,Z629⟩,(R Z1469 u30 30),Z2361,(R (R Z3234 u59 59) u64 64)⟩,⟨Z780,Z1606,(R u57 Z2490 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),Z1732,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z364 71),Z3675,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1032,(R u101 Z1940 101),Z2776⟩,⟨⟨(R Z515 u3 3),Z3828,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1217,Z2256,Z2905⟩,⟨⟨(R Z678 u30 30),Z4061,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u94 Z1543 94),Z2401,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z887 u20 20),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u123 Z2637 123)⟩,⟨⟨(R u65 Z415 65),Z3718,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1082,Z2049,Z2803⟩,⟨⟨(R u28 Z558 28),Z3875,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u57 Z1251 57),(R u37 Z2290 37),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u7 Z723 7),Z4133,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1564,(R Z2434 u103 103),Z3337⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3586,(R u84 Z184 84),(R u84 Z184 84)⟩,Z928,Z1859,Z2685⟩,⟨⟨Z457,Z3761,Z457,Z457⟩,(R u7 Z1137 7),(R Z2086 u33 33),Z2837⟩,⟨⟨Z599,Z3951,Z599,Z599⟩,Z1384,Z2342,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z762,Z4160,Z762,Z762⟩,Z1589,Z2473,Z3397⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3635,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1002 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2754⟩,⟨⟨Z483,Z3789,Z483,Z483⟩,Z1177,(R (R Z2167 u105 105) u122 122),(R Z2881 u64 64)⟩,⟨⟨Z638,Z4010,Z638,Z638⟩,(R (R Z1499 u89 89) u125 125),Z2368,(R u123 Z3256 123)⟩,⟨Z790,(R (R Z1630 u30 30) u64 64),(R u57 Z2503 57),Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z843 65),Z1749,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z368 71),Z3691,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1050,Z2022,Z2784⟩,⟨⟨Z525,Z3832,Z525,Z525⟩,Z1223,Z2264,Z2909⟩,⟨⟨(R u94 Z695 94),Z4070,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u94 Z1548 94),Z2409,Z3321⟩⟩,⟨⟨⟨Z87,Z3568,Z87,Z87⟩,Z897,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2643 u113 113)⟩,⟨⟨Z440,Z3724,Z440,Z440⟩,(R Z1097 u30 30),Z2055,Z2807⟩,⟨⟨Z576,Z3879,Z576,Z576⟩,(R u28 Z1290 28),(R u101 Z2304 101),(R (R u123 Z3050 123) u124 124)⟩,⟨⟨(R u71 Z736 71),Z4138,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1569,(R Z2457 u44 44),Z3351⟩⟩,⟨⟨⟨Z247,Z3595,Z247,Z247⟩,(R (R Z940 u3 3) u20 20),Z1866,(R Z2694 u124 124)⟩,⟨⟨Z467,Z3769,Z467,Z467⟩,(R u7 Z1149 7),Z2135,Z2847⟩,⟨⟨Z606,Z3964,Z606,Z606⟩,(R (R Z1388 u89 89) u92 92),Z2346,(R u94 Z3200 94)⟩,⟨⟨Z771,(R (R Z4165 u60 60) u124 124),Z771,Z771⟩,Z1595,Z2477,Z3424⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3652,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1012 84),(R u37 Z1908 37),Z2760⟩,⟨⟨Z487,Z3803,Z487,Z487⟩,Z1191,(R (R Z2191 u44 44) u59 59),(R Z2885 u64 64)⟩,⟨⟨(R Z647 u69 69),Z4017,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1530 94),Z2373,Z3293⟩,⟨Z796,Z1641,Z2548,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3527,(R u1 Z44 1),(R u1 Z44 1)⟩,Z869,Z1754,Z2600⟩,⟨⟨Z387,Z3706,Z387,Z387⟩,Z1067,Z2028,Z2792⟩,⟨⟨Z538,Z3840,Z538,Z538⟩,(R u84 Z1227 84),(R Z2273 u124 124),(R u57 Z2924 57)⟩,⟨⟨Z700,(R (R Z4076 u60 60) u124 124),Z700,Z700⟩,Z1553,Z2415,Z3325⟩⟩,⟨⟨⟨Z156,Z3574,Z156,Z156⟩,(R u84 Z903 84),Z1821,Z2653⟩,⟨⟨Z446,Z3752,Z446,Z446⟩,(R u94 Z1104 94),(R Z2059 u103 103),Z2815⟩,⟨⟨Z583,Z3883,Z583,Z583⟩,(R u94 Z1331 94),Z2330,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z745 71),(R (R Z4150 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1580,(R (R Z2461 u44 44) u64 64),Z3375⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3614,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z948 84),Z1870,(R u37 Z2712 37)⟩,⟨⟨Z473,Z3776,Z473,Z473⟩,(R u71 Z1163 71),(R Z2142 u58 58),(R Z2856 u103 103)⟩,⟨⟨(R Z620 u5 5),Z3976,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u28 Z1406 28),Z2353,Z3225⟩,⟨Z775,Z1601,Z2484,Z3432⟩⟩,⟨⟨⟨Z334,Z3658,Z334,Z334⟩,(R u84 Z1019 84),Z1931,Z2766⟩,⟨⟨Z492,Z3816,Z492,Z492⟩,Z1202,(R Z2196 u59 59),Z2889⟩,⟨⟨Z657,Z4030,Z657,Z657⟩,(R u94 Z1535 94),Z2380,Z3300⟩,⟨Z801,Z1712,Z2564,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3483,(R u1 Z15 1),(R u1 Z15 1)⟩,Z806,Z1728,Z2583⟩,⟨⟨(R u7 Z343 7),Z3668,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1025,(R u101 Z1937 101),Z2771⟩,⟨⟨Z509,Z3825,Z509,Z509⟩,Z1212,Z2251,Z2899⟩,⟨⟨(R Z675 u30 30),(R (R Z4047 u60 60) u124 124),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u94 Z1540 94),Z2389,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3543,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,(R Z1763 u97 97),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z401 1),Z3713,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1076,(R Z2034 u39 39),Z2797⟩,⟨⟨(R u28 Z549 28),Z3868,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u57 Z1244 57),(R u37 Z2281 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z716 7),Z4110,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1560,(R Z2430 u103 103),Z3334⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3581,(R u84 Z181 84),(R u84 Z181 84)⟩,Z910,Z1851,Z2679⟩,⟨⟨Z453,Z3758,Z453,Z453⟩,Z1125,(R u57 Z2074 57),Z2833⟩,⟨⟨(R Z596 u92 92),Z3941,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u28 Z1347 28),Z2339,(R u57 Z3124 57)⟩,⟨⟨Z758,Z4156,Z758,Z758⟩,Z1585,Z2468,Z3388⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3619,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z997 84),(R u101 Z1891 101),(R u101 Z2742 101)⟩,⟨⟨Z480,Z3784,Z480,Z480⟩,(R u71 Z1172 71),Z2161,Z2869⟩,⟨⟨Z631,Z4002,Z631,Z631⟩,(R Z1470 u30 30),Z2362,(R (R Z3236 u59 59) u64 64)⟩,⟨Z783,(R u28 Z1611 28),(R u57 Z2493 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z828 1),(R Z1734 u33 33),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z365 71),Z3677,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1038,(R u101 Z1941 101),Z2780⟩,⟨⟨Z520,Z3829,Z520,Z520⟩,(R u84 Z1219 84),Z2258,Z2906⟩,⟨⟨(R u94 Z681 94),(R (R Z4062 u60 60) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,(R u94 Z1544 94),(R Z2404 u39 39),Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z891 84),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u123 Z2638 123)⟩,⟨⟨(R u65 Z418 65),Z3719,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1083,Z2051,Z2804⟩,⟨⟨(R Z568 u44 44),Z3876,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u57 Z1253 57),(R u37 Z2291 37),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u7 Z725 7),Z4134,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1565,Z2435,Z3338⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3589,(R u84 Z186 84),(R u84 Z186 84)⟩,Z932,Z1860,(R u84 Z2686 84)⟩,⟨⟨Z458,Z3762,Z458,Z458⟩,(R u7 Z1139 7),Z2117,Z2839⟩,⟨⟨Z600,(R (R Z3957 u60 60) u124 124),Z600,Z600⟩,(R u123 Z1385 123),Z2343,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z764,(R (R Z4162 u60 60) u124 124),Z764,Z764⟩,Z1590,Z2474,Z3403⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3645,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1003 84),Z1905,Z2755⟩,⟨⟨Z484,Z3791,Z484,Z484⟩,Z1182,(R (R Z2168 u105 105) u122 122),Z2882⟩,⟨⟨Z641,Z4011,Z641,Z641⟩,(R u94 Z1527 94),Z2369,Z3257⟩,⟨Z791,(R u94 Z1634 94),(R Z2511 u33 33),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z849 65),Z1750,Z2594⟩,⟨⟨(R u71 Z369 71),Z3699,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1054,Z2023,Z2786⟩,⟨⟨Z526,Z3833,Z526,Z526⟩,Z1224,Z2267,Z2910⟩,⟨⟨Z696,Z4073,Z696,Z696⟩,(R u94 Z1550 94),Z2411,Z3322⟩⟩,⟨⟨⟨Z141,Z3569,Z141,Z141⟩,Z899,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2647⟩,⟨⟨Z441,Z3733,Z441,Z441⟩,(R Z1098 u30 30),Z2056,Z2808⟩,⟨⟨Z577,Z3880,Z577,Z577⟩,(R u28 Z1291 28),(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z739 71),Z4142,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1571,(R (R Z2458 u44 44) u64 64),Z3352⟩⟩,⟨⟨⟨Z261,Z3596,Z261,Z261⟩,(R u84 Z944 84),Z1867,Z2700⟩,⟨⟨Z469,Z3773,Z469,Z469⟩,Z1151,(R (R Z2138 u44 44) u58 58),Z2850⟩,⟨⟨Z609,Z3965,Z609,Z609⟩,(R u28 Z1395 28),Z2347,(R u94 Z3204 94)⟩,⟨⟨Z772,(R (R Z4166 u60 60) u124 124),Z772,Z772⟩,Z1597,Z2479,Z3425⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3653,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1015 84),(R u37 Z1910 37),Z2762⟩,⟨⟨Z488,Z3805,Z488,Z488⟩,Z1196,(R (R Z2193 u44 44) u59 59),Z2886⟩,⟨⟨(R Z649 u69 69),Z4019,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1531 94),Z2374,Z3294⟩,⟨Z797,(R u94 Z1646 94),Z2560,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3528,(R u1 Z45 1),(R u1 Z45 1)⟩,Z871,Z1755,Z2606⟩,⟨⟨(R u1 Z389 1),Z3707,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1070 u69 69),Z2029,Z2793⟩,⟨⟨(R Z541 u67 67),Z3841,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1228,(R Z2274 u124 124),(R u57 Z2925 57)⟩,⟨⟨Z705,Z4077,Z705,Z705⟩,Z1554,Z2418,Z3327⟩⟩,⟨⟨⟨Z159,Z3575,Z159,Z159⟩,(R u84 Z904 84),Z1830,Z2659⟩,⟨⟨Z447,Z3753,Z447,Z447⟩,(R u94 Z1117 94),(R Z2060 u103 103),Z2817⟩,⟨⟨Z587,Z3884,Z587,Z587⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2332,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z748 71),Z4151,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1581,Z2462,Z3382⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3615,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z950 84),(R u37 Z1875 37),(R u37 Z2716 37)⟩,⟨⟨Z476,Z3778,Z476,Z476⟩,(R u71 Z1165 71),(R (R Z2143 u44 44) u58 58),(R Z2858 u103 103)⟩,⟨⟨(R Z621 u5 5),(R (R Z3977 u60 60) u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R u28 (R Z1418 u20 20) 28) u60 60),Z2356,Z3231⟩,⟨Z777,Z1602,Z2485,Z3437⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3661,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1932 101),Z2767⟩,⟨⟨Z493,Z3820,Z493,Z493⟩,(R Z1203 u20 20),Z2203,Z2895⟩,⟨⟨Z659,(R (R Z4031 u60 60) u124 124),Z659,Z659⟩,(R u94 Z1536 94),Z2382,Z3304⟩,⟨Z802,Z1723,(R Z2565 u58 58),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3488,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z808,Z1729,Z2586⟩,⟨⟨(R u7 Z344 7),Z3670,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1028,(R u101 Z1938 101),Z2772⟩,⟨⟨Z512,Z3826,Z512,Z512⟩,(R u84 Z1213 84),Z2253,Z2900⟩,⟨⟨(R Z676 u30 30),Z4048,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u94 Z1541 94),Z2392,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,(R u65 Z66 65),(R u65 Z66 65)⟩,Z884,Z1765,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z404 1),Z3715,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1077,(R Z2035 u39 39),Z2798⟩,⟨⟨(R u28 Z552 28),Z3873,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u57 Z1245 57),(R u37 Z2285 37),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u7 Z720 7),(R (R Z4111 u60 60) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1562,(R Z2432 u103 103),Z3335⟩⟩,⟨⟨⟨Z182,Z3582,Z182,Z182⟩,Z915,Z1857,(R u84 Z2680 84)⟩,⟨⟨Z454,Z3759,Z454,Z454⟩,Z1129,(R u57 Z2076 57),Z2834⟩,⟨⟨(R Z597 u92 92),Z3944,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u28 Z1349 28),Z2340,Z3158⟩,⟨⟨Z759,Z4158,Z759,Z759⟩,Z1586,Z2470,Z3390⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3620,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z999 84),(R u101 Z1892 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z481,Z3786,Z481,Z481⟩,(R u71 Z1174 71),(R (R Z2164 u105 105) u122 122),Z2875⟩,⟨⟨Z632,Z4005,Z632,Z632⟩,(R Z1472 u30 30),Z2366,(R Z3237 u59 59)⟩,⟨Z785,(R u28 Z1612 28),(R u57 Z2497 57),Z3447⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3501,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z833,(R Z1735 u33 33),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z366 71),Z3689,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1046 u5 5),Z1957,Z2781⟩,⟨⟨Z522,Z3830,Z522,Z522⟩,(R u84 Z1220 84),Z2260,Z2907⟩,⟨⟨(R u94 Z684 94),Z4063,(R u94 Z684 94),(R u94 Z684 94)⟩,(R u94 Z1545 94),(R Z2406 u39 39),Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z892 84),Z1799,Z2639⟩,⟨⟨(R u65 Z424 65),Z3721,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1086,Z2052,Z2805⟩,⟨⟨Z573,Z3877,Z573,Z573⟩,(R u57 Z1254 57),(R u37 Z2294 37),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z728,Z4136,Z728,Z728⟩,Z1566,Z2444,Z3339⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3591,(R u84 Z187 84),(R u84 Z187 84)⟩,Z935,Z1864,(R u84 Z2689 84)⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,(R u7 Z1141 7),Z2124,Z2841⟩,⟨⟨Z602,Z3958,Z602,Z602⟩,(R u123 Z1386 123),Z2344,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z768,Z4163,Z768,Z768⟩,Z1591,Z2475,Z3405⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3649,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1006 84),(R u37 Z1906 37),Z2757⟩,⟨⟨Z485,Z3792,Z485,Z485⟩,Z1184,(R Z2169 u122 122),(R Z2883 u64 64)⟩,⟨⟨Z644,Z4013,Z644,Z644⟩,(R u94 Z1528 94),Z2371,(R Z3261 u125 125)⟩,⟨Z794,(R u94 Z1635 94),Z2541,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z859 u89 89) u113 113),Z1752,Z2595⟩,⟨⟨(R u71 Z370 71),Z3701,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1060,Z2025,Z2790⟩,⟨⟨Z529,Z3835,Z529,Z529⟩,(R u84 Z1225 84),(R Z2270 u124 124),Z2911⟩,⟨⟨(R u94 Z697 94),Z4074,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u94 Z1551 94),Z2412,Z3323⟩⟩,⟨⟨⟨Z152,Z3570,Z152,Z152⟩,(R u84 Z901 84),Z1818,Z2648⟩,⟨⟨Z443,Z3746,Z443,Z443⟩,(R Z1100 u30 30),Z2057,Z2811⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,(R u28 Z1302 28),(R (R Z2325 u105 105) u125 125),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z740 71),(R (R Z4144 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1572,(R Z2459 u64 64),Z3353⟩⟩,⟨⟨⟨Z264,Z3609,Z264,Z264⟩,(R u84 Z945 84),Z1868,(R u37 Z2703 37)⟩,⟨⟨Z470,Z3774,Z470,Z470⟩,(R u71 Z1158 71),(R (R Z2140 u44 44) u58 58),(R Z2853 u103 103)⟩,⟨⟨Z611,Z3974,Z611,Z611⟩,(R u28 Z1397 28),Z2348,(R (R Z3205 u122 122) u125 125)⟩,⟨Z773,Z1598,Z2482,Z3427⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3654,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1911 37),Z2764⟩,⟨⟨Z489,Z3806,Z489,Z489⟩,Z1197,(R (R Z2194 u44 44) u59 59),Z2887⟩,⟨⟨Z652,Z4022,Z652,Z652⟩,(R u94 Z1532 94),Z2377,Z3298⟩,⟨Z798,(R u94 Z1648 94),(R Z2562 u58 58),Z3463⟩⟩⟩,⟨⟨⟨⟨Z61,Z3530,Z61,Z61⟩,Z873,Z1758,Z2607⟩,⟨⟨(R u1 Z392 1),Z3708,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1072 u69 69),Z2030,Z2794⟩,⟨⟨(R Z544 u67 67),Z3854,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1232,(R Z2275 u124 124),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z710 7),Z4105,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1556,Z2420,Z3328⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3577,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z905 84),(R Z1839 u44 44),Z2674⟩,⟨⟨Z450,Z3754,Z450,Z450⟩,(R u94 Z1119 94),(R Z2061 u103 103),Z2824⟩,⟨⟨Z590,Z3885,Z590,Z590⟩,Z1341,Z2333,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z749 71),Z4153,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1582,Z2463,Z3384⟩⟩,⟨⟨⟨Z284,Z3616,Z284,Z284⟩,(R u84 Z952 84),(R u37 Z1876 37),Z2722⟩,⟨⟨Z477,Z3780,Z477,Z477⟩,(R u71 Z1167 71),Z2154,Z2859⟩,⟨⟨(R Z625 u5 5),Z3999,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1447,Z2358,(R (R Z3232 u59 59) u64 64)⟩,⟨Z778,Z1603,Z2486,Z3439⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3663,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1933 101),Z2768⟩,⟨⟨Z497,Z3821,Z497,Z497⟩,(R Z1204 u20 20),(R u123 Z2216 123),Z2896⟩,⟨⟨Z665,Z4034,Z665,Z665⟩,(R u94 Z1537 94),Z2383,Z3305⟩,⟨Z803,Z1724,(R Z2566 u58 58),Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
