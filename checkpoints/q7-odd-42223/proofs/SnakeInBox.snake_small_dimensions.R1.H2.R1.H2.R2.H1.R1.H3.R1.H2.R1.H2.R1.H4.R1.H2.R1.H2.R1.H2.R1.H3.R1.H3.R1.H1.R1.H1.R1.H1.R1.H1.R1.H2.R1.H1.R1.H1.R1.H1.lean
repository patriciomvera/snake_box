import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2472778 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 127005875298467) (lf 13758931085) (lf 3211535)) (node (lf 10805715085) (lf 16040583343) (lf 14832738461) (lf 3424585)) (node (lf 1269787) (lf 106115557187757) (lf 15638257893) (lf 3506557)) (node (lf 123705863954589) (lf 175926223028272) (lf 202317387923504) (lf 123705863954589))) (node (node (lf 13221798021) (lf 1400875) (lf 114912656949392) (lf 3326235)) (node (lf 29139004465171) (lf 106114751766673) (lf 53332690018385) (lf 3277149)) (node (lf 10478164982626875818004) (lf 139100905971885) (lf 7315742821) (lf 100067101294636)) (node (lf 2617548835) (lf 1613893) (lf 208915598884972) (lf 2617548835))) (node (node (lf 900803498022609028) (lf 26941055131685) (lf 1777753) (lf 3457325)) (node (lf 1237015) (lf 169328347742228) (lf 7181475939) (lf 3359079)) (node (lf 6375596059) (lf 69823350956079) (lf 130307900350637) (lf 2080894)) (node (lf 55528894341157) (lf 1884359) (lf 140203773386943) (lf 55528894341157))) (node (node (lf 918820095555379332) (lf 7449485359) (lf 53332555816989) (lf 3391803)) (node (lf 10330320810210796666888) (lf 12282282134) (lf 127558718357668) (lf 3506545)) (node (lf 53330676293663) (lf 106115691372703) (lf 13503584176538450182190) (lf 53330676293663)) (node (lf 99517413499013) (lf 876621) (lf 3252619) (lf 99517413499013)))) (node (node (node (lf 872488965) (lf 11208532105) (lf 1712209) (lf 3326223)) (node (lf 14026940553) (lf 3288719405) (lf 6510338139) (lf 3244363)) (node (lf 50031738707987) (lf 103916399665309) (lf 1925227) (lf 3408255)) (node (lf 88521223381137) (lf 175926222913568) (lf 203417839222834) (lf 88521223381137))) (node (node (lf 40133852274697) (lf 58827831861283) (lf 1810629) (lf 3178785)) (node (lf 29139004465157) (lf 3959857203) (lf 12986944728738600517664) (lf 3375457)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 68726792478765) (lf 102266795671606)) (node (lf 6644097059) (lf 1459221259950268420) (lf 141304224653501) (lf 6644097059))) (node (node (lf 42334217707533) (lf 11068532859376786243596) (lf 53332287234073) (lf 3375413)) (node (lf 2080579607) (lf 103366241058964) (lf 7181459491) (lf 3506535)) (node (lf 10805829783) (lf 69823216705591) (lf 130307497500845) (lf 10805829783)) (node (lf 11611185315) (lf 44535120437257) (lf 1153061708313116862) (lf 11611185315))) (node (node (lf 1433745) (lf 4228243495) (lf 68725987057693) (lf 3277119)) (node (lf 10330573015638421438472) (lf 11584834533905444192282) (lf 56631493189671) (lf 3424627)) (node (lf 53328528777233) (lf 105015911309487) (lf 140203773452463) (lf 53328528777233)) (node (lf 8412526040113556504708) (lf 1679437) (lf 3350935) (lf 8412526040113556504708)))) (node (node (node (lf 2483134469) (lf 15637733513) (lf 53331750363153) (lf 3178773)) (node (lf 7674638256168252833928) (lf 3288702993) (lf 69825498701855) (lf 3244369)) (node (lf 10604478619) (lf 139100906021021) (lf 8255299691) (lf 3539327)) (node (lf 123705863938193) (lf 141300197744817) (lf 8389615675) (lf 123705863938193))) (node (node (lf 9731907717) (lf 102815948431523) (lf 6376071239) (lf 3211559)) (node (lf 10537345173) (lf 3691405347) (lf 123710025212065) (lf 3514795)) (node (lf 8117414157133615890572) (lf 1564735) (lf 8389501005) (lf 1572928)) (node (lf 11476967587) (lf 125907571875973) (lf 139104060407996) (lf 11476967587))) (node (node (lf 9887797112474236461060) (lf 8707709976289488486564) (lf 123709622395033) (lf 3506485)) (node (lf 3691241495) (lf 1396149973036711958) (lf 1603340847750594628) (lf 3285391)) (node (lf 14966579355) (lf 69823216672799) (lf 1957999) (lf 14966579355)) (node (lf 125905692565667) (lf 12101460473106039078920) (lf 141304358772929) (lf 125905692565667))) (node (node (lf 2214731789) (lf 11879702699) (lf 12839492372788972978204) (lf 3440961)) (node (lf 119307817394327) (lf 11585104749883086422042) (lf 1612349146650951718) (lf 3449251)) (node (lf 53330676293657) (lf 140200551866527) (lf 7449976881) (lf 53330676293657)) (node (lf 1324087980348203042) (lf 5167947789) (lf 3547567) (lf 1324087980348203042)))) (node (node (node (lf 10000375941) (lf 1044931881714614408) (lf 123709085556937) (lf 3490073)) (node (lf 10109040946669330530323) (lf 106114751783085) (lf 140202833862815) (lf 3473751)) (node (lf 51129505521691) (lf 106115557073053) (lf 15906726059) (lf 102264782405656)) (node (lf 123708011454617) (lf 1153027620231151776) (lf 8255266875) (lf 123708011454617))) (node (node (lf 13490004101) (lf 129205167055019) (lf 188022797303830) (lf 3309867)) (node (lf 99516339626117) (lf 169328347856932) (lf 9445746397716005126304) (lf 3424613)) (node (lf 4228128799) (lf 69823350956091) (lf 68726792429613) (lf 126459138850916)) (node (lf 29140078338083) (lf 1026932878649892996) (lf 1720444884832075838) (lf 29140078338083))) (node (node (lf 95118293082253) (lf 8707709976289488437388) (lf 8255168603) (lf 3424567)) (node (lf 1253401) (lf 105015642742935) (lf 1603340847750348836) (lf 3408241)) (node (lf 18144022470681) (lf 106115691405487) (lf 7449927727) (lf 18144022470681)) (node (lf 15369347237) (lf 7969930299079227113608) (lf 141304157438144) (lf 15369347237))) (node (node (lf 5436088337) (lf 12819226795) (lf 139103322218701) (lf 3547567)) (node (lf 972865490711134356) (lf 855787295844155546) (lf 1071984270166769830) (lf 3391869)) (node (lf 87046201075363972919820304) (lf 9371810785588483047582) (lf 202317522370608) (lf 87046201075363972919820304)) (node (lf 15503515811) (lf 14027432133) (lf 3326217) (lf 15503515811))))) (node (node (node (node (lf 1335429) (lf 127005875364007) (lf 15906611405) (lf 3244303)) (node (lf 11879456909) (lf 8781505959783715651750) (lf 16980353181) (lf 3457353)) (node (lf 32437673631771) (lf 106115557187741) (lf 15638257865) (lf 3539325)) (node (lf 106113677910169) (lf 175926223028256) (lf 1007715) (lf 106113677910169))) (node (node (lf 7231862348606289805445) (lf 32438747504683) (lf 1810649) (lf 3391773)) (node (lf 15944596496389) (lf 12953460881) (lf 53332689952801) (lf 3342685)) (node (lf 10478164982626875817996) (lf 139100905971869) (lf 8389501035) (lf 102266124582956)) (node (lf 2885984291) (lf 55530505183301) (lf 208915598884956) (lf 2885984291))) (node (node (lf 1155085) (lf 59926672416811) (lf 6510288969) (lf 3522861)) (node (lf 30238247673875) (lf 12617949348) (lf 6778806307) (lf 3408231)) (node (lf 6375596055) (lf 69823350956063) (lf 139104127639725) (lf 6375596055)) (node (lf 55528357404677) (lf 1646665) (lf 140754603065566) (lf 55528357404677))) (node (node (lf 918828891648401540) (lf 3154468903) (lf 68725718605853) (lf 3440955)) (node (lf 10330573015638421454868) (lf 104465886920854) (lf 129757741613220) (lf 3539313)) (node (lf 35736342732825) (lf 140200686117047) (lf 140203773485287) (lf 35736342732825)) (node (lf 125906229502117) (lf 181426532859980) (lf 3285391) (lf 125906229502117)))) (node (node (node (lf 1409359877) (lf 15637733541) (lf 5436448841) (lf 3457297)) (node (lf 11879587985) (lf 4362477615) (lf 69825498701915) (lf 3260747)) (node (lf 10404368998033204142098) (lf 139100906021045) (lf 7449976939) (lf 3441023)) (node (lf 106113677893785) (lf 106115691421873) (lf 8523849851) (lf 106113677893785))) (node (node (lf 1188963496839159812) (lf 10994736874783114616866) (lf 1810581) (lf 3277089)) (node (lf 10182728842672787832836) (lf 3557187619) (lf 12986944728738600452128) (lf 3408225)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 8389501029) (lf 1490998)) (node (lf 6644129827) (lf 13758963909) (lf 140754468831452) (lf 6644129827))) (node (node (lf 24740957888517) (lf 130304812884139) (lf 15101272265) (lf 3391797)) (node (lf 3691192343) (lf 1499191) (lf 1876069) (lf 3539303)) (node (lf 12819112095) (lf 69823216705583) (lf 139104127393965) (lf 12819112095)) (node (lf 12148056227) (lf 12101460473106039095364) (lf 140203706269886) (lf 12148056227))) (node (node (lf 11678236816) (lf 7449468967) (lf 68725718491165) (lf 3350935)) (node (lf 88520954929301) (lf 11585104751532957909034) (lf 1612349146651181126) (lf 3506547)) (node (lf 53330676293661) (lf 105015911309471) (lf 131407344877742) (lf 53330676293661)) (node (lf 1368103) (lf 5436448837) (lf 3416479) (lf 1368103)))) (node (node (node (lf 2483200005) (lf 15637815433) (lf 5436416017) (lf 3375385)) (node (lf 1543675923) (lf 4362477585) (lf 8523604059) (lf 3359063)) (node (lf 12483543195) (lf 106115557138605) (lf 7449960491) (lf 85772107743256)) (node (lf 123708011454621) (lf 141300197728417) (lf 8523833451) (lf 123708011454621))) (node (node (lf 110510650499205) (lf 129204227498147) (lf 6376071191) (lf 3227943)) (node (lf 99516071190661) (lf 3691405331) (lf 123710025113761) (lf 3539297)) (node (lf 1302559) (lf 35738356244535) (lf 8389500973) (lf 1638472)) (node (lf 11476983971) (lf 15369609413) (lf 2089087) (lf 11476983971))) (node (node (lf 9887797121270329483268) (lf 8707655931444491223180) (lf 123159866572952) (lf 3522869)) (node (lf 100615985504407) (lf 1396146124410372118) (lf 1603340847750594596) (lf 3309935)) (node (lf 12819095703) (lf 96114251527134608856825886) (lf 7449960551) (lf 12819095703)) (node (lf 125906229436579) (lf 128106595147973) (lf 141304224555201) (lf 125906229436579))) (node (node (lf 3288473613) (lf 12819243183) (lf 15101305037) (lf 3473729)) (node (lf 119307280507017) (lf 105016045559979) (lf 13208364209366475784230) (lf 3187075)) (node (lf 53330676293649) (lf 140200551833775) (lf 7449747505) (lf 53330676293649)) (node (lf 1324114368627269666) (lf 7315628109) (lf 3383707) (lf 1324114368627269666)))) (node (node (node (lf 11074117765) (lf 127554490237064) (lf 123709085556881) (lf 3522841)) (node (lf 1220629) (lf 12953460911) (lf 15034212510) (lf 3490135)) (node (lf 15944730714125) (lf 139101174472877) (lf 16040943787) (lf 109961363914776)) (node (lf 123708011454609) (lf 9445602264933595480224) (lf 8255135803) (lf 123708011454609))) (node (node (lf 10268844169) (lf 129205167022243) (lf 188022394503190) (lf 3326251)) (node (lf 10537312389) (lf 169328347856916) (lf 9445746397715736690848) (lf 3457381)) (node (lf 6375612447) (lf 35738356211759) (lf 59930162339885) (lf 1867876)) (node (lf 55528357404707) (lf 1630279) (lf 1720444884831944766) (lf 55528357404707))) (node (node (lf 112711552868493) (lf 1433647) (lf 6376087579) (lf 3506487)) (node (lf 18143619768341) (lf 104465886920854) (lf 129757943210180) (lf 3441009)) (node (lf 35736342749213) (lf 106115691405471) (lf 8523735087) (lf 35736342749213)) (node (lf 12148056197) (lf 8560226109437932765320) (lf 3162371) (lf 12148056197))) (node (node (lf 5436219409) (lf 16040452267) (lf 123709890863261) (lf 3178821)) (node (lf 972861642219094152) (lf 103366643761306) (lf 127558852591782) (lf 3416479)) (node (lf 87046201075363972919787536) (lf 1581121) (lf 1657385143260282928) (lf 87046201075363972919787536)) (node (lf 12282355879) (lf 14832771277) (lf 3178765) (lf 12282355879))))) (node (node (node (node (lf 1327236) (lf 1035927981531652258) (lf 15906480269) (lf 3260687)) (node (lf 10805715081) (lf 1450033) (lf 139103053652125) (lf 3490121)) (node (lf 32437539397651) (lf 139101174472891) (lf 15638241481) (lf 3359103)) (node (lf 123705863954585) (lf 1441187619047604256) (lf 1007667) (lf 123705863954585))) (node (node (lf 1122313) (lf 32438613270563) (lf 1777861) (lf 3490077)) (node (lf 29139004497941) (lf 864788446912544912) (lf 53332287299617) (lf 3318163)) (node (lf 10478164982626875768844) (lf 139100905906333) (lf 7315742765) (lf 1409068)) (node (lf 6644080675) (lf 55530236715013) (lf 1711436586065690716) (lf 6644080675))) (node (node (lf 24740957921293) (lf 11068532859376786292772) (lf 6510288921) (lf 3522863)) (node (lf 1677910035) (lf 12617949332) (lf 7181492323) (lf 3424615)) (node (lf 6375858207) (lf 34638576148527) (lf 139104127590605) (lf 6375858207)) (node (lf 55528894275589) (lf 40136939708425) (lf 140754603065534) (lf 55528894275589))) (node (node (lf 148437157003280) (lf 4228243499) (lf 68725987057741) (lf 3506491)) (node (lf 10330573011789929414664) (lf 104465886920854) (lf 1062977070777794724) (lf 3359091)) (node (lf 53328528777241) (lf 140200686117039) (lf 131407411994799) (lf 53328528777241)) (node (lf 125905692565637) (lf 1925325) (lf 3293443) (lf 125905692565637)))) (node (node (node (lf 2483101701) (lf 11879637129) (lf 6510223437) (lf 3490065)) (node (lf 14027071633) (lf 35737416605713) (lf 8523620447) (lf 3342667)) (node (lf 10404369013426501148690) (lf 103916399599773) (lf 7315742763) (lf 3473791)) (node (lf 123705863938201) (lf 106115691421857) (lf 8389615723) (lf 123705863938201))) (node (node (lf 1188989885118226436) (lf 10994736881380318601250) (lf 1613973) (lf 3391779)) (node (lf 86321931657349) (lf 3557187603) (lf 12986944728738332016672) (lf 3440993)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 7315693645) (lf 1523770)) (node (lf 87650737709102135901454371) (lf 15369576645) (lf 140754468831420) (lf 87650737709102135901454371))) (node (node (lf 42334217805837) (lf 130303739076749) (lf 15101272217) (lf 3424565)) (node (lf 30238650327059) (lf 34638307581975) (lf 59930162520101) (lf 3359083)) (node (lf 10671579287) (lf 69823216705567) (lf 1067481769849749676) (lf 10671579287)) (node (lf 15369281699) (lf 12101424440460528091144) (lf 141304359002337) (lf 15369281699))) (node (node (lf 1187857) (lf 7449600047) (lf 12839366271999406604316) (lf 3375425)) (node (lf 84122774184073) (lf 11585104751532957909018) (lf 1612349146651181094) (lf 3539315)) (node (lf 35736342700049) (lf 140200551866551) (lf 139654017663150) (lf 35736342700049)) (node (lf 56628540137507) (lf 6241787981) (lf 3449251) (lf 56628540137507)))) (node (node (node (lf 9463472261) (lf 96768164659336) (lf 6510223377) (lf 3408153)) (node (lf 1812111379) (lf 11215908654132681342992) (lf 8523603999) (lf 3408215)) (node (lf 1286173) (lf 106115557138589) (lf 109412288176133265261609002) (lf 94568200896536)) (node (lf 106113677861009) (lf 869299194305052832) (lf 8523833435) (lf 106113677861009))) (node (node (lf 10268778629) (lf 129205167038635) (lf 6375923735) (lf 3195179)) (node (lf 10268876933) (lf 3959840803) (lf 8302034753247350751392) (lf 3375461)) (node (lf 2214846491) (lf 35738356244527) (lf 7315497005) (lf 138551887888456)) (node (lf 93469629776035) (lf 13758931077) (lf 69826438225983) (lf 93469629776035))) (node (node (lf 86321394720901) (lf 8707709976289488486540) (lf 6376104027) (lf 3359031)) (node (lf 10604445847) (lf 1396149973036613654) (lf 1603336999258325028) (lf 3342703)) (node (lf 14966579351) (lf 96114251522628260181950494) (lf 8523735147) (lf 14966579351)) (node (lf 12148121765) (lf 110514274869385) (lf 141304291885280) (lf 12148121765))) (node (node (lf 2214731785) (lf 16040468655) (lf 16980386013) (lf 3506497)) (node (lf 720660063086346376) (lf 104466222637226) (lf 130857454854342) (lf 3219847)) (node (lf 87045020344130017658339344) (lf 140200551833759) (lf 7315529777) (lf 87045020344130017658339344)) (node (lf 11745419427) (lf 6241755149) (lf 3178761) (lf 11745419427)))) (node (node (node (lf 13221601413) (lf 127555161342088) (lf 123709085524113) (lf 3244315)) (node (lf 15944596496403) (lf 12953460909) (lf 17047478430) (lf 3539287)) (node (lf 51129237020685) (lf 139101174472861) (lf 130857723322538) (lf 1245208)) (node (lf 8265006124671624741008) (lf 1153027620231053472) (lf 2072701) (lf 8265006124671624741008))) (node (node (lf 13490069641) (lf 1053944579064430763) (lf 1540282755513368598) (lf 3375405)) (node (lf 12147990677) (lf 1387137825643986964) (lf 9445746396616225063072) (lf 3506533)) (node (lf 2080595991) (lf 35738356211743) (lf 68726792233005) (lf 1884262)) (node (lf 55528894275619) (lf 6912811079) (lf 1720444884026638398) (lf 55528894275619))) (node (node (lf 95118293049477) (lf 3288719399) (lf 1810525) (lf 3522871)) (node (lf 48930482233365) (lf 12752183462) (lf 129757943210148) (lf 3457393)) (node (lf 53328528793629) (lf 140200686117051) (lf 69826438324327) (lf 53328528793629)) (node (lf 15369412773) (lf 8560262138234951729288) (lf 3195139) (lf 15369412773))) (node (node (lf 82209907429036952849055752) (lf 12819226791) (lf 139103322218653) (lf 3227973)) (node (lf 972865490711134344) (lf 104466155389082) (lf 130857387475110) (lf 3441021)) (node (lf 88521357631641) (lf 35738356162593) (lf 1657385143260282928) (lf 88521357631641)) (node (lf 15503581351) (lf 15906513101) (lf 3195149) (lf 15503581351))))) (node (node (node (node (lf 1089541) (lf 11879637157) (lf 8707854109071898083468) (lf 3293455)) (node (lf 11879456905) (lf 35737416622125) (lf 1826911) (lf 3195211)) (node (lf 50031738724379) (lf 103916399665325) (lf 128108541542600) (lf 3383707)) (node (lf 123708011454623) (lf 1441187619047604256) (lf 811059) (lf 123708011454623))) (node (node (lf 40133852209157) (lf 58827831877675) (lf 1777813) (lf 3522845)) (node (lf 29138736029701) (lf 3691421747) (lf 12986944728738600517712) (lf 3342687)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 68726792478821) (lf 1474612)) (node (lf 2886000675) (lf 1459208065542299652) (lf 208915598770268) (lf 2886000675))) (node (node (lf 42333143965709) (lf 11068532859376786292748) (lf 5973286937) (lf 3178801)) (node (lf 30238650343447) (lf 12148048020) (lf 6913024035) (lf 3457383)) (node (lf 10805829787) (lf 34638576148511) (lf 139104127590573) (lf 10805829787)) (node (lf 10773348923200854310916) (lf 44535120453641) (lf 140754602934462) (lf 10773348923200854310916))) (node (node (lf 1302673) (lf 7449468971) (lf 53332555702301) (lf 3522875)) (node (lf 10330573015638421454856) (lf 1531963) (lf 1892455) (lf 3391859)) (node (lf 35736342732817) (lf 140200686117023) (lf 140203773485231) (lf 35736342732817)) (node (lf 125906229436549) (lf 1917132) (lf 3326211) (lf 125906229436549)))) (node (node (node (lf 4630585349) (lf 15637815463) (lf 6510223433) (lf 3358995)) (node (lf 14027202705) (lf 4362477613) (lf 6510338079) (lf 3440973)) (node (lf 102815008792731) (lf 139100906021037) (lf 7449960547) (lf 3506559)) (node (lf 106113677893777) (lf 141300197744829) (lf 8389615707) (lf 106113677893777))) (node (node (lf 84122371432581) (lf 102816082665643) (lf 120960776175764) (lf 3178789)) (node (lf 99516339658901) (lf 3959873587) (lf 12986944727638820388896) (lf 3490145)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 7315693613) (lf 139650460008506)) (node (lf 11208532131) (lf 13490495621) (lf 140754468700348) (lf 11208532131))) (node (node (lf 9887652997286160605188) (lf 6936768500368374268044) (lf 14564270233) (lf 3473717)) (node (lf 3691175955) (lf 1396149973036711974) (lf 55531981545509) (lf 3441003)) (node (lf 12819095707) (lf 69823216672815) (lf 1135037413930401964) (lf 12819095707)) (node (lf 99517413499043) (lf 12101460473106039095304) (lf 141304359002305) (lf 99517413499043))) (node (node (lf 1140957193) (lf 91277957943850287122169894) (lf 12839492374438441861148) (lf 3408193)) (node (lf 88520954929289) (lf 11585104751532957843482) (lf 1612345298024710182) (lf 3252619)) (node (lf 53328528744465) (lf 140200551866543) (lf 7449976913) (lf 53328528744465)) (node (lf 56628540203047) (lf 6241755205) (lf 3514795) (lf 56628540203047)))) (node (node (node (lf 11074084997) (lf 127555161342116) (lf 12396644407632368042000) (lf 3424537)) (node (lf 1812127763) (lf 11879702701) (lf 12913288357932669026334) (lf 3424599)) (node (lf 18143888236565) (lf 139101174472885) (lf 16040960235) (lf 100065759117336)) (node (lf 123705863905425) (lf 1153027620231151792) (lf 8523833403) (lf 123705863905425))) (node (node (lf 110511187370117) (lf 102816082649251) (lf 188022797303878) (lf 3244331)) (node (lf 12147957909) (lf 1482805) (lf 9445746397716005191840) (lf 3391845)) (node (lf 2214846487) (lf 35738356244511) (lf 68726792429645) (lf 1835104)) (node (lf 1351717) (lf 15369543813) (lf 1720444884832075870) (lf 1351717))) (node (node (lf 95117487743109) (lf 8707709974640019669132) (lf 6241869851) (lf 3408183)) (node (lf 12215107735) (lf 11437260579116744491030) (lf 13134568224772871192612) (lf 3375473)) (node (lf 1318945) (lf 106115691405495) (lf 8523735143) (lf 1318945)) (node (lf 11611185285) (lf 128106595131529) (lf 141304291655872) (lf 11611185285))) (node (node (lf 3288604689) (lf 11745452199) (lf 15101304989) (lf 3522881)) (node (lf 7969714099905612644488) (lf 104466222637210) (lf 130857454854310) (lf 3375485)) (node (lf 87046200935750735069642768) (lf 9371810785588751483038) (lf 202317522370640) (lf 87046200935750735069642768)) (node (lf 12282290339) (lf 100344827939109294114897932) (lf 3227913) (lf 12282290339)))) (node (node (node (lf 11074183301) (lf 127555161325704) (lf 123159329734856) (lf 3277083)) (node (lf 29138736029715) (lf 11879686289) (lf 1843297) (lf 3195229)) (node (lf 10477894764999764770828) (lf 103915996946589) (lf 1941613) (lf 1277980)) (node (lf 1335331) (lf 1153027620096835744) (lf 1711436586065690716) (lf 1335331))) (node (node (lf 13490135177) (lf 1417261) (lf 188022797156374) (lf 3391789)) (node (lf 12147925125) (lf 1387137825643986964) (lf 6913040483) (lf 3539301)) (node (lf 4228112411) (lf 69823350956087) (lf 139104127639781) (lf 2064508)) (node (lf 29140078338053) (lf 1638599) (lf 141304358887615) (lf 29140078338053))) (node (node (lf 112711552966797) (lf 4228259887) (lf 68725987057755) (lf 3359035)) (node (lf 48929945329673) (lf 12752183446) (lf 1062977070777794724) (lf 3482023)) (node (lf 35736342749209) (lf 106115691372719) (lf 69826438291503) (lf 35736342749209)) (node (lf 15369281669) (lf 8560262142083443753096) (lf 3227907) (lf 15369281669))) (node (node (lf 9731940489) (lf 16040452263) (lf 16980353229) (lf 3375433)) (node (lf 972865490711117960) (lf 106115557187765) (lf 128108608659657) (lf 3473789)) (node (lf 106113677910173) (lf 1441187619047604256) (lf 202317522141232) (lf 106113677910173)) (node (lf 15503646887) (lf 15906480325) (lf 3162383) (lf 15503646887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xccc3a1c28f0701 0x12a23a2c72d0e4a 0x12ba3a3c4610912 0x10e23a4c40d08ce) (w 0x13b23a5c0d1091e 0x123a6c1ef0ab2 0x161c167474f83b6 0x1d4e0d880048ea3)) (q (w 0x1aa3a7c1cb0e9d 0x191a0c0c1910302 0x192a323c5ff0de6 0x17a42f347558df6) (w 0x16442d045e78002 0x17b62f6864c8eaf 0x1a223acc4750b55 0x41f185df0dde))) (q (q (w 0xd8c1b683268eb7 0x19de2f886768ebb 0xae23afc2a70575 0x1b7c35d47618552) (w 0x177a3b2c64f0ec7 0x178600085df8bc2 0x1942ee86f50c01 0x41408187678002)) (q (w 0x1da609281210096 0x19523b5c6f10ce1 0x1dbe336876d8e0e 0x1c1c3604771859e) (w 0x1be23bac6b50ee7 0x1de633787778df6 0xaa415d477b8706 0x1dfe2f686fc8efb)))) (q (q (q (w 0x1e0615485a50576 0x16223c1c1710705 0xe02373c5eb0dce 0x90e17585a10486) (w 0xae20d9c1b30409 0x11a425442058382 0x1942f486088f0b 0x1e1e02c82588c13)) (q (w 0x17d23c4c0bd0591 0x19401685ff0de6 0x17cc37285888f17 0x1e3e0cb806a8f1b) (w 0x123c8c0b7058d 0x1c1c37b4793839a 0x16242d186e50f2b 0x1e5e28f85a08dcb))) (q (q (w 0x1e6632586fb0c29 0x19b23cdc5f10ca5 0x15141f3479d8e0e 0x1a5e37886968f3f) (w 0x1bc432c47a18e16 0x16c23d1c70b0cb3 0x14fc3cf47a58906 0x17cc34984388f3f)) (q (w 0x13da3d3c48d0be7 0x10a427147a98a02 0x1b14378870a8f57 0x1ebe38387048f5b) (w 0x19723d8c3b709c5 0x1bc4362465d8be2 0x1e763ce87048d8b 0x1ebc36b47b38b72))))) (q (q (q (q (w 0x1ede3bb86d88f6b 0x1aaa3dcc66f0711 0x12a437cc6f90df6 0x1abe35886ae8f77) (w 0x1dc41c047bd8cea 0x1de41c44771867e 0x1f0624185ae8f7f 0x352212c42509c1)) (q (w 0x1f0e16e82e102a6 0xf8c30086f50d0d 0x1c1c30947c580ca 0x16ea32ac0e30caa) (w 0x1c1c36b47c78692 0x1f2e0a881108f93 0xe023e6c7af0d51 0x141426d47b38f66))) (q (q (w 0x1ae23e7c3ad09b7 0xeb427046b98de2 0x13823e9c5050fa3 0xeb428287d583b2) (w 0x18d637a86348faf 0x19ba3ecc1d90429 0x1bec31f47db8eaa 0x4923eec66f0c7f)) (q (w 0x72c16147df88d2 0x8740d781e88fc3 0x1bec35b41e9843e 0x1aa3f1c6d90d6f) (w 0x1b7c32047e58536 0x189a3f3c6ff0c83 0x73427046278be2 0x1fae1af82da8fd3)))) (q (q (q (w 0x1aa3f6c1f705c1 0x9ce13987ef8296 0x1faa3f8c1f705b5 0xd6c03547eb83f6) (w 0x944202806086b7 0xd8c2e247f3849e 0x1fde15382bc8feb 0x8623fcc1f70429)) (q (w 0x1fee0e4829703ea 0x16823fec6df0dfd 0xb7a3f3c2490fce 0x16442d147ff86c6) (w 0x162c29c85a09003 0x17ae2f587b89007 0x192a3dcc74f058d 0x192e16085eb8bd6))) (q (q (w 0x86a402c3210585 0x11742d5480783fe 0x1bec31148098a3e 0x202e2a384dc8c47) (w 0x1aa406c1cd0435 0x7ec035480f84f2 0x1b063e486c09023 0x1f2610e81af043d)) (q (w 0x12aa409c7af0ded 0x16ba40ac45b08ae 0x12f240bc483063a 0x2f43dc48198832) (w 0x7ac11081b49037 0x16ba40ec2cf05d6 0xeb4217481f8646 0x208e1b682de9043)))))) (q (q (q (q (q (w 0x209624183110b5d 0xbec0a5c14b101d 0x16ea407c14705ee 0xd641ad4827891a) (w 0x17a62f4868c86b7 0x1aa414c1c90429 0xf9a415c36f06e2 0x1892416c5430a96)) (q (w 0xda417a45ef8bde 0x1a1e34383e28c4b 0x202a0fac1f50369 0x147c2d8480b83b2) (w 0x20c62ab8576905f 0xbda312c22f0c49 0x1ac419c10f06d6 0x168a312c625106b))) (q (q (w 0xd2416848378b0a 0x20ee14e88289073 0x16ea41ec7650571 0x165c175483f8b0a) (w 0x210e25f84ec9083 0x15b4140827b05e9 0x1bc437e48458a2e 0x21263bf85a0908f)) (q (w 0x1682425c2a9057e 0x140c1df484d8b16 0x10542c0484f8782 0x1d9a429c29310a3) (w 0xb3c06781ef03da 0x12fc269485585a2 0x155c24685bc90af 0x22c13a806a90b3)))) (q (q (q (w 0x1c14383864890b7 0x1e563ca865e8e0b 0x1aa42ec33f0701 0xedc270485f81a6) (w 0x13fc3e8486183be 0x176c379861089ff 0x19a2055c0010156 0xd54308c6050da2)) (q (w 0xa8c1ce435580ca 0x1c1c3494669832a 0x5c43df85a08d27 0x1dc6153877090c7) (w 0x16823d9c5850f65 0x219e26988658b06 0x1684434c7790701 0x85a435c5910666))) (q (q (w 0x14cc435486d8a02 0x6143c7486f851e 0x1dae3b586168f1f 0x1862438c3b109c1) (w 0x53408946198d62 0xf8c2f1868a90e7 0x138a345c6a10bc7 0x7dc16e48758766)) (q (w 0x3be077821490ef 0xb7243cc50509b9 0xa3c1c4487b8662 0x21fe0b1838290fb) (w 0x12ba344c68907c5 0x7fc16e4881881e 0x9c6138823c9107 0xb120a8c1510225))))) (q (q (q (q (w 0x1d9415f4885817a 0xef425f84ea910f 0x222e3cc80e89113 0x186a300c60100c9) (w 0x1bc430b45f18be2 0x186e29585a08c2f 0x1aea446c4491101 0x59425746bb8ffa)) (q (w 0xa5432380648ffb 0xa8414c806a852b 0xa861de84ee8533 0x1f0a323c0cb05a1) (w 0x1edc2c0488f83ee 0xb0a449c5a11123 0x30c3b34895863e 0xa9c15c4897818e))) (q (q (w 0x226e3b786469133 0x227619982af06fe 0xb7244fc6bb09a5 0x9f43f748a183f6) (w 0x10ba3f7c2e105be 0xb4a451c4770896 0x1e6415d48a5854e 0x1dac1c448a781d2)) (q (w 0x7ac17248a981ce 0x22b618382c89157 0x191c457c76f0705 0xaec3cc80e09163) (w 0x1a3634683e29167 0x164445ac4690b45 0x22e633b8382916f 0x22ee15380a51165)))) (q (q (q (w 0x10ea2fbc6ef0bed 0xfc10e48bd8182 0x230606580e4917f 0x233ec6ef0cf9) (w 0x16ea461c6f30bb6 0x122421b48c58b16 0x232615482be918f 0x93a465c2310369)) (q (w 0x168a466c1c90462 0x1602326c64d108e 0xec0484847881e 0xdcc1ba806a919f) (w 0x1f9615187e486eb 0x23461b0835f00d5 0x1932469c0c10871 0x34c408464d8b16))) (q (q (w 0x137a408c2df05ba 0x147c27244df83b2 0x235e19882f491ab 0x19e415386530575) (w 0x181636886048ca7 0xd4e1a9861100c9 0x1712308c58b0b45 0x1bcc31446d18ac6)) (q (w 0x1940ba86298bfe 0x236604d80f682eb 0x1f12314c62900c9 0xbda46dc4950926) (w 0x8d417a48dd8222 0x3fa470c30d11bf 0x17a431d48e3807e 0x17a611583e387c6))))))) (q (q (q (q (q (q (w 0x42c00085df0c39 0x239611981b48bbf 0xaf2473c23105e9 0x18ba15ec4d30b0e) (w 0x40e385db0de6 0x23a62c384d28bb7 0x197a139c08b04e5 0x19e4333465f8e0e)) (q (w 0x23ae24385ca8ccf 0x23b633086fb0e11 0x2477c0310429 0x181403245dd8bba) (w 0x23c606584388c0b 0x1aa479c5571085 0x9dc0d948f5883a 0x9de15788388367))) (q (q (w 0x192000c5e50001 0x17fc03245e58c06 0x19630380648bff 0x1f2301c60d00f9) (w 0x183c04c407d8c16 0x6b631681ac8133 0xfda137c64504dd 0x1b3428a43f78d1e)) (q (w 0x145636785148c0f 0x1622305c6e90b11 0x1bac2c4460d8dda 0x26638380988b13) (w 0x1a0a303c7070c0d 0x1b7c363460f8dbe 0x191636f86dc8c5b 0x1a1203ec6df00f9)))) (q (q (q (w 0x1ac434d46838d62 0x180e35886028d0b 0x6b2330c6fb0cc1 0x1bc434041ad8df6) (w 0x182e378860a8d03 0x9ba321c6790c85 0x1bcc2ff426f8cf2 0x17f637a85fc8bff)) (q (w 0x177233cc6f50d3d 0x1bd434345dd8dea 0x18ce37786328d0f 0x192000c6a50001) (w 0x19ac2fc40658d4a 0x188633586208bf3 0x212a31dc66b0c75 0xc34312466b8b22))) (q (q (w 0x1a2429b81c68c4b 0x71e46185e10c5e 0xb42317c2a7059d 0x35c07a468f854e) (w 0x11ac2c686888d37 0x1a7e2d385a108c6 0x1a342f384c30f19 0xc404846a58916)) (q (w 0x1ac61b682f48123 0x1b1e15582ad0bc1 0xeac20c8473080d 0x10661b682fc880f) (w 0xaec366c7550cad 0xe52367c2a70d1e 0x7dc0da46dd853a 0x236236fc2310392))))) (q (q (q (q (w 0x148c3e246e98182 0x53406b46eb8516 0x1bbe3b580e88ddb 0x10ea378c28f0b01) (w 0x1bd632d86f38d0a 0x171a37dc2230ecd 0x18e41154707890e 0x20e628980018002)) (q (w 0x12425c40d0f89 0x1ed42c040b98172 0x23de204858091b3 0x1e7447cc5570b71) (w 0x165c19c838111f7 0x16dc3d0843691fb 0x240618e813091ff 0x209a481c59711f1))) (q (q (w 0x1f8c2bc49058b2e 0x24263498612920f 0x209a485c5170ad5 0x1792486c5970672) (w 0xe0a487c3410686 0x17ac3be49118fb6 0x244e3ed83808bd7 0x24463be83391221)) (q (w 0xe7c1cc83610531 0x245e0898128922b 0xae248cc33910fd 0x14fc2d8491b8fb6) (w 0x247e3da8578923b 0x248629084c109a5 0x121c491c5570b6d 0x249e19c8902924b)))) (q (q (q (w 0x1c2a296c52d0d11 0x151c2d849298c16 0x24b62ad85b89257 0x5e2497c5970696) (w 0x4ec2dd41798c52 0xcdc1c149318272 0x1774318493382be 0x24de0b58382926b)) (q (w 0x8b249cc169095d 0x1b1c344493b8c6e 0xd441a78600927b 0x24fe06082de869f) (w 0x8aa4a0c34705a1 0x5b42f249438a26 0x1e1e3c388d0928b 0xbb24a3c6930875))) (q (q (w 0x1a2c236413d827a 0x25262aa85b88d17 0x16e24a5c1a50f19 0x142c3e2494d8692) (w 0x1e1e3c38394929f 0x18024a8c20109ed 0x24b43e249538c6a 0x1782496c687069e)) (q (w 0x25024aac6890986 0x13424a0c2af018e 0x4d417649578982 0x17924acc3370706) (w 0x191a4adc347068a 0xd2415789050f46 0x143e287878c8f47 0x1a3237ac6f505a5)))))) (q (q (q (q (q (w 0xbb4286810b0c42 0xbb404b895d85d6 0x257e3bf8800812f 0x25862d0877f0571) (w 0x258e2d087b70aed 0x16824b2c48d0b6d 0x15e24b3c7630dfe 0x25a642687b78f6e)) (q (w 0x1ed62db87b50aed 0x10da3dfc7bf0b4d 0x10e24b5c6c90d0a 0x17724b6c65b0d0a) (w 0x1d9a158c2b10566 0x6d24b7c0c9018a 0x80c42f423b8476 0x25c646882dd05be))) (q (q (w 0xaea4b9c5850b71 0x126447a4975814a 0x21ea47ac4b7097a 0xc1c161497783d6) (w 0xcfc168497983aa 0xcfc367497b854e 0xe2400686ee92fb 0x1712377c0a70c96)) (q (w 0x19ca4bfc27d04fe 0x5841c149818c8a 0x182c37e4983867a 0x261e19e8766930b) (w 0x10ea4c4c16501c5 0x2424071498b9212 0x1e3432449098872 0x263e1de8946931b)))) (q (q (q (w 0x19240658991888e 0x128e251843c9327 0x13aa4cac2a3073d 0x5c41c4496b92d6) (w 0x26662978578932f 0x1a3a4cdc7db0575 0x1a4c21b476f8ede 0x1e0c2f9866c933b)) (q (w 0x9941aa45f3888a 0x32c2228438933f 0x212e20a884a9343 0x1342057c0af0589) (w 0x16543e249a38746 0x269e19285b0934b 0xe1a290c5210a59 0x2692296c3410516))) (q (q (w 0x17ec02849a58b26 0x75440240518bfe 0x1ef63de84ac900b 0xe2234bc697086d) (w 0x13aa34bc6970ce2 0x1e0a4d4c8f90b06 0x1954347499b9336 0x26ae20784ac8cab)) (q (w 0x25a24d6c299072d 0xe8426849af8aae 0xcfc3bd49b187b2 0x162c30d49b3909a) (w 0x22262ab8888936b 0x26de2cf86f9094d 0x13c24dcc3bd079d 0x224a4ddc8f90f5a))))) (q (q (q (q (w 0xa041bb49bd8a56 0x1e160b28784937f 0x23124e0c79b0571 0x1eec2d149c38f5e) (w 0x156c2aa87c48f77 0xa2c0648354938b 0x16342d049c78526 0xa2c37587c51393)) (q (w 0x272629189c89397 0x124c2ab83bd11fd 0x23604683d8939b 0x169a1ecc6c70f19) (w 0x23444d648919122 0xae24d6c18f02fe 0x27c15d48e991d2 0x18042f285dd0d8e))) (q (q (w 0xae405386c6939f 0x222c16049d18582 0x274e05281631117 0x1f124eac3bd0875) (w 0x1a52244c48f0912 0x155c4dd49d78eee 0xcec0b987c49377 0x27661c083891306)) (q (w 0x276e19881570729 0x27624eec52b09b1 0x117c232858d0cee 0x160444888930dc6) (w 0xfcc22f868893bf 0x169a4f0c5a30b42 0x168a4f1c4650a62 0x279e22f89e58b1e)))) (q (q (q (w 0x168a4f4c1d51129 0x275e2c788c713ae 0x169a4f5c7af11f1 0x2c421749ed88be) (w 0x155c295891e93df 0x16142d049f191f2 0x27d604e85e093e7 0x13ba48fc91f0b71)) (q (w 0x197431682d30b0e 0xef421d869d0d32 0x10f2316c0cb088e 0x14c437549f78d26) (w 0x1a2a4fcc2930dd7 0x16e422a83f30a16 0x1c2c42685a3118a 0x195c32c80a50eee))) (q (q (w 0x162c06586470d9e 0x1aec42649fb854e 0x169c2c786ea93fb 0x14a42d046eb8b46) (w 0x11944e549ff8b1a 0x1bae19e86eb08be 0xe0a500c1b9139d 0x1db43bb866d0dd6)) (q (w 0xef421b4a038cae 0x281e00783a8940b 0x28260c7817f00d5 0x1782505c0a10bb9) (w 0x28415d4a0d837a 0x6f40e286c70bba 0x3fc0a480fa941f 0x284e06980fc9423)))))))) (q (q (q (q (q (q (q (w 0x59c50ac2930711 0x230c33d83a6942f 0x118424584a68cf7 0x14e44f982b89433) (w 0x118c4f249f38382 0x286e2e785c693cb 0x1ac171c0d305c5 0x2876151829b11a2)) (q (w 0x129a4aac4c112a9 0x122c2544a1f881e 0x149c2d04a2188c2 0x9f40da4a238b1a) (w 0x160c47f427d84f2 0xef4221848d12d6 0x1ebc46d85ba91ff 0x26f437b840b0826))) (q (q (w 0x247c2aa855b0b42 0x1e4a4b5c58b0a56 0x162c45a4a2583be 0x289e23487ba916b) (w 0x21e10b80870435 0x16da514c49d0969 0x1ebc2ab88310942 0x128637f86450dee)) (q (w 0x28ae053802701d1 0x1cc2516c14d01a9 0xc2c18b872d0672 0xf601e821e945f) (w 0xb5a518c03f043d 0x210a519c2af0692 0x28d62ab86f70ee6 0x129a51bc7771005)))) (q (q (q (w 0x1ddc357859f0aea 0x26da253c7090e1e 0x129c4b285730ae2 0x16ea253c58b091a) (w 0x12461a786010922 0x240a2bac52b10ad 0x28241ca459f8692 0x15d251cc303136f)) (q (w 0x134a4fec52b13fa 0x14ac4b44a3b8fc6 0x28fe1a48904947b 0x27c2520c1dd0fa1) (w 0x77c10f49f18b16 0x157c2dc4a438072 0x7ac421455f8682 0xcc436b82dd0ee6))) (q (q (w 0x155c29589f10af2 0x102401283da93e3 0x291e299884c948b 0xf6a524c0590259) (w 0x87a525c0390762 0x5c10e4a4d83ae 0x259c2ba4a4f842e 0x147c26e49678a56)) (q (w 0x1b2637986c894a3 0xb72379c58309de 0xa92529c1fb06e6 0x1062152c217010e) (w 0x1be42d34a55945a 0x11240b28469095e 0x2fc00246f9881e 0x29661da802294af))))) (q (q (q (q (w 0x215a52dc4870955 0x221e29781c1110e 0x145252ec9850b41 0x162228ac553044e) (w 0x6b436145898d0a 0x7b411281bb09de 0xb720d6c2af097e 0x1d6a52fc2e102a6)) (q (w 0x2782530c3a3074a 0x12fc1504a639446 0x104620884ac8543 0x13da51bca370e11) (w 0x204c4814a6583f2 0x23fe2ab88fe9027 0x1ebc421897710b1 0x14bc42b48598ee6))) (q (q (w 0x1abc4d549778382 0x29a618885b094cf 0x29ae0fd836905b9 0x86a536c35705b9) (w 0x20c2020c0870082 0x21e29789770fc6 0x119422f89c50f69 0x16b23dac58b0a56)) (q (w 0x140427d48318a7e 0x29c61c785aa94df 0x12539c1d711dd 0xa8c4774a758176) (w 0xf6151803c91df 0x1cf453bc1ff14dd 0x1e1e18c878694f3 0x38a1fcc3f90841)))) (q (q (q (w 0x262e1de84471316 0x19c01d80d701f9 0x29f63bf85a694f7 0xf2a457c8af0c5d) (w 0x11144c44a7f881e 0x150c2d649898196 0x2a0e50880d69503 0x13c20edc1db058d)) (q (w 0x19c40746c18d82 0x290e2828a42901f 0x29ca525c5051495 0x14145204a73853e) (w 0x27362ca89cc9483 0x17ca4d6c3191359 0xa4c4e545f3891a 0x2a1601d80f49397))) (q (q (w 0x232a17ec51905f9 0xcc42e348cb8392 0x5de3148176950f 0xb740da827906ed) (w 0x117c3e2427994be 0x288c42685a30a6e 0x11942d346298b16 0x19b2545c5371513)) (q (w 0x4c24e1c7831386 0xbd2546c18f00aa 0x8bc1274a8f8a32 0xd6411c82f49523) (w 0x2a4e02e825886b3 0x2a562f686fd1005 0xb0254bc4050b61 0x2a43634a998f32)))))) (q (q (q (q (q (w 0x1ddc41b82ba9537 0xd2416748378eaa 0x16b420185ae953b 0xa9c48d885c953f) (w 0x2940b1864a9543 0x2a962a483e69547 0x1472553c48d1385 0xde413e8281049a)) (q (w 0x20ac17d814f0c4a 0x17c02c83e706b6 0x191a126c231061a 0x15045524379854e) (w 0x8c418682fa9057 0x2aa62c58826954b 0x15260e8854910e9 0x233414f827d00d5))) (q (q (w 0x1ebc554427d8392 0x233623b84b490eb 0x2aae39d852b0e7d 0xc34552814f04f9) (w 0x155c51e424d849a 0xc3412688e684fb 0x232e0fc88ca849b 0x134a1e9c3d309f9)) (q (w 0x28f637e85870d72 0xb023ccc79901c5 0x1bf443349139226 0x219e32785ed0ec6) (w 0x1aa3b5c76b01c1 0x25da552ca5f14d6 0x20f2483c52f120e 0xa9c556c9770382)))) (q (q (q (w 0x2ac61478906955f 0x2ace0e681c90a99 0xb4a3b2c7650ec1 0x213255ac2b30186) (w 0x1efa3bcc85d0ef2 0x134a55bc16b08d2 0x58c44e483d907a 0xa9c19f82ce9573)) (q (w 0x2af604982d29577 0x123441389db0951 0x2afe18285ac93b7 0x2a4a54ec2af1539) (w 0x5cc3044a9383ae 0x2b0e0db87909583 0xb120f1c1e31159 0xccc49b4ac58616))) (q (q (w 0x2be19180ae958f 0xb02564c53312d1 0x62c1ca4a9b9536 0x2b3629985a09597) (w 0x14c4567c46b0b4d 0x2b362c88acc95a3 0x1d9a569c1a105a5 0x22e43884ad58342)) (q (w 0x2b5e22b89f89173 0x13f256cc2ed0702 0x3b410a4adb83fe 0x2b261478ac895bb) (w 0x179a56ccad90b45 0x1b7256fc09f014e 0x105449c4ae18316 0x28560b98a149273))))) (q (q (q (q (w 0x243a571c3bd14fd 0x32c4a34ae58c66 0x2ba618785b095cf 0x1c7a575c48d12d9) (w 0xce41c14aed8f82 0x12a41f684ac95df 0x1c7c241873e95e3 0x246e48d838895e7)) (q (w 0xae21d8c3b10009 0x23c10e464d8c9a 0x11fc1f34af58112 0x2be629b868a95ef) (w 0x12436ca2510d9 0xed42174afb94e6 0x44c09343b58176 0xece1d983e695fb))) (q (q (w 0x1f0257fc5091095 0x1ef41c14b01864a 0xa3c4cb4b0382e2 0x23d60c088f4960b) (w 0x1c92583c54307cd 0xebc2174b09905a 0x17343cf87589617 0x2c3e2238732961b)) (q (w 0xf9a433c8670571 0x12041da4b11953e 0x93447083e7000a 0x12589c725076b) (w 0x173c40b4b15875e 0x11fc2a285aa902f 0x2c6622e8800962f 0x206258dc53f07cd)))) (q (q (q (w 0x16c240cc4730896 0x2c7e1928b1d905a 0x2c86052871f15e6 0xf2a591c36d05c9) (w 0x7643924b2587de 0x147c29984dd164f 0x14fe29f84e29653 0x13f2595c48507cd)) (q (w 0x26c2174b2d8ac6 0x13f442784f6965f 0x152c24285b089ef 0x1ede3db85a09663) (w 0x3fa599c18901fd 0x7dc406402f805e 0x2cd61ba8810901b 0x27ba59bc82b09c5))) (q (q (w 0x20a400249ef8906 0x3fa414ca73053e 0x2b40024b39885a 0x2cee18785ac815b) (w 0x2cf619d828b0701 0x1aa59fc3330e59 0x138a5a0c1950306 0xb720f2c3b703ca)) (q (w 0x16825a1c0050402 0x287410e489f913e 0x7c0024b4583fe 0x28760ff8a1c968f) (w 0xf6a4d3c483134d 0xb0a00bc0170042 0x863f082c5168e 0x72e0ff81cb04f1))))))) (q (q (q (q (q (q (w 0xb9204bc13d012d 0x4f641a820306d2 0x24dc101c79d1219 0x20d63ed876087b7) (w 0x24323e0c7c10e7d 0x1cb4147852f11b2 0x1f0419283110e4a 0x21d23e0c73b0e7e)) (q (w 0x21343da86f70686 0x26f42958293094e 0x175c20787c10b16 0x1cdc3a0848d0e62) (w 0x234c17044a78e76 0x5ac4d586a90d26 0x123453784a70e3e 0x1d0422783bf0e66))) (q (q (w 0x11040ff87370e62 0x1aee35d84d8894f 0x74e0e981e70009 0x120f3c0b30009) (w 0x16ba100c2e10402 0x2a6c15c47b58bae 0x21d6187892a8f83 0x234e0ad81670bc9)) (q (w 0x209a208c1690821 0x8aa43dc1ff10f6 0xbc4260833512a6 0x236632f878d05da) (w 0x289a4a9c11705d9 0x289e2c5848d02d6 0xe2254dc28109ed 0xc443da4b47851a)))) (q (q (q (w 0xc943da4b498906 0x5f40934b4b8906 0x24343ce8aee969b 0x23fc39e479d8e5a) (w 0x113c5a8c733169f 0x1d82253c4a70e82 0x129c39b4b53931a 0xec0c480f4894f)) (q (w 0x2d5e47f873296ab 0x8525acc0b70f71 0xa7c0354b5b83f6 0x72410a8b5d852e) (w 0x2d860d084ee96bf 0x2bba5b1c0930875 0xebc0114b65906a 0x1bdc3d7892296cf))) (q (q (w 0xef421f4b69916a 0x1c7a5b5c3ad0e66 0x14cc2d34b6996d2 0x2bc43a387c496db) (w 0x2dc6234883696df 0xb025a6c10f1699 0x237c1f34b738fb6 0x20fc15c4b75861a)) (q (w 0x19b433787af0eaa 0x155c42c4b778706 0xaa4494890490b3 0x20f25bcc5970672) (w 0x2d4a41ec5850b06 0xf643244b538552 0x20341d883dc87b3 0x1cec01f83b18a0a))))) (q (q (q (q (w 0x2d462538b510782 0x1cb25bdc0b50009 0x150c5884b7996f2 0x2cee392830f1676) (w 0x175c42c86b512ee 0x2d4439e84bf16f2 0xec439d48598e4e 0x2d460e682148763)) (q (w 0xf761d6850507b9 0x155c5584b79807e 0x1ac01d8b329563 0x13dc52f82dd0502) (w 0x129c42c81ff0162 0xec54d806a9667 0x140451288069537 0x140c4d5873296fb))) (q (q (w 0xa1454d81ff043a 0xb840698331070a 0x19b435482dd03fe 0x7fc17080c10f4e) (w 0x20fc15f47a7891a 0x19bc04d87af0eaa 0x9cc1c280ff0cda 0x87419881b7050a)) (q (w 0xfc28182dd100e 0x5ac3d384430e66 0x7fc393871f091a 0x1cc459984a710b2) (w 0x3e45aa87ee8f4f 0x2dac55547ef8162 0x1c3c3bb8685109a 0x10bc396890d0e12)))) (q (q (q (w 0x1eec035845d14d6 0x12342c581570312 0x1fbc06980c10162 0x1e8455448598e7e) (w 0x20441de8331087a 0x3fc01d803f0e66 0x304058848d10b2 0x213242cc73f0fde)) (q (w 0xfc1ee8aab0942 0x162c42c84430e66 0xf042468b690e7e 0xf7639f858b0e7a) (w 0x3fa250ca6f1555 0xefc1ea821d10b6 0x10bc27b84a1109e 0x22d422e871f0162))) (q (q (w 0x1c243bb884d0c22 0x7fc17080d310f6 0x129c39f858b07ba 0xf5639b87310f4e) (w 0x1ebc27685831245 0x2d641ea43dd8ee6 0x12862c88b5287ab 0x19221eac3d50e81)) (q (w 0x68405544a7928e 0x7ac27c47a78026 0x741dc44f98aa2 0xee63bd8610803b) (w 0x16f242cc1611581 0x53c088487b8f42 0x2aec0f789a48223 0x53e153876d0f1a)))))) (q (q (q (q (q (w 0x248e4e289a50b71 0xf7254dcaeb0d1d 0x11a41dc43dd8aae 0xf5439543b982d6) (w 0x2cce135884a9583 0xbea5a9c82d134d 0x18a088c2f50222 0x110c50f4b558802)) (q (w 0x14cc3bc4a1f891a 0x1b1c0dc82b88ef3 0x2a4614b8a9096d3 0x2aa483c557120d) (w 0x24325b5c1b9037e 0xb12382c7610e0a 0x179a3f0c7e103ce 0x1bc25bfc68d001a))) (q (q (w 0x2dba378c52f081e 0x16f4208859304d6 0x19d43d786af104e 0x5ac49b88af0cda) (w 0x2e060608a3296df 0x18042f28a0f0f81 0x1e9e04987a68f83 0x283e2ce8af30f69)) (q (w 0x2a6c068848d16dd 0x2ac3294b6f867e 0x1c140df81b90e22 0xc943968725121a) (w 0x2a6c0678a0f0622 0x113c3998b6f0e3e 0x3645608441067e 0xd401d8b548ca7)))) (q (q (q (w 0x55c08080f70252 0x19dc333838305da 0x1cb42cb890d0e22 0x27bc5a587b50622) (w 0x167438f8af30162 0x12b42c98b32941f 0x1abc41385bd0e8e 0x22bc33686750f5e)) (q (w 0x304507816b126e 0xcfc2468a9b01a2 0x283e3298ac1054e 0x2aec4bd87a70ebd) (w 0x1cb40e087048f4f 0xeb439283110e76 0x2bcc4f78b4b0f6a 0x48a382c59d0e3e))) (q (q (w 0x1a240868467008e 0x17742f086010c3a 0x2ddc3af81a10152 0x3442c9859504d6) (w 0x25ec41385bd019e 0x1db43d786230eaa 0x24dc457866d0cde 0x1ccc382816b07b6)) (q (w 0x194c507848d0886 0x11e3938ac1067e 0x2bc38f83db0e59 0x2b141ea872b067e) (w 0x2262023c047016e 0x1c443cd865d0f4e 0xcfc39f83b91552 0xf5439380d90e56))))) (q (q (q (q (w 0x140439e4047808e 0x11a05bc3bd015f 0x812023c73116b2 0x139c1e04123952a) (w 0x7240fc821887ab 0x11e023873687b7 0x155c3b987af1351 0x194e0ad87c08b2b)) (q (w 0xe041c18b3d00ee 0x1e9e47688408e0b 0x2b524d4c5391365 0xe0c317807704ba) (w 0x11c3a049ef8702 0x123c4fb866c808f 0x27ba4fbc98301a2 0x27be009868f0126))) (q (q (w 0x283e102853914f9 0xaf254ac1ff0f51 0x152c2d842bd8d6e 0x150c11a82509537) (w 0x2b062208a2a9577 0x16c251dca3b0aed 0x2e2242c4850a8a 0x1e8441f40b9849a)) (q (w 0xc2618488848f43 0x2e639280b90e3d 0x9da41fc2af0e59 0x19b43b6865f012e) (w 0x2b160b68600910b 0x204401d819701fd 0x2cce0ff87c295ab 0x7860f081cf0009)))) (q (q (q (w 0x13da5a5c3290261 0xa3c4cc4b5583fe 0x2dbe01d80fe9333 0x4c2572cae503e1) (w 0xa44544b7788f6 0xa4c0bb4b8382da 0xe041c1855b0276 0x1ebc33b85b9118a)) (q (w 0x2e162c586f70e06 0x7ca5c3c1810259 0x2e2e1758b89834e 0x5da4a2c15f1289) (w 0x22ac279413b8276 0x23e43d6888889e7 0x22ae31981f08f5b 0x16e40d0833f15c9))) (q (q (w 0xa2c3b987af11e6 0x27f413e86f70526 0x155c295858b109a 0xa4c145865291e7) (w 0x19dc3cd83810706 0x2b160af8ac48ca7 0x2b9619f86531709 0x16e40af816d1389)) (q (w 0x1740024b8d8706 0x21a45234b8f8262 0x1745bb4869851e 0x8d4002818107ce) (w 0x2dde12682f5045e 0x2e460b68293070d 0x2a525c9c5571591 0x1cec54ac73d0aa2))))))))) (q (q (q (q (q (q (q (q (w 0x1ebc32988f90b72 0x162c37b8703170a 0x161421a82d0972b 0xe2221ac5bd0b2a) (w 0xab415d4b9782ce 0x1cec47c8a949733 0xaec0e085850f66 0x19bc3d787550582)) (q (w 0x1ece3a1828f0cda 0x1b7c0ff8afb1549 0x76200801c952b 0x1f52200c1951509) (w 0xc3c55d47d58a02 0x2aee1928b30950b 0x8228ac5990a29 0x117c4eb4afb8616))) (q (q (w 0x2cc61868b7693af 0x4ea28ac5250a29 0x4ee1c1838100ee 0x16ec476c8ed12b1) (w 0x5dc09d85970552 0x155c417857896ef 0x2e6e5b7806a905f 0x4ee2cb813b0b75)) (q (w 0x2dde1c18b770e59 0x202a09dc13b0e45 0x1f843934b9d8a02 0x10d447c47e18e3a) (w 0x91a21ac76d0aae 0xf8429a804d045a 0x165c5c58a9c809b 0x18cc49383e1855e)))) (q (q (q (w 0x1db432f87af11a6 0x2b60568b8e9717 0x24c45cfc58505a1 0x23b409d4931826e) (w 0xa2c157859702ee 0xe0c39187210526 0x2dda09dc3250702 0x2bbc1c08b3d00ee)) (q (w 0x4ec395872d0fc2 0x5da09dc71f0e86 0xe0c14987219262 0x1c8e3d7876d0702) (w 0x23b619c8afb0e59 0x1db43d789730c8d 0x2e40ea88ac92e7 0x7fc17240b98e4a))) (q (q (w 0x25761f9895c95df 0xb225d0cb590e39 0x3525d1c32103c2 0x2c5421741498292) (w 0x247424283e6962b 0x29425d2c311090b 0x1bdc44c884d036e 0x2d40174a518c92)) (q (w 0xf3421883d0805f 0x17dc4ee81c50056 0xa4c49185e50746 0x1254249855b0ae6) (w 0x162c46285b912d6 0xf464558688879b 0x1d0c218c7db1131 0x69c13185e88ae7))))) (q (q (q (q (w 0xbb4175853108ae 0x199c42689c90c22 0x16544dd87110dee 0x162c19c82a9124e) (w 0x13aa0d3c5571592 0x97439045e98b6a 0x21741c1862f00ee 0x1de33786570e12)) (q (w 0x2b52390c55709d5 0x291c39247db889a 0x142f686df0dfa 0x1f6c04d80b50582) (w 0x1cfc2d9837b008e 0xcfc3958ba10e4e 0xcc419c872d0e3a 0x25ae05a842e9157))) (q (q (w 0x127c5558b951099 0x1c742d9837b008e 0x26ee39f8ba10e4e 0x59c3e24ac99156) (w 0x288c1358143174f 0x25ec46285b90706 0x1ebc33886fd0c5e 0x17b4231846b0eda)) (q (w 0xa9c44c864d0c92 0x1c9c39d8ac90e56 0x22ac39f858b1742 0x27ae2c589ea9593) (w 0x7dc0e68add0fe1 0x2d44898005050a 0xdec02387db0136 0x141428b5095bb)))) (q (q (q (w 0xb6404d80b51226 0x1ac01d80fd01fe 0x11341b583690f1e 0x1922489c37b008e) (w 0x244c396876113d6 0xefc53b873d15ba 0x2e84393871d0b66 0x244e56488ab0e7e)) (q (w 0x9ac0a1850b174d 0x23142dc8383109a 0x19c437e862f12f6 0x118c235876d0f5e) (w 0x226432686490bda 0x1c9c489872b054e 0x22ac39f858b1742 0x72400e8b4a8a17))) (q (q (w 0x145528279039a 0x3fc16c80350076 0x10bc0c687ef15aa 0x11c23b844d0162) (w 0x22643aa80768fdf 0x142c38f87ef0e56 0x1c74023849f1156 0x2e8439385b306f6)) (q (w 0x220c479873c8a17 0x1cec4dd87ef8662 0x220c1e048ab8e7e 0x11c2268b790662) (w 0x244e38e85b306f6 0x2134392851f09bd 0x14144898b9510d2 0x11c24f88ab075a)))))) (q (q (q (q (q (w 0x1c9c2d9837b0e3a 0x137e285873f1742 0x2794235826b129d 0xe0c426816702b6) (w 0x1bf403b862f0b72 0x1d543b687af0ce2 0x226432686490bda 0x137c395833f054e)) (q (w 0x11c24f873f0b16 0x1c9c2d9837b0e3a 0xedc4b540779742 0x137e05a8b0a82cf) (w 0x2ac400286df0e49 0x220c3ed873d016a 0x11c19883390e5a 0x2e8439385b306f6))) (q (q (w 0x28ea285c73b0e3a 0x247c25a85830812 0x297c0758551093a 0x2ac439e820109fa) (w 0x1b7c392852f051e 0x11d405a800503ee 0xdec023844d077e 0x2e84393871d0b66)) (q (w 0x80639d80770a16 0xdac1b4878f1735 0x11c22682010fb6 0x80638e85b306f6) (w 0x2d0c1bb828109f9 0x1e3c140888286d7 0xd405a80ff09fa 0x7fc17080d306d6)))) (q (q (q (w 0x1cb42cb87ad0e7a 0x11341df87330402 0x1c742d9837b008e 0x16da100c50b0e76) (w 0x18f4385804d134a 0x7c427883dd0d8a 0x180424386330c6a 0x23c03684b5121e)) (q (w 0x854392806b050a 0x3ac36f82370e3e 0x1cb405880d301da 0xd0c1a087db0fe2) (w 0x11d422683310672 0xb2c2d9837b008e 0x155c0fb819f0e3a 0x121c43d843e809b))) (q (q (w 0x10243f884b50182 0x23e417857f05e6 0x8dc392878f051e 0x165436b85570dbe) (w 0xef40fb81b5009a 0x1ccc1df8a770e7a 0x11340b38005039a 0x1c74023820108ea)) (q (w 0x3ae03b85b306f6 0x1cb415487a7124d 0x6d4110804d01d6 0x1cf40fb81cd077a) (w 0x8040b38a77000a 0x11d42268733077e 0x16cc1bd804700ee 0x13638e8ba10e4e))))) (q (q (q (q (w 0x2a943c7841d1451 0x140fb8a6b14be 0x11c23a844d09be 0x3ae38e85b306f6) (w 0x2d0a076c1851425 0x2ac439e8b55137e 0x3b45af872501d6 0x113426f800503ee)) (q (w 0x16cc1bd804708ea 0x1c7401f8ba10e4e 0x1cec282880c81d7 0x137c01f800501d6) (w 0x1dc23a844d009a 0x1c742d9837b008e 0x7cc0d484d2809b 0x18cc2d884350a3e))) (q (q (w 0x1c8c39288d3061e 0x18bc59e87430706 0x1db43d787630ce2 0x2264324864f0bda) (w 0x1c740238475093e 0x1cac19f85b306f6 0x1dc5d08727009a 0x24bc5c5813a81db)) (q (w 0x19242f687af0ce2 0x3b4396876116ca 0xdec38e8047093e 0x1cac19f80770b66) (w 0x1cec5d08727009a 0x1cac1478aa081db 0x4ee5d08727009a 0x199c1c189530581)))) (q (q (q (w 0x165c38886770f36 0x269c39689270e3e 0x2e742a388750e7a 0x1dc23a813b0e4a) (w 0x1c742d9837b008e 0x13439582a7067e 0x1360768ba10e4e 0xf3203bcae50e05)) (q (w 0x1cac54a872d0672 0x1ebc34086b900ee 0x213439e86f70dfa 0x127c39f8aab11e6) (w 0x1c742d9837b008e 0x1cec0e087250e66 0x3b65d08727009a 0x854035827509ed))) (q (q (w 0x34c1b5803514e6 0x1eb439e81ff05c2 0x165c39985b3077e 0x19b4382413b8e5a) (w 0x33c49a41a98c92 0x197c13b81f187c2 0x249c49781a90eda 0x4ec39586530e22)) (q (w 0x1c7c574872d0672 0x3b423a882d134e 0x7040e281bd0e4a 0x16cc1bd80470e76) (w 0x6dc38e8ba10e4e 0x59c00240ed809a 0x4ec41587aa8277 0x1cf45c987250dbe))))))) (q (q (q (q (q (q (w 0xcc419f872b1106 0x6dc38e8047089a 0x1cfc1bd85b3009a 0x1b7c43487248353) (w 0x3b409d81a90e7e 0x16cc1bd8047089a 0x197431742018e3a 0x6d447c81eb0e22)) (q (w 0x1c9446582310e7a 0x4ec100872b10d2 0x16cc1bd8047089a 0x1c9c02681b70e3a) (w 0x6a439f858b1742 0x10a4270420181da 0x23e4140c73d0a02 0x117430886f70f5e))) (q (q (w 0x1340db81a90402 0x6a639f858b01da 0x16cc1bd81f704f1 0x69a100c04d036e) (w 0x6a43968733077a 0x69e5d087270e7e 0x26cc4978b8b1709 0x294459487af109a)) (q (w 0x1cac0d3873d0a02 0x113424f813b0402 0x1c742d9837b008e 0x2e84393873f01da) (w 0x69e0d4872d0672 0x1bdc3d789270501 0x1cb40d3845d0c22 0x1340db873f0352)))) (q (q (q (w 0x21dc39541a781da 0x11d409d8331067e 0xdec023844d034e 0x6a6076871d0b66) (w 0xef42ca86d7011d 0x8dc39e878f0aae 0x7dc1df81b514ee 0x11d4226813b0e66)) (q (w 0x102c209814e811f 0x16f42bf84e90286 0x19143d785570b2a 0x19b43b6897b0ce6) (w 0x1404532414f90ba 0x8dc2b6814f0e7a 0x1dc40f5823b036a 0xa3c0d4808f0e56))) (q (q (w 0x1340db88750e4a 0x69c23a813b0e66 0x16cc1bd8047089a 0x3b438e8ba10e4e) (w 0x9dc49781f0811f 0x23f43b6865f0f5e 0x1d140df828f0cda 0xce40cf804d0e4a)) (q (w 0x23c100872b0e5a 0x11c22684750276 0x69c38e85b306f6 0x53e5d0872701da) (w 0xe0c17681170ebd 0x1c4433b879b0cce 0x1cf44d389270e3e 0x1cac0a78b9d0a8e))))) (q (q (q (q (w 0x80419c85970552 0x11d409d808f0e5a 0x11c22680ed034e 0x2e8439385b306f6) (w 0x201c395408f8e3a 0x213439e80770a06 0x1f4c39d8aab11e6 0x11c24f873f007e)) (q (w 0x2e8439385b306f6 0x23c02681b70e3a 0x3b64168ae880ef 0x45e1bd804708ea) (w 0xa2c33b865316ed 0x249c47e87110526 0xcfc08b872d093e 0x3ac0e087250e56))) (q (q (w 0x11c0db87d30e76 0x23c03b804d06f6 0x2e8439385b30e3a 0x9dc374875e829f) (w 0x19b4337876d0eaa 0x1fec142878f10ba 0x53c39e850307b6 0x1c9439581170e5a)) (q (w 0x1f4c39d81c101d6 0x11d426f8005007e 0x11c226808f00ee 0x2e8439385b306f6) (w 0x11e02681b70e3a 0x1db44b984f905a9 0xf644e8404d8196 0x23e22a843680ef)))) (q (q (q (w 0x58c0528b730705 0x45e298868a81d7 0x14ac4268a3d10cd 0xa4c20989bc829f) (w 0xd044b7898a834f 0x1dcc2f484368353 0x12544e741f18d26 0x1e6c2dc85bb0ab6)) (q (w 0x213437b87030f5e 0x69e2c5852b034e 0x288c4f282ad038d 0x1d543bb82bb109a) (w 0x2941c1866f0403 0x6f40e281c102c6 0xa0619f89fa84f3 0xbce4c7861301c5))) (q (q (w 0x6f40e281c10401 0x17943cd89d08403 0xdae401828d0e06 0xdde1a18341139d) (w 0x1e0a1e6c0a50d9d 0x1de21ecc33f0862 0x27c4ae43db851e 0x2134400814108b6)) (q (w 0x1ddc17688c50efa 0x19bc32f87af0eaa 0xaa419c858b0cda 0x58c052891087bb) (w 0x10a626284ea87c3 0x1cd21eec3e107b9 0x27a438f443191fe 0x10fe3928163086b)))))) (q (q (q (q (q (w 0x1c9440181f10ded 0x11c22383bd12f2 0xcc4441873d097e 0x125639f873303e3) (w 0x13440dd83a307a1 0x157c15088570aba 0x2b6c39e43d1897e 0x124c2a883d109c3)) (q (w 0x1ebc35c88c50b72 0x200c37b86fd0ee6 0xefc4bc87250a72 0xb2c39f858b0e66) (w 0x27444a243d1892a 0xdac33b879b0712 0xd0c40181c10e06 0x804160436b8682))) (q (q (w 0x29407186150eaa 0x17c5c3420182c6 0x238417c83e7045e 0x80438f830d08ee) (w 0x1cf457780c1145a 0xcc41b5872511e6 0x806023844701b2 0x69a13cc27901d5)) (q (w 0x53e0a781c5037a 0x1c9c39f87330402 0x69e39d804707a2 0x10fc100caab1365) (w 0x11c395873f07b6 0xf44140872687a3 0x1cfc02381a70e56 0x14dc44241a7893e)))) (q (q (q (w 0xce42c589b30706 0x223c00243d1855e 0x754163843f817e 0x8440d832a892b) (w 0x11c06c837b092a 0x53c393432b834e 0x1cec39980470656 0x1cfc0d3872d0672)) (q (w 0x231422d8af8829f 0x288c42686111232 0x1ddc336870b05da 0x195c3b686590cc2) (w 0xabc32383390b16 0x1cb419c814f0e56 0x1cfc023849f034e 0xdac589414f8e76))) (q (q (w 0x289c0f8871f0e4e 0x1cfc39d80d908a6 0x1ccc0a787370892 0x11a0d3c331008e) (w 0x53c39b873f154e 0x2a9c39b41a7834e 0x1cb419c8047029e 0x1a920d3c73f034e)) (q (w 0x71429b8527013e 0x26cc4e1899b0cda 0x162c153838307b2 0x270a0f8c33f02e2) (w 0x2e439683d10916 0x26a41dc81f10e4e 0x5c40d3872b067e 0x11c39d814f0e6e))))) (q (q (q (q (w 0x239c002414f8e7e 0x14a434641a7817e 0xc345c741f18a7a 0xfcc345432b849a) (w 0x213430889ff07a3 0x1fc406082f287b3 0x26c05f8163000a 0x77418482c70e3e)) (q (w 0x111c19c872d0662 0x29dc39e8733008e 0x1da179c14f077e 0x6a403bc1b9098e) (w 0x162c0138029121e 0x6a2245c0a502c6 0xaac0df8671168e 0x3a445389d30c2e))) (q (q (w 0x111c0b180a50916 0x1de2c580768917 0x1dc4b784a706ed 0xd040138029121e) (w 0x25ba253c3bd088e 0x39c146890f00ee 0xd0433b85f10712 0x184404783d880ef)) (q (w 0x1da1ecc69d0e06 0x1de2f884471456 0xdde0df81b906ed 0x1dc0b6894513a2) (w 0x122c25383d90f36 0x1de1de84470682 0xaec32487730e41 0xa40d482ab098e)))) (q (q (q (w 0x2940b183bd004e 0x16d406084f287b3 0x1a4c3b984370876 0x3a445386130b0e) (w 0xcc40b180a507b2 0x2cc21ecc3bd088e 0xf6438f824d14ea 0x23fc39b80770e4a)) (q (w 0xcc439f82f30e4e 0x1ccc02383390e5a 0x53c1df8a770e7a 0xbce22f81f080ef) (w 0x272a1ecc58b11f5 0x213430883f3011e 0x1c2438787770d0a 0xe0c1c0815f11f2))) (q (q (w 0x1dc39f858b07b2 0x1cf41de8047088e 0x1ccc0a783bf14ee 0xf661de873c80ef) (w 0x2dc2238ae7009a 0x1c7a026c44715ce 0x19b41c18163112a 0x7741ed8725009a)) (q (w 0x32c2f982810e4e 0x1cfc0a78733077e 0x1dc395833f008e 0x25541e484d480ef) (w 0x2bc451084ad018a 0x1864357876301c6 0xb0401386510c9e 0x2de24680a51116)))))))) (q (q (q (q (q (q (q (w 0x53e14781c11545 0xa060b888b91219 0x2c0a1e4c91d07cd 0x2bec03b43f3881e) (w 0x2ae4599872a8917 0xc8c392871f051e 0x1dc02380d90642 0x165c39d87ad0e7a)) (q (w 0x1cb401083390e66 0x10fc3dc44a78916 0x191c3d089a0887f 0x53c38f44d595d6) (w 0x11c18783110e4a 0x2ac427044e980ee 0xefc2d988451612 0x1c9c27484750b62))) (q (q (w 0x138639d8077094e 0x2c22275ca750655 0x191c3b6866d0e86 0x1384395833f054e) (w 0x1dc23a84e90b62 0x1cec2538727008e 0x70441a874289c3 0xe8c26c44e98672)) (q (w 0x24842b884930d1a 0x1ebc3b185b90b76 0xce43b086490c9e 0xf1c1fb44938b2e) (w 0x2e3423784cd099e 0x1864072878d0876 0x26408486930f5e 0x192432885ed013e)))) (q (q (q (w 0x273c4b785dd009e 0x19e424981c5037a 0xa2c30086090bfa 0x111c5c889330702) (w 0xf8415485970672 0x6f4000404f89d2 0x1d842aa809f014e 0xbac49785b90efa)) (q (w 0x19bc32f87af0eaa 0xaa4274804f0cda 0x138439683390b2e 0x1ccc03b859d093e) (w 0x1cec2538727008e 0x1c7c0e080b6809f 0x111c18783110e4a 0x28b45778b4e8133))) (q (q (w 0xcc419f872b05ee 0x1cdc0b8809901b2 0x1cec2538727009e 0x26602380770e66) (w 0x111c04c83f30e6d 0x1cdc24680470e66 0x1cdc0b8879d009e 0x16c2027c047009e)) (q (w 0x180a04cc4750f3e 0x6a40148413008a 0xe2437781b90cea 0x58c223828f1546) (w 0x1ccc53b873d014a 0xc3c392804f077e 0x11c03b83110e3e 0xcfc395848b0e4e))))) (q (q (q (q (w 0x42647c873c816f 0x19b402687b30e55 0x13c1df87330706 0x11c05281630e4a) (w 0xc4438f80b70e4e 0x2de2458077061e 0x26603b804f0132 0x2940d4c0210e4d)) (q (w 0xcc417b81010242 0x123425486b30c4e 0x19dc49b804702e2 0x117457984a90d66) (w 0x5c424680b70f6a 0x16741bd80990e6e 0x11c22385b300ee 0x29dc08440998e66))) (q (q (w 0x19b43d7804d0e56 0x13c1df87330706 0x26439685970672 0x1dc191871f02c6) (w 0x1caa05bc021008e 0x19b439e804d14ee 0x11c3a1828f11fa 0xce402783bf0e66)) (q (w 0x25ba026c0990e5a 0x38c13381a30052 0xbac2dc8a2b01d2 0x19c432f87af0c2e) (w 0x111c075887f0cda 0x58c15485970672 0x1c94192871f014a 0x1dc3998047009a)))) (q (q (q (w 0x2dc39380990e5a 0x42619c8280816f 0x13439284751255 0x1cb40848737016e) (w 0x1dc023804f0132 0x249c30d8738809b 0x19b433787af0eee 0xa4c3e0404f8b2e)) (q (w 0x9e41c4852d0686 0x1c0c3cd867702c6 0x21a203bc58b0c36 0x6f44a1409986d6) (w 0x1ebc43388410b72 0x14ac30d86f70cbe 0x1f7a05bc2a90b16 0x189c1c487c100e6))) (q (q (w 0x20dc381866f0f36 0xa060528469116a 0x2662086c10d023d 0x1cc092436b8aae) (w 0x265c3ee824480e7 0xf8624684d4878f 0x1e6c43389ef0ebd 0x1c0c0af876d0cee)) (q (w 0x14ac30d89b30dee 0xfce153833f0b16 0xf86065844507c1 0xd041a181710501) (w 0xce45ba872c8503 0x7dc00243f78662 0x122e3f7873e88df 0x58c249c81b0e3d)))))) (q (q (q (q (q (w 0x19dc023848b0706 0x129e39f88030e06 0x1cfc25383db0e55 0xf6c4bc872487b7) (w 0x140e5804e899f 0xb1c38f80bf1232 0x1cb401081d5063e 0x11c2d9837b099e)) (q (w 0x1cec1ed87250e7e 0x1c7c0b18200809f 0x13c39581d5112a 0x1cec02383db0e4a) (w 0x1dc38f404f8e7e 0xce439683b5008e 0x1c94026844b0662 0x1cfc02787270132))) (q (q (w 0xcaa03bc0470e76 0x9341b48a750302 0x2da0e5c477076a 0x2641458ac50c6a) (w 0x11c1ee83810706 0x9e438f81cb0e5a 0x1c94026844b00ee 0x1cfc02787270132)) (q (w 0x1caa03bc0470e76 0x13c393807707e6 0x13e39f80470e76 0x13203bca470e7d) (w 0xdda05bc04f1482 0x2941c482c1051a 0x29d20e5c04702c6 0x1c7c45182018fd2)))) (q (q (q (w 0x19dc3cd85050396 0x13c1d680770e06 0x76459b4077809a 0xeb403b81cb8e4a) (w 0x1cfa03bc04d009e 0xeb40e5807710d2 0x1c9a027c04d009e 0x289a027c04f016e)) (q (w 0xee421a4077888a 0x1cfc02787370916 0xf8205bc4a70e4a 0x1cdc05b872b067e) (w 0x270205bc047009e 0x8c38186c7036e 0x1b40198629121e 0x4c4003810f033a))) (q (q (w 0xeac02f8005025e 0x93418683f714ea 0xd0438f872d08ba 0x289c08487bb0686) (w 0xdec220848d154e 0x5c42c5804d01b2 0x264392804f0e6e 0x11c39f80b70e4e)) (q (w 0x1cb41da871e8067 0x1cdc19883390502 0x1c9c04c8725009e 0xcc023873f016e) (w 0x1cdc39f873b154e 0x1092019c047009e 0x26628288610f26 0x1cda05bc033009a))))) (q (q (q (q (w 0x11c027873f00ee 0x1174100842e80ef 0x1414222848d0f76 0x5c42c580770e3e) (w 0x1cfc023804f0e6e 0x2dc0268033075a 0x2c52027c8ed0067 0x1544281895114ae)) (q (w 0x165c49385b90e7a 0x134019844b08ea 0x13c1c3866d0f5e 0x2bec396804702c6) (w 0x2014392404f8066 0xcc0278077851e 0x1c94076872c809f 0x1c9c052814f1222))) (q (q (w 0x11c0b1873b009e 0x1cb2027c03308ea 0x28bc18583850406 0x1dc02381630066) (w 0x1de01087370066 0x2de2d78a8115ed 0x2cea084c1090e59 0x16cc1bd85d7029e)) (q (w 0x24443968033008e 0x13c03b8727014a 0x13e39d804702c6 0xdac39e83d312a1) (w 0x6bc35c85170db6 0x1426c854d0e4a 0xe841d583af1746 0x16c445181b70a3e)))) (q (q (q (w 0x1cec19180bd0f12 0x16740278af30e3e 0x1c9203bc04d0066 0xc44192872d09d2) (w 0x161c26b419d8066 0x1adc45182b90742 0x192c337809b0eaa 0x107446641cb8712)) (q (w 0x55c06a849d027a 0x1cf439688330396 0xa3c0e08ab109d2 0x11c22580d90b66) (w 0x1c9c0ce85b10a3e 0x2bcc39d871f00ee 0xcc026859d009e 0x1c9455d8b0681ab))) (q (q (w 0x1c9c0ce85b101aa 0x2bcc38f873b00ee 0x1de019859d009e 0x16cc1bd8b490211) (w 0x1dc39b8033008e 0x2912027c04f0e3e 0x13fc07484ad0782 0x19d40db86170d5e)) (q (w 0xa3c5828aa30ce2 0x1de0528171075a 0xcc027879f0f9d 0x226c48c404f809a) (w 0xc8c38f833f008e 0xcc185872d055e 0x25f206ac04f0e56 0x67438f80a50196))))))) (q (q (q (q (q (q (w 0x1c9c027872b008e 0x7ac27b40d581aa 0x32c4b982d50aa2 0x1db4322836b0e7a) (w 0xa3c42e866d0ce6 0x13c395833f008e 0xcc06a85b11612 0x4260e0857281ab)) (q (w 0x225a09ec3e10e6d 0xb3c16881ef03da 0x35423a813c833b 0x13c395833f0066) (w 0x1e7c26d4047808e 0x11c39d83ad0066 0x2da42f04033809a 0x1360df82c0808f))) (q (q (w 0x13e154898d0ef9 0x35615a82251081 0x1c9209ec9670e75 0x1bf44e541cb9056) (w 0x80e41b866e8403 0x2c8c036897f00d5 0x9e6165872d06aa 0xa060af816d133d)) (q (w 0xad628d827b0ad5 0x2a7c2d6851707cd 0x1143c542cf8b8a 0xc9635584a8863f) (w 0x11e419cc54b0b55 0xd061478724867f 0x168216ac26305a9 0xdb416e43438ef6)))) (q (q (q (w 0x13e2c8804e86d3 0xdae15382a90e51 0xb3e188836d059d 0x1ac1ba85690b89) (w 0x9cc042821c86ef 0x80e1018382870f 0x1ddc16885850c35 0xed6336866f0eda)) (q (w 0x4aa1dcc0cb0ca9 0x171a1e0c12f0102 0xb921e9c36d0f96 0x2832172c1fb06e6) (w 0x32c07143db838a 0x1c9c3af86510c32 0x1dbc1c143dd8612 0x8b4037824687c3))) (q (q (w 0xcf40dc86370bca 0x226402389c90676 0xc24393809f07c2 0x2c31f87550eee) (w 0x14cc1c488a90cde 0x1cfc17383dd051e 0x2e39580cb0e4a 0x1d6c1f6804900f9)) (q (w 0x163c06f809f139e 0xcec19e81b9037e 0x22642d0875f1392 0xc242d3872707c2) (w 0x19bc33987550eee 0x2c14785330712 0x1c94395873f0196 0xccc15788b08017))))) (q (q (q (q (w 0x2c024c72d0e56 0x1be0e089668017 0x10203ec68513a9 0x1bd443081eb0f26) (w 0xc2439382a701b2 0x37e39983bd088e 0x273a1eec76f0e85 0x125a1f9c899037e)) (q (w 0x1bf421e85a708aa 0xfcc32485ed0d26 0x111c31683bd03da 0x141428087330e7a) (w 0xfde2d986090d4e 0x29d206fc0cb01bd 0xeb43e8842f039a 0x57c1fb80df0132))) (q (q (w 0xc2439380cb02da 0x37e19d873708ee 0x7340fc87d10081 0x1cf42808861000a) (w 0x912020c0d901be 0x1db432082d31712 0x70410286490c9e 0x18cc020873b155e)) (q (w 0x14cc1ee833b128a 0xc2439382a70682 0x32c39f87250016 0x19b4121400b8e56) (w 0x195c3b686610eee 0xabc19986470b22 0x1cfc392800b0e5a 0x6e41f9400b8e56)))) (q (q (q (w 0x5c445840419132 0xc243968333055e 0x1bac3bf804081bf 0x90e19e833b051a) (w 0x7c43ad84650f7d 0x17842f389e10b1e 0x27fc0dc81bf013e 0x1d543bb88990ebe)) (q (w 0xfce0b889970cde 0x31c33787550081 0x280c12182d10706 0xa9c1f9828d050e) (w 0x1cac39f80df0e4e 0x2e00581710e4a 0xc24396828f1139 0x17b43388b048083))) (q (q (w 0x90e06583e081bf 0xa1e15d809f008d 0x117c2c2858d0d12 0x218c377875508ca) (w 0x14cc147866f0f7e 0xa360b88445160a 0x22640e0879f0e75 0x195c3aa85cd0eb2)) (q (w 0x1cb4393833306f2 0x1cac2e68825103e 0xc2608a859d15e6 0x1cdc0b880410e55) (w 0x2e9439640418612 0x32c1ee43f38666 0x4542ce8af307e6 0xc2406f873687bb)))))) (q (q (q (q (w 0xfce0e088988613 0xc241f983dd0e75 0x1c9439580410e4e 0xfb4345400b8016) (w 0x16844e4857d0b1e 0x19bc33987770c8a 0x1b5a020c7bf0712 0x304399873d1322)) (q (w 0xb7c28285010af2 0xcd40538a008613 0x1d0c3be876102da 0x19dc3cd89590712) (w 0x168437b87030cbe 0x178449d824687bb 0x29c04f81b907ea 0x163c15d82b90d16))) (q (q (w 0x1ddc2d089c90b0a 0x19bc136863f0eaa 0x14cc3df83890082 0xef4360857887ef) (w 0x1ccc1df8a770e7a 0x10943c987d0884b 0x9b4134830910c2 0xfdc0af816d06aa)) (q (w 0x14cc39382cb022a 0x99c116430985ce 0x17842be82470c6e 0x27c0dc83ed07ea) (w 0xaec15c868b014e 0x169c4e485850b1e 0x1d543bb86450b42 0xe0433786730c7e)))) (q (q (q (w 0x16cc173836d0612 0x14cc40d8727022a 0xaa41ee43098e7e 0x14cc184872d0b22) (w 0x1cfc40d87270682 0x1b1c14343098e4a 0x1a242c789e0850f 0x206c146872687bb)) (q (w 0x2c39283090e7e 0x9141328944851b 0x19dc32183890702 0x14e44f989d10e06) (w 0xa041c042658382 0x190433882450712 0xd04132864f0bda 0x70429c82cb0b66))) (q (q (w 0xb9c392881b0e4e 0x21243b042658e7e 0x14e4132872d0b22 0x1cfc40d87270382) (w 0x2c146873b0e4a 0xa06191802084cb 0x1cca04cc09908a5 0x26c21783ad108e)) (w 0x156439e428d8bd6 0xa453b857d12de 0xc2639983bf081e 0x3f78fa6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32038231518424479794610180),(5,9408659227292589367321),(11,8560226109437932511365),(14,125357748953229),(16,1540277),(23,972865490711093381),(25,1040449),(30,1044945627421900945),(32,309518259266313572249925582876),(35,14648101932350692278276),(36,837769590611378201),(38,1387137825308311557),(39,563003833450930196),(40,22971287808256118655918084),(50,222654191878160),(55,4612235514213554364461),(57,85837127614242209835155473),(59,315820089731014756425484306824383707717657),(62,1932100870896951318),(67,4685936921014551617581),(70,65289410742128095838478472),(71,1540282205959028806),(72,7674638256168252833925),(75,52174673558427725714604732584797896727),(76,125909115543704),(85,1254504710997364850692),(86,66497856833788126115897497),(87,15638241382),(91,140754468438189),(92,102816484261916),(106,11585127269531094720547),(111,1391665615533875225),(117,2398355981898612973593),(118,139102986395821),(119,6494001601654664929431),(132,3726535070953660391469),(134,47193313712719480935624310020183834636),(136,103366643761308),(139,37782953730599573693087772),(145,4686036000204541804589),(157,1031445275443740825),(158,1026889442705334308),(164,10805772439),(165,105014837387408),(167,3726535066005186781209),(168,14966800539),(179,1031445275443667077),(186,19344510362924130330935312),(187,29015916919841163728584720),(188,29016581061176261829951504),(192,123706736386205),(206,767553956484434837747664027652),(211,7010609527556060586133),(212,1540148),(214,31133566412664003778420771),(217,126456052408487),(227,2535571103424877847793002120101892),(229,15906676780),(233,15369412773),(237,12147916933),(240,12148121765),(241,1031427131153162388),(242,129757741424773),(243,99516675203221),(244,70126110063690805182267524),(248,1837537374759501869),(250,96218677280931),(256,126941823150920242999730206),(257,37782326356634788463640596),(258,1387164214124494893),(285,1058448727910678691),(289,2398355982999265476633),(294,102815948365981),(306,9408974479266505302041),(311,130870278536229392593797158),(312,1053944579265757355),(313,12819243169),(315,1396185707433091094),(316,42540468332700051591794601247952453662),(318,572025879065829424),(320,16980025501),(323,14648101932350692335620),(326,500933697721665696979864161875517336059936),(330,2361403943108284235792),(332,106114751766686),(336,1612345298226061350),(338,8560154036998742786212),(344,216057726263300),(346,16040902827),(350,126041880375618785197195284),(359,9445881522745041674397),(362,11437260579116543205398),(369,855784545655709849),(370,140200014897302),(377,15053106174030309466157),(382,1067482317055287450),(388,4103648848412146080679836399398826215359979524),(399,178277269964362418387454861316),(402,15348127970173423124512),(405,8117409660681015500948),(412,1153060607593390253),(415,1153060607928934573),(416,11543257137),(417,4612235516959917588512),(423,1765480877145907216),(425,38083524784860919274651664),(426,38083487868852574695440400),(428,1058452027922145455),(429,106115691405456),(436,140200283398310),(437,102266795630643),(442,140200551833744),(443,9445881510650145128592),(444,1396149973036736537),(451,1044940128051798161),(472,7969898772231560953956),(473,15705350341),(474,11843372700804451852310),(476,26598655675514100539138068),(480,8117414155484147122321),(483,267424367335060721241883443225),(484,1139536614571737276),(486,2287643992258494275606),(488,4021867642411983519772),(489,9445881486460889301147),(490,1630311),(492,15435636807),(493,1787984580960362514),(494,14611532742962956738636),(496,2398355982999265476630),(497,164384102629452),(505,1387164214258737197),(507,4103648845587151223854420787740181214489812996),(508,114912388489360),(512,869278850789572753),(515,1062973220876525708),(520,106389051217824415410790417),(524,1148520721598988442),(532,1612349146919657542),(536,9298059802902398820449),(538,12148121628),(543,12282405016),(567,12282290308),(578,1139536614571606173),(580,3911146645022182850576),(584,970660447901533819813868453904),(585,1482780),(586,100617462063256),(592,563003833450930212),(593,103366736641762396217810966),(623,990910678767444101),(629,8117409660681149743261),(635,15973802150),(647,1860053723763269682),(650,15495746963707577983021),(656,217710617993306),(671,1139539913710534820),(676,125907840114851),(698,1603350193733672996),(708,188574432247858),(719,1720444883556589623),(749,3689546993468761587716),(750,216056316706820),(751,27202085455049552476389380),(752,218255339962372),(753,220459195646028),(754,217706389553168),(757,2398342471100536193044),(758,3449141),(759,3514653),(760,3547417),(763,3252489),(764,3350793),(766,3219725),(767,213858098855952),(768,215507366297616),(770,220455168622608),(771,124826092376219787239112746),(772,224853215133712),(773,231455385731122),(774,237502699683890),(775,3481929),(779,3449113),(780,3514649),(781,208915598884965),(784,3350811),(785,3416349),(786,842273747243344016),(787,3547421),(790,463910897484873753),(791,1396149973036736550),(793,3252519),(797,3350827),(799,3416365),(800,3481901),(801,3547437),(802,3481969),(803,1396149973036711961),(806,4686035995256739479588),(809,15975335267133125206045),(812,3449143),(814,3547447),(815,3383611),(816,3416379),(819,3547451),(820,1153027620230865041),(821,4612172439626294001684),(827,3547457),(828,3219805),(829,2804229396312455528452),(830,3252549),(832,3449161),(833,3514697),(834,3514711),(835,216061149134924),(836,217710416576588),(837,3911142140323983622172),(838,224307486343244),(839,1396149973036736534),(841,3383639),(843,3468384241111873749024),(845,6715335505642343530632),(847,1783634368037486621),(855,3514721),(856,1148521271623344298),(859,3416421),(860,3449189),(861,1715930838434611236),(866,3449191),(868,197368243339286),(870,2548021),(871,279253417023684628),(872,1153061708111863998),(878,869299194305028256),(882,563017030208028722),(883,229256362475570),(885,940872212367713084998783737872),(886,12215083159),(887,26598766346968594762637317),(888,13577258555143807836205),(889,4538362961277378412566),(892,4612172460518357049369),(893,146090526637718666236546646020),(899,140754602672223),(929,175926223028269),(931,12986944727089064181789),(932,12986944725439058542621),(933,1540284404780687391),(934,1612345298024587311),(935,1482917),(936,1396170314471628838),(937,11476967556),(938,3416373),(939,208915598770235),(940,140754468831457),(941,3911115109376611991556),(942,77076068507949713904205980),(943,169328482099220),(944,169328750534692),(945,3481957),(946,196266785415204),(947,1697253593662491852804),(948,47189459978138878384724701075998933008),(949,11842953824254979899400),(950,3383607),(953,3383655),(954,2941285),(955,3416445),(958,169328750534676),(959,3121461),(960,37783433354950488090910740),(961,1441205211435089945),(962,106390084249006641569308697),(963,584366035965796955240942272669),(965,2656538328690782707716),(966,227057339220018),(968,12148048025),(969,15369281668),(970,3121467),(971,208923115102330),(972,11400484171913575448596),(973,3547445),(975,16980484325),(977,572010482949873689),(978,139104060145821),(980,130857387729062),(981,129757741818020),(983,3383679),(984,129757741351045),(987,563017031013466160),(988,1482900),(989,37783433305411993916342304),(990,11843246596168339816480),(991,4612172457769041264672),(992,93091014591345406813380624),(993,12282282136),(994,3911115109377417396240),(995,14093884496543291498551),(996,127555161317512),(997,14966554779),(998,3137889),(999,15839568073),(1001,15369576612),(1002,127008962543789),(1003,15369576621),(1004,1031421083302281352),(1008,12616892440),(1009,3023205),(1010,12953460894),(1011,37783433354926297895436300),(1013,106115154436246),(1014,12282257558),(1017,465518653890705178656339263620),(1018,1153061708312879287),(1019,1387138925356941332),(1020,824255499839234184),(1022,106389051208817216625811481),(1023,140200686051478),(1024,208915598639163),(1026,16980025517),(1028,140754467790941),(1029,139103792046253),(1031,103366643687583),(1032,104465886814352),(1033,1715941283929243707),(1034,12986944727088527310875),(1035,140204712665245),(1036,1153045213423935648),(1038,6369444187942954241130943197143090),(1040,1031445275444060308),(1041,140200283398294),(1042,140754468429981),(1043,1720444884831969342),(1044,95118897062024),(1046,16980484269),(1048,1153060608600219836),(1051,1878069770264682516),(1052,33549388792942766262992900),(1053,869289846979715208),(1054,554002134572900388),(1055,12482699315),(1056,11585127269531094761514),(1057,1612349146651205670),(1059,1657384043010400304),(1061,3911146642273739325470),(1062,208915733127276),(1063,1908935),(1064,1657384043010195473),(1065,1657384043010334737),(1066,767553956484434837747999571972),(1067,1603340847884836900),(1068,1842025578270933025),(1069,131403519107230),(1071,824254399589310608),(1072,15571132549),(1074,208915598770275),(1075,4612172462716038299684),(1077,4612172442925231693872),(1078,127008962379942),(1079,562985691509088301),(1080,1044961021121560709),(1081,12483518615),(1083,12752183459),(1084,129757741654180),(1086,175926222888992),(1087,1441187619047448601),(1088,12986944727638820331552),(1089,15503704247),(1091,3800484171886946000916),(1092,1612358492500041801),(1094,12986944727637813362713),(1095,12282257560),(1096,563009333223882800),(1097,563017030879019056),(1098,99517413490845),(1099,16624427273292065200537604),(1100,169328482099236),(1102,2398342472200047820825),(1103,4612235516962333802532),(1104,12752183471),(1106,1396146124611698710),(1107,26598323611591230288461832),(1108,26598766324441800062976008),(1110,842272647731773588),(1111,2398355982999265525792),(1113,16020111928430140967780360),(1114,1711437685778554909),(1115,1711436584387567645),(1117,16624685518704097037041672),(1118,188026622509126),(1119,1044945626281066649),(1120,10330573028282805157896),(1121,213857293451268),(1123,1540284404982284358),(1124,1387141124380196884),(1125,127006143783075),(1127,7674638256168789745804),(1128,106115691372688),(1130,1044961020786016365),(1131,103366643761215),(1132,562166742929010381615983158689588224147472),(1133,4685950428514630352912),(1134,855787295844057244),(1135,1058450378654703789),(1137,972888031169290388),(1138,1058441031329284259),(1139,855787295844180131),(1140,13135468948546837192740),(1141,140203706007647),(1143,869285998554652805),(1144,1540282755513245721),(1146,633902377437140877206304964765),(1147,202324166148144),(1148,1720444884832018494),(1151,69825901371465),(1152,76472675527300427052908684),(1153,1720444883556614203),(1154,1720444883153961019),(1155,4685936921012739637293),(1156,3468384220218468253716),(1157,131407546204334),(1162,9445602263833748283552),(1163,66497782988262836897218700),(1165,2398315447853504561184),(1168,195720251220004),(1169,945824576729559535426574991376),(1170,1720497661725851751),(1172,210564664803378),(1174,7748194942241065201893242218725392),(1175,210015244214319),(1176,115463853326514027334213663),(1178,162180246945796),(1179,1441205211435089949),(1180,12986944727638819971089),(1182,3911115109377887330308),(1183,12752183319),(1184,1396148323769114649),(1186,1783461189653897241),(1187,227055057289238),(1188,1720444884832051262),(1189,1860053719669055523),(1190,14093884496544365240375),(1194,3726688208735562776580),(1195,1603340848153272388),(1196,96725650673923516201844767),(1197,1783460091014864912),(1199,169882935853115),(1200,4612235516959112183844),(1201,563017031013466192),(1202,1720444884832075873),(1203,563017030543646756),(1204,572025879535648816),(1206,170980367073302),(1207,1697253590914048327684),(1208,1040437629076840592),(1210,1387137825643929625),(1211,1603338098971156525),(1216,3023169),(1217,1441205211435032607),(1218,209465153175602),(1219,160951247718107398530203254788),(1220,10330613560679719968788),(1221,3800358059550829625364),(1223,1860043276859023382),(1225,1391668914605711385),(1226,1153027620096704657),(1230,227055460089926),(1233,13134568224772871266377),(1234,4686026979260921790480),(1237,12986944728738331959328),(1238,9445602261084298027165),(1239,572025879401390128),(1240,7221072671868525058069826462589026),(1242,208915733127269),(1243,7121298999746992914589),(1244,12101528031498965950472),(1246,563017030409257008),(1250,4685972943763988004880),(1251,311980537269035558754561761303),(1252,25502392427),(1253,114852564954773951252668446),(1254,572013783632511049),(1255,762587084164157736837386993668),(1259,563003285842886726),(1260,792313665255936879660489957424),(1261,63477776684811899490650628418270101592),(1262,1603350193599184932),(1263,37782916796570231655292976),(1265,208915598680141),(1266,208915598630941),(1267,208915598680155),(1268,12148121757),(1270,1711436585126076507),(1272,6752080356856761720880),(1274,14646867932857311076356),(1275,3579064705554131116063),(1276,4612176960269157015582),(1278,572025879065829412),(1279,208915598762029),(1282,1540287703718494281),(1283,1459221259950268425),(1284,106114550341789),(1285,14499379551409602207748),(1287,4612140932570844381229),(1288,972864940955304072),(1290,175928370536465),(1291,175926222757905),(1292,106390158035981287140491293),(1293,1148557008100139198),(1294,1040437629077037209),(1295,1585336894333091913),(1297,208915598762085),(1298,1876133),(1301,84628054328772927114387461),(1302,10403119255),(1304,1044945626281050265),(1305,11437553315291882373142),(1306,1715941283929563174),(1307,1724948484660699181),(1308,7121298999197237100701),(1311,1720444883153936439),(1312,15369576629),(1313,125907571703941),(1315,208915733127213),(1316,66497856833787026402918545),(1317,1031438677367636101),(1318,1044931882184147077),(1319,127555161342085),(1321,17114259631),(1322,9408681751338913300631),(1323,12148031637),(1324,7563903741933061734533),(1325,12987512183940916576288),(1326,563017030879166514),(1327,12282282143),(1328,32040260867454665727688722),(1329,14611532742964030513249),(1330,130857454854307),(1331,15827743316089602908192),(1332,1139540462862295197),(1333,12550856879),(1334,106115422937254),(1335,127008962560166),(1336,9335115471768325185725),(1338,10872922261),(1339,127008962560183),(1340,125907370434662),(1341,972877585808826513),(1342,169882935984220),(1343,12101501009900731940932),(1344,1153060608599883949),(1345,7969813179097481904264),(1346,9335110950025614958756),(1347,140754602934335),(1348,1711436585126076493),(1349,1711436584656314445),(1350,66498041368780108037496965),(1351,1067482317055295675),(1352,6936818041063988297868),(1353,8707709976289488380037),(1355,1139531665762648205),(1356,154484940767252),(1357,1139531665762648237),(1358,1396185707433091110),(1359,140754468577468),(1361,2398315446753187569689),(1364,1720444885033295934),(1365,16913301613),(1366,463926290513543213),(1367,463926290647785517),(1369,1067481768238817443),(1370,1396146123604959251),(1371,4612172460517820334109),(1372,2398342472200047796249),(1374,11437229051169768382483),(1375,1153060608667033787),(1376,84632813588743944178704389),(1377,12147957797),(1378,1765446791144415257),(1379,11806353092076055748637),(1381,7121298999746992775321),(1382,208915598368813),(1383,1711436585125912605),(1384,208915598516253),(1385,11437229051169701388310),(1387,37782953672035733153759259),(1388,517282373208643998531950594989183690227742),(1391,1842001386934575125),(1392,7121298999746791448729),(1393,12101528036447305146436),(1395,1860035029313708057),(1398,140754468438044),(1401,14832074780),(1402,127557375934609),(1403,16980459741),(1406,56826376431345803499569292),(1407,8670406613290803642398),(1408,140754468315293),(1410,1441205211434950681),(1411,139104127385773),(1412,16980484140),(1414,140204712960225),(1415,13422501913),(1416,140754468815036),(1419,140754468774093),(1420,208922041360443),(1421,139104127590604),(1422,139102986404013),(1423,139102986281117),(1424,9334831692205846110229),(1426,99135348699158055144202310),(1427,15369281580),(1429,139103926198429),(1430,1148547113099509926),(1431,120960776175637),(1432,8301890619914446938260),(1434,140200014717072),(1435,125907236135076),(1436,972885832146034824),(1438,175926222970927),(1439,102258943975479),(1440,106114550341785),(1442,8560329687830308790408),(1446,56826413320329801267052684),(1449,16979959965),(1451,109959686447201),(1452,1482905),(1453,824255500577439880),(1454,11879686302),(1455,779214005940240520),(1456,13208332681418425802787),(1457,1540279455770124307),(1459,7416329789343385321605),(1461,16019927483509051410784274),(1462,208915598639149),(1463,972865490711117969),(1464,15385147560757058314260),(1468,1031443075414147225),(1469,10872889493),(1470,127008962437256),(1471,32039854976014855776124937),(1472,11437661439066603184166),(1473,26599061548916969174122513),(1476,1324114368627302439),(1483,1441187618107924497),(1484,169328347611155),(1487,1396183508611162134),(1490,1139536614571597981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472778,get4 s2472778 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472778 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120c06c80990519 0x19cc3228171051e 0x1cdc1408727160a 0x178c35084708133) (w 0x11244d5888108aa 0x1f3c399428d82e2 0x147c2928535051a 0x1abc5d2872d0132)) (q (w 0x2c3439b8b050cea 0x266241859d022a 0x14425e8ac10e65 0xfa41fe881900da) (w 0x12641f3818100d6 0x17142e386d10ad2 0x4541bf8331066e 0xfac1d28050851b))) (q (q (w 0x1b421bfc4d90af6 0x206447a83e706e6 0x15841bf87330896 0x57c0b686090daa) (w 0x89c111828d02ae 0x215c12482450e7a 0x1d8c3228671051e 0x193c2f686190c82)) (q (w 0x147c39687610ca2 0x16cc2e68759059e 0xa360e08483022a 0x1ac4110828f078d) (w 0x37c3b042cf8622 0x1cdc0e082cf0e5a 0x1c9c04c873b051a 0x26439d852f0502)))) (q (q (q (w 0x2e005872504ca 0x25da04cc9810de1 0x168206fc1c10eca 0x19bc3b68777173e) (w 0x922132c3830cda 0x180415885dd15a6 0x2e0c013809d023a 0x19b43b688a901c6)) (q (w 0x19c430b866f0c7e 0x1ccc22381630712 0x99419d833d1482 0x19bc3bb85a70196) (w 0x58c395828f0712 0x1c7c39f85330e4a 0x19c443e40278e4a 0x2943af811d8bda))) (q (q (w 0x58c39580270e4e 0x9e392800b0e3e 0x92412381bb0459 0xcec19e8609008a) (w 0x32c34683b50c76 0x118c31f87771446 0xe243df866f08d6 0x14e40b1828f10de)) (q (w 0x111c025831e845b 0x8b439d42478492 0x1cac38f873f004e 0x153a013c00b0e4a) (w 0x2ae4396422d8806 0x262c39e42818e56 0xa3628285010e66 0x38a158cb0f01c5))))) (q (q (q (q (w 0x190419d833d048e 0x193c45986cf0c32 0x1cec1f981c10ca2 0x1c9c15380a5161a) (w 0x147c2d782810616 0x1734065875908ea 0x91e14781630e56 0xbd43c5833105a9)) (q (w 0xf1c1248221008a 0x77439d852f0de2 0x1cb418582c9036e 0x1d2c454809b0146) (w 0x32c2228989113a 0x1db414781630e56 0x19bc31f866d0d26 0x19cc32286710c2e))) (q (q (w 0x7761238737160a 0x1c9c140c0a51311 0x2c14338861703ba 0x1cac38f82470e6e) (w 0x9e013800b0e4a 0x776400877f0ef9 0x1d543bb82870d3d 0xe24551866f037e)) (q (w 0x10fc39383410a66 0x1c9401380d90e7e 0x91e005871f02c6 0x1062143c0d9087d) (w 0x1904122822107a6 0xa3c0e082c10c9e 0x147c193879f0e76 0xdec23a87590b5e)))) (q (q (q (w 0x1da167c7270e4a 0xc243ae85050e0e 0x1d6c28485251622 0x3a43a38749018a) (w 0x185c32286af01c6 0x19cc33a81b90e76 0x2a8c0a786ef0ce2 0x1cdc222828f160a)) (q (w 0xa1c39380a5059e 0x1de38f81630e4a 0x3143ad852507ed 0x3a439d81b70372) (w 0x53c3778aa301c6 0x1d241438727014a 0x185c32286af0e8e 0x2c1433886730cea))) (q (q (w 0x173439b8445051e 0x1c7c0b1824700ee 0x2e013800b0e4a 0x1bac2438a670e01) (w 0xf82013c293150e 0xa2c1498027112e 0x219c4ef81c5037a 0x5c41538449081e)) (q (w 0x1de052875e804f 0xbb4085845b0871 0x11dc195872d0b22 0x93427540e98e3e) (w 0x2e4024414f88ee 0x27401489868093 0x38c07383830146 0x7bc0f686130cda)))))) (q (q (q (q (q (w 0x32c1de862d15ce 0xecc3ea40a3888e 0x2e628084f50ac6 0x75445688cb14ad) (w 0x91c59f8264848f 0x28c39e80b91556 0x1cac065823f0092 0x58c39983bf0e7e)) (q (w 0x69c4564049886a 0xcc4199872d060e 0xeb428288d48147 0xe0c1da873b04ca) (w 0x10d40b180490146 0x1cfc0ea872b0196 0x242c1098a928093 0xedc43087d50046))) (q (q (w 0x53a05cc1d700ba 0xe45b341818302 0x1cdc01387330073 0x2e439d8aab0302) (w 0x1402e81d71522 0x2c186824d14ea 0xccc39685c50e7e 0x2b3c4e540278662)) (q (w 0x1bf41c489e513f2 0x2943af85ed0ce2 0xf8419e80270e3e 0x2b642d040b98e7e) (w 0x164433087770cda 0xde439686570eda 0x1c7c39b8027029e 0x55c0b1815f02e2)))) (q (q (q (w 0xa9c065800b0172 0x2c02487270e7e 0x32c36740278e56 0x1c9c39680a50666) (w 0x1c7c05b8321061e 0x2c39580271602 0x12606c8494804f 0x25422b80a7038d)) (q (w 0x20042d081a30a1a 0xbac176877d0ec2 0x19bc32f87550eee 0xaa42c883830cda) (w 0x8a430386f68173 0x16444e485230992 0x6dc0ec813c834f 0x1ac02c829f04a6))) (q (q (w 0x146c28b85670e7a 0x60424d413d8da2 0x8a6312806900ce 0x13c17881ab0455) (w 0x168431c89f908ae 0x197c37e80651392 0x17ac32485ed0526 0xaa42c8877d03ba)) (q (w 0x68c33382f0809f 0x131c22b84a10c1a 0x180435185dd08da 0x6ae15485910c12) (w 0x147c55581d904a5 0x1774263878c848f 0x168414986f70c02 0x9ec39e82470082))))) (q (q (q (q (w 0x15440358377052e 0x245a020c73f0b22 0xf9c02f80410322 0x127c39681150b8a) (w 0x4f42e3849908ee 0x16442e385c50932 0x1772020c73f0e5a 0x64630087c5034e)) (q (w 0x64450a84150f79 0x11143dd846508be 0x29c04f80410e6e 0xcd419b804f0136) (w 0x8a439685910552 0x1cfc0248727047e 0x171c24385c50aa2 0x8bc20c40418662))) (q (q (w 0x9e40368a2d00d6 0x1cb416585b306aa 0x92c20382b08323 0x208c20c82f70182) (w 0x2941f383d300b6 0x126403587270e3e 0x44086405b8b8e 0x4362f1875b0c3e)) (q (w 0x2794155846b055a 0x1ddc41b82bb1392 0x2a8c33786230eaa 0x3640c8825f0712) (w 0x29541724191814a 0x4449e41a7845e 0xaec16089c913ca 0x188c3aa8777023e)))) (q (q (q (w 0xf9c02d83e90c2a 0x92e393871f014a 0x92c28d87cb0831 0x171c24c8191027e) (w 0x1c9c38f83310b8a 0x36439681a70092 0x111441b83248323 0x13a125c0a508d2)) (q (w 0x644027c335066e 0x1c7c052824b0e6e 0x8fc2e384870082 0xcc439f80490e4e) (w 0x29dc1ec84368083 0x1f4c39983bf088e 0x1bf430d873b03b2 0x1df432485ed0d26))) (q (q (w 0x17c48b41918b22 0x53c23b827987ce 0x1eda13dc71f0e6e 0x1ac02c829f048e) (w 0x26c13d851b0ace 0x154424384990322 0x12439385c50b8e 0x1cfc2c8833106fa)) (q (w 0x58c38f814f0e5a 0x1040ab81710e6e 0x64422a846c8083 0x40408f419183ba) (w 0x1d6c28d80110832 0xaac156846b00b6 0x279415d82030e6e 0x1c7c052824b01d6))))))) (q (q (q (q (q (q (w 0x272424381a70452 0x1ddc30b85c50b8e 0x19c41b686230eaa 0x2e41c1872d0cde) (w 0x124393823f01b2 0x2c01380410e7e 0xe0456b85a08023 0x197c33886fd05da)) (q (w 0x1df40ee86490bda 0x9e202dc2a90b22 0x17142e38499027a 0x182a075c72d0b22) (w 0xe0414589cf034a 0x197c2f6866d0ec2 0x29c15485910cc6 0xdd4075413d80b6))) (q (q (w 0xbb4080812900b2 0xaa402d809b027a 0x11dc0a7872d0b22 0x5b40b8871f0e6e) (w 0x440ab816302be 0x1cfc02487270082 0x1d62008c0270016 0xf9a013c33f160e)) (q (w 0x2c0088af70672 0x6dc02182528083 0xe241608125050a 0x1acc33b879b0c4e) (w 0x146c2d5845d0952 0x121c22280410a86 0x58c19885c50b8e 0x1cdc580871f014a)))) (q (q (q (w 0x444028727004e 0x1d543be40418016 0x104024c7830cde 0x29439680270e6e) (w 0x2dc393871f061e 0x2c00888051602 0x9e0ea80a28023 0x3c39d8aab09b1)) (q (w 0x8743c5828d001a 0x7ac22382850526 0x19c416980e30712 0x943b686190ec6) (w 0x1924328864f0bda 0x106153875f1166 0x26c0528b310e3d 0xcc406580410147))) (q (q (w 0xccc396833d0676 0x2c39580270e4e 0x1063cc875e804f 0x441bd80270bb1) (w 0x1f4c04d82b0804f 0xabc39d872d03c6 0x1cac0658647076a 0x185c336876d03aa)) (q (w 0x2de39f83830ce2 0x9c05b82430e4d 0x177a013c72b0016 0xbac40081a308ae) (w 0x19843bb889905da 0x29c04f86570eaa 0x27a4393805b0d1e 0x1cb42c88333055e))))) (q (q (q (q (w 0x1c7c39b80cb029e 0x55c0b1815f02e2 0x1cfc005872b004e 0x21fc012876a804f) (w 0x297c060833116be 0x140fb87ed10ee 0x1c7c04d80bf02c6 0x2de0ea8895058e)) (q (w 0x1cb2075c1a70301 0x13e11f80eb009e 0xae4149894b139d 0x1c0c33b879b0712) (w 0x1a5a0c0c2a90dee 0x1cf40d583bd0526 0x1ccc1df844714ee 0x1684298868b08aa))) (q (q (w 0x16440c088011392 0x6042d08aab0fae 0x1cb42c88335066e 0x13c053809f01d6) (w 0x2dc39380d90e3e 0x14a027c49f0e7e 0x17ec090811f08d6 0x341aa88c3027e)) (q (w 0xa2c14982ab055a 0xe2416082bb01c2 0x19dc3cd85f10c4e 0x240294181814a) (w 0x11ac231820080a7 0xcdc0ee85eb0bda 0xa4c1aa41a58efa 0x271c1c441a78516)))) (q (q (q (w 0x2940d286770302 0x11ac155810c8303 0x188c3aa88370576 0x69c1c48aa30cde) (w 0x2940d280c50192 0x111c3e98732818b 0x16142d089091556 0x17e401640c98e7e)) (q (w 0x111c1fa80090d1a 0x17bc071811f0242 0x22cc15d86510c32 0x7645554009814a) (w 0x242c280c90b42 0xa4c0d3813f028a 0x279406280a5034a 0x8fc0c087031392))) (q (q (w 0xab45bf40098e7e 0xaec23580e10556 0x19c43aa88370c2e 0x241c48aa30cde) (w 0x1c0c4e489e5018a 0x16cc02780a50302 0x2dc39382cb047e 0x176439f800b004e)) (q (w 0x642004c01106f6 0x17b437e85a10a62 0xb639f85910efa 0x1c0c3cd894b0ec1) (w 0x29e2027c2a90dee 0x7643e981ab077e 0x20042d08aab0a62 0x178439f8591009e)))))) (q (q (q (q (q (w 0x19e401680a7013e 0x1cb419a8945158a 0x5c438f8737029e 0x55c0b1815f02da) (w 0x9c05b87270012 0x27940e340098016 0x3ac2238a2b0e3e 0x168455587d30e66)) (q (w 0x161415582ad036e 0x8fc06c82bb0582 0x185c4e480a30e7e 0x19c41b687550eee) (w 0x2e41c1872d0cde 0x9c05b8727047e 0xb6004873f0016 0x1d8430e81a30bc1))) (q (q (w 0x1c0c349879b01d2 0xaa42c882eb0dee 0x13e38f814f0e5a 0x27242d08457022d) (w 0x4f4176804f1002 0x26c1548591093e 0x1cb402d809f014e 0x36c06e871f029e)) (q (w 0x1c7c0a7872d00b6 0x55c0b1815f02da 0x9c05b8727005a 0x1764004873f0016) (w 0x2014004c01106f6 0x1d1c57f40278016 0x11745798af7095e 0x185c39686ad01da)))) (q (q (q (w 0x38c19d833d0666 0x5c42ce80cb0772 0x2bdc076402d888a 0xa32027c30f11be) (w 0x183202dc80b127e 0x1d1c3e285990982 0x19443cd86af0e92 0x1cec2f5877d0526)) (q (w 0x5c458f871f00b6 0x1cdc016872b088a 0x14a02dc7270552 0x1abc2fe81250e92) (w 0xa4c32886010bde 0x2bcc2f5877d114e 0xcd419b805b08ba 0xcc4027872d0552))) (q (q (w 0x11140b8859d047e 0x173439b80270e4e 0x14e00580110012 0x1cb2027c36d009d) (w 0x1cac029804f0092 0x2c0138727005a 0x4400485cd0e6e 0x167401387271642)) (q (w 0x262a004c00b0012 0x104c491400b8196 0x50c34740118816 0xb654180fa804f) (w 0x16dc2de825f1349 0x13e3cd82bc8093 0x14e222848d11e1 0xd2c17582670b71))))) (q (q (q (q (w 0x28e004871c80b7 0xe2205bc3ab07cd 0xd6c54740b982d6 0x3261548204818b) (w 0xe041c1815b1395 0x154c21440db93ca 0x3a62418a6881bb 0x3ae149828b02ed)) (q (w 0xd3417681410b75 0x199c32e881c81db 0x8f40da410d855e 0x47e1268714822f) (w 0x39a092c67d0d21 0x1e3209ec02902de 0x165c4a641418b22 0x53e45e82e08287))) (q (q (w 0x219c41e8587113d 0x9241f884d882b7 0x6bc27b415f8a76 0x5b606583cc82c7) (w 0x1f4c28288610f25 0x1f144e58b9682df 0x5c64e489e515a2 0x16e404981a11071)) (q (w 0xd2413b8a9d1082 0x2049c05b0026 0x16e428981a3012a 0x16c009884105da) (w 0xa843ba88568303 0x68651b8aa88323 0x210408181050df5 0xd6a0d2c59705da)))) (q (q (q (w 0x69e1cf8397032a 0x86a0d5c46916d9 0x2e620e3c03f0a06 0xbcc2d041d5813e) (w 0x2c448041e38b46 0xbb43ca85a08403 0x8a658d85aa8407 0xe7c1cc83610fc9)) (q (w 0x31c0ac80e2847b 0x5662cb87c6818f 0x2b2a121c2a905e1 0x2de2123c30306ae) (w 0x3c43f5424b889e 0x7343fc40f19682 0x2714024857e84f3 0x119c256841102ba))) (q (q (w 0x103c50c8a1f091a 0x9ee18d8a808093 0x24a0c0c5970301 0xd8c50d42878b2e) (w 0x70429c815a851b 0xe64151835a8557 0x236a156c305034e 0x139c28342b181ba)) (q (w 0xb0627d873c857b 0x6ca167c4fd0e79 0x140c39e41b389ce 0x7fe0ff873c85ab) (w 0x1cf2170c5650e79 0x15a439e42e58ac6 0x7e60fc873c85e7 0x1cf20fec1fd0e79)))))))) (q (q (q (q (q (q (q (w 0x29bc39e430792e2 0xc7e465873c8613 0x1cf2192c86d0e79 0x2d1439e432b89ee) (w 0xcde596873c866b 0x1cf219cc8830e79 0x287439e433f8f52 0xd2e5be873c8683)) (q (w 0x242a1a6ca650e79 0x71c39e435589ce 0x58e0b1873c838f 0x31215ac4e70569) (w 0x93408840c5951a 0x8dc0fa41118462 0x8c60ff81c683eb 0x8de1c882e30fc9))) (q (q (w 0x69a1b9c8d10739 0xd6c17b41a7860a 0x7cc061893486eb 0x20421bbca9d04ee) (w 0xd7e5a0819506be 0xdf601d88d11021 0x108c215835f01fe 0x69606a81a486ff)) (q (w 0x2c42192c1ff0649 0xf54125427b84f6 0x267420582b08497 0x258c14482910ee6) (w 0x21342ab89af0dee 0xac61de85330b16 0xe0620c8a2d1045 0xcd616a803f0669)))) (q (q (q (w 0x2dba1c1c44f0059 0xabc0a043ab832a 0xed628288708283 0x105a1dcc2b50b95) (w 0x4961f583a7024a 0x95e11a854104ad 0xaec15c80a107b5 0xf1e01d8b34874f)) (q (w 0x80c1a1813501d5 0x24a075c59110d6 0x1bdc3b6865f0f5e 0x164440081dd0c9a) (w 0x76412840938552 0xa741898396826b 0x7ec07787ea8687 0xa7c59a40ef9682))) (q (q (w 0xf4e22389b8879b 0x1cda1ecc44b0e6d 0x64c39b43eb8ba6 0xfc62e887368327) (w 0x1cda1fac5cd0e6d 0x113439b43f788ea 0x101e23e87368807 0x1cda0c6c18d0e6d)) (q (w 0x11e439b441188ee 0x108e23d8736882f 0x1cda212c4730e6d 0x12c439b44298932) (w 0x107620e87368857 0x1cda21ac4b30e6d 0x114439b441b8836 0x6660cc8736887f))))) (q (q (q (q (w 0x1cda0c3c1870e6d 0x66c39b4185830a 0x65e0cb87368337 0x1cda225c4bd0e6d) (w 0x12e439b444d896e 0x115625a873688a3 0x126a22bc4bb0e6d 0x127c20f4463893e)) (q (w 0x114e24f8452883f 0x137a236c49f0ba9 0x112409e4471889e 0x8060c58200827b) (w 0x3b2239c1391261 0x165c02d40ed8b2e 0x80e2c8820280b7 0x86a23ac3f70b5d))) (q (q (w 0x1094225447783f2 0x2de05b83de88f3 0xf7e20e819b08ad 0x11ee2ac82890afd) (w 0xb0a23ec9ad1229 0x7fc19f42c3862e 0x5e603a8178867f 0x8a658b83f70451)) (q (w 0x1cba245c67d0d11 0x27409044958b22 0x219426b409d820a 0x193c2f687630dfa) (w 0x16443c044979132 0x61c0cd806a8933 0x127e0a382f88937 0x96412880810295)))) (q (q (q (w 0x12860aa844c8297 0x129e08281070eb5 0x1f92254c7e50739 0x12c61cb8399101e) (w 0x2a22259c4170b55 0xfdc2d544b583e2 0x10242b789b0896f 0x2d7451282a48973)) (q (w 0x2bc1928a5f04ea 0xd4a13ac1ff067e 0x31c072804100ea 0x2943af86510c32) (w 0x29b2020c2cd04d2 0x5e4072407583fe 0x113c07f40c781c6 0x1d3c16440e3807e))) (q (q (w 0x9a60ef83b482f3 0x29d2152c29b1681 0x47e38c8713023e 0x16ba067c0cf0871) (w 0x238a164c3f707d6 0x127422842cd887e 0xcfe20e844a864b 0xc9a1a9c1ff0655)) (q (w 0xef40a743b5847e 0x1aa0a7c27503ee 0x1ec20c2c197030a 0x7343e9427583be) (w 0xfe404480fe893b 0xec1b944bb885e 0x100a1b9c21501de 0xd4c2b683e5083e)))))) (q (q (q (q (q (w 0x7c00d809101fe 0x1a41a08335000a 0xce41b18307032a 0xdfc53885b08123) (w 0x2aac33543538672 0xdfe393872d0e7e 0x11b420180ff0136 0x1cca1f2c34b00ea)) (q (w 0x19142958577081e 0x186a25ec73f0dfe 0x12f439f89b5092a 0x2c407f84030e76) (w 0xcd41f2823d065a 0x145c1a9834b00ea 0x7240b185510ada 0x6dc19c83630122))) (q (q (w 0x1d3c183819500d2 0x1d601d830680d3 0x1d410a406980d2 0x1a60ff834100d2) (w 0x85203ac2750009 0x24611b82db01e6 0xa8439d879700e9 0x251c37b86f30d92)) (q (w 0xaf20b1c441077a 0x58c39f85a900ea 0x1f9410f83950e66 0xb7c06080d301e6) (w 0x1a404881eb03ee 0x2dec200407581e2 0xec10a81f705b2 0x113c03a88d10722)))) (q (q (q (w 0x8dc1be821480eb 0xeac42f80f88123 0x7dc5bd40f19682 0x2440fd807501e2) (w 0x24615280ee80eb 0x34c16c866900d5 0x2dec002803501ea 0x1d404881fb03ee)) (q (w 0x1f941c582e281df 0x1d4048823d06e6 0x10fc07e407581de 0x234416d4091807e) (w 0x3be03a82090076 0x3bc07a87ed16f5 0xaf2077c7eb1682 0x143e48005039a))) (q (q (w 0x34c3f283c300d2 0x1d407f801f01de 0x6420b1c37d06be 0xaf42978a4f03d6) (w 0x6dc03481d70e4a 0x1cec06987e50786 0x7360778075144a 0x73400282bd0f91)) (q (w 0x1f940b180f3144a 0x1d403480ef01a6 0x27f439f40d38786 0xbd41b483050e82) (w 0x6dc03481b1035e 0xd5c03a8a250e76 0x113c53580f081df 0x1d40778005003e))))) (q (q (q (q (w 0x38a077c0d30e66 0x34e069873306be 0x2dec0e488870e49 0x1cec03480d30136) (w 0x1d3c39382a9144a 0x1a6077872d00ea 0x293203ac2a9110d 0x6043be40d3806a)) (q (w 0xa5c5ad40ef8ec2 0x3ce5b18b6a81e3 0x58e37887e312ed 0x60601d819701f9) (w 0x6be174858505dd 0x6c608381030f89 0x7361db81df0045 0x14642018b3909c5))) (q (q (w 0x8de20e82bc8413 0x2cd211ec3bf059d 0x1d041e381f71052 0x9d603487310066) (w 0x85406982bd03fd 0x1d041e6803503ae 0x132c03487310066 0x73402b8b3481a7)) (q (w 0x9d4019874116f6 0x1cec01a80690e62 0x15c03540d381a6 0x2dec1d78a110046) (w 0x75c07880d3089e 0x8e13a8005006a 0x113c1d7808d005d 0x8c41ea803500af)))) (q (q (q (w 0x1cc40198741166a 0x100c017408d80d2 0x14943e2402f832e 0x1d1c423847b028a) (w 0x1b5c1c284ad0e92 0x5ac4a3866d0d52 0x15407a871f0182 0x58c39d81cd0102)) (q (w 0xa3c5bd81db0e4e 0xef403680350006 0x110c20780690e62 0x2343998725005e) (w 0x2dec52c402f8046 0xefc19b800307ce 0x1cc40198741011a 0x7fc10a808300d2))) (q (q (w 0x1d0459a8035005e 0xe03487310066 0x1a641d0860f14fd 0x9c428c814f09c6) (w 0x8541a581b5077a 0x2cd401d844306d2 0x20619b8116805f 0x6d4017820904e1)) (q (w 0x8540458733057a 0xec10d884f0102 0x1d045298369166a 0xbe03487310066) (w 0x2d6404d80750e4d 0xbc22780e30762 0x22c002872d0102 0x86c10a8369109e))))))) (q (q (q (q (q (q (w 0xec529872508de 0x1cc40198741166a 0x11bc1b4402f80d2 0x1a439880330e82) (w 0x8c001802e8103 0xbe1938b108007 0x11442d5841b1565 0x1eda045c02f080e)) (q (w 0x65c045408d8b22 0x44c02181288117 0x1b8c05886430492 0x22c0c48b2b0de2) (w 0x1ccc046873f005e 0x1cc439681b7051e 0x1c9439d852f00ce 0xe1425284a28117))) (q (q (w 0x1a4c32286710afa 0x236324864f0bda 0x23415f809b01c5 0xa3c0178b2b08a2) (w 0x14bc39682a9036e 0x30419887250e76 0xeec1c38af50fda 0x170404582d50582)) (q (w 0x154443b85bf05ca 0x2cd451287270656 0x1cc4019874103ee 0x2bf438f402f80d2) (w 0x80c3f3809b0236 0x1cfc19485910cd6 0x8741c38083005e 0xb942e0808b05aa)))) (q (q (q (w 0xa3c19585510b7e 0x2cd401d8067036e 0x14bc39687270552 0x7dc3928a250e76) (w 0xcc3a088770662 0x100a017c0690e62 0x113c399408b82c6 0xe12045c08b011b)) (q (w 0x19dc04580ff02ae 0x215c03a86bf0136 0xa3c43b8331005e 0x2cd401d872d036e) (w 0x1cc439380330e82 0x289439d852f00d2 0x15c399402f8e4a 0x15e0cb83d502c6))) (q (q (w 0xb541c280990e65 0x7fc19c83870662 0xa3c0ab819700ae 0xcc3a08b350076) (w 0x14202bc0690e62 0x9240b581610446 0x1adc1c2815f048a 0x1b8c36c86770c86)) (q (w 0x234297828f0de2 0xcc3a08b3500da 0xce419880690e62 0x15c07f808b0806) (w 0xbc0028007003e 0x1d3c51287270e76 0x1c943968003036e 0x1d0459a803b0046))))) (q (q (q (q (w 0x1e03487310066 0x1b6c39988f7002d 0x25dc29786b90322 0x82c393873b07aa) (w 0x1d3c51281eb03fe 0x6dc00383690102 0xcc3a0828f0006 0x8c39280690e62)) (q (w 0xcc00487408007 0xc0ff87c2800f 0x7e0038730802f 0xbe00180238e3a) (w 0x81c028ca57058d 0xbc3f28a5f03ee 0x1b5c42383f080af 0x3040aa89470b8e))) (q (q (w 0x14cc4d787410ffe 0x2061b083bd0e7e 0x22e3ff81550519 0xb7c0aa83f708a1) (w 0x10842a284e4811b 0x25dc39d808d07f2 0x61c27886c30d6e 0x1d0447f855707d6)) (q (w 0x111c1de80810116 0x81c10783610786 0x1f94142871d03d6 0x297c14e87250546) (w 0xbc3f280570e4e 0xf6202bc0170006 0x15f436b87af12ca 0x1cec1d88a4b0812)))) (q (q (q (w 0x7dc106800513e2 0x1f9414283d514be 0x155c14e87250a66 0x10e2040c73f0b16) (w 0x105420686930912 0x224c37b85590aa6 0x11142c88acd0f6e 0x171c20c83f10e5a)) (q (w 0x3040aa814d0772 0xa143ff853306c2 0x1f9439f829d0e4a 0x20638e80810e82) (w 0x210a045ca5f0fc9 0x173c3b987f50aa2 0x241c4bb87410d6a 0x1cec1348004811b))) (q (q (w 0x81c1618727011a 0x20404581eb03ee 0x5c001829d0e4a 0x7c02b8733050a) (w 0x223a00fc0030e3a 0x1463a780510006 0xcc41b189030e81 0x20622382b080af)) (q (w 0xd8c3a088131599 0x29b439682dd0662 0x1bdc3d789048117 0x23639687411002) (w 0x200437b87af00ad 0x26622e83570e5a 0x1c7c18c846d08f9 0x1c942ce808d08d2)))))) (q (q (q (q (q (w 0x147c09a8aaa811b 0x1ddc17585a10442 0x15c38887090cce 0x1cb4198859d071e) (w 0xd8c3a0858b06ae 0x2243ec823681a7 0x66c069832515ea 0x1cb41548099011a)) (q (w 0xd84468836306ae 0x22c39282dd0662 0x1c9c017801f002e 0x1340d2408b80a2) (w 0x29d2026c2a9014a 0x4b41e0807f04f2 0x1c7c579831d031e 0xbb439d8101009a))) (q (q (w 0x1b4198873f12ee 0xd8c3a0859711a2 0x1361ab872d0552 0xc6c241818f1491) (w 0x2344ba871e811b 0x1c9415482ed0202 0x1e6c33386b7009a 0x1cfc02b87110e12)) (q (w 0x1d042cb88d10662 0x1c9c1ab872d06c6 0x1c7404582dd009b 0xbc00f80170006) (w 0xc6438f405780a2 0x290c002408b8e4a 0x26651a89b4811b 0x1dcc069c3bd09e1)))) (q (q (q (w 0x1e1a078c7410aae 0x2b3428f872503b2 0x1ccc07886f70b42 0x1cec2c58a09011a) (w 0xf4a08bc7410132 0x3b43e284130052 0x1b14333870b00b6 0x3c433f80d30d96)) (q (w 0x1cca069c7410aae 0x1c940ec80d310f2 0x272456889e50a3e 0x1cec2c585a1159a) (w 0x1cca069c7410132 0x23240db87d301e2 0x34c37b87030f36 0x1cec08b871f014a))) (q (q (w 0x1c7439682a90132 0x126a069c7410e4e 0x3c61ca839708da 0x1c94040808d0e65) (w 0x26439d80f10602 0x1c742ce80d306ae 0x51c46e40818e82 0x23618282f7072a)) (q (w 0x14512879f0f61 0x23439680750e76 0x7dc38e871f014a 0x26da046c7250e4e) (w 0x1c74026808d063a 0x7ec0fb80810e7e 0x52416f408d83d6 0x23418d804d072a))))) (q (q (q (q (w 0x7ac38e80810e7e 0xbc02b81f703f6 0x1360018017003e 0x1ba040c49b0739) (w 0x734396873b0b22 0xc453a8a3900aa 0x16444c287568063 0x28b420c872d0552)) (q (w 0xee439f8aab0ffe 0x1c9c25f8363051a 0x5c017804d0e76 0x5543ff40558006) (w 0x7c521805500df 0x7ec026800500d6 0x23602b81f7005e 0x1cb456688b70115))) (q (q (w 0x251c20c83950dee 0xd8c0608a2d0292 0xee439f83f10ffe 0x111c1b1828d0b8e) (w 0x1340468733077a 0xc38e801f005e 0x7ec035806f002e 0x1be0178057009a)) (q (w 0x202046c06708c5 0xc4002408187e2 0x1c9c1b18725065a 0xf2018c28d0e7e) (w 0x1abc44687330a0a 0x59423488b70e02 0xc418c81d90e3e 0x1cfc1b180810e5a)))) (q (q (q (w 0x141410f4031851a 0x232444681b70e66 0x1c0c380879b0d5e 0x1c7c0528469116e) (w 0xe540ab8a09010a 0x1cfc1b180810062 0x1543968727051a 0x20404683b90702)) (q (w 0x1c74026836300de 0xbc00f80170006 0x14402b81f703f6 0x11415781a48007) (w 0x29f444c40178096 0xf144b780e4803f 0xbe2aa88db086e 0x15e42bb807b0529))) (q (q (w 0xf61598abc8063 0x12e2c6858f0d11 0x1582028c2870ec1 0x1562688957097e) (w 0x1f0202bc6330bc9 0x194c50b8b3d067a 0xb42037c79b0cee 0xcec3a8407b867a)) (q (w 0x1dcc3b6874d03de 0x216288850e8103 0x2360b4815d0529 0x22fa069c4690ff9) (w 0xa9415640e583fa 0x45e209858081e3 0x136208dc2c90e61 0xc395412d8382))))))))) (q (q (q (q (q (q (q (q (w 0x51e0e087f7026b 0x1d0438e8449005d 0xe8c1d282910512 0x191409685810aee) (w 0x193c34986190ec6 0x103c0a386490ca2 0x2c404d80e90a3e 0xddc395402f833e)) (q (w 0x1d0438e805b009a 0x215c1d282a9056e 0x1db40e0852f025a 0x1d8c32487af0cbe) (w 0xbc39680c90c9e 0xbe0cf80b1102e 0xbc24184850e75 0x14398811b0e4a))) (q (q (w 0xd64089402f8176 0x4c4097817f1412 0x1361e18483003a 0x31400a887301e9) (w 0x1a6a00ac18b0256 0x20c03f8113048e 0x4ac00a806300ce 0x10bc22982010316)) (q (w 0xf0c241854d009a 0x10bc1008452802b 0x13624183ff080a 0x13400a84830791) (w 0x46c01787a50786 0x112438e40158e62 0x5600a81a8805f 0x5600a831d0e61)))) (q (q (q (w 0x112a026c29110a1 0x5cc3004067830a 0x1164502407f82c2 0x39a041c6930f1a) (w 0xa601483cf00f2 0x1c9203cc48b0751 0xabc37340c58636 0x20433640e78b22)) (q (w 0xc043924081967a 0x44e223843881d3 0x1f208dc52b108d 0xc14164407d8196) (w 0xabc1a48840825b 0x51e2628514825f 0x2a620a4c19514f5 0x27620a6c281014a))) (q (q (w 0x27fc0f1858f096a 0x57e4af8760829f 0x1c9200fc533003d 0x14cc4b0416183a2) (w 0x9dc232809682c7 0x162c1a488010eae 0x192432f876d054e 0x48a04bc5ed0dfa)) (q (w 0x105c1f34123854e 0x6461a481a082e7 0xf2a0cbc9290285 0x5ea0d0c3cf140e) (w 0x15da0bdc6050c56 0x24220d2c58104c2 0x6ba0d4c48d0196 0x1db432f862f04c6))))) (q (q (q (q (w 0x166425341cd868a 0xfdc41685aa83a3 0xa4408b41d98e4a 0x76e5a98724822f) (w 0x10da0f1c3210e49 0xc6c13d41f78b12 0x7fe59b872483f7 0x1c92100c5931291)) (q (w 0x5140134207849e 0x9ac136862e804f 0xd400c80fa828b 0x2b8436e81950fe6) (w 0x18bc45283310182 0x7140004019849e 0x3c40d340fb837a 0x69e117872481e3))) (q (q (w 0x115c22683fb0841 0x82e11f832e8413 0x1c92107c3130e49 0xa7c392421b861a) (w 0x73e0e78724843b 0x1c920e4c1c90e49 0xc3c39241d783ae 0x8be11f832c843f)) (q (w 0x1c92118c2590e49 0x17c392423784a2 0x91e12a872480bf 0x18a127c2530e49) (w 0xa743924063847e 0x17602e872484a3 0x1c92129c23f0a99 0x8cc39242558a86)))) (q (q (q (w 0x8d611a87248467 0x7a202cc0590e49 0x20ec39241e9847e 0x98614c872484b3) (w 0x1c92134c6dd0e49 0x239c392426b8a92 0x936126872484db 0x1c92138ca850e49)) (q (w 0x2b439241e183c2 0x9d64728724815b 0x8b213bcb1d0e49 0xc7c392422d847e) (w 0x9ee1a1872484f3 0x1c92140cb5d0e49 0x95c39241118222 0x52e0a5872484af))) (q (q (w 0x1c920f2c1e50e49 0x8fc00a42879536 0x7ee0fd8724802b 0x39a00cc0190e49) (w 0x8cc28e40e7897e 0x8fe0528b708467 0x1ea0a7c859029d 0x2a2c025407b81a2)) (q (w 0x18240f8404b94c6 0x5860b081fe81a3 0x3fa056c24d0159 0x2c92059c0b3006a) (w 0x23e047868b07da 0x13440e181bb0cf5 0xfac25b40ff89a6 0x97412f862e83e3)))))) (q (q (q (q (q (w 0xbda0ffc1450af2 0x314164425d81d2 0x64e0c9871e84bf 0x2b8a05ec0bd0e3d) (w 0x16440b1428d8886 0x104438f42978552 0x34c11f86aa8533 0x8fe4c185e481a7)) (q (w 0x1c7a14ec8250e3d 0x4dc347429f849a 0x5c419e80da8543 0x19c437e8b3d15a2) (w 0x2c6058871e81b7 0x5c612880c5073d 0x1c7a152c6ed05f5 0x11cc4d542ad831a))) (q (q (w 0x40c06842b1804e 0xbb42d28223020e 0x164433186fd05d6 0x5861d6816081a3) (w 0x1cc2159c28f1571 0x75c10342b78066 0xa6c1ca41d78502 0xbb411181b08587)) (q (w 0x29c02341b185d6 0xaae155873e808f 0xf8a16cc16d0e55 0xbac176822b020e) (w 0x2d3411a81d68457 0x14211805d07ce 0x86c126818d015a 0x1bc15d871f0136)))) (q (q (q (w 0x2b20ebc2a70f36 0xe9a056c21b031a 0x1c7c06d869f0bda 0x1c0c2d3845d015a) (w 0x132c55582a703ae 0xadc3a080a30b3a 0x194c38140ad8e62 0xa9c199875701d6)) (q (w 0x1f14038824881d7 0x163c2c683ef0c82 0x193c19e833b1236 0xa3c5078163092e) (w 0x2b40e088990212 0x2aac00480eb0e5a 0x132c15b87310e82 0x2d82004c2a70b3a))) (q (q (w 0x126c1cc40ad898e 0x1443be40eb834e 0x6d40024051854e 0x4c438f416383a6) (w 0x6360f382c68263 0xde00280370059 0x7840c681cf0f21 0x1c9c3af872a831b)) (q (w 0x29400a871e836b 0x73e0ed871e802b 0x14720e9c3d10ead 0x55407e41d7846a) (w 0x7862f680da83b7 0x3ba0f3c21b0e3d 0x3be3d7865f0552 0x86e05480a10eb5))))) (q (q (q (q (w 0xa1a126c3f50e81 0x28c3a0428788fe 0x110c44040a38066 0x74e0e9880085b7) (w 0x8fa16ec8eb0e81 0x99c41c423f967a 0x1c40a7817684cf 0x1d0c124891b067a)) (q (w 0x19041538007051e 0x19c459e86fd0c9e 0x2e22038c8990bda 0x9cc0a5414f84c6) (w 0x5de17f84b08297 0x1d0207dc1c101f5 0xdb43a042738b9e 0xb8e1b1874085bf))) (q (q (w 0x1d02174c35d0e81 0xd943a042ef85e6 0xbee1b3874085e7 0x1d02180c3710e81) (w 0xb943a0430786de 0xc361f8874085cb 0x1d02187c4290e81 0x17143a043138b92)) (q (w 0xc6e2e387408633 0x1d0218fc5c30e81 0x16cc23643218b96 0x43e087871e864b) (w 0x1c7a193c4810e3d 0xc5438f405f80be 0xc7618e871e862b 0x1c7a191c3230e3d)))) (q (q (q (w 0xc4438f43038606 0xca6241871e8623 0x1c7a0c5c18b0e3d 0x63c38f41898312) (w 0x2ee05d871e831f 0x1c7a02ec05d0e3d 0x5fc38f405980b2 0x5f60be871e82ff)) (q (w 0x1c7a095c12b0e3d 0x49c38f41298252 0x18608a8060824f 0xed2117c115045d) (w 0x454105432d822a 0x1c0c3cd80ee822b 0xb9411e420b8dee 0xcbe231831e847b))) (q (q (w 0xc82029c69300a5 0x111c460432185be 0xc8415a82f4866b 0xa64217432185be) (w 0x62c1cf43378162 0x1c9c18b87e08677 0xd0618e8aec867b 0x1aa1a1c2e30635)) (q (w 0xe7a1a5c2fb05e6 0x4d21a9c193062a 0x1ae447443578ebe 0xd240d843598bda) (w 0x7600e813086bb 0x9da05ec0bd0589 0x7419b42c5843e 0xcde1818394803b))))))) (q (q (q (q (q (q (w 0xbd2072c0e51681 0xc341ce41a7834e 0x55c098435f85c6 0x256c4fa876886c3) (w 0xc3c18d4363868a 0xd2c1b2c39d0fca 0xd9e18681990076 0x91c11b801b00c1)) (q (w 0x8de02c806a8037 0x91e0f3810f05ed 0x4c417bc05d0009 0x69e18381a686d3) (w 0x118a183c301048d 0xdb618f831905f6 0x2f21b7c2a30695 0x66c4ca4371862a))) (q (q (w 0xdd4087806a86e7 0xc9c02f813086eb 0xc9e177831880bf 0xbda0ecc24d03b1) (w 0x721bbc1310222 0x7614c84030162 0x98205dc0bb0009 0x9861cf839905f6)) (q (w 0x63c0bf81a700d5 0xe0640a85de86fb 0x79c0d342f185e2 0x5f60c4817d00d6) (w 0x118a0c4c2a501ed 0x79c16f8321048e 0xba41818398848f 0x35a190c193061a)))) (q (q (q (w 0x228424d4385861e 0xc3c1a1438785c6 0x4c21a1c35f0fca 0x8de18381a7046e) (w 0xcfa0a0c4bf0281 0xb940c2806b02e6 0x1a520b9c43f05de 0x1caa027c69d009e)) (q (w 0x242004c73f0012 0xc3c0b9430781ae 0xcfe126831b0632 0xc0048b590e4d) (w 0x1132004c0230e76 0x2c414e812902a2 0x4a620183f7055a 0x94c17783fd00cd))) (q (q (w 0x2dec0fc823d059e 0xefc26c83a1085e 0x93425b851f0e76 0x241fb840303b2) (w 0xd34180817280cf 0x11c416a833f000a 0x10c094832d00ce 0x193c32087630492)) (q (w 0x1c9c0e083f3155e 0x12dc28f83f70e76 0x764147824d08ea 0x28c5ac80090e62) (w 0x1c72004c1350e62 0xc341304067831a 0x191a094c1930116 0x5ce19882e9107e))))) (q (q (q (q (w 0x1ac1f3841d08f1 0xbbc172830f0936 0xf6418683190636 0x986172831883b3) (w 0xe6a14ec2270361 0xcaa167c1930116 0x66438e430183d6 0xe1c254432d8952)) (q (w 0x29ea19fc30d05c6 0xd7e0cd834d8806 0xc3c19f834b0e3a 0x24186832d0012) (w 0x11742d2432d861e 0x195c2258aab0eee 0x4d43998173083a 0xcb41868441088e))) (q (q (w 0x1cb42c8834b0336 0x8219fc00905d2 0x32c4b6438b841e 0x121c19f813502e6) (w 0xbd20b9c009065a 0x3ae18680e901d6 0x2da17ac0cb0225 0x76205bc26105aa)) (q (w 0x1cb417a87330282 0x1dc324869301d6 0xc3413d82cf0e4e 0x4d418787e5090e) (w 0x1cec004832d02e6 0x64c181839a81d7 0x1ccc4bb81d88283 0xb4c0a08041088e)))) (q (q (q (w 0x193c3b687630c8e 0x1c9c15382050c92 0xc341bd872d02ee 0x1cca020c1350196) (w 0x44e09a80cb0226 0x1d8c089885703b1 0x324324864f0d26 0xe6c18a87270382)) (q (w 0x10429c830d0326 0x121c18787e5065a 0xcaa089c73b0012 0x7da0a0c2ef03fa) (w 0x126c0a084bf077a 0xc343998447073a 0x1042c88135055e 0x121c18787e501d6))) (q (q (w 0x1cec004832d02e6 0x9442b80b682ef 0x55c21a87631176 0x704064839b0c9e) (w 0x1f941868727045e 0x2de1ec82e7061e 0x941eb8b2f01c1 0xb4c0f58215042e)) (q (w 0x50407386570c2a 0x1d3c0ab849b0856 0x5dc1ec80b7073a 0x14e402082af0226) (w 0xc3409a80cb01d6 0xc3c00487e50e76 0x1c72012c173065a 0xd2c0cd8003069a)))))) (q (q (q (q (q (w 0x5b439340418012 0xde436680c8816f 0x38604583530e4e 0x344175846b0539) (w 0x164432b86590cc2 0x3ae3a7821481cf 0x88c0a7810300ad 0x3aa089c2eb05da)) (q (w 0x268a044c4510112 0x3ae399823d097e 0x6c407583d907bd 0x1ae437b85090cbe) (w 0x109406885a507ce 0xb5c0f5808908ba 0x2dc107853901ce 0x104065837301c2))) (q (q (w 0x1b40cd8591055e 0xbec1a5872d0fca 0x4d4186833105d2 0x10639d8009004a) (w 0x24012830d0635 0x61c42d40258082 0x1cfa020c399072e 0x145c1294025804a)) (q (w 0xbd2044c5ad153e 0x1a4c18d8733090e 0x32406f864903b2 0x2de18687270e56) (w 0xd2c18680410631 0x1082020c30d06e6 0x1134187830714f6 0x7c41fb844b07fa)))) (q (q (q (w 0x1c7403481990806 0x3260128009061a 0x1c9a068c30d0685 0xc5c18e833105b2) (w 0x9406480d10082 0x2418683650012 0xe1c1c680b681a3 0x314182872d01a2)) (q (w 0x9402083170192 0x10ea004c73b0012 0x25446c4025878a 0x256450a82bb0156) (w 0x1c0c32f86770f36 0xaa42c887570dee 0x56c0e281bd0083 0x2de0be82368157))) (q (q (w 0x12aa064c2e503ad 0x1ec2198855082a 0x3460d784a70e92 0x5d409c813705a1) (w 0x2da06fc2a703fe 0xce205bc1e70162 0x272a070c2df048e 0x1bf44c189ed13c6)) (q (w 0x39e35f86b90cee 0xf6c03f80cd04c9 0x288c37586871396 0x14ac4f689e30096) (w 0x862025c2930516 0x7cc00282bd006a 0x18cc1ed803d03d6 0x19dc3cd823f0ebe))))) (q (q (q (q (w 0x12c37b87030eda 0x277c142828b0526 0x14ac0ad81bd036e 0x4d420783c30e76) (w 0x1cb203fc009053e 0x71403f80418082 0x24295815b037a 0x1fe39d80670e4e)) (q (w 0xfc002805d16cd 0x56c0db829f0e66 0x104058873b0a56 0x14ac0ad81bd038a) (w 0x2403f80670e4e 0x1a1a020c7310e76 0x12fc1d18a5d0b1e 0x1b4c0f98055010a))) (q (q (w 0x19431983db007a 0x8fc15d85770c02 0x19dc3cd86451306 0x1bdc38186ff0eda) (w 0xa2c149804b01ce 0x56c0de82a713be 0xe201ec40f0a56 0xf438d800500ba)) (q (w 0x47c14f80e10e2e 0x6dc02080ab0e5a 0x1cc4004852b02b6 0xe639d80670e4e) (w 0x169c381806f0269 0x1c9c01c852b08d2 0x1cec004873100ce 0xe639880070e7e)))) (q (q (q (w 0x1b9a01ec2550191 0x10626685210b36 0x22ba025c1cf0071 0xf439683330602) (w 0x2c242d88af705ca 0x24025816b0072 0xf60c687270e62 0xa0202ac2db0e65)) (q (w 0x6dc138814b093e 0x3043aa80f71132 0x5ac49b83e10cde 0x113c01f88d7046a) (w 0x2dec11a818d0e4e 0x1762d88af70222 0x714050800101a1 0x1d540f688990576))) (q (q (w 0xf84457876d0cbe 0x2b1c199866d0cde 0x142402a805d0e5a 0x2c242d8845d15ee) (w 0xf4040806f0d66 0x1cec0c68727054e 0x24025816b0072 0x639880a30e62)) (q (w 0x74201ec8530f81 0x98c2be82eb081a 0xf41458145039a 0x6f41ed807b0082) (w 0x1df444c80a90142 0x1db432f87550c8a 0x22bc336866f0ce6 0xccc0b58727126e)))))))) (q (q (q (q (q (q (w 0x78c10f872d055e 0xe439d804b0002 0x609a87310012 0x1cc429780710e7d) (w 0x1c9c09a873b0382 0xb5a01cc4930002 0x10c1b0403d83d6 0x19c418882490712)) (q (w 0x193c2f6872d0c82 0x4d408483f30666 0x14bc14783290162 0x1c9c0e087310072) (w 0x1c38e873b0002 0xc8c05e40078e62 0x2262003c039000e 0x7040b58135023a))) (q (q (w 0x2adc39f40398e4e 0x1cea020c28f0a5e 0x1c00080090072 0x4d2021cb590073) (w 0x2622025c71d0566 0x2c1433886170136 0x1c021871d026a 0xc2c0bc80090002)) (q (w 0xe4021804b0e5a 0x1cea01cc001000e 0x1c00480010082 0xcea000c7310072) (w 0x9cc18e839906de 0x2c407140078316 0xe0a020c18b0073 0x1afc3cd82bf0136)))) (q (q (q (w 0xfc0e08977054e 0x215a021c0690e56 0x6ac37e86b91586 0x10c393833d0e7e) (w 0x24000804101b2 0x522021c73b0a5e 0x30401e404b80d2 0x1761398340807b)) (q (w 0x1cfa003c0070001 0xcda032c7330236 0x1d5c142872d05d2 0x1c399873f0236) (w 0x10c00080090316 0x1ae436d86fd0a5e 0x1cca003c73b12ee 0x6b453040678886))) (q (q (w 0x19c1de828d0106 0x1ccc39d84bf0012 0x51c05081350086 0x3c4396836b00ea) (w 0x1af434186b500d2 0x1c39d89770d72 0x1cfc00082730e4e 0x1ae437e80070356)) (q (w 0x1c9c004873b12ee 0x2abc09a400796b2 0x82021c73b0e4e 0x4021806f862e) (w 0xabc4ad819c80e3 0x80c081860080eb 0x27402683630bba 0x19140dd81c30e9a))))) (q (q (q (q (w 0x1bfc4b387730c4e 0x164415786f70e06 0x1cfc09a81ab08d2 0x1ee0b2852f097e) (w 0x1fe0a386c501b9 0x1cb4041c2ff0041 0x1cec1b8871d00f6 0x10c00380010012)) (q (w 0xbec197400780e2 0x62c18e83990112 0x10e00082730012 0xc6c5a081db00d5) (w 0xfc025834b064e 0x1104033807184e6 0x19e00080070012 0xb02038c44f00e1))) (q (q (w 0x55407e820d0426 0xc6c5a0806b073a 0x12c1df834b064e 0x1ee000807104e6) (w 0x65401d84270d35 0x21600082fb0696 0x89411180450ecd 0xafc12282490152)) (q (w 0x1a4c3cd8643019e 0xa142bd86d70dc6 0x121c2a8839d0266 0xc6c18c8b4100d6) (w 0x1ec04283270cd2 0x240388733081e 0x1c00082730382 0x1c9c154873b0a5e)))) (q (q (q (w 0x19c034872b0596 0x1cb2021c0010086 0x4139804301e2 0x11602e80008087) (w 0x10c38e814d0011 0x4d4022873b0382 0xaac39340438e4e 0x392021c0430e76)) (q (w 0x113c0718a110fca 0xdd2022c03f05aa 0xc0c16183950546 0x2241b6406785d2) (w 0x40048273062e 0xdc400040718086 0x2d64021407b8086 0x226222871c810b))) (q (q (w 0x28e157811305ad 0xd1442584c101fd 0x32c3a3848f0146 0xbfc3968591013a) (w 0x24e425787490f0a 0x1ae435780890042 0x1c043b6865f0c4e 0x1be437b87030dfa)) (q (w 0x1c7423481ab02ca 0x1ec04281350e7e 0x4004873b0a5e 0x1e0388043000e) (w 0x4021c27303f5 0x2d02038c73f000e 0x28c203dc269034e 0x164467408585aa)))))) (q (q (q (q (q (w 0xe5402f841f0696 0x9440c580b10072 0xdf201cc08b0e3a 0xe400440898116) (w 0x3f201cc0070002 0xd2c01d8215007a 0x2dea04ec39d0662 0x38c04e80ab8392)) (q (w 0x12e452d409d84a2 0x13bc27683130776 0x6dc10a81eb04fe 0x39205ec4bf0aea) (w 0xd2c05e80c985aa 0x2740ab81951682 0x276128803f089e 0xbb403681030529))) (q (q (w 0x1b61bd83310696 0xe74189815714b5 0x6942bb855100da 0x2743998065081e) (w 0x197c3b6859d026a 0x1bf435c86f70ee6 0x1c0435786ff0c8a 0x11a439d852b0b4e)) (q (w 0x400382510012 0x1ca04ec0710b22 0xd1c449829502d2 0xb5c3a683bb0972) (w 0x7ac25f84ef09da 0x3040e48259010a 0x38c07e809b16f6 0x1bdc3b9876d06f6)))) (q (q (q (w 0x1bf435c87030c4e 0x944234852b0b4e 0x1ce01f81350b22 0x8540f581b30031) (w 0x1a41288575036e 0x113c03983930192 0x1ae437b876d007e 0x11a429585a70dfa)) (q (w 0x6609a82a904a2 0x154404682dd0955 0x103c0d2857700da 0x27400c873300ca) (w 0x16741bd85910552 0x1bfc32286f70cbe 0x14ac2d387010d5e 0x2403884690e76))) (q (q (w 0x1ea00cc001000e 0x1cb4032c2e901d2 0x1c7400380010032 0xbc200cc0390e4e) (w 0xc620a803104ce 0x404093809b0369 0xd2c1018059031e 0xe6045833105c6)) (q (w 0xae40de8031139d 0x6d44a0809f014e 0xc09a825b0552 0x55c0bf818f00d6) (w 0x1914357803904d2 0x1c043b6865f0f36 0x1d5c37b87030dfe 0x22c1bd85910552))))) (q (q (w 0x22413440318a56 0x1cec018872d05d2 0x22c00c80710012 0x972018c0070002) (w 0x40424c872d05d2 0x169c38186270242 0x2940b284690a56 0x4004873b0062)) (w 0x1c9c00c8071000e 0x600080070716 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1867902),(1,183),(5,3800358072195683131412),(8,945824576729582059473099669534),(10,76467251603519573124653077),(11,777464730353653584870536093709),(13,584369360696268334557657661469),(14,68916151262428047923216412),(15,4612100379833232891940),(16,1540277),(17,1573016),(18,12617969303321347014665),(19,1396168114978594847),(20,812173293825538242606318927889),(22,972877585339023496),(23,83569393999945),(25,1040449),(27,7969898763434058784916),(30,11437733509854981972018),(32,110513871855644),(33,139101173956652),(34,905329638242418790),(35,119997251029816871613538322),(36,945897424176514914283424391197),(37,118760209064081),(38,1657384043010170897),(39,12654952878853402689556),(40,7748657988642724107233244725289004),(41,1860056471602389017),(42,1585377026507505696),(43,162181052350480),(44,79724055724060),(45,14094726672420039966767),(46,139101173956636),(47,7564011834921724510236),(48,918813498284212253),(49,918813498284212269),(50,869297542688391212),(51,869297543158153244),(52,12953510041),(55,16980123829),(58,980542206665336333281576222724),(59,1387138925356883993),(60,3911160153072286081028),(62,15827770334387825467417),(63,481941789675577389),(64,56629211357231),(65,12953542837),(66,905320293131821158),(67,4685936921014551617581),(69,106115556016156),(71,6937396205154718907983267885531164),(72,905311496300576864),(73,38388006873146508687351852),(75,6267579042080855584253392135299100),(76,572025879065829414),(81,427446162912241905754118706305701213552656),(85,90719978168364),(86,1612345296145391651),(87,15638241382),(88,10268876828),(89,972877036053012613),(91,8117409649683616595996),(92,1441205211434975261),(93,10872856604),(98,139101174472748),(99,46524927181690797536570286659917234196),(103,1540282755513245715),(105,37782510927668212593303577),(106,11585127269531094720547),(109,1891580567334871069),(111,61150775620497655499543078897923063824),(116,106115557187628),(118,14094726672420039966751),(119,124832954641551108868579372),(120,1153060605781303449),(121,6936801983053942912728492031541269),(125,32040260700806634363199506),(134,130872271239493598526791735),(135,102815008776220),(138,9298023808193997938717),(139,1657384041399558161),(145,4686036000204676046893),(146,3542139693309100163076),(148,869264003757867036),(149,8117414157133414563868),(150,139101174456416),(151,1414200105942573098),(152,8117414157133011845148),(154,54),(157,1031445275443740825),(158,10330613570575056158737),(161,1720444884026351671),(166,3578916077418632683545),(168,14966800539),(172,1720444882952609847),(175,563000534916046884),(176,125907571597356),(177,1031423831880024196),(179,1031445275443667077),(182,279253417023741977),(183,1876169),(184,1153060605781082156),(189,29016581061176261829918736),(192,972861642219069536),(194,95668317397088),(196,4381465996367529562082620394864776),(197,106113677860892),(199,106113677795356),(200,38388006913699796323065901),(201,106113677393948),(203,38387896273768300467904562),(204,106113677860960),(208,812186592452343420791661600838),(210,202317387923503),(212,38386973837461781875990548),(213,1711436584387452957),(217,100067035111527),(218,169337005965332),(227,905314795573682278),(228,11074297900),(229,15906676780),(231,16978903068),(233,114852565026842542084677660),(234,169328347652115),(238,563000534916046868),(240,1391681008696746013),(242,129757741097004),(244,70126110063690802766315565),(248,139104060186720),(250,102816082591907),(252,11208515686),(254,11745419366),(256,210015244607550),(257,4612172441275964211226),(258,1387164214124494893),(259,6936768498718703976492),(260,77379443782592475635515488),(261,14056990975408174702636),(269,32039854976023651869237269),(270,11879456812),(271,139100906020908),(276,140754468773984),(277,427414925729758033690635877764886476111901),(278,1135037413930541101),(280,8707709976288884260908),(281,1071986469458173996),(282,129205167022124),(285,1058448727910678691),(289,11585104749883287748634),(293,125907571515495),(294,141304223744096),(295,8707655929794820931628),(296,12953460780),(299,71032841357924768278478892),(300,869285998487470124),(303,139101173710892),(308,869299194304921644),(309,125907840032812),(310,855787295844098092),(311,130870278536229392593797158),(312,9335110950025614884908),(313,141304224292990),(314,1058437182904361004),(315,139102986403884),(316,102815276777516),(318,572025879065829424),(323,139101979770924),(326,1477237309136511044),(331,562982392571469860),(332,14831845404),(335,102815276302364),(336,11437260579116945776671),(338,846779546498056343),(342,88520954478620),(344,63477776974471429649919258677320523807),(346,16040419431),(347,1572991),(354,139102986395692),(356,139101174464608),(358,905311496300560480),(362,15638012006),(368,131407411535974),(372,106115691405438),(377,106115691307134),(379,89069904560156),(382,1067482317055287450),(387,7416410860734955855968),(388,125907370295398),(390,141300197212256),(391,122606217838688),(392,139100906020892),(396,140753461821566),(397,140752388079742),(398,139101174472732),(399,140753462083710),(400,869297540876206108),(402,141304156643425),(404,16980353052),(410,10330505474288394600456),(416,140754468479004),(421,106115691053182),(423,1765480877145907216),(426,131407545745511),(427,20669964308),(428,1896074823529308196),(429,106115691405456),(430,427415756821848233555080683415348458004496),(431,869294793909477472),(435,869278849916977248),(436,66497856784247429896962076),(440,12953493532),(443,66497856896837420581224476),(447,9298185936131315761172),(448,58487999406348535955652945968762077188),(450,1004402782596218976),(453,12953493548),(473,15705350341),(492,14564270176),(494,14611532742962956738636),(501,141304224292960),(507,16980353120),(512,869278850789572753),(513,14563876960),(530,14832738400),(536,9298059802902398820449),(543,119310501748832),(549,9445723876418527690848),(550,9445732885817342558304),(554,8191345279406278180960),(571,1044925284443291750),(573,1657381293090267181),(584,970660447901533819813868453904),(589,106114550341728),(590,15369576611),(592,77379369995594190497701984),(601,1153060608667132000),(605,66498890013606731157020820),(671,1139539913710534820),(719,1720444883556589623),(749,3689546993468761587716),(750,216056316706820),(752,218255339962372),(754,217706389553168),(758,3449141),(763,3252489),(767,213858098855952),(768,215507366297616),(773,231455385731122),(780,3514649),(781,208915598884965),(784,3350811),(787,3547421),(790,463910897484873753),(801,3547437),(802,3481969),(814,3547447),(815,3383611),(819,3547451),(827,3547457),(830,3252549),(832,3449161),(833,3514697),(834,3514711),(836,217710416576588),(838,224307486343244),(841,3383639),(855,3514721),(860,3449189),(861,1715930838434611236),(871,279253417023684628),(882,563017030208028722),(886,12215083159),(892,4612172460518357049369),(929,175926223028269),(932,12986944725439058542621),(935,1482917),(937,11476967556),(938,3416373),(939,208915598770235),(943,169328482099220),(945,3481957),(950,3383607),(953,3383655),(955,3416445),(959,3121461),(973,3547445),(975,16980484325),(977,572010482949873689),(981,129757741818020),(983,3383679),(984,129757741351045),(988,1482900),(991,4612172457769041264672),(998,3137889),(1001,15369576612),(1010,12953460894),(1028,140754467790941),(1040,1031445275444060308),(1043,1720444884831969342),(1048,1153060608600219836),(1054,554002134572900388),(1059,1657384043010400304),(1062,208915733127276),(1072,15571132549),(1079,562985691509088301),(1092,1612358492500041801),(1096,563009333223882800),(1097,563017030879019056),(1100,169328482099236),(1111,2398355982999265525792),(1114,1711437685778554909),(1115,1711436584387567645),(1123,1540284404982284358),(1143,869285998554652805),(1148,1720444884832018494),(1168,195720251220004),(1170,1720497661725851751),(1174,7748194942241065201893242218725392),(1175,210015244214319),(1180,12986944727638819971089),(1184,1396148323769114649),(1187,227055057289238),(1194,3726688208735562776580),(1197,1783460091014864912),(1201,563017031013466192),(1203,563017030543646756),(1204,572025879535648816),(1221,3800358059550829625364),(1223,1860043276859023382),(1225,1391668914605711385),(1237,12986944728738331959328),(1242,208915733127269),(1244,12101528031498965950472),(1246,563017030409257008),(1252,25502392427),(1253,114852564954773951252668446),(1254,572013783632511049),(1259,563003285842886726),(1260,792313665255936879660489957424),(1261,63477776684811899490650628418270101592),(1262,1603350193599184932),(1265,208915598680141),(1267,208915598680155),(1275,3579064705554131116063),(1285,14499379551409602207748),(1290,175928370536465),(1295,1585336894333091913),(1298,1876133),(1305,11437553315291882373142),(1311,1720444883153936439),(1315,208915733127213),(1328,32040260867454665727688722),(1355,1139531665762648205),(1365,16913301613),(1366,463926290513543213),(1370,1396146123604959251),(1375,1153060608667033787),(1379,11806353092076055748637),(1382,208915598368813),(1384,208915598516253),(1391,1842001386934575125),(1401,14832074780),(1403,16980459741),(1412,16980484140),(1416,140754468815036),(1420,208922041360443),(1427,15369281580),(1451,109959686447201),(1452,1482905),(1457,1540279455770124307),(1469,10872889493),(1472,11437661439066603184166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472778 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x15a003c31d0591 0x2ad406181f3027a 0xe5c0c7835a8013 0x1aec2d24019873e) (w 0x1c72018c46b0746 0x14c32440398082 0x4d41538039040a 0x401987310e76)) (q (w 0xcc39883710e4e 0x1c39f40398002 0x401987310072 0x1cec09187268073) (w 0x4d41b880418002 0xe400080330e62 0xa9c556873a8073 0x54c18282f880a7))) (q (q (w 0x28fc07e872d0dda 0x71c3d781830ea6 0x7a40fc86490fca 0x26c05a8b7b057e) (w 0x1c74227803f008a 0x70400180330e62 0xb5400082a70e76 0x53409a872700a6)) (q (w 0x1c9c39d81c1026a 0x128418340538072 0xf6438e81990122 0xfdc396834902da) (w 0x1c9c02983eb025a 0xe400080330e62 0x1bc00181350e7e 0x1cfc00080330e62)))) (q (q (q (w 0x143a7847680a7 0x66421f803f0166 0x10409a405785aa 0x1cb2036c0530083) (w 0x1b401082ff0322 0x439d80330e62 0x492038c13500a6 0x258c26881c30522)) (q (w 0x155c25f896704fa 0x186c37e86b90a5e 0x1ce000858b0e76 0x92431881c30bb9) (w 0x28c519829103e6 0x5c06a81050196 0xd2415782ed125e 0x15c17f871d0e5a))) (q (q (w 0x1c4039806d0042 0xcc398852f026a 0x1ebc32f876d0786 0x186c38186430dee) (w 0x42c5873b0072 0x2a5c031401780a6 0x1bb420080f5006a 0x62c058812b0262)) (q (w 0x1cc418e80030e3a 0x1cfc19480010066 0x130c00485dc8073 0x13642698491074a) (w 0x1d8c02681a50562 0x1b6c385876d0c32 0x1924328864f0d5a 0x112415c8359107a))))) (q (q (q (q (w 0x21c15381c10a5e 0x2639d840f0002 0x14e41387cd143d 0x1abc36d84430091) (w 0x1ad435e86b90f5e 0x1ab2024c0010e66 0x7042978a1f06b2 0x33a02bc0010e76)) (q (w 0x11844aa821b009e 0x130c246844300ae 0x134c49083a3074a 0x2401c804909b2) (w 0x1cec29787270382 0x5c3998001026a 0x19243d781588013 0xafc04d84ba8073))) (q (q (w 0x113439684870072 0x66420180f10896 0xcc39883eb054e 0x9419a403987ee) (w 0x1d8c26c84470196 0x13c328864f0c32 0xe438e80a50572 0x240e082a7000e)) (q (w 0x14bc09a806f0e4e 0x401987310e76 0x2639f80170e66 0x7f411c82e10505) (w 0x10400440258536 0x26f412089dc8073 0x414083801114c2 0x35410080ed00b6)))) (q (q (q (w 0x1ebc35c820305d6 0x1bf41a482af0cbe 0xbfc426872d0dee 0x4d401c802106e2) (w 0x1ccc01987310a5e 0x242c5873b002e 0x7e412c40098002 0x22c156801c8023)) (q (w 0x14409a40178012 0x197c00080090e5a 0x76393876d0f5e 0x1ac444802507cd) (w 0x4ac02c810f06b6 0xa640c9813100be 0x1ccc3af80770136 0x7407481350e3a))) (q (q (w 0x1bdc38187730f36 0x24000873b136a 0x2ec1b4401d8e4e 0xe2c00e4021853e) (w 0x1cfa00ec0090e62 0x74398802584be 0x7600080330012 0xd6a019c3eb02e1)) (q (w 0x1a4074826906be 0x255201cc0090332 0xdfc01884d30152 0x804082810701f6) (w 0xd24097892f0406 0x1ebc35c80390e5a 0x26d437b86fd0cbe 0x1cfc39382a70b16)))))) (q (q (q (q (q (w 0xcc55581350e66 0x1cec0cc801716b2 0x5e00e80090002 0x5e00b82b70001) (w 0x403b877f1369 0x3a4010401d8e76 0x1d5c1a4820a8063 0xa640c980310e5a)) (q (w 0x1c9c012852b003a 0x1cec38e81350716 0x415b80090002 0x9640f58098803b) (w 0xb340128b7b0022 0x24000873b0332 0x5c00e82b7007e 0x94404240118002))) (q (q (w 0x240458276802f 0x22c00c401d8652 0x9440088001064a 0x25c07740198012) (w 0x24c3ab845f0dee 0x400c872d0692 0x241c587270022 0x1cfc395873b0a56)) (q (w 0x415b801d0006 0x241c582b68033 0x110c4ed401d8002 0x9e45bd80450e66) (w 0x24128801101d2 0x1cb2012c001056e 0x1dc38e8025147e 0x1c043d7879b0d5e)))) (q (q (q (w 0x11a445a86f70e06 0x400c80110b16 0x29422281a8804b 0x1c9c008801902ca) (w 0x6a018c001003a 0xf9c11a82a50802 0xc438e8b7b1612 0x1cfc1288279050e)) (q (w 0x7439380250032 0x415b800901d2 0x6c3d1872c8037 0x5a012c0010022) (w 0xadc00480450156 0x4644d540178002 0x5c39980530886 0x1c3c33386af05da))) (q (q (w 0x1c742468a3f0e22 0x165c1538011004a 0x6400d872d0692 0x5e000801d0e4e) (w 0x1caa00dcb7b006d 0x11a43724017802e 0x64008873f0b16 0x1cec00b84bf0002)) (q (w 0x6600e8727054e 0x12c1ad826d0035 0x2400082b7018a 0x165c0cb4009889e) (w 0x1cec25f80090e5a 0x155c00e8727054e 0x1c7400080170032 0x40088b570062))))) (q (q (q (q (w 0x6001872b002e 0x10b416340098996 0x54425d84548023 0x22c14c812b06ee) (w 0x5e0cc84030162 0xc2200ccb270001 0x218400283bf03f2 0x6e000816f015e)) (q (w 0x200ec299016d 0x1374000402589c6 0xce2a280008063 0x201bc1df0001) (w 0x1ec400040398f3e 0x1061358000807f 0x2022c3b30001 0x14fc00040498f56))) (q (q (w 0x13e0b380008097 0x2028c13b0001 0x92c00040539042 0x16e12b800080af) (w 0x176a02fc7d30001 0x20c400040638012 0x1b6004807880d7 0x2038c49d0001)) (q (w 0x7940004073944a 0x2600481a080f3 0x203dc1cb0001 0x58c000408582c2) (w 0x61148000810f 0x5a01ec65d0079 0x100c058829900a6 0xde01b8004802f)))) (q (q (q (w 0x2044c03903e1 0x1ac5884001849a 0xa844d5406b862e 0x12ca046c027068e) (w 0xfac03540338066 0x246085824280d7 0xde038803700bd 0x6d202fc59f0035)) (q (w 0x14cc4b140718006 0x25e1de80088127 0x26600d803716ad 0x16410a81b3040d) (w 0x22c134834b0076 0x6c12880190316 0x6417b823080b3 0x1ec045826d04a2))) (q (q (w 0x1caa04ec09905d2 0x6c38e802f00fa 0x18840d180908147 0x75415c868d15be) (w 0x278c4e489e700e2 0x199438086511282 0x1cac153871d0cb6 0x28c39f85910e4e)) (q (w 0xdc399809d0e5a 0x75402383dc8123 0x19444f189c900e2 0x1cfc393871d0e02) (w 0xbc38e809100fa 0x6c39580370e66 0xbc38e840f01a6 0x1cfc39380370e66))))))) (q (q (q (q (q (q (w 0xe455f402f8006 0x2c00d404784e6 0x540b281350017 0x1c74017804300ba) (w 0x1ccc393809906f6 0x62c0334015806e 0x37c09f8380805f 0x1d7c12182eb012a)) (q (w 0x191435782910482 0x6e43b6865f0f36 0x1bfc3808893037e 0x164414b86f70e06) (w 0x14cc017872d159a 0x1ccc207837b00b2 0xa9c39f80d9006e 0x2b2017c0030e56))) (q (q (w 0x2843b98063077a 0x57c0ee86f70026 0x1ccc032872d116e 0x16600d8469006e) (w 0x18040ae80270955 0xa441ab80a10bba 0x1db43cd86af0512 0x1c0444881bf0372)) (q (w 0x14cc00f86f70e06 0x1ccc20780590356 0x1cfc0178469006e 0x543938099026a) (w 0x7bc13786e2803f 0xa24111855908f6 0x17d42fb85ff12b6 0x1d2449c815d0056)))) (q (q (q (w 0x231c007806d08ce 0x1a0c34289b9051a 0x6c1de807f081e 0x1344048938801f) (w 0x2840dc85e10bca 0x11ec1ab82b90152 0x196c3708651011a 0x4d4154840f001e)) (q (w 0xfa41f3400f8036 0x6dc1d0806d0096 0xd5c15c828d0152 0x1a4c3cd8681118e) (w 0x3c35486b30d5a 0xdc39983bd00fe 0xaa4021801501b2 0xd0439380470e5a))) (q (q (w 0x6c00f809904e6 0x3e01b87330886 0x1bdc22a87af1249 0x14cc049884d0812) (w 0x5600d85570b16 0x74a00fc00f0641 0xa64010872d1392 0x273437b8a470116)) (q (w 0x1c740658447131e 0x8600d80370e66 0x6c013c99300ed 0x1ccc393800f0042) (w 0x86395871d006e 0x55c0c980a50015 0xdc399800f0042 0x2e393872b0e3a))))) (q (q (q (q (w 0x3c00580890e7d 0x5400b400b8006 0x1cfc0cc84030532 0xf410a4017800e) (w 0x23e401d81810e22 0x3a4134833106b6 0x6c00c82510332 0x7bc5c081808043)) (q (w 0x67c020822b00c2 0x147c0278051049e 0x213458c8ad10442 0x199c3bb812f1392) (w 0x50c38887090cba 0x100c010872d0692 0x97c39f858b0aae 0xa9c00d801904a2))) (q (q (w 0x282a010c0170e56 0x182c09084c70152 0xf9c284892d08b6 0x100c00a845d084a) (w 0x1c0c31386fd054e 0xd3c1a885570b6e 0x291c37b87af11f2 0xd440bd801b0b16)) (q (w 0x102c3d7828911f2 0x24c37b89690826 0x3642c58a470a66 0x5600d87270aae) (w 0xfdc1af84210895 0xcc0cc80370806 0x8400a873f07d6 0x6643958727002e)))) (q (q (q (w 0xdec01b87330016 0x31a005c003001e 0xa403a40158c32 0x1694047869d0cba) (w 0x1784309867f0dee 0x1644053809f128e 0x18b40f68447077a 0x4e400a40178036)) (q (w 0x1c4367898b0ca2 0x4a4299807f002e 0xef4223862d03de 0x1ccc38e837b0196) (w 0x7c396872b006e 0x1c39f87270016 0x1cca003c01b001e 0x1cac00d8037004e))) (q (q (w 0xc393871d000e 0x3f41c28208800f 0xc34201836706be 0x2c00780370332) (w 0x1e0038069000e 0x1a005c4310035 0x45c1ae400f86e2 0x2b441c58533044e)) (q (w 0x199c3bb8645025e 0x17c38887090e1a 0x1cb4399872b055e 0x162c00380370106) (w 0xdc0054015801e 0x2e003806f002a 0x1c005806b0e7d 0x14cc1c5400b802a)))))) (q (q (q (q (q (w 0xdc38e87330df2 0x1cfa007c00f000e 0x3c00ac00700de 0x1ee405f8086801f) (w 0x1f941ce849b04fe 0xc6c18c830f056a 0x6c003800b061a 0xd540088024802f)) (q (w 0x6c0058007063e 0x88447780868023 0x199c16b82eb03d6 0x121c21e869d0cba) (w 0x1d3c005830d0022 0x1c041872d055e 0x6c01b8733077a 0x5c198834b05e6))) (q (q (w 0x1ccc223800b001e 0x164438e80cb006e 0x5400380830e5a 0x2d64003400b8e56) (w 0x8c003c0030016 0x1d7a007c0d90017 0x103c04b401181e6 0x1a0400440158036)) (q (w 0x1a244ec867d0ce2 0x103c4e489e31396 0x3405685dc8013 0x22644dc860116c6) (w 0x1e6c3408a150576 0x1bf434987730cee 0x27dc00486f70e06 0x20420782a713ae)))) (q (q (q (w 0x1ccc221801b077a 0x1cc4393813500ae 0x26003801b0016 0x4d4006c1e10ebd) (w 0x2a00bc09b0162 0x26004801f96b2 0x86005844f00a5 0x1d7c00980a100c5)) (q (w 0x19bc0f687550572 0x5ac1998ac7115e 0x182009c01b054e 0xfc02d8271043a) (w 0xb1410f8af708fe 0x6600c8b09039e 0x4d400c80130e59 0x1cfc39881cf0e4e))) (q (q (w 0xae2009c0070012 0x19bc34987550022 0x3e00782a70cda 0x1cb418880390b61) (w 0x1c39887430666 0x110c0098727001e 0x84399873f077a 0x6c0048af30162)) (q (w 0x52004c1350016 0x1184344867d0886 0x211c02a85530a6a 0x1a0432286af0afe) (w 0x103c33886730cea 0xa3c02b87330172 0x1cc4004816b0026 0x2d64005801b000e))))) (q (q (q (w 0x18c15c40098016 0x342f680a90142 0xa9c398873f01b6 0x13c2006c0070e4e) (w 0xccc08681eb0d96 0x7439682750b22 0x8cc2a883bd001a 0x724020873307ce)) (q (w 0xadc002819f010a 0x1ec03c87310e7e 0x1c005801b0012 0x8ec108802c801b) (w 0x100c0188025008a 0x10ba007c00b0012 0x242018045045a 0x54c17e40118016))) (q (q (w 0x4407c86ed01ae 0x100c0fa8185001e 0x622007c00b0012 0x1efc08a851902ae) (w 0xa64024822d006a 0x3c028800508ba 0x14cc147840300e6 0x1cac006886f0e5a)) (q (w 0x2c00487310e7e 0x1cfc00b8003000e 0x1c00587310e4e 0xadc00480008007) (w 0x7c0014001800e 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h30 h52 h56 h58 h59 h60 h64 h73 h92 h105 h107 h109 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u43 := (R (R (R Z4144 u60 60) u107 107) u124 124)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2472778 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z958,(R u101 Z1938 101),Z3384⟩,⟨(R u71 Z362 71),(R u71 Z1175 71),(R u106 Z2373 106),Z3654⟩,⟨Z599,Z1528,(R u84 Z2677 84),Z3878⟩,⟨Z788,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z788⟩⟩,⟨⟨(R u65 Z71 65),Z1023,(R (R Z2060 u103 103) u120 120),Z3449⟩,⟨Z446,Z1222,Z2440,Z3746⟩,⟨(R Z675 u30 30),Z1544,(R u56 Z2754 56),Z4000⟩,⟨(R u1 Z814 1),Z1712,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u1 Z814 1)⟩⟩,⟨⟨(R Z189 u67 67),Z1077,Z2223,Z3531⟩,⟨Z493,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2493 57),Z3784⟩,⟨(R u7 Z720 7),Z1562,Z2786,(R (R Z4166 u60 60) u124 124)⟩,⟨Z882,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3257,Z882⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1139 7),Z2333,Z3591⟩,⟨(R Z567 u28 28),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2591 u113 113) u122 122),Z3831⟩,⟨Z768,Z1585,(R Z2832 u39 39),Z768⟩,⟨Z907,(R u37 Z1876 37),Z3322,Z907⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u84 Z999 84),Z2011,Z3390⟩,⟨(R u71 Z367 71),(R u56 Z1186 56),(R u43 Z2383 43),Z3665⟩,⟨Z618,Z1532,Z2700,Z3882⟩,⟨Z795,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z795⟩⟩,⟨⟨Z159,Z1041,(R u106 (R u105 Z2148 105) 106),Z3469⟩,⟨Z457,(R u57 Z1242 57),(R Z2458 u64 64),Z3758⟩,⟨Z700,Z1548,Z2762,Z4034⟩,⟨(R u1 Z827 1),(R (R Z1737 u33 33) u42 42),Z3199,(R u1 Z827 1)⟩⟩,⟨⟨Z263,(R Z1102 u30 30),Z2241,Z3563⟩,⟨(R u43 Z500 43),(R (R Z1339 u89 89) u122 122),(R u57 Z2506 57),Z3791⟩,⟨(R u71 Z736 71),Z1566,Z2798,(R u71 Z736 71)⟩,⟨(R u84 Z891 84),Z1831,(R Z3262 u123 123),(R u84 Z891 84)⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1146 7),Z2345,Z3610⟩,⟨(R Z572 u28 28),(R Z1468 u30 30),Z2610,Z3837⟩,⟨Z773,Z1590,Z2850,Z773⟩,⟨Z915,Z1905,Z3328,Z915⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u84 Z1006 84),Z2029,Z3412⟩,⟨Z386,(R u56 Z1198 56),Z2392,Z3691⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1536,(R u37 Z2714 37),Z3886⟩,⟨Z799,Z1641,(R u57 Z3112 57),Z799⟩⟩,⟨⟨(R u84 Z179 84),Z1054,(R u43 Z2175 43),Z3500⟩,⟨(R u106 Z479 106),(R u57 Z1250 57),Z2465,Z3763⟩,⟨Z704,Z1553,(R u56 Z2767 56),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u65 Z843 65),Z1754,(R (R Z3209 u122 122) u125 125),(R u65 Z843 65)⟩⟩,⟨⟨(R Z269 u5 5),Z1124,Z2267,Z3569⟩,⟨(R u43 Z512 43),(R (R Z1364 u28 28) u59 59),(R (R Z2562 u52 52) u58 58),Z3823⟩,⟨(R u71 Z746 71),Z1572,Z2806,(R u71 Z746 71)⟩,⟨Z897,(R Z1844 u52 52),Z3300,Z897⟩⟩,⟨⟨(R u7 Z336 7),(R u71 Z1158 71),(R Z2354 u42 42),Z3616⟩,⟨Z579,(R Z1472 u30 30),(R (R Z2619 u52 52) u59 59),Z3861⟩,⟨Z777,Z1595,(R u56 Z2863 56),Z777⟩,⟨(R (R Z938 u3 3) u20 20),(R u37 Z1912 37),Z3339,(R (R Z938 u3 3) u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u84 Z1019 84),Z2048,Z3437⟩,⟨(R Z410 u41 41),Z1210,Z2418,Z3721⟩,⟨Z656,Z1540,(R u101 Z2736 101),Z3944⟩,⟨Z803,(R Z1655 u92 92),(R u57 Z3123 57),Z803⟩⟩,⟨⟨(R u84 Z183 84),Z1064,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3524⟩,⟨Z483,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2485,Z3778⟩,⟨(R u7 Z713 7),Z1557,Z2771,Z4153⟩,⟨Z869,(R Z1761 u97 97),(R (R Z3233 u59 59) u64 64),Z869⟩⟩,⟨⟨Z287,Z1128,(R u37 Z2290 37),Z3575⟩,⟨Z546,Z1384,(R (R Z2567 u52 52) u58 58),Z3827⟩,⟨Z759,Z1581,(R u56 Z2813 56),Z759⟩,⟨(R u84 Z903 84),Z1866,(R (R Z3316 u120 120) u124 124),(R u84 Z903 84)⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z1169 71),Z2369,Z3620⟩,⟨(R Z595 u92 92),(R Z1497 u125 125),(R Z2643 u113 113),Z3874⟩,⟨Z782,Z1604,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z782⟩,⟨(R u84 Z947 84),(R u101 Z1932 101),Z3359,(R u84 Z947 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z961,(R u101 Z1939 101),Z3385⟩,⟨(R u71 Z363 71),Z1177,(R u106 Z2374 106),Z3656⟩,⟨Z602,Z1529,(R u84 Z2683 84),Z3879⟩,⟨Z790,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2923 57),Z790⟩⟩,⟨⟨Z87,Z1025,(R u106 (R u105 Z2144 105) 106),Z3452⟩,⟨Z451,(R u84 Z1225 84),Z2444,Z3749⟩,⟨(R Z676 u30 30),Z1545,(R u56 Z2755 56),Z4001⟩,⟨(R u1 Z817 1),Z1724,(R (R (R Z3181 u30 30) u58 58) u64 64),(R u1 Z817 1)⟩⟩,⟨⟨Z247,Z1080,(R u43 Z2228 43),Z3534⟩,⟨Z496,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u57 Z2497 57),Z3786⟩,⟨(R u7 Z723 7),Z1563,Z2788,(R u7 Z723 7)⟩,⟨Z883,Z1818,(R (R Z3258 u123 123) u125 125),Z883⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1141 7),Z2339,Z3593⟩,⟨(R Z569 u28 28),(R (R Z1392 u92 92) u123 123),(R (R Z2592 u113 113) u122 122),Z3832⟩,⟨Z770,Z1586,Z2843,Z770⟩,⟨Z908,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3324,Z908⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u84 Z1000 84),(R u56 Z2023 56),Z3395⟩,⟨(R u71 Z368 71),(R u56 Z1191 56),Z2385,Z3666⟩,⟨(R Z621 u5 5),Z1533,(R u37 Z2703 37),Z3883⟩,⟨Z796,Z1634,(R u57 Z3106 57),Z796⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R Z1046 u5 5),(R u106 (R u105 Z2150 105) 106),Z3472⟩,⟨(R Z462 u42 42),(R u57 Z1244 57),(R Z2459 u64 64),Z3759⟩,⟨Z701,Z1550,(R u56 Z2764 56),(R (R Z4047 u60 60) u124 124)⟩,⟨(R u1 Z830 1),(R u106 Z1749 106),(R (R Z3205 u122 122) u125 125),(R u1 Z830 1)⟩⟩,⟨⟨Z264,Z1111,(R u106 Z2260 106),Z3564⟩,⟨(R u43 Z503 43),Z1341,Z2541,Z3792⟩,⟨(R u71 Z739 71),Z1568,Z2799,(R u71 Z739 71)⟩,⟨(R u84 Z892 84),(R Z1839 u52 52),(R (R Z3263 u123 123) u125 125),(R u84 Z892 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1148 7),Z2349,Z3613⟩,⟨Z573,(R Z1469 u30 30),(R (R Z2615 u52 52) u59 59),Z3840⟩,⟨Z774,Z1591,(R (R Z2855 u103 103) u120 120),Z774⟩,⟨Z917,(R u37 Z1906 37),Z3331,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u84 Z1015 84),(R u56 Z2030 56),Z3432⟩,⟨(R u1 Z389 1),(R u56 Z1202 56),(R u43 Z2394 43),Z3716⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1537,(R u37 Z2716 37),Z3939⟩,⟨Z800,Z1648,(R u57 Z3116 57),Z800⟩⟩,⟨⟨Z180,Z1056,(R u43 Z2177 43),Z3501⟩,⟨Z480,(R u57 Z1251 57),Z2470,Z3764⟩,⟨Z705,Z1554,(R u56 Z2768 56),(R (R Z4111 u60 60) u124 124)⟩,⟨(R u65 Z849 65),(R u106 Z1755 106),Z3211,(R u65 Z849 65)⟩⟩,⟨⟨(R Z270 u5 5),Z1125,(R (R Z2274 u107 107) u124 124),Z3570⟩,⟨Z525,(R (R Z1365 u28 28) u59 59),(R (R Z2563 u52 52) u58 58),Z3824⟩,⟨(R u71 Z748 71),Z1577,(R u56 Z2807 56),(R u71 Z748 71)⟩,⟨Z899,Z1847,Z3306,Z899⟩⟩,⟨⟨(R u7 Z337 7),(R u71 Z1163 71),(R u106 Z2366 106),Z3617⟩,⟨Z581,Z1475,(R Z2620 u59 59),Z3866⟩,⟨Z778,Z1597,(R u56 Z2869 56),Z778⟩,⟨(R (R Z940 u3 3) u20 20),(R u37 Z1913 37),Z3341,(R (R Z940 u3 3) u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u84 Z1020 84) u92 92),Z2052,Z3439⟩,⟨Z440,(R u84 Z1213 84),(R (R (R Z2430 u103 103) u107 107) u109 109),Z3722⟩,⟨Z657,Z1541,(R u101 Z2742 101),Z3948⟩,⟨Z804,Z1656,(R u57 Z3124 57),Z804⟩⟩,⟨⟨(R u84 Z184 84),Z1067,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3525⟩,⟨(R u106 Z484 106),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2486,Z3780⟩,⟨(R u7 Z714 7),Z1558,Z2772,(R (R Z4155 u60 60) u124 124)⟩,⟨Z871,Z1765,(R (R Z3234 u59 59) u64 64),Z871⟩⟩,⟨⟨Z289,Z1129,(R u37 Z2291 37),Z3578⟩,⟨Z547,(R (R Z1388 u89 89) u92 92),(R (R Z2588 u113 113) u122 122),Z3828⟩,⟨Z761,Z1582,(R u56 Z2815 56),Z761⟩,⟨(R u84 Z904 84),Z1867,Z3317,(R u84 Z904 84)⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z1171 71),Z2370,Z3632⟩,⟨(R Z596 u92 92),(R (R Z1498 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z3875⟩,⟨Z783,Z1606,(R u56 (R Z2882 u52 52) 56),Z783⟩,⟨(R u84 Z948 84),(R u101 Z1933 101),Z3372,(R u84 Z948 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R Z969 u67 67),(R u101 Z1941 101),Z3386⟩,⟨(R u71 Z365 71),Z1182,Z2375,Z3658⟩,⟨Z605,Z1530,(R u84 Z2689 84),Z3880⟩,⟨Z791,(R (R Z1630 u30 30) u64 64),(R u57 Z2925 57),Z791⟩⟩,⟨⟨Z141,Z1028,(R u106 (R u105 Z2145 105) 106),Z3456⟩,⟨Z452,(R Z1232 u120 120),Z2453,Z3756⟩,⟨(R Z678 u30 30),Z1546,(R u56 Z2757 56),(R (R Z4014 u60 60) u124 124)⟩,⟨(R u1 Z821 1),Z1728,(R (R Z3183 u30 30) u58 58),(R u1 Z821 1)⟩⟩,⟨⟨Z261,(R Z1098 u30 30),(R u43 Z2230 43),Z3543⟩,⟨(R u43 Z497 43),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u57 Z2499 57),Z3787⟩,⟨(R u7 Z725 7),Z1564,Z2796,(R u7 Z725 7)⟩,⟨Z884,Z1822,(R (R Z3259 u123 123) u125 125),Z884⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1143 7),Z2343,Z3595⟩,⟨(R Z570 u28 28),(R (R Z1393 u89 89) u123 123),(R Z2593 u122 122),Z3833⟩,⟨Z771,Z1588,Z2845,Z771⟩,⟨Z909,(R u101 Z1892 101),Z3325,Z909⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z1002 84),(R u56 Z2025 56),Z3397⟩,⟨(R u71 Z369 71),Z1196,(R u43 Z2388 43),Z3670⟩,⟨(R Z625 u5 5),Z1534,(R u37 Z2710 37),Z3884⟩,⟨Z797,Z1635,(R u57 Z3110 57),Z797⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R Z1049 u5 5),(R u106 (R u105 Z2152 105) 106),Z3479⟩,⟨Z477,(R u57 Z1245 57),(R Z2460 u64 64),Z3760⟩,⟨Z702,Z1551,(R u56 Z2765 56),(R (R Z4062 u60 60) u124 124)⟩,⟨Z833,(R u106 Z1752 106),(R (R Z3206 u122 122) u125 125),Z833⟩⟩,⟨⟨Z267,Z1121,(R u106 Z2262 106),Z3566⟩,⟨Z505,Z1358,Z2548,Z3801⟩,⟨(R u71 Z742 71),Z1569,(R Z2802 u120 120),(R u71 Z742 71)⟩,⟨(R u84 Z894 84),(R Z1841 u52 52),Z3293,(R u84 Z894 84)⟩⟩,⟨⟨Z334,(R u7 Z1149 7),(R Z2351 u42 42),Z3614⟩,⟨Z574,(R Z1470 u30 30),(R (R Z2616 u52 52) u59 59),Z3841⟩,⟨Z775,Z1592,(R (R Z2856 u103 103) u120 120),Z775⟩,⟨Z932,(R u37 Z1907 37),Z3333,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u84 Z1017 84) u92 92),(R u56 Z2031 56),Z3433⟩,⟨(R u1 Z392 1),(R Z1203 u20 20),(R u43 Z2401 43),Z3718⟩,⟨Z652,Z1538,Z2722,Z3941⟩,⟨Z801,(R Z1653 u92 92),(R u57 Z3117 57),Z801⟩⟩,⟨⟨(R u84 Z181 84),Z1058,(R u43 Z2188 43),Z3519⟩,⟨(R u106 Z481 106),(R u57 Z1253 57),Z2483,Z3775⟩,⟨(R u7 Z707 7),Z1555,(R u56 Z2769 56),Z4112⟩,⟨(R (R Z859 u89 89) u113 113),(R u106 Z1756 106),Z3231,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z284,Z1126,(R u37 Z2278 37),Z3572⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R (R Z1366 u28 28) u59 59),(R (R Z2565 u52 52) u58 58),Z3825⟩,⟨(R u71 Z749 71),Z1579,(R u56 Z2808 56),(R u71 Z749 71)⟩,⟨(R u84 Z901 84),Z1848,(R (R Z3311 u120 120) u124 124),(R u84 Z901 84)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1165 71),(R u106 Z2367 106),Z3618⟩,⟨(R Z593 u92 92),(R (R Z1495 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z3868⟩,⟨Z779,Z1598,(R u56 Z2875 56),Z779⟩,⟨(R u84 Z944 84),(R u37 Z1914 37),Z3351,(R u84 Z944 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R u84 Z1021 84) u92 92),Z2055,Z3445⟩,⟨Z441,(R u84 Z1219 84),(R (R (R Z2434 u103 103) u107 107) u109 109),Z3724⟩,⟨Z670,Z1542,(R (R Z2748 u113 113) u125 125),(R (R Z3957 u60 60) u124 124)⟩,⟨Z809,(R Z1657 u92 92),Z3158,Z809⟩⟩,⟨⟨(R u84 Z186 84),(R Z1073 u69 69),(R (R u43 Z2195 43) u59 59),Z3527⟩,⟨(R u106 Z485 106),(R (R Z1312 u28 28) u58 58),Z2487,Z3782⟩,⟨(R u7 Z716 7),Z1559,Z2773,(R (R Z4159 u60 60) u124 124)⟩,⟨Z873,(R u43 Z1773 43),(R (R Z3236 u59 59) u64 64),Z873⟩⟩,⟨⟨Z290,(R u7 Z1135 7),Z2329,Z3579⟩,⟨Z559,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2589 u113 113) u122 122),Z3829⟩,⟨Z762,Z1583,Z2817,Z762⟩,⟨(R u84 Z905 84),Z1868,Z3319,(R u84 Z905 84)⟩⟩,⟨⟨Z360,(R u71 Z1172 71),Z2371,Z3635⟩,⟨(R Z597 u92 92),(R (R Z1499 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z3876⟩,⟨Z785,Z1614,(R (R u56 Z2883 56) u64 64),Z785⟩,⟨(R u84 Z950 84),(R u101 Z1934 101),Z3373,(R u84 Z950 84)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u84 Z997 84),Z1957,Z3388⟩,⟨(R u71 Z366 71),Z1184,Z2382,Z3663⟩,⟨Z609,Z1531,(R (R Z2694 u120 120) u124 124),Z3881⟩,⟨Z794,(R (R Z1631 u28 28) u64 64),(R u57 Z2927 57),Z794⟩⟩,⟨⟨Z156,Z1032,(R u106 (R u105 Z2147 105) 106),Z3458⟩,⟨Z454,(R u57 Z1239 57),(R Z2456 u64 64),Z3757⟩,⟨Z699,Z1547,Z2758,(R (R Z4031 u60 60) u124 124)⟩,⟨(R u1 Z823 1),(R (R Z1734 u33 33) u42 42),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u1 Z823 1)⟩⟩,⟨⟨Z262,(R Z1100 u30 30),(R u43 Z2232 43),Z3545⟩,⟨Z499,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u57 Z2503 57),Z3789⟩,⟨(R u71 Z733 71),Z1565,Z2797,(R u71 Z733 71)⟩,⟨(R Z887 u20 20),Z1825,(R (R Z3260 u123 123) u125 125),(R Z887 u20 20)⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1145 7),Z2344,Z3596⟩,⟨(R Z571 u28 28),Z1447,Z2594,Z3835⟩,⟨Z772,Z1589,Z2847,Z772⟩,⟨Z910,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),Z3327,Z910⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z1003 84),(R u56 Z2028 56),Z3401⟩,⟨(R u71 Z370 71),(R u56 Z1197 56),(R u43 Z2389 43),Z3674⟩,⟨Z628,Z1535,(R u37 Z2712 37),Z3885⟩,⟨Z798,Z1636,(R u57 Z3111 57),Z798⟩⟩,⟨⟨Z178,Z1051,(R (R u106 Z2169 106) u122 122),Z3488⟩,⟨Z478,(R u57 Z1248 57),(R Z2461 u64 64),Z3762⟩,⟨Z703,Z1552,(R u56 Z2766 56),Z4064⟩,⟨(R u65 Z840 65),(R u106 Z1753 106),(R (R Z3207 u122 122) u125 125),(R u65 Z840 65)⟩⟩,⟨⟨(R Z268 u5 5),Z1123,(R u106 Z2264 106),Z3568⟩,⟨(R u43 Z509 43),(R (R Z1363 u28 28) u59 59),Z2551,Z3805⟩,⟨(R u71 Z745 71),Z1571,(R Z2803 u120 120),(R u71 Z745 71)⟩,⟨Z895,(R Z1843 u52 52),Z3294,Z895⟩⟩,⟨⟨(R u7 Z335 7),Z1151,(R Z2352 u42 42),Z3615⟩,⟨Z577,(R Z1471 u30 30),(R (R Z2618 u52 52) u59 59),Z3854⟩,⟨Z776,Z1594,(R u56 Z2862 56),Z776⟩,⟨Z935,(R u37 Z1910 37),Z3337,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u84 Z1018 84) u92 92),(R Z2033 u39 39),Z3434⟩,⟨(R u1 Z398 1),(R u84 Z1209 84),(R Z2406 u39 39),Z3719⟩,⟨Z653,Z1539,(R u101 Z2729 101),Z3943⟩,⟨Z802,(R Z1654 u92 92),(R u57 Z3118 57),Z802⟩⟩,⟨⟨Z182,Z1060,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3521⟩,⟨(R u106 Z482 106),Z1288,Z2484,Z3776⟩,⟨(R u7 Z710 7),Z1556,Z2770,(R (R Z4150 u60 60) u124 124)⟩,⟨Z864,(R u106 Z1758 106),(R (R Z3232 u59 59) u64 64),Z864⟩⟩,⟨⟨Z285,Z1127,(R u37 Z2285 37),Z3574⟩,⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R Z1367 u59 59),(R Z2566 u58 58),Z3826⟩,⟨Z758,Z1580,(R u56 Z2811 56),Z758⟩,⟨(R u84 Z902 84),Z1860,(R (R Z3315 u120 120) u124 124),(R u84 Z902 84)⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1167 71),(R u106 Z2368 106),Z3619⟩,⟨Z594,(R (R Z1496 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),Z3873⟩,⟨Z780,Z1603,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z780⟩,⟨(R u84 Z945 84),Z1931,Z3353,(R u84 Z945 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u84 Z1022 84) u92 92),(R (R Z2058 u103 103) u120 120),Z3446⟩,⟨Z443,(R u84 Z1220 84),Z2435,Z3743⟩,⟨(R Z673 u30 30),Z1543,Z2753,(R (R Z3977 u60 60) u124 124)⟩,⟨Z811,(R Z1658 u92 92),(R (R Z3179 u58 58) u64 64),Z811⟩⟩,⟨⟨(R u84 Z187 84),Z1076,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3528⟩,⟨(R u106 Z486 106),(R (R Z1313 u30 30) u58 58),(R u57 Z2490 57),Z3783⟩,⟨(R u7 Z719 7),Z1560,Z2784,(R (R Z4165 u60 60) u124 124)⟩,⟨Z881,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3246,Z881⟩⟩,⟨⟨Z293,(R u7 Z1137 7),Z2332,Z3589⟩,⟨Z561,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2590 u113 113),Z3830⟩,⟨Z764,Z1584,Z2824,Z764⟩,⟨(R u84 Z906 84),Z1870,Z3321,(R u84 Z906 84)⟩⟩,⟨⟨(R u71 Z361 71),(R u71 Z1174 71),(R u106 Z2372 106),Z3652⟩,⟨(R Z598 u92 92),Z1527,Z2676,Z3877⟩,⟨Z787,(R (R Z1627 u28 28) u30 30),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z787⟩,⟨(R u84 Z952 84),(R u101 Z1937 101),Z3382,(R u84 Z952 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
