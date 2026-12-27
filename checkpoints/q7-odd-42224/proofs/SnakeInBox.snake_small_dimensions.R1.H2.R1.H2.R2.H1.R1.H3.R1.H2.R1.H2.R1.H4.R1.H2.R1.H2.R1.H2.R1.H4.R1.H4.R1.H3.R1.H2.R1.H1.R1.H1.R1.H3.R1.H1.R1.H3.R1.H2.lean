import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2425683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962706092076) (lf 57349) (lf 57349)) (lf 127004935774371) (lf 12544200349672429731860) (lf 7986798679)) (node (node (lf 918828892453707908) (lf 14228774996) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695672361) (lf 1008925627905540248) (lf 3211543)) (node (lf 47832446984211) (lf 138550948757660) (lf 1859683) (lf 3473749)) (node (lf 14966579351) (lf 8560262138234951729288) (lf 62129722662989) (lf 15033491552))) (node (node (node (lf 872488965) (lf 116560447045686) (lf 872488965) (lf 872488965)) (lf 92919941079177) (lf 9002984002601856041108) (lf 8389501021)) (node (node (lf 5435957257) (lf 14227996756) (lf 5435957257) (lf 5435957257)) (lf 3691405347) (lf 53332555767837) (lf 3211559)) (node (lf 7896026205551422750854) (lf 1859779) (lf 1603336999258325028) (lf 3408231)) (node (lf 10805780625) (lf 6241755205) (lf 1135037413930401964) (lf 13087473688))) (node (node (node (lf 73735) (lf 126456320278586) (lf 73735) (lf 73735)) (lf 32438613270563) (lf 9076798002144061571222) (lf 8523751521)) (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 139103053717709) (lf 3506485)) (node (lf 119307817394313) (lf 125908377247941) (lf 131407277777063) (lf 3408249)) (node (lf 3020202019) (lf 1712335) (lf 13577312605488510795824) (lf 10469531676))) (node (node (node (lf 40134926082057) (lf 917571) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 48933972287513) (lf 3449251)) (node (lf 5704491029) (lf 12416524441) (lf 9371950412022486253726) (lf 3211591)) (node (lf 981871590655615122) (lf 40136939708425) (lf 1925227) (lf 10469212167)) (node (lf 125905692565637) (lf 6107603027) (lf 2023603) (lf 13087604776)))) (node (node (node (node (lf 9518817198302440767492) (lf 117659287601196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 121510599237843) (lf 17114783959)) (node (node (lf 647215) (lf 15301640271) (lf 647215) (lf 647215)) (lf 11879702701) (lf 6107586587) (lf 3326231)) (node (lf 87421443301523) (lf 11732696719070832476190) (lf 7181492323) (lf 3539287)) (node (lf 18143888220177) (lf 876635) (lf 59930162339885) (lf 917511))) (node (node (node (lf 2483200005) (lf 126456051843126) (lf 2483200005) (lf 2483200005)) (lf 128105521160359) (lf 48934106587207) (lf 139104597410012)) (node (node (lf 9731940489) (lf 125358687682646) (lf 9731940489) (lf 9731940489)) (lf 12550856883) (lf 68725718556701) (lf 3408169)) (node (lf 10330573015638421454868) (lf 55531042086981) (lf 128108474179749) (lf 3211631)) (node (lf 8264866511433774596240) (lf 14832771277) (lf 110621361578709332567638062) (lf 116558433779736))) (node (node (node (lf 1122439) (lf 13423370312) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 1777753) (lf 1729451534465237088)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (lf 11437512784544503578662) (lf 1826911) (lf 3424567)) (node (lf 7969822190145161576596) (lf 8412634141899923931268) (lf 8781695141208057757862) (lf 3539321)) (node (lf 55528357437477) (lf 1712209) (lf 1007715) (lf 13892812828))) (node (node (node (lf 84122371432581) (lf 17047249022) (lf 84122371432581) (lf 84122371432581)) (lf 4228243495) (lf 6510288921) (lf 3547567)) (node (lf 117108525670547) (lf 11585104751532957909034) (lf 106389051217826615441096736) (lf 3408201)) (node (lf 10478164982626875818004) (lf 12101460473106039095304) (lf 8255299691) (lf 11543830572)) (node (lf 1026915284316102788) (lf 14698586323) (lf 1108019663920054450) (lf 116559507521576)))) (node (node (node (node (lf 1597573) (lf 11543642156) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 121510330785941) (lf 16577650871)) (node (node (lf 1433745) (lf 16912449615) (lf 1433745) (lf 1433745)) (lf 11879653521) (lf 14967070931) (lf 3522841)) (node (lf 118208171548823) (lf 12349472928) (lf 15369789603) (lf 3490145)) (node (lf 123705863954589) (lf 1794253) (lf 130307900350637) (lf 17046683655))) (node (node (node (lf 10000343173) (lf 13087752250) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 103367511432038939215151174) (lf 140204243271902)) (node (node (lf 14026940553) (lf 139652339056726) (lf 14026940553) (lf 14026940553)) (lf 12550824083) (lf 123709890977949) (lf 3309867)) (node (lf 88520954929301) (lf 97926681079912863791333380) (lf 9003056068993060733092) (lf 3441009)) (node (lf 12013838499) (lf 13758931085) (lf 140203773485231) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (lf 59926403964965) (lf 6510288983) (lf 3219847)) (node (lf 5704425491) (lf 1107986675685277862) (lf 140202833862871) (lf 3359035)) (node (lf 1269787) (lf 98530627489893313900199942) (lf 128108608659657) (lf 3416479)) (node (lf 3020201989) (lf 114912724066449) (lf 679987) (lf 125354795368476))) (node (node (node (lf 92919001391241) (lf 117661166649416) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 119311441764505) (lf 3227913)) (node (lf 117108525670533) (lf 1532077) (lf 123709890961617) (lf 3162443)) (node (lf 14832345237) (lf 119311039013063) (lf 16040943843) (lf 1597575)) (node (lf 30239724216359) (lf 14698569875) (lf 138554908639444) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 1333091880732508168) (lf 121510330671253) (lf 8523833435)) (node (node (lf 927837191354318982) (lf 117661971955796) (lf 927837191354318982) (lf 927837191354318982)) (lf 483379) (lf 68725718605909) (lf 3440925)) (node (lf 118209782210711) (lf 811075) (lf 1876069) (lf 3457381)) (node (lf 10805813401) (lf 1925315) (lf 130307497500845) (lf 94568200896536))) (node (node (node (lf 11074183301) (lf 116560715481146) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123400) (lf 103367511432038389123694614) (lf 140204243271902)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 20669939732) (lf 123709890928797) (lf 3375413)) (node (lf 88520954929289) (lf 112713432342661) (lf 13208400242012121219142) (lf 3359091)) (node (lf 1351717) (lf 663631) (lf 1144045712696787118) (lf 92369446043676))) (node (node (node (lf 22541666164741) (lf 15033983072) (lf 22541666164741) (lf 22541666164741)) (lf 11611234445) (lf 53332287332425) (lf 3318163)) (node (lf 1677893637) (lf 1107986125593821334) (lf 140202699612319) (lf 3547567)) (node (lf 10404224882845128286226) (lf 8486430125394151096454) (lf 128108541542600) (lf 3441023)) (node (lf 125905424130211) (lf 941365585509941392) (lf 2007251) (lf 139648446742556))) (node (node (node (lf 7379454313395251101828) (lf 13422690376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450033) (lf 123709622493385) (lf 3260687)) (node (lf 30238247673875) (lf 1417373) (lf 1013431976714764448) (lf 3293515)) (node (lf 10805829783) (lf 114912455598217) (lf 62129722712165) (lf 1695879)) (node (lf 88858040197222780681601030) (lf 46734814781461) (lf 974935) (lf 100067101294636))))) (node (node (node (node (node (lf 155653) (lf 11543371820) (lf 155653) (lf 155653)) (lf 100617059377319) (lf 12544182333624451366932) (lf 7986798647)) (node (node (lf 253969) (lf 14362001487) (lf 253969) (lf 253969)) (lf 62125695639569) (lf 1008925627771322520) (lf 3227927)) (node (lf 47832447049751) (lf 34638576148527) (lf 6913040483) (lf 3490133)) (node (lf 999887088878043286) (lf 8560262142083443769480) (lf 62129722662957) (lf 15301640199))) (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 128104447402149) (lf 9003002017000365523092) (lf 1711436586065690716)) (node (node (lf 3288604689) (lf 138552693194836) (lf 3288604689) (lf 3288604689)) (lf 3691405331) (lf 68725987057693) (lf 3260711)) (node (lf 1253401) (lf 1613893) (lf 1603340847750348836) (lf 3457383)) (node (lf 123705863905425) (lf 7315497029) (lf 1957999) (lf 109961363914776))) (node (node (node (lf 188423) (lf 12483166266) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 9076770979996205891734) (lf 1024113)) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (lf 30239992635415) (lf 139103053717661) (lf 3522869)) (node (lf 119309428007049) (lf 117111747289221) (lf 128108608413863) (lf 3449251)) (node (lf 6778298403) (lf 1695943) (lf 974947) (lf 13087506460))) (node (node (node (lf 79790579942186610048679940) (lf 1597552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228259887) (lf 5973385241) (lf 3482023)) (node (lf 5704425477) (lf 101717040758936) (lf 1843297) (lf 3227975)) (node (lf 981886983818403986) (lf 44535120437257) (lf 7449976939) (lf 10470088732)) (node (lf 774711505958748292) (lf 5704933395) (lf 1859795) (lf 109962437656616)))) (node (node (node (node (lf 1106053) (lf 123156845821996) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 119311307530437) (lf 17114783927)) (node (node (lf 9961593105864873607174) (lf 15302516836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702697) (lf 14967087323) (lf 3375385)) (node (lf 100615582834835) (lf 1515697) (lf 6913024035) (lf 3178845)) (node (lf 53328528777241) (lf 12175328519692063703106) (lf 68726792233005) (lf 1106032))) (node (node (node (lf 4630683653) (lf 12214730806) (lf 4630683653) (lf 4630683653)) (lf 97318121808009) (lf 48934106587159) (lf 2089087)) (node (node (lf 14026940557) (lf 126458199326806) (lf 14026940557) (lf 14026940557)) (lf 12282388643) (lf 105181121531399715726983244) (lf 3457321)) (node (lf 10330573011789929414664) (lf 55530505150469) (lf 9003074085041039229124) (lf 3285391)) (node (lf 2886000675) (lf 15906513101) (lf 110621361574202983892762670) (lf 117657945423896))) (node (node (node (lf 1237127) (lf 647235) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 53332287348821) (lf 3162371)) (node (node (lf 1677893651) (lf 16912449648) (lf 1677893651) (lf 1677893651)) (lf 11437512784544503578646) (lf 105784551419033653416149022) (lf 3473719)) (node (lf 7969822186296669536392) (lf 8412670172895966150788) (lf 9076843046387410583718) (lf 3187075)) (node (lf 2751766533) (lf 62127843418185) (lf 1007667) (lf 116558702215196))) (node (node (node (lf 92919001325701) (lf 13422420040) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 5973286937) (lf 3383707)) (node (lf 86321931657349) (lf 11585104751532957909018) (lf 123710025212121) (lf 3424585)) (node (lf 10478164982626875768844) (lf 12101460473106039078920) (lf 16040960235) (lf 12214255623)) (node (lf 1368103) (lf 14295916691) (lf 16980549861) (lf 117659019165736)))) (node (node (node (node (lf 1204359) (lf 138550008840236) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 117112149942421) (lf 25233899608)) (node (node (lf 1302663) (lf 16913129596) (lf 1302663) (lf 1302663)) (lf 797232803100295312) (lf 999920078253867162) (lf 3195163)) (node (lf 118209782161559) (lf 565315) (lf 15772475619) (lf 3514795)) (node (lf 10805829785) (lf 1925325) (lf 139104127639725) (lf 17046757502))) (node (node (node (lf 11074084997) (lf 109963645616186) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 103367511432038939215151126) (lf 17114775790)) (node (node (lf 14027071633) (lf 125359358771296) (lf 14027071633) (lf 14027071633)) (lf 837769598262853778) (lf 139103053766869) (lf 3440941)) (node (lf 84122774184073) (lf 97926681115943859833552900) (lf 9003074083391570215076) (lf 3457393)) (node (lf 11476983971) (lf 15906611405) (lf 140203773452463) (lf 10201464856))) (node (node (node (lf 13745036271621) (lf 14228676692) (lf 13745036271621) (lf 13745036271621)) (lf 11068262641749675245580) (lf 5973401673) (lf 3227907)) (node (lf 15944596496389) (lf 1107986675685277846) (lf 123710025162911) (lf 3391803)) (node (lf 32437673631771) (lf 98531217785703672605851654) (lf 128108608659625) (lf 3441021)) (node (lf 6778363941) (lf 123709085556881) (lf 13651140118577370775602) (lf 126454307012636))) (node (node (node (lf 110511187435657) (lf 123158724870216) (lf 110511187435657) (lf 110511187435657)) (lf 16040452267) (lf 123709622509769) (lf 3162383)) (node (lf 702645114753925252) (lf 1532061) (lf 123709890896033) (lf 3195211)) (node (lf 4228112411) (lf 128107132035271) (lf 16040943787) (lf 13422878792)) (node (lf 56628540153895) (lf 1744981) (lf 2023543) (lf 11275206696)))) (node (node (node (node (lf 1597603) (lf 109963377180726) (lf 1597603) (lf 1597603)) (lf 1333091880732491784) (lf 9003002018649834406084) (lf 8523833403)) (node (node (lf 1187857) (lf 123159530176596) (lf 1187857) (lf 1187857)) (lf 417827) (lf 51133398294557) (lf 3473693)) (node (lf 6715326495144419672198) (lf 1614019) (lf 59930162520133) (lf 3506533)) (node (lf 123705863938201) (lf 1925339) (lf 139104127393965) (lf 100065759117336))) (node (node (node (lf 13221666949) (lf 117660227125306) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034107016) (lf 122610110881943) (lf 1040509)) (node (node (lf 1812111379) (lf 139653010145376) (lf 1812111379) (lf 1812111379)) (lf 169328146415636) (lf 139103322218701) (lf 3391797)) (node (lf 119307817394327) (lf 125908377215173) (lf 13208400242012121219110) (lf 3391859)) (node (lf 24741763391523) (lf 647239) (lf 62129856946225) (lf 94568469331996))) (node (node (node (lf 40134925950981) (lf 15301640259) (lf 40134925950981) (lf 40134925950981)) (lf 15906218149) (lf 6510288981) (lf 3326211)) (node (lf 5704458261) (lf 12416639145) (lf 140202699579551) (lf 3178821)) (node (lf 10404368998033204142098) (lf 8486466157489704943750) (lf 128108541542568) (lf 3342721)) (node (lf 125905692565667) (lf 1008921229322190992) (lf 2007219) (lf 94569274638376))) (node (node (node (lf 24740957921293) (lf 138551887888456) (lf 24740957921293) (lf 24740957921293)) (lf 26941189365801) (lf 123709622493337) (lf 3293455)) (node (lf 47830433718291) (lf 2072749) (lf 1013431976714698912) (lf 3375445)) (node (lf 14966595743) (lf 8560262142083443769540) (lf 59930565189677) (lf 14228185172)) (node (lf 88859811084653856798556166) (lf 51133264076869) (lf 974903) (lf 102266124582956))))) (node (node (node (node (node (lf 286725) (lf 13892943916) (lf 286725) (lf 286725)) (lf 127005338443943) (lf 12544200348022960848916) (lf 7986667575)) (node (node (lf 385041) (lf 15033172047) (lf 385041) (lf 385041)) (lf 11216124826914795126800) (lf 1794139) (lf 3277079)) (node (lf 84022336846697872777953286) (lf 34638576148511) (lf 7181475939) (lf 3359063)) (node (lf 1318945) (lf 8560262142083443753096) (lf 68727060930605) (lf 15301927012))) (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (lf 97318121824393) (lf 9003002018649834291348) (lf 16980549853)) (node (node (lf 5436088337) (lf 139652204838996) (lf 5436088337) (lf 5436088337)) (lf 3959840803) (lf 68725718556749) (lf 3309863)) (node (lf 48929945346069) (lf 46734412161093) (lf 130307497681093) (lf 3539303)) (node (lf 15100813465) (lf 7315628109) (lf 62129856929895) (lf 10201194520))) (node (node (node (lf 319495) (lf 138550948364346) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 9076798002144061472918) (lf 1024097)) (node (node (lf 12013723795) (lf 15435956326) (lf 12013723795) (lf 12013723795)) (lf 34638307581975) (lf 8265136760400524181660) (lf 3359031)) (node (lf 6789122479188201341064) (lf 125908377182341) (lf 9076870068535266394310) (lf 3473785)) (node (lf 3020234789) (lf 1827023) (lf 974931) (lf 109961632350236))) (node (node (node (lf 79791760533807327459983364) (lf 16912449603) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449485359) (lf 6510288969) (lf 3490053)) (node (lf 83418980732527781374738436) (lf 1531963) (lf 6510321753) (lf 3342663)) (node (lf 1286173) (lf 12101460473106039095364) (lf 7315742763) (lf 11275395112)) (node (lf 1026915284316102818) (lf 5839151123) (lf 1859763) (lf 11274936360)))) (node (node (node (node (lf 1204357) (lf 125355869110316) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 119311307530389) (lf 16577781975)) (node (node (lf 1187975) (lf 917583) (lf 1187975) (lf 1187975)) (lf 11879686313) (lf 14832853203) (lf 3408153)) (node (lf 118207768879251) (lf 1515681) (lf 15504023779) (lf 3244383)) (node (lf 53328528744465) (lf 1695949) (lf 110016824881924623630630988) (lf 16912449543))) (node (node (node (lf 4630814725) (lf 138550679928886) (lf 4630814725) (lf 4630814725)) (lf 128104984289445) (lf 52232775721031) (lf 8523735103)) (node (node (lf 10805715081) (lf 14362214486) (lf 10805715081) (lf 10805715081)) (lf 12282388627) (lf 123709890978005) (lf 3522857)) (node (lf 10330573015638421454856) (lf 55531042021381) (lf 9003074085041039229092) (lf 3309935)) (node (lf 11208532131) (lf 14832738501) (lf 140203773485287) (lf 123155503644696))) (node (node (node (lf 1368199) (lf 1597519) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 48934106603593) (lf 3187075)) (node (node (lf 1946329107) (lf 17046683760) (lf 1946329107) (lf 1946329107)) (lf 11437512780695877238806) (lf 123710025195735) (lf 3506487)) (node (lf 7969822190145161576584) (lf 1630279) (lf 9076870068535266164902) (lf 3219847)) (node (lf 6778331173) (lf 53331750363153) (lf 811091) (lf 117658213859356))) (node (node (node (lf 110511187370117) (lf 13893173320) (lf 110511187370117) (lf 110511187370117)) (lf 11879702695) (lf 123709622509781) (lf 3178761)) (node (lf 117108525703317) (lf 11585104749883086422042) (lf 123710025212113) (lf 3457353)) (node (lf 14832345243) (lf 114912455614661) (lf 15906726115) (lf 12214919222)) (node (lf 30239321546787) (lf 14698602707) (lf 16980549845) (lf 123156577386536)))) (node (node (node (node (lf 1335431) (lf 139649520484396) (lf 1335431) (lf 1335431)) (lf 1333091880732508196) (lf 121510599237829) (lf 8389615675)) (node (node (lf 1433735) (lf 17046683727) (lf 1433735) (lf 1433735)) (lf 1466419) (lf 1810525) (lf 3244315)) (node (lf 100615985488019) (lf 581699) (lf 15504007331) (lf 3375461)) (node (lf 123705863954585) (lf 1925327) (lf 139104127590605) (lf 85772107743256))) (node (node (node (lf 13221568645) (lf 12482895930) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 103367511405016791359471638) (lf 17114775774)) (node (node (lf 14027202705) (lf 126458870415456) (lf 14027202705) (lf 14027202705)) (lf 169328146415636) (lf 123709890928845) (lf 3457325)) (node (lf 101715094462613) (lf 117111747322053) (lf 9003074085041038983332) (lf 3482023)) (node (lf 12013854883) (lf 15906480269) (lf 1144045712696983758) (lf 138548666662936))) (node (node (node (lf 22541129293829) (lf 14362894422) (lf 22541129293829) (lf 22541129293829)) (lf 11068532859376786292772) (lf 48934106505241) (lf 3252619)) (node (lf 1946361877) (lf 9076626847213796245654) (lf 140202833862815) (lf 3277119)) (node (lf 32437539397651) (lf 127008023060679) (lf 128108608430249) (lf 3473789)) (node (lf 6778298373) (lf 123709085524113) (lf 2023669) (lf 10469900316))) (node (node (node (lf 110512261243017) (lf 125357748158536) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 123709622509721) (lf 3211535)) (node (lf 954848892909928580) (lf 2072763) (lf 1013431976714764496) (lf 3244363)) (node (lf 4228112407) (lf 119310502125705) (lf 1071986469458690218) (lf 647175)) (node (lf 56628540137507) (lf 48933972369477) (lf 1040503) (lf 138549740404776)))) (node (node (node (node (lf 873787397950718084) (lf 12214460470) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 8117540287063797563540) (lf 8255266875)) (node (node (lf 2214731785) (lf 125358553464916) (lf 2214731785) (lf 2214731785)) (lf 417811) (lf 53332555767885) (lf 3490077)) (node (lf 7895918115861830975622) (lf 1630403) (lf 1603340847750594628) (lf 3539301)) (node (lf 123705863938193) (lf 1053962173398220994) (lf 1135037413930598604) (lf 102264782405656))) (node (node (node (lf 13221798021) (lf 123157785346106) (lf 13221798021) (lf 13221798021)) (lf 1400875) (lf 9076798002144061571270) (lf 1040497)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (lf 169328146415636) (lf 123709890863261) (lf 3424565)) (node (lf 119307280507017) (lf 117111478853765) (lf 13208400238163494748198) (lf 3252619)) (node (lf 2751766563) (lf 778319) (lf 7584211025) (lf 100066027552796))) (node (node (node (lf 22541666230281) (lf 15302418532) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 53332287332377) (lf 3350935)) (node (lf 1946329093) (lf 12416639129) (lf 8265145767599913156766) (lf 3195205)) (node (lf 10404369013426501148690) (lf 1646665) (lf 128108541313192) (lf 10200743943)) (node (lf 125905692598437) (lf 1728595) (lf 2023651) (lf 100066832859176))) (node (node (node (lf 24740957888517) (lf 139651399532616) (lf 24740957888517) (lf 24740957888517)) (lf 62125695688745) (lf 119311307448473) (lf 3326223)) (node (lf 30238650343447) (lf 2072733) (lf 1013431976446263456) (lf 3391829)) (node (lf 10671579287) (lf 7969930299079227113608) (lf 68726792478765) (lf 14362402902)) (node (lf 96218610196643) (lf 51132995510293) (lf 8523800679) (lf 11543273516))))) (node (node (node (node (node (lf 548869) (lf 116559775957036) (lf 548869) (lf 548869)) (lf 127005875314855) (lf 12544200349672429617172) (lf 17114783975)) (node (node (lf 647185) (lf 15034081376) (lf 647185) (lf 647185)) (lf 97318524526761) (lf 6241869851) (lf 3293463)) (node (lf 84023517438318590189256710) (lf 69823216705591) (lf 6778806307) (lf 3408215)) (node (lf 18144022470681) (lf 647245) (lf 68726792429613) (lf 15436144742))) (node (node (node (lf 4630585349) (lf 125356540198966) (lf 4630585349) (lf 4630585349)) (lf 128104984289447) (lf 1761367) (lf 16980484317)) (node (node (lf 5436219409) (lf 123159664394326) (lf 5436219409) (lf 5436219409)) (lf 3959840787) (lf 51132995575837) (lf 3375401)) (node (lf 48929945346057) (lf 55531042054213) (lf 130307766132933) (lf 3178861)) (node (lf 15100813457) (lf 14027432133) (lf 69826572574823) (lf 13892780056))) (node (node (node (lf 581639) (lf 139650460008506) (lf 581639) (lf 581639)) (lf 10994736881380318601250) (lf 9076798001593970114710) (lf 925793)) (node (node (lf 12013756563) (lf 138553901154406) (lf 12013756563) (lf 12013756563)) (lf 65424633159703) (lf 9298154428528259072156) (lf 3408183)) (node (lf 7969714099905612644488) (lf 7822338331541218279556) (lf 9076870068535266394278) (lf 3506553)) (node (lf 24741763391493) (lf 1958095) (lf 974899) (lf 10469629980))) (node (node (node (lf 79791760605864921497911300) (lf 16913031292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3154468903) (lf 53332287234073) (lf 3514795)) (node (lf 117108257235091) (lf 34638576050203) (lf 6510288929) (lf 3375433)) (node (lf 10477894764999764770828) (lf 12101460469257547055112) (lf 7449960547) (lf 11543085063)) (node (lf 1026915284114751620) (lf 14430150867) (lf 1728691) (lf 13892911144)))) (node (node (node (node (lf 1335429) (lf 126455380754476) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 121510330785989) (lf 16577781943)) (node (node (lf 1302673) (lf 1695856) (lf 1302673) (lf 1302673)) (lf 11879686289) (lf 14832853147) (lf 3490073)) (node (lf 100615985504407) (lf 1450145) (lf 15772459235) (lf 3318163)) (node (lf 10625756950164884652048) (lf 1679555) (lf 139104127639781) (lf 16912539772))) (node (node (node (lf 78582687194285503361908741) (lf 139650191573046) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 128104984289417) (lf 48934106488855) (lf 115457101795695841518534718)) (node (node (lf 11879456905) (lf 138552827412566) (lf 11879456905) (lf 11879456905)) (lf 12550824099) (lf 139103322218715) (lf 3195179)) (node (lf 10330573015638421438472) (lf 97926090784102505085681668) (lf 8707908163813707907236) (lf 3375473)) (node (lf 11476967587) (lf 15906480325) (lf 131407411994799) (lf 125354526933016))) (node (node (node (lf 1630343) (lf 1695939) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 5973401685) (lf 3195139)) (node (node (lf 46731190509587) (lf 139654889193596) (lf 46731190509587) (lf 46731190509587)) (lf 828762948696850582) (lf 140202833862875) (lf 3522871)) (node (lf 7969822190145161560200) (lf 56630687899719) (lf 9076870067985174806694) (lf 3391869)) (node (lf 55528088969221) (lf 123709085556937) (lf 811059) (lf 123155772080156))) (node (node (node (lf 110512261111941) (lf 116561655005256) (lf 110512261111941) (lf 110512261111941)) (lf 16040468655) (lf 119311441764553) (lf 3211529)) (node (lf 117108257235077) (lf 102816283967642) (lf 123710025212065) (lf 3490121)) (node (lf 10805813397) (lf 119310502125765) (lf 15906726059) (lf 12483354682)) (node (lf 56627600613411) (lf 14430134419) (lf 16443547861) (lf 125355600674856)))) (node (node (node (node (lf 1335443) (lf 102266795671606) (lf 1335443) (lf 1335443)) (lf 1333088032240467976) (lf 121510599237781) (lf 8523833451)) (node (node (lf 1433759) (lf 17047347326) (lf 1433759) (lf 1433759)) (lf 450611) (lf 53332555817045) (lf 3277083)) (node (lf 118209782145171) (lf 680003) (lf 15772442787) (lf 3391845)) (node (lf 15100813471) (lf 1794243) (lf 139104127590573) (lf 92369177608216))) (node (node (node (lf 13221601413) (lf 13893058618) (lf 13221601413) (lf 13221601413)) (lf 8560118005452542083208) (lf 103367511432038939215052822) (lf 17114710238)) (node (node (lf 7674638256168252833928) (lf 15033303136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 20669939748) (lf 139103322218709) (lf 3309873)) (node (lf 119307280507029) (lf 125907840344261) (lf 1892455) (lf 3539313)) (node (lf 8338730055520019054755) (lf 8707854109071898083468) (lf 1076488969238724782) (lf 139648178307096))) (node (node (node (lf 40133315338245) (lf 15033172035) (lf 40133315338245) (lf 40133315338245)) (lf 11068532859376786243596) (lf 5973401625) (lf 3285391)) (node (lf 46731190542357) (lf 1107986675685179542) (lf 140202699612375) (lf 3350935)) (node (lf 50031738724379) (lf 7896134315035445444742) (lf 128108474212521) (lf 3383707)) (node (lf 95119098552483) (lf 1008921229322191048) (lf 2007267) (lf 138548935098396))) (node (node (node (lf 7379382255801213173892) (lf 126457259802696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1071953480082866342) (lf 119311441666201) (lf 3244303)) (node (lf 1237015) (lf 16980074653) (lf 8302034753247350751392) (lf 3260747)) (node (lf 10805829787) (lf 128107132035269) (lf 1941613) (lf 1105999)) (node (lf 56628540203047) (lf 48933972369429) (lf 974951) (lf 139649252048936)))) (node (node (node (node (lf 1089541) (lf 13893025846) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 9003002018649834406036) (lf 2072701)) (node (node (lf 3288473609) (lf 126458065109076) (lf 3288473609) (lf 3288473609)) (lf 3959873587) (lf 68725987057749) (lf 3178785)) (node (lf 7896026205551489900678) (lf 1728707) (lf 1603340847750594596) (lf 3359079)) (node (lf 15100813469) (lf 1679437) (lf 1067481769849749676) (lf 10201096216))) (node (node (node (lf 7231862348606289805445) (lf 125356808634426) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438747504683) (lf 8191327264458147414166) (lf 1040481)) (node (node (lf 10134659219) (lf 15301738596) (lf 10134659219) (lf 10134659219)) (lf 20669825044) (lf 139103322218653) (lf 3473717)) (node (lf 101715631349909) (lf 125907571875973) (lf 13208400242012120989734) (lf 3375481)) (node (lf 55528088969251) (lf 909391) (lf 7584210993) (lf 102265050841116))) (node (node (node (lf 40133852274697) (lf 15436636262) (lf 40133852274697) (lf 40133852274697)) (lf 8707655931444491223180) (lf 5973385289) (lf 3416479)) (node (lf 46731190509573) (lf 101717107875993) (lf 9371954918371161129118) (lf 3342661)) (node (lf 837756402579759250) (lf 48933166964805) (lf 128108407095464) (lf 10201653272)) (node (lf 125905424130181) (lf 5839167571) (lf 2023635) (lf 102265856147496))) (node (node (node (lf 918820095555379332) (lf 14227767375) (lf 918820095555379332) (lf 918820095555379332)) (lf 26941055115281) (lf 123709622395033) (lf 3178773)) (node (lf 47832447000599) (lf 16979959965) (lf 1013430876934635680) (lf 3424597)) (node (lf 14966579355) (lf 8560226109437932765320) (lf 68727060930661) (lf 15033171975)) (node (lf 100616656707747) (lf 12544200349672429731908) (lf 8523800631) (lf 13087637548))))))
set_option maxRecDepth 524288 in
private def p2425683 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x251c4a88205048a22d4412829705761afc39a894b0a0624fa0b5c69702d612a445c49658e321cd438049638406258616785e105ad257e0ff82ab059d213e18d831d071e213c1ed837c92ab05340c986b10131254614582030471238e33186be8def02644aa889c8d630f041e183828d2f12840b5c16b0d32198435e86ff057a17442024245848a2522343c7350d69195e02b865702ba200232bc0f700a2057432b466b91c61c5a32bc2e1128e202c1d2c64710210b9e145809885871d4438b423588b6258c4a4415d846a027c04e8053010e020c01280230042001c0018001057e1ae435e866b0cc21b1434c86b302d6095c1298487074a15941c586b10dee194432b86810d2e0414083815d0c0a0a7c17382c8848b1bfc2508960846b091411a82c28d0b0fa420f46598cb21a1a161c05500a6020c04286850586027c0128023004225944a887da8947128c0b549518fe6253e321895e91d706940a3457f8bde178c288894f08410b1e3048440846b0144010802700460094029805700aa027c0f58083010a1a14161824512ca0b1c3d18799051a08d43d782bb0d7e198c38c87b30a4615fc17d87b4858f014401080270046009404d805300ae015407b81eb0106021434282c7003e027c161824512ca254415d86bb0d7e1b0432f86630cce1d0438c870311d60b8443c86130892191c0a681a510e523ae17088ea91db17b4476495786aa152a475c8eb0aaa148428188c50c261124323814d034a22d2475c239051a0a2c3b4880511d602644038955832611f40a6495180a20084011802500a6015c02a81eb01060214342809f058609144b282bb0d82199c3818957003e014404d805701ee24f4011802712a20b842ab8237047207743b4880512a9259615a82530d7a1d0c35949638e16184a4a1c953057512ae1468810848b021402a84ab1286020c02986850586009401182bb010a01541228025004e254e35f8663127f1c642904245800a0004281850503f6091449f86a091d70fcc28c816511d6079c00b80f5028a052c0d2844912a52586330869902d523ae4028769046e08c42aa828b101e026428181930a42053438b844911d5250e255823d0106021402980550d0a0b0c0f5809d00ae00940118021003e250c3f087650fc61f6c3f7879712c21fa42f7847d06760aec35e86610d3205ac24a841b0bc6179c1f5801d03b606da4b0c2bb0d7a198434c816b0952257e17d87f49287014c25581eb00ae01444a187a30f321ebc146823583ba155c11a4943895607ac07b805700a2007c4a1893d92ae24f44aec95d03ba076440387ff0ed20074170895988fa25624aec80d0f0a217444e82e103ae256e23e801d12b3039c0a549438956020c042805300aa1a1416181eb00ae0094011805105761b0433387031286255e43a880105c20a340ee8230928703dc04d8023004e01444a189510aae07743b4880505c208e44aac28b0132064c0a6844908fe254e20384a110152546170894b1293128422d84069287014449ec93d0aae0b8411b493f8e9a1aba49ec80d05c20a34118472788061c2e47887408df319ac38f85388d63021400286af127e24f2351c853003912ae041808500a6015434282c30002000c4a181071292027c04e8087004a008c0138021000e001415a86a30d7a1afc36086f10de61be433086630cce193432886590d321acc38c87030e161c9c35086b102d6095c0fd893f0aca12ac2c6c5030a4112ae4a6858d0b0a191c25546218ef6220404c458d8c4216324a7c0e7003925361ef844f080520c6418876f003925063f689411299252e459894b129b11fc0a6494b834a22ca4a4c09f013a00940118021056a1af433086990d6605ac1d28256928f11fc0d2814c928b069427f49438106021402980550d0a0b0c04f809d010e00940118021000e1a0432886f30d4525060d287ec927f0e240ab8246927b1bcc34980870106001c001815d04860e2a351c2b50d7a198434c86b302d6095c1d284870aca0e2a342c0050006000408281f90d0a1cac351492d899e18a42c7892c8d171b143ab868a8ceb022c1c586750e9a1bca49dc5e3081614c249cc4b7083d1c463898710926f0f9c22146cf8cd21b3a49ac50d0aa6151a499c8ff0e7d030e0be80c3023524c60d882ad003924be1f384408d931d0c364492d8b2a0e72495c3c90b8124a60f9853a924f115c43849258572248e33486c292430f9c21e491f8d761a363a8868c923b241c360491b81ce0fac20f49198346026239cc7390ba5245e301853b0b9e0b3233ec6e50cbb022c32e867c82a305440c14915838a0ada489c1d3056d24460d98210921f065c0d38098921b1b0c30986690e91242e0e682b6921323943a949078cce1c0a482c29905711d3e3a8874e920723f439f490187e217a247fc7570e3d23f63ab86c491f70024045864f0e9a19d247cc0090ca7195432948f78d7e23d639a871891e70a5c15c48f18ea21bf2477c0090716194c39e86f491db12dc31448eb8cbe23a63a0861291cf0e6c26348e58cc21af232dc0090cba196a471c7510e8123863a088df8ea21aea1ccc399003923760f9853b0b9e0b2246dc8db08a2119443848db914e114c43948d988a211a43d548d79132114444d48d58892234c453889b08a6106c19d887291a71124228846510e22264468c33b0835) (q (ReplayFast.packedGroup 6 0x1bca436c0db057d07a63ab870483cb079400781e8891f030424781608e57068414886d585c20c4233cc6790e561b5233fc1df046d039600480e50c961d2c33f46ff8682106a379c3e908451bc6286833b0aa214c235ac5ef03be0d1429846b38b5a18ca358c3ed08791abe08780988d3b0fa420d46838a1e14aa340c2070a95194607784208c9b01b419e83808afb1a0c2be864d0fa915f62be87d90c7a1f522bec613089219443e6845108ae113c3e787950f9615f434084b70d371f5c34bc6430fa91a060d284f88afb184c32887cd08a21f3c267844f0f96114c3e284570f2a11243e487c30faa190c2be87d7034a0bec25b87bb09fe18a449683cf0aee0bd43e8839d0f7e15ac14c81d30c660adc30386bf0fa6199e331871902b9194612986828c9b18f43ec85f30bf21f342c5c4d10c6915f62fc86130c86113c3eb85ed0f95159632686f107150916089835508850576281851e82b30d6c2aa8356810f0f7c219408386ce02841b2407f8ba2100a02bc61b05d101562e485cb0a42014e47b82b6804309d41378238800f1d4c3a186fe800b0a3412240038bfe0c1c1654001804e008c002805500fe1fd402880f700ae1f8c0108025013a056402987970d3605743dc809f033215943f482dd0fba097c36086670e061a5c00080030106253408386810ca21bcc35e86610d66021c003857d05f21f6a2bec2570afa162c1c5415d82ba0b7414b87dc8d3719144a0407f800a01540ac809d004a008c010807e8d331fb432387f280ff01fc17e87b880ff01fc17a87de8cab0cec295400580a6001432a89728d2f0f8424c84048cab014c00280210046009404e815905ea0bf43ce807f0f29121e379838a856b135431a41678cce1a72002c15901ee027402b809b004a008c013802100a2007c00282e102ce1f1432a8199029a0bcc419844905320af436086670e062534203887108ea21cc24f82fd10f5059e15a84490ee621b4170884902ce1a6433086bd0dfe097c15e881b0ba2258c4af840301320074437819301ce051215ac2e10ee621b40a681930132258c40d829702b9001600280f700a2009c0118025056a0b84179847f090e1a4e32284898c8622da243c165129e121c38186670d820af414c82fd1089121e23b894d05fa22ba15ac2e105690b3e0f581b6856b014407b848884a71344123c6090c6909160eb8230820b03b426185ed07ce107a002c00500a203dc1708692800b0b8402880f7000a251c4b5407f85320572002c01f00a200840138023004a026c02b809d013e03dc0ac8053010a020c00280030002059c34c869b0cc2198c35e86ff0d6a097c15e8105052a174414c86810ca21abc2438247056a053412988050d62251c03f8245110d0ad6224847d08060ad4403425385e2094a15ac07f0d2d094e12987f902ee0b3a129c253056a064c04c42538ff2094c11e82ee890f20dc40b8963128e026441e81931292053423e8838859f026415ac203059d05760b382b511ca1a620acc05500a625bc3cb815d0f72015c3f180f700a206642b287e9090e1c0c33386c102b1159623e80ed028d091e12982570aca091a4bbc5e3083d25be4b7805302ba1e5417e897292eb0f3c27f49738f6a25c632187b292df057407b805700a2056436086670e06121c32a82e1129f1a4c4a7848908fa226c32282fd11451a4e4a386838f9e191c3ea46558f8a21bc170819901da0512244c199029905660ae80530106009401180030002097c15d810505321a0c0ac86550d29121e0ae80530106008c01380030002253408386810ca21a4c0ad8489090e10124b6c239035a08ea4adc2030131255648e8402929f11fc0cd814c82d7247415e415d82d601543f9815d129e1f6a49ec50d0a5524c624a86289223182c169488b875e0eb43144853840e08da427c5eb0c511d5630386348caf198c3a2459d86aa1834221416b80a605ac2ce86570f651bde31e87b68caf0bec32187b48b3b014c0b5815d0f31128e39a8754872b17bc19d8530871b07fc15582d4846b248c15d416b8cae03dc04e80570136009401180270042014400f82e1051a05ac424886d0ee608d4437838d1036258c04c8193028a039c00e81d703fe08c21c6c5fb052e0aec35d86bd0cbe19843a086990c2611240a681a505f621cc251887a846b1dcc436828d05c208d440d896312da026211ac5fb052e0aec11a86bb10e6197c0d28741029a1124309425f852e0aea0b5c2e10cae059407b809d00ae026c0128023004e0084028801f128e1a5c0b5896b00fd07f6305863280ff15542ab81fd05c2251c1468853044601fc0ff884f12dd01fe37b891105f6255423e814d032602641c6839500fe167412f46f791161bda429c2e1128e0a34127893d0462075c427885312aa24c416741fd85c2251c04a896312e207f44ad884f12a9256e42e895b113925c61708963012a251c146824f127a08c44aa81d7109f11f44ac884f003905ae170894705f605aa4b5c78112d3191c3c5495d8c8e210a34bc2e1051a093c11d823903ae013434b895d12d225ac4b7c62112db064c188496b92a208144aa496988fa25644b3c01d06360c741c049559042227c14b894b8a06250a34bc28d05c208e4026823b03ba251c34b8955089211dc12288a707be100c38186670d820afa49fc5fb052e0b2234bc2e10472) (ReplayFast.packedGroup 6 0x11c1a841078086041a378c5ef0de10f662f686f2868f0c6c1a34079809201e203bc04900ed0f061e083d887b70f041ed43d787820f5a08ec04b0239048602581208237012c08d411f8096047a107c04d041d16de1e385b6841b01341064211809a084246bc9dd11ad137e1e284de86930c6c1a445b5878e16d22dcc3c70b7113861e284e089bb0f1426e435b863a0d6a1abc31d06ad0d6618e83588187012c0614a1787aa026250ac5030a75284e26884f8942318341aa8544938f0d544e3464f8bba175429940098c9e0022507c5a30a7528363a2875791ea148a368c7570da1282e11281449413173c28f47398eae1ce234ac0f703d60b32329c24b036d056e0ad80090ca61a52503c44f08c61eaa502c61102320b4a501c6fb14031b0c30946fd891618d2361c7490e821b643a886c30dfa238e47182b893ff012c02687930c160b6215ac60b0569278e41b89e293fb117c43c49fb80ea053a4fcc1cd117d27de321881093eb06d42f449f381c226ca3a5c3f907fd19ce339808a8d3f117c22d88728ce719cc3a5869e93df0f141e084fc888b094c41d443f887e177c22246798c1a0d542224309861219e404546f58bea1bd24f5c1cd101927a614b897893bb116c22788a6933317e42fd8822929f1b6414b86c305710d2e18d834a800f190c003894f1021131e0b284c692b70a5c2fd81cd110d253e322863b0c86256c45688cd116e253c24a870b01c20be43ea495b8c86191445b863b04a623324a7c44f04a622b238fc2bb0d8b1aac10a43f98b9a0fe429046bb87be1002349c2d305a2043c4ad4007800e19f6321863b11991236246848b0879123e2fa899882db0eb41d4837a800f001c349816d091e239c33e86430fe519f614b85fb038a190c3d981a50d7619f443c46bb88be221a33ec297122a1aec3a887410d521ae43ab871f0d8a07142fd835d08fe253c27686370c6a168c303867d1189253e27e84d1115a113c44348e78c8620aa33ec5fb0c26113c4a781f312f214fc1668215042e0c541dd835102ea027c13d867c8f4f128c33082b68eab074c0e287ee89df0a5c48a448f8d2613bc12783f30c3e123a29ac3c7078a18da247c2dd034a0c4430586350c6613b427584d504de27ac057814f029a05c405f83010a6a123c07a82a905de003c12644ef800e25c20b6c693000e05b430587550ebe1e9c16d863509de135418882e785220b9a3aac2df034a1cac188828b09e613b427589ea89e7182c31a44f1822605320b6c693000e0fcc0b6897109da13c427988e70c3e0b844f482e10eaa023c03889dc8eab0b841d483c10daa0f6414580750eaa053a4f3c64311591d560b8875491cf1cac17083a909e60f0436a83d9051601d44a3804b022202620b6c00712e21a4c0d282e113ca0a4414589e713d611fc275847513da239c1f9861f01321d5425e84b102da27bc31a85f313e603dc0c149f38c8621e445688c507be0d3c4c9843513e307a439f49ef8c6e16b41ce864310c51d5631b85350eaa16da4f6c6430f1527ae27e83c509aa02644f4c04b009205324f3c449089e13f41e284d109aa1df404c49e5834a1b52473c643111d1c1603880b68a6b0e4c473452f8a6a175c297470387be10d22c2c5870b0a22fa33fc06f0cfd001e00386928df7171c2e289da800f036c2318495000e1aec36087510e261d0438184010b8a184a003c49505720afc14a85c70b96174414b81c5000e10042c286fb0eae1c1431d882b0fe6233430582db0c6a0b4c26484d101ee021c45649e38ede02624f0c32708be197a124c249036d277e14c82bc8d0317542eb86808c971d2c325800893bb05340a780bf024119c639e86708dcf0d3c1b2843103d21b9a4b1c2db12c5276e15c891d08012766211841d07ce12024ebc0d513a127560e6821a93a707ac16c49ad8a0625244d6851e93a304bc48f82b8939f0a5c16649cd8bbe106a4e5c4b30925272625c8479083910962f38420883b10742ec84248947172c2e786230946147a4e3c0750701271614b82b6938703f407c88fa9383073412f49ab864e26aa4dfc2bb11c7174420046ab91c61aaa003c623000e10024dec0ff0c0a0b2a4cec34f0a791c6614782890131128e25187188d23119c4ce46698cd21a424ddc91f025d26e62818538936f23dc15e49b583a6221e44386129367243415c46578cae1aaa331c6630d55240e48186129363081c168470b8bf20f7c309870b080126be1d885328e2f035c4ce465f8e2e197c3a086130b86171429089650805268608b82d48deb17ec417438b8dea0e2a38bc6fd0e2e2682346c68d0df926b616186a89357140c28e49a98226110a4d3c3270a45269625084069347140c2c1851e934314842e68402880f11641938406933f044c169499d8316266e030812e933317dc46449978aa614b24cac0db0805264e2fb899188be184a4c7c1390461263623f8974931707fc1684989868214ca4c3c1c7043526160f8830305911a3e389868e8d7b0cfc29846618d7a1afc33086630ea61c6431185c90a3d260e14c891493031ad40ef82370a5a14c41d78035068d24660ca891892ff044c16a497d9176191c466497b8a1a18341aa85510a9525e630181f3059125be2fd84650c2525ae2a98232929f010c02282cc929307cc10a494183e6085a496c57d110f238415b46f38966))) (q (ReplayFast.packedGroup 6 0x173c29041c3838623e2563c32712992b1628685eb0a552b0e0e68522958314344bd8a6114212afe4ae883c94df0d5453746558bde195255ec64310852aee0e488fb91f6057255cc9330a7d23ee16188e883e307c40f688fa956f0c8c20d4ab5837214c2559c1d30ff51ba637483649563177c2104aaf8c0607cc4a083610a791c0633d8700937726ec15f4aad823a0b62555ca09056d2aa60bd863492ab0c9c4aa4a4f8c660b442d18a4e954f00c401c8236954b0c8c28e4aa38556183c10482d8950f0f9c2f684b709f2106c20f84cd007618a44458a870691046e221843d030202fc08d4a93952614aa30cc14f017e048230bc6170c3128fe1ef84308af315e451f4aa187ce106a30cc6190ce92a7e2e68538953b144c2f44a9b81de108401a814a953312cc20f4a97867a194254ac1cd02b9283e5078632952700f41a34a918cb61b7a485c29712151a2e166868b02551c1e25083df080210c44788706951f0a045114a8d90aa0b32545c6ab1445255606d89549513076c0f08398950f20dc2c7859513b92a16286854a950711f42104a8185de0bcc0b04a7f84ea18ca53ec0090dc20d42126c271049929ee0ea82ba849b06cc1264a3785520b4a4aac1cd146e173c2e68955057528de0e68a3694f305e408d4a7783e625e429f867b0d9529d620f8a7380760d2250bc4f909fe135450b412f896a2632069c05901a604ba538c0d505711abe16e82d105a6082c3574a598af62962537c611022624da536c2ab055a0c6a4d6c1c90502160c4d642a185420a8c0044a6b8bde0cec533853094d3182423d84d11241299e2eb85e3084129962d8863294c7161c5184a6184ea083252fc11707de16722b3c5670e71297618283030cc9296e4398355114d29662828a30854f0a9c1f185d2930b0a7c4c24581853e03f42c049878716141c47c46b789a2261a142c6b70509295e051812e949711ac4374a3d8a0e292a18bc50d0aa214b2020c041062e19d24c3c47309f1224e02c89868fcf14442994581860a0b2a243ca3d0fce160424348819126006c00880190e991d8e440876294ab01740c4812e94a71654528c88f0036004400c801c949f07ac29d40878bf2021a526c299143d292e0df851e949308540128218948f018410b4a458b2e22fa521c31f064217a2520c4010742100a515c0090d410c5e18b8313080519ce30685511455063e339818e8fcf28f42918329090d1c3e3f3870e947f16041c5470f8022006c00c870e947b15e4282851e94770cdc2a8852a9473147c10a850103d6151a3b1c0110ec528de290871d0e36248c48382bb0ba226524e5c011139527ae0e289ea8083010c020812a945f28bc2214a35923a1172519c67b0d7d1ba616186e89463072428f481f8ad616da39ec81f0036004400c873c945f046426f843c88bb117406b84a1080128b62a2854b04ea16e2515c3550a1a25ec2a282750b7208342b581ad0a5928a613785b6944f180c0f985030a79277600889dc944b215415d418d80ba06340974a2380c2086a510c059042d095e13f807b04ad28660088a18943f036c15c4a1d8b06269a50dc43f0882013c1f683ef00360c7a50cc01900361b8a4eec01b003220c24e5c01b00321cca3b1c01b0ec525de11f88fa837707b40dd8216924f14c429683af068d2346047829290d3072410d45ff8bfe0b22433c6070b5a1512431c5d712ed217e3a184570e7521763db84691175216646c88a708ae1eb22a6c2970a9a0ae442ac8df0d8d21363db846b10f9212642489270f452126229846b0f5520663ff87ad08d621ca3ffc46908ca1e8a3f0c43f088218341ac47c38a1e17a23d0c2b1055e0e5a3bdc5ef11a11de614d829d11f11dde1d983af08451dce2fa848f04121c4a3b8c5ef0a651d962ed85e70845153614b82ca8a9315242ee854c8ec70064351401d8f1600723a8c7810f411d363c787508e871d7c3a6473d8eda1d0a351c77b0d451cee3be873c8e6b1e1c39d47338ec61cd2391c7850e651c4e3c987228e1f1d9438946e38ed21c3a1e1c7730dc505661e18158873b1de41ce46d78eee1b5a18ec04f06390d6e1e1835a86af0f0c1ab435987860d621a9c3bb06a50d461dd835086a70c541a94351862a0d421cec7710739006e00d839c802300441ce401980320e7200ec86300391e8642c801c8ea3219c00e474d8f4200723a1c81900391cf642a801c8e77217c00e47358f860072399c85d00391c8e434801c8e271f8400e470f8ffe0072371c84900391b5e426801c872f0e5c00e431d863a007218fc31f00390e3e1c7801c86370c6c00e432186420072344c6d70d11022e387808a8dbb1cf437144878e9a121a004c74d00111b663a686dc8d5b1b6435646eb8e861baa2e9c7510ba51b4e3a886d2805f1c4c01746ef8e261bba376c7350e6519ee39a87228cef1cd437645d38e76174a045c67b0115199633b808a805f1994017469385be1a4a373c6010dcd270e02189c2930300444c046b38c0e1aca38bc4590e2d1c2e227870a8aff0c842bf48d593ba2352469c45b11a525461f489ca8c9b11f43264159863a0562001c29f00051bce16d895083f301140fc41fb808a07ea2d4c3bf0b510cc618983308b570efc2d544cb877a132a199c31306650cbe189832e80cf0104033406580820192031c04100c50d4e023835286a3) (q (ReplayFast.packedGroup 6 0xa7c2ff4a0d88be0c9c50686129657073410b4b29921a294a333c0530a3d0a8e33386be81f30a8c07c82cc964f07340298a94912f18f444b49ab93562002104c9a303a6014a09ac60f04122a8c09a82d0964b190c4664b23923e04a2590c26f0b712c7e31e88ca83af08040eb4b1d8c861fd24fcc9f90fe52c6e45c8b198c8e232a58bc3730a8e0d6a4c4c1db0b32262258ac5910b32006a2ffc3070bfd2c4e06e87789623195c5114765868a1d9211ac2350e91277e4ef882c961f0174096472d81161cb24dfc7490e82248c47889be93bf191441249098b0e074c30a89df1212188a57cc1cb037a23e2575c2dd05a50926268847509f1075e157851503ae0922560c5030c0607cc4e08a330a792aa625080e107be112c4ed4a9f8bda12cc3144a7785c201c40a2432f8bae0cba122c611048924e61f38938878b0f1455441f1808a07c246ec60311b9285e3018a7693df27bc50b4a2f8c022a7a4abc2db12ad0cbe2f18af8822b004c08a431386260cba4c0c611145d19fe33f8980848b11dc12249cb8aa6272a019c2db006529c62a88ac094a70a6453846838bde1a0a49cc5ed127129163058aea935318444d44a3b8a1a28ea043c44f010d1dce3b986f4934318444d04a198b1e294a4eeca451021219e2898866900b201450c4837906e27722a1c04d0a850dd6027837482b3013c0ac435b809e0d6a1acc04f06b12c1644b80111609289614b80db144a0b32380c6ab056d100e28183df069e1134193853d0e02100a586c5d50bba249a569cad3024101e6056807896170cec2104b09811e01c4583c12102992c1644b801b00321c4a540c3a7078105f6177817d15012c0e1a78a9f83d223fc54f8434960317742ea852c95ff081c3078a8495fb0aa41684aa58aee2a924abc60f040e155457e89568cff155c33f4afd8bca17744d846838676155c3414a858aa62a1203bc45d0fad00ce3798203051601dc019823286af013c1ab4077812201dc3794a05940a026257dcad700ee08da57cc41b083e00ec05f832095ef179c21e49a383a6268a57ac00f00622a9c01d823b0a6209b4286821095e714541008546879b0f341b54af180760d1a572c39315c926de2c181d3136e0572577c2ad02392bb6210841f075a0d2216ac04b009a0b52575c20305a115c62b885e893170aac4c54ae987d602fc2114ae783be08ea572c39b09890f1e1aa8380822b0ab408a8098878b0f1c1e28630955302645548310822b0454169493988da24e2571c4cf0c692b86155820905a92b7e03c814c95bb0524018814c8a87150c1ac4adb806a0d2a56cc2ab06392556230895495af08cc0578236959f038406a87a893430ab44d049cb8a1a077c0ec831d0a950dd61ba83568f931f244e54abf8c8e2ace31e88ba935f0ed44d7495d80362572060c3f10182124a4f2c019002203ca4dac1c50fb9261e14b85fb110d257600c8011073a0acc521493781c21c2a418c5c70b9e2b7c309412f825e2afa3b7c5fb052e26d2282c505130d0b5e17082910516026408782d68a77042c4ac4445822618442388936825f04bc41b876f10622b3429d861313ca0a441458843013218f4423844512ba135425d84af0c6e15ac4ee49e5959a20c40978ad71082140c55989e50f392ace566853b1062184c224846308ae20e441d83e705f62acc5674ad78a76184c56b8ad9088b211c4768839089e111256bc53b0c26210c31e8847155e189c4aec76f106e243c2248a1714262572557c60715b925764198453107520c6566874105861d2449182fb0ff6074c15b82bf0b9e038428f88390aee23b2097c7df039a04bc3ce80d512ba20f429d8831150f184c4f0c74912460afa418c7df039a04bc3ce895d107a2af44228165089211ac2318457106620e441d85ed096e0f9c567841f0836140c19e884101e602fc2ce453b8bf217d456b412f8fbe04bc41989e11072073429d884115b2211c4188817157a21144ad844908a6119441d883d034a2a1a418c607155e176c2f382ab055a20c407788430c8e190c41e884508f624e2557c2dd106e1dbc35782d105a606840f58113062220ec13c85f908a629a610a8a4f8cae184a357c60f0d5d14ee3ef853b15b527860e680e113c114ee097876f0a6e0d6428185f710660734527883d0a761cfc3a4874111fe1ab447882c314d2163441d8aaf069e205c29c860b0b4618ca527c5030bee04bc41981cd08ca184c39f87490e8223fc35682c30b1a2abc40b82dd0c16293c14a8886825f04bc55f432f8c961b6c1974adf8cd6147a56dc84715b318f4421412f908604bc4208abd108a11fc0d281cd106e1dbc31e88470c0e2b6435f88f515b6147c2e785c3110e11142278839096e285c56ec5b30c652b6e2c182fb0ff52b6630381a5039a20dc3b782bf12160adc0648817052a0b743578311015e053a097cabd108a11fc0d281cd106e140c56c8839025e2b3c2ef83e9108623b44ee863d0ad618cc4234ad98bee073407082bf11be1d04309844f108618f456bc445108d214e16f885295ab0b7c087814c95a7053c0bc814a95a3148428f83a3065d2b3e2f684b712a7107c20d80c90646254c15f4acd957a2112534c475159a1344304843c8a7717dc309899308a620e4534883a84c30994130853a959b0f741f3883901c20c9c22f84029597033415c4ac9856e) (ReplayFast.packedGroup 6 0xbf4173809906220614056823103720adc49686c101aa1a3c094411996d604642fb88b50d0222f426180770bf617dc41482db0be6262c23481a90426170c2e385ed05fa0bec31a87d3101e132426d80d50316074c15c89d10d821afc347871111ea04a407b896312c20b4c02682ad05ce0f1439a809b146a21dc290851f06c615dc49884e8946b007c1f9835d00ce19bc36c8ad08d0304642fb88b508d217ec4148b6b098617bc03b82db0be6262c0d485c705fa2d8c31a87d309ae03540c582b90d821a3c09480f705a617941568735068a077c00883c78b1e14ca0d4c5f70bf222aa08ccb6b00ee048c2f986810bf606a44128207078e0b6c4d08a350232122445c41a98c8a17ec0d4843b8c8e20aa0d4c5f300ee2dac34085fb168a048c58c811985b6081c4b0804b02320b9c16885db13160f1c1f382fd05f62d0c31a83110352135c21d80ad14e608c4260801103cd2d162a9850d0d6a2d1441686b316c61cf426b8634968b081c16d8ab505a11a065b58077024617cc4cc820705b60b444b082ad023a060431a43c7840e0f9c237868114be0d542aa8b57087a152c43384d70bca145452183c700210dbe20f836f08452cf62a9850d0d6a2ad42f44b3b8982117256cc2a905b12ad61038a2d150928d62f7891e945b0ab456c40778bea01dc3fb85f90fd6094c03b86988e2f190c45f468d8c86228203bc68d00ee1c5c129864316b9217625a847912e91c5e33e868d80ee1a3442e85f90e2e094c2fc85c711522d740e68a2d1132036c15d86bf11ea28c417d8808945b170c2e382fd11da1f342bb80d50a3e23dc15c485d80ee1a342fa85c7119e230c2fc81cd1162217445280db05761afc47a88cd14620bec40a485d896e17b41f3846d16891a3634685f90e2e1dce39d82530bf217dc2f98999115607f457185ad0e011cee2f584bb16c11c5e12988ae8e03004400c801b0e751a362fa88cf0d1a21f403082fb102a0714380828111991a36247850d0bf222c437a85f308e615444bd835514be28b43b9858f16790cbe25b83e708da17a459d8aa080ef17142e3832f01b6118c42e80770c8a1f3c25489da80ef0cbc06d85c700ee1a3445c88b3039a0aec45b86bf11ea28c45a7468d80ee217419780db0b8a171c32389f90faa28d415d407796d60cbc23180db0bf617e42fb85f300ee22d44538825117217ac0fe86350b5a135c22e85950c52125437d445d8032004400d875080ef217419780770c8e17143ea887908ba1a3438b407796da2174197846301b617142e3850d0aa201dc2be84a113b501de2e28741156a23c42f5807690bb2174244864510b92db62fb8b6496d717d44be44c38986231a5b4c01103c50cbe197889b16cf191c45044c38c8a22d2197c32f098612225a8c34506822c6e1ce86918032006c18d44c38c8a0cbe1978b1b0b8e0bf426187cf116603540e682bb116e1afc47a8a3116a1130e17e84c30c8e1f5406a85c710f227e434844c38bee130c5b2c6471189275e00c801b00221cd2261c46905fa171c26183e708de167407b864713f21f5406a818b16460aea261c5f90c8e22b2197c32f10ba2c6c2fd85f90bee17cc5b284690986275a5b2cb630bde22d445388250a1a0f9c0fe85e90c6a16b415682ab09ae00443a849d78c8e21e43ea806113ad2d8e2f784c116c316543144b438b5a07f2261c5f90bee048c2618647118a14342a88655115a28641f384b31685130e45a88a707ce2d0c25984c290bb0bf458d432f8bea0cbc452466b8cd61482197c5f511760cbc32288ce865f17d42fc88b10246217445d848f0dea17cc197887d00c2275c17e87d8865f17b41f3832f08de0d542f48a5f13020aac2598b470e252d7e1a085990a5d05be2f6816e96bb17e4456416f89a20f9c23684b712720b1c5a384f9017e05bc0794b5b867a10721e1c01b07852d6615485e889870d5423783e70bda0cec5a1855108421304261886713c92d5e025804f08852cfe0258b3e93af171c4eb4b3f809a2582230c5c50b8e226c59f889b08c222ca5aac89b097e1f2a5a9c8bb097e1f6259bc50d03ba14c2230c461166d2d4645c8b4f85f6202a492c0c912492d363aa89eb0fb514d61f38b4285cf14d41734b158a6a2c5216bc53505ad279629a89e492bb14d44ae41158a6a0452502c53514091abe29a86ae802314d400840198a6a006238cc5350e31286e29a8a1a803714d400d46938a6a1a4a48cc5351231243e29a890e813314d404c43c780de0ce41e34b4b8686107248ec461123a287a4b5c9cb12d51a062aa83550d012d2601a8348923f154c48f491d923a2cda5a3c41b0076107a539c41b083e222c5394afb91ea147248fc50d139619fc57d4691923e1a425a2c5c30b8e106c20f80c90646250a5a1c46f0ef52d060e282810e012cfe48e8a1e9463170c5184b3d867e2b12518c58314611c062e3870104352cee20f803b14d927764ee88ca96730cec20e491f923e0aea568c5c315a10cbe28a85e306aa11bc2ce89211302012c245832e956b1d044788749124617142e380db132a0aec1918ab4966f0c9c4ca489788c6184a447c2c3134514d64478535112d2cd632d86e49667032c06c865a96630d3c2184b2f9246260a0f8c1f105992c4e58982be836706cc10649d78316275a596c1c5057d267e308899e8ce3019433886648bff)))) (q (q (ReplayFast.packedGroup 6 0xef418cc3bb147e220a126c57304990a9618c852084830a94120805695272a4c296477981c6074415f46f991f21de40e082b68cd7173c33541f78df21cfa0fac2c9059607dc0fa89c296372d1c20d8335163526ee06a89ba96e70ac418e4b718a1214e25b7c0d50a992c4e19d8557072a2c4c5354b5b81de2d6a5b6c34501de10725b5c03d063526261f48b51083a03bc18f898900352d86485885513d12cf6077801c80d303bc0344b3780ea01ac5764a43915e044c3da46a58022006c52146598d4a196408342c78c1a0b1a55dc5f715751aee01986ba95c317bc59b45f38c062b82225c44b0be529ce30582d4938f15544e3463983b618e24c4c5ef13111a4e30686928e8718243a142c788ea0b1a282c5ed14e50c6618c85048d77112c35d4b378c1e2cf22e3c3e70b8d2c0e3008b0295eb077c57a454d80661532443c033110d0b5616f82d4940b183c50249c788ee271a201c601080528960198a24962f2c5c1ab4b0b8a1a2c2a54bc47d152d29be2378a6e927717bc49d40778bc201da56cc553166d04d6155813494ef068453b49898a22262208bc611022d2ad625b8ab4878f17ac1e349dd8c162b62197c607065d09c628c89dc836709c40d944058b9a10125aec0d116af0a7415c4b458c1e0b424bfc61112fd2d0e2ca88048787006400883c2835706ac0fd470d80c20862265c70d09952cee038814e862b0c5418c8538966b0f7c22784009363183c4d8411787de045c2204b1d8a1e14b236cc6d906612c4e077857e878f143c1e34a998bda0fa454c4b0b8aa61d2a53aca751541101e22d840694f7038c53d4af7822210fa480c2b112012b860f98a1495af07cc2ff4a2d839e28b2339c5eb0ce52b2e2f08af6956b12cc59d4aa381c223ca52fcb3506a528d62a58545035a2982516c32d0a41286e0e982be8c7317ac31c46778cee1d124efc95901de0c72429c2070c1e154c4e5885293a301d4333c33b0aae0e022e5c5cb0b92199a4d4c50f0ae926861ee843089b7136c14e8aca92630e8c18948e38bde2c2a3b9c5e7145a26a23a5c5eb0a611c1e1f280b908691bd646689a310291aee07087068d43080c11841f980121a840fc46b191be23c44714699894224da340c043008e10da2e1c0490b8518e62cb87e68be7128407086ba8b1704bc41f44db95f22c4c15b448f8c1e2b82203c327058623c43a5840686cf152c2a48513164100ce2fb80330352123c1b3825311690d9e5b680338bf600cc2f986f509b61a641b389990f361f7426884750d62069450984fd07521cac1e043678be61bd434c858b06ce1bd42fc80330be61eac16f80ad0e562cfc087868086cf1a6426d86f50bf200cc2f987970fd6044c26884750c721fcc1638b1c81070d9c04180628d3317ec34c8a348e871cac39ec9310c691ac623b835500ea15544e3886707060e9c39e84d70d611a6626d80331436297c08980ad0d31171e0898471088a2a6c18e40778bb6179410380771569136e37a85f909b6171c129849e8b8f136c37a87730bf2171c12988ad1152073417d82b713a2202226dc5fb15ae277c2fc8ad7168a00cc5a186f50b8e17cc16e8b3f02261d0c5758aa312c2292c15681eb04160c444d0863504f2051426d80c90e321c7c18081c501d61b8a5a2c8a70c8a22ba5a1c7ad0c8a1ed25a0c81305f21f5a56bc5fb0066286c52f8a350dea2abc10985c70be60b740fe8b3f05f60bf448f831104f20a4c057811315d625840a2814d0bca176c15681eb0a820324238871f01ea06e44f58ad1807614c252fc5f916ba191c4534a358876209250dc7ad1233191c3d947358022006c39a42c789a218c42d682c68c7316cc31c42c789a20b1c21f83ed009e246412484bb0022286a328c5ef0ca11bd62fa86f500661edc3c985f91162044c51a8a4b85ba247c1058960946b17d401987b70bf222c451a897d88ea25f251ac6f50bea00cc3db85f91162044c51a80ad0fed28d62fa88cd0bea00cc3db86f505ba17e44588113029a01445a08a31902a0bec08c4651868a1942502c20705ad274647b8a3093430c4431a80af1263136c04c492d868a07843b8491f8342064c04c491d89ba18da3a1c113146d041623881048e6b00643a147118292053c088807101311bee008801900361c8a349c4d10c6212bc25d85ad12b91a0610382df05aa02642f2867f8b66056216ac2d50d2517162d184c90c6d01a6034814e8b8701cc04c40ad85be081c4b040778aa619fa019c5f3015a00cc03b858b035101de0918077015a00cc12985f30b862662019c5f50066046659288ce806717d401988a50dea046424740338bea01dc37a85f3091e048c2fc88b10f26255c01988c310fa17142e3891c80670b6c10389a112ae154c48f89cb00662b5c2ed8a048b87081c16d863512c20b4426a8aee89d311b40cf84b91425130e2318a4a893f279c45741598a9e05642a3432f8b5a144c2a741198bea17e44588793015a01dc2f984b70bda11b41f3832f15422d1c59e85150636297c53940ad823217dc056889f116a036c23186fb093e1284463846185fa1f4a056c5fb0bf2046403b81230be602b44538825040e0b6c16889a10bb6255c439891f08c102b62fd843b08d2046405684c301b61bec24f8b1889871a3445140ad8be601dc1038b6b05b6258402580f708d2171c55786350302) (q (ReplayFast.packedGroup 6 0x22f40e98b65116a2c1c46285830c7a015443b84530ae51a46348889f160e05bc5b288b5034a12dc1248b6f11911a461c08691117920a622f89868d2305bc5b288b508ea074c01988c50b0618f44648691141a21da1c0c3811156231431e8b65116a094c46443818702227c58387f182de2d9445a847b034a12dc47684f90b2a163c46289d70c7a133c464444d930e20a21c0c42706b60fcc226887707021fc40e282bf089e1ec21c0cb65116a05bc23f81a505c201d42ab89470702053c05f88c50076190c07a82fd118d11365ab88410532113401989b2950f07145434b0f838a261a330c22512c1128e2c38661094624523e9c0ef16951ec6019890c8d6312a4358416f960e2d5c4208b0f0f620bf43e98a5311be1d044628b65116a00cc31e88c900aa05bc424861296df18f44624b5795f60bd44634b0f913e1ec42318033118a190c46386130f621d244918a4d05ea2102583c8c715f7190c46244f180ea044c2788963123d282648981d30b062822573c4150832053a56fc333005600b415e413b923e04ec4b149d188fa2742278c47709e12a7623e8b1293770ebc2d0489385320ada39ec6090e7920c641882a4892f01ac57341ff83fe125a37ec3e708e2107a176c29905d9119e2338061137510fe14088928187030c21f418983122c3a0c3c0fd030e04a2348c4d10c121e1c0d2824909fa1bf41d4869113ad28762ee863492cb259450e4a79811e02bc5834a5f8c1218ca509cb150fcd03ee219843101f6297a2e2c5f7069e17124f2c6071539272619d89c88197032c5ab49df80ea155411b49978a1a265a4e6c07508e20b7c3088113088a0e344ef814a806f00dc1d8834a92ef00cc14c861b0e7125d61f7810d0885252e30d82eb00ae054c0aa897690c72b7456f42c995da10840068ba2820f0b341648175020d217648789ee8ae315c431946918c6a299427689ee8b3717544e64459826202fc53c4407970a0ada19ac33d066a1a421eecb130aae274435a81d906390c3e07f8b6e80ab0c3c02a8479096e17b420f85df083a0cd42f38ba511da05662b5863280ab23b423c84b7061e107419e85ed083e0fac38988cd066a179c5d2833b0bbe0f7443189390aee164c2b7856b102a230c191803305ea074c423829902b2232428189a30e2a015439c4159902a230c0e98159036e07ac10085230fee1c743568406861f12dc23c85ed01922ea418788cd11da166c2bb82f505f62e9c42388150ada163c2b7856b0532230c0e982bd0d7e237c33188f50e82268c46485230646116420d8aa10bce0fac45888c3102a00cc30984570f6e2d6c3898159036e07ac10084070fed05660f281ad02b1166e25b85ed08f2222c4ba83cf08362a845c5430f81920c3c25b847916b617b448d88ed0b3615dc0d282f510ba2e9c2b6858f0ade15ac0fe894b05c218cc0f285e108b20c8c5a689e5057e07ac35f81b711ea148c39149e58aee2e145a682bf0d7e23d4291880d17061fbc140871e929711e40d284b7142613e426a85ed123607f409084ff029a0de422c8632861f12dc2f680c908f20bf44f2894b061e2bec5d3430f85fa05bc25b85ed08f2222c4ba83cf08b2106c18781a707d603cc0058031078a0df4557835a95f70bd417e816f11da166c2b586b303fa18cc22c832315f61e643d9879d0f5e1ec45d6c9a311ee2e7a57dc1a90aee2e145d68baf101e0ae42818afb0d7d252e2f684b711da0bf44f282f502de11e42cd857701920c34185885d174e15bc2b586b303fa18cc0d485df08b22d1c19180f3002627bc13b81eb12961e6440487bb0ff61fe45c28a5301fe2a324a5cbaf0f5e1ec45c281d312952ebe5c28bad03a61d5e48987570d7d2eb645487d1107e115c5944bab8ad62e9a2cdc4b70bda166c2c98ba6975312dc23c83e90ef60e6c1c888ed05f6167a5d3c39d0036004400c831b063e106a5d2c5ed1532107c2ef8b7a85070a0c10c4435838a08521a9c6150e7107b607f84570bf6073451786130196036439f874111fa07a416182cd03da07cc00486e106a610d42e6851f12621482517c5fb121a27020f8c29f0b0207c22e2c0ff03d228bc2e2843686c3270435f88f50cc607342818ac112820d842904ba3806a2b4a5c5c4f502f62e2a5a2c2a916891b160e2829703e61b1415b4ba1838a221a5b8c5a516e12e7e14c891293cb0cec25b847911da1dec20e858f0b2a0fa44f24b9d91be1d045cc4b9b88d6184a5ccc4690c252e5e22b8612972b16642c880188b7716ec4a44b9387220e6c2cf4b7988da2a82563c4530c2525964b28ac68cbf113c1ef80870862040452f44598bbe175425b841a880f0a045bc42a588d6221a071c9f10c250346019832708b2184c32f874101a2038c16182a5080d2b4e569814a8cff081433f4b9182f204724cec1ad03620b42396c5f9133916a61df872d0b512e3e2c88b1c96472c8c4794b8d88da284a24ec0d511e5125e0ec823287fb0ecc2d041d583620aca0e1c1d503850a9624e849707fa0a925c5c49109c124ce49986128e1712543854b898066225a5c3c73b0b1e25724d3c1d3134d2e1614b8299102d2e0e50c88be9703136431a459b8976166c3144ac5911616545624b7f83a615ce418888684e715cc13985b696f70e745bd4b7d87c210025bdc0190d492de60e4821496ef1f5c25e88b896eb) (ReplayFast.packedGroup 6 0x1c760dc88868d3f2afc45b43d185ea20f414c82e105fa1f3c44d80e1116e0f4418882e10066247c4b1820301ee044c09c8231114e06e41ef82bd0d7207a421984c90b7f13cc55f43d185c2235c005869e867322dc45c8339038a2d3a19cc2130f5a226c01988b90c7a22ec4aa87490c26235c34f860906720b74089899f12c2179c1558a7f041e091219cc89b00661eb44aa87490c261a7c46b882505fa1f3c070825f0d7e198c19c88b305f6202c21a81eb03e6167219cc89b12aa1c7401987490c26117c22787cf01c2097c35f86631312235c304869f08921c9428c85bf0c4216dc48f873d12ea01cc31a84d708ba0f444c68037067202dc07a830b029d16fe4a485bf0be5263631085b70e7a01cc1be498995ca25ec4598b4f065f10d44d181eb0b6e0cba4bdc5eb0b1e18a24aac92305ea224c41e4435850210d2447c10f12c11c7e0f58207104a19c62ff861785ea20f22b1c10f01311486447872086c30be4408426b92462e7a130c51913f21fcc446878904d62554130426b8fe6140c28c89f9111a1e24135825f06c21ae435f88fd0cc623d451683f884d71fcc48586b904d61afa1fcc1f3052e00cc16689e902ea25245958263013e19c2135c7f311fa27a447f85f304d607cc14b8033059a05d4281851913f222343c488610cc623d44a48b2b152a14841fc809f0ac60e8c39c86170b5109860f98503052e00cc06d8a2504be2b0438f80ff01fa1ae435f835111fe198c37282611656017432e496b85221c124b4c3e70aa217a24b3c2af056200724b2c4c109662942278c67d1195002e00584f08277002c09d495780162a7239ec00b0e790cd60058334928b002c5b543dd80160f72352c00b0d4925060058b12927b002c4c4478180161e0248fc00b123d1c4600587108edb002c3b6474380161d0a173c00b05cd0b5e00582d6878b002c1e24939801629b249ac00b1511243e00589ee8c0f002c30347a180161e8238cc00b0e310c6e005831a8643002c190439780160e5a464c00b12cd0e660058398863f002c18f438f80160e3a3f0c00b0fc1231e005890e8aff002c2bf409980160262462c8ad089e184a45ec0e10952113c1ef89da916b191446548ab8392283244fc77302260b7456e48778bda12dc5bc486785320714152439f917e2284191833307b20f1c1cf8a508a6f14dc51442738a6e09ca0b7cb4502dd19fe33f816e90bf265c0b7485d93ca05ba429c9df02dd207e29b881e90832b140b7480f95e605ba3f8c9b102dd1e4e57f816e8f1f2c2c0b7436786ce05ba3c5c85302dd1e1e51a816e8ce719cc0b7478594de05ba247c48f02dd1e06502816e835314dc0d4477d926a05ba03bc07702dd1a4e349816e858f0b1c0b7476d949605ba3b4c93d02dd0cbe197816e8ebf2b840b7473395b205ba385c9c702dd02b6056816e826b04d40b746798cf205ba378c96b02dd1ace4ab816e83af075c0b74245848a05ba357ca8502dd1a464e5816e8c432abc0b7460f942205ba306ca7102dd181e357816e8b6f296c0b745b5947605ba18bc31702dd16ce51c816e8b5f219c0b745ad8de205ba2cec97b02dd164e359816e8abb16740b7420b841605ba102c20502dd0806100816e86ab0d540b745418a8205ba2adc5b302dd15662d6816e8aab16bc0b745158a2a05ba103c20702dd154e303816e8aa318340b7454f8aa605ba2a5c55502dd1526307816e8a8f15440b7420f8a6e083a2a2c5370b6d084629b82108a27153c0b7450d8a9205ba226c54702dd0e762a5816e870315140b7435b8a6e16d21acc51302dd0a8e286816e809f14dc1ad404d8a6e156a025c5370ab1012629b8358802b14dc2ae400b80161132009c2971226074c151400b8016004c00a8381009e013402482970f1618f4389832f02de012c2c9858f0ed208243c2408d91ee268a025c04b0c520bec046876880970054009800b12d21e0425b86a3092a012c399878b0c7a1c4c49b82530ef9012600a800b0026012438584af09760e72024c0490d2102360058013002a0e042f685eb0d461e14046876e8093002c009801500961ccc1c085fb009217b4351808d012b184c049c74912462a8a046c449089e1db43be40498f16191c3c0800b00260054025873300920e0447986bf11ea0bec3b486290aee0bd41608253011a181c571839d170e0eac3c28b7f0892251442f408d8f1602540b785b7134618dc3c284cf0e760e72025c9ed05fa1e3a024c0c9012a024c04680490096038406a86210ebe11ec475476d809e012c3b6477780c225023b6c5d50bb2110a1c0c76d0702182c348446188a2221a1c0c0150016004c385878b0c7a005400580130e261184351844d07021db417e8b3f04a61ccc019829905ba217c4f94461802a002c00984610e1725a43a844618eda0134025846112c11a46348879288c311343b682dd08c21a4631e878a88c312dc2f680150016004c389862905fa07f44ff8ae30ad603cc2f38777073911364f6878e87031db4025804d0126023404a89e313ba1e4c31d82f50f1d05be0b7880f15f60bec463416f960e05bc1c0889f01c211821c0c16f01922d9445a8afb118e1fc449c8841115505be34888ab0702210444f844f117a074c462896510ee1c2c5b288b502de11fc462863d119206943c3898d089a21745718a6513ad1136305844c9083))) (q (q (ReplayFast.packedGroup 6 0x1fb440588b70722167c0f683d103de0f5c43984b3090a17b4019877f10ae221430988870e7e1d243a381b903a2070447e81e911fe248c37788f301920f6437e8323068a149c4538357047a0d3c5b883650e0e0f2c477423d87360e4411e88bb05fa154c3108081123e25ac123cb81013108f6170862b0e3e08cc590850c83df0e441cd859f03da00cc3d688190c261d2449188f301aa262209bc3910736167c0f683e9096617b401981371032184c3a489230572032454c83d909020d142928611127217a209bc137068a149449c85e90c162aca0f6c3e9096600cc3bd833b08920f6430980c90e92248c11e41b78ae6148c2248ab6807f22dc40581c507d212cc1cd83910bda00fc55f82f5107a0a6444388d5011b135c123403f8bda167c3144021931a202c19c8033117200840468825036e1fb40e2803f03da0d6445b828104aa22cc2c781ef0a8e19520f7c7ad10e620640f7425590161fb40e282970f5a13bc4c382a50d7e115c55f866311ea0cba0f6c1b70fda071441285ed00662ad422e8255116607b419182c883db0a5c3d683f30efe215c189835d03da229c2378aa0862720644ec80c9145d09563d685ed0b2a16d445b887310320a040f7cb110c2506de41288b7157e1eb401982fd0f9e035447986bf11be23d43a086130f5a112440c885908d6115c1f38159036e268c20885be836f152c2db85ae811b202c01981b70fda023442c82fd0f9e24340f787ac847b0f4415c408d8f5a02343a48923131207be5298616811b22dc019861307ce1eb4224881902b21acc55f83d105fa07f43e7856b01aa1a0c15c808d116506de3d68033036e0a542f382a905560ab441e87511306219c46f87410c26216417e87cf10e60cf44c186bf11ea198c35c88ff0da2007c0e285ed07e600cc213846f02b2108401c83c7116607bc19788b683df109c3bf88bb1302186c1a685b70a0616340ae853d0a7216240f7862d0626055417541b7836e22da0acc5ed02b106de0e287ad0bda00cc140823d0d7e237c3318741144618f430988731176112442c860b07ce15c40accab5163500864c688b9067206dc45b82dd00421fb44058033047a1afc46f81590cc623d43a089a3086a184c45981eb157e112430582d10bce0aac15686510ea108f64c18616836f263440588b9067200843f68825052e245445c8339131a00843f6803f116e056640580330fda237c3a086bf0d0e198c0e285ed050210d431e861303d622ec22481590c520e3455a4159901617b42bb8255047a056455a845d12360ebc3e98b630ea2106c0f285150bce06da0acc55302b100fe14b898d1016071445c80330efe22140f9803f086a085413f827b122a1ae447e8979059a05d432e875b0ce2192201fc6a911be2452010c80b00660084191803f08ba2d4419a834307620e9c45981d3081a2094164c2c9116d1036439832312721034281858d12aa1c5438d88a711b623fc377834f0a720d942de88b6881b1e0430381a10e0900fe01f841685930a5c0e985830ead00fe010803f0592209201fc40d0bda00fc20784150a1e194449c85e90c161a7a01fc40f082a10641708b3715ce247c01f869e881b22dc206856b03fa2aca206c5ed0c510b2640585ed082218a44058411081a008420784150832202c20882c105c217b445b8abf007e247c3a18ae706220b24115822f163900fe04b85b114be2472010c80b007e00822dfc683116500fe55a803f082f22dc1c6c593157d00fe55a838d104a1f9c01f85ed0822103446d83e70842032407380ef11e61d4435f88f5082e22cc4d188b6882f07641e344118aee163c00988b2881b2ad434188b30026160c45b438d85c20e3420b813b06220b9c087866102890e361c685ed0842039c077875105c2257c087813108130b9c188438d85c2179c2ef840908220e340a7807105a90e362ef85e703420b52010c80b0042117445b838d104a17b409b83eb0bbe103420e80ef135d10361f383eb0bbe103409d89af05c201ac2df49af85c2262c3a8413785c2106c21180e701de04dc4af8750871b17b41c6841b0fcf112401f438d8bbe0e321eec47d07b90e361f383eb0bc600fc22488db07ba2d6c45987510b060e340098abf0ab2203a01fc0330c261d244918297130e244c0dc83c71165008640585ed1362178c2ef83eb07ce00841c787d301de01ac22487e7104a261c0dc81d3007e26bc45947e7916e0b8409d85bf828a043c26e85be804322dc1c982e10fce22cc2c18021071a262c412438d83a6261c009854b11b5008645b858300420e3441281210026025c0c0880f0c6a16e21c6c2e113150086170838d104a160c1708b7f0026112446d880f00ea00844e3c91f029926c6170880b0bda106c2118449026e039c077838f0fce22cc0e9898712be20923f3c59503b21f9a4cbc5150a920aac2f4498d85f622e24c4c2fd0f9d25564e680490889226e06d803311ae23ca19cc339113622e41e88033143e235e46f8741112d0f4614c8616867322e43d683390fda0b8445b83d105ce0a2c46b882505fa1e040878abf03fa24442a2881f0bb62b9431448d787a20a2c148889b00661a7c39e82fd11ae02543e743d1916e0b8444d803305fa1f3c1e8882515461afc46f88f50e821a7c17d83111016247c31089a31326184c459887311ae01d42ab802114bd) (ReplayFast.packedGroup 6 0x6c5b444ed87aa0df2275c4910bd113a60cb809889c7106403a81a5029a0c4408882e689bf0f3c31b44dd86aa10641bd44d587ce29d202ac88d00aa14e2269c54705461952059c481016611fa268c3d9084212c40fc44b59532107c25a819e899f105c0d2847a8947181432f41f58c0607d222ac1c50945034622a85c480b7016c06841098c020422266c58316fd0ec617083b0859311f4164415981120562262c601158d12fe2c189a686270b84189408d88ee023225ec1a112d5002e16e800a897711f45ad44b9833e2d52241c4e3090512de27184c487b7138c1ed43d789c60f5a25ac4e309bd12c627184dc804313f401044af89ee0082256c4fb0041120627c802088ff13d4010447b89fe00820d1c1a30041069e0d38020832306440104195832a00820cbc197004111e6266802088eb12c40104473895e0082236c4ad004106960d28020886f11b4010443188ea008220cc4730041105e23f802087a70f4c01043d587aa008220ac4ed004110462698020879f135401043bf899e00821dec4d100410eee25a8020877312f40104387897600821b8c3cf00410d9625c80208337066c010419d833a008218cc4bf00410926275802083f311ec010419f896e0082071c19f0041022623c802080ab015402d886b011200cc0fc8021111a18f444a85530c42231c0718495097612bc25f82490f8e156449b863109a2220a071c90f0d6e11240718b7480ab016c435887f03f200841b88054858f163c32a42538bd616542da42498036006400886d683ff15441aa839c80b702241dd83b906ba016c3f281f9004222340ff887f08be0c6444882fb10060d941248889134e0c9c3744249811207e401083191122223431e889503fe21fc310805b0fca094c3d281a505ea117c1ae80330bd60bf43e380e104920d5c5ba87930e12253c40e424984920b1c089869286cb15dc2c188890a9e0a8c2f5873b15250c66321888c84a707fc43f845f03f200841de8033112e1cfc0f4831904a602240ff887f08be0ee41dd8033112e1d1c3778365064e222419187491246036c02d87e50f1e06e415f41ff911a07e4010805b0fca02241df83b9006607fc2bb863d0c86225444882fd096e18843e388c705ea2e3441a888308a60e1c2e0827908222ca43d24411918e1b521c3c88d0c7a22540fc80210c86224425b80890c42231c5c6888308a60bd441a82fd0f8e0eec1dc80330e5e1cdc39881e912461bac52983650f4a0c8c29e41ff911a07e401088ed0a7106f6019861280b70eec1dc8033082e1e94274852506d2184c1b2805100b61cfc0f481bd10fe2dd424081fe84a7104412941bd8066184c39f81e910960e1c3ba83bd07760fcc0fc802108f6106421884370ba20f9407b857f039a06f420a457f8066184c3a4892305760324475453d8bda0ef41dd847b10ee12dc44189a10835149601983b90776105c3d2846508a6117c010887f08330dc444a8883111a190c44881a5083113a601986ef0e8e184c23284530042220c240c37104a7094c44a441788d601841b486770c2510565488332881b1afc37685c0856b242c51985f2811302240ffc02103f3191c446408981122232084c40d13e22b1a044c1ff0a16173c1df83bb006604243d284170e7e1d2447f89230a7e0ad4240884b01121dd448a82b7019607440fc42b5877604243d284170e8e1bbc3a4892306e222540ff85031112142c2e7884b070e1dd41dc88f3143e032406a8b3310fe1f1c36f84e913922b7c435884906c904261df83bb00660ad440e810905c21f940f9853f0e4a1ab421a848082130ad440e81a506e222540ff8503111217342e78525012e023c26a86370622207c31a82531106105429e81b903b2077c11588870dae1124084814c8a7b0ef41dc864f16020c8c2ab886b08a61b9a20ac415052514e632188908a4b07fc2e7831105ce1c643f28803091307cc22ec91508731aac21a42b5834a0dc444a81ff0b9a173c1de83bb00660b74188827909121f9415a87191006190c48a81c511221ae435f88df04a607a43318741110610e410d845d01ee01444a3886a891313cc26a82e686e318f444641ff911a00cc0ff888906e21c8416189a30903200c20ac64305f622420ffc033111a0dc4392892303fe1f94321889105f6200c4c182f5106907fe446803306e223fc39f84170f4a07fc2ab886b0c8e008420a84170f4a00cc0d28643112211764c98ac710fe220c20cc4b71719105e0198b9b1732225c321863d10d6008443f8055112107fe019888d06e223fc39f872512460b840ff881d052e191c31e86130042225422481a5057203240a7807504a621ac563888283ff07fc173863d0c8e225415a802083ff0b840ff84970dae042c1568911082b18f444a44118c762242206c45316610dc61dd83bf0a710db61b8836d08410f4619d847d0afd0f2e2ea8ab08763247c101898f12c500862448020871b248c52943538aa20d5408d4343841e0b4219cc5570d790cbe14f83528627068459d42c9867617bc03a894113a207640ef804f11920f9c12ac0e7084108f62c3801283df17bc19d8a6b1276108a0f6c2a30bd104de0878862811b0d544ba403f8e4e184a010c8b90672263401084b30bda18a401f87ed116e0e441cd859f07d212cc2f683d1026e20940f688d5011a2afa0f6c03f0736)) (q (ReplayFast.packedGroup 6 0x223c173823900960df41ed83910f5a1dfa005c1ad027602b4027803705be223c173800b07e600b400781af0362076410e822309160c4c522827706b60e4c1a583db06f9088e01b82df111e0b9c09d856302620c4210ec03705be223c17385dd047106b616f81a5006e06b209dc13b006e0b7c0d6c88f081100de0168203123e0872005c2df001606b401b83990f861a8a10ec21d04450e6600586f3073200b201bc1ad0de600b401b83998072174c1d841ad805a0b7c0d685fd12d900de01b81f90c2e02b41cc83ad0a6e00740fe85a6875b1bcc48f822385be0c4201ec3970c7e1eb438940378de6247c56a85aa801702b401682df045a088c390800b007a00dc29d8521075a1dfa3c5c8c30e7318f445f452188fa0694290456385be158a1d6c2df0c1625844c5810f072e1eb21bbc299136d00de16f80ad005a1c840058557007a228432381a50e46105c39c810f12720ddc01b834b097a0e441d68a7309c212ba39cc2df015a00b4390800b007a013c0d28723082e042c1be86a307aa06c453987a4807b013c01e80390e72228432381a50e0d1ce623e84bb0dc60c4c1be83a907b51c8601680ad0e721f1c390802d015a1e2c35147c785be1f0e156810b12221e9620188a48e7302b4024802d044608b416f84450c2e1ce43d285dd072e1c4c4b0810f0f5b0b7c2798311096206923d2c7390c2e177431e801c8f1707640254739815a00b4390c1df00951b8e0d281f9029d177601681d90bb9185e08580e70761177602580ac8af318fc36b456392c6271a1d8c2df12c6247c0a242d7805a0b7c1108960805b0b5c01683b10c7a22b21d8c2d707621c8416f8739029a18fc21844038c7a228216bc02d07621c8416f8739029a158c4be88b0844f090430b402d85be0ec439085790e461ce4056802d0ac61b8c0a2814d03f203240f5831105a6089c16b85dd0cfe177420187758c7a2292201c4030ecf18f443e45dd90f2228420188be85af17542ee82d68e731b8c1d882df044a0c42391c075082e0532390c6e30406174a371c2df0eea17f644782e68ba7043c2d5c72b0131169e32087128af3158c3bf43b18b560ec2290c2df0a420c422b1c02d0e5629ca290cad505cd122e48f82df0626158c0a442d795a22c320a3c48b096100b616f802d028d0a9e45180ef0e9900b63c585e10bb60a542f280ad05be0b9c16b8193021e07ac1138145005a0af429885f7054d0af601d8938854f032417382a7095622fc0e98503057a1ae447f8a0e854f18d432383ce805b0b9c0c9878b05be043c0a280c915aa178416b8227051a176c14a85e5015a00b407780eb007614c429085fd054d148646688c3136e2052153c5e105ae07ac14682a9052a02b41538843095622843ea88bf0c36074c28182bd0d721b0439c890707be22b40058431134a21e2153c67f015a169c1548295142a140c392872112460b0c4d187670ffa1fec403861b054e174c15e83df07c2070c4048579001626aa016c5e105ae089c0f58291051a0aac15685db0bca02b449c801d0dc600b429880330b4e1c8c2908a148f1717843ba822505ad1e0631e81188cff18f446140ad8e56152430385e5015a043c08980990cfe1e0416f8311034a1dfe323863f11991dd616f814787620c42058c41d074e2a041a4808f016217bc0a7814712361bf416e81208eb701bc03a80f28eaf11242b94677886e0f9c304867683df155c0f741958346065404c47518e2a299a39dc3eb063d1cde1ea80988e631c9c456472f87aa11ea393c44f110d10160fc8405078211fa38fc515040207fa38dc715084119e60ff867903d603dc141471581ce2cf2384c1f9033e246a383c41713f51c1632187d687cb0f9408084328b570a2c48f440588fa1dea19cc1df06710dfe151852c865b153c3f9430980ea11f40a7418f834a0c42095c129031e04aa162c1d30b0e20c20e5c2db040e05ba0c3c2c504d2035447986c10d1e061c0958b23013a0c2206cc1cb01b2097a055c5ab0b8102a605580a906fd037e06f832d080a28b2375c91f029d073e0e78a20850700cc4e7405d80ba0a0a374c45b110d1b5606a80330952118c361c6c3112d0b562ab839484db0f9c458421184da0842016c6d505a900ae016802b057d1b9e458819f07ce141236bc5ed033e18a236ac2ab055a1c4a135c26b0e911af6056810b0f1507de262834f03ed137e29b84df05cd06760ce80988d6f11cc1c387628d571204354c3a900411a7e1c386288d2705540ab86108cef0ef421e448d8aa20d54246427b832e069c04c41c783a627120ddc1f300c21ddc38681bb038e09ec13f85b48ceb18241de86348ce3115c44c4137811e04da332c2dd034a198644f899e8cbf0fa4236877a89f3035427c465d8302138232ac6090f85192637e891b15a518b62f58b63033e0fe64bd8b7a831f02740c7405580aa0fe22bcc0550af107c602a81f08c2f01544a5461180aa23ba0fac05503e90c2602a83088b8b015452e418f80aa063a2dfc0550ce9121e02a848680830154020456580aa15922dec0550cb9022e02a808a871701541c545b780aa19922dac055138508d606d8235112d16be006801703c515fe2fa890315ad14f607088208a731f2c50f87948a4b025c46844ff82ca03ca27ec63d0f6513ee31e887889f30a040e28a8b165913de5c2888689eb) (ReplayFast.packedGroup 6 0x225c309889d0cfe115c33b88a885430d3428585cf0f06216c0f985fb01f20b3407f88a9039e141c3318745112e227433b867e839f0a0427441bf839e03e402383510dc20a8400482cd037e049c10b45078e1a292453e44fd856a1c5a25fc8ff094717cc45f447f92e60fd648c80b285b318d43198545103e0e4c1cd85710c5212dc1f384b081671ecc16c879b01661bda1f1c479090102ce05985ed0f5200cc1f186130cea281a1f1c0b30baa18d414b80b30bda1ea42f587af0e92248c53d874105861cfc0f487b30eba1e7c26483bd0f5613a42c181d3134612fc28f850709450b6605985d50bb613f43db82d905b629142aa42d9816617b43d484fd0f6e0f8c50387ab09e613243d985d50bb600cc3cb86130e7e1d240f486ad010e03dc16c81eb086a13a21f0c3bf09e5045e23c83ed022e124c240819702bd0c661e9847a81670c6431483190f661d743cf82fd05ea0bec3ca879d012a0a6427e87b707c21ebc2ca858f01661cd43a48747077e248c37788930572260c0dc81d10382032456780cd0f2e104c0f783d900121eac3d18849064619bc041834f0aa618d21f0c2fb012a14142668621089209ec1898481077a2122059c31909fa1edc01985950b1e1cd41df8613089211fc05983c10cea16ac50387a886330c643ca819f159e1ea424a87b305ea0f843ce43e3877a13ca1f0c29905721b044838b350f5619d437b41c38b9a0fd41f183e10386250a169c5ed05a51776044877a87230f9c1f5873b06ae1a441c845d38bee26e22dfc55303d916d623a85668b570fa43bd45a783b602521d9c8e31672179c1f583e907661a92190c5150641162e14c8aa88ad3248c59641dd83ba02522b3c567070e2dda2b3c88106321f222b1c2e1031d1556111851d0c6901de03b87f080af0a7c18380568a771554289444b879e112a290c1f30c0623f447f8929122e142c2da42f185e2025228ec3cf05cd05fe31a863302fe09cc17745118dba16da282c2fb04120252274c2fb0129135638287d1075b15f43a4892305f62e7c04a43a594a6162a1b4c0d5143504b637a88c2814b0bc417d884480bf1d1c37787490cd2017c1b480a502590e2621b8920833b186c17582410d2506460c8819c86c700cc4c84079829201e40a542ed83b20e4213bc7450dda1d0416187490d5a07241ae82810b06268c2af89d503fa16cc2d183630b8105ce14c8ba082b70a641c482430c3a0bb4174817302b507f60e9852283f715dc0db409584ee07f43fc81fb100e17ec1d28809089e135404a43a5874a205204ac0950f750e961d28674866b105c0d2814e84530cec2a3876883f707f43fc829704ee20540fd8229101a0eb417e85ed1022191c044819f0dae15dc5c983130c42140c59386750fb6013c2748a650b3e056419a837107d610743ad837c89d3177c2cd841f0646032428e88f711e50c4e13d848108f60f3c39b4229875a204432386d708160c4a0fdc3ad100207ec0fe87f90bf60bf43dd86130e92248c47980d50f3208a41d2819e88270f9c21b841e8817022432f44058ad2159a16fc43705bd0abe28882af0bd10346068873e86930a8c2d08532816302c423d422983f610141148348880b07f43fc85fb080908a6114880d0bda0fa41898628869317b44088413083d08a62f6881106ba13a41ab81fb03fa1fe42fd851904ee205417a86290aee184c3a4874112460b0c47980c90a0a0c8c445851d0692167c281800d001e08a4159840b10b9141620e84138c8e07e2114c5050bbe178c16b85ed03fa104c4458805069215ac01a851307021924114855e8213132408444e983f60eb40fe87f90bf617b437e8405819209a6309894f0e9107ee1ae844908a611ac23288090f320f9c0fd89f7102614142f68aa107ce0d0436b831308f202cc20241fb88ca067c1d6402991fa0a5c07f89bd01a20a0c13481fa8047008c0148216846f155c03a87230d2a08da245c5fb12660d6e2fd892883fb122c0fe844908c6116c1ad448b83fa13543dd80e10915135617e83ac891700cc24587fb053226ca245c2f5075b27dc40942778c7a20420fec811075a201c13b88110916204c27981fd0c8e1b5c1df83130ad6167a245c61f0c86204a13bc277100d112e173822284ef204432386430776204c2f684f311162d8c36b8675079e20342bb83ab05ea1fec14c83db0bce0fac225847b061a069413b444b83f21d5c08e8b4d05b624421edc0330846106c064844913650ec621b8aa0875b18f440a402b856e2b24555829b053a00ac49843998a961c7a1c8c51105a9070e0e1838a86b7113c3cc8665101107b62f581ec869707cc14143138b1e2d0a16fc0e306ca2a8426a83a708f50b5e25983e90a090b4e259869c80fb066c0fc8365090101ee03e807b044f0a7c11342878742188a13bc5e70bbe0fac1f38b9105a5088e11184e90621088e0d38310843b0c440718300835b24440c084f282d7112c070816a827716542c78018815b0efc23984ac8097055c0a985be807b01c40d1814c806f191c20b402d850e1a82005c02d001608ac16f82d702720c42005c2df006e002c0898960801700dc16f888f05ce00b409d8563021606b4005804b007200f2025c00b035a04ec2b1810b006e0b7c44782e7005a012c0ef803c809704ec18982df005a158c085800b128a06b4056804f006e))))) (q (q (q (ReplayFast.packedGroup 6 0x59e03a800b105601ac00188cd0c8a063c173822f045601f61e7807d143a249a02dc05b03361c1c005882b02ce05a643c851905f202543b7845f08a6228416f88ac82cf016c0cd814f00d6146438382fd0be20d94058405b80b62284005882b03320c2443c896f0e92248c17c81c70129016e0cc814f00ea21e43c4805b03a602f20abc02109020ea41e0412785c2025c0c98710824b11c41f38aa112362d1c18d41058aae0b22053c551011a0d5403a854b07321934464405980b2233a051c28104fe16a2020c297014e010421381f30bf60494082863b02ce1b1c36586c911be1b4c33d8759062a0d6c29f85c9008e028c18389830c5e01645a082eb09b6055c0a984ca814718ec051812682cf18ec0518ad7024f17f44654125814e19d40204105919a028e321863d03e60a5c02080a701f219d4467404183e6028c020829701f30bec02c8439012902fe0d281f9033e1b5c23d857700b20f2420640b9829a02fc0a74041814603e44578041012a07cc2fd84350d4e049427e404181f222bc2fd81f3049e02e404a80f9014e010409182fb014a1e34457887b16820a7c20b80231182049c55188a302360412093c1f30bf61ae446f812511d1041619d85ef056e23cc0dc80c90ee20f2c2c883b281f3190c051c0a3115a041407c88a0820b010409185fb03e602e43c48023117e029c43c8417052e0cec20581050236041c04a89150d72049647e88ff050610bc29f410781fa041a08dc5ef0bc62a5c1e841078bde1dc449681db0e761c6a082c48b161e261c280809503721dc407ec5910b32294207cc297117a113c3ea8b0f017b0be404a40a38146232a011c1f30be6073439289230d9e1ab401189c0814722b4053804103e617ec14b80b910f2069420b82f5108602f446680a3033e1b5c24083bf056a2e0a051c5fb1142113c30980a30e922cbc04a40bd8bf615fc56b83070c361b2450b8759085a18ba05cc34f15721312053c0a708a2191c4568647014e1394273864508a2119422d804103e617ec07c87250a7e0d443728689114203e43a488cb052e048c0f985fb020a01642be86b90d8223f40b382cd020e02e405e816881f30a5c49180591195008e011805481b3284c04a40c3915e21ec29a88a2814f16ac39f88ff06b6173c3a48923122a0254322864701470bec465405d8c8e22fa02cc2fb122a0252020c5fb08fe028c0208b9908fe028c020846909fa04940f985fb0e7e1d243a388fd11fe19a437780f9122e0c541ad853f11ba010c07b80fd0a02142c1a6850704c606341a8835d00c21ddc0dd81b900b2017413880a7079a0c8c32787710a66120c2ec85eb088622ba053c26301fa010c04540598e7e23fc0f988fd122e11fc2fd831501460104234853f0e9203e41ad850b11ba17243a386ef0e821d3c09285190c8e0162051c1f30bf603fc22b85711206245a020c47f0bf6010432180a30cfa225c45080a70cea013a053c6771159028e23f80410c86049428c81f30bf61cfc3a487410e8e23f447f89230e9e1bbc07c8917062a0d6c29f88dd00861724285805908d60d4437080d9001101660f986ad0086141c13180fd0cd2028c1a886e10dca00242de80590046295a051c26301fa010c356866903e606ec04580610146029c4cd836b0046196c36f80db06660e8c143408b81160a12020c47f0186118c02081250236049c44c86750ee9049e2f58449033e049c424833b081617742cd85e716c60fe2093c19f0a6a012433b863d1099046e23f80c308c611ac020812503e617ec457887b11460cec20585350bde0f9c1dd88810236049c392853f0f020d3433b41278a1e1b3c35682cd024e086410b8281037202542c8853282370a5432a8780818701042fd80c310ca1e34309805d88fe07cc27e805d0bf61cfc47e88ff023603e448b870d0eee03f413e8af90b6d030e23f81f309fa017409282130bf617ac06186130e7e23fc08d831506b60d7438687770a02005413e81b9124e007c290411b83e601742fd88fd11fe03e418a835b0a7e245c28580470a0e0d4407e827d0a21030e0cf80c302360cec20580890ef6166c2f3862c8237012443886770ecd030e0f981cf0e190106092851908fe084c16084bf09fa01042f784a306ba1ddc02481b91196067c456801507ce10dc209811b16022e0c23c80c312a101060f9847f024a12fc27e82130bf60b0430188650f1a228c44b873f0e921d0424588fd11fe19a447885cd0a16142407c88dd122e14fc07e850704f2098c02087d701c6100617183108083035c52a84011482126c020460388fe049425f88ad0cea23342bf85fd85ea210a27ec5fb149d12fe23584631142128e0df88ca85430eec44041bf833e22b429a8878824b11fc0f985fb09fa0a8425186a70e7e225c2d5846b08ae22fc2f987250d9e12fc42881bf0506049456044bf89461cfc27e847f054212fc2d58457117e1ae445688cb033e17b420980c91381128e23f84fd11fe0a8425145ab8bf6184a25fc5fb17320a8425f873e831b1b8437280090b7a008c0c642a18c8e0a842f989ad0ae2025417d88af0cea1e02150c5fb11820a841ad872511fe248c39f8897113a067c2f685711152104c06488f28ae323fc39f85fb172d0a860f985fb0b9e0a8431e853f11861c943678675059a03fc45442a18bf60d3415088fd0e7e) (q (ReplayFast.packedGroup 6 0x5442f6800504260bec04a8b9f117e16fc196859310821e3c49d840f1749001602d87d5108600cc002887900d603cc3d9406b812e0314099802d0bc201ac17381810c7e18d4466413382aa0752035c06b012e03141708155046206d4159406b812e0314170802d000a179c2ed85e502a204cc09c806b027a007457681b10c8a232c54c8a190a5a08bc188409785c200b4002887902aa20ac2f385e10bb60a540a88141002e003c0da81b102ce01c40b481bb012e11c42218aed00921bc204bc63f012e23320ddc169005a0a540aa882b000a21e40a081b50362059c23282e10bc2176c2f2815105ce0a2c255822f032605242388375073a18fc466876f0c6622fc40f852c82d300b414a800510f200cc23280c91365059e170823105ce064c4b78145124a1d220a0c1550566054438a8a77005a00142f385e10bb619144658167028222b40928471024e110c2208965096a01242c94141806600b400288790c8a232c17085e10bca0544213863f06ae233431a86330b46025c117822502d20e7445f850303ed025e2f086350bce176c1e28311012e05040a3841e82d3176c2f282e7045608bc26c813b0a59059e0168645119600340a8871505c2179c2f085db028a052c48f819308e20a2c31f88cd14fe0bec31a82310472134429481e6800b05440028167018a054c3d982e100ea25620a9c84300b61f54019803d00590016019802d1086016c3ea800505c2054a002c5e502a206c416a88bf02aa20ac421805b0faa06d4019802d007a1ecc03a847d000a08c404a82e70ede064c228814d022222b20b3c2b302ab00cc016884300b61f5400581538f6600f62348b28805b054401e882b005a054c2ed85e705560ab40aa801d10f20cf4044842082a700f441580e502ce054c43c4167807a20ac072835d02cd00b601e882b005a055443c4167919a17d4421887900161ecc02d80f30fa9055600587b31086016c3ea803301e7294c46f8741173500b6064803d1056002c16d81511086016c04481550bca176c2f382ad057a03cc20d8039067200c424a819f117e232c4848095095600b41114155807a20ac0728153807a20ac00587b300b61f544218a5311be1d0435f88f5119a17d41ae81510c26115c45681530d6504ae03586e2807b054401e80c900b61f5406a87b3034a0b8418486e300d604ac180828d062104ae0d281f9033e02c201ec84300b60a7c0a882b90d72237c47e86d10e8205543d981f905c206940b388cd000603dc01e8723029a13c40cf847b1502166c43c8843119a17fc0f5829f06220b9c117812b115a0d5c262836682cf158c0d281f9051a0b9c18083cf033e12020aac843053e0ae42fd8155119a243422b816882ab210c14f805b0faa0ae435f88f50d7223f42fd81510c560c1c001830f01ee22b421b83e7136611ac43c855d02a722b41f3843709e206fc2f6819f117e18a420d850315490546421805b0faa228406888a11086016c3ea81670f66054431f858b119a22b4310874282a322844218151053e016c3ea80e10572237c3a085fb118a22844218151053e016c3ea80e105721ae436888fd02ce084c2138675119a186c18385ff0006015c17582670356054c0aa8658831b10c4240416782ce233431f88a11086016c3ea818d01a21eca0c6c84302a2059c4668307053e228402d87d5034a0b84070854d057203dc46f87230e8206320cdc05b0faa22f40b4418d932621e20b3c8a102ce116c02d87d5094205442fd817181c228020b4c6751159059e45081510bf6016c3ea8aa311be1d0433a88c482a32284415800b0f66210c02d87d501a300cc06840e585b6291422584f281a3235c52940bb814e22b203ec5170ca5016e05d867d00b61ecc03e88a108c600cc1798843121a293203ec07d05e6210a03ec0d105fa0b944658361049e016c3d9864502ce20ac1b2815101ca22b422b821d05ce0a441e78a1d090212b404483c1150221e41d582c500fa1dc445f416789e6147410e415185fa232c32280e2825723343bf861b060e000c20882eb01ee0542068c2f31086016c3d980d11142036c01988d71209034617982fd10860b6c41582970066016c3d981650f12232c06880c905721ae436088fd0d1e1604322867d06ca038c07288ad01fe115c4de830302550346465864505f2016c3d9836501c613c404a88cb05b620ac07280d101120c4c59c8621117e161400940d1915a115c04a88cb10f20d5c16288bf0bde034415185530b26153c357821f10be26ec29840d181a21312072c437077a120202dc2e100b6191405d405b80b6002c4158297033203b445080c902e20bcc15c88430d7223f407288790e46105c07b8003119a0c4c145818e81cb002c41582970572237c3a0836280b7016c05dc2fd1195016e322800b1056187c0cc805b089207e438388a1000e19f403e80bb117e17c40b440bb8e0e084c395818f05ce0a2c1e784ad0c6e0f04540839307561514196852e80fb0a5c38e405b80b622fc0cc8149029e01f42f585ef1196228400386450cfa120428e818e80fb002c415829701ee048c0b288610f120bf417c82f31196025442181670d8e237c369874f056e06e405d864500f902ee15b81c103a20ae430a82e905d6090c12880bb0c46039437c8499094a0e2a03ec07500d6002c4158307119a063c173822f00f9) (ReplayFast.packedGroup 6 0x89643e80330c26114c3734223843e026c0198223044a163c2ca8b05046207e42058a9910fa032447988df0e820694309848108a611e44584231844a165411185eb043e026c1608033114a0b8417e80291546237c3a0899110fa01d42ab8417066a2bd403a823105c20cd417e80f484630694170847b017201c403a83c0844b088c427406388ee154403142238bd6087c04d849516a6067c2398387114a2c14070858f0a1e2a8c452821f0d82237c4838741166a22c41118557067214b40ec8713021a069417087228447229443e8a931326153a10fc213035502fe04d82fd154600a204dc0bf013606ae3238218822f1e4c2a78207054615243af86b50721038e1b28028817f02fc071884701361fdc41782fd001600a427487b70432294c35f88df11ea1d0408b88a5033e17b436b85770356230c0e984cd036e115c13641ab8066163c2ca8b050816087a08bc82f01361fdc0058b890f6d038e17a80bf81361e0410c409b905e28c404d8119015b0bf4014409b919a026c3db87810efe059405680bf114a07e407140bf8066038405f8a8681c717ac0cf86d70e122db417a85950b1e1c4c423801b13060fa4205811711be265c43e88b10e821312056c1a5050207144618583099a112405f88a5033e1b5c23d82f503ce0eac4238057160a0a6435f856b0412198c47a8549015a16ca05fc449089e199445840ad88920694109804d0abe199417a88b1108e113c14c88a501f202fc0cf85ed0e1207ac2d1847b09760c841b98512813723343c080d5165a237c3a086bf11ea233427c887d038a00cc3bf8613112e115c45288b1033e17b436b853507ce15dc0db88c2810f038c0144057825e0734449402980521f443ea857d0e820b0c3a4892314121a5c27487d680531a6c3ea84e900ae1f2c2f7857d0e92248c39f87c10ec218f432387d909722d8c17a897b0f921efc20583e113060a643e287bd080e0ae40e881c10192021c54c87cd03f21e540658a2b0051021e25c841280c7152c03a8399011a232202bc69b05ea026c3e885eb0f7e0a64019806307e61f043b084e90afa02b43a487bd1246015c27782b70a720ae45ae87790fb21ee40e080c90aa618842c9854f11f2021c42080f712ba29dc123409b875a1efa043c0630c4215f439f81e911fa1d8416585c50c6a026c264873d010d015e14f830700c61f043b0857d0e7e1d2447e86d1124617fc02b8241122a1de45ae823f145606aa0adc37108f5021e04387cc820f190c00240638d360bd43df84e9015a018c3de40ad85320fcc2be8749124614e44c1800b0f71018e3ea83f305ea1efc14c822309d215f43a489230a72260c3dc82e10ec21cfc3688779056e07043e08b5d02b606e450f87470dde1d0447888fd0bee18f43ec8647034a041c11b87c508be018c3e4897b078e125419183ff07be0892031c64b0cda1214056861107920f04192836b0136018a112c6750f99088e3ea84d505ea1efa0aec0410b760572023c047144e1e0a06cc5a701b1087e5cd887c8057248c161802a843b0a5c415418b838a062c233413f827e11ea00bc017055a0d0a10cc0050fe5054628b81510ae9041e2f585950d3d0256083809481fb03f404a41e7849e2e4a0f2c24f04390296052809483c7093c1a4412d849e04b20f0c92d0129076e127852483af093c27a41d5849e16ba0e7c7330129071e0eb8094837f093c1fe41bb972a025203ec07d012906d65c780948363093c12641ad927a02520cdc6390129063e5af8094830f2c5404a417f926a02520b4c24f13d5059e38c809482ab096404a415385120252040c24f0101054612580948283093c2d0413d84ba025209cc591012904ce127859e82570bfc04a40f3851a0252072c24f03c503761278292819b166404a40bb849e079204bc24f0601020e2cb809480d7096c04a405b83c20252016c28f01290016002802d05ea232a016c02d00d61eca016c05b05c200b4465867d0c8a154c310855480b7016c01688ca80b7020c3d9800b1056016c04b8013117e0a5c31d88cd0c8a19d439581a50ac6066c02782e709be22844e883cf072607e41e08020812f0bc4002405b81061ecc170805b0b0e1914255818e80b718ec46680830f66002c41582970bee22fc02d88f311be19143a086750336184c456804f1142114c4e8887880b722fc31d88cd01061ecc170857700b61f5406480e111421914371818f0456001404187b305c204ac371818f12ce0b9c1178b0102fd020e01688cb00d70014322867d0c7619d4456806b05520392035c45700b61f5406a800505ca1e2441588f3061e03fc0c386b9007b23f4141402d85ea001602d8151005a001401e882b05b6191431f88cb119a17b43058a45035a0b643f8403d806600b4421805b0faa00f401688b500d600b43bf87b301060bec04a81510bda00cc002802d108625bc30988790892114408288ad117e0f9c30481d3173e140c2f486bf12a623d44b2858d0a2e0c8c3a840838f660bec04a81510bda001401683f31086016c3ea821310c21e243a4874712461bbc4798893173e032406680dd0372070445f865b0012255c36f866f10f20e7c2328083069e22b41f386fd0caa2592035c02d0c8a1dfc46581530f66025c3a4892311e603240354097806600b40a8896f0c2621e42248451017501ae42188930372))) (q (ReplayFast.packedGroup 6 0x2762ec83ef06720c7a033c5ad0442199a012c5fb08ae03fc14186cd0d1e1b1c47888df052e21ec460868b04be04a40dc8025013a0e5403388a30cde0f7c4ca8a410db1018e10f8062866b01d435e882d082e0b840d283350e4602e406480f706ea07ac14186c711be23ca1bac853154e07643a64343869a0e7431e82d883970a6414b8845039620b2010c28500410cae2d185d2844f29a422788ae82db05b41a1404b860e089c195804a86e70c1c025436b850a0b5402a4367850a0b541c44365859e0bfa1b0c4c308be1e8a1adc2d905fd0b1e3fa88c1058e21ea1a8c7f5008220b21a4c2cf06010d0e1bd8adb07050cf628a89f48597175c2ea839c85770f9c21b82d5050a0b2c3f0407f91be23c403f82ba866712a449b415183f202f4071841e80fb05442a0807c80a707340298ac2865b11b43424325817a038c20e431580da03ac0a7431386b20be402a8513050a0d5a0b2c165096d025e0b2809681eb059407a408182ca02020b0c16502c1057e0b2815e82c705940b14029877200a2187c475005103ae075802881e303c40144199833200a217bc2f700510bce179802881d303a401443098c5616e2181c62b09c101563188054860318d402a42ff8c66015217ec63700a90bee1e7805485f3156402a42eb89b20152174c5b100a90b9626b805485bf156c02a42d98aa6015216ac60900a90b3e3058054859711bc4974277842609da0e1c3f7038503ee34080fa81af118c06b4079801a01e2051c265014507de30081f685930b8427142c78bf622aa0d6c3eb035909860028260858b17dc5cd42bd8bd6210215bc0e10d61066e2f7819a80ef0b6c03b42b58c0a0f92159c4170cc90a4e28782c684831464120429185ba223a147c5ed0e1102362a8808c851b13a45a0425b88d6096a112c19f04490a2601983a508ae2432143c58f135109a606a8268817f046c05f407981ce01e2080c10115f1095639d8254832306440144045877e0152021c043008a0a0c3b54285877a015213ec465174109e606a80ac84e3035459640a7852e17ec30988870e92071449180a682571e2c44e829704e200a433a88a9089e2e8409542718bf62a8c46f87410c26113c33a88a884db0fa40fc846d083d068e20b80730346053a133c5ff10aa2a8a0d9c1b30ae909065c188ca8447088c01440698dae16542c78240806b03bc16e8069029e181c01a85db0849096e12d84fb00a900ae3a4802b0e81098e2f783bb0dfd0976105844c84b711a433a825b08d2115c224812304a2212441d829904ba0c4c13188af09d222b4310820911522d8c205897b0e01098e22b89e684bb115c1288469033e127a12dc46908ae19d417a849e831b11e40c642598986035430987491246096459687e884b31d54436425188c619c20bcc8d710d9047e0bc84590826047a0cac19508621c42127c82110361f745c2824d88be2e82125c0e111e623844c9424790aa2b5a11fc82110462e144da872680970ba4175823f009505a60b484f684871d8c22f83c28483067c0fc85ed174d08e60e9823188ae15ca06bc0d70d85089630f849508e6159c35b8937044908a62fb88fa844b11cc1c38700844705942da41fd8c8a2c620fdc643043101e60858078836f0f9c23788e283370cec20580d8825b01242474119817229e2076c07101722c2205ec0ed0051029e551809b817a00a202ac09b052e00cc02a87b7014e0464096823503a613a2096ca31119a1e0402a87b7119a029c2c181d3114a1dfc04d82970bda067c266891308ae1afc45888f501bf0f9c0db40a78efe01543db88cd013600cc4618781014e229417e86d70052163c2ca80d5160a23cc20588df109a23a2053c0550f6e23343c082f5108e016617e80d100510156518805900aa230a02cc059114a029c3fb81c501360a5c15b88df0e820d8c43e86bf0cc62c9446782c1110e113c458819b0ce5015602c88a5014e1fdc0e2809b052e0adc46f874106c621f435f88f50cc61464374895b082e113c45881a500aa120423d88cd025a104423c837107aa160c21a851f0aa20d5404c8b0503d6140429d405580b2229405387f711be1d041b1887d082e1afc37688f50cc61b0448386b911fa071459288cf0246026c3c8849516a611cc1c380df160a01542a8835506b223342c181fd050210d419189d503d60144289837d0b4624aa02cc77f00b102ee2f681fb0c51016604d80a70fee01644618b25119e28c448586bf11ea198c4ad8449017607342f6819f0dae06942bb847b036e07f41d585e30bce0fa41918b05083a15bc07788cd0e760b3c21a4059964a233c2f680a70fee026c14b805909de237c3a0822310fa2e844b7844908a6067c45886d70762163c0d283e316a1088e05387f70136016427786bf0cc62c9446785ed08fa0cec16982230b1e16545824223813608a40cdc1f3086a233202ccb25119e17b4041805910fa11f419d811b0336078439d82550e25016659288cf0106026c02c86d711be1d044b74059964a029c3fb809b052e0162053c0a70231087e19f870a817f17bc19d83dd01ce0fac54140a78426086405388a5043e00cc17080bf11be1d044c8861310fa113c27188b0814f088c461821f01360a5c0cf81f9044a01d436b81a505c213a428281e709020534053865c844b230c04d8297044a1d24491891309d1) (q (ReplayFast.packedGroup 6 0x384517844f025322bc057c2d50251029e17e85a300820282045c1fb014e007c321895b0892022c0b3819705f604f2045c01f0136029c321822b0c860b0418882e305e2015c09780af0d71010e1608043127e085410b8305011502be0fc813d05f602ba09ec2fd0902168c1dd846d00820be452840af91fe256c2fd8285008a127c2298879015e140c5138429065d02be16c80af07aa01cc26780b70776055409e816514a1029e0fd809b0c86029c115c1a50f65029e32188a10666001c053844909020a1424f416187aa133a013c1a505ba0c44167809703b60aa451b8027040e042c0b0421b85b2018a0a7c2fb0305046621b8118823f0c440b3809f85f60d22045c09f0115046614282bb023e1202067c0e3010e07e405e82dd064a11ec37183a706f22d22057c09905be0bfa055c0af0231028616c8300810b01d420b86190e45019623d822502da013417c4027859e0d940a782ee8013160c0e485f9089e184c5068abb0e921d043a286ad11e20b0c376821b14b2148c51e802700ca121c004849b019e2df2032c66f0e52019404280a1015508a623181cd13c206f210fc2e906c9084605987b481f717e41148a3d01f5080e0e6832708be0d8c335888682cb0d6417c857482b30b64189411d85b6002c167819704f6080c4b182d1055a0d24142811c827f0b3c04382db06220b9c17d8300803f007c38b88c080bb0ebc1d5813f083901662b6856b0c1d007e02e88bf0c7a059417a80ad09d2007c3d78059113a05644138349050a0a24454415983ce03e414488a907ce0dac2b5815881f300cc12d826880b3007c3d782f500b220fa00fc1650c4e03e417081a5003e22740fc848105f6102200fc0f90016209c0d282e105ea20fc14c816509d2079c056803310b60fcc07082111546087c37d86c111be126c25385610ad6241c3a0856506d6264436d88a910ea253403a8707082e0cc405c801f01e9088620c8179850a19e207cc0330fde13a43aa82210f5e03e42348b99110e1d2414c8923107e09c417b40f98fde08843d784e9117e03e441382f5107e0a645d0863d08ae0d2414288a8825700cc0bc40f9917e1fbc11087af09d21d5414b812b130e096c22b80f9115207cc31e835506cd0886274875502ca0bd441f8299110e0884413822b0c8e18fc2288b8306920b94454422b8442209c27487ef05ea20fc4c186bf0dda1d5414c8887089205943138577034a11ec45f83c9050218f42e085a306c9088602e84e90fde0bd441f89830d7e1bb43aa8299110e11240b286270aee069423d8481117e079c1e483ab050203e431e85c10df607ac0f982850b4615b416c8b170a25072e23981a5031906060f9843482cb059402e86d682cb00cc44e8165039601740d280ad04420bd400582e10c4a20fc4138aa30d72237c47e8741132221d420b80750e46120405c80f7030204840018284844301740e581650bb61fbc45f889d09d20bd4095883f104e0a6416e8ba101f2113c0f5897f1151072e056889d0f5e0bd4068883e81af00cc06b4165913a072c1cd839305ea18a441f80ad092a059414c80e1043e03443d7421f913a00cc15c86c111be241c3a08b351152264443a82b3104e04ac16487ee8397087c44e85ed03961bec2608628843f072c37d873900ba02b427482f5107e0a64108882706920a14454844f17421fbc00582890f5d08461c380331546237c3a080d10c261ebc224845f034a056c43a41cb80ba11cc45f86290baa072a103c0450691072e31e81a1808a0c020a7c1b105a100862188020829718f40024135834a0c44173828b045e08ac17d82fd103e2c04180413188620bec57b4129850a0c02075c46d0541027616c82f90366144a033c2a305b20dfc0a082f907020dac1ab406180c22e6c32b886880a30b7401a81a100a100f601a81a105ba00f4028c02d062100f601a81a105ba048c18880af099a112405c814f029a04d4521844f054d00d630385db0bce00d401e806702a100f601a828d0c0e002c3fa88a305560ab43a6803501d60a5416e89150d7e198c02888ca806b181c15582ad0e9a00f404e8035163207e204ec607114603842f382950572237c3a0836310f60914457844f0379014614081c5052a048c5d0821b0892113c0288a430295019e30382ab055a1d342f385db052a002c3fa8067152e21ec13e828c80cf181c14a800b0fea228c146845b1741018e17f831105be037201ec6070bce176c2f285490246247c0c981990eda04c40d2820b1486044c465864105be015428984c9028e0d341ab836f0d76228a01bc00b0fea0b74140803306c607143a48a69124607ac4c1884515fa18f4167400f801e2a9c1088496804b1fd443d88c10aae009401b8647066900de15187f510f6155c0ff88af0bf21ed422b8037114601dc41680ff0c261cfc0f483430e0500de22b85ad0372072c443402591820a8c3fa887b0aae07ac1008207105a018c4578037013a1ed407f803d114617bc2d6833b0d6a019c11083850e760db40648024813b00dc103882d0bf607ac2ab80bf00ea228c22786130e7e23f414180f7066a228c34c819905c2053201bc037040e20b40f587b501fe00f44518647011100f63da85fb0079018e46080630c8e1062031c207105a018c3da82a3040202741aa85fb03d6019c2ae88a301ee00f644b803d0e7d) (ReplayFast.packedGroup 6 0x119417a8168808f0024323801f001201740918219008e072401088b505ba0d743c488a1005611f42f681bd08a222b44cf811307ce2a6c3b9404786ba008e004843b003e242c01186b911fe011a011c1d3052e242c0118b610d721afc59388fd0cc615ec1a5894902ea028a02ec0090c8e002405688b4809b0b641f682e506aa111a021c0db0451008622d80e1094226fc0de40138c8a002600f80090042001405684e905ea04bc067800900ba0084009801f015a035417a812f09d2001418882e705f60c041bb82d88027008402e80090166002c0d2801303f21b5c0cf847b0756120417d8285010a010c1e0401380420024059800b00ba007c17a80ad025e00140d284e906220b9c17d830105b2160c009853d06ed008602e8009003e02b417a812f015e0084167834906ca0bec0198065016602ac13a804d04f602640608b2880cb0024010834905f60d9402e81a5062209bc04c80b5014e069400f800905ea02b4097829909d2074c02e802106220d2417d836504de026405a85a3015e2e7c44386b90d7e112447f88f508f608940b2804f0a0a174c2c6806506be21e2055c2d115de2582053c1f9033e11ea010c009015e007c17a80ad025e13a401080a70dae067c2f6857703ce08e405588ad019f09ec5d680b785be0d6a055c577015e03ec11c88ac814f0084004801f015e0bd4056812f016e13a2010c009015e13a402e80b3034a0c440ed802103f21b5c0cf828f015611ec090809907560f040a6826f06f2166c17f402180ba002405981a50622007c05782f509d2008411f821b05ea02b4097829f0a0a09844504021816a069c00480b300420024059802d003e069c02e823f019e02aa02ec009003e017400282db014e02b417a830d025e03b436b819f0bda079c07dcbad099a0b640b2844912ba0eac23d40ed801202bc17a801f00ba029c17080b3000a160c01982510c261d244918b9f047220ea050c0d10ec50176004801f00ba0b741b280af0166029c05682f5061a04bc02680b70dae15ac09983ab08f6112401980a0816f007c0198251014309ac309404d8012067c00480af009a0594112404d8692105412480a7015e01340d4804f02da096202ec0af05c60024053801f0142017418040a185b202b417a812f01422eb441540a181420a7c5d686d7043215dc593405d8012029c17f805d016e034e17a823e80bb07e436b819f00ba15ac09940b7803e002417f82f50616011417d81a5014e02840b282df044a02640b0855f06ae02dc165820d00360f4c23d80cf88921dba05bc62912ba0ed41e980b7028611ea053c4e90011028605080a7175a2282053c0a1175a0982050c843135a1f7a004c0090142027e16d811d0622027c17340a1803e0024053882d01a603b405087b5052e033a050c1a506220b9c00282fb105a0a5c10480a081db034c00f8009014e20b42fd80f301360bc41888845034a1ed41d280d10d72237c45188ff0e822e6c309887b08ae03b2069c0a7105a007c00482e10f6a0a5c06980cf83a60a9443d80cf08c6115c45188af06ce0014104835481a7007c00480a7105a0b843da80d30bf60bc41d286b911be23fc3a08b9b10f6184c44b8457114603b64578367050a0d341aa832b05f9034e06984570251034e04d80cf899a0012060c4490e5e096a053c1070011018623683e9065a03040af849280870b840764009808600241a480ce8013010c00f80a700121fd443284c9050a22bc46585f908ae184c3a082c30e921ab439f81e903920a042c1843f00c2147c2e680fa814f029c1a480430066002414288af0136115c30987491246294c05240a78012010c05380cf85fa168c1a880a0814f20b42fd87f510ca048c26482fb050a059c457845701fe184c39f874911fa07a433482b5013610041788189030a211406981f0808707ec0218009014e0d240048043003e190c14281c90b0e08c445640a78c86029c00f864309920a144cc882b115a115c07f86130e7e1d040f482c308661734531404383f6002432180430692007c004864301360a140e680d5006b0afc46f8741006a06f2021c01f0086029e053882a808720ac14281cd007b0a5c443803588ae22b2004c01f001200d40218211105a232c013803d05e62eb4422404392e207ec01a80090086190c013882a808700d40048643003e07240d285870f4e15cc24a844909020a1441580cf1142113c24f40358012010c108882d034a0b3c16e8311005a059c0a98035021e0a4410782ab15d5022e0d2811e808700244b8864300860d244154043834a0bec0b3831105ba20aa004c08b1196010c0458211034a007c3fa89ad02ca00240fc80eb0edd002604587f5003e010c4d681650b060a04108815b034a21943c688a3058e002420b8155115e123426382850d51056e465801f0fea06942fd89ad0b060b640b2822302aa0b1c43d88a304ee184c0fc80ea82ab069420b84cf09020dc40228880811707ec0218971003e022c32181f9034a08f422a876f02ca125423d8481050a011424f8a5108a60dc443c408b803e161c14b84550c86256c02983fb1141010e00f808b0fea08440d2809b02aa228c0fc81cd0bf602944ad890b0d721afc47e866311ea2614075816503e6057402140eb82b603ac240415b850a0114457845310f622041dd815a82cb0b6417c82fe82ab)))) (q (q (ReplayFast.packedGroup 6 0x21e430988670e92210c491827105e505460eb81e28247062404481d503ae06fc0ba83ab007213fc043847a81b300ac02b820702ca04e404280770a9206b40ec80cf0182096c0dc81d503ae221c1dd829507620d241b282fb0a822ab2041c057005601dc0fe820702ca020c06680fd0c862202041c085027203640198549035a07640f080c104b606e4309874912461ab404187f510f622043a68a4707760ab457489d2810704e404280c1037203640f0873b1126190c0a84057805603e408b83f50bea020c31f820f04b60bd405686130e92248c01ec27114a61f7a015c18705b20214015803d0dae03c409282f50342257201ec64709d2048c0b4882a8057061c01e87b5105a17ec14b8215036221ec12d802b1196184c3a486ad026a1fd402b81b9054900ae01e87b5105a06c412d85fb0c261d24491802a836300f43da882d052e0b640d6835d03b2065c0c481d30362082401282130f0e0d5445784571741085601e8b18830f03e431f80830166062c0c3820f833e02140ec81d30112070c0d9c125174d062e31e882a830f096c31e8169961e086208cc87903160862041c0830af100f630f80f9030e19140b488e7023206e44e286b911fa06b40cb82210c8600f43d9418782d2191407c81870363065c0e9815a82d3239c0d881890c8a03e408cc169010a038c08c8849130e07140fd4057831206ec02b41b18312061e04d81698c86003a0adc05b03ea077416c81ad010a1e1c18e8169019e04e417c81b30045054642189670bd1048e22488d90ffe0f9c1a981b680fb07e40d68085017a0544071826d0bce1cec0ad815f030e01f2076c1bb035a02140d881230ad603b40a0415f810a048c0af8138826b071454740f98c762c7a007c82b01f21eca000c00f0001012e09a8000804b012c012420d84c60002034c06900010826120800084070a1c00041ff8eca000208bc117000102fe05f8000836f06dc000419b8336000202dc05b000107760ee80008237046c000417f82fe0002041c083000107860f08000831f063c00040fd81fa00020c3c1870001025604a800083eb169c00040c3818600020f8c5dd000107be4718000839f073c000413b827600020f6c2af0001078e0f1800083cf0bb400041df846e00020edc1ed00010766269800083a7102c00041cd83de00020e4c2930001041608280008387094c00041bb8a9e00020dac77d000106c642f8000835b0a8c00041ab857a00020d3c317000106763578000832f151c00041898b5a00020c2c60d000105d659c800082db167400040d981b200020b4c1bb0001057e0da800082bb2a4c000415b835a00020a6c667000105263a5800082871944000413996a2000209bc683000104ce50c8000825f193c000412d8ee20002094c6b50001049e09c8000824b163c00041238a620002090c5270001047e0ec8000823b077c0004113867e000207dc04b06610336066800081e3165400040ed86820002074c5290001037e1a28000819f14ac00040c18a66000205dc52f000102d628780008157234c00040a78bd60002051c3370001027619d8000811b155c00040858bde000203dc13702cd01e600085ef07d22d6203bc0770001019e00080bf0546153c35a85ef02a2019c2ef873b06ae080435740678002154423882e1017a066409381490e220b9c08682050de1016600082a30bde14cc1bf8b51013a150c0ac405780020a8c2f785310682019a025c5190001002600582dd08e21e140898079091e171a000c0090c76012c000805389d2232a025c63d0011010e31e8218805f03a4078874c8057127404d4001801218f4000401f83b60c42001c60f00b207fc13a83088003002431d8001010a007c0e9802b001217d410883690d7e237c47a87411196086430980430dae115c2f6819f0aee037c4564001801218ec0158009034a021400f81d3000a232c10c800105ba000c43c8203114217b40fc819f05ae04dc2408303088a044c09681248007086415982f5115a04bc02b82990d7e221c47a844f11421b5c0cf85770176058454a85e70c0d000610c801f010a20ac27786bf11ea296434386b90da20a5c01588610f12074c004800111421b5c17a8577025e172c02982570095000610c801f010a13bc35f88f514b21b0435c895b052e21843c480e1014616240e1808d003e162436888fd052e074c004861b00060c1c4bb837300f6067428d8001005d028e00f8219010a13bc35f88f514b21a1c35c86d1052e21843c481d30012172c029825706520dcc046c2f5025d0216004863b00bb02b4465402b8c7e0022009c2d505ca0c02004c0130011008e16c835905f21132004c02316320022011c4e9004607f40044023803e074c0198009015a008c32382190f121ecc0108b99031600aa011c0ad0046007c0e9800900ba008432388a10bda02142bb862902ca2592042c5ed05b215cc224845108ca22b443c878507ce02341aa882b152e0a5c00e832100a60cf4191851315420be44b240658fd2002c41040438f66010c4504055896206c402a4047853e17140fa4023801207f402e8009003e008c0e485f7008e2e62011c0090c8e008c3d9405d83560022023c749124609e415f4023801207f400486470432007c0e480470092048c2818009015a008401183650b4621e445081f7088a22b2011c0090046) (q (ReplayFast.packedGroup 6 0x113c0288613050207143a48a69124607ac4c1816f108900a60cb804503320b7400580090c8a0c4404d816501ba00a40b0404d88ee1982012c0090006009445187b50066118c02680770fea184c0688749108a248c13882f0809b002401288a30f6a118c00180f91632081c09f8087119605943fa8223110206f439f874903d21ab4026887b026a026a026c8cb006600244518549035a065c0518371008a137425688af09920bec51f8099069a02a41ce83b703d610d406640458a9206b416f825c804b011401286d512e10116004809b0d1a190c10c87b3038a04aa002c045061e1202001c055000a000c17a804d00af029c078869e809b0b64053830102ca01144ae4003800a13a4004814b0006062c201863d0432015c43c400389d2029c004800301a60024201863d043200ae45681c5089e261a009c0b901e9001602a8009035a00cc00980f9000a00ac451882d0fea0a5c02684ef17421ae4224845f089e23f443d88af032e05e2026c02b105a00244518aa30d72237c47e87410c26113c1b188af009a21ea015c8e7004a0a5c3218aa3117a1ae446f88fd0e8206b4456836310f2065c110402580121a32002c0130066041c41680091146084c002802501262642011c2f11089004e07c8013001200cc02a809b004600ac451882d10f61fd402bc297049900ae34681fb0c860714415882910f1008e00481ad032e00ac451882d0fea232c14b81c5050208d43da805700520be4011860f03d6089a02bc16502a900ae0cb8009035a1a340fd8643038a087441580590d7223f4110873080530c3c0148223000e1d8a009c0550296004c0c882d900ae002401982f3000a0184170809b170a190c451882d0056264439f874911fa248c15c80c9032a0d5c0ce81eb059a03dc50581e480c3015400282f3001200cc32188a3042200ac422899111c2293202bc35d04260014321802480ab07f42748009015a191c450821900430714010404d832e06b40c2860f02da07d417c81eb050603dc02680cd0036028c05d402b84260094002401385b20b7c0304003802606b40cb8002802715440d6819706aa1e1c0d3400980aa00ac009806b00d2004c31f805500d6045c02b802b010a0b740048349096205ec047821a80d71524015808507d212cc4cb81db055a0e5c07781fe80270154015806b002607e40d2806781ce01a2009c05500d60b64009806705ea02140d68b8500f60d5c03c80f1024a25741f484b307b604841ce833d010501ee02b80550056027423e81970312070c0e482d303ad019e02a82d900ae00ac04281ad017e06ec09482f5015a0d5c0d5839d01020e041eb8275097a0be404c895d05d60c02009c05500d60b64042806700f203c4092801312b901e616c8055010a18a454f84c102ca2572035c05500560214033863f033e07e410786d7034a01a423d818d024a0cb41698a8106ae03240908091061214340f58b8505721ae431e88fd105617fc421406785ea015202bc4e900ab015c08b80f900560b7402a81f9040e06940b2831102720c94013802b05ba045c033807a80ab03e402b80850056002408b806b00aa19143fa8845115e071414c846080ab0214015800905ba0b640d682a900f205bc51b810b021e01540be406b80ae00ac322805080cf0764035818880c308140da405781f207f4030805700ce00ac0d281f900fa20b446587f5108a07144c189870d7e03ac331843503d6008e0ac8197004501f601581a5170a07e403e86431056086443c8ba108a622b4142813c80fb07640c485770372101c472875300fa12543118615157901f601581a503f2058424082fb016e0262033c02b012e019a030c1fd00ae03e403081ad00560b640fc807d010a06940b28301016e04e417d815101320eec18c406185b202140d681bb0252018407682f9023e1cec2f487a1056204e41c78141019d01860d683810056021405f8129101e03141ab405b80662a344e24059905613bc10c405781f200ac04281ad00ae031c0fc806100b6069407380cd03c201640ad81f501d209543a640cd819a049c44040c79632015e07c805680fb02141f4890103da050c1cb4061805607e416c8085035a02fc0dd812903ba031c0c7815f00fa0fa4022846d00c2124c0478177078212ba063c085035a06ec09481dd039e071c0af89010635015e01580570c8a07e40d2809b05e2039c32180fd018d039e022846d0901031e421805b10f22e1401581f90066021406388df0e82184c229849f07ce0aec142820d022204340308a5102fe0162063c02b010a224c15c81b9019209b402c40c596e625a2041c1ad073a29841c0405b85b200ac0d6847d032e06240ad878703ea016c1f4831d00e3039c0f7405785b200ac04281ad05c206ec09481dd01e6057c11d823307d201c410282010bd2026448f8397018e03141758182805700ac02b808307ea04640b284e9022e1b5c103820f015a03c4099870f09f20f0a08cc08307ea13a409180f10232015c041802b02ca13a408b809d031207540eb83d9015a00e427f412383b2046605680d98c8e0462041c973010600cc02b802b010a01dc0fe820702ca04e40a880d907761fd41d888af08ae06c40918209030e21ea0d8c0770fea00cc0ec887b1196061e309865702690366015807700ae081c0b2803301b2048c12d81fb0c86) (ReplayFast.packedGroup 6 0x191c00188b50c7e13a4000800700260b741b2821910f2168c13e82950b9e267c0fb88ac802722d42748001043221e44158465161d001e45a80ad000e13a2002c0330fe9000600c801b00260014274800105660bd400f863d0006004c00c82b3009e0b7400581a5082e006c00280ad09d20b3c1b28311003a09bc00b80dd0b86068c276811301e9007e10c88a1115a00d44214001800617dc00c801b000a02b4274801f015e009400082f5004e08fc55186bf11be198c3a08613089e06043f540278006208414b84890fd1000600180130032069420b801b000a000405640259056086401588a0803f001400c801b0c7a000c05682f510560864450884303e6099a00cc647003100760c9801e8033000c0098019000a009416e800b000a029c04e847d02360b4c04a81330182075431f82cf0c5226744b28715003a087c03686ea803300643238003000a00962fb80ad1142116c25081708033004c00284e90c8e000c04e847d05a6046c053882b043204cc0208629018205a42d1896508a2080c45681af0e2a06da009c005002602cc056801b0032009c01280290006027c2fb80ad09d2225c3a4892305ea034413887de8053000c2fb861305ea1d241c68838804f001400980b3000a006c31e80ad05ea00dc4504019800617dc0028013016602b406a8019004a184c3a4892305720bd45c24025803602bc12840198c7a006200dc00500ae029c0e98089033e06cc36b4019800602b427482f510560864421824704e1004e00280ad09d2191c003c0030bee08643d98b9d04e1001600180130032001c2fb88650f1a07f40028009105a009445180290036038445788cb0fea0d4422783df0b4a06f401f89370e7e1d241d0849b11fa248c1c5834b0202097a012c003052e04143fa88cb03e6117408d81d3082e066c06681e10e7601c43a6401b801600ba00cc003000e1ed42fb81fd000a004c00c88a3112e03443a48923003600943fa401b9546027c41640198006001c00987b50bee07f400280af009e22bc00d84570032184c3fa87491246294c012c2710149004e58f8007800e18ec0094009834a002c16e8027059e081c18882f102a600b40b381150011004e0098643004900be00181fd034a105c0028001811a0b84000402983fa069420b8005050a0b5424086ab0342131a012c005004a228419988ac8027000c00281fd082e027408281d3023602bc32180030bee08643c48095115a009c0e2882b00b2010414b86c5161e07cc35c805b04fe0994081842b080a16a2000c0750e0e000400940078c86001c00288a10daa1eca012c1fd015d001e0018007009e07f40e9809d000a07ec31d801b0776190c00181a90f6622b4528845701aa02d43098749124609c415f80fd037204b200dc1fd0112074c04e8085000a07c42cd81750bc60fac27f803100720df4096837117560bfa00cc1fd077602240e9809d000a02340f3814d06f601bc20a873b05fa07bc27f80190ad604da003c1fd0c7602ba002c1fd0036009400288a30136001c46580290fea00bc15982f3115e211401ac44f02e500be00187f5050207142fb882d06a207cc2d18a69089e0dac4574029800607f400d80050bee105c043800b011a0b8403a870705e620b418a80b901922e14464811f11e621540ef4007963e00160fe801b082e021c0fd809b005218ec0028643000e133c0b0848106e20a1417d8a51115a0264227821f161e20aa014c68d004b105c05e80e302e9006e00181fd06ba17dc014878d10ca1ed400d87f51196026c0e2802f08c6036c44b82350e921d042e8829b053a1ab4478807f087e2904012402f86ba1ed400d87f51146038c0618457037a1d24491898305e6211200dc7b51196006c451889b105a18f409f401b81c6006c0f3802e805307f40fd809b0c8607143d9812b0d1a021404e808901c605d41d880c90069009654880fa8043179405a8b7a8037079c04e8085039a108c08e873a802315ac0ae400982c6043c0a740038006004400580090042006c17a802509d200a402b803b06ca0be4103870f106e090c0b9403b880600ec14c8043038a18f44fe88868077038441987df06c615a43a44029858200a422d84a101c2280a014c06510de20e414c827c804b0b740058009032e13a40148025034a105c022807307aa068c1c2803b01e901162a481ad06220374105826f0899009600584e90052065c16e80a70a920b0400481ad0c7e01141a4891f009a018c04784b1028e13ac24880ab052a0aac0128113029206e4030816b17421faa030cba100c9014610c898310850046001802107ea002400d801100a201840b280d9040e0bd402b80a1106d018600484c30bea184c3a4892304e2010a028c4e900410046010800300ee06b40cb81c309d200a4028816500c2081c00840618042006c1fa80610942035a030c00916cd0146010801b00120fd420182f50c7a00de0688842803702b40104011803600440124029814e152415681d503b6069c1f8813a804b039418d8148804300940048003001600a407c803711461fd40288021004d00de005803705ba191404540378c8a009a014c003004a002401482f301360154451887b1196117c01b40558d1a07ec32188791086117c0b9403393062112014c0250332000c16e800b001203e40268033005222bc45187f51196))) (q (q (ReplayFast.packedGroup 4 0x1d2449182b9003e02b4070800311322c0c437401f800621ec58188ae803b07e4033401b800e005c321801980020864415800303e601042d182fd050a21e445680138006131439f88ff0e5a173408482fc801f000c00b85f7000e0004009800f0422007400c86130e92248c356809f003e006c05682f50079006e00d87f4803f13a404d8a53004500760018007001e08440008017002617dc00e80d50c261d244918a5311e6205c17a882c8033003c00c8218803b000c003800f0422000400b8013009202b4179878d10ca21ec4168845058a1cfc3a488fd1246026c44d84070196228c0e881c106ce23e44578047069e03fc02f400f8c86000c0008007002e004c2fb82190c261d04007801d056e00943d982f1003d009600180130bee184c3a48923009209c448a87a30f52173c1b283670b4607dc3d5401f800617dc30987491246187c5298acc803b000c00b8001000e004c2fb86130e92248c04d82f300a1003e0018001000e005c00985f70432184c3a48923001e087448a400f8002003c04d40138006012442483670025005e0038043003a18ec31e800110f2014c46582f510860a645d0845308be22b400b88a0803b010c31d863d0031006e09a887a80330004003821104b6014c02e87b104e1005e0e580688027096c1b087a8800f) (ReplayFast.packedGroup 3 0x1314470800480270694000861f0012026c179805503f20c9405e80e301be02c2006c003000e003c0d280170002012400d8019001a005400f801306ce0a1416a8431087a2b2c35585e30bb20fb45bd815d0ad60daa00fc001000e005c00781a50036003441684e905ea00741274013800606940008297002613a4056801d004e092c43887e3089e2e82009c00310f60d443fa88af0b4607cc009400d800e005c007801b00060b8402581a500020124395831105ce0a2c17d813105fa055c2d182730a6e207c22481f9016a0e4c1cd83010bc217540ae822d025e0d1c578800d028a03dc0be8b85000617dc00086130e7e)) (q (ReplayFast.packedGroup 1 0x400b800f001a002c00a80050006069416e8311040e0b3c00080a700ae00741b28021002214da002c00300260004057800b10f60024457809b05e6) (ReplayFast.packedGroup 0 0x3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425683 : (runProg 6 (evenMask 217) (s2425683,get4 s2425683 0) p2425683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h52 h58 h60 h64 h90 h94 h95 h96 h120 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2425683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4005,(R u1 Z3 1),(R u1 Z3 1)⟩,Z947,(R Z2140 u58 58),(R u57 Z3013 57)⟩,⟨⟨(R Z298 u69 69),Z4115,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1195,(R Z2274 u124 124),Z3424⟩,⟨Z509,(R u94 (R Z1551 u90 90) 94),Z2488,Z3712⟩,⟨(R u71 Z749 71),Z1868,Z2765,Z3926⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4041,(R u1 Z36 1),(R u1 Z36 1)⟩,Z999,Z2167,(R u64 Z3172 64)⟩,⟨⟨(R u7 Z341 7),(R Z4136 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1250 57),Z2342,Z3500⟩,⟨Z545,(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u52 52) u58 58),Z3786⟩,⟨(R u96 Z801 96),(R u37 Z1910 37),(R Z2803 u120 120),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4060,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1028,Z2219,(R u64 Z3272 64)⟩,⟨⟨(R u65 Z418 65),Z4156,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1341,Z2372,Z3569⟩,⟨Z590,Z1755,Z2627,Z3859⟩,⟨(R u26 Z869 26),(R u101 (R u71 Z1988 71) 101),(R Z2882 u52 52),Z3966⟩⟩,⟨⟨⟨Z161,(R Z4095 u120 120),Z161,Z161⟩,(R u7 Z1135 7),Z2238,Z3333⟩,⟨(R u26 Z459 26),(R u96 Z1437 96),Z2434,Z3644⟩,⟨(R Z647 u69 69),Z1822,Z2700,Z3897⟩,⟨Z909,(R u57 Z2070 57),(R u121 Z2938 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,Z2144,(R u121 Z3037 121)⟩,⟨⟨(R u7 Z316 7),Z4120,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u96 Z1210 96),(R u37 Z2294 37),Z3430⟩,⟨Z520,(R Z1577 u32 32),(R u57 Z2499 57),Z3724⟩,⟨Z769,(R u37 Z1885 37),Z2772,(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1005,Z2172,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u71 Z361 71),Z4141,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1274 121),Z2348,Z3509⟩,⟨(R Z569 u28 28),Z1729,Z2583,Z3820⟩,⟨Z806,(R u101 Z1933 101),Z2830,Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4080,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1054,Z2223,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨Z440,Z4161,Z440,Z440⟩,(R Z1363 u28 28),Z2382,Z3575⟩,⟨Z595,Z1761,Z2643,Z3864⟩,⟨Z877,Z2011,(R u57 Z2923 57),Z3970⟩⟩,⟨⟨⟨Z178,Z4102,Z178,Z178⟩,(R u7 Z1146 7),(R u60 Z2242 60),Z3339⟩,⟨Z473,(R Z1469 u30 30),Z2457,Z3653⟩,⟨(R Z675 u30 30),(R Z1843 u52 52),(R u37 Z2714 37),Z3902⟩,⟨(R Z916 u90 90),(R u121 Z2096 121),(R (R u121 Z2945 121) u125 125),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4013 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,Z2150,(R u121 Z3041 121)⟩,⟨⟨(R u71 Z321 71),Z4128,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 Z1225 96),(R u101 Z2313 101),Z3439⟩,⟨Z526,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u121 Z2523 121),Z3762⟩,⟨Z788,(R u101 Z1891 101),Z2786,Z3937⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4052,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1017,Z2191,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4146,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1280 121),Z2359,Z3524⟩,⟨Z573,Z1735,Z2591,Z3828⟩,⟨(R u65 Z845 65),(R u101 Z1938 101),Z2847,Z3955⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,Z1083,(R u60 Z2229 60),Z3320⟩,⟨(R u26 Z450 26),(R Z1389 u95 95),Z2414,Z3589⟩,⟨Z599,Z1787,Z2676,Z3875⟩,⟨(R u26 Z881 26),Z2050,(R u57 Z2928 57),Z3974⟩⟩,⟨⟨⟨Z184,Z4106,Z184,Z184⟩,(R u71 Z1167 71),Z2253,Z3353⟩,⟨Z484,(R u96 (R u94 Z1528 94) 96),Z2472,Z3661⟩,⟨(R u94 Z697 94),Z1849,(R u101 Z2738 101),Z3914⟩,⟨Z922,(R u121 Z2109 121),(R (R Z2998 u90 90) u124 124),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z995 u28 28) u52 52),Z2161,(R u57 Z3117 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4132,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2335,Z3454⟩,⟨Z538,(R u37 (R u1 Z1678 1) 37),Z2541,Z3780⟩,⟨(R u96 Z796 96),(R u101 Z1899 101),Z2798,Z3941⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,Z2196,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R u1 Z389 1),Z4151,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2368,Z3563⟩,⟨Z577,Z1751,(R Z2615 u52 52),Z3833⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),(R Z2856 u120 120),Z3960⟩⟩,⟨⟨⟨Z155,Z4090,Z155,Z155⟩,(R u94 Z1110 94),Z2234,Z3326⟩,⟨(R u26 Z454 26),(R Z1393 u95 95),Z2424,Z3620⟩,⟨(R Z620 u5 5),Z1814,(R (R Z2694 u120 120) u124 124),Z3883⟩,⟨Z894,(R Z2060 u120 120),(R u121 Z2933 121),Z3979⟩⟩,⟨⟨⟨Z190,(R Z4110 u120 120),Z190,Z190⟩,Z1182,Z2260,Z3386⟩,⟨Z496,(R u96 (R u94 Z1540 94) 96),(R Z2484 u128 128),Z3668⟩,⟨(R u71 Z736 71),Z1857,Z2754,Z3920⟩,⟨Z938,Z2126,(R u60 (R u57 Z3002 57) 60),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4006,(R u1 Z5 1),(R u1 Z5 1)⟩,Z948,(R Z2141 u58 58),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z304 7),Z4116,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1201,(R Z2275 u124 124),Z3425⟩,⟨Z512,Z1564,(R u57 Z2490 57),Z3713⟩,⟨(R Z754 u95 95),Z1869,Z2766,Z3927⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1000,Z2168,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z342 7),Z4138,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1251 57),Z2345,Z3503⟩,⟨Z546,Z1712,(R (R Z2567 u52 52) u58 58),Z3789⟩,⟨Z802,(R u37 Z1911 37),Z2806,Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4061 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,Z2220,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨(R u65 Z424 65),Z4157,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1355,Z2374,Z3570⟩,⟨Z592,Z1756,Z2630,Z3861⟩,⟨(R u26 Z873 26),(R u101 (R u71 Z1997 71) 101),(R u57 Z2920 57),Z3967⟩⟩,⟨⟨⟨Z162,(R Z4096 u120 120),Z162,Z162⟩,(R u7 Z1137 7),(R u60 Z2239 60),Z3335⟩,⟨(R u26 Z460 26),(R (R Z1444 u90 90) u124 124),Z2435,Z3645⟩,⟨(R Z650 u69 69),Z1831,(R u37 Z2703 37),Z3898⟩,⟨(R Z911 u90 90),(R u57 Z2074 57),(R u121 Z2942 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,Z2145,(R u121 Z3038 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4121,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u96 Z1213 96),(R u101 Z2304 101),Z3432⟩,⟨Z522,(R u96 (R u94 Z1643 94) 96),(R u57 Z2503 57),Z3742⟩,⟨Z771,(R u37 (R Z1888 u5 5) 37),Z2773,(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4046 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1008,Z2174,Z3211⟩,⟨⟨(R u71 Z364 71),Z4142,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1276 121),Z2350,Z3512⟩,⟨(R Z570 u28 28),Z1731,Z2588,Z3823⟩,⟨(R u1 Z823 1),(R u101 Z1934 101),Z2832,Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4081,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1056,Z2224,Z3317⟩,⟨⟨(R u26 Z443 26),(R Z4163 u120 120),(R u26 Z443 26),(R u26 Z443 26)⟩,(R Z1364 u28 28),Z2404,Z3577⟩,⟨Z596,Z1763,Z2644,Z3866⟩,⟨(R u26 Z878 26),Z2023,(R u57 Z2925 57),Z3971⟩⟩,⟨⟨⟨Z181,Z4103,Z181,Z181⟩,(R u7 Z1149 7),(R u60 Z2243 60),Z3341⟩,⟨Z477,(R Z1470 u30 30),Z2462,Z3654⟩,⟨(R Z678 u30 30),(R Z1844 u52 52),(R u101 Z2729 101),Z3905⟩,⟨Z917,(R u121 Z2100 121),(R u121 Z2977 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z2152,(R u60 (R (R (R Z3076 u28 28) u52 52) u58 58) 60)⟩,⟨⟨(R u71 Z327 71),Z4129,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1231 u120 120),(R Z2325 u125 125),Z3443⟩,⟨Z529,(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121),Z3763⟩,⟨(R u96 Z790 96),(R u101 Z1892 101),Z2788,Z3938⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4053,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,Z2193,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨(R u71 Z369 71),Z4147,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1282 u90 90),Z2361,Z3530⟩,⟨Z574,Z1737,Z2592,Z3829⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),Z2850,(R Z3956 u120 120)⟩⟩,⟨⟨⟨Z152,Z4086,Z152,Z152⟩,(R Z1097 u30 30),(R u60 Z2231 60),Z3321⟩,⟨Z451,(R Z1390 u95 95),Z2415,Z3591⟩,⟨Z602,Z1788,Z2677,Z3876⟩,⟨(R u26 Z882 26),Z2052,(R (R u57 Z2929 57) u58 58),Z3975⟩⟩,⟨⟨⟨Z185,Z4107,Z185,Z185⟩,(R u71 Z1171 71),Z2254,Z3382⟩,⟨(R Z487 u90 90),(R u96 (R u94 Z1529 94) 96),Z2476,Z3663⟩,⟨(R u7 Z719 7),Z1850,(R u101 Z2742 101),Z3916⟩,⟨Z926,Z2117,Z2999,(R Z3995 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4038,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z996 u28 28) u52 52),Z2164,(R u57 Z3118 57)⟩,⟨⟨Z334,Z4133,Z334,Z334⟩,(R u57 (R u26 Z1244 26) 57),Z2336,Z3455⟩,⟨Z540,(R u101 (R u65 Z1692 65) 101),Z2547,Z3782⟩,⟨Z797,(R u101 Z1901 101),Z2799,Z3943⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4057,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,Z2203,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u1 Z392 1),Z4152,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2369,Z3564⟩,⟨Z579,Z1752,(R Z2616 u52 52),Z3835⟩,⟨Z865,(R u37 (R u7 Z1971 7) 37),Z2863,Z3961⟩⟩,⟨⟨⟨Z157,Z4091,Z157,Z157⟩,(R u94 Z1120 94),(R u60 Z2235 60),Z3327⟩,⟨(R u26 Z456 26),(R u96 Z1425 96),Z2427,Z3632⟩,⟨(R Z621 u5 5),Z1817,(R (R Z2695 u120 120) u124 124),Z3892⟩,⟨Z897,(R Z2061 u120 120),(R u121 Z2934 121),Z3980⟩⟩,⟨⟨⟨Z261,Z4112,Z261,Z261⟩,Z1183,Z2262,Z3388⟩,⟨Z497,(R u96 (R u94 Z1541 94) 96),(R Z2485 u128 128),Z3707⟩,⟨(R u71 Z740 71),Z1865,Z2760,Z3922⟩,⟨Z940,Z2128,(R u60 (R u57 Z3003 57) 60),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4007,(R u1 Z6 1),(R u1 Z6 1)⟩,Z950,(R Z2142 u58 58),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z305 7),Z4118,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1206 u32 32),Z2276,Z3427⟩,⟨Z514,Z1565,(R u57 Z2493 57),Z3716⟩,⟨Z758,Z1870,Z2768,Z3928⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1002,Z2169,(R u94 Z3203 94)⟩,⟨⟨(R u7 Z343 7),Z4139,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1253 57),Z2346,Z3505⟩,⟨Z550,Z1723,Z2573,Z3792⟩,⟨(R u96 Z803 96),(R u37 Z1913 37),Z2807,Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4063,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1046 u5 5),Z2221,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u65 Z427 65),(R Z4158 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1358,Z2377,Z3572⟩,⟨Z593,Z1758,Z2641,Z3862⟩,⟨(R u26 Z875 26),(R u101 (R u71 Z1999 71) 101),(R u57 Z2921 57),Z3968⟩⟩,⟨⟨⟨Z163,Z4099,Z163,Z163⟩,(R u7 Z1139 7),(R u60 Z2240 60),Z3336⟩,⟨Z462,Z1447,(R u64 Z2447 64),Z3651⟩,⟨Z652,(R Z1839 u52 52),(R u37 Z2710 37),Z3900⟩,⟨(R Z912 u90 90),(R u57 Z2080 57),(R u121 Z2943 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,Z964,Z2147,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z319 71),(R Z4124 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u96 Z1219 96),(R u101 Z2307 101),Z3433⟩,⟨Z523,(R u96 (R u94 Z1644 94) 96),(R u121 Z2516 121),Z3753⟩,⟨Z776,(R u101 Z1889 101),Z2774,Z3935⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4048,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1009,Z2175,(R u64 Z3220 64)⟩,⟨⟨(R u71 Z365 71),(R Z4143 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1277 121),Z2356,Z3515⟩,⟨(R Z571 u28 28),Z1732,Z2589,Z3824⟩,⟨(R u65 Z840 65),(R u101 Z1936 101),Z2843,Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4083,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),Z2225,Z3318⟩,⟨⟨(R u26 Z446 26),(R Z4164 u120 120),(R u26 Z446 26),(R u26 Z446 26)⟩,(R Z1365 u28 28),Z2409,Z3578⟩,⟨Z597,Z1765,Z2645,Z3868⟩,⟨(R u26 Z879 26),Z2029,(R u57 Z2926 57),Z3972⟩⟩,⟨⟨⟨Z182,Z4104,Z182,Z182⟩,(R u71 Z1161 71),Z2250,Z3351⟩,⟨Z479,(R Z1472 u30 30),Z2463,Z3656⟩,⟨(R u94 Z688 94),Z1845,(R u101 Z2732 101),Z3906⟩,⟨Z919,(R u121 Z2102 121),(R u121 Z2978 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z992 u28 28) u52 52),Z2154,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z328 71),Z4130,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1235,Z2329,Z3445⟩,⟨Z531,(R u37 (R u1 Z1672 1) 37),(R u121 Z2529 121),Z3775⟩,⟨Z791,(R u101 Z1896 101),Z2796,Z3939⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4054,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,Z2194,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4148,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R u26 Z1309 26) u28 28) u30 30),Z2366,Z3531⟩,⟨Z575,Z1749,Z2593,Z3830⟩,⟨(R u65 Z851 65),(R u101 Z1941 101),(R Z2853 u120 120),Z3958⟩⟩,⟨⟨⟨Z153,Z4088,Z153,Z153⟩,(R Z1098 u30 30),Z2232,Z3322⟩,⟨(R u26 Z452 26),Z1391,Z2418,Z3610⟩,⟨Z605,Z1799,Z2683,Z3877⟩,⟨(R u26 Z884 26),Z2055,(R u121 Z2930 121),(R Z3976 u120 120)⟩⟩,⟨⟨⟨Z187,Z4108,Z187,Z187⟩,(R u71 Z1174 71),Z2256,Z3384⟩,⟨(R Z491 u90 90),(R u96 (R u94 Z1530 94) 96),(R Z2482 u128 128),Z3665⟩,⟨(R u7 Z722 7),Z1853,(R Z2748 u125 125),Z3917⟩,⟨Z932,Z2119,(R u60 (R u57 Z3000 57) 60),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z997,Z2165,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z339 7),Z4134,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 (R u26 Z1245 26) 57),Z2340,Z3456⟩,⟨Z541,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u52 52) u58 58),Z3783⟩,⟨Z799,(R u101 (R Z1904 u69 69) 101),(R Z2800 u120 120),Z3944⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,Z2217,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨(R u1 Z398 1),Z4153,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2370,Z3566⟩,⟨Z581,Z1753,(R Z2618 u52 52),Z3854⟩,⟨(R u26 Z866 26),(R u37 (R u7 Z1973 7) 37),(R u64 Z2867 64),Z3963⟩⟩,⟨⟨⟨Z158,Z4092,Z158,Z158⟩,(R u94 Z1122 94),Z2236,Z3328⟩,⟨(R u26 Z457 26),(R u96 Z1426 96),Z2430,Z3633⟩,⟨(R Z625 u5 5),Z1818,(R (R Z2698 u120 120) u124 124),Z3895⟩,⟨Z903,Z2064,(R u121 Z2936 121),Z3982⟩⟩,⟨⟨⟨Z264,Z4113,Z264,Z264⟩,Z1189,Z2264,Z3390⟩,⟨Z499,(R u96 (R u94 Z1542 94) 96),(R Z2486 u128 128),Z3708⟩,⟨(R u71 Z742 71),Z1866,Z2762,Z3924⟩,⟨Z944,Z2135,(R u57 Z3010 57),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4008,(R u1 Z7 1),(R u1 Z7 1)⟩,Z952,(R Z2143 u58 58),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z306 7),Z4119,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1209,(R u37 Z2285 37),Z3428⟩,⟨Z515,Z1566,(R u57 Z2497 57),Z3718⟩,⟨Z759,(R u37 Z1873 37),Z2771,Z3930⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1003,Z2170,(R u94 Z3204 94)⟩,⟨⟨(R u7 Z344 7),Z4140,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1254 57),Z2347,Z3508⟩,⟨Z555,Z1726,Z2579,Z3810⟩,⟨(R u96 Z804 96),(R u101 Z1932 101),Z2811,Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4064,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1049 u5 5),Z2222,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨(R u65 Z430 65),Z4160,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1361,Z2380,Z3574⟩,⟨Z594,Z1760,Z2642,Z3863⟩,⟨Z876,(R u101 (R u71 Z2000 71) 101),(R u57 Z2922 57),Z3969⟩⟩,⟨⟨⟨Z164,Z4100,Z164,Z164⟩,(R u7 Z1141 7),Z2241,Z3337⟩,⟨Z470,Z1461,(R u64 Z2454 64),Z3652⟩,⟨(R Z673 u30 30),(R Z1842 u52 52),(R u37 Z2712 37),Z3901⟩,⟨(R Z915 u90 90),(R u121 Z2093 121),(R u121 Z2944 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,Z966,Z2148,(R u121 Z3040 121)⟩,⟨⟨(R u71 Z320 71),(R Z4125 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u96 Z1222 96),(R u101 Z2311 101),Z3437⟩,⟨Z525,(R u96 (R u94 Z1646 94) 96),(R u121 Z2519 121),Z3756⟩,⟨(R Z782 u32 32),(R u101 Z1890 101),Z2784,Z3936⟩⟩,⟨⟨⟨Z61,Z4049,Z61,Z61⟩,Z1015,Z2179,Z3237⟩,⟨⟨(R u71 Z366 71),Z4145,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1279 121),Z2358,Z3519⟩,⟨(R Z572 u28 28),Z1734,Z2590,Z3826⟩,⟨(R u65 Z843 65),(R u101 Z1937 101),Z2845,Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4084,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1076,(R u60 Z2226 60),Z3319⟩,⟨⟨Z447,Z4167,Z447,Z447⟩,(R Z1388 u95 95),Z2411,Z3579⟩,⟨Z598,Z1773,Z2646,Z3874⟩,⟨Z880,Z2048,(R u57 Z2927 57),Z3973⟩⟩,⟨⟨⟨Z183,Z4105,Z183,Z183⟩,(R u71 Z1165 71),Z2251,Z3352⟩,⟨Z481,(R (R Z1499 u95 95) u125 125),Z2465,Z3658⟩,⟨(R u94 Z690 94),Z1846,(R u101 Z2736 101),Z3908⟩,⟨Z921,(R u121 Z2106 121),(R u121 Z2980 121),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z994 u28 28) u52 52),Z2156,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z330 71),Z4131,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2330,Z3446⟩,⟨Z535,(R u37 (R u1 Z1677 1) 37),(R u121 Z2532 121),Z3776⟩,⟨(R u96 Z794 96),(R u101 Z1898 101),Z2797,Z3940⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,Z2195,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨Z386,(R Z4149 u120 120),Z386,Z386⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2367,Z3550⟩,⟨Z576,Z1750,Z2594,Z3832⟩,⟨Z859,Z1957,(R Z2855 u120 120),Z3959⟩⟩,⟨⟨⟨Z154,Z4089,Z154,Z154⟩,(R Z1102 u30 30),(R u60 Z2233 60),Z3324⟩,⟨Z453,(R Z1392 u95 95),Z2420,Z3613⟩,⟨Z609,Z1813,Z2689,Z3881⟩,⟨Z891,(R Z2058 u120 120),(R u121 Z2932 121),Z3978⟩⟩,⟨⟨⟨Z189,Z4109,Z189,Z189⟩,(R Z1177 u95 95),Z2258,Z3385⟩,⟨Z493,(R u94 Z1536 94),Z2483,Z3666⟩,⟨(R u71 Z733 71),Z1856,Z2753,Z3919⟩,⟨Z935,Z2121,(R u60 (R u57 Z3001 57) 60),Z3998⟩⟩⟩,⟨⟨⟨⟨Z35,Z4040,Z35,Z35⟩,Z998,Z2166,Z3158⟩,⟨⟨(R u7 Z340 7),Z4135,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1248 57),Z2341,Z3469⟩,⟨Z544,(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u52 52) u58 58),Z3784⟩,⟨(R u96 Z800 96),Z1905,(R Z2802 u120 120),Z3946⟩⟩,⟨⟨⟨Z87,Z4059,Z87,Z87⟩,Z1025,Z2218,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R u65 Z415 65),(R Z4154 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2371,Z3568⟩,⟨Z584,Z1754,(R Z2619 u52 52),Z3858⟩,⟨Z868,(R u37 (R u7 Z1974 7) 37),(R u64 Z2868 64),Z3964⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,Z1125,(R u60 Z2237 60),Z3331⟩,⟨Z458,Z1428,Z2432,Z3641⟩,⟨(R Z646 u69 69),Z1820,(R (R Z2699 u120 120) u124 124),Z3896⟩,⟨Z906,(R u57 Z2067 57),(R u121 Z2937 121),Z3983⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4114,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1194,Z2267,Z3412⟩,⟨Z503,(R u94 Z1546 94),(R Z2487 u128 128),Z3710⟩,⟨(R u71 Z746 71),Z1867,Z2764,Z3925⟩,⟨Z945,(R Z2138 u58 58),(R u57 Z3012 57),Z4004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425683 ok2425683)
