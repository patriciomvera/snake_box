import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11544100904) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 14295916691) (lf 1007723)) (node (node (lf 1695903) (lf 12482895930) (lf 1695903) (lf 1695903)) (lf 11216124826914795094032) (lf 53332555767837) (lf 3244315)) (node (node (lf 7895918115861830975622) (lf 1753200) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8389140509) (lf 15369789603) (lf 3211615)) (node (lf 14966579351) (lf 1026937276495052932) (lf 68727060930637) (lf 1474695))) (node (node (node (lf 9463472261) (lf 138549740404776) (lf 9463472261) (lf 9463472261)) (lf 89464347826477860678565896) (lf 121510599237781) (lf 140754468946140)) (node (node (lf 82814444134824463330082835) (lf 123158187999296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840803) (lf 139103322218653) (lf 3522857)) (node (node (lf 84628054252200188107210760) (lf 16912449648) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115691405495) (lf 1062977070778040516) (lf 3539301)) (node (lf 106113677910173) (lf 745551) (lf 7584210991) (lf 15033171975))) (node (node (node (lf 1122313) (lf 12215287862) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 6510288981) (lf 141303956119745)) (node (node (lf 117108257235091) (lf 15436636262) (lf 117108257235091) (lf 117108257235091)) (lf 1482900) (lf 1008928926708908190) (lf 3522875)) (node (lf 120409073868947) (lf 4362477601) (lf 1044962122311188646) (lf 3506545)) (node (lf 8265006124671624773784) (lf 7315529805) (lf 1007735) (lf 102264782405656))) (node (node (node (lf 112711552966797) (lf 105565330604086) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 6241869851) (lf 3244303)) (node (node (lf 7822230218758660702340) (lf 917583) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 31339772715033) (lf 141302345474265) (lf 3375433)) (node (lf 990879889489084556) (lf 1728707) (lf 136904835915945) (lf 3359103)) (node (lf 1315106069458231300) (lf 1827023) (lf 1728691) (lf 12080873500)))) (node (node (node (node (lf 1597573) (lf 105564391079976) (lf 1597573) (lf 1597573)) (lf 8486322021408760414342) (lf 48933972369477) (lf 16980599003)) (node (node (lf 2214731785) (lf 123157785346106) (lf 2214731785) (lf 2214731785)) (lf 106114751783081) (lf 68725718556749) (lf 3178785)) (node (node (lf 18143619768341) (lf 126458870415456) (lf 18143619768341) (lf 18143619768341)) (lf 1564735) (lf 8634112179769926238370) (lf 3375457)) (node (lf 53328528793625) (lf 1035941177349128326) (lf 139104127639725) (lf 12483354682))) (node (node (node (lf 13221601413) (lf 12886310976) (lf 13221601413) (lf 13221601413)) (lf 1044931881915957384) (lf 972894631594852500) (lf 7986864191)) (node (node (lf 12013756563) (lf 16644571200) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 139103053652125) (lf 3178801)) (node (lf 88520954929289) (lf 106115691372703) (lf 129757943210180) (lf 3506535)) (node (lf 123708011454623) (lf 1695949) (lf 131407344681134) (lf 15436144742))) (node (node (node (lf 22541666230281) (lf 1597620) (lf 22541666230281) (lf 22541666230281)) (lf 130304007577771) (lf 123709622509781) (lf 3227907)) (node (node (lf 86321931657349) (lf 2031811) (lf 86321931657349) (lf 86321931657349)) (lf 93696104730989123407855638) (lf 53332690051153) (lf 3326269)) (node (lf 2214830101) (lf 106115624206496) (lf 62129454243941) (lf 3473779)) (node (lf 1335331) (lf 15906480325) (lf 1007715) (lf 10201194520))) (node (node (node (lf 253969) (lf 13893025846) (lf 253969) (lf 253969)) (lf 12819226795) (lf 16846135515) (lf 3490065)) (node (node (lf 30238247673875) (lf 16912449615) (lf 30238247673875) (lf 30238247673875)) (lf 94905178124557991190806554) (lf 9445746397716005126304) (lf 3490121)) (node (lf 2214846487) (lf 6778626117) (lf 109412288176133265261609002) (lf 3473791)) (node (lf 30239724216359) (lf 7583965261) (lf 7986798647) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 13892911144) (lf 1597587) (lf 1597587)) (lf 26940786663433) (lf 51133264076821) (lf 1135045110511911098)) (node (node (lf 5436088337) (lf 16644522042) (lf 5436088337) (lf 5436088337)) (lf 106114751733905) (lf 123709890977949) (lf 3227943)) (node (node (lf 31338296188949) (lf 126459138850916) (lf 31338296188949) (lf 31338296188949)) (lf 4362592303) (lf 59930162274341) (lf 3490145)) (node (lf 53328528777241) (lf 12101532535098593296452) (lf 139104127393965) (lf 1105987))) (node (node (node (lf 73735) (lf 14228488276) (lf 73735) (lf 73735)) (lf 1400875) (lf 122610110881943) (lf 1720442135784570942)) (node (node (lf 46730922074131) (lf 14227767363) (lf 46730922074131) (lf 46730922074131)) (lf 12282388627) (lf 9298167940976811278492) (lf 3424567)) (node (lf 972861642219094152) (lf 864796144030826654) (lf 108203214782563847118798886) (lf 3211631)) (node (lf 106113677893777) (lf 1794255) (lf 62129856913457) (lf 2031751))) (node (node (node (lf 84122371432581) (lf 1753268) (lf 84122371432581) (lf 84122371432581)) (lf 1062946280693907596) (lf 136903762043033) (lf 3293443)) (node (node (lf 117108257235077) (lf 14228774996) (lf 117108257235077) (lf 117108257235077)) (lf 855784546461073558) (lf 53332555735073) (lf 3440961)) (node (lf 88521223397517) (lf 140750441808032) (lf 62129454243881) (lf 3219847)) (node (lf 6644129827) (lf 15906480269) (lf 811059) (lf 123155503644696))) (node (node (node (lf 9961593105864873607174) (lf 125356540198966) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 14967070875) (lf 3227927)) (node (node (lf 100615582834835) (lf 125358553464916) (lf 100615582834835) (lf 100615582834835)) (lf 1126004372998078634) (lf 6913040483) (lf 3260747)) (node (lf 86441664369572614550798358) (lf 55531042086981) (lf 16040943843) (lf 10201653272)) (node (lf 56628540203047) (lf 7583965201) (lf 17181909208) (lf 116558702215196)))) (node (node (node (node (lf 2483101701) (lf 125355600674856) (lf 2483101701) (lf 2483101701)) (lf 89462576903014139050622984) (lf 12544182333624451366932) (lf 139105067180253)) (node (node (lf 10805715081) (lf 12885549120) (lf 10805715081) (lf 10805715081)) (lf 1466419) (lf 139103322218709) (lf 3408169)) (node (node (lf 84626873552489231146975240) (lf 15435956326) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 4228341807) (lf 13134568224772871192612) (lf 3391845)) (node (lf 53328528744465) (lf 12101532535098593296392) (lf 1957999) (lf 14227767303))) (node (node (node (lf 1122439) (lf 15436447846) (lf 1122439) (lf 1122439)) (lf 96218878664867) (lf 972895731106496662) (lf 14093861976347205419070)) (node (node (lf 46731190509573) (lf 15033172035) (lf 46731190509573) (lf 46731190509573)) (lf 1482930) (lf 6510338079) (lf 3211577)) (node (lf 10404369013426366930962) (lf 4362592305) (lf 128108608413863) (lf 3408241)) (node (lf 123705863905425) (lf 1925339) (lf 13577312605488510992432) (lf 92369177608216))) (node (node (node (lf 756683911430455428) (lf 1474672) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228259887) (lf 136904298930329) (lf 3514795)) (node (node (lf 117110136348821) (lf 15034081376) (lf 117110136348821) (lf 117110136348821)) (lf 104465886920854) (lf 12986944728738332016672) (lf 3547567)) (node (lf 88521223348365) (lf 680003) (lf 7047258153) (lf 3441021)) (node (lf 1017911383730471075) (lf 778319) (lf 2056403) (lf 16644243480))) (node (node (node (lf 1695889) (lf 138550679928886) (lf 1695889) (lf 1695889)) (lf 35737416572945) (lf 68725987057755) (lf 3473689)) (node (node (lf 118209782161559) (lf 138552693194836) (lf 118209782161559) (lf 118209782161559)) (lf 9224227823600260169882) (lf 6913024035) (lf 3424597)) (node (lf 10671579287) (lf 125908377182341) (lf 62129722712165) (lf 11275395112)) (node (lf 100616656707747) (lf 6107603027) (lf 1024123) (lf 126454307012636))))) (node (node (node (node (node (lf 1106053) (lf 12080971816) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 14698602707) (lf 1007707)) (node (node (lf 1695919) (lf 13893058618) (lf 1695919) (lf 1695919)) (lf 11216124835161333678096) (lf 68725987057741) (lf 3277083)) (node (node (lf 7896026202252887867526) (lf 2031830) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 173727132631068) (lf 15772475619) (lf 3277151)) (node (lf 14966841503) (lf 1630279) (lf 68726792429645) (lf 12214255623))) (node (node (node (lf 10000343173) (lf 1474732) (lf 10000343173) (lf 10000343173)) (lf 128104984289447) (lf 121510330671253) (lf 139105000063196)) (node (node (lf 10134659219) (lf 125357211287616) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 139103053717709) (lf 3195179)) (node (node (lf 84628054252200188107194376) (lf 16913465468) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115691405487) (lf 129757943210210) (lf 3359079)) (node (lf 123705863954589) (lf 876623) (lf 7449960551) (lf 15033491552))) (node (node (node (lf 22541666164741) (lf 12483723322) (lf 22541666164741) (lf 22541666164741)) (lf 129205167022243) (lf 53332287332377) (lf 141304157438144)) (node (node (lf 99516339626131) (lf 917571) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 1008928926440472734) (lf 3195197)) (node (lf 981871590655615122) (lf 35737953509409) (lf 1071984270166769830) (lf 3539313)) (node (lf 8265006124671624773776) (lf 6241755205) (lf 974947) (lf 105563317338136))) (node (node (node (lf 918820095555379332) (lf 12214362166) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819243183) (lf 6376087579) (lf 3260687)) (node (node (lf 7822230220957683957892) (lf 1695856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953443865) (lf 123709890961569) (lf 3408201)) (node (lf 990878240020267148) (lf 1859779) (lf 136904835899561) (lf 3383707)) (node (lf 1368103) (lf 1958095) (lf 137454121795762) (lf 100066027552796)))) (node (node (node (node (lf 1204359) (lf 11274838056) (lf 1204359) (lf 1204359)) (lf 8486322024707362447494) (lf 51132995624981) (lf 16980598971)) (node (node (lf 3288473609) (lf 125356808634426) (lf 3288473609) (lf 3288473609)) (lf 106114751766697) (lf 68725718556701) (lf 3227941)) (node (node (lf 18143619768329) (lf 15033303136) (lf 18143619768329) (lf 18143619768329)) (lf 35738356244535) (lf 1876069) (lf 3408225)) (node (lf 53330676293663) (lf 4765294601) (lf 139104127590605) (lf 12885426183))) (node (node (node (lf 13221666949) (lf 1409091) (lf 13221666949) (lf 13221666949)) (lf 127554691580040) (lf 990910679573102740) (lf 7986733119)) (node (node (lf 14161240211) (lf 138551351017536) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 9298167940976811344076) (lf 3309873)) (node (lf 88520954912905) (lf 105015911309487) (lf 1892455) (lf 3539303)) (node (lf 88521223381137) (lf 1679555) (lf 131407076245678) (lf 917511))) (node (node (node (lf 1677860873) (lf 1474639) (lf 1677860873) (lf 1677860873)) (lf 130303739125901) (lf 136903762043093) (lf 3252619)) (node (node (lf 99516339658901) (lf 16912449603) (lf 99516339658901) (lf 99516339658901)) (lf 93696104703966975552176150) (lf 53332690051105) (lf 3350935)) (node (lf 51129237020685) (lf 140750441922736) (lf 7047274597) (lf 3252619)) (node (lf 2617548835) (lf 13758931085) (lf 1007699) (lf 13892780056))) (node (node (node (lf 647185) (lf 116560447045686) (lf 647185) (lf 647185)) (lf 12819226791) (lf 14832853147) (lf 3490067)) (node (node (lf 30238650343447) (lf 16913129596) (lf 30238650343447) (lf 30238650343447)) (lf 105015911276715) (lf 9445746397715736690848) (lf 3539273)) (node (lf 4228128799) (lf 6778691653) (lf 16040960235) (lf 3506559)) (node (lf 56628003282983) (lf 62128917192781) (lf 141303956185305) (lf 13087506460)))) (node (node (node (node (lf 1597603) (lf 116559507521576) (lf 1597603) (lf 1597603)) (lf 57727649128487) (lf 51132995510293) (lf 2072701)) (node (node (lf 5436219409) (lf 138550948364346) (lf 5436219409) (lf 5436219409)) (lf 797232803100295312) (lf 139103053766869) (lf 3309863)) (node (node (lf 31337759285257) (lf 15301738596) (lf 31337759285257) (lf 31337759285257)) (lf 4362592287) (lf 13134568226422340206660) (lf 3514795)) (node (lf 35736342732817) (lf 12101460473105837752328) (lf 1135037413930598572) (lf 1597575))) (node (node (node (lf 188423) (lf 1753260) (lf 188423) (lf 188423)) (lf 58827831861283) (lf 119311441649815) (lf 1720442135784439870)) (node (node (lf 46731190509587) (lf 14228676692) (lf 46731190509587) (lf 46731190509587)) (lf 12550824099) (lf 9298167940976408625308) (lf 3473719)) (node (lf 972865490711134344) (lf 860289795624386718) (lf 108203214755541699262988326) (lf 3285391)) (node (lf 123705863938193) (lf 1925327) (lf 62129856716849) (lf 16912449543))) (node (node (node (lf 92918464454789) (lf 15033860192) (lf 92918464454789) (lf 92918464454789)) (lf 129753983303820) (lf 136904298930389) (lf 3326211)) (node (node (lf 117110136316053) (lf 1753167) (lf 117110136316053) (lf 117110136316053)) (lf 104465887019174) (lf 12986944728738600517712) (lf 3473729)) (node (lf 121506840682651) (lf 1597507) (lf 7047274537) (lf 3375485)) (node (lf 11476983971) (lf 1695823) (lf 679987) (lf 125354526933016))) (node (node (node (lf 1187975) (lf 126456051843126) (lf 1187975) (lf 1187975)) (lf 35737416622121) (lf 9224371956933029675162) (lf 3375385)) (node (node (lf 118207768879251) (lf 126458065109076) (lf 118207768879251) (lf 118207768879251)) (lf 1126004372998078618) (lf 7181475939) (lf 3342667)) (node (lf 10805829783) (lf 55531042021381) (lf 16040943787) (lf 10469212167)) (node (lf 88858040197222780681601030) (lf 62128917192721) (lf 16712007896) (lf 14362574876)))) (node (node (node (node (lf 4630585349) (lf 126455112319016) (lf 4630585349) (lf 4630585349)) (lf 89464347826477860678582308) (lf 12544200348022960848916) (lf 141304224653533)) (node (node (lf 11879456905) (lf 13893107776) (lf 11879456905) (lf 11879456905)) (lf 3959873587) (lf 123709890928797) (lf 3424553)) (node (node (lf 84628054144109948558278664) (lf 16644882534) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 4228341791) (lf 13134568226422339960868) (lf 3424613)) (node (lf 53330676293657) (lf 12101532535098593280008) (lf 7584211051) (lf 14228185172))) (node (node (node (lf 1237127) (lf 1409136) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 999917878962077846) (lf 141304224751841)) (node (node (lf 10182728842672787832836) (lf 15033983072) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12148162708) (lf 12913153249393756454942) (lf 3359035)) (node (lf 102815008792731) (lf 4362592289) (lf 127008828350631) (lf 3441009)) (node (lf 123708011454617) (lf 1053962173398220994) (lf 13577312605488510795824) (lf 11543969816))) (node (node (node (lf 95118293082253) (lf 2031796) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 1008925627905638552) (lf 3547567)) (node (node (lf 117110136283269) (lf 15301640271) (lf 117110136283269) (lf 117110136283269)) (lf 855784546461073558) (lf 12986944727638820388896) (lf 3211591)) (node (lf 121506840682645) (lf 811075) (lf 7584161833) (lf 3473789)) (node (lf 55528088969251) (lf 909391) (lf 2056371) (lf 138548666662936))) (node (node (node (lf 1302663) (lf 105565599039546) (lf 1302663) (lf 1302663)) (lf 62126769446953) (lf 68725718605909) (lf 3490073)) (node (node (lf 118209782145171) (lf 15034138720) (lf 118209782145171) (lf 118209782145171)) (lf 4362559517) (lf 7181459491) (lf 3473749)) (node (lf 12819095707) (lf 1026937276964839618) (lf 68727060930667) (lf 1409031)) (node (lf 127004935774371) (lf 5704933395) (lf 8389615723) (lf 10469900316))))) (node (node (node (node (node (lf 1204357) (lf 100066832859176) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 14430134419) (lf 1007675)) (node (node (lf 927837191354318982) (lf 116560715481146) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318524526761) (lf 53332555702301) (lf 3326235)) (node (node (lf 7896026205551422750854) (lf 16913186940) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 173731159162908) (lf 15504007331) (lf 3318163)) (node (lf 1318945) (lf 12027736546106338197510) (lf 139104127639781) (lf 12214919222))) (node (node (node (lf 13221568645) (lf 12215222326) (lf 13221568645) (lf 13221568645)) (lf 96768366002312) (lf 990910679573217476) (lf 140754468831452)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 121510330736797) (lf 3260715)) (node (lf 88520954929301) (lf 106115691405471) (lf 127558718603460) (lf 3424615)) (node (lf 106113677910169) (lf 745539) (lf 7449927727) (lf 15301640199))) (node (node (node (lf 1677795333) (lf 12886376512) (lf 1677795333) (lf 1677795333)) (lf 1053937981860438178) (lf 5973385241) (lf 141303889002688)) (node (node (lf 117108525670547) (lf 1597552) (lf 117108525670547) (lf 117108525670547)) (lf 93694038668630720082395158) (lf 1843297) (lf 3244349)) (node (lf 981886983952621714) (lf 11806208975238511067168) (lf 1071983720075411622) (lf 3359091)) (node (lf 8265006124671624741008) (lf 15906513101) (lf 974931) (lf 10201096216))) (node (node (node (lf 918828891648401540) (lf 13087719478) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 14967087323) (lf 3293455)) (node (node (lf 1237015) (lf 2031695) (lf 1237015) (lf 1237015)) (lf 1405158271937331240) (lf 8302034753247350751392) (lf 3424585)) (node (lf 990879889489035404) (lf 1613893) (lf 128108541542568) (lf 3408255)) (node (lf 30239321546787) (lf 1712209) (lf 974951) (lf 102265050841116)))) (node (node (node (node (lf 1335431) (lf 13087604776) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 46734814781461) (lf 16846250171)) (node (node (lf 5435957257) (lf 126456320278586) (lf 5435957257) (lf 5435957257)) (lf 97318390276241) (lf 123709890978005) (lf 3309861)) (node (node (lf 48930482233367) (lf 16644833376) (lf 48930482233367) (lf 48930482233367)) (lf 4362592315) (lf 55531981545509) (lf 3440993)) (node (lf 18143888220177) (lf 5436383241) (lf 139104127590573) (lf 12886007872))) (node (node (node (lf 882786900221427845) (lf 1597612) (lf 882786900221427845) (lf 882786900221427845)) (lf 1044931881915957384) (lf 119311441748167) (lf 7449862207)) (node (node (lf 7748434236364146507923) (lf 1695811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 8265136760400524181660) (lf 3359031)) (node (lf 7969714099905612644488) (lf 105015911309471) (lf 61029808365639) (lf 3359083)) (node (lf 106113677893785) (lf 1794253) (lf 62129856946257) (lf 1106032))) (node (node (node (lf 2751602697) (lf 1695924) (lf 2751602697) (lf 2751602697)) (lf 96768634470540) (lf 119311441764505) (lf 3260675)) (node (node (lf 117108525703317) (lf 16913031292) (lf 117108525703317) (lf 117108525703317)) (lf 93696104730989123407757334) (lf 53332690018337) (lf 3375425)) (node (lf 6241361941) (lf 140750441922720) (lf 57731273498665) (lf 3449251)) (node (lf 2885984291) (lf 15906611405) (lf 1007667) (lf 116558433779736))) (node (node (node (lf 647199) (lf 14362787894) (lf 647199) (lf 647199)) (lf 16040452263) (lf 14967070931) (lf 3277077)) (node (node (lf 10256524826167014998022) (lf 14363033684) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 105015911211163) (lf 9445746396616225063072) (lf 3195211)) (node (lf 6375612447) (lf 5704818693) (lf 15906726115) (lf 3539327)) (node (lf 56628540153895) (lf 7584096337) (lf 140754200363224) (lf 10469629980)))) (node (node (node (node (lf 873787397950718084) (lf 14362673192) (lf 873787397950718084) (lf 873787397950718084)) (lf 31339370061861) (lf 12544200349672429731908) (lf 1711436586065690716)) (node (node (lf 82209907429036952849055752) (lf 12885450816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 864788446912544912) (lf 139103053766813) (lf 3326247)) (node (node (lf 31338296188937) (lf 16644866148) (lf 31338296188937) (lf 31338296188937)) (lf 34638576148527) (lf 13134568226422340206628) (lf 3539297)) (node (lf 53330676293661) (lf 12101532530699875680264) (lf 1067481769849749676) (lf 1695751))) (node (node (node (lf 319495) (lf 15033794656) (lf 319495) (lf 319495)) (lf 1342104577880973346) (lf 999917878962176198) (lf 1720442135247568958)) (node (node (lf 46731190542357) (lf 1753155) (lf 46731190542357) (lf 46731190542357)) (lf 12550824083) (lf 1826911) (lf 3506487)) (node (lf 972865490711117960) (lf 1581121) (lf 108203214782563847118569510) (lf 3309935)) (node (lf 123708011454621) (lf 1794243) (lf 62129722499121) (lf 16912539772))) (node (node (node (lf 92919001325701) (lf 15302295652) (lf 92919001325701) (lf 92919001325701)) (lf 129754184654988) (lf 123709622493337) (lf 3350935)) (node (node (lf 99516339626117) (lf 1753295) (lf 99516339626117) (lf 99516339626117)) (lf 104465887019158) (lf 12986944728738600517664) (lf 3506497)) (node (lf 121506572230805) (lf 565315) (lf 7584161893) (lf 3391869)) (node (lf 15235080355) (lf 663631) (lf 13651140118577370775602) (lf 126454038577176))) (node (node (node (lf 1302673) (lf 12214730806) (lf 1302673) (lf 1302673)) (lf 62125695688745) (lf 1810525) (lf 3408153)) (node (node (lf 100615985504407) (lf 14227996756) (lf 100615985504407) (lf 100615985504407)) (lf 1126004372998013082) (lf 6778806307) (lf 3375445)) (node (lf 12819112095) (lf 125908377247941) (lf 9224444023324234498218) (lf 10470088732)) (node (lf 88859811120685952352403462) (lf 114912791199888) (lf 140754200363224) (lf 123155772080156)))) (node (node (node (node (lf 2483200005) (lf 11275206696) (lf 2483200005) (lf 2483200005)) (lf 89464347826474012186542088) (lf 12544200349672429617172) (lf 1153060609606910172)) (node (node (lf 11879587985) (lf 116561118134336) (lf 11879587985) (lf 11879587985)) (lf 3691405347) (lf 139103322218701) (lf 3457321)) (node (node (lf 84628054252200188107210772) (lf 138553901154406) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4228309039) (lf 128108474425541) (lf 3457381)) (node (lf 53330676293649) (lf 647245) (lf 7584211047) (lf 1753095))) (node (node (node (lf 1368199) (lf 2031788) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 999917328870719638) (lf 141304224751809)) (node (node (lf 86321931657363) (lf 15301640259) (lf 86321931657363) (lf 86321931657363)) (lf 12148162708) (lf 123710025195735) (lf 3391803)) (node (lf 102814874558611) (lf 35738356228145) (lf 1071984270166999238) (lf 3457393)) (node (lf 123708011454609) (lf 1679437) (lf 13577312605488242360368) (lf 12080840728))) (node (node (node (lf 112711552868493) (lf 16912908412) (lf 112711552868493) (lf 112711552868493)) (lf 7449468971) (lf 1117015867454554264) (lf 3162383)) (node (node (lf 6641530511650192507012) (lf 15302516836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953558569) (lf 141302345490653) (lf 3227975)) (node (lf 720662262378037388) (lf 1614019) (lf 136904835916005) (lf 3506557)) (node (lf 55528088969221) (lf 1712335) (lf 1859795) (lf 92369446043676))) (node (node (node (lf 1433735) (lf 12482797626) (lf 1433735) (lf 1433735)) (lf 62125695639569) (lf 53332555767885) (lf 3522841)) (node (node (lf 118209782210711) (lf 15302574180) (lf 118209782210711) (lf 118209782210711)) (lf 8389140539) (lf 15504023779) (lf 3490133)) (node (lf 14966579355) (lf 954875284410613892) (lf 68727060930661) (lf 1409159)) (node (lf 100617059377319) (lf 14430150867) (lf 8389615707) (lf 16644276252))))) (node (node (node (node (node (lf 1335429) (lf 102265856147496) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 1744981) (lf 16980599019)) (node (node (lf 1187857) (lf 14362820666) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 68725987057693) (lf 3440927)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 173731159212060) (lf 15772442787) (lf 3342687)) (node (lf 35736342749209) (lf 963883583311200390) (lf 130307900350637) (lf 12482723847))) (node (node (node (lf 10000375941) (lf 12483657786) (lf 10000375941) (lf 10000375941)) (lf 127555161366694) (lf 990910679573217428) (lf 8255299679)) (node (node (lf 10403111059) (lf 12885819456) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 139103053717661) (lf 3309867)) (node (lf 119307280507029) (lf 106115691372719) (lf 129757741859012) (lf 3457383)) (node (lf 123705863954585) (lf 12175328519692063703106) (lf 110620845065368920025317422) (lf 15301927012))) (node (node (node (lf 2751537157) (lf 1474627) (lf 2751537157) (lf 2751537157)) (lf 1053944579064430763) (lf 6510288921) (lf 3195139)) (node (node (lf 117110136283283) (lf 2031683) (lf 117110136283283) (lf 117110136283283)) (lf 93696104730989123407855654) (lf 53332690051161) (lf 3277117)) (node (lf 1286173) (lf 141300197630113) (lf 1908841) (lf 3391859)) (node (lf 8265006124671490523280) (lf 14832738501) (lf 974899) (lf 13087473688))) (node (node (node (lf 139271) (lf 12214460470) (lf 139271) (lf 139271)) (lf 11745452199) (lf 14832853203) (lf 3326223)) (node (node (lf 17044108140563) (lf 2031823) (lf 17044108140563) (lf 17044108140563)) (lf 1531963) (lf 9445746397716005191840) (lf 3457353)) (node (lf 1302559) (lf 5704884293) (lf 7449960491) (lf 3441023)) (node (lf 56627600613411) (lf 6510223437) (lf 974903) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 11274936360) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 51133264076869) (lf 16846119099)) (node (node (lf 3288604689) (lf 12483166266) (lf 3288604689) (lf 3288604689)) (lf 106114751766673) (lf 139103322218715) (lf 3211559)) (node (node (lf 18143619751945) (lf 138553498501216) (lf 18143619751945) (lf 18143619751945)) (lf 4362592311) (lf 59930430971941) (lf 3473761)) (node (lf 35736342732825) (lf 5973352457) (lf 130307497500845) (lf 1597447))) (node (node (node (lf 1105927) (lf 1695916) (lf 1105927) (lf 1105927)) (lf 127555161366664) (lf 119311441748119) (lf 1720442135784570974)) (node (node (lf 1220629) (lf 1695939) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 9298167940976811344028) (lf 3408183)) (node (lf 972865490711134356) (lf 864796144299262110) (lf 108203214782563847118798918) (lf 3391851)) (node (lf 123705863938201) (lf 1925325) (lf 62129856946225) (lf 2031623))) (node (node (node (lf 2751668233) (lf 14228553812) (lf 2751668233) (lf 2751668233)) (lf 129754184655018) (lf 136904298930391) (lf 3285391)) (node (node (lf 99516071190661) (lf 14227767375) (lf 99516071190661) (lf 99516071190661)) (lf 93696104730988573316399126) (lf 53332689952801) (lf 3408193)) (node (lf 88521223397525) (lf 1153027620231053472) (lf 7584161895) (lf 3187075)) (node (lf 3422871587) (lf 14832738445) (lf 811091) (lf 14362542104))) (node (node (node (lf 647215) (lf 123157516910646) (lf 647215) (lf 647215)) (lf 16040583343) (lf 16846151899) (lf 3211543)) (node (node (lf 10256632915856606773254) (lf 123159530176596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 855786745484361882) (lf 1859683) (lf 3244363)) (node (lf 6375596055) (lf 6778560517) (lf 15906726059) (lf 10200743943)) (node (lf 56628540137507) (lf 6510223377) (lf 17181909224) (lf 13892812828)))) (node (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 12544200349672429731860) (lf 141304224768221)) (node (node (lf 10805715085) (lf 13087801408) (lf 10805715085) (lf 10805715085)) (lf 864788446912512144) (lf 123709890928845) (lf 3375401)) (node (node (lf 48930482233353) (lf 138553766936676) (lf 48930482233353) (lf 48930482233353)) (lf 4228341815) (lf 13134550210374361710628) (lf 3375461)) (node (lf 35736342700049) (lf 12101532535097922191368) (lf 1135037413527748780) (lf 1695879))) (node (node (node (lf 581639) (lf 15302230116) (lf 581639) (lf 581639)) (lf 1342130966160039970) (lf 999917878962176150) (lf 1720439936224313406)) (node (node (lf 46730922074117) (lf 1753283) (lf 46730922074117) (lf 46730922074117)) (lf 6863008549520194945170) (lf 6510338139) (lf 3522871)) (node (lf 10404368998033204142098) (lf 4362592313) (lf 128108608643271) (lf 3375473)) (node (lf 106113677861009) (lf 1925315) (lf 13577312605488510992464) (lf 85772107743256))) (node (node (node (lf 684626317392527492) (lf 15436513382) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288719399) (lf 136903762026649) (lf 3482023)) (node (node (lf 117108525670533) (lf 15033172047) (lf 117108525670533) (lf 117108525670533)) (lf 100617260679318) (lf 12986944728738600452128) (lf 3522881)) (node (lf 121506572230797) (lf 581699) (lf 62129454227497) (lf 3416479)) (node (lf 15235113123) (lf 647239) (lf 2056419) (lf 10201464856))) (node (node (node (lf 1433745) (lf 16644489270) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 53332555817045) (lf 3424537)) (node (node (lf 118208171548823) (lf 16644735060) (lf 118208171548823) (lf 118208171548823)) (lf 1126002723126591642) (lf 7181492323) (lf 3391829)) (node (lf 14966595743) (lf 117111747289221) (lf 1941613) (lf 11274616839)) (node (lf 96218610196643) (lf 1728595) (lf 2056315) (lf 125354795368476)))) (node (node (node (node (lf 4630814725) (lf 16644374568) (lf 4630814725) (lf 4630814725)) (lf 89464347826477860678582280) (lf 121510599237829) (lf 140754468946156)) (node (node (lf 1812111379) (lf 14362869824) (lf 1812111379) (lf 1812111379)) (lf 3691405331) (lf 123709890863261) (lf 3506473)) (node (node (lf 84628054252196339615170568) (lf 2031728) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 4228309023) (lf 130307766132933) (lf 3506533)) (node (lf 87046200935750735069642768) (lf 876621) (lf 62129856897071) (lf 1753223))) (node (node (node (lf 1630343) (lf 16912842876) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 1777753) (lf 141304224555201)) (node (node (lf 99516071190675) (lf 15302418532) (lf 99516071190675) (lf 99516071190675)) (lf 12148162708) (lf 123710025162911) (lf 3506491)) (node (lf 120409073885339) (lf 4362543153) (lf 1071984270166999206) (lf 3482023)) (node (lf 8264866511433774596240) (lf 5436448837) (lf 13577312604388730732592) (lf 100065759117336))) (node (node (node (lf 95118293049477) (lf 102266795671606) (lf 95118293049477) (lf 95118293049477)) (lf 7449468967) (lf 6376104027) (lf 3211535)) (node (node (lf 7822122132367603810436) (lf 15436734566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737953558553) (lf 141302345490593) (lf 3342663)) (node (lf 990879889489084564) (lf 1630403) (lf 128108608659625) (lf 3539325)) (node (lf 1315073083908046852) (lf 1695943) (lf 1859763) (lf 11544002588))) (node (node (node (lf 1433759) (lf 13087752250) (lf 1433759) (lf 1433759)) (lf 62126769446929) (lf 68725987057749) (lf 3195163)) (node (node (lf 6715326495144419672198) (lf 15436791910) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8389091357) (lf 15772459235) (lf 3539285)) (node (lf 12819095703) (lf 1026932878448541828) (lf 62129722662989) (lf 1474567)) (node (lf 127005875314855) (lf 14698586323) (lf 8389615675) (lf 138548935098396))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16601c805880af00e402b43f587ba0fd2082c03b020903fe01d80fe928b099c4a2420b807a082a103c03d040d081601e8204841b00f410644c187c213021bdc35d06f50dfe1ae837e87030d741c045a987c616a22d5c3e30b5514261b1850889870f84261438786be0e1a104c03d04110e261af8388820700ec0814a578072295a4f3c15513cd18de1f0863692bf00ec4af49838b3a13c42984701887a235217ac2f500e10e9e1d389830e01191e323800095130dac1cb46c18b6e16fc2cd827d13091a5636c86c08cab0e9c32a86948d771d8c35d49b5813a26d23a2c7630e892a1e11e82f08e6318341784649826e000432486808ddb0e9c2d386ed0ea21cc2176c2ed04992a163178a83896a10d2540c0fd05a929fe07c843a94d3220c5344a7d855a1d3e306823f05e11a261b58512881b103420a465d80e219743a786888cc701dc03a833285eb1ccc33142ef85ea176c177446988d211ac179440d8b9e103428b4a7b81e610da53cc3e307be150a53bc46708ca10d2193c329064e021253ac03d007e150a539c291136129c62e5841494df171420b4a6d87da16fa259c4fd0a7912be25983ad095d29ae072843694d31e240424a6781ca12d421b4a65847a0932531c23d03b129863ac861494bf17e43194a5d8a0a178a52dc4390876100c2604a5985160d2a52bc099004604ac02b4a55889e10da379c6f3074d294e15382be94a3124c2394a4f87de0e624d9c2d705aa09ac4d94a4d8c1a27a2525c5e1057d29262ee8544948f1c3426d4a45804a015a521c47f082d29062e58416947f03ac074893494330dac50c4a3d8ba6105a51dc6411473113c2f84a37851e0a1c04241b3836601c238ec71d0a2528d60c884da937b185438ec9bd0e3928162238a228cfb111c50246778e9a19da32dc65b0cf9197e32f8070946713c42974a3181a60aea34ec06104a5195e32b869c945f07fc1694a2d8c7a17ba515c5db05711a6e3a6869a945302d4502467b92f6136a32cc1e30cf6087c32c869e926f08841a289370d35289e1f6819b07360d14512c9370dc9288e1f684da944303ec16b46ef8dde0e9a50fc9771411287634e873f0cf1286e38c8698943313c42894a178bb2285607c843894270dac2aa851a9423110c0cd811c941f11442f94a0d89022822505c5170b9e1062504c44106d61072503c4510be128160c88a0094071114500c04f024527fe22c85f093fb18f431249fb861209c41a446f183f20b4a327c3a70c9e1bc24fcc06104a90c560f48315058d27de389867a925f175c27f892f0c3927d649b867693c713f42af85228373278c0dc49f3854a0b5a0dcc22b0a4614941e4802506f9069e0d381b893e3156c1f6839893df03e416b49ed8bd207b4163434f80ee0a3c199834e93d700cc01a82ca93d30ab419082f293cf02944f2c46b0285278e1bc852493c312f420184349253034421441c784fe0fcc2df41c18bce0c3c2ce85511251022e0e08075038d02260458089068918de0be8471098118d631b85c10c69277e2e385cd0c6527763ac86f98e9a1be24edc5e7062e0b224ecc3f7086d274e4e9808502760cb417949d38476274a4ebc59d0b6d275637683a693a70cac17849d1854a0aea4e7c23d05ed273606689cb894e0ff421346558caa1bca192c3230649271617982f702ea27124e4c28501090b4619582d0931311fc26d472393121c8a4e3c32105a9271613480849387163429149c189fa14924dfc3c9078e187217cc60f05f126f639f875a93770a2c11741f783ee08924dcc1bb08b204ca192c325010926de38e873f0df526d613189b382ea02124d8c289010926be39c87198eae1c624d6c2a9057119fe3a8867e92ef136c37bc9770ded26ae15580bf057526a641d828b114d269e1458224934b163430f46a38ea21a8a4d1c58d057226862ed8622933f0a9c15c48b3916600524cec63d0be9266e3cd88d101091c6e3a6871a90ff21fc3c480148d4b1ccc3524999908a217431e885a932f15742f649958c5e264e3b087089323149c1e38624931f177c292498d92721a5a4c5c44b0be126263b18736930f0c5c31946ad8d5a1d8c339498580e20e9c32f89838ea21bb2080c2d305ae05fc080498186ca10a24bfc49b084d25f62ae85ee92f71b54388c7130e2125e622b85f28eab1d544bbc7570e1525d61fe843892e7250439c49718ec21cda4b7c2ab018e0aea392c74d0e491ade32d86b692db12040ca84d492d7151c2f947618ec61d824b4c2e30689259e06d82c092cb1c943a6876692c70a9416a49618c16178a4afc179014e03fa4aec4b50c5d256e3b386b18e9a1ac24acc44b0be5255e1ff85e292ab15dc30f495387fa10d20dcc1b901091d163a285d492a3036415f494f8bd214c42e882ca929b11d430a494b80b609524a4c6df0ccf01c432a8666928f016c042494583a608324a1c1a9037a021237ec6590df925063ab8754927f115c2f8493d8e2e24ee3b1872292731d8c35649378e9a1b4249ac00100e2191c3a8865e8c970004324c64b0c9124ce39f871c8daf196c36b49318eae1bda497c48f093a0eea496c0af057d1aa600083a70c921d2c37741b38cba1d3c35441a38366068c042492b911622141b58414876f0edc00a492983da0b74493c5310ba20b1a0f8c1f10b3e14c2242c3eb090a136a492c2df0f79) (q (ReplayFast.packedGroup 6 0xfac4c24ad1887610dc01f8403080a004c1b04a899202244c21d8383009e15645444aa78c761e8c42988fb086e10144d6836094bb23bc47a88ed033609ec1a286cd0da2013c22387610dca18cc4f884b5070610ea380c9d50c4218942eb85d90bee181c30485770b2216343808a9d14ba17c2380c30b07c20f741ef88e309d209ec46c819b068a1b3449c89db01ca1c0252ec5e70616004400980150e4e09ec2ab8a5d06be179c14d89db13da0b1c07287330e5e078c227843d0a8a130403f85a894bb1acc49c86b10d0e1b343b385bf068a18cc1f2819b096a13a43a84a3d828a275452e87e5110622143e0818f016a2a9c54e863b1112223c2408443061e09ec1a286cd0d9e1b4436a8939126219dc3888a3d14dd29765598a5d0c760c2c4ea8aa505f61fd43fd8acf83362b3613d8ac895970004353823694bb051452e8aa7153b188431286070c1216440044a5d85f61fba0a2c145118a208c123c0d50581051654e8247075201e404083b1109a01940b2816101860512123c8270f76091c4ea8a5c958f066c5614abf8022004c3824a5d861620c4419844f106a066c52e86d10daa19dc3728711158620ea123c7bb0efa275455f863b104e0c2c1238a5d109e214c42c86d10daa066c5634ac9868a1b4436a8ac78cee2b1637287111587110c027855b07da280c560c39b0826136a123c30b14ba1b3449c824694bb20d441d83d1833609ec1a242478bce0c2c14d89db058e03940f1883307a2175c2ed85d90c0e182421b86370982057c0b0807f00ea030c123806503b20eaa1e8c62314ba17742f0840506c20f442b781d894bb10dc21c86370712057c061835f055229721e8c5dd0bc2100c202836100260f440b0814500fe091c0ec4abf9046275416186210bb217dc3038ac1110e2afc561895f0302057c06180fe95830c3c2f382c315821ac43b38633096a20cc561c625086e10d44af838902c2265c1e885949583276c0728833157f189421c84370712265c2ca83c507a213b431b8160953b0b0c54e49e98322120422189e914512ad631086250c0e18242c88a9295570c5c2f3829b05c2276c54782c6954f275455c8ab5154e2aac3ff82fb11252aae5558843135a21fc55ec2ab05712aae1858aab0c760bec3f087f50ff626b40cd827b0e5a0d1415586d1057619dc55dc0af14052aae17d8aaa9573224455bc2fb0ff92ad63e08ab385f61eda558c6210c4a181c3048591002600443a54aaf8c42189430386090b222ab6009801110fd2aae31086250c0e18242c88aa9802600443964a6f816a048c08e804300922aa424084db083a0f541aa8a8f14de0b1a554c8b911ae2a3c45d4aa7910a2a9617d87f095470e0c550c04f088e27c254fc6210c4a181c30485910f27004c3c94a9d907a20fc46288c110512a6e22787ce951f07a45474a9990f623044494a97921e2a5622789049527004c0088748952318f431d88a0951f079451f4a5186da1072523c0b50c7a18ec45088a70902064433e89e987da19dc523494987ae25241c248bf917e10ea4eac2dd05be1ee2462c8c50fbd25162ae84fd119b149429188c987920df2462c2fb104d230631e834d06a2098c1998075052522fe07289da9177179c16348b7901e202c49a410582f2029c08248b384ee15ec4c248af847a1cc4009474f856a1d3c00848978c1e11ca0a0c60f028212f4239486589fe178a424c2b505660ed2416c13f0c1e27a2406c13b065a0bba3f5c287051e1f1e192808502760bba3cdc2b305ed1e4e00887748f2308ec11e86e9010900a60148062802b1eb400a47518f461d423a6c7b50e991d2e3b8874a8e931ec43a447478f0a1d1a39fc78d0e7d1cf63c0873c8eeb1e6c45947338f3e1cca397c7a90e5d1cb63ba872c8e4f1e9c39347138ef21c4a382c77d0e091e3e3048a5087771e5c1dd46cb805e1b2a1afc03f06bd0d4e3c883528ec709bc5474757807a25121c3c3df070d0e261ef83888dd31e5c374438587ae0d5c1c243bb8f260eea009c0130775002600483ba802300441dd4015918a00523a8c8bb00291d3646680148e971f1c00a4749919200523a3c86500291cfe44b80148e7b212400a4733916e0052397c8c100291cb63f580148e4f22fc00a4713901a0052382c82d00291ba645780148d971e3c00a43b5876a00521afc35f00290d4e1a9801486c30d8400a43ab875600521aec35d00290d8e1b180148ca71b2c32946c98d961b22342c6cb0d0901c6382807080031c14000464d8e661932348c74b0d211a2e3a5868a8ce31d2c33846dd8e961b7236cc75113a9191e3a886468d871d4436146a18db21a82372c74d0dc919963ab86648cc31d5c33046bd8eae1af2050c7130141025638980948dcf1c4c37446878e7e1cf2335c73f0e4d19a639f86e68ad31d8c2b445d58e921752332c7470ba915a639685688cc31cbc2b441718d0e05c2050c66b01410256334809480e3199403846518cc201c2000c6510001193632680008ca7194c0004a8f8ad616a251fc033147d06e600481b8869f01d41a749d3855a274a376c3db0dd928a62208a28925f0d8c4974a8d855a0b520f8c5e903e129461ff8a5095170aa415f49db8536276a0fac03503e907ce01a81f28b4f0f6c2d344bb87b212ea1c2c037070903be01980ee81db00cc0764a45807229121bec35d06f9) (ReplayFast.packedGroup 6 0x213a3c9c0090f2529be3e6888514de18f431d889d11de23d4171819b061a09ec1a286d10cee1a6c027855b088e2bba57ec351069a0ca451b4afb9142113c44f4aa980122aa257cc0330062047a56ecadd08712bde36687610c6928a618883130ca11e2e05a84810f1628a257ac7190dc52bae18588748f1719d44988a088d4f1a9c04f878b15d52bce2c58585148d2bc62bf85be948f21345234aef854a087c0f182bd05ae02bc072811e95db066c0c787f48f170c2c411884d0c4218243038625153a16443c54aeb8c4a1884303860915d216444124ae990d2004c00480110e8d2b3e1718ace8d4f027c353887515cf0c2c42c46a7813e1a9c572c85f15c70c2c4214ae19262107256fc59d158b0fb42de87430e761d0432d8ac48d4f18f404f86a710c20c2c4cc4add81fa2b6e2608434956b2ad42de4ad98e221d02564c443016a120420b46a7957e1a9c5644ad784d6081a56ac4fd0aba148a563c60504251a9e13d863b15aa2b1c3534ad58616214a563c6d50e221b44372867705c62b1a353c30d05c618ec1a282fb0336214c3fa82a50d4e035415d4ac985c609ec31d886f03360c345644ad18a7a150413685a8959b0dac28b4ac388ee11f43794abf8f7e2ade18587bc87df0fbc1f38aa6956b1d0438884da95630c2c3df4aad8b361b6239ac4fd0cd21a1c2df85bd0aee1664290853d06ca0e0c1c8430b854a0ae2109c5e50b3a18c204fc09f042623e43ed889312461cd41854a958dca1cea44ac55906d6282a185c85d15321214487830b1241121654a85f08617224c22183170c0a179c14d82e111d2232c3d9848513da276c163891d01d207944be85ef122e151c027830b07da0e6c37086e30cd21d8449888950c66132c50447359246266439a8a99815e0b0239ac8ab0c82243c22183170c0a179c490829b05c223a446587b3090a27b44ed82c7123a03a40f2804f0616156c1f6839b0dc21b8c33487611262225431984cb0839121614d82e1062e181438084430bce1ad449c86b113ee12143b38a9f0c6612e439a4213813e0b0c109887b112218f40548a98951300245564213813e084c5448ab0952700245494aaf91ce2aba558c8e7107a2abe54e8ab4951323dc54487d8954f12dc25c8984953f01240cc812294bb013c2ad8220890b12040c882e10e02110c2f386730dea1c2452e848509aa136c35884b70ece18c42cd84b907e62612544c8a9123e18fc48682e113d217b2524ca49087917b642d83078bda1ff2109c09f060e084a537c83111a22a7454f4a5d88861314170819114dd28f60048abe91830fec20b4307860e28f416188c0948f004c00880090e7928f61838828917f18f4414489587da110c38786790ed2136c501863108ee11f405b859b0d510c1e44a8317060d22564228999109a27f43108a9d0b121644304878b8026004439e43078d8a18f4183889c8d8b28ac310430785360b8431e88a70c0a1c04548844311321e2c45f86c5148e0c1a362c29b05c2181438085e70886226444a878b0d8a1b1c36e8a3d13da276c163838501d207943258043016e048c0a289f0947b1ad435887110ece18cc31884b9096e166c17a864f07e611f426d48bf832206240cc8735860e1b0c32f47018bce07a42d082c712b618c2109c2c30f8618f446087cb0425027e04f885b11222adc2f6c9ad0582169e06a80c30e91159e22785ec8153220c380409f813e224c42e80a9107d118e027827b0ab6289a185c36506d6245c2ae89c084bb181431882e904ba159c03887350b4d02a605482fb0ffd02a623180a9018626b43a640a982be0aec05482a90e9905163348678813f27540a28a3d013e220c44287c106161c0654e8aae861718ec444888f03360c3c566409f813e1ef4185846380be03540b2430b935a08dc3a54213953a2ac204fc30b13aa1c0431d809f002e017c0b280af01aa211c425884f10a621640cd844304f60d1436686d1127219dc55580490245027e31d830b013e17ac353819b117e09ec1a286cd12721a9c0cd830b117e09ec1a28463053627b42f38605058e078c10948bf90b226b411b801484271b3436886d50ec219dc37287110c6216645618859123226b429f80150bbe084a353c853135a08dc3a84463909e0f464d68775046f0aac109c0c30575027e31d809f042623541f083df117d027e18586af0d661ad449c86b10d7a195c4fb86cd0ece0f44185829b028e0b0c2f386050c6218cc1ed84b508c6066c22184b9096e0d1413c827304f6216448087ab00e20bd43538683013e0ba42b3823703920054061840502be27ae4af8436813f04dc04f80e90239118e1ed860506161e84485827b0b42166c1a28187032e01c417a86a70e0612ec14d846305d208dc0f281cd009e08621e8c8ef07a223d2109c30b053627b431d85e70c0a276c16389eb01ca03ac0f48a5d15122a9c0cd8443068a09e413d82130422252447088c3151e02dc091836d0cf219a41cb4aa785360c2c2f382c703d2276c07589eb0c0a27b445c88d7121609ec1a2804f088a156c0cb810915560bd44a4836d0e060e5c37086e30ec224c4319841d08be12ea544c6cd0da21b4c36a87610cee1b9434387110c6218cc25a8aa7033612dc54486230bb210dc56189009513110c1ed85770b1216442c68a8904f6166c56888b511fa155c2df81c715a7))) (q (ReplayFast.packedGroup 6 0x1f022d7c63d0b5e15dc4218c0b9456187a2d7c63d0b5e262c4428a2d1816222c2b18c0c981728b42a38c0a98070fb46018a18981730342b0888f111a302c38d8a18981b201c1708ae498171cec602888907da28b42a389d68b5f28b42a3863d180a22242d788070ac61584445888f111a262c1f684f1110a0dac58a87e5171215dc604c51318071c6c39d89d69713220c312861f092a12a46014a1f816a06442408a1e93632fbc5c48327034226c41a54bef83620a441a84a8995121884312860917dd2a26441849509522fbc54486070c3d16be31e8c051112210c4c58885168e1f944f4888e8a2b16bc28a4c0785961ab408f4c058c762eea601c60715112ff622382e317f92fd624083ed088206545fa4c0197fe02a42c48be897ff187c312860717d12ff60cd827b009e0fb42ad81230cf219dc34386d10e1a16f41a2862d09b12f5e2a881ed0b3a0b2c5eb85308acf18ec2b34a8587fa2a125fdc1d517f3089c115809b00ad2fa6441849317d12b7e2a8827b05c6066c56f4bf7893218ec3104bf589b62b642df4463888e118a5f9c6690e1d2fc6171827b14b92fbe44185850b162a225f6c4fd0a812fae225888697d3128c5444be785fa210a5dac2fd17692f9615c884e97c71a1c3694bdd8896254a242c26709092a1e1598a86890b074c122411b82362f742424be182fe03fa5eec11b0c8222ac17d885d133e224a4e3c2ad138d2c562408191088602d458a411b921e12040c88443016a248408d887917c22f744104be192422f7e17089e88237243c49084810322110c05a8be11042046c5ef8a2297c324842218bdd8ac62f7208dc481032202d4171885d11560a944908443009e0fb426d87090e2a1c2c3b0865b1262046c50480e5122e0b542ae830906422474563889297bf1c5432d8a0297bb2c5448b4bdb974e2f660b980fe97af19ac3594bd5884a2f4e2138bd180560dfa5e7c5cd0c612f3607c897497970abc158835c97930a7414f86468bfb034c52945fb8c2a17ec2fe86f2978f0ae416085df05560aa4293802b10fd2f162fc847f163d2e361f68445009e15f45c6836b0b92144c57a839a978718bc5e0c9710b6d2efe2f08bbd8572210a5ddca39110d2ee633b870c976f1a1c2df4bb586022ece4218bb1968e1f925d7c123015e27425d6c441083a2c2c1b3898484db150429e826d04092eae1b585590a26173c20a4ba985c602d40c78a02974f10f421a80ff0bd605fc1a648c995aa23242924ba584ea0c645d1c9710b7926564ca84d29743263c15c4b9f92122e7651d88fe973720cc51d883497331f7c11b870497031fe406a8b80972f1f8c06a87469707110c23f8b830c292e561ea83d7167a2a541cc4b938cd21bea5c8c44307e606644c44b8f888a0fb40c88988971b110c2be8557009e0dac5c54b1f87da156c30a87590eb61d7437286870e2227c42df85b709a609d413e859d163d2e2e23f83ed0c2a0e6c372875897130c9c1a64b878886290a5c2c29b062e27b44ad8ac697071d6437c841c8f43235c3d04b818ff2030c3974b7f897618ca4a5c28f12952df602d816496f70354061877489eb0a8427a866485470a8c1fd866496f3097c12d821a862b0a6c18a4b7783c60b4a5bac6ef09ea192a5b9c7730fd22612594c6d916962ca44c24b4785720b0415582a9168d2dc638c893106e6077450542838cbe01c432386ab0506072a5b7c3170c612db618b82e88f431e8445c898496d7062407581208e8b1fd406180d50ea107463a281d105d12da624485810c292d9e1ea83d909a52d96155874696c70d641aa841496930f541ed85b695f313d45a448bd95f22ccc4c247a591b622f43d2898496c3012c0914b5f858e2a3c1644b5d8086077411041cb8442072c10f4b19961a2c642bf86d896b715fc2bc85110de6194c1fd80b108312d664758013001200443a64b57896a18ca3c9c8d10f252d562c88b5391c6004c004801100292d460f18530969f181c3048a46969b16245234171969628fc32f84b9031205c25a5c31f063a197a5a4c1db0a292d1e06a887e968b180c3194b438092065c0914aad8b7e2ab41f9865e93f327e40094b418436006410f4b3f818603543a54b2d84b618c2431cb2d0536218a59ec3d507b616f259dc58d12252ce61b083630bc52cde1ea83d909b10f0e20b83c308312cd64f6825c96572cac25d4b3386b20d5420c4b3193ee048a595c3f908be105a0b6c199165505ae0b5816d0c652cbe1ed83d90c5d2cb61ac835b0e892cae024827d07e6025218dc60509720c6a556c5bf0b720fac55643198c0a0c64594c5a10c612c66586851b06e21b6204fc09f10422c6440f4b1b90222c6a591ca3910292c664038b231022189431086070c12200454e859116312c8e31e880910060bec5914b278b3214fa592c9db0d5a2842591c7dd164326b415c82ab048e1c4a58fc4b912912c762bf86ee9637002458cc01300221c4a353c30d158d027e04f86a710f22c5e185885c956b064424083ed15692c561f68a1e8d4f027c3538b139606216a588c59d0bca18ba587c4d90b6618d2586c57909e61452585c3f908ee105a584c5bd099e18d2583c59b0af216e218dc31b0c652c162c6883c96070c2c43b4b018e221a7a02ec05d04a92bfe03f8075052d2bbe4b885b894df181c2c286228d4f027c353886b14de) (q (ReplayFast.packedGroup 6 0x252e2b1828b045e252c5228528977715f41f68a1913121c4438f47558c2a1d542694ba388ea121c21380cd0fc928ce2a485e50b3a28ca4c1c54913052dde0e78bb511252d1e262864295cb15f44454adf86122ddc10f4ad3896a254a560c64117752a2651b834a95030df42c583c7144f188c2eb852293830fb426c492b887210d40c080a301fd1a4631a897117e916be2d98ad30c0218c20e7c1cf0b5e21ec571885f05be1f0442189ad05720b0415580cf10fd175621d843914b617840c18a808b63161456a42b78e121c543b086d70c6a16c41a241cf839e223c2aa854f11162234413858d15a907ce1a28be30b7507c62198540839f2a240f885eb056e30142d7887b111e22240e781f303362d1a297c3110b4209dc5d1863489ef1bdc20a41f387da07ca1c5c601125507ce26c87090e2a1c3449c87610dae1b940f985990b3a223427b838b100e09ec1a2830f15c913de3c4853f0a8613f41c1888b070e0e44225836b11090e2e0f181ff10be179c18789df058d07ce26c870f0d0e1c3437285bd04e209ec403822f00820e6c5f5836506d607cc44541cf951207c42f582b7110e114422587c1110a073c1b2836b11160e2c4e0888c87170dac445836706ca220443e8787180a222444785af10f6066c5138c1507da17940f987370e862b0449d86d70716306c29784f7154d07ce2db85770a51073e440887d0f0e30144448a89111e0adc0f88887089622142d7887b08a21f040cd85eb144e30541f684b70972306456f8807039e19a4343839b0b7a01040f941cf900e17941f6819b0f0e21f444086d30e1e1da460d84db0ca2197c23e86910db22d1430084f706120c3c42f8c21073601040e7853112761cdc2de81f384e208ba0e7c67903c607cc16c81cf01ca1754205811c984313dc37086e512761cec29885bd03c6307e1388226983b0e44297893b0dc13066440887d0f0e30541f684b9111a3064369870f09b611f460d8949154e0e44372873b0b6e15dc2bc8ad51115306e1888277068930663348687072216f413b8948982b0fb425c859d0b42166c4a48aa708fa0d9c26d8b1d97e60e42513c3ed033609fc0258ac10b7a1674316888d068a289c369836b0e6a222a560c7430e761d0432d86e50e222b0409146dd8dba15e458e41f183e22b92604caf904692f361fe8424968b167410986350c022a9a594c3ed09e215fc1b48c089257180c4c24617954e25241b4839083e330142d7887b0be6151c15b888f1112184c3c38881061e07c4295855d0ac2201c1f6827b0c2e1db43b486d70d0e0d142de818b032a06742d086c38cbe1b0c182461784f622241f6888b061e179c3c3887d1102185c2d0859b12561acc49c86870d9a16fc1a2857f031606745538b45130924ae2cd827b07da0c3c2f3878710fa22045e68633097212dc59486d7125625a41a280e50f82065416487e50532210c609c0cb05752ca61f685e70dd61d0c2df857f16521bbc02686dd070a27c25e6c59b0b4209ec18785e70f0e21f444085cd0c4e180c16480e512561c543a184d90b7e062c0ce857f130924ae36b8969068a1f040c28195025e1f9406588428c2f22241f6830f0bce16f431a86310e6e1d0c39c84b5110e17342e589390dae24c4164834501ca132c21b83fd125507c6447888d0b3a16bc43d830f180a17cc15b88890f120e241f68887179a07c430b8bdd0f8212d40cd8635132613625e6c59d0bce1cac39286b70ece084c31a85cd096a0b24072843a83e322141f68bcd0b3a0c3c2f385470f0e21f444081f10a62078c0f688070ac6222c1b58c01042618d42e685cb0c0212d421d80e505921abc3598939126219a4366892b073611f40448aa698031dac3b486e70d0e0e6c2de8be9808209c41124bcd861e1724278821311161db43b485630d6e19ac0e08806856f3014444843f110e2f3415b8c13088e11043e088850c2f30141fe897517ba03dc2608493182a109a15bca89180a10fc2f988890aba111c22087c1110a0ff460a84271802185c5f48005000e0b0415b8c178a06178a60ac0d310853006214842709460dfa068c0d1085200940984bcd980a10fc2f9888711123054600844708822f343e088850a7203e41fe82d7086e0ac4157818306be13040688493084d30563c48389179b10fc22384410f822f344424c138f120e22600c43f088e11043e0888501f22f3429c82d895a70fcc5694a899512223a28cc5cf0a31174e2e985c516bd2a262f88a89168f30343e04a899512201c2f785631116209c602888910862d1c60087e5162a22125f5cbeb11092ffe2b085ee92f725ec1a24bf587da156c2de4b8987da304a544ca89110a30044134a89971215dc2d7887b04f6301444483ed0ab62fd422085bf0fca1ce454489310e32222c5d58475015302a44134b89880e16bc43d8bff10be0b7413d8c0511121e1c43e88810c4a187c5c484750bee18243f284ad061e179c0ca83bd068a1b3436a87610e2218c4319859b0b422a9c1f98c138882136a5ffcbff0a8e17ba5ffcbff18253046498841697ff16bc43d82e3180a2224608857717fe2e2444289e90fc930466088c13981e1f02608c5af10f6301444482e3033609ec1f68447009e16fc3a1865b175e210a4b4c19b12d1303e2f88c0d88a2221a2d7c5af110d1c8e4eb87230a5d16be31e85af140e) (ReplayFast.packedGroup 6 0xabc1af409b844e026c115405383fe15840298a2105a60b642ef803b070e1502510c561144207fc1378c25150b150453ac03f070d28860ff8561182a29d41c3405383fe014c505c2b11441014e2b081ff00a608aa3b1c1ff0ac2305429f84330bbe0b5a2b9c9310e32282a029c5610be607fc53c8039150a10cc16b82d90bbe0abc29f835f0ec609bc0298021044e0c9c2d482950ae6094a542c03903fe158453c8c150a82175c2ef850505ae0b4c59c817f04de014c04249bb854e0bca3f7c7ef155113de27b84d292bb15842f948b387fa112424c8bd49127239c2c2858b1525224602784470245223e1fb85cb16ae11ca443c60b0c1e2d62413c26904d60762403ca410c291e2620c85cf0a2514d61f684d2839f13cc5ba414d81f211344ba41498292053426d41b1826a05cc09841a1836206820d6c01f112106860d08084820b27b40f685d10a61007e571885f020a06b442182df10f6007c403882705160ae4160887f0046009c4dd8225049a15843ab41ad839e224c00f8807116614d42a38561035a22344478c05003e201c082810715c6073c44987890c8222241f68887186614b423f88848a6b14d402081cf1126007c4038bb510f626ec41348b3839e224c00f8807176a21ec45981cf1126007c4038bb510f614d40208ae306960d440ba833304d6269c413493587fa112c21348b38516209a445c57b154d1f962a48a0e8a6b210c00f8807039e224c5da887b0a6a041454c88871476222423f84430fca10745048365111621f62b18ba08fcb041429a81cf11262ed443d8887147622242218a990dfe196c0918191176114d644285351112221c0e7889314763012296c44b0a5914d62628887089614d23c3c27f0b0222ca29ac01f100e04140838ae30f1214b62f98561071230e227cc19904fa04842df86870cf10a0e0f481e5126909660c080fe843b0d941cd8af50a35007e4438b7710f604140e788930f0e28ec444821d009e007c225888508fe223c2fc8c2f163d007e082801f111a221c0278b7710f628ec444821d039e224c3c38c310be6222c2a3888f171a15f42fc8885163e0ff423a8487084e1f9406c8842843b111c082401f911e2b8c42f810505c2221c00f844b089e221444489e91765007e443852b0f120e2410e8ac1003d08760728bbf0871007e0828ae310be0b8400f85e917ad007e1418ae310be041417081ed0aa6221c027852b0f120e242f485d10b9214b400f8259043e1a5c49c876104390966571885f020a14ac3c4838905c207b444385d10b920a0c296801f04b224c427c85cf0bd209f413a853505961ac43b3887d150a221243ecae310be17440f6810505c217a416586b10ece13e42e4804f0f0e21f44408445180e2e8c5a582128a6b0414571885f10fa22040728a3f12ea221422280b706da106212cc1ed0bd20b843578765043b0b2c072895d0875007e27c85d115c6217c08282e103da154c443804f0bd2073c449887d110210fc225844f110a22241f685350d5e1a64371870b059627b410f821d07362e4412c801f147d14d60e7889308fe17244a08c2f0c290a0e571885f03da154c2f48283187614d2141c28315830a645de42838aa60414571885f05c2013c0f6872b0d42087410f87290dce1adc443852b0f120e242f482cb13da0394141843f088a25d4442428384b22b8c42f810501d603a40278b7710f60b843c3887d11020e5c1cc801f01260a0c1f68ac090ff0aa4155887e8ba70b842e94c3d9792197a4c9c6331326135261cc3fd08962f744ba892b0302109c607c4650981303606c897e95df2bbc3184bc7843e26341664ba3816202dc3234a958b7e2a541cd4ae597920b2a507c2130b3a2bba276c9410d31139e3b0821287cb158450741058f82303c08288068377144c57a8390820b30340828842835b073c5728892820b073c4498bb510f606b40828bc7111d04160e788930bf2041430a41ad8eb61a1c61f4105839e224c5da887b15c6217c2f385f908ea04144448641037613b42fa84e707ca151c61e84b51786223a082c475039e224c5da887b15c611fc2438ba3110a1f940698c39035a04140af4ae58ac62b944474c418ac617ca61fc5f10be630fc2b0888c987f1904447888907da153c5e389d6987b15844468c3b8b3a223a61cc1ad019a04ba61ac9310829303e3e08c0f1112221c22881cf112617cc5d18c351116151c1078ae310be073c449878710fa22045da887b111e15942fc85e707da15f429586150ea61d643ad875d0ec21b9438d86870e2216fc2db827104fa09d42cd8c3909722a9c4a48369072b0e5410b851a9873297c26b8309186f06141a44c35839e224c4438451181e22245d185f30a8e1574446888f07da30bc619c5f90c2a25cc4eb4ba388fe22141fe8ba2981f073c4498c0f0c823012618c55d0be52b065608888985f2f1c4214a89836206841938a88985b158c2f746398b3218e2615c311062626122cfc5510b3e16f2614c5a10b362612613c76114bd309628185a89847008c1154c218ac6089a60cc3ed0a9e275a5e3c1cf112615dc2be8bc7111530562b08542982309bc1974c05976a21ea5c9cb9307352eb61f6847f0bf218543ac875b0eba1be434387110b6e2e4426d85a10b3604440c48bac971715f41b585551706044c5c54beb98221c2a522c1ff044d)))) (q (q (ReplayFast.packedGroup 6 0x25645d6884e842b01741718845145a217442a898f109e256442841118e22270202ec05d042a044419385f08223085402e804f088e07542ae85f110ae08741498111055a007a10ec27d04ea0ca210ac21d00ba013c22381d50bd6139c6188855131e213c42883fd0429139e2fc884d0f02083c1f684c50aca215c1c485e50b3a21442ea80fb09ce177428e843515ba12d42328995084a11fc42744e78efe156c1f684e707ee0ff4427847f178a15dc4a6c88b06ca149a445cb930829139e2fc8781098a178c21a8add055e12d423283b5132a11fc42783790849087602e878103aa13142ec84e70bd608541c48851086a11bc56e42158bf2156c02783ed088e30c442a898f0afa213c10a8a950b7e0d9439c84251282253210ac57d0bf21dfc2ad83ed042a2c7c23a821d0849139e2ed805d009e111c2f8811104fa09d4194885712fa0c9a194c5f90efe211c42583ed0bca1674428898b109e11fc5e289950af61604553411180ba0b8c422855b07da111c0ea8293003e0c8416981e3064e157442b85e50b3a2fd442887370e721d044c5893b12621c4442785311312173c0888a42864f21544c78ab48527156c02784470526215c4be88550afa2d42149c77f108e212c2ad804f07da111c2f2859d17ea2e9442887370e761d044c587610dca1c44427862f07360d9c5c8888b1789017617188450ab6013c10783ed088e07544cc885d0be2139c42b897d10aa317c2ed8b4f184201741698203064e16441a5834d013a0a4a193c44718c61f8450f8ab480bb21343c08329064e2d442bb8823146e0172610c84d0f0209c46108823064e164402e4c5f85c626640ea884510ba139c42b897d10aa21343c083ed088e208c57e86210c3e2a241e685890fc2291c50f8493109d2d461f68b5115292ede2bb8bb696a30dac55ac84f12ab112c42844e78ab6083c29585e50b3a1594428898b109e139c2fb85c90c0a255400f873706420ab449d8b5105a5139e2ce855b07da111c62f8609169e2bcc63187e10322120455a84db18421c2418484e698c712a43124c5f8b3a156c22389550e6e1d84109830918422ad43f086210c3e12545794c2184e20d2a4aac55b07da25542db4b778bc210d24d8c63d13612dd64ac83fd0896158c2b08389124b2f7456e852d875a119449a8bd10849075642d8b77020e2dd4262852d145a21743c081d5124a17e41f68447131e11fc42a84fd180e18543ac875d0df21c4426d8111083a0d942924c078aee2b520eac77f108e212c0838b750a5a28b442e844716ee215c2a7885112b2213c4c78bad10aa15dc411828b1842148c294822f03aa009402b807704192496603884e8a5b2ddc2b0885710a216742f285630a8e0fb42238107124a21345ba84c50f022154296884f131e0dac50f89990fc22fbc5c58309064a007c629cac718031da4600866b18a52e2e1a5834d051206825bbc84105c2200a4c7c4470bf22e2a1abcb751902263c6168c6d16ee318c22383ed18ca262c62f8a1f188e31e416f89ad046e0d5c39f4b77947231924c7cb7516ee319c4c78c6c98eb001c0118c23005608bc292826109fa08324c7c56305820ae4015898e98cf2dd45bb8c81133e007c63385610be610fc63a82950c76318c1f68357143e31fc62f46dd816a28321abc24718f1044e1b583ed0aaa1b9437c871b07360e44089835707ae0e143c48b0b0db931d62b085f30c26190c2278c6498cf319c63a838919022ddc5ba8c8510c21a9c3b5871118fa21e4632863b188e318c61c8191088e0fb462f848109b532163028c67190216742f28c75071215545bb8b7505be0c5c10987690cd62bd463281e318fa22ac31d8a911872111c1f68c5f06d63002641c2ff003d2dde5ba8c83135a2ddc15c4c8385be26b45b282b8919313f44644c8190ea0b7c4534c7d848e31f463c4c7f92b2319263ec2ff18f70ae4153801e98f31f8c16f87e6959b152c2788acc8ec71d8c2f94c778b96264a63ac78d0f0a0b7c3b84c7391361f2c16f886898e30b5c0bf82d298df00ac1be4c6d91460b7c438462f8bf218ba635c20d000e31a602b822e98971fdc06a8c4a98cf229416f887298cb227c16f886c98c721bc16f88a098c30dac1f68b931411317e43582df113931762148427078e0dfa62dc03b007a0b5a62cc2ff0fcd315e4c4811108390a5643c82df1155026e113809b05291bc615786f0987f028c16a4c1183fe0b5a526c1ff0a7e0b4c16b87c782fe3042148c2ad06420b5416981fd03f230fc1458291010a1f1c0bc8a4d048931562f2859d0afa15243f285b906121cdc169893b18a7078c57a497392e618522d2c5e5062216943184c518b1a09125dec19509022ef23f2c5f90afa1f92627c99f1769313611b8247135a1d42625c72701861fda624c60b1375311e3f18c45846e310e15c82a9172e0b0261fc1a1069130ee453863d124130be32088a6980f14b44284c058eca250430a4beb913a18f447c4bd7862e2b1a5eac427084a031c1ae4bbf8bce2d2c32f84b90c652ef65f584d4976716342944b578afa17e45ab4bb18bca260a5abc6150bca2d5a5bbc2ab0e7d2dd6492884496af16743a9893b15e90b3e14d8317059d2bd627885490a612496492884095c7066c171889082670abc10082d680b301640994ac189be2aa609780230265288629c8388870f) (q (ReplayFast.packedGroup 6 0x22c20b4cbe50bce0b742e880af0afa09ec2ab82c7059a00cc577816902de0f6c2d08355074a211c17a851301961c0c38b87c50ec22e0c5bf416f80660b7413d8aef07b616840b485d30cbe199c23d8bc90bf613b45a0416982d205bc5d68344991f00340038849047a018463082b305722152646c23d0566141410081d8991708f4030800d19131fac1264c8787da16da34ec23d00c20944006800710921a744574c858d3a0bc2640c84505ba210263ec007001a21245418c6518f931fe1e6816098fb21745c9c2b3057117462e885c3058d2a0e11e806104a528ce49d876114662c441c18a829613299c319426584ca16a24e9c6d10e762c241a24061801a001c424806113a622ba4e4c1fb17250a360068a65051a27220aac2b312a2055442d4c79903220743f2881a98c331841294c7190b209ec4014c6d8aca17ca0aac2b312a205544284a5d8f7a216452e880282ab0ff4225815498cf319c1a24c618b0e3182633c19b0f79274e11e800d000e2124159806100b6004c19285070f3618340bd89d3104e0cc2632c5910b12004a630c58f0025317642c821310ad1a76131869c928f08f4159800d104e093434ec7eb0661055611e800d000e21241598c6102aa1404413869d06ea004c2c3879b04a605ec4a3469d8a02109429384a50b0e004a0aac23d001a001c4248c5d0d3a109425281550f36004a34ec23d000e1a741bf4c61847a00340038849115e1294212869d87921a7262fc55b0ab2244a28dc57d0a35315e2288a74988b187c1e68620939f013452748bb862e22ea424c13f0c1e21244e74b71816e2dc2460c0b1118130f613e8275154d16b62d685a109b6134c0cc8aa686470c8c1774c35828e3112614c2430f35309e23f841c9843017c12a4b6585522d92603c19900920482403c9311282201a5fdc43f0be12f1629383c706f91e6e306879a8e63183c09f82f28adf15bc3984bc18c1212543104a7b880a29ea5ddc30f10e12eb661386cc8cbb190c2f8461196720edc1da8610833f19740cf46ad8d5a0b2250dc237135a091c3a64a139436284a5d2c9df13d92e4e1598a638a0a298a5c6c1210d5a0b325bdc3fd12a624ac0c08c5d000a03fa5bac6ff125a1062593c1e3164d225e09f889696e7177429045af87aa16ba27cc04909f12d260038bfa9503110454047638aaa2e32231c2e308c5165e2b087628b27164c1d785968d832d2436044f987e613e2562c55b15892d7e1708b5e96ab153c5dd488f8b8a223a540c55518c10fbe1ec83ee87032a041c045d387b630a2141c03505050d661ac85d2820b17a40824b2585be2c92553c3d9154d287e2228a1e96a31fb45b94b43841e027a45bc777116d22be15988ae9367316c4d9459f84ea167a50cc54b14310b3e2f382ce86af041c1ab494985fa2c5a01bc037129105062028140967f2c7c41d4b3b81b22dea594c0cb167d2c7e2c48b5495272cec41d4a3d905e28f2510c8e71525221e01e8a2090ff183444343cb854e21fa014c3cb00510e2601f8388956b074c10349f58242287410c49e385be047c5a180431879263e06782bc930330d43714145828a04824abc0af1301232611f82f68e53162430f46b987da153c1c8461793ea04722b5c48d092e004a28ec6d10689139e47b83fd120511b62c486248687060c23684c0867b0dac20c432986420ab41694327978218d2149c02510b508562af8bec83ab2f740ea846515b907564ac844b07fa2f7456e842508de14741bc8bcb12ad045630385850c3d044e2aa83ed088e17e42be86150eaa1d643ad875d09721b9434387110b6e136c2cd85a10332185a080cc5b0201017627e853d15a215ac56a402580ba07544018851004a151c2a7855512b2215c42a81ff09fa06e44644025804a215408984f10bca167408a853103c6075402e880310a221343c0877f108e212c1f68447098a2dd4427898f06d6287c594885d18021f844d8884503361a9c00f82ad0c1607f41698c71061202141098635010e180455382770b7a1ce414987190aee286208ac1130b3a009442a81d500ba200c428884d0f021dfc423884b07da111c262872912761b9c388873713ae16f42be85790afe21745ba884f06d6287c1cd87e1009604544d889c1108a09dc55341fd855a07f419582d28227009442a81d500ba200c428877f108e212c1f6844710ae15843b189590b32213c4c781130e1a1cec3b385ef0b7a16dc4cc8277067a09fc1a185790afe2a9c587402590a201744018c2d0ac60fb42238959042a17dc2fc899910ba066c19389e310ae167414985bd04e214a45408025045d0a4e3a0821d8e22136c23a8622842b0174401856312b2213c616821513322174149821d064f1634411421d83360fb422389e310ae275c10e873709b61d8423a86a7003e0b9630586228527017440185770526278c42b42938aee01744018c2d0ac6256442782151332066c42e83ed088e087426d8475144d08762ce87090e1e1d843438213067a16f210ac1d500ba200c616877f108e212c1f6844705861314309847f0c862eb419a857b0b02301c17288570d7217942ce86d9096e265202ec21d10a20b8c422805d145a21742bb82150ab6013c4ac884f05260d94294429388fe0fb4223839b0dc61b94498870d18ad0876171884500ba28b442e877f108e212c2ad844710a2) (ReplayFast.packedGroup 6 0x11d447183b307ba0f8404d80ab03ae049c25388d911a230b42f88a2d11ba165421f854704820a2c1fb822507da0dac020888a8157026c121802911d60ea443f863d17fe001411e82f7015628b4120c2430766158c28485e2847b00a4475863d04862ffc111868d075221fc28d808300f20ecc1228249044a090402b41d7813600a4475863d04862ffc111868d075221fc28d83b10106020403c83b30dd2050c17b824504920d441128055052e06fa04dc02911d618f412183a910fe188428d88e3076202041d9800f000e026c0a182f7047a075c2ca85630a4a267420f83808d1b00a41d4887f0486238c1d88083010208343ab800f01360acc0a182f68a3718f430f44ed8c7617c2111c02911d6090c31e8329064228b4111834a851b00a4475860b061a220a014c8e709da226c28d88d50bf21a3412188e307be0f845ee88d10052310414688dc80530f7c1f08bdd11a217e434684ed1136090c471807908a20a3446e85630f2e15dc417828b129614a401482548f2f0fb42a7847f18650a362be828c8d1b090c276889b11c622b43ca83df07a60f8446f82530ac223745ff85f30c82236446a8bdd08a223443e5847f0225077e2288c408003000434681de8487090c4084791848620440ff856114f11c5e228843a8487239c121884c8b8f0f7c1f0845114fd090e417830b04861e44475863b11b2238c38b889b04f6020c040886906620b7418785e70b8e237c2a881ed170a16740d6860b13761e5c46e8af50e4a1d9c4e947979346279c52945c7841e0f7c04183e30b8d1e4638b8c4f11351c5e38b830b10d11c5e10783df01060f8c161871711be171e15c85df0552171a38bc2430c7a23ac15c88e307620ecc1d482a70552220c17f8b8505821fbc1708b288e07033c16045d18aea10d2121c29711b2235447182410f961744426824307be0ec404083b307c20ea45ee88d113d21fbc11b80ff087a178415c42438ba221a417082428d3b0dac2be84150bf7277430a45f781960b022e8c30b1099171e10285448aeb0f7c04083e10ae916ae5f185bc84a7157412945758876101407f451b91b228ec46a44ed989e2132274cba30cbd13963cb808100f2032405e89e70f220bda259c2a7182510b60f682c4804f009c12a43c583de191a1dec29b11750a5e51c88d4851b11fc4de8a1884a70f7c1f184b284871f2c120ca0711a9082e14f80e9059507ee025839a824f18fc0da84a109d1026e15981fb0c16026c09383a90766226c31e861f0c4230b42ca823d05160bdc0a98350824f003409380e11051049e31e8168813707ec09383350c1626b4159809b0c4612a4426820b0a0e090c2ba825305e107e637b8a088137182c13785770482237c46c809b094e186c4688c2d0bde23742a38c028137182c0418081066a188404d8331150e20ba04dc3a907660f7c04183e10566001c0fc809b047a07642ee88d5086a27bc2f58bf8813707e404d426f8c761284310425384de16aa120c3350482082c2c282b30c16141c2f1857701c2094a120c0e10c160acc62284a90c76188c2bb858b0792094c2f18241084a17ac22b8b4884a720cc1fe8241906e20e42a4883114321c6c39d883507da275a105c0e10c160acc009813f092a0bdc31181d30482026e04d859483f723ac070883e8137158c04d416997de0c945c5413b889e29d2093c50503f615842a0853f056617cc093842d0bc618341328226824f14140fd8a8481c30acc03089c901c20ae440140e180c232346458a831726210442c8845061e05a2030c13b0616003411e800710920184630813b101a0a341de851b02aa322c1058309150e175c159800f04a60a5c1e6809d02ca038442d8a8d024e31b2105c061047a04ec63e800d000e2124630830b10b2093413883c48277003411e806119120ef4006823d00c2139453289b504160a34129813b18fd13962768c7d001a001c424823d00c23184177813b051a2024402830f09c9146e11e8061049913b6107820b801a08f403082b3049a2bfc10581d90bae3212105c26104150ef60068007109208f40308013115e141c30683bd04a215d413185ab077a08f400680071092004c3cd813b191a1a721dec061047a003412687eb056608f400680071092004c28381d9115e018412682710f3604ec1de84ed18c231f445189470566080462a88a489db0ef40068061047a322445343bd877a2164030823d001a001c42480130f3604ec45785070616251a1dec00d000e21240098061047a1e6c09d828d115e141c6308c7d077a13b4646894689db0c2411e84e5849a09c463c43bd98fa003400388490026018411e879b02760a3445783090a0e3184159827b077a0764413820b06160f1642b87e510a90ef60068007109222bc1848168859b155c0ee83730a350b1616685c7058905a664589c90a0a018411e82b302d20a5e12681d904c20a5a0b4c007001a212411e806102aa31f46478c8d19160acc03b807506622a1c45785f7077a0f341e2824d010e14140078147013a07640b281e302d2310c420445f809e11141b5821f0d3224c438c8788874b1b5c4b4416f809e111410f8a1d023d05a6057857d04f6155c16e81690d5e1acc49c86b11262250432b86870d9a1d9c30a821f0b7e16e41a284d100622c1c2f385a10c6605ac25a845f0f4213942e9843f1666))) (q (ReplayFast.packedGroup 6 0x5d4445832e8c4f0bec3f045a5817e033c39945a38c6216942d18aa68a6317243138530928f0c2c4a349dd9152114444f49d388a223ea4e2c45110a126fe156802915ae0b524dec81f08a22052133c4510fe5081e1338ab483a7081c16d81d305e126ee24a815e840f0b6c1788267040d26de05f80cf167102e6064873c816712044988a0d081a02cc05c81db0c9526d63288a2904e60d124d9c6450c4110361b587191262103450449b1831613524d7cbe710b9268e4f982010576267605f80cf0e91254e305861e8a0715042a1850304c9251e428845110b50b4610182d092871624322861e925f181c60b47a181b2272a314c0fb0f42282a080c19b10060b8c42c8c71159e18a4562400f801e0402494c851046e0aec475c0d50e65209e06380db167102b609e80ac842b177c0ff88270429239e2c8825491c700ac29248df8056149a096c0c900a206ac09642538776094a1bcc379125123761e384aa91b30de429341b7836e069404248d58bce21d2468c5e710f122ee22885f4915f002400880130e4d15d63ee8575100122b62ae8bec9137032405e8748912f17142e18513136e106a32ac65503e9222e03b81c2910717141b58441082921a62f285e710e521362f388609093179c436482f8bce1efa413c55f037120662f988118ac20e22406c30d03591fae4f785391429034607c80d112b11f2e31d8a3909da11643e747a18a720f72068c3fd029a034429c82b113dd1e6e07c838907b91e562f288fe82d30ff40b4448d89520b92215c48d08551e4624a84a914410a46148803d06511d3e2c285268dd324ac214438785d208c4126421583fe0854158c2b1070d10ae24b844908560024008835f12a51a360098011002918fe22483751799187620184728bf7002400880130e65026e24c83fd0892178c04d8bcc86eb0de41ba83bb0022004c1ae45d58022004c004872e894b14042f1428d894a0a3206ec0a301b9040610081008ba3196c0728120844711fc11145c7807600fc21c45bd807600f416c43df87be0eca2d5c6210b1212543c94575892a162458d4241893209022b5c3fd16f610e228fc51f0c390dfe087839284b3096421a4169894e188c12184250b220dfa002c00502d1038600280e080c30014030453d800a29ca272c00518c910ae002856a883f001463e4155800a05521f1c00517150f8600289b08523001414843df800a2a221eec0050ba9068600281a087a700144fc43b3800a2bf2004c0050011004600280108763001454e43a9800a28da009c00500250e7e00289b486ef00144d94325800a296a17bc005125d069e00281a685d700144a142d7800a271214bc005064902160028084834700140d1428d81ae0ddc2154253800a29f43a78009167109261b2842a8457157c11542458806224a121c4250056109a120c425084e26fc5e8423d9266144a0f8c1ff0b2e158415681fd184a07c2115c4fd03722fe2111c5fb170d08762b0855d103107ce201889683e307c416b41d7921a20f431f8157955e12742478a21024f181c39440ff94fa20f202ec55d00b902ae54b89228137109c0158bca81072a4c49040818d0604da014c2ad05ad001600288e70bca179c46f879110d1001600288e6804b15844bc400591c6026c44d802911d6090c1ef83b1010602041f083a911aa2f7446880050b8e114419885f1188217cc21d84350c7623741bd85470ac203cc2f085d911b20dac46f83ed0882167460086a7110600842bb882f150e0bcc31186e90286055c27280550059008650c89af0b6d00161ef83e111aa2f74468802911d6090c1f180050042165c46f802511b201e631d8a38804b238c2a7859d0aee00a447583ed0b6e1ce438c8a1911ba16344174021800a15dc3e583df07c223545ee88d111c6026c44d88ad0f2a0f4c4348c73061e008421f844f11b2066c1f681270b3a153c2db832703e61cdc3a084b904fe09dc3b087110cce2d1426d839f158500861ef83e10ba1001601488eb11aa02ac31d88d90f96238c04d889b024e14ac2ce854f000a008418580248043238c01488eb0c7623641f687cb07be0f845ee88d10886066c417802104e216f402b8741051a0872010c3df048600a4475863b076201e407f8add0bd631a4121822f0042095207fc5e105722132002c8e3005223ac31d88d904860fb43e5809b1136066c041807910d231cc18780050aea17ac02b827118d6089a02bc5ab0689001612183df0106020403c83e1087a10d407f85eb000a003c02b820d0455049e47183ed0f960f7c1f088d517ba2344221809b1136066c12183e311be094c3c88c150ac223744348c7303c614f41b58555061e177421e80e5058a2e3435986b51272012c33487110d9a0e444e08c1b097200da055c7cb048628e446c80ab17fe237a055c8e307da153c1ef83e117ba2344221859d0136226c01488eb04860ea461688dd06d63004353888310fe187a04dc02911d6090c1ef83e10c7a23545ee8a3b140e23446168a2d11b21f2c22188dd0a8e026c1848a59105d026e04d888311c600a4475863d04862ffc46f859d07be0f845ee8a3b11a223641b583ed18a5026e04d802911d618f41218bff04461a341d4887f0a360ecc15982b5185a1ba42ca828b14b2089417580210499026e01488eb0c7a090c5ff82230d1a0ea443f851b0c42) (q (ReplayFast.packedGroup 6 0xc3c0f6852f0382216400f82a7057626b4299c0bf019e0052246c0bb091a02ca298c99f099f0bec00f44cd84f611045fa8ad914451236098848d060221e2246c8410f0a0bec00f89ad136d0b5e13d859d15ee0d1205dc26701760b5c25a87f314f61f844d687030e59041624681050b9a27b216bc0bb0fe214cc3f487ed0ee615343fd41058b3a1544109848d12ca041205dc0bb0315070630283bd12b618ca0c5c0b3025b099c32e40bb817617dc42740bb816614cc133818b025a19b44ec801f05ba0a6c18786050e0209ec25c84b707b2070405d86b312721ac434386cd0ece0d14318819d099e166c2fb877f108e21544c2855715e102ee16e84b5061e041c52d89db0532039460984b508760e0c62f827b108e215422083ed06d60e4437586e30dae02ec26583448383007c16e8b8504f612d418781c10d6624e43668345099a133c2fb853083830b7400f89db01ca10ec0a9cc31071104b60c584b907b212d4059853305ba0c3c133810709661dfc423885918e20b5c42a8557025a1abc49c86cd068a110426580ba825b12cc42c88550aae21440568c710f02211c3bf82dd061e0a640e0844106d6208c070873d002e017c09680e5058a0b2414f8bc905061b6c0ce804d070a0d145128396825b03241b583ed0882155c083843b025a0e0c0a9839102ca1b8c23a80ba85af21446388859096a0b7418782d70d6624e43668345099a133c246853190ae15742d7448d8d621d9c359866b03da1544298821285af182c16e830f0532070442b84fd0bc616c42018a4715e612320e0c85905ba0c3c29589ed03821734392876718b9054e305818505ae0d140a986d3176e188a2d7c55b0e69062e059853304ce16bc00f818b0cdb17dc42c418b85ba0c3c30286330eda1adc4ed80e514b61b5c13d8345030a19b4220818a8cdb032c097418b84f6211c425818a8b5f14cc25988591096211c3bf854d84f611040c5452f861e167431a876d0ed21adc33581c083170b74187855b11160fb4348818b033a14bc2ce859b006e199c1f68ac30a6a1c2438687610dca18cc1c8836707150ad615a813d11920042299c1310fc604c42fb8840816702cc45444d18806050a059c0b3103d13265e782c686ef024c03885af0d560a02059c4c9122a0ddc098894704ce28dc47b81070882240c47b8481061e216c05986cd0d9e1b5449c89310e2225b425a80ed853224b450440b3920623dc18781950f5e231c4728193068a09cc26884b5097226d432f80ed008f00dc2ac80b306d61abc3718047072d03b62a680ed01661aba268c27b04e61204187819512da264c384870b0b961804301876110be24c431a841506e21bb2264c3770602248c42d82fb035a20f43058a530b1a26cc067899d0a022f121bbc7fd1206207c42d80cb06ee27cc49143778262251c51b88f710b6032c133810706ee245426887af118e239418784410ab20dac29986af0d6624e435880bb0cae19a436687670996132436c8345042e0e6a299c4b5061e0dce14c82be81db13c42a681ed13da10b414f80e501da10ec3378383179214cc49e837289a32454098894711ee041c18787af118e11042ac84d10d5e1ac405d876708ea18cc4fc8605035913461b5855908820c3c3d788c70cda1db43b2876b0dae02ec373847513f206b41de89db09a203941c189b30bb210e2336c30f0c6618140d6866d10790dce0ee837286ef032c1bb883c85330a642f08a6b0591023604684da815b02f405642679416099a445c27b12f62702133c26713a6222a4dbc2a70c1626dc15d488b84ce24320c9c27903260d12133c26713b9134e37a86f90e1a1d8449c863310be277c31a84d30a6a180430182c707ce222a133c2671379250e3028bbd003e16960578a5284cf250c0988a7308a2279c228843f04ce1694187886c8b4b16944764a79832a0d1413d88f48b4b065424085a50daa1c4451189008b4b065417d8345003e31c415385a5057529ce4a187fd10b60bec0d68a6594a626b44ce4a5b806600d41624a37826221da50ec4a712a2176c4d94a0b889a115c48149f98c1626ca4f3c2dd10d9250e4f3894293e70aec1538bb484db157413649e788a227662fb88509377207c4a3c8a905ba21da056c2b50159250e2fb885a815b03cc056466d8c1626cc4a1879089a30e5c1c8821109a20d12326c5f916d2174a05dc36b12621034504841503b607741fd864d0cda02ea4a2c13f13750dde15f85db06ed23761538960847b1bec2e4823c88d71624412426d89fa09b40038944811f023c4ec4047808e08445e482c686e70dcc28b415d80be05940ae802d08d6237236cc4b9096e0dac38c8517081a1724279847d099618c436c834516f209e432f488b83d21bb242fc9390ec22e923cdc30f061a217a056c405015916f6310861f0ade1e42014c03b007a01ec03e85bd00520cba314c00906f904c618581308b4b26b42d242d985f61fca126c643140d04c64a381310f3617cc428894701f218a44f989e7007e221c55482d90052222c0ba824d065d1e6e3cd885093e703e41ee41318262251c48d885b12060a9407c8099026626724f3c0f907ba04cc1af43778c8a2692098c52b128e1e6c481409981f204c4097809906ed276604984d8882f276420b41d3855a074a158c5e105622852126c39f04d2208c02f824c9117) (ReplayFast.packedGroup 6 0x16c441140ad90b20a4c0cd8443090a1c5438586d7068a09c441184f9015a163461044f990aa155420644858336110c511438b8336306c361433d868a09fc1c541f3892a07ca118c19505c6083c429819b003208c43f084810d5508c642d819505c6083c42984431096211c3bf8c7110b21b6423a847d08ee0704184830f061a0c4c1888841003e182c12982e5055a15dc2b782f305e204fc118848515e60b6c42a80e50aae13e4556833d0e711b6600c8853032a066c10782e30d5721646388a5d16022e220e0cacf10b1065600c87bd0fa21f6416080af03821ee434887d70f6e0654240844117121c2c498841d141a0d9443e87d2838300643de81c10cdf0b7455841c180321f5c00c87d10f7a19bc0e084810f6e1a4634882c08cdf0c3c55841c180321f44220866500321f443de876f0f8a1f2433780af0d221edc0ca81c1096e12e451187090e2a1c2c3b086d712620d1460d841d04fe0d9c0764691935a2ca2337c01905821ef2332c0190fb1085627e82151499194e2c586228c6f155428945b18ac61634513457f8ac62eca294c60b0c410e0631883810c6513fe021812280b704fc4a2816300b60712140c621188a0a0225dc6670e0e12ea11fc589047e093a234c3670ba50ffe24087fa850311a425642538c16099c07082ad14fa0bcc09f8252836706cc14043eb88fa0fac26d438b98360d1407684b9161d0e0625c85d2868712e44e0433d871626142e984f30cc10bbe36686cf0ec224c4447833c84cf12a42c88622849704fc4a2816300b6092c0e2817505dd0446088876a849b0674318422f82462fa41a241778bbe0af200cc01910a604a64d6870313561d42056c5630b1a0e02016c4ff0e9d006600c8299005a006442d8851008f190c4c5402d8032011c0168457038616c2016c019008e00b442d890301a60ff44e68429084e124c126817714622ddc21b8129015a08941c48539045d05de0bb84c0849b034c09a812f0072015451880f304cd070e40c83fd17ba25d4620818109820eb424981b197a62f32016ca0b003300b400c88f7049a23b2056c135036202740e1402d805a110400c8131060202b20aec9ad0e060052056c343008e00641bd83ff0afe14a40988bb5188204c44cf80ad01c2215439e8055019205740c2895d10b22d5442b45298a5215fe3f08531935a1c0c4d5872c8a5304c45da84b31045146638d86f90a3210521ffc451068721440e4c9ad0e0626ac399413190ba26b438189ab0e99006600c852f109d006600c802d87fe211200cc44102620c3c1bd8019135a26ac381835f0bee1cb40e084b50e6611445bb82b8803304c4187837b008e00640ca8481138a257442c8c4110aa288c1b587090e161d844988a7118b90066098804706f627144ae88570fc2214442c859d1096211c3bf8781035617cc620854710aa0fb4010836b09e215e42bf8823068600b400f873d0c0a0a6c35381c90eca1dac38c82a30cca1b9c28b83f907361bcc00c8652868717cc408834301ee00ec0d58613083e00b41b083b515b50d0e30584390876178431b834305e50e061c0852886ef12e44d8419d868a136c12d8376812706741a2809309b514be4d684cf93561c0c3ba43ff935a26ac298437b90b60dce4d6899d05810a161ed83d90c6904c60988861146e21041b984cf188d06ae20280f30be6204421c402d98820154064805f036204d401681ab010a0a14473837a86e70a9c4d682bb131e02fc3a34047808e22841b98853121e0bf44cf8888820b0b74187810486e7011c45087a310a626b44db888905f6062e3a282c0820b0414297412d92720dca060c93507122f7421c8181181d011e02380c105322112060c0c1025a062a146c2fd003d05560aa85e10bb20ffc200836105e20a3411f80088cdb14ac1c440c18182011c14c88028183030402385b1853221422d7c3c90b290306023813105323204060429981a60b02133c2a906b903060238267139a062c1fe813110821f8418781950b5e1b3436a89390ec216c4388885710b20fb414c89350486030439e84d3003e17f63028b0913b50a661fe84750926128c26b8a47096a0a6449745b19272217c533842c8b5f1f840ca8c710689134e282848d856625820c5c9030316011c491885b06021ff45da82a712a1062e0238267139a216c3fe85fd01770bec0d640b38aba13f42d88ad0808f011c059813110c20c5c43d899f108902ce0c580b30c26011c44e826701762114269848d096a227c53d89ad0a631c0c39f44d3987617c2246c481133e21ec30286330ed61c4422085348177011c3f385f71089011e0598047017614c440141c1890206544c985cb1285064e2aa836b13020e42076c5d3071618c205dc0470fba17dc40140478166099c05d848d05ba0c3c0e084b5008e29e447686cd12720a645f24047838212e41ec84b505ba0c3c0ca848109a619b42d788c30f56240448c8c311226011c36686cf127224c4076404788820b740ca8345032609cc32880470cbd16be0ca830f05ba120413d85ae8cdb0c3c42c8c710b5f0d142a6c6d50e222e22269c2dd061e0414298885883830b7418781c114f21b343b086330c0a007c4cf884e83830b741878195090207042a688c3123230c4489836b0882134c63b84148a9b120416e830f032a09ec1a286d50e22110426a41c185ba))))) (q (q (q (ReplayFast.packedGroup 6 0x95e19a866484632a6420e401b866a101c00d83d304ae08c41f9801f08d30bec1ffca1b0ffd0fce19a84070036095c4cf823087d70c341df43e786122eec61f872687a70cd420382570036313c1184279935a2e62139c19b08861c2438a89390ec21b5c32d896907a609e4139814e87a702dc27f425f86021edc5da89f304be1eea118c0190f7a08c412ec29310b108c642e847f003208c4184830f061a210400f82ad0c86097461682d310aa078c0ff8857070f2d5c42c425d8f7a0c3400f830f10820ab418482d303c60b5407288030336110c19c804f13e908c642e847f0bf200643de819b0886211c3bf8993096e12e43218387071a136c61688550462097442c438d90ba17e442588470efe1c5438586d71282319c30a878710b10e1e3de81c110050dde20280fb086d0dc607085a686af03543a6425f81c22ca212ec5f9132612dc021857d180a0e02118c5830462298212bc01b049b09341808922849b1ff442d824d124620f407085a713e509365da8922815b0ddc126401b815a006c12b825b933e0bec44442578036049c05642198d2e1a6449c8b7109f106562548652821f185c1a24109816e02c4087810905060b144c68218824f26b40c5401b832a02b4093801b04670b7c1718211861607461ab8804838b26b427d801483671b54388819b0719053e1428b5f09f217345df401b824e02b400d8089861a31ea040c60b1892294c052830b104a2a1c5cb401b824e0654056801b0102022403382c1135a03be04683fe8127066c54f827900d319dc28e40678c0a01a403580670336110c13f83450d9a1b443b086770c62166c5b086bb08ee11f424080af016e02c420589d110c62b0c377864b0d0a0a8409b81d08113007c15380930336110c13f83450da219dc2d28b60810300640ca80ad024e006c23b847d090211d40cd84430c26022463d8605008203bc0a7820f135a0c2c0ac8c4705362c9435580eb01d206cc36689390d761d841de82850c6218cc12f85a305ea020412e41b383361aac1a281c50eda1dac35b8711077a2cdc12b81b2838b0a141b8414f8c0a0b9c3098019013e022c0a780c301aa084436687610466027457f81c484230064045881d0c0a066c1a28271061621d4119876d0cb61adc0918211077908ce31984b5107608cc3048607163e0f4c00a42338c462c7c30e890081df0b0405640418c0a110c16080410d9a1b3c3688761126219dc142831b0c620c642cd88bc808318140cd84430c260d1460d827104f60c2c07789ad188e1aac0ac83810eda196c35b8123077a01040f1822482b31fa406180d506a503be30282e7013e1ddc40287dd1002202c407815905362c9407580e907020bd43b686830d2a04dc1c3409387fe20ec07082bf011b08dc06a801481132a64056401b8336110c00d8a99011a022436d8092811b1b4436a86770e220234091404384fe0fcc33d83448037267c00f819b08860bec00d86ab0ee61e0c4e889ad046e0354365401b933e007c0cd8707068a110c3028993097212dc1ec8a9900861c2438a870b12721d8432d89310c62048c08e841d04b6006c1aa86510ce203bc0ce81b3155614620cec35508d103be16188c101dd010e4cf801f03361c1c17d8345088618144c984b907b2136c021820f0616311c1f682328087110c0cd84db133e2a6400f8707068a18144c984b907b2184c185819d00862014119c1b304b6095c318895b0779010e0cd8707088618144c984b907b2066c1a2827305ea1a0c17d84b70886172414d8b2501d204dc1f38043024619cc49c86bb0ec22cd20cec2fb03360d142218605132612dc1ec827b07d62014405819d164a1db43b280e90cb624c411981230036107227dc0c30ff50f9e40e88c303360d142e482fb097212dc1ec827305ea197c3418137053612e41ec86050a2a1abc35886bd0ece09741f385a28467136c1a28605132612e425b83d904ee09ec1f585b30b6a199c45b880b033a1bcc27d876504661982383c6d50e222a641c646ed8c0a264c25b83eb16c60e0236dcbb902451b6625c837713261c2c361c93114810e3622184db0d9e1b44498867707191aae0198031006a2e322e4c8050a3309ec43a438d8886048c1c6841c8a2b21d440e84f997922d7a054c6210c1602a2206c2df1605049e09380ad0ffa0f0617d83bf933e06b2093c645107a2abc093879086e30bc459681b2833b0ddc0ce863105e318143008603060a1b2437942b78ab21032118c3bf07821462056c85b0462200c429819510b202b4184830f061a210400f82ad0c160bc416a81fd0de20bcc0bc80a707da0adc3f0814313ca287c1dc82e518a2215215bc253104502b642981950462200c42d88590526066c22188470efe02b43f080b5090207ec38487150e161d8436b8931068a208c20e827f06ca15fc42a8ac916160dc42e5838083f7120424240ad90a60654118880310b62164149819b1096211c3bf80ad08ea11f423b81fb0e121c5438587610dae1c641a28c1b04fe03b44118381097216c42e482b70c6a145442a41fb90a60654118880310b602b423b847d08ea2164149819b0886212c423877f07da270425a84b910a213e442a855506d6208c355801f0c0a1b0c36686d10ec21b940fd83808d870d1460d833d04fe26143b2871916191aae30582e503e6099c5a644f99006) (q (ReplayFast.packedGroup 6 0x11140278131026e31743b686d70d420d1410f81cb030e065c0f584e8826f0c2419d82d30cb20482098c445009e047c33986790ec2195c56f8c5c8117022c42e808b0036252400f82ad02621ef422c809910a104c64a4801f0116208c18087bd0fc2038405c408b93a2022c06580cf017e26b439683010e99022e12f87da80b7016c045840d10b5022e00d8137011604c442e408b866a04dc02d82e310060b7c0e8801b00c604dc02d82e3066a0b7c0e8808b055a2f9a045c33500b604dc42b82e31006216416f81d10036022c42a8c4102cf113c428413b98462fe209bc05b066a08ca053c05d027630c2052c48f0011016e00d805b014a029c1bd801b00b60294053845912ba04da0aec2cf108504de00d80a500b6029c22c84ed02f20cd4627819c814f059c3ec8561153617ca052c1b306f606cc0c58337014e216442b8337031606cc053801b08b2310442a80a510ba006c098c63b14722142053c1c90036116427680a7026e2472053c01b08b206ac0ae801b08b231042768131014a0c0405341b383160cdc00d87d50fb22a6c3eb84ed18821f6c05287d28317016c19a8167033a062c4dd419d9902200a0c5c01b08b213b40bc83010bee1f8c16e87dc82f3208416e887882cf27543df412f88b22572071c91b0a9e247a02dc30b00b6038c00d885b08b213b442e885101f204cc09f8099025e178452a84df0be104fe05c80bd86021f8205cc0bd0171038e185885b0036016c22c85f107120cd4014840710a203e453f8a17142a137c25f85e1080a04bc55489ef05aa2ce4071826b065e03844114137860217dc3fc411188b230c2077c63b13fd039e618891c815b033c05f8360814b15242be80a4814f17dc3fb40a58bf20cfc507408b867e315202dc7d900b61ef2031c1ff0ac2257409d85031489016e00d825f0fb618ec51c87ce8037006c42989ad04b6062a021c9390ec20ef4593863080830bec3fa401b8082216c020833500320e1c42e87bd014a200c00d806310b20974221819b108e1dfc411805b0086007c302808b08ea11dc23e85b110aa029c36686d10ec219dc5b08380814f18140cd884b108e1dfc1a28c1b04fe0e043b587690e221a1c1a189850ba615542bc8c868117110c0cd86d90115010e02d8041066a208c00d80190f7a09741c3885d00c602944018859014e1f84221884b108e1dfc173860b04ce010c23a847708fa0b942d885770b122154523813f05de066c1a28c1b060a0bc413f86c707021a9432787650b3613cc33081cd0469010e221819b0db206cc021838a80b7010419a8823003600643de825d070e217403180a51006216405384430336212c423877f015e02c405b805b003e1814056847508ee11f420585b110aa000427a86cf0e161d9419e40ad8886066c02180ad0d9a1b3c36a876112621c4437640ad8c0a110c0cd8993096e12e402180b11836197c33f8ba3026e0a840e682e90d7e1af438887650159016e0208335003600643de825d070e21740318859014e1f84305826700b611d417285890496291a02dc387066a010442e801b00321ef412e806310b2029c3f0860b04ce110c0cd80430a9a0b9c3f0825d0f7a066c425877f10ba0cd41a2838b04e2059c11f8a47092a016a053c44303361dfc05a848103f61b6438586c3011502960208335070e217400c87bd0036018c0e040938162039c08740638f7a018c187884110060c3442182ad06120b540fe860b0f7a212c3c0877f05e605e4042808714521a2c401885907da1bc415682d50c160bcc053873d002e208c0f08253143e1f82031c309061a210c18788411046094c3f08859016a2ff2020c2c100c601043fe89ad0b4d018e077844303360fac05784810db2010420687af123e024c04540278616009c12a824f01be0f3c031823b014a01d41988c4881df010412b409394821bdc242408b8886066c0218993096e1214384870b0ec224c4318819d0839019e570867480830fac19a8019133e007c30283d30336110c17d82b906160b042f082ab0552311c0578b2501ca010406a835f0e66071421e84b5022218ca020c093066a00641c383eb133e007c04583d305f611a416080af05720aa4155819b080e1f7406f802b0ff623142bf8c4b01de11d4033847708fa0102077c1f91711024e045833507e60b7c108408b933e0e341f9830b003e0bec221819b07d60ae416085e105560aa40578c4302b22c94355827301ca022c06a835f0e6610f425a84d5159e03ba045c19b08861aac1398b37015e024c1c3801b066a0064203808b01be2d0c00b84751556085c59886b486af0d5c3ff43f3933e007c19a801907a70ae416082a916522aca1c6c33500320b8c3374387989e216c627833508fe17e400c87bd0336110c1c38993096e12e43098335003209743de819b10b20e345114387866a313c1868843061e2104156830905a6006c00c87bd04ba0f4c40181ff10ae078c23f83f3070e21521f9c613066a190c61643d3861a210c1878841055a0c2416a80e505a6078c18983110336212c423877f08fe17e4309833907a60fcc42a43d3888611fc0ed83d31746197c60380490cea19e44a086570c2a143c10f43d3888611fc1e943f3866a2164321897d10ae1674266425d84ba1ef21b8c83d06e21ff210bc217036625a21e9ca110cea24c440385110839) (ReplayFast.packedGroup 6 0xc400d802f0c762c8a018c01b005e00c4203863b00a2019c46284a104de29bc312860900e3162c51e40678c16022a028c58d0142269417b85270c0e1824314403198be00c4017801b012601c400d802f0c760144033801f05f61fdc41b84a104de02842368609115d019e30586210c3e311424788af0b1220da028c01b005e18ec1b5806700a2007c17d87fb1076128413780a1076211b4304868c80cf0dac18782c3009e1114083801b005e18ec309805b080e09ec5ca8067003e181417d80910942027c31281850aee0d140438a950d9a07741f8893910c62aaa048c8c5014202a431080910c3d02a630386090fdd028624e85910c49019e222804f04f62e541b5860b054e188430f84750aee021c54a81dd03b60fc415f80af08be10740f486ff0df6196c499811f022228fa028c4450c16014431087fb08ea02d40338ba8812718ec038830b0126007c17d87e3104a1284137846d0c4a18242c88ae88127182c310861f188a123c2358ae880e318ec019801f00e2208a048c589091e1fba045c61f0c4231142c2848f147901c631384a104de18942c88b4e8067208c173860b12a602a462285890065014625085288067123c523403180361f2c017c01b011600bc01880a7122d00c6017801b00b62084018885d00660c2c43c892104f6131402883450d9a1b4403887610cee007c3028633096a02ac4828abb0259014601789211042155c02d803110ba00cc1858879020e09ec47488cb0f66101c0c2818f030e065c04886af0d661ad435889310e32195c3b38b5d0126076c028801f013e181418c84750cbe2e8c32383fb0546143420d40938aae09ec5ae89f7032e061c08482210436042c08b81e90506278c32f83fb118202842308b188123155c47488cb0f66024400f831513b62aac32f810d04322d72048c05110b902262ab844506d62fc42b9869880e300d4028c7ff054e20fc20f82bf00931ffc0618356806b1b4433b8ba88067022442e4031805e1f6c017885d133e007c17d85f70ffd00be017885905fa0c0441d801f0ff603840ce402f80a217e4045827b005e0f541ed8b2f03161da42a385570d0e236c2dd84fd0aee148a017c02f011614ac00d804905fa007c04980a704f617e402d8031108e1dfc42a857d0aae024457783450b42061c0cb80710c9a11ec30a4031860200cc2be803080671fdc41b80e11896294a018c5f9060209ec02d855715de166c2d080f500e22da430a847b01220d140c3819716a202f43268033006200d45e38782817b03840ac8a528123155c02d86cd0d9e24e438c81110122296c3c140918d9e1c64166809080e3155c13d805b0ebe1d6436b86a10e360d1457c8187032e013c10f803500e21a4c0fa80bd02230d541ad851281eb155c13d882510561dec05e8b690c2a11ec37786f301ea0d140c381970ccd03d62ab86cd0d9e24e438c82cd15f2192c074829f059102f63a9875f12721b5c350834516ba061c0cb84f90cbd024e045802f0092006c05380930afa0c2c42a40938a560c2c423877f10aa021c0ee80918bf209ec2ab8aef0b42166c02d8445009e0dac0438a9503b60fa41f880910c2a11ec37789850c96061c04940918ebe1d6436b86e5068a0e5c0c38036810f284c5f84049805e0c04045830d061e007c02488410fc62094070813080930c3400f8301003601242be808680930c3400f83010036021c186801f055a0cec1898311061e0c242fc830104f614ac02d801b0aae024442387810efe208c3f080bd16d2185423a847b0396012407a80af016202dc209841101e2073c0d1851305a2174439040f58092211c2ab827b0a56016c07a81e305b6039408c86750cf21c643438af9160e195207ac05b08bd02f62ab875f0eb202f432d871b03c62be416d81f501ca1a3c3498ba300e2012408c40bd8aae1d7c35081aa8123258c4f982d301ca02bc0f1816e810f029c156830910aa1fdc16982bb040203541f3402f8bf2022c00d802f101e1f2413d818b0aae044446d402f805e014605e8802805f022c02d801b098a00bc02882fd0602007c04880c9035e12cc41180e1017203c423a855b010d03c6070816502be017c09e873c8193267c3f040918afa04440e240878bf2185413d8aef0b421d4c3af875b0ec21b5c3508687068a16fc0b58091033e00c401a821e80a30bf418087bd0f761edc00f80e11652294a017c08b00360c24186830f003e021c017876f0f06116415682d505a603d4078820304021b2c04281a700a204d406483010ee5021e186801f061e022c02d801b0602021c3df8841038312cc3f14087861a007c184827b0bf20cd415681c100520b54169811101ea078c1018085010e07142be81cd0aae0724244847b0395073642384b30fd1072e18883130cbe1a8c186827b1856174c58384f30e6e1ce42b48719181107262be86150ebe1d643ad86a10df21c6c343821f0b7e0e3c5d541c590aa12cc3fb41c1855a06ce15c87bc8357013c10f419d811a294a0c5cb2f12e22cf20bcc491093e0ad4306801082631f8c11b8b9714a5022e04581311042248448e810510f104c609883010fba2c844014131811602f442c8857020a210205ec99f0519022e045830b1005022e045830b10ad022e573808b1292007c58b805b061602f42a885f9055a09ec3bf88471096208c03089bf01ca))) (q (ReplayFast.packedGroup 6 0x13f42af88dd048a148a011c33504e220f40ab8a53004e08fc52989c90c161ec431185911442050425e840308e60ed446e895f004610f429d853704510156030860b011a02d40c78081061600b443b85e700360c3c16f8055068a039436789310112187c311847509ba138420b4089811a063c185802d10ee0b7c18783450d9e1c6404080610aee20f42c485911442100c46e84ef0aaa1a22022c30b005a0c1c046830b005a21dc2228044804f186c0134045811a02d40c7891b0b3a0c3c16f88e5118e1ebc044827f04ee029c3b687690cb61adc3358091024603ac074865f1236231c3d780e3008a0f1408840a78b3a179c00d84c5061e023410986350b9a180c05380eb0975029e16f86ad0121022604680b5031e16742f3801b098a0c3c16f8055068a03ac36686cf0ec224c410986350b9618043018b2b07860e9a040c30b120600b60078061011a00bc2e285e710d221244028561188e159c2f9818f10de10fc0164035935a2e02016c3ed159212044bb400f801e0234016801b0bce21bc5678061001e00b400d85e710de00c418480810f3500c604684430b8a09ec05a8ac9177a1bfc31583a4805b003c030802d0bce024c43b402d801e0234171827b00c2184c0838407005e21dc187802d0ffa128401880fa805b0c3c04682e304f600d2007c08d001e029c0168acf121900b6053800f005a179448d8903011a01843098107080e022406584a1168620f43d881a304060a9415f85a70a0a08e40ec40cb805a0234030800f1206179448d80a7157202263d8827b0111029e016800f0bca246c48182a500c20234203833506120c340d6860b019619140868280805b04b400d800f011a0b8c13d80610c26041c203802d014e1ff425080fb968606141a286d10cee2a6450140a7817600b6016800f0f6204b400d827b00c20234053808981960cb4195808501121ff425081a3025d02261718035831e00d41a2402d825a006c007808d05c609ec0308613020e101c48d802d035a1a9c3b682fb0dae1ff41a284a1030a2d0a016c00f12361ec4096801b00c2023430580a701f60cb41958085011200b43fe84a10c46224c25e81f2805b182c3d882a505c6051c0c78b0505ae187c31184b5093a123c27083771442050c61483b7005a00ac15f408980c2239446387b10f5e245441e80890ffa0dc425081a316f90226044808c81f7018400780ff01f504be3fe883d06e22df2096c30d035a04b4184801b001e023403080a701970a940838407025e13f406588dd057e101420180df1126237a097c2a50c1604bc3fe84a10e62188c2b78a2104ce20f2097c91511ca231c3d78089816a155c222836b1752022433a81db03ba24c438c84190f120fe45ad412d861a06b4184801b001e03fc0308309014e003c07dc60b041e074c07d80fd18920a9441e8a8714fa14243a482bf11ba035426840ff80c2182c5828623093a123c07f8a208197182c2508731032a29bc51040bd91c62332053c903001f01840078079011a267c0d6830d05f62b3c093400f811a0184152802f0bca267c0d6830d014e041c007892905b1029e3ca8079159e2422030c33500c217942f380cb10b6210442b80a710062ffc0318642814f032c4d780610bce032c42082ad017a0234171827b041e01842f280cb10ae216c42e85c3088a04042ad804f10a6029c42a857d06d6144c54a87210e3e1c6c1f886d70dce1cec1a283970b72061c2d08036817b01842f380cb10820c2416a80e5011a0b8c13d80bc819701842f3830b10f20c0462340bd888a156c0278136811b02342e185c50bca179c09680bd025e216c420885710a2032c07c845100f230c42f983dd10a6317c42a83830a7211041f6836b032606ec4f784750aee2682097c08d0bce0c2c4cf81ad05f6311a05ec08d0bce2c4c096808d0bce179419a812f10ba210442b885101f2114409980bd0bc20ac432e85f1158210da097c12d011a179c1858879060207045da412d811a179c55f40cb90b6200c42b83e510a102f609f8098815b03e422881330be6026405680bc811b04b4030802f00361f643fe81af094220f442d80cb151608dc44d808c825b02ec01787d910b600bc53241198ec224e42d081e9099104162f2810481db0a1407641178b3616b2088c5e9124d043e2af8214821b182c2de40218a9e0082084c31d0e0103d622581c281a30d6c0e740bd88a21faa007c2af001d02e61e685748157114406840838a16020a054c60b0a3502961528b64813f2f241644091831e02d408e408d82ca017c3a44061805e248c017830105fa216c0d6803186e2294a017c02f0062006c030863b1859022e2c78587148d01860178031003601842278c40810f158c5fc813b02ee06e2030c851189e241202ac18f016a043a018c031003618ec51c805480b715b42844055803618ec4288833057226b405085db0556187c31087330b120292018c03110b200c44d7803110aa217402a802f0036016c42b816712b9016e2be85f9005e016c295854909e201843f28c5d06821db43b287690dae196c38c89410cd6144c30a89830826103c0f1822e80c30c3c19c8841055a315202ac85d005e006c02a87bd025e215a02ac52b0602208c3de87e108b201840d780b9026a03c402a81790e79019e4d68051811a0b02018c99f003e0bec5da83fe805f) (q (ReplayFast.packedGroup 6 0x91c1e8402f866a006c01780c50bca0a9448c8597145e1f1c608401d8066009c083801d0082014c02f88130896025404980b280a7010400e80530066009c08380570896018c04a80b301c60e0c42c80ab10a502ce22580c8812b112c31d856709322f34016851e80c70074020803300ae112c01381070f4201e4031809518720e242ae84fd1386231204ac44b0127054c071406380f20ff406088dd187213f41c4405780c2009c019801d008201e4171805300c623d4477827b0ab60fb4055819b00ae0e0c2ce805d11e5018e18580c4808301044018041004e00cc00e8079020e017c40980b3035a112c3d082fb0fb9017e00d881c8083009c00e80530066018c02f81ad0082216406c844b01ae272c0578bfd10a50106049844b0f42010417d87fa8083013c22587a115da0b8c083827b068a1b4433b8041088e02ac5d783831871024e62f809311ea0314152809480bf032c06c844b00be216406bcaed05c609ec1a286d50e22214c22380ab13820e0c06b40d998be024c42c40cb820e0a9c04a80b388960ff42e382a70c160c2c15f8c39104e134c1c4409598be024c489890b11ea066c171802f088a03141b585c513a22dd4057865b1121024e02782e3003609ec4788799116223bc4b4819b088e0fb423186d3126e222c02b83690a221a1c25c84b7038e174a031c01d00f200ca00ec03300c60072016c5d90c0e1824016406390a229d418580b310da032c480401d80a600cc0138093035a214440a80d900c600a462f801d00d3101c02a401d809e0b8c57680e7126e0d1403486cd0da21b543b086770d361c441428123175e087c00e88b5120221b454783f1012a23ec3f9814b09b5039e13d890081b300a416c845304de1764606409390a2182c0498bf711f6240440a85a517f9032e40a810511fd024e428830b0195014e0138033061a06b4049810700a60fac030844b018201e4064cc31071230e2060c3fd0896182c156896109fa0e24060849901b1024e30580c907d6014c030844b07fa024c07a40e188a613b2064c05307d6182c187806108960ff4049805f07fa112c420880310a603bc42c87e10102317c1f68bfd07060524064870c80bf0ff42e3860b094e05a4048862300be2f32049c63b0481017e24685070b5d014e1f58850808f036c06387488067093402f8033066a024c02981ad12922344017804711f1014e4cf885c8067017c02980f911f200cc2b18959012500ce02f80f911f2114c0298821006621e4490810501cd00ce02f80f911f2114c0298949035a0ab44828033071213f4070899680670ff44f08033092e2d6443f8864806700cc06c40f980362482078c0db018e1d42077c44710a5038e1fe85c703a903061fe85c7055a0e24060897517ba2b7405184650c1e2f3412185e30a020d72070c3fd0bc6183401984dd085503661fe89e110ca18fa021c5e70085035e25a8bdc8197212401788ec818b006c46a802e8123024421340a787aa0f5c053405380a6009c083805f10ba024c225830b01120e24062895d10410316013810700a6024c02f885d061602241c48879066a0a54468844b122e031432e40c9888e013c33b86e515c6255c1cb40c58ab2009c027830f08960ff460689210ffe09ec0c783450d9a1b4434d883f043e078c06281ad054e294c06d80c714c61d32062c761127217f2049c05f120901a6034812080bf014c19a82fd060206b4049899f10461f8402f80468127267c428405f81c21e04229849b012610040aa873d01ae017c0788163073e0bb2056c24317a902ae13d8aa1144a25a2053c4d917e60e62049c49b12fe02462128243018a0d72046c85712ba200a044c44b0ad5020622583fd1249018e22388fa80c3213c00d885880ab0b0415c82a91675014e029801b005e21642f38aea80a7213c47c883105fa0c0444287f114a6038459d402991da006c48040278052009c42d4023804623da019c5d90c1a183c016c3750849009e014802d0066009a022c0af049100ce19a8045003200cc42e8335008a0064428863b131501162f285e710a2215c05588408067208c5f383010fc206bc066849b01e100c642b80ab10a1009e0148027109d00b63de8029804e0cd41858029006223dc43b80d30bce006422a8033124600b45298ab8806700a40138031006623da018c029053200c2019c0d313e500c6013802906160cd443585e7003200c407788f880632ed418084b3019100a601387cd135a00a4160402d81b2129c52584268053036c063874a804f009c2f285e70052216c3ec8903123621dc07c82a5134500a600d8859004e179c2f2801b066a21d401482a50fae24040568918804f00bc011c91f0037009c00d800f011a0cd4011885b005e17942f3885110ae2104016806303fe15842cb8853021e0fb42cc819b10aa155460f8056805b003c42d802f011a00b4007885b005e179c0498060804f203400dc00f004e17942f3885110b6210442b801b03e2257200dc08d004e003c030860b00361f8442d826f005b04044294027805e003c42d401b8036003c42d802f0bca179c420805310ad008e0078061011a0a4c428885300f2216a00dc00f00c2216c01788030062214c31d8032801f0c2c0168307017602340a3804501020c2c01688770bce006c007881f00c2041c2038023004e24542228054804f) (ReplayFast.packedGroup 6 0x5543a54157940e1cca0aac7b1020217c43d8410188a21cca07dc003001a002c39e8003001a002c389873301f603fc039807d00f6266c3a884430e0a0034001800b01fe1d4400a83ed003a0df4039807d00f6266c01f803b0572177c2ed85e10796149c4d2843d0aee1d3425a847f0bfe1d5207dc00d0016000c039807d00f6266c39380150006002c00680a505c203fc3a8878b0e5a1cf43b1874d05721c142ed80fa801f1e9c080800e80a714ac02940438086003a02ec05d001d054e136800e804b00940074151843a003a0a2c52b040d050e4ae800e828308ac007413f8a56317209ecad1001d04ee60a800e826f2ffc00741359862003a099cad5001d04c639a800e825f0804007412d83fe003a095c52b0ac904962ae800e8243158400741198a561d5a088c545001d043629f800e820b150400740ab89fa003a054c97d001d007600e87b10152113c3cf40a9801a000c00580f5003a1ec432085f0803b00741e483cd0f6201f403d8073015602a44cd41018f6200fc01e88ac81571eb400e800d0006002c3a880ab020204143da85910ef904163d3801b0f1a00f401c86130ec6164c4d38778820300742c7877c81571ec43b881010155040e1b5844108fe1a7411e841481570eb403d803f0076130408240a981561e7a00ec00d0006002c07a879f0f6202a43bc800d0006002c07f87ad075e0eb403e807b007e00f401c803b0b5213041928c1517ba11440078775003a167408185eb045a0a2c3be4103801a000c00580ff0ea21eb41f680a90ef21ec461687a7143e0084396857d18c61ed207fc7b10f3e006c51d878c81530034001800b01ea1eb41d783ad00fa16a43d88103015203fc51d879e81ff1ea403d84c101fe1e7a054c0a9021a1dc2082c43b0f3d02a63d880a500fa01ec039803f001a000c01d800b05c204143d3804f0f3e044421f844b089e1dd43a884c107da10f45c285dd07ee29a405487b508fe2532088c7b10f3e01ec01f803b14760c92086c7b100f600fc01c803b1372130438b879e820b02940f68bb10e561adc00183bd0f020f2c15c4103807e00f42a385510a861ea2080c4510f3d03fe01f803d00762922052c0a50f0103ee13386210e5212541dd40f9801a002c00180f4814b1e1400180a518b503d600d873e808b01141cd40c1833206242e940bd86a20d3414782968143182c31e8620801f003c42b40878342030411d815104a101fe1fe844d084d003e00780f880ef0c7408c405b8c0a261a007c00f122226b416082b90bbe0aac397802b0a4a04140078911135a2464088805b121223cc07d80ff0616082403b891a80b71314086403585820ae42ef80bc801f20e408888f3123603ec007891d01fe2e7448486dd0df21c345c78918801f246c07f811101f6051c4d6850b020e003c185863d006a23fc515863d0c42187c62284ad00b6119423385e300a60aac5f04035814200d4310861f091e16242ea40358c12181c2ea400f81fe246c5cf80fb006a003c07d8111098a041c0a38911135a03d4185834b013a06fc03f820d11e6246403bc107061621cc0438bdf1035003e08888f301ea1ea408181210faa003c1a3853d07c624640d487f9162a2422007c0f50f52003c0d087f90696246c01ac63d133e040448e400f86960b04090811111e603d400781470069003e03f8077037e003c48d4121820603d43d481b705120b0406780bf025607dc3974103820603fe3ea89ab01fd040e48d80fb10360c2c43982e1020e20e408888f301ea1ea40a38103022223cc07a807700fe0a1c0df800f069504464d6896f12ce1cba07ac34d01ea03ea082c563123503d608280f5123903fe4d680fe821f120451a410d973e246a082c63d1235040e175878b1211040617f888c801f1904452800f123103ce38d80f281ff0b04067872e81f726b45c082c081f3006c45240f585fe22344cf885681e715f431b40ef84ea09f417a40e7880a03cc21c405995520162051c52d0981004e0518102802304940518bd880130eec009800900220d741b0842481c718145b740e1891618543ae80b50dfa107206cc04b03320482013c55916e21c6449882b7112a02c401340d7816e2942068c5530355032e38e8614813309f413a8984803303440658019113e213422882a50131034605f80cf0e7e0aa406580190bca227c42688a5040227ba065c0d1019622aa068c63b1472227a065c99f10f60bfc2fb87e681932cec3f840c584d60892060c1a104760c8a05dc6250c42182427240b3875a0ee42ca40ab88962f3204dca910c3d025649d89390b3a15440f6894e8127006c45f883c80f3099c2d5861e80c7112c4ac8c41102215aa030c57d11e1017e22588fa80af1254523402788fa11dc209802680a70e2421e4033828a0e5a016c8d3116a1e744c24029965e17e4474402781a2145a011c6090021007600580030e95006e00e885b0046007400d8033066a0f0450e87fc80470074011401b806600a400e87b1004e041c48f801b11ee139c24c8449015a10940298a6f005a14041ba809b097a27ac3c74053803a00a4019891f0036139c47b8449181a1ff424c842511660f24311860b017500a6481801d80660074014805300f203d2029c8510052007401980e101ea00a4017c9ad12de0b0406d87328053018400e8029133e06b40178aa50083)))) (q (q (ReplayFast.packedGroup 6 0x1e4c304862102d601e43f8819111ee188423a88f5133e221418582c110d602bc2f8843f062e281438487150ec2196c56381b9026e204a0dbc055036e1fc20dcc2e1140106de4cf82ff110905e60b78179004106d613480208363006c44e41af88e206320d4c2e11709068e3eb8a07120106863dd80ef940e20ca014c02901dd02660148098804f00a4013417180521aa2089c0290225048e0148282820b00a41ac40f1805205c2069c0291695030e01486f2817b00a433340a780522a3a01bc6f50df61d84334803680df2664616885a80db006c30486070bae184c515899915e62644523406b940e2142026c0bd10a100de18c831b07da0e441cd804d006d017e06180d5003626b439f402d803620a2014c8e5005a233c0d188e900d6017c078847f088200a202fcbfb00d6029c2a3802d119e068c47483d707aa017c407806d08fe2d9c38686e511a60e64503804f0f9101ae03580f100db06842f8406b8b8a029c42581a311d200b446783a307420e74037806d00d60f641ea847f08822d9c27b870b06d624c43d28a43024a02bc2f489d110cd029e42581a311d200b446783a307420e74037806d00d60f641ea85ef01e211fc2208b670e1624c405385c10b8a220c3aa84f714861e942bb8365015e05dc29040a78bde068c47485f9005a233c0d188e907b20f6c1ea80f108fe11044ca405f805a233c09b8c2d00bd00b6469884b035200b422382990f9100b6472844b07fa212c0d483d707aa00b4069897900fe10a42a3847506ca2c745b3402d91ca112c01681a311d21f24053880f020a17ca053c8e5089600b4027896b034623a41eb83d502460e62016c8e510960e8c1d0839d00de01b403582990f921794016844b0286203c02781af0352239442582990f92111c1d183a1073a01bc036806b07b20a942f989510a8e2d440c880a6835f179c43341a9835203c6472815f01e106a60d488e483570ff40d841a9827617c20acc1590be1069e23a86208347212c1ec83db07aa239400d88990c7a0ae4185899f145a176c43388810a8e238430f85e70c0a15dc5e141a182b2234a0cfc63d015101de2f38076820b0414090404b888e012a06cc44701b1038e2f380e280b7179c02d419d898a11720cdc4c5037d065e26284b0832b13142564193898a12aa0c7c4c508b5063626284c0831713142614187898a12ba00bc4eb002d05e60de801682df06a400b416b891e005a0b4c4e3002d059e24b801682cb128400b416388b2005a0afc641002d056622780168277114c00b4129836a005a093c63b002d048e1ec83db024500a65b387090ec200a202fc05f11b5048e37087610c5d04161ed83d707aa151c2b188e111b615f4278872281e3006c44c40bb8c7a30b202fc3db07ae0f54278854b06d63072021c3170085005e4298017121900d62808072804704d462b805c802f005c09487d0802f005c4838023024a017c01a40238046242c185886f01370b845c283be8047205c00b89070ac60ae4160830b18ea008a00bc05f11de005c082890a80bf026c4d6805e81370aa407882c080bf03c415e402385520aac3a84017802e006c4504017921a243c31e80bb121a243c31e85f1024e1fd43e8805f11de02d421f802308ea214c486890f0c7a0cd42f780170ac60484483836b083a1bec4998a190aee28ac04d4017921a243c31e88530fa2017c22d85ef0a8e23bc21f802308ea049c3fa88b911ae205c09d82b9133e0c2c2ed85e10556007c437861f188a037c2bb84ad002e11940918907015219b45ed805282470b8402780b506d6107444b86f50dfe1bec49c865b12660c5457c812282770b04429405f80be2432011c90d121e18f40114127989a214a091c123023e063451f40238c42181c01188348177281c47d402381760ec44fe86210ea216440114105888a17e42be836b01c2049c42940bd908a28ec42940a3940a2fcc550408181462564408844b1882262c040801b185d028e22583fd12b2262c05e8c41102215ac5ee80f7003630bc051404b8096293a05ec44b12b220444ba409d869a09840b9809d0041000e00180bc8207000c1ef40878006021a048c003012102b600180ac800b000c0024101800614f207fc0030c2103ee00183e281f3000c1f040cb80060682052c0031795021600183b280fb000c1d4407b80060d72039c00306c5018600183b4807f000c1db403d80060d8201dc003075500e6001839e8043000c042401d81560494292400f80c223d2006c2590871002e23f855506d615f408185cb0b9e032a001c03b001e1ec4006800b000600f400d873f01fe1d443d6803907da158c393801d014a0b0c03e807b00e600fc2f5859d0e6630e44cd80210aee15f43a6870512a60ccc52c403d801a000c00587b1020200ee0068003001603fc03d803f00760c943994039801a002c00180f9001e00f401c822d05161c1200ec00f0f6201f401f803d024204ec08285710b51003e0078003001a002c39987b1007e00ec2258974801f000c006800b0e26007403e807b00e6266c07d837d01ea03fc3d8807b007e0034001803b0016003c3a5873308a20c92007c00d0006002c3d8863d0e9a17e407f875108fe02942f3801507da110403d803f00761d8c393800f0e6616744ca8325096a17ac21e8b730aee05564b98c1881f70034001800b01f6) (q (ReplayFast.packedGroup 6 0x12c1c18153085a07b44a780d10c5a023a032c8550efe211c02280430cea24c43398761035a111403f806506da035c61384750a522172032c77f108e011402186730ec2215403f86790cd219d44988677009e11142f3808d063a0c7c03280bd04161b7c0f6838513e22162046c5e705920b14082809f053e0a740f480f115922c2c3258681027101fe2f380b70162019416482c5085a17340f18123021212e431c40658bce0c7c069812315c9010e02784450bce036408f8b6b016e02c409182c500860b2a026c36b0bf215f434e86150b9e03cc3ac404580360132019c06510aa03b442c857d0aaa00c43de88470efe002c42785f90166044c241847900fe21042f3808d08ea0a4c1f688470efe013c019804501822f0a03fc85501da00c43de88470efe21642be85f90016213c059811308f2121c3f0848308ea0a4c1f685550286200c0278033008a06240cc85d310a20c9c1fe8935179a0c2404880a5025e0b4a022c04f088e0fb44e087150e1a196c3728045112100ce23a8447096a214426583fd17ba10dc5e6838301ca0d94019403190aa01fc2f880ed10b20194005884f0afa17e4059803080ff01ac03f806582be019203fc85500d603b442c800b109e15f430980cd168e17e40598143100603bc42885f91082179c005884f07da15f42aa807f07fa10dc07b80f908ea18543ad875d0d0e1c442db8a6d0c5a09c461b84d681f30ff42138011004a01f41a440ef80ea062c0c683ad08ca06aa03ac075034a060402c40cd819a01ac076c01b13310336184884110aa006c422806b02be21642f385f90afa002c42780b30286200c428807f8016213c2be85f9108e1dfc07687651282185423a848700fe03343f040ed87da15f42aa85f90c62297c2d084b5096e12e45ee838301da16fc3608369090618543ac86e50e360e52076ca5f097212dc2fc86310b421ce439d89410dca185424184c7139e03b2059c8591832214439b83fd1465019600d884480872f240694021869a0d44331817f04c60082020c293008500060598247046e26b4039872706be00fc03280010e9a0104090813c808315f42ce85ff05820c2c0578b3b16522e5c1118b8308fe102407188070ec9000612389ad046e1c9c31e86c501f230d431e813701f61814184806504261da43358bb103de1d9438c89310bd213c411b89ad048e0d4c365820f08ea129c02082a30d22110c06b80011599019612389ad046e00ec0af812900722fbc09b8351061209c414581010fca01940bd874d02ca0582059c7fd0166057c0a340b385ce1f8405987ff029e26b4077414f8fee002c3f840b38ffa18f4605863d0166051e0ac87f2816718f436289ad01de0f3430c8195016618f462286210a620a2c1858a590e520d440ba86630fde066c0b540ef92de259c39640bb82fa06ba04ec5010566178a049c06d0c41020e04e834a80f30abc25240259046009413c8823004a091c3ef4025804a20fc411807185fe0efa016c181031900960168613012620f4077802500e220dc41180bb0fbe020c4008137135a0b040a388310dba1bec49980791431051e4b780db0e09020e01280ef01761f7c41e8071106e184c049804f107617c40418481016a2a0205dc823028e26b41238b98810720c4225883280e320f405d86130126053c3ef806d01de0094400816d104a0b84310861f010601c4249815482db0c2c411415593d220c20a7c06d0c3e188424a80718b0a01c2077c83d173600b2012c83d029e05b40a7883b012603bc41887bb004a200441e801b02de20dc01185f908fe20ac3bd85e50b3a05542c0857b106619b422083ed08a2265425a84b7187a10ec21a8a7f01862fd407283f7104a1b2439b87390e8207b40a4c93912621c441678a4302920c0a0aac5f902a905be0a7809301de05cc418414f834220f2077c7bb0532208a049c093107d0096012883d029e158c41b88110a8e006c414816f02be03ba0b7c83b0b3a17941f6883308a204cc41f857d001617e44188ad31785053e41e814f0126065a0a7c83d02de20fc0a78173106225644194197917620ca0a7c837107a077c4194025907a00940118836804b20f40128831024205bc0a7883f02e7002c41d416f907a058c2fa816d82be00b20a7c093026e20f2023c9ad008e0b020a5c4b50ea9037612180dd084d04ce31e85f0801300fc030803b032e0022052c02b014904666238840813f2f2404f82c701d20794323410d8516158c1278227023204ca084c12501560432065c5e105560032064c9d712e22b1a007c00f106100e61a5834d02de0402007c0390aee26b416084cf1676032447c800f0572177c15585270056037a064c03900f315dc6054039807206c403c80c9102629641458096819326b426787cd05c20c2c435403991ee267c44287991162181400d889d135a23d426787cd036a09c4143828b00fa204c01c8085069a21ac184829b0bce04242f7854715de166c16080af11da0564065867d0191032e33986790ec21a1c02d83ef0b7d00e613888f50c0a1e6445881850072032c0b781730fe2258c435829b0bce042418b8b85015217c44788c5f087e013c1f685bf152a1cdc3a1874106de24e43b0865b0e22053c0dc8a05029605b20dac01b113a01e41a5809786a20954127809702ea06d203cc1b711f214bc3e685910b12) (ReplayFast.packedGroup 6 0x1461d8802480970a2c01240458b1a0092021c92100ce01c43fd404185c21e2a013c91f0082009a01fc91f004e00fc3eb802f805e2162020c15f008500fe42c80670ff600fc0208c2d1225010642c80670ff600fc02188590082019c3fd803f026e0cd436e86fb126628642bb80251352025c52c404382b2240201bc03717822cfa020c8f50102240201fc91f003630ec0388858806f318c30f86070c122d4a018c7cd133e2adc3df87c1062e00c43eb882f0bde151c099843f007e187c2bb81a707da032409b819f0f721f4c1b58037046100fe2ed81b2807718f401d401f803e0092018c0310fb100ee00d87c28063049c01840338aee149a017c9ad0a660b02013c01b114d008631e8107058217c45158621188a187c210818f02d617ec2c48832803f01b44d2401780321f0a004c96f01e9000e4d6800302be005c4b78407058201540044017935a0082001c003002e007c0c381690be1007e0ad82c0802f262c0174003810a0d44001834d069e01f40c1801f00d2009c0b3813b07ea005a013c96f135a0b04004c0db0842002200fc9ad003e00860c382370582035401d80610325007e0428021135a0d441458287040a000c00f815910da009c590823705c2014416080d500e600fc1af8b8504ca0442013c7f319062412010c691030e000c010834f06a20a2c013803182b21f3a013c16300b1008e42d800590b2011400287bd10a211440188c41000a1ef4011885108a200c433680e7004e17e400d8845100600cc4278bdd07fa05344ba84b500ea0de442080e51622063439e81ed0eda11bc35b809d02b900ce00287bd00462144228859d0bca19b401385f907da006c423877f088211fc4ca84b5096e29fc21d8435108203941fb81ed0f2e16042bd8c3d01862fd436487370e7205243a04023804e00143de8033012a115c427802300162152019c027000a1ef4054893f10aa002c4274027803600143de899900d500161f6801b108a01943f08005004e200c019885d133204dc07d854f061203242bb861f18c62d3a019c0271006001430280650fc200cc42781070036211423f800b10aa010c30a89410066213c23f80050c0a006c422810700ca1f8401388030016215402186150ea6158c39c8c1901560104420812d0281010e2bb894b0049009e00286050066213c149844707da211c3bf804f0ab6009c23f800b10aa010c1c1805d0bca16744ca804b07360d9c1b680570e161ce45c88c190b3e01fa02bc47f07da111c2f2859d132a12dc25c89311282230430a857b013205c40f3806e809711fc30286e10dc61b943b089410e1a0c645b48615172201fa021c47f088e2a8405186e30dca06244a0870d0e762da430a85350af6045c25b809917e9009e03287e1003621744cc802710aa04540368093188a015a013c55b009e001430280650fc200cc4278293088e0fb400d8845108e1dfc1b5839b004a1b8437586e3020624e435d87610cb6009c5b8884101c6010c5b581db00b60a6c03b859b01d22b2c25b864916d9001603287e1003621140d6800510ba2664050860b0952125452380298e520092002c1ad0066213c149807910820014401855b088e0fb4423877f08fe002c42a802900de07b409281310d661c3c37d804b1722035c05340298066213c0d6829300f22104002880300ca111c00d88470efe09f413a8083009603ac01486c70605020e23f85f90d5e1ad44a0871116d2185429a807f8af62a9a03cc0051006006c42280650fc200cc4278293108e1dfc4e38321065220b40f180831332002c42a806f04e20d24012808b010d01be23f85f90ab6013c223821f0d321a7c34d89410e221cec5b48615022e2fd2002c01b108a01943f0800513320a44019884f0016215423f85f900362114149844707da211c3bf884100fe179c04686150eaa03ac3a987590eb61d7425b87610dca1a1c3888c191722262402e818502160e0c047839280cb00cc4278293088e0fb400d8845090202d44f4810f143e0194401870b10aa039403782ff100e06b42bb8025138e0432019c851088e041c1f6844b07fa027c04488430c0a262c01980a5108204d433685e50b3a2f744ba84b5030226540c6847508de037403c8090814b181414989db062e1ac43b3813f0269027e22580e512ea19b42f88095826a00ca044c44b0526006c422898b011200cc4208321138e0ca41568959026a310407e8887028a2f7405d82f90319022642880890dc2112c0198135188202544014089888e041c16180891542200c05888510cda1ae41b2809e8113041c1618383014a200c428844b18820222058c955028502961f68447020e0b0c027855b07360d94428809f88960ff4374404b8586006c42288470efe101c022804b133221640058855011a200c02186730cf202543348aa302a502361f6847f0bf211142f382c300fe18543aa87530ebe1d643ad875d097212dc3b0865b0dca1be4343871101b23064502805d030a0e0c046808f86ce174c31889fb0b750236222837f184d01fe2bb810d004901960c880b5021e2ee408e404b808a06b400d88450096200c616800510aa1f8458a88588097011422288470efe013c02186790cd2012c1b5855907360fb442c404b8efe211c02280430cee1c3433c86690cae19cc49d8445080e2154032804b0ab62162025c20f0586))) (q (ReplayFast.packedGroup 5 0x8415c85df0bb6178415582a7054a17c42f781ad087e004c01887d300221d2c00487db015200ac2ff87d7031e00cc1f6814b00a5004e00382b905820aac4d680cf02ad000600385ef020e26b4001800f0582008415c85db0002002623a847f0c42009a000c00d133e06b415c85db000e17bc004850b0042000c0078443020e26b416080af002e004c30f862115022c5402780010171005e013804d008500261df8003000e003c00b8021058200344d68c4b090202bc4898191140a1c243b085ef0032054400482e1061621c200cc12b158e0c2402a40178042041c0018007001a17c40c785ef001e110c4d682c10572007c4cf80a9061617841558027008606b42ce85e5002211fc2ff8053096a0fb44ca400d8036003445582c100be00dc1df400d8006001c007801b0042229c00b801f11460b0402f8028800f001c00c830b0019006631e8007061621e40388118801b006c4304007877e001c006801b002d00360068007058218f44d68b29003226ac3a682ff0e59006616089ad16521f6c17f87b6801b001c16080d5019e1edc01d82ff0fb5001e00d8007114e18f40214007803a006400d82c1157a003406a8021000e00a658a87e6800f0074010801905822af400680070c7a002c58a8048803b0b0c55e800d0032007400d80070582312c451863d133e005448b401d85720b04015801d0042110c06a8007020e02bc2ef85250a4e17ac3368577008a032c021802708fe201c3858b8f0fe5006600182c1157a003406a87f103620cd44cf8beb002b0bfc0d6400d820e0b0c16080030042037c4d68b3b00f60d7c01e805f0886005431e874d08fe1ccc00685eb174201343934009940a2ee44484003800626b44b380088007000c31e80291316006424984a30bf50066001863d135a25bc4c580510e65000e4cf89ad0032000c15c896f0582178406d80ad08961cca00cc9ad0036008400c80690fcd006600b88a711560064243819100720a9444f844b0196018c1c180a3101100e615e80db018e03fa013c7db02360122010c03f0be200fc0b1804102b20b0401387cf00422412013c5f9007e04ec0078163087e26b40ac8039004e15f43e7836b01c21fcc11b88ea808300fc00d8040807300fc00d803900832bec2f84039858200fc0ac88fd007e00e40ac801f0152267c18581ad0be2010c0b187cf102a06a443640398072012c1a8817914ae0312014c607005100fe1df801b024e057c45582c105fe017c3f3403785fa3162012c91f1242006c61d8013804a00dc3fd401180260044219842f08622e9a012caeb123e007c48981a3007e010440e40038006009202aca590049) (q (ReplayFast.packedGroup 4 0x177c155863d003600ac3a44015800e0062008c001124500360178003000e008c3368901123e0034012801111e9001e01180070027000443b40078006001c009802301360082003c015000e008c183800b001d004e0118001123d001e0038003004619b400082b90582178400e819d1256240a008c3fd0896004c4958426801300e401a896f00120042002cbd70007001400b80030045005e0188922800700e40198623004e000c1e38017058100d601c8037000600e4019896f0c4601ec2118a8a802300d4008400b80160042004c0090021000e001801080730114008403791b20042019c06d0021009e05580108037149c008c0110036007601380228023001448f8033002217b458a801c80670084011401b800a23da008c0050036004401680318bda005600a899f004500b601180010053075c49140278002011a009ca77002610d2003c0070045008600080070fb1007e00d8011802222a200ec8550002245200cc0051245005e2118c6e802700b421c401180022112003c703135626b4003400f8002207a006c15f02b1002e0af8c2c8013036c0bb88d8800b0004002400780021d22001c0450a4d00061608007135a000406780bf02ad000600680010012000c003800f00421f5c018800b0fb50026000800d135a000c003800f0582) (ReplayFast.packedGroup 2 0x1f00460c2c00380190002008c1b987030c7a26ac4d681568003008c009800d000e000c01680230022000401187d9060e0b844f4800911ed000e0038023001e000c00580288007000c011899f035a003400287690d0e30642bb8015006626b415c82c10c3e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h22 h26 h30 h36 h43 h58 h60 h63 h64 h82 h92 h100 h120 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3980 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,(R u121 Z2100 121),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u71 Z331 71),Z4054,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1205 u22 22),Z2342,Z3445⟩,⟨⟨Z541,(R (R Z4143 u43 43) u120 120),Z541,Z541⟩,(R u30 Z1516 30),(R u121 Z2523 121),Z3752⟩,⟨(R u71 Z749 71),(R Z1762 u100 100),Z2767,(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3997,(R u65 Z62 65),(R u65 Z62 65)⟩,Z996,Z2156,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z410,Z4072,Z410,Z410⟩,(R u57 Z1253 57),Z2371,Z3515⟩,⟨⟨Z571,(R Z4163 u120 120),Z571,Z571⟩,Z1580,(R Z2588 u122 122),Z3783⟩,⟨Z787,(R u37 Z1879 37),(R u63 Z2815 63),Z3925⟩⟩,⟨⟨⟨Z141,(R Z4017 u26 26),Z141,Z141⟩,Z1060,(R u36 Z2234 36),Z3309⟩,⟨⟨Z470,Z4094,Z470,Z470⟩,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R Z2432 u127 127),Z3596⟩,⟨Z644,(R u30 Z1620 30),(R Z2644 u123 123),Z3831⟩,⟨Z807,(R u37 Z1908 37),(R u57 Z2919 57),Z3944⟩⟩,⟨⟨⟨Z293,Z4035,Z293,Z293⟩,(R u71 Z1161 71),(R u37 Z2285 37),Z3385⟩,⟨⟨Z490,(R Z4124 u120 120),Z490,Z490⟩,Z1402,Z2473,Z3652⟩,⟨(R Z702 u94 94),(R u101 (R u65 Z1703 65) 101),Z2682,Z3880⟩,⟨(R (R Z890 u22 22) u26 26),(R u101 (R u71 Z1999 71) 101),(R u121 Z2944 121),(R Z3962 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,Z2119,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z339 7),Z4058,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1213,Z2346,Z3469⟩,⟨⟨Z547,Z4148,Z547,Z547⟩,Z1553,Z2537,Z3758⟩,⟨Z765,(R Z1814 u100 100),Z2788,Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4002 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1019 u82 82),(R Z2167 u122 122),(R u63 Z3229 63)⟩,⟨⟨(R u65 Z430 65),(R Z4076 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1270 121),Z2375,Z3545⟩,⟨Z577,Z1585,(R (R Z2593 u82 82) u122 122),Z3791⟩,⟨Z794,(R u101 Z1889 101),(R (R Z2856 u120 120) u127 127),Z3930⟩⟩,⟨⟨⟨Z158,(R Z4021 u26 26),Z158,Z158⟩,Z1106,Z2250,Z3321⟩,⟨⟨Z477,(R Z4098 u60 60),Z477,Z477⟩,Z1364,Z2437,Z3604⟩,⟨(R u30 Z664 30),(R (R Z1653 u92 92) u94 94),Z2648,Z3839⟩,⟨Z811,(R u101 Z1937 101),(R u57 Z2923 57),Z3949⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4040,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1169 71),(R u101 Z2310 101),Z3397⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,Z1473,Z2485,Z3658⟩,⟨(R u7 Z710 7),(R u36 Z1724 36),Z2722,Z3884⟩,⟨Z922,(R u36 Z2023 36),(R u57 Z3014 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3989,(R u65 Z32 65),(R u65 Z32 65)⟩,Z976,Z2130,(R Z3155 u127 127)⟩,⟨⟨(R u7 Z343 7),(R Z4062 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1225,Z2359,Z3501⟩,⟨⟨Z558,Z4153,Z558,Z558⟩,(R u63 Z1562 63),Z2560,Z3762⟩,⟨Z771,(R u36 Z1839 36),Z2799,Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4008 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1023,Z2203,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z444,Z4085,Z444,Z444⟩,(R u121 Z1277 121),Z2379,Z3575⟩,⟨(R Z596 u92 92),(R Z1604 u127 127),Z2616,Z3820⟩,⟨Z798,(R u101 Z1895 101),Z2866,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z178,(R (R Z4026 u26 26) u43 43),Z178,Z178⟩,(R Z1126 u94 94),Z2259,Z3325⟩,⟨⟨Z481,Z4115,Z481,Z481⟩,(R Z1388 u92 92),Z2450,Z3616⟩,⟨Z680,(R (R Z1658 u92 92) u94 94),Z2654,Z3868⟩,⟨(R u1 Z830 1),(R u101 Z1941 101),(R u57 Z2927 57),Z3953⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4044,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,(R u101 Z2317 101),Z3425⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,(R Z1495 u94 94),(R u57 Z2490 57),Z3666⟩,⟨Z728,Z1729,(R u101 Z2738 101),Z3896⟩,⟨Z935,(R u36 Z2030 36),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3993,(R u1 Z38 1),(R u1 Z38 1)⟩,Z991,(R Z2141 u58 58),Z3192⟩,⟨⟨(R u71 Z365 71),Z4068,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1235,Z2367,Z3509⟩,⟨⟨Z567,(R Z4158 u120 120),Z567,Z567⟩,(R u63 Z1568 63),(R Z2566 u58 58),Z3776⟩,⟨Z776,(R u36 Z1843 36),Z2806,Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4012 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1050,(R Z2220 u123 123),(R u63 Z3237 63)⟩,⟨⟨Z458,Z4089,Z458,Z458⟩,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R u63 Z2392 63),Z3582⟩,⟨(R Z624 u5 5),(R u30 Z1608 30),Z2630,Z3827⟩,⟨Z802,(R u101 Z1901 101),(R Z2881 u64 64),Z3940⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4030 u26 26) u120 120),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1137 7),Z2268,Z3337⟩,⟨⟨Z485,Z4119,Z485,Z485⟩,(R (R Z1392 u92 92) u123 123),(R Z2460 u64 64),Z3620⟩,⟨Z689,(R u37 (R u1 Z1677 1) 37),(R u36 Z2663 36),Z3876⟩,⟨(R Z859 u82 82),(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4048,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1199,Z2332,Z3436⟩,⟨⟨Z529,Z4138,Z529,Z529⟩,Z1499,(R u57 Z2503 57),Z3710⟩,⟨(R u71 Z742 71),Z1758,Z2754,Z3900⟩,⟨Z945,(R u57 Z2070 57),(R u63 (R u57 Z3106 57) 63),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3981 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,(R u121 Z2102 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u71 Z332 71),Z4055,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1206 u22 22),Z2343,Z3446⟩,⟨⟨Z543,(R (R Z4144 u43 43) u60 60),Z543,Z543⟩,(R u30 (R (R Z1521 u22 22) u26 26) 30),(R u121 Z2525 121),Z3754⟩,⟨(R u71 Z751 71),Z1765,Z2770,Z3905⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3999 u22 22) u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1003,Z2161,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u65 Z415 65),Z4073,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1254 57),Z2372,Z3519⟩,⟨⟨Z572,(R Z4165 u60 60),Z572,Z572⟩,Z1581,(R (R Z2589 u82 82) u122 122),Z3784⟩,⟨Z788,(R u37 Z1880 37),(R u63 Z2817 63),Z3926⟩⟩,⟨⟨⟨Z155,(R Z4018 u26 26),Z155,Z155⟩,Z1067,Z2236,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z472,(R Z4095 u120 120),Z472,Z472⟩,Z1341,(R Z2433 u127 127),Z3599⟩,⟨(R Z647 u69 69),Z1623,(R Z2645 u123 123),Z3832⟩,⟨Z808,(R u37 Z1910 37),(R u57 Z2920 57),Z3945⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4036,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1163 71),(R u37 Z2291 37),Z3386⟩,⟨⟨Z491,(R Z4125 u120 120),Z491,Z491⟩,Z1411,Z2474,Z3653⟩,⟨(R Z703 u94 94),(R u101 (R u65 Z1704 65) 101),Z2688,Z3881⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,Z2124,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z340 7),Z4059,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1219,Z2348,Z3491⟩,⟨⟨Z551,(R Z4149 u120 120),Z551,Z551⟩,Z1554,Z2541,Z3759⟩,⟨Z768,(R u36 Z1822 36),Z2796,Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4003 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1020 u82 82) u92 92),(R Z2169 u122 122),(R u63 Z3230 63)⟩,⟨⟨(R u65 Z431 65),Z4077,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1271 121),Z2376,Z3550⟩,⟨Z583,Z1590,Z2594,Z3792⟩,⟨Z795,(R u101 Z1890 101),(R (R Z2857 u120 120) u127 127),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4023 u26 26),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1112,Z2252,Z3322⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,Z1365,Z2439,Z3613⟩,⟨Z670,(R (R Z1654 u92 92) u94 94),(R u36 Z2650 36),Z3854⟩,⟨(R u1 Z814 1),(R u101 Z1938 101),(R u57 Z2924 57),Z3950⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4041,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1172 71),(R u101 Z2311 101),Z3408⟩,⟨⟨Z499,Z4129,Z499,Z499⟩,Z1484,Z2486,Z3660⟩,⟨(R u7 Z713 7),(R u36 Z1726 36),(R u101 Z2729 101),Z3885⟩,⟨Z924,Z2025,Z3095,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3990,(R u65 Z33 65),(R u65 Z33 65)⟩,Z977,Z2135,Z3158⟩,⟨⟨(R u7 Z344 7),Z4063,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1231 u120 120),Z2361,Z3505⟩,⟨⟨Z560,(R Z4154 u120 120),Z560,Z560⟩,(R u63 Z1563 63),(R Z2562 u58 58),Z3763⟩,⟨Z772,(R u36 Z1840 36),(R Z2801 u120 120),Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4009 u22 22) u43 43),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1041,Z2205,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z447,Z4086,Z447,Z447⟩,(R u121 Z1279 121),Z2381,Z3577⟩,⟨(R Z597 u92 92),(R Z1605 u127 127),Z2618,Z3823⟩,⟨Z799,(R u101 Z1896 101),Z2869,Z3935⟩⟩,⟨⟨⟨Z179,(R Z4027 u26 26),Z179,Z179⟩,(R (R Z1127 u82 82) u94 94),Z2261,Z3327⟩,⟨⟨Z482,(R Z4116 u43 43),Z482,Z482⟩,(R (R Z1389 u92 92) u123 123),(R Z2456 u64 64),Z3617⟩,⟨Z682,Z1659,(R u36 Z2657 36),Z3873⟩,⟨(R u65 Z849 65),Z1958,(R u57 Z2928 57),Z3954⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4045,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1187,Z2325,Z3432⟩,⟨⟨Z523,Z4135,Z523,Z523⟩,(R Z1496 u94 94),(R u57 Z2493 57),Z3670⟩,⟨(R u71 Z736 71),Z1732,(R u101 Z2742 101),Z3897⟩,⟨Z938,Z2031,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3972 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3994,(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,(R Z2142 u58 58),Z3198⟩,⟨⟨(R u71 Z366 71),Z4069,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1248 57),Z2368,Z3510⟩,⟨⟨Z568,(R Z4159 u60 60),Z568,Z568⟩,(R u63 Z1569 63),(R Z2567 u58 58),Z3778⟩,⟨Z777,(R u36 Z1844 36),(R u63 Z2808 63),Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4013 u22 22) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,(R Z2221 u123 123),Z3302⟩,⟨⟨(R Z461 u26 26),Z4090,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2404 u43 43),Z3589⟩,⟨Z628,(R u30 Z1609 30),Z2636,Z3828⟩,⟨Z803,(R u101 (R Z1904 u69 69) 101),(R Z2883 u64 64),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z287,(R (R Z4031 u26 26) u60 60),Z287,Z287⟩,(R u7 Z1139 7),(R Z2271 u100 100),Z3339⟩,⟨⟨Z486,Z4120,Z486,Z486⟩,(R Z1393 u123 123),(R Z2461 u64 64),Z3644⟩,⟨Z691,(R u37 (R u1 Z1678 1) 37),(R u36 Z2666 36),Z3877⟩,⟨Z868,(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121),Z3958⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4050,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1200,Z2335,Z3437⟩,⟨⟨Z535,(R Z4140 u43 43),Z535,Z535⟩,(R u30 Z1503 30),(R u57 Z2506 57),Z3712⟩,⟨(R u71 Z745 71),(R Z1759 u100 100),Z2755,(R Z3901 u22 22)⟩,⟨Z947,(R u57 Z2074 57),(R u57 Z3110 57),(R Z3976 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,Z964,(R u121 Z2106 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4056,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1209,Z2344,Z3449⟩,⟨⟨Z545,(R Z4145 u43 43),Z545,Z545⟩,(R u30 (R (R Z1525 u22 22) u26 26) 30),(R u121 Z2529 121),Z3756⟩,⟨Z758,(R Z1791 u43 43),Z2784,Z3906⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4000 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1017 u82 82) u92 92),(R Z2164 u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u65 Z418 65),Z4074,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1265 121),Z2373,Z3522⟩,⟨Z573,Z1582,(R (R Z2591 u82 82) u122 122),Z3787⟩,⟨Z790,(R u37 Z1882 37),(R u63 Z2824 63),Z3927⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4019 u26 26),(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1072 u69 69),(R u36 Z2238 36),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z473,(R Z4096 u120 120),Z473,Z473⟩,Z1362,Z2435,Z3601⟩,⟨(R Z651 u69 69),(R Z1631 u64 64),(R Z2646 u123 123),Z3833⟩,⟨Z809,(R u101 Z1934 101),(R u57 Z2921 57),Z3946⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4037,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1165 71),(R u101 Z2304 101),Z3388⟩,⟨⟨Z493,(R Z4126 u60 60),Z493,Z493⟩,(R (R Z1416 u26 26) u60 60),Z2483,Z3654⟩,⟨(R Z704 u94 94),Z1712,(R (R Z2696 u100 100) u120 120),Z3882⟩,⟨Z919,Z2011,(R u63 (R u57 Z3010 57) 63),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z2126,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z341 7),Z4060,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1220,Z2356,Z3495⟩,⟨⟨Z553,(R Z4150 u60 60),Z553,Z553⟩,(R u63 Z1557 63),Z2551,Z3760⟩,⟨Z769,(R u36 Z1831 36),Z2797,Z3910⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4004 u22 22),(R Z87 u82 82),(R Z87 u82 82)⟩,(R Z1021 u92 92),Z2198,(R u63 Z3231 63)⟩,⟨⟨Z436,Z4082,Z436,Z436⟩,(R u121 Z1274 121),Z2377,Z3572⟩,⟨Z594,Z1591,Z2606,Z3801⟩,⟨Z796,(R u101 Z1891 101),Z2862,(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4024 u26 26),(R u36 Z160 36),(R u36 Z160 36)⟩,(R (R Z1123 u82 82) u94 94),Z2253,Z3323⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,Z1366,Z2442,Z3614⟩,⟨(R u30 Z671 30),(R (R Z1655 u92 92) u94 94),Z2651,Z3861⟩,⟨(R u1 Z817 1),(R u101 Z1939 101),(R u57 Z2925 57),Z3951⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4042 u43 43),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1174 71),(R u101 Z2313 101),Z3417⟩,⟨⟨(R Z515 u43 43),(R Z4132 u43 43),(R Z515 u43 43),(R Z515 u43 43)⟩,Z1487,Z2487,Z3663⟩,⟨(R u7 Z714 7),(R u36 Z1727 36),(R u101 Z2732 101),Z3886⟩,⟨Z926,(R u36 Z2028 36),(R (R Z3099 u122 122) u123 123),Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3991 u43 43),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z981,(R Z2138 u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z360,Z4065,Z360,Z360⟩,(R Z1232 u120 120),Z2365,Z3506⟩,⟨⟨Z563,(R Z4155 u60 60),Z563,Z563⟩,Z1564,(R Z2563 u58 58),Z3764⟩,⟨Z774,(R u36 Z1841 36),(R Z2802 u120 120),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4010 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1044 u5 5) u22 22),(R Z2217 u123 123),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z453,(R Z4087 u43 43),Z453,Z453⟩,(R u121 Z1280 121),Z2382,Z3578⟩,⟨(R Z598 u92 92),Z1606,Z2619,Z3824⟩,⟨Z800,(R u101 Z1898 101),Z2875,Z3936⟩⟩,⟨⟨⟨Z181,(R Z4028 u26 26),Z181,Z181⟩,(R (R Z1128 u82 82) u94 94),Z2262,Z3328⟩,⟨⟨Z483,(R Z4117 u43 43),Z483,Z483⟩,(R (R Z1390 u92 92) u123 123),(R Z2458 u64 64),Z3618⟩,⟨Z685,(R u37 (R u1 Z1666 1) 37),(R u36 Z2659 36),Z3874⟩,⟨(R u65 Z853 65),(R u37 (R u7 Z1962 7) 37),(R (R u57 Z2929 57) u58 58),Z3955⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4046 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1189,Z2329,Z3433⟩,⟨⟨Z525,(R Z4136 u120 120),Z525,Z525⟩,(R Z1497 u94 94),(R u57 Z2497 57),Z3707⟩,⟨(R u71 Z739 71),Z1755,Z2748,Z3898⟩,⟨Z943,(R (R Z2060 u100 100) u120 120),(R (R Z3104 u92 92) u122 122),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3995 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z994,(R Z2143 u58 58),(R Z3205 u122 122)⟩,⟨⟨(R u71 Z368 71),Z4070,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1250 57),Z2369,Z3512⟩,⟨⟨Z569,Z4160,Z569,Z569⟩,(R u63 Z1571 63),Z2570,Z3780⟩,⟨Z778,(R u37 Z1873 37),(R u63 Z2811 63),(R Z3923 u43 43)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4014 u22 22) u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,(R Z2222 u123 123),Z3303⟩,⟨⟨Z467,Z4091,Z467,Z467⟩,(R (R (R Z1338 u82 82) u92 92) u122 122),Z2409,Z3591⟩,⟨Z631,Z1611,(R Z2641 u123 123),Z3829⟩,⟨Z804,Z1905,(R Z2884 u64 64),(R Z3942 u26 26)⟩⟩,⟨⟨⟨Z289,(R Z4032 u26 26),Z289,Z289⟩,(R u7 Z1145 7),(R Z2275 u100 100),Z3382⟩,⟨⟨Z487,Z4121,Z487,Z487⟩,Z1399,Z2464,Z3645⟩,⟨(R Z699 u94 94),(R u101 (R u65 Z1692 65) 101),Z2675,Z3878⟩,⟨Z880,(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121),Z3960⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4051,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1201,Z2340,Z3439⟩,⟨⟨Z538,(R Z4141 u43 43),Z538,Z538⟩,(R u30 Z1504 30),(R u121 Z2516 121),Z3713⟩,⟨(R u71 Z746 71),(R Z1760 u100 100),Z2764,(R Z3902 u22 22)⟩,⟨Z948,(R u121 Z2093 121),(R u57 Z3111 57),(R Z3977 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3983,(R u65 Z22 65),(R u65 Z22 65)⟩,Z966,Z2117,(R u121 Z3136 121)⟩,⟨⟨Z334,(R Z4057 u43 43),Z334,Z334⟩,Z1210,Z2345,Z3463⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,(R u30 (R (R Z1526 u22 22) u26 26) 30),(R u121 Z2532 121),Z3757⟩,⟨Z764,(R Z1813 u100 100),Z2786,Z3907⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4001 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1018 u82 82) u92 92),(R Z2166 u122 122),(R u63 Z3225 63)⟩,⟨⟨(R u65 Z424 65),(R Z4075 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1268 121),Z2374,Z3524⟩,⟨Z576,Z1584,(R (R Z2592 u82 82) u122 122),Z3789⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),Z2829,Z3928⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4020 u26 26),(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1073 u69 69),(R u36 Z2241 36),Z3319⟩,⟨⟨Z476,(R Z4097 u60 60),Z476,Z476⟩,Z1363,Z2436,Z3602⟩,⟨Z652,Z1652,Z2647,Z3835⟩,⟨Z810,(R u101 Z1936 101),(R u57 Z2922 57),Z3947⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4039,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1167 71),(R u101 Z2307 101),Z3390⟩,⟨⟨Z494,(R Z4127 u60 60),Z494,Z494⟩,Z1447,Z2484,Z3656⟩,⟨Z705,(R u36 Z1723 36),(R u37 Z2716 37),Z3883⟩,⟨Z921,(R u36 Z2022 36),(R u63 (R u57 Z3012 57) 63),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z2128,(R u121 Z3150 121)⟩,⟨⟨(R u7 Z342 7),(R Z4061 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1222,Z2358,Z3500⟩,⟨⟨Z557,Z4151,Z557,Z557⟩,(R u63 Z1560 63),Z2554,Z3761⟩,⟨Z770,(R u36 Z1836 36),Z2798,Z3912⟩⟩,⟨⟨⟨Z88,(R Z4007 u22 22),Z88,Z88⟩,(R (R Z1022 u82 82) u92 92),Z2200,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z440,Z4084,Z440,Z440⟩,(R u121 Z1276 121),Z2378,Z3574⟩,⟨(R Z595 u92 92),(R Z1603 u127 127),Z2615,Z3803⟩,⟨Z797,(R u101 Z1892 101),Z2863,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4025 u26 26),(R u36 Z161 36),(R u36 Z161 36)⟩,(R (R Z1124 u82 82) u94 94),Z2255,Z3324⟩,⟨⟨Z480,Z4114,Z480,Z480⟩,Z1367,Z2444,Z3615⟩,⟨Z679,(R Z1657 u92 92),(R u36 Z2653 36),Z3866⟩,⟨(R u1 Z825 1),(R u101 Z1940 101),(R u57 Z2926 57),(R Z3952 u43 43)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4043,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1175 71),(R u101 Z2316 101),Z3424⟩,⟨⟨(R Z519 u43 43),Z4133,(R Z519 u43 43),(R Z519 u43 43)⟩,(R Z1494 u94 94),Z2488,Z3665⟩,⟨(R u7 Z723 7),(R u36 Z1728 36),(R u101 Z2736 101),Z3895⟩,⟨Z932,(R u36 Z2029 36),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3970⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,Z982,(R Z2140 u58 58),Z3187⟩,⟨⟨(R u71 Z362 71),Z4066,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1233 u120 120),Z2366,Z3508⟩,⟨⟨Z564,Z4156,Z564,Z564⟩,(R u63 Z1566 63),(R Z2565 u58 58),Z3775⟩,⟨Z775,(R u36 Z1842 36),(R Z2805 u120 120),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4011 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1046 u5 5) u22 22),(R Z2219 u123 123),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z455,(R Z4088 u43 43),Z455,Z455⟩,Z1282,(R u63 Z2385 63),Z3579⟩,⟨(R Z621 u5 5),(R u30 Z1607 30),Z2623,Z3826⟩,⟨Z801,(R u101 Z1899 101),(R Z2880 u64 64),Z3939⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4029 u26 26),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1135 7),Z2265,Z3335⟩,⟨⟨Z484,Z4118,Z484,Z484⟩,(R (R Z1391 u92 92) u123 123),(R Z2459 u64 64),Z3619⟩,⟨Z687,(R u37 (R u1 Z1672 1) 37),Z2660,Z3875⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121),(R Z3956 u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4047 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1191,Z2330,Z3434⟩,⟨⟨Z526,(R Z4137 u60 60),Z526,Z526⟩,(R Z1498 u94 94),(R u57 Z2499 57),Z3708⟩,⟨(R u71 Z740 71),Z1756,Z2753,Z3899⟩,⟨Z944,Z2064,Z3105,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3996 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z995,Z2154,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u1 Z392 1),(R Z4071 u43 43),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1251 57),Z2370,Z3514⟩,⟨⟨Z570,(R (R Z4162 u60 60) u120 120),Z570,Z570⟩,(R u63 Z1572 63),Z2579,Z3782⟩,⟨Z780,(R u37 Z1876 37),Z2813,(R Z3924 u43 43)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4015 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1058,Z2223,Z3306⟩,⟨⟨Z469,Z4092,Z469,Z469⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),Z2415,Z3595⟩,⟨Z635,(R u30 Z1617 30),(R Z2642 u123 123),Z3830⟩,⟨Z806,(R u37 Z1906 37),(R Z2885 u64 64),Z3943⟩⟩,⟨⟨⟨Z290,Z4034,Z290,Z290⟩,(R u7 Z1148 7),(R u37 Z2278 37),Z3384⟩,⟨⟨Z488,Z4123,Z488,Z488⟩,Z1400,Z2471,Z3651⟩,⟨(R Z701 u94 94),(R u101 (R u65 Z1698 65) 101),Z2677,Z3879⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 (R u71 Z1997 71) 101),(R u121 Z2943 121),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4052,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1202,Z2341,Z3443⟩,⟨⟨Z540,(R Z4142 u43 43),Z540,Z540⟩,(R u30 Z1510 30),(R u121 Z2519 121),Z3715⟩,⟨(R u71 Z748 71),(R Z1761 u100 100),Z2765,(R Z3903 u26 26)⟩,⟨Z952,(R u121 Z2096 121),(R u57 Z3112 57),Z3978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
