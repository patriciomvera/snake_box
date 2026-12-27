import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14362705964) (lf 286725) (lf 286725)) (lf 129205167022243) (lf 14698586323) (lf 1711436586065690684)) (node (node (lf 1695903) (lf 14362935368) (lf 1695903) (lf 1695903)) (lf 12148170917) (lf 16980385997) (lf 3211559)) (node (lf 10404368998033204142098) (lf 9298023808193998979228) (lf 128108608643271) (lf 3539285)) (node (lf 1351717) (lf 7896134315035445444742) (lf 1135037413930401964) (lf 1474695))) (node (node (node (lf 4630585349) (lf 15302295652) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488486564) (lf 117112149942421) (lf 141304224751841)) (node (node (lf 82814444134824463330082835) (lf 16913129596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12886376616) (lf 123710025195735) (lf 3408183)) (node (lf 10537361557) (lf 106115691405487) (lf 57731139051561) (lf 3375461)) (node (lf 125906229469349) (lf 8560262142083443769480) (lf 7047094321) (lf 15301927012))) (node (node (node (lf 1237127) (lf 138550948364346) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 6510288969) (lf 3514795)) (node (node (lf 99516339626131) (lf 126459138850916) (lf 99516339626131) (lf 99516339626131)) (lf 33539064438813) (lf 7181475939) (lf 3375425)) (node (lf 12819095703) (lf 565315) (lf 7449960491) (lf 3408241)) (node (lf 127004935774371) (lf 5167947789) (lf 2023603) (lf 13892812828))) (node (node (node (lf 15944059559941) (lf 14228676692) (lf 15944059559941) (lf 15944059559941)) (lf 106114751783085) (lf 1827035) (lf 3408153)) (node (lf 2214780937) (lf 139100906021045) (lf 13134568226422340206628) (lf 3490121)) (node (lf 53330676293649) (lf 55531042021381) (lf 7315693645) (lf 3473789)) (node (lf 1400875) (lf 1958095) (lf 1153058410315186392) (lf 13892911144)))) (node (node (node (node (lf 1335429) (lf 16644407340) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 8043744303020015894674) (lf 16980598973)) (node (node (lf 5435957261) (lf 16644636744) (lf 5435957261) (lf 5435957261)) (lf 12148056213) (lf 14295867549) (lf 3408169)) (node (lf 102814874558611) (lf 4362592303) (lf 9076843046387410583718) (lf 3244383)) (node (lf 55528357437477) (lf 44535120453641) (lf 7449927727) (lf 12886007872))) (node (node (node (lf 78582687194285503361908741) (lf 105565599039546) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1433647) (lf 122609976631447) (lf 141304157438144)) (node (node (lf 14161191059) (lf 126458065109076) (lf 14161191059) (lf 14161191059)) (lf 94905178124558541550665770) (lf 1843297) (lf 3522871)) (node (lf 2214846487) (lf 35738356260897) (lf 128108608659625) (lf 3506533)) (node (lf 125905692565637) (lf 1679555) (lf 1657385142991847472) (lf 2031751))) (node (node (node (lf 1140924421) (lf 12885549120) (lf 1140924421) (lf 1140924421)) (lf 35737416622121) (lf 123709622509769) (lf 3178765)) (node (node (lf 117110136348821) (lf 138553901154406) (lf 117110136348821) (lf 117110136348821)) (lf 68723839311917) (lf 7181459491) (lf 3506497)) (node (lf 2214846493) (lf 1614019) (lf 16846266603) (lf 3506545)) (node (lf 1384489) (lf 1679557) (lf 1859795) (lf 125354795368476))) (node (node (node (lf 9887797112474236461060) (lf 15033983072) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1466419) (lf 14967070931) (lf 3522841)) (node (lf 5972959241) (lf 106115557138605) (lf 1062977070778040516) (lf 3260747)) (node (lf 1335331) (lf 117111478853765) (lf 68726792429645) (lf 3383707)) (node (lf 58827831861283) (lf 6510223437) (lf 8389615707) (lf 125355600674856)))) (node (node (node (node (lf 1335443) (lf 1474627) (lf 1335443) (lf 1335443)) (lf 90673421184014633310388236) (lf 1531272257522515988) (lf 1153060609606910140)) (node (node (lf 5436088337) (lf 1753295) (lf 5436088337) (lf 5436088337)) (lf 170428463464486) (lf 1008926177527169180) (lf 3522857)) (node (lf 981871590655615122) (lf 4362592287) (lf 7047274597) (lf 3342687)) (node (lf 99517145063587) (lf 99135754491495030974873608) (lf 131407344681134) (lf 1695879))) (node (node (node (lf 13221601413) (lf 12482895930) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 9076798002144061571222) (lf 3252619)) (node (node (lf 1220629) (lf 15302574180) (lf 1220629) (lf 1220629)) (lf 9224227824150620029098) (lf 12986944728738332016672) (lf 3473723)) (node (lf 6375596059) (lf 1441187619047604256) (lf 136904835899593) (lf 3424615)) (node (lf 2751782947) (lf 1925315) (lf 1007667) (lf 94568469331996))) (node (node (node (lf 40134925950981) (lf 123158187999296) (lf 40134925950981) (lf 40134925950981)) (lf 26941055115281) (lf 136904298930389) (lf 3244303)) (node (lf 1237015) (lf 11658900736126696767532) (lf 15772475619) (lf 3342661)) (node (lf 2214830097) (lf 1613893) (lf 9224444023324234498218) (lf 3252619)) (node (lf 26940786647049) (lf 1679501) (lf 16712130791) (lf 94569274638376))) (node (node (node (lf 112711552966797) (lf 15436636262) (lf 112711552966797) (lf 112711552966797)) (lf 3959840803) (lf 16980386011) (lf 3326235)) (node (lf 1261056276323024904) (lf 139101174472877) (lf 1062977070777794724) (lf 3211601)) (node (lf 87650737709102135901454371) (lf 125908377182341) (lf 130307900350637) (lf 3506559)) (node (lf 10994736881380318601250) (lf 5436416017) (lf 1007675) (lf 12081004588)))) (node (node (node (node (lf 1089541) (lf 1695924) (lf 1089541) (lf 1089541)) (lf 130304007577765) (lf 14564368595) (lf 210014909087806)) (node (node (lf 14026940553) (lf 15435874383) (lf 14026940553) (lf 14026940553)) (lf 12953493673) (lf 6510338139) (lf 3391789)) (node (lf 10477894764999764770828) (lf 4228341807) (lf 7047274537) (lf 3473761)) (node (lf 99517413531813) (lf 128107668906183) (lf 7449976881) (lf 1753223))) (node (node (node (lf 188423) (lf 123157785346106) (lf 188423) (lf 188423)) (lf 16040468655) (lf 1777753) (lf 3326211)) (node (node (lf 1946329093) (lf 125359358771296) (lf 1946329093) (lf 1946329093)) (lf 1548349) (lf 17248821465) (lf 3244349)) (node (lf 12819112095) (lf 17248559293) (lf 1117020816129196200) (lf 3391851)) (node (lf 6912548903) (lf 5436448837) (lf 1666398938913718322) (lf 10469531676))) (node (node (node (lf 4899282953) (lf 138551351017536) (lf 4899282953) (lf 4899282953)) (lf 4362477609) (lf 1117015867454554312) (lf 3490065)) (node (lf 86871553228934) (lf 106115557187741) (lf 1876069) (lf 3375433)) (node (lf 53330676293661) (lf 46734143692805) (lf 7315742765) (lf 3375485)) (node (lf 10920940892388331929608) (lf 778319) (lf 16712130793) (lf 11274838056))) (node (node (node (lf 9961593105864873607174) (lf 16913031292) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12148170899) (lf 16980336797) (lf 3440927)) (node (lf 32437539397651) (lf 139100905971869) (lf 13208364209916567371846) (lf 3391829)) (node (lf 11476983971) (lf 1630279) (lf 130307497500845) (lf 11274616839)) (node (lf 129204227498147) (lf 1728595) (lf 16846250171) (lf 109962706092076))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123156845821996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 14295916691) (lf 208915598884924)) (node (node (lf 927837191354318982) (lf 123158724870216) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170901) (lf 15101173917) (lf 3260711)) (node (lf 10404369013426501156891) (lf 1564735) (lf 9076870068535266394310) (lf 3359067)) (node (lf 24741763391523) (lf 8486430125394151096454) (lf 1957999) (lf 12482723847))) (node (node (node (lf 4630618117) (lf 15436513382) (lf 4630618117) (lf 4630618117)) (lf 8707709976289488486540) (lf 14295802005) (lf 141304224751809)) (node (node (lf 10134659219) (lf 14363033684) (lf 10134659219) (lf 10134659219)) (lf 16644473000) (lf 123710025162911) (lf 3424567)) (node (lf 10537361549) (lf 106115691405471) (lf 7047028777) (lf 3391845)) (node (lf 125905424130181) (lf 8560262142083443753096) (lf 1657385143260479568) (lf 15435874311))) (node (node (node (lf 1368199) (lf 12885450816) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 123709622509781) (lf 3547567)) (node (node (lf 117110136283283) (lf 16644866148) (lf 117110136283283) (lf 117110136283283)) (lf 68723570860077) (lf 6778806307) (lf 3408193)) (node (lf 14966579351) (lf 581699) (lf 109412288176133265261609002) (lf 3441009)) (node (lf 127005338427555) (lf 14027432133) (lf 2056419) (lf 116558702215196))) (node (node (node (lf 24740957921293) (lf 1753155) (lf 24740957921293) (lf 24740957921293)) (lf 97318390276241) (lf 1794259) (lf 3424537)) (node (lf 5972959255) (lf 103916399599773) (lf 13134550210374361710628) (lf 3539273)) (node (lf 123708011454623) (lf 97926090784102505085681668) (lf 7315693613) (lf 3506557)) (node (lf 25841543503907) (lf 1712209) (lf 2056315) (lf 116559507521576)))) (node (node (node (node (lf 1597573) (lf 138550008840236) (lf 1597573) (lf 1597573)) (lf 33538393350181) (lf 1744981) (lf 17249050861)) (node (node (lf 3288473609) (lf 138551887888456) (lf 3288473609) (lf 3288473609)) (lf 846776247694688404) (lf 16980287645) (lf 3424553)) (node (lf 120409073885339) (lf 4362592287) (lf 9076870068535266164902) (lf 3277151)) (node (lf 55528088969221) (lf 48933703852101) (lf 909359) (lf 1597575))) (node (node (node (lf 10000343173) (lf 12482797626) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 118211661586583) (lf 141303889002688)) (node (node (lf 10403111059) (lf 16644735060) (lf 10403111059) (lf 10403111059)) (lf 94905178124558541550665754) (lf 53332690018337) (lf 3359035)) (node (lf 4228128799) (lf 11806208975238779502624) (lf 136904835915977) (lf 3539301)) (node (lf 125906229436549) (lf 1794253) (lf 1657384043480219696) (lf 16912449543))) (node (node (node (lf 22541129293829) (lf 13893107776) (lf 22541129293829) (lf 22541129293829)) (lf 3288719401) (lf 136904298930391) (lf 3326221)) (node (node (lf 117110136283269) (lf 16913465468) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311901) (lf 15504023779) (lf 3522881)) (node (lf 4362346527) (lf 1630403) (lf 15906726059) (lf 3539313)) (node (lf 26940786663461) (lf 15906480325) (lf 1859763) (lf 126454307012636))) (node (node (node (lf 9887797121270329483268) (lf 15301640259) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 483379) (lf 14967070875) (lf 3195163)) (node (lf 1261025489326342152) (lf 106115557138589) (lf 1062977070778040484) (lf 3293515)) (node (lf 2617548835) (lf 125907571875973) (lf 68726792429613) (lf 3408255)) (node (lf 10994520702001000833058) (lf 5436448785) (lf 8389615675) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 1597620) (lf 1597587) (lf 1597587)) (lf 90673421238059478307602444) (lf 12544182333624451366932) (lf 8255299679)) (node (node (lf 5436219409) (lf 15033172047) (lf 5436219409) (lf 5436219409)) (lf 170428463464470) (lf 1135030266031079580) (lf 3244331)) (node (lf 981886983952621714) (lf 4228341807) (lf 57731273498697) (lf 3375457)) (node (lf 99517413499043) (lf 99135754527523827993837576) (lf 131407076245678) (lf 14227767303))) (node (node (node (lf 13221666949) (lf 13893058618) (lf 13221666949) (lf 13221666949)) (lf 11879702699) (lf 9076770979996205891734) (lf 3260675)) (node (node (lf 1946329107) (lf 15436791910) (lf 1946329107) (lf 1946329107)) (lf 9224227824150620029082) (lf 1585320401054597152) (lf 3506491)) (node (lf 6375596055) (lf 1441187618913386528) (lf 136904835899561) (lf 3457383)) (node (lf 56627600613411) (lf 1925339) (lf 811091) (lf 12080873500))) (node (node (node (lf 2751602697) (lf 125357211287616) (lf 2751602697) (lf 2751602697)) (lf 3288703017) (lf 136903762026697) (lf 3260687)) (node (lf 188435) (lf 11658900734477227884572) (lf 15504007331) (lf 3211591)) (node (lf 4362346525) (lf 46734412161093) (lf 1941613) (lf 3449251)) (node (lf 10920688686960707141640) (lf 15906480269) (lf 16712130775) (lf 12080971816))) (node (node (node (lf 918820095555379332) (lf 2031683) (lf 918820095555379332) (lf 918820095555379332)) (lf 3959840787) (lf 15101288605) (lf 3391773)) (node (lf 1261056276323008520) (lf 139101174472861) (lf 1892455) (lf 3244369)) (node (lf 11208532131) (lf 7822338331541218279556) (lf 139104127639725) (lf 3539327)) (node (lf 102816082665643) (lf 6510223377) (lf 16980599019) (lf 102266124582956)))) (node (node (node (node (lf 872488965) (lf 14228553812) (lf 872488965) (lf 872488965)) (lf 130304812884133) (lf 119311307530437) (lf 210014908956734)) (node (node (lf 14027202705) (lf 2031695) (lf 14027202705) (lf 14027202705)) (lf 16711688373) (lf 6510338079) (lf 3457325)) (node (lf 10478020867438799962132) (lf 4228341791) (lf 57731273269289) (lf 3490145)) (node (lf 95119098552453) (lf 8560262142083443769540) (lf 7449944113) (lf 15033171975))) (node (node (node (lf 319495) (lf 125356808634426) (lf 319495) (lf 319495)) (lf 11745452199) (lf 53332287332425) (lf 3350935)) (node (node (lf 5704491029) (lf 126458870415456) (lf 5704491029) (lf 5704491029)) (lf 35738222026797) (lf 9445746397715736690848) (lf 3277117)) (node (lf 10671579287) (lf 12953460897) (lf 1117020815994978472) (lf 3506539)) (node (lf 6912532515) (lf 7315529805) (lf 2056439) (lf 13087506460))) (node (node (node (lf 79791760605864921497911300) (lf 13422362691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288670225) (lf 1794139) (lf 3358995)) (node (lf 117658348609670) (lf 139101174472891) (lf 55531981545509) (lf 3408201)) (node (lf 4362346513) (lf 55530236715013) (lf 68726792478821) (lf 3391869)) (node (lf 10920940892388331913224) (lf 909391) (lf 17249018089) (lf 13087604776))) (node (node (node (lf 1302673) (lf 13422420040) (lf 1302673) (lf 1302673)) (lf 12550824099) (lf 15101239501) (lf 3522847)) (node (lf 50029725442067) (lf 139100905906333) (lf 13208364209916567371814) (lf 3424597)) (node (lf 15235080355) (lf 12027628456416746422278) (lf 139104127393965) (lf 11275395112)) (node (lf 129205167038635) (lf 6107603027) (lf 16846119099) (lf 11543371820))))) (node (node (node (node (node (lf 1106053) (lf 125355869110316) (lf 1106053) (lf 1106053)) (lf 1053944578930204834) (lf 14698602707) (lf 1711436586065690684)) (node (node (lf 1187857) (lf 125357748158536) (lf 1187857) (lf 1187857)) (lf 12685058213) (lf 16980385949) (lf 3309863)) (node (lf 10404369013426366930962) (lf 4362592315) (lf 9076870068535266394278) (lf 3490139)) (node (lf 55528088969251) (lf 8486466157489704943750) (lf 909419) (lf 12483354682))) (node (node (node (lf 2483200005) (lf 2031796) (lf 2483200005) (lf 2483200005)) (lf 8707709974640019669132) (lf 972894631594852500) (lf 141304224555201)) (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (lf 16644571304) (lf 1008928926708908190) (lf 3473719)) (node (lf 10537312397) (lf 105565935485086) (lf 136904835916005) (lf 3424613)) (node (lf 99517413499013) (lf 876635) (lf 1657385143260479536) (lf 15436144742))) (node (node (node (lf 1630343) (lf 13087801408) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 119311441764553) (lf 3178761)) (node (node (lf 99516339626117) (lf 138553766936676) (lf 99516339626117) (lf 99516339626117)) (lf 68723570860061) (lf 7181492323) (lf 3440961)) (node (lf 14966841503) (lf 680003) (lf 16040960235) (lf 3457393)) (node (lf 783718705347707014) (lf 1712333) (lf 2056403) (lf 14362574876))) (node (node (node (lf 24740957888517) (lf 1753283) (lf 24740957888517) (lf 24740957888517)) (lf 106114751766673) (lf 2056411) (lf 3473689)) (node (lf 5972877321) (lf 139100906021037) (lf 13134568224772871192612) (lf 3195211)) (node (lf 123708011454621) (lf 125907840344261) (lf 8389501005) (lf 3539325)) (node (lf 32438747504683) (lf 53331750395977) (lf 1024123) (lf 14362673192)))) (node (node (node (node (lf 1204359) (lf 12483723322) (lf 1204359) (lf 1204359)) (lf 59926672416805) (lf 46734814781461) (lf 17249050813)) (node (node (lf 5435957257) (lf 14227767375) (lf 5435957257) (lf 5435957257)) (lf 3422871575) (lf 16980222109) (lf 3457321)) (node (lf 102815008776339) (lf 532543) (lf 9076870067985174806694) (lf 3293535)) (node (lf 10773096719422698307588) (lf 44535120437257) (lf 7449960551) (lf 13422362631))) (node (node (node (lf 11074084997) (lf 13087752250) (lf 11074084997) (lf 11074084997)) (lf 3154468903) (lf 9076798002144061571270) (lf 3195139)) (node (node (lf 12013723795) (lf 138552693194836) (lf 12013723795) (lf 12013723795)) (lf 94905178124557991190806554) (lf 1585320401457315920) (lf 3391803)) (node (lf 6375612447) (lf 1441187619047702576) (lf 136904835915945) (lf 3359079)) (node (lf 8412490009117514285188) (lf 1925325) (lf 1007715) (lf 16912539772))) (node (node (node (lf 2751537157) (lf 116561118134336) (lf 2751537157) (lf 2751537157)) (lf 4362477615) (lf 136903762043081) (lf 3162383)) (node (lf 810733704834072708) (lf 68723570745373) (lf 15772459235) (lf 3547567)) (node (lf 6509830175) (lf 1728707) (lf 16040943787) (lf 3359091)) (node (lf 22542605918217) (lf 13758931085) (lf 1728691) (lf 16644276252))) (node (node (node (lf 95118293082253) (lf 15302418532) (lf 95118293082253) (lf 95118293082253)) (lf 417827) (lf 14698569883) (lf 3244315)) (node (lf 1261056276323024916) (lf 139101174472885) (lf 1044961022799544484) (lf 3342667)) (node (lf 2885984291) (lf 125908377247941) (lf 59930162339885) (lf 3441023)) (node (lf 10994736874783114616866) (lf 6510223433) (lf 1007723) (lf 16644374568)))) (node (node (node (node (lf 1597603) (lf 13423247432) (lf 1597603) (lf 1597603)) (lf 95119232770189) (lf 1531270608053633044) (lf 7449862207)) (node (node (lf 82209907429036952849055752) (lf 15034081376) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 170427658059798) (lf 1135026967093543068) (lf 3309867)) (node (lf 1286173) (lf 4228341791) (lf 57731273498665) (lf 3408225)) (node (lf 125905692565667) (lf 99135754527527676485877768) (lf 7449976937) (lf 14228185172))) (node (node (node (lf 13221798021) (lf 116560715481146) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 9076798002144061472918) (lf 3285391)) (node (node (lf 5704425491) (lf 2031830) (lf 5704425491) (lf 5704425491)) (lf 9224227824150619963546) (lf 17248821471) (lf 3522875)) (node (lf 86441664369572614550798358) (lf 17248559295) (lf 128108474212521) (lf 3506535)) (node (lf 3154452519) (lf 1053962173398220994) (lf 811059) (lf 102265050841116))) (node (node (node (lf 4899086345) (lf 126456722931776) (lf 4899086345) (lf 4899086345)) (lf 4362477613) (lf 136904298930377) (lf 3293455)) (node (lf 253975) (lf 106115557187765) (lf 15772442787) (lf 3227975)) (node (lf 6509830173) (lf 55530505183301) (lf 7315742821) (lf 3187075)) (node (lf 10920940892388331929636) (lf 663631) (lf 16577781975) (lf 102265856147496))) (node (node (node (lf 918828891648401540) (lf 2031811) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 16980336853) (lf 3490077)) (node (lf 1269787) (lf 103915996946589) (lf 61029942616103) (lf 3293521)) (node (lf 11476967587) (lf 8412634141899923931268) (lf 139104127590605) (lf 10469212167)) (node (lf 129204361732267) (lf 101553310987325458780586000) (lf 16980599003) (lf 105564659515436)))) (node (node (node (node (lf 1409359877) (lf 1753268) (lf 1409359877) (lf 1409359877)) (lf 130303739076749) (lf 14295916741) (lf 210014103650366)) (node (node (lf 1204243) (lf 2031823) (lf 1204243) (lf 1204243)) (lf 16711590057) (lf 6376087583) (lf 3522861)) (node (lf 10478020867438799962124) (lf 516143) (lf 7047258185) (lf 3514795)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 7449747505) (lf 15033491552))) (node (node (node (lf 581639) (lf 126456320278586) (lf 581639) (lf 581639)) (lf 12819226795) (lf 6510288981) (lf 3391749)) (node (node (lf 5704425477) (lf 16644833376) (lf 5704425477) (lf 5704425477)) (lf 35738222026781) (lf 1859683) (lf 3326269)) (node (lf 12819095707) (lf 17248559281) (lf 1925227) (lf 3285391)) (node (lf 6912598055) (lf 5436448781) (lf 2023651) (lf 109961632350236))) (node (node (node (lf 756683911430455428) (lf 13423370312) (lf 756683911430455428) (lf 756683911430455428)) (lf 4362477585) (lf 6376087579) (lf 3522835)) (node (lf 2214780949) (lf 103916399665325) (lf 59930162274341) (lf 3424585)) (node (lf 6509830161) (lf 55531042086981) (lf 59930565189677) (lf 3416479)) (node (lf 11342749833) (lf 1695943) (lf 17249018073) (lf 109962437656616))) (node (node (node (lf 1433745) (lf 13893173320) (lf 1433745) (lf 1433745)) (lf 12550824083) (lf 16980386005) (lf 3506467)) (node (lf 50031738724379) (lf 7084401006900703232156) (lf 13208337187768711561254) (lf 3473749)) (node (lf 15235113123) (lf 12027736546106338197510) (lf 1135037413930598604) (lf 11543830572)) (node (lf 102816082649251) (lf 5704933395) (lf 2072701) (lf 13892943916))))) (node (node (node (node (node (lf 1204357) (lf 126455380754476) (lf 1204357) (lf 1204357)) (lf 1053944579064422562) (lf 14430134419) (lf 208915598770236)) (node (node (lf 1140957193) (lf 126457259802696) (lf 1140957193) (lf 1140957193)) (lf 12685058197) (lf 16980287693) (lf 3375401)) (node (lf 102815008792731) (lf 4362592315) (lf 8781695141208057757862) (lf 3211615)) (node (lf 24741763391493) (lf 1646665) (lf 909415) (lf 12885426183))) (node (node (node (lf 4630814725) (lf 16912908412) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 119311441748167) (lf 141303956119745)) (node (node (lf 12013707411) (lf 125358553464916) (lf 12013707411) (lf 12013707411)) (lf 1531963) (lf 1004422578034032798) (lf 3506487)) (node (lf 6936696433977169445004) (lf 1581121) (lf 128108608659657) (lf 3457381)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 1657385143260282928) (lf 2031623))) (node (node (node (lf 1122313) (lf 109964048269376) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 136903762043093) (lf 3227913)) (node (node (lf 117108525670533) (lf 16644882534) (lf 117108525670533) (lf 117108525670533)) (lf 35738221912093) (lf 6913024035) (lf 3473729)) (node (lf 1318945) (lf 811075) (lf 15906726115) (lf 3482023)) (node (lf 1035923583082487942) (lf 15906513101) (lf 2056371) (lf 123155772080156))) (node (node (node (lf 42334217805837) (lf 15033172035) (lf 42334217805837) (lf 42334217805837)) (lf 864788446912512144) (lf 1794203) (lf 3490073)) (node (lf 2214764553) (lf 139100906021021) (lf 13134568226422339960868) (lf 3244363)) (node (lf 123708011454609) (lf 125908377215173) (lf 8389500973) (lf 3359103)) (node (lf 32438613270563) (lf 5436448841) (lf 8389615723) (lf 123156577386536)))) (node (node (node (node (lf 1335431) (lf 12886376512) (lf 1335431) (lf 1335431)) (lf 90673421238059478307651620) (lf 1531272257522516036) (lf 16980484285)) (node (node (lf 3288604689) (lf 14228774996) (lf 3288604689) (lf 3288604689)) (lf 4228177943) (lf 1135030266031145164) (lf 3506473)) (node (lf 120409073868947) (lf 4362592303) (lf 1908841) (lf 3318163)) (node (lf 95119098552483) (lf 99135754527527676485877828) (lf 7449927727) (lf 13422878792))) (node (node (node (lf 10000375941) (lf 109963645616186) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 8191327264458147414166) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 15034138720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7010609527555859234970) (lf 1585320401457315872) (lf 3440955)) (node (lf 2080595991) (lf 1441187619047702560) (lf 128108608430249) (lf 3408231)) (node (lf 1368103) (lf 1794243) (lf 1007699) (lf 92369446043676))) (node (node (node (lf 4899020805) (lf 14362869824) (lf 4899020805) (lf 4899020805)) (lf 35737416605737) (lf 123709622493385) (lf 3211535)) (node (lf 954848892909928580) (lf 11658630518499585654812) (lf 15369789603) (lf 3227973)) (node (lf 53330676293663) (lf 1859779) (lf 15772442795) (lf 3391859)) (node (lf 57727112241189) (lf 1941709) (lf 1126035161941164210) (lf 138548935098396))) (node (node (node (lf 95118293049477) (lf 15435874371) (lf 95118293049477) (lf 95118293049477)) (lf 417811) (lf 15101288661) (lf 3277083)) (node (lf 1261056275651919880) (lf 106115557073053) (lf 1062975421309026468) (lf 3178833)) (node (lf 2886000675) (lf 125907840311429) (lf 139104127639781) (lf 3473791)) (node (lf 10994736881380318609451) (lf 53331750363153) (lf 1007707) (lf 138549740404776)))) (node (node (node (node (lf 873787397950718084) (lf 1474639) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739125925) (lf 1531272257522401300) (lf 210014909087838)) (node (node (lf 11879456905) (lf 15301640271) (lf 11879456905) (lf 11879456905)) (lf 170428463366166) (lf 1826911) (lf 3326251)) (node (lf 33537319477269) (lf 516155) (lf 7047274569) (lf 3440993)) (node (lf 125906229436579) (lf 99135754527527676485861384) (lf 7449976913) (lf 1753095))) (node (node (node (lf 73735) (lf 14362820666) (lf 73735) (lf 73735)) (lf 12819243183) (lf 9076798001593970114710) (lf 3293443)) (node (node (lf 46731190509587) (lf 16913186940) (lf 46731190509587) (lf 46731190509587)) (lf 9224218816401005428890) (lf 141302345490641) (lf 3195197)) (node (lf 10805829783) (lf 141300197744817) (lf 136904835670185) (lf 3539303)) (node (lf 56628003282983) (lf 1679437) (lf 679987) (lf 105563585773596))) (node (node (node (lf 40134926016521) (lf 16644571200) (lf 40134926016521) (lf 40134926016521)) (lf 35737416572945) (lf 1008925627905638600) (lf 3326223)) (node (lf 118208171532435) (lf 106115557187757) (lf 8634112179769926238370) (lf 3342663)) (node (lf 53328528777233) (lf 55531042054213) (lf 8389501035) (lf 3219847)) (node (lf 10920940888539839889416) (lf 647239) (lf 17249018103) (lf 105564391079976))) (node (node (node (lf 253969) (lf 16912449603) (lf 253969) (lf 253969)) (lf 12148170915) (lf 14698586269) (lf 3522845)) (node (lf 32437673631771) (lf 139100905971885) (lf 61029808136231) (lf 3375445)) (node (lf 15235063971) (lf 8412670172895966150788) (lf 139104127590573) (lf 10470088732)) (node (lf 102815948431523) (lf 123709085524113) (lf 16980598971) (lf 13087637548)))) (node (node (node (node (lf 2483101701) (lf 15033860192) (lf 2483101701) (lf 2483101701)) (lf 6936768500368374268044) (lf 14295916693) (lf 1720442135247568958)) (node (node (lf 1812127763) (lf 16912449615) (lf 1812127763) (lf 1812127763)) (lf 16711688361) (lf 12913153249393756454942) (lf 3359031)) (node (lf 10478020867438799912972) (lf 516127) (lf 7047258153) (lf 3539297)) (node (lf 99517145063557) (lf 8560262138234951729288) (lf 7315529777) (lf 15301640199))) (node (node (node (lf 1122439) (lf 16644522042) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 5973385289) (lf 3482023)) (node (node (lf 46731190509573) (lf 138553498501216) (lf 46731190509573) (lf 46731190509573)) (lf 68723839311931) (lf 6913040483) (lf 3350935)) (node (lf 14966579355) (lf 9445602264933595480224) (lf 7315742763) (lf 3375473)) (node (lf 88859811084653856798556166) (lf 7315497029) (lf 2023635) (lf 10469629980))) (node (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (lf 97318524526761) (lf 12765696389844703002650) (lf 3375385)) (node (lf 1543675913) (lf 103916399665309) (lf 13134568226422340206660) (lf 3457353)) (node (lf 6510092321) (lf 46734412128261) (lf 8389501029) (lf 3441021)) (node (lf 8560081976655523119240) (lf 1827023) (lf 16712016089) (lf 11274936360))) (node (node (node (lf 1433759) (lf 116561655005256) (lf 1433759) (lf 1433759)) (lf 12685058227) (lf 15101239453) (lf 3309861)) (node (lf 50029859659795) (lf 9298023808194401632412) (lf 13208364209916567142438) (lf 3490133)) (node (lf 8338730055520019054755) (lf 127008023060679) (lf 1067481769849749676) (lf 1474567)) (node (lf 129205167055019) (lf 14430150867) (lf 208915598884972) (lf 116559775957036))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9dc4af497f84d625fa0dfc03b037d127e1ec849e86c70d041b1405b806e016a1bec03d06f90dee01e837a87eb0f541fa437386920dca02ec03f00b9036602080d881b7010406d41c78086071a0e2c043038912961ef84a488130d34204437586920dd22c8c3e10b21164e1f0859289af0d3c26b44a787be129a1c2c34b07090e061a5838087070d2c1c1499b8242266a4c3c3df130d02ae02080aa948b161c25f84fa948727dc3014a418baa0dfc28142b5856a01e251fc37f106d18b63168002947b0d5c1c94a3b8372075a35ac6cd0d691aae3b486aa9473098c041474d8ed21d3251bc1f7056128d62fc82b08c5f0404001862f0cd928ce24b842c94630f3c1e88222945f0d5c26f440d881a103a09dc5d5027528b60ce84f091af1da446b44358372161c27f442f885e16fc21a4a2b8bca180a329c5d506fe10d215ac73d0ca50abe15a85c7055d28a6232846705650dde1a48376944f0c0c19f4495822a1252512c303056110362d9840d09c5288e2318461085928861a8839a943f0fb42d54a1d81a210c250dc0d1092e10c250cc18f03ee087a50bc1f702fd28563af85fe9427179430d46cf8ea21b3a508c0d301dd191e3a88646941f17942ff4a0d889610c2505c4fd14131cb43434a078d960cba376c6ed074d281614780ea940709d416e828a940326b419949ff897e14544cf89c909c127f61f7839493f710942e6828a93f31c5c259494d8826253426f49f78b5e10424fac0d501a6239a4d1c2bf1345271e1ab89c693e716dc20849f1892e10da4f7c60113db249c2d549eb84ca098404149e982aa27924f3c72709bd254e0aa84b28e4f254c39349e5888227324dac441136919a62af86008cc71d4c33146438c8619a2327c64f00f1278e25f84f893c31b1435189a48d1b14ac2f0463f8c7e1a32377c0790dde1d5432649df8b86176c27548e991d2076a345c7530d1527760d3828a93b70f3427749d9817626d24ebc92d096527560ed89d3866223a6474868a93a30fb40af83970662273e47486dc939b0fb425949cb857a272a373c6e7074d272e0a9832e929325244df490984b201640ed80f30d1a1d1c33246f992121be24e4c3c30d11271e25f84de938b0d5c28e84e6938710f40af80ec9383138c2d98412937f10ec1ab8416936b05544da49bd8b7626ee22a89b98a6217824dbc43f136b016407949b38aea13aa4d8c18703b51ba615d832c8c6b0e9c31a86e88ccf1c7433348e1899a23824d7c36b09d926b6474866293570b940fd82249353148c1f68394934f132c2ea837f0a4e14224c5c5d10a56262a4d2c1b9052125a62f5831712d218024d1c5eb060a180447b832c934310841b9499f8a2a06e40ea490d8b6224324cec5250a0924be0af892f0c01266e05284670221266626583670a4e13b20d1c1a306e213b24cbc4a1080a10b24cac30d0659241e48386aa932723b43ac4991899a13a24c7c25d07e616aa4c6c5e50c0108fe2a28591048a08fc158498b86fe255c2e4850893130c342c3851911a9261e09f846b094926162f882a8930716c430d49818ebe1bee3a986fa92ff0c5c149497d87f210c24bdc5b10c0525e61b384e892ef0fec20a49758b0e168a4b9c37f086d25c626784ea8dcb1b941d3467585ba0aca320c6410ce925be0d7817e92db07dc15b496b864a0aca191c3210645097e12f808292d3186c4b3c91f0eb125960fb822092c7161c27d4961899613a24afc2f712bb064c145495b834e25662bb84ea8ce71d74339495786fe175421949558bca15ac300469b84261a6c30049538e8e1d824a8c36709d9253e1a4834b073d0c8e1918082929b1c9c3a386fc8cef190c33b469b8ec21d1c34d494b8b56139c391c74107871d7439143a187420e7c1e183768cd71d5c33546998eba1a624a4c4b3125724ac37c49478aee18424a2c19d0a6a077a4a1c36509dd218643080169283100c05747258ea61c92416c82d0f0a005a49fc80f104e188c41244f589ea1862341c73d0d052436486832c927b174429285e091e30c14478493b8c2e24e648f8712926f0f24277493591da1a1a499c3170c351a7e34f87690cbd24c603c83a70c9e1d5c372441b8b92106c276492f91ee0cca496c6c90e371c7438d475b8eb624ae3ae871492530ffc219492791ea1d02492c5a50c2e248e48f873e921b18643b3c90d0ecd1cc63a987308d53190c354492182b212ba48fc7690ecd247639887530ed9246e2fb85ce8277132c2948504815704ec05580d89233161c2d2491782a60cca48ac76d0d471d4c35149138802173a488c1b909f5243e0af8330921b1da4360490b87fe10b2484c75d0cc1241e3b487588e9b1d342dc490580f2016c32687550c89240e064828a920313ec2da82948caf1b5c31dc0790c76195a47fc06d01051bfe32086fe91f7057c47d48fd91ee0cba47dc32f11f3180c47bc6c311eb1d743ad48f3897e06240dc84e109f61c84396c7690e5923c612781b906560a44477c6c111db1da434f48eb800e00440d648e98ea61b12473c00300f218b43ab864e8c63000c317c6310c5d23963a387268d97190c36548e38eba1be2470c47109020ed246fc0b10515237600183a70c5e1d4437348db85da184246cc5eb0c01235e34f829287630ec400b48d58372234e27d88d18b6a0a42467c1bd0b1213ea466c3e90965) (q (ReplayFast.packedGroup 6 0x2c1e2c58618960b2bd4273835d0d992bfe3f08afe96070c9c1504b018b061412341c97f0d3e270a182c5f1060a09ac19786c111da1aac48f897f052226141558afd0c36186406980d5045e05bc22e8101037e1a0c3374aff8016005400986e495fb0c1c5614a1f8a46287a57dc49715f3161c30b4af78962167430e4af58aaa13042704af381a203b2578c3fb08212bbe2c285550b492bb618d861a95d71c6c34749258a32161c4924ae989c2075425e81af0a0901fe03f807b04cd2b9e49185a495cb011c0794ae3850a13aa570c3070dd11d16005874495bf0c1c4e54add923222a2549c84b15252aae21f8aaa8deb002c37a4adb807200dc0774ad98b06140a56ac0bb15aa0f8256bc3c30db52b5633088e3137d2b4e2ba856f152b206454a4ad183121382567c15f02a61f1a538c25902be29c41984acd8ba62a0a565c8e3082d1d2638d8748959310f405d8410958f132c29284ea958b004400480ce958717c45594a718d921c6c5384ac18a06142455fc2430b212af60ea81db035e011c284839f097a0d442714abb86fe132c4d38503048616440e2854502e613aa4a5c2530ac60fb44a54ab98b06169248cc5f1060e0cb43b38ab287df0f0c3a0891887cb0fbc1f28aa0956f16143664ab58996196c33c85ab0b52154c2c184e90a060d441bc838e9567161c30c4aaf837214545574ab18d5a1d0a557c4bf09f92ab622689b8955714841ab89c094c3002c5304aa9887210fc2f0852b105d2a9e295850494af002c52b4aa580f20ad434a866f03da2a8e08082ac9543126424d8930953f014c0ae80f2953b016429181da953703cc0768053129d2a6602681d68c9b0ff4069864c84a30944031821294df002c5374a9787fa104254ac0150026002c3864a93802a004c005870e95231a443714a8f836a162c14889150c312a3619382a495170314060871c9513112c2f04a878ac62712542c8c910da222c541c52b150311342f049d180b2096429189d094ff22fc22588b694fb12a43144a7b87d224c251ec521147929e624b8a7786f210ba53ac0030d2a07b2539c5d10d1929c60af8a6a94df004c00a86e094db1724216484585220a4c422883694d710f44e64a6982be096419849c980b2148c12c89c51392076a46fc18111bd1ba612786e8948f055421e8a4707c1299e4d2893503a9297e18b826b14be25fa532c44d1039298e1bf839c94c30054009882c8deb005400986f494bf293c1484a5d8a56222a52dc059088226a23a2c0150e89061e14d87d6805302fc032835900a2061c0144a4f836a293a3edc3130fb52966336810094af0054009871c94ab188c310885094a70a6c3f641e583ca239a528c6f70e26105c259835107c60e8a527c1b1129d29362c388f38ac623ca525c359082d292614d880c948f0fb44fcc66313f127d6077865f13b323b44bf49a184a616aa4a0c5ab11e31a2c3a148798536214243ac3d70cae0df2438c2550b55218643087b105761ed2436c5d10ba622ca434c5250996219627684eb07960dca430c2bd058e1fca0f3c1e71309217603183ef0129211606881af1315204e0c481da8fef0a6c42647db84d61eee0da82908f4b1f7c3ec88e68f330b8c036821e8f2b09342ab89308f2307dc51a80148f1f09f451484890212004c2fc82b28f1710bc21885d507051df626685ce8eef09f413d83ae8ed317ec3a382b28ebb0b5c13082650ea51d5e13e89408eab157c3f447538646020c08382ae8e9f119c2fd874f0ea309ec15b474f8bf60ebc3a3827d056d141e28385bd0a151d1e08783ae8e8b004c39d473d84d623c200bc79d002d1cce3d687328e3b1ea438e470f8f121c3a386c7810e191cee3ca88608e0b1e6438247038f4a1c0a37ac7770de91bae3d086ea8dcb1dec37246e18efa1b8235fc78f0d7d1ce601989a0876b1e441da434b808a0d2a1c2c3dd07090e061ee838087070f741c1437d87ae0df21bdc3d706f50df61a1837c86f70d0c1bd43b58f160ed200ac0150769002e00583b48027004c1da401790d2005a399c879002d1c7643a80168e1f211400b470d9026005a382c865002d1c0e43880168deb1eec00b46eb90da005a372c7db002d1b863fb80168d7f217400b43af875e005a1a5c34b002d0d361a6801687530ea400b43498692005a1a7c34f002d18e635f86388d7b1afc35e46978d7e1a5a338c6bf0ce1192e35f864a874f1c3c1d340798e1e01e2001c70f00051b7e38786f48dbb1c3c38646338e7a18ca36ac7510da91b363ab86e48c5b1d5c31646b78eae1ada31ec7550c7904d6366813481431b3405046918d9a1a4234ec6cd0d391ab63a986dc8b731d742dc46598eba1962014c75d005119f63ae86ac8cab1c7432a40958e3a025233dc71d0dc119e63a387448cbb1d1c399465b8e8e1b7a22fc76908bd19363b4864c8b731d3c2dc45438e76150a32cc7390a85117e381845e8cab1c1422f43a78dd60e9a0b8c67d02e104d633d81348ca319e409a40a18cba0282326c65b0141025632c809480f3195403c463d8c9a01e231bc65100f100a631e8028800718dc00146338c66000a31cc6390005253e01c89f49213148c48443e18876276211fc3e1047d23c615d88f08743253c1d048f38a2a23ca482c037120923861a788e0941b174c50649a1869226824c5c44d131526ae2b989aa92bf) (ReplayFast.packedGroup 6 0x20e4307848b17aa1ed417e84cd02b20ccc36286c70d161ab433c8ae30a1e13da419ca491052176441c8833106a2fac5f48553121220ec23a8bd892131fcc12c851f0312293441e868d105e0fb42d5874b0d222f6a346c5d108a61a32419ca491052176441c8a8317da20bc41987b502b224242bb883b17e614ac41e84bf178924265f6882f121220ec530c53117e5242626c8bf490672fb44178a8314c220ec5fc8bf5106615ec4844bf597da20bc5fa883a97f315cc5fac7f3149a2aa441e4bed9506154c524882904b2176441c83ed0a461d2421d85ab0f6a1d0453088e3078619c441d4a838816292441482590bb220e43c1882b106218445f685bb0bc617d43da8491061a05641db83310d821b24476872d123e1c6c4c486190c3620f441b85850b162a8454183f3105e10ec25944f78a621494417883d07da110402c85a903b213dc4d44bed9066184423c848d17d9252622083ed017605544a44a61906611e42468bd914c217cc3084bf3906e2a062e98a80955317445418836921311e453045d9949218845f989090f0a177c2ec8aa917b214942988383132e20da554c47d106a20ec28789090aa620a44198481090a11c43da8a610ae61fcc554882f06ae2fd439584e703122fda5facbf517ef1f5414e880c97eb190c5cb4aa98a6e14ac55487d497c31cac5efc69115392426484847d106924263108be117be20ec4148bf50bb2203414e82f705f21f543f987b5031202ec0a989091553293441e49098a562aa4484882e97eb18845f94be190662f843084bdf8c4211f441a8bdf0faa14cc5f9ca89106d2fc612c830d13c226525efc1c90c4220cc4708bdf10522fc4417853109d60a141504bf18c422f7c15c8a01090a1ed2500c25902a628025f7c53109d12fb62f98a60905b030c065882c8e930fb421d81590e912fae5f4857317a92fa630885f317a92f9e0af825900b20fb429180f30cca198c33c86c50e2e16a4198861509612f96267819712a12f8e3108a88919f233c4a74bd5906611d45ea48ef934a23bc1984bc58a3209642c38bc4940328045cb4bdf90662f7c5f0c5f50be612045304bdf8c2211c45ec474989661d242d549d1888227425eec65b0e312f6e12c8a9c97b320cc2b7857514c12f5e06884970f1523a6474833297ab121c5304bd3857e20325e8c6790d8d2f3e4768290979b174c223890a97971b4c1bd4a3784f628da5e4c27d02120aca5e3c71b0e692f160dc830d066213ec32e86c6978709640dc865f0cca23b4396863f119e0764029894f052a0a5c5d7830b0c9d2f063968962977f23b43968988977b0dec36a86e68caf13ec27c81b70cad2eee333871b01da286c25746578cae0dea5dcc5b315912ede32e86a4976b013405c80f2976716c430c4b7d8aba2df25d8c20102fd2ebe136826f0c592eb61b384ed175717242124ba985d61ed25c5c3ed087e01642af8b8b06ae16b426f8ad7072d2e9e4c689270b492e9624b891f0bca0c3430d4ba38cc61c5a5d0cb9d0ad623943b08600973f02ec5c18b78973b15ac5684b9b8ba214242818b9984860712544c5d315111be620986f901dd19c61ab852109be16cc207453f8556027c15482ab0a7e040433886ec972f02ec0a989b693df159c12989ee927724ec2564b7f8f9603145bf4b9585ea030414543d7887a2e0c2ff439587aa0f5c5928ab107292e4e32d86fc922f096448b4b9184f209dc38e4b8f887a2e361f9815d09652e2e21e855f0a3e01641ab83ed171317fc1cb86ad0ebd2e1e40a852b10452e1621e8410862b09ac18b89a5122a2b0a189c315062618da497c259125d2e0e3af86fb082d2e06441837f115d2dfe3e580c10e052df62608ad096f70df41ca473b825204cc25745b9818a030439d427384e60ff42dc4b798bd60b143014b77825203ba551c54115452d1613580d516892dd637384c30c612dce3668b35160e24c25b8c3c311c60d840c589c096df09ac5b44b6d84d626925b5c3170c312da618b82ac96cf0fec2074b6584ae056c1994b63829a03540784b618b0a18625afc12f05552d763e380c1018a005a5adc5650bfd2d661a28341081d2cce2618b3296af132c29384ea96ab09543e849738baa25ca5a9c26b062e0a440d789a7116d2d460c18631136301344d84183830606c40ea4b4f8522293c1494b4d899e0d3a5a5c4cf09dd2d26026818b03b52d1e0ed816b03b12cbe5978504968b0c541494b0595ea2c142b086cc8aab15842aa84dd0dda18e41fe80b508251bbe37783f49143228400a800b00261cca5a1c4970c352d062c18a40967f057c1974745911e1d1259ec5f30bea2a4a59dc05302a203ca59cc5f30bea2a5259bc25304b21fd2328cb35129e193c24d814d0ca12cd618f831d0c9d2cce0c284e09663014c0ad80f2965f06bc0c081d4965b10dc218837f08b12ade2d58ab707e6193a595c2bd02b20cba586c26b16192ca601c803701e12c9e17682f90f6d2c961ea83db0b512c8e1dc841696430d341a785ce963f0f541ec84b0963b2bc424f4b1b8baa149c55d4b198c5a1c1c24f4b1784ae056c1984b0b82ba2c2a58ac3fb0932117a589c45d16212bb62f8813315d904b6095812d0c352c4604f862e961f0f6c1ec8616961b0d141a3874c9617014c12d83f301292c262f8849b15d92ade2d585a507d22ada18cc5f10632))) (q (ReplayFast.packedGroup 6 0x24744c4483785fa21042f283090a1620bc351876d156620c651f883c896f1dcc3b786a90cba2622184c50b105e0c2441b85d3089a178441884b7179a12d43f9483185fa21042f285d30d421dac30c8a130b06125c216842f0b9203442818297037220f225bc83505fa21042f281c9106e174c184850b105e11342f083c3127210b4219849701a2186c3b987710d521c6c14b8293106206e42da8839107a12dc55d839b10760d442af851f09bd24e641a82fd1082179441b85d30612142c417844d0bc224e424b861b0ee21c6c41884b5107120c60af8830927320dc2e482fd108217942e983090a1620bc226842f01a22b643388773107a1aa428481af052d20c621e84ae905b2ebc3274671837219c4559450b84b2142a415c61b127212ba3f9c4470ba62f3449487b58286118425247858ab6061446e450b8a46142a338c915052d142e02c832703920bf4420850b087e110441a88371072174c150830d0f6a06bc0dc883d0ce20cb41658c188ce30c3417e88410bca0c2436086c5123e1a2c30c8bdb0b0606042828c050b96134c15c882d0515142e1868671106a142c22388368a170724193830900b219c441a87b5037220f42e88785035e0bf442085e505421fcc37187730c32160c285850506f2134c1c9882d06a22eaa3f9c0590d96190c3548691065a03bc1498bdb057202c41348bfc8f0b0bf41c3878501a220dc1ff84470f16178425a86288f6b0bf442081d90df21a1c34580d1123e1b1441b8a13121e0ffc24b8a0d107119c602c8309064e072417e8841105620c418685e5106e174c15087b503b21be434386890d1e1a2c476891f11c6199c33d86c5052218643388b1704da162c4a747b5906e174c17e88410bca01640d781b9107a1ed42a9855f0ace20ec3f981a7158d1ed63c185830a1614141bc84bd099620ec1ab839315ae137a3c1cae70c311be60ec8935052d19c605e835901de0e4c2098c1301a20de41fc8433106d0e7605a80bd0c590c261868308871302d407743298b562ac41cb4309861220f412c82fd1082149441d855f0a5620bc28783290d861b1c47183c311ea19e42d583ed10720e2441a847f0f6a0b2c303438985fa21042af843f0ce10ca6184883d0a5620bc02c850f04b20ca40ec81b50a4a20ec5a48b4705fa21043c1882b10622c5c1968331121e293c165814b10721ed43278be70c5a11fc41a843f016a0ff437c4329861220f412c82fd1082149441d855f0a1e1a1c34586c50e860cc448785ab028e20e41f185db0bbe2e9425d430b975e0a52184c1b90a1e0964184882f00b207645df8686861309640dc850f05fa21043c1882b10620e1c298883b0abe12fc4ff880d0302062c0c28bc307120c24185839d0d4a1d84505829504d216c45d786010c9e0ae419480530516309605880ea941706e4069894f0c5a014c36981d906f6282a1c4c531107612fc17e88410abe09640dc850f184a16c44d288ef0d421a940af83c30c7e197433c883903b213f41c485aa984b0bf442085311076157c12c850f18450e76298883b097e0bf4420855f04b206e4287863f11ca197433c81d909be13f42d5804706a20de41f185df0739308e559858715cd308648f8ab2983f154c5634c1d8abe139a60dc5e50bfe249c4ba4bf1861a2fc42c38259121927b612989ec983311fc3da49f993f203ca4f6c9ed0c0d305e3af8a0e982b16b42ff4c138872105a608c5830c3d303e28c85890b5130362c585851261302e48f8a1298130fb428b897497272e4c1cb4c078bfe1d6c25649e38a22161c4f14a458a22291256ccab30c322b6441e4c0584b20bf442089950d821b0c476872d11ea26244c6883d0aa6157c563883a9807263418688fc87130de4023850f07c60e24417853108aa20ec1ce835109bd30062c38ba697ff0b241964bfd83020a2a5f3c35708fe20d2422c5d10bc11f561e483728bb30fb425842fd8bb220e4524882905fa17744228837061a203414e87d514e22744220883506a22f9c1ff80b108492af6219842d0286028c06c484597ee211441782fd0bae176c0e485190a3e20f441d8abb106d211641782fd0bae17742ed8a491052176441c8783105620c441b880d053a1f5412c815f061a0cc436086c30d8a1b1c476872d123e238c1e1868b0cf226245fe883d17fe2aec4228835107616c44c1826d087a2af45a48619093612642aa858b156d2ffe1ff8433179a050c23a84a497fb0de41bf883d0b0e2fee55985ad09f12fe62ce8a7b0bda18625fac92d09612fce26583ad0ade2fb656389d793ae13a2324c63d0c9201a25f5c7130e3e247c365861d0b360cc25f4c57717d12f162f68bc497d306745634bd9861e09341984bd58b0e2acc30e85ed15412f162f7893095c72a8443a8355071d1ade32786b705a52aa626885ce950717bc30b4a7b87e629ea272c5b309c929862db8b4e93af00d41b942fd85fa2fda484c9d7066120ce496833085fb0bf4406474987da148c2d442fd8e9220ec17e883510660ae4524882904b2176441c82f90f6a056419986c90e362984535882e8e930bf441a8833149220a412c85d91072147c40682f705f21fcc3da8563149a1d2441e8aa9105d13de2b185a485fb20cc52488290bb220e417e883b09ee1fcc2b1890885fb20cc17e84f785ee203217ec8330572292441482590bb2) (q (ReplayFast.packedGroup 6 0x164211bc2e303ee003c03682230eba17dc13d82b1046e31b415b47c1910a229c45c8a710fd11bc62268a62848b1bc41fa406d801e002408582e300e201b43c841c183823032090c12103ee003c004810b05c609143c882af00e2041c3e087ed04bf003c50c826304bd3226111821f0aa6060427047c1824209ec47f81c90545091603682e3001e091409e8c890f822862644c27b11fe04841514c879186157c4654c858bca2acc611876b04b20f0c602885297cf06e45f34c838fd224e43f54c81832a08741124c7f8bca2aca63ec2590fa531ee12c87e698f32a741f689408243048413d88ff103904861ff844702411e663a9851d0fd109160fb800f0012042c17187510912005210ec5710f3101b60fb800f0012042c171827b00e201b400a832309aa1d442fc813d064a276c122821d0aa131ce2bd8573002923fe0c98b168f3315e400a412183ee003c004810b05c609ec3cc8489002a1e4426a87510bf204f42e788ff18de048c63882230302064c2b98a19024604841a885d118e531de559882298df08dc6374c738446154c6398c7598ea147c28c88c098eb1fa428887ea98e7209c2f285ff0ebe1c94273882098e307dc171827b001e276c10f8c6f8eba0c92090c121084923fe1b38c708f3307dc007800902160b8c13d879918de065426789db18e20db400a85710ea2089409e88fe98e3133c0ca84ef091215c400a4c6f83ee003c004810b05c60dd424481210ea20052636c13d06491e66007800902160b8c24487908ea7147c2918884838705cc0bc81c30f321d4a063c369018e10924b6c3cf0c211dde18b829082170b8c08585fb0eee25b25b8c0bd16e12a5e05a8a9698d7165c2c584b3095a05745504c698bde126430b85970959252e1ab894a98cf08043a8469b8ad6062434d4c65832e0a2a630c06f044d08c630d82310c2d302e0ae805301e107fe2fc832103fe0ac25bdc4cd12a12dd647188f516e91d462fc8750946b152c51a49f3967e302c36049d39116148c12c8059087e102c44f87ab10ee0c344e9814b02b62dec4f981b50c76193c36b8c6506b206e4445852300b223246308a9d0d221b8c1be839298cb293c5d780ef0d3f1a7c1494c61830200640c58869118927ce0ec86870d1223b447189f305212dee05a80bd01ba31824e9c52304b2016421f833113a61b140dc81b50362198c35680f301e202f41ce894f0da60fc45bd4c63861a29c2630c8310df130ee25f81b90a2a13f439b87310d521db4607c9831349303613d84d3031e285a409c52110252fe6078869f052d274e4e981d891bf0ffc4858abd02860dd400380d888271c04395841311be138a580c1af16012fb61ea8bf8977b17445f6494b8312252a5c5c51d171521761a1885c8c9b02d4326410f801a043a5cac4d51729010e02180450a0d2dce5878b729297148c4a5482d806e20b25d8c34118750f961ec83e494f70f6c6064a6187aa29ea418c03b10610d161a28a6095430f64550485d87b22ef20abc15710b91d4e16c87528f4b1de43d2479184f61e4251fc24b181d271e2938a3e8c9b09bc326410f8bf6043a289c513138d2e5613d8bb0962b09e45ca4aad8bde2c5243ac03d10e916e606485b894df174c55647fd8ffa29ba52bc89d14ad2efe2fc8bbe870b01141c24383808a0e0a62fc51904b20752416c053009a20b262ec5bd10c9316e39084e298b316f4298895098af07ec15b4c5581320172629c367084931462b98610989f26b407641ad835a0a2a626c13d1335312e237847b0029304e00f84e28ed31b14198446991560ffc45a4145828a11a4252410f821e09f4008800707661da460982b6989315dc1134c4786ae104a1ccc437073210c25dec4991779311629a84e893230d9c29a899098870dc427784cd08ea121c0054c078be615bc3084ae38a3a0fb422085e50abe17fc603875f0ec21d8c24d86ad0cf21c6c2d184b30b0a162c0ae8ae297db132c2818ac1075a15145f64381808a0e025c9cb93081d310647a85fe987f134c0e08504987b0d442764c3b86aa0d6c46e4c3980660dca61bc5e50c2d30ae3e480c5185530be15c82df185d30d620485ce986711041f6875a985f30bc3004375884a0f241ba4c31858a1eda3adc15509661d6c3034993932617fa493c5671319163e49385fe861f0c3c2c78618927317942af8938985f17ac17e4c2d8e461382615c6eb01821f22614c5f704ea0b841594c2787960dda60cc85504aa201a311c84d0c4622b2609c23d040530162af8bf697fb2cd4327849b0c352fde25f851109c12f9e2af85e50bfe161c3ac872d097e144427d4a39914610f4457483f85c20bb441f830710ad1f0611b8a388ceb09d433a46f58f821bd25e9c89d0ade15d452b4bc380b211040794bbf8bee17ec45049db847a09040bf43d387a6276a5d5c2c105550336009800b01992e961b489fa96eb27dc2ff4b1785ea240a573c41315b316cc26f4ad7893212ba55dc3ed09592ac62608b74822f045c2594a4985fa20fa51fc4cb134e2e645204a0b82be0cca4c4c8370d8524e62888c2291cf0a745e9483d8abe263217ec2fd17ed20de47a8a2a8f2b09742b28794906306d40d888e6905f050c06c450b830213b2184c8ed0e5a0a5427e80d106f210ca17ec2fd149220a217ec30d0612142c41782fd1082179441b88311566) (ReplayFast.packedGroup 6 0x147c2704a0d890211c452b89ff8be631424edca7f1195269e46388b51112269c46149d3927222aa4c9c8b7119222b4445837f179924e6465890589161f3244ec939066120662b08aa08fc3008448246b98daa0dea00fc01f120919fe2ab8b72831b0fb428b8c1a8007000c33f818c8103206404086b90fc1097e12a825e8103020444e48998aca181a44ac5670c0122460dc8a44911f065c0d58403069921f612c891890970b241ee43df8abe0fba1eec5870a32094c12fc567174d085e10b828a8103020444a889104be212c1ee83df179a223c44c844d18c621f244cc5d3113102061ee83df1122174c2258081085925361ab855f081e21ae4c085fe82f305e40e2408187ba02041ef886a92732f442d4489987ba02041ef842d10d710bc20380d88f3f069c501479994da14323c8c215024d1dde0dc82968337066c01782268ebb06ec316475184d61dda378c3c30a251ae614e889c88270624127899e87df26541e3c8f71319097e14d8818846f09bc069829483fb19f435041c3891a11e400a41c182fe2e540fe859082431154225838082170b245ff88f712a9025e2958a4080db09ec007800905c6042c0fb806d1902048410c8413031e134c0e081c304be08dc3eb87e90fc61f4c0c9821f044a05fc5018553184e0f1c0d780b110d6025c186879f11a20a442db87e50de21f743cc8357087e253211bc18f04be0fbc35c823687df063c0e182e3001e002408581f700da320404d885284bf063c0e181c1054908e641088230abe08d61f78bf6831f104c171800f03ee063c3ae8a30831f104c17181f700da08d40c783cf044908d6007823905c601b4004810b03ee320410c823505c6276a11cc23504320b8c0078009021607dc0368c81055e041c12f87d7061a274c506821e846b0724171800f03ee01b413d87510326087c03f81c702fe170c11c41c7846a071a3a8c21905c6003c004810b03ee01b46408751154e208c12c8821061a24e23a8c2e3001e002408581f700da320410c87910446154c44c82590ea122660e48c7510a621545fb84bf03722f04390479185c6003c004810b03ee01b46408219048e1d4641088230abe27fa209c79103ee0b8c0078009021600543a8810708251e46171806d03ee003c004810b002a1d44083825f0f220c0c10c8c81132622643f487d70eba070c10f87eb0302298a44cc1f7001e0024085801509aa22640c982e30f2201b43a8810718e12266171806d03ee003c004810b002a1d44083825f132630145538898980b0b8c0078009021607dc0368c8118ea147c0e18852954f0b8c0c0821f0eba203a44cc993101e003c004810b0aa60b8c03681f70f220c0c10c812119021d740e188990645298e60285e518421c8244cc821010a298c5fb8c8909ce2264454886f0b6a16b41b08c410d422d3a531c721123e31fc4114993801e0024085801505c601b40fb8751020e097c3c884d513261f4c0c98c7093b7276c506c1930fa5276e18181f7043e274e1238c829327003c004810b002a0b8c03681f70ea2041c12f879109aa09ec35c899305c601b40fb800f0012042c00a8751020e097c64086b918ea086419385530f220c0c0c08193190a208a4c9c17f13b6071a3e0c51f03160d8460e46b983860704269806d03ee0b8c13d87c10d7221ae10f817f046a099a3e0c00905c6003c08581c300fa01ec19283cf0f21195602c843f06ae076434488e307862b9a1dbc58b0569026e0e181c109a6086409082e3001e002408581f700da320413d80111042064c10f822502fe091c2a98c27035e08d403f8267010a025c04d8c71061a28dc3c882af0b8a0edc07a80d9054a1e7c14882970b6e19523cfc5e5132519562f2879f10d6035445886f10ea622143e0878300b2283453d81d9092e195434742378ba201b40fb82e3044a05cc11b48cf88aa14ac1d146b98d72070e0fb806d05c6003c004810b1902048410c875d043e064c2f281c30446134c51880150a8a2084171821f0302088c2a9881b0bfe20943af88cf0e4a271440a48cf8ba22a9a35cc193031e0a82209c1f700da0b8c111800f0012042c6378790847331bc1584237832607dc007806d05c6088c3ae818f00fe13cc0908177030208646378a370bca17e411c85050abe206c5c389c50e4a285210cc2e3001e002408581f700da08dc6398219043e064c413421980120b8c007810b03ee01b46408121046e309c63988cb0aa609ec3ae821908261fbc12f8107056e0f3c5df441390b2231445681f705c6082408a830d10b2274c13d81c90d72232425f81b908251ae6269817f046a099c04b86b8882709ec42c89d318da147c12381d9008e298c0c581c9054e05a420986a10d4a0f0c32e84df06a21ae452288c88d73134c0bf823504ce026c606441380a6011c413851f039221641238877113e1eac1a28291052e09bc4a780e101ca18c411488b70d72099c169809b06561b04365872d0826233c1a886f1119131b6123851f14c6062c1c388770f561a1c476872d18da232425f81b9134a13f45d78bca98db1a241e1868711da147c0e484d302fe06bc11a8267012e026c46884df06a2303637888b694c727fc46484d302fe06bc0ea86870d1223b41e188d109c108de17181f700da08940c98237104d28ce396891f13c62be41bc8a329433286c30d42398472)))) (q (q (ReplayFast.packedGroup 6 0x6746304d119042147420645a182be10f440b88110efe17f456b814f095e12cc46689cd092e0fcc40a881d0a6e11342e98cfd0d821c841988bd915ee1adc2d082550c9e1dcc13587f1160a1aa4149882101a2344267ec81710221dfc476891f19fa334c5e28291037a208a35bc15f167e0cc45ec82550d6d2bde198825d15ed29b640a82fd103a17c41838ac30ba6113430c8c770c362e1c2c1837f1482125c536491d861a247440f4d1f86fe2072510c81f104a0c3448ec1c918fa057c21e881710221dfc4878a710d821b0c3648815123e238c38d8ad7096612bc1f183e907e62474684881d10462e1c2d7844d06fe28842074377875a0ddc02e80990735347629b8a809a3715ec5494d19891a11e45494d098c32342430d4d17861a262459f4d158f8e2b3c47e4d13809a03ca187c30f130520662c3851115662f541f48818985b1c6c4e648198bda16b430e8819185a168a688c4310b92256248ec5191239343e31d8711093d34362b981fb0441342e1ae8416921309741f9890895ef2f641988bc509362bda684c49b14f5341e26684ea8a87199c2a14d058c2618625a6c5ef0932186a1b5c53109e213ac1b58b4c911f0d9c44789989a070d9c4fd888f911e1092680c1b918bd33fe2b58c0297f7161c396891f17f51f562998577033a1f52641c4cd1905098e2b982e503f626ac110826300e5139639286fb09ca103a438c51d0ac60fb443847d58faa13c267ec91f10221dfc18685b113060c3c24b8cd31045053e24d814e8c270cc4259822b17d905860b08331012612ca25bc7f102b21eca247c3db07b218720acc159058e0cba1efc25907bd08561868613096d01c60938071042a1d3c247442b91da2874215828b085e06940c9834a8857247c47680d108561e6267dc5d3084a0d9c1c18bcd0f6a10ca67cc27d0b9d2f5e5eb861a99ef1d643014ce98c5224f2607c2b119d20ada50cca1912fd286e4768c0f14361dda67ac4d304f6246a679c8ed123e0a4c5eb8a1299e3056447e498792ae0dfc4c3484197322b844204cef8a4a132c2e88173158215bc5634cbf8b0e32fa676cb2b0ece2b0a5fbc18117ed2f1653d8bc50c3133ae30e861b0bde29ea674c13d022124762c3825909360cc444e86c107da0fcc1f4872d123e195c2d6830e8c27184c48e85b1134924762c385191566184c48e88d499cf17c43a889150c35184e351876d0d4a19740dc85190c262aca672c76d18ed26762e9897f0ea203440d7842f08620e0c2e4899c99c7027c53a4ce1870212c225bc30d0b0e12dc30e4cdf84fa042462b801299bb29842d44cdb83721d425d9cbb3052125960c98964838b07142824a1d8b82287266bc2bf059229244048a0300da335a66cc8f5190e17fa66bc1a50e3933561d08035073d33160c58cc499a7247c4768cd2943b09a42e68a1d0525334e1bf8653130f03443ccc5d5052e0a4c0d785b11306186424b85830f3105163298957130e17340a24cd1811a12ca419c25910661762667c5270996256a666c4b110a523f616588fd145512c62e88525096132962b98ca4999717945ad8a7a827304e41924b99849e2ffa0b9c5090a0605cc5cc4cc984ea246a35fc5730026002c35f4a638dfa16b453144b189962e6c284800902e621a2047c08f0961331e0d2828a998b0d842714c0f91da247c6074cab99560a2a661c1ab032e1c7264fc407193d33061ba8035084932fe396891f09f616b457c4cbd80160dca65dc4cd0aa132e617287f0996f21f44594cb58dfe1dc25fac47517e932ce0f0817e98ff149c63f4cb185ba202a0a2c145056512c604984b092fb25f42084b43857a1eca21bc3f90b5e2d0c21b430f8c320c3c2c68aa08c2716b430984fa995f31ec48c4c8f8bee323a656c2c70f6532ae0cb81ab0e1d1c1645b8705059206944004ca98c32179445b441988ea121c20c8aa90b9e0ed4005801500260d3a653c82705921fc24dfc80d05761fc2206c3570786238c20689be994b18ac308414f829e12ba651c5f70c212ef62928bbc96bf06440cf871c8a7f2d7c29f4aa98be62aa2650c0c301962c8264fc109015d327601984ec99370bc44a34c99806613ba64bc57109dd06a61b881a909dd325664287cc92b306744ac4c938af215c452b4c918016004c00a86ea991f0b943084c8d88f6295a645c4ef0af215c42378a56991314b429b8382981b11bc6064a7981a229e2642c479091a295a641c56f09dd320655e842498ff132c4bc84750ade15d46384c73880e173a606c47b0886303400580130696242a638c00b002600543824c6f8026002c00a801686db0dc41b683b5002600541a44c6d88ee122452b4c6392da11d452b4c4b90ea0e4a020c041008a10ca621c8a5090a1f0a613c4cb033a13b2610c17303892fd62438a9292df25bc0ec48df82be2fd4197482f87fe237c21941c3905e10b2040c081038501b6040806c831f02040c7409b8102026a60dc08118e50876040821c981b02046254c058102320210cc08104312f460408c42819b0204066400b8102002a009c08100251e3e040878e93d702044f5401581020052470c08111c10c8e0408322810702040414113824e119c0894bc18af206a41b784f0970b125c30e4aa7880a2f4a53fc475090e295a531c8e509bd21ae4358b84948b17cc2fa8a5687a700c41e983729463) (q (ReplayFast.packedGroup 6 0x16c458349ff81e2074c06881af037222bc45d898b153a220a3ddc6c50d161b0448f88ed10ce224c5a7826d129e1ddc4578a9d1176220c5c0844d0f3107d66278330838b1f9c4018c7b042a22ec0e28439147210fc4418b81199e22e428f81f50662038c07481db0d0e23b448f879883eb10e436086c511da247c345879901ca076a0e2c7e70f8e200c17c8215117631ec4338893077e056c0a5892d1442071419686c10d861b14476868b13fd07162e887c710061f9c3cd88930bfa1eec30c858308f2123463785f30ae6134430885510bb607e40fa81c49443219c44987730ed61aa434889ff953a220c66788b90a3e2dc44fcc1d503b62d3c0da882c8f7716c42d785f105a6104435d86f7056a23b43dd492d817a02d407380dd10620a5c49a81d2877f085445d879b10ce224c19886c10d861b14476891f0786198c3458a9d1106333c45c851f16e207540ed8af5036a06c40298a9b073a2d3c05a864f0b6a260c318849d1462138c1df86e6899322f4034c4b700d20b8426482fd07b2248605d830702be10f43b489ca87b30be43ba87b90f7e0b8417e83070be20ae40af843d065e1b0436488ed0d56247c38d8b090c322b5c135897f0ea2034c4c282ab045e05bc080866d0cde18c415a80bd07b1132625b806905f21f3417b8809107e04e605d815f087a2482034c069096e04e418684c892431da40ac44c9899210f40af825511af0cc43b4c9090c73057c364871b0c711a0e2478b4f011a16c45fe44c9853a095406fc43d02be0cc4364871b119a2b5c362866316521b0448f848f0d1623b4484814f095e29ac24b80df0fb21f943ee8d09178a11342d88cd3052206f43f540df923e123c47680df042a2f14431885b099221ba09cc30d00d204e425b465982be2a7c12b859f8cc61da2264c44d19a508ae3d787d100da030406286e4827308ac09c43d98d8a1b24331871b19a203ca115c43d02be242209cc15f087a00e409c82fd02be1af4198843d0be220ac24d849907b213242cf87130e3e1c5448f864311c618640798417045618dc32385a18682008412c8a7b06a6016a2cfc29d02be04e426482fd0d7a17f456f815f06622cfc21e85f1105612641ec8259119a1f642d086830ee61dac069864311c607a40798021082d132617e815f0d7a2b7c198843d0be220ac24d849907b202f405a829d09921c4c47686ab123e186411582b504b219bc3d2810104d61d440b782ac899310f40af80b5017a0bf435e8adf167e17f40f4c4b3066217c4415849b09320f641268259119a16742cf863b0f4a1f642d086ed09921dac0f486588d7b10f436086c30d8a1b2448f88e30cc61c6c59481758be220ac24c88cd16b2342209cc15f087a04e40ba881911ae1af4049808b13f1235e14e82590ef1206624d814f10561c543f0c8e313ed1af609c8175053a057c21e87e10e261c7c38a88ed123e190c471848f01e6105c4fb83410d791f860af843d163e2b5c25982590fb209345358bed0ee61dac32188e301e61e463f084168d7b00844158619093208ac0b086370c9e0d4c323808d00b518e621e84b315ae1b0436186c5123e238c331813c807300e401b803b17f108a60af849b029e035441587130b62235a0bac27501620a7414580bb0bee09643e887af12be0694246847919be1b9209cc15f087a0cc436086c30d8a1b24476891f11c6198c345871b029e12cc1f9843d09662b5c594848f04ea17dc09e80b1017602f409c828b16b230a4158829d015605d4108808d01be193a108c2750fa21f943d781a5193e1b920b0c48f178904f621e8b29082e27dc59183411a1104e621e8ad7091e09d405880bb05160a745ac8139119a2f1209cc0b10bee08a41928139027a0adc06f87d10f221eba06fc1b503a6037c14b408d975e2d3a034c30d00d21f3405d87a710e6057c21e808d058e056436086c30d92247c33988e30e36047c20b89f715ae0f040318d08811b01a43e680bb1136057c21e808d0ee61dac3b886cb0c86238c38d833117b203cc20b814f02c229ac12c87e0811b18ac40480690f9a02ec3d3887302be10f425b82110d861b1436488e30cc61c6c4fb80f315ae053c25988cd0c32023453d42118f9a1e9c439889b02be0cc456f8bd904ba29242fb8275128e25b4461849110321184514846708c622d446382b70baa07cc19281411659078e5e786f680d318ac44d88730f4e184c4048255022a057c198843d02be1b2438d88cd15ae1b0c47186990d82247c12a814f09660fcc5e28d090bc616bc2f68a970c2210443768553017a192c31c806903c60842309c9ff190916860a786130c3213962f885ed0bde0b4c35e86ec881b148420643bb87720eec27244b7903e288441284b7061a0b9e15c87d302be0b9c3d987d5125a0cba173c2b902be0454173830505f912de186881f14421f4c412815f087a20443bf85a10f6602ec3ea87130e3e1c5448f86cb11c60cc425b841704ba0d44490882115922bc41ae85af1a112486299857714591f5605d815f087a2b5c490814f096623344e68497103a0fcc40a844d0a6e33f432f8ae514a1168640f8a210fa6209408a815f087a205c3bf85fd0b421c4c38f8715123e1b2c1e18331048e095412e87f10faa0e1c53682a70d6e126c30e882b17d6161c2cc85ad104613845f488208fab205468887d50aee) (ReplayFast.packedGroup 6 0xe74080827102da0ab4359867d0e361dac070416b838a007c413808b061a009c17380390f66123421e815f030224240b586c10d921c6c56b84af119a053e0a78a6b092e205440e844d19f905ae3d9815f104e0cc41238d0d027311e454a40398fa610f40af881710221dfc05d87d510321c543f080de804f247400fc1c5061a009c46581cf0116060400f8327038a0c3401388cb051609d4134815f0f4e10f44398b91149200642f8892110721f3409c880903360aec36086c911da1aac38d829305220aac56b816b1621007e0e2830d004e232c00f803905f2292449087cc803f007c058832701160714186802711961f3409c8809039a066a0f4c5ed16c1073621e815f0ed1066e0af8b3f04160cc209cc62b0c25007e058815f061a10f400f824711ad007e21e815f061a02c440c83270116071401381cd124204e408a840b11961e9c0c08873113629243f688091a1a01cc1e78a5701be116c00f40738336089c11080cf07a201cc0f980a500f60c9461441cf85ee0be440481390f990736013832703920a92013c30d038a0a7401387ef039a00e417c82fd12421eba0e6c027053a0c340e2808b0302073417e81cf051609e413b86e50032057c4908305057620e42f887df0fb21de421e80df121202d435e81e917b21c4c3d288ed02d61d420e7c027053a073417e88390be21f7c3ec8779061a022c05880de839b0c3414e80270116060413a828b01621f7c3ec8779087a08a406f85ef003f27dc495801e81bf10f40af89090c722f6431e8645066220ac24c801f0e261c7c38a891f0c86238c30c80f30b42105a00fc15f087a242431c8bd914d6233457b87730c86007c0794027887a057c18681c50116009c15c8b3f0d8a1b24331871b16521e6456b803905fa24840e7403985c20b7416f880b02721f3a013c43d02be0c340458181004e0bf42f8892101be0a2c13480391072073436086c50d9223b4355891f0cc61c6c4bf87db0ea218643cc8ad701a606c458684b30c6629843378aa2839b0c3453440df804e0bf421e815f061a022c0588a690d821b1447686630ea207340794027861a022c0c08275051602c421e815f0072037c01380f306822b2c3304027887a19640af80df0c7203cc487865f0cc223b448f88e30f76009c20b422f8ae6089a040c12508f2020460d81f90449073e1ec82b9167e1b0448f8b090d8a1a2c35588ed0be221dc3e787bb05ea09ac4bf875110160aac06981cf16a229620e8c53d0f9d07160e28825064e17f431481c50bca057c21e830d1056126424d85fd099100c60188372838b1794045818103a20c3467888fb038a0ae415f8a4904ea04f4145421195161f320e8c43d0bca060414e830d19e223ec0e282b9057e0bf413a828b016208ac32c863914d104f640486dd0f99037e21e865903a218e4487408b864e102c03483bf0f2a022c14e830d1259022e1868327081601a41df87950bca23ec15f8a4904ea10f40af882b09360ae40e28cf1053a037c11587af0fa20a2c03681a504221b94068809d027a1c4c38f88ed123e1b2c3218293052e186419880f1138609b4117808b017a1e9209ec32708160efc0348795053a10f42f2815f01be23ec15f8a49038a1f446788275057208ac4ee87e90fb200e41dd40df887a057c01c80df0e2a259c4718b5881bf0c9c2058069077e1e5414e843d02be12cc2f2882b0932096448780df027924b61df80690fde22dc4968a71042a2a124b3c15f087a1c4c38f88ed123e1b2c321890f0f321eea496c0690c5110ae203842a90732d1448a8b088f77095c12486828f3302f4689413d8d8a198c36188e30d82247c0af843d0cb204f23cac30d104e17940af843d1056126424d86290993132441385e5102e20443bf871f0e2a1b2c47a890f0f2a17fa264c827087a057c40e88110efe233453584c9102a29bc41046dd80da2a2a1dfc069104a0c341df453d818a1cca1dfc3bf087a057c3d388cb0bca23ec47e82bf101229243e6806d15161e7c461853d19b21c5229ec8730bca0eee25983bb0993179441584991212157c68484b792ce17fa1ddc569077628521dfc8cb038b179416488fa81c3053c6824069896e01a426480e1061a0a740e241e381fa06fc0e9c49f0dba1a120e2c7e702a6074c40182c7049e0cac0a980bb0d8a198c4db86c311c61b0448f88ed0f36219c44981c516622ed40fa808d169e03543838b1d1305074e3f380bb02a631ec19886c50cc626dc1df81c583a628e2070c4c9096e0c3414e8069096e13240e287e7049e038421c8a39087e220c0e9833101c603a40f18687042a076c45d851f163622e20e9c88308721b04362868b03c6034407281d3035e06e41afc98b1175078e48f88ed0eee22ec5c0879881c31f9c12787c70f36219c44987bb02b6052c49680e1107217c415d86e904d611e424686c10d8631bc47686ab123e238c29e87db14be0aac30d84170c7611741af86ec81c3224c43387e7049e1f1c3dd815b029624b410a88bb13fe06d42c581e30ee61aa4348829701c2074a0f1c6190b62078c4fb49ff8fce1e6c43388930c6e193c4ff88b90a3e28845a48b51011a0ff435088e308212886343868911da2dc404649ff8ba2132c664848d115e149458d840517e631ba3ddc86711260cc436086c511da247c331868b13fe014c0268b4f0f76))) (q (q (ReplayFast.packedGroup 6 0x1b1434586c3078609640c4819b0ac6160c574401f847e0c9c01b82a1002e0c3410587af003e0ae416482bf0fa20bf40998269004d007e186820b09e6010c00f85530ace2b1c0d387d0803f132c29285e50ba218041f7875904aa23b448f87d10c32069c2c181330a0a007c17e404384161f7c3bc85e50eaa1fa430087590eca1d7c47686ab123e1b2c3928619065a0cbc2c5859b04aa09740a580790d0a010c09982fd0ea209ac0b5c2a902de06fa099c7d10456280a021c181004e1384273809d09860d843d240378bca08fc12c803707aa0f6c58782e70ed61dbc287851f11ea19e444b816d0b4e132c3fd855309d6069c40b40378bca05ac12c823f064e0c3423682b905920afc17e84c90a4a132c1508275006e154c2748ac700e206040d3803505121b843d8810f0212010c1988147024e0f443fe80750bf201f403d896a80870c9c15085e502d61b14021868b17b500de193840b0542132c29285e502d6174401b8133034e1e7c56384ed0af215c4019837315822c6c02284288267148c0994043899614942f2840b0d82247c30c8583008604cc0d3879f158e13b42bc857100660dcc58d84298f8a31c40368b15075d04ce3fc8b1b100100de26585e504b2005c25487830b06162c28281af006e0cc40a585ff0eca1d7c3b086910df619e40ec84290b5500de2f287830b161b0436186c50d8e23b448f88f50d1619e45098b5b03b216ac01b832b02660a5a264c2590bca14fc410855f099114fe2f2816b002e16842af853e8b431f24402806d1856280c0d282690dd5132628f84c88a7f096428f85e509931e0c2c585ff0a3e096400b84a90eca1d7c3b086cb0d221bec3928679066216ac0a5842903b200ec264834186820d1c26f453d8bfe13263ac876511da1b2c34883311692052c0ad808d0c9d11b62f2825911f20cb2090c121177910a601b80e901ce2c8c19543d98ba214942658b2f158d08fe11f83bf8fde0854464424180b2076211fc327047e1fac15085e5061a2acc105876b0f5e0f0c47a816d0fa20bd451582bf05fa09d411589dd14061d545fb87e8847f090411f43bb8a32096462f81db036e0caa1afc227044a07cc133432b80a6016437742e7961e248c59242418bca005c10a816b0f96090415c82c9057e201c17e818f831e2dfc50181a50e0609a6239848304bf337c2fc8012848309642f288f9132908fe10a8822845f159c1f7420b82a623f20e7c2c904bd05ae165891711ee05aa0e6c55f06ae18043af86fb0e4a2b9a0e2cad90829067e0cd85630de21d020cdc25509ed064628b88c682eb06940c9871c82db0b24493416b8596180a0a7c343068e13e2085c1890ac608d203fc2e11961009e01381990322067c37040278fa206940c986e4803f06bc3a84017803e22f400f881f002e0a743f34017803e22f400f881f061a005c0138803049e0ae403f88bf05c20be417e87c7159e0cac36086c511da198c5cb888312fe1d4439e80d1035e0d7c457407f803e207c1868017004e200c1278d1517fe042c16f86c10d8622e417e88ed11ea30bc2a9828500fd027e0ad864e80ff2b1c66d88ba804f0bdc17a8d15117d005e00f88bd003e009c00b81891172207c0c0830d039201fc45f8215117617445638525099615bc2ba8c6f013e0bf42f881138dd2040636080e191da247c3a88b010c31027e2fa8275199208fc236850518520adc120817880ff093c18682c900d326245ff4017803e01a445f8803064e207c0138181061a072404f895f14060a2c17e85cb0b8209e42f880e1091a005c63d806f042a22ec03f814706621b04476891f0ea2186c30c81af115e125c2c185050bbe287203fc8bf0392044c23c807f045e31ba04fc09f003e01a445f8803103e009c0c0830d05fa038408a808116b9038613581c90f8e2b3c63d89cb11de1b0436288af117623b4331897f0ea22e5c06881af1316220a04fc01f00d222fc401881f039217dc63d82151176027c08a821916b9027e2e8801f061a1f1c56783310d821b143318b97115e220c5c0844d19a605142148abc80d3007c401881f004e0604186879b1126345408a809f16ba280c034409f803e0c3468a811510061e6c449806d00d30bf415f809e804f0c9c205801f061a01a445f802705fa0afc07089891081038600f8327081601a445f802705fa0afc1868d15022a1e6c449809f94561d6404f88ed03621d4206fc6c111da1aac29f897e813f09ac15f85e50eb21d9447686ab123e1b2c4bf87db168a26141558a130c322d94045c09f0a8211745524027864e007c186840b00d222fc2f2802717320b2436188f5112901c60cb8970804f102c00f879d064e01a418688bf1a2a200c40f811500da2d7413a828b034a005c0848071028e007c4018327003e0c342058069117e3454036881f022a2d743cf88b90bca009c19886c311ea00e62af85fe804f072463d401f803e209400f843d02be022c186802703361b04364871b119a2b5c484814f095d009e00f802701160c3440b88110efe038401c82fd0be210f40af881901bd00e6070801f0116071418680270072205c3bf82a7087a057c40c81cd12121ada070c01f0fe2022c18680270072205c408877f02d60bf421e815f1212038436086c30d92247c471871b02e903862f8843d02be20ac24c849b121202d45ec864f0cd6) (ReplayFast.packedGroup 6 0x9543e882f7054d042e074810b0fa5063e13583070be2272c36088ed123e1d344bf80d1086d042e0748017003e188408582fd037e0af40c741bf802e007c31080e902160bf418385f1095209ac0c789cb0d8223b4355891f168a1d444c282ab15fa0c6430d816f03c5063e24287ae821717dc242810b05c218444b684710359042e64784810ae611c457f40e9802e007c310832701d21154539810b137629bc4de85310b7a0a844ad818f0c4206fc1708cb705f906fe308896d08e215bc00a801300162fc4381410b803e005c31080e908aa29cc63a83870816042c17e81bf002e188422a8a730432085c18385f104b221f419687a310de1b0436286c704d623b4355868b0cf22a3c4c282ab0ea225fc5a48aef02de338a10cc87d1181085e00b84a90312093c18385f110fa158c37482e70f461e0c36086c30d8a1b1c2c586ab123e1a641e1868b0cf2186c1098ad103b616ac1de85b5065604c4155410b8c4217dc242810b0c2225b42388219013609d40d685730026002c60780cf042d074643e81d0835b15fc2a581ac8433154c104824f0afe152c0d688210312147c11a81d0835b09d415b8c0f000e004405281ac82170b84172882118fa1fc428f810b03a32e1c422882281d3005c00f862101d208fc40a81d1057208644df84811672251a11fc62108160914090823f17e2221a122c62105720a9c0c7c18f090a21820c7c2b90bee12140c7423f88161884090824504e60bf41348485047d0a9e2bb81a70902251c47084ef0be617d465e42738bee1214308896d0ade11c450086f4848b0be417082fd04d208fe43e87ca81d3005c00f862101d2205411f824505fa0af424287bc848b0ae42fb84850c2225b43de8471058e1fe460d86be847f0964442878d10b61d4c00b801f0c4212a418689950d821b0c36286c711da1aac48f86730d1619e45a4823f05fa17c41358b450ea225fc30d82ab0362034c22e8b18847f09643c6885b10f612a42fb82e1090a18443de855302a602ec2d5811f01120ef4046824481d31d4c00f801701d2005c00f8621047e0a9c16982fd057a09ca169c2b90bee1214308896d0f9211c41638c910ae62012153c017140209ce24287c8847f08fc15c8017003e188413982fd037f0af424282b910c2120415381bf0c210a9e2f985f50de909ce21f805904b20e541ab85f704ea18442a989c9065206040c5818507e20a2c0588655082e06d438086fd0c8623940778341129d09a65cb89ad15bd08fe1ab830d00b210fc12c832d072a1b0c3628b710d5a0e5c1c9834307b609a2074c62103a2086407482fc84330ae42428cad0135074650080e28243048449e41bf8ae611c437a418f8c2225b42b784710dea0b1c3fe40e9890a2d0a04dc7f10bee323c4b685730135038e24287b2813711c454a407d852e09b40df4075834a280a021c6a901a21dda01bc7cb031e201a00fc01f047e005c254840b104e0c3402182b9006e231403a86c10d8a23b448f868b01c601f404d82fd0be22d4c30c861b19c2160c24b89db133901f63f7818117b601f2071c40b002e08fc00f88270fde0c3402182b9006e01d43628663118a2e5c03ec88b163622da03ac8c50fde0964198814702a61f3c03a8841101611cc24181a7114215c456340758f9e2314193809b034e0a240d581970e66042409383d100ea2efc03e807b064a2f2204dc2750f9e231426585250fde174456384ed05160f2c01980c103a22efc434809b0b9e2c6c2c083b3081100de02182b9003e005c11f87ef104e0c3412c85d10952038c19886c10d8a00dc476891f0cc60bf42f8897f0576186c068880b092e276c45b843119a610ac44580b1136d038e00f87ef0a3e010c15c8827061a096444f88770f56054c0a5815b01c61a8435286a311c618fc3b68b4901d2061410c82fd0be20c64327839d0c5a0ff413984db082903a628f82591692056c0a581db03aa03a454b883081c7147c44f88770f560a9c17e87db12fe297c32780e314422d22153c51f0572209c44f88770f560a9c10c84290d0e1a2448f83c308da15842b184e505a618641db86ba88db147c51884e70b6a0d845a74429969227e210cc2750f9e06040c4828b101608640e84043803e08fc3f78827061a0964205832d0d8a1a2c3568043118a149426588b71636222c5de843f0a4601645ed8379030230f41c9404384b20cb4362868b0d82247c35588ed10ee1eac28f8b49008600dc17e85f104d62d143a8897f0556186c0d88b12806f010c3e786c70cf2096428f8aef0d8a1a2c5a486c1123e23b444f88770f5609d416f80370ac2158c405821903a20a2c0c081a503aa076c39981b100a602745a788310c62260c24e86e683a31f3c06081d087b7096419686c50d16147c5a486ad0d8223b421f805906ae0e5c2cb83f1121a2d3a01bc7cf0d8a1a2c12c851f16921b1c33c86c30786227c43b85d10b4a16ac2c1803710160864134888b0a562ba40c08a03162a0742134c51f0d860f0c36088ed06ae0fc426f85b5169d00de2e88189006e272452e40438d8e19e412c851f15de1b143458b490cc61b04476889f10ee1eac00b8b9711161154021856104d216c42f7829305221b9c06981b10c6109a6360891f0c36125c66988b68087147c36386790d82247c47685a50b0622dc4c385c9012d00de28f86c70cf2)) (q (ReplayFast.packedGroup 6 0x151456341cd84b222cc0cec5e5061a265436086c5123e1a2c30c858307de154c2ca83d883230bdc0ba828a82ef12240b5c47704bd056e41b876a81cb158c0c486c30d8a1b1c1e1868b0cf2139c0ed838d0b5502560bb8ca080e709ac4f08ae080c315a426f40218042000c412405b8a9e05f426b40218432000c00b8061004213cc00b84a9061a067402d8a4904d617c44e582bd0d8223b4355891f168a0aac18c861b01fa074c0b5405b82a6045401083ad0006005c186819d0fda0864205807306621b04476891f012a230c02d8439087e222429780e399a6261c24b85c91682187204ac5d5099614a40d08cc9154e13aa039c2e1064e056a02dc21905c217dc05d8153075a00842ea8017061a038c19880d10d86238c02d8611096a12e44be405b82a6000c18683310d860f0c07180d1075a00842ea80170432154c02d88090ae615ec52b84a1080a25cc6648889097a1474517405b8006054c05d830d06621b1433180f30d860f0c471867301c6035400b84a9113621cc3d3819d058e047c031806700ca33ac5788b1d039a1c24323805a8043000c00b82190042018624287cc809f073c40440218006231c186802114922bf43b389ca804302ec0a981150006231c2c3830d033a1fb444d87a70432102c19382e1009e10fc03087730ed61dbc36586430d520f0c32e814b06622f64123825510120664501802101aa18ec36b837b13c6230c2bb80728043222443987a7052603ac14b85b504da09bc02381af03be251428788c309f20dec369862d0042304a030c153022a161c001801709520c340ce87ed113621cc3d38219156618742d885ed0bde0644149829101aa034c07281bb037a127c38487070e1618c436682b500c20fac12e814b012a1b220c8c2e108160c9c47686c10662056e1238255101206645068a030c1601ca027c0bb02a6231c2c3830d11361e9c1db825d049a0eec3b9876b0ede190c35488e30cba056c07980d501a6193c3c888c710e61e9c0c8804f0eba234a1ddc587002e12a41868ab30c3a16c42f783bb01aa343a1ddc69f02b50ede05d8153061a0cc436086c3123e238c4fb8ab2875b000c45a419d839206721cac00b002a2c821a3c28b193a21921a1c43f129904a6094812d0b620a4a0b5c26b0be205ac3a84341923e23b42c581b517650cae2ea84cb18e6330a097c91f11da04c409789830525098e4d5802f04c507161ae856103890c960fb8c0e848b14a4122430587aa0eea17dc58518d50b9e290865485cb0c745474263875a098a169c31719cd0a9e1a38ab081030bec040427385ba259212fc2e304bd09a62948c26847709dc47f4179847605e2122c4cb12b108d62d98414845f0b8465c42198006022e04588ca83eb2ebc149415b82a602ec076414b82b60974198408b861a082c034819d0392000c3d3889b03ea292415f826b060a052c0ad821911da1aac045875102de261210cc7591455022e13585e511da1aac48f897f0556261450986190632022a0fac30d00d2000c4048825041606740e7c199027a280a034c2c904aa01a20cec003151903a616580e8831f069c09940e9904a2024524813d0f3d026e15f887c803f08543f2400381d2007c0018533002e102c0c7862117c6026c1c381211165063e074801f000614cc00b830d053a208c413820b0f66063c653819d184e2b1c1e5857108e62a520c7c01f002e000c074829d104e208c29984a9031e06743f8819f84aa08ba0c7c4cb102e1dfc1868ac709da154c1e5898d07de300c3ac825504ba09340a5891f0fe218ec50985710e222a5422d849e81d3007c0018533002e03a45f181e281d313cc00f80030a66005c074829d104e20542f2830d18ee082c3b587b311ea05b451587f10572239c0ce84730f02063c2bc85711529063e278836b06ca097a074c4f3003e000c299801708160e1c1c182190ba6112c5448997053a161c28b8827039e1fc40ce80e90b9212d421640e989d621942bc85710015000e001819f1041026e00b86211102115453988b28007000c04d8017003e067c411852d17c62072071c153017607d204dc003097e005c310801f0432174c5f1853719120a7440a858701d2026c17e818f01c508660f1801e813732e404d42178a8e135a0f1c29d1039073621f83570a3a2b9c26f80b5017a2ac2001c19f00062082073c75f1455000e41385e50abe12dc001407d8b0a29ec36680d50d0201f4149400381ce0c340e682c90abe179430c8a13000617fa04fc14b013d000e24b858b061a007c411877f1022072400b87590eca1d7c36586ad0df61c9410b83310b3616740f1843f06ae27141cb84df15ce013c26180b50005085e3af87250df61d641868823102e1dfc40880170296056c0f1864f087e0d5c28e84df15ce130c1ce40e7839a157c2f28017131a1d643b2875f123e1b2c356830d0c32284c196832f0b36167424b80e71046078e40a845519a620720e6c55f0bca007c00b85870a2212fc1868ab30ed61dbc1e1865d0cf2144c26f89e30b4620541a8837907c614dc22a839a837f161c2af85e5131a1d6448f830d0c31067e14e801e81cf10fc1ab81cd01ce0e5a085c3ef119103a628b819e803f03a42058017003e042c3e98621037e29bc3f241bf8c42078c17e8245024206fc3f541e38bee0b84308896d08e215bc57f41bf9232) (ReplayFast.packedGroup 6 0x2d1c5778ce281b70c9c06d82a0835b008443f40db8c4212142fb82e108fa25b4308800308e21d142b981ac803f005c06d838119de007a06dc30d002e22043f2842907b202343a9848b00b22b3c12c89d50662036c36086c50d92247c331868b0e36123c07981d9004a218c52783f1096622ba214c47d0119106e10a88b2811b000c451408b923609f41a54017811a0c34465801701be022c455898902172cfc19788bd02a611fc3e6409b84ea026a074c0cb01861c7206fc2bf059203a2027c5f90ef9005e04688cb113621cc461841b117a057c085830d077633c400b88090f9a22ac41281990192013c58a8a4919ae037c24c89f2883702343d4841b14920c1c01088ab116a11a422182490851037e13582bf060e1794601832f0ad2037a214c47f0d822b7c3e6441b811a042c41288cb083610a2236c2cb190e300a214c30d1196082c027441b861a01a2085c08d1519027e0c4809e81370b7c481408d811a026c085841b0a660c9c45b85d3000622b422384288837026c085841b0fde22fc4458003061a22b412ec7f306f21272085c09b0f5a023400188ad08a2042c299830d08360ffc2e98a8907b60e0c26581a308da097220dc09b116d042e04d8003115a11443d6808d064e1fbc18688b707fe174c10a88c9099624f4150810b04bb11fc52487cf039b09240e6410b84ea042a0e7c65f01dd026e046825d0136073c299832703c6111c2e98428839f026c12e808d064e073c20d8a4909921fcc67483828203040459f4113860e1f9c089880289930c9c3f28ce90991135e40a8441103d106e193841b07fe174c3f983830a4a132c15082750b9e17e42fd836d084a0a24276441b864e33a400f43d987b222020e7c09b04ba02342238381083629243f281cf09930afc18388af167e1b044768b6d1165106e223838109ae174429284cb0a0605cc5cd84eb09da106c13d84c889af111c00fc01f116513262a285cf097317ec1b6446d8702042c13e827b06950f6e5e684b51511042e1ff85cf0bf212d4606409b84ba1794046809b0a660f6c524830d053a11b42e884cb01c21b0456f810a88db11442f2838308da1a8c672446d92fe034440e85d312510f6e14e83db086f0b2c08543db8a660c341ed85e5033a208c2e884cb0346063c360891f0c32160c61f870d080633e20c7c30d031d067618685e515661dcc365818f865e054c085c47f0f65026e12e808d0216292418385e5013606743f585d10a4a132c07086c1031d073636089ca833b0c1c55987730d96063e56f847f0f5d026e15f819d057e11441c1809b04b2265436088ed12fe03440e6886d1251042e12e808d064e042c16482cb05420ae421b8037042a063a21bc525099610dc23f87b082170c9c150810b0a4a132c21b819d033e1f420cec259033910de0d3879f0857108c276410b8bca042c3f58587061a18643b986cb132a0cbc12a8153031f063c3e8410b84ea09640858215110e201c02c8523034e1e7c4ca80cb01861b14381868b03ee133c4b7410b84b2159c425810a87b717e42fd847b15290976046825d14920afc1d68003076f08ac3f1425d875a093412bc0030fc50936001881b04560b2416587ff0f8601b42dc879e845709645f8819d115108a632f80ec811b0234413822b04ba08a4046882707b60e0c1bc830d11162314126849d117d0936445852100b20c3422383ff0f5a11fc3e7825902a60cc436086c501ca1a2c4058bdb03b206040d78249149209d450180cb01861ccc2698a168493247c47685f117ae25fa115c29d0fdd08a604688b681b7167c078409f849e23a2046c08d1042027c12e88b1110a0c341ed837901b6127445c40db910a01641ff84470f4211fc3e4875302a60b2c48b82590d821b144748cf30cc61a2c0c0806904d607644028a49051a3094501409f853a1fa2046c25d064e027c15f82cb1492023406d844707fe174c11487d30f6611fc21583da84530b2c164829d0456330409940db903a0b2c16482b9053a1ebc1158133004e04243ab80db02821e3a046c09f057e292416582b904ba0c9c0e4843705420ffc223827508da0234064824c811b0f6c1bc84470ba60ffc02087bd159e1f1c3ba87b90f7e016429084410972095c124830d0bca08a4415864f092e1e2c06880f10cbe1994476865b076e023225cc30d121e1b043628cf30cc61a2c078828d03b1127612c8a5b139e243a236c5e508fe1d4c18687750f721efc2af825908731e0c2c5853c886f207416582c9081309d440087c500da2c5c0bb870487d70b2c23f87c4813f097419383df0812111c2e983db013e0fac215cc89085318a42f043eb87fe1f4c3f3815f061a0cbc1dd8cf113e61b043e887af092e23b406482f5143a09366608902813f111c2e983ff00820fac14e855f0efe204440b8815131a0fbc601851d061a1d643af824d19e61c9404f85b5175e0d6c26f43eb8eaa11fc1f58c0288130f7c0f187e487d7054c3d743c78abe0f1c48b43db888e174c41743d9888222ba1eac00310350eee1648cfe876f0d6c1c9425d84ba0eb6001829d1035097612e80030302206c45688a70fc606242af82590ffe0f7c4d182cb106a1f0c501806d0b710976001887f115a229c3f185e50abe2f6c10ccc410d11077e2378c8c806b00d41a441d3804222aa0e7c5d10a4a132c560850302e6))))) (q (q (q (ReplayFast.packedGroup 6 0x12417082f714920c343f2880100e622cc306868c80ff18a4540407d8c5229ba034c5e50fce22ec1868a1b19ed012600f8017064e008431480490a6229bc034807d1036114c34683670bc20e141cf81dd18b101f614e8069802e007c1938629009229bc29882b900d2114c2f08c59050a2072034c021076e22b2024c017009214dc00f83270c522a040f14049803e0c9c3148017057201243468453070e01a4524807f013e0bd41df807d011622ec60c8a0a813f07443e9407f860e0ae4567832f01160efa034cc7500d2045416f8101104e20843e98c7d031208e2034c2b9159e01fc16e830d065e1b04361891f11ea0efc034883d100901fe4138821037e208a024c021115a229c45287e30bca157c497401f803e11f4024407d90fa2d5448c40498572007c024807d104e005c193807f013e0674411409f86ce09a423f830080ff005c15c801f009201f429884a908fe31f43e9801706ce209c2f2877f05720c9c3d98301122e1b0448f809f104631dc188807e813f0d9c4cc821b12c101fe36386790d8a1a2c2c385190b4a16a42a9856509e20604182407d904e20842f286690eca1b2c0c74049802e0124142853108aa0a1c5d6404980fa012452485f1060e005c205838700fe202c17a87cf15be1b0448f8afd0c36125c4c9407f853a01fa045c5f10d821b0c48f88f515fa19a4460407f8be20c1c15c807f0116096419686c311ea19a440282f50f91022e3d782f50fa101fe2f8801715be1b0436188ed123e23d457e8669118225fc3a880d1035e262c458407d80920c9c104847f05fd012615c82df009203943e487cf0ad609541f7404985ba0ae40a9804900fe20142af8c0280930a7402440698bca25541868ab31181012600b825506661b1c33c86c311ea0f0c0b688c50fde158c28f8189013e16ac0cd84e7008e0f8c2c38351119e232200fc01708aa0ae40248a4907aa007c17b862100061ffc539825515b9007e1ea82b90006007c456822b00f9007e0248a49060e0ae400f8003115a1f0c17a80690ffd007e001829d003d012602482e107a90126024808b020303943d982e30fe1039616f82dd0f61022e1ea804900fe0c34105404980920f5416f80030f8501260248209064e04541808003115a093403ec29d0fc5012600188ad1036229c16f83bb02a61f0a00fc8ad0fc60f1c4534017803e209400f88890f4e21cc00b8113117a057c2208101011603941868049118624140d0807d149217c413582bd15be1b0436488ed0d56247c38d87510552186c30c822d0a820f94259407d84ea0a2c53f84231905012600f808b01ca102c0e48113117a005c444889b0f4e21cc2fe813b1492042c4e9826b0be20c34220815f057a2b7c36086c50d9223b4355891f0d5a1c6c4bf87510552186c30c8ad701a605bc116854117620f9453a8ced119a147403e8049072d042e09d8a49003e03941868113117a222415d81a3021504ee072808b002e007c2fe8939022a04ec40481991406098c53f413b803e0c344448113035a22f2080c01f1112044c45e80170202226c43982e1107e0bdc17c8a4910121f342f881cd02b21b04476891f02ae1fb43a88619035e160c09d8ced118d055e0ac86c10d8a198c47686c90882057c02c824f176a055c52f41cd803e005c17c87cd05ee202441f8889022622f446181ad82b2068e363867910e1044e00b801f004211f44554101803e22d2072c01f03a5036e127818913a9022e546801f802e0c3400f8113020206b42e9844707fe010423e87f30706322406d84cb048a068c0458a49137e207c0728b3e811733d404540db802e007c08981ad08fa111c3f9838302420de408085d3061a07345248821102e1dfc40a881f01b6122c3d941cd89162b3c1ff85f7102a135c40f87b3039a0b1c3f8848708ea182c4e68a950e2613440fd8551155223b448f8583170a28720e6c25d065d06b6080881c8243174429685e082270f54080c29d003d036e135851d07da11042f889cb057a1b0436288df11da1aac48f86ad09321d444bf89850c320e3c069816f0b0a2ec201dc54b056d007e19382a1003e00ec00b80db00061f8c22383ff0ef60c3424581210f5e073452440db864e0a8400f85d30076005c06d830d091611f40908a490be21fcc1c185250996256c08988610201048623e83ff0ba633243f984cb0705036e19382a1002e00ec06d830d035a000c45282590a460fb424e815f113a0de42c38bbd1151036e3108121047e025610a88a880770c9c150803b002e0c3400f80db0ef6000c3f180951492122c3d787dd0fce11040af89cb04bb30b4364409587fe111c2e985f704ea0f6404a8cc881b711f412b403b803e0c3400b80db085229243a985d306aa111c1ff848b008200ec44187bd1656039612486c08077122c12e825900b22b3c19886c50d16076401d88b910ce1f1c15e80e488530c9c15085f70ba609d41aa844707fe332402083d9012b025466043d9888e174c1ff804104ea0b842fb828b0fe6328467a838286ab1d4c0d6805900420964453879310be2294487815f08820fb44e886c713aa20cc44e835509ba19e424d8499131e29ea06dc30d002e036c524847d000612a43a981ad114e1e4c42f80e5057a310a072c26b0be20b9412c8059132a1b0436286c701ca23b4355868b0cf225fc4c282ab1692) (q (ReplayFast.packedGroup 6 0x137a01bc5f918ad00c61e68030804f275c275401f9a3e208a00bc0170006009c00f803f11860d9c0208809006e2092020c01f002e000c01f88c306ce0c3420580270bfa11d453f847d0916274c5e984cd1906264456782c712f206043f6832f0a4e1b14463868b1a0100fe0018027003e0c9c01f848714fe11f45228041194a2022020c01f002e000c186802708fa22f445a8445081611a42458acf0bfa274c01f82c702b21b0436186c511da247c33983c30d16010446384130fda012408f811d016203d4212835106d2209425f8b91051606045af80af01a2010c27140498006005c00f840b061a009c23e88bd116a11142fe89d302b21b04476891f0082231c44d87a710e6018c0328067009216c4187404985220a4c0de81bb129d010e14982970b6213d2020c8b508d2261a01fc003104a0ae4001830d003e102c013801705c229242f8826b14fe11f4304860f117a2cfc45a84690d82111447686ab123e25fc4c286190c3603440f08583092e15442de8430806f069c6418a7e804f000c00b88cb003e102c01388bd006e037c1b3830d167e27cc45a84690d821b0c24b844511da23d466988c7007e181c4bd85bd0aa6269462287ec806f000c46188250006232c01388bd02be007c2058017064e00dc18683bb19e220243e68469018e2e4458b8199054900de001801f002e111445a4027803e000c00b802706ce00dc41280411012069c64540418006009c46580df033d00de26681de804f000c465801f08fe1f340a9846c803f074c001c017000614dc00f844d053a00dc1ff8a81004e11f43f9837f008233ec24384750916182c4c880cc8083005c00f8003006e009c23e87f306fe0de414e88170efe20444118821103e0c340af85870a22278c5fd87310d821cfc3b6814b17b22f541f485610b45009e00b8003003e14dc5408327004e18a201fc30d13e62cfc24b86c10d8610c447688f501a225ec14940278006007c2e98017089a0a7441385e5061a00dc1ff802706ce109455e837f08fe31dc3d9877302a60b2c5034027803e005c0018027064e14dc03f4027802e000c29b801f006e0a741ed882106fe209c0138822806f0eb4001401f803e2072013c437037d007e14e8003802e0c9c01380370006114c02185d307fe1fcc1bc837f003e1f9c3f5830d007e33ec15083ff0082122c3d78ced149217dc13a8cc9008b133c650403f82be1fac3ec87790fbe1fa463a89e317f61cc4360873f0eda052c5ec8bd507d215844ba401f864e0a8400b8043006e000c3f9837f08a6174c1ff8041004e007c5378cfb0512182c061836a803f00dc0138003002e114c021848b159e1fcc1bf803f06f20ffc2e9801f061a0964022890f14921b042f888ed123e2862022cc75064e096448786c10d8a1b1c36488ed123e2fec345867910de1e8c4608b4906821a0c04280531616263c06d89d500be154c403818106bd010e00b8003004e007c3f2841b061a010c63f8259121e1b1c33c86c50d161b041a0891f11da1b24458879710c609640af83270a3e2d24341808500a62c2c4c780db13aa017c2a9880103020894113823304cd010e01b88ae805b114c298802c807f085445d4003806e005c046844d04ae000c04588a50a560c3412c890f0d8223b448f80e2806f009c23e8027002e11543108a730091009e01387ef002e00fc22685d3064e00dc1868003115a0ffc3f9837906fe01f44648043118900de0138017007e000c4568073077d009e19382a1006e005c01f8327008a01f402e82bf05920b2c52480690f5e04cc3e8848902d6009a034c0170fe60dfc1bc83ff089a174c03480c90912031c04d8425030211dc1a8830d01320254402806d04be1baa04cc80700da097c38140958a2a12fc50d8c5a80d31f243e5830d008730ec55784970e6e010c218405d802e00fc2268037008a1fcc1bf83ff0ba6345c0344045802e00fc22680370ba6007c02282bf149209d4024852b06fe01742e485c5080e14240a280d902f20504158405d86fe255c3da842c8093000c04a87e2806f0c9c1508017007e007c02e82bf05920b2c524804908fe1ebc10a8073006d012602e8021057e29243f1824d0091017600b803f008a0174039c52b06fe0f6a02ec017003e00fc0228073089a174c1ff80410a6229bc68184b5181a0a245bd40458006005c01f87e317e222a458d8048805b0d9c1cf839b01320174016802b175900fe5818017064e0234022803f0c521a3201fc017011a114c022801f070a22dc072803f013d039615f82c905961024524409f916e1f94458830d002e0e1c45788b302b6057c4f98b3f1952300c360858d0ad21cb442e8aae808b005c0468453013e174429580e51332132c1448173008a223a072c0e5011a0fac45b40e58fca22dc1ef88b0813f005c00f808d08a60e14072809f007f14c41b3839f073600fc04c8d0301960172072c3eb077d027e1df807380e61fa40df87ea80e72fc41ef88c08093000c3f18259061a217c3c9888d0bca229c2af851f0871007e00b804900e6007c29b809e803f0c9c150801700e611342e9804905720b8452483070be2007c59f86c111da247c07283ff143103960248073002e095c3068acd0117000c04a401f803e01241708a49002e01cc15c808b013f1834540408b8a5632bc45d4073903a0a7440e8017011a) (ReplayFast.packedGroup 6 0x1d211ec52304790f961e484e887bf0d5c20a85b303bd0ee6131827115790cbe40f832f11790d8e5a881d900a618da0acc3b906c605641fa43db8b0609621ecc1af049d0f56267834e879b09042e743c78bca14642b3825318450f06436826912260eb2197c01710f1031e06380c3065d0efe0c48a8687772f844e243b7888a0a1a020c04101ed0ed607980ef02a2253a159c32305650ec61f8887486cb0d945f743af93ca2f7452d405580aa27f21d6c01103ee01b4607407f87fe098c2e74005800a01fa06dc00501b504de0028136833700140cd4035800a00d2022c00500890cbe002832e86d700141b543a9800a32821cac00516410e3e0028746871b00144f54349800a0d221a7c005069d0e1600283ae870700141d8434d800a0d321bfc0050e9d0d7e00283a8864700141914083800a020a1aac3cf0af903de16080f68683090413384ec825b126c09684ae8667111421641e5888e057a0e1c0f5060630a20afc1c30865003628e83570abe00342d785b302bd016e279805a818f031c0f2412182420792070c0e103c90cae19581e4866329cc0f2421789e6085a197c88f03c90cb620c81e482e705cc0f24325977a079218dc4b103c90c4655481e4838f13cc0e34097812e0792187c65303c90c364b981e4860f13cc63b430594820792180cac103c90bfe4e381e485f31a340f242e39736079216fcb5703c90b2e56381e485932ad40f242c79636079215ecacd03c90aee4cc81e4856b262c0f2428792ae0792142c93d03c909c61bf81e484d3134c0f242678a4a0792131c5d503c9097e29581e484bb149c0f242598a1a079212bc50703c9095628281e4849f14240f2424d8a060792124c4f30b25091626881e48483132c0f2423989e60e0a007c4f30a7100361ab843b129a298c2074005801e001400682390f520a6c3c0423f897a28c211ec059147508ee0d384cd192d08e600b870e840b17ac10241e583ca208a119c3f304b616aa116c2f118a108ae2b389ec83cb079414d88c6843717a42ff42158ace2682109c2531361083618e8340841717c44994205858622520a4c0d5029203b203fc401084201fa101c72503bd079e15589070c01079600b885483c708745a5407f8b92100c03f834c83bf157c28e84de8127057402984b30126076a0eec24b04b60ad207bc5f10556261407b80f903c906f60de87f483a70d8c0f886970da107462b682130782139a0dbc589036e13fa02bc05702db096c0ec404388fa05b42998531008505b60b681d108fa010a0b6c16d099a2fd20b6c9790ade2fd2021c16d0fae33bc021838083a30a74407416d870605b20cdc317049104ee2f88b6a80872144423844100b21fcc1bc89a90d5a1c5c4f487b7091618a4021411d8af215c454941178bfe1d8c05d86ff082d010e0e482a107da148c0e4819b0302010c52d86ad0e86045c3fa8b3701be04ec2d58c1f10a9045e22080590086296c371864316c61ab438b86d9123e1aac476884f0f121e1c42488430412045c414826b062e17c408e897f0fb61d4430c861b109a034c0d885850932291c552815d0f32233446e40438336213c22084a900b207241c3878710860de43f9884d008621541be84b10da6214c06f818b030a045c316839d1052034c4fa40438a4606e418a882900861fd459b813b039b23c40d6419b909e0fb4254852303920e1c0cd87f5166e2a74347868b0cf61d0c52d87490b560de42c385630fe6333442a419b909e11041f680590a4607241c387890f0e2124104811710520c5442a811d109a291c0cd8a5b072e0de41ab8ccc833717c413582e5062e1b6437188ed0d56247c348897f168a1d4430c861b153a034c0d885850932096c552411d862e12a41c387f3088e0ffc1bc811c822f174c22083ed095201641c38275008621343f9819b088e0ffc1bc83830f6e178449e8a5b02aa140442986e30db61ab42e7891b0c8623d438b85e310b203cc08b866880870b7413a8a470f6e01b4021870f162a04240d380371a32214c5c58858837f01540ae80f0837b15cc68d41bb817a292a0d6c51b0481068e13b895c833f039c3db419d814a0aca0cdc27505ba08ec02181770e1d063e1a883d682f70b7c3db416f8bf212e20b6c7f3109d05ae0c08a0301bd057e4f385fe82b7096c125893082af159c166860682a7179c2ad85fe81cf054c37d80e682a702ec21e841702a62b240ab885682b31b3c379415782aa10f438a84af092e198405d8af3109e174c1fc843d096610c42268847071a03ca0a9c8e311ea290a0a5c5f90b9d051613586b50d520a4415481af196504c618d82ab0262186a0a0c2db194504ee1f68c090b0e08342d44137864628d2099c2010561047612486d914b5044e2e184cd040a080c11e82b28217174c427405d84a60172080ca550c21039639688ed0b0e14640dc890081c7030c50140df90a61fd40c487d681b706ac0cb834c818f26640cb81ab0695011613a82dd034e1e7c022809b018632844898324808b09d4022879e813f15c468340998156036409b8126812b3144631408d93e21762045c3cf0b0101fe10e84ee80fb0fe44f84073934a2edc5574069834e250a031c3b500c5019e0bd80111869018e009839480bb147c0c481d48093324c4044043818a331a020c27103cd00ee2fc803a807f2d9c15384e30f0a))) (q (q (ReplayFast.packedGroup 6 0xa321b4c475027d050e1b480cb084904fe131814281b70354097849b026901ae09f806a80c3133c13d85ce807f036c14540258b660ff4030803e803b007401281d6893f185c30c831f093d0f3601083cc82870ffc2228271050e050c485414b848a052a21ac5190869141e120824d060205cc2a282ca8287050c2404505953e2e8c5c745038366258a280c5d3088e0ffc64044098812202414d87f089fb104c1984023858620f43ac87650ebe1a74392802289bf0a643f64217842e173a256c2f118910e1600b884e86bf0e141af848485c316f464e8c5c833b100c1a6417b833a0b540bd419d975220a2053c0a70339024604884ae85670904275427d85c20bb44144091812212b211ac27918e507d65d781f50522034c0d8862c810709f4159810d010502fe05f8361046a33120a9c153166617fc2d684df198a0d7426e44f583162a62279c26704820952272c16f008905b6029816c87132d8c0ed81d70496096c0d8804107121342265c5cd04f2057a23ec53512a1001e003800902be11ae2e482e282b319e447284e702b216aa025c25b0096076a1f2c12508260c6a1e9c323056104ae25e825881ef058c23e832e81130f141974023923e1aac16185e50ac60624129851f13de2e8434d8b7d166607442738ba70b6a16cc0448319004604ac53d84cb01ee03e430a845e81f303e407e84dc86cb069c16f42fd84820b7c1e984ee85cf09c429d42c184c609c451142a5802e0a944264151893a0c7c254815b02a2014c50281d882cf058c0b38082854b0a6c4554187802e21320bfc24101c1049620984390701025e2388451012d01ae2358480806b2a745488a5a80070a9400187d68053098c1ff82c08037006c1de806a8043170c2f985f5004200a401a829f0a660f9404b40358052000c1b2818702fe0d940cb8035034e00a40018021030204942e184e509e6211c59b852300b210fc1738267064a13a41bc835107262f7c37142e78052000c0bf8365032e00d427988470a46069c59b85f705fa060417344f386ca0a6c01444e586ca00a400181250fed0d9609284e5103500d6014802102fe17d42f985c30a620d9427480130069139659c87d306ca12342288815148e1eca1b2c0290042170c1b24363802e215a0f3c1e706c50ed60f383b483bb079c0ee415b83ce056a07bc1e701ed00fe0f3803e89bb079c46e42a783ce0a9a26dc1e71059135e0f38ae289a7079c5fe44d183ce20c21a2c1e70689132e0f386488993079c32b44bb83ce155225cc1e7156d0c4e0f38312896b079c32844b183ce2d3a254c1e7166912960f389308947079c58243a783ce0e9a250c1e70c6912760f386cc8927079c376449183ce18ea247c1e70c9d01e60f3807887af079c52743c983ce18da146c1e7153507e60f38a5e815f079c552404183ce253a014c82507920a340fc850f02fe069c0cb81a10302330c3f6880900b200a412981da805317dc524831704d629142f185c50b8e1a1c47686ab0526034401480af01ea2eac24687cc8053079c34786670d0e1aac344843f0f4e21cc0588211167600a402043c983f2143c0bf81a7034206042fb8a490fda2024444825d04a60b9e13583170372299a146c125115507e60bf8197004217d42f985c309d200d41e48012804317cc2fa817f0aea004c0058015024a1d14010870f15a60a6c66141c78cb61ac20bfc0170bea17cc2e1817f038e0a6442b8a930a6626ca0e3c80f053e20920bfc5f50be6170c0bf8ad3126e2a520bfc5f50b8605fc14d8bd3126e29120bfc5f71492005c2fa85f310ae2a4c3eb8575062a0b2a092c4870be617d40928013002a005c3878a95053629fa092c5f50be6121c0054097802e2a4a040c5b5051a13f2033c409002e123c0f387d701820314387806d1052064c0b488430f0e02c42488493010221642f58067087a21ac5ba83d70bfe0ff4350866106a21d7c5a287db153e078c392864f10a61f04316406785ea0304062870f03261244249885704ee1f5c058840b024a115454981f909aa3014112821f02fe214c2a48545048e06bc0e382e710da211c04b80668927079c24887d701820314387806d1052064c0b488430f0e02c4239843d010221642f5885710d60ff41eb85ff16ea0d443af86a10cc21c945a287db153e193c31687c106b2214c42384cf0a6213b2248c40b0aa60304062870f0326124442c855f10a62d2c1e4837306d6215a248c0c1018a1c3c0c98080891f005c14e88568813005c3fa439b87ee059c19742bb84ba1064063836705760e7c1cd81a103563152199c25d048225e2160c2710665079e20488170536226a020c2c1008104c62f581e6825717c40984129825604a202ac44100a906de28c81b680af148c02b41bf888206fa22cc4a908b112162548492890712a424844578952115a240c4a909490cbe25d832e82cf059c197416382c60cba23fc4a1065d11ce239832e88e311c4197446f88de0cba221c443065d1126224832e87ef0fdc197447d89460cba23dc4b5065d11b623d832e88ab120c197445189020cba227c47f065d112e242832e8877189c197443988960cba21bc451065d05960b2832e88531884197441b8c4a0cba20cc44f065d10561318271049d104e22a832e8813005c42443ef88fa0cba1f5c431109d051618b814481c30c5c07040758196) (ReplayFast.packedGroup 6 0x5c407897f062e066c351865f0db21db40df830716120c6443a808e80db0ffc22385d3000e110400b880f01a210c4494849706f20a7c3e98a5b0d5a1c5c55d405580da111c2e980070882005c40788110efe0a7c3e98059020a03c40a381550f66122c41380550db223b407281df09ae2082082c4470ba60e1c32f866501ca196c1428a5b06f220ba036c81d000e11041f680550d5a1c5c4a987b30e861b8c321844704360ffc00b880f127e001c1f68441053e1f4c02c852301de08540588409084a01b40bb83710e1901560038017101e0154047ca5b0601015600b880f06f20c0400383ed08820164291839706a2140440e4025802e203c1808025000e10fc408877f00b202cc332865b00aa0d5c29083ed072d01563bf8811000e009405986630e2e199432d863f0cbe1cb421f840b1042041429181c9070e01541bc831b0eee06e448081ad0c2a023a082c77f1022001c01280b30cc2238c21f81bb0efe204440e85d3004a001c059865f123e20840f386650cb61984471866300b210fc082831d063e072c24882370dae06e41be89a8820b0a4c14b834503ea09bc13681b5096a2b2457886310cda04120f3c0bd016a072c14982970eee16c40d784d109e6126c60841cb863e12a4268830a8167016421f81bf01de2d8c05e80b5003b134414b801d05290096524881d0ba6001c21f8017101e10ec21c85e1053e143c3e9805903961ecc05d80ef0cbe1984012882101ca099a012c3c311c6005c407843b000e10fc408877f06ae2dc45558c470312009405988268397001c00b880f103a0a7c3e98059087210ec2e981650896209c0ef81cb1041077e2f0850f002e203c133877703720c0c07283c70d0e07620e5c007024310fc07d4007902a299400340fb86ae17942af894d0bfe16cc101875e81d706e4476872d1222240426380408173079c05c80cd8872207205cc82707de206c21f8357045e209c225847108a21ecc59c8a95017614f4116841708121bf44728513077e04843e940b3881229242fb847108a208b454a40a1800e0a343e980590436208428e881117ce157c43680a101660334509849701722072066c55f0a3a1dcc3b5876f0d520f0c33c81df09ce16d4468818b0962072c28a40b98bca005c40783870172206c21f81170f66059419783e3171102e62f283ff08de11b42ff8a950eb223b40cd8a1d02962922059c8210abe2f9c2f2838706a20d5c40d881d07fe113c212846f08da17fc066875911da247c0cd8a131492125c50e814a814302e42c588210abe2f9c2f28017062e0c7c52480b30142310433040b380b214740c5835b183a1cac39486910cf62d24025859d10ea0e42050c3030b1620842af85e500b21474407881101420d441ab881b103a0ffc22784250f6602c42ff87650ebe1d8434887250cf22ccc14783b501d60e2c0a383c70b55028640e88210abe17940508c410db5028618f85850b1620842af8be70bca016428e838710221dfc19c881b105e113c1bc87b307220fc41f3859d095212945d785ff0eca1d7c348872503b2077c1eb84d10b6602cc07d80a08673016428e843f147a0ec41cb40b99042157c2f2851d002e203c408877f182e1bec392881d06720c5c52480b910360d5c21f87c1004a0d0a05cc811104214742af8c170d161c945998339063a0a3c18186ad0cc601641c3877f105e0ffc22783790f66120407580b1016602e4212862d06a212a41f88390890317940a383c70b1e16921e3c24704a60cfc1bbc2d708110a3e147816d09ea010219cc55f0bca12dc30c428d802e0a7c407421b851a2084003822f0abe20443bf800d1036179410d84d686030a7c3e9428d8876079a117c017127d086e0038c09103a1cfc2e983ff1465001e00381e7802e203a06bc64b092500765d784a8800f205406b8821000e29bc40e4007800e035c41088150a62161c14f87d30a3206e4193877f127e10ec19c85d7066a0c542f28a4903ce1a1c0b6801d0d4a1a8c32e876d086a30dc183837b09360c7436a83c8803b079c32f877f1022054c20485e50b0e14640dc816d04361cc43b68c37060e125c24d881d063a12a4117843101a20a545d784db003a03bc25580ea845f17342e28405080e0ac451b839503f62f04005421b8b0e14640dc84351202235406a831d0d720f220f3c51903721cb40728cbf086a034424b8a771039054e2c385190372159c12983c70b4a0c7418f873f0e9623b4348823703cd035e14f87d3000e0c9c06b8827127e054c1e18519037220442c388910e6e1cb432186a90d221cfc66d84f500ba2924204822f0bee08b44b6853d152a11e423884750f66206c0aa80bb0b4a10f4599824b0519054e397889081af0a7c3e98be7000d007e47183c311ea2a5c10d8152800f21b45c3829f102a001c410801f0a0d001e40a8b8709b221b414f881d003e0af4003843b01ae17241ff830106ee0e8206bc86d02be0a1c21680d708c2120229ec5530ac61844178c2f1081114e61ff85328a6f110c485453589322a0a207c40f07fa0fec26e45338886066a0a2c5f1028914be1f78369116914b61b4884e8a57158c4a08a9c8a5317dc010883a8a4f01fc45a45258be2038228ac3f10b55144657884dc826717e413d8132848b170c122861112da15fa06dc14d063e036a286c271027e098c5114509976a)) (q (ReplayFast.packedGroup 6 0x10ec00b87d7062a21b421488590bba021c15c82bf0516068c16e85cd0e1e01bc427809908f610c2043c5dd0bb621b4214843b002e21642f281e302ee157c33489690eb2021c24b80e101a217241f541e390da179412082cb01c2154c3ac8600810f27643ac4063889e10ec2e485cd0802100c0f1846d083a018c04381770abe0c740ce81a500ea0a2c52482b9053a176c2f586070eb223b400b87d719b6038218ec5cd03460c9415c831d1491078e20184010b9a113c21d83a90842064c0f18177064a29241a182bf857e30c21a1c55f06390c9612a81f7181d0c760c985eb0c021d942e685c9028909162f1843b002e2134122809f02ee157c237846d0bfe2a4c3ac85f91492178c2e185db01c1027e13380d70682027c232836c848b10ec00b829d0fae09142a483cf08de2a4a122c24517ce05da122c0d713bd07ce0f98408827304e4204408f811e1022104c20904890c2e2568408835306a4204430789ca102203ac07508110c061e0840885f70eb42044005800a1022116c22d0811022e104808a85ef0824475411d823a1022089c2090225068e0d1840881bf082406f4095812a102204fc09f08110116022840880d301a42044037806e10220c8c191081105d60ba840885eb1e7c20442f393ba102210ec21d08110bbe51b8408821f082408742e98cea1022173cb1708110b7658a840885af256c20442cf84122cda164c38d08110a865018408852f257c204426184c210220fdc1fb08110a4e1048580851b15cc20442738ae21022137c2090afd01be037840883ef07dc2044225844a1022111c223081108861108408844f089c20442658aee102212ac2dd0811064e0c98408834b0694204419983321022125c265081108ee177840884630bd4204422f85d21022040c9a50eee034453b8080843f238c1e184110b662b4210dc5f705610076605801c8397072c14b40b5816a2842101c273081107f65c1860483eb1a8c4bf4091812210220f9c0211935079e0f9840883cb087c20441e383c610220adc53502b5077e13b8c6480b709d4664805b056d069e476891f0ea218640d783da823f0bdc204411b84a613da079c5530ace13bc06bc1a70811021e11d84088037055433386410e3603cc08f811b095e12cc043801b077a117406b41dd8b7617042de886d0a4d06de28c858707da0fa4396891f0a6a04d430b85ad0bda13e424e8bca826b14642c383ed07e60fa424d84c9098a2a8442e81b68253247c476849b063e1cec09781290269073e12c82e704a906fe2ab815b19b906d614d800683670f9414241ab88a6031c15041958a3e05de00b885282db147c461413985ae05d4501817504e6089c017871c824b17941358317058625fc0fe82aa820b11c42288a5681d706ac5c840e386ca102206cc1950811002e00a800b00260d2a066c5d3070902e640e829b070902ce0dc851f09ea05b42af8b330082092c2c485a4815b0764478874881430624290825307da14aa048c021128d023e16e807501c60d7c0fb837f090a0f3c1e8822480db001c4124055846202442474025898e140a003c007070e005c40780250876015414f806d050a049421b831a80db001c012806c80ab0094003805500db208405c80cd0141015600383870472005c407802500aa206c21b829f0fa606e440e85d30a6e14041ff8929092e11fc0f2836d015a013c169880c80ab2074036849700aa209c2f28007070e08e400b880f004a10ec2e98439085e10b414f80d1080e1f4c072867101b206e418a86870606058c0d683c7149101b602a88270bca001c21f85170b0e005c40788110efe2be43b9876b0ede1aa434888e311ea19745ad829f0fa606e448888d500ae131c262831d063e12a4252839d15e1015601280cd002e203c14f8017101e009421d85870fa6207402a849708fe2b4c0a0880d0be20c5c66d89150c3d015601280070fa6207402c843f070e08e4217844b01a21ecc07280bb039d009600b880f060200942f880551036001c22083ed070e20443bf80590a4601b4006882101660de41928587127603ac1cb835306b2023c38a8741171e302451f8104811f0fb422085871276126424d88e311ea2a5c2ff855702b613740d9808e81d717c436c86db0d5a247c47a871706322d6c2ff8b8f020902ce2208a5b075e1b6c356814d11ea1c5c3a18b5b0bfe2aec2ab82fb0932056c3a4406d80da1ecc00b880f104e24fc17980b31042301c010896d027102ce003852300b200942f8806d00aa206c22083ed10221dfc1ab894b072e1b6437186db11da1aac48f8643081a2dc409d80b316c60614105826b041a16140698a75093218bc5b4402580da1ecc02a881b000e005c4078a49051a1f4c0128827127e05042fb848d08f22a54569822d1042252c204402580aa206c40e85d3000e0a343e9852308820fb4408877f001a2084075808f0372099c16486a50e321bf40128b8f03760f5a075c0551036001c14687d30a4601b4220801710221dfc129825b049605dc01280d503ba0f2435d86d5059e28ac3ac875f0d5a1bec52d81bb06fa161c07541778bca1a8435388f50e362d6c2ff8abb020b155c550408f8bca148c02c844103b21a24347868b11ea1c6c3a18b5b0bfe0bec3a4406d80aa206c0038017101e291c1804055903a111c1ff806d00aa20342f88007070e) (ReplayFast.packedGroup 6 0x13f2033c1530055016e2af86690e4e28c2025c0cb0352172c179404784f2030c179403983ce0882015c001000d00761fe80b70821003606b826509dd000614d8017007200ac42c805b003a0a940008067053a1f5c3db81550162213c006885314de01ac423400d8fae0a9421e855f001a2dd4423872f11220af2015c039002e016c00e82a50002019c3db808f0122214c01585f714922524423884f1a3a0af418a80028057016c00e82a5002e00e4047809110a6000403387b7158a25b4308848308c62524423884f019a0af41418216803b016c14d85dd0bb6175c14e8001016200e400b81870fae019c21e8ac50f6e05545238847109e006438780a301520a1c2198bbb0b0e14640dc83790e6a13fa00cc43d006600ac1cf83a306f209c41f18435178e254a000c29b002e016c01c88430f0e213404781a3053a1f5c00c818101ae06940bb870f0a3e027c42c80010dee1c0437e88ed0e5a247c321869111ca2bd406d889101c200742738b490ac216640ad400180b6213406b8177034a00e4047809d0a3e21340c0843d0f0e210c02387210e5623b4396891f041a036c321869111220074000804d017a012c5788d0b01de0a3c0b0401d813a10f43c38843003a0e240688059109e01cc42340e1813a10f43c3884306ae0d84423801d01a2213c039c44d080e0a1a023c51f109a060421e878710862bd408080e10e2e1db40b5835706ba064c0d88b3304da2e3c0238c690945011e423851f0f0e210c36984a90962213c1bd86a5089a01cc31f825f04e2075c02383a0832710f431684dd169a2b5c0ae84a882d72bd427384e30ac2130c207410186c202f44e040e18e622244351868b0cc6147c0c0884d087a210c1c4804700b2014c42381f904be29242fb81930bba054466a409f8072016c426801901ae05dc0068847109e113407085db013d038600688470bfa29f454040198072016c426808f053a1f5c0d1843d0f0e210c1508a4904d60a2c2e585c10b8e173413c870f003204040bb851f01c2216400685eb0abe211c00f85ff0d421c543af8b8f0df61c9454b8b330c620c4c4d2884f04be09c417140e184d61f5c0b585f1062a0384171884f0db20de41388a5b108d064e308828d1a321edc56a88471502213a0b5c51f087a177c2ed8611051a06f468c84610f6e02ec0aa8ad5108e097c25f81b9109e0e6418480d10451040601c805b109a023c0d1828b04f21c3c2e582a114920a743eb810110b202442ed82d68203026c42380590a460fb421e8787108617ac080835117260e5c1fd86d90db61ab447688f50e2e1d0c5a287db16b617fc5c78ccb037d040618a8340813714c44d7408f8572047c118819f10b101ae4f28ba31785016e14d808f023e005c23a848717ea06f459e86110bae016c14b827709aa107c2e7405b81360a6c047801708ea06f408f8487167a18442ee80430bae2fd414e800300720674387827906220c54524805b015601ac21880b88137005c14d808f08ea06f408f8487167a18442eb85dd0bb600e424587b702aa0a7400180cb034a01d408e828b1492211c2e585f1062a03840b5408f8536023c080819901ae005c01c885902ee1f5c53e884f0512111c6608be705f1023e01c81930136023a0c9c29b1492005c01c810b14fa064c3db829d05ce1f5c2e6831505f2213c42384470996110402c819b06f21b644d4419382aa29f4524829d00060c5442782f907fe111c423819b02d71c4c4f2411d819606945d24101834a064c0ce40b38b8a095403a82fb0339021e0d1828b034a0672031c0b3052901162f9822c8073005c14d80cd05360404022829b00c6216401c829b109a0a743eb8087013e05dc0338289050a26e411c884f157a17240548405019e047464c41018872213a04fc29b053a1f5c0438177050a0bd404bc3151491021e5f383310242211a031c11f012e17cc146810080730a6c01c83ef10b100e614d8437053a1f5c022806302ee2f9c01c82f90eb2021c5248539109d021e14d829d0fae011421b806302ee2f9c13a884f07fe052c237846d1525018e14d829d0fae0a144dc8315047229241838501109d00e62f28038808b10a421d8087149209d400b88590bca027c42685d7048a018c02285cf02ee12f42af85ff053a1f5c28f804504aa09d43ac875f0e5a1c9444884e106020ea40b5409f885210ec00b88590bca021c524829d0fae176c2ee85d7013e0bd4150816b02ee157c28f85ff0eb21d7c3968725112213844e284bd108e05cc0a8c271109d027e20585e5053a1f5c3c3884304ea02c403382890f6e2b1404c8177013e078c25e82410a32161c48887370e5e1cc4321869111c623d43b68b5b0bfe2acc2a9855702a213c41a8897683c7173c27585fb0239027e2e480a9193a0d3204cc0b10bca1f5c2af85ff109e1d643af872d0df61c9444883df108e09c423583b8810f005c214843b10b2179404383170132078c0c3844f0186032c14482bf0e1e19a413b8177000a133c0a28773158621b404f85ce83c72de403387b6813310ec18b826b085221642f287590ebe23b448f86ad12fe2d14148861906322b0c06880cd109e06bc2c182b509e6211c29c829d02ee21343eb83570671021e14e843b002e10a442c85e50fae0c5443680870302035c0bb855f0bb617fc18a87590ebe0384392823e810f)))) (q (q (ReplayFast.packedGroup 6 0x211c0bf805907da11043a583290d220d442858a9c809b0004167803310b20134423804380b2010a026c0350022061c0198a7d05f100d600082cf039200cc42c85670022061c01a805900a6013442382bb10a6037c2f281590ec217fa01ac001059e072401988590022061c02d88470576214c06f803503b5016e00082cf039200cc42c85670022061c1c3804310a6099c12085e500e20e04236805b1052149418b86870f0607642c181af03ed016e008818707fe090413a814b00fe11945494043902600d604e86888067203c0088187008600cc214803510a6000414e80a10fad00d601984290022061c423852d10a6000414e8a4d0fad00ce42980010022061c019884705f2213c68e800301be0b3c4488a09133d00ce42980010022061c14e87d701420fba013c43f00b22ddc4db401f821200da008c011101d00663ac85fe80230a743eb803500220ae40008033164e21642b386070ec219e40bf8019004e007a019c0350032007c00880010816018442c829d0c1a00cc43688590c1a0a1413f84570636109c1e64035803e004415c80190002102c0be842910b2159c093898c803f00044298563053a1f5c06f82cf003e0eec423401f8032007c019c2bd109d007e008801f164e214c42c817b0002210c3c3829d00461f5a00fc85300220ae400c886d0002007c423825f0066059414e88590fae037c2f280cd00b612f401a403380220ae406c860d10b1007e008843f006609f407d885880230044144829d003d00ce1ab8949173e10a442c401f8022006400087d7059e00cc42980df0ac60eec423825f013213f40668853002200644368001006a007c1048858813300643eb8001059e158c1dd884704be147c058886d1086033401a84bd04d22b4405280990e421cac42c86430d2210a40c1843d02aa026e106850881330064000886d0fae097c01a8269003e104c04c4035849e09340d7858300ba23c408d401f8a3e158c4218787087a007c0308689014a017413483d88067004400c840b04ce0acc1a083cb00660dcc013c15100e1004600c80010816004414e828b0fae172c13c8277059e1c3c01a809b04ce009c1a088470636075c2a98351087e01641bc83930dc61ab4348874303b206bc55c81f6806b00043eb82cf0032214c06f85630776211c12f80cd05c500461408011053a32ac42987d7000200644368181059e158c1dd884704be00d402e81af0a3e03340b98257097a160c56887230235033600082cf0ac60eec423801902a100d63eb851f0ac61f5c34483c302a22b4425e817280230a740c0801910da000420582f704ce09040b98379002205f421488590ace049c5074011802200043eb82cf003200d442382ff109d029606280c10e1d026e14581df0b9609e404d870e80c30b3406c40198032042c00088430f0e0a743eb813510b20c5413e40198216161c21e81390002210c3c3884f019a113414e87d7059e146409a8315037223cc42c88290a52214c13a853100c2055405d8019051632ac0c0840703aa2eec347401984ea102c00c80cf014a044c11a406184ea00040d68cab051203141b583950aea15bc0308405152506b613a82350212044e08982b68217000c00088430f0e042c214815310b1042e00085870272104c4798853021626e209cc29d0fae211c00082cf0b0e145c11c81b9035a213c343868b0e5a247c0728743122203443a485ad08722bec21741278002159c3b286910eb2102c436826704820a740018139059e20a413a807102a2211c54e812703020ae41a340718482099c436824f049a0b8c12185910a8a01c2093c059070e075c0ec81af180207dc2c18ba6822b045424240cf822a033a088c1150221023e093808e847f112c047423b88aa023a11bc473011d01be037808e818b031404742318916023a116c2d9011d06ce175808e81830304047415b8912023a096c48d011d048e091808e820f041c04741098212023a02ac12d00a904e62f8815a81cf000409c40d9802e039a059c0d90165046e28f811a82fb0a740d9403f8b9a00fa089c17d022504be18f812e842f09ec17d41bb887e06ea09ec0010279069e2f981a6837b13340de40a984ea02a2001c29d000505d6000817483ef21b427941bf802e188a0d3c56f1975021e2e68086832b171c145416d83ee0ada05cc0b902da01b414d81950173005c05c81bf034e02e628785190172085a0e5c2370395085e120838709b222d44d383050486085a114c3770561085e2c885450392308415940b98a32072416380b883db112423f832e83c731b404740c788a6214c01680c7101d075e2918846837f148c423829b102906f613981a8834f148c444419f858629220cec479011d066623b808e82c316fc2e485f1034d03f615482ab03da03f40b0419389821574270417f908e038442c40278b9613a41b780268193032404740038536000a0b7c3ff088a314a0b5ca530005059621484fc82c30e9c34a415b862a05fa09ac2530bca159c2ff89250a32161c3ac87610e5a19e409a85a8825708ec04740ef889e023a070c2530ace287a05ec165011d02de16288d8811f023c3e640b386ee2d2c0fb827b02de0f4c12582208153100405940a389221c4204fc3ff076d027647a83c3173a15ac60a40918312017408d8a31035e160c095408f802e06d43db40738876) (q (ReplayFast.packedGroup 6 0x7ec04e801f006e01bc0ba812303c90066524814b015217942fe8c8700be22d406c801880bf02a40408121111100a6011802b00f2072415180790152031405b805f04ea02ec3d388730bca17f400b800300460ddc040851f0bfe22d43ac875f0ec21bec3928679017e07141ef8b3311121124014803b06a9017e06280a900f202dc05d87a710e607242f280170006008c1bb808100be17fc28f88b50eb21d7c3b0872d0df61c9433c8891017e07141ef8b3304c6222422482710052029423d842d066e101c073402981021cb4448891f0a3e03d4055864d061e0a1c014849707f2117a02fc0c5015201e405b80bb039217942fe8015002e000c0118377010217fc45a87590eca1d7c396891f0cee1bec392889107be2224224805f058212541e2808901ee125c1648a271425017e00b800300460ddc0a3816302ce0b2419081e7014a088c07a805f023103160368a4901520b1403285f10102008c00080c50c0a037c45a8759111203664768cdb027d031605480b78abe0202054c0170006008c03680011196106c0228104813f0694062828a805b25fc18b8aed005901ee59d8adb041a052425240298102137431681e915de096c2544015819e03bc00a808100f601e4011851f0abe01b4000809f14920b1418b80b712d21d6424b80291169027e011806d000201ec040855f002a10642f2807906ee047413a846f08da17fc52b8759013a07ec2fc80370e5a1c7411483d30156043444883350736027c253401580f6008c036822f01de02042af80230002005452480b70eb214e445a401580460004054807501320dd4074846f08da027400a407b804600ac03d409d8bf2085a048c25b0a2901ee1f788ca80f3005c011800300ef01b400084de80e304b409c404385b6319c6268132804701b400b800305360204011807100ee052c1298043111101de03b88cb07de02040118071029606242b18253026901de455806504a6020401188890312158c1dd4065802e000c02ec0dd00d9015600b81b50005008e036809100aa0e1c040856310e61e9c02e85e5059a19a43b2875f0ec21a74392867900ee102c0a5818904a6147c0118b3302361a6c1078b7d09ce07442c5806503a501de02e85e50102015416686690ec219e43af87250eca1a743ac87a710e60e1c2b188ab02960624129851f004627bc12887c11666046c10781d10326162c0f886930d2a18c436f8079074e03fc55683f480bb01dc465852f00b901de06d814a80bb005c00188cb00da0bb40a581c900aa01dc20d847100ba29242fb8275028203ec09b803b00f6266c08882f7051501764658017000601dc20d806d05da052c0e480db041222d4224827104c601740d782590216171455e815f05ee065202ec08100ba24d43a840778102052c455805510e6055405d843d0a3e158c10f86610d122a7c076879907ae0172039c29900d9015600b80030102015403b829f013a2934039409d82d601b203bc8b5002e000c036807710e61e9c040814b0046292413a851f04a629340e481b300aa11241388263020e0a2c17b815f0b92171406c82590b06046c04e8740820f02045268263002e000c43987a70046292413a851f04a606cc1088289157a09a42e280d90382096206cc1c9035e05e451280d880ab005c00181b500ee020400b800310e61e9c02a814b149a008c524822d020e22d202ac0770f4e21cc2f280810ac622ac2ff87590ebe1d843b1891f0e4a19e438d814b0312147c10a8b9d166608cc08d819307d216cc2c58aa1087a21ac1ce80548297005c0198002827704ec5244077802e000c0da8077047e232a06dca4d0101028618280a1157e105203bc017000601b414d8939002e000c036829b00ed024600b829b000501de0408017000601b40a588cb115603743d38873116a0204526856304e2098c03b86870e421cfc04840778102293413882530ac608340088a49020601dc395872501b61d0c25c4077841a02040c4856315a22ccc27381930b5a0d841ae80768207247c55681c3169901de48f80810946040c03b84d28297147c06e413f84e2004648f88ed062e082c4bf81610021040e25084dd0cde040c326410f833204fa083c3ff04c609c4222813f021e057a041c8ab116a11a422283b880c7000413585eb0abe21cc2ff81b90eb21d943af876111da1a44392867900c501be095824b05920984083808300de023a06ec29902d5023606880dd011904e60ce8744826b31e44444127818203141c1411381760074288406f80de1c72043c001023e29fc188841f010d042e308896d0a8a09ba07dc14112da09ba06fc0bb087e0d5c0fe40d983120754343868911da0f0c4688b9c819f005c001c00310ad033621e8504818f053424d882a8143151c2a283048103208405088c280531cb44768445010200a2052c26304ea0abc174803703ce05e42e18591039d0286050829b10a5028619381768133110c45a4071918614744444067888a1432030c4231871016e221826302bd01362de828908560b8201ac19f119500ce26f806c805b17c41568b130c35004624b80d10619000e4078003000200cc42c88430f0e00440a9886c80230044019885910861e1c0334011839200440c3802d03ae147c063402d839200440c38035009a214c133824100b606ac016405b80020b3c01988590ace) (ReplayFast.packedGroup 6 0x19c031801f060a0b542c1813a80471fb401885e50366007c44480e10ace163a00fc0630bca002c4558067116a017c016801f0126154c01180b1031d00c600588ab10e6019c45a80311112116403f8a4700d2292203fc3ed0a46016421e85e500fe17fc03c8351072e2e4c36c83f9033501fe3ac875f0ec623b437d871b12fe1d440dd8b8f07ad01a609e8032806300c4034407d80e60a8a03bc0b100650196018802c80ab021c01088db0016020c037833d00ed00c6033806301410026005806700360ecc1d5803106e6089c112800904c2081a016c26300ce018c138817300c9002e02a887300150036043807d01360032005c00b0042019c036802d0132149a016c8b50042019c03f8b91005a11d4015409b823e011c1a48423052d002e02a800a80070f54001404d809a000a04cc0eb000502560d380028127077c001404b8096000a023c047000502360b78002801b0034001408985e6000a043c2650005020e06b8002810307cc00140498092000a03ec1a9000501e60798002807f00fc00140778616000a03acc0700050086010800280e311f4001406f85fa000a034c0e30005019e1208002800b0014001406585be000a031c25d0005017e17f800280b72d2c001405180d2000a027c32b000501161a380028077330c001403385ea000a016cbd1000500ae5e98002804713b4001401f832e000a00ec4eb0005006e27780028033133c00140178342000a00ac3670005002e46580cf006601b400a840b00160ae411782d51492005c23488b500060aec0ab85330eb1005e00181c9116a005c444825d17ca0bfa00bc5671865002e00185e5002a1e9c05c82410816005c15d888900b200640748169032e09dc00d82cd0ace094c23488b50886002c5248317028a066c3c1874b0eca1a1c2c280911132084c0ec80f907ae0492005c0e904ee030c237800307fe098c02d846d009e002a00dc00301d209dc0cb81690196179412080050036292413582c5062e051417287650ee622d40ee8899041607a4221849701fa10c435780d103e9006e00180b308de087200cc0030576222400c825300362a740c0828b17220dc404c89fa80371a2447a81568033000c0ef80470e3a012c2378048802f102c0aa80170162020c0358888802f000c45a816f1112006416680168033000c22081df0482011c17a871d14920fb41b882c501e61d6a00bc8890172006200ac1b301de005405c8567002e00d445a810f111200661f6822a802f000c00a8253019202e413a828b0302330c09a810906660f3c01d8292802b000c06481df008e1c740de81e28007006c0018023003201b406780230002137c1178015003a232c18a8a4900ea17dc13a8095090e0cd46148017043500760678023000202045f384de802b008c000801d1196005445a401785de0e3c0fd8a56802b005406780230002137c00b815507fe098c1b488890882016400f865f0db21c4c4da80f114b60de4046401f87fe098c00f8a490046000406784df039214ec0cd85250b86172c196401f804609d4043401d804600043d38015116a020400e801e805301441c9401d80ce005200bc0cf002e006e0148872802f006c11880168037008c03b8023003600ac465401b803600b4036802302560204031801d149100b600d802d00d900de1bc8b6f038e0e4a016c02300021e9c00a8081116a043c00fc4d711110076064815b0346000403a82750e3a066400f8a568037000c01b4019805622aa00bc5fd0006008c45581bf008a01c2008c1091851000e011802b0006020400a806515aa22240aa80bb116a10f43d38873002e17c4135831505ca09c4008865f00de06142844017802a0064032800302aa02ec04088b515aa222400d806d087a1e9c43988cb149200b400b818500a627dc00e40538dee1c04321809a803b02040c2818b017600540aa843d004600746858411022612ec15386310b6e161434982e503d6150c284401b81020054390872d1122098c1388052802f017c00d8cb5002d017e040851f15ea02ec00a843d0b5a27dc51886f70e021584321807a80a710f439587290c861bfc38d80ed082212bc068807c8037020428f80bb002a10f425180170dee1c041068643153e134a00bc0810a3e2bd405d8015087a006400b8023017e0074685841102260a9c25083a70b6e06c435d869505ca0b440f7801b02e100b600a8af102061bda001c023002e000c00c88cb0f4e21cc032806d00be29240408015087a014c0c5802d0ee61dc4354871b171a07e2016c08100a606140c585f104d60b9418b8015004607a45a6807911da1aac4bf802d01a629d203cc081030a062c28f8015087a1bdc39f8a97097618b411984d280a7005421e85f1062e031c13582e50102147c011806f11da1aac48f875112fe07a45a681b101a62984057805302ba096c2598aeb03b501be00a843d0be20c5c063826b05ca020428f86870dee1c4c3908093152e040424784d109461264169405f85e209d409e8191003e325200cc023005617942fe8c870bfe00543b28759087a1d8c38d8065025202043af86fb152e1d8433c872511da1e9c43985fd190e147c10687c104662ccc26880410395005600a8019006f00a44554019803200a6011802a8033005c0018029017a008c095814b039200641518275027a08ec11b8a570bf2))) (q (q (ReplayFast.packedGroup 5 0xfdc0f680128053059c19d8038804f020c150822f066a0cf41108227040607ec017871d014e170c2fd805114ad005e00481b90a321cb40728cbf14f210d200ac1b5116a232c00a80730fda22ac43987a7003e002405d843d0372055406685190b0e005c01284fb00a62ee200bc5e5017610f439b872f0e62190c47188f516ea1db40a48af116b619fa00ac00900da007c00a83ff011a11140a180c30006005c3f680e9172200ec02d83cf022a0ecc2338465011608bc18a816d1491005e00b8070803f007c14d8007003d008e0a9800880430c54004401f801201b43d388731196137c0a9800900d2025a00cc04f0b96006404f834e8013007c067829b0011007e0038009803e0d8c004801b80da002e20d802108e200ac46d400980aa1fb4036800b1156019c01480231112002401a8083009200dc00d8351004d00d64658a49062e09ac01a8567008225a422e8130806f01b41b181b3003e02f4011888900aa1fb40048523001622ac21f80590052292446585e500ce020c024806f003608941a881e102f208ec0308a5700be023c2a685c101ea00dc12c40098046222401480550fda01b400588ab11960d8c43987a7003e116c0208057045e00242a9803e8083148c4658a49062e09ac2f288730f4e00d42b38253040a27bc0988ba70eb20f9c1f8812f0b0a247c5b9400981060022014c0550fda01b446585e5001622ac43987a7003e019c0118889087e00a405d802706a201e401f85ff13022bc2013c523017610fc02c84170dee1c0437e820d0c86196c0138b3b189500a602a87ed004622241b1806d05aa09d446585e5001622ac439801f00d2159c129806305160844032808b02d2148c21f8059172a04cc09b81af060602140ec87830df21a3c2c580d5008219ec43a802880cb0b5413a823b00bd018e03482530ace060410c8a9c80bf002c033828b1872006a01fc523087e02ec2f285ff022e2dd43ac83530cc21d043b5820d007e01ea02bc01f046d0156036829906c5013e13c80c1011100c624e803109b900fe2f283a50aae16140f48091093e0c7c051403184da06c402b84a9052100a61ac8028805b01d464a401f803e008400588ab00ce0d8c03682ed053201543f6843d04a6008c444845907da148c02c8a47005a292445a8263046a00ec0188553005616ac202819b0e7d00c600d812d06a201841cb803f03361b62016c02d033a00aa016c36305da04b445a82750042019c1318235009e332401f87390035008e1b1806d0532019445a401f86c601f403987ed001622ac4658031116a008c1668a2b0eca190c00f83e11111007e3f6803100460b345158759123e) (ReplayFast.packedGroup 4 0xc5402c8a49116a09d401980b1000a22ac022843f097a244439b872f0c861aa434888e311ea2dd405a8af103762d6c2ab8030800b002403680070472110c0658005009a2af200ac009001a06e428c85870ace094c0e685a4801b0024036800710b61e3400640138012004c02e851b002a0fb400b82cd0455005e004801500ba004c0368155062a01ac03b8a48802b0024009805d0a3607242c3801501c21cfc396814f086a00f40114015801201b40d980070002020c00c800f003a154c0c640138012001c03987dd0f1a216c036800d9112054c0004007801a0a6c003800d8026006c03680090026161c00688ab087a21cc3d3801102aa02ec00b82990fda146400a82530cbe1a1c389873f176a03b40c18ad7119a1694069855909b9005e0048013010e020414c8027012e1fb2008c00905da03740168315149209d464a81ff04920254100812705160cd4008803a801b002426f8315149222d4009808d14fe010c0744003810e0034023804b00050056004851902aa1cb40db820d004a12cc5d18508802706d4465806d003e004c00482cd07ba137a009c015116a002414c87ed0042292428c85870bca112400b873f0eb217fc2a980270026091c16485a907c603da009c027010608bc01482a104420cfc113820303f60c8c01783d10e3a)) (q (ReplayFast.packedGroup 2 0x161c036800700020a6c004806d05da06e42c38011148e22ac0018253039a1d22000c0090a3206e4465800100b2094c056400780da001c14d8888800b002402e85190b0e01b400680050302020c2b382530b4a1d2c348823c800b002402e800d0a32161c0e480130bca01b40038015000208bc00787a710e6) (ReplayFast.packedGroup 0 0xcf000a01b402e800100060a6c005400380da0a6c46540018012))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h26 h27 h43 h56 h58 h60 h63 h64 h92 h110 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4009 u43 43),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1067,(R u121 Z2096 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4106 u43 43),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u92 Z1316 92),(R u110 Z2369 110),Z3500⟩,⟨(R Z621 u5 5),Z1552,Z2623,Z3715⟩,⟨Z864,Z1813,(R Z2803 u120 120),(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4028 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1124,Z2152,Z3302⟩,⟨⟨Z410,Z4129,Z410,Z410⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2409,Z3574⟩,⟨(R u110 Z685 110),Z1581,Z2663,Z3775⟩,⟨Z905,Z1869,(R u56 Z2878 56),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4063,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1172 71),(R u12 Z2241 12),Z3337⟩,⟨⟨Z472,Z4153,Z472,Z472⟩,Z1508,(R u57 Z2493 57),Z3614⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37),Z3827⟩,⟨Z947,(R u37 Z1912 37),(R u121 Z2938 121),Z3970⟩⟩,⟨⟨⟨Z258,Z4086,Z258,Z258⟩,Z1210,(R u110 (R u101 Z2304 101) 110),Z3433⟩,⟨(R u12 Z551 12),Z1533,(R Z2563 u58 58),Z3658⟩,⟨Z778,Z1732,(R u56 Z2765 56),Z3877⟩,⟨Z1023,(R u101 (R u71 Z2000 71) 101),(R Z3099 u122 122),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4014 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,Z2112,(R u110 Z3194 110)⟩,⟨⟨(R u7 Z338 7),(R Z4111 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u92 Z1328 92),(R u110 Z2373 110),Z3509⟩,⟨Z631,(R u27 Z1558 27),Z2644,Z3753⟩,⟨Z877,Z1825,(R u56 Z2813 56),Z3910⟩⟩,⟨⟨⟨Z61,Z4050,Z61,Z61⟩,Z1129,Z2209,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u65 Z422 65),Z4135,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1469,Z2435,Z3579⟩,⟨(R u7 Z710 7),Z1609,Z2677,Z3782⟩,⟨Z909,(R u101 Z1890 101),(R (R u56 Z2884 56) u64 64),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4068,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1187,Z2254,Z3372⟩,⟨⟨Z485,Z4160,Z485,Z485⟩,Z1515,(R u57 Z2506 57),Z3618⟩,⟨(R u12 Z759 12),(R u101 (R u65 Z1692 65) 101),(R u101 Z2734 101),Z3831⟩,⟨Z970,(R u110 (R u101 Z1936 101) 110),(R u121 Z2942 121),Z3974⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4090,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1235,(R u101 Z2313 101),Z3439⟩,⟨(R u12 Z564 12),Z1537,(R Z2588 u122 122),Z3666⟩,⟨Z811,Z1753,Z2770,Z3881⟩,⟨Z1041,(R u56 Z2025 56),(R u57 Z3111 57),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4020 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1099,(R (R Z2140 u46 46) u58 58),(R Z3206 u122 122)⟩,⟨⟨(R u7 Z343 7),(R Z4117 u43 43),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u110 Z2377 110),Z3515⟩,⟨(R Z647 u69 69),(R u63 Z1563 63),(R u56 Z2648 56),Z3757⟩,⟨Z892,Z1841,(R (R Z2856 u120 120) u127 127),Z3920⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4054,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1149 7),Z2219,Z3322⟩,⟨⟨Z440,(R Z4141 u43 43),Z440,Z440⟩,Z1495,(R Z2460 u64 64),Z3594⟩,⟨(R u7 Z720 7),(R (R Z1631 u28 28) u64 64),Z2687,Z3787⟩,⟨(R u27 Z919 27),(R u101 Z1899 101),(R u57 Z2925 57),Z3961⟩⟩,⟨⟨⟨Z157,Z4072,Z157,Z157⟩,Z1194,Z2261,Z3385⟩,⟨Z493,(R Z1522 u26 26),(R u121 Z2525 121),Z3641⟩,⟨(R u12 Z769 12),Z1712,Z2748,Z3854⟩,⟨Z982,(R u110 (R u101 Z1940 101) 110),(R u121 Z3027 121),Z3980⟩⟩,⟨⟨⟨Z293,Z4094,Z293,Z293⟩,(R u57 Z1253 57),(R u110 Z2358 110),Z3449⟩,⟨(R (R u12 Z571 12) u28 28),Z1541,(R Z2593 u122 122),Z3690⟩,⟨Z833,Z1758,Z2786,Z3885⟩,⟨(R Z1049 u5 5),(R u56 Z2030 56),(R u63 (R u57 Z3118 57) 63),(R Z3999 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4024 u26 26),Z35,Z35⟩,Z1115,(R u110 Z2144 110),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4122,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 Z1431 92),(R u63 Z2385 63),Z3528⟩,⟨(R Z674 u46 46),(R u63 Z1568 63),(R u56 Z2654 56),Z3761⟩,⟨Z901,Z1852,(R u56 Z2863 56),(R Z3924 u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4058,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1165 71),Z2223,Z3327⟩,⟨⟨(R u12 Z451 12),Z4147,(R u12 Z451 12),(R u12 Z451 12)⟩,Z1500,(R u110 Z2473 110),Z3601⟩,⟨(R u71 Z739 71),(R u92 Z1645 92),(R Z2698 u120 120),Z3803⟩,⟨(R u27 Z926 27),(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3966⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4077,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u56 Z1200 56),(R Z2275 u76 76),Z3397⟩,⟨(R (R Z540 u76 76) u91 91),Z1529,Z2541,Z3652⟩,⟨Z774,Z1727,(R u56 Z2757 56),Z3873⟩,⟨(R Z995 u28 28),(R u37 (R u7 Z1973 7) 37),(R u92 Z3087 92),Z3985⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4100,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1271 121),(R u110 Z2365 110),Z3463⟩,⟨Z605,Z1545,(R Z2615 u59 59),Z3708⟩,⟨(R u65 Z849 65),Z1765,Z2798,Z3899⟩,⟨Z1056,Z2064,(R u121 Z3149 121),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4010,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1072 u69 69),(R u121 Z2100 121),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4107,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 Z1317 92),(R u110 Z2370 110),Z3503⟩,⟨(R Z623 u5 5),Z1553,Z2641,Z3733⟩,⟨Z865,Z1814,Z2806,Z3907⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4029 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1126,(R u110 Z2161 110),Z3303⟩,⟨⟨(R u65 Z415 65),(R Z4132 u43 43),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2415,Z3575⟩,⟨(R u110 Z687 110),Z1582,(R u56 Z2666 56),Z3776⟩,⟨Z906,Z1870,(R (R u56 Z2880 56) u64 64),Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4065,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1174 71),Z2250,Z3339⟩,⟨⟨Z476,(R Z4155 u60 60),Z476,Z476⟩,Z1509,(R u57 Z2497 57),Z3615⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),Z2722,Z3828⟩,⟨Z956,(R u101 Z1932 101),(R u121 Z2939 121),Z3971⟩⟩,⟨⟨⟨Z261,(R Z4087 u43 43),Z261,Z261⟩,Z1220,(R u110 (R u101 Z2307 101) 110),Z3434⟩,⟨(R u12 Z553 12),Z1534,(R Z2565 u58 58),Z3660⟩,⟨Z794,Z1734,(R u56 Z2766 56),Z3878⟩,⟨Z1024,Z2011,Z3105,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4015,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1087,Z2117,(R u110 Z3198 110)⟩,⟨⟨(R u7 Z340 7),Z4112,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1339 u122 122),(R u110 Z2374 110),Z3510⟩,⟨Z635,(R u27 Z1559 27),Z2645,Z3754⟩,⟨Z880,Z1829,(R u63 (R u56 Z2815 56) 63),Z3914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4051,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1139 7),Z2211,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u65 Z424 65),(R Z4137 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1470,Z2442,Z3589⟩,⟨(R u7 Z713 7),(R Z1627 u28 28),Z2681,Z3783⟩,⟨Z910,(R u101 Z1891 101),(R (R u56 Z2885 56) u64 64),Z3935⟩⟩,⟨⟨⟨Z153,Z4069,Z153,Z153⟩,(R u56 Z1189 56),Z2255,Z3380⟩,⟨⟨Z486,(R Z4165 u60 60),Z486,Z486⟩,Z1516,(R u121 Z2516 121),Z3619⟩,⟨(R u12 Z764 12),(R u101 (R u65 Z1698 65) 101),(R u101 Z2736 101),Z3832⟩,⟨Z971,(R u101 Z1937 101),(R u121 Z2943 121),Z3975⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4091,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2317 101),Z3443⟩,⟨(R (R u12 Z567 12) u28 28),Z1538,(R Z2589 u122 122),Z3668⟩,⟨(R u1 Z814 1),Z1754,Z2771,Z3882⟩,⟨(R Z1044 u5 5),(R u56 Z2027 56),(R u57 Z3112 57),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4021 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1102,(R Z2141 u58 58),(R u63 Z3225 63)⟩,⟨⟨(R u7 Z344 7),Z4118,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u110 Z2379 110),Z3521⟩,⟨(R Z651 u69 69),(R u27 Z1564 27),Z2650,Z3758⟩,⟨Z895,Z1842,(R (R Z2857 u120 120) u127 127),Z3921⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1158 71),Z2220,Z3323⟩,⟨⟨(R u12 Z441 12),(R Z4142 u43 43),(R u12 Z441 12),(R u12 Z441 12)⟩,Z1496,(R (R Z2461 u46 46) u64 64),Z3595⟩,⟨(R u7 Z723 7),(R (R Z1632 u28 28) u64 64),Z2688,Z3789⟩,⟨Z921,(R u101 Z1901 101),(R u57 Z2926 57),(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4073,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u56 Z1195 56),Z2263,Z3386⟩,⟨(R u27 (R u12 Z496 12) 27),(R Z1525 u26 26),(R u121 Z2529 121),Z3644⟩,⟨(R u12 Z770 12),Z1723,Z2753,Z3861⟩,⟨(R Z991 u28 28),(R u101 Z1941 101),(R u121 Z3028 121),(R Z3981 u26 26)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4097 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1254 57),(R u110 Z2359 110),Z3452⟩,⟨(R (R u12 Z572 12) u28 28),Z1542,Z2594,Z3691⟩,⟨(R u65 Z840 65),Z1760,Z2788,Z3886⟩,⟨Z1051,(R u56 Z2031 56),(R u121 Z3136 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4025 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1120,Z2145,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4126 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 Z1433 92),(R u63 Z2392 63),Z3531⟩,⟨(R Z675 u46 46),(R u63 Z1569 63),Z2657,Z3762⟩,⟨Z902,Z1865,(R u56 Z2866 56),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4059,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1167 71),Z2234,Z3328⟩,⟨⟨(R u12 Z453 12),Z4148,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1502,Z2486,Z3602⟩,⟨(R u71 Z742 71),(R u92 Z1649 92),(R Z2699 u120 120),Z3808⟩,⟨(R u27 Z932 27),(R u37 Z1908 37),(R u121 Z2935 121),Z3967⟩⟩,⟨⟨⟨Z164,Z4079,Z164,Z164⟩,(R u56 Z1201 56),Z2276,Z3401⟩,⟨(R (R Z544 u76 76) u91 91),Z1530,Z2551,Z3653⟩,⟨(R u12 Z775 12),Z1728,Z2758,Z3874⟩,⟨(R Z996 u28 28),(R u37 (R u7 Z1974 7) 37),(R u92 Z3096 92),Z3986⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4103,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1279 121),(R u110 Z2366 110),Z3467⟩,⟨Z606,Z1546,(R Z2616 u59 59),Z3710⟩,⟨(R u65 Z853 65),(R Z1787 u43 43),Z2799,Z3900⟩,⟨Z1058,(R u57 Z2070 57),(R u121 Z3150 121),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4011,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1074 u69 69),(R u121 Z2102 121),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z334,Z4108,Z334,Z334⟩,(R u92 Z1325 92),(R u110 Z2371 110),Z3505⟩,⟨(R Z624 u5 5),(R u27 Z1554 27),Z2642,Z3739⟩,⟨Z868,Z1817,(R u63 (R u56 Z2808 56) 63),Z3908⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4031 u26 26) u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1127,(R Z2167 u122 122),Z3306⟩,⟨⟨(R u65 Z418 65),Z4133,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),(R Z2432 u127 127),Z3577⟩,⟨(R u110 Z696 110),(R (R Z1604 u91 91) u127 127),Z2675,Z3778⟩,⟨Z907,(R u37 Z1885 37),(R (R u56 Z2881 56) u64 64),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1175 71),Z2251,Z3351⟩,⟨⟨Z483,Z4156,Z483,Z483⟩,Z1510,(R u57 Z2499 57),Z3616⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101),Z3829⟩,⟨(R Z964 u91 91),(R u110 (R u101 Z1933 101) 110),(R u121 Z2940 121),(R Z3972 u43 43)⟩⟩,⟨⟨⟨Z264,(R Z4088 u43 43),Z264,Z264⟩,Z1222,(R u110 (R u101 Z2310 101) 110),Z3436⟩,⟨(R u12 Z555 12),Z1535,(R Z2566 u58 58),Z3663⟩,⟨Z800,Z1750,(R u56 Z2767 56),Z3879⟩,⟨Z1025,Z2022,(R u63 (R u57 Z3106 57) 63),(R Z3991 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4018 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1089,Z2126,(R u110 Z3200 110)⟩,⟨⟨(R u7 Z341 7),Z4114,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u27 Z1355 27),(R u110 Z2375 110),Z3512⟩,⟨Z637,(R u63 (R u27 Z1560 27) 63),Z2646,Z3755⟩,⟨(R Z885 u26 26),Z1831,(R u63 Z2817 63),Z3915⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4052,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1141 7),Z2217,Z3319⟩,⟨⟨(R u65 Z427 65),Z4138,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1473,(R (R Z2456 u46 46) u64 64),Z3591⟩,⟨(R u7 Z714 7),(R (R Z1628 u28 28) u64 64),Z2682,Z3784⟩,⟨Z913,(R u101 Z1892 101),(R u57 Z2923 57),Z3936⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4070,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u56 Z1191 56),Z2257,Z3382⟩,⟨(R Z487 u76 76),Z1520,(R u121 Z2519 121),Z3620⟩,⟨(R u12 Z765 12),(R u101 (R u65 Z1703 65) 101),(R u101 Z2742 101),Z3833⟩,⟨Z973,(R u101 Z1938 101),(R u121 Z2944 121),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z287,Z4092,Z287,Z287⟩,(R u57 (R u27 Z1250 27) 57),(R u101 Z2320 101),Z3445⟩,⟨(R (R u12 Z569 12) u28 28),Z1539,(R Z2591 u122 122),Z3670⟩,⟨(R u1 Z817 1),Z1755,Z2772,Z3883⟩,⟨(R Z1046 u5 5),(R u56 Z2028 56),(R u63 (R u57 Z3116 57) 63),(R Z3996 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4022 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1108,(R (R Z2142 u46 46) u58 58),(R u63 Z3231 63)⟩,⟨⟨Z360,Z4119,Z360,Z360⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u110 Z2380 110),Z3524⟩,⟨Z652,(R u27 Z1565 27),Z2651,Z3759⟩,⟨Z897,Z1843,(R u56 Z2860 56),Z3922⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1161 71),Z2221,Z3324⟩,⟨⟨(R u12 Z444 12),(R (R Z4144 u43 43) u60 60),(R u12 Z444 12),(R u12 Z444 12)⟩,Z1497,(R u110 Z2464 110),Z3596⟩,⟨Z728,(R u92 Z1639 92),Z2689,Z3791⟩,⟨(R u27 Z922 27),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z3964⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4074,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u56 Z1197 56),Z2266,Z3388⟩,⟨(R u27 (R u12 Z499 12) 27),Z1527,(R u121 Z2532 121),Z3645⟩,⟨(R u12 Z771 12),Z1724,(R u56 Z2754 56),Z3866⟩,⟨(R Z992 u28 28),(R u37 (R u7 Z1962 7) 37),(R u121 Z3039 121),Z3983⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4098 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),(R u110 Z2361 110),Z3456⟩,⟨Z599,Z1543,Z2601,Z3694⟩,⟨(R u65 Z843 65),Z1761,Z2796,Z3897⟩,⟨Z1053,Z2033,(R u121 Z3137 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4026 u26 26) u43 43),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1121,(R u110 Z2148 110),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z387,(R Z4127 u60 60),Z387,Z387⟩,(R u92 Z1435 92),(R u63 Z2398 63),Z3534⟩,⟨(R Z676 u46 46),(R u63 (R u27 Z1571 27) 63),(R u56 Z2659 56),Z3763⟩,⟨Z903,Z1866,(R u56 Z2869 56),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1169 71),(R u12 Z2236 12),Z3330⟩,⟨⟨(R u12 Z455 12),(R Z4150 u60 60),(R u12 Z455 12),(R u12 Z455 12)⟩,Z1503,Z2488,Z3604⟩,⟨(R u71 Z745 71),(R u92 Z1650 92),Z2700,Z3823⟩,⟨(R u27 Z935 27),(R u37 Z1909 37),(R u121 Z2936 121),Z3968⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4080,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u56 Z1202 56),(R u37 Z2291 37),Z3410⟩,⟨(R u12 Z547 12),Z1531,Z2560,Z3654⟩,⟨(R u12 Z776 12),Z1729,Z2760,Z3875⟩,⟨(R u92 Z1010 92),(R u101 (R u71 Z1997 71) 101),(R u92 Z3097 92),Z3987⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4104,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1280 121),(R u110 Z2367 110),Z3485⟩,⟨Z609,Z1547,(R Z2618 u59 59),Z3712⟩,⟨(R u65 Z856 65),(R Z1791 u43 43),(R Z2800 u120 120),Z3902⟩,⟨Z1060,(R u57 Z2074 57),Z3158,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1075 u69 69),(R u121 Z2106 121),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4109,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z1326 92),(R u110 Z2372 110),Z3508⟩,⟨Z628,(R u63 Z1557 63),Z2643,Z3752⟩,⟨Z876,Z1818,(R u63 (R u56 Z2811 56) 63),Z3909⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4032 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,Z2198,Z3309⟩,⟨⟨(R u65 Z421 65),Z4134,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1447,(R Z2434 u127 127),Z3578⟩,⟨Z699,Z1606,Z2676,Z3780⟩,⟨Z908,(R u37 (R Z1888 u5 5) 37),(R (R u56 Z2883 56) u64 64),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z141,Z4067,Z141,Z141⟩,Z1182,Z2252,Z3353⟩,⟨⟨Z484,(R Z4159 u60 60),Z484,Z484⟩,Z1514,(R u57 Z2503 57),Z3617⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),(R u101 Z2732 101),Z3830⟩,⟨(R Z968 u91 91),(R u101 Z1934 101),(R u121 Z2941 121),Z3973⟩⟩,⟨⟨⟨Z267,Z4089,Z267,Z267⟩,(R Z1233 u120 120),(R u110 (R u101 Z2311 101) 110),Z3437⟩,⟨(R u12 Z557 12),Z1536,(R Z2567 u58 58),Z3665⟩,⟨Z804,Z1752,(R u56 Z2768 56),Z3880⟩,⟨Z1028,(R u56 Z2023 56),(R u57 Z3110 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4019 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1098,(R (R Z2138 u46 46) u58 58),(R u110 Z3204 110)⟩,⟨⟨(R u7 Z342 7),Z4115,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u27 Z1358 27),(R u110 Z2376 110),Z3514⟩,⟨Z644,(R u63 Z1562 63),Z2647,Z3756⟩,⟨Z891,Z1839,(R u63 Z2824 63),Z3916⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4053,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1148 7),Z2218,Z3321⟩,⟨⟨Z436,(R Z4140 u43 43),Z436,Z436⟩,Z1494,(R (R Z2458 u46 46) u64 64),Z3593⟩,⟨(R u7 Z716 7),(R (R Z1629 u28 28) u64 64),Z2683,Z3786⟩,⟨Z917,(R u101 Z1898 101),(R u57 Z2924 57),Z3960⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4071 u43 43),(R u12 Z156 12),(R u12 Z156 12)⟩,Z1193,Z2260,Z3384⟩,⟨(R Z488 u76 76),(R Z1521 u26 26),(R u121 Z2523 121),Z3635⟩,⟨Z768,(R u101 (R u65 Z1704 65) 101),(R u101 Z2745 101),Z3835⟩,⟨Z974,(R u110 (R u101 Z1939 101) 110),(R (R u121 Z2945 121) u122 122),Z3978⟩⟩,⟨⟨⟨Z290,Z4093,Z290,Z290⟩,(R u57 (R u27 Z1251 27) 57),(R u110 Z2356 110),Z3446⟩,⟨(R (R u12 Z570 12) u28 28),Z1540,(R Z2592 u122 122),Z3689⟩,⟨(R u1 Z823 1),Z1757,Z2784,Z3884⟩,⟨(R Z1047 u5 5),Z2029,(R u63 (R u57 Z3117 57) 63),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4023 u26 26),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1109,(R (R Z2143 u46 46) u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4120,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2382,Z3525⟩,⟨Z664,(R u63 (R u27 Z1566 27) 63),(R u56 Z2653 56),Z3760⟩,⟨Z899,Z1844,(R u56 Z2862 56),(R Z3923 u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4057 u43 43),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1163 71),Z2222,Z3325⟩,⟨⟨Z447,(R Z4145 u43 43),Z447,Z447⟩,Z1498,Z2469,Z3599⟩,⟨(R u71 Z736 71),Z1641,Z2693,Z3792⟩,⟨Z924,Z1905,(R u57 Z2928 57),Z3965⟩⟩,⟨⟨⟨Z160,(R Z4076 u60 60),Z160,Z160⟩,Z1199,(R Z2271 u76 76),Z3390⟩,⟨Z532,Z1528,Z2537,Z3651⟩,⟨Z773,Z1726,(R u56 Z2755 56),Z3868⟩,⟨(R Z994 u28 28),(R u37 (R u7 Z1971 7) 37),(R u92 Z3085 92),Z3984⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4099,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 Z1270 121),(R u110 Z2362 110),Z3458⟩,⟨Z602,Z1544,Z2613,Z3707⟩,⟨(R u65 Z847 65),Z1763,Z2797,Z3898⟩,⟨Z1054,Z2055,(R u121 Z3138 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4027 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1123,(R u110 Z2150 110),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u1 Z398 1),Z4128,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1438 92),(R Z2404 u43 43),Z3572⟩,⟨(R Z678 u46 46),(R u63 (R u27 Z1572 27) 63),(R u56 Z2660 56),Z3764⟩,⟨Z904,Z1868,(R u56 Z2875 56),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4062 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1171 71),(R u12 Z2238 12),Z3335⟩,⟨⟨Z458,Z4151,Z458,Z458⟩,Z1504,(R u57 Z2490 57),Z3613⟩,⟨(R u71 Z746 71),Z1656,(R u37 Z2710 37),Z3826⟩,⟨Z940,(R u37 Z1911 37),(R u121 Z2937 121),Z3969⟩⟩,⟨⟨⟨Z247,Z4085,Z247,Z247⟩,Z1209,(R Z2299 u46 46),Z3432⟩,⟨(R u12 Z548 12),Z1532,(R Z2562 u58 58),Z3656⟩,⟨(R u12 Z777 12),Z1730,(R u56 Z2764 56),Z3876⟩,⟨Z1019,(R u101 (R u71 Z1999 71) 101),(R u92 Z3098 92),Z3988⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4105,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 Z1315 92),(R u110 Z2368 110),Z3495⟩,⟨Z612,Z1550,(R Z2619 u59 59),Z3713⟩,⟨Z859,Z1799,(R Z2802 u120 120),(R Z3903 u26 26)⟩,⟨Z1064,(R u121 Z2093 121),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
