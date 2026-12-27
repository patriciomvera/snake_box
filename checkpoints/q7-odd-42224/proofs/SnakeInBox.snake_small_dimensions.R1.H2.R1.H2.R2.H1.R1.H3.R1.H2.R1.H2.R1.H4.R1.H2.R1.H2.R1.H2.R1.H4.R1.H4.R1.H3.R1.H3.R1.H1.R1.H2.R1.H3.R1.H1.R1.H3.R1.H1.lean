import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2479641 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105564391079976) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 1794253) (lf 130307497500845)) (node (node (lf 2214731785) (lf 13087801408) (lf 2214731785) (lf 2214731785)) (lf 132503030849705) (lf 9003002017000365523092) (lf 16443416757)) (node (lf 6715326495144419672198) (lf 864792845361676440) (lf 139103053652125) (lf 3227907)) (node (lf 123705863938193) (lf 9371810785588751483038) (lf 128108608413863) (lf 3342687))) (node (node (node (lf 2483200005) (lf 1597612) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 13758931085) (lf 1974385)) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 48933972287513) (lf 8523833435)) (node (lf 7969822186296669536392) (lf 16980074669) (lf 1843297) (lf 3326223)) (node (lf 1351717) (lf 55531042054213) (lf 7047274569) (lf 12886007872))) (node (node (node (lf 22541666164741) (lf 12080242740) (lf 22541666164741) (lf 22541666164741)) (lf 8707655931444491223180) (lf 132506252353741) (lf 1007735)) (node (node (lf 86321931657363) (lf 16107823216) (lf 86321931657363) (lf 86321931657363)) (lf 29140413874196) (lf 1008925627771322520) (lf 2089087)) (node (lf 1302559) (lf 1564735) (lf 7181475939) (lf 3227941)) (node (lf 99517145063557) (lf 8412634141899923931268) (lf 132506789404873) (lf 102264782405656))) (node (node (node (lf 6198790635083801870468) (lf 123157516910646) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 46734814781461) (lf 2056439)) (node (node (lf 6641530511650192507012) (lf 131956697071716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7010591510958326464662) (lf 1567303803656110156) (lf 141304359002353)) (node (lf 14966841503) (lf 96114251522628260181950494) (lf 125909316706469) (lf 3211591)) (node (lf 56628540203047) (lf 3837319128084159971336) (lf 9224444023324234498218) (lf 12886179904)))) (node (node (node (node (lf 1204357) (lf 13892911144) (lf 1204357) (lf 1204357)) (lf 468400752277372936) (lf 1794243) (lf 62129856897071)) (node (node (lf 5436088337) (lf 116561118134336) (lf 5436088337) (lf 5436088337)) (lf 132503030833297) (lf 14966907031) (lf 974903)) (node (lf 18143619751945) (lf 549473243359494170) (lf 69825498701855) (lf 3293443)) (node (lf 123708011454617) (lf 4362584096) (lf 8781695141208057757862) (lf 3285391))) (node (node (node (lf 11074084997) (lf 14228488276) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 909391) (lf 508967238281003056)) (node (node (lf 12013756563) (lf 116561655005256) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 6510288921) (lf 17114833147)) (node (lf 1270064574955216914) (lf 16980123829) (lf 436900846807679008) (lf 3211543)) (node (lf 55528894308389) (lf 11953868503918762827780) (lf 62129454227529) (lf 1695879))) (node (node (node (lf 40134926082057) (lf 125356405981236) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 8265082710607389065360) (lf 1007715)) (node (node (lf 117108525670547) (lf 123159530176596) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 14967087323) (lf 572024230804963390)) (node (lf 6375612447) (lf 69823350956091) (lf 13060772241828668530722) (lf 3227943)) (node (lf 125905692565637) (lf 179227241070663) (lf 132506789388457) (lf 10201194520))) (node (node (node (lf 918828891648401540) (lf 139650191573046) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622121) (lf 396363501956268052) (lf 2056419)) (node (node (lf 30238650343447) (lf 16913317990) (lf 30238650343447) (lf 30238650343447)) (lf 9076653869361651826838) (lf 139103053766869) (lf 141304358904001)) (node (lf 35736342700049) (lf 106115691372703) (lf 8707908163813707907236) (lf 3162443)) (node (lf 100616656707747) (lf 114912455614601) (lf 139104396091627) (lf 1695900)))) (node (node (node (node (lf 1335431) (lf 126455112319016) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 6241755205) (lf 132507192090855)) (node (node (lf 14026940553) (lf 131954281152576) (lf 14026940553) (lf 14026940553)) (lf 7084346957107568115856) (lf 1108004269683425430) (lf 17114783975)) (node (lf 396334361072533512) (lf 9224227823600260169882) (lf 140202833862875) (lf 3211529)) (node (lf 1335331) (lf 12953575601) (lf 1908841) (lf 3219847))) (node (node (node (lf 13221666949) (lf 16107536496) (lf 13221666949) (lf 13221666949)) (lf 129205167038635) (lf 1958095) (lf 132507192107185)) (node (node (lf 46730922074131) (lf 16913072200) (lf 46730922074131) (lf 46730922074131)) (lf 12282388643) (lf 14564368537) (lf 17114816747)) (node (lf 837756402579759250) (lf 12148121757) (lf 9445746397716005191888) (lf 3195163)) (node (lf 95119098552483) (lf 112713432342661) (lf 57731139051561) (lf 16107233392))) (node (node (node (lf 92918464454789) (lf 139650057355316) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 5704933395) (lf 811059)) (node (node (lf 117108525703317) (lf 16913170516) (lf 117108525703317) (lf 117108525703317)) (lf 531454995955236886) (lf 14967070875) (lf 140204578824415)) (node (lf 10805829783) (lf 69823350956079) (lf 15772475619) (lf 3244337)) (node (lf 8412526040113757855876) (lf 40136939708425) (lf 1080992019110461608) (lf 131951596797976))) (node (node (node (lf 1216014783430770704) (lf 12482895930) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 62126769446953) (lf 121510330785941) (lf 1859763)) (node (node (lf 100615582834835) (lf 17047715966) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719529) (lf 139103322218709) (lf 141304224555201)) (node (lf 10625756950164884619280) (lf 105015911309487) (lf 1892455) (lf 3342667)) (node (lf 127005875314855) (lf 8560262142083443769540) (lf 139104396091621) (lf 15436316774)))) (node (node (node (node (lf 1089541) (lf 12081004596) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 14832771277) (lf 140203773485287)) (node (node (lf 1204243) (lf 1597519) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 53332287332425) (lf 16577781943)) (node (lf 101715631349897) (lf 12550840493) (lf 17114587355) (lf 3211535)) (node (lf 11476983971) (lf 1630403) (lf 57731273498665) (lf 1409159))) (node (node (node (lf 1237127) (lf 102266661453876) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 53331750363153) (lf 8892402629997261095088)) (node (node (lf 46732801155093) (lf 15033172047) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 123709622493385) (lf 16846119099)) (node (lf 10805813389) (lf 864793395117523100) (lf 9445746397715736690848) (lf 3244321)) (node (lf 125906229436579) (lf 125908377247941) (lf 7047028777) (lf 92369177608216))) (node (node (node (lf 110512261111941) (lf 109963377180726) (lf 110512261111941) (lf 110512261111941)) (lf 12819243183) (lf 1794259) (lf 2056437)) (node (node (lf 99516339626117) (lf 131956428636256) (lf 99516339626117) (lf 99516339626117)) (lf 105015642841255) (lf 1810525) (lf 9445881521099733975230)) (node (lf 12819095707) (lf 69823216705583) (lf 59930162274341) (lf 3350935)) (node (lf 56628003282983) (lf 3837319128084159971396) (lf 7449960491) (lf 1409180))) (node (node (node (lf 1433735) (lf 125356808634426) (lf 1433735) (lf 1433735)) (lf 11216124835161333678096) (lf 9003002018649834406084) (lf 16980549845)) (node (lf 12282175639) (lf 101716973658265) (lf 139103322218653) (lf 1157563658807279808)) (node (lf 123705863954585) (lf 140200551866527) (lf 4353900032388126785574) (lf 3277149)) (node (lf 6715398561535624495238) (lf 8560262142083443753096) (lf 139104396091565) (lf 11544100904))))) (node (node (node (node (node (lf 286739) (lf 13087604776) (lf 286739) (lf 286739)) (lf 26940786647049) (lf 1925325) (lf 139104127393965)) (node (node (lf 3288473609) (lf 109964048269376) (lf 3288473609) (lf 3288473609)) (lf 106114751766697) (lf 9003002018649834291348) (lf 2023543)) (node (lf 1253401) (lf 1531963) (lf 9298167940976811278492) (lf 3252619)) (node (lf 123708011454621) (lf 1581121) (lf 131407143297191) (lf 3309923))) (node (node (node (lf 4630683653) (lf 13423181896) (lf 4630683653) (lf 4630683653)) (lf 8560118005452542083208) (lf 663631) (lf 62129856946225)) (node (node (lf 10403094675) (lf 2064579) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 5973385241) (lf 8523833403)) (node (lf 7969822190145161576584) (lf 16980074653) (lf 53332690051105) (lf 3178773)) (node (lf 29139809902627) (lf 55530236715013) (lf 7047274537) (lf 1597575))) (node (node (node (lf 40133852209157) (lf 13893009460) (lf 40133852209157) (lf 40133852209157)) (lf 3288719403) (lf 132506252353737) (lf 974947)) (node (node (lf 99516071190675) (lf 2064463) (lf 99516071190675) (lf 99516071190675)) (lf 3557064724) (lf 1794139) (lf 69827243663423)) (node (lf 2214846491) (lf 35738356244535) (lf 6778806307) (lf 3260709)) (node (lf 125906229469349) (lf 8412670172895966150788) (lf 132506789404841) (lf 105563317338136))) (node (node (node (lf 7379382255801213173892) (lf 125356540198966) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 51132995510293) (lf 2023651)) (node (node (lf 7822230220957683957892) (lf 16913301604) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9076653869361651925158) (lf 123709890978005) (lf 141304359002337)) (node (lf 1318945) (lf 106115691405495) (lf 128108474179749) (lf 3227975)) (node (lf 10846928735012546469922) (lf 3837319128084159954952) (lf 1941613) (lf 1597596)))) (node (node (node (node (lf 1335429) (lf 116559507521576) (lf 1335429) (lf 1335429)) (lf 468400752277356552) (lf 1925315) (lf 69826572574767)) (node (node (lf 5436219409) (lf 123158187999296) (lf 5436219409) (lf 5436219409)) (lf 106114751733905) (lf 1108007568621060294) (lf 8523800679)) (node (lf 396334361072549908) (lf 549473243359428634) (lf 12913153249393756454942) (lf 3326211)) (node (lf 123708011454609) (lf 35738289045536) (lf 9076843046387410583718) (lf 3342703))) (node (node (node (lf 13221568645) (lf 15033794656) (lf 13221568645) (lf 13221568645)) (lf 1342130966160039970) (lf 1712335) (lf 508967238280806448)) (node (node (lf 7748434236364146507923) (lf 123158724870216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 5973286937) (lf 16980599019)) (node (lf 87421711769747) (lf 12953428125) (lf 436899747296051232) (lf 3227927)) (node (lf 55528894275589) (lf 11953940561512800755716) (lf 62129454227497) (lf 14228185172))) (node (node (node (lf 9740061028098951421956) (lf 126455917625396) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 3154468903) (lf 8855446076609906966672) (lf 1007699)) (node (node (lf 117110136283283) (lf 125358553464916) (lf 117110136283283) (lf 117110136283283)) (lf 34638307581975) (lf 16846135515) (lf 572024230268092478)) (node (lf 4228112407) (lf 35738356211759) (lf 15504023779) (lf 3309863)) (node (lf 125906229436549) (lf 15503794375) (lf 128108474212521) (lf 116558433779736))) (node (node (node (lf 253969) (lf 105565599039546) (lf 253969) (lf 253969)) (lf 62125695688745) (lf 414379549934518292) (lf 2056403)) (node (node (lf 1252017190694215698) (lf 139653412798566) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 9076653868811560468630) (lf 121510733455517) (lf 141304358772929)) (node (lf 53328528744465) (lf 140200686117047) (lf 9003056068993060733092) (lf 3195211)) (node (lf 127004935774371) (lf 119310502125705) (lf 139104127639781) (lf 14228357204)))) (node (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (lf 97318121824393) (lf 7315497029) (lf 140203907735787)) (node (node (lf 11879587985) (lf 16913006656) (lf 11879587985) (lf 11879587985)) (lf 8855234388183685070992) (lf 1108007568620961942) (lf 2089207)) (node (lf 88520954929289) (lf 12953542829) (lf 17114603743) (lf 3227913)) (node (lf 2617548835) (lf 17248559295) (lf 62129454243941) (lf 10201653272))) (node (node (node (lf 13221798021) (lf 2064556) (lf 13221798021) (lf 13221798021)) (lf 837765199746654370) (lf 1712209) (lf 132507192074417)) (node (node (lf 46732801122323) (lf 139651399532616) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 15101272265) (lf 17114816731)) (node (lf 981886983952629915) (lf 16980025517) (lf 8302034753247350751392) (lf 3244315)) (node (lf 99517145063587) (lf 125908377215173) (lf 7584161865) (lf 2064519))) (node (node (node (lf 110510650499205) (lf 102266795671606) (lf 110510650499205) (lf 110510650499205)) (lf 7449600047) (lf 1745107) (lf 679987)) (node (node (lf 99516071190661) (lf 139652204838996) (lf 99516071190661) (lf 99516071190661)) (lf 105015777091763) (lf 14698569883) (lf 140204578693311)) (node (lf 12819112095) (lf 69823350956063) (lf 15504007331) (lf 3260721)) (node (lf 1368103) (lf 44535120453641) (lf 1080992019110232232) (lf 16912678936))) (node (node (node (lf 1302673) (lf 13893058618) (lf 1302673) (lf 1302673)) (lf 62125695639569) (lf 117112149942421) (lf 1728691)) (node (lf 10268893331) (lf 106115288719513) (lf 123709890928797) (lf 141303419248833)) (node (lf 88521357631641) (lf 105015911309471) (lf 61029808136231) (lf 3211601)) (node (lf 100617059360931) (lf 8560226109437932765320) (lf 132507057823949) (lf 16107405424)))) (node (node (node (node (lf 1409359877) (lf 12215222326) (lf 1409359877) (lf 1409359877)) (lf 128104447385737) (lf 15906513101) (lf 140203773485231)) (node (node (lf 1543675923) (lf 14228676692) (lf 1543675923) (lf 1543675923)) (lf 3557187619) (lf 6510288981) (lf 2023607)) (node (lf 6789122479188201341064) (lf 12550840477) (lf 14967070879) (lf 3244303)) (node (lf 12013854883) (lf 1728707) (lf 7584161895) (lf 12080701492))) (node (node (node (lf 1368199) (lf 105565196386356) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 101553310987325458780586000) (lf 9445818464107209818288)) (node (node (lf 46732801122309) (lf 15301640271) (lf 46732801122309) (lf 46732801122309)) (lf 3557179428) (lf 123709622493337) (lf 16980599021)) (node (lf 14832378013) (lf 1135012671697354924) (lf 9445746396616225063072) (lf 3277089)) (node (lf 99517413531813) (lf 125907840311429) (lf 132506789404901) (lf 11543969816))) (node (node (node (lf 92919001391241) (lf 12214460470) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 1728659) (lf 2007267)) (node (node (lf 117108525670533) (lf 16913268832) (lf 117108525670533) (lf 117108525670533)) (lf 100617327796375) (lf 53332555817045) (lf 9445881521099197104318)) (node (lf 14966579355) (lf 69823216705567) (lf 486445941139456068) (lf 3178821)) (node (lf 56628540153895) (lf 3246987285079943315464) (lf 7181459499) (lf 12080873524))) (node (node (node (lf 1433759) (lf 131953878499386) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 8117540287063797563540) (lf 16980549813)) (node (lf 100615985488019) (lf 106115288604825) (lf 139103053717709) (lf 3162371)) (node (lf 123708011454623) (lf 140200551833775) (lf 4353927054535982366758) (lf 3244383)) (node (lf 8486285992611741450374) (lf 1486246157188972620) (lf 132507057627309) (lf 98967321215016))))) (node (node (node (node (node (lf 141839281831940) (lf 109962437656616) (lf 141839281831940) (lf 141839281831940)) (lf 468400752277372964) (lf 1794255) (lf 1957999)) (node (node (lf 5435957257) (lf 12885549120) (lf 5435957257) (lf 5435957257)) (lf 97318390276241) (lf 14967054535) (lf 1040503)) (node (lf 18143619768341) (lf 279255615845777434) (lf 1826911) (lf 3260675)) (node (lf 106113677861009) (lf 35738356162593) (lf 9076870068535266394310) (lf 3178861))) (node (node (node (lf 4630814725) (lf 1409103) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123400) (lf 647239) (lf 62129722499121)) (node (node (lf 14161191059) (lf 17047249022) (lf 14161191059) (lf 14161191059)) (lf 3959840803) (lf 6510288969) (lf 8255266875)) (node (lf 7969822190145161560200) (lf 12953493677) (lf 436900847076180048) (lf 3195157)) (node (lf 55528894275619) (lf 55531042086981) (lf 57731273269289) (lf 13422878792))) (node (node (node (lf 22541666230281) (lf 116560312827956) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 123709085524113) (lf 974931)) (node (node (lf 117108257235091) (lf 2064591) (lf 117108257235091) (lf 117108257235091)) (lf 12148056213) (lf 6376104027) (lf 572024230805094494)) (node (lf 2214846487) (lf 35738356244527) (lf 7181492323) (lf 3309861)) (node (lf 125905424130181) (lf 1630279) (lf 128108608430249) (lf 13087473688))) (node (node (node (lf 7379454313395251101828) (lf 131953610063926) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 414379549934633028) (lf 2023635)) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (lf 9076653869361651925142) (lf 139103322218715) (lf 141304359002305)) (node (lf 35736342749209) (lf 140200686117051) (lf 9003074085041039229124) (lf 3260743)) (node (lf 10847144907794660253730) (lf 128106595147973) (lf 1639371844329750604) (lf 13423050824)))) (node (node (node (node (lf 1597573) (lf 123156577386536) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 1053962173398220994) (lf 69826438324327)) (node (node (lf 10805715081) (lf 125357211287616) (lf 10805715081) (lf 10805715081)) (lf 132504104607913) (lf 999917878626533526) (lf 8523800631)) (node (lf 396330512580509704) (lf 549471593488007194) (lf 12913288357382577569822) (lf 3350935)) (node (lf 8264866511433774596240) (lf 35738289045536) (lf 9076870068535266164902) (lf 3252619))) (node (node (node (lf 13221601413) (lf 15302230116) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 1695943) (lf 508967238012370992)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 15101272277) (lf 16980599003)) (node (lf 102815008776339) (lf 16980123821) (lf 123710025212065) (lf 3277079)) (node (lf 10773348921001831055364) (lf 11953940565911115702276) (lf 7047258185) (lf 15033491552))) (node (node (node (lf 9740205143287027277828) (lf 131953475846196) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 7449468971) (lf 1728595) (lf 1007667)) (node (node (lf 86321931657349) (lf 126458065109076) (lf 86321931657349) (lf 86321931657349)) (lf 531458844581576742) (lf 14967070931) (lf 572022031244836926)) (node (lf 6375596055) (lf 35738356211743) (lf 15772459235) (lf 3309867)) (node (lf 8412526040113757855906) (lf 8486430125394151096454) (lf 132506789159081) (lf 123155503644696))) (node (node (node (lf 385041) (lf 13087752250) (lf 385041) (lf 385041)) (lf 62126769446959) (lf 119311307530437) (lf 2056371)) (node (node (lf 1252030385236402194) (lf 16913399920) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 101717107974313) (lf 139103053766813) (lf 141304224686305)) (node (lf 53330676293657) (lf 140200686117039) (lf 9003074083391570215076) (lf 3244363)) (node (lf 100617059377319) (lf 128106595147913) (lf 130307900350637) (lf 15033663584)))) (node (node (node (node (lf 1597603) (lf 16912810024) (lf 1597603) (lf 1597603)) (lf 128104984289447) (lf 7315628109) (lf 140203907735783)) (node (node (lf 14027071633) (lf 139650862661696) (lf 14027071633) (lf 14027071633)) (lf 1466419) (lf 1108007568218308758) (lf 17114783927)) (node (lf 119307817394327) (lf 12953542813) (lf 15101321375) (lf 3326217)) (node (lf 2885984291) (lf 9445602264933327044768) (lf 7047274597) (lf 1278087))) (node (node (node (lf 7231862348606289805445) (lf 17047060606) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430763) (lf 62127843418185) (lf 9445818464107210014928)) (node (node (lf 29138736029701) (lf 14227767375) (lf 29138736029701) (lf 29138736029701)) (lf 12550824099) (lf 15101272217) (lf 17114816699)) (node (lf 981886983952621714) (lf 16980025501) (lf 9445746397716005191840) (lf 3178785)) (node (lf 125905424130211) (lf 117111478853765) (lf 7584161833) (lf 17046757502))) (node (node (node (lf 92919001325701) (lf 105565330604086) (lf 92919001325701) (lf 92919001325701)) (lf 11879702699) (lf 14698586323) (lf 549504032302579762)) (node (node (lf 117108257235077) (lf 125359358771296) (lf 117108257235077) (lf 117108257235077)) (lf 105015777091751) (lf 16846119067) (lf 9445881521099734106334)) (node (lf 14966595743) (lf 34638576148527) (lf 15772442787) (lf 3326257)) (node (lf 30239321546787) (lf 57729796874309) (lf 7449976939) (lf 139648178307096))) (node (node (node (lf 1433745) (lf 116560715481146) (lf 1433745) (lf 1433745)) (lf 62126769446929) (lf 119311307415701) (lf 9224480056518695862450)) (node (lf 100615985504407) (lf 101717107875993) (lf 139103322218701) (lf 1157564759124345056)) (node (lf 123705863954589) (lf 140200551866551) (lf 4353927054535982596166) (lf 3244369)) (node (lf 127005875298467) (lf 8560262138234951729288) (lf 132507057823917) (lf 2064540)))) (node (node (node (node (lf 2483101701) (lf 12483657786) (lf 2483101701) (lf 2483101701)) (lf 6789194545579406164104) (lf 14832738501) (lf 140203773452463)) (node (node (lf 1812111379) (lf 15033983072) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 53332287332377) (lf 2056315)) (node (lf 7969714099905612644488) (lf 16980074677) (lf 17114587295) (lf 3260687)) (node (lf 15235080355) (lf 1859779) (lf 62129454243913) (lf 12214919222))) (node (node (node (lf 1630343) (lf 13087703092) (lf 1630343) (lf 1630343)) (lf 15906218149) (lf 132505178579145) (lf 9445818464106941382832)) (node (node (lf 10182836929063844724740) (lf 15302516836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 3557179412) (lf 119311307448473) (lf 17249050861)) (node (lf 10537312397) (lf 1135012671697289372) (lf 1859683) (lf 3178789)) (node (lf 95119098552453) (lf 125908377182341) (lf 128108608659657) (lf 98966247473176))) (node (node (node (lf 110511187435657) (lf 13893025846) (lf 110511187435657) (lf 110511187435657)) (lf 11745452199) (lf 14698569875) (lf 2007251)) (node (node (lf 117110136348821) (lf 139653010145376) (lf 117110136348821) (lf 117110136348821)) (lf 105015642742935) (lf 53332555767885) (lf 9445881518900173848766)) (node (lf 12819095703) (lf 69823216672815) (lf 486445941139456036) (lf 3227973)) (node (lf 30239724199971) (lf 3837283095438648967176) (lf 16040943843) (lf 12215091254))) (node (node (node (lf 927837191354318982) (lf 16912957498) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 9003002018649834406036) (lf 16443547861)) (node (lf 12282159251) (lf 864792845495992488) (lf 121510330736797) (lf 3187075)) (node (lf 88521223381137) (lf 140200551833759) (lf 131407277777095) (lf 3277151)) (node (lf 8486322024707295297670) (lf 1695949) (lf 139104127590605) (lf 100066832859176))))) (node (node (node (node (node (lf 1106053) (lf 11274936360) (lf 1106053) (lf 1106053)) (lf 468396903785332744) (lf 1925327) (lf 69826572574823)) (node (node (lf 3288604689) (lf 13893107776) (lf 3288604689) (lf 3288604689)) (lf 132503030833321) (lf 14967054487) (lf 974951)) (node (lf 13745439023113) (lf 549473243359494186) (lf 69825498701915) (lf 3285391)) (node (lf 123705863905425) (lf 4362584112) (lf 9076870068535266394278) (lf 3244397))) (node (node (node (lf 10000343173) (lf 1695916) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 778319) (lf 508967238281003088)) (node (node (lf 10403111059) (lf 13422420040) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 53332287234073) (lf 8255135803)) (node (lf 1269787) (lf 12953493661) (lf 436900847076180000) (lf 3227925)) (node (lf 29139809902597) (lf 55531042021381) (lf 7584161893) (lf 1105999))) (node (node (node (lf 40134926016521) (lf 123157382692916) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 132505178546321) (lf 974899)) (node (node (lf 99516339626131) (lf 17046683727) (lf 99516339626131) (lf 99516339626131)) (lf 9002839869819446395028) (lf 6376087579) (lf 572024230805094462)) (node (lf 4228128799) (lf 35738356244511) (lf 6913024035) (lf 3211559)) (node (lf 125906229502117) (lf 179225630408775) (lf 132506789388489) (lf 109961363914776))) (node (node (node (lf 95118293049477) (lf 16912924726) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 414379549934632980) (lf 2023603)) (node (node (lf 30238247673875) (lf 131956831289446) (lf 30238247673875) (lf 30238247673875)) (lf 9076626847213796245654) (lf 123709890977949) (lf 141304358904033)) (node (lf 53330676293663) (lf 106115691372719) (lf 9003074085041039229092) (lf 3342663)) (node (lf 10847144912193109418018) (lf 110514274869385) (lf 132507057873125) (lf 1278031)))) (node (node (node (node (lf 1204359) (lf 125355600674856) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 7315529805) (lf 110621361574202983892762670)) (node (node (lf 11879456905) (lf 126456722931776) (lf 11879456905) (lf 11879456905)) (lf 132503030800529) (lf 1108007568621060246) (lf 7986798647)) (node (lf 396334361072549896) (lf 12819325107) (lf 15101321435) (lf 3178761)) (node (lf 8265006124671624773776) (lf 4362469408) (lf 9076870067985174806694) (lf 3187075))) (node (node (node (lf 11074183301) (lf 15436447846) (lf 11074183301) (lf 11074183301)) (lf 129204227498147) (lf 1827023) (lf 508966138500743216)) (node (node (lf 29138736029715) (lf 131954818023496) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 14564368585) (lf 16980598971)) (node (lf 120407194820755) (lf 16980123805) (lf 141302345474209) (lf 3326231)) (node (lf 10773348927598900822020) (lf 125907840344261) (lf 7047258153) (lf 15301927012))) (node (node (node (lf 9740205152083120300036) (lf 16912908340) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 4228243495) (lf 6107603027) (lf 811091)) (node (node (lf 99516339658901) (lf 131955623329876) (lf 99516339658901) (lf 99516339658901)) (lf 531458844581576726) (lf 16846151899) (lf 141304358985951)) (node (lf 6375858207) (lf 69823350956087) (lf 15369789603) (lf 3178801)) (node (lf 8412526040113556504708) (lf 1646665) (lf 1080992019110461640) (lf 125354526933016))) (node (node (node (lf 385055) (lf 109963645616186) (lf 385055) (lf 385055)) (lf 35737416572945) (lf 119311307530389) (lf 1859795)) (node (node (lf 87421443301523) (lf 139654083887216) (lf 87421443301523) (lf 87421443301523)) (lf 101717107974297) (lf 123709890928845) (lf 141304224686273)) (node (lf 53330676293649) (lf 140200686117023) (lf 9003074085041038983332) (lf 3260747)) (node (lf 127005338443943) (lf 128106595131529) (lf 139104127639725) (lf 15302099044)))) (node (node (node (node (lf 873787397950718084) (lf 139649252048936) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335497) (lf 14027432133) (lf 140203907735727)) (node (node (lf 14027202705) (lf 13423370312) (lf 14027202705) (lf 14027202705)) (lf 3691421747) (lf 1777753) (lf 2023655)) (node (lf 101715094446217) (lf 16980123835) (lf 140202833862815) (lf 3162383)) (node (lf 11208532131) (lf 1614019) (lf 57731273498697) (lf 11275395112))) (node (node (node (lf 1122439) (lf 100067638165556) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 62128917192777) (lf 9445818464107210014896)) (node (node (lf 46730922074117) (lf 14228774996) (lf 46730922074117) (lf 46730922074117)) (lf 12550824083) (lf 14564270233) (lf 16846250171)) (node (lf 10805813397) (lf 16979959965) (lf 9445746397716005126304) (lf 3211553)) (node (lf 125905692565667) (lf 125907571875973) (lf 62129453998121) (lf 10470227992))) (node (node (node (lf 110511187370117) (lf 13087719478) (lf 110511187370117) (lf 110511187370117)) (lf 11879702695) (lf 14295916691) (lf 2023669)) (node (node (lf 117110136316053) (lf 126458870415456) (lf 117110136316053) (lf 117110136316053)) (lf 105015777091735) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (lf 10671579287) (lf 69823216705591) (lf 1876069) (lf 3277119)) (node (lf 30239724216359) (lf 44535120437257) (lf 7449960547) (lf 11275567144))) (node (node (node (lf 1302663) (lf 123157785346106) (lf 1302663) (lf 1302663)) (lf 11216124826914795094032) (lf 121510330671253) (lf 16980549861)) (node (lf 10671562903) (lf 106115288703129) (lf 123709890863261) (lf 1157564759124213952)) (node (lf 106113677910169) (lf 140200551866543) (lf 4353927054535982596134) (lf 3195229)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 139104396091597) (lf 17046929534)))) (node (node (node (node (lf 4630585349) (lf 12886310976) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 5570207763) (lf 15302418532) (lf 5570207763) (lf 5570207763)) (lf 3959873587) (lf 5973385289) (lf 8523833451)) (node (lf 7969822190145161576596) (lf 12550774941) (lf 9371954918371161129118) (lf 3293455)) (node (lf 8338730055520019054755) (lf 1613893) (lf 62129454243881) (lf 12483354682))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 114912724066449) (lf 9445818463007429755056)) (node (node (lf 10182981044251920580612) (lf 16107044943) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 29140413874196) (lf 123709622395033) (lf 9445872513900345131228)) (node (lf 8117288054694580748428) (lf 1135009372759752860) (lf 6913040483) (lf 3195173)) (node (lf 125905692598437) (lf 7822338331541218279556) (lf 128108608659625) (lf 100065759117336))) (node (node (node (lf 110512261243017) (lf 116560447045686) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 1744981) (lf 2007219)) (node (node (lf 117110136283269) (lf 126459138850916) (lf 117110136283269) (lf 117110136283269)) (lf 135802505322663) (lf 1567305453124927564) (lf 9408965512754617893054)) (node (lf 14966579351) (lf 69823216672799) (lf 468429893160960036) (lf 3342661)) (node (lf 56628540137507) (lf 3837319124235667931144) (lf 16040943787) (lf 12483526714))) (node (node (node (lf 1187857) (lf 139650460008506) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 9002984002601856041108) (lf 16443547829)) (node (lf 12282224791) (lf 833265998702641304) (lf 139103053717661) (lf 3195139)) (node (lf 123705863938201) (lf 7084410014100092207262) (lf 131407277777063) (lf 3318163)) (node (lf 1384489) (lf 1679555) (lf 139104127590573) (lf 102265856147496))))))
set_option maxRecDepth 524288 in
private def p2479641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c07c897494f7184c36b4a798f7206a43e74a778532295253ac0b9021529ce0d488e094e317d42b44a6f889e1952536c0b912011186230846494d714142924a698dbe18143134a6780e21c5c3c78734892717d40df8568891b123433284928e7f1e4439f4a658d2e0f2c2494a6381ca047a38ec7890e3927d634289f494c3126c25187cc94bf06a44164a5d852e245252dc2970599296605c87b687870e5c1e14a578172119a52ac0b90579264634985130966264436c4a538796122a528c2970575293e0d482be949b21ac525c81f063e1f82230c64f08c2157a4bcc2e505c603d44bc4a49805e038a475c68511d5291e339848e948b0d0407282e886cf0da41b3807c94871e5c2dc87a4927f0a2c49f4a4186f60df403e46dd81f2048a36dc6dd0cc21b6a2b7c64b08c915a62b7865b0ad128fe21b862e938b01644e24a3d8c8e0af251dc54b14591e7e3cf807c94730394282848e946f152c2a6861e946b19dc0e28566946708b40cf49b18cae196c4d84a318f1e1bec002475d8f1a1d72517c24505991c4e3c68712945b1a4430a858494571a442a9867492830bc44a04a298922124c22c851e944f21fc19088349423284415e4a258cf213fc3b8c45309010fee3b883fa94470a5c168421785ca085c17544d789d2135a510c43907c1250e17382e504c2250a50fc6570cba0fae24783eb09292876195883494371fdc1988834890702e4088447b88f619742414a19874211a250bc05f07e928563258466942703a407389049423194c2334a0f83522392506c4a713f11c6638c8070941714fc2ba4a098902281e05682bc940719ac32c8a02940b06a44814a038a76105c23c4a0183b60a7c1a18689059927fe1a182cc93fb07c417149fb8b76159a4fcc4370a5527de07e82e693eb1a24434476d8eda0fea4f9c66b0cc227c607c849093df12740b6810a8933157c327846888d712641d0846a93db03e417249eb86820b8a250c4a113d3012408848eb8d0e23aa4f2c0f905ea0b924f0c9e513c1279e0d082be93cb1aa44ed49e3817211a24f0c6a90fed277e05c82be93bb1fdc4edc33710692766089821c93af173431f49d583d20b8a3b7c3b90ad91c1e1fd87070edd274e0e9857893a30124255810c91ff19dc334854d11fe1afa4e7c3b70ad5273611981c50446159c2b5841f00560efa319c1790c65272e2db843707c1272607c82e6938f152c34b83cb0b7a162a48ac68f122926fe27489be83a302e416141cd839a002c0e84757830a0a2c17d839486c301c41b0871d0f121d5a4e2c1c50445270e0aa809300f91c8e00280bf0df61e3c39149c1877211e24dfc455090126f62a583b30b7a15aa1b2c7e50b661fca119c67d038a0ef42b541ef8cee1aa42a586190bd6161c36b85e10ace07ac0f78365037e08ca4ddc50f1373116424549b781ea01f24dac16307110a06140807c9367179c2a68564936307c42c549af81aa11fa4acc61503e2161a3b4c6a912b11bf637e876907f526b607c83cb092126ae29f855c9353020c040838c8baf17542eb855a82b7056c268851e934f0f7c04283d88d9b0af432984688d971b3432086ca934b1a8c18349a38c8e193436449a18d1a0d5c167499f876615924cec69b05c90de63fa83330fb10dde1bb837900f9266e19b881e93331b8c4cbc5130d261b624cac3571129264e0d8821c932319ac247498f81a2263627f867908a611f24c5c31f1065262614c82c0930f0dd4172498583da0dc41704983866a20524c0c4f902fe25fe22184bf0a7525f61b6836f00f925ee1128197044d25e60f6807c92ef0a1c0df822692eb12fc0bf812292e706d4111497188a61a4c248496f865a1fe24b6c5ff0acd25ae34383cb102125a619987f892cf17c42b34965850e17e431f4963883e107435f496183e2088a4afc7d312bb0ccc3dd495b8d521afa4acc6150dad1d963c4876492af1ad4188495587961a5c24849538b061b7a4a8c67d076615aa4a7c1e905620b9a4a6c36b0d2a1b5a4a5c53f0b2a157a4a4c017072e0e641fa494183da25041b389478cce0ba24a2c2591287054c03e494186ce0b8249fc27f00f924f61138225032e073a49dc45508f924c633e866f0a9e24c423f49398d26123a398c7910e6124de49b8283050e224249bc81f051a20c249ac4bd018a048244dc89b002d24ce22183f69263031400b492f88ae02aa47dc8970f4a23ea436c86d0f3e005a496c8490b8e2132495c805115a1724457476b80e20fec38c87910ed524a61cf847e88db19bc236856a924f13cc23e492589e211f2491c4530921055e2a585bf0b0d029e0ab80a70201248628286c4923f076c2bb491d88a6122a319c18700f918c613386330c6208140d08566923701c402787170f1e1c3a48cc68f0aee194416847218ece1c36038870d0e4107f60cc81fc922f0a1c411417b82f6062c03e491583b60b32489c5f5038e159a47bc68f11ed24462fa8566921f06a415d490d85320af2485c16d071124264118907866e1f9222ec45d0ce9241600280710dfe1e4438c4703800a1c06381870092070a6415d4901852e0af247fc4e509ea103247ec00507f61c043c6876c830301c413b87170f1e1d3a0bac18102ea01f247dc1b30382005a47cc5c303e20892205c40b002d23de0ed85770ca20b3247ac1e10c1215da479c3b308f1) (ReplayFast.packedGroup 6 0x221c2fb889095572aac460c5f90c062302554c5f10bfa23064608015001a004c00b48bd91c222f42fb8015001a2aa2574cb050bf22ba2582c8310be220b2581caeb15ad2b3e0b6838e86bf09c440f4041960601021aec35f06ba1c62020c04110e221aa545c5e30bfe21e40d48a8a90e30cb440e44a18296042a020c7c1094621c45828b09107202e45788b0710f61bb443b816d022212840208b0b06a20d4c51b87c5057e068c0d48ace961704440208af1071a09a410182bf0f8a268c5698708960f128c05c8af110e209c452a81d1070e0a6c14e81a7160d2c26199881c960f1c0c51b4af1808a2bc2582c7c110fe1b8c370887715c621ea581caf315f92c063e18aff865a1eea57ec7bb066e1eda57dc34915f309c41c344df8822137a57bc205003a082257ac4db0a4d2bce5758ad895e305a40884aef8dc61b8446c4aed884610a43164aeb86660cd43ec4ae98bfe23823bcc39b073a19d2383c423084e14a2208c467082211a226fc7070ef2137a568cad10e3a1df42854ae786522b9619a87e095c705b4570c271071d2b7e0b2834707112b761348345070d2b6e56d88950dc2224256dc6e50dde23ba56cca7715af1f6c56ac33710312b4e0b2814d02152b4622784c508cd2b3e38b87190eb61bfc228846708d210441d54acd828e05243644acb8852109c362435b8d4614241ad4ac9865e1f6a562c6a306b2182c363480990122b12563c3490d912b16006801500261dda55cc34915712b0e303868b0d892b06219852886b70d6c3644a03875e16f42b241d7801a075a443c887140523ce00688f2957b2af42484abf8a1203b251bc35106a61c22421c843146d21760b687ec8f2b217400a800d00261e5255ec0ff0a3e122a55dc26103f52ae63518a92956f0ccc4154ab5873e157a47ec0b3017623f2559c3a10abd0fee26d84dd07f52a4e3458a92893316c41d0849895630c9c3fa4aaf8a0e14243b5416b808a05ac0884aad809216dc1054aab904e20c42fb8957801a255a554c0130f052a7e2288466946f0054009800d0f1d280e00a8013001a1e42263c4c702511d36246848f007a116422d8015073508ae002874d0455255e00980150ec523ce00a80130f111e9602484a71395075e00a87a483ab075c0ea48a58a0a1b620eac1d51425228e21287210791107e2b58567083e0efa450c68d0599227e34886190b0922764038904822f088408b821e913722e44824899885a2412116c2af045a06c40f4819f0cc60b9c17180f506e201f402d8285043903be06280f101de046c4c2805b00f9225e3ea84a911b9220644087cd095622aa440c4a9094a1f1a42bc48d091e1a5c1e6483d8a9a19d2410c2af06ea255a401c2b7056a10223f1c67d11e51f1614d829d0e051ec62a186548f5f19f42b640ef856e115c077812d01551eae32c866b08fd1ea63eb81a90fdd1e9e14b82ce8b131624331858c8f4b004c3c647a3872e12020f7c5bf03dd1e6e25289f8802f1ec400b47998f5a20823cbc7b310051e4e3c987c48f2b1e743f147918f421e423c7c79b0f1d1e363d5889a8f131e543c647838f5e1e223bfc7b50f051dde3cb877e8ec71e643bb47598f4a1d8a26bc6ad09ad10363d4840c885b1e9c3ac4399807a0e620fec03b03f90f3621683cc879310941e443c7884a0f1a206c7a30819005600a840c801b003420640138026103200bc8a1002d208644e80169007228c00b47c58f8a005a3f1c857002d1e4644080168f1f20f400b478d8fc6005a3c4c89f002d1e0e45280168eff200c00b47779042005a3b1c897002d1d6644c80168813102400b43998732005a1cdc39b002d0ffe1ff8016872f0e5c00b439d873a005a385c7590e151d563ac87548e5f1d6439747158eb21c52038c77f00e100163bf80048e0b1e2438247438f121d0a3a4c78d0e911d063c687408e571e3439547278f1a1c9a392c78d0ec51bfe3c886fe8e3f1e443bb471b8f221c9238bc78f0e2d15263c1854880e31c7c03847178e2e01c2384c71b00e1001638480048e0b1c14002470b8e1600124bcc2f512f1273600689cc83df1a440f74931873a24c2241c4a30905270e2778a0291ff0e7447f48f58d1e23d226bc45509ad26ae2ca89aa930b0abc4c249a1853e26824bbc5c912ed183e214860e8a1b109c286450b884e142a21dc4230875244e33f8912886310c451b49bf86ea2a7a4dec67d137910be21789c2889319e44df43bf872e0efa032c03700c9018601b806080c700dc031442b88561122225c42b0895040601c810083fb09740fe41fb807607ea0fcc03b03f1147e217851e87830e5c1e0461f8862187a1e6c3990799056e217815a814f00e40534aa786d61ba41ca4aa58c0e2a8e29f857695431a5c1e58584942f0f2c50b471d8e3a01c254fc6950d6a1b7a54ec29d0536069c3814a9b817228f254cc0890c592a5e33186570ad91bfe37f8004952b014410e4a938c0e1b1a548c1db040d2a3e2d785b511c125160498944951b153c0cf455d8ca2157239ec0fd05c91bee00281ad0df61e3c39e495392a60baa545c55d1513194415f4a87921a21aa144c28904fa01f2542c0b312092a0e117819e8e0304a400287010e651d4e28286c88e771d4c3c4873a95031a6c07f82e48997132c26486d894ff00e401d87b50d2a0baa53ec0f909191e7e439879e92eb)) (q (ReplayFast.packedGroup 6 0xe72116c011045926b634d89ac924b114c4924ad1807600f42c44abd884e2b42077c2f501dd2abe2138aae873b19bc1ce49cd8d362af2116c2f50459250e5f28942938b27144e649ad896e26b2479c5bf11e507be37281ee952b0a1454a42238cce088a5eec5cb17b9249633c89248d1b1ba43464b9d8d262e724f8c69b13e127ee2a589fa92cf19dc4b34a038a96280a4a3c69b128d2e8634d8bf48c23170430840dd8be22e82063c0dd018d23062f788c0955317ac554489f8aa2227a4abc82712ad2f1e01d8bc6879b00f41e6425f8cc2198c12f82650bc130261c3838f068a05bc3844b53897e2d4a603c19903f52ace2cf82710409165e29f85971565301632b8663083d300e06981c1058d3006046806480c302440304bff876611fa1d1c3a30356157a5fec161099a147a5fdc6630cae159a5fcc363055e0b8a54ac1bd152927162e589c496d3036c51249f78b7e2da2111c67305b61252031c9f700c6088a1cec47908fa00c4050839c97ef19cc2454bf588b603f424a4439887205bc2954bf388720f8a0aec2e702ba0b8a5f8c16109292fbe35a83750dad2fb64cd87e097d7115c5f48673058d2fa60d981c107352f9e23f847d083a0f025f2c03900760b9a5f1c21f00520892028c28500a22f860de822693ab0ac44ea4bdf83e20b9a5eec05917b70714113444b8836112a5ecc3350fb92f5e1e583f48d1b0db430b86d686bb1a341ae87190a121b225eac68b15492f4e02f822697a305bc1c28307032a090c48244a782da129a5e7c0d1097a11ea021c0b500860442492c4ad12492f3628886b30db12f2e15881f505cd2f2608f802702452f1e2c083cc978b002c0fd4bc385620e62544c5b1151127de10f808f0445251e15989f691e7152c0e281b50732162a2d4c5a90c591fa63f488f285c3251c170458d8d2e17141e5858c894f012425381109783097c130819e963f1acc3498b1e8edb004c00680e085d315043b6428b85f60a2c13f836700fa03d41744bbf81f21a6c2588922977b02b41604bbb8d222eea4dbc699136d0ea6518875b07512eee30e836d0dad258617a8960968f0f2c5a34bb981060d825dbc2f501ea048a0a8c12502a204825dac7490e112ece1d0849f0d992ec612482450aed2ebe24f8468975b0b9c339893897570f241ee47698dc21a443b44ba98ca2243a4b2c6ed12c92e9e15d86510abd2e960d28702974706a413b4ba18b76152c33b85648c2318442a88aa0973f18442a88586875b007c1d64a3b8b7628ea5a6c3cb16992e7628986e70da9267e33e899e9737185434886d502c21b5a5ccc1a10ad52e5e05880b70dfd0b2e165810e972b0d3c3468a5a84030a5c10083869727199423f4201859a080415d4b9184de05bc1c74b8f82c6046a5c6c7190e121bfc3e280af057915762ae82ba95130e845444a9d85862a7415e4a45871229140874b8b804e00bc1114b819702207251cc4d9015a28e25c4c48f05ce09840b08380970f164c345860714152a962c98aa4970b008c3914b838cde198c4f84b81836e07244364b7f85621a640fa82ea82bf10dc29441018922122c0af80a102012a062468491145219cc0b08a8096df2dbc2b24b778d3e2dda5bec7670e4a1c3451b860b0d952dee0d4887896f3114c23c4b778d421daa5bac0e509192dce06a847f005604825b8c3b5135d096e31f863504b6187a47ec4db09ba23f25b7c033077d2db621b85b70c592a2605c8a8896d706dc0e4840a96d3152c2c54b6781ca141442b4b658ce611f24b3c5c912cd2d8e25e847e96c30d345afc16707112d7616882cd0e0a052c39680ea96b71bfc3b083c696b306ac15f4b558d1a2d52140c28f05012d5e351887c96ab0a5c1a782ce9663069c5984a8983522a240d4855e9473042c51c85268e431c841e34b5388860fe25a8c0310781066e0cd81f8936f0bcc1b382e305ca07dc4db4b4f854e0bbc1734b4d8d3603e44914b4b85620acc1cb4b498cfa0ecc5a2856a968f144c48e4b458cb619bc23f4b4383b608225a0c34f0d1a1b22131c26303f1244e2a78912967f03f422d8954922b0a7c1ab8914967b1144234414d87920f820a1c145029a149a06cc34702860e22063c0d9018e1e323d8c2a50f612cee128824904092ce60d782068287050c1844b378c261ac436a476d8eda150c38142cb8596082259ac26906a20e1a599c6990aa607d42c34b318e322cbe0d186fe965b09bc595c169071d0cc63f6833110552ca625588a8864b0c9c19287d8964f108c2138524964b152c2de856692d31fac1988828808301044b487fe96470dac4cb4b2186820e2258fc4590ce925a640587b9102a29dc4b487fa963b0d241c44b1b84ea0e3a13cc74f04f12c660b487089623153c2b6404180821f4c4688b1110f92c5e0b2838895632ac44274b159562224a589c67f11c52c4653b8b0f909e2c363fa8b0b866220ca584c20b03260822583c1e704112bce4628015001a004c3cb4041808222de41483370fd521ce199882883af22dc0eb404195fa010457988730cd2196435d84a3161220e405c82bd03a2194c0d081a913c621e41cf856c90e721cc43d8a8b10f22c2441c81a903a12a2e33b85f10d7d21ce43984a30b6a2c2441c80b910e20af40e8886b0ca606840d48ae313c621e440e8877073e19dc54588ff0ad922f655488bc960b) (q (ReplayFast.packedGroup 6 0x18211dc68711d205b411d867d0d12117c341854b08a6205c40886750d6230ea40bc45302da12a433e86890d06237c40b8675163e1ac451e80ad09020ef41dc8013002a1d6246fc6870c8e16e4024838f057a09bc13480ad09020e24087839f0296228c1ef48178cfa21643f282b105661d641de80db090120462ab886705620acc1c7879704e220cc1de81c915d21eba21ec2af0ce908ee34388e90aae16f42a5899f071e09c457440438f4a040c354843d04762004406880502da1a1c440881111be203c02188171025010e0b6804302be05b4323838f057a0e2415d8c3304da02bc0a781a51139237e22986890ffa1a1c40886790c8e1a0c2a5867505620acc3bb83bd01ba204c3cd84d9141108ee15c8647047623bc34388df057523be11d87a50d521a1c44788d715c6239c37088d5151508ee11d88978fda0c3e19b882a84771e9421e823b0cf21aa43428683061e2234441889715b6224430a86d50a3223bc4ad84ff0fc123be44885e91609225e0d48aad06be221e19b87e0861f05b4187881796421da2187c16d0572190c547830f094e02b457088e114e61fcc622855e861f2a3c32188ad0352293c2af87e5015a311211dc6890cf21aa4341854b04762184229867505620acc3cc83bd16d21fb211dc54b0d1219e4354868304762154229867505620acc3c883bd16d21f8211dc54b0cf21aa415c868308a619d440b86e10b7617c43b486151516159c187863709fe08ec19c48178d122b8c4578865094e0ac415980ad002e1fcc1de8a24901316e42da88ae8edb1b84545443d8f4a040c15c8683110e2004406868712d612a40b6881108a612bc248848b01ca14643b6880f102e16442d3889f1026202437086150bee10f431a48878cf20ae422984af0d0e221c44788d70952225c46f8bbd11ab13fc3f8489782da12bc22986790d060ecc6218a3908fd221e34487a5095e114c33c810305721a0c1e58955123a039428c876d112e221c47788d503522ef427f87ec910f19e43548683111a21540d48bbd09f6221c30c85510b1e0b6c33a48ef895205b440b48978b2216bc54788630ed2185416e8588902f114c33c8643021602b44c6847f0fde1ea455a476d879612bc22986790766310c2de847f09f613fc44f876c8f4b040c15c83010d0a191c40b88970d0a1e944788685095a114c47589f50f6a1a0c33c84f1124a2de45a880ad13c22d2c33a8c410a96283a44bca5511a51e963428895118e040c32388dd112e05b43d288ef116601240878043071e0aec596838904d2068c0a58b8c91df1a1447584af11a602e44788a4f11ca19dc2de854b17311e96342889511ba05b4081889711d627d434189cd116616e402484a7021e120c05680e511a61fdc540898d078a1bdc3d283e1071e2914477843304ce16042c1863c939b1a1444a88dd02da040c44b88eb13ea1a0c1e58a8101ca273453a88d2939b1a1447583cb13ea1a0c229891d139a13243f188e503522ef433c88f098db00e401e849098d7290436c86d70a3a185c03e4c69902a22c44718a8911a1319e54d888898cb00e401d82e098c7191c4874c61919213e43f54c5f971a053c0af4c5d89b204fa62dc54b037e15aa62cc247171907e60cb81f898af18542c34c55865a206a629c8b711a131463588af2989f0cdc4714c4d94be1fe2625c52b098a1432624c64714aa2342488c1bf0a96244249fc45318850ff61fe893e8b3f0ff42cf428b87fa0a2a3b6c3fd0ed92a061fe8a80936f0ff44db428187fa0a02006c3fd0019004e1fe801281df0ff4077422d87fa08b23a6c3fd0e9900561fe801486cf0ff41b3494587fa2512520c3fd14810dde1fe837692fb0ff44be497987fa25e2144c3fd0511250e1fe894294530ff451448ff87fa23fa319c3fd0c6505ee1fe817a80fb0ff403e417587fa05d25ebc54b0bea267a1d8c05907622f5a623c15b091d10fe02983b1087e0fe24f7c39f08f500ae05c89ee804f06f4110802b004e11ea4d8c5c5079626c2031c5bf00c531161cf8a2496a311e4018847c91e711e423e896316a1018e2a588f3138a018a267c4cf0ce92ef63238bbd08f9310e25787e2949f191c5274c418c8e0afa574cae9106617d44764c3f807a252261ec3b308f530ee46887f509fa13ac5794c3989fe13a427d87e8986f0abc1734b998c8a191c05c89e3057e0e7c5cc4c358742278a595c2751655279634d82af13c930ce0b78b1a920b064c4824bb5976a079a618c0b3057930be0dc81cb13db115c1cd4199833207e2462c66b0929209e07882e6880f19242bb44058d3627b21fec8c5104e101420383fd066e1fa2616c16f0e1930ae04d82d081cf0a8c07382d091430a7c45048df91be06a44254c298ca2190c1664c2787923092519c1eb146529ce4098a7310991dbe27985328b5706dc300876e8b3f17b430080148b27164c2d588df0b3e23822d5c5990b56239a2c9c80f1026164c40843b5876a036c23f4c25808e2882450c3571141308e3a381e6984318f420d8636983f0f3424a4b3b83422cea60ec6690db129ee3588a7a9837179c2b34c198bd21e5260bc8e5069e218a60ac1a703461c0a609c7150ecd304617982e4981f144c25a853494cf299c0b84a33856a154c0d88a32981b0a5c34781db05a1302e2d3862c97eb0bec02d811a81df003c077439d8cb6) (ReplayFast.packedGroup 6 0x12b42298c6d0a2612b448e8453051e07c442b80fd01fe009c36f837b14820b5c0ba8285152a1dbc1cc80911325009e279861d0afa01f40ba82850ede009c048839903620882031c0631892191c52a8063116d02a619187ea80c7036c031868703361fc2031c0db076a010c08182b90d061a24054886103e20a3c178894700c605ec46d40a98d12036c0548c5510cd02a63418043076a036c34480a9095215c408182b90c8e07c41b5828f05e20b844ea894705c600e407f866d07fa1ba4501817b0f2e22c447188ed003210dc15e80af057606840d2821d0e1600fc3b3814c82f70bc40f8836b05c200e407f83fd05c619b432f89d5051e114c372832f065a05ec36c8395031a1464243808d11e6087427d800d039d07be33881f10b162f8c1b640a988a616fc2a5867d04660e74433879d0dca1aa419781ef12d619d43ca851909ae200c054439d83e20dac17889ef05c502a636c815901510a3e0f88453095e26c459f83cb0b8a1634636848b0b16227c28c86d10ce2154c3bc83b10019036e3448687076a010c15c8683073a223c42a889308a607c435486790b12036c44885c30c2a2e7c5688b33051d036e1ce868300861a1c447868910aa114c1da88930d5219e42c4888d111612a432385a7057a02b405a80af0fc213fc4c682bb090212bc0d2839f11061c2c21b876701b516262df854b046627bc33a439d8d0e0ed41ce858911d219e4370865b12b617e4417465b8d0e23522c4c3b50d12162443088670ed20d04485458980860ed422985c30c2a2b4415c868303e22ccc5cf85870b12196c334854b051e236c0b68a3d015a277c1c4847d0682121436f428f8dc231ac36a828f0a3218f431b8c21012217e400681cf0441122624489be873b1a1c1ce891b91d222b641783370fe10e761ce8897912e236a3b8c4fb13990e76344839d10ce143640d83370fb90e760b684a9076a191c507839d057a0e3c05680b5015e0e2415d87710cf214323b8c24702da1c1c47688e3116209d40d28c5e8a1b12a40b6850d09b213fc29587f3086e1f92286ca03008607fc3428771073e1434312c7f3066e20c2286c24702da12a4383868904ea18940a7871d0efa1cb428680ed098a043c4fc891a8c4b190c0af8529115a18942ad4a03940623842d688ae873b010c0f884530d0612bc1e585c518da25542c5889f0aa6277c1ce4a0f808607c41da86830b7e152c33e82330b0e27bc30c8a3d163e02b44cf89df0ee128261ba82af05d5280e2d985a7115927be0f8836d13ed277e22f8c391875270e1cf844892df07b403e48df933e15aa40bc5191741018e33e8062876b1a14478836f8d0a27721b6c2b31785036e1e483d88087036c021896f102905ee35883b48263271c22281f700f9036e06d80430d0604c440b86eb0d0e1a241b6886711d21ecc1b58513132e2f3436d866b0d621874579817b06de237c634436f895a270a1b6c6890dd6040c15c86a90a2604dc4cb836b06de0db4431885f0f3a2a240bd807d10b211142598538902f010c06d81310d0a191c47888e50352205c4ef88d2902f13c433c8453095a2ef2098c1030572191c40b8a5513dd02a6054813093df27bc32c866b0d521ac435988d115e6267c25684ef08f127be375868913de2c8c43349ef8dd61a2409b899706d6217a4e6c013001a00543cc40db9536036a276c4ed12ad24963d482ba81b7249406d89cd0d521fd24e6c92501b61aa4021832b1065036e06d87eb00860cbc46843f3938e00ec1e585bd0a96116422d839b03ae0edc501841b0ad600a41f9499f877a0ee42068013002a0e5a0cdc32b105d036e06d819b10211ba637486151299261e32382ba8337010c1978c630fdd036e492804301b61fd40cd804292d719f427d85fd12b5066e372867d0d121a1c0cd84fb09d21fc43f487dd076b18644a6419b92b617fc3ec40db8cfa1a2434381030d060cbc46d886711d20dac2a583b508a619d4458819b05660ac44768797086e0ef406d848109b230ec30c86df095229aa492c043102f1a143d2ca1d0fed1a362a7867483371a34374854b0c2a16ec33a8587129a066a1efc6151739010e1ef80431536202a021c3df00861e9415c8103026e20521efc68700861e9434183df092e128c2558817111e22245a3888287bf010c3d2881707bd23be157898687bf319c2898687111e1a0c22984ad123a24e41e283cb01ca220c02485b913a202b43f084f313de0f7a09bc6e3026d237e2598a52902f2a6c40b48d7921e232a40bc8170d121a1c02187a502060ae4341889b11be235c46888e911da238c22984ad0c2a06a45ce86590d6230ec5de48d78d0e040c15c86830d52144c36a88d7026f19e409b48df9136144c46f88d110ce23a44768453095a152c2dd861512721b6c16e858691bf144c35486770daa04dc46bc8cd0c2a233a09bc51308a612b4278892512722d4429a80a1026e038244dc6e30dce23b240bc6890d0e191c13885b515da2be41c782bd165a0aec0a38109034608ee104824f1769010e021864714aa314a021c043102a08ec02188118c8e243c47145c18b8228b211dc6890d0e010c3d286410c8e1a0c33e823b1116235c430854b08a610f443b82bd016a02bc06c8b2d15ba0aec0d1889a84771e9411d8892887b1ad421e43b588a619f41d985bd095e0f2c1fa83f1076a)))) (q (q (ReplayFast.packedGroup 6 0x121449483d880a704c4029858390660cac3fa43e189620f82098c1310b06014c3448c548b070ed402986e50d522eec323868306d603e41798c65123a25b4503811a8263014c0138afe812f003400a88f280a70ed40138053012e12d43e187d30d521b8c1ef89970fa20d0457c4097812e04c4449436f90d60c7c40f413197da025e02981ff012e160c09884b1096e0dba2c1c0970d12219c04b88db00a6025c2c184b1096e23441da86470b820af405d80b30576068c46188ed0dfe305430a8a3b100612144df887c8b831a2434282710b6a2b840b3816f15f22bb445889f705ae094c1b04583812e0fce01387d2812f025c408413183fe009c098409787e619dc2a58557076a014c24b86470d06018c25884b70b060aec0d080970c49121e19b87f2812f191c15d81a3034e068415e86770d0e009c5708af9028e17040598097105622ac24385ff0ec21cdc2b683c902e20e7c4d3409784e22bb433b8c330da610dc16b876f012d1b4e51886ff0e1e1c64026824f0411170633b88c9105222a461985ff086e0b5c04bc56d04a60e7c45183d880c7009c57e4053876a1a24341805300c6170442a851301f224e433588091126144c0bd8619012d170603180530d12191c2e0888f076a144c0ff82b901f224e4335845307be261c0d48a730da6232a2e0c68900a6170403188d710cd236635886b30029235e34183b50a2603e41f08939091a19cc335803d07be254c1a08375148201fc46b8af9117e27d443d48d795f2233a404c61d06f61b7a2e0c06300a60ed434486830d521b8c28986d50c32187404b803901f218cc60784e509ea1e5204bc5130dc624e42468459007a18cc60784f5001a1d32031c09700c6318c446423b8d52114c5df867908fe0354062839906da28aa031c68911ae219c46b8809012e014c46d80f908be1a2434386470476170403148d7812e20460ff86470576297c19b87a88b8307fc1da82b90c8e0f2c5c182bb0b8229ca244c0cd0911202604b8811012e2024029488f921e218a404c1ff0c8e2494323898f11ad025e04b8893012e2fb23b7c5e30bfe0d7c31740978d12025c43383f38d12143204bc3f300a6025c46d80970c8e0af405d80b30576068c41988c30fea1c0c37f88030d9f0c7c43e443f81f20f2c4d68b3f0b7a271c532889f08b200ec0fb81f50a3a0e6c03e843f0019025e07c83b50d5219dc36786d311b22bbc30a80968da71a24343864704e216d457082bd02c602b408e803f15f2121c5848209049e308a367c67701f2155c34486870c8e08ec15d81a10c4b2ba44fd86248b0707fc4048a430dc21dba11dc2710b6a2b8415e816302ce05bc056811d007e2be45768b09047512260be811c87e7014c1da86890d060fcc42a83e111110fce02983b50d121a1c323858310be234407c88c90d5219dc1f988a90d9e122446746cf894a09c415e838f015a058c0b3816f15f22db408e8253007e228c4e543f3879626b42de89c7113e07d41f9458380a61a2434183b507c2219c3448683076a0f84265c98f0fb9122630a86e1012f17c404b43e188a604dc33e854b01f22efc247836d0cea1ac436786d309962dfc49341378cfa26ba029c1ff004e014c098ca79130d014e01386890f7e07fc15c83010f860ed4341854b0912144c09b80530fa218542dd86e7173a161c36d82dd111d014e2448521004e1a243df86870b6a160c02987c7093e2b8457c8487028e1d8439b83c902e2022402383e080a703fc07e8039079616f44e3813103ee07d41fb807d00a61e4a2c1c027076a122428986890f7e1a0c49c848d0ce60b9c2c1817b0fa504de01387c303fe0ae418087cb004e0ae41da8489026e1f4a244c54b004e1a243df87c9076a1a0c3e6898d0f9629844fc87d10c2a16ec51d8aa1078a1f1c2dc8c2513ea1f0424488ee93eb190432380d915ba27d24fcc0270f921edc4fb87c1063e1eea4fbc6410c8e036456e8c3313eb121c38c498d804e191c15e87b7015a26343e949cd90fe0c7c41a49c585ea07c40e789f706da0b9a4d8c2f503e20b824d7c3bd135d264e45183e092e707c414544cb8cfa11fc23e84cb133d25b61ca86d9011e25ae28e807c92c70ef40e487ae924f03141cc491d830a05dc03e40dd8d66146436a40978a9616ec06e8aa10c6a18dc4b18097085523e633b81bf12d923ce009879291d70d2c46ac26d070d233622d839a916f05f403e488f8cda19ac17286d3091d20be14088f8900719043238add01b21c641378c088edf1aa430a85bb0be231ac368c635012e18da32dc5ff0ad916c65f28a4112f1163e0f489728afb01d40c744878c8e0af415d802101662cba1d8c16717a10e7602e807c86df018c40a42d784e22db20e7c05505ea07c417082e703de2e2c4a2811a833716fc4e2418d80aa2f240908945005e087206dc0c10f21018e32188d111c622c40d483a10b62157a013c647004e1a1c06d802700c623ac34382b9020604dc47440db94aa2332013c647004e036c3448a5510bd05ee35486e30da9036e01389f50572040c0318689026e219a013c0db004e3122021c4a31651009e06d817b031a1964341804300c61fd40138832831b036c0318647057a114c25680ad124e1fd20bdc0db0d0a23c206dc64706de036c52a88b6829b0cdc41440db80c6040c15c8136812318642a8858e804f) (ReplayFast.packedGroup 6 0x7c407c894713620ec43c88007019a015408d8945043a06f440f4115822a1fb408a823b05ea07c407c894713620ec41a087990712033402a8b8e822b08ec08a87db06fa1fda08ac23b022a04c20cdc0cd0f1d04c617a81f103fe1a642b88497020603e425884b7128e26c417383b1108a20fc3c783410336001c00c81cf019a015442485910b86046c1d0884d02c610dc1f1838b010604c208ac23b01f204544d8816716410df6244811486b70bd40f8869900be17144b082250342099c15d8387052a27aa08ac49705ea07c434c857101f212dc4a389b105ce0ec41a08295070e0e2415e826702c605bc05681ef0236170c01f8055002e04543ac423b84761f8411d835b096222221adc23b06b612dc441435b8476222c44a88011076224c24b88850ae216e41be888d0cee0c8c435829906b60af415d881f016602ec0d185ff182a1c2c2a08767184e1c222a0c6a3158a0d6444886c7167627ea11dc23b0a4b211c3f688dd101a2cd445c8103099621dc14c86a306922c7406c8387010e299a265c31f1055126618f887689130d4c5af423b847611843fa448589621faa230c23b08c21f6a235c81907120c841a4883888c308ec224843f08c21fda224c3210fb110fe3fb87d70fce023c3ef423b847610fc224831f096220a2224c44911e21186258842d885a202a21fc23b066e0c8c40c843f106a12c421644498962211221fc4b1101510b645a887505321a8c1a48b1d120624341848387034e016211dc23b11e20fce42788151186262c43e808f85321a8c1a48b1d120624341c381a7011d08ee19b8323106a20643fc83f3166a20743518b1d12060d6c4868acb04750fce0d380bb05850f8628f849487bf1e3c1dac90d10d90ec634c8bca86fb06a41d0855f052612642a0854311f90a4e1d0846108d50a3e0b38526812f025c59a884f11861e5c43e8b1d1206243400c835b047705bc0d18a84812f1fec40387ff0eee1a8c1a48019012e0af208ac5b3086e09b44c9402980e6054c08d802900c9018e08a806282f70304066879681bb0304066878c811f02cc1d8407f8d460a641a4830880c705f44a1405388b603f4055815b1741012e159845b01fa311c0554027804e1a1c47480270d0e22b2013c68900a61a0c1da80270f7e012c289879d10ce1b8c0bd861d0c661f7427c8c0e80a7012c1da868300a607c4289806301f20bd425a8bac80c7009c03187d280a7012c02983b5004e190432386830f7203e428984b5091a24e401e86730cd6114c1ef89531016204c1a0836b06ea290440087ff00fe0af405d80b3070e09b406c83071206065444e404b8d12023c0258866811f012c1da8027011e07c406e836b05e20b8407fc0f90fa5037604781f100961a0c06e80f905ea26c44a382e70cbe19cc158828f01fe224a06ec04b07e5023e02580531029012e344804b011e315442a40918eae25ac36c408f80961a2434183b500a61ff406e8865004e1efc048885910c208ec047886281bb1e7435486150b861b845cd82811842037460c8636847716b432184a50746009c34487bf0d0e10dc11d885f074230cc098423b8962132a048c4b70796017c2e28a17113e0fdc20b87950a3226e2047c54b0b7e23e440d404b876a1aa4029868300960244372836b0dd225341798bbb0c0a3194196891d072a099c4b98293011e203440980f918222dfc1708123023619c432f82b30eee15fc25b8031005e20142b584370b52203a048c04b076a1a0c07c809104760bd40f8894705ce197c33982b1051e03fc3c8800714822a5440f40ff83e20bd41da837b06ea0df41a0843f07c21124216800700aa20bc45f80ff10f510b621680ff10d9112617a878d119e001c02a882e887f07c41da8799000e290454a882a87c3190432383e101b20c24481890d060e0e1c619809d03420084121819504ce226402a821c87c320743cf8a9510d90a3e07c84b1177e2dcc1cc419b8cbe19c40f8819b13dd08ee048804b00a62004406805306820ed41ba87ff100e03fc40584b1131e1f5a048c04b01f2014c1da8687004e190c4d887691002204c4068091101e169c1478805094a10dc1d18c3302620e7c1d0880b096208ea147c0f916fe26c402983b50d0a1a0c25b89ad167e299433987770a3a29fc175805703ee01f424487d68123014c1da876901f226c440986a90d0e009c32386830a9619dc1f0880b0936024440285b3086e0af405d8c33057604c40d0839f08c615b429285e30a0a29a2048c4b7087d012e0138b01004e1f343e483b500960d041ba87c101221f2c07fc6410c8e0af405d809781660e1c1c483b10575024601383b500960dd43e0834100a61ee43e687c90d52190c32086470d06114c33c828f0b121f1c3e785ad057a0c241c3838905760e8c02cc09d0761012e01380530f721f341da86870d0a191c34187690fa202443e580970f9e169c15e80bb016630cc15d81a1034a1eec3858a310ece1c3c02580590f8e0e8421b8baa80b307c41e5858d0b8a18742c586710aa629fc17580fd01fe1e4c03e8059050a088204bc54b0b7e23e43dd4091804e0ed402987b90ed21f440f887cd0d521a1c32186470d06114c33c828f0b1222043e38a030f9e0af421b80ad18660e8c0488131073e120422484fb012d04c61ec83e30792304c025409188a6186404886df078a)) (q (ReplayFast.packedGroup 6 0x31342ef81cc82730c7c04bc323106500d6014857100c6002c02b811900ce1a6c02580f905de28a41be841b07d20db41cc81f305d609641328bc10a7a19bc2a783eb189a056c28f84c9027e08fc31c8a730b26181c2ba400b80ce00a42b880630d36012c07c82ef08be04740b1817302fa28a401e807d001625241b681f305d62f04337854f091e141428f840107862b041fc400b8d36058c0258b1d0afa002c17581d3006a170443e403582c600d418f8019189a025c4078595170e0f7a04bc5a315660f7c4164035876e04e401a400b963a002c14a82af0b82025a2bec1631641019e014857100c61a6c02580f90342019c01f803700ae106c22583e906da0e640cb82eb06e6058424784590342240c3ff887d0b46036c105881d118221ec13381b70c7221e43028a0a889703e434d89f1091a19cc1cd8bfd032e0baa20dc05701f21a6c0148a2906fa0fa41b6839903e60bac12c826506e207321f9c6390c7a17e437b41cd92061ffc43e85a301b6207443d85f90c71019e2b880630d36012c07c82ef023a058c0b9817d145200f403e8b1d0d36019c019c69b00660fe421985290a0a123c337865d08b20fcc0e6831f066e21f21f9c5650836112c2f3800c87df15c403180f90d360f144f88b8313e628a424686730cba113422c807b00e605cc0ad8bfd023a0bac01f805703a607ec6038197062201a42be83e592060fcc3ff859910f101a62b58567073e0ebc2cf846500d23172032c0290ae2018c34d804b01f2019401f803700ae0fbc1f689f1170627cc514848d0ce6197422c839b00f60504282815b17fa0bac0e98c07032e0c441f284258b22036c2bc86490a7e1b241a4887b0b8e21e21f2c3cf078e10942c883e507e615f62be8b7b0ffd15f6212805980b224321f9c903040e1ffa1f2c5c70ada0f9455488ec87cb30cc5be4065805215c4031869b009603e4177811d02c605cc0be8a29007a01f4032806786da0e640f98b2105d5019634d8a2907ca0f140b185910ae2006403285570ba218841f9803500ce31341ef43f38c4200640d083df8a7e26ac2ba894b0e0e18341d285e50f0e1e143e286fd0d4229ba032c69b14520f941e28065006a019c41685910b8e20c406dc6070d3615d42bd864903a62a4c36283410a0a291c175406580ca313c0e64065834216442e381c91062181c2ba86510575018e07c869b079a27c4514848d0ce601ec039817317fa04741758bc500c9014e06787f68053036c1f98029112a12dc1e6805300c61fda029c0f905ea1fdc1ef82f50d3603e44a787b500a6191c3bf8055090a046c03d8163164216a20a9c1530afa0e022c4c1ed0439036e07c858901b6222c01483f3108e03e430e41e38dfe1d1c0f1461d85ea1a6c25b894f079a1c3c056890d10ee0abc3f6861d01821e62387c2f50d36253c029879900aa046c0b18b1d10ee2c844f24643819e1f8206dc0f901b6162615383f305ea00a434d84b7129e2f9417283cd00c616242828495174219745f4839b01a60b1a2c4c3410d921a8c3fa80dd863a1f7a031c2a7019e018a06dc3f305ea00a406e87a101b6141434d80f9096e253c1e68495174219cc1cd861d0fc1036e07c80dd07e60bd434d894f01b60d0463282e105ca07b415987910fc2121602a80cd0c8e046c0b9807c81b700a425b83cd07e61b24351886b0fc20bd434d82af17ca26144f2837300fa253c323861d01b5037607c84b701b902a6054887481bb162424286430a0a00a41e6858901ba0fca374c299057a0aec02cc02105320d243518309163a01641c340dd85ea1a6c2588495129e19cc06e80628c87162432184848da7268c15e464380520f342c4864307e51a0e1cd87a28c8f016c0be811a8c870bd434d84b1129e037403182af0a8621d2320c173116d1876066806280a70acc0294589896e16222e0c337103916a6632896f05c1162607c869b00520fcc24b85890b5202b430e82af0b8218961a487de8c3b00a41f9858905ea16a405680f90d36125c17283410b830f342dc84670fb60af41c48523134516e6226864b0ea612522d4c02907e6162407c82f50b520acc15882af0f121f7c02a83490b1916a61f982f501f21a6c17282e703d20d0401483cd00a616243c480550b1b26d408d458981f20f3417a858907bf02b406080cd0b1a0ac415783de8b1b1a6c5f282e505ce07a41cd840907be12541b9851e8b1303e434d83cd00c619cc15982b1055e125428285890a8621b22c4c2f50aff001c02a811b02c605f40b9807d03da2c8417045438d462b1a031c0f90d360bd45f282e505ce018c02981e904c2046c02a805b07362fc403e43f38a862c341f9454395d60fca292c2af186e2aec172443f84ba301a1f9c43f11260fcc2924541870e0e241378a6687e710fc3fa843f109e12c41f988d3085a118618f882887e710fc47883f3087f10fc3f0899b087f11843f688dd108e203445c810301b20e7619188768717020453340d98d460a6458e8add01b2299c1a48087070d0df601b839c86330c7c3fc4131889204563ed843f0fd500a634c8115005207c4098423b8186034c3c841f786321f62014c699022a03e45a781f705de0ec425b823b01f21fd417782a705ca19ec18e838106fa00a4163437d8186034c3c4423b822a073e19a8b0a826303e45a74115822a1f8408a823b05ea) (q (ReplayFast.packedGroup 6 0x19a052c2f500be03e409182e505c219cc11f81ed091e10bc5ee40958b960bd402f80f902460abc35789e51286251404a8bdd044e0fe40718561014a19d203bc00b005204c403b884911761ba4191887880f30bd407c817300c6253c066839880ef0bd402f85cb0b1e05f201dc039007601dc03c8c65186e0e020cec0f1018204820bec17300c603340608c3e826300a400582f5011f0f34031c0f91501002e00583310016222c423880d1172040c031406585de0a9c34c80f9011a2a041d880c30097034c1cc400b806a0674005804b019e1f5a025c04b00170674005802900ca030c06780d305de1fc434c80f915020ec41cc4065833a019408a808f039904564c587f480cb067400580290d3603e403280d101aa03144918453047e0e640f9817d0aa61fc2032c19d015a04c408a8ad500ca0452098c19d015a0c8c09887da833b06740ec81fb93061f5a0ecc19d00971fec40386e900961ffa0cec029033a0a9c177808c833b00fc0f9803f001600a40ce808f03b2213c4748b4d03f6129443788a70dd107ee22981fb09b208bc23e41fb964e07de374887c811f21f4461808f109d0676014898f033907ce3ed87df0fce1ba20cec03f033a07662168844833b00fc08a8ad5007e045419b881d104a023a08cc31b03ed03665d4855e801700a4081800b117220344458119033a21dc06c81d8833b002c0ce41d9908e033c3f6419d89961fb208cc80d117215c4081817305de211c031c82b0fda036424c400b80c6002c05686430231002e0058571005205ce34d80f91502023409082910799018e0f98063001600a40b980d50d3603e4229823f17120b920b9c063001615c401481d90cbe0232033c6af0cf20abc34d80f908a630dc5f28779033a05f2031c00b00c607cc0b9802901f21a6c54081fb00cd05ce0f98063001600a407c869b15022bac033c571079a0f1407c869b022a03340608399047e019c17282e710721fec13081d3033a065c55c85a3070220642bc81730a7e048c496884907ce0f0a0f9c00b005207ca0fdc0cf0fe907ce15785710d3603e45408c3705ca14941e681f306820dcc1be89b50245018e005802903f600a403182a70119018e2b8802900c60452169c31d0065018e34d80f900c62a0404681210523015c1b641fb855e023634d80f90242047c04689428017002c0fd8889052203443f0429183f62004177883b001622242b88029052221ac14c82bb0352223433e81d8852307ec52541d981f20762132c413075107ee00582ef007e07ec0e6c265039a2112132c0ad085a034411bc90d0fbd07ee00582ef0ae200a40fd884501f2076433c884e83f700fc00581fb102a00a421680f90ae20764117c67d10fa281447141fb81f200fc0058571005210b433c81d98d36248c22983cd091e11f423f84c907ce147c0aa811c839b03443ed417d8d5e19e433a415b811614a20a0c67d17fd04c659a8489057a0b0c3f3829b053a069c37f8b910e3101a609c844880170bbc00580ad00d2046641d80db94962a1a034c00b05de117c01f811500ce206419b884e80cf02b4486887d00cb24342e0404b86321f5a01fc13900b9002e005803597da224a005c49b001500ce190881880170bbc00587db00520bbc07c800b00ce1fec2d188410d36012c2b88063006601dc03d8073028205cc08e803f00ae1e3c01a8065078a0fa406d884d00d2046417581d3041215e42bd82670a7e181431c88190bea212208cc78f00ce1a6c1a082d506e6058441c848f0d4619bc3638819033e1814117874d0bf608dc31c40698b4606840cb820704160bac0ec826f06820dcc40c8839036e1a8c42486c70d92252c30683a5155d0196177869b009603e408e80570f1e00fc1e7884113e22e0c246844b0cba113422c815b17fa01a4175884903a614fc104857904de09a43904035807e0f3c07c869b0ae20fb44f889f3091a14140ad8bfd05d6074c6038209062209bc1348721084900ce014857100c60bbc07c80670ff6168c34d804b14520f1401e80db109a00cc01a817d00fa15f417581d303e615e41cc853d0a7e24b442483b70522213a01ac11d07da0df41f480570f1e07cc175825904ca18f431c86bd0ded00ce177802901f21fec2d1869b14520f1406d884d007a15c403180670096068408c811d02c605f401a806500662c7441c403380fa1a6c181837100660bac0f9878e80cb0f143fd85a3108224b429f85750c1a019208cc2ef007e0fb41be83e9040e082c0e9826705d6206413283f280cf1a6c33982af091e20e4282854280cb06844a589ab074a1bf43c285e4806b141c57a400b801600d202ec4490fe900d6177845f02621fd2005c02900ca0fbc16980290ae2018c0058057047e00d402e811900ce1a6c02580f9039a07ea169c0290ae2018c0058057047e00d408c806706e607ea11fc67306da27c20fdc5710d3603e401f813900f600a4031805d00ae0bac0e981fb033a08fc1f382d307860f9402c83df8a7e16542bc405990f222ec02c43c38ad215ac2cf851b143d0b4e4198291189a0f92148c6770ad508fe2b8806301f227c4246865d089a11640ad806907ca313419b88150352238a0e6c07b006e1a6c2b882d305aa05840ac848f091a287c337844d08b20e6c1f4819f00d208fc117861f066e08dc40a88e30352073211fc291046a) (ReplayFast.packedGroup 6 0xac45a80a88057002c26e801f00d61eda00fc16d0906242c52a81d100560e3c1a78203009e007a035c00b0f921ba4035408f801600dc04787eb14b22842047c00b006e2c9c374808f064621d2047c00b006e2c9c3748a11017201ae19187c0803f194c14d829d13c6007c37f8a310e521d6c1d583d7157e14a2027c65305360a7461a89e3074e1bfc3888729009e01ac0764037895229843e5400b806e023c01b8895001621a446e87f7052e231c15e8b6114a2024c1a189cc822720d418f87f6812700843d3809b012503de1d989bd185e11fa071c0d51261024e1c3838914b6021c1228904806f00dc04988da814b0e240438249159a299a049c0370fda00dc1874079855a030c1634059951617c428080a480a328d41df4037806e224c01b80590962263c3f0403780b206cc03c80370125012e3408bea806f0be434080d70962114c23f847d006e107409d8503099205cc025866705520aac1be848f067a0e6407b8b71031e0f3454a858100a1024e03c884f00b2002c071885b0fba1ba40e6885280f3050c02c81b302a20be406b867908a6263c23f847d09d200dc0aa81730096199c155837d091e31b41cb811303822dc4049821d079a1604113404b85f2012c03c4173801e0fba0aac1550a3d00de17c80d7024a047c01b8055009603cc1f3414382861f6c56a814380b2050c071c45f02060a5c15d8b9516aa038c480415189620162071c09b01c5050e00583de80b3016446880590016050c4494093824a0544049818e8287040c0b98867109e0d3c1c487f5063621f4100829f0a46050a0b9c7f510660c7c46181f680b301644448873116a2114054c6e90151016602c8bec81bb165450540bd893616b4149405980b208bc05e81b306660cd417c82b9069e126c1c480dd02c60394091805f02e5050e24d81dc817b08bc1a781030286126c1c4816702de1f6c19188390d460a7c5a085230179050e1178103028613741a7838902ce05bc2918b41172a106c365825116ed050e14b82bd0176050a0eec34f0606077405ec2cd017a0b3a0eec509051d050e1a7849b08362e545aa83a9028603ac0ef872d03ba1c74181c16f071a022c29542a181762d6202cc059054221cc42242a180b20cc4150833300b21f6c19b82a1845e016424b84b702e70d3c08182a1103205cc06ec9a101b90a8619a881882e70c741c487df0542148c0b942a1869e106c0a18303017a0b3432982a105461194233802303bd0c0e21c8822817b106c05e84670c960f0c363872d04a21c7205ec41b013603ac394872d0e361c7405e825100460c0a02cc3f300b2222445a86e9064221d202cc3f300b2221a059c0b31679077e38587050dfe1cb4075806f00d6050c1ae869f07f5016625b822f07e6125c0d9810307f229442128907172a2d540ff810303be02cc228846907421fbc18f8058884b06ac3f7832300b1077e0c9834f0836077c00285ad0e8a06b220dc429084e1b2a0efc34f03be01bc035850902ce050c5a0815f071a1a7c13b875507f5077e07587290e5a1cac37f876503ba077c1e48709135228821fccb9516aa0a5c0ff855714a2064c15e8b61017602cc07581ad0e861cb21f9c81f0fb201de41286e900ed0fbe17c80c308b603cc090805f10ad08be005850c836706cc13181b300162184406822f11150fb65b386c887d702b448043e785560e5a1f2c7f9066e1f5a1efc85b0dd2214c19187dc80c7181c03143c388a203aa1d4c0b3153d0e9615b845c87030cd456a42918bd22aaa0f9c1db0b4615ec48c83c516e907660ed8aa2836700d40d987f503e606ce0d981d9161508065ab8b4083b30cd40d9c1d9102a0764148834f036507660ec8291069e0cdc10088188523002c433800b0fba0cd4148437d8cce2fda148c00b10b620dc374829086e313a43b8433195ca20ea18cc16718590c0e2b786c683e72bac22481f285d72f6441b42d5805a0f02148c32310a5098e1988846845f0d3c10041d9900e1fec19186e90ffd0736191886683670804427419d8b1616140cb826282fb0224533415b810e056a0b9c6a31681054e1a7834910a5038e01081930e45025615d82c305360a745c2408f94362142033cadd1661002e00580658fee20d419b88f080530a74618400b80ce00a4032800a8097017c02a803701ae1a0416381b3038627b45f3400b8d3600a400582f50096017c047404b80ce00a4032804a80f3035c3408121058e300c01c81b317d20e5c23f404b8d3600a400582f500ce01e402540638aee1924561404b85ea03e40b98063129e012a03cc0c301e20482033c00b0052019c03c87ad012901e6033800b00521fb434d807880cf002c17a802901c6019c00580290d3601e43fa4131926a03541cc4067801600a403387a1012a002c014869b00f21f82033c0290016019c17a80e38d3200ec04ac1f10d320bd407c8063128e26c44a7818d0731019e03386770cae197c00582f5005202543f787f10b2a14fc07c806305ce0f144e9409580ce195c04a407985ea05cc060807880cf1a6c03340a5946a0efc2b2406780160bd404a80f9005204c402f8123014a074c0338063078a0f7c3f840a5986e054c1704095801604c402f82f50052067403c407786462072033c00b00ee04c417a802902e61fbc17a805f01f2048c01d80a502a6251404a8bdd126a))))) (q (q (q (ReplayFast.packedGroup 6 0xcc0ff8149118620cc1c38389010e0c7c43e86a30d8e2b340d9403d85ea172425f805700be077c117858f007a0a044a4822501e2080a0a4c685029200ec2e480a506820d241a781cd10a6207417a85f5037e31944bb814d14e201545a541cd814a0d3c0e6834113c9053617a8c650b9206fc4bb8bfb00b625e201dc03b0fd6053401d88d084ef1a1424e403b807604563f7811511c500ee13b848900760c4423485210d0a00cc20d83870712021c175844f0c9a28bc53342eb810e1b1c5668249093109de244803b06220294019846910ca1f74433848510b209dc175431188d2148418d83110a190c6e43385210623106c3428b350712113c2a040a595fa1f4a01dc0a500761fbc08ac337105900ee08a80a5091211a401d8b03062209dc4848443090a1f5c18d87d884ef00cc2d6849f074202cc29082768623281406c85af00660a44235886e81b316bc1d080d88523110c25f86ed070e0e24133816312fe14e427285050d961814148863a807712242348033014a045429084c3109a0c44409803b11ce00a41ad8a0308ca0e8413bc38707122e9c04381a5035628c439a874f02e201bc13b403b88d200cc3f9817f10260bd44ba85710066204c17a84690d820e0c1e6869b096a03e44f8803b129e2f244664311940a0c4443d44c380660ccc418411595fa0296342848908d2148408a841b070e21f435180a50d8d12763638387071209240438acd093309dc39d8170891305541a4838d00d20552242c6ed130111b619187f288d703641d083230fc90dbe1b787c088d31a1436083830016007c3e540958352025406cc1a901b10c7e18f87f488cf1f043dd831f0f6d0bbe15382ef080911964548033115d1186261899e87db17cc2b243a78d7219d218ec6a307da268218dc5cd12c90b4e2a68c1a81c70ecc2e5895101c62d22117c179176d015e2e38057076e2d4a0abc455133e11ec06a839b07ce0052047c05f00aa2f9a020c0df01961e4a019c3a705a600cc05c831c80670b4c019846106360e9c081845f108220e43518685003e2a4c290884b158a1b1c364808f0c0a1f6c18e84f9008211940b28105031e1c344d08b970f0220dc34c81f102ae212411787b088cb0e24169c03308c20d4c1a8834908ca20e2019c46106360e9c169831d017200ca169c3a706360d4c1a8846705a511961d3868514aa1194156446786461f9c15644658c9a2b2a169c2d306351186575831a863b0e9c34284a3011e106c00f852106391176176869917bd1136176899c8763003400a877886371884342831a874f1a141d3801f0a4218841d8844c88a319dc33d8848874f18841d3444f828a2b3432682ce879316fc1e4444d870e09b418d844b066e0a4e20d82930fbd112e20d881d05270a4c35186c885270e241c38087052507ce34781f288931a6422441d98d1e076221cc695087110b62e2842c87cf19f41f340918d26024209dcbe50275108e32285b882fb108c0be40638d16018a07bc67d01ed0636003818c889316fc4e2443d800e12120ecc59903b110e617a85b0885f1a644b941ef8cce07ba216c4b7142d10a60138a2281f70acc07d442785f2300a212c67d08d910862dd8910883b1a5421e43f98b7e316a1f9c5bb17ad0fbe0c28bf487cf153c2d5419b804e296a067c0cf0335013e34d804e86e313c41b843df8d2a28221edc69511dd0b562ab8ae884bb108416a419984ba06621e4c54b11f10f0e02d821c87630c6c1d3834907190e9e034831a871b17043ef437d853a0af21b7c3230f6d0d762da8208867b18a4316840f08750c6e00f8521118623b40a484a3161e02e418d808f063b02a43648ad306390c6e461835106a60ab605c84a3057a074432982ad004a11a2117c44f0a150526476831b161a213c19e88c30292219c5aa8389120208bc528414991860cf40a488e90fa6007c17a81f10712058c25a80f9128e0ec45e487968293007c29086070d960e1c1c4814904ea09b4533433d8fa60d041a4834f10fa2794433433590a607360e687dc855b0a6c156408f82d2023a18dc31b11d902a634f86a101510c7636386c90c162af218dc81515f60542054c64b01510c463f9831f106104ae09586c883f707ec3fd430f8d362722181c5ff11fe23e20c7c165031d0ab63e28b8d051e2c6a154c5fd12ad0a7e35586ad0fd10a4e0a48a66851f059458c426396122c1a128c0490411091601287c4845f0514049412b966a0e240a4854081f703ec09580aa8407048c0f68632840319dc37685c90be223fc2b2419b8182066a0fbca931061077e2e6893283bb0f3453e41c181460c4201bc69913f9007e01b83830d82117c00f8262836709240c0418f82d21c6201bc6c10706117c01b41738bea18fa027c45b01fa123a01bc037009e05561a481518fea050e4c5887c809f002c01b890b0fa500de01b8ab7009d02a626f8a14806f013c054803682770574140821c81530cd418e816d163a1f7a047c275071901ae1ed83e30b420f22027c037003e211c0b6846a806f007c005895d0f79007e00f800b11121f0c3f08a7706dd00ae2a68566803f007c46488b50fd61ba42308874803f00ac00588db0fa602e424e801f09ba2842015c00b00561f3445c88c90172298453b8877057a0b0c32989e3004a1f14265885d07120e3c0888083146d00ae0058037011e) (ReplayFast.packedGroup 6 0x12ec1b882e886471e3c3c8801f0f1a130c19183b48987001c20580ad13be1a0a1f0c69b13e203e425a83e0807b15c401e42918ae20a420dcc1b91235096e12d891a85030a0448d445d88ba246a1e4c3c9123503de07b891a83bb15c40ee419d833a246a217c42f123507be0f7891a8843108448d44a19362246a1fcc3f9123510b6216891a8893112448d43f387e6246a24eca3312351266308891a891b27ec48d44899736246a242c9b71235120e592891a88f32ccc48d44739456246a236c9bd123511ae4aa891a83d707ac48d41f583ea246a1e5c3cb123511a630c891a88cf154c48d41f183e2246a232c6911235118e34b891a88b3170c48d44518b7e246a227c5c51235112e34c891a888f16f448d41fd8ae207f221fc587123510ee2c5891a8863161448d441b8c2a246a208c551123510362a5891a87df15c42e743cd8ae20f321f6c5bb123505162b885d2818f05141c4401180922a42007c0c70f11001e3d98011000e003c3b183370f110c8e191878887cb00dc3c6431b86360e3a1eac6290c5e051c129817c84570d243518299004e2434115890287870a64486890306920e721d8c05f01f20c344a0891c873b1a8c115438d85322be401482bb068e019a1c5c1bf0cb50e0605d86cd004a0b0a1bec05f05f6089a186c4b70db906ce02a8bda80a307a40d9403d8dde0a342f885c90c6e19dc0788941123a2a9c1ca861f08620d9c20183ef00a2031401e411188a612c423e410b85320c32033cb9100cd007615e829b058605b4085811107120e3c0a58083003a31621adc6e112b5029e053848c86b3198c60e40a988aa11cc054435385ea0ac40f483c308710d4617a80f10566191c21c432188be00de00f8036863f0ecc27f8bce863b167c58840a98cfa19bc22b80a907350c6e1c382050416051c127838a8623068c14d82ba860702bc1be413180be12c417a869b01f22efc4a7813102410bae0138459091626ec28c800a849b009c14c86a30ca903ce22d80f3092103ae16882cd029603aa115c24d0042269418486c70bb2065404e822a829b19cc0a642e9881a00540068013072e0e6c23c427384e6082215bc357063909462d28250855b0ab44af87bc855b1f343e486e908cd0a960a3838a852718a4317860902f90a46410843f07bd09361ac8307049a1b1a140c5c30d22315a13bc6010bda004a0b9c5c902e5096e34a85c312b106e64de81b903960e62122c187123a002a117c34d162d080e1a288d4805717b401541c1856e0702100c2b30e79077e2e681bf076629c20e8c99f07d90736338854d029906ce0da821e82cb1aa43b6414983562e92095c4dd09b6118c09540a98b3e15b202bc281050e003c00380110ec500e64608aab0bd220c200fc039003e015c4288a55053202a202bc03900ad04362288b13109d02c656b884e80a3111c4eb40398162014401c8a77017301a43ef40b180a200e4191833714ee2072028c0510fb60e0401c4059955222f42f488e080a32bac01cc051161a1fd402c884f0162230c028803911da0e1c136838902ca0ab201cca550dce0a6443e8375007102c64278a6d10cd00e63498997179a00e462840599216236a028c051003e016442888f114ee289a02cc05700a3007c02889e10682266402884a300b205b40aa80b910ba0af414c839c80b302c40d981550e0e0162058c0b105920d0400f805113c2266445c815500b302e400f805881630d0400f805113c226640aa8a6d10c101460aa805114ee02c2028c1cd0592128c46181550172007c02888db02da016615e838f0532091c02c8bb90905014634a82c90946230c0aa80b9068214844cb851311361b7c15e86050ca60a6c14e89e30822074402c8149004a0ab43ba86ff1462091c02887290eb6156407683ab021a16cc1eb862c839b219c0d9ca6d02a905d61a1886682ab2c0c58741538bee14044ad414d881a004c1d840b78fea13dc46d40b18d521ad443e40a990fe007c0894059828e128201cc6e70a261b6c054861500720162054c44109ee1b6c29b861702e9016628986610cd6264460f4057803e286a028c06d04a618ac31483d50875007e34284a301520e240b28387010e014402c88c3003e148443e86a30d8e1b241248057051e063c05880b70e061cc415284c7061102a60288059069221f2028c68509460164461801f0a4200cc0a983870712021c0b28119109e053405c8269015201420a9c35306a204640a6c4a300b2230c42780b903a22954366829b004a05245c6828f071e020c2414149848a0742095c2e90abd01660348aeb15b20e3202bc41b0d0a02a455e86c880a31a1436386c915a606ca01ecb6f0acd00de01b80570d0a11a42908b35007a1f641908625052500f6290868506460cdc40e8349089500de02b80a5006600ec234852107ca00f401b82770d46016437680510b920c0c40e403d80ae0294019803b08d2148401e827705221a8c02c40378d820d041a4834f006e21940288152806f00dc02cc7f3064621ea01bc6770be21bb447f80510ffe1f7c10085c905ea28d402c83bf0cda1aac220803704b5014637685f111fe1abc1918a8b0fae13d410085c900a100f61a4834f029200f4095887a8293219424287dc825711b401ec485007a1f5a02bc83300ae2054461868508d214843fa815502561a8c36740578d0a)) (q (ReplayFast.packedGroup 6 0x172c212440f8826103c1ec4179830e05e403e45c188ae0e6a2dfc01f08be27840cf803a8073144401c44458a2611141bb8586888b061c222853888cf119c0f5843a88530394214453b8972110c29d45bd8fea0cb43ec4315869e224c43e83150fe916ee13f84ca8a13071428445b9911a1fbc195882c84f30bcc13c45b1862e21e2285c55303120e52220c34f01250efe1378b4285e30bc40f8850a84e711041df4045808a09ca2d5c44302fe12fc29d42c38b96254207dc0f10182191c07d807c8047009401182c2837319fc17c81b88b4b0334060877e8b3f19e427886be84d32d845c882e704d20d2c1c3459982920a3c58d82e68b270a6418383870712240c48683030486065414780210e05163e1a18092882f159420b863483af139427a81d6868f0d1c5af448b8a26122a2c5c19f151510ae03a842a8b0f1a4c28986d88b0b0ecc2798bce8b03134428f457d8cfa0b4c46f457588aa138c3f145018eca1df2174c4650a010ab6358883c833f067c1744093855a024a1c6c2ad07190c6e156831a80cf0ab4033401d855a00722b8c2ad17690a9615682a482570ab4095418f855a063a147c2ad051d0606156818086330ab418c456f855a1ba227dc2ad14cd133e1568c0887f70ab41fd43bb855a2e321d7c2ad146d0d86156876a86af0ab43864333855a1c72184c2ad0e3101c6156807085e70ab438b41d5855a0752173c2ad0e110afe1568a12853f0ab41b04229888214ea0cfc329065a2064197819f03421abc15d82990fbd067e15f82e915921ab435586690cee067c0098015001a0e5c267856c833f19a433b85fd0ada0ebc1cf829f0d5e067c15e8653053221d45d7886e833f0ba4357819f053221c20cfc6770cd217f42b683bb075e159c174829f13c21aa435686af065e0ccc3ef80ad0d3a19ac33686690452067c3ee422981f20bcc330866b0cda0b941738369178e0f820cfc9a106ae22840728309060e074c0938229033e02ac1f243338fd629543db42e997da0a7c15f89e10d5e00dc3428845078621d215fc9e1053e0ccc4148329006e207a14fc6ad0d5619a433b899f057e19dc35586ad133e19ac14f84fb090202b40d082c505862b5a14fc6770d561ab44cf82e913c2004c00a829e85d31ab4355866b005e003427d8480853f0ba43c8829f1086071c4ab42bf8d7615b214fc6ab0d5a267c3348677053e15b419682a8853f0a7c33b86ab0d5a267c3358c390902032405686af03420afc14c8b80853f1aac356899f0cee19ac61c8481015a1abc334829f0fbe17f414c89e70f5d1356486886e899f17fc4ab44cd899a133a269c4d309aa19d21fac5c912250fc63dd801f103d062e222818b0a7106e60e1807881ef1104277853080c3111c25c81b9076611b407b83f507e2070c0e580d700c110063498513166d0fde2898a7c85f70fdc1fa8417001900f617d803c8023169400841d188020742167c2fb059d038e25e80e281e712dc079400785e6001a0a9c6e102a5091603a824489271724249456189e23182005c6ef0015148629086f489831484260455f8a421be2215c5210855147e290851e8a7314e444b45338a66225a29ac535112d14c629888968a7714ec44b4187830e225a0c5c18b112d05e60bc88968a1f143c44b44e789ce225a272c4e5112d14be297889689c7138c44b41898312225a256c4ad112d12d625a8896896712cc44b44bf897e225a222c445112d110e22188968a5b14b444b45158a2a225a28bc517112d144628888968a27144c44b44418882225a277c4ef112d13d627a88968ab31b9c44b44f389e6225a0bfc17f112d13e627c88968aa71bcc44b44bb8976225a278c4f1112d154637688968a971b8c44b45438dd6225a0c1c183112d15063788896897312e444b400b8dc21bb4005443b88c60f2c21d42ad8fce230c19b8824835b240415d8021035901de471887d140a2052005c03500ee1fdc44b800b02da01dc3fa8b1d017101de03b8897001605b44788b1d028501de4ed833700ee225a005c02700160ab43ea45378cae2e4a167c4cb03da27644a04093852e009c52882bd01260b3a292c0f107b5148e2e68bd28a371a0406b82c68a330acc413450d854e0bb4163450b88962fe2140c46703d60a02284c5cb139d095e12b81f881c70ecc33e805f01c606d40e2840b08a6141e062847e884b19f41d98b49084a12020dcc1b9019603da079c3cb01e5140e2f8848c8a03106c36a44f78996048a098c13109d30f345df44df8d2a2fba1bfc41b08b20dc636b86d50c6e1b440b0837104b20ddc1bf44dd86ce0e5219ec77306790ec607a82e0818f03d403e4093818e024a003c007076100f6003803c8153001c0544245800e091226dc0070c810ade00382b681c7001c0714157800e055a07bc00701ed012e003804a885f001c21744cb800e2472048c00701211126003844887fb001c1fe428b800e0a2a264c0071695131e0038b6a890b001c24244c3800e1de21cbc007072d102600384088817001c4a443ff800e102a1cdc00707350f9600383fe86cf001c1b343b5800e25121bbc00714810dc600383768647001c4be4289800e0a2203ec00700f90ba6003800f0f260e0c1ff840908161b04342800b07ca19e4174400f8f2e001c205801f0f1a0e0c33c83231872001c00f878d0cf2003c34142e98a42) (q (ReplayFast.packedGroup 6 0x4c40f6869b0402253c03a407381f2128403d8017094a01ca03dc0f905ea0b840f684050cbe19c402f830d096e136c11f85090fdd01ce07c84a105de0bd417081ed080a197c14a86710d3608044a78017079a088c282807280eb1e3421e87ea80e701cc21e839707fe10241f2878315e60e2c3b140738fb61e243f78055038a0af43fa80ad12ce046c243816302bd001e17a869b01f2253c003807300ea1e4406687e080eb001c03980c10fc101ce17a869b01f2253c00380730f220acc4a38201011a07b40f884b7079a01e2039c00700e620ec34d80f905ea006402a811b0242125c25a84b70962220c444807f00ea01ec0f689430b520a5412c821d044a06840e28591111a0e8405e82c1016604aa03fc00701f20bd421e87e080e70bd434d80f9129e001c153845d169e113411d81ed011a12dc1e680790f2201cc449407985ea023425a80f908b603ec0558ba102b213442c083db026501ce33d842680af1a042864051896a0fda01ec2f50fee03e434d894f0efe16942bf402f856600bc21c87f700630acc17a830f08b607b407d402f8d0e016c07882f5005e091408d80c10fed00be02d82f50a4a00bc07882b305ea1a5402882e4805f02b40608236802f1a1c0178823000e220c01e883f01e20acc17a8017018a00c4459869508720b9402d805186821632018c2b3018a03c44978127000e220c17a86c100fe21bc0778245025a261403e4017800e220c17a810303fe22a401888b3007600cc2ab88af1256005c4bb403185ea149401884d4807b03c415982f5018606ec03c86570cba146417280ab03da0564028807c806302b41a887e4805f00bc4598031007a1d64158835308720a14411403d904600c401788b300ae0bd401e827b0b11015e02a805b0eb20ac421c402f800e220c01788af006604c4454402f805e20fc01880570eb2001c441868710460a1c116835310de0f0c459405780620bd402a8823050e08740f6803d85ea03e421e87e4806306f4018402f91f600bc2e4803d054e001c44182f50206015c06b80d300761d6450d81e90d2a04ea02bc2a7000e220c17a8103058e1a0401d8a1b087203e4028c2f50c8e1f9201ec2a7000e220c17a810300b6086c21c88b30a3600ea018c1850eb100be17a8917104600bc3ac81e90362087a017c05517c1005e00b81bf1045005e02d8055002e1d6415984391166001c441803101e20acc02d82f5018a24bc01782170b52198c097857c805f016c17a802f02b2087c0f6807c806300dc454402f81e20acc02a82f500ae084c0ae81590cca301406280aa802f0bd415881e9036a2a34028825500ae0a1c07a815d05c2195c1b982d30469001e00380f90061001e00b807305ea00f4113800701f21a6c1878947079a02440bb82e1129e19cc24a802f096a0dac204851e807b03e400b809103d20b1401e80cf0fb500f61078363012202b400b81a1007a0cb44c4887c807b024400b82c5032e117c0f482f5041e05ec524836306d60d0401780ad041a08440e98073034224f419f803d03de262443f41ef8d0e07dc0f7887a83ef1a8c0fb420f8122083c00b82c5005e02b40f481a105660abc3c7898910d9083e17a8404832f083c0cb8215049a1e34078809101821faa126c28b002d08560988072832f005c17a8197042a25ea113c3690761083e003820e82ef0bd40bb420f802e08441078227049a0a2e01780f90121093600b878d036220a2113c2f5128d083e2748072837b06c44114185837a208a0bbc94109ed024617a89410996046a018c01705ea083c02d836705c1005e01882f50122074c00b80730d0e05dc0c28007080a22bc1a081ef8b360b3a0c2c07302ee00c40c281ef05ea0a2c08d809103d2074c00b8405068205ec2d08687059e1fca0bbc1770f4900c60bb87a505ea01cc0188185012207a40f7828b0246046c1468523072a0d8c11385c905be0d04126817b0fc909361e680ad092e13a4126817b0fdd093629f8423143225a443a824d10890b3e303840715250a2e048818500620bd402d821309b909fe02f84bf024507be04881ed006207ba10ac3fd07220ec20f7c0f505ba1d5c03e417b865e05ea0c2c5bb059d05de018801708720dac3ab4091802e0bd41874031802e0bd41c98404802f0bd4338865f0562005c048821d044e0b3c0e982db05b20e54091811b006206142b686bd02ed061603982f503de0ac40c282150dde05da10ac521065a0cbc41a80730fde2f5441841ef8a1612fc1f741858dca05de0bd87f4812319b41fe8369012205da018c0310991024613f828301221b94419417787fa05dc00b82f501ea046c333828b042a0a0c32f867100e60614018856b106a1a2c333828b03a60a0c1c18937105a2a94039418585060ac41598762802f199c00b82130515005e15382b3056201543c7805b06ce0bd41678395002e002c3cb401785ea016c1b382cf072a0acc1588055002e06143bf86e50f2d0616159805f056201543ac80730b3a016c1b383cd0ce6199c17a80f905c212540e9850500c501ce17a81f1085e01cc10e805b0ba101ce21782f500e6016c10d81ef090901ce0f882f5061e17440c2807305ea19cc15982b101f2128408d836b005e0db420483e08ba30d9c07c84a08b9f1a8c1a48592890f20c424388ec8b8b24fc45745c3895a114c349848a884b) (ReplayFast.packedGroup 6 0x34e08f8c010241018e2da860703b6018a011c0231065033e25985130b0e062c19140cd88a612b423e40c38ab21002060c4b90ae901fe47a81e1069630a203dc3850125002600481348077007c01d406380c614140f9402380f601fc011881b0fb20cbc2c7881e817b153c15a86748123197c5b2407b80d22072039c69300e5006e00d8021040d01e61518c2a807b1a242d1891e80730ac43464023906601e401e8023106200e40058832807300e426c802310620244416858b106500e603d8829004620c4048882d0072207c01e80bd1046171c41982d5033e19dc005858b064220d434a83710c261f640a984ec817b127c1d4883305aa0c8441a87d900d202f440e834700ce240a03dc023012200f403d882d10620ae4419800b0b1613fc19c40898c26137a011c03d103e00e41af85b515c22be40a380230412082c584824f034e0224059cb2d0775022601e8039103e0d7c2da802304162be4104824f15c2051c048882d0f7602cc411808905ce30543ec802910520c7c419408995c216d40b780890c5e1f642f18585105200dc41a8833017b19dc2a584f912b502ce01e8039103e0d7c2da80230416069c0d08af90412093c5848ae1028e1884048882d03fe0b241e780b30dfe1d1c18481e702de022414981450c5a178c2b98569073e0f72059c7bb103e00f401c8af906be16d40118209049e2c245708147012220b4164829d00520af441480ad0cfa1f64059857109f612944e5857305ad02ce0b780b28047207c01e802700722be4570814706be16d40488081004600cc59a83af05e601c43898727153a1cd400d810902e21f1405f804d0006027c16b8a3f0baa181c36185490ca9008e01c803d103e2b840408af9028e0d7c2da82c900460a7c1278253040a2bdc0d180bd06062b8c02486ff067902f601e881f00720d7c2da8af915c202040a382c900460a7c12986290bc6093c10281a303422bdc048882d0f7602f4411804d0e221bfc14e8029057a20a4056867d097a0ecc5a2856c817b1eec01e8039103e0d7c2da8af915c202040a382c900460a7c127820504a6024441682d7017a1ce40b840bd953a30543ec80ad005220a433e80b389e60442011c2c9103e00f401c809106be008c570808115f2051c2da8add1206243417381a7182a042438980290f7601341528829086e12941ec83c5177d008e570808115f2051c2da802301660b9c179829f0eba1c4c54e8735021205c4026838d094a0f4451f840f075902ce011824f04a60814314862d0346104c1eb83ab0eb61d7c51887150606013204bc5af0129024601c803d140a01ec40e408d84a609241c34039807201ee04b87d880eb0aec5d3855d05360a74011826480731fe401c807b105100e63fc8039000e1eea01cc08d007a207414c881f012201d415e80af15be240c0d2802f06820d241a288350b321a54354854b0b3e00e436c402f95be0a6415e80af016a164c3538389070e05a41dd8701005d01d6046809109e2207401e881f105a01d4416881d0532009c15e80b5015e2b7c48186fb032a164c1c48387073a005c353883502521cc40b48165061209b44184075833e0d041a488350d2a152c2cf86d90a2201d2048c08d08be00f440e8299103e1fe4254816d0ade0af41c78835015a02bc34a86a90fb22b7c1c4890309fe0d041a281a1012209d42cc8309105a1c7c21288230b66283421b815f0a0a131436f84e10c0a105431340918d5220c40c0800b114a056a046c03d05720cea03fcaeb103101f62278466807b00f440c407b800e0fc203cc32f0fb101d62f582a880e712b449140538822178201ecaeb106500c6029811e805f090c00bc3050c9a0c2a003c2f5020603e434d894f000e005c1a08075096e12c401783cd03e211244a3830f169e00ec1cc829500aa00c442880f90d3601d425b802f079a07c45a782f5129e251c1cc8007002e0d04187829500aa00c41bb8a95103100c615e80ad0b1900be03a84b1007a005c15982f5128e07b403c80c3015a07c407c869b00fa12542828341000e00c403986d3005d01ce422803710a100c601e801705660bd44a381ed00f2030c0f88031000e1b0401787da807b005c07c869b00fa12540b0807305ea253c01e84090a3e1e241ed837710da191c056890d019d00f607c80750962001c17a8055007a10f403f816302361fac05680d3006e1f6c03d87f6807b015403a84b1002e001c17a810303da0dec12c821d038a00ec01e407f800e2c8400b407d80ea12c4339865d08b61a6c17a80f9129e19ac2618427061e07b421e8055002e0d04003838902c6046c3f587db015a00dc01e807b921a0f6c3ef4075802e01d40b18b21000d01d600b80f905ea048c5e4805f00b608fc18781ed03e201ec03e4073802e1a6c07c82f5096a01cc11f830f03da07c403a894300fa09fc03dc16103b901d602d8187024501ce25a80170d3603e417a8bc9031a061c16c8942802f1a6c07c82f5080a19cc00b84b5047e123c5e48515030e16a200bc0f905ea0b840f6869b04020bbc4a780170f1e10f43ed401780e603e425085950a7e1a1c17a82e103a6001c09885570aee10143398579078a27c425b801700ea0e842eb85970446141424b810300761a6c100803d074602cc0d28bb30a3a1c2c05685a907f6016c5c7852680eb0bd407c84a105c2)))) (q (q (ReplayFast.packedGroup 6 0x117c01b87f70fba007c3db8165079a01420b2c5bd0fc21fd42df845f006e1fdc2a5801f0f6e12fc2224157800e1eda0a5c0070fb9051657587da825b10ac31c405982b20162093c4f30199044e3e9801f11a1042e14c80270caa176c0854087804e165429f838707122ec40438ba280470594011410d92c6008a084c3f50045041e1fc8022815302a40114105893a008a080c38b004503ae13b802280c7018c01140e982e6008a015c02b0045039e249802281c7077c01140d382ae008a067c421004503061f38022814f09f4011409b8bda008a042c241004501fe300802280f708f401140798392008a039c239004501c6143802280d706ec01140638aaa2a0a022c5cb01c5010e1cb847e807b004450080348063160c449401180460cac2de400183b61a240088001096a0114021806b007a0b4403880e51142018c0c482f7006100f6328803c80e301c4282806b0d1200f432486c510fe1a24282803d0c921b14035811280e30044000807080d7004400084b500d501c625a81f280c70d0c4ca4045808a01c441d8063002200040c48045096a010c1a0807310a2144c2c385350a721ac43598419108501ce0088001096a1a2401e81f30c922482031c0450022000425a85530a862134031885080e301140088001096a010c1a7885100d7144c0f940458022040c0ed86890089011e1448022808b00f42a38297057624040d381b48037110c2e3863e8003000424d849703b6168c344803d03b215ec48c8649078a03940f985050d8a006c465897111c9006e00084970936006c2d181db12320394252801103fe01ac022804711a101ae01e86490d12000424b81f30a0a1b140ed85a3123219440088103094a15ec1e387670e5e03ac04d80e5078a126c03582bd108901ae4918693057a214202cc31d0045011e022832911110116229813701ae050444182f701a5010e2d188f68037168c47b81db0b461a242bd8001094a0f1c3b3834d06960d5c1378319071d00062d188f7003600f42a3865103b624640a586890af60764008810300020d2c1a7814b03b6168c344804500860ccc39680eb01362402022c68900f62bdc13482bd00f21c0a000c34b069e076c00083850212081457b873f035d00060ed8043066601c41ab877d0e5a1d143b3802501d60f1c00083d31671010e1df8085008e009428083c6804b312c294401b807a151c32881db0b461a240088103004a240403c801b16b900960128b15109d00960918330803312c42298693124605041e64011836e0094254807303b6168c34480e7123200f42bd88f701ca03a429e8547078a041c123816b078e0f3c02480110342006416a804317e60e7c54b87af0ada130432e84908087091c0748105094e09e2012c1b7008600942558058804b010c00cc5a3036e076c022862100e6155c0ff868900b2039c01e8919079e012412880110a7a1514074814504d606841738023025a1c9460a8019004a01ac0868435083e15ac015846106c101662d181db008a1a24073803d0af624642a38107078e03a41358126808701cc2ab81b703fe0b24021867d00fe0f3c00883cd03420304278819f02f6051422984ad019a04045fd80590a1e029c26b40c180e6010c03f83cf079a170c47885a3122a0c5447b40438b46076c0db81ff0d120b2402188d111da007c449803d0aa6151c07388f70af60d0408382670fea060c1ca832705fd010e2d181db036e01cc02186770182033c2a8858b09f2136401e864f0ac2007c52b8ae70fb5033e03981b703fe22bc0a28011007a068429e82d50acd0306039819f036e076c2d180c1119e007c4488541019e277448a831710f503060cf86770aa217c42c585c7088618d427a84e50c7e18c433181cc808712ac021807f80fe13c40cf817b0b8901fe33e88b111da171c1d980c1127e26cc2778af28087128c467804311a215442f885c7088619dc2c5863f0c6a075c2ee863080e706dc0e281db0b461a2416488f7123207642bd80e5078a01fc00f8c1700e6232a03fc1b7038a0764471807f11c215440ed803d111a06fc45085b0838b12a40ed85a30d12039c47b8919007a15ec0748547020e091c0b581c5078d05ae3b087670dfe0d5c00d816a838b07644718023038a09bc196888c838b076c48c81d911ee041425385b880ff168c0e2827103b601fc0228af7025907160ec85b8837f076c2d186890ca214fc4728c2905a215ec1a080e5078a161c34985131189041e1288af716b50416083810500360b2c12382be836f06dc3e941bd803601e439141b786de280458041b580f22d720d8c2310045066e2e082b30ce9065e6198347099e09b417341958bde008a0c6c5f3082d062e2ac851305d1061e0e58447139d0616301802282f7154454541778792008a00bc3550336092c00b41698bea008a06ec68701b904be221812e82cf17e401141658b9606fc1be4161838e008a0aec3f3004502de27380b682b70cdc0114159836e008a0a9c7e50b6e1fca09dc015001a004c1cc4135837e008a05bc13509ea02da09acaf309f21fa2099c4430ab214c2097c1790a7104b60ed868f123e24642a382be82570c4c01141278e4a0b9a091c32d004504861418022823714ac26285288213059c0b7830881f71224232841b08b20dfc1fe863681eb110c13940f1898e008a077c5ff0045) (q (ReplayFast.packedGroup 6 0x30c476802701ba0c0c03a808d0c460524147838e8187144c0618559026603dc2718af2804f14fc2ca802711da26ac0d481a5035603742bc8303011a078c1178598810f19f420181d0800b02c4005800500cf00f40a140058016056c0028c53004e126c1c08029068e240c14c801f0fa6019c0cb88150e06064c4ff8017800e219a002cc53006e0194013890d015a126c1c08029068e240c14c800b003e121c01e87d300ce2054038800511c61bec2e48191032627fc433835105ea06cc3cb4005902a007c0d28149000a1ccc3a8874b01de219c1a18087002d03be00387d281cb07f404240e188ca0f2c24540538362014a06fc55900c903562d083e281a7062c03240d18a260192055c09b0219013e07e845309a613340558475009d033612b812d03f1031e0cc85e0816f02dc00540bb855e0e9a05cc4eb001502a601e88b0814719f427789c08033006415e408980b624fa03bc113112501be22f803700ca1564528800b0b5601bc05b80770112219a050c453095e0502037c4f90b55017e25b805f0b9a126423183cb00de0bac17d409981a2002a03ec3b7085901ce25b806f88c601f2034cb6105cd006600584f30031017623e805b89e6002a028c17f001501260bc8125023e016c063404180160344093403d82b6002a01cc1cf00171fd4091800a803302b4066400b86f21f6c01c87e100321fbc04c853f0b2a01443f587f5001601a43ef822b0fee1aa405d85e3030a06542ad89c30fd1002e3fa80690fc21f6c00587f301721f7400c87ef0fbe28144868903032e1f5c01081a501ca1c0a005c0b90fba01443f587f50cf21f8400c87ef0132059c034800b0fbe281411587d70fee27841ad80bb0d2a277c53d8341026201041c44039815a03ca00cc01901de1fd200cc03d0fbe051401c87dd07d6006201ec0490fc200e43ee8019015a026401e87d7026a017448687da80bb01443f5867d01be003c05482ab0a9e030446c86930ce9012601c87dd003201443f580990d0e1fdc02e806f0fb6058422987af02320ecc23a82b70fbd00e600c80ad0fc201443f5867d01321a1c01c87f700ba01bc3ed816101ae003c3d785670f6e0e7c1d9847708ea16443f284ab02321f7c55c83490fe6042435186c90a0a1f5c02484a713d20f8c0b184330a6501be3fb81290fc101763fb80190fc201443f5854f001e052a01cc019015a1f8402887eb0cfa026401c86690cde15342a7800f0fb624343ef805d0f1203543db89df16a2125c00e84ac80bb0dd434a80510fd6070405180a100e60f6c1ef8291043215a41d98475079a248a01cc0ad00a21fac33e810d00721f6c48687df083a115c05480f108ae11c423780d301c100e634a867d02c2003c15380a90182236433a401980de1f8401c87d700a21fac04c81010fba01743ef822b0fee02cc00c87b68167240c0d381a315ba2b7c059401981f20062080c5a30d0e240452881db012630341a581a3034e06f459682be819724040ed81bc8073048406587dd06f21f6c04c87e100a21fac11587f702020ecc01c410180a21fac33e81010cde15344ef8480820301443f5867d02021fd201cc13500a21fac1dc83bd099200e422a85c10fd207a4031403980a21fac1de84c9079a1a5433e82ad133e1acc01c88170f1102e605c87e08177152c2cf409986f21f6c04c89030241026602887eb0342026405d87ef0cfa11b407d83648177054c3fb809906f21f6c2ab85a70f521fcc3fa86a90175054e3f0837902971f6c094c22b024103961818156813302643ee80cb8fc20de405c87da813302643eb81a10fc20de43ed81f101961fcc22c8071043e0bd43db805d0fbe173c3fb825b0cd202ec3fa40cb81321f5c3f083790fb6032c3f787d70fea01743ef800715fa0c0c56f82030b31032e0bb87f481331f840d083790fb607fc3d480510fd619f407d87f304e211b43f281a70132040c024830106ba032c0578af915c23054127828e8197074c255890d13a22bc43ef80e503aa1f742258c3681331f840d083790fb607fc3d480510fd611b43f2840d01960264079c90d024102660ff87a9034e068c02887eb0e4602643c4810d0bc605a43f9827115f22b8451f83d481971f841bc87db01961f5c079812180ba1f7a079c0510fd6281448187ef034219f407987f301f705a424640f39206068402887eb140a1fbc060867d15f6163c3fb87dd11b207d4158847300c611543f440cb8fc20de43ed80cb0fe604143ef8903121a00840c8858f0fba001c3db8adf165600bc1a283ba81971f841bc87db01961f7414087f7000e1edc2e781050fbd032e14084410fed01060b687b6801f035c06580df001e0102011c121004501f6227805f00fa03cc205405180a21fd205dc00b02ce03ea028c06900a201be1bc87da80a31f7c028806f0fde19dc09187e1003e03bc0bb87d7121a240c01480bb0342068c2818483000a1fcc0a9874b071a2b841388af90b1e2b74152826280df048c3ef829900a21f8400f87b7140a0a8448180290fae06940a480050e661d2c0a580178532009c1a182cd03ca01bc00b824b02521a9c183414582321f6a028c7f5028a16f43f0805101731fd42c780b880a31fd40a280510fba16f43f0801f0f6e059400387d682cb16f43f080290fea059414c80b882cb0aec03487df068e019a028c5bd0fc2) (ReplayFast.packedGroup 6 0x5e02580cf01ae005a017c02f09c614d203cc0c90032039c25e80e101ba003c0ce80f900f211541cc80c501ed026e003801880fb0044587889304560542031c0110069005622a85c1014207d407c80630029013e225804b01ce01f402780a4803300f458787d3003200c202dc05b090d003e03c80f9020e0324073804b033a0e64060807d014a02d407180c7001d0246025809b08fe1eac04a814c8057012c048802b0149015e35c80bc8013015c0044087810e0022051c0a3001100ee01d800880f301e40044107826a0022078c0f10011006e00d800881f7043400440f982b2002207bc141001103ce0838008819f033c00440bd817a0022076c0fb001102a60c68008808b01140044013802602a2075c4510011039e206800881c3111c00440dd88da002206ccc3d0011035e0ae8008819b0fb4004405980b20022060c0eb001101a60348008805700ac00440bb81ce0022057c2d30011029e09b8008814b267c00440a18182002204dc7af0011025e1198008812b026c00440918ad6002203fc07f0011023e2b1800881130ef4004407d8aca002203dc56d001101ce2a6800880bf05a4004405b8b920022029c3b30011012e33e8008806f002433e84550175005e00480c9081a19f41f6816901aa03ec04380cd087d002e004840d0cfa15b4005899e8027155c004c03d0022002401b8892801f032420880e3087d0026008803d1126004c4498009022a1f4c00b81ff0072213c00780928093038c0294009807a0024009889280132054004803908be045404b884e801300e4004801f800a224a004c011007a00d4004801380322c3a004c7d30012004c039801f10ce0bd425d809900b60124048805e8027007c25d80090d020be406b804b011e11f4092801302f214bc29680b501c203bc07c83b504c2097c03d821c80e7213c030c0730069007e01e803518a6007c0528115001200d406880b318a6001c03080df090e219c00f8039109e00a4528809311d605241a0834d00860b9c055827500ca0e3c302817d18150186003886701a202cc25a8051007214d442780b7012602d403040738b1e054202fc0af03da017a009c4ef00250026039880100121ee400c81fa80e70024039803d0072213c00c80a480e701cc088811480130024037c03d102900260aa8115006a16bc08181a900ea121c01e800911a2036403788b080eb09c418d400b819202d408440098976042c04c805b00a2037c29d82290a6a09741e080ed005e00fc004800a80e700e441d406b868203ca023c0a7008e03b4044406781a229f2030c34101ed017e06e82e280af15340ac810d033603c2007c557006e20541a0805f0fa6044c00c884f00d6046402180af05da015c4ea800e80bf2054003803f008705d443e40238b4e166c2da85b311c6103440a88b10046010c0e981eb03e2219c02f884f09660184214846a80c3197422d85090735017e2cd805f004616cc45885a711c60184192807680bf16cc45885a711c616d440a859b00fa01ca021c59b0b4e238c20685910b6610ec45840238b6622c42d388e30b3610342c8843b0b6622c42da88150b4e238c2cd81eb0086011402f80050046224a02fc67f037201d43cb40438b6622c42da88150b4e238c2cd87d30086224c03b801908da070c42740438b3616d440a85b31162169c471859115621f4c02f88d10086295202fc1eb081a08cc3cb80670141010e14c829710fa0bc44334037806e117c01c803d11c6213c00c87d300861104433805f000e205202fc0190129010e42785af102a16541c185a7090e00643e985ad00be22c2009c4e30976035c340800d002a004c1cd80428187032433480c3016a04ec21840db815a036a088c1a905760a64526405d8976026402e410f8132044205cc0b91275042e04c805b08f503ce30280f28213038c06880f8801704fc0054101827a002a07ec4fd0015019636f806481f31b5403240f78db20192079c6d700c903be36d806481db145c03240e98a860192071c46900c9038630d806481bb0dec03240d588360192064c46500c9030e3598064816b1ac403240b38d260192057c69500c902ae35a806481530a5c0d6408d868e133a027c2b3009d022e352810a80930bd40244089897e04ba041c6b90749014e35b805280eb10340c3406980e203a201dc54d015500de01d8c52804f00dc62940258b82141a00ec8eb00d1006601e8151004e00640b6838f004a0074243803d0712091c00f8c530cfa240c1a380b3034220540c080fb01c6039c045808311620e7c06a401d803a006600f8c53004a19f4005803d027221f414c8018803b009c00e802712160d04567826d02da2b8c5958621004a007c6298383015a002c03a815b0abe205409a808909b2109445885b3086e057c08d8505029e1b6c18486050e3e189c20a84e08113149c3cd850511620d6416140678192002a017c51100c9009e012801f18a612ac25480890151009601e88e3011a009c254801d016a05b41c78389048e0c0c3608067068e240c0d2814907761dec0458024804f00f400581430532007c629808d007a009c15e80b5015e2b7c48181a50dfe00bc3948343068a063c1dd838f010603b4087408d80ca173c033c067001501d6032800b02da2c740334027895602a40448497095602a4471845f08a6170c07083c50b2a))) (q (ReplayFast.packedGroup 5 0x243400d801f015a003c1f480088033001c40a4017802e01d2002c0510031000e0018004801700a4005401b802e03fa009c0330015004600b8170801f047400c4009879a0022006c59b0011001e00c8007001900060018009000200440028487004e006c0104001801e00040568901057a0a6419a40018006121c00780130022001441b87fb003a0002008c011001e20ec00880da8027016c00c800900be041c038811703fa0404042400f807a121c009800f00c60074011801b8032037c02f80470035008e0048021879a007e00c84b500cd00760018026802700f4009800f003a01bc0008866803b000c00780270022002400c82fd1076200442a8015181a014453140018012121c06f8001068229740584015896a0062009c0110006121c02f805b00e202ec007801301ea01a406f80271125004e00c8009020e015401680e50441003e0088003003d002e62980038032003c01c8003003200f404c804b08be014c25e801d16c602e461d80fd08ae002a001c0090032005c1e680030b461a1c22f803d109e0c4400a8012803b006425e80d880070064004802300c6117c01e884f102a01141e6800300272efc4334003802e30cc5288901003a00843938741017e000c00940238032121c025803d102a016c08380af13be043a00bc10300310056065800880030024000860501a203ba007c04b0081002e29b807301e20242004c03d0072005400b800b000e00240088c5302060b24427801f001e121c01a8023102a09c403a838f034e068c57c8029028e305437f87390e8e05c4036808104c5005600880090029005e01e80390019003e066800e802b009c01a400d80220032007c0d30cb2039c06a80df0152030a006c84f00c2219a005c01100ee002601e800b0012006425d804b0216017404484c900290026005809b00322c3c008807d001a00d400482c90206121c40a802310fa09c4486838f02de2b74046890306321c4c3a48c1500421e2c131809d013e0134045860f05ad0026064804b01ce0354066808700be03b423c8431018603ec004804f07310036064804b01ce0abc01b80ab0cea005401d80fb00fe0032005cb0f00fa006402580e710ce005c25d803110fa163c44980e9031200bc01580fb0016003c07c808f004a1e5a018c019097603240738057009200ae03f809515e5005e587801710fa219c2c78030802f01f400b88ed10ce2c3c06480ab0056205403c88b10256224c2af809300d60b5a024c0e70032032425d8057009603ec02480a500f601640d085c114a2028c3ca4057809611540418057014e1022015c04b01ce03ac04b810701e604140158083072d) (q (ReplayFast.packedGroup 1 0x20541388af9002e2b841a08147016e305406880b3016a1ce403280110c0a2a62002c06300060014000884f0026006457c801501a200fc299887d0086) (ReplayFast.packedGroup 0 0x1c803d0002018c0068007109e002c0098003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479641 : (runProg 6 (evenMask 217) (s2479641,get4 s2479641 0) p2479641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h3 h14 h22 h28 h33 h58 h60 h62 h64 h94 h107 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479641 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,Z971,(R u101 Z1891 101),Z2798⟩,⟨⟨(R u7 Z339 7),Z4066,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1215,Z2168,(R u121 Z2982 121)⟩,⟨Z540,(R Z1446 u124 124),Z2375,Z3321⟩,⟨Z799,Z1603,Z2630,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4004 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,(R u101 Z1938 101),Z2859⟩,⟨⟨(R u65 Z415 65),Z4096,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1250 57),Z2238,(R u57 Z3117 57)⟩,⟨Z596,(R u94 Z1535 94),Z2435,Z3390⟩,⟨Z864,Z1726,(R u60 Z2655 60),Z3910⟩⟩,⟨⟨⟨Z155,Z4023,Z155,Z155⟩,Z1125,Z2051,(R u57 Z2919 57)⟩,⟨⟨Z467,Z4125,Z467,Z467⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z2275 u124 124),Z3211⟩,⟨Z705,Z1553,(R u57 Z2493 57),Z3491⟩,⟨Z904,Z1761,Z2679,Z3944⟩⟩,⟨⟨⟨Z188,Z4043,Z188,Z188⟩,(R u71 Z1172 71),Z2126,(R u121 Z2935 121)⟩,⟨⟨Z487,Z4154,Z487,Z487⟩,Z1388,(R (R Z2354 u14 14) u62 62),Z3292⟩,⟨(R u71 Z751 71),Z1579,Z2577,Z3644⟩,⟨Z935,(R Z1843 u164 164),Z2748,(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1898 101),Z2813⟩,⟨⟨(R u7 Z343 7),Z4070,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1224,(R u107 Z2214 107),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z557,(R (R Z1470 u30 30) u157 157),Z2392,Z3325⟩,⟨Z803,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2643,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4008 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R u37 (R u7 Z1974 7) 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z430 65),Z4105,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1268 121),(R u60 Z2242 60),(R u121 Z3132 121)⟩,⟨(R (R Z621 u5 5) u14 14),(R u94 Z1539 94),(R (R Z2460 u64 64) u176 176),Z3424⟩,⟨Z879,(R Z1734 u33 33),Z2659,Z3920⟩⟩,⟨⟨⟨Z161,Z4028,Z161,Z161⟩,(R u7 Z1139 7),Z2059,(R u57 Z2923 57)⟩,⟨⟨Z473,Z4133,Z473,Z473⟩,Z1341,(R u101 Z2304 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z714 7),Z1557,(R Z2511 u33 33),Z3501⟩,⟨Z909,(R (R (R Z1791 u3 3) u33 33) u43 43),Z2686,Z3949⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4049,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1187,(R (R Z2141 u58 58) u170 170),(R u121 Z2939 121)⟩,⟨⟨Z499,(R Z4160 u62 62),Z499,Z499⟩,Z1392,Z2361,Z3299⟩,⟨Z775,Z1585,Z2590,Z3661⟩,⟨Z945,Z1851,Z2781,(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,(R u37 Z1910 37),Z2833⟩,⟨⟨(R u71 Z367 71),Z4075,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1229,(R u107 Z2220 107),(R u121 Z3036 121)⟩,⟨(R (R Z572 u28 28) u140 140),Z1499,Z2411,Z3352⟩,⟨Z811,(R u94 Z1634 94),Z2647,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4013 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1058,(R u101 (R u71 Z2000 71) 101),Z2889⟩,⟨⟨Z444,(R Z4112 u62 62),Z444,Z444⟩,(R u121 Z1276 121),(R u107 Z2253 107),(R u121 Z3142 121)⟩,⟨(R Z646 u69 69),(R u94 Z1543 94),Z2482,Z3443⟩,⟨Z891,Z1751,Z2663,Z3932⟩⟩,⟨⟨⟨Z179,Z4033,Z179,Z179⟩,(R u7 Z1148 7),(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z479,(R Z4138 u62 62),Z479,Z479⟩,(R (R Z1365 u28 28) u155 155),(R u101 Z2317 101),Z3251⟩,⟨(R u71 Z736 71),Z1562,(R u121 Z2525 121),Z3547⟩,⟨Z916,Z1822,(R Z2695 u124 124),Z3956⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4054,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1200,Z2150,(R u121 Z2943 121)⟩,⟨⟨Z522,(R Z4167 u62 62),Z522,Z522⟩,Z1425,Z2367,Z3306⟩,⟨(R Z780 u14 14),Z1590,Z2594,Z3670⟩,⟨Z952,Z1865,Z2790,(R Z3975 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3999 u22 22),Z35,Z35⟩,Z1005,(R u101 Z1933 101),Z2843⟩,⟨⟨Z387,Z4083,Z387,Z387⟩,(R u57 Z1242 57),Z2234,(R u121 Z3040 121)⟩,⟨Z589,(R u94 Z1531 94),(R u107 Z2420 107),Z3384⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),Z2651,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4018,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u94 Z1107 94),Z2029,Z2908⟩,⟨⟨Z456,Z4118,Z456,Z456⟩,Z1288,Z2260,(R u121 Z3150 121)⟩,⟨(R u94 Z692 94),(R u94 Z1547 94),Z2486,Z3471⟩,⟨Z899,Z1755,(R u60 Z2667 60),Z3940⟩⟩,⟨⟨⟨Z183,Z4038,Z183,Z183⟩,(R u71 Z1163 71),(R u121 (R u107 Z2102 107) 121),(R u121 Z2931 121)⟩,⟨⟨Z483,Z4149,Z483,Z483⟩,Z1378,Z2329,Z3260⟩,⟨(R u71 Z745 71),Z1568,Z2560,Z3613⟩,⟨Z924,(R Z1839 u164 164),(R u37 Z2716 37),(R (R Z3961 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4059,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1206 u22 22),Z2164,(R u121 Z2978 121)⟩,⟨(R u107 Z529 107),Z1434,Z2371,(R Z3316 u124 124)⟩,⟨Z791,Z1595,(R Z2618 u179 179),Z3746⟩,⟨Z964,Z1870,Z2794,(R Z3980 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3986,(R u1 Z15 1),(R u1 Z15 1)⟩,Z982,(R u101 Z1892 101),Z2799⟩,⟨⟨(R u7 Z340 7),Z4067,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1219,Z2169,Z2999⟩,⟨Z546,Z1447,Z2379,Z3322⟩,⟨Z800,Z1606,Z2639,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4005 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,(R u37 (R u7 Z1962 7) 37),Z2863⟩,⟨⟨(R u65 Z418 65),(R Z4100 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1251 57),(R u60 Z2239 60),(R u57 Z3118 57)⟩,⟨Z597,(R u94 Z1536 94),Z2439,Z3412⟩,⟨Z866,Z1728,(R u60 Z2656 60),Z3914⟩⟩,⟨⟨⟨Z156,Z4024,Z156,Z156⟩,(R u7 Z1132 7),Z2054,(R u57 Z2920 57)⟩,⟨⟨Z469,(R Z4128 u62 62),Z469,Z469⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2276,Z3226⟩,⟨(R u7 Z707 7),Z1554,(R u57 Z2497 57),Z3493⟩,⟨Z905,Z1763,Z2680,Z3945⟩⟩,⟨⟨⟨Z189,Z4044,Z189,Z189⟩,(R u71 Z1174 71),Z2135,(R u121 Z2936 121)⟩,⟨⟨Z491,(R Z4156 u62 62),Z491,Z491⟩,Z1389,Z2356,Z3293⟩,⟨Z758,Z1580,Z2583,Z3645⟩,⟨(R Z938 u3 3),(R Z1844 u164 164),Z2753,(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1899 101),Z2815⟩,⟨⟨(R u7 Z344 7),Z4072,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1225,(R u107 Z2217 107),(R u57 Z3010 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1471 u30 30) u157 157),(R Z2404 u43 43),Z3327⟩,⟨Z804,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2644,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4010 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1046 u5 5) u22 22),(R u101 (R u71 Z1988 71) 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z436,Z4107,Z436,Z436⟩,(R u121 Z1270 121),(R u60 Z2243 60),(R u121 Z3136 121)⟩,⟨Z626,(R u94 Z1540 94),(R (R Z2461 u64 64) u176 176),Z3425⟩,⟨Z884,(R Z1735 u33 33),Z2660,Z3922⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4029,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u7 Z1141 7),Z2061,(R u57 Z2924 57)⟩,⟨⟨Z476,Z4134,Z476,Z476⟩,Z1358,(R u101 Z2310 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z722 7),Z1558,(R u121 Z2516 121),Z3505⟩,⟨Z910,(R u107 Z1799 107),Z2689,Z3951⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4050,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1189,(R (R Z2143 u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4161,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,Z1393,Z2362,Z3300⟩,⟨Z776,Z1586,Z2591,Z3663⟩,⟨Z947,Z1853,Z2784,(R Z3971 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1002,(R u37 Z1911 37),Z2834⟩,⟨⟨(R u71 Z368 71),(R Z4077 u62 62),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1231,(R u107 Z2221 107),(R u121 (R u107 Z3037 107) 121)⟩,⟨Z577,(R u94 Z1528 94),(R u107 Z2414 107),Z3353⟩,⟨(R u1 Z814 1),(R u94 Z1636 94),Z2648,Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4015 u22 22) u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1070 u69 69),Z2011,Z2892⟩,⟨⟨Z450,Z4113,Z450,Z450⟩,(R u121 Z1277 121),(R u107 Z2254 107),(R u121 Z3143 121)⟩,⟨(R Z649 u69 69),(R u94 Z1544 94),Z2483,Z3445⟩,⟨Z892,Z1752,(R u60 Z2664 60),(R Z3936 u62 62)⟩⟩,⟨⟨⟨Z180,Z4034,Z180,Z180⟩,(R u7 Z1149 7),(R u121 (R u107 Z2093 107) 121),(R u57 Z2928 57)⟩,⟨⟨Z480,Z4139,Z480,Z480⟩,Z1368,(R u101 Z2320 101),Z3253⟩,⟨(R u71 Z739 71),Z1563,(R u121 Z2529 121),Z3548⟩,⟨Z917,Z1825,(R Z2698 u124 124),(R Z3958 u62 62)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4055,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1201,Z2152,(R u121 Z2944 121)⟩,⟨(R u107 Z523 107),Z1426,Z2368,Z3310⟩,⟨Z785,Z1591,Z2613,Z3690⟩,⟨Z954,Z1867,Z2791,(R Z3976 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4000 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1012,(R u101 Z1934 101),Z2847⟩,⟨⟨(R u1 Z389 1),Z4086,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1244 57),(R u60 Z2235 60),(R u121 (R u107 Z3041 107) 121)⟩,⟨Z593,(R u94 Z1532 94),(R u107 Z2421 107),Z3385⟩,⟨(R u65 Z851 65),(R u101 (R u65 Z1703 65) 101),(R u60 Z2652 60),Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4019,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u94 Z1113 94),Z2033,Z2909⟩,⟨⟨Z460,Z4120,Z460,Z460⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2262,(R u94 Z3193 94)⟩,⟨(R u94 Z694 94),(R u94 Z1548 94),Z2487,Z3472⟩,⟨Z901,Z1757,Z2674,(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R u71 Z1165 71),(R u121 (R u107 Z2106 107) 121),(R u121 Z2932 121)⟩,⟨⟨Z484,(R Z4151 u62 62),Z484,Z484⟩,Z1381,Z2330,Z3261⟩,⟨(R u71 Z746 71),Z1569,(R (R Z2562 u58 58) u178 178),Z3632⟩,⟨Z926,(R Z1840 u164 164),(R u37 Z2719 37),(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4061,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1209,Z2165,(R u121 Z2979 121)⟩,⟨Z531,Z1437,Z2372,Z3317⟩,⟨Z794,Z1597,(R Z2619 u179 179),Z3753⟩,⟨Z966,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2795,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3987,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1895 101),Z2806⟩,⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1220,(R u107 Z2201 107),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z547,(R (R Z1468 u30 30) u157 157),Z2382,Z3323⟩,⟨Z801,Z1614,Z2641,Z3810⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4006 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1021,(R u37 (R u7 Z1971 7) 37),Z2875⟩,⟨⟨(R u65 Z422 65),Z4102,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1253 57),(R u60 Z2240 60),(R u57 Z3123 57)⟩,⟨Z598,(R u94 Z1537 94),(R (R Z2456 u64 64) u176 176),Z3413⟩,⟨Z873,Z1729,Z2657,Z3916⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,(R u7 Z1135 7),Z2055,(R u57 Z2921 57)⟩,⟨⟨Z470,(R Z4129 u62 62),Z470,Z470⟩,(R u94 Z1331 94),(R u37 Z2278 37),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z710 7),Z1555,(R u57 Z2499 57),Z3495⟩,⟨Z906,Z1765,Z2683,Z3947⟩⟩,⟨⟨⟨Z190,Z4046,Z190,Z190⟩,(R u71 Z1175 71),(R (R Z2138 u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z493,Z4157,Z493,Z493⟩,Z1390,Z2358,Z3294⟩,⟨Z764,Z1583,Z2588,Z3647⟩,⟨(R Z940 u3 3),Z1847,(R (R Z2777 u22 22) u62 62),(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,Z997,(R u101 (R Z1904 u69 69) 101),Z2817⟩,⟨⟨(R u71 Z365 71),Z4073,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1226,(R u107 Z2218 107),(R u57 Z3012 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1472 u30 30) u157 157),(R Z2408 u43 43),Z3328⟩,⟨Z806,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2645,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4011 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,(R u101 (R u71 Z1997 71) 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z440,Z4108,Z440,Z440⟩,(R u121 Z1271 121),(R u107 Z2250 107),(R u121 Z3137 121)⟩,⟨Z637,(R u94 Z1541 94),Z2465,Z3427⟩,⟨(R Z887 u22 22),(R Z1737 u33 33),(R u60 Z2661 60),Z3926⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4030,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u7 Z1145 7),Z2064,(R u57 Z2925 57)⟩,⟨⟨Z477,Z4135,Z477,Z477⟩,(R (R Z1363 u28 28) u155 155),(R u101 Z2313 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z723 7),Z1559,(R u121 Z2519 121),Z3524⟩,⟨Z912,Z1814,Z2692,Z3953⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4052,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1191,Z2145,(R u121 Z2941 121)⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4163 u62 62),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,Z1422,Z2365,Z3304⟩,⟨Z777,Z1588,Z2592,Z3665⟩,⟨Z948,Z1854,Z2786,(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3997 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1003,(R u37 Z1913 37),Z2837⟩,⟨⟨(R u71 Z369 71),Z4078,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1235,(R u107 Z2222 107),(R u121 Z3038 121)⟩,⟨Z579,(R u94 Z1529 94),(R u107 Z2415 107),Z3359⟩,⟨(R u1 Z817 1),Z1657,(R u60 Z2649 60),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z87,(R Z4016 u22 22),Z87,Z87⟩,(R Z1073 u69 69),Z2023,Z2906⟩,⟨⟨Z454,Z4114,Z454,Z454⟩,(R u121 Z1279 121),(R u107 Z2256 107),(R u121 Z3144 121)⟩,⟨(R Z651 u69 69),(R u94 Z1545 94),Z2484,Z3469⟩,⟨Z894,Z1753,(R u60 Z2665 60),Z3938⟩⟩,⟨⟨⟨Z181,Z4035,Z181,Z181⟩,(R u71 Z1158 71),(R u121 Z2096 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z481,Z4147,Z481,Z481⟩,Z1372,(R u101 Z2322 101),Z3258⟩,⟨(R u71 Z740 71),Z1564,(R u121 Z2532 121),Z3551⟩,⟨Z919,Z1830,(R u37 Z2703 37),Z3959⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4056,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1202,Z2158,(R u121 Z2945 121)⟩,⟨Z525,Z1428,Z2369,(R Z3311 u124 124)⟩,⟨Z788,Z1592,(R Z2615 u179 179),Z3691⟩,⟨Z958,Z1868,Z2792,(R (R Z3978 u14 14) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4001 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1017,(R u101 Z1936 101),Z2850⟩,⟨⟨(R u1 Z392 1),Z4090,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1245 57),Z2236,Z3105⟩,⟨Z594,(R u94 Z1533 94),(R u107 Z2427 107),Z3386⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1704 65) 101),Z2653,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4021,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 Z1120 94),Z2049,Z2910⟩,⟨⟨(R Z461 u14 14),Z4121,(R Z461 u14 14),(R Z461 u14 14)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2264,(R u94 Z3199 94)⟩,⟨(R u94 Z695 94),(R u94 Z1550 94),Z2488,Z3488⟩,⟨Z902,Z1758,Z2676,Z3942⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,(R u71 Z1167 71),(R u121 Z2109 121),(R u121 Z2933 121)⟩,⟨⟨Z485,Z4152,Z485,Z485⟩,Z1384,Z2340,Z3262⟩,⟨(R u71 Z748 71),Z1571,(R (R Z2563 u58 58) u178 178),Z3635⟩,⟨Z928,(R Z1841 u164 164),(R u101 Z2738 101),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4063 u62 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,Z2166,(R u121 Z2980 121)⟩,⟨(R u107 Z535 107),(R Z1442 u124 124),Z2373,Z3318⟩,⟨Z795,Z1598,Z2626,Z3754⟩,⟨Z969,(R u101 Z1889 101),Z2796,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1896 101),Z2811⟩,⟨⟨(R u7 Z342 7),Z4069,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1221,(R u107 Z2203 107),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z548,(R (R Z1469 u30 30) u157 157),Z2385,Z3324⟩,⟨Z802,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2642,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4007 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1022,(R u37 (R u7 Z1973 7) 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),Z4103,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1265 121),Z2241,(R u57 Z3124 57)⟩,⟨Z599,(R u94 Z1538 94),(R (R Z2458 u64 64) u176 176),Z3415⟩,⟨Z878,Z1732,(R u60 Z2658 60),Z3919⟩⟩,⟨⟨⟨Z160,Z4027,Z160,Z160⟩,(R u7 Z1137 7),Z2056,(R u57 Z2922 57)⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,Z1338,(R u37 Z2291 37),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z713 7),Z1556,(R u57 Z2503 57),Z3500⟩,⟨Z908,(R (R (R Z1787 u3 3) u33 33) u43 43),Z2685,Z3948⟩⟩,⟨⟨⟨Z290,(R Z4048 u62 62),Z290,Z290⟩,Z1182,(R (R Z2140 u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z496,Z4158,Z496,Z496⟩,Z1391,Z2359,Z3298⟩,⟨Z768,Z1584,Z2589,Z3651⟩,⟨(R Z943 u3 3),Z1848,Z2780,(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,(R u37 Z1908 37),Z2832⟩,⟨⟨(R u71 Z366 71),Z4074,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1227,(R u107 Z2219 107),(R u57 Z3014 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R u94 Z1474 94),(R u107 Z2409 107),Z3351⟩,⟨Z808,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2646,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4012 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1056,(R u101 (R u71 Z1999 71) 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z443,Z4110,Z443,Z443⟩,(R u121 Z1274 121),(R u107 Z2251 107),(R u121 Z3138 121)⟩,⟨Z638,(R u94 Z1542 94),Z2477,Z3430⟩,⟨(R Z889 u22 22),Z1750,(R u60 Z2662 60),Z3928⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4032 u62 62),(R Z164 u3 3),(R Z164 u3 3)⟩,(R u7 Z1146 7),(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨Z478,Z4136,Z478,Z478⟩,(R (R Z1364 u28 28) u155 155),(R u101 Z2316 101),Z3240⟩,⟨(R u7 Z725 7),Z1560,(R u121 Z2523 121),Z3545⟩,⟨Z915,Z1818,(R Z2694 u124 124),Z3954⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4053,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1199,Z2147,(R u121 Z2942 121)⟩,⟨⟨Z520,Z4164,Z520,Z520⟩,Z1423,Z2366,Z3305⟩,⟨Z778,Z1589,Z2593,Z3666⟩,⟨Z950,Z1860,Z2788,(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1004,(R u101 Z1932 101),Z2841⟩,⟨⟨(R u71 Z370 71),Z4080,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1239 57),Z2223,(R u121 (R u107 Z3039 107) 121)⟩,⟨Z586,(R u94 Z1530 94),Z2418,Z3382⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),Z2650,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4017,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u94 Z1104 94),Z2028,Z2907⟩,⟨⟨Z455,Z4115,Z455,Z455⟩,(R u121 Z1280 121),(R u107 Z2258 107),(R u121 Z3149 121)⟩,⟨(R u94 Z690 94),(R u94 Z1546 94),Z2485,Z3470⟩,⟨Z897,Z1754,Z2666,(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z182,Z4037,Z182,Z182⟩,(R u71 Z1161 71),(R u121 Z2100 121),(R u121 Z2930 121)⟩,⟨⟨Z482,Z4148,Z482,Z482⟩,Z1373,Z2325,Z3259⟩,⟨(R u71 Z742 71),Z1566,Z2541,Z3610⟩,⟨Z922,Z1831,(R u37 Z2712 37),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4058,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1205 u22 22),Z2161,(R u121 Z2977 121)⟩,⟨(R u107 Z526 107),Z1432,Z2370,(R Z3313 u124 124)⟩,⟨Z790,Z1594,(R Z2616 u179 179),Z3743⟩,⟨Z961,Z1869,Z2793,(R Z3979 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4002 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,(R u101 Z1937 101),Z2858⟩,⟨⟨(R u1 Z396 1),Z4092,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1248 57),(R u60 Z2237 60),(R u57 Z3116 57)⟩,⟨Z595,(R u94 Z1534 94),Z2432,Z3388⟩,⟨Z859,Z1712,Z2654,Z3908⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,(R u94 Z1122 94),Z2050,Z2911⟩,⟨⟨(R Z462 u14 14),Z4124,(R Z462 u14 14),(R Z462 u14 14)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2267,Z3205⟩,⟨Z700,(R u94 Z1551 94),(R u57 Z2490 57),Z3489⟩,⟨Z903,Z1760,Z2677,Z3943⟩⟩,⟨⟨⟨Z187,Z4041,Z187,Z187⟩,(R u71 Z1169 71),Z2117,(R u121 Z2934 121)⟩,⟨⟨Z486,Z4153,Z486,Z486⟩,Z1385,(R (R Z2353 u14 14) u62 62),Z3263⟩,⟨(R u71 Z749 71),Z1572,(R (R Z2565 u58 58) u178 178),Z3641⟩,⟨Z932,(R Z1842 u164 164),(R u101 Z2742 101),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z334,Z4064,Z334,Z334⟩,Z1213,Z2167,(R u121 Z2981 121)⟩,⟨(R u107 Z538 107),(R Z1444 u124 124),Z2374,Z3319⟩,⟨Z797,Z1600,Z2627,Z3756⟩,⟨Z970,(R u101 Z1890 101),Z2797,Z3983⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479641 ok2479641)
