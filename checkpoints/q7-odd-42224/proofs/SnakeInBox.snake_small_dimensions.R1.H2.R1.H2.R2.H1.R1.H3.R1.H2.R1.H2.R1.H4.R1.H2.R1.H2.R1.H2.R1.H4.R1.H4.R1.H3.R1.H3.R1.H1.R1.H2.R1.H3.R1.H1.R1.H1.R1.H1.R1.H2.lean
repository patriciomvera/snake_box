import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2479641 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304358904001) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 138552693194836) (lf 125905424130211) (lf 125905424130211)) (lf 1614019) (lf 9445746396616225063072)) (node (node (lf 112711552966797) (lf 3260743) (lf 112711552966797) (lf 112711552966797)) (lf 8560081976655523119240) (lf 1794255) (lf 57731273269289)) (node (node (lf 117108257235077) (lf 131951596797976) (lf 117108257235077) (lf 117108257235077)) (lf 132503030800529) (lf 51133264076821) (lf 62129856929895)) (node (node (lf 1302559) (lf 12483739702) (lf 1302559) (lf 1302559)) (lf 12953542837) (lf 14698569883) (lf 2056371))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 30239321546787) (lf 139654889193596) (lf 30239321546787) (lf 30239321546787)) (lf 125908377215173) (lf 59930162520101)) (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 14832738501) (lf 132506789388489)) (node (node (lf 87421443301523) (lf 16107405424) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 9003002018649834406084) (lf 131407411994799)) (node (node (lf 14966841503) (lf 1695930) (lf 14966841503) (lf 14966841503)) (lf 12148121757) (lf 123709890977949) (lf 2056315))) (node (node (node (lf 1368199) (lf 3326229) (lf 1368199) (lf 1368199)) (lf 100617059360931) (lf 40136939708425) (lf 9003056068993060733092)) (node (node (lf 14027071633) (lf 3342703) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 62128917192781) (lf 16040943787)) (node (node (lf 119307280507029) (lf 131952670539816) (lf 119307280507029) (lf 119307280507029)) (lf 34088551858214) (lf 729173) (lf 508967238012370992)) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (lf 11732696719620923834398) (lf 1826911) (lf 68727732019293))) (node (node (node (lf 92919001325701) (lf 3178801) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277356552) (lf 8560262142083443769540) (lf 9076870068535266394310)) (node (node (lf 46730922074131) (lf 15033491552) (lf 46730922074131) (lf 46730922074131)) (lf 62125695639569) (lf 8855446076609906966728) (lf 139104127639781)) (node (node (lf 102814874558611) (lf 16912842876) (lf 102814874558611) (lf 102814874558611)) (lf 9076653868811560468630) (lf 5973286937) (lf 1007667)) (node (node (lf 11476983971) (lf 131954818023496) (lf 11476983971) (lf 11476983971)) (lf 7084410014100092207262) (lf 53332689952801) (lf 69826438225983)))) (node (node (node (node (lf 1204357) (lf 141304224555201) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 131956428636256) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 6778806307)) (node (node (lf 253969) (lf 3195211) (lf 253969) (lf 253969)) (lf 96218878664867) (lf 1925339) (lf 7047258185)) (node (node (lf 117110136283269) (lf 12080873524) (lf 117110136283269) (lf 117110136283269)) (lf 3557187619) (lf 414379549934632980) (lf 69826572574767)) (node (node (lf 4228112407) (lf 12214460470) (lf 4228112407) (lf 4228112407)) (lf 12550840493) (lf 53332555817045) (lf 9224480056518695862450))) (node (node (node (lf 10000343173) (lf 3178761) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 117111747289221) (lf 486445941139456068)) (node (node (lf 3288473609) (lf 3277151) (lf 3288473609) (lf 3288473609)) (lf 11611185293) (lf 14832738445) (lf 1080992019110461640)) (node (node (lf 711652314142883974) (lf 98967321215016) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557179412) (lf 9003002017000365523092) (lf 9372026984762365821102)) (node (node (lf 53330676293663) (lf 15436562534) (lf 53330676293663) (lf 53330676293663)) (lf 1135012671697354924) (lf 123709890928845) (lf 8523833451))) (node (node (node (lf 40133852209157) (lf 3326231) (lf 40133852209157) (lf 40133852209157)) (lf 8486285992611741450374) (lf 3246987285079943315464) (lf 61029942616135)) (node (node (lf 1543675923) (lf 1278087) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 62127843385361) (lf 62129722712165)) (node (node (lf 88520954912905) (lf 12215222326) (lf 88520954912905) (lf 88520954912905)) (lf 105015642841255) (lf 6510288921) (lf 132507192074449)) (node (node (lf 106113677861009) (lf 14228676692) (lf 106113677861009) (lf 106113677861009)) (lf 106115691372719) (lf 6510338079) (lf 8389492828))) (node (node (node (lf 110511187435657) (lf 3326257) (lf 110511187435657) (lf 110511187435657)) (lf 128104447402149) (lf 8560262142083443769480) (lf 9076870068535266164902)) (node (node (lf 46732801155093) (lf 16912539772) (lf 46732801155093) (lf 46732801155093)) (lf 97318524526761) (lf 1728595) (lf 132507057823949)) (node (node (lf 120407194820755) (lf 105565196386356) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 123709622395033) (lf 67076786634802)) (node (node (lf 1351717) (lf 15033172047) (lf 1351717) (lf 1351717)) (lf 35738356162593) (lf 436900846807679008) (lf 69826371108926)))) (node (node (node (node (lf 1335431) (lf 1157564759124213952) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 131956697071716) (lf 125906229469349) (lf 125906229469349)) (lf 55530236715013) (lf 15504023779)) (node (node (lf 647199) (lf 3342667) (lf 647199) (lf 647199)) (lf 129205167038635) (lf 6241787981) (lf 62129453998121)) (node (node (lf 30238247673875) (lf 1597596) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 119311307530389) (lf 110621361578709332567638062)) (node (node (lf 10805829783) (lf 125356540198966) (lf 10805829783) (lf 10805829783)) (lf 16980074669) (lf 68725987057749) (lf 16443547861))) (node (node (node (lf 11074117765) (lf 3162383) (lf 11074117765) (lf 11074117765)) (lf 10847144907794660253730) (lf 8412670172895966150788) (lf 130307766132963)) (node (node (lf 5436219409) (lf 3178861) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 778319) (lf 7315742819)) (node (node (lf 13745439023113) (lf 13087604776) (lf 13745439023113) (lf 13745439023113)) (lf 101716973740181) (lf 6375923735) (lf 62129856946257)) (node (node (lf 53330676293649) (lf 13087801408) (lf 53330676293649) (lf 53330676293649)) (lf 1564735) (lf 123709890863261) (lf 16980599003))) (node (node (node (lf 40134926016521) (lf 3178789) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663461) (lf 3837319128084159954952) (lf 495453140528414790)) (node (node (lf 10134659219) (lf 12214919222) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 101553901350691461298487312) (lf 62129722662989)) (node (node (lf 6789122479188201341064) (lf 13423181896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 135802505322663) (lf 53332287332425) (lf 9445818464107210014928)) (node (node (lf 1335331) (lf 16107724912) (lf 1335331) (lf 1335331)) (lf 140200686117023) (lf 140202833862875) (lf 17249050861))) (node (node (node (lf 7379382255801213173892) (lf 3326271) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101716168335497) (lf 745551) (lf 7047274597)) (node (node (lf 99516071190675) (lf 11543969816) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607919) (lf 745555) (lf 132507057627309)) (node (node (lf 981886983952621714) (lf 13893009460) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288703129) (lf 1794139) (lf 2007251)) (node (node (lf 29139809902597) (lf 16107823216) (lf 29139809902597) (lf 29139809902597)) (lf 35738289045536) (lf 141302345474257) (lf 9445881521099733975230)))) (node (node (node (node (lf 873787397950718084) (lf 3195139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565637) (lf 138553901154406) (lf 125905692565637) (lf 125905692565637)) (lf 11953940561512800755716) (lf 15504007331)) (node (node (lf 1302673) (lf 3342673) (lf 1302673) (lf 1302673)) (lf 837765199746654370) (lf 7315628109) (lf 128108608659625)) (node (node (lf 3691192343) (lf 14228357204) (lf 3691192343) (lf 3691192343)) (lf 12550856883) (lf 121510599237829) (lf 140203907735783)) (node (node (lf 12819095707) (lf 12886425664) (lf 12819095707) (lf 12819095707)) (lf 16980123829) (lf 12839492374438441861196) (lf 17114783975))) (node (node (node (lf 13221798021) (lf 3293455) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 927851487757353094) (lf 130307766132901)) (node (node (lf 10805715081) (lf 3211631) (lf 10805715081) (lf 10805715081)) (lf 4228243495) (lf 1827023) (lf 16040960235)) (node (node (lf 396334361072549896) (lf 116559507521576) (lf 396334361072549896) (lf 396334361072549896)) (lf 1499191) (lf 51682952658966) (lf 62129722499121)) (node (node (lf 123705863954589) (lf 123158187999296) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956079) (lf 139103053717661) (lf 17114816699))) (node (node (node (lf 9740205152083120300036) (lf 3227943) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 57727649128485) (lf 119311039013061) (lf 495452590436827174)) (node (node (lf 14161240211) (lf 13422878792) (lf 14161240211) (lf 14161240211)) (lf 62125695688745) (lf 132506252353737) (lf 13429788191944845590604)) (node (node (lf 7969822190145161576584) (lf 15033794656) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651925158) (lf 48933972287513) (lf 9445818464106941382832)) (node (node (lf 11208532131) (lf 116561655005256) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 1144036915530023070) (lf 2089087))) (node (node (node (lf 95118293082253) (lf 3227973) (lf 95118293082253) (lf 95118293082253)) (lf 128104984289445) (lf 1695949) (lf 62129454243913)) (node (node (lf 86321931657349) (lf 109961363914776) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607917) (lf 14698569875) (lf 139104127393965)) (node (node (lf 10537312397) (lf 126455917625396) (lf 10537312397) (lf 10537312397)) (lf 864792845495992472) (lf 14967087323) (lf 2023635)) (node (node (lf 10773132748219717271556) (lf 123159530176596) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 141300197744817) (lf 8302034753247350751392) (lf 141304359002353))))) (node (node (node (node (node (lf 286739) (lf 141304358772929) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 139652204838996) (lf 99517413499043) (lf 99517413499043)) (lf 1630403) (lf 1859683)) (node (node (lf 918820095555379332) (lf 3293511) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118005452542083208) (lf 1925327) (lf 7584161893)) (node (node (lf 117110136316053) (lf 138548666662936) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607889) (lf 48933972254741) (lf 69826572574827)) (node (node (lf 2214846487) (lf 105565330604086) (lf 2214846487) (lf 2214846487)) (lf 12953542829) (lf 16846119067) (lf 1859795))) (node (node (node (lf 2483200005) (lf 3293443) (lf 2483200005) (lf 2483200005)) (lf 56627600613411) (lf 117111478853765) (lf 59930430971941)) (node (node (lf 927837191354318982) (lf 3293533) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686315) (lf 15906480325) (lf 132506789388457)) (node (node (lf 100615582834835) (lf 16912711804) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 8117540287063797563540) (lf 140203773452463)) (node (node (lf 1318945) (lf 14228602964) (lf 1318945) (lf 1318945)) (lf 16980025517) (lf 139103053766869) (lf 8523849851))) (node (node (node (lf 1630343) (lf 3211543) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 44535120453641) (lf 9003074083391570215076)) (node (node (lf 14027202705) (lf 3252619) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 53331750395921) (lf 15772442795)) (node (node (lf 88520954929289) (lf 138549740404776) (lf 88520954929289) (lf 88520954929289)) (lf 34088551858198) (lf 5973385241) (lf 508966138500743216)) (node (node (lf 123705863938201) (lf 139650862661696) (lf 123705863938201) (lf 123705863938201)) (lf 11732696719070564040734) (lf 6510338139) (lf 68727664902236))) (node (node (node (lf 110511187370117) (lf 3244337) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824421) (lf 7969930299079227113608) (lf 9076870068535266394278)) (node (node (lf 46732801122323) (lf 15301927012) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446929) (lf 8265082710607389065360) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 17047060606) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 123709622493385) (lf 811091)) (node (node (lf 15235080355) (lf 138551887888456) (lf 15235080355) (lf 15235080355)) (lf 9371810785588751483038) (lf 53332555735073) (lf 69827176546398)))) (node (node (node (node (lf 1335429) (lf 141303419248833) (lf 1335429) (lf 1335429)) (node (lf 95119098552453) (lf 138553498501216) (lf 95119098552453) (lf 95119098552453)) (lf 55530505183301) (lf 7181492323)) (node (node (lf 385041) (lf 3244363) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 1053962173398220994) (lf 7047258153)) (node (node (lf 6641530511650192507012) (lf 12215091254) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 396363501956268052) (lf 69826438324327)) (node (node (lf 6375596055) (lf 13893025846) (lf 6375596055) (lf 6375596055)) (lf 12550840477) (lf 68725987057755) (lf 16980549861))) (node (node (node (lf 11074084997) (lf 3211529) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 125908377182341) (lf 486445941139456036)) (node (node (lf 5435957257) (lf 3318163) (lf 5435957257) (lf 5435957257)) (lf 15906218149) (lf 8707854109071898083468) (lf 1080992019110232232)) (node (node (lf 819742003734659206) (lf 100066832859176) (lf 819742003734659206) (lf 819742003734659206)) (lf 29140413874196) (lf 9003002018649834291348) (lf 9372026984762097385646)) (node (node (lf 35736342700049) (lf 16107651184) (lf 35736342700049) (lf 35736342700049)) (lf 1135012671697354908) (lf 139103322218709) (lf 8523833435))) (node (node (node (lf 40134925950981) (lf 3178785) (lf 40134925950981) (lf 40134925950981)) (lf 8486322024707362447494) (lf 3837283095438648967176) (lf 61029808365639)) (node (node (lf 3422724115) (lf 11275395112) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 62128917192721) (lf 68727060930667)) (node (node (lf 101715094446217) (lf 1523884) (lf 101715094446217) (lf 101715094446217)) (lf 105015642841239) (lf 729161) (lf 132507192074417)) (node (node (lf 123705863905425) (lf 15033983072) (lf 123705863905425) (lf 123705863905425)) (lf 106115691372703) (lf 8523604059) (lf 17249050875))) (node (node (node (lf 110512261177481) (lf 3211583) (lf 110512261177481) (lf 110512261177481)) (lf 101716705222823) (lf 8560262142083443753096) (lf 9076870067985174806694)) (node (node (lf 46732801122309) (lf 17046757502) (lf 46732801122309) (lf 46732801122309)) (lf 132503030849709) (lf 696403) (lf 132507057823917)) (node (node (lf 120409073868947) (lf 13087703092) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 123159866671304) (lf 2023669)) (node (node (lf 29139809902627) (lf 15301640271) (lf 29139809902627) (lf 29139809902627)) (lf 4362584112) (lf 436899747296051232) (lf 140203773386943)))) (node (node (node (node (lf 1335443) (lf 1157563658807279808) (lf 1335443) (lf 1335443)) (node (lf 125905424130181) (lf 138553766936676) (lf 125905424130181) (lf 125905424130181)) (lf 55531042086981) (lf 15772459235)) (node (node (lf 647215) (lf 3178833) (lf 647215) (lf 647215)) (lf 102816082649251) (lf 7315529805) (lf 7047028777)) (node (node (lf 1677910035) (lf 13423050824) (lf 1677910035) (lf 1677910035)) (lf 12550840499) (lf 121510330785989) (lf 110621361574202983892762670)) (node (node (lf 12819112095) (lf 126456051843126) (lf 12819112095) (lf 12819112095)) (lf 16980074653) (lf 68725987057741) (lf 16443547829))) (node (node (node (lf 13221601413) (lf 3211535) (lf 13221601413) (lf 13221601413)) (lf 10847144912193109418018) (lf 1630279) (lf 125909316706469)) (node (node (lf 9731940489) (lf 3195245) (lf 9731940489) (lf 9731940489)) (lf 4228259887) (lf 909391) (lf 8255283307)) (node (node (lf 18143619751945) (lf 109962437656616) (lf 18143619751945) (lf 18143619751945)) (lf 12416622741) (lf 51682952757318) (lf 62129856946225)) (node (node (lf 10625612834976808763408) (lf 109964048269376) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 35738356211759) (lf 139103322218653) (lf 16980598971))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 114912455614661) (lf 495453140528414758)) (node (node (lf 10403094675) (lf 1523847) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 123709085556937) (lf 68727060930637)) (node (node (lf 7969714099905612644488) (lf 1409103) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 135802505322647) (lf 6510288981) (lf 9445818464107210014896)) (node (node (lf 2617548835) (lf 16913031292) (lf 2617548835) (lf 2617548835)) (lf 105015911309487) (lf 123710025195679) (lf 17249050845))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128105521160359) (lf 876623) (lf 57731273498697)) (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766697) (lf 679955) (lf 139104127590605)) (node (node (lf 10805813403) (lf 116560312827956) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 6376104027) (lf 2007219)) (node (node (lf 55528894308389) (lf 16912449615) (lf 55528894308389) (lf 55528894308389)) (lf 4362469408) (lf 141302345441489) (lf 9445881521099197104318)))) (node (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 139653412798566) (lf 125906229436549) (lf 125906229436549)) (lf 11953940565911115702276) (lf 15772442787)) (node (node (lf 1433745) (lf 3178845) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 14027432133) (lf 132506789404873)) (node (node (lf 3691175955) (lf 15033663584) (lf 3691175955) (lf 3691175955)) (lf 12282388643) (lf 134704738771141) (lf 132507192058031)) (node (node (lf 14966579355) (lf 1597626) (lf 14966579355) (lf 14966579355)) (lf 12953428125) (lf 12839492372788973043788) (lf 17114783927))) (node (node (node (lf 7231862348606289805445) (lf 3326223) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059377319) (lf 1035941177349128326) (lf 9003074085041039229124)) (node (node (lf 11879456905) (lf 3244399) (lf 11879456905) (lf 11879456905)) (lf 7449468967) (lf 1958095) (lf 15906726059)) (node (node (lf 396334361072533512) (lf 123156577386536) (lf 396334361072533512) (lf 396334361072533512)) (lf 34638307680279) (lf 1777753) (lf 508967238281003088)) (node (node (lf 106113677910169) (lf 125357211287616) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956063) (lf 139103053652125) (lf 16846250171))) (node (node (node (lf 84122371432581) (lf 3260711) (lf 84122371432581) (lf 84122371432581)) (lf 468400752277372964) (lf 128107132035269) (lf 131407277777063)) (node (node (lf 7748434236364146507923) (lf 1105999) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446959) (lf 123709085524113) (lf 132507057873125)) (node (node (lf 7969822190145161560200) (lf 15302230116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653869361651925142) (lf 5973385241) (lf 9445818463007429755056)) (node (node (lf 11476967587) (lf 123158724870216) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 1843297) (lf 69827243663455))) (node (node (node (lf 112710479126669) (lf 3342661) (lf 112710479126669) (lf 112710479126669)) (lf 128104447385737) (lf 1679555) (lf 62129454243881)) (node (node (lf 99516339658901) (lf 10201194520) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 981901281160872082) (lf 9298240007368015970476)) (node (node (lf 14832345237) (lf 131953475846196) (lf 14832345237) (lf 14832345237)) (lf 864792845361676440) (lf 14967070931) (lf 2023603)) (node (node (lf 10773348921001831055364) (lf 125358553464916) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 17248559289) (lf 9445746397716005191840) (lf 141304359002337))))) (node (node (node (node (node (lf 141839281831940) (lf 141304224686305) (lf 141839281831940) (lf 141839281831940)) (node (lf 125905692565667) (lf 125359358771296) (lf 125905692565667) (lf 125905692565667)) (lf 1728707) (lf 6913040483)) (node (node (lf 918828892453732493) (lf 3342663) (lf 918828892453732493) (lf 918828892453732493)) (lf 8560118009301034123400) (lf 1794243) (lf 62129454227529)) (node (node (lf 117108525670533) (lf 11275567144) (lf 117108525670533) (lf 117108525670533)) (lf 1466419) (lf 51132995510293) (lf 69826572574823)) (node (node (lf 4228128799) (lf 13087719478) (lf 4228128799) (lf 4228128799)) (lf 12953542813) (lf 9224371956933029675162) (lf 1859763))) (node (node (node (lf 4630683653) (lf 3326211) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 125907571875973) (lf 57731139018789)) (node (node (lf 1187857) (lf 3211615) (lf 1187857) (lf 1187857)) (lf 11611234469) (lf 13758931085) (lf 128108474212521)) (node (node (lf 100615985504407) (lf 17046929534) (lf 100615985504407) (lf 100615985504407)) (lf 29140480991253) (lf 9003002018649834406036) (lf 9372026984762366017742)) (node (node (lf 35736342749209) (lf 15033909344) (lf 35736342749209) (lf 35736342749209)) (lf 16980025501) (lf 121510733455517) (lf 8389615723))) (node (node (node (lf 1122313) (lf 3227927) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 48933703852041) (lf 9003074085041038983332)) (node (node (lf 7674638256168252833928) (lf 3187075) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 62128917192777) (lf 9224444023324234498218)) (node (node (lf 119307817394327) (lf 139649252048936) (lf 119307817394327) (lf 119307817394327)) (lf 30239925518358) (lf 6510288969) (lf 132507192107185)) (node (node (lf 123705863938193) (lf 13423370312) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405495) (lf 69825498701915) (lf 8389607532))) (node (node (node (lf 110512261111941) (lf 3260721) (lf 110512261111941) (lf 110512261111941)) (lf 101716168335525) (lf 8560226109437932765320) (lf 8781695141208057757862)) (node (node (lf 29138736029701) (lf 15436144742) (lf 29138736029701) (lf 29138736029701)) (lf 11216124826914795094032) (lf 8855378520966094717072) (lf 139104127639725)) (node (node (lf 120409073885339) (lf 100067638165556) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 123709622493337) (lf 811059)) (node (node (lf 15235113123) (lf 139651399532616) (lf 15235113123) (lf 15235113123)) (lf 9371810785588483047582) (lf 436900847076180048) (lf 69827176546366)))) (node (node (node (node (lf 1597573) (lf 1157564759124345056) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 139653010145376) (lf 125905692598437) (lf 125905692598437)) (lf 55531042054213) (lf 6913024035)) (node (node (lf 647185) (lf 3260747) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 1679437) (lf 7584161865)) (node (node (lf 7822230220957683957892) (lf 1523868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405347) (lf 414379549934518292) (lf 69826438291503)) (node (node (lf 6375858207) (lf 116560447045686) (lf 6375858207) (lf 6375858207)) (lf 16980074677) (lf 68725718605909) (lf 16980549845))) (node (node (node (lf 13221568645) (lf 3227913) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 7822338331541218279556) (lf 468429893160960036)) (node (node (lf 3288604689) (lf 3342687) (lf 3288604689) (lf 3288604689)) (lf 8707655931444491223180) (lf 663631) (lf 1925227)) (node (node (lf 1253401) (lf 12483625000) (lf 1253401) (lf 1253401)) (lf 29140413874196) (lf 6376071239) (lf 9372022478413690945710)) (node (node (lf 53328528744465) (lf 16912957564) (lf 53328528744465) (lf 53328528744465)) (lf 1135009372759752860) (lf 123709890928797) (lf 17114833147))) (node (node (node (lf 22541666230281) (lf 3244321) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 3837319124235667931144) (lf 61029808365607)) (node (node (lf 5570207763) (lf 1409159) (lf 5570207763) (lf 5570207763)) (lf 12819226791) (lf 101553310987325458780586000) (lf 68726792478821)) (node (node (lf 119307280490633) (lf 12886310976) (lf 119307280490633) (lf 119307280490633)) (lf 100617327796375) (lf 5973286937) (lf 141303419347177)) (node (node (lf 123708011454617) (lf 15302418532) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117047) (lf 8523603999) (lf 16980599021))) (node (node (node (lf 110512261243017) (lf 3244351) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824393) (lf 647245) (lf 1908841)) (node (node (lf 10182981044251920580612) (lf 10470227992) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 106114751783081) (lf 6107603027) (lf 139104396091597)) (node (node (lf 981871590655615122) (lf 109963242962996) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107875993) (lf 119311240331416) (lf 2056437)) (node (node (lf 55528088969251) (lf 15435874383) (lf 55528088969251) (lf 55528088969251)) (lf 4362584096) (lf 141302345490653) (lf 9445881521099734106334)))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 139653278580836) (lf 99517413499013) (lf 99517413499013)) (lf 55531042021381) (lf 15369789603)) (node (node (lf 1216014783430770704) (lf 3211601) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 129204361715875) (lf 6241755205) (lf 132506789404901)) (node (node (lf 30238650343447) (lf 1278031) (lf 30238650343447) (lf 30238650343447)) (lf 12148170915) (lf 121510330785941) (lf 132507192090855)) (node (node (lf 14966595743) (lf 131953610063926) (lf 14966595743) (lf 14966595743)) (lf 12953493677) (lf 68725718556749) (lf 16443416757))) (node (node (node (lf 11074183301) (lf 3244303) (lf 11074183301) (lf 11074183301)) (lf 96218610196643) (lf 6912811079) (lf 134706081112293)) (node (node (lf 11879456909) (lf 3244397) (lf 11879456909) (lf 11879456909)) (lf 7449485359) (lf 1712335) (lf 7315742763)) (node (node (lf 396334361072549908) (lf 11274936360) (lf 396334361072549908) (lf 396334361072549908)) (lf 12148056213) (lf 51682952757270) (lf 62129856716849)) (node (node (lf 10625756950164884619280) (lf 12885549120) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 35738356211743) (lf 139103053717709) (lf 17114816747))) (node (node (node (lf 9740061028098951421956) (lf 3309861) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 26940786663433) (lf 119310502125765) (lf 468430992672604198)) (node (node (lf 12013707411) (lf 12886007872) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 114912724066449) (lf 68726792429645)) (node (node (lf 7969822190145161576596) (lf 1695916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 135801968320663) (lf 53332287332377) (lf 8892402629997261095088)) (node (node (lf 6644080675) (lf 17047249022) (lf 6644080675) (lf 6644080675)) (lf 105015911309471) (lf 140202833862815) (lf 16980549869))) (node (node (node (lf 86321394720901) (lf 3178821) (lf 86321394720901) (lf 86321394720901)) (lf 128104447402121) (lf 876635) (lf 57731273498665)) (node (node (lf 117108525670547) (lf 12483493912) (lf 117108525670547) (lf 117108525670547)) (lf 97318390276241) (lf 14698586323) (lf 139104127590573)) (node (node (lf 10805813397) (lf 123157382692916) (lf 10805813397) (lf 10805813397)) (lf 106115288604825) (lf 6241869907) (lf 2056439)) (node (node (lf 55528088969221) (lf 16913129596) (lf 55528088969221) (lf 55528088969221)) (lf 12953575601) (lf 123709622460577) (lf 9445881518900173848766)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 138554572243056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111747322053) (lf 8634112179769926238370)) (node (node (lf 1302663) (lf 3195229) (lf 1302663) (lf 1302663)) (lf 1053944579064430763) (lf 14832771277) (lf 132506789404841)) (node (node (lf 3691241495) (lf 15302099044) (lf 3691241495) (lf 3691241495)) (lf 12282388627) (lf 119311307415701) (lf 140203907735727)) (node (node (lf 12819095703) (lf 13423296584) (lf 12819095703) (lf 12819095703)) (lf 16980123821) (lf 123709890978005) (lf 16577781943))) (node (node (node (lf 1122439) (lf 3178773) (lf 1122439) (lf 1122439)) (lf 127005338443943) (lf 1646665) (lf 9003074085041039229092)) (node (node (lf 14026940553) (lf 3285391) (lf 14026940553) (lf 14026940553)) (lf 7449600047) (lf 1712209) (lf 16040943843)) (node (node (lf 88520954929301) (lf 125355600674856) (lf 88520954929301) (lf 88520954929301)) (lf 30239992635415) (lf 6510288981) (lf 508967238281003056)) (node (node (lf 123705863954585) (lf 126456722931776) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672815) (lf 9298167940976811344076) (lf 16846119099))) (node (node (node (lf 92918464454789) (lf 3309863) (lf 92918464454789) (lf 92918464454789)) (lf 468396903785332744) (lf 128107668906181) (lf 131407143526599)) (node (node (lf 1220629) (lf 1695879) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 132505178546321) (lf 139104396091627)) (node (node (lf 87421711769747) (lf 15436447846) (lf 87421711769747) (lf 87421711769747)) (lf 9076626847213796245654) (lf 6510288969) (lf 1007715)) (node (node (lf 12013838499) (lf 125357748158536) (lf 12013838499) (lf 12013838499)) (lf 140200551833775) (lf 53332690051153) (lf 69827243663423))) (node (node (node (lf 95118293049477) (lf 3211591) (lf 95118293049477) (lf 95118293049477)) (lf 6789194545579406164104) (lf 1794253) (lf 7047274569)) (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 14832345229) (lf 138550545711156) (lf 14832345229) (lf 14832345229)) (lf 12819325099) (lf 16846151899) (lf 2056419)) (node (node (lf 95119098552483) (lf 126458065109076) (lf 95119098552483) (lf 95119098552483)) (lf 17248559281) (lf 9445746397716005126304) (lf 141304359002305))))) (node (node (node (node (node (lf 1106053) (lf 141304224686273) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 126458870415456) (lf 125906229436579) (lf 125906229436579)) (lf 1859779) (lf 7181475939)) (node (node (lf 918828892453707908) (lf 3162443) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118009301034107016) (lf 1925315) (lf 62129454227497)) (node (node (lf 117110136348821) (lf 1409180) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 414379549934633028) (lf 62129856897071)) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (lf 16980123835) (lf 1810525) (lf 1728691))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 125908377247941) (lf 59930162274341)) (node (node (lf 2214731785) (lf 3244383) (lf 2214731785) (lf 2214731785)) (lf 11611234445) (lf 15906611405) (lf 132506789159081)) (node (node (lf 100615985488019) (lf 11544100904) (lf 100615985488019) (lf 100615985488019)) (lf 3557179428) (lf 9002984002601856041108) (lf 8855513644349823500462)) (node (node (lf 53328528793625) (lf 15302344804) (lf 53328528793625) (lf 53328528793625)) (lf 16979959965) (lf 139103053766813) (lf 8389615707))) (node (node (node (lf 22541666164741) (lf 3277079) (lf 22541666164741) (lf 22541666164741)) (lf 6715398561535624495238) (lf 3837319128084159971396) (lf 1892455)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 53331750363153) (lf 1941613)) (node (node (lf 119307280507017) (lf 12081004596) (lf 119307280507017) (lf 119307280507017)) (lf 34088551759894) (lf 794713) (lf 141303419363561)) (node (node (lf 123708011454621) (lf 1597519) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117051) (lf 8523620447) (lf 8389607516))) (node (node (node (lf 92919001391241) (lf 3309873) (lf 92919001391241) (lf 92919001391241)) (lf 92919941079177) (lf 8560262138234951729288) (lf 9076843046387410583718)) (node (node (lf 46730922074117) (lf 16107233392) (lf 46730922074117) (lf 46730922074117)) (lf 11216124835161333678096) (lf 8855446076609906966672) (lf 139104396091621)) (node (node (lf 102815008776339) (lf 12483723316) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974297) (lf 119311307448473) (lf 679987)) (node (node (lf 8338730055520019054755) (lf 14227767375) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1581121) (lf 436900847076180000) (lf 69827176415294)))) (node (node (node (node (lf 1204359) (lf 1157564759124345024) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 126459138850916) (lf 99517145063557) (lf 99517145063557)) (lf 46734143692805) (lf 13060772241828668530722)) (node (node (lf 385055) (lf 3293515) (lf 385055) (lf 385055)) (lf 129204227498147) (lf 5436448837) (lf 7584161833)) (node (node (lf 1237015) (lf 12886179904) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 119311307530437) (lf 110620845065368920025317422)) (node (node (lf 10805829787) (lf 123157516910646) (lf 10805829787) (lf 10805829787)) (lf 12550774941) (lf 53332555767885) (lf 16980549813))) (node (node (node (lf 10000375941) (lf 3326217) (lf 10000375941) (lf 10000375941)) (lf 10846928735012546469922) (lf 8412634141899923931268) (lf 486445941139210276)) (node (node (lf 5436088337) (lf 3309923) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 647239) (lf 7449976939)) (node (node (lf 18143619768341) (lf 105564391079976) (lf 18143619768341) (lf 18143619768341)) (lf 3557064724) (lf 5570617367) (lf 1974385)) (node (node (lf 53330676293657) (lf 17047175294) (lf 53330676293657) (lf 53330676293657)) (lf 1135012671294636188) (lf 139103322218701) (lf 16980599019))) (node (node (node (lf 40133852274697) (lf 3277089) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 3837319128084159971336) (lf 61029808136231)) (node (node (lf 3422740499) (lf 12080701492) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 101553901283135817486237712) (lf 68727060930661)) (node (node (lf 119309428072601) (lf 1597612) (lf 119309428072601) (lf 119309428072601)) (lf 105015642742935) (lf 729113) (lf 141303419314385)) (node (node (lf 8265006124671624773776) (lf 15436636262) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117039) (lf 105785658228184424664121374) (lf 17249050869))) (node (node (node (lf 6198790635083801870468) (lf 3277119) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289447) (lf 745549) (lf 62129454243941)) (node (node (lf 86321931657363) (lf 92369177608216) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 5704933395) (lf 139104396091565)) (node (node (lf 981886983952629915) (lf 12080242740) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703145) (lf 123159866572952) (lf 2007267)) (node (node (lf 55528894275619) (lf 16107044943) (lf 55528894275619) (lf 55528894275619)) (lf 35738289045536) (lf 123710025179345) (lf 9445881521099734106302)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 131956831289446) (lf 125906229502117) (lf 125906229502117)) (lf 11953868503918762827780) (lf 15772475619)) (node (node (lf 1187975) (lf 3244369) (lf 1187975) (lf 1187975)) (lf 129205167022243) (lf 7315497029) (lf 128108608659657)) (node (node (lf 2080579607) (lf 1695900) (lf 2080579607) (lf 2080579607)) (lf 12148170899) (lf 117112149942421) (lf 140203907735787)) (node (node (lf 10671579287) (lf 138550679928886) (lf 10671579287) (lf 10671579287)) (lf 12953493661) (lf 12839366271999406669900) (lf 1135041811574325428))) (node (node (node (lf 13221666949) (lf 3260687) (lf 13221666949) (lf 13221666949)) (lf 100616656707747) (lf 1468229558850879559) (lf 130307766132933)) (node (node (lf 14026940557) (lf 3309933) (lf 14026940557) (lf 14026940557)) (lf 7449468971) (lf 1695943) (lf 7449960547)) (node (node (lf 396330512580509704) (lf 13892911144) (lf 396330512580509704) (lf 396330512580509704)) (lf 9002839869819446395028) (lf 48384015122454) (lf 62129722695729)) (node (node (lf 88521357631641) (lf 116561118134336) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956087) (lf 121510330736797) (lf 17114816731))) (node (node (node (lf 9740205143287027277828) (lf 3211559) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 26940786647049) (lf 110514274869385) (lf 495453140528185382)) (node (node (lf 10403111059) (lf 1597575) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 132506252353741) (lf 13429734148749317144652)) (node (node (lf 7969822186296669536392) (lf 14228488276) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7010591510958326464662) (lf 5973385289) (lf 9445818464107209818288)) (node (node (lf 3615787041520735256611) (lf 13422420040) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 140200551866551) (lf 1008928926708908190) (lf 9445872513900345131228))) (node (node (node (lf 95117487743109) (lf 3195205) (lf 95117487743109) (lf 95117487743109)) (lf 97318121808009) (lf 1486246157188972620) (lf 7584161895)) (node (node (lf 117110136283283) (lf 105563317338136) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833321) (lf 14295916691) (lf 130307497500845)) (node (node (lf 14832378013) (lf 125356405981236) (lf 14832378013) (lf 14832378013)) (lf 864792845495992488) (lf 8255152219) (lf 2023651)) (node (node (lf 55528894275589) (lf 17046683727) (lf 55528894275589) (lf 55528894275589)) (lf 17248559295) (lf 9445746397716005191888) (lf 9408965512754617893054)))) (node (node (node (node (lf 2483101701) (lf 3260675) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 139654083887216) (lf 1368103) (lf 1368103)) (lf 125907840344261) (lf 1876069)) (node (node (lf 1433735) (lf 3244381) (lf 1433735) (lf 1433735)) (lf 1053944578930204834) (lf 15906513101) (lf 128108608430249)) (node (node (lf 10256632915856673923090) (lf 15436316774) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12550824099) (lf 121510330671253) (lf 140203773485287)) (node (node (lf 14966579351) (lf 1523791) (lf 14966579351) (lf 14966579351)) (lf 16980123805) (lf 139103322218715) (lf 139654554501302))) (node (node (node (lf 1237127) (lf 3227925) (lf 1237127) (lf 1237127)) (lf 127005875314855) (lf 44535120453701) (lf 8707908163813707907236)) (node (node (lf 11879587985) (lf 3309935) (lf 11879587985) (lf 11879587985)) (lf 11879702699) (lf 53331750395977) (lf 16846282987)) (node (node (lf 84122774184073) (lf 126455112319016) (lf 84122774184073) (lf 84122774184073)) (lf 34638307581975) (lf 5973385289) (lf 508967238280806448)) (node (node (lf 88521223381137) (lf 131954281152576) (lf 88521223381137) (lf 88521223381137)) (lf 69823216672799) (lf 9298167940976811278492) (lf 2072701))) (node (node (node (lf 110510650499205) (lf 3326247) (lf 110510650499205) (lf 110510650499205)) (lf 468400752277372936) (lf 128107668971721) (lf 135805726941383)) (node (node (lf 29138736029715) (lf 14228185172) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 132506252353681) (lf 132507057873069)) (node (node (lf 102815008792731) (lf 16107536496) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651826838) (lf 6510288921) (lf 1007699)) (node (node (lf 15235063971) (lf 126457259802696) (lf 15235063971) (lf 15235063971)) (lf 140200551833759) (lf 53332690051105) (lf 69827243532351))) (node (node (node (lf 112711552835717) (lf 3227975) (lf 112711552835717) (lf 112711552835717)) (lf 8560118009301034123428) (lf 1925325) (lf 7047274537)) (node (node (lf 99516071190661) (lf 123155503644696) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607913) (lf 51132995624981) (lf 1957999)) (node (node (lf 8117288054694580748428) (lf 139650057355316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227823600260169882) (lf 14967070875) (lf 2056403)) (node (node (lf 99517145063587) (lf 131955623329876) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933327044768) (lf 9445746397715736690848) (lf 141304358904033))))))
set_option maxRecDepth 524288 in
private def p2479641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fd61e583c901452fce204846094db29b4349867d127d2fc6200840308c129b6536893295530bf455446bf8f361fcc3f884bb0f021afc1ac823f0e4d2fbe1ee83df01451fd603380c48fe71fd43ba87f297db12ec25a875897d71f1c5f4c75f0a0d1916322876f0c7d2f9e275853697cb13143a14be3847a1c8c3314be18d4218ea5efc06516752f763d187c697b718445de48d391a6028a5ecc6110c261cb25ebc6c105352f5614681e697a71dac3b7823d0e36198a5e8c301179f01ac1424bcd95fe0ca2591c76b0ede2c8a5e5c4f10b8614ca5e4c7a30fcd2f1e4628815000921e64618878978b1b3c5df4bc385620d025e0c06d050920b6461882c977f16443e44bbd8f321c643304aad86d22ab20a4c0b90052052403840838952020a5cbcb9706512eee2b785229123224423b4bb9860e0d125dbc7790a412ed61ad827106c12ece2d185849763131c2274aaf86ba0d6c1668aae975f0d5c1ad82670ed60cda5d6c4eb17412eae49283a112c52ea63ca83370f0e149a295c0e90275148e29187710a552e9e275853f174b10342854ba38c1618345204ba18b2214225cfc75f0a11044608a811114912dde2068b76973b10245cdc6c70c852e661958b978ece14225cac11906852e4e21a8654906720cc04a4b91886a2e3e3028650971b14a45c5c0dd06512e260cd8170970f133c5c2c095112623144184b83857e0a725c0c23f06b12dfe275850896fb1a5431e4b7b898a17aa445c88b08ed2de6275850696ef18143144b75881a2a7a5b9c3b106b12dc62ac8b6f80a604ea5b4cb690f5a2d8a5b6c6990c792dae074850a96d31eb44924b67873a258a5b2c92516c70e9c4b14b618b8217f20a1c14304f92d7e353875a96bb08dc1ac4b5b884e190a446c8a1104311dc410888c96b3087c32a4b57858e07841504b5580a6158409b4a438f161df43098a430fad2d4e212864096a32cc410982830c7a1904251802d085929be0de8a6e969f1a44262844e969b1a6413f4b4b8a2e10b25a4c7a315d12d1e3158b458eba1f1259bc5a3166d2d0e074832e9683072417e837507fd2cfe04a83c310df20dc45e886e967b1b3c3e24b3b84260a0a41ec00501da2054462883c9673109c2904b3789ea14a259ac61108421a5c3204b3392261a344904b318f22084c2158640965f1c5430b8660965b04940514b2b83460fb2594c3b707d52c9e17780a2964b1b6c309863a964708fc3334b218202149a58fc0630846119a58ec719047e198a563c77d0fdd0c0e3d68ac685e30c0c17880a2910f13740514817902e221c23b4b1b8e0a2c662e387e8962f18143154b1588761a7c21c4b138f461f12588c6af0d6e18a2587c4eb0a692c3622680ab088d2c2e074855916130ca4583c7670a152c163b087e696071c74177875896030b3c162828495ff1d843e34afd91ea0e0c4784afb884218ea57cc30506592bde0b08a8a95eb222423b4af38746241a578c79b06b52bbe1ec83db01452bb61d3894c82eb05640ba815695d70e3c4b04827909211dc413889095d3171c3f34ae787ae0d6a572c23b07a60d5a571c7830a492b861d088f095bf16cc0e18add89b215a430043d1879e0f440514adb850a07641434ad98476028a56bc2f7041a0a1a56ac20105052b4e37a863c95a30bdc377875a959f082417b8286959b128c25087d6959708fc1414ac98f5a1f5a563c7190fdd220642388bd11012b163dc837e95871e442108640958308dc18d835c957f08dc13e4abd879a1e6c3f74abb8c0a19c43164ab980322ade200840308cd2ab611d8aad07922ad63bd835e956708dc18d835695630b0c557c19301452ab61e4835695570bb411d828495530bb40514aa7850e0a140ec821c954b13d42924aa388d2119c24d8430951b1e443c18615151a149a550c541153f13ac2854a9d8dd60be426c880b0eb52a6e54d82f305ee26fa54dc94d05fe257a54cc20d0d4a0a0254bc56701e6055a54ac20912b52a4e1b9837512d127264e48018952313642344a8f8f061482546c0f300312a2e27b80da946f271446c8a369337266c4698018951325dc350897a950f24cc4ee86a313c12a161b88373125d2a0e352837304220a0a42dc8bd10b52a060cd816c94ff1c1c3808a7d812a11dc41988c7111129ee1ac835d033a04a253cc7830a1e190253bc6110d32198a53ac311047e0d6433386690c2e0b443944a738452194a538c0f309ee1492537c1cb014529b633f89de8e970b543a5874504b607a431e4a6b8ca61d941a24a698d8e299e2c387c890770254413883a94cb25441cd891294c701e4062424d83c20932530c2f712a1297e114834094bb07a41934a5b8812142a52cc6eb042e18f252bc6eb0c79295618080670509294e0f9832694a306bc1f64a4f92260e844a84a4d92a20e9c4894a4b89f21e22524c005012a20644638832903b0c1c4ce83d7130d206e002881d1035291e1838328948b0c1c1954a438b3e16bc2454a41800a11dc40d88c3111528fe26f83010eb128f604a82e5106223144304a3b838a06e40514a398ce21a2c4ef823f126528de0ff820f003128d634e823f0509121e2438018946708a43298a318eca0d02517c22d0e0e194a516c11d0b920ed4515c5350ece0d0a514c5470a96276a513c54713f1289621085209447288c50786771421288e3418671142d) (ReplayFast.packedGroup 6 0x107c5f04cab883e1a5c31d4ca9843e043c1b04c8b801a322a653c3b90776208a64ac4cf102e224a4b8c9711929329635c8726931706bc48d48cd9316005c00680151199328e1628726994310343164c9f9046327643f84369937181432a4c99872e248a646c00d1919325e4aa895f0dda323e0068c8e992b005c00a800d118d324e04a88bf0e1d32462608a7c991f005400b88aa991b005c00a899a9917005c00a88c2991308941108110990f190431e84a3085932163cc871f0cc1320e3b6877f0a49052e140814b04fd320626f87ff0c0131fe16d86cb14f931ce26f87ff0eb531be10f8345021e054c1388154915b20ec4564c6d8e3e185c3624ae38ede2b8a5f8c319051a07f411b81e70eee0d741ac812507a6028c03382f504f92fb6079812313920544572806701452ece3de858491f3152c2a788f896971e4458ac6130f112b1618c83d715892bd6190831f090929d603484dd018928963c88a2493ab0c24185881a93a7129c251852893a3017406249cf8f22190a4e6c3211515272e49e86cf1281272619084f70242059c06d49c78eda1dfc29349c58ee61e1c29449b1920a07cc48e4669860e0d0a332c6650eee19a24c2c16b090925ae3b98787063e253e200852892632f1c40d885111161b540fd49118f3a29d2473c55d16f50066473801891bf23844b548dd91d2253a466c8d11261232e46a8910918f233c46348c991be2722462c8e51189230e46488c2917b238c45e48b391d622ca457c8cb115d22ae46688aa9147236445148db8f622eca46bc037169512de25b8b1489172374245487391b621ca201c04308050936020824c887712dc21d4439896e10e221bc4af086d122e46b848a802f005c245400d801a122a00ac015091500664e8801892d7272c00c494f93a60062498c985003124464d88018918f25ac00c48c5939e0062461c911003122f64e680189167275400c48af92620062455c94f0031228e4e2801890e7271c00c4485890a0062201c40300311016202801888f711ec00c440188020062203c40700312096439882490e321cc438486990e621a242fc87310bd21264398848908321cc420482f90e620ba23bc8ab08ed02564558094800b22ac002489d9156228a441c8ab1105207e45e881e90b3230c42c48539186214a422c8c3108920fe461883e90ff230c43f488f918e2bd240cc8c7103121de46388b29073231c44e4835918e21da418c8c51061183e457860e88ef223c23b409590720252418c8310129208e41a8094800b208c002481f903e0012412c825000929d61b28a7487830b7c1e04ad986da2b625f1cbed17e12d460068b50911312cc4444ab78a822dfa546c40715192a8e55b8aa297b3150c639452b8ab614aa521c40714852f463538bd097a71e645f1463f8d3218fa5d9c4f517652d2e2008b4a963f159c58f4b178ce22c5a58ac40316292b9618c8ae495af1a8c56b4aab86d22aaa54ec6a115392a0e0368a8294731a2451c471189661c42267c4ad099d1c3e259870e8e2712cc38945cf8962173a266c4ad0999134625684d094b31e4c52c4b378d3a2f4a25dc4bb17b12cd61eb8c6c944f1e4459a44e58f1a2cda216c401085901ce01e807280df00f40374071807a01c225ac4b509c9138e25a84e289cf12d427344e1896a1382094c03f025104ae01f812a849b0b1c126424b8082092a124c04104911c9e25d8726848f0104123472b8a82289a27dc40509f510be200842e8e4b12ec392472989761ca230ec4bb0e551766203861c897312e42ec45d78972175a21dc403087510e620184388e5b12ec3964bd785962f5a0a4c03d0291313e6378c4f121931f61e6880107fd31ee3828c798c0a194a63bc9a90cfa267263acb9f0f8d313e1c18c4e98e713ac638c1190a6920de41b809498df0e6c6274c6d8f361ee43fb4c6b86160c240f8881a98d313bc3b44c678eee1dac321481990320012632c05d04f9318e206844c98c31c143f24c5f8b821fda62ec40d088d316e206862e973316442a98b98956302fc5584c4f989e243a62cc5910f8d315e30a81e698ab1d943154c53804e205600281fb102a23144284c518c561d941954c4f871e266217dc2fb05d6028a626c12109f2036a625c28f03cd222623b870f1112231c45c48658ad213642fc484f90ca22f4427402f80ce1fd40ad84a9005e021a624c0e9172d311e01f804111d61e6c1b04c458d7e1fc411d878106b1234e4d088d2988701b40ad4c418e2e1fba61fc7a30f8530f6375864498770e144a64c3981d2291a61bc0e9179930d62e685cb14f930ce40087190ea530b66168094986308840eb4c2f812a06cc616c831118a212a615c6eb041a1912614cbff184f3084612cc19120d308e38f87ee98430e6c1c1890c983f043c0aa486f902e21d21e0c2d905c20f044378094906f22f441b433f867e14da563c719158e2ef260ec5530ab623fa60dc1f312b530661c2894a982f0c1c52f4c15934a171c4d74bfb860e0d025f8cbf117f5304e07488ec886310042184c118d361c643ac4c0f8e2e1b7c3ab4c0d860e294a605c0e90a1130260748328980f07a4602c307064d300e27585410a0d300636787c897ff26644a6838f121d18fe10686110c7d2ff62c38bdc95b30d6c1ac812515b12fee3ac875b094e1ae42454bf9806a04325fbc10f0a69)) (q (ReplayFast.packedGroup 6 0x37ae1148de9876e2fea6edc3071bb60faa6f3c0fd0a45379638289aa9bc71de42934de18b161e9c3e34ddf8f8e1f1424c8ddd8b16222a6edc34104a20c9a6ecc3eb07e635ec1d981b114f9375e16e81b107e5170e2e485c314f937563ae86289ba70cbc1938dd181ca27526e7c833104620644ea80df0651315662a83269b9b27543b44dcb843e19626e4c0c108c51a1e34381f304b5371e0f4832e9b8b03741974dc387720eec53e4db98cf636e26dfc6cb1b7d370616d8c7f14fa36fe3d287c48e071c243818a7c98d70cbc63583289b7b00a401a8282805b00b401c82829b77087c32b4dab9b56252a6dcc7070e8136de064811e9b6b19e421a844e9b67211408f4c7b8cde31ea5c8c705172136c6012883c9b5f171c2e48b3e9b5b040c5d44dab840a08644cd4da9898a17a26d3cc610eba19426d2c4350cad368e1ac83b10fd136366c6863a9b331ea46cc4da192ce07cc4d34d9f89d614ca368cb0506811b2636486d09b3b10444ea4d9b819e047a6ccc7ab14f9365e3b186509b2b185c3c44d938b461492648c4231641132e2658c909b2304642a48b950ece14d26c7c75b0ea20b143964d8d807210b26c5c4350ca1362620c887b904a21ea348c4c50d221d026c3c2050432121a6bfc33717520c5c18a8d7e9b0b18443334d838f0e14926c0c5670a4d35fe21584009afb0dfc1c2816c9af70ed46bcc1a907d935de06e81a302b50b3616682cf0fdd35d61638d74865707dc1954d7583c20a6a593c301164d35ce18383b7068535c643f888a9adf00dc2174b2d8ec21f92122c36b17ea0d641ad8245165935b6188836706b935ae27884f3148135a614b81e69acf0c6c18e84009acb0c3418788189ac71e442108d5f0c8135863dd87ff07ae1e6c6204d5f8ede1e0c2934b998452097a5bfc3b70fcd2a7e2e387e294ff0b3c1234a598b1a1f1a521c21b115514362a18a9e89a3150c5bf44c18e861cf426584c114fd096652184d10cda1a2c349867f0d1e267c4d188f5134e26744d489ab0ab629644b380e91abe26bc28689a504b2266454e894a84b334dc197832903e209644ea8ca707d514362c88b991ac214326afcd5f134a16445cc8c031ac307a42048c3d129529663088a591295357e26c89a10ffe1c6468287510ba21ba436d8c8c9abb1dc431d4d5b87621fca6acc61114b1134652189a311ea35144b384d1189e252a6abc4ef0a1535564ab839b1231354e15a88889aa3181c3144d4f8ec619526a6c7170f6a1fb26a5c4b3095e180c308865113d93526445860910351346074855b133e0cbc6708c09179a07a40f881eb03e61d843b3830b13aa16442c68595178e269c3e28b6b112e222c43a86c708121064365864500a626ac2688695089e10d44d44d47872a252a6a2c94b074224326a1c2d707720faa6a0c2bd14f934fe2c88bdc95c32b844764d3d928e0e6c4844d3b8dae11dc45b4d3989da141a69bc2dd1a6b06ac1f94d3392420e844af4d3192360e844ac4d2f83aa1da2446c88d0b2d2bc61e68af09a5b0e5c1ca89069a5725341d0890e9a53014c2274d278b2a1b4c3e14d25895a12c42f24d23895a12cc39d4cf18c1233c2690c9190742255a68fc95314f9296e06e8a5a9a3b27ac53e4a43948624b268dc3b107d9346617183f29a2f06ac4114d158c2a190a689c07d0075290e52189ac993332644be4d118f26284a687c97d1a1b248c685c3a112c1342613081d304bd341e119825e810302042554d0391721c4a1b1c79b06220d8c1e6835a970b2e1426649f593ea005c006801511b9290e5218ced92ae0e9c48c4ce9873a255a521cce719d2290c3be876d0f9a156c676896701d20ca45a1876703d207cc5b589a70812190a521ca43135631444d38ced12ce07cc5a14c518f161b9c3eb4a439342156c3478ced12ce03a467a8329168626643b381e903e6330c5b589a712962694204878b18a2290c3214c97992e1be637786f913e327c400b800d002a006266dcd030dde336a682c4d90bf9340e4af86e712b5340666e8cbc99ff06bc1f94cfd87621fba67dc2df129933e61df83bd106533a66748cf799ea2662628c6c70dea269c0f98c5099eb0e744a54cf393aa222a678c1ed0c5533ae0c4813499d323d42ad899f19d233b44b380e919c233ac4d58805134a06bc09d8b71008e33c41dc83bb194e275419581eb03e632ca678c13b008e33841f882d704ae0cac4ea8b05196e208a675c55b01d233844cf82df18122d0c1f58309061607c46754cef83e60cba676c3a3129533ae40d8ca699c301346704ce991ea26bc3fd87f9134a330c4d54ce791e20e9c4764ce585be0faa665c5091995338e12d801f04bd33860d5813a99bf12b4259874099bb0e8c1d2890699b71bd45084cd990f2106266bc1af19a13356023813a99a71014203878899a312b425885e8999f011c0138260999b13042c785e48a13142424a850a999720844508598999332d4418889b09d62a8428484950b31331e0138cc59032215a661c1af19830b7c1f94cbf997e270c3fc89be997f1ff44038a1e997b242465dc3a7128d32e616e81ab07e132de0d2818b026932d627685730a1132ce418883310ea206427785090a16125420c4cb1830a061c3f34caf896612c43f14937926e32ba368c6d1111532be0068017002a22ba656c7050fc52f8625e85e8883f) (ReplayFast.packedGroup 6 0xd7278fc75d0ca53c76113825e9e3727541934f0585aa3c124d0c1b1107525562c8840d17d514be1148346890714bc32a44818d8e2c4a23cc9550902120c23c89a1071e245a78cc1e9162d3c5e064834487cb1f641f24eb5941e3ad45024f15833a3a840514f1381d62752788c2d507d53c3e49c868b13f53c3627581190a6d3c2e1628728916f11dc45b86d89e13206444a84cc9e0f08e45ea4f0587620faa781c97b05be24a25adc2050dee2d6a780c6e30dee005a77fc97b18c225e277ecae9131d3bee367862e976301445d84a5f8d0208a421a854b14be195432b87630fc214ca77cc0a902750f3e3c083ce893f1d6424f875297771e442948bbb0d42357277bc6891c8b10342ab8e449deb1f9c15e87e29de7025445f4c418f6a3102778c6db0c793bbe0f989309ddb1d841934eeb8daa3ba62c987c89dcf1e8c7238b130f8e1b542c58a7c9ba30cbc1938dd11d2d0b260ce835903ce0b241f14ee583e207ac40d4ee38dd21b6c4fa4c2d985a06d2770c5c116692f5618f861903fa2f5276fc30704520d1276ec71d0ea50b3616683609db71bc436f89f49db30a4436f87150d8905960b28bb29abb1e0c6ae4ed78f22357c31d4ed595f610842b38d5e9da71a0c3a04ed196d21e342d187d69d9f0dd4033815097db003c5f64bdf80222f7a69ec61b1a793a0e3dc87b50f6e26826e0c2e31b8133262588cc88983337c2604e3199a238c26d7c4b11b5d1c0e2598702899712b426545c38962170a666c551199930d62588c3497db0db45f64e6d842639b272fc7951cbd2eb629e8bac9aff1e446bf4bf1922a29f25efc36d17e12abe7428aae96a32f7c5a84ab58d322ad273cc7911cf136e616c8db8972319bc5c84ac78f322b1a738c7a714b125ae190896a98cb0bd46324b778ce62dda032c6a500c938763528e70879f20041e74d698f363a0a5bec61116f934f618f8d6899571844655441f8dd2107a647c541161d32363738e1c8df334b469e46e58dca1be2636c7b518d9321630b8c849393255464749a19342323225bc0f31391010e02184b68877010c21d4d6583c20922023c04d008e3592650c6050ce63282766c0dd02ad3b2e3b58777190d3b2607f8ec7841e0cda762c191025502e605c807280df02f40374ec38842149a760c4c50cf2111a75fc2291bed3af636387c89d7710440fb862c9d73008c0764eb79d3e25b275ace9f13b93ace2c88c369afb126c25a419786fe065c6be4eb18cf210d46cb473f815e02b439f4d979b2e14da757c7770ed618f2736c6a5084a019473686449d5b08fc3ce8d849d570f1418c835898cb082c6324bdf8d4a2f7a754c6a50c753a9e08280f5118d361634c8d849d4b10242234a7b9d0a29ea21cc04308713a8e05d807105053a8618c823b07a60d6274fc6790e0a393274ec6190472198a64dc67319353a6e26381b10bd53a663398b938c0a2e4a74bce471bbd3a56205841114813a4e2e38ae91d231d7c299419d86ba06741ac4e8f8f461f8a746c7b907ae1fba576caed121d3a2e27d87889d1313dc7438787066d3a1e0ff820f080939e6598842b1cf2184c2db85a5001912862938525094210ba742c03f00820d7272ace5515893a0e11d83dd06b13a063ae86549cff09fc01582849cfb0bd402e8e7b84160a1a5aec31b16b939e659881051cef1e0c2944e7589ee03442944d4f9a9e14da032c065084a119272ac0d71ca939ce1dc870d0fc939c60328e6f84260a1a736c49f09cd39ae3d18c609cd314f42c885c70f461f0c2f28731153d399e1d2890a9ccb224c2674e638b8e31ec382821f1b45398643488909cbf149429080f708010f3e1e7871d0fdd397636786050cde18aa35cc6b90e59396e302866f0ca5396603682869caf01ac1434e55832e04a2729c0fd0ace148a728c5d10f6e1fc2727c31b04860d72014c15500520562645c31b080502ee13f80bb05052ad630882130402100c3334917922e322a1abcab506ad393621a85c70ca21d743f144f989f2034c2c24e4b802a00340854e49973e1f0a723c7a50d9a1f12722c50b0ec618a26a4c4c50bc9181e3038d4886bf0dd417e82ed17ea028c092835e952f048c54b4e438ec21f12122c79d048939065e38875082d38fe3678b1295970db45654e3d843e0a0271dc101133538e60c685e89c6f02a459f4e3586da04940ac4e3386da28d20c8c15b0322055a718c2b30bd6179c058818d104538be42c88229c5b10342ab8b089c570ad415886529c5308fc3ce836d06b10c0e3fc87990605389e3b28a5295a320145684e25864e388e3b2862c9c4307bc40d4e1f83e60b9270ec6950c22386e3c5863a9ab31a546ac4e198e2a185c3314e178866367a090c12102a138563af8534910f304470788869c2702a405587429c23008420d4bdb8d2a2f6a6eacdd50f892bee3c88afa9c1f1c643cc87ed03421fba706c0ab014e17a2705cd4f0a65382621a85329c0f10345854e0585ee1d4a701c1d3064d31fe1d983b51062218463f858b0b2637041724c7f906221843e387c90f4e31fc1724e01860e2e526ffc2e318ff1b4c63f41a7834e04e26fec4350a7137ee45285ce844308941108a489bf3126c2164df78232153421a8df69acb35944194df7868a37d63b385369be71b340f68a409be310d45f340e181c2039c40c4def8b1a29f26f6c48f14f9))) (q (q (ReplayFast.packedGroup 6 0x26d43ce8339025a16244db8567087226cc2e381b30bce3d442f484c7204a14d441c81891332366c5744839a046210c4238839106e3bd43d187ab0b3540963b384f306520c9c0f881eb1079366e4e187a3110b0e4c4e041b38d26171c4da88850366060c70a8cb0836706cc6174885815a0144263902504c2114437f81e903e61024747869113763d546cd41b381163bd40d987610ebe213419483270a6a032477245898d6e26e44e189690a7626d43238339025a409c2e39021191e10dc43e88851092408c0c181890b121ea4574502789fa10f42b55025815a0144130825f03e6087c4dd86110cd51ade35b88839106246a6cdc611139d3506075881a96c70e3c4ac488392b20e3c4d248819106217235bc6470a760ce40968d41087a159c440896f12fe24a44b985c709d64084647843710fa221442486b70b1206a40d88d43193d16262f38f510b12223a35bc7a9153e2ba435b83bb1b361da2440cd410ace10f4323853b067204b45b18925123235e44404b638a7635042b3843d0c8e0ce40968b63204a27dc4a28a211406164462c8bcd17d62bfc3e487a50f4e3cb607184971e5a0c9a812cd791102279c49c8a010b8e350c5ee8b131d1e3fce2c585930d5e3fcc4444b639a822d8c2b38faf0a7635e421e8647067204b4440c5c72042323c21b8881204535e61dd8d78a04736dc08f80cf065140862e38d9e993f12bc64f4d718b8e2ba47498c030bca1ea43d58437091e35c280cc30b023d350680c9021124a24143238d431226245449187a317ba2c4c54f858b0b261abc6a08888a043406480fc90d203b0e444835019a02240641c78963071e249c1c786472039406632389af135a1e8c5ee8b13195e162c2c9899d182a3a3c3579019125940764b0895112a6406e3d18bdd1626171c54f858b0b261abc80ccd412015405e07e9006a02b34fc809caeb135940461d383931295403e0f880eb065d393e3ce8e4ea01b34fc4914f0b8cce199430b8f0aa0173bd444487e2a0070514801500981de03e446e500781de03e4464500589ea059257bc31902462bda0a7c14f200706fc55750018f2a0cdc10784a09fff0d9411f83110c3207fc1644fcf8c323f3a7fec9a9071e25727ddc44d161a01527cdc7730f0a08fc7dd8f9a9ff703e44554ff98736248a7fbc0370c813fd64cc838f129935066608ce51e7e3efc6df81a91a813fce79f8a7c9fe31ed43db801688a71fe42294fef88121d5425e844696431e445904fed80a2113a7f5c20b12c53ef64d7838f12c5322e1b6823f1f7a3614645835c9fd30db411f8356964310ac5904fe7847e0d7a611c7b518453f9611f835f05093f8e2158219139d3f860e481bb0145381634e8e049fbf03e46894ad38f1608345694fdd87660b6c1f54fdb837e028a7ecc5a51f213f5e5938a349fab1c8c7da4fd38ea2030c3a9445397b61b9c646843908a63e227e8c7b71f213f3e12186669f9b3a145f78ad895ab08dc56a4fcb842601d401d4fc98136073a7e3cb4b1f213f161d886ff0b821fca7e1c53d0a8a276202dc05b02b53f0603480a29f7f0b7c3484fbd80c20db411f835706ba39fc6de8ab102a13eee34c8b509f7301840148157156200d413e4fb78d5e354a7dac66b0086198a7d9c68d088d3ec634e87190cc93ebe1d389569f5b1c7c30b866a94bb297413e46e18dc2190a73fc785047e199c73f8c8a9f571ed45a54fa9808a11327c9cf9314113e9e29284550a513e9634c861116623e6c3c44fa392ba0e9c48f4fa192920e9c4854f9f892a111a7cec3d706320d827cdc23f191636127ccc4fd1e9a3d3a7cbc23b01453e567c8864099170c746454c0b8b0e302a2d3c5a713913e4e59e8a049f2310ac213848b1f1f005400b84008de71e442da86f315913e3621386f70c892b9e18c8ae69f171fec3ff8a1c9f131c6434d87509f0f043c09c4f858d362ef27c1c4230a453dfe3dc8f7e9f03005c4514f7f86321e227bec6c703d2273a7bdc3a712b13de6349868f13c13dde3fc8c509eeb1c740514f73807e01041ab4f71831204e27b7c611041a19027b6c2b31b9d3dae0878f69843e3d9e1d88356848f07641234f658e32198a7b1c5591e8d3d8620085209ebf306c4934f158f06144c3214a57841a184452b447988f23c52554c47915513c0623c8f0086bf11e41af4e4b88f2392a73cc4791cf1221e23c8886848b11e41224b2788f22c9a006c4790019005623c801497db11e45f64bdf88f22f7a00bc479002d2fd623c8bf4956311e45584bef88f22fba577c47915dd0f4623c83d095b311e456c42fb88f20bea557c479155d0bc623c82f094df11e4537491188f22442051c479014528ee23c8a3a9ebb18443758afa9eb71b3c3154d6f8a4200dc2924acd8a4214945668d6e9eb302f406182849eaf15f43c44ed98c2e1eec76c4f5599b625843758a1c9ea710842914f518bce12442f44f4f9402248c2db85a513e93d362dc85a30b6a245a7a5c10f1e930c641ae4f47881a2daa7a2c4351d813d0e1718d349e8302ac3a04f3f8362346279ec21f1e77043c1ab4f398256055279bc58b1bfd29260e98a489dd31b4c7744f358da61f22799c5c7161d38be717823281c303846644f3181c60ca2797c75f19593cb6772888a9e57081c10d8f2989ee1012793c1e1048d3c9608785389e4703844194f218246) (ReplayFast.packedGroup 6 0x24fc0d9853b0ad629d62e388db867204b44138a7520a6247c1b68ae5067204b448488db1af2408c4228e6101ba0ca43b08767153e32bc299870b086a377c4f14e6186da39841d88ab3118601840a881a319a217a41f980b1194d209e7d189a912ce26b46bc8b1317ba1e8c74790230932162c657870b104d29d61b680fd1a562b9457b815f07620f540518bc911d1057e18c836d1a562acc7b983571f2e0d6c0db815f0eea05441bf838f00c2121c6ba4893963224fc1b681b30a76224c087803f024604940a2814720aa159c4fe85c70a6a1d7c4d187e7195a0c641d889ff0d4e2c9c143828515b60d544648ad9006229d282ac53b209a0e4c2e39053a07614e2826cc151f4726a463bcdfd1339224e58c88930ace33b2449c5c703663e8c49f8c770ad6243429d890906da2b9446d889301ba040482683b115660d5c451821f086a19f4705504d960a0ca246dc339025a003c0638bed096e068c0518cd1014a17a47a883ed07760ee46cc883b194e32b444c8845099e047c6fe489386321e341b68339025a39841d883bb07722acc1ad87791186006c0308151034633442f385e91ea2161c2948409085200e444981cf032a063c46d83f3001a02c435688371076224442384f1204614d2449c24f014a02fc4188d99050e20a44498cad0cda015480184ce9cc30db412787e70fd21ea43d584b30e0a1c34826815103460fc42f48f5101623982826c36d15ca00f4030806701460f545598e93114531de0d9893f06da14ec2b5878d01fa16e4695839318ee0c74545815d2099413e749899c98ef0db407e8d2b18ee05440db904d9f2e26741d88e93886a3a4a63bc36d008a00f4030894f15821de42948409133a31dc801c4350899253e202894e9a57019c0df8150963340f40d98db3207a34ac80685c71e96413449f806d06da400c8298b1920aa05440db81bf1f2e0ec41a88ab1209e0a1282ac06d06da414411b8ab30762413c14181fd12952c66829806d06da2b9458c905102a23f6e0db8fda96332b9411b8ab307620f540518bd116322f243828a1ca0a734fc474500386da2b04801815120a334fc804504d86320c6c18e893f00da0db4826815101f2266a826c319127e01b41b681b3037e06dc7cb904d13520ec4827cc151bc93e5e7b98f9706ad413618c834920970f8c16182849bcb1a9c6f287e89cc339841724d2b89fa15aa685cb2b02a124fe6858bab127d342e6858d2b127d41261c5890e9a17342c698893e9a17342c49f9035925a0e2c4824d0b927e06cc6858cdd0b8e14ec6a18d79206a159c53684c70b8e248c48f891512263a3c5ee84350e16164c2c58bb114f940d64fe8a0113ce3a3c5ee870b0b26162c6eb8a7c9e5b177c1f64e4d8716248a685ce4d09fa24fc69f8d0b2051393666e893e9b6734fc50c4d65858e359249fc1b30a7604b481e893f12d2270c49789b9137a270469f89b70ace412c4d9493f927e220a4a2c3eb07da0b74616493fa07a06cc49f8909124a241429d900d1232159c5368e4d0b8e350c6bc892317ba2c4c2c9858b20a2247a49fd03d036614ec19c812d127e25bc4bf8979125225f433f85c716920eec4a289730ace25b421a8533176214e42798db3194d25162c89034927f40f40d9853b067204b47968945127e24d44a18d790f4634fc49c85671266171c54f84350e1614e480dcddf108a408a796d03d0a7606cc19c812d1e5a406c4fb8a1b140619fc812856713ca10d42998537176217248118847106e0b5c11383eb057a195a80dc1b3207a3cb429d8339025a41242b38a6d2036393625989ed1c9a275a80dc12d067214ec0d98f2d2092159c826904f13be406c50c504f825a413c5898bdd1a8635e42c9858b20a20e3c60a50518f463a3c656870b1a7629f40f982dd1c1a0982827d04b13c541364ae89512097171c8128e08a09327f450089e70f462f742e390251af22a7c2c9858b0a6a1c2c823c88f1086408a796d01513ee288462c8591179a1d843d287a718063cb43e45045871e255a821c847023d410654f864b0ed140fe0538c2ca07b404480f503b923e40e621a8912a06f0e9c4a54fc1807a3f0281acd250776171c55b8c8f0bce36dc0d88845194d40ce37386a10c7940c61c7892697ab101c168c2d11f6906ce5ea81b3205f40ac486502d8b8e323a815c389120d3cce7998a00a053403448c4f4b821e323a5eac1b3098f0e2c1d0894a8367131c0d9890e8d6f171c11f879d16e61d7c29a8f4b133106ce2638999098e270c0d9836d047e1e7418c8359076226e41c98b491381131e263891b098e25d40d985890ad6269407e88e106da08fc3ce831915ee11e44ac8bd518ca237a263c1b3098e1adc4844d9b98ca231a35bc6b71249131e0d9836d047e1e7429d84c71b3625fa813c0f9118d366e2e38b7312ce1d7c5fb8f48898f06cc2c486b70ad626bc07e88eb06da08fc3ce831915ee11e44b18bd5098d1ade29d858906da08fc3ce812d0ad610e427e8d850d6e171c4d3899d0d122dcc3b0875d0ebe0ca41938ebb0a6a07bc064883c96e7171c11f879d15d21f8c1d886ff06b21e147da46b78f3a08fc1b683191e920d640a383b107d60b5413e81e9064e1d84574458986da08fc3ce806d0d3e2b2c14281e905aa0c9c1f5830516e5131e63288b283671adc48786b71372270c49789690a76)) (q (ReplayFast.packedGroup 6 0x41ee11f879d0d322ad45654fc99f922422168c61905a10fbe16a83ee9f93151c2e3814f10720db43ce823f16e61d843af83290a6a03740878fc902a941c603686a7164e2c7c838507980da41de21086a508cd41d6489903b0cfa3da2836c67d20d941ce353897aa0571a9c815507195b62ae27e4cf491f920d5a837c67120db10d42e38f68a0d701b41b686a515aa11a423384251572359c091815901822aba736c36d00da40dc3528ad5157203e421d81911cd941a601f8041013a027c7b98f4907c540de09180ef02ad40c633e84351ed13a7e74f88a29ed33c947b4502b89ba11a241cc88310722ffa812c1890a6913ee2c084faa03740c44964db39b6627f241cc839182b23ac4964839a036351480d8339025a24344b39037135a35e481587a317ba164c6578c150a8e40946eb88390a6940de80d9036a05734fc4d6501ba03640761c5902aa0370ce409685c70a8e406c4848915203a40348348922a0370e4c437838f067204b46bc85470b8e25844a987a31a7e2c4c80d8e8ea0d31e8c5898e8f1af2406e81286af203614d2833ce270c59419607d891aa0c707cc69d506188421a84230505b872640727f5cb2b02b13b563508ed49d87125c7204a1ba06e2432506c7a30b8e151c5ee85930b1639cc7478d790e1629f40d883f3138702c42f4493f8f223b0a475d031120921be1c789468983259c4be8391128d06ce80e892282bf407c491414f829e28340d9893f1386057c29d8a1b1406159c4f28435179619f4475836d021e048c09281470a7214dc6cb85c90ec6195410f84c11fd64182260ca1b13ca10d433e88eb13ee09f414182d5164e287c35484c509823b04380861f1b6a125c4378e1082bf249450188eb02be26ba68dc4f3019214da689c1d30ca9270e0a78a0d0a7624fc27e84eb0ad624944e180dd174226bc1c98a20938701b44e188eb06da346c091812520b60d5468990619166258c82fc1fd04fa0ba417a80a29a27344c7f58282a0b7270c0368d1b024a048c1b6905b11662d744b1823706da07f45ef827d05d20f8a82dc12500da23ac1b68d1312c639f410580a304760a0a689c45d12c6082c6894d1b86da34ac0a881a3036e346c7cb4eb79d6e25ea7e4c1931f920f8a82cce9f00313ad675a8a1094bb08ec13e414f927e0db40a788e114ba0c4482c8123024a05040a3905d066e1e3c3c98795141628142b587a3167a28243538b27050d416652e8311029e24fc1b6905901e203fc82e88df046e2acc560877703ce0df44d25059829e24fc52e905b00da0db40a890590622238419b876b0f1e1e4c1ad8a0b140a2ac43d18b3d050e1a9c504505d83fe083c46f505b86220db42b5879502060cdc82cc20912b12c6607f88de94bb053c0d98a07127e0db44ba8b19021e048c0928141028e10ec52e856713f213ac64785cd123626941b6905711c219b43388a0515aa39b446f505793720db419c812d20ae415446f505791c2093c00d905707721f843ef8e6d140a18143b4865306120c2c6f24e6d884a3f2c7368b271c39415e4f483ed07d60b540568e1d185a28143028e2a94bb25d429d88e113b619f421a85371b2e1d9c3b187050caa282410f8b2714b92c6658c89a520aa246c1a8c0f906a141565ef8958963323841b6905500da05444d28ae5123634ac58c50558ad6224c48d504f87621f846dd83569d270db457288e100c2019c46f80a307aa2aca6f2c81910ae08ba449c8e102be26921a8c0ef11bd053e49f836d11260c441a8814f021e048c0a085c7191e26dc3ca833703fe083c465414f86a206cc4de8893127e171c749814f01f6243a0a7c5c7121e0db403681511a560e2c0db8f97029e0ec46f24e9386220db429d89b30ad610d43ca8103066e08444dd853319361d7c10f8f670fcd0d46449893f06a2043c09181411d26159c263904ba05a24627f9c1ff041e2322749c31106da15ac3ca83371b1f07fc104820f1f46230a1a8c8931b1e24fc2e3806d0ace3a4a0a7c31106da03ec6958151036e053c7cb835120953a4e749890d06da03ec1d28d2b02a226b40db8bc907623e5a749c38b071a40a26c7c893062224fc1b681b30ad61e540818337041225742e38893127e15ac3ca831106da040c19b82110a76363c82783b106ae26744d3821f1d31363e29d8893127e0db42b587950622040c19b8209042206cc7d1820f03fe07a41c688111d260ec41dd83b906ae0d6c46182690ef22fb425b81a3039e03046688f510bce02942c38529081210bc6cc8abb08fe274c6568d8f14213a4e5e48e9313c53e8e1c5894a97c32f2449148938b8e224c0d989bd0a762f840878c8f136e159c6fe89b297c3224c5f0890e9ed314cc3af87630fce3da432a4be19126235449f8be1136e057c4cc4be1912624fc1b684fd0ad601b475c83b115660d5c11d88d51cc2232c0778be09d732f2444289989cc3018407c8be19a56054458cc1b70145057e1b680fd1a562b9457b815f07aa028a449cb19127e06cc29d812d112620445f08e61021e171c4f6c9ed12f237f44b649ed9d7227b450c87a317ba3a3c5898d791dea3fca75cc5350a721d9c3af84f3095e10d43f189e30e16377c1938329107e3ae25f0c53b0ace27f44f38a010b8e1e8c5ee85930b163a3c6568e731af22c4c37f870b13fe1b1c53e86a703622f843a84e619126) (ReplayFast.packedGroup 6 0x67423c812301463ffc5ea417780da018401e81030f2a0cdc0ff82111e5212820b9c8390082019c0ba831106da053c0bb8779036e03c409180db02aa063c0b981ce836f1dac0368061008a06dc0df836d1f860c4415189fd118a07fc19b895d01f60e8c80642a38b8e40c435b41b78ed601b4188836d04220cdc07d813f036e3a4c4d241b79f860df448f417790720104033817506220db40a7817701e2048c557815482ef20e4020806d008a05d40bb81b7037f281c4fc89db140a1cac338843518c506de036806700c200f4188836d036e231411b8479135106de2e38fc306da40c4527417780da018401e831106da08443c98337027e0b246b6840704ea321a020c175062220e41b6814f06a200fc020879d047e41a40ce8fd702ee1a7c4888acb03fe083c201417786da0c443ce823f06b20d4483d803f02ee27e44ed905d140a1cac13e8ab102b603745ba417786da0c443ce823f1ada043c1a8803f1f862dca01fc1030f2a055c19b8ec9007e07fc74384010a4d01060a7883906da05d41a8831102ee06dc3bb876b1d92010446f905d046e09f40f382a312b1010621d836d06223b2402086a70a8e131c0df89fc898f171c1b68351037e27fc4648b1b11b608dc1d88f3a837f171c1b68c8f021e055c07d8af3201901061b6835108ce2a8c1b68a8315aa10940208400836f05dc0a7883906da05d41a8831120d210ec83581b7037e28145048a0720ba1c1472d821f134a09f423c82f512b106fe0df85c706220db426387351cc627fa39ac31106da398c69f89ab071a2872263c31106da284451187051b46087c168c6530eba32b20dbd06b06220db435382d11546083c1434177829e20e41b6817506a20c440bb876b036e41748328336836f3f0c0db837d037f27f450b8e69098d06de3b5877706220db42e381b70e6a283c4fe81bf13bd1cd67e1837d86da0df435bc5c7133a0e2c83a437d8b8e0db481841b784221a8c19b80ff190d05de0a7883906da05d41a88177140e27e44ed872b086a2f9c087815715822c620bbc14f10720db4834817506a20c447e181b702ee3ad42e3837d13fa277c50b84c50bca1644263c91f074a28621bed06f1cc627820bbc31106da08443c9833701fe05dc164c23716ba1854164837d03cd06de7e1836d06a20c440db82d1050e2b6c1078211118a22f483788a286a303c4091815685a30db45938301024a2abc71a41b786da1a8c0db8a0f13fa277c2e381bf881a323c550810f1d9906de351866d06da06dc263891306da0b440788351024a3a6459381be86a335b410f8b9285a30db40c88157164e048c74c81bf843e09f40f48ca11fe506de7e1906d13b905de4519059118905d641c814f02ea05dc168891b047e1e74470836d036e06fc092873506a10b4611f879d11c20db403080670d6e048c09288df01460b445ae46b78f3a393c1ae831d11bd06fe470836d0322056c0df80a31d4226920bbc17512ea20e40a7882714161e8c0bb872b123623841b680fd087628a40369037032241dc46a4177937220e40a7817713f2246c5ee85870f46281c470836d01fa224c21d85230246049420486b713b6108446ad0711f251ade33e84351f5223520bbc7a3140e26e473988e113d220e41b6814f123610ec27581770b9a26f435b89da937b173419c812d0cfa10d446a8be7008a043c811844f209e211c1f680af106d209e0ba88271235236e797853491ab40c421a867d11aa043c29b8d970ece1f841948d7707d923568278fea904f05d47bd46b78d6e39b450246b780da06dc09288e106da19c435b8351046e1cd682f89588d6f01b40db812506da40dc82b89a4836f23841b6815702b20d440df81b71566028c1e989a482ef0db48188b0f13b6043c036815706a241544d2417590720db481e81750d6e270448789bd0f46235441c836d029e10ec2e385471d7240c40878123024a26cc81689b720e241f20bad03d10720db40a781750f3a41a47e481770f3a0db4828810f0a8e2dca0bbc36d0e5605dc0878b7282ef08fc3ce836d1fd2393c1ae8fb9063a232469f88dc82eb40f441c814f02ea151c814900d025a171c0bb806d11b6043c4f641778b8e24245f083b9077640a41b68177021e049482985350a7210f43b3875f095e0ca454f80dd02b6068c0e783f30bd23d440528735170d05de1b6815702b2037408080f303460ca45f083050762179c7b9835b1566161c3b587791ec105d62a3903d1072053c799876b0ef205d407e85250a4e16940bb803d00c201b42508f9114ea043c0918355209a10041008d3c82ef1de43b580fd0a4a0db40bb815a82eb40f441c836d029e0ce409685c702ea00f4033806d104e41fc0878ae5014606dc1ea81551566401a0bad03d02ea043c2e38a0d1b6541fe2e3902d13d905d641c836d029e05d2799d03d10720db40a790691e664144087812520fe019c03680a31d42413283fd051024a048c07e836d02b606fc051823b1d42252c82f82e904fa082c4cd505181fa0db40ab81551a56018455787730f0e359c2934f338b8e0db46d9903120fe01b4828810f141b3ccc29c84af141941461b68ac120a141fe4f18d3f13b141460ab9007a0a2401a35bc5470d6d41f665689be919704044654eb986da171c2a39031136601b40ac81bf036e3e5c1d88eb896e7171c29a875f16e5)))) (q (q (q (ReplayFast.packedGroup 6 0xfac1f68cb11b8136f66de8c149c1723842ed87050cee37be1f988d50e8136f61dd83b90f4636f45898caf0d961b4c61b8d371bdd36f616f83bb07720edc3d188e10bb61a3c5898caf0d961b4c1f98bdd207e163446a87410e0a36f2026cd0f009a37a26b6cd6d0fcd0136726804d05be0fac1dd83b90f46349c09684fd19822f746df8d370346161c2c6825917e20e3c68f404d9c9a1e8c02688e105be1a3c65783eb0bb60eec1dc83b70f46349c16f83f317ba36fc2c6903f1b7b097c6848233111e215a45bc91d12b60e3c4d3404d91c2176c6de861f1c16395c4a189f3143a19ec16f87050e821cf4249804d0f521eac45b404d8e0a19ec16f873d0e82124c6308cad1ce60eec0268d090ab634dc7918cc89caf37a472687050f4619ec16f8caf18c20ee41dd8d270e7a1b2c69b8def17b9382e6878de91c16393681a89289c171c143d188e10bb619ec16f8caf18c239cc3a083bb11aa0fca5f9c59517e536f668787a31bd236f43e286cf074137a6699897a9b7b2cf44bb4db38dee1b8c4b84c87834a321a68cc9d51b9e345c68c4db190b208ba6d3c015001a3e026d1c1871859345e0d28d169a0f34246834d93830630b26c7c73307d535de029825e970b009c4ea404d809a014c5c24d718306073a6b6cd4307da061c4a24d579b7e2e3a6a4c505065d0576093815d01b534c63538b271cae028a679cdbd1d452a4621d8a9090b7019c0ad48478c0a10d427583390ed233cc64d8e730612211c42d822e8fb71d743ed8f6899e713ac19c8f690ed22f9c2e6901899ab03bc8134ccd8cd610cc29b4ccb83fe23723edc7db0ca12a463538a90874324741d0895a8a7f13ac29f8e08970340c433e84350fc2365a4dcd0310cfa10d43f08656915f034c1bf44c78422131a10ac79d1701080e6c78927042a080c45748e193720f9c3ec84fd0aaa238265ec793140932ee0568c93856a28f2643c1ab10650e361c68e4c98c700cc21649b98fb20f9c27e89b881cf039c66a4c1d8dd61d6a4dcc9b918393126029869304c1307669f8be098271b343e14bf38daa1f0a5f0d01312452e7e6658b9e937333744dc4bd5833a2c9c13e43f185c60fc24dcc555197922665f98506910b0ae4329458f8dfe1d522aac58f137226dc442803d11ee26e42aa8c48905f20bc44c4885921e22144cc4b939c1a04e25c7cbcd065216346794b638c2618f22c7c58f13f3246447fd0451345163e4fc803d0b1e23fc4f48a0b01d2307419487a3186e1d9c184830b0b1a16541978b6b1626009c31389d5178e222c42886af03f61f9469b8ca68b1f2d8c07485551726163c5cb4b639a7e240a4fcc03d171e23fc4f489f901d230744d28329065e1d9c5b5802713aa2d8c4c583ed07e604ec0548ca6971f00f45c78c1319da00f42c78b9317c223b25c9c1af0a5630245a183f304ae2e4c5ea4be1807a2f82609c03d171e318c48c8c13172d318e7d7803d171e2e5c0748be1872623d25eac76706120c2c5b58021178e21d420c844120412e4e3b3830906163d1c5b58415103220ac02c85c71c1917163d585c50fcd2e3e2af8c1d11f900f601e8172970f258c1c7892492b31dfc3de87bb12b1073e01186690192073a5bfc6b10f892dd62108a271e56149a524c1011519246e0288220839f0fac1f68bfb015a0ac4524403d839e246c4dc803d131e282c3d183b713d204b43f28b2907da02b415a8cb1185929fe3828da694eb07f411c82809237073c48d81cf1ef528b618b80f1066d1b8630986e0839f073c5ff43a58f1a13d46c941cf807a0e940e78a2d14fe3432516c9970f46242c1c5837d1df9132e3ca8e88839f00f41d281cf12fa29fc4b241cf899600f40e788cb921626040bbc38f129100fe0818177007e13dc41cc337042240021d2c839074a2bcc48443a5874a32ec41cc8cb0996073e27e812d060e0ca46f48d73180a03240e744cb807a132c41c898d136e29fc50048398996405481444cb99da132c57648278ce22e3a368c1d30461132e46583b70b8e1b441db85531596171c2658839145a40843f481b1086a0aec53a882696e702c42f54839876e171c41c90210fd22c1432783409633038c6ab4acb896612c43f44aaf841a3aba465c03d1f411a0607988ca8a8b151434084351c152a8e2e385451a91230606e8a468997151c2e383b716fe1d843af87a90f560d0451685330fd217a415d864f0987132c38788891182130c41d4a7f8f460edc5ee8f2d16fd0b4638282d094eb1fa43f38709199a3662525c3211495290e36e8c96945308a463c43a387462702506c2b1056a27b659683408e6b07d439a49db99c6015a4e1c207148526f615d8340934306a44d049a99cce25924accf910a512446019842e91c334c44ba48858b22221246fc6670cc2076453f48d5815e30b2462c0ad1385224e37f821f0cc920e68108ae9095e10dc3d487ab1ae221f42c7888e904f2dfc3f487a90966324a39ac4150c591cae4ad840d12a11ade3b487dd0ca5131e10d8207115d0df61db898086a31c147df42c993020e244a442a3894200e429341cf8046074c41e41bf83e6389c193832f1d7606de184830b1079063e193832f06120c2c6d841759942285201ec03d02e73ef4492414f86163cc2020c2191fbd00f60ba831110720db40a78041007a0184033817702e61e7411f8ad91ada) (ReplayFast.packedGroup 6 0xec418c8a9110de27f434588ea93fb0ec418c8a910f46176c3e286d50d9a32bc5ee858d13f92fc60f98d491f4927f61dc83bb1b9a0e3c5f889b113fa24126e6c3b90776347c4938f5f13fb0b7477149df86322a42423c06d159d06fe45b83b7037e0df60bb837c837f3bf41d88dcd11fa268c4ec897313be0c640df893906da08544fe854b0c0a211a6e6cefd1c5237344cf899d135a259c3448557081a1e8c5ee8b191ce21654275840d174e03ac3038769064a18b27d2c1f320cd373657583bb076e1e8c7238bdd195e2fcc2c68e69111e222c0a7887d1086047c7d284eb0a822f9c21b8ba701d6181c6e64fa58762277c32386050a822f9c796903b1ea30e3c4a84e2991ea23c41c788ec93bf0c64338868b0d12277c7148932908f10d442390309ccb165469d4d918b8e36422f4cf511cca17a27cecb1317ba12642b98fb696971eec5a54f9b8dd218ea7c9c7bd0f113e0e3de8f909f031abc7bfc60b0ca13dee51f80a29beb04646fa4f6f9ba63b9406f8c6a9ed33da42924df59bea2e5272fcd6f1cbd3da62908d6f01ea10027b0c4f10a693d762b984f10a653d5616d8d168103135c37880809127046427d8893068d2b463538ad09de3184c77844a3922210bc25182ac9e8f10843528a49958629246b14f3d8d4e2c9c56d4f3b82023e0a799c42b0202148a798c6110d2a2df431d8d191e5f00e42004ee387720eec77183f2952315a41b6806d042a2a426e5c3b1086a2f9c29f810f0fc2372c1ab481f903e410a796c4350a7e211e3f086508fb710d43ed88469e5713d47c88523020210145ad80169237012c48d4f298202006202dc10100b5388e19384091c453c9e772832684970a5c69e86c5059e092a791c06d00c2128278ac67d0ce22772665c20f19953bf680e8d449dc740fc1304edb8716241a596c6d50c511b0e3ce823f06c117661b2821483cb1b0c0f285d889f72cb45ca40d981b213ea764c00d002e334a424c8490e5e3b22767c78b0f1e25da424c72f10913b3646a874293db060c658876106851c26384822513d92b4e34c8ad29d93286c1c44da387da0fac0568da298b71e7476445498d12316a0d3c549034d00fe3ca803e9cc31e447304c8b8f3a322a23cc31908f13ad629e90209d0b1e6c75a4b5b8f222d6a5cfc7a3173d130e25984c297ab3a145ea48398f2a20e2764c3691fc92b363c68acc834f045c0d348d5895a23525bac79116e900fe1b9803e9cc31e747d24c8b8d32322a4aac55112a911e6742847884b3093c12c4a29800e398233ac67514513ae6008905e9d6b0db47e64ea38f3a3f9a73fc77b1cfd017602e8fca82bb0c740ae4af781ea2bda648c56719213a4e035902a9d131e2c8194a798f2229e2743c77b1f351dc63b88f1494af1a5452b4e0b8f363dfa6f7c6991edd35c634a8f5c99ab07247674b5b8c2a2d6a07dc0fb19a91b863c586e09a671e6c7ce4ae78f362b9a611c7991845349e3cc8fac9a331e747e74cc98c3e3d52663c6ef1db5314e3738ee29223129448842c7858e3c9a5b5c76106512b4e3088ad29203019c13e4849a0b60e22407c393120d1f7e185832887e31a3c12f438d8e7a1d0424984cc871323842ed838913e62874026855b071a03a43ef83f1173e1f9c65b8cc88fbf27cc1dc83bb0a5b03a42ad832916861d9c66380270a150e361c4852d12f901361c48a1d009a14b44be838d13e61f7c4cb8d7307da291c6b88c048fbf27cc1c687df1432240c47085db07d60fb42c482e305b6278c2ab8c2d030e060c58747df91c2176c38287e907d60fb40c382e305b630b2296c3891a190e3648189f3049e0ec41db89ad132e0c641b682150a82286433b838d12fa14b438283b10eba1f7c3298f3d11b514b633b870509d60eec1dc83b711c2176c3f1852d01d6038c6f782e3194e275440d860d0ed10e26026824f071221244bd8b13101e03a42ad83290ece0c24185832f16d6189c629480f871227bc026824f171e0e243d1892111c224040e1884912f62f742c685950b0e2c4c4f7804d0fb20f9c40783b1076e0eec4d5899506320db42a08215142e32ec3f185c10bf615a44f08b8197023cf44dc4cbb8a821f843579047161d2e3e3d18bc90fca0fac1f685cd1975212669983899b1e0e243d1884901d2156c1948c370ece16546578b430a1636fc0138b8e909321241c4417782ee242a424c3b9077634645ee858d1b7e1e8c69383b70a8232bc448888f1c16212443e868d204610dc5f34e0b8f460eec2a08caf17ba16346df8d27076e22446e08dc310920fcc05790230e821f845874d1997ba16343d18d27195e37047054cc786123462296c4eb06520cbc3b2830906161944329852d045e331c28543898712363a1f8c1ab07e10e261c48e669cc7043c5f343899cc621bc3d18d27195e0eec1dc8bdd0b1a0e246df8d1f1b8234d2736c79d06b1398e7318d8e9cd34074437c86f1211363e3d187e51b1e1f12731c04d07620edc1dc83bb05922f742c68e631ccf35144b34e638f46349c6578dc11cc50b2616489649cc70c643d18caf11c2176c70583f3185a02946de836d1ee62b643ce8979071225726decae111e501360268be0973f1ea43d58b9e99931f943f3870919912e7e3af8b9e95d72bac491404d809a36f44d5804d1b7a395e490838f12bd36f66de8ce5126a1e8c5ee8d270b1a)) (q (ReplayFast.packedGroup 6 0x1ee44d6400581ce0014568c9af01ce2e1a52cceb3110500163ed80e915a20ce4073855b06522f343b08309061616545a18b9f16121f140138627103200145e3886b10aa21d41e1841905720acc52c81fa970312c45c04bd786321b0c1bd8ae6978706348124b9f830a33aa5c2ce6912cd2c1e7388a4095a33bf45688b8f07660ed461c896f160e25d2568c55b1dfa0ec45688965131203a41948bcd0ec20c2418585870b1a16544858b4316121f140f480270812189c3638d57148226444ca89490d5a319c3ff80811ca22332568c5db0ab63bf41d880e707660ed461c8e71119e25bc4b38adf0f7225ec3ff8119191e17042e789090fe21fcc4548b850ef21c5c3168ad112e12e3e4b28eb3131d2e1626b85b10fe617f438e8a3a970312bc6cf42cd8f361fc42e085d5191e028c08782cc96e31ffc3f887ef0baa3dd2583c1af0b22156c2f58cff1ce21f1c5f580b10f4a37b256fc50d1ce236fc6e08d3514f921865938860950315fc5404acb8dfe2cd2548c7a70ed129663498d7694872f5c3f749fd8f362d724efc6c11ae926a62e788a51152223c2ca862c92bb0d9449e48e18d9e2d1a437ce711c8e29f42ca86d50f91219677c83f28c5b39c43e387c917d61e9424b88208a1b165479a40e781ce143481e89ac81cf21bc286855b207a075c1dc89ad0c5a259c0748c091612039c4a28d168c5b3514286c55b207a075c47085db109214341f583ed015a069480e895d12fa219407482d7173e18b24aec50d10df0fb40d283eb015a40f40eb87a317ba2c4c3f2858d0b2a0ad43578a7c8a1b0eec1dc901d0a1a21962ad903d03ae25f40748b4318122c241848027128a373c68b83f3015214aa286cb1317ba16542c687a3203a0ee41dd903d03ae21940d5886f14fa345c35884eb0a1a1da47348945970a2d0a437c0e910dd219681e81d701ce03a473446b59c8e256a0ebccaf0f4627ca073c55b17ba165458983f3027602a41dc83bb11c2176c4248b9f147a329c0738b7104ae095443c8a5914fa391c35886b51966106458381d68c5b1f9431687e690c301ac062484f846a079a316ccb7192512965f886070c5a37cc31441bf894a318a0bbcd8d0c79013681e8be1109e1f6c0bb804d0f462f742c68595162606fc423c91306fb3d444ce41bf8d2613ac0a78caf1092023c30f837d0bb634ec35887691e5a0c240df82dd194e350463541bf829e0ee41dd83b707e63b8c81f81f1198a341a0bbc177182901361be8e29009a06fc423484f8f4632bc6a4484797ba161c5e483ed0b82068c43241bf837e1f6e7348e66837f1e8c5ee85870b1a165458983bb076e05dc0268e2906fa06fc2758caf07760edc7148849011e187c1be8d3b19761ac43f187690b8221940d183f305ba329c7898c6a837f32bc4828cbb03861f8c2e0886482ef2f840bb87a3049e21241be85db1f5905de026808f0d4638a41d883b702ee26044a5836d0dd608347b98ad7108e30f40308d6682ef0df4714804d076e06fc3d1808f109232bc0bb83b113be150418c83b106da085430f8bdd0b1a165458986c70fb6211e1b68f730d46083456b8eaf00ce2b623edc95112ba34ec3588dca837f0ec44cb89ad06320db44ef821513c628642a08b80811f023c48c8faf011e28043d187db037e0df42ed8d8f1f591f6e3ed808f19d91f6e047837d13ce06fc2ed87db140116261b986a7108d023e0df837d011e24744d488611425023e04781bf0b1225141be85db10922b2c1f583ed015a213c4f68761178630b24d4c5db1351213e05687e519620ad442749a98f462b2c5e487e515220faa047c1bf0b122514521884906fa26544858adf13fa261c04789a895bf265c4c48b8e928b0df42ed8adf128a3e8256fcadf0bb625125f8c58d1a7125165658d4307da27b44a24adf9596176c56f89969487290c673890311f62e3e4248b8e95a3161c0b24a4399ce23ec1be85db12061f6e3d18d6c8b1316243ed88eb923a21861d3895a8fb71f6c2c481bf06fa218468088eb011e293426c89fd120a2b44483408f90921a242ab840d1632176c04748eb95ba1a2c4248a4311d6267256ec68b081a3e92521c4d90ad220141f583ed05aa068c56e85ff0b3e17043f486ff14861d5a430c84915d5023e1f583ed1c4a02b40f781f7178e212c43081b5011e0b92575ce5713551f6e6738589837e0df42ed858913d62b7c5094589837e0df42ed85891e1e1f6c7db89ac95230ad46d147db97e226b22c4cdcd037e0df42ed8fa915d63edc491894307d60b543ed86710d1228642c489e28fb7250c0e188e9009a1f6c1e983d50146137c3fa807912c11f6e4a1836d06320134548821513c628642a087da9f6f21243d18fad8fca0fac1f682b5015a32c4427c2e5109e06d2575caeb17e31a2c5f88bdc9f5306fc787c37d0bb63bf44be896f15bd373648188fb037e35261be85db15bf1e8c4248d6d171d06fe0df8a1b20b606fa4fec80515bd23ae7d2840d0726244a0dfc37d037e161c4758bdd135923ae1be81bf0b0e2f74575437d8fb20f9c01e88e111f906fe45b8efd037e38a41db83b106fa268c4c68a0112e60c643d188eb0f8a1b3c4ff8a911272063e0f9818f1f4923ae18c86831e1e2a444ff437d876e0df40268be107760edc4758967121a070c43285c1133e1e8c3e286d50fc62f742c68cba91d7) (ReplayFast.packedGroup 6 0x1dcc3f885c1191e043c1ad8b8f141219fc5c2879312b9020603d8005131e03847008989010214b42cc40819322001403d898f01c238044688081181e0f9c096832306f203a46048b4319de2e9c268881d03d224ac1ec83db1a612646295807b131e020400280e11c022e1c4688997181e0f9c096832306f203a43b6876b0fde0c0c5b886ff13262e9c3388605130e194c677821f17a224aa4c7c52b000a2f0c4f4898f0f1e1e4c08c8a0b140a17bc0d281ab10de0d1c360c2b107d5038603d80810d821e3c4b780e112c91b064f980e1132d15667678d1112f90206295855b00f61db400280e70bde02040d281ab0f262e041f58e710d822644468886f0ab22f5c15782d7132a264c49587ff0e32383c34e8f7a94131db43b587f10fde170437f876b0ee614d46548652928b25145044c3998121d9c7b1881c986f00144f5852d1421296600289f314b1303e4cb878b1321302e00286710bde06941f58e7118161b3c2868d231b81302e4f78bd697df28444f5855897af001430286710bde06940d583eb1c5621ba5e1c98f1c0225d25c3c9970ff6263a5b2c46b0086118a5afc4dd16bd2c2e663896095bf1e6c5f78b70928b00144f4852c80f7251480f807a928b404403d45999c022652268c307130101ee0028efd09a2248c2cc897d128a27cc002807b14b32874296c3eb05b60fb40d2852c80f704b403d8c08942f01ac232407b8e5e0c145c389ad07ae01ea4a2c97d1872265a268cefd09a218962958a5912e913465b28efd000a13445cb80e90ab630241f5876106120c2c1f68b4316121f1401389450c4e2f1c42881fb05be0b5c4f78d168ab3001431244d189a21564074855b18121d845a18b090f8a07a431386c716fa22da2acc7ff000a156426c8f111821156600283ed12da1ffc27e812d034615b421c8bdb12ee10346018587154217ec09785c1191d13462688b850a8703a421e8543186e1654604876106120c2c5a18b090f8a009c3138d8888bb11743ad44d189a22e5c00283ed07d606940d58adf0ab230243b2830916162e045a18271004e285c6e7867d1c552b7e00283ed034a0fac4eb89e105b62b7a5cbc00512de18944bd44d189a213f4096856d0a861ffc3cd8005186e0fb42c381a30bf618042e085d109ae30246cf830520763a0c7fe81e3086a35844ce4b9590463dbc51e44d18ffe1cbc002896f12da25e42ad867d07da0fac5c78e2b115a014c2684b8f9ce21d74302860b0f8e39943e24b659dfa02065c78b9501022d925cac00507da06945cb4b8f8a562e3a040cb95000a13643ff855b07da0fac0d182d5178625940748c371612161c20489491a0a020460785d111992f0e00283ed0356069473883eb0bb6039c3604b8f92ea30e45c74b97800a0fac5cb89651312265416d852c972f30e44b7827112f52d962ed800501ce1ffc21c8b6517b60fb41f58e71034a06ac3608965130e381c4c84b95921230e44854b65800a13f4096856d0bde068c5b28b9512da38044c34b958a8613ac21a8d9f0b8237d42fd8c0b12c92d964bc8e01132513460d184eb086a14fc29b844f0b8204bc25e84d10b0e17f24d2c18b0b9d262e1eb8358915b00141f683eb034a06ac51e47d59cd22432376c5c10a69038608c8543000a323c5ca834707da0fac18682b1034a06ac0d780e1190d1b86682856d0bf51b062a181191bea2f641a384af0b9e0ac4456462587da0fac0d282708bdf00141f6459994a2282a295c00514a109c62868e711b81001613880e7000a2d94510427181ce18945b48c9301d20c8c00283b107ce04b42758543178609c40d7852b06721e6c19483050eca2e5c5a18b090a1207a4204894510da227c1e18599055e0af415c8573191e043c1ad836106f608fc2f78a1a8d7b19dc32945ef87ce04b42f787fb0726262a2f7c79b0fde1bb439386e114460e4c329891e8a57324c074862506520c1c7d042718a56324a06cc5d50f36394427e831917ae2b9c6998cc50876285c1bd8271043e08ec393847f0d7a1b04562839301b205b470580090f1610c450885ef1d322782135c4eb0a86039c5b4879b0fe2170429a810f06460f9c09686ed04d617444d2426b825a0f9c073832316d213ac2a1879b0fe2170429a810f0dda1fbc38b87d504d626923eac305181109ae3cd8323188e0d6c1b08cc516e20dec1358c9718e51bb63cd87ef0fe20c646998c470dda15fc67546ed95ce0dec699826b0f360c6466287ef0fe21bb43ea85d7033633ae562839113bd1f566398b708ddb0c6438b879b0dda1f540f1452b9872150c5c0852a998b0d6c1b0827306f517be23285ef08cd32de1ad836106f609cc135875a8a5703a4073852a8c4b189465b4cbb86f60d6a312cc9301d200142ad84eb17860ce419183b101ce0f9c0968329172e1d94184830b135a2d0c5848509004e25145e3886d113e21d41e182bd05720acc1f981af0b3215cc647810f17ae2864329853f0c4a1062295c3f305662e7c71b852a996f00144cb8c391925317e37f8c5e9927340464945bb8dda16ec56448618d820b2c39341e3891632da03dca1d0f3623a427e8b711f16026c04c81c509be1fc43f78e510b821c5c38c89f50b6201ec640856d10c2323c08783610492078c0098e8a996f00547644cb3924616c45054c93800a25f40028d0c98c701dc1564b878f5a))) (q (q (ReplayFast.packedGroup 6 0x145e26c856320c1045608a8135173e061c51540e189ea145c070490186da0c6c11b89011d0932a627e804d800a013264ec8b50dad16e621085b91ca5325e7808d1481c31e443c184f701c21012649c3eb04b609840c282b9207d247e7fe891e9903165c639c4750dad318e3d18e9704b23742629c2591ba5311e65383ed1eaa0faa5b0c6eb07591a1636786850c51117633e843516c11166292852908b21172605c693045210d42a288ad1796195c2e487650c1a182c5188345057a046c60548d18f32234261cc1eb06120c9a4acc79112b11f7e06f87de960f053c5834c3789fe1da260ec5411b3d304e036869f05052e262ba876896db18445b6457f8afe2e22607c69d1cfe0852605cbb114fa20cc25f88190096113a5fbc7691d7620e627984f11ad63a545964317862e03dc41c4bb78ed62eda5f7c4d1064d2f5e3c381e297a3108c20e8f8e97873d1c3529079166208042014b978842371c3214b878eca0ca2245c48b002e003400a8401080a1482368c2530da12dc638382270cad2d8e38c8e8c96c304646fa8d971f8a14e25a1c7bb1f052c9e3d28c12963b1e8c5e487e507d62c4c3998f9c9617171c29c4adf863239b24c5c79b13152b460c2903e94c71f143e384991f0234ea52cc73d0e861c1c46a4a4388ca12f43a04a3b8f92164c44547018e023dfa50dce77139d28665628d651a65283e3678a0494171a74504c7991ec9281e37b86e30029281677687c493d314d4299811d193d0a9e153837e935308dc75c49958d4630724c9c79b0d3a2c724c8c1af0abe179c0c68cd10bd61f243e384930f4a29f24c7c24f0dc125e634e8bbc92eb3b140ab495d847a3f5249dc21b127525162948fab1fa21e2249dc207080923a618883651d8d233e27a85a5119d239651382070436100a471c09d02ba100246ccabb134d23463da8d94919f1edc2c248af83963f8401e48ad886a19f432a48a983e60982437c1851ee1207624a86288f1f12cc77987108ddb03343b446e18dca254c4a48947060e04642a7832901ca38041a28c0507660ed40e98dcf03563d0c37046e59f46241a370c13907e60fb405483b3076a28f236ec79b0f72290c562462d85362b12312c5271fb214922f7c6e316c516663c087f68adb0c8445745598416318a2a1c6a7041a108461e452d9f223e6a295c23f1f610fbe3c2861303c50f6e100827e87b3191425386fa84e3222c3d38dde84d71eb47bb425983ee3882073c79b04760f741b040e19e02190a06cc1f11489020659382f7001e001c00888aa80f71b9464b86dd12bd001600280e715a10016070852b04b2251412c80e100f60204135878b186e1fec13880d907ae30e416684db014a26ac48680050b6607145b042cd87ae0f741ef88d281b309c403d808101c2096413587fb0f1630dc191855b0eda1dac3b980e7188e1fc43f785c1059a029400280d913550016074855b000a0fac2f78e2d1b3e0b6c0d28c9e81b317043fd84eb07ce04b45fb80d884e301ec04080e101d2096413587fb0f1630dc275855b0ce2181450483df07ba0f5c61c8cef1296234c26d892d05ea243403581c514c509ae2ad800514b20fac2f781a5170209c4575425980f60204070825904d60f5c19184fd0c3e286c3cb426b80f6038419184fd04b2187c3cb87f90e5e14ac135808084b30964295807b07b228143c58a0a87b3020403d83d90f160f6c1eb89a687b702043ff872f01c214ac13543d984b202041ec83d713590f6603d876d010209644748adf09be038419184fd0f2e1ffc275855b0ed61dcc1f3812d1ca21fc462985c117ee32da12cc0e101d20c8c040855b00f61db427e812d0f7e18945e685430f2e17bc3ff85870ada10e40d185fb17b632042e08adf1b3e239421a88d881c301ec070825907b213043c78d0c87b314ac2ad80e7181617bc0d28b811ce2391c1ec812f1352323a1ecc4eb0a122e9c445888f10fe229421b85cf1b3d09662ac8b970f262fba070c52b010201ec3b5876f000a038412c897513d21e3c50585ef17ae06940d58a0710de1c641f582d7127608fc7da425981c213ac040855b00f61db43b5876f000a13f409687ff04b20f641ed87190fda1fbc2e083dd0a5a0fbc467897d12122b7c2d98a3b190215b470b8f8487df1ffc3b5876d0e321fb42e8878f11d22b7c26f86ed025e0fbc58587568a5b1dac3b687ff0e321fb42e0876f0a5a367c5d384331f0a25b2296c76b0eda1ffc38c87ed0b821dbc3c78d9f174e10cc7c289e287b728643c7897887b3020403d87ff09d6156c07086710c0a28241eb83d90f1e259a1ecc07b0ab619c404087ff09d6181450483d7135a096629584eb0ab6039c09685ef034606945c08e711c8e0f646478d9f025e14245d38bd7193a222a070c52b00f615640708cbd0c4903862ad807b0ab22e042f781a5034614ac040876d0ede039c27e812d0ffe0f646478d9f025e10cc55b858701c209645ed8f8511c615b46408ade84b3283c3c9897881c301ec2ac85ef0ab604b4073852b034606945c087ff07b2323c097825901c10f6673884fd0b82173c37088a90b0e18b212cc08107ae1ffc002807b0ab60fac16a8b810bde068c397876d09fa04b455b8587171e1b8412c85c10fd622b429f8e2b0cda1d6426f84d911b22b7a070c7ff00f615642ad8b810e5e13ac040876d0ed6) (ReplayFast.packedGroup 6 0x28d25b5cb6b0f893bfe367825914093be61b68eee9bf31bac351820d187a0bdc38c8a570eaa1e446fc41cf860e301419481cf06853bce60281ef0046391c41e87c90b2a2c1a777c12315cd39663538e589ddb1e5408183369dc72d5c1564edd863a3c82720c6830d9e001450787c503ee07bc3ae86290fbe285c24a8e409db30c441b283369d9f1e747554a0b8c3208e4505485b8392216a5d7c6290c0618144bc42c18582091a1b3c31106ce2ab466a8e0f17ea2ebc0a84ec98d3e01b462d4e8186da14ac6c6806d087119e633c84351d013b1e18c898a9d8b1e4435186db0c262d2c778863b09ee08047244eb3857a1c42758c37503820ffa756c43b1a012f061ba8bc09d471a543088a0894f31e442108d6314f214a274ec7990e321fba472c8e501ee2dd2746c7830c853a1e38c87ec9cff1a743324e778fa60ffa737cbf515b12f0e2b38bc29cdb0dd411b8b5d06be0f245fa8adb1c1e02cc05e87f49ccf383c0ac4e658f363a321f0c7190d3a0b0e3f787ed0ea63f4c0d08aef05860b341f04c0f981e019c5fa4e6197ea0ffa1e7c3cd079d31f61b58c7c912b22541c643f986ea0fe45548e5f824a0d5a6ddc7050cee10d46dd8ca29caf0db410a4881824a028a0e7c881039d213e58c80eb0c0d0a4e18f8293109d394617e87f4828b291408c80dd0a6a13a42944007800e05121e7c007079d05de00381769493001c52440e1800e0382457c007115d24ee003893a97a3001c5e84e4f800e3f6a724c0071e5d2f0e0038bc29c6f001c7644e33800e3da2716c0071e5538860038f3c9a63001c6984df3800e37ca70cc0071cbd2dd60038b748997001c2654e17800e41aa4a7c007129d371e0038dc69c1f001c7f04d8d800e363262dc00718b5322e0038c8a9553001c554435f800e0d7a443c007110d359e0038d669b0f001c6c34245800e09126bfc0071afd334e0038cd2930b001c4c24af5800e2bd24b5c00712d510060038400880f001c2034485800e121255cc0071571121e0038486880b001c202447b800e11ea5fac00717e92ac60038ab095df001c57743d1800e0f4256cc00715b10bee00382fa85e3001c1784a6f800e29ba546c0071519028e00380a2942f391c3ef8aff0f8e1f2419380970f4e07bc77744dd8d4e137450b4ca3886a19f43828eb1021e3d9c53f46b98d3a1e7411f86668c8f191c35c41778c8e05da56fc6471945079632381e490c3191c430491f95be247a5b1cb63123d25e64bc891e92bb257448f4b6d96da247a50cc64714312346468891e9827304c48f4c0f981e247a472c8e5123d264e4c9891e9417282c48f4a099412247a652c647194914ae295891e9c0f191c8294e059c66247a597cb2f123d224e449891e8d871b0c48f424b8c8e092a6f9cf31123d37be74e891e999b333448f45d98bb2247a10ac215123d37b6756891e95a72b4c48f4b7596ea247a53aca75123d3746785891e9b9b41ec48f48df91be247a6e5ce4f123d371e751891e94ef29dc48f4da99d0e247a6cace7f123d363e702891e94af295c48f4d8d9fae247a6c4cfe9123d308e611891e9b0b3e2448f4d279a4e247a6b8ce61123d35b67c2891e88a7114c48f4d659bde247a68ccd19123d316e62d891e9917322c48f4d619f6a247a6acc6471ac9355e6b8891e9a933b6448f4d458c8e3bfa6a0cf07123d34e66c2891e956b2ad448f4d359ab2247a443c887123d2b1e563891e9a23386448f4b7d96fa247a181c303123d3236646891e9957383c48f4bdb97b6247a122c245123d3216655891e986730cc48f4c6d98da247a608cc85123d2cde59b891e94db191c5364bd397a6247a31fc63f123d2ef6608891e96472c8c48f4b93977a247a513ca27123d2d365a6891e847b08f448f42398472247a121c243123d1c6e38d891e8cb7196c48f47238e46247a38fc71f123d1c5638a891e8cbb197448f47218e42247a30cc619123d08fe11f891e8f331e6448f469d8d3a247a34cc699123d1a7e34f891e8f3b1e7448f46978d2e247a34dc69b123d0936323824c8493191c12447278c8e1c9a335c66b123d1996332891e8cc7198c48f46678cce247a330c661123d1c9632387249447191c51147198e32247a32fc65f123d1876323861c8c2f185c48f46118c22247a21dc64708751cb6323872c8d53191c3544a35946a247a34ac695123d1aae32386aa8f3f191c3cf48d389921d02440c18307d90cae46188ab071e266a0d6c437110208c204fc1ad1725027658b80270c51025e072832a80231b3c39d400f819214d2003c09d012e027c4698011000e003c461838f1155343664983f28a3f1cf43a18185057a2352175c2eb1db9146628c851f02b53416053844e998b16446624d03996e36fc58987c90b26223c6814b7b85b60fa45bd8da90b16063453e4abf84022afa0a2cfe1028a2ab2680c56720f12c260758b09004e0cba677c06d06ea0a1a676c25911152d7e15e87408d73137404d86a70eb21ae45af4ceb855200c410e43cf86d20bfc4008c7d0f362d047f083cf1d0912ee0308e6e87b708dc1ed4177900e0bfc37386a30ea61e2c0918aad1fc231f41ff872d09762fd423f8cd516be03cc0bb4a498842159c524413586520c2419781af026a04ec1f683f3031202a400f8f6c998b1b3c7244cbd8d422bea65bc7a70b161f0a384c3bd0e11)) (q (ReplayFast.packedGroup 6 0x8344a94e51874e275c1358caf13e611cc238846d0126024404686c70d9e347457dc6970c222bea70dccaf13e612cc256879113d637e636786830e7534a60eb89f6802312cc2568010991b149c290810901ee16a42ce887308a60c544684c2b995e075a5c0c67d0a2f12c4257851696e313643ad42eb8cfa152c25882eb1c112b1e25884af1839106e2b3841b0ab52a762b481cd0c0111762a6845c82ef0dd40bb49ed830a27b2296c47d0a59050e1ba8142946b0dd451a467b8cf62dc236ec3d70db928fe3538f3690b70dd442d47f9839239422ddc7f90b7522be2d290049107026c45748138d4630aa406c5671e7500f6403803c8bb7176c40648118bb620422b5c5db0ad516fe2ed85be8b7b176c2de456f8bb615ba405c5db1025138e2ed84e289cf176c27344e18bb613822ebc5db0bad17fe2ff88828bf317e444145fd8bfa220a2fdc5fb110517de2fb88828c03180444141cb8396220a0dcc1b9110506f60de88828b431684441459f8b3e220a2cec59d110507360e688828ad315a444145f18be2220a2fac5f51105137e26f88828be717cc44144db89b6220a26cc4d9110517562ea88828ba7174c44145d18ba2220a2f6c5ed1105135e26b88828b5316a444145b18b62220a2d7c5af1105134e26988828fff1ffc44145ad8b5a220a0e1c1c3110507160e288828b6716cc44148099016220a2b2c565110516ae2d58882900b201444147fb8ff6220a401c8031105071e0e388828ac72024441455b8ac6220a01ec7f9100a00f2229c017002a0034439441b99ae23ea1d3c4530d1a106c49a826b1a461b1c4a9855b13ce18fc4f586cf074e27ca31fc791041a2db22adc4af095a155c2238409081a18fc4f5445388a6220c20d8935087a09ac4f7869d0ab627dc38c87ff147e10e45c986650efa08f465580a2913b10e4563455b8a962272229c5db08a61f6401e8f3103ad114e2ae84af095a156c20484531f6627ba229c55b13ee106c49a843d04d62a7434489eb08a627cc64689e7085637e44a94a9d8ab610242ae84af095a111a2adc41b126a09ac5c089e70ab627ac3c88d6512a5156e25984ad0d122a744f7873b0d9e156a657c953074f0e9c48a4c5d896212bc3b38532953b1574258826b083624d434e89f71702279c21e84af122a3d1c4da8cd711f610e42998b9309d21dbc54e4b818aba12bc2568b8113d61a2462e4b81883624d41358699191a2e044f94c8d8aba32ba5c0c611096612b46468e1b13de1b1c346873a883712bc25686930a96113c223804b08362e044f34caf8b22349220dc46d096212bc27e85330ece13cc19381f303d6106a54ec4b1095a17942c3852901fa24524cfc5871a49227625884af1d2232ba43dc6931a51106e43d841a8a2f14cc175c7631bb909ae25885170ec63cac17589e704d6220c2a98d250b22156e48a89f3074e254a175c55b13ee145c30289eb0c0612cc25784ad0f22108417589ef0cee195c39d86c71d52190c49a822912a6262410c820510e613dc42ace0b133d0bae7968cbc84d7145c301860513d6156c4fb826b13de21544a986eb05d62a7465e88fb136a00144f348558a2e1d8c2588f2a84d7176c28b860513d618343ae8765096612b433b8f51136a09ac39d847308e211b41938329004607ec428885510a62f1c44e88b501c6165c3e386d89533291c193802303f5196625884af0a8e14ca2adc5170eba32ba28bc51713d619c46ee45178a2e27bc33b8ddc8a2f3cbc49a84b3095e377432c867d043e275c54c8f3511f6145c4f3855b17012a664418a9911f63d5666b89b51ea324547a3c385133d335e2af8cd695332a6479ec2f712a52a660368a9912a53cde17f8bc09e6b1a8c2b4806d09b210ec2344f31873e245228bc43b0a2d3cbe33f8ddc9e5b1bac4a9426b8cfe37743018f1b13de19fc25784ad12a61bac13588fb000a279c65e89d71a531584694426b9e3627bc4a986eb0cfe12bc25986570eba12c43f189f70ec609ac44182eb1e57275c537c54b1c110bae3ff86eb09b215a4350875b05d60bec53785d50bfd09ae3018f2b13ae1a8457d89e70aa634942c3859104d627ca795c765095e12b42ae844f04a60c9a78dc67f096612b416f87409bbb12bc259865096f7334471885931bb9285e159855f035e17ac058899090cf157c0d78cd107e6219c3e487c70bd6285c3d384930e7234ea433c1af0abe334409a80e50fbe0fcc52882b30b26162c02c827108ee29045d18dd310ce22fc0e982e50e2202a446286590a6204e202cc55f1e7e162c2c981af19a20fcc528813504e22dec6e080e5105a01644374a3b9c8e28ea789c4bf0b2617aa676caed138100f601e815f007a15568089012807b00f42aa8ced11e20e3c47a4ced9106157c67681af19a20fcc52882b31e263c6c1dd8b951e43171c4624f1b9f7a1552789c88319da15547de855f035e33441f98a5117ba0eec79b8b1299db3fd42aa4bbb99da34ea2aac7bf102200f448789250aaa2c4c44188ed0abe2f742c5891519fe35e46ff89210b0e1b1c16a8a5107721f7c6318135120e247406e8b95014a375c5dd89050842109c271899485cf02b44318d1705cd3c3e21085671519378e3b58de29e171b3c0f98a049e0f31ac77280eb1e35364e1f583ed05ae364a607c2f505d2028a0a1ce0f0476050c5564a35981e) (q (ReplayFast.packedGroup 6 0x1ece0088dde8443004411047af8022373a3a2c0111bb1197e0088c7e8cbb00446b546598022329a2e9c01119f116d60088a7c8b07004469d45818022223223bc01108ed15f600888168af7004441045178022223a259c011112112c6008883a895f004441b44ad802220ca04ac011012911ce008883088e30044644446d8022222a22ac0111045114e0088930883f00446ff43c180220f0220dc011174504460088110874f004459f436589ae18021b1c4391bd90cf6346893286671dd43c08e6e85d70bac3d98cf485d72bb41758b690f6601344d142ef809a255a175c7b10f5e1df43c58f9105d60bba198c5b50a510bbe3e6864285d70bac3c587af0f623e443bf8f4d0a5203d43d98daa85d71ecc486426b8eca0cf432a41d789b6118a048c745012106562bd8f56829316042c18788828b23c4002894c8127084454a40918baa1fca035c211145900460088ac713cd004600884af095a02444f5806b0ede05144eb83a70aba1a244b78ea501250516035876f012227ac0088547028a108c0ca896f1e5a1864439814911f6335c1b189b4832b051421180110a8e01ac3c284b1095e09ac30c861710e62f4448a80f502c63c9454541498022159c4cf8a7080d702444f5814900d627ba0a4c0110a8e0524204809113d606544b781d7126a081e3458fa483af09ac1d389d70d36108c0088caf13e612c42598e8f19a227dc0d18b931412282c4c98c5d122a115410f887313120d1407a811918de23ea0cac149012227ac00881950cda1a2c3448671126a275c0eb8d250f2a161c48a8107072e149420d89b483af108c3bc84f709ea10145e887151bdd06563ca8149081202444f58caf13e6004425884b3095e12b47968e8f088e17944fb89d70b0e35b448a8455020e14942748658829300440a289d7074e15740eb41458022151c0ca88fb028a05220ebc96f0f2a024a0cacf55002105162c38144812332bc4f984b10966024474789f6828b394c48a40918022151c048896f074e275c1358a2703d210843088791096212bc0a48587122a394c47d81450a66262427488548293349400840918f22024404985470021024e00884b1095e12b42f28587122a041c29484e90a65024600884af095a102421089d70aba30ac4fb84470842275c346867d13de023621c8bda802332bc008808d100634a2046c011185627dc3ff89ef1ca225bc3ca89b508e611c423680930122023425984ad00d634744728cde80d732bc4f984b3095a37e2008ccaf040e27ac008896f074e09ac72889d713de136403589351e7a2ef4694406b874e275c26c826b195e27cc0f98c2b13ee36143638a048023081c4f580110cda2dd434586890ce227bc49a89d709b201ac38a8f3d0eb101ae0eb84d90ab61e540a481950eb2020417785d300d62f44235419583ae13642ad87950292197c38d865d00d611ac5e8857d0af215ec2e98aa50f1238641988e2080d7156c0a4806b08ae028c199819508a616a430041d789b2156c0a48e9308c211a420e81d70e361c5405185d308a5075e3ac826d0cc9004600889ef040e27ac65784b1095e0d9429d85650ab610e447d89d71c360bac49a853903ae04644fb852b13110d9610389eb06ca275c7968c8c86cb00444f78149040e27ac26c8c2b13ee17546ee8bbd05f6254a1b1c54f195e12c4257853903ae043c08c89f706c62622008ccaf13e6081c00889ea840f081c4f78e5116ea25bc1b289d700de10ec74889b50a2e3c6c2a789351a0223ea1b2ce5112de0d9410b895286cb1e442a584b3095e12b46a58447173a1cea103c14906ca081c4eb43658f22156c21086a1164a0ccc22985a9151e107a199c5790af61482103c207126a1a4c21e8c2b13ee10e42a5851717b50bae25784ad10f5081e19986a305d6081a199c43d0a7610e45c042eb8f221a8c1d3896f04223bc41278caf02920d941b78373136a23ec0eb89f70ba21b847c88812840f0e9c4b78211087a12cc2578d7f0212040c07b8cf310e6087c11c867d0cad052625784ad1a463aa47978be30f223cd44eb83a712de0ccc79582eb08a613d42ce85fb1c32148429284090292111c1d3896f040e19b4798867d126a08e414142eb9a463cd44eb8caf05d634a2199cf3513ae348c7548be30f223cbc61589f70666114c175cd4d05d61e62199c4f50b3a0ccc2924f3597c61e446918ea91e5e136421086a10bee2c942ce84529e6319fc349806f13ad2f8e4f58be31e5b19c46eec6051bb92f8e6578d231d523cbc796869b09b217dc2ff859d08a62f8c38a8ab10fe634a2796c9d71e5a27aa797c4d70b5217da796cea90d1232362a583a712de1e5465784b1095e12b429981d7088e13a464689f69d53348c65784b1095e12b429d85650ab623ec4eb8439170227ac3448e1b0a72075c227811913ee014c4c4852b1269386e344851697032e046578bdb1a51348e4f78e1b1a462dd4728896f096612b475489b519bf352c39d8cdf0d8e0b7c4a98935042e18fc31e85170d4a3cae2a589d6991b1024646406f8d2e01ba754c9ef1ca225bc748c39512a5348e4f58caf13e627bc3678d2316eb239434189ea91cb19dc3368e5112de01bc34689d680df156c4728421144e2dd423384610422086c081806e9ca311cc238846d0126024404683a704d6275c7288d230d1e1a0c49a8d1d144e) (ReplayFast.packedGroup 6 0x340421d8be293ef13dc20249b78b0e17e24a0c5530b2230aa49ec1cb014523f603d8c0a91ef136c3004891860e0c9c0fb81ef181a291c72380051ce2053c4fb483b856221ca419c10f17711b460798f288d6f156c27dc4d90c01068623e84d70bfa068425c4347887e23b408c8347121235cc241c3bf121d0e063528d62868f2bcc491843f11da04642a78381076e37d427d83470c9e2c7221fc43f1212337424145d38d462482261c5691885120e491843f121204b400783810f460edc58e8b2907da1f9438689ed015a20c221fc3bf19a2243a1dfccdf121908861db8b1c813f13643a8400f8a8e171c2418307013e04b411084fd0ba63a3c26183b7077e0ef421f85930b16003a325c4f3023614d2007c32706522c4c01186af0966210407680cd001d174e41484c3076e0cea21fc83b1066179a110c82909860edc110833b938226b41c289228443130c1db833b1122088219dc5c71d1e130c1db89410b2208866aa89b6813f120c2a384c3077a0efc2e386d11d1e1bfc2e9843f11fa046404f833b177214d429c80950442250410f876309e210cc327885d117e093c2c9866504621c0c0e986b6887f1b4441485c7145610fc44845d389860edc2e98afd11ed174e2e985470906171c3688e8f0dfe130c08c833b177214d429c843d128210d410f84e9086615bc2c3864a8ba7120c2a386d10b8e3a3c26180dd148a38a408c85d303a62ee22e9c5c70a6a13cc04f833b026e174c02488188da3120c2a3882909860ef41df85c7120604645ec809f177214d429c8a01012a087c274875f0866217445f8a9f0dfe0cec327843d0ade24f432580dd148a1b4409b493d8b0e3d3c55186ad0e1d192e2928ae30ed619aa19dc5c70232027c19d853889072c1449e433b8b8e0cec1de83bf193e192c324864f090510fe2a38d9f180610fc2f24b0589860edc1c04a2b97b2164448142218a8e171c261833b10520efc500893911fa25043498053023204dc09c809f0a6a0d142f184f308a20094110438194560e048244a2b9a8e266249ec93d098527a635787c49283130c1de83bf076e171c2a38c3f0bce20ec2f286af106612fc08c8f610b690bb61768e0e927b24244b383b7070a25a2448c7a309860ef41df85c70a8e13ac2c8833b1d6a41042a38d9f1076327a414c4c3076e20a241dccf50bcd20a682d8cf68fd3184431e47ab8d5e1c3a35bc66d0e1e1abc31586b7127a1a7450846b78d321a544a0433b8ece0cec29a448389060d12325c5c70ec6192c299448389061ada325c75d0c962a7a3d4c97311e624a44b68d0112ed15ee036856702b5130e6c885c70a8e28ac57487e9160a047408d875f0f561ea437f83410a66087c15d84330c9e1994261866d0bca15ec239809513d220ec414885d092a11444488055000208c22bdc5c70a8e2ba43d587e90f5228ac08e8b0506820aec3af85330c9e130c2f2821f0dfe10cc332866d169233cc7908e0d08a21254444857b0afa1d0c45088b10b36103436c4cf5815e1792679c0890b8e151c57487e91e421d7c3d587a90a66130c21b85e510fa21fc28b88bb09321d0c3874cdf8706241a66bc809039a0ffa668c3b7039d2e6616e8b98995f10242068a030aca16b46f34ca7940a1b341938e251b3a09c264ac369047e3b3a618c4d7085902de3758d8e816702dc0598464861b206c30381ed061a30c2649c4d9038615a430049f788a627da646c06d13c932263528ac2990f1e9463fc7c50d631ac43578a9498c710d468d883c8beb20242fa4731886a1814206853f17ce3a643288b77161a111c0c582bb16221cc43c7446b8d4e13642354c5d9106028a628c69d047e3442623c2bb0f1d03c6078812306cd30ce09180ef1a5605740514bf797ee39ba617c027004a0cba035c79306e601aa616c0f901de22ca615c14f1ce21f1c5f587c915fe1e9424b8a2d064d302e3c685ab0fad2fde18d831d1165011e1a38345076a011a53fc7051b2e29fc7b5865697c7322c0918dcc97a31fbc26f82cc952b19f46c546fd8e2e35342ea8b92838b0714051449f8ba22a521e8cc330e32127c3ac86fd09be0f446114bbb8a9641b25d1c4390cc12e7638c8d8e972b04645354b9385f61d5a5c7c2eb18a12e0626c846896eb137c2ff44e38136138a2fac4df0bea39825b8c4351fd90e561ca8972967f1a9c5b84b1584b218841858769019a0ca2376c47711f6183c3764b0789321abc2c14aed884216b47294ad18f223bc47ca4ac789ea16745124a958f323a1a547c7b51629105e20b8a7d90f211b2531c7ff05aa0bec1f585d51ab529065388974947b206c22a4a3b809a25ca008c011147509c60088270945b00445dd42e780220b9a505c0111b25073e00881ce93ef004477949f380223902427c011109d27be0088b9493d7004462349e78022324a4ebc0111a0526d60088c62934300446864135802204d24cfc011181520e6008883893130044717496f80222c1a364c0110d91254e0088bf6926b0044531493180222b4248dc011192924560088b8e894b004425248fb80222902472c0111b852246008891a911f0044643488d8022345a445c0111b4521ce0088a3c90ab0044831483b80223662303c0110c0d20de00889a0906700446174831802230b2023c011008d208e0088ee69043004474b481780223a523e6c0111b81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x383c11b836d02b200a403683f70da3228c077891287ef0ff411d8e0f06da01d40ac806717ea01b43ec813d0c6a08dc086854b07ee2eec404814d1b761b444ff467988c606ec26d46359c1e0db442d888102a90ff609e810d06da0fe413e806d00c2019c7428bf515b21ddc1ab8123027e1dac09280a300ea01141fe86350ef219e445181e70512254233cc7a30f7e04f41b6854b17761f1c4048587029a36ec29289fe8c6b22cc0f3828912c50ff61f383fd13ca28842a58563197e13146da43fd821e0ff44f188070ac6278428ec54709c3171c46d43fd8a960fdc5dd880909c10fde5dd8562873730b407787a318c20062196cff71d95020e1b3856a80eb04f4003810d06da0ff4041806d0ace15a4677845f1cb21a9413e866d043e08dc0dd8e8515e21ff43fa8123065a0e6c03a895b119200645e288dc865b24644918921178a24720ddc5db073e24942e382d11241020e086836d07ee0ff409e853b010613f42b5880319ae158c0a689e113ca19dc53f9039073625420a6c36d027a13840a6813d06da10d46dd8be71242043c556835b156628a43bc8c33003105367388a1f0a7e10d42868dbf0a2e2f9c45289a481070db41fb83fd027a001c0dd8083024604940a3827d050e087c11d82370bb21aa40518c7d0e9e1fd425a807712a23a645dd8a14810706ec086836d07ee0ff409e814d010615ac66b85630659020e086836d15e20fdc559813d0aca020c1b3c10106bf03cc25a40838aca0fdc1b68357043e04341ad87790ed62bc45598aad07fa04f4003853b06ce054466a804500c212d40418e77100e14a4511840920060a864f089dd18f62792041c0a3096e0db461983ad010614a421784a308fe0a82041c36d1866028c1af808308fe3b8a0a6c3f7021a0db41ad87790ed62bc45598aad03760ff409e87d1065a335c3a6856b050e0184033814d0146274c217852906be12d64518bbb11650d7e1b68c3301b605a42df41bb87ee0ff4086813d06da06ec13f83db050e12ec11d8067028e05340518ad906ce1ddc3b587791d963abc32087d10802238c19684b716c106ee086836d07ee001c09e86a306be06ec1ad8357065a319c13a856302a214742b541bb86be1a8c1b683f707fa001c29d813d024604940a3814104fa2afc10f823b06aa12d44ec89ff0ad6200c33c81bb140512d62b28791096a146432186311cee1df430985db0e4e1fda318c5790bad12d63c88a1b129d0d7e351810d06da0fdc1fe813d0d8e1f4431a8631065a04940a3814104fa087c11d8355194a0d7c2b285db096a1dfc3d087b50f6e274c3e289f4896b1e243fb84f50bad0d7e50089d913fe19e43e2432d8a762bc41ab85db043e15945018a0113b227fc3d181bb93723182086c13d06da1e143b9831d06320c6c196810d04fa0a1c0a1821f069a0d241ff815902a212d40dd86a50d46190c1af8e3b13450d7e3e886c70a760d7c40184e116261c86616892489c328745108dbb13c50d7e3e8834a837704f41b685d906360d7c06e84e1175a1c8440381ba8e43176c1ce839f12c604f448e8c7b12bd138618d831d09c119be500810111b9176666b85690d51138680b88c3020224621afc13d1002200c3fe86a90ace0d2c80b8918869703745d681bba012248a086c32d06360c7418887810ef61dcc3c2813d06da2aa41af81bb079604941378e3502a20d2c25a8641021912d601b8d66821b0bcc7fd810d020222aa086c10d006e2aa417982d507ce2a6c4ad866f12ae12d43f887ef0876175437f8a430ad512d640187fd178a25821a5caa903760cb41b6812502a21dec1af826f05e61dcc3c2834b006e19044b1877b06be087c17983e71536256c63d813c86970bcc18d831d11550cb618e831b00c2091618c899a827b0db4764879d047e371c51a813d04fa2d340a1806100ce09145fa87850ee61e1c18e831b1b1222f4451848508f6043c092813f028e12d40518f230a9625744648bf7097210342758507205a26da09ecdc706da04f4033827b1b2a091209ecdc7146a08fc3ce813d01360cb418885d901e207fc10783cd06950cb619681fd192a252a196c23f06da0cb472b83cd0f3a0d74091813d0136371c51a8c950696082c4a5436b9eb626b21a5c487080e1ca46b0432d86360c743c2813d0392026c6e38a35047e1e741b68d61065a0f341a5872902a200d4243432d8f3a1e1411f8d61063a0c6c724813d0392026c5f18dc7146a3b241b68d89168233ac3fa832d02b600d4243847b0e521384401432d828217cc2b584e1093a271209ecc5b0cda2f8c6e38a35192a08fc3ce8ec906da09145fa87850ee61e1c188831d063636247248125014635844ae8721165204f41b58e49060a07a4196815b17b2082c61f85db075a256c4a88c43195e3bec5104c439c7e258261fc5631cee27142b54bd9917a121423d821d116638fc1ce89f4865b07a406e8035065a231a1b5cdc7146a0daa09ec10f039a070409e4b299b12043c6e3836d07fe3ac40e6813d827a001c293904b1249126e1b6827d0286019c730436b992a26aa05ec523093635f42178099017a1e440ad815314e20dac0954b058f8e1a242c987c50d9a329c58a87b295fb1a9453c4a1b8f22084c2158a1a8703156c5638c8907021e0c3098e4b0b522892579c4970926111a551c1cb148b06f40514a2b80da) (ReplayFast.packedGroup 6 0x17cc2b584dd0951065e17e8075027a0db40cb81c9006a082c137810f024a2aa4142821f0e52254217ec07506da07641b38ada84f30f2c72f41c9839215940cb83f5027a01d4243827905fe0bf41318adf00320ccc1fc8abd0cf109e609e819707ea07242b28aab00ea07a41b68285043e09e404c812504de0cd406e88c706be2be4742427987ea04f4242848711460db42eb8729021e09bc1af83cf079a1e6c57887270b3107260cb83f5027a2aac707836d054238d40878aa915b60a14451821f0e51065e09e843b07ea2aac707836d0ace2c7c71a8ab915522b6a017c13d00ea0db413c8269005e1a9c21d84a90ba6159c54b819708c60a8408784050392116c24d80190a3a22ca24dc07503fa126c1e2894a89370db45a08b5d0bb61f4c5db445b97ea139c23d849d176e2d72202c13d0876159c231836d152e073426d84d317ea09d42f88bb716ba0d6424384850ee6122a150c36d054107261b683cd0f360d5c5ae8359024a121c242847b080a1dcc3a7848b0a4e1ff407e85be832f0db454b85670d4a1a9c03a826904f210247248d6708b610740ed81fd0936065c1e689fc832f0db454b813d00ea07a428c81c91c1e0ccc5fa8aad05a61c94244819711b114662b3813d00ea07a41b6857b01fa021c3fc8bf504ea176c1c388d8893704f41b681cd093638d428c80fd0c0217e4043880309721fe42448bf501461c9416945d3805e1a9c35289ff13f601d40f4813d1cba33a450044a9887600e401a820b12ae159c406849b10b6118c24e84e6805f01d41348279027a0db4532802f0952174c109803500621aa41e78a031776073466b815b17ea17d43fa45d380ea23240fe895689530db40918357078a268a017c13d00ea0fd42e9802f095222cc1e786a90fa30834455474f8f360f341e7836d188a0ffc2eb81cc895304f403a81fd04021aa41e78962805f174c53287d907ea04f403a826904f20db42a584a9039a159424d8e3501fa00bc24284b90c8e328c00c4647839a335c4048b7517e900be0e6807504f204f41b681fd04021aa466b880917ea137c01786008ba7299403a836d006a126c09e807504261aa41e7820b0952258a25acd4f188e365a254c13d06da2eea24dc1cd0aca056a1fac12301e609ba1a5c1fd12a10cb6105895085432ab4733426f86da2ab4707815082872fd417e8075155a383c1b6810d02a200d440485f50fea0aa40bc84a8821b01d41b6826700ce2fd41ab40838cee0a8203ac74f065a0db40a184b501060ff403a85d313c101d63a7836d028604f424d84b501060ff410f80751d32244a03ac64706da01d40a1813d021a0d2c24d84b502a2056429d808307fa159413783f5050e1a8c48e874f865a01d40a1836d027a04341a5849b096a191c0a881590a76020c1fe856504de0fd45fa8237047628a40bc80ef0ff217d400c45d38936087c09e8143096a0db432381511d320cb403a810d0696056429d808307fa159413783f5050e174c48e44a9810e068625481a08e4325ec3518976865b0db40a184b501060ff43238075027a04341a5849b02a2056429d856504de0fd4143866d076208dc10f872105431c1478f8c6084df087c1ff835b05fe09bc196874f054227746dd8a1485433a64150474f93c23a64508432d8ed61ddc19646478936050c03a836d00ce09b473043fd80da15a40ac4083827a12d424d823700ea050c1a5836d07fa020c036815902a2159c32383ff05fe287c4ff8d3f0e9a2482323cbf5078a0fd432389aa810712d40a1836d01061d3c5fa80670ad605623a7c4b50936050c03a836d16820ffc7cb826d0ad638d2041c083093512d624d823b00ea12d224dc07506da126c1b3caa907ea397a041c07502860d2c09e836d047608dc1b3808300c2054425ac125069e2d04051408387fa020c0a1834b00ea04f41b68bbb096a278409182ff19aa3982041c143069601d409e836d143e0bfc24d83ff046e2fd41a7806719aa020c0ac474d873e402233cce9f11650ff60a1834b00ea04f41b683fd09360ffc10f823717ea0d3c1fb8cd487fb050c1a5813d06da2aa41fa812515660d5c10f826d02a20fde33b872105db171c168414385da050a13ac36d04ea0ffa1a5c075021a3a141e68b4084eb38d4554407587ee01d41fe823b0c6a03747078237021a09d43a681230696228c4f2810110061ff44ec8bad13c50d2e03a83fd047618d40868e0f07ee09d43a6813f06da049455482870cda028c1aa8123027a10ec11b821f1c2e396433c88030ffa151c1a5805b01fa230a1a5c0dd069622f400c88dd198a23221a5c0f90696246233cc43b0cf222ca3a6c36d15e232340ac427587ee04f403a83fd047618d47078237043e04341b6843d0cfa152c394810f15e20564014806704ea22cc5fa8ad901e6280c765873114291ca62a584350cfa353a1fbc13d00ea0ff411d8635043e0db41fb810f024a04fc55482870cda1ca421a854b1a9d1ca61fe823b07ee049405180750c6a0d540918237043e04f43a681010e511d3621d8401090e121423d88a309ba27c470b8c7b11791ca603a83fd047618d41fb813f06da049455482870cda383c0518123027a10ec3ec8237043e1ca44ec88c91cb219e601b86788e53048c08780dd0a82353c587902d156e17042c385f909b6228c07c903887ef01d41fe823b0c6a)) (q (ReplayFast.packedGroup 6 0x43c1a78c8f18be194a059c36d1a56244a043c311000e26cc1b6812d00ce09ec74289e51dda023a041c32d114501d61b68a6112a200c4451823703fa09fa018c0611cf500ae1b6866d0cee19f433889e113ba006456b89508033006410689508033019c030800b11460c7474289e5000e26cc0158123063a019c1b680f3151600645da8f970eee05a4568401980ce0db400c819904fe00be11d80a2805701344ec401982460c74030836d010209b40ce81990ef23b2c07980da80170db418d82370402315c1ed82bf01020bdc092819d06ae1dac1ea8ef10539001e09e8075000e01b400582011e2a0db409e800700da0434087813f00ea09dc0338bf5001607f4100826704f2028c13d8e6d0ef2051c3b582a312ae076c16986ff0a82365c21a8950801701d4003827706da04340338bf5027e051c091810f04ce09e4051802b00da04f47248487114619f421a854b1b2e1bfc5f382d311920a9414f8de31d55001e041836d04f22aa40178075000e0a8408781230032154c005803101ba00d424284eb205a2e8445988dd0ffa1d3a018c00b000e0a84091836d00ea056c0e080310426230a018c00706da00bc00c82a1021e020c09e807503d2021c51f83cf0061021e003885b06da056c0e081a30c6a01d415081230016392401780190aa604f421d808304f22aa414286a908c612f4273847d08fe11ec10580870e9e1ff42f585911245021e1e4872505a60a7c1c381c880170064003813d0876020c1b6827915520a1401784fd00ea002c0ed81dd0402021c35380b30c6a216c1e48d6905a61c9423f843109ce118a059c07503fe07f401780070542048c27e8c1917f1021e041836d04f22aa41428075040204f435483cf005e006400382a1021e07a4018c031177605d2018d02d13c90066003808306da09e4554828500ea04f40e68019040200c435483cf0c8e335c40484b90af22fd426f860080630db403a8007039a056c1508123005e13f400c81ff17f200c41b681cd02b609d45fa817b11ed00c6017808306da09e455482850d4e01d40e6815b0542048c27e81ff17f20e1410081fd0cda04f40f4856312b618141b589aa803301d4003836d039a056c01a82a1024604f421d808304f22aa4142802f03d239242438031117a328445186a708c6006426d8bf507fe200c19a8bd8806301d401a81230fa1001e041836d04f22aa4142813d00ea021c01880f1063a048c76e8aad04de0d5c57887770ed61dd407783c50166187400385690d52083431c82990d8a0eb42b18196800f020c1b680870062048c13c8aad014603c4004800715520a1401784fd00ea15ac352845f043a0aa43fa40b3810e00c418e836d02462bc40418357005e13f451f856b0285021e003808306da09e45548285005e13f403a813d001607740fe820103fe077c0598a3f079e15ac2ec85f5028620245fa83530fea0684043839f02fa1e5c2fe8195097102ce03a820103fa001c041836d04f22aa4142802f027a1aa42b480b307620f341e28963163626aa059c35716ba0ffc087879b029a176a018c00701060db413c8aa9050a00bc27e813d00ea02cc1098035041609bc087803117ea17641ff856b0d4e05b40a6d02d029905b62ed879b1d56252a0a6c7fd16cd00c6109803108be15ac0a0c4df0d5102ce0598323000e14ec041836d04f22aa4142802f027a01d40a6810f02822f9c21a88a30d4e1a942618019043a22f45e2839d11b905361b68357078a266a059c075049e02cc10188c68167083c03a4083805e13f403a813d06da08ec11b82630106048c092834f1c92028c21d814d048a02cc0b6820f841e06ee105894682db07a41278019118e131c1cc88bd1cba332a0a6c0750476020c09e843b046e048c724810f04d2087c2338635006a1ca445140b380ea098c1b6823b1c1e020c1a783ff027a10ec09280a3046e048c7248355069a00bc27e8245016605b44018563029905b61b684fd00ea098c11b8e490476028c09e843b048a383c1ff821f02da05343e787cb19a6084c51181ba82db0c8c03a826306da08ec70783ff046e04f41f387fd05fa175c0b682ff189e0eb217fc383158a277c59a42fd89121edc24287270fee082c540862d075902ce1b6802f09fa01d41318083069e08dc0918e4904760494051813d087609140a08e0f07fe0d541a68269070a0e7c0a688030ad6119405984d505fa12243db87270fee15fc318817e85fb05c42de817e829b14ec1b683ff00ea176c2b485f3029a228c018c03113a1091666b84dd0ad5065e3eb85af0b3e0052041c197078a0db411d8e0f02b209bc0178245010605de1ce89ac810709bc03a8335005e13f411b836d0476383c0ac8197048a1d345fc83c5079a0ec401a826304d2087c09e8aa7075a05dc4d780831355091603a8335078a0f341d88035046e04f43df8c21075a30b41cd8bdd0b22050a0cbc26f06da09145788196848b01d401a8237063a09120cbc26f0476383c1b681590a7600bc1b6823b1c1e01d413183ff046e087c09e819705fa07241fb880712410bf606e8bad0e9907268068924832f01d4131836d0476383c1ff8035046e0ff466b8563029a1b42017c02f05fa065c0e488c9024609bc0778918839300bc0cb8aab1c1e01d409e836d007200d4018826f0c6a049455480a308760a144e8834f1682) (ReplayFast.packedGroup 6 0x1ca410f816d0d463adc4bf879b016a231c18d82010c2a35a4742898b1202315c0338039017e0a7435d847f151e021c321415d91ae056a05ac36d00c204042158213007609f405a80a31d0a0b140ae89c482db10e46f6836d01023adc4bf810d118e018459d410d86da0c6c10080bb1d0903061b684bb07b6231a040c36d0102002c25d88c6805b151c07d8125021e0db4016897f021a028c033816d01821e7411f8d8d050a37442198b0a82db00b44bf85c70a8e03ec087836d0a6a1d7c4b38a9f0fce0c641d8816c821b00b44bf85c70a8e03ec0928123021e0db408685350ebe259c54f831907a605b672b8bbb0e0a41cc4b6410d86da04340368061087225b44638bbb1a31043611d836d050a010e6078946805b001c07d812502460db43cd8043021a028c1668e8504762d743b98787118e0184080802d160214a40aec6310279043602180fb018208fc08640c192ee001c07d8123087603044b68e99043e043601c89468183019c1b68567163e11a446382371eb1010e4bb800701f60494091836d0086043403685670d3e0574060805b02cf0534463415d8f360db41668e8516ba1dcc3c38c91118d03062b3806d017e0304231840908462aec46381e9120104362a3866d0fb225dc07d8125021e0db44b6810d12f63a040408e99086a087c6cb85390dfe17042e4813d014a019c25a827d0d5e3c6209ec79b059a1664742410d8f3603ec092872f0d52251c11f803901463a143c2895c80730494091836d00ce31944d488c6800f03ec091836d021a001c1a7894702ba366a003c10d013604b407d89730a7a00bc047897f12ee043c09e8123000e0db45ae88c7007225ec58785c10d7e202c3d687f70dfe251c632821f1cb608fa01cc10d013604b407d89730a7a00bc047897f12ee04941b68e81087619c4398896d09ba00e4698415d821a019c07d812506da05364d48946821b04b407d89730a7a00bc047897f021e04f4092812306da028c166823b16ba0434463402f824a048c087836d028601b43528be315aa10ec463821300ca00bc1414143887225b46f88dec827b25cc3cd902d12fd043603089730a7a03ec087836d025a023c4bf879b1ad21e0458785c10fee03fe16281bb04f903ee1b680ff15660d5c11d8909027a393c07d836d021900ee2158213007504f61b68909018628a475380a3118e13dc0ae410d82aa0544036856a81ff03fc11b836d021a030c166410d81fe0d2411d800701e2050c07f823704760db4463896700c204041ea8c5d02a103fe08680ff000e0db409e88c7063a3b743cd80f1028703cc545819901460f8c4418bec827b0db45608dcb0f3603c44bf896707aa028c033888302b2159c5dd896c81ff0db407f836d00c203c408081510326220c051810d87a6259a07fc2cd18ca251a078c973009a25fa06dc06703960562061c90901f634aa059c7951db1019670e80c300c9020e15d8de480fb0f540514041915a3a64306881480570c7457280410146036c1ea877906b500660158951000e26cc091831d06da0064079807d13ca1e6c742835b00ce0ec4685407d863a03cc0918a8b06da1f644ce8bed110601060b38ae50145006600389b306da04b412789d90082279404788490c3e2784543801915ad01061b68eef133900ae01589e501060104451831b12023a1417a895080832544078807d12da020c01589e501660db403a804080fb03fc3c988e880eb0ba452e404180ea01f44ec8007064603c401589e501660db4086810f024a323c0518c0f0b82319473e834f027a156431b86f5194a010459a83aa827b21840a140f180ea020c01589e501660db43548283050e08ec4a88c0f024a043203ec02b13ca02cc041807c8167018403388a306363a1203ec02b13ca01d41b6807d047608dc45180b31d0a0d3407840b3820202cc215803b00ee2542059c6a91cfa254203ec02b13ca1e6c03a836d04fa0a0c354879100fa228c18d8b5d18ae3a144c58ab105ea2e0c23f86bb1f563454043c8d70a1e056a03ec07506da0a0c354827d005627943cd8101085600ec05a8479133900ae00389b300ea2784015836d0fb21c1442489d900fa228c0308101133a021c44180b308f21ddc196876b04fa0a0c16a86a90e7a10ac5cd40b3843e08ec1768a44810f05440ad810f0a7613842b2407580ea228c03ec95117be267203ac083000e26cc043896d0e5e093c03a8a870d460db4096806101662794047810112a20bdc13e823b149a278c5898bdd0d8e161c489807d1452393c01d82ad071e04941a6835502b605fc28d81e5029205c2059c36d00c2254417b827d047600ac059821f0c0a194c37f824f027a27640a68ae71339053608086ff12a21e6c00d8605021e04941a6834f014601dc01d8409085238943148b1103de1b1c15681e50286170429a84f3029a13c4229800d0bae278c3da87ff181505362b881950f1a114c4f141438f361fdc59a87b516ad04f611d879b0fb20434087834f161e17043fb87f30f422da43ff8c5913c504361b680f19452244a059c06106da14ec2a0854713b204040c8893d02b5020e1a58082810f28dc03a86a3010e0c44397824f150e181400389b306da04b4059810301fe023c4518bab046e1e6c5ea40b38622001c4d9802b06da04b419b876b0eda1e545ea89d9011e087c5d58e850166))) (q (q (ReplayFast.packedGroup 6 0x3b140a0807d0f22019419584f71c1602ec13286331a66049c73a80d70dba2b143ff829b059618c459a414192c600f437386f31da2272205dc02901b6249c4a5814512ae258c03e832b064602ec3ff86dd02c20eba05dc94d12c2036c493894b12c61ee4014814512ae13dc6b883190f363b14351879111e229440d7886707e611d44838a1701ea18942c38a790add01f6351872f0c3e0c8c1098e790856191466d83ae80cb0c644c58d75010900a64a58319124e0db40a0895b00fa08dc05d802900ca258c7778e8511560c0425d40658282256c493894d00ca254451582ee80cb253405d892700fa08ec11b821f129605044ad814306da2eec55188ad0c060bbc5f68b31115500a603e821f124e252c0a0895b028610ec4a6895f0cee01944b188490e0a0b444ab86570a6234040144065924e01f411b821f129605044ad814308760db418c8eef1d0a2b9c455810f00ca00a205dc07d043e249c4a5814112b6050c1b686a50d462544014895f0a96043c5738dbb12c501f6493894b0282256c0a1836d0632262c4b1807d0d4a1a8c4a8895f0a96328a03ec14112b6249c1b6894b01761ddc3b58b51029a01f40928123014622ac100829280fb2b9403e8356829b249c1b6814112b6252c05d876b0eee2d4418c898b12c62534033888314aa2b544af88ab10922fb44ab40bb86da3b7423c806701762b5410988aa82870db43ce8699047e3b7423c8ab501750506493836d12960c644a6814112a201b40a1823f0d3e395c78282848287249c0a0895100da187c1b6812d129a036c19c86710876050c4b1808f09fa159c0a681510d4e257c63d870502ba07a40f7827d05aa0fcc1f58ed3015e0ee46d8865882bb0c9c7128c5506120c2c6178ec282a30a0c23381e91c450536036836d152e10ec10f823718f622ac4af86a7163d050e493843b0c0a19c40a0895100da0db44a583190f363bbc1eb898b1d0a2b9c5ae821f021e22ac01c8957191e170456586528283036c493854b0d120db44a583190672050c3b2876706120c2c75d881b01061e7411f81411e9211e40ce898b03d2043c0338d8d12c6315429a895f0b961b22041ce9901062a520a1c0db0a960ce41948327004607a40f781410c0a3a6421a8a951a36020a0a0c92706da252c18c894d0f3a08fc72b84790762019c788827c827b3b6c4a3410d8566014c16e886f074d03fe2e5858081f713642ad806f08764182078c7ff1d39036e734894a818714dc3af8934816b02d44b040c18a9a10d47ae85371c12145c08b8dfa817f1544262869118be179205acf0b128d02462d187b109ea2b32043c1c30aca16b42fd40859caa2b9a040c36907962fd45548bce80b7185c36240438d4e02d201cc5670846372402d402f85ee3962016c0a31f82072c0eb8159005710cc73140298e520062003c36d000e00a40168947005600bc06d402b805a251c00381cb00ce00a4015897309d625dc1b6853b0ad225b4017815101ba2e92017c06706da02644d48c0f0396048c01c88c7047e39f403b8043018900b60168029025a00ac047897f0f36001c1b68e85059a1e0418e831b0fde1fc446385d500c2028c11d80fe805b00a4096802b011e25fc4b98977000e1ffc3fd897b12fa1a0c4a3802d1d0a0c644b3402d8d9e0db403382f5005a3bec31481e90c0a08fc13e402d80ce1024206896d0ad2136c5b2402b86da00ac08080f3118e00b401781250299010e26d8140805f00b4015810101e6231c003856506da05640de814c805b00ac08080f3118e0c6c0e8802912ee0db419c824f008a01b4033813f12da3a146e5897f0c0a19cc21a854b2062172c64d8651089a1c34385840b045e217c259402b800e15941b6802b00ce00b40518125037a0552016c02b00c201b4003856500520db411d8947005a231c27b8edd0ed63c8a016c0a1181e08ec18d81fd0512079c2518d5e8057001c2b2836d02ae0644091816703760db400385650322056c0e580a300ea251a014c00706da00ac0308213005225cc2b2810116423ccc0ad803b09ea1dc42d485ad039600343718084805300a42a0802e805300a4015806117c6001c1b6802d0cda1a944b684350a96021c4b9808109d621240c081bd02a2037429f87010085021e2b2810102ad0206014802d0d4a25b42a5802b00c22f8c21a866d000e0db44b984eb1092050c4bf853f0e02062c02180dd02a2072c1668f968087142465a80378a2e37ea016c02b00120304021802b00c2084c1b68283047600a43978be3000e02640de8151020200dc4b98645109232944bf85d5027900a6015821300c2002430f800706da25ec39080c1010204940de802902a2159401b80f10c8a1ffc1ef80908057187c0158123024a00b44bd8721010100b6016836d109225cc515843912da021c6f6402b805a187c1b6812d049e322c21d802b10921ea4043c54b1b7500ae01680870c3e001c1b6897b0e42002c463831d147615943c880f309ee2a2c0aa85250056070c0de859d02dd02d603685691701021e003836d01b6159451d402d86da25fc0168237118e0c7409180c31d0900b6003836d12fe1e6c76e88c706362b041008615021a35a4742898b18ae1a9403381cb00720a7435d896d08fe152c01789730aca3eac0ae89ce800f0db407d810f02460494003802d14561e4421c896d1bda) (ReplayFast.packedGroup 6 0x161c0b0813312a105863c886a10842159c512880d164a2a3427a852d139104ce06d8029087a017405d80cd1296257c27e895b0f2223c44838af70872152c09987c516261d844b18329064e2f6c0f881eb18c504ce2a580bb12be01744ad86c7093237cc35884351eba160a066c94b019a0532086c7171cc903364a680db0176257c014824f064604b41bd8339019a34dc7b788970cb2258c09987ff0abe06bc67f8e3105ae04344f78593099e38e2099c31913161e6c1278b63010b356404240cd87da0fac7b782d705cd02ee06d894d005233ec3478cc119ca061405d825f04c2342415c81f1019a04a669b87ae819b036c014894d19f61a3c05d826103e207a4672825f05723424660818500ba256c19c88f1019a2544094845518d63b9448380dd029e255c3c884210b72159c7a9852712c2161c75e87708253339466081850362241c5768957009a053c40c886b0785039e3c587fb0b662b22066c0db0052253467d868f017609840f881e919ca097c15c8d0919820614397805d12b6093c19c843d019a206442b84ad046606c40578a590d561d04363864f0c8a102422540cd91e2253406d802919ca33ec34780bb04be0ae410f8d091982061402e895b06720c2c0a7832912ae03743c88907019a258c3cd80e7131220c42ae8b4f0c9e3efa073c43d036202bc2d685650e822b8c37f84390cd6152c6da40cd887a087c06681b1015e16b42b287410a4a2b8c37f870508721de433540cd93120d4441840bb929a036c0148ce51982061467d868f00ba029c05d88491a8619642398095105a20fc635884b003a04cc0da89d501da015c00180cd1f7e2f9435787050fba183c3b440bb8052036c4a68cc1014e33940c28cfb0d1e0ce41d382b9057a096c67181eb01761f7c66180531032225205dc0db129a00a467d868f19ca3304053818506720e9c15e873d0d8e0ae412d81eb03d2338c02e895b11e202ec4a8805710562064185814f0652255c06e87910ace10846af86428177036c014894d19f61a3c6728cc1014e061419c83a70572096c15e87411f7e111422180bb109a06d205dcc6b1a363b9202ec029129a036c19c81f30d16017467d88a90d0e3e94660832719ca30bc0c280a713aa0ae432c83a680bb036c014868b03e601740ae80db00521a2c4a581f31f4a0cbc28185051856053202ec05d01b600a434581f30c3e10f405a872b1c4902d6345818e80bb036c014894d0d1607cc002805d1f4a34dc0ae8327185e15840298c490612275416b82e70f5e3dc41f6405d8052036c191894b20b602d2014c0db005223c402e895b01ce2544344815112c2391c3ef80bb167a283c367875d0f4e07bc40b86288177253406d802911e2051402e895b0176039c4a8815112c205844b1879b0fbe314c45d8e470d12249c4af816502ce04a40b684390a5505b630286531c560ae41f54167843e31e411f4165824e1c420b0c7df18a622ec44f8e470f4638fc5898bdd136a1b542cb85730aea1f8c77a8e090e1d0546407894a81cf252c073814d901e2582073c43d00ba256c014814511e2252c493894d01b60ce44f9895f0d4e1f7c62980e70f3a08fc094814d07d633fc1d883b912c603c63dc80f0829b0b541598a51163a13644b181418ffe2ef2094c863017600a4478894b0632253444683f307da0b941d880a91f0e0d82073c7df18a622ec723843d13e619c4302815d03ee07bc40c885701ce194c37f8127111a1c441f98b13136a0b5436384d90ea9049e15e82b507d5039e11782b90d8102ee014854f11e102860b2890680fb16b448340658ca2195415d822e80bb252c014814500ba01944078961124e1a8c4ab879106322c4c36380a100fa1df45a1863a81431a8c3bc84f51aba3b147c8407d92960c64014814512ae017406d88f1120e0194407896117ba161c03e8b1309321b1c49386a31cf21cbc30f8d7101421ddc7578cbd03d225446e986b1193902863c8861f0f1218544558e3301ea156c29489511f8e1ac42b8858280fb01744a58065101e25845898bdd0f461cbc30f858b160e2a7a032c05d00520514478894b01b6257c4838393129a255c3c8892712c21e8c5898f430d8e1b4c4f580651ba61a640f487e880cb1f143658cad17ba15cc02c858080bb00a40a289570f22252c18c892701b60c8c4b1879b07ae1ee4032807d00ba084c19584f71c162a3c31980e71aea0a6c1658d3301422cd47328e750c6217b202ec927129600a40a2895712c6019403e87b907ae1e6c3c888f10632036c19180bb1ae22a3c02e80e71aea0a6c699810f01a2049c1658ee0824f153c29c843512a21a9457e842120b60f62073c0090f220dfc2b6898502c23f1c4e48331075d0176032895f01b6249c4a589630f7200a40a289571ae219dc3c88e0b0c061e6c18c8a8f00fa0f5c47883391156006c2158127166a039c14d837f03362a04051810500b9039e050812901cd049e37f87270ca60abc06bc7df1bca0c2470140bb924e252c014814512ae258c032807d0f220c643c184e909ee3224455895111f210e42158ded0c8610d453785c10a6e2cd408780e7194901f60098615040208dc69e8c89052634cc21c81291bda067c3938b3480cb258c014814512ae1e444a589270d46019430a82011c1613d4568406581b600a40a2895712960c644b1879b124e)) (q (ReplayFast.packedGroup 6 0x10242918565098a2f9439d82b5120e39a44eb8385148e202c0cd403f8022257c01489490a961a340ce879101221024215803f1f2213d45528565001e13144b18447086a18443cc807b80f6251201fc0910f2200444af815112c2067421e84390a9600a44a48093007e02342928565001e258c6088c6d1a4e1a64163408d88561e440ce8029129210e427b850f011a22ac5b680bd001e258c63681e11a4d02f601480bd148201cc04c81cb1e7102f60cb83fb039a02f4300419780521b941bb403f8a9610f421c801112be05444b080910126184c21584090f2200a4346819d086a3b042268565008a29c42928a41011a22ac3c3863d0d5609cc1ba803f1a7a0ea2049c409005225243468dbf0d8e18dc58987c90f8a258c3ae875f0f4e304451784351c12111c5868537031612442da40918f2205444b0801112be152c3468dbf033a148c29485650f0613a427b84c5011a190c36387c917ca1cec2c982b513ae38246da8e130b850236014894903d2270c043cc05128d01ee4b5894a802301ec4a38cdd002101ee008872f087a10e40148949034200f44ad8689181a249c52380dd00f6258c41485651906024447e407b8f1a1cbc56486c700f613942048bae802304b427e802912922584043895b01b60c1c5238327004607bc04989630022087c483883d01920232049c1ef0d121e8c5898e470c42254a043c087128e024c4a5414d8b8229ba049c43d0872152c0a6896317b6040c3c8861f005225243dc8313032e15940e08337012606ea0e0c02912920dcc0ddc99f124d065e18981030f2200a47998a7115c6148c552803f1156270c21389c90db6092a0a6c1030f2200a44a4800f0aca3ccc5388c830a4a2b8c2918aa51156270c3c3842713922b4401f86db0d2a092c4a5408792c200a44a4843d087204b42a584fd120e021c4b18bdb086a3014523814d1a36008c4cf8196810f00a44a483070f2213f4007832919a215944a68f3314e20c9c40488ab0046074404341a1807a2e3a0cfc02912920c1c4b0894d0652334448381a112c50676014894901ba040c04d408d8c3e3d7c21e808d0e3206ea046c1ef03e600a44a484350a9614dc2798a47033e0532008c02912922fec1d8808d00222582046ce990605004630f8f5f03de00a44a48307011a1574008819d065102360148949087a2fec1d88e990ffe1a7444e4011887a00a44a483070652008c0c0808d12b6306c35a81ef160a09643d384530021067e0148949060e15741948023019a067c41e41a192a200a44a48307064e053406e80cd12ae06843cc81c1043e2fec1d88e9d0efa1e043b6877f0f422514582895a83831c647518f5f03771a7421c8664834325440148949060e0c9c0a680cd0335067e4938029131e30644a6419d8cfa0c1c193802303022ee441e881b025e3c4c0ca82710f8a182c35786528337008c014894908ba10d44cf8d1b032f20f40e98040829b037406689570b5a1ffc0cb814d033625420a6c5ad0ab605347a98f5e8337008c0cd81d303aa22b20a6c7ff0b5a00a40a68c93129a263c478419b8052252422e8c62833300a44a4856508ba23c20cbc7ff01ba255c3cc819707623a743be87810eda1dfc64189451ebe25e42ad8438832f1ffc01181e90e5e00a44a483230f7e2fec334821f03a60324751883d1ebe04b44c78a9b0d3a09fc1e88378810f255c0148949025a021c41e85c10c9505d653e8418819b05d4372894701c603ac0148949060e065c49380cd064e07a43e38c2b17d61f24738875d0f4a143420486c70d9e23ec236895b03a621e43228419115a1a62066c19902ea065c3728947120e03a447880e301d6257c4a5802912920c1c19385910b0e13f41c2894d019a22446688c93102a258c4a881d30f722fec1d880411d3906662c685910b2a05d427f86e5128e241c07180eb01d200a44a48307064e36fc47d84770a2e074c0ea88bf114a2fec5dc876903121e8c3e085cf1296367c1c2894d0f9a3f741f985b511aa1cfc3a186490e25065e0ba819709fe16542c686e5128e00a44a48c0d02ea038c075830703323c9c0ca419980522524183876908360c9c0f58b7f0dd9065e3728947005225240ba80eb060e30ac3e383270f4a07ac286896e832b1e943d3846c83272cb4252401d803a008c12e4181861e3c5a0bec119177105ee1708251095a04741a2417580522524372809a82df19fc539416d861e31a204dca47128d01a63c9809316d900b62758569013601a40168a5b02b5020611f869f0101053640481c70b5a1ada05dc4970926114202ec29703b63e444e486e90c8500a661280db0176257c014814d00ba03364ab894d007a25842c8804d0ffe258a02ec14d0b0e00a44ab80cd11e202ec4af805d12b625345c789610b22013448389630f36324c4a8894b1cca2d8c37f89151529053601489570176257c02e895b129a036c0a689510d4205b44b08cc905d61e2c01e8b8f1952258c3cd82c30e2e241c2dd85a682db036c05d802912ae1504615414d8aae30ac099c15112c100a64a5814d01b602ec4af805d12b61e4406688f10052254435084210ace292459281e91b8a3b5429386e909ea2722014c13301b602ec4af805d12b61e4401486930f8e2bfc3e487a50f4e0c9c363858303d22df42a58167886a2bca099c0cd11e202ec4af805d12b6) (q (ReplayFast.packedGroup 6 0xbe4008419b8e2e2f440cd419d870600420cdc6df0df906661ce801082ef0bcc0084167870605da0b0c04f089e02bc09c415789fa01343984151800e23ca0a2c1a9036212b204ac4350ca20aec0328de510ba13cc04a8537031629ba067c0cf0a6d04f628384ef09da23ea095c2bd1109041e15c822e81b732ac3cc87190ea60bc416140cd99561e6438c869d07c22aa43a940b987222662050c1b90389026e26c8c308123361c008408d8dea0042043c1550172055a034c4f7025501263b188388023004404340478f223a345c640298f462c4c36686d5064e2f7458a8621171211b2008c029129200444b183b700d100460088547002205444b0854b12a2241c023895b0092255c2d6854f11e2394c204807d12be1ffc649407d8d9e1a0c6ea40498a820046014894902a2258402386b50092004403e85930b161d1203ec011009205444b080470d6a03344ad807d12be2cf436786830f4e1d0c248858080fb00442c38029129205444b0804907e6068c4a5807d076e258c0668957120e0f9c3ff86b7033e026a008c029129205444b0804907e6011c35a807d076e258c1d980cd12ae241c4ad87c70f921e9c36a86cf0a2e1d144af888f0ffe16b44788c9300222542024c07d02a225840668957120e0fa404680b10092161c2f585ac809305444b080cd12ae241c014894900fa0edc4b1808d05ba249c4c788f105c6257c1f482d5008e1ad44ad894b00222544353804900da2dec04d8a47180a09640508e3d03010236014894902a2258402386b500fa0ecc1da895b011a2cf436786830eba1e9c3e48629092a347a046c0291292011c4a5807d07660ed44ad8873181a39a203ec029129201a6483894b0716073c4a3405d954617e2024c4d90ffe2c0c55186b6808f241c4a58e6907ce01740a28957129601a402385ad0f220234294842b12d600a44a488f1023201f44a880490c3e33443ef8c05148e2ee44b1802303a6234475f8814811b0f9c02e814512ae252c03e8951008e16b40248613005225242a588f109d21de47348cd1011901a61f3805d028a255c0148069129101f61f3805d028a255c023894b005225242ad8421120e16b4048809a80bb05444b0819b008e01744a8807d002101760238aed120d011e2a3815112c206ec4ab894b0052011c4a8805d0092004435688f1035e3c4c1388e691ede1b8202ec029129205444b085871af61f243e3805d0d661e9c4af841f0da61d1202ec72f0b0e011c4a8815112c206ec4ab879101b6187c4a587c917ba2bfc3e386c70d66258c3d087a70b0612344e487170c261b1402e81070856144c455832111a219f40b341078c26252c4e781e9064e39a2023c0470b0e05444b081bb12ae1084014894901b6252c48385b71392184c04d8c051efa1f22023c15112c206ec4ab84210052011c4af89071ca623c44c781af020d011e014894902a225840dd895708421e4406d86a102c22c9447889c9131e06bc08c86e9190a249c297813904520ecc02340db82a225844a580291292122406d895f033206ec4ab813d0d8e06743e287c90ebe161c024890712a222bc0b085c118e223c20cec15112c206640dd895709ea1e4429d855d0abe25444788421033a149a0ddc553019904f6244813d12a201242d28906827b036c4af894b0052252435084210c8a07a4602813c833312240a88961033203344ab859d009225440d0c55b158d066629d84890a82255c2ce8ac70092254206dc57101b606640a88961129600a44a48cd1120e258c2e888af0337255c2a080cc833305444b08029129235ec7ee8f3f1b7e3ba468f4197876626f20b8ca2f045a0ecc5184133876a0d0a08ac9db07e1041e660892681ab00240b840bd800a023a050c029180e252204dc38b128d024e59387c30daa12ca048c8c10a4501264a58049120d01ee30a831f0f11012603d80490f2200a44a4801111e202442948107128e0c1c5c640918a961e0c27487791cd202364b187b90052252408c843d0872258c7008bb90a6e14d410f84350b8206346668d391d46023437f892712be0f04348408d97b6257c0148949023238045dc83b10572087c3f88d391006249c4a68cc11ede223203dc0291292241c734838519a22532034c0dd020e026a024c02912920044478843d1f2201244b1807b00d2257c04686950872224c1db8087810e252a046c0290f3d021e61d890680d30044478854b1f2201244b1815112c21e8c27a842708121e4439786fb00d232b42e080a1129501a601489490ae2187c08c8b130d961b4c046892716da01a40f48086811b1a34014894900a61c2409c845113da132468f407b826610ac27a804912c601ec2b887910c3e1e8c4a58b430f12184430a8985176617043e387c50fc632b4583407b95ea252a024c4f5085610243c8802912920044478854b0f6e01ec06e8049011a1e2406a88ab062a026a046c02912920044478854b0c22185445584f90b8204646fe4049805225243cc867d023210d46fb822b045a045429b8137161a13cc0248a3c80f710ac3c88029129200444788aa5011a01ec3cc8ebf124e0664401898f129901ee3db84f50ba2161403d8985129501ee3c8861500f50236008843d0add00fe3b98d82802300a44a4854b0022257c346815112c2067427e803f12b61b3c59e8e3f168e1d744b186851296) (ReplayFast.packedGroup 6 0x2b470f41079d66041c32941658ce2391c3028b1715760c9c36a8c2f061227544b788bb02ba059454a42ff802e0bfa18ac9131216181433883070392254a189c71705f209843ab84df0f6a1fbc0cd83b115de073c4c0428f8c360a3c36243038d463bc2180c68b081a155c25242ff802a003419542fd93ee1282047c2ab0c7900460478010842b0854008420d841a0042018c031002101d603a8010805f00bc00840b7816e004217dcfe300210be6531801085ef2e7400842f58c7e0042179cd6500210386070801085e329d400842ef9a820042176cd4900210bae69a801085d3363c00842e793520042153c2a700210b86503801082df05bc00842d9932a0042169c5ef00210b464098010859b150c00842c58b120042161ce2d00210afe7c68010856b295c00842ad998e0042155cf0100210a965ad801085432f7c008429d95ae004214dcacf002101de03b801085170a2c008428985120042147c28f00210a663718010851b0a340084297855a004203fc07f00210a5637b801084c31b7c0084235855600420fec1fd0021086610c801084130a9400841db85ee004202bc591164e09bc4aa87c917d6375c73882711236189c20a8517105a17ac0a2805705ae09820dec7910fd102ce08180b302f70824008416f8c36312a03cc0790021059e445818d006d056630d8235052a079a08dc84101d903ee75c80108173153c47940ab88561002022c15901a2056a00ec29b015619d4022867f045202e412f82df0532004416c82e105aa09740f4829d07620a5c0b7865714d6180c3b2860d0a62062408d817b05a211547728819003a009c5508167037a0e7407d89e282cf0e8c4b440b9808a0a6c14b812d045219fc05c865703b61d042218115105e0e3205cc0ab008a0b7c0088167017227020b3c0110156059a14cc2290cfe3692149c1db0e7a1d043698443099a20bc08a41db85c23d020dec977142a0dc40ed40fb872a15a421081a1139e281c1508db2815719fc1148045053a195c535818902de18343ae829b1b4a046c29887e301560f0412f40ab87821cf43a08ce30da602ac7844045837a011433a83a112ed01160de8de905360a5c14980fb0ad2011207dc67f0452369452740458526011421d829b09b21a8407d846108123484114867f0a8213ac0b7850b003a06042838bf10b2a106a149c1bd008a10ec14d8297045219fc15f856909b241844b9891502dd092e17d8010837b011414b812d0525039e3c8878319223c3a047c6e30dee27c2022c43b05360a5c114867f011e28746d289e30ad2136433a8a1320c21a845008469037a01144e0825f01ce092a0dec8090a8213ac6d289e30ad2136410286a10b0e2262073c29b0ffe0a741db8a20811f2bac11480e7011e37ac0de867f1b4a26cc1c3899c837b0a6c33f81bd04520a6433a89ba837b0a6c14b8805040a16cc21f408f81ce19d414d8805052e08a433f808f05d61b9c60582b5009a06f415f83991b4a26ca15fcda512d906f614d82290cfe0a62047c7d9025a25dc6d289dd037a023c1cc89ba837b13642b488050b56040c35b85f7074a06f425c40e781ce0a6c114867f1b4a279433a82991429039e119829b0cea0afc073829b045219fc14c90390cad0afe14d8297045219fc32b843513ba201415f8c9312390afe2d9891c856b34844b942a9992e004214dc54705350a863c8837102062ea449d8526853b19fc519429b845219fc535816f0cae28cc0c4860d05360ecc4cf811b0a620a7416f82dd07d211cc2f4429d99c6097c40d8e0d08a90a6e14e816f0c1618343ae87650c0608a433f8a330cea0a5c096829f148e0c9c0c0801d1dca20644cf87b3064e07a4008829b054228741ce89be85430a847fc89c085430e7474489b285370a6c159817a853f1be45ff429d8cea0a5c096829d14260a7c4dd8293123a0e5c4bb429f8cea0a74509867f146605bc305875d045229ac0c483b30f8a37843e38dd7093216d214ec67511d50a6e348825f0e7a1d040558493022a1b6443b882a852f0a5c114867f17290a66175878b100a1b9c5c786a109b21d442d7859f0eb61d2c3bb83ee852f2b84673890311e60a4e1498307045219fc76f8329019205bc00e860d122a20f2149c307045219fc76f8329019205bc00e8dbf0eba183441e87c70b2a25ba148ca47050b00740c0883c84f70a44008427993ee0c743c441df8d8e2f92040c08103bd066e0cd801084ef10d441342758de2004210dc21b0d2e2d4a137c41317d22fca136c3e90bbe1f9a134c7a31ce60ee458e426796261b4c3658cad17ba15cc2c0426595a60042125c2d50495098e57a878884a31b3c34184c503ba0ad439d424b8eb60916375801082eb39c43e387c917d631d43d28497004a05d2119c6ef002108b65c98010843b068c55183ed0e3a33f210bc00712c908563518aae841b1a941068cee8427113c7088446841f085c008420b9aae00420f0c5a103c1081626c8a9c840708140084201927e3d4c3c384f709ea129c71b41ff802e003400a840283cb083400841e183c216bc65941e193ea16cc48b41df9b5208520eec68d17c9076e0e6880307fd075e2e49024839702bc68241c9886a152c3ae875f067e22b20d8c5690ab606c20e2c4d90ffe17da0e0c38f002106ee61e801083731ee41e387ee836325cc00288f2833f))))) (q (q (q (ReplayFast.packedGroup 6 0x161c4ac86c70f120bec4fb403d805a24640f481c5007a24743c88a27041a2cca01ec1d9124a07140de866d121e40bc484802d1232187c0f986830d1226c4490891303b600f449187c50f921d843d08587121a0ca408480dd1216079c571855b0ace0cd447641e797a62824443821f0ffe060412c81ba807b1eb401e41d9838a06f44868b13036506f633681e9005a24643638623037a24720e2c90f205e2424016891903b208cc3c68791124624740f381f71216071412d423384a2242c0af81e7a05e24244878a470046076448281e90442079c0e78925123a0ec41d981ef038a24841758233037509460ec81e9121e40bc48482511242083448e825b921a0426482823f03d2248434e81db04fe0db447687df04b222ec0fb81ef20b6248c7238335021224941eb80f082131e8c1348b1317ba1c3c084845284a3076448281e9121e40bc48481e7123a07dc0e2815e819b1e74066423390b209641188180838b00b43678b3d1c8e01f43e4875f0f4e12542c08517082e094479f81450aba07120f3c1b9005a24643c886110d320bd413282d316620afc3638923122e27dc58987c5124a1e84486879904c5076648781e9205e242412789b1005a24643c8820d12420b7c513891303e20764096805306f60fc40f380df19ca330477282b91119079e10f856116aa3384486810f08e2242c3ce8f4883b3243c0f4902f1212093c4d8802d12321e44106892105be289c489861103e207ac0dc81d9121a416c487902f1212248c6728dbf148e0ca463583f30ec20c2c42687b3030a20640da885700a3022c0288d0683b3093c4d881f103d600b448c883d018e230c17d86c7048a248416f8ce519822f9428f41b9921e40bc484802d1232074430c81b9120a243418f81d912421a3c16f8233051a079c10f824307e2096c48589b1144e244c0298290846707a40dc890503b22484347890d0406247482d88e112450766817890903722414486831f03a2004c016823303d20764101891d064e3014197868b02ba389c185890b1d761e7441e812d06f629ea119d02f121206e4486831f0c3200b448c828d03ce090c4858c0513621e44106c24516f906e6177890c821315cc3f140cd819a242a07bc0f702120caa06dc177041900b63ea901f01b61cbc01689250712120a016c34d0fb200b42414143829e39c42868dbf1e0e11b2016c12d203e248c06d814f1ce214346df846d096600b4672868f05be330477282cf04b60ae441b402da03e248c06d814f1ce236fc286846d1dfe247423b88bf10a600b4482890d0286242c1838a47180a3f7454c80eb06921c4c0e98bfb076a13ac2a087cd0b6a1da41f980af0e7e1d043e0868d02e9036e80f8923005a13f449080db120a1a740dc890f205e24240268941124a1ffc0ed82eb0e321d6426f8aef121906e60168921046624943cc8719100206e4486423384660d1c485423381b624140168c951219036e06d89091a5a243c80f89231242036c4848233123a00b427e80bd124a001402b82eb07620fac16b82dd1116282c64742eb8ffe1c6474e8c230fe61edc48b85d504ea135c11640578d1600142a98056846700b417540db9242407c491802d09fa08cc3458693123a244c1228c2701b6243c3d0804d18b2249426c87ff1b0908ce490802d0466184434a834b03d2091431e876d01b50d3647680050905036e4908245005a1a5480f892309fa309c487804d128224943ff80da86970c9c486802d060e242c3ce8761203e248c27e8c59033a243c02689250ffe2d8a119c24f123a26c4193832f1c4a141480f8aff124503363cc8347124900f601e823301990d0e80e890883af076c59f41c587e60fb415981d70959047616b8f1c805b057c1df890f000a23b427e81c50faa01345df8925029e1f243e2890d0b2a1d840ca8329064e14047728905023a242c18c879b06da3a847428aa306860264016411d8faa0efc48781c50f8a1d84193814f0f9216540ca825910a63b9419480eb03f6074c482891d1ce22efc00288ed177204741a1843b0ad201b4352804308d2248425e86770f9a1d0a1a1c3bf121e13f40268541038a244c81c853f17ce1f243e28e71031616543d28036838b15040e242cf85be3b944d041c5838a40bc4848c2b179a053c3e386cf0da61b2c07587610eba1e9c1938175043b23ec0e988ac838b24341a6890b1cd20efc48784fd009a24941eb879b0f721f042c685950b22161c00288ed1612053c20d81c506da241416789210ffe310410e87f106860d2a167c67f0b1a053c2ca8b09083616440028ce50d96330416f812b12de24c468441c5877e243c58484fd009a24941eb879b0f7200144768ec715ce043c6478be709d640e42e087690ad21fdc18481c5059e25bc3568726869b1f042c685951cd22c24183814f148e106c61b4205901208121a5c5d1122d0d260ea860710290d163e38aff0f921e9442a83268687135c1b285fd0ad215942e089131232013429f89250f322d8a19fc4e30ea90aa610182a8809f0acc5b7813b173e013c43943358fbe0cd219bc3b5076621ca19acc5303772084775819482d72d0c19089cd02d63f1a01ac245037618ec76b8035151904ce08e81328667240c0028a00865b19c4302832c866307cc0f781f70c0a19c418589d51032218c45d8857020e0cb61f583ed1c56) (ReplayFast.packedGroup 6 0x324a084c6030c0a1ae2083c061080504062c3852301fb03f401640ff93ee38ca07bc1e5144d03863c88421178603cc27b8d8081a735ec22a40d1838200b204ec525013316b4016408d838600b203bcaa302b60554033888080e709041448c5680d301cc04c8068807b071c016403b8ce21a0c38c8aea805b24340ce902f0076247401e86050ce2243c484815f1c8e02340dd8de11dd62164259851710d222e40168bdd15fe1f2419386cf03e607bc196812b020e20dc3a285470bd602c419b402d807624747758de1037600f4338802d00ee1f045828085962a057203bc03b123a391c042803d0c0a19c4016862b013a18a43e28259082e1d7c064843d00ed023601d891d1212057c723803d0c0a19c4016808d01a218a43e484950b010346484815f011a00ec48e890f1c8e00f43028671005a1b1c36786d512421604259851717ba0d1442f8869117224940b28905065a1ffc0f7810703ae0ce418a408d810a00ec48e803d0c0a19c401687a70f8e15cc2ba8769064a29bc0ae4085921e00ec48e803d0c0a19c45238329065e391c3b0876706120c2c4d881f303ee2cf412c881912420cc443187b31086215c1968065077610cc04288ed023e010c03b4085807a00ec48e890f148e0cbc1948e470ec22cf4198830b04b2218c196865904d2153c03fc88d10c900ee01d80dd00fe1b1c0468923205e2dac484407f921a0d0c03f890b118200ea03fc07f010a1f52060cb130f461f945e48573160d0216060892500760374487802d12321e4430f890d20b6248c58987a317ba0cbc07f81e91242021431e86a312090306492803b01ba243c01689190c3e00f4309861501ee2424486905b12462c4c3d18bdd01fe2484042890505a20b347c889130ae219f481c8934810b1264635889f116a1b5c23a86af0b2e1f946eb865880ff00ec06e890f005a24643c8803d0fb201fc301877d0f06184c30a80f71212243404288c3020223b4068905b1ade248c29d8329179a04d43b087670ab61f144898499190e0302068c587179a3e62042c3d7005a24642b680d301a208245738d331432087c1398645084222b4489407f805a24643c882fb00fe243470584f701c2024427b85150a220b0c085407f8f361e4410780f7062203841528ff10f1100ee3ea803b121901de48990390a9614da01dc03b036601fc08480ff0fb200b4487803d120a01dc4858323022204b41bd8084822333040c282df0cfe04441d38db902560af415c867b023a1d7414985e30f8d04460c28dbf05be022c79f80af014e0f0c4f38a590e82342412f886d10e207c4369864d13aa197454884b2821300b4487803d0076241433f89191242091408482dd1a6e0fcc4768ed5122640e42a581ca82132484122803b120a06cc03f802d121e00f403b890b0cfe24640888ed50212244c15e82b91b490446191890f120a00f4476837b1ede19644928085810a3b1a084c921048a187c01689191daa244c81c854b02120e9c3d18bdd1eba24d2084c9130a9606340c48e0680ff00b4487803d0076241403b867f123233941f683eb12420b5c16e824500fe030c4768ed5122640e42a58c870212060c0c38e068213115425a88451b6e31aa061c1a513dd01fe1f583ed0f462f745e48cb104da27bc44540778cfe291c6028229039e3b7c1d981eb03e20a1469b8110808f291c11482848077030c023890b205e24240f2824f121e00b448c803d121a03fc3ec81b31b7e00ec476886707021f7c6df8677005a244c2b0810901ca40e403f87c715fe1f243ae87a7064e1b4c10e403b863200b448c82a11df23a1403388c300ee00ea084c3290ece1d840168dbf179a1f1436985810ae629ba07fc90f007a00b4492905b124636fc58987a304d22f7473586d304ce32b42c5818d019b3cfc2da40c3808e242c0f2802d12321e4401e8921059a0914351830305a2085431e8f9108561e0c30a84070ae22434489867d005a246430f905b02d6248c087812311f240e40614047a05e24240f2824f005a24643c8861f007a011c49082450d460b4410a8c05148e18f421580230f06185420380c7121a20540b5822b1065011e8178909060e093c487861f007a00b433b8171121a416c0e78329180a248c1da80231b7e011c2c387c70f921e9c369841f032a16d41f9883f10a606ac0fd800301d9011e01e890f205e242448681cf20b6248c0668dbf060e0794016891915fa011c48984090a96244c33b802d20723d140e4807f0f8d03360f2802d12321b1c3e287c90b0e2bf40e4891280ff3d742c084911f3d00f6066890f205e24240168919007a042448e807f0ede1e344918e47064e3014507876115fe242c49087c50932045c336868b120a264c11f89250cc61bfc3f18a9f01fd045e1938aff141e24841978c0512160c2c18487670eca391c016815d1c4a10f475d8817107a15cc2b084390a6614d435c8441022e24144548d3705ae27ba03fc90d0366042448e902f121200f448681b9005a24643df8327180a0cbc507876115fe242c06e89210f8a161c17686c700fe149429484091c4a1a2c34489051226076c7d384590ab614ac408407f8ec21f143638aff0b0e00b448c84f513ee245c00d842900fe275425581bb09ad04268178909007a243406681b9005a24643c8861120b6248c193832f060a1d8457f80dd0f8a)) (q (ReplayFast.packedGroup 6 0x37845288cff1ba638c43b087c5160e1d944368c050566194c117807f04aa069c1e1404195d6007c2a787df026a039400289f9004e1e440f4820d00821d74306860b10361eca020c01f0a9e1f7c0d78de1026a039400289f9004e1e4457581e9041a33fc528861f00820b7405888c5102a17ac0e98653160e1f843e287a510cd010600f854f026a039400289f9004e1e4457581e9041a33fc52882b30c3e27bc04183b510de095c06b88670ca61e944f4401f800a27e401387910c3e04a400f8aeb00820ca41978a470eca07a4106867d009e0fcc1f581ab034a04ac04b83a6809f04a400289f9004e1e4400f804106522bac19781e9041a19f43b28e2b009e06ac061404f8a9e009c00289f90f22007c0208129009e0fb200fc0ab025200b400289f90fbe009c3c8861f003e079c09b8329064e03940f48127102a074c0ea81c1125a22b45b640ab805a00143ef80270c3e15c405581d10262079c09b8329064e039440a41379b7e1d8457f87c50da61602098c027005a02ac30a8571000a27e43c88aeb00822f34194832f0ec207a43e286c7093218f42cb86a3113e07047b7892c815700144fc857102520264013879101562bac0208bcd06520cbc3b081e90f8a083424c86b10b0102ae27a85710f2236fc09886d30b022f7457f80ab02e504c627a879116261f140b98761015717444678b8d02c602aa094c129108d03d607a802c825f17440b94129800a27e404c80270f22156c5128f530f0603745cb83290d8e390a013c02d116e009c2aa408380fe09a404183bb10e5049e14a829905fd045e3c8847f0a5903c602b8be0817f00b42aa805793f2154c2c887c71bc22efc5f58aff0f4a125c078851700ae0c9c31381750b22250434688e7098a0fa45af814480af27e42a985910f8e1e946f08bbf17d6125c25980f100ae25946bd83b30e8a20dc5b984b080af27e400288f3009a05cc07883b10aa616443e387a50f4231d45df8de10f36001c494811700ae1b3c05f81e080af27e42a985911bc21f1c3d28bbf17d6125c02b41178aa616445f5849705be015e02b858281e316442a987c71bc22efc5f587610f4a125c1f683eb0a2e037c0d48005028a107c16b8941125205444b240df86820ac40a240cd9dd236fc6f08d7b01990306126829681530cbc0db8326814b076c34e8030812f1e8c3e287c70932020c1dd8473113622c464040838f4603043e3407f84d234dc7b7888d0cb20fb202dc27b00b501c63ff817280832bac01d8071025e01fc01d8f6f005a01041be407f834a04b447c8027000a229c446826900fe1f143af87a70b9e14d203fc8b5114e227c03f85cf010606542cb87c68107126470a87c680ff11bc6394071825a2bac01d88f9087200b41f983ed056601c409c80a913de0eec0c6817317b6070463b407187da04b41f3832315d600ec47c83f305660b5401680dd021e062409889ef014a34dc058824500fe102421580710106025c35181e5053a0a0431e8379047608dc3c188e30145025e49984350891020e1d883e7056a03c4495892d0632055203fc2d12035010612280df01ca374c40d81e903a601045be403b8f2206842ad842109b21a848308b2503fe14b43c18182804f0cd42a7803b004e00b201dce47000a1d843b28309060e2bfc59e87c515d61b1c36a803b0b0215c42b9807f02e605943ff87990e320be43ab84d71d060bfc0cd82ed09a101fe19780e50f8a2cf41348bc90fc60eec0948269065e03943ef800518a622ec3d586710106057201dc7610f8a2bfc1848e470fbe07cc0fb832518a6114c2b88573007605cc1348bc900fe196201dc7610f8a07cc3638b3d15d60c1c72387d90ffe0cc43cc871905ee0c4c17c875709ae24da013ce470fbe00141938097004e1d743d187a702e6049c3e48581092a18a403e86890ce200ec57582f9022e0df2093c1ef03e6114a013ce470f8e1f1436a86211712160200fc7a7000a378459e802d116e1f7c3e286c703ce007c072802703f6082409382b911fe0bd435e87650c1a205419340278f4e1f1c00f80e50aea3d0c1f583ed05b6069444687af1ba62754697401f9bc21e9c59e854f03ce1f143ef87c70ae615d47a18329065e291c3b28309102a007c013813b034a04dc1f582db0e6e1ccc39c888d08a22164299822f0ca6327a09bc7a7167a22dc2a7832f0f8a1f7c6f081e706520c2440a801f026e043c3b28305148e1b1c00283b103f6082409382b90d7a0bd4361898c841307ec6f087a7167a22dc2a781e70f8a1b1c3e385730aea3d0c0028209148e2e7c1d3826705ea27e2104c7df1e8603941048309204a1eba104c769064e075440a41fb9bc230540f3cf4305be1a3c6728cc11ede225c4468127057235dc1c641e18b222fac6df8ee904e2009466c41d989ea15942ce852483930a6417d41c785820cfc12341c5858e1b120e1c1b917ba37845838b12837b0c647c941b98f462a7a0d9d03d13c5061e2d2802c820b041401641838f2216a459c41718c1a344a0b5c3331381057e14586c4812b25dc722896c810710d474c868901060254089816082ab1e743618cba821b24bc002893881430284016410b89fa01340b987ff180a00b4649810b03c226b40868996828310d46a7411d8842068415440f187620edc0b980f11259045e26c81408223127c0b9410b8b66) (ReplayFast.packedGroup 6 0x18140498b0d039610344b9856507da25a40e6880917fa17ea024c6a305a2076c1228fee807b130406788f30172012433f8e6b1692030c3f386ff0e161c342e085cb007a25b421a887b00a607542478c3508da02c40b08ccf022602b201ec97b0c3e2a2426c803b041e25a401e88090bfa06ac3a840cf8172012430f903d12fa31844bd8b4901861f9c385870d019e25a4074896d00760132074c67f0fce172c63084351269033e2e0867f039a20245ee8b130b0e126410285fd186a25b425e8b708093012405cc0e9017101264bb860515d219fc630897b207a25f406187e70e161c342e085cb012603bc4b684351d322c341118411102e0124067876881df40f44be80c30dfe136407789691012067c3ab81ab007a17f2077c1b117fa32e42fc808d11e5024e2e685cb186a12c436a881d012503a6574853b0a9625b46a284d9207a25f43f385c101d225a45fe8b2b0bf103a60e688090bfd038621d892915d2010c6308aea81b7184c10182fb04f20242056c81b086a088c0b8825c81131e043bd86290092181429a8139036d01be77e806e80eb0c8418f88c680df007c5c2406b8262059409481c50cd500ae06e84331cc6054a000c6770d1e250c01589030002087c11f899701ee19dc01580750d1a278c3418a1300de34b40b5402b8d1a278c34789430d06284c33b802b150608e4035402b8d1a278c3418a130d1e250c0208a010cee15040368be3132e01d42b4897d060e036c4e0884902620ca406e808d0102054c0158d3881030c1c19480dd18dd000633b8683142619b434689e300ea1a3c4a18903011225f400f89c10102265c07081190a9e184427580e90a122a847868433086e199c43e8131106a224c20c83bd177200040d6408980de08440b5836f02ee09fa03ac68d13c61a3c4a18683142619dc308866d00ea022448180ad0f2608443208ac302d602041b789970506003c22b81310ccd02b62a3897d003e27040408997001e04640988d3914ee10cc0b28be70a6e3d3c50084e90f22289c210852901ea2ad2044c04100da2f8c5418997017e02b400789c102620dd47078bc118262aa455a80ef024101d634689e30d1e250c3418a130cee08e403a804100d602fc06d89c080d71e4c035808911b901d634689e30d1e250c3418a130cee240c03a89c102d6007c513821112f901d633b868f12861a344f186831426326448180fb140201d460440fb847e265c10f8a27042203de0be897c81c303dc50040ad847a003c098815514ed01d618389ad192a265a033c33b0073013c27e8efd207a284c4be801f120626b40708cd1132e063c4a1836d00ce086c302843b0072039c3f08a9480730db427e89e302ba159c03681e9152e01d4150866f11ba064401c80a280cf25f400f890301c233444cb84fd031e250c1b689ad07da0fac0d180ad17da019c3028e2b043a278c0ae857b03d203ec337421d9722039c2e68872831f007c0c740678f3a0fac16a801f06da08fc23c806704fa07a419380a902ba1d9475d40e1935a25f400f89030d1619c44a180e104370ec41db89970632395a070c97d0d16250c338868315d6007c481868913c601b41f683eb05aa02b47028997060e04cc0708872841f38a400289f8835706ac1074215825604a46d3420f94d20ab20cdc127033508264a1801d132d0806081879509960a8c6d6417380e205ca0fdc69d047e09fa0b9c12702e505a600a81691899049634082a1133103ee11b856700da03ec13e81251c6a2ac41ab41e7827239fa04fc69b013d02762b280fd01390786147865b02dd041608289f683ab10d42a6844c830f061c552419b826a066a0e4c0fd0132148a0e0c4170c5106de2e0817282b71bfc0cd40f9865e0c9c075830911f5018e03180f902b501e603c80c482ff1bfc13b8138805b05fc01641af8b6200b20d5c5a1005901e603c802c81f303e4016417982f200b2077c0ef0059069e2db802c834b1f6440841a18fb21cb20b9c7ed02e5066e3f78172831b1fcc0b941758baa05ca0b2c71f02e5058e1ee817282ab1c8c0b941518e3a05ca09dc71702e504e638c8172826f1fac0b9413587ae05ca098c79902e504ae3db817282531ed40b941278f3605ca08ec7b902e50456347811481ff0c1c54c40e78a9640c2072c791040103861de8a0c806b1e4401a40d78b2a09ba047c4f7058501de1b6807680bf080c047403980be00e2069c5471e41030e3d187e4817b13dc18b40ab8f7a292a02dc7bb00b5025e3c8811c80e7080c039408186d20202044c6110435002e351800a8107076c16c407f8c260722008c245002101663ce8c50809f02f44fc404d809a27e2020c0e701c1009e7ee80d2803f40f45f0801f14a2378467f82b3004e3d0c6df8cc300b22642013c01f0a9e04d406e802d000a27e40138791025a2bac12280410cda013c0f486451de210847c885a50ade2a92027c041009e19fc00f854f035e378467f8a510566009c30f8dd3180a0c9c431886d1c621d8417287c501122c1c0dc83c2809f009c00f854f035e2bac0168cff14a200144fc8791025a082c10681e90432080c6e98e310b0e01fa020c027003e153c0d78aeb005a33fc528800513f21e4409680411ba638c42c3804f0416083410c820300ff15bc07f404f8a9e1f7c00f81af026a039402083270612206442b80270c3e))) (q (q (ReplayFast.packedGroup 6 0x22dc21c810900ee024c34e879d1c0a08fc0528b231a3236541ae813f05f9024e1b6812d000e22dc00c80e71d322a5415d87e1111501de45b843902120db42b289b3024a01dc157823b01261a7438d86648127001c45b854b0d1215943d1843501ce19443858093161a10240e44095984e3bf406889671c52007c4cc4055800e00e402a407d860e00a2037cd3f000d01566138cec80a70b2c0d040458206132c791402d8262185c0b28662800f309c81e8bff00de2f845ff8095000e22dc022807d00a638a45758efd170a1a24338866d03b601543118c05064e2bfc465836d019e00b202ac0550f8a1d8419381e90161015627e81db180a07a40fb81ef148e20f409881391bde031c0c0821f03ce041c140405380fa38a45758053019213f477e8b8500aa1f0404281ba80ab3bf45c28aff064e07a402a80b181a226044ce836d005d01560648efd170a1b54366824f15fe378428b81cf0e8a197c02a80b10a8e17aa064c4fd0fb628143e487c503ee164c2c5875d0f4a0702029ce291dfa03245c280d70aba3a6c36a86cd15d61f1c57f875d064e3aec0f4862700a606ec0ed824f105a3eec068898106da10d40fd40539bc235ec02983b30b69032677e84fd0f922e1472387c50ec20ca43af8a0503ee164c65b855d049e11b4259883f10e2037c07680c90a6a177c2e483f307da0acc1e140df996e11dc45f846d10b220fc5028a4703de1d145a281f701da073c0c082b31d662a54118407d9dfa03c202ac3e901bd01165ff8007012a22dc3ed86830d9e093c1918bc500ae300403e8a0f0f8a01142c9858b03ee1e940ca853b082e20b40ee84c51e7e0b6c39d80551b6a275a077c517028a0fb206bc7c11609033e2b3806d0d4e396454b8101016b2b6c724405b82ca016a04ad03d012a01bc5ff4095982a02540678efd09fa22dc05a897c819f3bf404a8007116e13f45c280258d1607cc50286cd0daa294c1978e251bc20c2c012811b096503160518fc10189025677e800700c703c45ff4007984e40f4614806f000e38a2022c07d167a300420487610b0e2e2c291400797c2025481e8006805b10e400c8118800f30a401688b713f20014031807115d638a4077800706da033c02289e2819f15043418157047e033c4d640079dfa035c00340ef81de265c687854109d61a0c1838c05029e3f74099825908aa0b8c05c86270d9218840958b7881df3bf40904063841e27e40778111011a3bf4003804513c6044c34480f515d50116046836d0ad201b40318e35008a0b9c46e41138a82053c34184eb0872278c2068157174e300c71280dd064a161c0f4825902261b24310812b8aee1da2089c23f06da049c31486030cd61bfc0aa873d0e7601dc16a84bd04fa17f40a381371b11044677e800701ae2bac07b8439022219c451c81e68223035c575854102561b1c0898731003103be0778be081ef02342b480f681eb15040bf815705d203d415640ef811a3bf40908aeb027a19c434481130356098413a80ef042a04446d3413d9dfa04845c28aeb029e391c738812b0d8e1b540eb81130a821cc44c38a2d180904ae0a78c550f921f1412c8595032904865c280d78d9e035a04ac095116d046611f81e6822704e4174408982a20222077c56909f500b6077892f005a23bc00f8e4c80d710e403540ef805a2ffc77e88b701de2e14085c68b031d03be27e800519ce05ac6de81f3023102260b1818c805b0224016903d128500b60168089207a343a016c8b7011233b4345812d03e60354575903d005a280456e810b13c5035616f89a0811322dc04489f9012b15940e48409005a01f4575402d8aca072407e8099011a01c435b83650bf624442178175025e034406a802c8113023445b8089012a15a407b8aeb139603ba07bc07109b217fc3008175025e06bc0d582ff027608b2077cefd1252035e50781ef03ee1f243e280cb8b2a1e944b74095811222dc4998689081a155c06b8bf1012a1b342368efd1252389458c8258812b155c20686891dee18bc3148d5100461824427857d10a207e2044c08d01ee01c4044856909b218042ff81ab02ea092c116815100f33f0403c80a281133bf445b868b01121b3436a8095022607cc313862103ea07b44b6855701de129409e8ba501961f043b4411380e204644b689651942044a08cc327065e081c2828afe812b1b54366809503e6189c31081f503da25b4180855702da1f0409e4095980a2e12044c071116e022404a81f312da25945bb8113827203ec4b34095962e04e404a80fb140a259a07dc11d03350256502896481131efc27e879700e222dc3458cf101f607cc0fa8da112da025408e840d0aae2ddc6a8862901ae129409881110c06031c06480891d1503ee602854912d903de77e8aeb116e3c2c5c240f582560442077c76309de1cd40c940e98762056a070c4371b3d033e09a891e80b3049c18c813500b20d64087821f028102e600f81cf07e60ecc1da8ecc815b1bfc00e813880b3049c09a835a80a7376c5fd883b07d50126024804f0072007c714805917ba2c4c24c87a30d5a1cbc02985651bc2171c805405985da269a029cbdd0b0e2c4c363871500b603f42918409040e24b46688059130101261768998807b00f449480b9207a3184575897d01c225b433e84351692030c3f386ff0e161c342e0804912ee) (ReplayFast.packedGroup 6 0x2f44a1802d13c606744e0880b039e03a47df406b8fb6003c04a8039024603142b2808f005a02ac2688bef065207a406e81d90162026403540ab812a15940988039024601ec02d86c700f202cc533848a80b7048c04a81310aca01ec01c815d00b6033c033810903d227dc602816d119901ee01c84f5015601ec06b8484811f0254091812b016a058c04740c5801e309c0148aeb01a2266403a8980817b00e4091812b016a058c0a482ef016202ac2004029807205040898028805b04c404a81230ace046c08c802d11be055c0b484f5080603cc0a84015812a01040a3400f97c2025400780390246005458986c702ba02f400b809c802b309c007801515d62ffc58986d30d963cfc6f088e51639005600a8094803f007c3ed401789ea27dc062824302ae05bc00b40c3827e10e200fc01f185102f618e8d670632030c0334045808a2baa03acfdd019900b60b4815702c604c4091803911be100c0838075019e04a40b281c50059029601c80bd0a4e271c0598bd680d7048c29180cf014a01aa007c7db184e003c4cb8cd11381003e04a800f02f6048c0bb8077011f1594091803901fa027404c81d90f0e1dfc4fb808f0162056c0f0400f984e1e8c00789830f8e378458e8593077600940dc8f3f0e0505ee01c815702d227dc04e40f582f62baa058c039016203d4067407b8f7a01ea0bdcf79067905de24080bc81b704fc11a8118800f036c0034025804a070a0b6c183000d01fe03f8006807700ec003416b8606001a020c041000d00d601a8006812f025c003407380e6001a0b4c219000d058e0f28006812302440034161804a084a0aec2fb000d0046008800682b70aac003405f80be001a0abc203000d0396072800682a324fc003414985e6001a0a3c363000d050615a800680f701ec003400b8016001a09fcafb000d02de05b8006827b2f8c00341379d5a001a099cb25000d03fe01280fe82571a64003412594ee001a091c611000d048669c800682371a5c0034119944e001a08bcf53000d044e105800682231a54003410b98ae001a084c2a9000d041e17080068207009449a40838106001a080cd15000d03d6169800681e30b4400340ef9696001a073cf33000d023e047800681bf3b5400340d79642001a069c771000d033e7c880068193332400340c5854a001a061cdab000d02f64e78006816b2cc400340b38532001a058c641000d029631b800681271a840034085884a001a03ec0250db101e614a800680ef10ac00340758c76001a037c63d000d019e321800680ab1914003404f8c26001a024c245000d01163518006807b108400340398f22001a00ac0070f3a18443c88695022e082c122863b08720bec6f98d67165e03cc0918a8b02920052017c0070f2213d40de4029800e04c430887910d2a091409c820d022e071c33140258c3e001e81e803d184e00e445b8025000e19c401440078092001a014c007008a2f72012cc2700720a7c033829f004a0ce401789f900aa309c01c804f053e001c3d18e291ce622dc014800719fe35e40698822809f0a7c6138039009e019e0148007116e350c6eb8d791045015672680b3042d013e77e8029000e22dc61380390d9e2bac36381a500aa24a2012d03d007a309c01c88b7004a19c40038049000e309c01c88b70daa1b3401287a300520a7c77e8965076e171473980ee804b001c6138039162600a4613804f17fe00e445b802f00ce009416488b70daa1b34367800700521a2c1db80c30b8a354c444846d032e089415b830f19c60c32033cc27007222dc36a86cd0d9e001c0148bff0f46007c77e8965076e0fac3f285c51aa5013e027803d984e00f401c404f984e00e400388b70d8e1b3c5758067009e01260248bdc809f00e445b86cf15d61b1c311804f180a24aa027c039000e00a40d2804e80cf309c01c80070052069472682e91dfa1bfc4b48965076e030a01cc0070072270202ac0070052013e17486ff0371012601485930b16001c3d1802f116e1b3406b808508d9011601485930b16001c3d188b70d9e1b3480580290b8e001a01ecb13000d00be81e802f000e13f4027833a805f01bc014c0070052013c6144029916e00a461484fd02161f6a014c029000e22dc0178e3f007100be0178ced000e0664033402f805222dc71f8006805330545758007116e076c61380950aca00a426c86a700da010c235843308121074211803d05e21004079802f009207fc2ce8aa5007e2cdc0b48aa300f100be04a802915d61594036846b0846076c35388b7000e309c0218433081200bc162803d05e21004079841d09b2259c1768075096e25c42ce8aa50f7a261459b8aa307ca0a9c062403d8c0a19c455d81e916b20a02014c02f012a159457581db00aa01dc0148795020605ec1b98201008a132c2928911053609f40d58297049a1a72014c03d005201f201ec0070f4600a410b83b7007900a600388b700520344268407d800e088410b4077805e02542b28c2715d6076c02a807d0d3a01dc3ca817b150a01141434077916e260c03b800680fb22dc0038c2713661a240178983012a159402a87a30c0a10d474c865104561c2c03e8a9312d202f43ca8103008a25d203ec30712a501de03e8968805f02542b28aeb03b60db403b86a700da00bc54b80b508d501de04a836d0aca309c57581db00aa)) (q (ReplayFast.packedGroup 6 0x14003872f049e0062003c003013202540018aeb00760014127803903b2159453880e71906148c01f8ae3129e033c003809504c2000c2b2803900e6017c1478aa30e8e1d243004007984e0ddc0074005a07a0254001803903b2001439780151286003449580190b522ff45338937125a04a409386c7006e001c0694019812a0004001803903b2159400c400d984e000c19c83770052003200ac001000a19dc00a802100060262010c001012a04dc0348003007207642b28a7101ce148c292803f129e102406784e903fa152c21a844714de056425e85c100b900565c28c0503d2000c04c8095060e000c01c81d90aca29c40738523007e253c0678159154631bc0b740058002000c575803b000a250c5368933004224ac575800301320052010cc2700062bac01d833906ee0032002c09500062bac01c81d9008a001200cc02301ce149457186ab00be27da00ac095000210d4001803903b215942918525019e13a453785c100ae1e8c2e58102801f02540018565007229c4007400d812a000c2b28039013a026427b800e800b02540018565007200d40b1816b019d000e77e8001002a000c61482df0cfe006481e800d000a077c4f1400d812a40f407e803909fa00f42b380231b02061c7a781a709ee003200ac095004a2bac00c8015019200160008095003e000c33f8019007213f407e903d12fa278c2ae8021004e1024617800501523d3c0f4804f00cd009e000801f086a111c22685e10096151412980a8800b00e401580048043000400f84350cfe157461c80471bae0fcc1f682d7004212fc0138daf0bcd009e5e585dd0b3614e44508189095d008600f8447089e008412b80a8804702542b3811680070254000802d0cee009400c84fd207a25f44a1813713c615744d68003132e0db46dd80588007007c79f8c05148e009c011883f10a603b400180fe805b02545758015003200e42a3903d13c601ac4a14025984e33b400ccefd004a00646148001003e33040d48f3f1bc23ba46df82df04e216d44168707044e3efc08a40198a8e00940328095000237847748dbf0cee13f4020857d00ea21d40168019126500b600084c5005901a604a8001003300644c34041812a010460a406580ee13f400084c50cee36fc7748de10afa21d401640258a8e000403780690cfe10d45d88bcb004a000421a867f020601943af85c914dd01be2a3806e80ef309c04a8001125e04dc4d9406f803e0004575803909fa01a433e8435179601ac49481030ec20ca419380231a3605c441e406b800210d433e8049008a076c0788163081201bc2238603097a163c54a4069812a2bac00a884680cb000421a867d02061d743d28a95115a089c3c7405b800239c4236885910a6053c07c817112de03fc0758b8700c9011e023800080af04ec0948172803b00044f1820912861bfc114805480230004114801d0dfe063409781750022015c02a89e080af08b426f84d70146015410a8da7009e057a02ac0010cfa10d42a58d4f04d60d0445683b10ec605340c64037863203ba016c43502c100366f1804f001900ae0ab8100805300e401e855b0132025c29181050a4100560498039007a159c07e80df0266271c6f180e4801b02440524005807214a43bc80390a5227143c1877f09ea27dc0ae807f00f2078a000d03d1dfa00a4002802b005a003461389f9025a0ce401b8063002a2bac5ff80550002250c16f80d507e607c40f58ce5029e06147728819109a215c0da808b014e341a02ac02d02863052028cc1d134a2f9a01bc00d13f225f44b48057002a2bac016800d00ae00547818929025a0ce401b896d0d1e0fac6608dbf1ce214340c2857d08ee212c42e8051036900de016800d00ae0054781843d0a820fcc1f58dbf1ce214340c2846d006e21fc070402d828e01b409e402b801a083c6144017810a05a402a4005a07a3bf40024015822201ac02d4005802a005c0148b85184e00344fc802b00ee03d4575802d132e27044f18943060e001416f8c05039e155c194806907e602e40f583b3076a038c49888d5178e1d0405d88b10d5e01f2016c00d00ee2bac4fc8143001a27e4497892b12663f742868e71005900ae5f0800d00d62bac4fc8143001a01ac575843d13f20434497802b125501de088805a80d704e40388049013d01a607580d8805f103c0758aa0802f005400b8029184e00ba02dc131024604e45d1402f97c2003402d8aeb170a27e40688999133a1434738802f1301016e09c8071016d00be7ee802d9b7e1a340e78517076a22e43e685b50e26234a015cfdd0a1a39c46df816708da21fc21b8c1c802f00540148131002e02845c280d1005a15a403684d1130200344fc854101020ca40158120805b134400689f9181223d2014c00d184e01345ff40159dfa309c0068014802f04c40aa802c802b02fc5ff400f81ce00e4292897500d2021a006d03d0052003404a85650072072404e80771ace005a006c029001e00344d68c27001e00a40178aeb002a00345ff80db1b7e3ba46f0892d133a339466085171f7e0af40a2402f8262048c09c81110092030c330400d826200e40918319005e04743c4801700fe057403c800c805b08f409240298fb6003c0358029135a02542b28131024601ec02d8079016627d2014c06b135a01ac0078029143a265c3ed8131023a) (q (ReplayFast.packedGroup 5 0x43a0825f001e002c00a4007982a03440034019803e0352001c003017d00065cc8000801b2c240064017829e003200acbe70019004e2a0800c8023007c0da400f803e047a005c64f0001002633b8000800f2e144d680030002007c04a800d1852001433b8541161202fc046824f029e21242868e711b7e25bc20d805b01f20c240e9843506521af44ce80dd0e0e15a403681671e96054a002d03d00060004006801f000a0ce461480bf0016031c009800915d600640388029001e008400389430366155c275843514de30e40128be6800f00040068aeb00520024038800f018e3054068899d0aae30e46158b090b2a206c0ca8c7f12dd00160018c29017e002c0048aeb003201c4014800f000a00744cb40058002000c006800b185202fc00c8aeb00520024038800f000e29b47388c150022261c2ab8005005e30e40658c2a800f000c05f8965000e24a2007c00301e2026c041400ba07a000c000800d002a30a405f800f01ba2bac0058017009a00a400d89430366155c2758ab7086a29bc2b9805118d6229a00dcaeb00160344011892c802f000c5758015001630a405f8027118e005c00c8020802b003c00a80dd148e232a00ac00315d6003c00a8c29017e25944948019002100560228095000201240b181db029609340bc8296801f40f4000800d003e2bac007800b06720054614801b03a200640138029182a008c0d9855709d610d45378be7029e00960178024804700348078022805303dc04a402780020054575801900e21304494867f12ce0034000831b02ae0a3407d810b0dfe087c48a865280370004006801f18522bac007800b002a0ce4195801b002e00640108c15004606cc2ab84eb086a30e45378be7029e00960c5881e80470034000814f1ce203444ce8557187230ac412881b0b2a12cc0ca8c7e80430034000812715d601c44b685570a7e10d45f385c1021e02241248967063204d41b0401980060132005c095008a076c078836d001600c4200400fa07a003c00a8019182a232c008caeb00e20124056801109b2024c3a84019800600540268c27000202541bb8969125e260c00c8edf011a307a008c00115d601c400883b1182e001e5758071000e25b200bc0490126005a00cc095184e00042b48969125e260c4d9830714bd00560018c2700c5003e000809500062bac024804502c6076c078800f002a026c041875500e2006421d80428033000c00081bf085a0a5c23f8052802b0254000816300c200cc0608280801f00346138003017e25a44a089c0801b27e4001cefd0005001e0008229015a0152001c09501fa000a002c001086a040a001c0030132) (ReplayFast.packedGroup 1 0x3bf481e800718522e1400280090026003400b800305be339400c8cc1187206147728819109a210c00880af014e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h3 h14 h22 h28 h29 h33 h43 h58 h60 h64 h94 h107 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u43 Z3002 43) 57) 60)
  have u124 := (R u60 Z3052 60)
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
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479641 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3299,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z4138,Z894,Z894⟩,(R u101 (R u65 Z1692 65) 101),Z2487⟩,⟨⟨Z293,Z3647,Z293,Z293⟩,Z1019,(R u101 Z1895 101),Z2657⟩,⟨⟨Z481,Z3956,Z481,Z481⟩,Z1227,Z2130,Z2807⟩,⟨⟨Z705,(R Z4034 u29 29),Z705,Z705⟩,(R u94 Z1527 94),(R u101 Z2320 101),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3324,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z919,Z4167,Z919,Z919⟩,Z1752,Z2548⟩,⟨⟨(R u71 Z330 71),Z3746,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1075 u69 69),(R u101 Z1936 101),Z2685⟩,⟨⟨Z520,(R Z3976 u14 14),Z520,Z520⟩,(R u121 Z1280 121),Z2164,Z2845⟩,⟨⟨(R u71 Z751 71),(R Z4055 u29 29),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u94 Z1543 94),Z2359,Z3105⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3420,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z954,Z1822,Z2591⟩,⟨⟨(R u71 Z369 71),Z3825,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),Z2025,(R u101 Z2742 101)⟩,⟨⟨Z576,Z3995,Z576,Z576⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u60 (R u43 Z2226 43) 60),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z796,Z4077,Z796,Z796⟩,(R Z1577 u29 29),Z2382,Z3166⟩⟩,⟨⟨⟨Z181,Z3545,Z181,Z181⟩,(R (R Z996 u28 28) u148 148),Z1865,Z2641⟩,⟨⟨Z444,Z3926,Z444,Z444⟩,Z1201,Z2058,Z2784⟩,⟨⟨Z631,(R Z4015 u22 22),Z631,Z631⟩,Z1393,(R u60 Z2243 60),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z849 65),Z4110,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1600,Z2444,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,Z4149,Z901,Z901⟩,Z1712,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z304 7),Z3663,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1050,(R u101 Z1901 101),(R u60 Z2661 60)⟩,⟨⟨Z486,(R Z3962 u14 14),Z486,Z486⟩,(R u57 Z1244 57),(R (R Z2140 u58 58) u170 170),Z2815⟩,⟨⟨(R u7 Z722 7),Z4039,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 Z1531 94),Z2330,(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,Z1756,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z340 7),Z3754,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u94 Z1119 94),(R u101 Z1940 101),(R Z2694 u124 124)⟩,⟨⟨(R Z541 u107 107),Z3981,(R Z541 u107 107),(R Z541 u107 107)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2168,Z2856⟩,⟨⟨Z768,(R Z4060 u29 29),Z768,Z768⟩,(R u94 Z1548 94),Z2366,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z156,Z3430,Z156,Z156⟩,Z966,(R Z1840 u164 164),Z2600⟩,⟨⟨(R u1 Z389 1),(R Z3898 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1169 71),Z2030,Z2754⟩,⟨⟨Z583,(R Z4000 u22 22),Z583,Z583⟩,Z1378,(R u43 Z2230 43),Z2891⟩,⟨⟨Z801,Z4086,Z801,Z801⟩,Z1584,(R u43 Z2389 43),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z185,Z3551,Z185,Z185⟩,Z1000,Z1869,Z2645⟩,⟨⟨Z456,Z3936,Z456,Z456⟩,Z1209,Z2064,Z2791⟩,⟨⟨Z638,Z4019,Z638,Z638⟩,Z1425,Z2267,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z864,Z4118,Z864,Z864⟩,Z1614,(R (R Z2460 u64 64) u176 176),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3313 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z4154,Z905,Z905⟩,Z1728,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z315 7),Z3670,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1058,(R u37 Z1907 37),Z2666⟩,⟨⟨Z496,(R Z3967 u14 14),Z496,Z496⟩,(R u121 Z1265 121),Z2147,Z2830⟩,⟨⟨(R u71 Z736 71),Z4044,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1535 94),Z2341,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z940 u3 3),Z1763,Z2568⟩,⟨⟨(R u7 Z344 7),Z3810,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),(R u37 Z2706 37)⟩,⟨⟨Z548,Z3986,Z548,Z548⟩,Z1317,(R u43 Z2188 43),Z2862⟩,⟨⟨Z778,Z4066,Z778,Z778⟩,Z1553,Z2370,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z160,Z3488,Z160,Z160⟩,Z971,(R Z1844 u164 164),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u65 Z415 65),Z3906,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),Z2035,Z2765⟩,⟨⟨Z593,(R Z4005 u22 22),Z593,Z593⟩,Z1385,Z2234,Z2906⟩,⟨⟨Z811,Z4096,Z811,Z811⟩,Z1589,Z2411,(R u94 Z3199 94)⟩⟩,⟨⟨⟨Z189,Z3612,Z189,Z189⟩,Z1004,(R u37 Z1879 37),(R u60 Z2649 60)⟩,⟨⟨Z469,(R Z3941 u22 22),Z469,Z469⟩,Z1217,(R u57 (R u43 Z2076 43) 57),Z2795⟩,⟨⟨(R Z651 u69 69),Z4024,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1432,Z2276,(R u121 Z2933 121)⟩,⟨⟨Z878,Z4125,Z878,Z878⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2475,Z3260⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z4160,Z909,Z909⟩,(R Z1735 u33 33),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z320 71),Z3696,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1070 u69 69),(R u37 Z1913 37),Z2677⟩,⟨⟨(R u43 Z503 43),(R Z3971 u14 14),(R u43 Z503 43),(R u43 Z503 43)⟩,(R u121 Z1274 121),Z2154,Z2837⟩,⟨⟨(R u71 Z745 71),(R Z4050 u29 29),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1539 94),(R Z2353 u14 14),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3388,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R Z1813 u107 107),Z2580⟩,⟨⟨(R u71 Z365 71),Z3820,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1146 7),(R u101 (R u71 Z1999 71) 101),(R u101 Z2729 101)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z3990,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1341,(R (R (R u43 Z2195 43) u59 59) u171 171),Z2875⟩,⟨⟨Z788,Z4072,Z788,Z788⟩,Z1562,Z2374,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3501,(R Z164 u3 3),(R Z164 u3 3)⟩,Z983,Z1855,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u65 Z431 65),Z3916,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1189,Z2054,(R Z2778 u22 22)⟩,⟨⟨Z597,(R Z4010 u22 22),Z597,Z597⟩,Z1389,Z2238,Z2910⟩,⟨⟨(R u65 Z840 65),Z4105,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1594,(R Z2434 u107 107),Z3211⟩⟩,⟨⟨⟨Z287,Z3635,Z287,Z287⟩,Z1009,(R u101 Z1889 101),Z2653⟩,⟨⟨Z477,Z3948,Z477,Z477⟩,Z1223,(R u121 Z2109 121),Z2799⟩,⟨⟨(R u94 Z695 94),Z4029,(R u94 Z695 94),(R u94 Z695 94)⟩,(R Z1443 u124 124),(R u101 Z2304 101),(R u121 Z2937 121)⟩,⟨⟨(R Z885 u22 22),Z4133,(R Z885 u22 22),(R Z885 u22 22)⟩,Z1641,Z2483,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3300,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z4139,Z895,Z895⟩,(R u101 (R u65 Z1698 65) 101),Z2488⟩,⟨⟨(R Z295 u69 69),Z3649,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1020,(R u101 Z1896 101),(R u60 Z2658 60)⟩,⟨⟨Z482,Z3958,Z482,Z482⟩,Z1228,Z2132,Z2808⟩,⟨⟨(R u7 Z710 7),Z4035,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 Z1528 94),(R u101 Z2322 101),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R u1 Z43 1),(R u1 Z43 1)⟩,Z921,Z1753,Z2554⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3747,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 Z1104 94),(R u101 Z1937 101),Z2686⟩,⟨⟨Z522,(R Z3978 u14 14),Z522,Z522⟩,Z1288,Z2165,Z2850⟩,⟨⟨Z758,(R Z4056 u29 29),Z758,Z758⟩,(R u94 Z1544 94),Z2361,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3424,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,Z1825,Z2592⟩,⟨⟨(R u71 Z370 71),Z3854,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),Z2026,(R u101 Z2745 101)⟩,⟨⟨Z577,Z3997,Z577,Z577⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u43 Z2227 43),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z797,Z4078,Z797,Z797⟩,(R Z1579 u29 29),(R u43 Z2383 43),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z182,Z3547,Z182,Z182⟩,Z997,Z1866,Z2642⟩,⟨⟨Z450,Z3928,Z450,Z450⟩,Z1202,Z2059,Z2786⟩,⟨⟨Z632,(R Z4016 u22 22),Z632,Z632⟩,Z1421,Z2260,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z853 65),Z4112,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1603,Z2450,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3310,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z4151,Z902,Z902⟩,Z1724,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z305 7),Z3665,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1053,(R u101 (R Z1904 u69 69) 101),(R u60 Z2662 60)⟩,⟨⟨Z487,(R Z3963 u14 14),Z487,Z487⟩,(R u57 Z1245 57),(R (R Z2141 u58 58) u170 170),Z2817⟩,⟨⟨(R u7 Z723 7),Z4040,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u94 Z1532 94),Z2332,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,Z1758,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z341 7),Z3756,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u94 Z1120 94),Z1957,(R Z2698 u124 124)⟩,⟨⟨(R Z545 u107 107),Z3982,(R Z545 u107 107),(R Z545 u107 107)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2169,Z2857⟩,⟨⟨Z775,(R Z4061 u29 29),Z775,Z775⟩,(R u94 Z1549 94),Z2367,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z157,Z3469,Z157,Z157⟩,Z968,(R Z1841 u164 164),Z2606⟩,⟨⟨(R u1 Z395 1),Z3900,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1171 71),Z2031,Z2755⟩,⟨⟨Z586,(R (R Z4001 u22 22) u29 29),Z586,Z586⟩,Z1379,(R u60 (R u43 Z2231 43) 60),Z2892⟩,⟨⟨Z802,Z4090,Z802,Z802⟩,Z1585,(R u43 Z2394 43),(R u94 Z3188 94)⟩⟩,⟨⟨⟨Z186,Z3608,Z186,Z186⟩,Z1001,Z1870,Z2646⟩,⟨⟨Z460,Z3938,Z460,Z460⟩,Z1212,(R u57 (R u43 Z2067 43) 57),Z2792⟩,⟨⟨Z644,Z4021,Z644,Z644⟩,Z1426,(R (R Z2270 u107 107) u124 124),(R u121 Z2930 121)⟩,⟨⟨Z866,Z4120,Z866,Z866⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2461 u64 64) u176 176),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3316 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,Z4156,Z906,Z906⟩,Z1729,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z316 7),Z3689,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1060,(R u37 Z1908 37),(R u60 Z2667 60)⟩,⟨⟨(R u43 Z497 43),(R Z3968 u14 14),(R u43 Z497 43),(R u43 Z497 43)⟩,(R u121 Z1268 121),Z2148,Z2832⟩,⟨⟨(R u71 Z739 71),Z4045,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1536 94),Z2343,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z943 u3 3),Z1765,Z2577⟩,⟨⟨(R u71 Z361 71),Z3811,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1974 7) 37),(R u37 Z2708 37)⟩,⟨⟨Z557,Z3987,Z557,Z557⟩,(R u94 Z1326 94),(R (R (R u43 Z2191 43) u59 59) u171 171),Z2863⟩,⟨⟨(R Z779 u14 14),Z4067,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1558,Z2371,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z161,Z3491,Z161,Z161⟩,Z973,Z1845,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u65 Z418 65),(R Z3908 u29 29),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1177,Z2048,Z2767⟩,⟨⟨Z594,(R Z4006 u22 22),Z594,Z594⟩,Z1386,(R u60 Z2235 60),Z2907⟩,⟨⟨(R u1 Z814 1),Z4100,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1590,Z2412,(R u94 Z3200 94)⟩⟩,⟨⟨⟨Z190,Z3613,Z190,Z190⟩,Z1005,(R u37 Z1880 37),Z2650⟩,⟨⟨Z470,Z3942,Z470,Z470⟩,Z1219,(R u57 (R u43 Z2080 43) 57),Z2796⟩,⟨⟨(R u94 Z681 94),Z4025,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1434,(R u37 Z2278 37),(R u121 Z2934 121)⟩,⟨⟨Z879,Z4128,Z879,Z879⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2478,Z3261⟩⟩⟩,⟨⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨Z910,Z4161,Z910,Z910⟩,(R Z1737 u33 33),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z321 71),Z3742,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R u101 Z1932 101),Z2679⟩,⟨⟨(R u43 Z509 43),(R Z3973 u14 14),(R u43 Z509 43),(R u43 Z509 43)⟩,(R u121 Z1276 121),Z2157,Z2839⟩,⟨⟨(R u71 Z746 71),(R Z4052 u29 29),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u94 Z1540 94),(R Z2354 u14 14),(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z87,Z3390,Z87,Z87⟩,Z948,(R Z1817 u107 107),Z2588⟩,⟨⟨(R u71 Z366 71),Z3821,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1148 7),(R u101 (R u71 Z2000 71) 101),(R u101 Z2736 101)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z3992,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1353,Z2223,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z790,Z4073,Z790,Z790⟩,Z1563,Z2375,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z178,Z3503,Z178,Z178⟩,(R (R Z992 u28 28) u148 148),Z1856,Z2627⟩,⟨⟨Z436,Z3919,Z436,Z436⟩,Z1191,Z2055,Z2780⟩,⟨⟨Z598,(R Z4011 u22 22),Z598,Z598⟩,Z1390,(R u60 Z2239 60),Z2911⟩,⟨⟨(R u65 Z843 65),Z4107,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1595,Z2435,Z3225⟩⟩,⟨⟨⟨Z288,Z3641,Z288,Z288⟩,Z1012,(R u101 Z1890 101),Z2654⟩,⟨⟨Z478,Z3949,Z478,Z478⟩,Z1224,(R Z2112 u107 107),Z2803⟩,⟨⟨(R u94 Z697 94),Z4030,(R u94 Z697 94),(R u94 Z697 94)⟩,(R Z1446 u124 124),(R u101 Z2313 101),(R u121 Z2938 121)⟩,⟨⟨(R Z887 u22 22),Z4134,(R Z887 u22 22),(R Z887 u22 22)⟩,(R u94 Z1645 94),Z2484,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3304,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z897,Z4147,Z897,Z897⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2490 57)⟩,⟨⟨(R Z297 u69 69),Z3651,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1021,(R u101 Z1898 101),Z2659⟩,⟨⟨Z484,(R Z3960 u14 14),Z484,Z484⟩,Z1235,Z2135,Z2811⟩,⟨⟨(R u7 Z713 7),Z4037,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 Z1529 94),Z2325,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,Z1754,Z2557⟩,⟨⟨Z334,Z3752,Z334,Z334⟩,(R u94 Z1107 94),(R u101 Z1938 101),Z2689⟩,⟨⟨Z525,(R Z3979 u14 14),Z525,Z525⟩,Z1296,Z2166,Z2853⟩,⟨⟨Z764,(R Z4058 u29 29),Z764,Z764⟩,(R u94 Z1545 94),Z2362,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z141,Z3425,Z141,Z141⟩,Z961,Z1836,Z2593⟩,⟨⟨Z386,Z3866,Z386,Z386⟩,(R u71 Z1165 71),Z2028,Z2748⟩,⟨⟨Z579,Z3998,Z579,Z579⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u43 Z2228 43),Z2889⟩,⟨⟨Z799,Z4080,Z799,Z799⟩,Z1580,Z2385,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z183,Z3548,Z183,Z183⟩,Z998,Z1867,Z2643⟩,⟨⟨Z454,Z3930,Z454,Z454⟩,(R Z1205 u22 22),Z2060,Z2788⟩,⟨⟨Z635,Z4017,Z635,Z635⟩,Z1422,Z2262,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z856 65),Z4113,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1604,(R (R Z2456 u64 64) u176 176),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3311 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z4152,Z903,Z903⟩,Z1726,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z306 7),Z3666,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1054,Z1905,(R u60 Z2664 60)⟩,⟨⟨Z491,(R (R Z3964 u14 14) u29 29),Z491,Z491⟩,(R u57 Z1250 57),(R (R Z2143 u58 58) u170 170),Z2824⟩,⟨⟨(R u7 Z725 7),Z4041,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u94 Z1533 94),Z2335,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,Z1760,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z342 7),Z3757,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1125,(R u37 (R u7 Z1962 7) 37),Z2700⟩,⟨⟨Z546,(R Z3983 u29 29),Z546,Z546⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u43 Z2175 43),Z2858⟩,⟨⟨Z776,(R Z4063 u29 29),Z776,Z776⟩,(R u94 Z1551 94),Z2368,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z158,Z3471,Z158,Z158⟩,Z969,(R Z1842 u164 164),Z2607⟩,⟨⟨(R u1 Z396 1),(R Z3902 u22 22),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1172 71),Z2033,Z2758⟩,⟨⟨Z587,(R Z4002 u22 22),Z587,Z587⟩,Z1381,(R u43 Z2232 43),Z2896⟩,⟨⟨Z803,Z4092,Z803,Z803⟩,Z1586,(R u43 Z2401 43),(R u94 Z3193 94)⟩⟩,⟨⟨⟨Z187,Z3609,Z187,Z187⟩,Z1002,(R u37 Z1873 37),Z2647⟩,⟨⟨(R Z462 u14 14),(R Z3939 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1213,(R u57 Z2070 57),Z2793⟩,⟨⟨(R Z647 u69 69),Z4022,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1428,(R (R Z2273 u107 107) u124 124),(R u121 Z2931 121)⟩,⟨⟨Z868,Z4122,Z868,Z868⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2464,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z4157,Z907,Z907⟩,Z1732,(R u121 Z2523 121)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3690,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1062,(R u37 Z1910 37),Z2674⟩,⟨⟨Z499,(R Z3969 u14 14),Z499,Z499⟩,(R u121 Z1270 121),Z2150,Z2833⟩,⟨⟨(R u71 Z740 71),Z4046,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u94 Z1537 94),Z2346,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R u65 Z69 65),(R u65 Z69 65)⟩,Z944,(R u43 Z1773 43),Z2578⟩,⟨⟨(R u71 Z363 71),Z3813,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),(R u37 Z2710 37)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z3988,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u94 Z1331 94),(R (R (R u43 Z2193 43) u59 59) u171 171),Z2869⟩,⟨⟨(R Z780 u14 14),Z4068,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1559,Z2372,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3495,(R Z162 u3 3),(R Z162 u3 3)⟩,Z976,Z1846,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u65 Z421 65),Z3910,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1182,Z2050,Z2770⟩,⟨⟨Z595,(R Z4007 u22 22),Z595,Z595⟩,Z1387,Z2236,Z2908⟩,⟨⟨(R u1 Z821 1),Z4102,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1591,Z2418,(R u94 Z3202 94)⟩⟩,⟨⟨⟨Z284,Z3632,Z284,Z284⟩,Z1006,(R u37 Z1885 37),Z2651⟩,⟨⟨Z473,(R Z3944 u29 29),Z473,Z473⟩,Z1220,(R u121 Z2096 121),Z2797⟩,⟨⟨(R u94 Z690 94),Z4027,(R u94 Z690 94),(R u94 Z690 94)⟩,Z1437,(R u37 Z2281 37),(R u121 Z2935 121)⟩,⟨⟨Z880,Z4129,Z880,Z880⟩,(R u94 Z1634 94),Z2479,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,Z4163,Z915,Z915⟩,Z1749,Z2537⟩,⟨⟨(R u71 Z327 71),Z3743,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1073 u69 69),(R u101 Z1933 101),Z2680⟩,⟨⟨(R u43 Z512 43),(R Z3974 u14 14),(R u43 Z512 43),(R u43 Z512 43)⟩,(R u121 Z1277 121),Z2158,Z2841⟩,⟨⟨(R u71 Z748 71),(R Z4053 u29 29),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1541 94),Z2356,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3412,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z950,Z1818,Z2589⟩,⟨⟨(R u71 Z367 71),Z3823,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1149 7),Z2011,(R u101 Z2738 101)⟩,⟨⟨Z573,Z3993,Z573,Z573⟩,Z1355,(R u43 Z2224 43),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z791,Z4074,Z791,Z791⟩,Z1571,Z2376,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z179,Z3505,Z179,Z179⟩,(R (R Z994 u28 28) u148 148),Z1858,Z2632⟩,⟨⟨Z440,Z3920,Z440,Z440⟩,Z1199,Z2056,Z2781⟩,⟨⟨Z626,(R Z4012 u22 22),Z626,Z626⟩,Z1391,(R u60 Z2240 60),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z845 65),Z4108,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1597,Z2437,Z3226⟩⟩,⟨⟨⟨Z290,Z3644,Z290,Z290⟩,Z1017,(R u101 Z1891 101),(R u60 Z2655 60)⟩,⟨⟨Z479,Z3951,Z479,Z479⟩,Z1225,Z2117,Z2804⟩,⟨⟨(R u94 Z698 94),Z4032,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u94 Z1475 94),(R u101 Z2316 101),(R u121 Z2939 121)⟩,⟨⟨Z891,Z4135,Z891,Z891⟩,(R u94 Z1647 94),Z2485,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3305,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,Z4148,Z899,Z899⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2493 57)⟩,⟨⟨(R Z298 u69 69),Z3661,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1022,(R u101 Z1899 101),Z2660⟩,⟨⟨Z485,(R (R Z3961 u14 14) u22 22),Z485,Z485⟩,(R u57 Z1239 57),(R (R Z2138 u58 58) u170 170),Z2813⟩,⟨⟨(R u7 Z714 7),Z4038,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u94 Z1530 94),Z2329,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,Z1755,Z2560⟩,⟨⟨(R u7 Z339 7),Z3753,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 Z1110 94),(R u101 Z1939 101),Z2692⟩,⟨⟨Z531,(R Z3980 u22 22),Z531,Z531⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2167,Z2855⟩,⟨⟨Z765,(R Z4059 u29 29),Z765,Z765⟩,(R u94 Z1546 94),Z2365,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z155,Z3427,Z155,Z155⟩,Z964,(R Z1839 u164 164),Z2594⟩,⟨⟨Z387,Z3868,Z387,Z387⟩,(R u71 Z1167 71),Z2029,Z2753⟩,⟨⟨Z581,(R Z3999 u22 22),Z581,Z581⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u60 (R u43 Z2229 43) 60),Z2890⟩,⟨⟨Z800,Z4083,Z800,Z800⟩,Z1583,(R u43 Z2388 43),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z184,Z3550,Z184,Z184⟩,Z999,Z1868,Z2644⟩,⟨⟨Z455,Z3932,Z455,Z455⟩,(R Z1206 u22 22),Z2061,Z2790⟩,⟨⟨Z637,(R Z4018 u29 29),Z637,Z637⟩,Z1423,Z2264,(R u57 Z2928 57)⟩,⟨⟨Z859,Z4114,Z859,Z859⟩,Z1606,(R (R Z2458 u64 64) u176 176),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3312 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,Z4153,Z904,Z904⟩,Z1727,(R Z2511 u33 33)⟩,⟨⟨(R u7 Z314 7),Z3668,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1056,(R u37 Z1906 37),(R u60 Z2665 60)⟩,⟨⟨Z493,(R Z3965 u14 14),Z493,Z493⟩,(R u57 Z1251 57),Z2145,Z2829⟩,⟨⟨(R u71 Z733 71),Z4043,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u94 Z1534 94),Z2340,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z938 u3 3),Z1761,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z343 7),Z3773,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,(R u37 (R u7 Z1971 7) 37),(R u37 Z2703 37)⟩,⟨⟨Z547,Z3984,Z547,Z547⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u43 Z2185 43),Z2859⟩,⟨⟨Z777,(R Z4064 u29 29),Z777,Z777⟩,(R u94 Z1552 94),Z2369,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z159,Z3472,Z159,Z159⟩,Z970,(R Z1843 u164 164),Z2613⟩,⟨⟨(R u1 Z401 1),Z3904,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1174 71),Z2034,Z2764⟩,⟨⟨Z591,(R Z4004 u22 22),Z591,Z591⟩,Z1384,(R u60 (R u43 Z2233 43) 60),Z2902⟩,⟨⟨Z808,Z4094,Z808,Z808⟩,Z1588,Z2406,(R u94 Z3197 94)⟩⟩,⟨⟨⟨Z188,Z3610,Z188,Z188⟩,Z1003,(R u37 Z1875 37),Z2648⟩,⟨⟨Z467,Z3940,Z467,Z467⟩,Z1215,(R u57 Z2074 57),Z2794⟩,⟨⟨(R Z649 u69 69),Z4023,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1431,(R (R Z2274 u107 107) u124 124),(R u121 Z2932 121)⟩,⟨⟨Z873,Z4124,Z873,Z873⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2466,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,Z4158,Z908,Z908⟩,(R Z1734 u33 33),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z319 71),Z3691,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1067,(R u37 Z1911 37),Z2676⟩,⟨⟨(R u43 Z500 43),(R Z3970 u14 14),(R u43 Z500 43),(R u43 Z500 43)⟩,(R u121 Z1271 121),Z2152,Z2834⟩,⟨⟨(R u71 Z742 71),Z4048,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u94 Z1538 94),(R Z2351 u14 14),(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3386,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,(R (R Z1788 u3 3) u33 33),Z2579⟩,⟨⟨(R u71 Z364 71),Z3816,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1997 71) 101),(R u37 Z2712 37)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z3989,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1338,(R (R (R u43 Z2194 43) u59 59) u171 171),Z2872⟩,⟨⟨Z785,Z4070,Z785,Z785⟩,Z1560,Z2373,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3500,(R Z163 u3 3),(R Z163 u3 3)⟩,Z982,Z1848,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u65 Z424 65),Z3914,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1187,Z2051,(R Z2776 u22 22)⟩,⟨⟨Z596,(R Z4008 u22 22),Z596,Z596⟩,Z1388,(R u60 Z2237 60),Z2909⟩,⟨⟨(R Z833 u145 145),Z4103,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1592,(R Z2430 u107 107),Z3205⟩⟩,⟨⟨⟨Z285,Z3633,Z285,Z285⟩,Z1008,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u60 Z2652 60)⟩,⟨⟨Z476,Z3945,Z476,Z476⟩,Z1221,(R u121 Z2100 121),Z2798⟩,⟨⟨(R u94 Z694 94),Z4028,(R u94 Z694 94),(R u94 Z694 94)⟩,(R Z1442 u124 124),(R u37 Z2284 37),(R u121 Z2936 121)⟩,⟨⟨Z884,Z4130,Z884,Z884⟩,(R u94 Z1636 94),Z2482,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3323,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z4164,Z917,Z917⟩,Z1750,Z2541⟩,⟨⟨(R u71 Z328 71),Z3745,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1074 u69 69),(R u101 Z1934 101),Z2683⟩,⟨⟨(R Z514 u3 3),(R Z3975 u14 14),(R Z514 u3 3),(R Z514 u3 3)⟩,(R u121 Z1279 121),Z2161,Z2843⟩,⟨⟨(R u71 Z749 71),(R Z4054 u29 29),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u94 Z1542 94),Z2358,(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3415,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z952,Z1819,Z2590⟩,⟨⟨(R u71 Z368 71),Z3824,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1158 71),Z2022,(R u101 Z2740 101)⟩,⟨⟨Z574,Z3994,Z574,Z574⟩,Z1358,(R u43 Z2225 43),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z795,Z4075,Z795,Z795⟩,Z1572,Z2379,Z3158⟩⟩,⟨⟨⟨Z180,Z3506,Z180,Z180⟩,(R (R Z995 u28 28) u148 148),Z1861,Z2637⟩,⟨⟨Z443,Z3922,Z443,Z443⟩,Z1200,Z2057,Z2783⟩,⟨⟨Z628,(R Z4013 u22 22),Z628,Z628⟩,Z1392,(R u60 Z2242 60),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z847 65),Z4109,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1598,Z2439,Z3227⟩⟩,⟨⟨⟨Z292,Z3645,Z292,Z292⟩,Z1018,(R u101 Z1892 101),(R u60 Z2656 60)⟩,⟨⟨Z480,Z3953,Z480,Z480⟩,Z1226,Z2124,Z2806⟩,⟨⟨Z700,Z4033,Z700,Z700⟩,Z1499,(R u101 Z2317 101),(R u121 Z2940 121)⟩,⟨⟨Z892,Z4136,Z892,Z892⟩,Z1657,Z2486,Z3298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479641 ok2479641)
