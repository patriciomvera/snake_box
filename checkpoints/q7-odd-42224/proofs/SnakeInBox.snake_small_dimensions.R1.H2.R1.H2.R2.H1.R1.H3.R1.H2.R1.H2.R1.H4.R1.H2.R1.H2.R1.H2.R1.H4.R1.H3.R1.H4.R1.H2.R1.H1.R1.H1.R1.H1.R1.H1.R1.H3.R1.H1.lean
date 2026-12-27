import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1717916 : Store4 := (node (node (node (node (node (lf 57349) (lf 12282388627) (lf 1941681) (lf 139648446742556)) (node (lf 11879456909) (lf 106115691405495) (lf 3482023) (lf 12483035194)) (node (lf 12819112095) (lf 1925339) (lf 3539273) (lf 139654889193596)) (node (lf 102815948431523) (lf 121510666272924) (lf 1105960) (lf 102815948431523))) (node (node (lf 1089541) (lf 104465887019174) (lf 8523800679) (lf 100067101294636)) (node (lf 46730922074131) (lf 7084410014100092207262) (lf 3375385) (lf 1597512)) (node (lf 88521290514576) (lf 663631) (lf 3359067) (lf 88521290514576)) (node (lf 1062946280693907596) (lf 1859683) (lf 1695751) (lf 1062946280693907596))) (node (node (lf 1630343) (lf 4362559533) (lf 16846250171) (lf 105565196386356)) (node (lf 819742003734659206) (lf 811075) (lf 3309867) (lf 688200)) (node (lf 24741763391523) (lf 5704933395) (lf 3408231) (lf 24741763391523)) (node (lf 12819226791) (lf 13208400242012121219110) (lf 11543085080) (lf 12819226791))) (node (node (lf 1187975) (lf 8389042221) (lf 115457138711701987074490430) (lf 12214403126)) (node (lf 981886983952621714) (lf 1477220814650114056) (lf 3277117) (lf 17046683727)) (node (lf 30239724216359) (lf 104576584825608357357961242) (lf 3219847) (lf 30239724216359)) (node (lf 12953460881) (lf 139104127639725) (lf 10469310492) (lf 12953460881)))) (node (node (node (lf 548899) (lf 1387137825643986964) (lf 974931) (lf 12482723880)) (node (lf 7674638256168252833928) (lf 106115691372719) (lf 3162383) (lf 139650460008506)) (node (lf 12819095703) (lf 6241787981) (lf 3293515) (lf 12819095703)) (node (lf 1053944579064430763) (lf 69825498701915) (lf 12080701492) (lf 1053944579064430763))) (node (node (lf 11074084997) (lf 855784546461073558) (lf 8523849851) (lf 13087637548)) (node (lf 46732801187861) (lf 1581121) (lf 3490073) (lf 688195)) (node (lf 1335331) (lf 1712335) (lf 3408225) (lf 1335331)) (node (lf 3288719399) (lf 6913024035) (lf 1106004) (lf 3288719399))) (node (node (lf 40134926016521) (lf 3959857181) (lf 14020102025499227553884) (lf 12080242740)) (node (lf 1261021641035644936) (lf 55530505183301) (lf 3473717) (lf 16912449608)) (node (lf 24741763391493) (lf 46734814781461) (lf 3342701) (lf 24741763391493)) (node (lf 26941189365801) (lf 16040960235) (lf 12885426200) (lf 26941189365801))) (node (node (lf 1302663) (lf 1564735) (lf 140204511576254) (lf 12214599734)) (node (lf 88521223348365) (lf 745551) (lf 3440961) (lf 835668)) (node (lf 26940786663433) (lf 14967070875) (lf 3473789) (lf 26940786663433)) (node (lf 3959857203) (lf 139104127393965) (lf 102265050841116) (lf 3959857203)))) (node (node (node (lf 1335429) (lf 99517749035156) (lf 811091) (lf 1695784)) (node (lf 10134659219) (lf 140200686117023) (lf 3293455) (lf 12885549120)) (node (lf 18143888220177) (lf 7315497029) (lf 3244369) (lf 18143888220177)) (node (lf 130304007577771) (lf 17114587295) (lf 12483354682) (lf 130304007577771))) (node (node (lf 13221798021) (lf 138001528610987) (lf 8523833403) (lf 11543412780)) (node (lf 85771907383428) (lf 12953567408) (lf 3391779) (lf 819267)) (node (lf 11476967587) (lf 1712209) (lf 3539297) (lf 11476967587)) (node (lf 4228243495) (lf 1603340847750594628) (lf 1106020) (lf 4228243495))) (node (node (lf 95118293049477) (lf 8389091357) (lf 16980590812) (lf 12080414772)) (node (lf 10404224882845128286226) (lf 55531042021381) (lf 3408183) (lf 786511)) (node (lf 55528088969221) (lf 1531270608053633044) (lf 3309935) (lf 55528088969221)) (node (lf 35737416572945) (lf 1941613) (lf 647192) (lf 35737416572945))) (node (node (lf 1695919) (lf 35738356211743) (lf 70927023611969) (lf 139650191573046)) (node (lf 720662262378037388) (lf 1695949) (lf 3178821) (lf 835680)) (node (lf 10920688686960707141640) (lf 68725718605909) (lf 3408255) (lf 10920688686960707141640)) (node (lf 3691405347) (lf 69826438324271) (lf 10469572636) (lf 3691405347)))) (node (node (node (lf 1335443) (lf 11437512784544503578662) (lf 2056403) (lf 835624)) (node (lf 14161240211) (lf 140200551866543) (lf 3211543) (lf 12885721152)) (node (lf 53330676293657) (lf 14832738445) (lf 3424597) (lf 53330676293657)) (node (lf 130304007577765) (lf 12987084341976450695248) (lf 1105987) (lf 130304007577765))) (node (node (lf 319495) (lf 1126004372998078618) (lf 16980598971) (lf 138550008840236)) (node (lf 10256632915856606773254) (lf 1597507) (lf 3424553) (lf 16913031292)) (node (lf 12013887651) (lf 14027432081) (lf 3457381) (lf 12013887651)) (node (lf 16040468655) (lf 1603340847750348836) (lf 16912539772) (lf 16040468655))) (node (node (lf 647185) (lf 4362444829) (lf 115457138711704186634747998) (lf 102266795671606)) (node (lf 120407060603027) (lf 113263053914246) (lf 3522871) (lf 835663)) (node (lf 94569074278532) (lf 1728663) (lf 3539315) (lf 94569074278532)) (node (lf 12953460911) (lf 13429720636300764741676) (lf 819224) (lf 12953460911))) (node (node (lf 3288473609) (lf 34638576148527) (lf 3195139) (lf 12482838586)) (node (lf 990879889489035404) (lf 1794255) (lf 3375433) (lf 16912449636)) (node (lf 32438613270563) (lf 68725987057693) (lf 196615) (lf 32438613270563)) (node (lf 12550840499) (lf 17114718383) (lf 10469769244) (lf 12550840499))))) (node (node (node (node (lf 155655) (lf 12550824099) (lf 130857723101360) (lf 11543085096)) (node (lf 14026940557) (lf 106115691405487) (lf 3514795) (lf 12483067962)) (node (lf 14966595743) (lf 1053962173398220994) (lf 3162443) (lf 14966595743)) (node (lf 129204227498147) (lf 138553297944732) (lf 11543085063) (lf 129204227498147))) (node (node (lf 4630585349) (lf 104465887019158) (lf 8523800631) (lf 102266124582956)) (node (lf 46731190542357) (lf 9371810785588751483038) (lf 3408153) (lf 1695811)) (node (lf 105563922088092) (lf 647239) (lf 3244383) (lf 105563922088092)) (node (lf 1062944631225090188) (lf 6913040483) (lf 1105999) (lf 1062944631225090188))) (node (node (lf 22541666164741) (lf 4362559517) (lf 16846119099) (lf 12080144436)) (node (lf 13745439023113) (lf 1630403) (lf 3309873) (lf 786504)) (node (lf 29139809902627) (lf 1794259) (lf 3457383) (lf 29139809902627)) (node (lf 16040452263) (lf 13208400238163494748198) (lf 12080021528) (lf 16040452263))) (node (node (lf 1302673) (lf 8389042205) (lf 140203773386943) (lf 12214460470)) (node (lf 1286173) (lf 1477224663142137864) (lf 3350935) (lf 17047347326)) (node (lf 56628540153895) (lf 14967087323) (lf 3391869) (lf 56628540153895)) (node (lf 864788446912544912) (lf 16980484301) (lf 94568469331996) (lf 864788446912544912)))) (node (node (node (lf 9518817198302440767492) (lf 12148162724) (lf 974899) (lf 12885426216)) (node (lf 1204243) (lf 106115691372703) (lf 3211535) (lf 12885450816)) (node (lf 1318945) (lf 7315529805) (lf 3342667) (lf 1318945)) (node (lf 1053944579064422562) (lf 69825498701855) (lf 12214255623) (lf 1053944579064422562))) (node (node (lf 10000375941) (lf 1531963) (lf 8389615675) (lf 11543314476)) (node (lf 83417800140907063963435012) (lf 4362592305) (lf 3522841) (lf 1597524)) (node (lf 2885984291) (lf 1695943) (lf 3440993) (lf 2885984291)) (node (lf 4228259887) (lf 15772442787) (lf 786439) (lf 4228259887))) (node (node (lf 40134926082057) (lf 8389091381) (lf 139105067180253) (lf 13893009460)) (node (lf 1261025489527685128) (lf 55531042054213) (lf 3506485) (lf 17046683720)) (node (lf 55528357437477) (lf 51132995510293) (lf 3211631) (lf 55528357437477)) (node (lf 35737416622121) (lf 15906726059) (lf 548888) (lf 35737416622121))) (node (node (lf 1433735) (lf 35738356244535) (lf 140203706269886) (lf 12214632502)) (node (lf 121506840682645) (lf 876623) (lf 3506497) (lf 16912449620)) (node (lf 26940786647049) (lf 14698569883) (lf 3539325) (lf 26940786647049)) (node (lf 3557187619) (lf 1135037413930401964) (lf 105563585773596) (lf 3557187619)))) (node (node (node (lf 1597573) (lf 12148048020) (lf 811059) (lf 688168)) (node (lf 10403094675) (lf 105015911309487) (lf 3326223) (lf 13893107776)) (node (lf 53328528777241) (lf 7315496973) (lf 3342673) (lf 53328528777241)) (node (lf 95119232770189) (lf 1144036915530023070) (lf 12885426183) (lf 95119232770189))) (node (node (lf 1105927) (lf 138001528610971) (lf 17114833147) (lf 11543511084)) (node (lf 1237015) (lf 12953567392) (lf 3457315) (lf 1597540)) (node (lf 12013838499) (lf 53331750395977) (lf 3375461) (lf 12013838499)) (node (lf 7449468967) (lf 1603340847750594596) (lf 835591) (lf 7449468967))) (node (node (lf 112711552966797) (lf 4362510381) (lf 139105000063196) (lf 12080431156)) (node (lf 10404368998033204142098) (lf 97926681079912863791333380) (lf 3424567) (lf 1695840)) (node (lf 55528894341157) (lf 12544200348022960848916) (lf 3482023) (lf 55528894341157)) (node (lf 11215841098488869093392) (lf 68726792478821) (lf 1695768) (lf 11215841098488869093392))) (node (node (lf 927837191354318982) (lf 69823350956087) (lf 70926889394241) (lf 105565599039546)) (node (lf 990879889489084564) (lf 1679555) (lf 3211591) (lf 16912449632)) (node (lf 1333088032240467976) (lf 53332555767885) (lf 3441023) (lf 1333088032240467976)) (node (lf 3691405331) (lf 69826438291503) (lf 10469629980) (lf 3691405331)))) (node (node (node (lf 1597587) (lf 11437512784544503578646) (lf 2056371) (lf 16912449576)) (node (lf 7748434236364146507923) (lf 140200551866527) (lf 3227927) (lf 12885737536)) (node (lf 53330676293649) (lf 15906480269) (lf 3473749) (lf 53330676293649)) (node (lf 130303739076749) (lf 12987084341976450695200) (lf 1597575) (lf 130303739076749))) (node (node (lf 581639) (lf 1126004372998013082) (lf 17114816747) (lf 139649520484396)) (node (lf 10671546515) (lf 565315) (lf 3457321) (lf 17047249022)) (node (lf 15235113123) (lf 114912791199888) (lf 3506533) (lf 15235113123)) (node (lf 11745452199) (lf 61029808136231) (lf 17046757502) (lf 11745452199))) (node (node (lf 647199) (lf 8389140525) (lf 115457138711704186634747966) (lf 105565330604086)) (node (lf 120409073885339) (lf 40136939708425) (lf 3359035) (lf 1695846)) (node (lf 98967120789636) (lf 1826967) (lf 3252619) (lf 98967120789636)) (node (lf 106114751766673) (lf 13429788191944845393964) (lf 835608) (lf 106114751766673))) (node (node (lf 5435957257) (lf 69823216705591) (lf 3227907) (lf 12482895930)) (node (lf 1302559) (lf 1925327) (lf 3408201) (lf 17046683748)) (node (lf 10994736874783114616866) (lf 139103053766813) (lf 1105944) (lf 10994736874783114616866)) (node (lf 12148170915) (lf 1144045712696787118) (lf 10469802012) (lf 12148170915))))) (node (node (node (node (lf 286727) (lf 12550824083) (lf 1007735) (lf 12080021544)) (node (lf 11879587985) (lf 106115691405471) (lf 3522821) (lf 12483084346)) (node (lf 12819095707) (lf 1679437) (lf 3195211) (lf 12819095707)) (node (lf 129205167038635) (lf 138553297830044) (lf 11543830572) (lf 129205167038635))) (node (node (lf 2483200005) (lf 100617260679318) (lf 7986798647) (lf 105564659515436)) (node (lf 46730922074117) (lf 9371810785588483047582) (lf 3424537) (lf 1597519)) (node (lf 105563922088080) (lf 778319) (lf 3318163) (lf 105563922088080)) (node (lf 1062946280693858444) (lf 7181475939) (lf 1695879) (lf 1062946280693858444))) (node (node (lf 40134925950981) (lf 8389140539) (lf 9372081034554964132026) (lf 13087703092)) (node (lf 10330320810210796666888) (lf 1728707) (lf 3375413) (lf 819272)) (node (lf 55528088969251) (lf 1728659) (lf 3539303) (lf 55528088969251)) (node (lf 16040583343) (lf 7449976939) (lf 12214255640) (lf 16040583343))) (node (node (lf 1433745) (lf 8388976669) (lf 140204511707358) (lf 13893025846)) (node (lf 121506840682651) (lf 647245) (lf 3375425) (lf 786516)) (node (lf 95668720124038) (lf 16846135515) (lf 3416479) (lf 95668720124038)) (node (lf 1466419) (lf 16980484269) (lf 98966515908636) (lf 1466419)))) (node (node (node (lf 1106053) (lf 12148162708) (lf 1007699) (lf 1597480)) (node (lf 1812111379) (lf 140200686117047) (lf 3244303) (lf 13087801408)) (node (lf 53328528793625) (lf 5436448781) (lf 3178833) (lf 53328528793625)) (node (lf 1417261) (lf 12913288357382577569822) (lf 12214919222) (lf 1417261))) (node (node (lf 11074117765) (lf 94905178124557991190806554) (lf 8523833451) (lf 11543371820)) (node (lf 99516339626131) (lf 4362592289) (lf 3195163) (lf 786499)) (node (lf 87650737709102135901454371) (lf 1827023) (lf 3490145) (lf 87650737709102135901454371)) (node (lf 7449485359) (lf 128658095751330) (lf 1106016) (lf 7449485359))) (node (node (lf 95117487743109) (lf 3959791645) (lf 139105000063196) (lf 12080283700)) (node (lf 1261025489527668744) (lf 46734143692805) (lf 3522869) (lf 688207)) (node (lf 29139809902597) (lf 1531274456545771588) (lf 3244399) (lf 29139809902597)) (node (lf 35737416605737) (lf 16040943787) (lf 1597464) (lf 35737416605737))) (node (node (lf 1433759) (lf 69823350956091) (lf 70927023841377) (lf 12214648886)) (node (lf 121506840682637) (lf 876611) (lf 3522881) (lf 17046683732)) (node (lf 10920688686960707141640) (lf 1810525) (lf 3359103) (lf 10920688686960707141640)) (node (lf 3557187603) (lf 1957999) (lf 10469531676) (lf 3557187603)))) (node (node (node (lf 1204359) (lf 1499191) (lf 679987) (lf 786472)) (node (lf 12013707411) (lf 105015911309471) (lf 3358995) (lf 12885590080)) (node (lf 53330676293661) (lf 14832771277) (lf 3375445) (lf 53330676293661)) (node (lf 130303739125925) (lf 53332555735073) (lf 12886007872) (lf 130303739125925))) (node (node (lf 73735) (lf 855786745484361882) (lf 16980599019) (lf 11543543852)) (node (lf 30238247673875) (lf 106115624206496) (lf 3375401) (lf 1597542)) (node (lf 15235063971) (lf 53331750363153) (lf 3391845) (lf 15235063971)) (node (lf 11879702695) (lf 1603336999258325028) (lf 1106022) (lf 11879702695))) (node (node (lf 918828891648401540) (lf 4362510365) (lf 16980476124) (lf 138550545711156)) (node (lf 102815008792731) (lf 12027628456416746422278) (lf 3473719) (lf 819279)) (node (lf 99517413499043) (lf 1531274456545656852) (lf 3359091) (lf 99517413499043)) (node (lf 106114751783085) (lf 68726792429645) (lf 688152) (lf 106114751783085))) (node (node (lf 1187857) (lf 69823350956079) (lf 3162371) (lf 12482797626)) (node (lf 990879889489084556) (lf 1794253) (lf 3227975) (lf 17046683744)) (node (lf 1333091880732508168) (lf 68725987057749) (lf 3506559) (lf 1333091880732508168)) (node (lf 3959840803) (lf 13503516619794991923246) (lf 13892812828) (lf 3959840803)))) (node (node (node (lf 1597603) (lf 11437512780695877238806) (lf 1728691) (lf 17046683688)) (node (lf 1220629) (lf 140200551833775) (lf 3277079) (lf 138551351017536)) (node (lf 106113677910173) (lf 8707854109071898083468) (lf 3490133) (lf 106113677910173)) (node (lf 792728653582860428) (lf 12987084341976450596896) (lf 589831) (lf 792728653582860428))) (node (node (lf 1237127) (lf 1126002723126591642) (lf 17114816731) (lf 100067638165556)) (node (lf 12282159251) (lf 581699) (lf 3522857) (lf 647240)) (node (lf 8338730055520019054755) (lf 1728595) (lf 3539301) (lf 8338730055520019054755)) (node (lf 12819226795) (lf 65427854647335) (lf 10469212184) (lf 12819226795))) (node (node (lf 647215) (lf 8389140509) (lf 115457138711704186634616894) (lf 12214362166)) (node (lf 120409073868947) (lf 44535120437257) (lf 3391803) (lf 16912449615)) (node (lf 1368103) (lf 122059885166742) (lf 3449251) (lf 1368103)) (node (lf 12953460909) (lf 16980484331) (lf 16912449560) (lf 12953460909))) (node (node (lf 5436219409) (lf 69823216672815) (lf 3252619) (lf 13893058618)) (node (lf 4228128799) (lf 1794243) (lf 3457353) (lf 16912449638)) (node (lf 10994736881380318609451) (lf 139103053652125) (lf 10469212167) (lf 10994736881380318609451)) (node (lf 12148170899) (lf 1958125) (lf 10469818396) (lf 12148170899))))) (node (node (node (node (lf 286739) (lf 1482805) (lf 974947) (lf 12214255656)) (node (lf 14027071633) (lf 140200686117051) (lf 3547567) (lf 138550948364346)) (node (lf 14966579355) (lf 5436448837) (lf 3244363) (lf 14966579355)) (node (lf 1053937981860438178) (lf 1826911) (lf 12080021511) (lf 1053937981860438178))) (node (node (lf 78582687194285503361908741) (lf 104465886920854) (lf 2056315) (lf 11543273516)) (node (lf 46732801155093) (lf 9371806279240076607646) (lf 3473689) (lf 1695939)) (node (lf 105563922071696) (lf 909391) (lf 3375457) (lf 105563922071696)) (node (lf 1433647) (lf 6778806307) (lf 688135) (lf 1433647))) (node (node (lf 22541666230281) (lf 3959857197) (lf 2072701) (lf 12080185396)) (node (lf 1261025489527685140) (lf 1859779) (lf 3391797) (lf 835656)) (node (lf 29140078370853) (lf 14698569875) (lf 3309933) (lf 29140078370853)) (node (lf 1450033) (lf 7449960491) (lf 12482723864) (lf 1450033))) (node (node (lf 1695889) (lf 11658900732827557789724) (lf 140204511707326) (lf 12214501430)) (node (lf 121506572230805) (lf 630851) (lf 3408193) (lf 819284)) (node (lf 26940786663461) (lf 14832853147) (lf 3441021) (lf 26940786663461)) (node (lf 3691421747) (lf 15906480301) (lf 100066027552796) (lf 3691421747)))) (node (node (node (lf 1204357) (lf 99517749035156) (lf 1007667) (lf 589864)) (node (lf 82814444134824463330082835) (lf 140200686117039) (lf 3260687) (lf 12885491776)) (node (lf 53330676293663) (lf 6241755205) (lf 3211601) (lf 53330676293663)) (node (lf 97318390292645) (lf 17114587355) (lf 12482723847) (lf 97318390292645))) (node (node (lf 11074183301) (lf 105015911211163) (lf 8523833435) (lf 13892943916)) (node (lf 99516339626117) (lf 11806492703664705503264) (lf 3277083) (lf 1597536)) (node (lf 11208532131) (lf 1958095) (lf 3514795) (lf 11208532131)) (node (lf 7449468971) (lf 59930162274341) (lf 819207) (lf 7449468971))) (node (node (lf 95118293082253) (lf 8389091373) (lf 16980590828) (lf 12080382004)) (node (lf 1269787) (lf 55530236715013) (lf 3359031) (lf 1695828)) (node (lf 55528894308389) (lf 1531274456545771540) (lf 3285391) (lf 55528894308389)) (node (lf 26941055115281) (lf 9224444023324234498218) (lf 589848) (lf 26941055115281))) (node (node (lf 1695903) (lf 35738356211759) (lf 70927023841345) (lf 138550679928886)) (node (lf 121506572181645) (lf 12175328519692063703106) (lf 3547567) (lf 819296)) (node (lf 1333091880732508196) (lf 53332555817045) (lf 3383707) (lf 1333091880732508196)) (node (lf 3959873587) (lf 69826438324327) (lf 13087506460) (lf 3959873587)))) (node (node (node (lf 1335431) (lf 11437260579116744491030) (lf 13651140118577370775602) (lf 819240)) (node (lf 12013756563) (lf 140200551866551) (lf 3277077) (lf 12885688384)) (node (lf 53328528744465) (lf 15906611405) (lf 3391829) (lf 53328528744465)) (node (lf 97318390243469) (lf 70925010313249) (lf 1597447) (lf 97318390243469))) (node (node (lf 188423) (lf 1126004372998078634) (lf 16980599003) (lf 11543560236)) (node (lf 30238650343447) (lf 12953452704) (lf 3408169) (lf 16912449603)) (node (lf 11476983971) (lf 12396576851988690042896) (lf 3424613) (lf 11476983971)) (node (lf 12819243183) (lf 13134568224772871192612) (lf 16912449543) (lf 12819243183))) (node (node (lf 385041) (lf 8389140533) (lf 2089087) (lf 139650057355316)) (node (lf 102814874558611) (lf 12027736546106338197510) (lf 3506487) (lf 1695844)) (node (lf 99517413499013) (lf 1827027) (lf 3424627) (lf 99517413499013)) (node (lf 11879702701) (lf 68726792429613) (lf 786456) (lf 11879702701))) (node (node (lf 2214731785) (lf 69823350956063) (lf 3187075) (lf 13087752250)) (node (lf 990878240020267148) (lf 1925325) (lf 3342663) (lf 835684)) (node (lf 1333091880732491784) (lf 53332555767837) (lf 3539327) (lf 1333091880732491784)) (node (lf 12282405043) (lf 17114718443) (lf 10469670940) (lf 12282405043)))) (node (node (node (lf 873787397950718084) (lf 11437512784544503480342) (lf 137454121795762) (lf 98967589650476)) (node (lf 29138736029715) (lf 140200551833759) (lf 3326231) (lf 139650862661696)) (node (lf 106113677893777) (lf 1695823) (lf 3539285) (lf 106113677893777)) (node (lf 1062946280693907620) (lf 12987084341976316379168) (lf 1105992) (lf 1062946280693907620))) (node (node (lf 1368199) (lf 4362559541) (lf 17114816699) (lf 102266661453876)) (node (lf 12282224791) (lf 680003) (lf 3195179) (lf 1695816)) (node (lf 1351717) (lf 6107603027) (lf 3359079) (lf 1351717)) (node (lf 16040452267) (lf 13208400242012121219142) (lf 327704) (lf 16040452267))) (node (node (lf 9961593105864873607174) (lf 3557138461) (lf 115457138711704186097745982) (lf 13087719478)) (node (lf 981871590655615122) (lf 1477224663142154308) (lf 3522875) (lf 16913129596)) (node (lf 30239321546787) (lf 6376087635) (lf 3187075) (lf 30239321546787)) (node (lf 11879686289) (lf 15906726061) (lf 17046683672) (lf 11879686289))) (node (node (lf 10805715085) (lf 69823216672799) (lf 3350935) (lf 12482936890)) (node (lf 10805829783) (lf 1925315) (lf 3490121) (lf 17046683750)) (node (lf 102816082665643) (lf 138553297944780) (lf 10470088732) (lf 102816082665643)) (node (lf 12550856883) (lf 1958065) (lf 138548935098396) (lf 12550856883))))))
set_option maxRecDepth 524288 in
private def p1717916 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6e00d8302803f1abc00f45618d72007a2afc5cd003d157632f801e8ab71a3400f45598c8a007a2abc6b5003d154e2f7801e8a871acc00f452f8d76007a292c60d003d1486314801e8a131a8400f44ff8d4e007a27ec6a5003d138e2cb801e85fb0bf400f42c38586007a15cc2b9003d0b16162801e85e70bcc00f42c7858e007a24fc4e3093d0bbe29282ee80bf149402f449b8ab6126a27ac55b09e913be2b087768017158400544898abe1222013c4ef004d12f627784bc89231574248448d8aca123226ec56509b912ce29784fe825b154c09644b18aa6150a24ac55309f90d862b78360811f15bc04744178ab2105a248c557082d0d86290836085df1424177412d896604b2246c4b10259023e24a808e80bf124402f44898912017a242c48d00bd009e24280268e1b1f0c386472180361c823d1c0370f450a4e0ff82928a0b0c9c28247c383ba1f0a3acc1fb0eb11de60f78778866f0c8419b42d385760b4a1fac32707e90e36192838c85af00ec16b42d580760b5205cc037017106e619781b88e3b07ec3ab433b86520cea060c03d0181059601f816487270cb41c94477858e1c721d6c2c707590fee19783fa85b30b0c16c43cd837e0f32073c0e708ed12761d183c088f3127411dc23b00bd002e23c800a8fe7062c0ce47f185960b8226fc4ef09bd136e2b784da836f02140db45558ade15520ebc1df03ae01ca3f7c181046d1fb622082368a0b0bbc1fa85050ac2152a3f5c0bf04451fa620d84688fcf0d941b184688fcb0c5c18c81a08fc700f401f82288f7319f43dc47e183fe11040c282368fbf16fc0a785d88fbb0c5418b84028fb711041e484668e1b1c343e147d984c6092c2f447d7850e11aa29ac5650a6a0ee23eac45b08920fb41e884028fa70b2c3e8c34906991c3621f828703b2117c06a82350472080c1e684668a9f019403182a6891f15bc386423b8a9e123a11ac23b083608d23e7c14f0c691f360f3877e8f970d941b382388f93013c07847c787ce100a3e2c42908b91f0e14382b48a7f15bc29f47c187ee0f7c20144bb841212ec0b747bf8efa12ec104434988220d241da47bd85160a2403947bb82a6051c30b429d853a0a7c039438586020dfa1c1c38505ea0e0a3dcc59100e50f361e681868f6f159c22447b5885211b422e44758abe11d4005444d87c611323d9c6ff084a19c23d8c2570d3d142e28582ee8f5f07e410847ad87461df43ca83b28f570db422847a98a560e7a3d3c375069d1e96206834e8f4702dc05a847c8f43053c3cfc1e704111da616587688e9b08242b4c415069d12ee3a684ba8a73076c0ea8072895711242b48538894b15742524487890e12aa245c48b00bd1e7621986ed0e0710cc38186ca8903120425d4721883600640488721044a070411144b98aba12e23c3c0a30f0d1c0e21987030df51e6e0f7826b02c61dfc39f81748f3305dc38dc2af0e3612e23cbc0bd0449141e28382ee8e6712ec2a984a68a2f1ccc28b47958e9612da3c5c13f04151da61d183b08e070b2c38184330d761b8c3b4841b041a082c04e813f07c611541b687890a36120429c878a8f270464063479181521e3e1bb87888f1b0ed420883508f170ed41d186fe8e0710cc21a84390d121aec37187690e06195a3c4c2cb06a91e1e0898785809603323c1c0a706a11c0e37186bb0492091c300863b0e060fa422a427982c209e410c44a98a5e12a23c0c71b09491dfe212816304311cae15882b705221caa3bec16302dd140e0b1817288ef024c1b380de88c307e4105445f83c2076403941b9810a06e4039412788ee140c17741238246018c093407780f201dc157440588c2101422f477b8816103c22e45198aba14623bcc42304f6086a149c29300e6035414a8238852705fc14947778a0a0bba149c293046d1dd6379825b0c651dce32c82470c410a6e14c829b00e51dc60c0823c8edf10e421f87008edb07fc14a822288ff127c177847f0a151d4614187508eb708e411e81010eb51dae21984508ed310d421b83028ecf094c11f86228ecb0a3c14880728ec70a0411147618e620d423afc2570bb91d7612982570c711d6e0de80728eb30554108475782aa082a3aac433089915a62a985688ea70a342334751850a01ca3a7c5390aa6146a0dbc1b7020201ca3a6c48109911d2e2b285348e930a1c11c474787ca113a256c56109591d1626384e6897f158425f46ab8d56007a3a1c5a90d9e01ca29bc55d0a6d19de33b8591003d1d062b685268e7f1c8c25a473d820e037a267c4cf0ade128239dc05f05de122c2b085048e7310cc227452d8a5e14b226cc48709b115b62b7856c8e6f07dc111453f8a7e0f0239ac57309a7157426944cd890e1332399c56509451cc624184ca8aab155420b472f809e0692396c4f70927017c23f84928e57047c039451d813a0832241c4830a391ca60d281a10262062a2b1c5650ac51c9e2b7853e8e4b1394391c56f099d1c8600f81650122089238fc00f0032056238ec13507591c6e2ae84e888fb002c02f84790ac2122a23dc00b08fa11ea38cc4c90e2f154c29c471586860d72276c48709d91c4e2b285168e230274108470f80160bbc23d855b0a0d1c36267821a898f1594263470b845e0682384c6790d0619fc383c2cb06990bfe17f801e8e0b058c1e0841304311c0e1bd837d0605) (ReplayFast.packedGroup 6 0x11433786eb0bba1a1c0f48655005a1a3434e402d8b721b7c01686f90d921bf42bd82cb00960e8c1da853d0a76121c259848305c60d543798395018a02cc39b82b705170a2c22f41e983d2203611f869c8d1b07dc1208243035e083431c85ff02ae055434647fd841a04bc017868d815a15822bdc13f035d07a62dc86df048e1f3c31c4147867e0dbc1a740458102011433f8667028e1ff43264199802615ea0a3c67f03321a841208630808b0204022868d0f52051c05381e90cf21a0c34282cb07461fee1da853d0a7613342418209082a1e0a0f4c1e90ff6132c26487170906029c40680e1048e18d2406c2470c551f3e15b82b3051614e21e3c693078d1a9e00986a6828f051c3e7480b806e00d4064480989621322403c38b0171201613a827709091a36040868d0d69200e1d183b2824f0cdc093850c8d57028c1bb86af0f0d1a3635581990d191d9e3a584fa833307dc0cc845508a206bc106840107ba0f8c21b802f056e0564349801c8e930f943a446af89461c4c3c446ab88aa114421a84370d5619f41f184c08d570f9412087488c8b11542e8c45107ba0f8c21b85228b97192c357459b82960eca107c1f702ee05d409f815d041e089404e80b3019115e605684fc8a47199400e801300361572285c2250382125e0978164871b02b42ad436b838205920d7c1f7041501162e381af008902ae16583b4811b0dbc1b9850a808b17142e385c303ee175c2e785db0bb20b2c1d1878b076a14cc29d856d0966120c296838d0ba215e42e58645086209b4210845d08b60fcc1f7804500930cd41998800808b0e2c16582e30092011411d8801092e0dcc3c4834d073e0d0408a80aa810302343b386eb0bba02042ee86eb0d0e025c05381ef0412132424086c90096140c37e412b835a1e8a070c2cb0f19025e0a786f881031a7432a802d02561c042dc86df056e0acc3b2829103b6020431c852301f203d405780ad0ac203840fd843d06d6082c09a841e805b027405185ff012e03e4016821282571a1c13d8431084607bc36e86b70b6e1bcc09584d109ae134c38984a90ae61ffc22e845b0df21bf436483f307de1e241b988008983004c355422d8b3608220bdc05f04761304257817b01a608b2400c38907161cea3ffc047022e03323b3c08d0ecd023e1a080b5011d1ff63508777848e18c2350c6cf0eee1a823a4c62f07c61d223fdc0a7048e1f3c104474980261d223fcc01b0a5d1fde1a0834e8feb1e7422847678b9a15ba35ac64b08aa11441ee83e3086e1abe00e801b00261562322c70308a115be349845508a210d421b83e3078f007400d80130ab5066622a845108360f1c15b819904150f1e228843708aa0fa41f086930eee00742b7438d8b9a17220d7c1af048e17020d7c5d30d69023604681af047e1a1a0d7c23f0ece19f4357408d8c8a1a1c32a808d048218e2046c08d048617fa046c7f504d607bc046812b8efe1bf2046c08d0de50366218845b045a06bc1e3805f0aa20fd2046c72309ca135c071826b0bba1bac08c82af038e07440e5808d0e0214b425486df0dba1adc2db86c900961e14065809d0142029407980f9071a013c0298129067615843e080d900350236269857309ae12a426a848109a213740f786dd0d6e16dc211843108ba116c1c5838900be08ec2a884af0d9202340258785045a032c05283c70f460fd40958502812f03cc106809703f61582322c7a90c891abe3bb86ae8feb014405780f88d6b1ddc35a47c383fa02b4106408d81a6023405a80c68f530f9422a477788a2115421a843707d2004a322c6450bde1ea43bb863e8f53090430f8777815e03e4016821108361142322c6450eee0bc4033806f05f2192c02a80f901ea02b407047778eee114422a8435086e0f8c355477788a2115421a843704820f8c3a4c01b003a1422396c79502ed1c86391877e8e2304fc38846bb8efe1cfc0b746b984f6108c0f787790c52086235ac45108aa10d421b83e90d67007400d855e8d5f114422a8435086e0fa4355c01d003619da353c01d0036150a352c2430bed1a862288455086a10dc1f4857b803a15ea322c6450c7217bc2e686248d1b173432d465f849a16f2322c5ef0a4518a60b086288a47148c12685ff0b9a17aa291c6730b9a1a1a1c6c0b70f4611ec19a8523073e0e741b7838c8c53057c3d1460d894a1ea20a0c15f028205ca16bc3230e5a0b5a2f7c5ef0bc609042f445ef8486096431145cd88aa100415b45b1829605da2d4c4230431169635686d10b5611f2271c2b909c611f22cfc1810fda00722cdc4c709a11666102820305f9165e0f581ed08f50a5606a8295046916560ff82970b0b10fc11b4581887e1d220eac1d503b61d4403980d5046903761b3844301ba15fe101823c81bb110c17e80dd040a08f206ec0dd05f915ee00d855682b706840ce83df003a004c0ad456f8036156a2b2c0150e41007e2d6801e8ac316e42b0455f8af6157a2aec58d0ab9156e2ca855a8ab316242ac45578b521aaa2a9c5b50aad150e2bf85528a5f16c42a145258b7614ba290c5810a4914262c2852089fb167c28443038b4a0c0a271c5a309f90cae01984e28587010416142b98b320ae216cc32b05b113fe2d284fe85af0c8c16b42d586460b5216bc2bd05ad0b5615e82d48607166c181401d803a0c0a009c0130605)) (q (ReplayFast.packedGroup 6 0xd8216bc2450d1900ee01d82d689830f9431a42d98cfa1302020c04105b101363718013009904de09b8164845b032c399816c843b079c053822d0439105e26c841691431d1c380489f897a05ba44ec18504790c761f0844e81131e04063404d8dc6007400d8524806313a41574029809a003c0188029031e065411c8089063a039406f489b850608f40988186912707dc1068225013a224a44cc28103fe0882437c38910dd225e0298728912b0db43c44893816603123f5c7bd0fd601ca3f4c7e9069922461be8454911f028c3c74335866a046c1cf470f81ae03da164c2c9059e1c3a446c5fb015e200a445c2b705620a3c23e482785ee209a444c03d007e089242ac1fd10a92176210827507e6116a421c4611051209e1808380900714bc05685fa8f2f10e42fa474185020ac2384c28f07f2119a13ec42304fa122c1c5845c8d4f0cbc19684648cf304643c2420184021e5a2fac1f9047107062fa86a6827b06f40e0813c8c1301bc03882a6868710f41a145918f4a112204fc14f03da027c1044569874a210a1e0c1ad03520f02226c37d089911f608f811d00e506e614682b3056219cc0dc421b8e461c4c2b4821a8287050c304415f82c2057c23e41438d0a164432c81630cf21a040a187090c7d050e33f85c70096200c0a185e9096e05cc09f88268e13171c33c867f11021a0a33dc1190ceb0dd41cd458f90d2122a1a4c45d0e820e6a0a1c1430d0e19fc1ba86830b8e163c33a867b0e261d2c3c4870910ba0294050833f06920f5443fc3d3028a1c3a3ecc0a1014a002a3b3c27104de136425e817302ea05440a281d10f46122c434821c8e5b0ec43b382de8b23171c34085910c7e1a0c34283a30cf2050c343867f059621fc1ba87890a361c5c2bd83b48ce703fc081872c89f3047c08e87bd09f1183630680cc8b23050c343867d0b2220a43ec82610ce6188c0ee87cf0562047c3de48818596220243fc09d014e207431f4853834a06741e5818a8fd3214c171472d8fd2088a27cc53905610536216814c877f0b7c1df872709f10536217873a82871a042e3867f028619cc40186090bd21a0c33c868505960e8c02588810c7e21fc0a688270c460f4409f81cd0e5a0eca43fc3e50cfe171c340814d0bd2200e30486830d5619e21dbc411076d19de0a788028a6b0e3c2324413882a102431441e982320aba0a1c5c7028618220a6c67d08aa113c1bd837d10fd050e0a186590cf219fc0f480a7029a18fa0f4c67d0a6a17a434182cb082618fc0d7867703d1173621a844e8a6b173434041438d02050c31f867f0cf214d42f485cd8d561a0a29ac14d104e04fc33b85cd08aa042c1e887850d06128c16585348cef04fc33e836d06f60df42608435089e0f443fd8682829b19f404e80a3041a17a420d81fd03f61144227867706f60df41ee80128287050c053867e828719e434086850cea19ec0a187a10d05050e0f38163084a012c44384c50996132439184a909021dfc3ff850302ea050c0a681ab0f45221e10e84cf019122161f1845491071d3c1a64881814e104a43fc43509811c963bf8725055d21f61b5873690f7012c43cc1770e66032a43bc257048a18fa414c24510511a36346823f0ca921d633982511082093c2f5838d0c4921ce391821889e710241a083c3001613cc16a47fb85961e243a783b8837706ec3fd47ef84061fba438c20501ae08e23fdc137030d1d8e01780b08ec307fc3b14413829e1fec20984110ec20822437c2d509ea141a3fdc14f0ff521b630d86f90de61aac364450b8a161cda435c0ff018121a60f881f30015219e0a587ac8f8f077c19c87c690cb1294295482984ae096c12e863f0c4617a4413815702aa19dc41481fd0419218e0fb820d035e0554424486183ba0ada42fc3d70b35217616583b108220d3242dc5e30f861422426c5fd015e213242cc5e7015e157242bc0af09f921560568210909f0dd4427844890a7125428d438d83ee06bc106802f02aa0e32428c28d0565213e2b3851906a921362fe80ad0aa5212e15982b703b61d92424c0af015a155a423c1b3035a05ba422c1ad0a0909e60f782789087141c1d3847a904f082c10981fd03f6209a3c6c74b0e260b440a8878c90830914125864087b30f642a3c2ef0a8d20fe19f834c907b0fc422d483b821a02dc06548398bf202b4057801e906f07f42ae4835857e0aec1a6482b874e20aa419c62d0b06189c39d43438686107a145c2b705160aca314c2190c52086a418c6df003a004c00d8560905f0e1c22e41998d9e0662359c437086a174c00986b2905b0f8c1e347f98dae0f8c00e80130ff109fe21a84370b9509f613f827d091520ae0a283b2905302b4413c0af0ced1ace2e98435086e1aca412c13f02dd208e05680af0abd20861b7839a903f00dc01a80ca903b07dc106481b86120c1c1aa42c7866e14b41ce42c5858a0b1c20f481986420c941ce48178efe036240ac2bf05760d42409c4a901990d8619f836f07120d82187c489091613c40058341069e0d4418782d288b30c9c1928458805b00b430d881188aa114421a843707c6011630880448ef31de42678792901f02bc1cac157042507a60fb8455035e114410683e507ba0f8c21b802f003a0562040c1f70482090c0d7820d0c06178401780ad0e3a1482022c013003a006c290402d8102) (ReplayFast.packedGroup 6 0x564097822105460adc2e9810b0096224c36784a30e961da20c4c43903110eae325824702860eac14082530d250eae0ff8439046d0c7e36d83ab0c5e0c7c0e682b10d250eae332818b0db601bc13486090756192c26c8676875710e40fc818988a2062411e419184d209cc0c8431f8cca219c31742958c220be41f284110db60f4414a42d9829e05ca14ac2950d7e1b4c214846d0d9e0dd415ec4ab0ed10a5617886e30d4e0b6436d82950496192a14ac6e305e21a9c16c841b065a0cbc2358269074608cc3328163084a07bc105813f076621cc2994233883606bc0ab8155041a159427f41d581ae13fa0ddc28d08d5064623586e2831710cc353418981ce083209cc2f900e20bec09c83e50e921fe40c48187037604c430883d10db61afc0c587690d9d062e0a5853d097a062c34988990cca140c02585d2831712f40a581cd0efa199412981af0c9504e617d82f107d61b7c36b8191032a04e436d83d1031619940ea86930c221b3c35185a1063e1afc3b4853d0ece174a0eac3d1032a075437184290dae184411985370ace1b3c14a844908da1b4a14ac3750da508ce33b84610c950756196832f0fad062e0c587410d25062e0d7815b84ae192a09cc07105f619f40c581390262056c105864a82b7092c36f40f586fa0dec00e404f8dce029c2ec4011802e0604027801101ea0a540cd40f58022005c0c0804f01ea07540ad40f5809e06041e7801101ea182c1f381a302aa095c302419b83ae056a07ac181002e066c07a857f0469066e0088181009e056e1f381a081eb00440c0804f01ea0f9c0d140f5802e06dc0e3826900220c141e7804f027e05540ad8427087e08cc07a80f106da02740cd82bd0c821a6c32d81e70f7d0af622384730756095c329863d0c9a194432b83d308420e8c0b1877d096a12dc393856d0e260f0c22e8789057915fe06a81d68023005c00885990302013c00e857f01aa1dc400b80110b320f7c00e421f8232012c38d4217843e102c10b459f8fca0dfa2b5c0a706ea11242b58567099a14643a643cf809e060400b80110b320f3c0d181a1027e05540e381d503ae056c14a84390ede19bc32a861b0d3a1bf4139859e8f5b2204347478d91021b2a2cfc77d0e7e1f321e7c7730821013e00b80110b32014c027859e87570eac12b86510c7a18143d686528757186c33786f90f5a1bf20adc203030208dc11e8105009e005c008859903ae056a09ec13d055d066e32782570d2d04f608c875f0b85013e0c08017002216641018053009e00743a8829b075615fc220810505260a9409e81c503360f3a3b9c3e907c200720adc1a107ce056a26cc1e709b21dfa3b8c1d7034119162198317889e0c5c22845a984f616a22e8c1f90419166606d84430b321dc21a7c0a7069d1646052878c8b0b02843fb40e5850e161202ac213041607ec42c400f8b1a199402a811f0c8a1d4432c80e50b2219bc3e1824f001e18842ae83850ead039631e866500aa047c2c686450ea2196407288370ba21dca41bc4550ee7092c337470b887e1c22322c0550b1a199408e845f05610156430805503c20ada2c8c0e50c8910ee1f1852286370dd41aa40558b1a199402a86590ea20aca02ac2b70cca163421d862101ca117c159810501ea00ac02a831b1122093c337443b81ca03cc2c6866508761d4406a845f056910ee21d80e501f20c6c448866f0c42093c32c443b81ca03e42c6866500aa10ec22f82b50ea2003a21dc0e501e6035400740e581ca18f4451820d03f2003c1c2c1fb106d045e08b804701950cee15b82b303c21d92072c33b115e03944518385056a22b42c8858d0cca1d4402780f10e160d9c18b8522870b0774456433b915e111c17bc2f707090396457858d0cca11f408e845f0cd210ec2e2810b06da199c05380e507a20c54251833a8b23092c32c433b814e19843c28606862b1c4c2b1859081cb1634332847d023a117c07280ed023e0c543b9833b08051dce0e281bf034208d43b943158b1a199423e811d08be22bc18a8403037e1f94456443b88da19c414783f90e121f9c21d87dd0a4522b6130862091571c4c3a648a39156188404e836d115a02bc056855d114619bc0fd8667041619ac09f83d70ff61982457c8a30cdd22b6456863c8aff11042bf48ad9156188445688a386f60df445185cd0a4522b6130866e91470c5c45148ab83ba03ac15b48a98886036c11c47ed87961fb2007c8a90cde004400780e30cb2093c12586210c7a055c42c8212915322a41f183dd0a46229e21b88a691531154448837b0a4610d445248a786f61142452c451089e1134451c37b10eb0f7429144458df609cc33542ff858a0bfc17e844490df05540ab8560906321b42ff481584d209ac234843f0285202606584cf043d1c6e38d81748ecf058c212804b0ece19ea26cc4d90a791c461d1842502c61e8440483c28cf7058c212804b09b212f43bf821f0a0605d40f8815103a2072c3d144f38a3e14f41a88711076910461f383df10610afe15f8410857b0af433d408f8142023a16cc43f087610f416c430f902a0c3a208c41109e50b2615d82c880930c94024415f8072057a209c2bf08251c16212870489c70cac2714801864a200233dc32510dd167e101859e8ce711cc33d429f853e19ca047c1f3011d159600785648d1b20a443a4361885e))) (q (q (ReplayFast.packedGroup 6 0x49e1858126901b0dec12f85ea8fef090c0a14105820a037a3f5c43908a20c5c227837b07ba06623ebc61f0e8e09fe13f86b48f771134228844f06f60f742e5477188721c16228844f06f6163e1ee87488a8f081406b889d0035130e0de87ba893b058c24e41d382c60a5202fc05f0986074a1f9c27307461dfc38283f30efa10bc0e8858e885f05443b8440d82ae08421ccc07b073d049e2a383da821f1174202840d085a10bc1f98127021e0e6237fc7470dfd15760ab855c8fa3174441447cf88721d1a3dfc42d0a091ef610282a28f770404152427f86fa09fa1ccc11b092605340468399060e0d323d9c7510c651e3609f83b48ee7114418b844f06f60f74022477185a20ed2392c635059618aa351c0d710e2106404d465984e609b432c42a3868a1a8a0f2c163055e1c9427481e5097220941084191807a00fc034806b032201c415147658746217a3afc38910411d7619e840d105e0d723adc47108b621741f788008eaf0e8c165888307691d463a383e5086a10dc22a837d0afd1cc621c844f08a20c5c1ee837b0afd1cae0eb81a486d707fc038836b04451a4e1ee86928e3710e422747158e8e178a386c37d0099049e1578139073a0744093470784860a8431f46ff8dfe187c12c85e48dff094c12a85e28dc7055c00f46df890a20140e582ae8db71d7432a825b0c3d1b5e30282570c351b4e165874b0e261f443c446cf821e0e6a1d5c87707561952351c0d70135192e32584688cfb004c00e86a287230e44235464b872201ca09bc43f10e103d607a81370cfa0ca43254535887a14d2351c01b0abd03d607a86a28d7f004c00d801d0a5d1a9e1ba87b68d4704dc33ec5c5084a176a1a9c409080e0ec43a7835281eb04dc2e4867d026e03d234fc4090e0d087e10f87b28d270dec026468d880e02aa33ec1370cc919de12a8253065f114418b844f0c020cbc31d40f584aa094c11f85bd0b82171c008843903fe114418b844f06f60f8407a46658ebe1722325c5df0bd310842ed43ab840e0eaa150c2a104aa08fc2f4462f8d2a095c375461186f60df42914609852e07fc11445d381e603dc07f807f024915fe00d8013003a007a27cc3310805136619b83988983006c00e80130aa50ece05980ca869f007427e432d80760b8214ec3dd1059089e14e846908ce0e441fc80728383186c36481bb8df222043754191807a089a09bc1bb032207041968137065216641258143087e0a1c23383ff05610ca61468851056202140dc841b111208840da84f883730a343a9846903720d6c113c03f044d04de1a78329076607fc14b85950442119c0df8136865b16ec34f87010dfe0cb413184250c0219c4178c4d9098106ee0c881c105e206443ce845106da113c2e9860907fa1eec3a981bb0afd0bc6178834e8383174c154825704a60ecc30486eb0382186a304c44f08a20ff41ee874906c611922e9c1910c3a1bec3c686ec8b530e3c38a45a1884a19a22ccc6fd084a19ba2bfc667084a1ba229cc4250cd503d600d830300260b12033c06701e9004603380108337019c0cd453380ce1dca27fc06711150cee033833a879f019c1e744f980ce1faa26cc06709f111f6033847c8983019c3e744b580ce212a145c0670515004e03380128037019c00d44b380ce14e200ec067003912ae03387bc836f019c0db429d80ce0a7214dc0670535117e03387648823019c38641d780ce075a205c06708bd0fae033872a877b019c3ad429380ce0a4a1ddc0670ea101ce03380728767081c219843f0757050c11f88410d390e5e37e82570d350d3e32d84250d350cbe1bd83e100990cb631d82610e010ca60a1868d10190c263d8870085f7019c3e5801b00260c0c16242f18d3e10cc3228451089e0bc41e383e1079618942ca82f9848e050a178c7e706f60a5c150c5eb0492050a119c0a70f25087e21184210cd9078e22783e50c41064621081910c31075622783e50c05003e00785e68377102c05381bb08120d3a0e0c1c10df1064621081908383053c204840b014e220410486c90d86132c24187a683771cc410441918dd21bdc44086c683171e541da417188421bc20b4c1690195056e260844e82730e6c184839c818b10e4228407183fe0892037c89b0471019e369832f065204e403386930c221b5c20181dd0c5e052c36d83a30d7e071c2e9804b0d9e0b2c44083b50c9614cc29e853b0ada121c25e84b3090605c4170815d02c60ef41dd8665037607dc40e88990dc60884112809d0cfa09a405987890862116c1cb80c480cf0aa430880670dbe01bc33282330c96174c36b86bf11021b3a037c6d30c220cbc194813900ce1b7c36d816303221afc20181c703161b8c238821f0ba5019e0ad82a9027201c40338329065e100c0f182570c960cbc194813908060aa417c807100de0bec17882a1054a20a412e884303aa0702150c07100de0cb4197846b0d4e10fc150415b82b607dc154813905f201c403382fb06520bc4197840303c6097410683ab038108ce09c807100ce0ca4197840303c608cc2274191865a0cbc0c843ab815a02bc3ab84fe863f058c10b41d5831e05540ab81d504690a560f785a883770cb419781ba831306bc3b1881c82731b5c308813907a201bc17d82f1052a18bc1f584010db61afc0c5831f075607dc0c481f700e201bc0d7820d005e) (ReplayFast.packedGroup 6 0x6cc12182af08620d241c58389064a085404081cb0dbe08ec24d84af00f210dc21a8749026a02e43c984a1094615b4389835510360aec10082cd01b104d640e81af005e022c1a080b1026a0554401884d0eae13f209ac15900ce115206cc49b07160e24192843108e202e4069847b0f2607d425084a309b615b438980d910361d6a03cc1af103a07dc03c812f026a08941ac841e80f300bc3a381588013050c2388119048610c41a4838b07120c9404e80a50142002429385290e46136c2b6871300f2116a004c11908e20e7c04e881d014202940a181b3055e071c121843106920e2c1928161086e10d43a4815b0012017c2f08603008a069c44b400983de02840528471023210c41a4838b07120c940e5823b095e034c0ea800905da20d40bd84df0a3d07560f7838b064a10c423886b909a2134c26e874b0ae603643ad8305060e0c2c1dc86be82c30754133847102320abc0f1824307160e2419281cb0dbe08ec24584af01a60582133c7470c4d058627a81ef07160c94218847102c2057c23d84d109aa134c26e84b10ae603643ad83a906660b541e141b388620d241c58389064a139427384e909d61c8c26d856d0e261294296845b103e00dc04e80a3014a028403cc81d00f210dc21a88350e92056c35c85e1112201120adc5e70c22115203cc43103c607bc14a81b30916058400482ed02f5009e08c847105420a7401c815b004e01f403c860c82db2194066415b88721d1c2c1403988e20e2c36783490a521c4c3d2402785420a7421c822b0072046423880270a4e14c429487230ada121c38980cd106a0d543d2802308b606b40b64027823211c440c839f03aa111c0e584930476122c28984e104ce056c355833705ce206c183830d0a2a147c013872302c100e6150881d035e00bc14e847105a2149c294856d0e2620943d2845b007206b402f42d1903a06bc0178439023211c440c81d5007308ac22381cb0476138413380e301620064048836a806f0e7c3af84e509ce13a42b68713094a08ca01ac037006a00e440442c7823211c41c586cf016e0d24293840f091d0a860fc811908e20abc27284e709d213ac2b68713094a14b4367839f054201ec28e80cc85430e7c3af81f90a3a08ca0b6c82502d908ce40f8825019a0d5440d82bb04650a760fc851c82db122c0b0c1e304fe0752061c16102da030c10b427f90d218a2119c2dd04010826183830b076d080619b850f0a1a13bc244842d107907b60e685b083cb03f40f2860483d706fc1fd41e5821e03f432781e50bca1944355864683cb03f40efc27f0f7506c6048887d0401045610080b0821f03f42e185bf0bae05dc2de810f013a0ddc2ec85cf0ff60f440d5410f8bae176c0bb85bd022a20742e2810f08e207942e083e503571c6c3fb417788a605be359814d86fa2212087c26904e609b42e285c703fe10e43cb844f08a20c5c1b387ed0cf903f60878695029a03f4305814f0d3103f630585c9014e1a5c34e837505a614a425b84a3085211b42b585930d161a443ff817701fa1a6444083d307aa077c0d581b102dd077e24988010a26136207ec46d071603f433a4177814e0dd416984a30ffe15c4214846d0ad609842c9868b0d22116c22e838907161eb41e280a705a612dc1ec831106260d5428f84cd0412009c2cb88470909009e0218026829b043c0a68439086e10d4150829d11220f1a0a6c4510e8e113c312880d0539043e23a80078c5e11d40038820813f09742fc40978526077c397400788ea1994103810f05561b5c12b8097014e001c3ff8047011b129c2408176800f095c139827504ee046436e85b70d6e029c402849b011a08243a28006811b16dc35b82d10df1001e2498119014e082426284cb0952120c29682330cf203340218007013e0dcc046814d074a0c3c05c410f88ea199410386d704ae11c40538207021e072c09e84e9094a19e4364413987e2141a087c207014e11c40f6825703d60e2c04b8471014e043c27284e70ada131c3bd8208821f095c36e85b70d6e046423880a70df206ec1638209098a132c2b684830a5a11742028147021e04e43df42c7881e0b443bd83490a2215d41b982c683d7095c04b8207014e11c40f682570dba1adc08c81eb03ce1e7c26284cb0e4612a43148415808603320f6c1d10ffe1e0409e41eb84ae1b742db86b7023211c4053848503da139c27484eb098e1c4c16984a50a5a08241b98233019a0b440f541ed84ae16dc36e8493090a1adc08c8471014e081c09e86f905a2082426284cb0ada12a42968233013e0dcc04681ed029a0e94187c3410aa9001e187800701710b4605384150b2e010c16880cd0a2e1e0a24fc45108f30c5c23c44998f6617e223cc7cb070111d611f814308720954129871504a608fc3b8814288a71134228844f06f60f7433e439d86fa0fa422942d3898e22aa0f6c1ed08b602e40d6847883db10b4046849f017107ae20a81eb03da1e0c011800b08ea126427882d305ba201c1ce409f814e046423886cf0dbe126c04f851f0b0a1d3405c84cb095208ca04fc4cd090e027c05c8232905f027409f87ae905b159c1dbc5370a320edc1a646cf87161b3a08dc11b055e01f41cf4825864e0c94202482184ae1bca383c0f101e6014c0c980dd06fd041611b810504791bfe2f2870708721bfa0f2c1cd03c9)) (q (ReplayFast.packedGroup 6 0x111c32480010c8e012c19a8333027204f40e58167101219440a881450f45001643b84470db609742f280110c92190c2c386470096194400280b306d500160a2815102320dd423880cb000a129405084e90a5611ec08d86de80730aa407e80030002170c302826d0c7e09cc31e81ff04d2088c059822102ba09dc13a86490c86161c23882ab0ca2051400287d90916045c02384a7090205d2002c375000900de238803102d600e40f440058f26128c3898315075e0d52001c001027e210a000c45705520024000861b08ae0aa4004800101fa00dc0018143048617fc2dc82410c7200143e181fb101e1582002c20b041a1f0c017815505fd000e22b82a9001203f401b80010bba11c400181190dba1adc2db81f900f60ddc1b783730bfe00143e1820b041a00bc04e856100620f3c31c81cd03d2022409c80b300e219ba03dc457055203f400480370002177408c86c903f21be410686d3013a128c3c2400384d209b413986870cde07e411080050bfe0ddc001400583f21ff4105400384da1a1c0fc826904e619bc11180b302321b2402580cb09461b4c37c400188ae0aa405f845705520004136814304ee09cc134837501fa002401b8471023200141cf800300fa01ec19a808d017202f612d862a811b07e4106809d011a0332001c25b04da050c13982690006180c05cc1f904160834303802f02aa088c05e852080070464136814303f209cc13480030c42088c11080b302ba18ac02582ab0459000e136814303f2082c10681550006097403b400384da050c0fc820b02aa0834017811908e2206413b827504d2000c11180910656043c297400583f20dd421484710a4e14c4294856d090e1c4c2b18459106a1614224825b04ba1f44105809d005e051c3c9835502c202e418883d308fd000e13986630cba162c08c827704ea11c422b810f0889000622b82a9017e09741ba842908ae0aa407e8009006e11c408c825b06920914192838b028607e43e8820b013a00bc0b0817b00be00c400080390a6207a424381cb10160342000c47106ea04641cf825d04b610a43e8817b005e02741a4838907160c9401880dd03d2072c0878001000600142c1857d02aa1f0c271417b8c4e055403b41618bf618d4008880281b3046423885270a621c8c2b684ed090e07a40ad80d8827313942748139094a056a06cc47103a2072c06c415b814a105209cc56d0e4618a406c840f03e607c422d847b0271037627484a509ce1c4c272856d023211c40188232817f002407e80370bba09742de825b10521f440b085c080af03742cf4037806e170c136814304e618f40ff82690442057411180b30c0a04641558647009608b201bc3ab0c0a02fc02b80370c79015e2e181190caa0dd423880bf073e0cc4214834904b6187c1c586490c86161c2c4865102f6056c02b81d682f70dd4238813d0236072c08740bf8b8619541ba8429048a11c408c83490716097432486430b0e149c298856d09da116c09e81ad03a203443284057817e1db201bc6550852170c238837502320d241c5838904b619243218587073e05ec27284e709d21c8c393856d0e96158c25c845b08920f1418582ef07b215441f9884507ea015c061803682f7170c08c865506ea11c42148349071619243218587027a046c0e5810f0ca105b6057856082c30044411415b88521394273856d0ac61f52068c3750852122c256810f0a4e14a438985630b0a112406883d507a60d8439d410f8926144c1ba84290ebe0e7c087873b066e0f4c0acc2cb105a1122087c3d504121eda004c00902b2043a03cc14303ee10e43cb8079046d05660ac82590c6505663a3843904861a0209ac7e506321f740df8728821f00242fc84990e620904340408981120aba004c10f03ca002409a826904e609b40a18259087207e43cb8237010201e640e809300f104d612c81350482050a040c081086e10d421d815a826b11c421c85d1013a034c0188119087211c40e682af0f5600e6275852d023211c401c803681b32094314827f081e09f2069c7730bc1020645285e680130794004826904e609b40a1843903f21e5c11b8081012601e40f1408183f210e440e82110c4206542274079835e06440178131058900c608c87ff03a2129401840778bda02b405782b880bf17843018011015a010e0578520801303f408781e50012009e1b6802388a210dc21a874908a9002608c84710012008c013807702da046a013c4e909d6129429683990199008e23881190146008c02381d10f31008e2f086030e8e0f9422a8437086a0df40224009804e050c08c82430012160c01a857d0b16207438e87c3015e0caa004c027028611c408c81b304860abc218834907160c9400480430a4e14c429487230ada121c389845b019a031c1aa81ad00460aec242849b00f2017c35c81e3086e10d43a4815a80f308542c280b880870464238839f004e00240a181b3055e10c41a4838b064a01e4021860700be06b40d4845b0e6a0a52021c471023206cc12182af08620d241c58389064a111c0e584930476144c2a484af010210dc21a874902b607bc3bc80b501a6010c238811908620d240ea82e705da1ac419b83db0ff502061c5832508e2046415781cb047612bc121838903c607bc3bc80b501a60584021c043019a128439184db0ada205a03cc4710232) (ReplayFast.packedGroup 6 0x179a03dc5e10c3a04dc004c00900f502f607783b4800f1104003407780ee03bc1da887f076102e6220889c811702b406e4051801a01440ab872a80f3097403c4089803602c2040c4350d7d01e612a865480ef0dc441f4049803206c2003c3cb0479000600386130002108430c40078092001c08b80770286090c11f808880ef022c21c87470172000407a86510c9e077c35585e4809301240038117017a01e40a1807708e21b940b8800080ef02f403b82410c621ea43a38365086a06641be86a480ef012c00082430842108c3788119010201dc38e884d103902f6360800108421b1a03cc4390e8e02e4000842100f211c437840b98fd618c412c85f680f3012c21c87470842108c378811900ee078c12c808080ef01dc03c408b8c8e1b0407a8000811309043eb85e480f302241574077839a18da024c00704da050c03b827304d20aa402484390c7a07fc0ef84790d6901de13980790171012607a80fc800f0aa402480f5000d012608b8049080e102403b864d0b0e190c32486510caa191c302864f08de012c165837502321a7c3f4851f0a36146419984870e2e14ac33c815b0d1a0ec43af80a110fd01de21180770dd6199c12d81510c6101de21086fd0846102408b80770cd6181c330866905960dd412d86ab069a091431085e70a36050c38b80110d1a04fc01c40778116096c12e80768117022c05e825d1052210c3e885f10022055c2bc40bd859602f428d87170af61a3205ec40906a202ee04e881c811702f412d863306ea1a7c421851b027e1c5c3464049822e000432686c10dd61b9c30986e504b618c40a8866704ba17dc024808b027e091409e867e81171b9402586eb04b618c4139825d0bee046435486cd0552091433f81f9002221243d781570aae0054045806701ae1ef41b68707016602ec163812510f2202406580750396129c01d815f092a0b3c17040fb8426082c0fd8848809309cc08c80010d8210a4237804b0d521b342d3876702c6010428085450aee202403187b510ba02cc05a83ef071203ec024812d05c607c416441518dd6218c0a3c25d0bed04f63d78011109104e61f18874825b0e8c20b877e824f09142e3411b84ba16f208bc5d50bd2000203cc457055209a41368078821f004c00e82c480530bd40144063884a1272014c0630051015e102805681f710243ae40f18642049a077c2c10ad1000e0fb800281bb081435140d981ea0872068c2a90755031e0fb838481871d3c3b440bf8036004c1a740b984d2196421c81f90f2e08dc228844f062e0d9c1e58522813f073443383d1089d02361d181cd0296062c3be405589a2135c3a584a9076a20bc06440538e1e014c02a4089811213a203ec5ff015a01f2044c4a50972083a03dc05f0f5d01de31a81af103a055c0aa880280e3012c0ba40558a8e110400d40398bce215442c87ae806b0e8c2cd40098c06055c0aa85208003000430a8001001200d40a586ee806b000431980350de61d441f281ab0bf100d600082a901fa193c004813f013e038c01a88390f5e20a201ac001013e18cc00888288013115c154800100121bcc41482a908ae000400486f304b6115c15480fd0002193c0fc85d7006a0024379809f01c611bc2d68633002220e440e82110cd2055c00f80d70e0e042c02b806706da00e402a406781ae174c387809b00a610641a3854680ab0154044405781660a8a02ac0c70086086c2504039800216b422b82a900121bcc04f863301fa193c0718011107207e41088157003e035c383810b0552115c00085d7014a00d400486f3013e18cc00880fd0c9e07e407188390422055c00f808b0dde2074334842908de1ab42d5805500720abc27284e709d21c8c2b6856309721f1422d844901861df41e983d507ea14142a6854b06be11ec43483a7092100e63198011003e035c045866904561bcc15485d70d5a16ac2d686d1038e072c0e880670ac611241e9803901f60a9403281bd024a015c07940398b561b442458039097e05f2033c4d1008609fc05b848a80ab0aa422b80010bae029401a80090de6027c00880fd0c9e07e407188390422055c00f80d70dde2074334842908de1ab42d585ad0da21a8c11a80b3032605fc07880ff00e601d402a82af09ca139c27487230ada158c25c827f063e116c22480c30a960f4c1fa405580861c4c3a587d30d85010e26884a302d2085a01cc6ad0b561b44245815f0b4a09fc43483a7025a135201ac2a901fa0004327826d0d0207e4139866904d2000e0d78737103a08840178091025e007a000c001055203f40018655006a00de0ef85e4806b0aa407186fe805b1d1c30f400581de0dec03385330306068a000c001027e00b4105821303fa07ec0218005028600b412185e0805b0014038807b0286090c08c80390006000409f84710416084c20d841d03fa07ec04e805500ee1de401a80d9016601f401680af05860d741c387ab073500b608c8471006a036440c809d0062000c00082a9024602c4016802106da1ae401b881309ad01f60b685fe80f715ec0004071800a050c000813f0416084c0fd8823048616f2002c005000100e6000826d028600160fc878a8007000c15480fd0c0a000c15480fd06ea10a423885c3023200e41a4838b0002001431e847106ea0aa407e80030b860464321858701b20e7c21483490712)))) (q (q (q (ReplayFast.packedGroup 6 0xe4381844d08a21a4c22740398012000407181f90b760144154870104b618ec30e8011011e1494056885501ae019c40e813f01721bd4383836d0ce21bec08c80ed00721064221809b009a03fc059863b0b76066c118807b0d961b4c021403981ae21c4261823c806302bc42d402d86e60dbc1a580bc805303dc03f80f2801300040048703006200b4014825504a61c52016c03100020024381802c805300c400080090e0600a400080090e0607e40678031053207e4228864507020c041b38343047a04ec3a3818680630024000870308a20dec2278031028609042c7403180120004381801380b6004a016c7470bdd00a62f282590059002e102801101ae0d1405c80dc8013002400580ef0ca9002e00480d1087e01e436d82570b121794008800b03fe0a5c2ca82930fc222a443885cb0ab20ce41f38029012d002e00482570c8619242c3863d0c9e11cc36b86470ca2194c018804b05961d9c05080a50a02147c29e82e3066601da004c00905ae01640a140098012186c05a800b03f219bc2db861b0d6e1b7436486fd00960b2c1d18767011a140429e854509e60b8c3b48063067e0f140784009848a050c02c8245028607e421f825b04ba02d4154800900be0154334858d007219842f3811906ea04fc0ab815500961b4c16284a3015a0ecc3de405583f2097402a85f900ae17c202ac1f904ba01441548011011e015402b84fd015a035202bc47306ea0464028804b00620b2c04e8211027e1b4c3cc84a3096e13ec0e881cb1076140c196405580221b0c3788839003e012c16583a302c6015c02a821680bf096c02887750c42189c31587250c5a18dc23980310cf60e8c04e853d0f1a0842004c1f90bc2180c004805f00220356033834505ee037205ac6f90552097412d8245028610fc0fc85fb0c6a023c008852f02c2215403382f708ee0d1420f403186ea046402880310f0a128425184a50e461c4c29587a706aa20641668412813f01041ae405b852e03f200ec6ef0d86220430a401b87ba1fe2009c8a501aa1dac227837b07ba011400987f9003600743a4809f0aa5002e34386f302321b24025866f03de1adc36e85b700a21bf42cc81630efe20243cd84d509ae02dc05a81d103961204254848b0df2140c0ad81450015016621f829700b10146000826900b601443808703022e043c32b8253047e114418b844f0c761a243f783e103fe0bea087c05b00020144380870304d2043c34481258482090c19741178002016c338826b0d120144380870304d2043c33b8656821f07e43cb849f01b60c5c22787ed009903f60ff80ce80b7000413480fd0e06016c129823f08a2113c0a187e70fb61d2207ec05100b6081c077c6c903761b5a06ec3ad083d03561f1837d0ea9033e23384510fce0c5c22783c90606037202dc05b019e035413480010e0611a4077846681ab09a413580d481bb006c08740d580021c0c02c80010e06037202dc0cf04d6014432a866f04d207dc02d40cf81aa0144067826900b211a4233865501df0e3c1fb80fc81ab09a402880cf028603bc2348467071e0fdc09281f901aa0274051813d062e045a09ec1f908ce0fdc1fc84690bfe0d5c09b841f046e084409d886f030d049632a80fd8c8a172a06ac46707ee0fb4234838f03f2035408c80fd0c8a045e228801d05f503f636485990dfa186c1ab878502c6107c25083a10a7d03be33780dd88d2119c3b58317071e0fdc308838081ab1bcc2348467062e0e3c1fb857e819f10cc21f868680a3000406780510cae0aa43d840cf80a2111c067843f01a1033e12b80510b12033c134846908ce089c1c783f70b96091419c805104d2033c2c48447028607fc12e86db0b2a08e42f2801107ce025c06b80290ab1033e02880d504d6033a06ac05104d2050c12b843f0c9e033c223825708d2119c1c383ed0ce6194c29387270ca2018c36b40cf84ae18f202ec7650296227c29e405b84421cdc1ad846b0386059409781ae80a3014441440598e6e0d6c234405184d2014402c825d0be5016600086e1087e168c17582e905ca017402d805903f221c412d88330fde023c162408b86d21cf2028c1f904d2000415582ad04ba096c028843f0c761804008808f0a4a2154045813f00f702cc21f807b10f61b2a047c0af0819014612d825d03f209a40008239046e023c31d86010fde0614454887101aa1494028804c811f07e4134823904b6097404785e3019e179c06e881d02ae024c05840cf811e097412d85e303f209a411c80cf0126026411b81850f5e037e23b841e819f07e41348239019e037c1b48814819f041c40a408f84ba09a404780cf03f21fbc43880ef01ba20742ae405187ce0142077c0af10b21f8c16240cf84d2023c3f7887101fa096c12e80cf0f5e04fc0ab852f06ea20541c386730a521b4c27e40cf800201ec1ba80af013a058427e86af0cf1023e0fc8269046e096c0478621019e04c40d740cf90e21424057881c811f07e4134823901aa033c11b80fd04b60974156800104de09c408b80ef0b06005c094813b00e601d424586270b061f640fc807b083e0cf43d385150a3e023c243815b0015045e0fc8237037e119a07ec001022e09a412d825d01f9045e21f86f481fb18cc3f781f90bf216b441c8871081a0b12001c0030cd103be1e6846681bb06bc01cc0390022) (ReplayFast.packedGroup 6 0x36c01040338066011a016c033005902b60198766814700cc242409780661e8a046c1ef04f6058c35d40778e7e00fa037c81d0aca0622002c04d00ca02bc05680090abe055400085df00de1774219800508a101be0048011024d01962e080090c4900ce36680650dba0c8c19086d50d7a0b2c16f84fb00061c4c1ba869f006600ea034c3fd0a69019601d86bd06460c8436a86cd07460b2c019872d08420f4402ec79d089d015e212812c803f0a1c00f404980d21c2c0674033864e0c8c19083a305960efa00ec00d023a033c05c82830561000e37285d70006007432740298e12025a010c029006603ca00fc70b011a033c03440038bae1bbc37280090d2e0084319871d00ba000c230820b0426028c015886103ba019442940038dca002434b8003004218cc0ab80a3041a1c7400f809300ba115c43081dd00ca0ac40808017010e0124153805700de1f1c201857f032a110c11e405d8e3a038c3e186e3016d008637280090d2e0084132824f0bf202540a1400380421b9400486970dea037430a803b0b561ab4368807b0286000c134828d0cd216840f7812d0efe0d0426887130e96164436182cb0ed20f5403b40038042000c1588163038e01740ee863280f71184143807b087e036206ec4270856050c230828700f6036615884670262063c1e640a383f607f400f40218bae008434b80090dc901461e8813f089e106c10540218de6037432785d70d861b9406c836d00a217e435686d10c2a03a4072820b08c206bc20d81fd028619a422780b107a20084377804b01460b2c1aa83530a2a147c28d8723090e1c5c13c882b01c103962eb86c30de61854074805101b200bc05880e50e3d03a602586e501ba193c40e82130cd204fc37780550075036606c86f281cf082c38f818880a31bcc06c86f306fa0dec028857e81cb209c1f281dd0e72113c21b83810fca07ac3ee40e1819a032408887a28183030408480ff05690376372801d0bad036622a8451086e10d41f1857e816f084c10581fb10710216140874100db0acc0da80ff010a005a023c1630746079c07a80a701b21e7c38884bb016e131426482d50e4e120427b83c105b2011c2494019803206040088104801b003403640d7801a0bc204ac00d0129026e006809a812f003404b40d5801a13fa068c00d0675033e006847c818f003425a40bd801a0a2a05cc00d096502d600682fc8167003417940a5801a06da039c00d053501ae006845e80d300342084061801a075a02fc00d081500f600683ea806700341de4017801a01ca00ac0090aad003600b800d002a157c0068017002a148400b8015001a018403580690e8600242ad803d003e168c019852f09fa220435585590a8600ec02f813f02961184109850910c207740748852812307e42c0403f8096140a01ec091014a1624059858d007e005c006803d002a091c12485090a86089420d839d08a20c741bd8302816716e404880a504961622052c58d001a031c44440918b1a01ac0348061007e005c006803d002a1ee40ff86090b7608a414080010ab5023621f846708d202341e68237046a0814045408d8032080c045823880df07141fd406d856e0acc0ed83ba807700ec329806d0d0a01bc12485fc80df023437e814d00de0244228408d8076194c036824b0d0901b6046869b0b6a01b404ac09b023e11f41dd809481370acc15b81e1077501b62fe803b0ca6098c12f806d0df90246227837b0121025e22f864a811b0aa401d8653072e08fc129868500db1f3c31b406580ca01b4090407b83f2039201dc6f70de201ec31b85db011a19b436c85b30c321b1c0a5804b0dd200b425184b709f620ec2d881730fe2073c0d4803a80f71ba403d85db01461bc408986c7111e147c24387850c3101be21b84350981001e0fc85d108c20a14073800700dd01ee03d85fc812b0764158409187ba1302046c6e9011a1a6c00485da811b07dc105820d005e025407180b10122023204ac1f7041a082c2da85fd109a00e4255811f051501ee3e1871d109a0e542a94067812221aa02ac3a30596062c281404d8d1e1a6c30585930d221a6403d85c90d2a1a5c02a865b00be019c026405580aa2072046c1f70a1501ee03d869880cf1a3c033808d0c820e342f586ab0d310236440869880cf1a3c32d80550b261a4434c869b1102190402f813f0425017e0258503096e00b62c8874b0e261b4c07080a10059015634786990d2a0b2c02a869700be027403d869b00920e8c058838d009a019c1da869d0a76120c44a856e80f7172434a86411102182a02ac69500f6190430585c90cb61a5c02f809d0d5617ac056855b011a1e241b6837500a90236094804b0d221a2c34d81630746145428f851b0e4e121c25e871700c61ffc0648175085e04aa03dc09d0cb6182c34d80798f42132438b8481029e0e8c388850305b60ed202fc69700be1a52033c62506ea1a64026868f07ae1fea02fc69900be190430587ad0b91017e05785eb0d32172430586ab0d1d016e1eb815880b3000437680090bbd015e0498095017101562b7869c80a30f742e6404d8d3218940a5860a807304bc09982208013000400480390cae094c31d82a906121c0c3a340398002002401c8689048a1c0438181248073002400080390c02096431d825d0ede2282021c0af015a149201cc0010012)) (q (ReplayFast.packedGroup 6 0x2640528088803b04040218034802b1f0c42b400580020034001801d00f6187430086ab0d9500060268001000a1e740634005801a002400580050b7a09742ee400b8426026410681fd01ae14842af852f0aae000c00585430d5613f2005c00b002a00b41098085015a02cc08e80f8810b002c06b820d03fa084c04c82c3016a107440e82b701aa030408e839306b9005606d820c801700340268085001209140a1811b00b2035c0fc843f011e002c00a40858012177404280c681b7106c0634015802a157a03ec5dd10da01f2041c43501b500860418020805b00b4010401980320082029c053004101ce0398020802f005c010401d803a008200fc18d003d02460c6809081bb1c740104007831a001a06dc31d004103660c6871e81af1d6401040d18f9e0082005c00b0041023e0478020818f1d1c01040c3818e008205cc861004102ce05c8020815f1f0401040ad832e0082055c729004102961f3802081370f94010409982ae0082031c0630d0501be0378093089e11443a3817708020ff404b82b1056e040400385350069025e22883170701024e0b785bd0126008421c824d0b8d024e21c86b3086a020e1f481dd026a1ea2037c03b010610e435985c707c622442de806f0492170a037c6b307c6224403740838b9e024c2ec80030e8e1754041853b0906114c2de80910f22170a049c13f0fbe06bc2e140838bb2022c2e740638df219440fc8082806f1b041ba86c8805b21841c1871d0f8603ac1098157016602d41bf40118076000c2e186050ca2191c01e8657000219042c3864d002215042518037004200b41f680630c7a035c3c385e4806f170c30286510c8e00f432b805b029600dc32a402d8c8e194432682cb0c0a170c0258587007a195c0008641002213ec171833103ba100c1e883e50ed2195429b842908da1a9a008c74b005a1da409f814b07a200840ee8011056100f601e80930c820ac402f83ff072100f62e1864d0126190403581e1051e191c328803d0005024e32680090b8501b60ee802080ab012c02a4037811614ec241888f006d016e236842906ea052c02d406588da10a428a85190ada159c295845b08920e7c1f683d109f100f630286ab007a1792018c4390d05009e03682b08043180c01080930c3d0086301863100ca00ec01386390c5618d404b86210042188c128863100ca00ec301862b0c6a025c31081f7040e00c410580bd0073033c01c40978b82012c00180550d5604fc2f1821310aa082c05781fb0a11009e013860280a3223c28d8717011601443b440278c56009c2f186350006170401d8097089e0f4431880c3111d025e01380970c3e170420d843308721e741058091043e188c09f862104f602da013c0970c3e18d43e1862b0132027405786310a1207ec105813f0076022c29d8483004e1e2204cc0970c3e083420d8704812f180c049c6350b8218ac4408630812307dc07340318c3e178c018881c81170e8c055408580021c0a041c0c50e361f2c00d407383ba214c0ce81bd056101860a587650f2a00fa02ec06107ba0172030c7f506f61c3201ac54f0241003602386950002003431886130baa00ec37386c1009607b425b874b0eca1bac3ce8035089d004600b82b6801b081c00686ed00020042006c207001a004200cc28d053e02e4158400d801a19fc00c8739048a1baa00bc1a5033e01fc0808016803300641f286ea80a7031c14780a50fe50066006867f008e091434a400d840e0034008c08d0d29003604186e7001a10fc23482970cce11941f6807b0d2a184c2d386a90076018c2ea8545015a1b02006c00d00c201cc00c801102450066006801900c202140298073087e17d4052844706c61f741bf40738032003434a81f9010a10fc11e85f5030201cc0a388490f9102160418694801b00640fc809100c2021411c84430726040c00640618dd601841b186a0810b006404886ed0502199c2118269070e10a40068003003a042c23685f706f20d2200cc369020e00641c9408380021bb2030c6eb0872022a029c463087e07e411c8019887e0da40fc8019020e02140398463045e014c030840301060682045c6eb089e0c5c1f08198810b10fc0fc823704720614042808f026e155a042c4690116024c04c80df042100d61e883e5006a18c203bc163009600fc0388141029207240e78096808f00ec03b8269011a021437680470cce09ec33f80950bee097c31881dd0561011e04680470bee025404d867e808f02341548249008e19fa03bc6130baa023415486c10dce053c03b8667008e19fc06882490bed01de03b87cc81a303d40a780b70cce026e06b8776811b026c33f86c10c260214376864d0076108404682b1056e09a408085d5019e199c2a780b7027e03ec09040cf851206bc40e80cf005e125c08a40b782c607bc01f873f0431023604d867f0dce184c326803b010a1bb40e381dd00be18c40a580b7017a023205bc1c7014a03fc39b808d811a199a04dc6c10c26193401d846103f2025404d820d027e00bc04e80b703ba1c7c05840b782161d042ea86670f0a1ccc01f4085810a18c400f80d10cfe09342fb80cf03b20352042c1dd056e0ac4143806b051e021c03f87c10e5201a4029c3e707be066200bc1bd002d011e34a8021913202143b04011802207e4424802100a6023c2ab40218886) (ReplayFast.packedGroup 5 0x422381430062018c06280070e350016002804d0016002412b825b000200f2005c005009a002c0a180230866004a006c4610ba203643b1400b800a013400582410001002e002800a8013177400486ea801700f411f804c800b00140058433087e050c0068001049e1b22006c03d001610fc0a18433000a092c364400b80160784014400b800a00740dc8660800b001429a8005087a0ff40064005801610cc002803d0002007c0a180250bba001401e80010df2186c0a5803b008e0154194866e8017001401e800b08020ff43a98001003e050c00e8047001e171409c802510d9002e002803d0002007c0a18739001a1d4c233829100be0074005400d800a00f439c8001003e050c1ff801d0372002e012866e800b002c002806d003e0be2005c2070076011c194802b001a0064005402b8c0e22042e2400b8b7e002c03c85dd015210cc22985bc803b011c002801d007a003401d800b00321674307814f006500664408018801716fc2e78079015216f4024800a801b00f4023800d0b7e1774219803b08a6173c2de80a900f1003601e8047014e0704219803b018e054c006808b0e321e7a00ec0470002007c0a1802501aa008c418801c804b093c000402388661ce40348096803b197c00040058562185c01d828d0cd60a1c0a181ef04d217643bf84d50902058c29c86b1000a00f4027824b0df210cc36280c7009601dc4434005851a19ac143814303de09a42ec877f09ae12a426a848102c614e403580750b5e1ac422b80050d8a012c05b807100ee03240a080cb004a07240018047014211ec08680a28033098c12585e10092050a006c5cf0b3a00cc307400b8496050a000c01d0016037400c8823001a027400185bd0002157c0fe820b027e173c3c7851b0e2e022c01d40018016000406e809900561184039401d8bb2006600c80030002003400280dd0016027401d806d01720ac40858269019e019c011807d006e0072011c08301a2008c063802101d610dc1c0401d884211b4214806506921e9c1c3833d013d0066000801901ba0034005809d00060074105841b005a1e2428d803b00da02e438b876905620f4400b402d86da0dd4228807c803b04fc00c800d0596000c06e800b013a00ec045853b09061e2418d836d004601f200cc003001a000406e800b013a1b144468113007601b405c86170562033c335801d02861e1c23084a7027e120401f4005800a1bec01d800100160014061801900f6050c085809d003b1b1430b866b009607bc03680cd056212841348720800b002c00080dd000a01b405c80410562033c033801d01aa16a4147806b010e01fc05780530156))) (q (q (ReplayFast.packedGroup 4 0x542fd85d9008e00ec00c86c5003a026c12f8011000e007c00d866a803b00542fd871b089e050c21a84370d7e0934010401b83a6133c3c34015914e006c22788910101003e37c800d801a004c023804c801b003430d800d001e0054008803b1022007406980510c1d0076000841b086a10dc225820d0416011406c802f112202c200ac013009a005406880c7010610dc0108044802b00ec009804d02a6183c04582470a76050c2418095111e1782007c5bf001b004c026800d0bba024c229803b018e16f40a585cf0baa022c29d848300de1e44008400d8032004c026801d0d9200342f880950286003c1238022801f004c02685f1012a050c01d859d008e00440008025001e06bc40e80bd00720052012c14b08620e8c0b181d304f607bc26884d500ae164425882bf02f21232006c013009a038c0128011000200341268142804b097c011c0d1018e020c21b8021017d007e07180910001007600e801f002200040a58013009a00ec025808d00aa022c007853d090e004c02680bd0216033c44980270e6d007e009804d003a00ec00880e3011a0144418401d8026013444080468033004c02680050e0200ec3ce805d018e180400c825f0021006600286cb00ba180437d85df00a2011a009c00500b1002e125824f0013000400840078022) (ReplayFast.packedGroup 2 0x9843c4884f00da146c1e88717011604fc15b8017056100260038013009a002c0a18095001217ea002c003000e004c026804706ea001437d85df001a00ec30e88810022000403083d7029619c405d87fa801b001c009804d001217c404a800b0285002613282630011001e001800d0c2e00340078013009a)) (q (ReplayFast.packedGroup 1 0x40a18011012a098c2de400980260134023803b000e0024002800308da10a40068013009a0dd4007801100020f5c15e400f85960dd42368429014e) (ReplayFast.packedGroup 0 0xc0048013009a17640238007000a00342df805b0016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717916 : (runProg 6 (evenMask 217) (s1717916,get4 s1717916 0) p1717916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h43 h58 h92 h107 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have good : Claims4 f s1717916 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1277 121),(R u120 (R u116 Z2898 116) 120),Z3979⟩,⟨(R u71 Z363 71),Z1580,Z3335,(R Z4058 u112 112)⟩,⟨(R u71 Z739 71),(R u101 Z1901 101),Z3660,Z4167⟩,⟨Z1054,(R (R Z2377 u106 106) u112 112),(R Z3900 u84 84),Z1054⟩⟩,⟨⟨Z35,(R (R Z1389 u92 92) u123 123),(R u57 Z3010 57),Z4000⟩,⟨Z444,Z1600,Z3432,(R Z4080 u100 100)⟩,⟨(R (R Z806 u76 76) u112 112),(R u37 (R u7 Z1962 7) 37),Z3733,(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1126 u94 94),Z2488,Z3918,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u30 Z1502 30),(R u121 Z3149 121),Z4019⟩,⟨(R Z540 u76 76),(R u37 (R u1 Z1678 1) 37),Z3524,(R (R Z4105 u100 100) u106 106)⟩,⟨Z865,(R u57 Z2074 57),Z3786,Z865⟩,⟨(R u71 Z1172 71),(R Z2616 u52 52),(R Z3941 u76 76),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z319 71),(R u30 Z1518 30),Z3236,(R Z4038 u100 100)⟩,⟨(R Z651 u69 69),(R (R Z1842 u44 44) u52 52),Z3602,Z4130⟩,⟨Z922,Z2299,Z3868,Z922⟩,⟨(R u120 Z1228 120),Z2788,(R Z3960 u84 84),(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R Z1312 u28 28) u58 58),(R u57 Z2921 57),(R Z3983 u84 84)⟩,⟨Z386,Z1584,Z3382,Z4064⟩,⟨(R u71 Z748 71),(R u37 Z1907 37),Z3668,(R u71 Z748 71)⟩,⟨(R Z1073 u69 69),Z2385,Z3904,(R Z1073 u69 69)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1393 u123 123),(R u57 Z3106 57),Z4004⟩,⟨Z459,Z1606,Z3437,(R Z4085 u106 106)⟩,⟨Z811,(R u101 (R u71 Z1988 71) 101),Z3759,Z811⟩,⟨(R u7 Z1135 7),(R u57 Z2503 57),(R Z3922 u106 106),(R u7 Z1135 7)⟩⟩,⟨⟨Z160,(R u30 Z1506 30),(R Z3179 u58 58),Z4023⟩,⟨(R (R Z570 u28 28) u44 44),Z1724,Z3568,(R Z4112 u100 100)⟩,⟨Z876,Z2126,Z3817,Z876⟩,⟨Z1183,(R u101 Z2729 101),(R Z3945 u76 76),Z1183⟩⟩,⟨⟨(R u71 Z327 71),Z1553,(R (R Z3260 u123 123) u128 128),(R Z4043 u112 112)⟩,⟨Z689,(R u37 Z1879 37),Z3616,(R (R Z4135 u106 106) u115 115)⟩,⟨Z976,(R u101 Z2317 101),Z3877,Z976⟩,⟨(R u57 Z1242 57),Z2799,Z3964,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1339 u94 94) u122 122),(R u57 Z2926 57),(R Z3989 u84 84)⟩,⟨(R u65 Z415 65),Z1589,Z3388,Z4068⟩,⟨Z769,(R u37 Z1911 37),Z3691,Z769⟩,⟨Z1106,(R u107 Z2427 107),Z3908,Z1106⟩⟩,⟨⟨(R u65 Z71 65),Z1488,(R u57 Z3118 57),(R Z4008 u106 106)⟩,⟨(R (R Z488 u76 76) u106 106),(R (R (R Z1654 u92 92) u94 94) u128 128),Z3479,(R Z4091 u114 114)⟩,⟨(R u65 Z843 65),Z2011,Z3764,(R u65 Z843 65)⟩,⟨(R u7 Z1146 7),(R (R Z2562 u52 52) u58 58),(R Z3928 u114 114),(R u7 Z1146 7)⟩⟩,⟨⟨Z290,(R u30 Z1510 30),(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z4028 u114 114)⟩,⟨(R Z620 u5 5),Z1732,Z3574,(R Z4118 u112 112)⟩,⟨Z880,(R (R Z2141 u44 44) u58 58),Z3824,Z880⟩,⟨Z1199,Z2753,(R Z3949 u76 76),Z1199⟩⟩,⟨⟨(R u71 Z332 71),Z1559,Z3274,Z4049⟩,⟨(R Z699 u94 94),(R u101 Z1889 101),Z3632,(R (R Z4148 u112 112) u115 115)⟩,⟨(R Z993 u52 52),Z2335,Z3882,(R Z993 u52 52)⟩,⟨(R u57 Z1250 57),Z2821,(R Z3968 u100 100),(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1363 u28 28),(R u121 Z2940 121),(R (R Z3994 u84 84) u115 115)⟩,⟨(R u65 Z431 65),Z1594,Z3424,(R Z4073 u114 114)⟩,⟨Z777,(R u101 Z1940 101),Z3710,Z777⟩,⟨Z1115,(R Z2456 u44 44),Z3913,Z1115⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1496 u94 94),(R u121 Z3138 121),Z4015⟩,⟨(R Z519 u43 43),Z1659,Z3510,Z4100⟩,⟨(R u65 Z854 65),(R u120 Z2053 120),Z3780,(R u65 Z854 65)⟩,⟨(R u71 Z1165 71),(R (R Z2567 u52 52) u58 58),Z3936,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z306 7),(R u30 Z1514 30),Z3232,Z4034⟩,⟨Z632,(R (R Z1814 u100 100) u115 115),Z3579,(R Z4122 u115 115)⟩,⟨(R (R Z913 u84 84) u114 114),(R u108 (R u107 Z2200 107) 108),Z3841,(R (R Z913 u84 84) u114 114)⟩,⟨(R u120 Z1217 120),(R Z2776 u56 56),(R (R Z3954 u76 76) u114 114),(R u120 Z1217 120)⟩⟩,⟨⟨(R u7 Z340 7),Z1564,Z3319,(R Z4053 u100 100)⟩,⟨(R Z704 u94 94),(R u101 Z1895 101),Z3652,(R Z4156 u114 114)⟩,⟨Z1028,Z2345,(R Z3895 u76 76),Z1028⟩,⟨(R u121 Z1268 121),(R u120 Z2841 120),(R Z3973 u112 112),(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1279 121),(R (R u120 Z2909 120) u128 128),(R Z3980 u84 84)⟩,⟨(R u71 Z364 71),Z1581,Z3337,(R Z4059 u114 114)⟩,⟨(R u71 Z740 71),(R u101 (R Z1904 u69 69) 101),Z3661,(R u71 Z740 71)⟩,⟨Z1056,(R (R Z2378 u106 106) u112 112),Z3901,Z1056⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1390 u92 92) u123 123),(R u57 Z3012 57),Z4001⟩,⟨Z453,Z1603,Z3433,Z4082⟩,⟨(R (R Z807 u76 76) u112 112),(R u37 (R u7 Z1971 7) 37),Z3753,(R (R Z807 u76 76) u112 112)⟩,⟨(R Z1127 u94 94),(R u57 Z2490 57),Z3919,(R Z1127 u94 94)⟩⟩,⟨⟨Z155,(R u30 Z1503 30),(R u121 Z3150 121),Z4020⟩,⟨Z548,(R u101 (R u65 Z1698 65) 101),Z3550,(R (R Z4107 u100 100) u112 112)⟩,⟨Z866,(R u121 (R u107 Z2102 107) 121),Z3789,Z866⟩,⟨(R u71 Z1174 71),(R Z2618 u52 52),(R Z3942 u76 76),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u30 Z1519 30),Z3257,Z4039⟩,⟨Z652,(R (R Z1844 u44 44) u52 52),Z3613,Z4131⟩,⟨Z926,(R u101 Z2304 101),Z3874,Z926⟩,⟨(R Z1229 u84 84),(R u120 Z2793 120),Z3961,(R Z1229 u84 84)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 Z2922 57),(R Z3984 u84 84)⟩,⟨Z387,Z1585,Z3384,Z4065⟩,⟨Z758,(R u37 Z1908 37),Z3670,Z758⟩,⟨(R Z1075 u69 69),Z2392,Z3905,(R Z1075 u69 69)⟩⟩,⟨⟨(R u65 Z66 65),Z1447,(R u57 Z3112 57),(R Z4005 u100 100)⟩,⟨Z461,(R u30 Z1608 30),Z3439,(R Z4086 u106 106)⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1997 71) 101),Z3760,(R u1 Z817 1)⟩,⟨(R u7 Z1137 7),(R u121 Z2532 121),(R Z3925 u112 112),(R u7 Z1137 7)⟩⟩,⟨⟨Z161,(R u30 Z1507 30),Z3192,Z4024⟩,⟨(R (R Z571 u28 28) u44 44),Z1726,Z3569,(R Z4113 u100 100)⟩,⟨Z877,Z2135,Z3820,Z877⟩,⟨Z1187,(R u101 Z2736 101),(R Z3946 u76 76),Z1187⟩⟩,⟨⟨(R u71 Z328 71),Z1554,(R (R Z3262 u123 123) u128 128),(R Z4044 u114 114)⟩,⟨Z691,(R u37 Z1880 37),Z3618,(R Z4138 u106 106)⟩,⟨Z982,(R u101 Z2320 101),Z3879,Z982⟩,⟨(R u57 Z1244 57),(R Z2804 u114 114),Z3965,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2927 57),(R (R Z3990 u84 84) u106 106)⟩,⟨(R u65 Z418 65),Z1590,Z3390,Z4069⟩,⟨Z771,(R u37 Z1915 37),Z3696,Z771⟩,⟨Z1108,(R Z2432 u112 112),Z3909,Z1108⟩⟩,⟨⟨Z88,Z1489,(R u121 Z3132 121),(R Z4010 u112 112)⟩,⟨Z493,(R (R (R Z1655 u92 92) u94 94) u128 128),Z3483,(R Z4092 u114 114)⟩,⟨(R u65 Z845 65),Z2022,Z3775,(R u65 Z845 65)⟩,⟨(R u7 Z1148 7),(R (R Z2563 u52 52) u58 58),(R Z3929 u115 115),(R u7 Z1148 7)⟩⟩,⟨⟨Z293,(R u30 Z1511 30),(R (R Z3209 u94 94) u122 122),(R Z4029 u115 115)⟩,⟨(R Z621 u5 5),Z1735,Z3575,(R Z4119 u112 112)⟩,⟨Z882,(R Z2142 u58 58),Z3830,Z882⟩,⟨(R Z1205 u56 56),Z2758,(R Z3950 u76 76),(R Z1205 u56 56)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1560,Z3280,Z4050⟩,⟨(R Z701 u94 94),(R u101 Z1890 101),Z3644,(R Z4151 u112 112)⟩,⟨(R (R Z994 u28 28) u52 52),Z2340,Z3883,(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z1251 57),Z2824,Z3969,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1364 u28 28),(R u121 Z2941 121),(R Z3997 u84 84)⟩,⟨Z436,Z1595,Z3425,(R Z4074 u115 115)⟩,⟨Z778,(R u101 Z1941 101),Z3712,Z778⟩,⟨Z1121,(R Z2458 u44 44),Z3914,Z1121⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1497 u94 94),(R u121 Z3142 121),Z4016⟩,⟨(R u107 Z532 107),(R u37 (R u1 Z1666 1) 37),Z3512,Z4102⟩,⟨(R u65 Z856 65),(R (R Z2059 u100 100) u112 112),Z3782,(R u65 Z856 65)⟩,⟨(R u71 Z1167 71),Z2613,Z3938,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z315 7),(R u30 Z1515 30),Z3233,Z4035⟩,⟨Z635,Z1822,Z3589,(R Z4123 u115 115)⟩,⟨(R (R Z914 u84 84) u114 114),(R u108 (R u107 Z2203 107) 108),Z3854,(R (R Z914 u84 84) u114 114)⟩,⟨Z1222,(R Z2777 u56 56),(R (R Z3955 u76 76) u115 115),Z1222⟩⟩,⟨⟨(R u7 Z341 7),Z1566,Z3321,Z4054⟩,⟨Z705,(R u101 Z1896 101),Z3653,(R Z4157 u114 114)⟩,⟨(R Z1046 u5 5),Z2365,(R Z3896 u76 76),(R Z1046 u5 5)⟩,⟨(R u121 Z1270 121),(R Z2858 u115 115),(R Z3974 u114 114),(R u121 Z1270 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z1280 121),(R u57 Z2919 57),(R Z3981 u84 84)⟩,⟨(R u71 Z368 71),Z1582,Z3338,(R Z4060 u115 115)⟩,⟨(R u71 Z745 71),Z1905,Z3663,(R u71 Z745 71)⟩,⟨Z1058,(R (R Z2381 u106 106) u112 112),Z3902,Z1058⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1391 u92 92) u123 123),(R u57 Z3014 57),Z4002⟩,⟨Z455,Z1604,Z3434,Z4083⟩,⟨(R (R Z809 u76 76) u112 112),(R u37 (R u7 Z1973 7) 37),Z3756,(R (R Z809 u76 76) u112 112)⟩,⟨(R Z1128 u94 94),(R u57 Z2493 57),Z3920,(R Z1128 u94 94)⟩⟩,⟨⟨Z157,(R u30 Z1504 30),Z3155,Z4021⟩,⟨(R Z568 u44 44),(R u101 (R u65 Z1703 65) 101),Z3563,(R (R Z4108 u100 100) u114 114)⟩,⟨Z868,(R u121 (R u107 Z2106 107) 121),Z3792,Z868⟩,⟨(R u71 Z1175 71),(R u37 Z2703 37),(R Z3943 u76 76),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u30 Z1520 30),(R (R Z3258 u123 123) u128 128),Z4040⟩,⟨Z682,(R u37 Z1873 37),Z3614,(R (R Z4133 u106 106) u112 112)⟩,⟨(R (R Z966 u84 84) u115 115),(R u101 Z2310 101),Z3875,(R (R Z966 u84 84) u115 115)⟩,⟨Z1235,(R u120 Z2794 120),Z3962,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z2924 57),(R Z3986 u84 84)⟩,⟨(R u1 Z392 1),Z1586,Z3385,Z4066⟩,⟨Z765,(R u37 Z1909 37),Z3689,Z765⟩,⟨Z1076,(R Z2408 u43 43),Z3906,Z1076⟩⟩,⟨⟨(R u65 Z67 65),Z1473,(R u57 Z3116 57),Z4006⟩,⟨Z472,(R u30 Z1609 30),Z3443,(R Z4089 u112 112)⟩,⟨Z833,(R u101 (R u71 Z1999 71) 101),Z3762,Z833⟩,⟨(R u7 Z1139 7),(R (R Z2537 u114 114) u115 115),(R Z3926 u112 112),(R u7 Z1139 7)⟩⟩,⟨⟨Z285,(R u30 Z1508 30),(R (R Z3205 u122 122) u128 128),(R Z4025 u106 106)⟩,⟨(R (R Z572 u28 28) u44 44),Z1727,Z3570,(R Z4114 u106 106)⟩,⟨Z878,(R (R Z2138 u44 44) u58 58),Z3821,Z878⟩,⟨Z1193,(R u101 Z2742 101),(R Z3947 u76 76),Z1193⟩⟩,⟨⟨(R u71 Z330 71),Z1557,Z3267,(R Z4045 u115 115)⟩,⟨Z693,(R u37 Z1883 37),Z3619,(R Z4139 u106 106)⟩,⟨(R Z991 u28 28),Z2329,Z3880,(R Z991 u28 28)⟩,⟨(R u57 Z1245 57),Z2806,Z3966,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1341,(R u57 Z2928 57),(R (R Z3992 u84 84) u112 112)⟩,⟨(R u65 Z421 65),Z1591,Z3401,(R Z4070 u106 106)⟩,⟨Z774,(R u101 Z1933 101),Z3707,Z774⟩,⟨Z1109,Z2450,Z3910,Z1109⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1494 u94 94),(R u121 Z3136 121),(R Z4011 u114 114)⟩,⟨Z496,(R (R Z1656 u94 94) u128 128),Z3508,(R Z4094 u115 115)⟩,⟨(R u65 Z847 65),Z2029,Z3776,(R u65 Z847 65)⟩,⟨(R u71 Z1161 71),(R (R Z2565 u52 52) u58 58),(R Z3930 u115 115),(R u71 Z1161 71)⟩⟩,⟨⟨(R Z296 u69 69),(R u30 Z1512 30),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4032⟩,⟨Z628,(R Z1787 u43 43),Z3577,(R Z4120 u114 114)⟩,⟨Z895,(R (R Z2143 u44 44) u58 58),Z3833,Z895⟩,⟨Z1210,Z2770,(R (R Z3951 u76 76) u106 106),Z1210⟩⟩,⟨⟨Z334,Z1562,Z3317,Z4051⟩,⟨(R Z702 u94 94),(R u101 Z1891 101),Z3645,(R Z4152 u112 112)⟩,⟨(R (R Z995 u28 28) u52 52),Z2341,Z3885,(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z1253 57),(R Z2829 u56 56),Z3970,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1365 u28 28),(R u121 Z2944 121),(R Z3998 u84 84)⟩,⟨Z440,Z1597,Z3427,Z4077⟩,⟨Z787,Z1957,Z3713,Z787⟩,⟨(R Z1123 u94 94),(R Z2460 u44 44),(R Z3915 u100 100),(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1498 u94 94),(R u121 Z3143 121),Z4017⟩,⟨(R u107 Z535 107),(R u37 (R u1 Z1672 1) 37),Z3515,(R Z4103 u100 100)⟩,⟨Z859,Z2064,Z3783,Z859⟩,⟨(R u71 Z1169 71),Z2614,(R Z3939 u76 76),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z316 7),(R u30 Z1516 30),Z3234,Z4036⟩,⟨Z644,Z1831,Z3591,Z4128⟩,⟨Z917,(R (R u107 Z2222 107) u123 123),Z3861,Z917⟩,⟨(R u120 Z1223 120),(R u120 Z2781 120),(R Z3958 u76 76),(R u120 Z1223 120)⟩⟩,⟨⟨(R u7 Z344 7),Z1571,Z3322,Z4055⟩,⟨(R u7 Z713 7),(R u101 Z1898 101),Z3656,(R Z4160 u115 115)⟩,⟨(R Z1047 u5 5),Z2375,Z3897,(R Z1047 u5 5)⟩,⟨(R u121 Z1271 121),(R u120 (R u116 Z2886 116) 120),(R Z3975 u115 115),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1288,(R u57 Z2920 57),(R Z3982 u84 84)⟩,⟨(R u71 Z369 71),Z1583,Z3339,Z4063⟩,⟨(R u71 Z746 71),(R u37 Z1906 37),Z3665,(R u71 Z746 71)⟩,⟨(R Z1072 u69 69),Z2382,Z3903,(R Z1072 u69 69)⟩⟩,⟨⟨Z61,(R (R Z1392 u92 92) u123 123),Z3105,Z4003⟩,⟨Z456,Z1605,Z3436,Z4084⟩,⟨(R (R Z810 u76 76) u112 112),(R u37 (R u7 Z1974 7) 37),Z3758,(R (R Z810 u76 76) u112 112)⟩,⟨Z1129,(R u57 Z2497 57),(R Z3921 u106 106),Z1129⟩⟩,⟨⟨Z158,(R u30 Z1505 30),Z3158,(R Z4022 u100 100)⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z3564,(R (R Z4109 u100 100) u115 115)⟩,⟨Z875,(R u121 Z2109 121),Z3816,Z875⟩,⟨Z1182,(R u37 Z2716 37),(R Z3944 u76 76),Z1182⟩⟩,⟨⟨(R u71 Z322 71),(R u30 Z1525 30),(R (R Z3259 u123 123) u128 128),(R Z4041 u106 106)⟩,⟨Z685,(R u37 Z1874 37),Z3615,(R (R Z4134 u106 106) u114 114)⟩,⟨Z971,(R u101 Z2311 101),Z3876,Z971⟩,⟨(R u57 Z1239 57),(R u120 Z2795 120),Z3963,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1338 u92 92) u122 122),(R u57 Z2925 57),(R (R Z3987 u84 84) u100 100)⟩,⟨Z410,Z1588,Z3386,(R Z4067 u100 100)⟩,⟨Z768,(R u37 Z1910 37),Z3690,Z768⟩,⟨Z1103,(R u107 Z2420 107),Z3907,Z1103⟩⟩,⟨⟨(R u65 Z69 65),Z1487,(R u57 Z3117 57),Z4007⟩,⟨Z483,(R Z1631 u28 28),Z3446,(R Z4090 u112 112)⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z2000 71) 101),Z3763,(R u65 Z840 65)⟩,⟨(R u7 Z1145 7),Z2560,(R Z3927 u114 114),(R u7 Z1145 7)⟩⟩,⟨⟨Z287,(R u30 Z1509 30),(R (R (R Z3206 u94 94) u122 122) u128 128),(R Z4027 u112 112)⟩,⟨Z599,Z1728,Z3572,(R Z4115 u106 106)⟩,⟨Z879,(R (R Z2140 u44 44) u58 58),Z3823,Z879⟩,⟨Z1194,Z2748,(R (R Z3948 u76 76) u100 100),Z1194⟩⟩,⟨⟨(R u71 Z331 71),Z1558,Z3268,Z4048⟩,⟨Z696,(R u37 (R Z1888 u5 5) 37),Z3620,(R (R Z4147 u112 112) u114 114)⟩,⟨(R (R Z992 u28 28) u52 52),Z2330,Z3881,(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z1248 57),Z2817,Z3967,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1362 u28 28),(R (R u57 Z2929 57) u58 58),(R (R Z3993 u84 84) u114 114)⟩,⟨(R u65 Z430 65),Z1592,Z3417,(R Z4072 u112 112)⟩,⟨Z776,(R u101 Z1939 101),Z3708,Z776⟩,⟨Z1114,Z2451,Z3912,Z1114⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1495 u94 94),(R u121 Z3137 121),(R Z4012 u115 115)⟩,⟨Z499,(R (R (R Z1658 u92 92) u94 94) u128 128),Z3509,Z4099⟩,⟨(R u65 Z849 65),(R Z2034 u56 56),Z3778,(R u65 Z849 65)⟩,⟨(R u71 Z1163 71),(R Z2566 u58 58),Z3935,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z305 7),(R u30 Z1513 30),Z3211,Z4033⟩,⟨Z631,(R Z1791 u43 43),Z3578,(R Z4121 u114 114)⟩,⟨Z907,(R u108 (R u107 Z2197 107) 108),Z3837,Z907⟩,⟨(R u120 Z1212 120),Z2771,(R (R Z3953 u76 76) u112 112),(R u120 Z1212 120)⟩⟩,⟨⟨(R u7 Z339 7),Z1563,Z3318,Z4052⟩,⟨(R Z703 u94 94),(R u101 Z1892 101),Z3651,(R (R Z4153 u114 114) u115 115)⟩,⟨(R (R Z996 u28 28) u52 52),Z2342,Z3886,(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z1265 121),(R u120 Z2834 120),(R Z3971 u106 106),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1366 u28 28),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3999⟩,⟨Z443,Z1598,Z3430,Z4078⟩,⟨Z798,Z1958,Z3715,Z798⟩,⟨(R Z1124 u94 94),(R Z2461 u44 44),(R Z3916 u100 100),(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u30 Z1501 30),(R u121 Z3144 121),Z4018⟩,⟨(R u107 Z538 107),(R u37 (R u1 Z1677 1) 37),Z3519,(R Z4104 u100 100)⟩,⟨Z864,(R u57 Z2070 57),Z3784,Z864⟩,⟨(R u71 Z1171 71),(R Z2615 u52 52),(R (R Z3940 u76 76) u84 84),(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1517 30),Z3235,Z4037⟩,⟨(R Z647 u69 69),(R (R Z1839 u44 44) u52 52),Z3596,Z4129⟩,⟨Z919,(R u37 Z2287 37),Z3866,Z919⟩,⟨(R u120 Z1224 120),(R u120 Z2783 120),(R Z3959 u76 76),(R u120 Z1224 120)⟩⟩,⟨⟨(R u71 Z362 71),Z1572,Z3328,(R Z4056 u106 106)⟩,⟨(R u71 Z736 71),(R u101 Z1899 101),Z3658,(R Z4161 u115 115)⟩,⟨Z1051,(R (R Z2376 u106 106) u112 112),Z3898,Z1051⟩,⟨(R u121 Z1274 121),(R u120 (R u116 Z2892 116) 120),Z3978,(R u121 Z1274 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717916 ok1717916)
