import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2477559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 2886000675) (lf 917583) (lf 2886000675) (lf 2886000675)) (lf 141300197744817) (lf 62129454227497)) (node (node (lf 95118293082253) (lf 12214919222) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331913224) (lf 7315628109) (lf 13577312605488510992432)) (node (node (lf 86321931657349) (lf 100066832859176) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446929) (lf 6510157849) (lf 16846119099)) (node (node (lf 88521223397517) (lf 13087752250) (lf 88521223397517) (lf 88521223397517)) (lf 94905178124558541550665770) (lf 123710025113761) (lf 3162383))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 14362214486) (lf 95119098552483) (lf 95119098552483)) (lf 55531042054213) (lf 8255283307)) (node (node (lf 1302663) (lf 15301640199) (lf 1302663) (lf 1302663)) (lf 129204227498147) (lf 909391) (lf 2007251)) (node (node (lf 100615985504407) (lf 12081004596) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 14698569883) (lf 2089087)) (node (node (lf 2214846491) (lf 13893107776) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 15369789603) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 17046683760) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8486466157489704943750) (lf 68726792429645)) (node (node (lf 10805715081) (lf 13087473688) (lf 10805715081) (lf 10805715081)) (lf 792728653582860428) (lf 5839167571) (lf 138554908639412)) (node (node (lf 88520954912905) (lf 17047060606) (lf 88520954912905) (lf 88520954912905)) (lf 1387137825643986964) (lf 139103053766813) (lf 9445881521099734106302)) (node (node (lf 8191210140627843104918) (lf 14362001475) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705583) (lf 9003074085041039229124) (lf 3178801))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875314855) (lf 876623) (lf 69826572574823)) (node (node (lf 12013723795) (lf 102265050841116) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 1108007568553951430) (lf 966760)) (node (node (lf 102814874558611) (lf 102266795671606) (lf 102814874558611) (lf 102814874558611)) (lf 11437512780695877238806) (lf 140202833862871) (lf 3195139)) (node (node (lf 106113677893785) (lf 123158724870216) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866527) (lf 9076870068535266394310) (lf 3277119)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 17046683727) (lf 15235063971) (lf 15235063971)) (lf 140750441922736) (lf 7584161865)) (node (node (lf 918820095555379332) (lf 1597575) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104447385737) (lf 14027432077) (lf 974947)) (node (node (lf 702645114753925252) (lf 13087604776) (lf 702645114753925252) (lf 702645114753925252)) (lf 106114751783081) (lf 6376104027) (lf 1711436586065559612)) (node (node (lf 121506572230797) (lf 12482936890) (lf 121506572230797) (lf 121506572230797)) (lf 138001528610971) (lf 1013431976714698912) (lf 3326223))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 126458870415456) (lf 125905692565667) (lf 125905692565667)) (lf 125907840344261) (lf 15906726115)) (node (node (lf 1695919) (lf 917511) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 1958095) (lf 2023635)) (node (node (lf 118209782210711) (lf 1409091) (lf 118209782210711) (lf 118209782210711)) (lf 12148170915) (lf 68725987057755) (lf 14093884496544365527102)) (node (node (lf 2080595991) (lf 125357211287616) (lf 2080595991) (lf 2080595991)) (lf 68723839311901) (lf 1876069) (lf 3178789))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (lf 1368103) (lf 110514274869385) (lf 139104127639725)) (node (node (lf 14027071633) (lf 10201235480) (lf 14027071633) (lf 14027071633)) (lf 1062944631225090188) (lf 981902380672499858) (lf 974935)) (node (node (lf 84122707067016) (lf 13087703092) (lf 84122707067016) (lf 84122707067016)) (lf 134152566751396) (lf 139103053652125) (lf 9408965512754617893054)) (node (node (lf 35736342732825) (lf 15301640259) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405487) (lf 9003074083391570215076) (lf 3473717))) (node (node (node (lf 92919001325701) (lf 3473791) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 1794253) (lf 131407411994799)) (node (node (lf 1220629) (lf 10469629980) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1108007568553853078) (lf 8389615707)) (node (node (lf 120409073901723) (lf 109963377180726) (lf 120409073901723) (lf 120409073901723)) (lf 105015642841239) (lf 140202699579551) (lf 3285391)) (node (node (lf 123708011454621) (lf 138551887888456) (lf 123708011454621) (lf 123708011454621)) (lf 9371810785588751548590) (lf 9076870068535266164902) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 15301640276) (lf 1351717) (lf 1351717)) (lf 140750441808032) (lf 128108608659625)) (node (node (lf 385041) (lf 1105999) (lf 385041) (lf 385041)) (lf 1044928033423917192) (lf 15906611405) (lf 1007667)) (node (node (lf 30238247673875) (lf 11274977320) (lf 30238247673875) (lf 30238247673875)) (lf 106114751733905) (lf 104576584825608357357961242) (lf 139105067180253)) (node (node (lf 121506572181645) (lf 126456320278586) (lf 121506572181645) (lf 121506572181645)) (lf 1126004372998078634) (lf 1153045214430625952) (lf 3227927))) (node (node (node (lf 4630814725) (lf 3359079) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 126459138850916) (lf 125905692598437) (lf 125905692598437)) (lf 918844288368394372) (lf 16040943787)) (node (node (lf 3288473609) (lf 85772107743256) (lf 3288473609) (lf 3288473609)) (lf 97318390292621) (lf 101553901283135817486237712) (lf 2056371)) (node (node (lf 1253401) (lf 1695916) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 53332555767837) (lf 141304358953151)) (node (node (lf 10805829783) (lf 139650862661696) (lf 10805829783) (lf 10805829783)) (lf 35738356244511) (lf 59930162274341) (lf 3260711))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 56628540137507) (lf 1044949476249747652) (lf 139104127393965)) (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 6241820693) (lf 7986798647)) (node (node (lf 32437673631771) (lf 12080283700) (lf 32437673631771) (lf 32437673631771)) (lf 134152566636692) (lf 1135028616763637916) (lf 141304224555201)) (node (node (lf 87046200935750735069642768) (lf 917571) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372703) (lf 61029942616103) (lf 3408183))) (node (node (node (lf 110511187435657) (lf 10201653272) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707362447494) (lf 1794243) (lf 1076488969238724782)) (node (node (lf 46732801155093) (lf 123155772080156) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 712777) (lf 17114833147)) (node (node (lf 981886983952621714) (lf 117659958689846) (lf 981886983952621714) (lf 981886983952621714)) (lf 855784546461073558) (lf 6510338141) (lf 3350935)) (node (node (lf 123708011454609) (lf 14362001487) (lf 123708011454609) (lf 123708011454609)) (lf 9371806279240076607646) (lf 7047274597) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3244383) (lf 1335443) (lf 1335443)) (node (lf 29139809902597) (lf 17046683732) (lf 29139809902597) (lf 29139809902597)) (lf 1630403) (lf 128108407095464)) (node (node (lf 9961593105864873607174) (lf 14362001415) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1342130966160039970) (lf 1695823) (lf 13651140118577370775602)) (node (node (lf 84023517438318590189256710) (lf 126455112319016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1466419) (lf 14832853147) (lf 1153060609606975708)) (node (node (lf 990879889489084556) (lf 12885450816) (lf 990879889489084556) (lf 990879889489084556)) (lf 35738222026805) (lf 6778806307) (lf 3244315))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 15435956326) (lf 99517413499013) (lf 99517413499013)) (lf 98530627489893313900199942) (lf 68727060930667)) (node (node (lf 82209907429036952849055752) (lf 100065759117336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125901) (lf 123709085524113) (lf 9224480056518695862450)) (node (node (lf 2214797321) (lf 15302230116) (lf 2214797321) (lf 2214797321)) (lf 1482805) (lf 68725718491165) (lf 140204578693311)) (node (node (lf 12819095707) (lf 1597519) (lf 12819095707) (lf 12819095707)) (lf 69823350956087) (lf 13134568226422339960868) (lf 3457321))) (node (node (node (lf 22541129293829) (lf 3441021) (lf 22541129293829) (lf 22541129293829)) (lf 100616656707747) (lf 1044949476249747592) (lf 1135037413930401964)) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 122609976631495) (lf 17114783927)) (node (node (lf 10404368998033204142098) (lf 126455917625396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 65424633159703) (lf 69825498701855) (lf 141304291655872)) (node (node (lf 106113677910169) (lf 13422420040) (lf 106113677910169) (lf 106113677910169)) (lf 105015911309487) (lf 108203214782563847118569510) (lf 3359035))) (node (node (node (lf 7379382255801213173892) (lf 1409031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 57727649128487) (lf 1679437) (lf 62129856913457)) (node (node (lf 83418980732527781374738436) (lf 138548935098396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62126769446959) (lf 696393) (lf 17114816747)) (node (node (lf 85835946946058649289785356) (lf 12214730806) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1107989974220062870) (lf 12986944728738600452128) (lf 3514795)) (node (node (lf 1335331) (lf 15301640271) (lf 1335331) (lf 1335331)) (lf 1441187619047702560) (lf 7047274569) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1695856) (lf 11208532131) (lf 11208532131)) (lf 141300197744801) (lf 7047258185)) (node (node (lf 112711552868493) (lf 12483354682) (lf 112711552868493) (lf 112711552868493)) (lf 92919941079177) (lf 14027432133) (lf 13577312605488242360368)) (node (node (lf 99516339658901) (lf 102265856147496) (lf 99516339658901) (lf 99516339658901)) (lf 11216124826914795094032) (lf 794649) (lf 2072701)) (node (node (lf 121506840682651) (lf 109963645616186) (lf 121506840682651) (lf 121506840682651)) (lf 94905178124558541550665754) (lf 141302345474257) (lf 3211535))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 99517145063587) (lf 138552827412566) (lf 99517145063587) (lf 99517145063587)) (lf 55531042086981) (lf 7315742763)) (node (node (lf 1433735) (lf 15301927012) (lf 1433735) (lf 1433735)) (lf 129205167038635) (lf 1712335) (lf 2007219)) (node (node (lf 118208171548823) (lf 12215222326) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 16846119067) (lf 14093884496544902529118)) (node (node (lf 2214846487) (lf 12885590080) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 15772475619) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 139654889193596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1646665) (lf 13429734148749317144652)) (node (node (lf 11879456905) (lf 109961363914776) (lf 11879456905) (lf 11879456905)) (lf 1062946280693907620) (lf 14698602707) (lf 2023543)) (node (node (lf 720660063086346376) (lf 100067638165556) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464594523139899412) (lf 139103322218701) (lf 9445881521099733975230)) (node (node (lf 1318945) (lf 14362894422) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 9003074085041039229092) (lf 3375413))) (node (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (lf 100617059360931) (lf 12175328519692063703106) (lf 69826572574767)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (lf 16040468655) (lf 999917328870719638) (lf 2056315)) (node (node (lf 120407060603027) (lf 105565330604086) (lf 120407060603027) (lf 120407060603027)) (lf 11437512784544503480342) (lf 123710025162911) (lf 3219847)) (node (node (lf 123705863938201) (lf 125357748158536) (lf 123705863938201) (lf 123705863938201)) (lf 140200551833775) (lf 9076870068535266394278) (lf 3350935)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 17047347326) (lf 11476983971) (lf 11476983971)) (lf 140750441922720) (lf 7584161833)) (node (node (lf 918828891648401540) (lf 13422362631) (lf 918828891648401540) (lf 918828891648401540)) (lf 792726454291169416) (lf 14832738501) (lf 974899)) (node (node (lf 810731505810817156) (lf 109962437656616) (lf 810731505810817156) (lf 810731505810817156)) (lf 106114751766697) (lf 6241869851) (lf 14020088513050138345532)) (node (node (lf 88521223348365) (lf 117660227125306) (lf 88521223348365) (lf 88521223348365)) (lf 102816351084699) (lf 1153045214564941984) (lf 3490065))) (node (node (node (lf 2483134469) (lf 3424613) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 15033303136) (lf 125906229436579) (lf 125906229436579)) (lf 112713432342661) (lf 15906726059)) (node (node (lf 927837191354318982) (lf 1106032) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 1712209) (lf 2023603)) (node (node (lf 6715326495144419672198) (lf 1597612) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170899) (lf 68725718605909) (lf 14093884494345342271550)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 59930430972003) (lf 3195173))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (lf 30239321546787) (lf 128107132035271) (lf 139104127590605)) (node (node (lf 14027202705) (lf 117657945423896) (lf 14027202705) (lf 14027202705)) (lf 1062946280693858444) (lf 6241820755) (lf 974903)) (node (node (lf 87971199107208) (lf 109963242962996) (lf 87971199107208) (lf 87971199107208)) (lf 134152566751380) (lf 1135030266232520908) (lf 141304359002337)) (node (node (lf 35736342732817) (lf 15302418532) (lf 35736342732817) (lf 35736342732817)) (lf 106115691405471) (lf 9003074085041038983332) (lf 3506485))) (node (node (node (lf 110511187370117) (lf 3506559) (lf 110511187370117) (lf 110511187370117)) (lf 6715398561535624495238) (lf 1925325) (lf 140203773485231)) (node (node (lf 29139004465171) (lf 13892812828) (lf 29139004465171) (lf 29139004465171)) (lf 12819226791) (lf 9076798001593970114710) (lf 8389615675)) (node (node (lf 120409073868947) (lf 12214460470) (lf 120409073868947) (lf 120409073868947)) (lf 100617327796375) (lf 9371954918371161129118) (lf 3293443)) (node (node (lf 106113677861009) (lf 139651399532616) (lf 106113677861009) (lf 106113677861009)) (lf 9371810785588751548574) (lf 9076870067985174806694) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 15435874388) (lf 29139809902627) (lf 29139809902627)) (lf 565315) (lf 128108608430249)) (node (node (lf 647185) (lf 1695879) (lf 647185) (lf 647185)) (lf 1044931881915957384) (lf 14832738445) (lf 811091)) (node (node (lf 30238650343447) (lf 117659019165736) (lf 30238650343447) (lf 30238650343447)) (lf 797232803100295312) (lf 14967087323) (lf 141304224653533)) (node (node (lf 720662262378037388) (lf 12483166266) (lf 720662262378037388) (lf 720662262378037388)) (lf 1126004372998078618) (lf 1859683) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063557) (lf 15301738596) (lf 99517145063557) (lf 99517145063557)) (lf 1026930679425286276) (lf 9224444023324234498218)) (node (node (lf 5435957257) (lf 92369177608216) (lf 5435957257) (lf 5435957257)) (lf 130304007577771) (lf 123709085556937) (lf 1859795)) (node (node (lf 1677910037) (lf 1409108) (lf 1677910037) (lf 1677910037)) (lf 12550824099) (lf 68725987057693) (lf 141304358887647)) (node (node (lf 12819112095) (lf 13422362691) (lf 12819112095) (lf 12819112095)) (lf 69823350956091) (lf 13134568226422340206660) (lf 3309863))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (lf 88858040197222780681601030) (lf 936859236700815496) (lf 1135037413930598604)) (node (node (lf 1812111379) (lf 10201464856) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 12544200348022960848916) (lf 7986667575)) (node (node (lf 32437539397651) (lf 117659824472116) (lf 32437539397651) (lf 32437539397651)) (lf 1499191) (lf 1135030266232406172) (lf 141304291885280)) (node (node (lf 88521357631641) (lf 1597552) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117047) (lf 108203214782563847118798918) (lf 3424567))) (node (node (node (lf 110512261177481) (lf 10470088732) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707295297670) (lf 1925315) (lf 1144045712696787118)) (node (node (lf 29139004465157) (lf 125354795368476) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 712729) (lf 16980599019)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (lf 1107989974220161190) (lf 53332690051105) (lf 3416479)) (node (node (lf 8265006124671624773784) (lf 14362992726) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1581121) (lf 57731273498665) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 123159664394326) (lf 55528894308389) (lf 55528894308389)) (lf 1728707) (lf 1925227)) (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (lf 96218878664867) (lf 663631) (lf 2023669)) (node (node (lf 87421443301523) (lf 11275206696) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 14967070931) (lf 1153060609606910172)) (node (node (lf 990878240020267148) (lf 13087801408) (lf 990878240020267148) (lf 990878240020267148)) (lf 35738222026781) (lf 106993846205060452603936802) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 138553901154406) (lf 125906229502117) (lf 125906229502117)) (lf 127008023060679) (lf 68726792478821)) (node (node (lf 9731940489) (lf 102264782405656) (lf 9731940489) (lf 9731940489)) (lf 130304007577765) (lf 941365585509941392) (lf 16980549861)) (node (node (lf 88520954929301) (lf 15436447846) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 105180088500219139439820828) (lf 140204310388959)) (node (node (lf 14966579355) (lf 1695939) (lf 14966579355) (lf 14966579355)) (lf 69823350956079) (lf 125909316706469) (lf 3522857))) (node (node (node (lf 40133315338245) (lf 3473789) (lf 40133315338245) (lf 40133315338245)) (lf 127004935774371) (lf 1044949476249731208) (lf 1135037413527748780)) (node (node (lf 12013707411) (lf 11544002588) (lf 12013707411) (lf 12013707411)) (lf 7449600047) (lf 122609976631447) (lf 16577781975)) (node (node (lf 10404369013426501148690) (lf 12080513076) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437260579116744491030) (lf 105784551419033653416149022) (lf 141304157438144)) (node (node (lf 123705863954585) (lf 13893173320) (lf 123705863954585) (lf 123705863954585)) (lf 105015911309471) (lf 131407277777095) (lf 3391803))) (node (node (node (lf 7379454313395251101828) (lf 1409159) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920940892388331929636) (lf 5436448837) (lf 62129722695761)) (node (node (lf 86321931657363) (lf 139648446742556) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 5704851481) (lf 17114816731)) (node (node (lf 85837127537679366701088780) (lf 138550679928886) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 9076653868811560468630) (lf 123710025212113) (lf 3547567)) (node (node (lf 2617548835) (lf 15302516836) (lf 2617548835) (lf 2617548835)) (lf 1441187619047604256) (lf 7047274537) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 16912449615) (lf 11476967587) (lf 11476967587)) (lf 141300197630113) (lf 7047258153)) (node (node (lf 95118293049477) (lf 12885426183) (lf 95118293049477) (lf 95118293049477)) (lf 128104447402149) (lf 14832771277) (lf 13577312604388730732592)) (node (node (lf 99516071190661) (lf 105564391079976) (lf 99516071190661) (lf 99516071190661)) (lf 97318524526761) (lf 598041) (lf 1711436586065690716)) (node (node (lf 86322065875085) (lf 12482895930) (lf 86322065875085) (lf 86322065875085)) (lf 105015911276699) (lf 141302345474209) (lf 3244303))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (node (lf 125905424130211) (lf 139652339056726) (lf 125905424130211) (lf 125905424130211)) (lf 55531042021381) (lf 7449960491)) (node (node (lf 1433759) (lf 15435874311) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 1695943) (lf 2056439)) (node (node (lf 118209782161559) (lf 12483657786) (lf 118209782161559) (lf 118209782161559)) (lf 12282405043) (lf 9224371956933029675162) (lf 14093884496544902529086)) (node (node (lf 4228128799) (lf 117660629778496) (lf 4228128799) (lf 4228128799)) (lf 35738221977629) (lf 15504007331) (lf 3178785))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113556504708) (lf 114912455614661) (lf 139104127639781)) (node (node (lf 14026940553) (lf 10201194520) (lf 14026940553) (lf 14026940553)) (lf 8707655931444491223180) (lf 14430134419) (lf 1040503)) (node (node (lf 720660063086346376) (lf 102266661453876) (lf 720660063086346376) (lf 720660063086346376)) (lf 1387141674136010772) (lf 123709890863261) (lf 9445881521099197104318)) (node (node (lf 35736342749213) (lf 15033172035) (lf 35736342749213) (lf 35736342749213)) (lf 96114251522628260181950494) (lf 8707908163813707907236) (lf 3391797))) (node (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (lf 127005338427555) (lf 1695949) (lf 69826438291503)) (node (node (lf 14161240211) (lf 13087506460) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 1108007568553951382) (lf 8523849851)) (node (node (lf 120409073885339) (lf 12214362166) (lf 120409073885339) (lf 120409073885339)) (lf 93696104730988573316399126) (lf 140202833862815) (lf 3227907)) (node (node (lf 106113677893777) (lf 126457259802696) (lf 106113677893777) (lf 106113677893777)) (lf 140200551833759) (lf 8781695141208057757862) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 14362001492) (lf 12013854883) (lf 12013854883)) (lf 1153027620231053472) (lf 7047028777)) (node (node (lf 918828892453707908) (lf 13422878792) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881915957412) (lf 15906480325) (lf 1007715)) (node (node (lf 810733704834072708) (lf 11274936360) (lf 810733704834072708) (lf 810733704834072708)) (lf 97318390276241) (lf 6376087579) (lf 1711436585126035516)) (node (node (lf 121506840682645) (lf 123157785346106) (lf 121506840682645) (lf 121506840682645)) (lf 138001260044443) (lf 9445746397716005126304) (lf 3178773))) (node (node (node (lf 2483200005) (lf 3457381) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 138553498501216) (lf 99517413531813) (lf 99517413531813)) (lf 125907571875973) (lf 16040943843)) (node (node (lf 1187857) (lf 16912539772) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 101553901350691461298487368) (lf 2056419)) (node (node (lf 7895918115861830975622) (lf 13423181896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550856883) (lf 68725718605853) (lf 141304358985967)) (node (node (lf 6375596055) (lf 12885819456) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 57731139264549) (lf 3211559))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (lf 30239724216359) (lf 114912455614601) (lf 139104127590573)) (node (node (lf 7674638256168252833928) (lf 123155503644696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719403) (lf 5704933397) (lf 8523800679)) (node (node (lf 87971199090824) (lf 12080242740) (lf 87971199090824) (lf 87971199090824)) (lf 1098977826827436180) (lf 1008927827197264028) (lf 141304359002305)) (node (node (lf 53330676293661) (lf 15435874371) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117051) (lf 1892455) (lf 3522869))) (node (node (node (lf 110512261111941) (lf 3539327) (lf 110512261111941) (lf 110512261111941)) (lf 8486285992611741450374) (lf 1794255) (lf 140203773452463)) (node (node (lf 46732801122323) (lf 10469670940) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 712789) (lf 8523833435)) (node (node (lf 981871590655615122) (lf 13893025846) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 9371950412022486253726) (lf 3318163)) (node (node (lf 123705863905425) (lf 688207) (lf 123705863905425) (lf 123705863905425)) (lf 9371810785588751483038) (lf 1908841) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 917588) (lf 55528088969251) (lf 55528088969251)) (lf 811075) (lf 128108474212521)) (node (node (lf 647199) (lf 688135) (lf 647199) (lf 647199)) (lf 1044931881915941000) (lf 15906480269) (lf 811059)) (node (node (lf 47832447000599) (lf 123156577386536) (lf 47832447000599) (lf 47832447000599)) (lf 864788446912544912) (lf 14832853203) (lf 9445872513900345131228)) (node (node (lf 8117288054694580748428) (lf 138550948364346) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1126004372998013082) (lf 6913040483) (lf 3293463))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 138553766936676) (lf 125906229469349) (lf 125906229469349)) (lf 1026932878448541828) (lf 1941613)) (node (node (lf 3288604689) (lf 11543969816) (lf 3288604689) (lf 3288604689)) (lf 95119232770189) (lf 114912724066449) (lf 1859763)) (node (node (lf 2214797335) (lf 14362706006) (lf 2214797335) (lf 2214797335)) (lf 12550824083) (lf 68725718556749) (lf 141304358887615)) (node (node (lf 14966595743) (lf 13423370312) (lf 14966595743) (lf 14966595743)) (lf 35738356211759) (lf 13134568226422340206628) (lf 3375401))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 1135037413930598572)) (node (node (lf 1812127763) (lf 138548666662936) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 1761367) (lf 17114783975)) (node (node (lf 50031738724379) (lf 123157382692916) (lf 50031738724379) (lf 50031738724379)) (lf 30239992635415) (lf 1826911) (lf 141304291885248)) (node (node (lf 106113677910173) (lf 16913031292) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117039) (lf 108203214782563847118798886) (lf 3473719))) (node (node (node (lf 110512261243017) (lf 11274616839) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 1925339) (lf 1144045712428351662)) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622121) (lf 794709) (lf 16980599003)) (node (node (lf 51129505521691) (lf 125356540198966) (lf 51129505521691) (lf 51129505521691)) (lf 1107989974220161174) (lf 6510338081) (lf 3449251)) (node (node (lf 8265006124671624773776) (lf 15033172047) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11806208975238779502624) (lf 7584161895) (lf 3260743)))) (node (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 55528088969221) (lf 125358687682646) (lf 55528088969221) (lf 55528088969221)) (lf 1859779) (lf 7449976939)) (node (node (lf 1302673) (lf 15033171975) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 647239) (lf 2056437)) (node (node (lf 100615582834835) (lf 138549740404776) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 16846151899) (lf 1139548161054703836)) (node (node (lf 990879889489035404) (lf 109964048269376) (lf 990879889489035404) (lf 990879889489035404)) (lf 68723839311931) (lf 15504023779) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 139653412798566) (lf 125905692565637) (lf 125905692565637)) (lf 7896134315035445444742) (lf 68727060930661)) (node (node (lf 10805715085) (lf 105563317338136) (lf 10805715085) (lf 10805715085)) (lf 130304007577741) (lf 1008921229322190992) (lf 16980549813)) (node (node (lf 84122774184073) (lf 1409136) (lf 84122774184073) (lf 84122774184073)) (lf 1387141674136125476) (lf 139103322218715) (lf 140203773386943)) (node (node (lf 12819095703) (lf 688195) (lf 12819095703) (lf 12819095703)) (lf 69823350956063) (lf 134706081112293) (lf 3195179))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (lf 100617059377319) (lf 647245) (lf 1957999)) (node (node (lf 14161191059) (lf 98966515908636) (lf 14161191059) (lf 14161191059)) (lf 11879702699) (lf 118211661586583) (lf 16577781943)) (node (node (lf 102815008792731) (lf 138550545711156) (lf 102815008792731) (lf 102815008792731)) (lf 11437512784544503578662) (lf 123710025195735) (lf 3162371)) (node (node (lf 123708011454623) (lf 13422461000) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866551) (lf 131407277777063) (lf 3440955))) (node (node (node (lf 86321394720901) (lf 12080701492) (lf 86321394720901) (lf 86321394720901)) (lf 10920940888539839889416) (lf 6241755205) (lf 62129722695729)) (node (node (lf 99516071190675) (lf 11544100904) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446953) (lf 696345) (lf 17114816699)) (node (node (lf 85837127663781805736230924) (lf 139650191573046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1531963) (lf 141302345490653) (lf 3383707)) (node (node (lf 2885984291) (lf 15435874383) (lf 2885984291) (lf 2885984291)) (lf 1441187618913386528) (lf 7584161893) (lf 3260747))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 16913129596) (lf 12013838499) (lf 12013838499)) (lf 106115624206496) (lf 57731139051561)) (node (node (lf 112711552966797) (lf 12886007872) (lf 112711552966797) (lf 112711552966797)) (lf 97318121824393) (lf 15906513101) (lf 1007735)) (node (node (lf 99516339626117) (lf 11274838056) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783085) (lf 1794139) (lf 1711436586065690684)) (node (node (lf 121506572230805) (lf 13893058618) (lf 121506572230805) (lf 121506572230805)) (lf 105015911211163) (lf 1153045214564942032) (lf 3260687))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 125359358771296) (lf 99517413499043) (lf 99517413499043)) (lf 97926090784102505085681668) (lf 16040960235)) (node (node (lf 1695903) (lf 15436144742) (lf 1695903) (lf 1695903)) (lf 129205167055019) (lf 1827023) (lf 2023651)) (node (node (lf 118209782145171) (lf 12886310976) (lf 118209782145171) (lf 118209782145171)) (lf 12550840499) (lf 1810525) (lf 14093884496544902398014)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (lf 68723839311925) (lf 15772442787) (lf 3277089))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (lf 8412526040113757855876) (lf 128106595147973) (lf 130307900350637)) (node (node (lf 11879587985) (lf 13892780056) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907596) (lf 14698569875) (lf 974951)) (node (node (lf 87971199107220) (lf 105565196386356) (lf 87971199107220) (lf 87971199107220)) (lf 99517749035156) (lf 139103322218653) (lf 9445881518900173848766)) (node (node (lf 53330676293663) (lf 15033983072) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405495) (lf 9003056068993060733092) (lf 3424565))) (node (node (node (lf 110510650499205) (lf 3441023) (lf 110510650499205) (lf 110510650499205)) (lf 127005875298467) (lf 1679555) (lf 140203773485287)) (node (node (lf 7748434236364146507923) (lf 109961632350236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 1108003719927611542) (lf 8389615723)) (node (node (lf 102815008776339) (lf 13087719478) (lf 102815008776339) (lf 102815008776339)) (lf 105015642841255) (lf 140202699612375) (lf 3252619)) (node (node (lf 123705863938193) (lf 13422690376) (lf 123705863938193) (lf 123705863938193)) (lf 7084410014100092207262) (lf 9076843046387410583718) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 15033172052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1153027620231053472) (lf 128108608659657)) (node (node (lf 253969) (lf 1695751) (lf 253969) (lf 253969)) (lf 8560081976655523119240) (lf 13758931085) (lf 1007699)) (node (node (lf 1237015) (lf 13892911144) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 6107586587) (lf 141304224768237)) (node (node (lf 121506840682637) (lf 125356808634426) (lf 121506840682637) (lf 121506840682637)) (lf 855786745484361882) (lf 1153045214564843680) (lf 3211543))) (node (node (node (lf 4630683653) (lf 3539301) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 139653010145376) (lf 95119098552453) (lf 95119098552453)) (lf 125907840311429) (lf 16846282987)) (node (node (lf 2214731785) (lf 17046757502) (lf 2214731785) (lf 2214731785)) (lf 97318390292645) (lf 101553310987325458780586000) (lf 2056403)) (node (node (lf 7896026205551422750854) (lf 1409103) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388643) (lf 68725987057749) (lf 141304358985919)) (node (node (lf 10805829787) (lf 138551351017536) (lf 10805829787) (lf 10805829787)) (lf 35738356244535) (lf 59930430971973) (lf 3227943))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 56628540153895) (lf 128106595147913) (lf 130307497500845)) (node (node (lf 1204243) (lf 125354526933016) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 51132995624981) (lf 8523800631)) (node (node (lf 1269787) (lf 13893009460) (lf 1269787) (lf 1269787)) (lf 1098977826827436180) (lf 1135030266232520860) (lf 141304358772929)) (node (node (lf 53330676293649) (lf 15436636262) (lf 53330676293649) (lf 53330676293649)) (lf 106115691372719) (lf 61029942616163) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 10200743943) (lf 92919001391241) (lf 92919001391241)) (lf 8486322021408760414342) (lf 1925327) (lf 1144045712696983758)) (node (node (lf 29139004497941) (lf 117658213859356) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 794711) (lf 8523833403)) (node (node (lf 981886983818403986) (lf 12214501430) (lf 981886983818403986) (lf 981886983818403986)) (lf 135802505322663) (lf 1843297) (lf 3326211)) (node (node (lf 123708011454617) (lf 1695828) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588483047582) (lf 62129454243941) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 16912449620) (lf 55528894275619) (lf 55528894275619)) (lf 1614019) (lf 128108541542600)) (node (node (lf 647215) (lf 1106004) (lf 647215) (lf 647215)) (lf 1400875) (lf 8707854109071898083468) (lf 679987)) (node (node (lf 84022336846697872777953286) (lf 125355600674856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 864788446912512144) (lf 16846135515) (lf 1153060609606975724)) (node (node (lf 990879889489084564) (lf 139650460008506) (lf 990879889489084564) (lf 990879889489084564)) (lf 1126002723126591642) (lf 7181475939) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (node (lf 125905424130181) (lf 139653278580836) (lf 125905424130181) (lf 125905424130181)) (lf 1630279) (lf 62129722712165)) (node (node (lf 5436088337) (lf 98966247473176) (lf 5436088337) (lf 5436088337)) (lf 130303739125925) (lf 123709085556881) (lf 1728691)) (node (node (lf 2214797333) (lf 15033794656) (lf 2214797333) (lf 2214797333)) (lf 6863008549520194945170) (lf 68725718556701) (lf 141304358756543)) (node (node (lf 10671579287) (lf 1695811) (lf 10671579287) (lf 10671579287)) (lf 35738356211743) (lf 13134550210374361710628) (lf 3408169))) (node (node (node (lf 13745036271621) (lf 3416479) (lf 13745036271621) (lf 13745036271621)) (lf 96218610196643) (lf 1044945627757707400) (lf 1067481769849749676)) (node (node (lf 10134659219) (lf 139648178307096) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 5839052823) (lf 17114783959)) (node (node (lf 10404224882845128286226) (lf 125356405981236) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307581975) (lf 69825498701915) (lf 1157564759124213952)) (node (node (lf 123705863954589) (lf 17047249022) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117023) (lf 108203214755541699262988326) (lf 3522871))) (node (node (node (lf 6198790635083801870468) (lf 11275395112) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663461) (lf 1053962173398220994) (lf 62129856946281)) (node (node (lf 46732801122309) (lf 10469900316) (lf 46732801122309) (lf 46732801122309)) (lf 62125695688745) (lf 6510256153) (lf 16980598971)) (node (node (lf 51129237069837) (lf 126456051843126) (lf 51129237069837) (lf 51129237069837)) (lf 1107986125593821334) (lf 6510321697) (lf 3482023)) (node (node (lf 8265006124671490523280) (lf 15034081376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1441187619047702576) (lf 62129454243881) (lf 3162443)))) (node (node (node (node (lf 873787397950718084) (lf 3408225) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348921001831055364) (lf 126458199326806) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1613893) (lf 7315742819)) (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 778319) (lf 2007267)) (node (node (lf 118207768879251) (lf 139649252048936) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 14967070875) (lf 1153060609204256988)) (node (node (lf 1302559) (lf 12885549120) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 15772459235) (lf 3391773))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 16912449648) (lf 125906229436549) (lf 125906229436549)) (lf 8486430125394151096454) (lf 68727060930637)) (node (node (lf 11879456909) (lf 10201096216) (lf 11879456909) (lf 11879456909)) (lf 130303739076749) (lf 1728595) (lf 16443547829)) (node (node (lf 88520954929289) (lf 16912842876) (lf 88520954929289) (lf 88520954929289)) (lf 1387141674136125460) (lf 123709890977949) (lf 9445881521099734106334)) (node (node (lf 14966841503) (lf 1597524) (lf 14966841503) (lf 14966841503)) (lf 69823216705591) (lf 134705543946405) (lf 3309867))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (lf 127005338443943) (lf 745551) (lf 69826572574827)) (node (node (lf 10403111059) (lf 100066027552796) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 122609976533143) (lf 16577650871)) (node (node (lf 120407194837147) (lf 139650057355316) (lf 120407194837147) (lf 120407194837147)) (lf 11437512784544503578646) (lf 140202833862875) (lf 3187075)) (node (node (lf 88521223381137) (lf 117661166649416) (lf 88521223381137) (lf 88521223381137)) (lf 140200551866543) (lf 131407143297191) (lf 3522875))) (node (node (node (lf 95117487743109) (lf 12214255623) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331929608) (lf 7315497029) (lf 13577312605488510992464)) (node (node (lf 99516339626131) (lf 98967321215016) (lf 99516339626131) (lf 99516339626131)) (lf 62125695639569) (lf 794697) (lf 16846250171)) (node (node (lf 88521223397525) (lf 105565599039546) (lf 88521223397525) (lf 88521223397525)) (lf 34638710399003) (lf 123710025212065) (lf 3227913)) (node (node (lf 6644080675) (lf 15436734566) (lf 6644080675) (lf 6644080675)) (lf 106115691323553) (lf 62129454227529) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p2477559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185457d8b0296af0f4c36c87409607184c30a8b5d06162c0c5ab8aea96bb2d14581cb5d14212bee570830b16062cdc57d84f513ee02ac5abc1d907a2101a59bc4f5113d2bee5708afa96072b845a28afb95f613d44b98a29063616545ab4ae586160a54149805115ca2c0c59b8b3504be2d725b0c01f16bf105c20c845696bb25bc5098b5b86362d662ca85f116af0d0453e85b695cb0c2c1498051052a08c45728b3696ab1b2c5a9c31b06b92d4623289bb0946129421a845495cb0a4c5708b3504be13d4514897306360d043e4884315ca16542f8882d0b6d2d2e570817316922c640288b4a969f104420383d30ea52d3616082c3092a02225a5c22d16322b84185814b02922cec0ec80fd003e095c10580ab058211940444b4992aa2d1e27a8950965f0f2c05545318a622cbc29b8a2c968b097459ccb39079e2d0e35583789683007c12c832f06e12cfe1708b3d836602aa59dc4170832119c4dd84bd08a52ce61e78370966f052c0ec8b3101552cd6184825d05252cce3bb87c89663128c25284588a6314c4597c17d0f421dd43e3880d06861a5c2694b2d821e01545944b2b8d8e2bb2594cb25124d2c9e18480aa964b2b84591c937161713d44994aef907a2b7642b88288f63088c1a44795879a0e4a122c3290691001612280048edb1db43ca435988b2115c2418434800b0164488808f0122015c02c825306b20014001800112361b842fa82550f621da43c983f589da04621abcadf06ab13d44884245811e024402b805904a60d541ac8357049202c4057805b004e009402a824507ea2bbc58788b7116a08b446188cf0c2a1afc46983fb0fce1dcc42a86e10bea23442ce85c30c6a193446a8add0a6e0ea43864aef804a009c05780b1011e024402b805904a60d5c1aa83f506b20924087805b00aa2bbc5858b1f13cd2c2e5858613163e29b451c4b0d8dae1392585c291163e2c2c495887b161a2482577c0550492009401380af0162023c048805700b2094c1ab835507ea0d6402d8aef0dc1091602a805700b60164124808f0122094c1ac8245118622d445e830b160e2c3c4674b2189de0462587cb1f11a52bde2f686130b6e1654468424580aa008c0128027015a015c02c80af021e053c124808f0122094c1ac802106aa2c3c57b83410f8e1dd43d08244963f17f43704aff8876179a122c24515fb17b4370424586720a44149824513362684443892704420abc182801f0156268c0a5814903b606cc06d89a7071e14c44bf839f02f90916185824495ef015402d824915fe0154056805b021e2bdc57e8afa962b1e3c428879695fb18541488293046221ec4988afd124d2c3e58788b5117a2c6445b4b0f961e2c5258ec32b01fa0d2a58dc34b0d42039a58cc30b045a0a2a58bc93d061626b258ac93313460c2c145822d12a12c2e116895a848b16a40b989271616091400c810d02912c3e5878b15045a251c27a814b03de255258ac28b06160c144d08887162702ac588c4f50296076c4d34b0f924e2484495887b16162c3653080fd02912c2e498887b15fa0a2a584c6bb0c9a1c5a583c2310c2a0a3a1fac3a507ea0cec582c7c10fcd2bde57f8af716072844580c23112652bde57b861505212bfe4ce89e3125a0c2c118828a87eb0e941fa4afd861202ac0ec814a95f713d45724af990a21ef257bc9a915ee24e256ec9dd15ba254257bc30b05152bd635e834895272a4c3cf4aef95ee2bd45774af78bda0a4257acaf512ae08c44904af595b22bce116893895e326fc00f4aef929608d44f14aed8bea1b82575c89713de02aa574c84d10552b9e4c08883003d2b7e56f814a95cb052c571c9a903de289a570c1ef02952b7e48281ef12292b765088ad912212b6e35e8a1695b3185411a829095af1b5c39f4253800a000c000811704a61e4c41c87b095ab218439247b595061ed2569c1bb02d92b46431883a959f0264231878310a21fe2566c6f10e2d2b2e54783fc9043208c4104ac9951a20f255bcac710751f5e55b88608ef71dec3eb4ac790c62182562c59d0c22178a561c32b0652007a560c1c907f92afe2aa8722957b081c55dc331003d2ae643387d3909a1f4a55bc8630fc92ad62a2853f08ed2ace3bd87cc95631a643848845155f218c4294aad8a6e1c22555c4ed13b92aa60f680aa954f211434c4aa58da2175434a83608f130204165477181321dc43c44aa382ce007a550c20b04e52a7e0ee81f101552a76538885895370c7419f4a9980aa033254bc2cb058e08141564a95951e0fe2549c8570fcd2a463848a8f8fce2a3642b885495171b1c3704a89904e2a1e4318830950b1f94541c8630f9d2a0600580990ec221443c1476580161d9c3b24a7f8b6a29f63e48a7b908620b253cc31b067d1fbe3bd87ee94ef14f42a1847694eb002c231876510961fea539c4750aa129c63ba87c694df1bac3834a6d8be21b823e0c8570f890c0e04c83030f02213c3e04a6b845a0d22534c387058d299e37c86fb08ed29960f381d70155298e0f4840c94c3088c119801e94bf11cc00f4a5d81fa007a52dc5410a9211da52bca5714b313bc27f89de94af286c27889e094ab13bc28188ca94a728342778a0e94a325dc2fa8978949f28a42fa8a2a949b292c51885f51465292e2fe85f1147129264ba85fd12f1291e1a4834b148b03f40828223003d) (ReplayFast.packedGroup 6 0x43c02a8b831766251c46e8bb783c2052a5dac8e315c223c25d9c005021e01543b387cb0ef220442878ba991da1e665d4814a8ecf001402b808f004e0094001800116c60d0408b831d0f22055c3b3879887eb001405880af00ae023c287880b0ee61f9c001800107f60ebc1fa450f800a015c04780250052000c00084ed02321e3c3b1879702b2143c28584d29707016c5c1894b00b62ecc4ee4b83976a17b43098b83151625625c1cbb317052ed608780550296052400280ad00422d7c5988bb510fa237407d81d3003e02ac5968920976b01540878005015a00845d98b5f0296052444b88ed01f6074c00f8aeb165a24ca5d9c005016202bc02b808f004e009400180010bae0e641fac1570f2e1d8c3c783f497630e644924baf958e214a5d6c3d507ae02aa568c29304060a52418cad110612eae1e38374975307844d14ba784ba02aa5d2c3a711a92e8e14f82c297430e9c49f4b9f83c6052a5cec39317370cd4199801e97330e5c1c98b9785ce02aa5cac22505212e4e2b084e88efb2d9c4804005800a016402a810f00ae22cc3be8356972316742e04b8f89da244a5c6c227069d2e2e58f8916971308ec5c2c64d0b851df602c80050efa23fc02c80051212008443b80571166043c02a8025015e24440a480fd003e2b0c058802317092e1e36386c9123210ec4894b858f2624745c0c8fd15271af43fac22706911e4e1d4853707fa2a4c0be415b90ae1e7a002c02100ae001443888c10f2622dc561815b0fea0ea445a88d516ff08b457a4b698db20f941ba47f5800a015c01280af02b62324010887111821e4c45b8ac30162008c3fa88b496471b1c36488d10876232a522c26105211fd611683fd0fce1dcc3cf817d0a6e2bd446a47938efa056a002c15b000a1df61d280b1015e009c01285d7868a2dfc3e245818de21c5226bca3f14821bc432686bb0e2910e636a8742800f2a4c1fe4005800a016c02b8093011e009c01480070006000452285ed0b02252c309861512b2255c36385950b6e209c3be88310bae135c08c84390f2620e43fa4581948a17b402d8581111a184c54588a68b032914087805b015a01540108581136a276c4ee84f513c20b76561814b0292076c07e80ab003e298412b828b05ba083c2d085a50c2d160602a810f148a185430985ed015a00840a58b2316d2105c20c841b137e2cec229858109c613b44e14b698296052407e822d003e2d445b48b8109ea2e0e5458a1297032a2c5144b6983b62da40554b239256043c02a814b148a185459181db029203f405680211586007c5308b510156095c14582dd041e1a7c5234b7f8ee61f9c1fe4b5188ca128c252843508a5291602d805500422914444805100a621f44468ad906b12916087805b015a01540108a4512962af64ed89b50296052407e801f14c2277414884f504ae2dfc4f04a45800a043c0568027005201540108abd148a2d425bec4ed12a52dd621d86db09cd2d460a58b5112ae253c4a4895106b213d421b895503b602ac182829304ba097c4a18b7d12b12d464a78231052a254418284f50156076c4aa4a898d921b82522c22d052a2d7c5448b7514892af601080550052009c056810f000a2af44908a898b522d440a5814901fa2d7c530801f0522095c5448b7f83b602aa544c5a9003e0d6412c825b086e2dfc27a8a130d8e2a225bfc97314522df63658a898be216545ae8a890bad2af60ad810f015a015449083f3157a291456c82df062929164fd8a1109ea289c0a5814903b6291405582df05212dde375870896eb2b0c35f83488d1f134c347870895f7177c3a44a4592ae272c5224abd8526014414a814901fa2d7c530415b800a043c02d8057015a009c012802900aa008457d88c3118221c445e8b7502b617b4309861511a6234446786c70b2a2d74413882d0efa1ddc41887c90baa2d8c33088b911ae0f4c36c837906ea096455d415b80ae2bec45e8b770616008402a8029004a009c056805b021e053c5ba88c710e223041498295040608c44678b5b01562c3c45c826107a2056c1cf88bb157a2dee1ba86a507252c3e3658b0e82b7015c43880af011e009c01280290046000c00088d104e62d741a9882b105a045c3ba87770f1e1e843e4876302fa0d0c3cb850b063a056a5adcb3504be22e45ad88d096f3131427688ca96ef015c57d88b496eb22f446388711182230c0b988b715862dbc30988b506162c641168349169a1a6c1728aa101560f441ba4b739086216a5b8c75108212dbe45a830b045a0a52596c221060a095c1474afb804201540148025004e02b40878b2d15f6016c4ce800516212c4e27689a496232dac58885ed0c2618544d689ab135216543638b5d104e20b43be877710621f242ea866113622d8c4b18b1313452db612c832f06ed2c4e19c8887134205cc27a89a7029605240ed810d01b602ac5b683e306e12c464d18b6b110e2684589823113522c44055830505262db612f825d13562d6c4b14b6b910e26844cd8947134608b427a89a7029605240ed80fd0156007c5b4c30516cb095c1454b13910e2684148829505be2c4a57dc10f00b6015457d8b6513b92d9e36586e096cb13d457089e096c70c6c1a04b5d8b2a17c42db4a5d86162c641168ac3169a0d1c1058a5c95f72cb408780ad004e0094014805500422d2c57285ed0c26)) (q (ReplayFast.packedGroup 6 0x2b405780b10002001c45b818b1052230443883fa937f16842e148298d7a21c44608ac3118e22c41cd84f5116a22ec466822d0dee0d3c08480dd16360e4c1cb829d054602ac53b81bf0e3a149432884768ff317b430a88d3119e18f457b8aef0d091e663fc84628317000c02b88c900ae000c0108055004600a40128027015a02bc058810f0002016c461818b02f222c40038799116d207e19183af07051e7e46088cf06b22d7421d88d08f3321c44608ac317761a8435f88cf07fa1f9c2768773119620a45ba8b5d11a10fee56186bd1775062e3cf87730fce02bc05883fc800f231c43888c10a1e22c42eb83a70732235445d88b517361bdc0c5815d000e02ac2f6829d16ce22e416ec3d90721062e46088711736231c1cb8393173a0a743f380ab0ee60f6c3e28b631171001e0ae816101562cb400f4003821e016c05680550042001c001818b0206050c0f081e316ca268a0c5c18b136a22341fd899c83172b940c584f5134626fc52e8b248317062c19c8ae116d6249a0c5c339176a269c5a58b248007001c087805b015a0154010800313ba22344ed89b509ea278416e8abc8007001c08780551642000a0abc4f5126d023e36c8374800701540878007015a00840488003011e21cc1cd83a910f6220c456822d022f0c9c57a408f811e23945618a470d3a1af447c839d11b6207c470408f829203f40a5839b0752023c238898113aa0c9c37b8b4d02da202a047cac3148e1a7435e8995103e24fa001c055000e00040578027004a00a4011802100062224028805310e62b640bc88a306b21e843098775114e20ac5ae4003800202c405780250046023c00188ec811f008402a810f000e024400080b1015e02b40128023011d02464dd8b10811f052407e814b00062394530801f011e02ac0ed84f511e1023e12b828b060a236a003c001021e02c4057805b015a009c012802300aa008404789b5111a252c0ab899d000e239c0f0814301f6007c496830b04422b4414585ed04b22d9c4b44007822e260c4ce888d13b626d40a581d901562d144b4831b000e0eac048892c82af143c473818b1306175c4da888d1736276c1d389e9125a1bdc0ab814301f6007c14f8221030a0e5a0abcb9b03a6202c0558305053a055a0c5c3990bad023e047818b0f312e0e1ef83e101551e6602a810f173e052c3cc81e116cb13d44d34b518e962aee2b086d70e851d8e1978aba82af05840c08156830b05740c2876301552d260ae80aa967719342e186ad0b3e296c38e4b2f84420a2a0bfc6f7029605240bf880a8317023c0108055004a009c05680af0162043c0c58b9f16912ca62f68b6696070a7c1cb415782ae007a407c1e302890cee37b86fd1485062e5cf85d7101e0e9c5cf814b0292074c07d818b16062cec19d8b11966218545a8433b9736052c0a4817f067624fc37b880a96070e644c089871762007c055822105361d8e18282c0811f000408780b1015e02b40138025004601540108763011e2ed427a8ba8811f008402a8023004a009c05680af0162043c0008763011e251c5a58920811f008402a8023004a009c05680af0162043c0008763011e2b964438ae1101f2cdc44b4117863a0e7c003408f804201540118025004e02b405780b1021e00043b1808f073e0eac5b2811713422b84298c9f709ea27ba08bc1170295094e1e48b2e822f2ca40a48ae5012305245cd881f101e1bdc4d781d901560a741e4838e811f008402a80230052009401380ad015e02c408780010ec6016402b8091011e05e43d087750f8e2d8c1a1825306320c745b2814b029214c408b8ae580360432298c93113422cc45708b0309ea27da08bc1170d4a1bdc29889231756249a298cb1115c22b942988b02822f207c4918117015607644934b6592fe2b844c684f513112d360d7880a96372e6c06c801f04420a7c1c88b4d03721d9a3b1c76311ba23ac43988e50bae0e9c1cc88f911c2236c37b881f9736052c0a4880b101f06bc06c80ab003e0c141108b6490170e4c1cb81b3172d1d8e287887d000625241cd8945173605240a5876312a11d9e18280aa8ec70e6c4a283a912ba1bdc4a784f5021a255406c81db1731143e1d2800582f200141a243fb94ba24b21fac69b0e310dfe1ee83748677052c0a481d3031603ec055801f054a0c140abc2210581045e12e83d906e1001e0bc833b000b29c43d04003800e05e2000c10f00b2015c02a800500062364459811711fe0004081890503c2050a000c05900060004488411780b2000c3b387cb0ef2204428789108007015c40f802100aa00a4087814f1706016c46180051162009c464850f101e1ddc41688c110e22b0c00180ff1635000e43888c11586298400f83490d7e233c57b8b5d0522096c4684001800a02c40578057011e000c000850f07ea202c08b87730f1e1f9c3b183fd07f61e5c1bf815697770d2c1a480ff14c1207e5c1810f00aa207c590c1030291207e0108005170623944398ac311da143c4058773103e1f9c002814f021e02cc05880af00ae023c02a8b21176a0ff41fa83fb06fe237c1d68b7b11c12ee6259859097671bcc37a847697072e0c02b88b70ece1f2c3bc88110a1e2322590c00300022ecc0ac87970ec61e3c5904bb38a1a142c2bc4b9d90e223042eb83fb074e0e641d688d511761bdc5ce4b83800a) (ReplayFast.packedGroup 6 0x1a7427e8a4711ad2ed611a83489753123c2e44b9d824e0dda5b8c39b16e12e66365897c8ff71fec2314b7183920fe25aecadd0f6d2d2e09284e68bff10842ff85b894b7037c5a54773875a0dca387cb5d0de2275c3798a0b0ee6296c2768a2517661abc356869d09ea13f45c08a2f11ae12cc0f185910e1e2dc25bcc6c714792d763788a7789f227aa3e2c6110b851dce378895f11f61bdc3788997073e03d418e84ed144a0cfc3e287730fce275c5058bb30de61ac43528b7909ea13f427c8a2f11ae27ac53b8b5d177226c40e183f9075a0ebc4be8b97824a0dd25bcc6f109da28943578b79170313f427c88d716b627aa5bcc6f10e1e275c5058bb30d5a1a7427c89eb16e31b8452085ed0bfa28dc5b7c4290b812dae09f828a96bb29dc0f78bb896b71b1c3658a3d12fa20560928b748ffb09641b94769902a118c3b487fc96b3021c1654b4d85ca082c1564b4b836e05c238ac6bb0d5a167c53b8714969310b42e347758f8e1f243ba877710b220b4385868d0b692cee15182c8965f08dc14885c30b8e123401b84309553076c5544b2d824a0ddc0a3814b00661d8a592c12506ed2c862ce86db0876183c2f34b1b8da2093c1ae43518c220a321a3c3470d460d42588c6eb075e1c1c54783f695ef0124025836095cb1b7436f8adf94262b362768a1e958716d43468706848f17cc127827a848309040088246957b124431584768fc307ac188840e8ebf0c9c1a4405f816e09ec14082d701321e043af87a51006074402f84ae878b02641e2878710721f8253ec237052120460da878d818e02aa07cc00b01f21d74427878c8f4308f4114801e8e531ca43d047f98ac61e7e09184e48e531e7c39488f10ff220444778a7d11ed2abe2ae8aa38986138253ec6db087617b447588e510e617f430588f311b216742f3825b04be23b427e88b100ea116422b84b9085a02ac00f8563098a1382530c121015520ae1dc83f690532abc3ec47f98ff223d2408c4ed11d91fe62fa88f68f97174439247a384c2179a3cfc79f0e5223c23cfc6e10f2623ec36186c70d921b2c47a88ef11be15843cf88b1024a13a421d87a191da13e4473479f89fa23b23c9c6c50dc11de606382e301551cae3af87f708c51ca627a88ec8e3f0c741cc833c8e3716542da468f8882184c21e45d78dca1c1a1a1c31d07420d0c54e87068a1f213442c43fb8e6a19ca1abc6270ce60bbc174839083ef10ec5ba86b30bcd07ce0f9809d03ed0b7639586870e510616377838082f31a2c348872681631a3434880598b6e29f419e405783c2078c4d34027909a2032012c7c70f961dd43bc885910221a3a011c30b165d008636783bf06bd001e0f78b7080071c6c34e871e800302c4057805900ae00940118055021e000c4598001123a244427a891515be2e7c3c988d88003008402c800310ee24240008ac300ae22cc0878055029203f45c0801e8003016402b80031166000408780af004e0094011805511fe001c48e817911b22e7c0bfc355122905e628783ab15be05e429987a10f461dd43bc87c710ba0d0c059c6910e11001e001805911fe015c4598001021e02c405780ad004e009401180550042001a02dc029015605741ed8392800f001c46c805b176e241202dc877121e24242eb839912062e6c0bf4029853a0b72003c50f06ad001614e8b48800700a40138057016202cc001805b11860154003818511aa1fe445e8b6f000905ee184840705d60a4a002c029004e015c05880b30006016c461818511aa1fe402b8003004201540118029004a009c05680af021e000402d88c3000e22f40c288d5116e23241fd8005116e1e7c41587750f4205ec29b88c88f3f2dbc30a8af7119d00161d58004830b015c001802110e223040c28ac30d7a20a20c2c0570006008402a8029004a009c056805b000e22dc45e88c710e223044618abd030a22c453088bb063a1e7c309861511a22d64467479f918221c446381851162298445d879f119129865cd8a608f3f061445888c711820c7445a83410f921ddc41684ed11962a8c566879e830b231c43888c1073e22ec45a8b9b04a61bdc1c88393053a0a7c0c24abd80ae000c01080230052009401380ad00b602bc00388b7117a231c43888c11186000400288b1157a18544678af7105a1ddc3e4834306320c7453088ba957b000c02b8023004a009c0578001116e00144588ae506322af2572c00300ae00840118025004e02b40578001000e22f445b80051162231c43888c114c222ec18e8abd86861f243bb882d1192015c001802100aa00a4013805b118e230446184ed11962a8c55e88b5159b08c459d4abd80ae00a427688cb00b6230c013805500421e7a551c6bb0f3d0fee45883fb1169298612986f707220e4c0b0815d003e0a940554a5d8e9a2b321fdc87111820c2c14a8ad1052608c400f88cf16b613b45bc88cb07f61b7c36d827287f7231c4388ad105262d6c05584ed03aa232c20383d1037e09cc0c5c43b09d5061655180aa800f015c00188c710e22304000810f016202bc0568027004a008c02a8021000e22dc561818b07f623541d4839d116222d445d822d14ba05840ae801f01560a7c12b8185041e1a7c1a74a5d845a2b0c1a48ac30d3a1a841cb829f003e03fc073482994d622d21fdc0570006232402b8003004201540118025004e))) (q (q (ReplayFast.packedGroup 6 0x32662b184e0985f1c0c61883ad08022ccc64b82530156322c0df81bd0b1e2b8422684e30dc213b4617860b1225325e25384a30b1d3256441898099272f2c42f87f10f9a1ca407a8a9a93032604604898a990b0c6c2768c7f190e3212635c70318d532465fe891e991f23dc52083ab01ea1b945fc4c8d98922ad40c382a3071d322e4bc8c8997fa240263ec5270636321463e8c8790a6218c3e788610dc22ff42f685fd0bea244c481891f1232245c3758021021e307a63ecbcb18f932164c98c2f077e2902048c7031862024420344e389c61aa427440918e0630c419c8c7101223204641c015009e0034026810d028932063818c7714e62eb41298c7f10be1fc43e68729075603d419f8a9b0636258263fc5271796312c4cb83ab18f71b94384409181222cce027804d15c1173e41c88768123151427683390e0631c41d685270122173c4b3896d12e225845d686eb179625f4429886310c21c94370865d0bda29443d5c6db1665173e27683ad0a4e1c0c18d8c2f18f6214c42f88630fe21f3c3ec87cd06ba2bdc3708bfd0bda17f42fa85cf0dd60e841c08a9b067a07f416980f704aa087c3d688510f55173e4c389811316240c4c880750b9d31ee5e5898713022eb44cb86e50e0a18f44c78c7b18fb2ff44814c7b8c2a2f12617c31b09da149c3818993188a288437583a117962904429885f10c61fc43e788610f9a0d7c3938c2f021e155463cc6db087613a2048c3390e0631c461883cd04a602445014c7788ca11b42a84c71986212e403880cd010201fc570814d01ae0432527cc6902ae30ec527830b18e21b2c6394c7581562f0e0ae838f053e0ac45e1819290731b2c5fe478790721e1a639c4f512e5293e3818c3b149e31ae618840698531d2433680aa949f31ac59b870318b22eb45cc86e109ea31842f68c29149d31ae381854f1862300404d809f061e01c404080cd090a152c28a85190a26064c07d8101003e31ac63886c30d961b1c62b8c4112ed31c627a8c6f922a31b65fe8a2a98d7088456880230582184c55043958c6a0b2a1c7c3950d620e3a5ccc6c5173131a627a8c6789fa2332632c21b1271318e18d8b1a98c313d42768a1a8a1f143c5e54c5f800a0b1a62ec51918b6064c0428b9a98b7145c28c839298b31194236854a98af1b24365897098ab02040c94c5389fa235c45c86e506362fe2628c0cd092602042a84435882e10d2627c4ed126931361e6840c9897260455a88e09893013c0268873101e21c2623c4ed12e1311645589d3140613b427e8a2111a630c46044c3b987624144b18c4396ce182c4d64c418876138261fcbfd135930f61a087b904f530ee4b184c116cd30e637f8476831302140c48b9b072d30de08f84e4981708c42ce85c48b9f302c61444c18bda221c4d0899b09ea13b427e89a7134a22f403a8c0b135617d44d644bf8e4e1c942aa85cf0d3212fc26089a5024a13925d3c37506e604845d34c35823a050a619c25d06e52fce3728bf2986307840f7854e985f28e427a84ed145628840f786e10bf6246c03a814b029a04940748a7914a130b62fa860913c92cb636d8b2c985706f40554c298db610ec610854b184f145428984e0984b098459088ce96f31b145bc4c2380ea052a605c6db08762abc6108459166611dc2bd84b90cd2302c2744c21891612142284c1f8db610ec2ce85e109d22afe32e8abe81231c0c232846d141615443628bfd121e01d40488c1d8202053260dc6130876115c270841f097e134a60cc3d1079e02aa604c74f0dae15842c784850972299c60447758eea0cf260bc6af0e7d2e4e36b8b92982b242455a88d8964f0c445934c1387c60f940554c118972163a607c88713421b6427c84ed133a269403a8561024a052c27281ed0d6e2cf2606c12502952cb61308b2c9817048c0554c09975a1d0a21cc4390ce1301e276858f094e15842b2889b01551d1e03780cc8e8b1d1c352874494e711ac5394c058d1216d2601c8d117f6230a2e5c5cb0d3e1712600c46708e2152a5ffc25f0cda178a5fec60b0dc1154e2ce85e08a9f154c234854e94fb01b453e4bfb84c22c825fccbf3067d2fde08784e497eb220c0554bf38f8e143c3844bf184420a7c1604bef853e083a5f6c07305251e8e34d869f0f452fae372872697d302040ef819c8fe7212c3f94be784c22f9603a829297c71a6c34f860f0bc11dfe425877e97c3139c27484c30ad52f7e3758bdd8a661c2247dc8fb074a26c25edc3a713612006400846297b32a141fc4bd7864e0d3a5eac21b0c020a025e9c24906f52d762ca85f3048e2d742da4bd1863a0e6419f4bcf86360d8259ec37706ea0bac59e4bcd86e20dd4141869b06992f2e1d08b7697930e745374bc78d4a0dca5e2c07503c205345688bc3820203ec00f470b8d221a543858bc1905a16d25dac07508ad2cce21d8aaf0bc2168c23b41138d7e2ed2088c11302222a02588c39d16212a6e1d08a9a8f732ccc3dc4bbf8dfe1c0423b4bbd8e0e2eee564868487970f2c0ae838e976f0c3c18380aa96e71c14416cb7310592ece31e870697031bc43878a1896df0eb420741bb837605c2387c70f176d1dde3bb87b88e1f1bc4357870f17021b82387c6f10e1e247c27c89eb13ae282c5d986ad0d3a17b43028a370c962dba5dbc6f1148f13b4512470f8de2275c38788af0d62) (ReplayFast.packedGroup 6 0x49443084bf0dc218144d4413f8122061c5338189110e266c3818c770a9e13f445e85ad155207b412e8ba706f21d8c09f822f051516b6048818714ce0624443899b0e0631dc53985ad174e0cb41978763045e01a4145825d06d60ab40a18039058116b62d6809094cf1b7c58945ad80de1306276814b024a26920c4c18711c6149c0c4897f063a1bac5e1418981220f744d884c103122412260c6c5187d062636286e109f213044ce418781222cdc0c481e90b5a0c2c183830f190a2ad40c384a9094e31643a78744830f1514293818714ce1d3c63a4a67981e2f2c42f87f10f9a2a6c07888c11166182c5fe87930d92235c4658a671575303e27e88d2830f07a4205857d1902061c0554ab583d216b4185830f190a2ad4254898718b21d3c36c86fd0e812f1609284e2956b07a42d6830b060e0c3c6428ab50672102c3a7857d190e02840c38bc5181d321e5fa80ab065a013c0288370830f04840e08187028d32162008c81192e3062640c04f009a13f40a5887097eb261c5fa45ad83d216b42034c759796217c3f887cd153603c446988d7165a22ca62cca0314162cb44874c0f932e240c596c60b0f252ad64e98993157a2ad22d6c3ad03d2149c2d6831d0dd60e845e5885310be218c3f887d90f9a0e0c54d814f01d203c40c98081165a231c4388c18965b05340a3804d024a306427689f28b5b0f1c2d6888389fa22ea2d6c3c7130e220c60c8703067231c4473418981222cdc4d0899b156a062459644bf8d8a1b8427c84ed0bda17ec4ce89a5183e26aa0c4c9a1166e221c0c482e114ca024429384bf061a030c4d689050c1616b44bf8bcb09da217c4d287f10f9a2a6c07484fd117a04940a245ad87ba1e4c4d844bf875a221c4d080910a4e304c05589b107b606fc0de86e50d8a25fc5e5831d10a613e427684fd10c626744d288bd108a218436f84e30dc212fc2d64c0180ea05325cfc4f909da26744d28075024a2e7a0c4cb371342266c55a809103122cb64d68b2d157a25fa596c9a113362ad42a280910a4e2f2c42f87f10f9a2a6c07888bd03c62cb44d886d914ce13b460789a5120a15845fe87490d8e199c4d54b2d910e266c04886c50f262ff42fa84ed120a26ac59689a4957b0cb43bac6ff05460e42287c50f0f8d062659b8091135a0eb44d0899b156a221c29f8527031218d455e8647135217f43c989b107ba304c4bf8081063a0e8416082110ee9062644389a11336149c0c4897f063a1bac1d08bcb10a6217c43187f10fb21f341c0833d052e08441614b3781222d9463a8b37061e0c1c3818c59180202ac60c81d518d232043a9840a99031b6409083750ec604040a34c7d9166086c4674c75966e02445b2870318b213d46308c69149e049402b8407029601c460c4c5389ea28aa628c29f003d16b621d89aa812302442d68c4589f224b2603c6ff0c4e18ac60387409877083435c4c078d560e42473c4f9130516b62d680910f0313e427e88c28b5b02442d685c589f225a22d6c7030f0230c461d80910a4e1b2c18d84f913b626d447389830dd60e845e58c9310a6217c2a2853f156a218c3f888450f9a1b8454d833d0bda03a426682110d32164c2d689e30c8e17142188085006e064c52d814491cf13e427689df06361c0c6188527188a239c5e186e30dca301c4f54c4589f226d444689db188a0c1c187825318e9311627c89db136a2ad444686cb0312191c4f38b1f13c5062655a82a30dfe06241634c3b8122293a21cc4390131293e27c84f513c11e9632e85ea8f0302442bdc4f9133910e63c0884f0f49024661d8a4f012210e42bd8c2f89fa22d221cc5270d161a1c3658439178607a446f457b8a4e15ec64984fd11720c6c45d8c0989da13f446588b1075603d45e18c530dc6301e3a783cd157515ee2bd85cf89fa22e22bdc57b0616301c2e788aa980f149c1858c8d061e0c6c0f4854506722f14603840b0e9e13b427e88d31176321c5e54bc5861e0c1c0f480ab04a605741c782a305622ad40c9801b0026042a2bdc57b09fa21c22bdc57b1301298e04f809d07e1260627e88d317fa22ca2bdc1e90a7e151429387030af62ccc4c08c0714c61d3c27684fd11a6235c46088cb11761b945e583bf1789301e1d68bad09da13f446988d71182232c45d86e517962f16429886310c21c94370865d0cc217b43d588d0966713f446349818a7e07a42bd8253080d15ee25c807318a102462938703186210e4048892b10f624c4491893d063615ec46d8bc309da1b9449a8c09128115ee2bd898110a92b863338740930324c443d8309062201d40558ae10246313a2bdc87b125615ec42acbfd11f915ee57e8bc481231c0c618809108731b2c62b8b9912ce22044b68c0881231c0c618852701220c2c646885514e6324c21c8c8b110613b44c08c8488730244187885516661c0c539852718620c2c6468307087230bc64544398e9e1bf4603857b08721d12617c31b191e3244372872917870eac07a8bf896672ccc64048558a4e1c0c618809106163234187830705e605cc6178bc3191613b463e874f188a301c255857b0e8a327442b88551796325264ec65d107a1a0c5fe85f5182a199c48c4c7d89da31f2646ca0317fa243a5e1c09106160c1c1878c2f0e0630c40988c8d01562f0c20c84ed1386326e091856309c532360b988891919)) (q (ReplayFast.packedGroup 6 0x1f345fe8a9b120a03a4600444d89f226741d086eb0d96134454d87c7109a21643708bfd0e0e17b42fe85f5120a18d44d489ab061a302c21484e887d3218c55341c19336268444380050382055c1f441c1810e0ac404281c087d32684443899b135a0024381819d033211340b286fd0dfe1d5423b8b65177226740cac60916cd001618d86cb000a25fc27a89a707d226b40ca808709f213b44ce89a509d22f2c429885f10c61fc43e787cd0dc22ff454d85fd0bea241407489a9135601d44078b21021e09241b044e989da269427c899d09ea269c1d086eb06361b2c44389a1133613442658a9b0f861f1c431884d108a216434c86e117fa1c1c2c985ab0bda17d44828635135226ac11887ab164210ec36d85c305da1a8464c80aa832b25fc4d684f500ae269c365800909f213b44ce89a509d22f2c42f87f10f9a1b845fe8a9b0bea241407489ab00ea0654407843b0db62abc52d44e989da269427c899d12fe0e84375831b0d9613442658a9b0f861f1c431884d108a216434c86e117fa1c1c2c985ab0bda17d44828635135226ac11885c3164210ec1628be304be096c31882ac87d313d402b89a7010213e44ce84b900e2033208dc4f90b2212e44ce400582ae221c4d0899b00121c0c1f4811b0eaa1bf42268be9033a0afc002444d81f6040400f8b9b07d70a7c1c8411b82360fac2268087010a0ad40e0444d98be06621f5c08117d20b1c07d810118a10fa627a89a70d9600241f589ac800b001404383e887d7221c4d0899b0dc22ff427c85fd120a16444ce89a9046212cc25c83e98236001404282b903832e6c1c7839102ca30e2002c199000a0b0208dc2cb0102046a0c4c6ff0721046e16582c316b2021414e829f05462e6c055801f08ee057407d811b098e039a046c08d05c2258c00481c103120f9c0d981bf037a13d44d384f909da162c2c4899d134a1cc4274844d0295070617088871342266c0e080ab061a04fa0e0c1b30372066404382b1010a2e6c5df8396811b258c36589a11336002404681c103121cdc39a84f909ea13b44ce89a700ae26942c486e1135a12cc2f685f50f5626aa0e0c963011a221c4d087030382078c0ef8b830ead07064b1808d110e26844cd800903822e0c4d6808117d2024407d87a116ce17f44d441c18e061d520c4c3eb014a0fa20c3c4b90b1105be27286b30bc5055e27a8056811b023409fcc43120902460cc838705810236365800909ea269c02b888713421b8427c858b0b2226740df8075097226b405585fd05d62c1c4d440098e06149c048813f124e24ac43d89310012153c046815709fa22d461881870e9e250449e86c517fa23f4188830902de02ac3b1812100d2052a0c3c527012204fc493800902ae061a0b7c927126221ec188816f174d055e1e38c931249023600487030a9e24c443d81570e9e160c2c28941127a1b145fe88fd185e023460c840682df1b7c627408d80de1d1c0a68493007202320abc703185e30c42084009985e06240e084050a4e05cc004893110f624ac0b788fd0f2e055a0b7c311061205bc05580fb020204845a041c1838230ba3cbc74f12821e0e596893c8383149c0b9800918d50626617852702e600240c3c7031862102a0b7c311061202ac090814300d20a1c3b18370801324c443d892f10f20eb41e983c71832250449280ad0dca1b1418e83a11796214c43187d910c206141c1872517d6189416a81ab0a1a02643c188510f2e1ef40ac8009053104fe0488527030e04fc0b78c75031205bc381854f060e0c3c0e08c7706fa0cb464383ff16f713b427e88ca87ff1b7c094837483830ffc642416f83120c3c183830b0e0631dc2a783391862320c64280ab02422dec62c857d028e070428c80d902dd316619c87030a9e0624185830718620c3c6428c77190602ac5bd812118e2149c62c4c718db215945b48c5b8d621d0a5bdc12119060cb45bd837506e2059c36e826d028e004408645178a2e144c3a144c18922124c16341898312149c63a8c710dca062426087030a4e0cb462d85510922124c165821109fa22c41d580f50e122a741a24c718312149c6388c759926220a638c18909821c0c63b854f065a316c2a8849109260b1c14e8b37153e10343a78c1b89fa235a59bc04f00a222bc36c837a8983149c1e983c709822cdc1e383d3075a1c0c63b8a730a9e149c63f885310b2218c4268861101a130437286c50e4a2fac2aa8c7109f213b427e88c3119622c446980730dbe03d43308c1b11a131c61e883cf078e324c5fa41898e0630c40c4840698b3130459bc6c5156b324c473c6e11326182c48144c19926265a25fc4f913cd062619c87031862320c63b854f0a4e0f1c60c8c711926239a09fc5ad027e149c048818711c60eac53381890e06153c2608905097e26c455a831705c6324c4bf84ed0dfa26942b08748956b149c048818711c60eac2608905097e26c453381890e0631dc539854f013e324c4bf84f909da1bf44ce89a50ac204943a484e9087619c2260c13f0122061c5338189110e266c3818c770a9e0c141868aa9174e1d8c03484c0827f04fc2d6c4fd117904fe09f89050a4e02440c388e30756299c0c4870318ee29cc2a784bf1362324c4bf84f909da0cb437e899d134a1584092874909d20dec21d82ed0ce112fe37286c50e1213b442989a510c6) (q (ReplayFast.packedGroup 6 0x1dbe3b7800a91cf1cd4313856c80bf126c02f48638c1e307a430c47118b904460248110909f004c597405b865a016a1abc4a906ad21163628b5a86b32d7c1ac4715883a1c520fbc6db03ed20d63638a6c9023243c60a480d8daa2ffa3fbc61118151f7e4c38c4a8fb3192459d468f88321a3a014c32d00511f3e1948b8c80430c8c010459b80ea2b6212ac04b04a9105620a859a8963126c258455b893e156a213c413084d01860238060895f126c25744ad893612b208cc04902310ab61ee82ac8ef312a43bc47cd894e20423d0c329152510c620b843080f7013403d4077809a01da03cc04d00f112ee25184ba897b128c25e412d809e04b2097c04f025d04ae027812a8ceb0b94550427180a209c2136c05104d919c6254867084d70144135427380a209ca339cc6114a515ae253856a8993106c2644433882e10ca337c4a90cdd15b62548672888312a433a443f894e15b221ec41908810fee20c843c84df01441374057883210fa011c4a709460fea002c0050012008c02b87a08f8f12e405547bd8b2a17523d0c4f509da1ca429b8c9318ea261c4c6898b0b7a265c37286c501220c6418d89610dbe04941ba814b156a01bc60c45bd8e9e16ae2b0858a80af00242de80050b56015c011800509fa31a445888b90a6e0c6c604475d8db610ec2f04057800a015c2d5c3c7080d015e01185ab00ae1b9427c84ed0eba237c4b88969075614dc07a80910e121a5c4bc8859109a20343708bfd09a617b45288901083e1e1e21d8bb48ebb1b9418d80910e51187e3c380988b571a2c34386cb11be024629b8bc280af00140118703067213e427a84ed00ae187c626874f18dd015e203809104a60f3403789eb144a052c0a684b9023e043401c80cc8047008c5998056855b1b6437e874880af16ac011800500120ce402b8407079e0f4460c80810332067406c810b02e2004401f8475055916ae0118b330046173c01186cb13020c6c02b87a10046001400487bd081a1d3c27e88d311ae22ec37283a1077e16ac3ae86350c7a2a6c46787c30462218c16187d9052e06123b0c76100151ef619c87bd175a0f5c1ea80810332067406c8171021611d4008822f05591ef61d6831b0d9613f446988d711761b942d5875d15361f0c3d5c6e10cef218c33b8ad480af008c00280090672015c20347a1804631a2156c2ad05810196032828a80af015c12947978fb6215c432476381d2065a011c009004616f625184a709ea0fee2c489f68123104420383cd0ea5008e00280090e0602442088407075a0f4c1e383cf07a230640408be9033203ec080817108d211d423885230a422a5c00f87630c6a0fec32987a10b420b0410580230b7a2de43d545bd8dba178c2de86b8804701bc0114091800a0244203461f992229022d5c3bf0f2d13a6302860b146505ee3028b668123001400483ad0c3e2eb45cc817b0f7a024418e86eb0eba1e5c1d086eb063a2a6c3e187c710c621343ec884510b20e0c1c086e11796053c14b84cb032e0b0c34c80fb09d216ac5fe8a3313a61e82048c0910c3e2eb40bd8b9911cd1ef60bd861f175a2e6404883ad0c6a1eae4738797863a1bac1d0870710be1fc43e68a9b0ebb0e8407484d1032e2f2c0a7885f07061d5e3f887de8e631814370417b8c3e2eb45cc8091075a10443ab875d02f603a40cb814f03720fc417382c3042208c41a1831d0dd60e841c185af06790d0e4c98b1f131d05ee048861f175a10443ab875d0e061cc40438b990f2e0b9c161821104621eac18e86eb15360d0c3e187c709f2218c426884510b21b845e585ed099605ec34c80750b56278a3d5c9611326263c3d4c5fd16cd1d763818731010e0afc3ae8797815606fc0de814b00ea12ec2c4475d97320bac57e828c8e6306640ce8731037203641f8817105ce11a423a847105821e8432947578e061d4a398c199058e06e417383f08c3f02441d6809f013a02045f483f1033203a407d814f02e2147c27a861f0e9e162a30fc973131a0c6c37583a115360e0c2d7c7c3089b218c3ec40918e060f341298b9901022fa4048819901f60404534844d010202442748bfd0dc2274c30287a1146513a6480890912362d9c3d084738bfa245a226c74717e208c4243801f08e6194a10fc0c7167d046e2d0820e811b1a542da4005800a16b202bc081012206740cc803f02c2042a002c08d12fe001427a80570235055e005821f0eba213c3d44005811a25fc002811b91c614dc6494005811a25fc27a89a7000a046c2268157179613b442f89a50fe204943e68a9b01d2051a0abc3a10dd60c744cf89990a5614d426884cb15361f0c3e38863109a211442c86990dc21c1c30f85ab08c61fdc42788350c862ff40ab444d8d861b1436486c7136226944d581250ac22c3427186b70d5e070657d837a8237023427a89a7000a221c4d080090236304c4d886c5187e055e5cf89048237027c04e83ed09f2046c4ce8737030d02360468005065a221c4d08a6709ea13b44d389a503da049459e408d800a299c19680090e0613b44d2812506ea13d44d3888713420f741ec83db0eaa046c055400592c6001447180f506360eac19f87c7109a216429b86cb0e1a009437086350b5e107c2f689a90b9626b41188bfd120900162d68963011a00140e0897f02ae1b2c27c899d135a11345e5885f0fe2) (ReplayFast.packedGroup 6 0x21fa2ccc49b094219fa10ac5990429336e375870307e60bf41ce875b0eaa13f428284f313ba28342b0858909562ef431a863d1266284411d86bf19ae284c66cc6c717f9335e2ce860f0b8533564fc89c911422b3a0afc15f1999334e35d8b8899a3130c35c4ccf8d7a1c62666ccc91221332e11d88fc999313f4459418b8db6062a0afc15f198f285c27e88d482230d74088835e998302140224cbf8d7e28d2657c32507a60dca5eac6810cba18ca44bca07003a004c00d885082bf32bc4c488c91982331450a8793000618d44648b8114321c6435d8adb1422254410d8139134632fc49986510c92254418e889713de0cf41a0839f01d2057c476413984360bf438f83990f921f043bb87e717aa04e41fe4cc1998233163058a1499833304661c7931431221e4f7888699831d2c2818a0e995f32bc27e8cc30f2633025cdc6f50de6231c0098b9a9983330446b4cc38c16234a660cc690b562dea65fc7c914f632e62da86890dc1057e0ce815f197132f63288cbb94060074009801b003d329e653893c997302045d6840c996f1b2c4a14215842a16d265ac32506912f4e13d83ad17a532ce10d8b62995f13f46574b9b918e1bcc37a8b9a995f32bc4694cb1839a0fe2657cb2d11ae1d2c6344cad81fe041c4264cab864a0d2a654ca410e9628aa653c64d1465329620d841d0d7116c617b82d705b609ec2d8868098971b6c3078c4a9947193435d871c99271bbc0d68c92994306940d38726993f128424f8722993b1bbc2ac8c9299331bbc1e086630e4931764878c5c8f4b09243d24c9584720d1a63fc39918fd3176009801d0036206a3ebc3b318b918de3eb83f882bf0af45db819d033203640af80130215165e31b85970b69324e1e18726992310a430785c08107020c54b4c8f956e1a02646c6f30c8a1c72645cb050679221e009888696e30ecc5b84c87875a321632e87409907104420583d1176d30c64d08c3098ff2f441d98c7e99032c141fb4b4180262d0263fcb0507f131d63f28ac705b9200e1dd83bd01311cae2ca85f30b6912c6258872b100531c632586451873253c61c4c6f8c4e19c2635c96d003a004c00d884a95df2bbc3404c5f85d609b262ec6ef17c5316611d8af498a317842f382ed0ad9312e21d859d16421784176856d04d6189c10185c2988703b407b8a74987f10842db4be38d9a19843924b5b80262d6a2abc5570ab22b3a59fc9ef17c62cfa5e1c013178530e600e801b0026211a618c01d0036004c4244c1f95721c925afc98716bd1d8e0a787629817138c273873318151fd619487f4982b1acc2724b5f97c62d7a605c6b30bc1302619580ff06952ffe08780208f7f138c27280530986131400e841a8017189400587bf05312f8e38c80030de61bd432880129787006c00e8812962b056458a8118977f10ec2f08bb58d6613825cfcac70e492e6e00e801b10992e3621d845296bf1c6400186f30dea19445adc01d00362b9a5a0c01d003620ca59fc71900061bcc37a8651110f00744434111849a092c0884b2f965e236a59dc5c70b8612342184b2f87362492583c09d06252bee367835c95e31b5433385e095b3289c3028914836f24344838a80825f06dc06f812e95ab02041604ab585f218e4567481d8ee22072553c6670b4618ca39bc5910e6e1622550c32d053e088412c820f0d4e0ddc1b9812107b202ac037830d0515299e1e38a93080e0c1c5db812114cd2a4e185840694cf0cb41b883750d4a1b741c8829f04d9062614f81890039295619a87750035294e4fb8503118d275e4e389f693ab12e406649d3909a13cc42149cf94aa286c27988cc93970c6c2f4833f0f821f424e3c4ef13e5270e27184e50db6015a4ddc335066611c24dcc2b9056e01124dac31f06421d924cdc6c516f2099c41148c18e0223041c9498182ba0f6c1c74967865a0f744a4c6fd07211e5637e879492570c1c18788e69213245c31e891a91cf094c055815d071d239619983968bd30c6c1af45e58bca1a9c2f448c182d611c2451c9ef053e0a8c0098887803621ca43dc03d0111017e0d2805e803f22ac00f4857913e215a428c8ad10a12136438884c909722044254849910e2122423c87d108d21ce44b8af09087226c4214841914e2102419c873106520964518824904722bc411481b90ee206a409c87b10251ffe44687fe91270104218468f894a1a3a448c6bd0f9d11de44984768fc722443f1441980a61062444c2ef11cd19d60288674887b129421e43fb894a0fea02bc4a500ad1fc644987f088ef222423b401d803a11da009c01308ed006e00d8476803f274c00f4857938e007a428c9d5003d2136460801e9097259c00f48499336007a423c949003d210e4e1801e9083273c00f483391ca007a412c9cb003d208e4eb801e9037242400f48139256007a3ffc9b5003d1fc64dd801e8fc726e400f447188e2007a20cc419003d106e20d801e88cf119c00f4417882e007a20ec41d003d1dbe3f1876e8f3b1f8c3ce44639036118a005c81b00151e6e40d879a8f5f212c3d7479190961e423ccc8510f311d8642887608f771fc43dd476b909a1daa3edc8570fb5144641185108173208c05c478b908621023c2c84310651a6642486988ed7211c34c4415904a1052288c8130a21118e3ff846281731e2c05c40998f0a0262005c76b0015))))) (q (q (q (ReplayFast.packedGroup 6 0x374a03ccb3504ba0c2403c803505190fee02983fa80f3027c03c8b349ba730641ff80aa9ba3362c03c82909b9f0cb412e83d906e5373635b84e0806700440198d4d00820a542e382df0b3a09ca6e5c5a504b6178a6e4c1610335371e1bb81bd06e5371637e83dd0e8134c6698867e9b87088c119841a9b83013c028837699eb0cac67a4dbf84220d32683c63d1a0e36926dec28d006a0a4a6ddc22f05291ff619787fc906320c43404db980da10b422a4db784c20dda6cec93f074224826a5cda706e60a4c0398c18959309842f1837306ee06f46a5483b8d9a198431e85ef156a1a041d6883b06e62a1c1248d9c957f18f4297868115921c12332c43b0eba2afc27043bb8d9a0eec33287249b6b01b46d9c237052912f624384bc956b1b9431e8ab49b63088c11988228f630ca43d84daf8c7a20b46d24dad9ade101a6d5c43b08ad36a620382f11add0aae17382aa9b4f013402882929b4b18f46d1c5950bde16d26d0c4a9094e1cfa6cfc323077e0d926cec5950bde17526cdc075052936662af86fb0e85365e197826706ed365603d814a9b27051c019814a9b2314bc3844d8f865e10626c6cced119a13ec5074d8b851a030c1484d8981ea03bc4644d8787560e944d74b9d86622e726bfc59d046e089420c85e696830c9c1c948eb91d62d026aac3a716870bf41fb437196860dc23c6c1af0f19334637b8701112d305e17382eb041d2ea637d86d719a12e4e25284a709521b5c60b84ea892b12545d442458d7e08ac1224337803a006c0098477066e32921bcc31106123064055812106f1265e36a89968a5b14b46aa40078616001a530c6dd14c1265e33683d50e81220e44188351321220e4c48d7f1106240c30284f509da13f44c6898b117610ec5b386e112c21b140928b93132d220e4c488831afe184c6c386c30d921b2c4c58961087609846a385e69b0f1b842fe89929b0b09241474d838242052a6c0c14d036205226bfc98309f226223d7c7af013135f613086dd06e535ee36186c90d961b144c58961132e098409285611af30ddc35b8b0c9aef180c37040eb81d60cfa6bac59d0d7617026b7c1e51add336e3058cdb04c2240a6b1c9870a82358a6b9c28308a935c6590898a99b718242fe8cda9adf07540554d6d832e064c249808a9ad716745908cff0eb935a601e848f0861359e35d87189acb07842084d638a922d6a697c3d30db2102c2048c5b0ef1145e28985171a5e1cfa6b0c6c71abf17ec3704d5d86360cf255ac5ef1ab120b641685d6849b0c0431f8ab4849709341258a809ab7120c218412b8ac2138427186af098a04ac0de874295cf0ca41958ae6981710ec6054c8f991e1c9268cc63d1a3135665f18661191d09de18d87ef15661dec13b83f6983f1b3c2f385e10492197460f8b529aaf2b1c5f14d558dd21c2213bc35d04ee0cf2433c6e50fa21f4c54688670e1215cc5f5471b8c7a086c38d4c5b836206d462d4d4183ca075460c8d4097772eec38640b1843616e40588d069aa30bf4300821b04f50ef61dd83bd159d18e631c8d509aa70be455a8acf1aa31b9c3834d4f8cc6197c5674d4d806600fc1484d4b8e6a0bbc1f64d4984722b9a6a3c6b30d4e2d2a6a2c5d707722a5262dcc5b06e9350e19786dd04ce0dea6a0cbb7081134fe38e86ad0b8534f624584349a77138c2738be10d6e06fc1ff4d359a6a170269cc103069534de08784e28e57086c3954d35808610c2699cb05067d34c641885d29a5f0f543384d2d86221042695cab917c534a6114823d14bd349e2ce85e69a4b0e9c1ce89449a471a842704d1d85ca3472690cd1f10a20fae19983ea9a3f0cd40b083929a3b082c1554d1b86360ee41af4d1995de16ca3afc22d0ebd2eae1968baa9a2f06c409547f98d6e1aac3fc47d58f0a1f52106c6ab0d6a17842f58613041a09aa3e3c58b0b2215943e34d158d221c92530cc1906e60dd41348a609a270c941bb42a98552083a688c32f0662105a565cacb0e19343e35784e09a1b1c8c55bcab70cfd342e33587409a132b243404d0794f6216c3834d058e0e2b2433f4d038c7a086c3838d01953a0cf267fc2ed04d533f61c180d50f3b0e041c1862302b21e744004cfb86960d1c1958329047633e611f881299ef049c2628b7499eb03fc1a74ac185fa2b02679c4ed131533c6263832b0d7133be35085c0827304e43058a150272182c6074ced93c210ec50d4789861e1e2266dc98f1642260a0afc55517d504e60af813919b533ae2058411061e2eb266dc4fd0a06283c37084f30d8a162c506856114310ec61d88cdb07f133a608380ff10e5338e37583a31559336e0d083829853279c5108b21147104e609c888313110bd617a83bb07ed2c8e36e85a504ce178a09cc13902bf057c46448718d7e08ec1a4415f918e21c437084f918d22dec36186c50d961b1c46188d711722344591856109c2162427186af097204a46098c288273057c66d84fd12a2338c50a89a309e6283428289dd0a06283c38181390eaa28445fe86c30d8e284c2b0859d0876183c2c48aaf15e212cc4434ce7873a0e844a34cdb99b6339627e8a14906f0efc39246438c86118c41b4cdb82be336c27e89a319c71e4c2818a190e9e283a3b4c50513b914ee3b4853a811f0f4c0474ce183520e0a66fc5350c7e1c1266ec6cb17321d3c4b94af795ee) (ReplayFast.packedGroup 6 0xb0410882c70c6a301443788cf11ae232445f86010a5e2afc382885310b22b1c57485971c6a0bdc34487229887390c4af4c0589ee28647218a1097ab314c50a4b738c020a7c1d38e25075a0fac37187071a06216434a8ae91c6910ce4a8863d0022252c21985ff003a2ba437f883f17a92bbe4b386010c7a1bfc55e8633075a197472786810dca20f46478add1809266614f82bf058e005c00882ff003a06245538e18910b180431e86e30d1a1ba437383910b6a0eb44178e251566268c442899f1332258c6218cb28867254431e84331296125c2ff852716e51cae3008aef0e55398624881989cbf1a54344835c9cb71bfc37e856c9cb30b8c2b64e45848e1ed46314737802e004417f87371c8a387451f4e458e6e0a7c00b82bf0592088400882ff1c4e246c2748e5512ce330e3c98a408e6f005c00882ff053e0afc713833319861bf44b3839107c21d9c39b8e45122d1cde00b8cc306660a7c37e839117060afc4b3801105fe391c70e82c7043e032c2fe8b6712de13d44b985470e6d391e2fe8e4695330b1c160863504221a1414084ab1531330e00b801105fe0a7c15f8e271cb239843058cc31cc2182c00b801105fe0a7c15f8e271cbe089c15d82210412396c1998e6314860cec1c8821f05c20c5c06180cb1cca10d400e863308822e362768a2509f22e344f54e65802200642a4871d033a125c350810b086613b451288450dc1398e5968e61802e004417f829f057e389c72f8221122e397448f4e5f802e004417f829f057e389c1648e1d146a290c72ec5fd0f25396e00b801105fe0a7c15f8e27125639665f882c71c3a28d45218e431239395e2748a4112ce39565b389789ca72d9c4ba4e5196ce258a727ca371c4a26c2726c7c1151a32cc3828e4b81d2149c0ce4e4992b629041d386e515220fda723cb6712f5391641c89749c8718143c94e4197fa1b843028a329c7f0e9c4b142bf802e004417f8087057e062271ec25b17dd38ee48b891b0bfa1e4c48f89670ef91d9e00b8bf1061a1d9a71cc731146138d616382c10c6a08442da4cd99c6a33644ac4e35843638d2719ce271c6538de6b08a389c6b33645184e339c620f742fb877d0bee35845b389769c6317dc7174e259aaa382c3f44d599ab226c4712895e9c5f2de43704e2d8f5225da6acc6e517c6356443282fd15ba36944d44daf91fe245c48e891b123e24646d789049c5726ac38dc9471352258c6f5871a9c5328c44ac8cb312ed2ad648b891b123e2ad448c4e278452386c1644e259aaa1f943f38ac715ba1c6c51b8e238dca2f8a385c3a70e1a217c559833d06361c2c4ba4e2192b60bf447f4e1f922a0bf45154e1b8c8e386a15fc29f002e004417f8333010e020400e82531706169c47286ff0372016c1f78c1705de0afc3194e1d8ca2192400e4e1b8c9e00726d7c3a71b5d38661708e188bef386c70e8a310bee28ca70ec5f30c0228e270dc917123617bc48c4deb863637ac58d4e1992560fba70bc8e50039385631e85b89c27080c105826515aa239a708c71709221c62707c6870e0d38361df8afa96071f0454680b3067d03ce07989b48aaf193437a871c85ff059438089bb16050bde17f82f70aad382e3058e0995d216d43448bfc92930f344a44e0787920e3a577c66115dd3816002896e9c0705940cc4e0187920a9c1c84dff801225ba6fec9731bf713d44b748e58dfe23926fcc8b91bef13f44b74df5853a0b026f9c70102ca0e4a615c04d0822102c17080c3185537c62b08c37898a30da6f7ca37077225d26f6cc77004508666e38373041e0b9c1f642138432084c3b24439887207425f7c3330b4a08845f74deb8ef620ba68dc6cf1a3533be3598cee9aa701bc0a142b7813e0ada28bc6fb0a2d2a8600b8aa098b71b6462d416b802a05aa154c5a70551196e25284a90bc9195632a846b0cb5353e1808d52856f014c15b46658db619922d8c6010b6102c61d380b08a2f11d428b4c0b8942353a125c04b04951f1e64b87c68aaf127c2ab44bd846e12f238dc5f70e352cf636a8c0a836f21d40db41898666062253ecdc11679213e53e884e9aff18446bf4bdf87462f7a62dc3e518b534fe35d8d3e9ad7183c6b5416b8e0205aa6a5c30d1a9536d630a8db49b3f1b3c6cf4b4b8dbe2d2a67dc6bf19f50aa619982a899231674648499b93362e625cec6df1739323635d8c8c995b040c6564cbd8c9232f2553c6f9154d2bc62d18af0978724c45e14b5b930e2d6a668c6ff19a12b9e1938ae690f7123c43d468f80a61a3a21ec0530879015e029805693ab02044ea4de98bee0bf413d4de7853a0e4221fc513087d23ee0f781e311f5379613d87b98f720cf26f1c69b0d4e2cea6f0c10504660d326efc2a3072d2f661cc83af13952306324871689bf2f645a9424384860d3a058c63d01610ade33880570972163c2c381e714e50abe324800280ff01fc0078043006a0abc15b8393019a125c0c1816c8557137c229416b82d60cd400c800f08ea230415583969b731a9c34d85c2897b18542168db9097a172a6eec2610dba349a6edc64d0595019618880649bab0f1c1968372956f2adc16e4d4b845e019257fc6130dba098421d8aff0bce0c441848dd495ff09843098d4b15fd29f630a8a7c9a971ad435382610c26352a6ecc6150b81349e3088d269baf191438b4dd58d6a)) (q (ReplayFast.packedGroup 6 0x389c27b802e8a23005c00882ff053e0afc71385f70c02092c4d444f784220b0449589a90436251a017c3cb035a18d400b801105fe06241d68737053e0afc713802f128e0b644d58d5912ce1c6a017c3cb002e004417f801d0c6a0afc14f8189075a186c39b8e27066607e4495894904960f1c017825285ef25dc4be81119b4a1b946ab8826805f00bc4ab8975146228dc63186e51a5500be0f280ad005e368c71a85b913fa25dc4ac8a13139a229451e86950d121a3421284230842279472687d10f6e20f4432811115321c9c46882f70b3228a2017c827158e00bc4ac8e2312bd00be4178ab3104e13644bb8a3d1c521b9401744d9958e2a0c6318e2312f90f2e0d6801700220bfc00e8635057e0a7c472815d0ece06241d68e27146626b448d892b04960f1c16085f7147225e410882270b2a256c6f585b4835b005c00882ff003a18d415f829f11ca05743b385a71c4e0ccc1e58a33123606b427484d9044e0b0410782f3049209ec3db8add1971136600b801105fe0a7c15f8e2709d2256c72b82d90e4238ba0d6c01700220bfc14f82bf04220ccc00e85a711ca05743b3820f0796246c0d682671c6d06b614f82bf002e004417f801d11ca05743b38e27035a0f2e00b801105fe007415f829f11ca05743b381890b4e389c39b83cb122e113c18b87a91201125e0818346889f245c48c844f0422089c6d288ff105e0e9c5598d070d220cf2227c3ad053e0ccc160820f182e0bcc13889671569112e518821b12b10f2e1b1801700220bfc00e82bf053e23940ae87671c6606221b1c3cb0896113a10ec601043a109470a435b86c61a2c1ad444f85b20c5c4b78943044e0d1c08185ce87970c5c00b801105fe0a7c15f8e2701f225d216cc3170496169439b801700220bfc14f82bf1c4e0ccc16c844f0422086c16489a912ea18d41d3831b07960eb46f786fd07d5113e0fc8333053e005c00882ff057e389c39b824b062e0b64058844e88fb1f245388a7b10b22b0a058c4e916ce25e44ba83a7016218f43858e0b08fa21644428706889f005c00882ff053e0afc713824b13520b644d6831712c6112e3008b66886700244d142d9849638f418b801700220bfc14f82bf1c4e1cdc488890512020c6c1d38e3d10ea241c48685a5053e0ccc0fc80171212246c16c891f0dfa0e441d68b83015a0f2c108833d0f8629c454187e910b20fdc1fc87070e1a18e470782f90dd214d42f481a3159d0f2e160820f05e609241fb87e50fce2a0c5468e0f06b90b6618d83a70dca0ee43678d450bae214c42f8a83158e1fbc5598d1b06ba1c9465083f714f20cf406882d9060200b40db43179c7a005c00882ff053e0afc7138e3b053e005c00882ff057e389c4b3831714662cb451b4317853e005c00882ff057e389c4b38317071329043628e40862f1cdc381801700220bfc14f82bf1c4e0ccc2d28267041e089c36e838905761b041e5831705e608444b3824b00322bbc31e8601003a396459185eb088e10ec22584970992149c35c86e30e0a382442c43cb853e005c00882ff057e389c19985a504ce083c11389671c7a255c62188fe862f0a7c4c0801707120ccc2d28267041e0aec179801105fe0afc713822704221b744b3824b1c7a1cdc38187550d82186459185e705c639643bc83fb062e396c55e80cb0d720eb426c858f079610cc27b863d15de113a27bca15135a28ac2978e488867284427a8a268797255c4ad88ff12be1804372843287130ccc14f82670dba259c71e801700220bfc15f8e27058e0e2430c83cb1645113e48b8911120a246c48f890b074e20b42ff4389802e004417f829f06661694133820f044e0afc16386dd12ce1cdc3818e270d820e2421d85eb07970d5c72d82ef06e50e2622784f706660a7c2d28267041e089c36e8981057e005c00882ff0032132435c83cb07b20e24055819b03be042a27bc29f002e004417f84c10306385a227c29f057e0b1c36e82670b4a1cdc381801700220bfc28884c109ee007437f862700b62c8c2f58693089e2752349c01700220bfc14f82bf1c4e38f428884c1003a0b1c31386191645166603889d48a23005c008829f06661694133820f044e0afc16386dd1302259c00c8199033a042c1e583d9071202ac1ab8b230bd60ddc092813d07f6112c06643cb8dba099c1b9424b857e0a7c00b801105fe006449582c1044e0f2c12583c714ce062408584c10339092e14f82bf002e1cdc71e892b0582089c1e583f30496244400288fe8497092c199829f057e005c00882ff1c4e1cdc49582c1044e0f2c4a483f30a22255c4af89430c021b3c3704511802e03e4702424b802e004417f829f1c7a0afc71381ad923625e407cc4e916cd00be07c831b0c0203a40ce85270582084416386350e0a393442c87d1107a219457485991c2a38d4209802f0d12397c088835f11ae034439381ad049503e618d860101d2064c0a7819d0a4e0b0410882c70c6a05cc09887051c9a216442e87d1107a2ba42cc8e151c6a104c01786890d26397c57b835f01a203e43b7824b084606b428888008d4b24443028a108b2f2d9c4b744f78982152a1e5c01700220bfc14f892b1c7a0afc7138e1306660f2c4a4873703d207846b7856b07920bc41f581890cba1abc35286e308f22f544e784d509ee363427044f78b2e244427b88b28b2f) (ReplayFast.packedGroup 6 0x280c0e3857313fd071e0e38a0309b218f4383885f0fde034c192844f121e1c0c25284a904c21b7432d85eb06ee0dcc30985a501ae0eb44ed87f107f213fc083877e838f280c26c863d0e0e216457480d30bde27fc36e8325089e243c25284a904c2196c2f585ed0b261a7c6df85b481a7113c487885d13fe034c4b682610cb6184c4ed84f913dd034e4a78a03038e261c37583cb13f618f4383885f15661fbc429844d063a26dc4478499075e2c4453c8d5d07620e0c18082f9005a085c0698a80879721744ff894f089e243c25284a90c22167432d83cb0bc2092413086d512da282c1dc872309bd21765958a028bdf280c2b9c5ef1515071e42e8a0b038e0ee44b68a0b0ae627fc50188678bea1e4a0e3c94f10ba282c3728a03089e243c0e3863717c627fc2b9896d0d9e351426f863d049222144fd4573889e15cc48741c7929e2174391896d14161b94501844f121e219c31e81c713f631ec4298ac717c627fc13088858c22196a433c6e51406113c48784f710a62b1c5f189ff0ae7098432d81cf8bda1e4a0e3c1c31416280c4db888f093218fc43381c7039e15cc294824d181631d41fb486787e6219a391c1c307e61c8c433c9f70e06128c25387550b1d1c8e50586cf10ce1c8a42ec4a709520ab44b686cb08e7280c227890f0dc217b4304847313b51c8e5a9824914061b842f685f50e4520ee31f870c905b041c400c085033514e631f85390e190afe25384a90d8a1b2c15f8a0a81e703cc1a2444f900225b422788c7105a27cc27689ee905b12942538bc4904f1af40818caa90031b2c5fe8a028f6f0214080819c8f6b084c3fd477f838637b23bec105068d1dbe105826a8ecf17ec5b3472b823a0dda1e5c6c707961c8e32d89fe8e371b7c5cb470b8a8e000a349c3a519610186030877f013114be2978a528cdf1afc11d8bd68cc32ed42f5461b849e0d6a2ffc22d068d17561918e0c8a5f1294253852e85b3129425384a90d861b1436386cb0d92282c4ff896d13e61d1416c8b930d5a0db42f545b996ce25b22d3c9f302571b5c09544cf894e12a4267459989e6275c28888c68a5f2f144eb451183de325a27bc3a70bad1366236846f094e119425486eb0dca2d6c1568a0a899f0f4c3a243cb8d8e1b2c1e54473966201d4138444f89fa27ba1e5c9ff04c225b21b1c32716b50c5e18d83b915f50bfe2ce8c1e85ef13844f942d98db2368215fc2ad12d909c659989ee849720ac54785d6835b15242a0801c82231af43d8410b9b8e373c055402f805e0c5c0858e55005e38f418b810b06c61df2085c017053e0afc0178e3d00220bfc71380b308e6005c00882ff053e0afc713802f1c7a0d8c059c4e9123502c64ab860511fd00be00b801105fe0a7c15f8e27005e259c4c087671c6100be017846b0e6e005c00882ff053e0afc7138333003202c4495894917e20b1c16084c10c6a121c10882270cde04441d6825303ca03340ce80e9021601c4059897905ee25d2059c0b30bee06b44ab8a3314620c6c1a084d90f8506b60d6895b12b2257c3308da30da21b945cf8826835b32cc3e187c9150629ec63185b9142610844f24111853e0afc00b892b0582080c6d440b3923e245c48889191202246c47f86e50d9a16546d1831b104e20bc57483e91566216438284cf16c502c60178737002e004417f829f057e389c05880b30222087c0d682210ece0b240ae8e60835b005c05982bf00220bfc14f8e270e6e00bc0588111043e2404482811105e60eb414f83331236113c34f8209059212440ce80e9035a0d2447f41ad874e0fdc0c4cb0514f1044614f8bf105822414104844f123502ce05887370e06005c00882ff053e0afc71383eb071e1bf40ae8767120a240448f83b901660b0410882271b5d02ce1798ab48163005c058801105fe0a7c15f8e2704ea17dc72a40b184ea0a7c15f83330162089c16080b3041e1a7c1a440b385be09c2058c01700220bfc14f82bf1c4e336400b801105fe0a7c15f8e270e6e02c4163863501660bf41258b73074e25d4518824f06361ee46f440b384ea17dc4d489ab12c638ac6d18595049e1b441d6882707d62a1c37e85d50cc226c2058c01700220bfc14f82bf1c4e1cdc179824b01660fac37e80b1135226ac4d8863d0e5502c639b8017057e004417f829f1c4e0bcc125833303f202c2059c2f304960eb410f8e2b074e35543f387c1151a0cf41a28e4b016500be39b801700220bfc14f82bf1c4e00740c485a711ca1bfc1d6815d0ece00bc16482c70c66084411382f312560b8432e8111035a17dc220896707960b6471543cb947225e45198e4512b5091e3da824685b3092c1d38d550fce1fac3e0878b067a1a0418d863d12e9092e4ab8959128618f45ae41ad805e0a7c00b801105fe0074472815d062e2662088c29f002e004417f801d11ca057415f802f058e24ac16482270ece169c0c487371c4e241448d844f05b223fa017c2bf053e005c00882ff003a23940ae876703120eb439b8e27066606b41e5802f122e2414495894904960b0448f891904220442017c2bf053e005c0178227058224ac199829f002e004417f801d0b4e00bc113820f03120afc16082f3035a0f2c7138737135213dc41c896289ef0ccc4b3826706de26c441d89aa805f0afc14f801700220bfc00e88e502ba1d9c0d683cb0a22))) (q (q (ReplayFast.packedGroup 6 0x1f1c55d86fd142226241d08d03142912a60778ab516ae13ec25483d30d961c8a254c6c709522e7e27e8a1289532c9c0778ab50e9e13ec5ab84a915761ac42b087450d961b143368723166e22142d544a98d92287450680f1095229f25abc4fb164e03bc1f98ab50e9e1b2c5ab86f90df62e7c39c83d307ae0f544408c6b0156221425b896f001216325cfcab516ae1bec37c869d0d621b2c36384fb164e03bc1f986c50d862e5c5cf8009110e284c4b78b370e9e15843a2866d110a2f542c74b9f81de2c9c55a8b9716ae1bec37c869d0d621b2c36386c50d8613f45cf4bad8036007a5cfc74f0ac21d14509896f110e19b459b8bd5110a16325cbc6c909fa28325abc0ef164e2ad427e8bac95032c8425c8269015513ee59380ef0d862e7c55a874f0d8e1b2436584fb12f628ec51183d30ac22aec3578c41150113ee365874f0de22d5c2b08abb07a60f5c1ea896f110213ec44280ab182225a25abc6f10d921d3c344868b143a2d5c10d86050a86283407883410f9229ec5cb85b4973f2e7c27e8bb697ab12dc243848301562e4409485dd06f52d5e3a786c90d8e1b0c62b8a1f07a62d5c6cc866717412d6e35d854316b52ede5d686f1142d2eb63a786cb0f8e2aec5d3c3d312dd2e86009801b003a210a5cfc6c514861d445c08b09128112965bc859d0d9228945cc86c30c1e2c8421d8cf718a2266c32284a4972f18d40014b938036004c00e8856970f19142a08bc29707183430289e296e72c84028843b0c1e167426184c50836221c2168c91090e171c01a845496c7006c00e8b5d802621025adc64b0b0103be0778b3389fa2442598c6c912261b0c5c384e08257141448540ef89fa268c28284fd13ba2ad459380ef09fa1b2c36387c7142a1b0c2378a130ac210ec63c84e1155e013c4b78a110d6e1a8435784c50252183c5908af104d2099c4438aeb0b723292077c50509fa277427e86c90d8e04c450a80ef142e28340958a1286ff0cb41bf4a7d8d92288223ec47d06791f1e3648a0c82571d2c3788abb0ac215bc21d8c790256013c1f188ed14fa1f1a593c503160b13f45074aff849235424b3c96f11da24cc4c485490a82228c4b34afb803a1ffa19dc3a707321e8c4ca833b065a1ae2577c52701d22fe2561c39912052afe306860b13cd2ad63628aa989fa2862550c4ff13d52a7e027805309cd2a0654089e895331a1c5d94a879a5e2d5a3e3c85d0f8d1b4e50686d312dd2a0627d8a1694ff013c028837094fb283c2a388ec94cf080c1354a658d0e1a2c68142b780a6158455d873f056e253a530c6230c8529563e48a710f161fa43418c8707ed294e00d847700263292505cc6511f9281e19a8856835b1a1c5ee4023804606b2085c023021500be011802e9407008c61549ff80462bfa4fdc023164d27de0118e1c93e7008c70d473780461cda4f7c0231b591e36011878c86f3008c1bc433780460cda4edc0231ba5275e0118d4093ab008c69d49cf804635ba4e3c02319d526de0118a609343008c64140138046004a00dc023003526660118a54930f008c5db498180462a823dfc0230f7d24ae011892a91cf008c473401d804600724bec02314cd25b60118c18843f008c10f494f8046304a498c0231705243e0118bac9213008c5d348e5804629f2463c02317c11c560118714911f008c554488580462a7a405c0231015016e011805a84a7008c12940ab804602aa42ec02314c91fc653f833c8f7328ec1d389aa80db01b42158daa8f4738fc4bd477f837e06f42724723920225e44ba896f01e212a232dc64f0595130604382c1098200fc0ce45ef9742249a217c64f085d16e6033842b096a116a217c23d085e172a2d3cd8711f20e9c471459997b6290a2b9c023157a29540098ca48aa7184c21d87a28a6318442ce8d7f109e3742297c0c501960a4a288cbf3067913661d08d02899f100c1ba44a98d121a2c10d86010c7a29fc1a04495807a125421844a78c0216d2252c42d1ae9128e216841685031a2c3dc828081df1a2c07783a51a662b0224ccca7147d11ce3458c8b07f911be343868b074e340a236c05316c111964998ca31421113e50e864d12690f2e653871c85ef0ecc17b42d9865a0dda011c4730046281c16c86c50d96282c4b6874b0a5d0bde1cc83f884e30ebc1fb41c781ea2f42069c6df065a2e5a053c2330ef9008e0698a0b0046268425285310e9e144426780a70b4d034e01189a10e06128c2538721038e1d4c13881ef01a6253c4f780090b11085e30486e081a7008c4d080d304e2085c11a84970e421c0c0e3875303de15bc6f642bf8616001210bca031cba27ea0e3c023134227bc13884f50a2227da053c4d5004616644d04023838e008c4b680a713f61ea450141c7814e27ec501839d130e17f415f86e0815319f41fb40a7814e1b0c23940a781a6029c0548987038e25b401183a7129e24c435f875e81530e7405441c7814e2d9a069c44f121d02a601185b8814f280c25284a90bda17d42a989fe8047034c227890f08da11bc232802316b602a405384a5094e1a844f784ed05ed02a6237846d08ca008c5ad844f121e034c34d80a78ebe24c2011c0d3064a113c48783f306fa071c4fd86bf046a0d34138844f121e1c0c05480a7020a040c07e8c770fe209640118d1306e21b641f64023827604944e38022838f) (ReplayFast.packedGroup 6 0x15ce33983ff06821b2c2b9896f141e129409280550de21a24345843b102a31e46a384e90d42284410d833d0f9229ec2da86350e2e01543618733142a17ac12485b08ae719cc3658a0f12de1b0c36286cb00aa0d041d28399094a1bc438188150d6e1a84261896717ba23b4499871d07ba1cdc3288b370ae50ffe1ff86cb18e60ffc63087f9068116e6092843b102a33dc3078b2118f22bc4261805104d2099c2b4841b015616e400947f980aa13d45278125087620543078b2118f22bc426180510ad22e4c64b8cb28f8f25fc2d385ef115a0f74690860780b6018e08080630b6f077c0a243ff86821b2c3e3896f141e0ffc350881509490ffe365896f00aa0ffc252c4ff13b90ffe21d88150c1e2c84578826716e50d0607788c901de1b24465805504fa15843448341119e181413a8c7d07fe20bc2db86cb117222f443788c50d86181c21288c3087613844698a650d4201843a58a5287ff03bc36588b9117a01543618ab30f761c7c45d83dd065a0dcc57f88d286830d0413e80ef0d9622e436488cb094a0ffc0948127009e10ec3078b21150209a413384590156019c42644a581de1b24465805504fa158463c83ff89f2230a1a0c0ef119109f6077807b98d2232202ac6c90d8a03bc3618b9911ae22bc512812500aa01ec48f8261187a2e741bb821f065e208c034828b045e250203dc0550d8a03bc46b86c9144a2e6409288af0d86336444788fb04d201ec51b86050436016450c842113d6211421d86b30d6e17ac177837a80f71b1407788d700aa33645cc88af111e09a43648a25164229da02acb990d8a03bc46b84a50d92289409288af0296015448f8c3d00de25b202ac6c501de235c5cc84a50d9228940928147143203a40a58055115e1a2c4d883ff00f628dc302821b06821f243bb8a7b04fa181c12489eb167230fa03dcb990d8a03bc46b86c9144a12940928d9313620ffc13a814b115e325c03d80c30d8a2e6450c83f3115e2504550800514850ffe1e887f907fd2a863a889a093631b1407788d70d9228945cc81250d8628bc4ea843b1541129636284a5148116661308c190b3112965c684a50d8a336407788d70d9228945cc8125115e1b0c50c84f913d6211421d8cf718f21acc0df89b10bd6364c4cd49b185de02ac2b68071097211ac0a28453008210d2252cb8d075a1b1407788d70d9228945cc81250d86129448f82611b2616666738d26894b1b144d886870d1612942cc8a4316861f9c3e08a8d067e1c242688a1899cf04ac1bb4cd98d8a33645174b8d8d8a03bc46b86c9144a2e640928c3d171a247a61ec26106e12e365cc86c501de235c3648a25024a350c4d888af0d161b0c17e860b171a28dc10d8a1909f227ac4228cf70d6e106c1bd806b049205140748c3c971b2e6436280ef11ae1b2451281251a8633645178a770d8a03bc46b86c9144a2e6409288af108a33dc63c841b1432158c216806b15022e32252c6c5094933663628cc189ea2862252c4a514ef29dc50c4b6982422da265cc26106f132ce307843b0852115a570c6f915c132c613083790525325e2ce860f16421d7403882ed01552f065e08706991f1bf468f4c8b83d607640554bab824a2eaa5c2c10119812cf635d82311709128e308843b00ea2c8459e845704b6047c2514c8780362132641c3b505f20fda63bc42d098a106a577c1df01552a462938a908f4f004c00d801d10491ce61518aa68c3f1a1c6c845b18d16086c17e86011bc9111e35886af06ea1ce427242d784c2319405586b5056f19b434742818b92111c2e141d183c61a1c34584b900e21624577880e834b04942b084e309ca1abc15b40af911e3042030c60105fa0a0402c868b067a29c43f487c90f161ddc0778473168602bc0d285b100c101761d382fd01de1a1c345833d050211cc3e48a7100ba1ddc3f4885904f63554383863905ae069431f861f159e1e9c29681d0972f1bf45cb4c7584ce179a632cdc1129e24225cac259172901f611b807d0089318e04f81f480b31a24345805898a70404621c063029930ae0388c2a987f01c40554c2b83be05325d2cd090e0d299607788b311aa2e944698a65119d3066034826106e20ddc5d38d4d043e050a609c611109d12ee0348d930292087c01f828a818b1a1c25580c5177a12ec31a84830b91181e3448607187d302e07d884894a70e941cc88b1116a22ec01786f7065a1c6470887170a8219245294ba5974a22f25cbcbe900b503be07786c7173d03be07786cb1bed2c9e378874b0e7d2ad65bd8a0c8d1f17ac34785e281df03bc1308b270d862ad45cb8561180a1da627e8768980b184c21d8bb50bcd2fc633385a30bd525fe19c8bf119ce0e9c4bf4bf197e226ba471c8e3074a0e644704bf98e9a1bc45434bf394460e844c5433b86721ab434e86af0de21bf419d89af19ce25fa5f8c39913292f864d183a7142d2f764d1839913112f6e2a0854918d5238e4bf839f11c52f5632285c8976f1b1c3648a1e974f1ad413085e71b7a04aa301cb311466180c4f34b5787ba0cb41bd4b318c1217f44f1472384c204ac69344fb84ba02aa254c4c50d7104ae1988d8e81df1b1407784a9123e1b24365891312020f4c27d874f0ac22aec3578b31025513ee2548503122912a607783f3164e13ec5ab8ab509521b2c0048ba707e600243a786870d16)) (q (ReplayFast.packedGroup 6 0x21ca0d2c6dd04d20f641bd40ef99c233f2062c261064a1694111821880b3169463a4053806a010c22a403b8d8603bc36386cb00762edc5bc88d112ee049402c8a290ac2138c02b80af034a1d3c01d86c700b228a45bc86c301de23445db86cb12ee04942b084e300a6015c0578a391476139450986af0d421adc35986870d1626ac3dc809111ea07444a789090e920dec48c82ed08de19c41368a310c4e080c14040af8ac2049427286af09c6014c3a58b2715760bbc057894e80b300ec363805589ea284a01dc6cb00761b0c02a8c5701de22e402c8901089e0cea01dc03b00aa1b0c062826104fa15841e281251af10f1607786c3018a098401d827d00aa158460282d7918613e4464427d818a00ec02a86c901de1b0c465827d07a61d3c61e87e114fe048416b427d8d9203144d280ef11960f141d6803b00aa0f746bd83ff13be05fe27c8a0c818b00ec02c80550d9203bc4598913024a158463c890b09f2244201dc6cb0076120a032c16101cd00ee0bf826100761b0c13e81250a4a30f201dc0c500b2015436480ef0d0e1b0c4658a231226098421283d31baa30f43fe8a7f06e62fcc08e812105ae32e435a8473108607ac0328ba70d1e29f450e803b0bda197431e8747095634121e2c0ef0d920f1446540c5818a1b2c241c6c300aa315c02c890101de22e4227896909fe25ca227c43b00ea184c3c38af108b2120c63585671545031602a80c504fa1b0c2128125089e05fc1308525973a0ddc197826100aa0f8c1f2852504c2015442b800d129e352c49b452589ea21cc5758d4b126511ce35186b504c2304c391417f80b205fa227c27d084a049402c8c3d122a01640928c3d06a9109613e805900aa1b244d28913078a0eb41ee898b14ae0ffe1cc826100ea184c522829304220bcc640871e878b1b2402c891304c201543618c3d14fe1ff408e812110860b5c6a5893486832cf445a405987fe0f1402c805506820fcc36580ef18ae22e44bd81ef1bfe16f21ffc05900aa0f4c07786c50d920d041e2874f07fe07bc20543ff8e9e0f4c1f98275119623542b08abb0e8a1ac437e866d166e2214464800902710f1602c805506821d3c36580ef0d860f1462b88b90ac207bc593858f0b16199c242853d18d50f1602c834100aa1bc43a786c901de0f4c55d88cb03de29fc550893486831b2c6fe827d00b2015436183d30ce604941ba86b7102a293c4ee84ff141d09ee02085c6818b0f4c53f8bf880c3004c00e8c8680bf0b6c1e2405980aa1b2c364834107fe01644d289630ac2049463c805d933a13e44d1405987fe0d0402a86cb0d8a1b0c02c805f00c2031402e897b12ea11bc4bc405d80aa017c2b0856f024a2c3463c86b700ba086c50884f913c5031636186c50d9601541a0805907fe017c0308275018a248c13d833b92d213e44b742af8df21bec00e427b887635ac13d8aaf13e509ee2b0843b0c1e2abc2708af119de10a463540c58b3a1b0c02a805f1be215842b781250b722c3427186b70d421abc029805d0422058c44781c1075a031413d8b43097d09ee343868b0fce1f04546833f09a213e438489e8818b2afc19c8687142e285417e8d55152203120b1c66d07c61d22062c1630d0e162425580c5177a051431a810d008217220b1c68703c6162425580c5177a051431a81011ab6172202ec68b0d860cf402e87c914e21ddc3f48abf09f2279c17e8bd31685017655f8a1713da26f444a89dd00ba2852030c7a3024a0cea02fc6c91446017c50e846f1441017e36486870d16283404888ef074e015402f8211126a187c62b86c900c2058c29f85451741058e62b80610c1e16740f186c90d86288417e860b04f6335c2e586a1085210b45d0855f0b1211142f382670d3a14940b1884284f71a1c31a864f177a2e84255855f0b110186307866715e2191c59185cb085a112420c811d01f6203a02fc6870d1602441d3856f0d921b0c19e87c914e21ddc42c87090a6a017c30f859d0c1e018202fc68b067a29c43f487c90f161ddc36488990cba288417e860b168611cc02f868280c3178c1248a2105fa182c13d405987fe0d0402a86cb0d861bc43a580590ac21cfc333866d00c2013c092888f0b5614f42a18c6a80c315843a58b0d09c6130c029888f0b56150c00987be80b30d041ff82af0d9222644f88a0d089e2874302821b00b21084212806114f9113e02a874b0de21b242d486bb16b628842d88211089e335c30fc4f913bd16c630582fd00aa1b2434586c3067a11cc5388a5503861fa42558b430b1e0eb42af8ae117410abe02a874b0de21b2c36183a507320abc2b0873f0cce19b42d8888111be2f6c447858a8b631bc43a58abb0ac20e641d2812507ba2c345d887df0d422d7a157c74b0d921b0c62b88ef126a262c2a382af07ba1c2c6cc8651174115ce27a89a287ff0ffc4d18b6507ff0ffc365868b0ae616c43e3897512e61e8c4bd821b1a02187a3e3c5b10ae619cc1ff834100aa1b2c36286870d161b0c092833b09ea28b45138d0314550cee19d83a70f8d16c62b9867307fe0d0436585b118e5181e1c88393053a057405545b184ea16c427a8ad913ea2274513821b00b210842128061145516c609280550de21c0c36283990b6213d449b898d07ba0cb439b8b37191e181c42b45b1874a1ca22b9c3ff0ae6284450b846f1429) (q (ReplayFast.packedGroup 6 0x269c015897317462e544fa89c5122a283c516827712aa19cc51689150ece28a42848e1f10560ea41ce88f115fe2632284c3b90fca2b1c5f5855515d6293a13bc6e5077209dc1d38b5f10be21b438485d70a121b845fe87250a6a1874302864297470bfc5ca86730d760bfc0158973122a283c3b38a291896293a5cacad90dc12e161c88b85072d2e4e5e18c8d12712e360e683a907f12d4e0e6853314ad05e65ba843b02f1179621685ca82df1f4443285e916a61c9408782490cba05ba104c209003217925c4c06b00892e1e082801e84131bdc19385e50692082410286b907220e5c2618b85837205b25bcc10519292d9609184e295731bbc2ea8ab90e4d2d7e1dc827710da2faa552c3271a7126d637b80fb066a058468f839705460a744da8193032e021c2a0801a8bb30cd40b08ddf003510de37b8ca30a821524042823d0fb2004a17fc2ff0ae5093e12785fb0bb22a9421b8d368f7b093c3de4b5b859e0b4468a835c967303f4082881a966f089c5d14a65874a03d40c483f885ff299417f8354964f1aac5934aa186b2010c22b42ff80560bfc27a8b3715421afc27f8c4b13b92bae5638a8315d52cde6b08a12964f0c6435b8bf706bd2bfe35f810300ca0c9c337834f15df08ac67c4aeb887631e40bcc10f02f12b0e11c834e957708ac11f88408f4b2d4c3d282dc85ff19cc1aa8abb14aa0bfc27a8aa085ff35841dc84f509fe254450b8a1313ba1b9436d843b0c1e0bfa55dc355005613d427f89dd1ac2284c3308aa18d4a1b82330c6bb189505e636d835b06be092434881790e4a155432e866090030404400407d80d601f2109c103064e0194109834e95231aac6e6406581f601922f2c3270dee179419d4a7d8d7a183c2ce8b8894af0ea452b4a6d81ea29e252bca9518f50126024804b06b520ce08287a1106529560158dfa842708ac1094277874e09da529c1011815019619a811f00c926d60d983ee8e47059439147c98bce17841018cfe8f8f192400d80130ffd1c2e32687c888db24fc1ce8924842708fc425417d87720ecc4b04065898a0192015c02b143200ac086c4f5145d0316080814480fb10b411e8b84805700ac192821300fa0134034806f021a1b7452982611212344c6e3810b023a02ac062870a821b29b4109807d00ea295203ec02b00fa294c339407d94da084c015807d0ce604940be87c716da26d203ec0fd023a0522015c2130056227c53e802b12aa269c1098673021a01f4478410d874a227c5078673149e03d409280750296070c63f898d01a60eb410f83f90fce1f041a286e1042217b414a402b805615ca03ec6df08d900ae1098a9100fa19cc10986df024a05f43e3846d05b203a402b80750296070c02a84f512a222544de89ed11da285c086853318fe12f44c4802b14ad291613086dd0c2235fc522407d842601f4548c6dd05b229f633982610dba04943e38b9d187a2db425d841880fb01f435d810d097929962778a6488db05f407d846c80fb01f4536c6df0ce501f603e810d94da015203ec21305b201f452a810d087a29f4540c0750c2a2e5422c8457085a2d84688811d02960324472410d82fa043425ec4f51421043603a812502960b6452b810d0979295e03a812502960dd41b886b711c6097427287cd1b69043630a8075024a052c19686f701a6239410f80c91b6a0a5422d810d0b76037435c4a5580ae1f1c52b407d84260b6452a807514f601f42368a7d89de2872236c12502fa1f1c5b68101083101f603a8a7b0c2a2e545b0846d020210f403e42d9809e014405080a314fe0b641f64a7b823a03ec0a44a6589ea2832236c17d0f8e040407d846c94ab015c3e38a5893ab1c647088b870e2d1fc6348868d0fe1231e2cf86328f8f04944ea42138f8e084c5148a0f0dba227c5278c6119ee10ec40a8125118e138c0df81b51a86106c035814500822bf422b4a53864a1b74092815b13aa1154521c0fd136b041420c49b1852e083a4b3c063015503ce3f78ab301e51f1e1aa84f50ab33314370448382ba1f1a109c5591ac22452079c3a5042603ae079832101d5084e17a821307f2120c1fe417d8dbe04944ea815b029205f402b477387361dca2acc4f51ac224420bec06b0255056e36f8125013305240a380c111c900ae1d281cd075a0f6c1ec83f901561f943f380ad158e056c3e0817d067e0d14015869102f226d41dd8559013123ee2ba83f891c71adc442c12b1695220e668880a905f08841458305101f0c3405544bd8366318c1f6407d885a01f425e4803820203ec42b47f9844608cc43945b780de16da0e9c1d315dd13ee53f84fb06e11f8611f822b10ad1f7e62f8d128f931bdc38b42fb87ee0fe417d84388f8f074c0c947bf809a30fa3bbc01502c23154055477391c62512391c541032d1c2e20e82ef0d1d1a2e07e81051091187e11c88568bcb03f40828ca48b7b098436e839b124225145f7832d05b23704085811d1a96211a2d8c883131d16ae08088468a4b098436e80750c262914149821105e60cf41fb83190ee5120e17d8802842707140e5809881e7084c079833c88df021443944558dba365a227c8ff074e2472212cbb112410ffe3ac8716878b34944bf895c86f72b0c47f433b8d7a0d2a140caf50472089c65580fd10e509f62f385e50b46396210cc0fb020221420e8c0fb0202) (ReplayFast.packedGroup 6 0x5f427686e10bea17f417a89751172258446f894312e21afc10942f589f209dc032894511c2260c03a8bf682fb009c1dc83b3075a1b9455684ed10a62b1c37085ed0bea17f417a899102fa336c4c542f589f213b4390827712ee25d445c8881128625c44b486db08761afc2ce8b2110c60c9c08f8c511bc2096c52f427789da0cb4572806501a60dcc1308a1e80cb13e44688b7b184a230a013cb8b09fa09dc2eb872107e61d5401389d11402246c4548bf9074e26fc2b782f500ca31ec37089930a6a14ac2688605063a2f442d782fa84ef1c841f987550bae009c1d9899309fa019639083f30eaa175c0138a0113a2246c13b897911522fe447b89bf11a61b8405985fb157e18342768a39144230a4032843b024a01441338269003e326c4b34027874e26fc2b7881117fa21d44868027185613f40db4c2b874e1b9427b8bb98f560fdc33e86e08f571eac3f2481189fa0ecc5fe89030772240419683ad137e22cc47e86e10bea17f43048919122e242c61588d903c62af46f9881117723172615c6e5155a13b44298ac712262e4609288628baf175c5c5c91d0cc72ff451f45d798562e2c4ad8a3909fa246c4df8e410d7e175c1d4866311ed175e469891b1c821afc62f859d0dca26fc6308aad0bae23dc31a81030dc217b455f84ed0b860a845c88c49144208fc6b58cf7082d31863728853158e1c9437084ed0cba17b455f875d1441317e1d683b30772264c4bc83270dba0dd461fc12518392e2e27e8c2b0e422ff447f88b312322e2c521c6bf09da13e4489890b1486312a331c39d127a198c4c94c2b95da3062592c6df164930762768a209833358448d47158c9a1c5459e4afb8c9e191c61c462b82022092121c6570c560c9c1cb8b85001e006406c82429593192c5e14a578036004c57d47c7925a27dc3e346978a7a01821c3c3870325069e0d384388cc70c9c0178ac885eb214c42f8ac70fde0bd45f544d387020c7e1008254836f1b94429885f158e1fbc3928beb07ee0fe433181a7060210e2013c3a70dca03d429b8091155a295c5818697063e0c8442f8859039607143f38ab3004e0fdc1a284d305f200c40db4c17805e06740cb808502c2211a605c16114c2065a564cac917ae08e400f801502c229846e48197010e020440587010bb1298629f85450bb3176437f801a85f71b941c08a610bad0bd617a83f9034e0bea602c06b18392fe637280f310be2ab25fbc1e302060532550c0750c2610ec1ac8aa10ef92efe36d8bbe97e72c741054bef80de05322d5c0fb0b552ce61f9872105b22b32521c325024a056c22a8b3885b30c9436f812502b60b645b68a4285b30c9436f812502b62d2c16c8b6d020a03f420d4bdd91e6067c49c4aad87522ab25edc22b047e007a5eac52b0e112d4e25c80aa8417082c11682230466204a105c8fd0472089c40d416d94aa29fc1928349068e1a6c34e8103020a0dd41b9839307220484105847102d92956192811d163a1a6c1ba49bf8e420fcc5a942a1845626fa0c8ca551169008e0c88541004627dc15082c8976323e467a83470f622ec447c4bd382ca3172093c4c5024e13925d8c10710a1208e2a4882296a700ac6344b1b8466088c00f4b1589220b2a564c0ff020e007a55cc32b102529561928b7e949f2e6c32888b49387194461848fb8b3a11cc56448238c961c723e5c6f70e311e3e32482a305851a4e2a08e028a13167c2e143ff8a920d6e328871c85ff1bdc3818737194610dc2a485410bb22132123cc69141d01ee281807a8293041411f8346821b1ec458e8db10efa208a022c247163500ae0158a19021a00ae02283ff134e00ac4b982ff145a283c1dc8a4f0ce601d43c789550d260524478853714ae31ec0e1885f029a1fbc07e810510562d9c42b82f30bda2b420a4c6e50772040c0a681490386043c1fc8b670fca14245418ac714521f2c1ad4693945a0ea4349810311e11e3e52786e507720e9c47d8ac717d615545758a290f1e2d9a47dc7c310a629e42688c7a8f1f0ee45418ac70f960c5a349c5ff126d0ffe022802b12e60bfc34983ff144e1ea451543ff8d76185449b8b3d0c9a1ab41ff476184922c82349c045149e283a2bac32b01fa0d322b8cb1d10ad137e2cf8bd48113192415187d905860c3404442f7802a270a022c2ff0056011427a896f13460ee450b8b5311da0bdc1d38951033e24ca17bc6e507720bdc38485710aee18dc5f54497820630ac6c080aa85ef214c42f8ac70fde23ec5f541b987d60e5c60b81b907dd07d618d8090833f08b424b40458e060bfc27a804515b61fe2022c2ff09ea13fc4ee807509de268c52a89bd112a254402283b9026205cc0e683a50d26137c3f287e704922a0c3e08d1b1aba29e45b3810f01a2084401681fb01d217b40a28761051e1e3c0638119033e07d2022c4f512a20bfc27f89dd00ea13bc4d18a55077204c4476804513122f7458a87c30fca2d9c38f82f704e217b4108857505e6361455c404589ea13fc4ee867305fe019449980750e061cdc43981d1045e021402287d90856221c5d1c1650a82200258ac3990dde0c6c1dc8a83089a2b1c68d8383193a1c9c06a850d16291fe63d88b1d10e61fe43be4b958d7a34e25afc4a1093e0b7257fc22f0442212a4e1c0fd098a047c0a480751385187e1828df48c3b187c1a342ff85fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x242c1ed83d903c6151c36e86bb0b3a02ac64685d70d7212e462e851b0b11045e032804b022e084c29287e50fce2b1c3e0879309da09fc2fa85fd0c121bbc393855505b2071c570c95312b2252c479c12518f10b6639083f305b22ce44ef8a1d04c2166a292c065042606dc08b8525009626fc1f983f705e61b842f685f50c12259c4b282310e2a0a5447986d180ea30b2109c1b700ca045c292804b04260fdc3f28ac70dc213b413f84f90c1617d42fe89130dde242c48c8b91122d084e0db82fd0da2240c3e186ef158e084c392452582e60e6c5978737064a1af429246d185fa240c36881c71c411b4619286bd17e62bd20d3c3f907ee02d40d34341836e1b841a0881082df1b3c0b7407f88d201fa127c6d1049d23ce36e88f2954b1b746584a618c7a382a2ccc6dd0b31042e196810a8be71b442f94a518db231923c3c6130f0d292619388708e6f0fcc39b49cb8dbe2eaa2abc6bb0aad26062428487000505be36d816e80ff027403f48fb8d9e2baa104c6bd041123ce30888fa91c31a845b941c18db2070217dc3a905f5022623580888977003425d45998c221662085cdc1021500ce11b8032827309d409c47bd8076272a2f9c5f30f7920be00b882e91bb1b7465c40af8db202ba419c6ab174d111e36c844690471674609406d8c2601b23b9c03b17b11dbe0f68c108e6f05cc3b9470b8dee0e4a239c6ab08e506b61d481ac82c71b640b145578a82155a34bc6d71be118ae0f58d528bd300ec2f445bd80762ff22d7c6bb0e15049e36f812680f715bc03d42a18d7e0a821e2c3f30789137e35d84de834b0cb40d244998db22d5a1bfc6d906fd110636a8ae0868b1b545f840598dba0162172c5a9093109de172876e80b71bdc38182770a8e1cdc651834500b62fa407d862a868b005434b42778dee00a419685af11e6150c29e86bb0c9a23ac151859f072e2e1431980e508821b7435c41918d7a209c6558b1d1065045e0db86e104ee0e941a282750322045c2fa85bd12b10d16408860b022e23fa13bc6e10bda0cb402581b7137e208c1a085f50bfa237407a898107ee1f9c13b8ae50f820f6c1ec8dc1068a02ac447821100de23846c549818c1217d42f686f705e6369c4b2898112ce328c32682310a8614f42e5878f0026006c20b49678bda29345f3860292cb0bcc49d8be7125923861b6814a91bb09d408b8921115b255c43fc9591097167459e43418bda17d42fe88d1119e16741a048238bda1bdc4df860b0bea17f43048919122e242c36e86bb0b3a23f4651864d161235d42e1857d085a08a4276881b024e244a408c60b1165045e35e8bf3022d06460c888b68f571edc4254697801a2092303cb931272175e35d88228b5f23cc65188da86431bdc30585fd11b2245c2a383930d76208c6468bd281db03b4190833e80970ee402588b90b5e0bd644089bf0dc213b42f68609149229444b882f512d116be1dc8c8880970ecc025827f8dc213b42fa898b19b62642025c065075a0cb402580d31afa1b8427685f5143d012e1d685ae808f011c025887505fa182c13f45af865a1b84276860b0e36244a032cbfd11661b842fa85fd00c914963d08af5163a35221dec5430d2d04a6027812901550bde0e583fc836f13f401340a984160d1a013c0a9147e009c46a89bf15da28ec0db897b09da288c45686e10f5217b43048a3513d20bd603a8b210876116412f8c9b16a506de5768a3b0dc213b42fe8609144628d45fd89e882fb13b451140a989fa02a40be895b074e0bd463d85270dca2ab447b80270e420fcc3aa89bf11a6078c0db86e10bda13e4268858b13ce155403a8beb10da1fbc55983f7068a0bcc1088294836f02a446981b718390bd6054817d12b60e9c50088a90dca009c13a885310be2b1c3f784fd09da234c51081b70e4a0fdc1fc82d1016a328418141b7875a0ecc1dc899301a625e20bec0a9181e26fc05486e502fa2ab447b802717ee01d425f417d804e05f405489bf10a6217c56387ef17d61b842aa85ed09da13e451089e705ee01d458d8bf7052a23dc17983a907ed05f60548c0f004e02a41dc89790e420fcc16c8c1c81531b940be83a7036e1b842d780a909ed0aa618280aa836f13f41dc83b3075a05f41d386e5004e1c840db896112d6259443f8881055213dc5568cdf0c7231ec57686350c7a237c491852b12ee37bc11883bd0c22167405685c30d461a7430342a98772009c0be81b711721b944298ac70dc213b42f68609149229444b889690f0e2c84431842d04b6047c42541b787660eb41d381b709ee18f457682a91322263c36e84731af90aa61d383ad076606dc57684f70c7a09da0dbc85f0fde2acc37085f50bfa182413b8065132214944c1417d89fa1b94013817d05ea06dc15482fb0dc216bc38380a98f5602a22d7c85310be2b1c3f785ab8e4a19e41fb42fb87e60e741e2846d033e2382154c9bf05ea1b842f685fd0c120aa443e88dd1242255c4a581e3005e01d403e85ab16c2298460b42a997ba1afc552875f11b506de4df856f02fa0bd4372886f118a0aa445d839d036e2ee438342a9804e05f417a88b1116e0c9c37085ed0bea17f430488d1119e230c2ce86bf046a335c1a785c7195a10a412d8e3d0552196217ac6e507522ab4429885f158e1fbc39283f7042719e4370417d804e26fc1d683b30772) (ReplayFast.packedGroup 6 0x1b82062c51b04fa009c1a0803906421c8447b81e3088609d46b084ed147230a45108661087633dc1338269024a326c00f87bf0189146e27c8179004e00e413e85a90642329c48d861511ee24f42a382311a7d143627c890a877700bc420435789f227a213fce5d142109f602483ba832304744394049807228cc02480271c860d0419080390d8a23dc48d893d03c6151c37085ed149a180c2768075144210ec3db83588093009c7218341007201241d2827f123606444ad4049804e09f41ab8e43068200e448d893d09a6256c07a8a790f8629c45418ac70fd20122269c6bd045a1e841decb1d170e0d1a024cb5f00921b141fb83f9039607145ad830284fb0dec13e8039146509f61a086c500721c8413e41a7864a1af449e8af504722c740d3427d8dc217c42768ae50bda02cc52686031442259c130843b04f90d5e1ab83bb94220e1e36282f486af0ee41ab837b807225e21abc3b30b6200e41d68356834b06944794357865a1b1437080b31afa29321a0c03911a50c86362872107e600ac4df88c8834b04942b1843b034a1efc22c42f58dc207f62fe8a1483730c9438d41b7927600bc2ec8840834f007c113893c82f3277401c89e682df2f8c1dd830282d702041c38ad482bf00bc674866e82b31b9401d87c30f822b1c0af816e822f1bdc38e40e78dee328a05fc1db1b05010e02184168153041411f834c804f1b14013408b81ce1aa4472403989fa00e2032c6dd1b6d016e009801d1949012e36281b680731b140db804b00722ff4032805b0fca2a0c2268ac70e5213b437081170f5213e42fa80a9011607f418b8249017e0e640ac40bf9322263c6b88982815313e445d8b7b119e230c46887610ba9016e0328bfd007226fc2b7804b036e1ca42a3834103c6016c08b808b0dc2069c18d816b0dde0e6405f8c83015221b43e18757064105ae28d8924817f1bbc1cc85aa81532b1c5af8a8300920fdc1fc830102f210e2045cb9502060cac054405b836e016c5fe8721120213b437087a909f2244c2fa89171216198448c406580ca1c844df81b700b62ff437b83f305ea078c2a386e10bda17d42fe860906ae06e437b893b127224b430385d700ea1c8c349816b0202204c112825b011602fc147435791fa26d401787b710350bfe35d86bd12ad0bd601c872880cb00e445882f5036e22d417f806485eb1c844df81b700b600e41f988df1172078c2a38923136a00bc3d541b9936a00bc65187b7104905e60d18ca10d220d7a01cc04b036e00e408b8bfd04fe0bd43f28a83089a2b1c27687a909f22bb40ac898b131e260c4c881790db6167447d843b128a15543d2415986461bbc0108c9902b2324c3d9876d0706035408c41799176240c4c5898f130626442cd81790f0e01440dc427f873609fc39b42f597fa045c01c804b036e0fdc1fc8c8305ea240c492851b0dc10bd60e28bfd022e012c19186ef09da1b842fa86790e4a21b43bd875700420e0c0ac80d505b31ecc3b6811884ff22ec4818925045a2dfc1a3810515cd056619186ef09a6175201cc04b036e1c8401c87e50fce2a0c56387c109da1b8427c860b0bea17f408b815903fa022607a808883fb22dc43e895712a6252c47f8959164205e43c381b984b631da0acc5fd0bea182c2f684f90dee0c9c35e815916f6204446188d1119e08d42ce8cd706ae1d720acc4f902b206e40898a428373245c50e8aa113c5056648c81131499045e370860b00b6045a044c3a514f100e602d804b007203d41d283f707f22d0c0e2808910da2acc53c811791720bd4480408985f20c041d280f500b626fc2b7804b16be1b8433c82dd0e4a1a44376833f0f8613b4541855b15ee207201cc03900b606dc39083f317fa1e4c2fa85fd0112069c47f40898dee1af40c888fd1232245c11d8158807306dc45b86bd064e22d437b817300b626fc39083f317fa22cc08b822d060a2f5c01c83bd0e3a19441598061072e0e440b483ee80731f6401c8088834f0dec4904191864e1af46f0875f163a1ec44094159864e2f5c07e810510360a7c2d281b8822f06dc37b805b137e22e445b88b3116a08b43c783bd194601963d488ce80b7012c032811700b606443f287e70fd2113456387c1034e0b64076827f0dc21bbc18e871f0fae2f4426685fd0e4e1c941c083830ed6197c0fe81ab0a1a05643cd8414834f06dc394827f09da209c37787d709f21c9c2aa8ae08323016c0c882d9034d1496308884a8a3717b42fa85fd1322212c4c741a7809601940d381b707ee0bcc37085ed0bea18244b3896504622cf414a859d0da10c865e887630705064602d8065034e045c0db832103221094370837b8bda17d42fe88ac8643069c08b8065009606dc1fb82f30e521e4c41385ed0bea259c43f892080b726fc0db8065022e069c39086e10bea17f4304805b127224b446d893b00ea29ec52241c7820221020d3c04b038e069c3f28ac704fe13b43c986ef0fae13e42f6860b0e4e1c9448c890b1226084e2aa865d177d069e0e38117137e15bc0258213034e0b661cc827e834f0fdc1fc8b4306020be44868875120610e40d386ef063a1c9c3cb83b08427071c08b8065009606dc10983f703222ff41bd4191904e0644597421385fa388441388d8838f045c03281b7137e0cb437b86e10c1617d42fe86090642236443b8919122e)) (q (ReplayFast.packedGroup 6 0xc9438d896d03d604940a5807107f9012602a8a290092284c27e88d103922b7c092876088732a1447a43fd89f227920e4ca1309fa234402480551452072456f81250ac2138c057805684ab03f461a41c9942613f446880490db20c940e48103069a10e42318254839328ec47a89ab142613f44688325163a0d241fe8abb03922462024cb9f147a26ac13e804911a21afc58e44ad804e284a024ca3d13560c9450984fd00921afc55d834888c70c9400c811d0fbe0dd221cc10302ee088c119884087fb3784111884084ab290c49d4201839a0e941fe4177823a0cc42db8a5082eb0d1c0828840829f1b2c4fe89cd114a0ebc1ce86eb0dc202e40fc84f509fa217c514893b11a22ab40a788f481731bac1ce83af06461b2c37081f910be1c24383848100021f4454187db0fca0e0c1c083f90a16188c2bb81750a750006375839d0d961b840fc885f0e0e1c2424083af06460d7c1ae84150fca1fb42268383070206a406a850b05a60804311879d14ea1e64567881d02ea05dc3d68805000209545fe860d04f212b405c4415875e0c8c365835d06be1bac1ce870704e20fe4167867d04f202d40d1830283f30ebc19186cb0fde1dec3ab827107f20d741c083b1059e02d413c87af063d053e1ce8131029e25640138a3d14a6246437583230d9627f44e686e109da13e450f89e50ac21a5c51c8a4d149608c403e884103f2168420a877b164e10e220ac6eb10be2f2c28d8cdf0c72132c23184150d31294e3658bfd1471053e46881e314a624ec535832b0652290c4208085029e064a535c8d11426009c51e8a8f14d61a5c5664a8f91a22464542c19f127529ae52983390d9624ec53587310ec529ae521834e94a7040c4b2439589fa23420a7c3af064602140a7839d0dd60e0c22687e510a61bac1ce8271072a1c1a521c239044e2102414c38310521c1a0dbc165036d27de31e847c9387292c3c948df91be06624dfc03b15f926d627e802693631c0437f8b6292cf00ec10b47c5805e0f741968abd191e37cc5ae41c98f8a0ea4518860510be1fbc3708b6700762edc4bb895903920bf451c4965973e23420e4c3fd07ee07241d681b911a11f16518860514262ab434386e08bdf28c4302887712b116062c0864d127517964bf85ef005e294c017819d032e02140b088488a3f01d43098290891f16743e2402b8076130c2708aaf0ace00aa21ac6150bc906ee28f81ba807b00f42478434823f131408f84e692c30f4c0dc41fb882210240f5825281a3364c6ca400b85aa00b41df80210baa061439280d103f6002a4a2c9fb16dd23ee641853905ee0edc47942f78c7214b429c8acf1a9e0bda47cc13b01ae345a403c6f91a151fc601d86c912a5090612082030d1d1a56403892688fb11f43f88695178120de3778836900f19244e1439585e60e52373c0d9072518ee373863b0e091fce3f9880686830d0446446d18db21b4221cc3230eae1dec1ae8381049226c21e1c69d0d460f246f343019be626620d5c3c3070606ac39342f986020be421c48f38a5a0fdc1fc81c51a9d237e4e7829d1c0d23661d0893e8783089c4fb82ca85ab0f041c082d50e4922c64a388ad80761cc2441c64f0c8e006a43fc231124d21f606c80db034d21de01d86e090bb21241138926905f11a423a86568f67096441742b784be0ada2ddc6d50f9106262dd86b8826f07b4645802a826b0c941b94133826604d409b87bc82671ecc1fc813303111426323850882d708bc0b5484b8c7a284241dc23109bd0aa66c582a9051920761d78bdf151e2e323e3cbcb153a2a6a3dbc1fb02ad1ece1fc8a850bd11eae01d8b1e8f4b0e644c9479b8b422ea44f947618ac21d820b5c0ab10ba0c340b5419b833602f40cb4797845a370c00a800d002e204a3b6ccbd12791dae261856709c91d9e51d86bd12b11d8e51886bf12b10bfe17f8cbf12b91d86350869b09c91cde350869b18811a463f287e715062a341af869117651c8e31e8aca8ddb24b432887c68dbb0c6c18e89608da30f741b94661952a1c1a23bc32514d5016e70887170c4e016a174c63105d219c202dc4770036016a32fc8f90a8a28b2303c6f10dfa26522cfc9f10b3d0abe37c86fb00260abc5d645d784760b0a2d8c51f15a516ae0838ac28b3f270444c8ace8b0718c468e45358a6a20ea28dc6e917a90c8664f86e514090bee01c893c8427095c10741a78dfe377a0d2c19b032e021c040888282f3372404385d8822f045c0bc891d073a240a0bcc6bf046a0bec5d84117864e044c46c81030cde23f2013c6c5022e009c2d540f389f2252a062cd350b85009e08b8027068200e413e80c512b603cc3078a390ece069c4bc40f3807224f4669823b0d6a2bd2062c27d022e00e40bc89930dde0ecc50088a913a203143628d6101e628e4436860f09da1c943938213144105e601c8721064209f41a08027022e1b1422182750dc235842f684ed147230a45108661087601441348c9b16a6069208bc11709f205e2269c95b02df134c49e4117818a009c1a0803904fa22a4500891b022e264c1d986ef127a14942698a3912b603d45e88c7f0f8629c40e581c5158e1fa40b783f6822f0d0401c832104fa009c48d80750c2a1aec2d48ca7127a1c5459e8231022e160c2d0859f0b96150c29e8459003610b420c40c58d8a146c06285ab957e) (ReplayFast.packedGroup 6 0x16765ba802684cb0994013426984d2009a12fc25f004d15de2ef802684b7096c013426784ce009a21dc43b004d12b62ee8026893319b401344638cce009a225c669004d10f62d2802684c3098401343fd8bb6009a1f6c6d5004d0eee36d8026876b184401343958c26009a188c60f004d0a462e6867484db173413642738b9a19c2137c5cd04e5071e2f58026836f178c01341878bce009a0b5c5e1004d053e2e68a4c81a7168c01340a38b3a009a050c5cd0879026e2e6826e80af173430b40558b9a015a028c3270f29013e35e8716809b1af452e401783060e3a00ac5fd0d05003602686cb002e003400a88730dc217b4028804f09da13e444d888d03ee009c2fa88aa809b2204051805506fa026c36c80a1009a0fb453f404d81a6220404d86df009a226a069c88101361b7c069409b9102014400b800d009e005443983770d6e2a7c276889a810f13d4439404d809a013c277814b03de227a02ac881009e0144050809b01462fd424c8055078e021a069c017001a00544e94087915e005c00a800d1092005c006801510e600e4455405594fe2202024c0d90375009e02a8a29004e26ac069875112ca07bc453804912ee268449d404982d603a40248a1300aa28a401389ab01a61d44043896503de2564453887709f213b44f28a1f029e246403a814b021e048c4a287bc82d701244ac802713560154514896503de0534509887709f2279403a8919029f182c51c40d3942628ec49d804912b201545148965004e26ac0f788a7057e1d82043c0d31476021c50940d380aa28a401389ab0092256401d875101a624640a783fd0d7638e20a7c0551452009c4d5875101a624644b2804912b2229c2a3857711ea28c41cf893b132200a40bd8976810f009c024895900120eac1d0893b11ea021c4c840d392ca009c4d58055145207bc1ca8410817f07ec205831104a5021e02a8a2912ca009c4d581ef0776061c0ce4027947201244ac8757036e034c4c880871476009c518814f12ee24ec118896500aa28a4453816b017d06de0698991010e28ec0a78977009225641f987b912ca04c42db81b6817f02fc148829505be203a0b5c049137e2562013c5a91276021c51d80d313221bac0248959063a0fcc3dc89650262284c0138091147a23d40a7897708c60154514896503c616dc53d80bf029a1ecc0e340d39276021c51d80551452259406981e307e601244ac87b90262229c1dd802f18162104042819d090614fc2a28a13004e26c40098a3d05460ed42be816b07221aac3a486270cd60b1c16480ab061a34a422543b581a60154514896503c60eec0178c0b108202140ce854507e601244ac80870f72284c0988027147a1f144bb853f00260a8c453816b180e0b246948a4d16cd05ae0698055145225940f183bb005e302c4208085033a15141f9804912b2021c3dc8a130262009c51e87c512ee120c45383df14a605ac48c40d381a612b447a40d394720ed44bb896501a62b7a1dac08714760fcc02488f512b21ee44fe89cd114a0ed4509853701ea29b45328b0314e207143f388590d310ed6043804912b20fcc3dc83b50fce1f0438a43b5876a0edc0438a3b009225641f987b913fa273445282f710be2acc38aca6d142512b60438a3b009225641f987b912ca04c44fe89cd114a284c013853701ea28f458183dd0fce28e44bb88fb153a29b20dbc4ad1479021e02489590e2a021c47a83a50ecd021e49d896500aa28a40f18547077606740cb8087010a06da3b3c715142625940988027147a0154514874b0dee259445384f909da279450f8b510ac21dbc498471593221d9c51e805514521d2c49d804912b221dc51c8055145217b4526860b0e2a24623b3c04912b20e644b28131095915de02a8a290d7615da231c46312311d8e03a8125181a2d1464540298dee25f40148c8a8ec328e43abc5bd12311a5e37487fa8bef08f42e4444b889628c20c3c02f114e061a225ca390c7a112a2dbc06f0b6e0cc4528444b8b5201244ac89190bee112c23e45ef83c23002100c2fd040116de36c88a700d201bc420894f0ff91606208840b061e094a1fec719000616dc1fe43bb81f604041dd453b863a0e8419e4463809217ba21cc15d0e150c560348db2830f0204042808704a621044d88d1e8093012402a8a2882eb04141a740498b02012451d86f706721d9c0ba89ab127628e45098039147a1d2c3e58e1108c5012651c8a13009214ec48c404982ea26ac01c8a3d09fa234402a8a290e0601244bb86cb0b020c9c19c88a7087205cc37087a909da17b45268c2d0ec6287c3af82350b3601d46f085610d2e0a5442082df0b42223c18a85c71752061c2148550887313f421c88d08d33320c17b45818b0228c451c80491c5916064c8805514520ce40ba89ab009225dc0a7876714761a6451e874b0aee01545148175135601244bb8991029e28ec34c8a3d0e960ce43b385808d3305d44d58a13007228e22dbc651127515de2a1853d07fa375c5b14175973e05d2231c7170a7a19245b143fd8dea1bcc5b14175809225dc46881751426118c1fe86cb03de10441ca8731123114ee024883912ed118e468817500aa28a43a789c3147905d619c8a310ec62c740ba43fd89ea28a21cac30b127505d655d824502e90726208840b07a227ea024cadf14260e545098049114e))) (q (q (ReplayFast.packedGroup 6 0x18f451380b780ca2454515808f131a24dc2de8a4912a9017e1d48bbb15961c3405b81c510be216c3f7878b07ee2d9c02f86808277265c4aa813b0c3a19ca0b3c63d15ba2a3410a821d0c761c143b286968277023c4c68301145e1bf449b83cd07d604ec42b896d0f2a059c4558949053a283c626893118cd04ee0078a0f04c6023c4c68301145e0f3437e813b00a216c42768a1b0dae1d0c30ec065122a28ac1808a2f141e2ff466e896118d1098e047898d060228bc37e8937079a0fac1f98247141e323c42b80850c3a198414e87530f12098c05588df02ba014400489548ea7023c4c68937060228bc37e83cd07d6323c42b80850c3a198414e82b3121d198644f82c08c3b023c4c68301145e1bf449b83cd07d6323c42b8a2b00ca245411c85bd12a9098e49b82cb16b202144b6826286030c0451543c98b02075447a88ab07921022047ca2b011e28bc180c0651399023e047813b932e2552047c065122a28ac30589c70602269c5078325011e31a44d38937132204ea180c065122a28ac1238a0f09fa0e7418088cd12e618744788ce310be1fbc5a183ad037219ca30ec32509fa233403281030fc21b240ad8a1a860301944ed40b9874e02e443b4263926e00bc042808110ae094c180413b934e24dc19282470e062d3c0f58931111e102452a87530db2023c09a813b04c61872182c30d060a02aa307c93104ba2dac5a2451186161022005c31d07421bac01d8bcb0f8e14444298a83089a2b1c005419b8336202c0cb4065960a2334032860e83f304741bf41a18dd62c44414866103420be205cc6eb03f2000405c885f0fa21c243e084d11535019601d86c70d921b2c4aa8a1b12e60c94092806494271afc247472b86621caa503c4150dc127fe151864705911fce5728dd488f70fb41338cae884f11ec21387f3095d27f612d851e93f718545a449ef83d62fba4f2c2df14cd276e48a86cb18d91f861a386e115b21afc60487e08c570c945a2862b1262223c5e681428ecf0e5403a87668da30cb436849d78916121422d49d381461ae246fc89f11560ac40ae88de90670eac41940d1824203424e7c3a114dd1e861d681b88ae30b8c189402380460422123c247145a265c4aa86bd163a24dc3d085710c3927365968914938f2d9c4b94175847205d24e1c43b023d02a619280a88ae328b44cb89550d7a04142b849bb9262052a4dbc43d15ca0cbc35c49b18db237124cbc997136e2452307ca0f09fa233451589b115da289c27c860e936f283c51584fd119a21dc30485f50bfa183c51349b1963e28aa4d5c253072526861d687bd021e0f54431893100de052a4cbc5bd1455264609088aa930f100448c897d82420dc24bbc03b15d925b61998a068c1f278450784ed0ce6183c1dd87870b46047c216825b10ad259609080aa8363102c16f81b1018f031c0554959820a0a9658e801e84270ccc1528212929f006414f802f170907261998335003d003600681c8817f003405f4763801a1d8a014c00d00511606006858091bf003446f4137801a04da0e9c00d03a5010e006804283f700340fd42bf801a0afa154c00d0551069600681a4841300341044497801a125a4a2c00d15011f1600687c489470034251493b801a2e5a498c00d191524ae0068a868ecf00343b34599801a16623abc00d0ead246600689fa921f00344f7478d801a1e321bcc00d06f1242600689da91f700344eb48f5801a273a473c00d1a2123860068d2891bb00344e34613801a184a468c00d134122be00689ba915700344c34417801a105a20ec00d083911c60068470914f00345b048a5801a297a20dc00d0835227e006892a88cf0034233489b801a239a002c00d0009223e006896c843f003410f488d801a253a440c00d1261218e006890e90c30034484484b801a21823bcc00d0ef11f3600687cc901700344054253801a094a055c00d0155210617483ec906714dc386477f801a1adc355841108161dfc4fd482391c604946c9438d801a15845a8876f121d060e4258a1480ff00342428491010a05740c1898709820b2c534829d071a0e2c03f80aa903b1ac41a4481590e600e400f45cd875629e22ddc84d09fa21ca174c5cd05d1009e2dd8026856f0adc01342418482009a247c48f004d147e28f8026901f173463747378e6e009a0acc159004d20365df8026900b372c013406580ca009a3fecd7d004d1fde6ee80268a4b149401347df948a009a3e4c7c9004d1f6e53e802688ab115401347c591ba009a251c4a3004d16e62dc80268f732b14013447388e6009a39cc739004d1ebe41980268f5b30f4013479991c2009a0b1c163004d07060e08026888311040134345868a009a02cc059004d1e1e3c380268ecf2a9401345998b32009a3b0c823004d1a3e347802680db01b401345538aa6009a3aecc79004d14c629880268eaf27fc013418b8316009a38ace3d004d199633280268db7205401346d59a4e009a34ccd7f004d1a0e4cb80268a2f173428b4675983e009a338c75d004d19b662880268cd335d401346679a86009a30bcd6b004d083610680268c2726dc013461199ee009a307cced004d17ae64880268bcf335c01345e39646009a2f0caa7004d177e57880268bbb312c01345db901a009a2dbc7f7004d1696431802686a30d4401341f783ee009a2d1cb21004d) (ReplayFast.packedGroup 6 0x23e41a6430188c2024c04b809508ba117c4f684ed0b3e13d405789f9140217f40038a050c7a14742b083011411098e2b08586845710ec2284167847e08aa057c0af02ce098c39b4457846a15d2131c3110876168c051867105da098c10a82a18ac602ac3df84b908b1098e21d89ed0eba048c05587bf08b2013627a84b8804f27b4230845f08ba025c04a809309da13d427e84f90b3e23144ec85950ac21b5c0268cd5004e2534123843b0b72128a026c9ed09ea165450084610126025c04a845d08be13b42cf856109f227643ac84fd118a17f4131843b16ce2f144b5402793da13e44ec892f004e18541888d611219009e35f89ed09ea165450084610126025c04a845d08be13b42cf856109f227643ac84fd118a128424e849b04760a84216806b0152172c2e38457004e18d42c9804d1a610a8635f84610126025c04a845d08be27b4276859f0b2a1b5c27e88c509ea158461b867f0fc61e6c15045958b2a001c3aa459593da13d427c89d90eb213f446284610126025c04a845d08be13b42cf80070ba62824500832110d21e2c2ca8cd50eca253412385bd0776168c4e1890d04b61e1c21687e28ecb1184049809708ba117c04a89ed09ea280400384f913b21d642e98a09064221a43c5859519aa2bb435f89ed09f2276427e88c508c2024c04b809508ba117c276859f077610ec18880a3138619b433886270542170c11f87e28947348c013c6d70876128c18880a30bbe138401386170b86171c261848d00391d6e130859a8eb31b1c2308093012e025422e845f0d92167c21d86cb12d627b428e8753978a11f23a8c1050fc51d2e2f8813a8cff0cac19487e28b2b001c50284a1093618f42fe867e8277165409d451d88c2117c22e8097012a024c36286c90a3a2822115c22b0fc5098e0038a050942127424d863d04c501362fa860908762762003ca01000e085439b8247129a1af40268a090de21b5c30e85610e861cfc177880f0e2d01363a58007009a1b343a886e0893f150c001404d842a14d40038247129a1cdc35e8a09170201342b0849f0c4e2b5a3a8c0070bea28023a5c99f007227b228ec5610b3d11f627e88c4867718243c94007800e02be21089d8800f001c4cf89ed0a3a0cec4a6800713da13f446284610126025c04a845d08be13b42cf83bb087600ac504847d19aa0c441c685df015d11f619d847d12990cee230845f08ba025c04a80930e960cec2f686e116ce1e4c364896b1412167c21d89ed09fa13d4462874f8ac22f123a5c3bb0e6f27c427689ec86770cec4f68007133e147601c8a0086770cec4f684fd118a03f408287e30a3a1a5e27689f08a3b10f421d833700b2096c500896b1072243219dc9ed09fa2314504846108be117404b80950126147419d832b06521f8c03584ed0b3e10ec27085df08ae159c21580ae8a3b13f4462846108be117404b809501261adc276859f0876130c2ef80af14020e344fc87a902b625aa24fc7191c2214f405740078e6e001c4a686bd08c2117c22e8097012a024c24f84a1093608544f684fd09da23142cf81ef0776102c1d6851d0a8614f405786f314021c5c34b86350c4e2adc50485610e7d147666785910b1614743798981015d1cde10a85348d2f001c4a686bd08c2117c22e8097012a024c30585fd121a335408982350222028c19589fb0fc5001e50080070b7a2432346c3a911e50b5637782d483571bbc0d542bf87e60afa26cc6eb09b115be3678836826f027c09b454d8ade15322a5c56f0a9519ce2b787588b1f15bc3ad41f38ade07ca2b5c56f0ad5153e2b7854e80bf163c02f45898b12017a2c6c58d00bd162e2c5805e8b0f161c02f45918b22017a0f6c1ed00bd07c60f8805e83af075c02f41db83b6017a0eec1dd00bd15762ae805e8a7f14fc02f453d8a7a017a2c2c58500bd07be0f7805e896f12dc02f44b98972017a2bfc57f00bd158e2b1805e8acb159402f455f8abe017a2b0c56100bd15f62be805e8a8b151402f45438a86017a259c4b300bd078e0f1805e83cf079c02f45478a8e017a30ec74b00bd174e3a7805e83d307a402f45358ea2017a253c43b0bbd005617e801488fb00ec003873112190e3635d864b0bd508764da89ec800f091c0038525125d02be00e801b00261f8a003c21d02ce001c057416782ce2312057c99f015e04c413e4337877610ec0c340af8842276450486f10e9627b427e84ed118a27c41c6842113b227b427e88c500ea28243a586f1048e0fb41ca833908761e1c2b08b51015e00ac2ef835908561dbc39b8881066d001e003892e884313e44f64301893e128424d86e51a19098e2ca8d30848f25dc500421d80be085627a89ec82cf13f44f6413b893a12842e940cf8c7a180410d847c816f21f44708508811f0e741384065874e1f0454680ed1aba146c29a86390f69017e50784fd119a01945158247011e26341808a2f122a24dc305805f0a4e14dc478802f100624ec4e3405f848e1c0c09d875b00ca2454515860b134e387c1808a2f011e263402f88f1016e289c31e80cf107a1a045b3865d136225ca067c247145618f450784fd119a24dc047898d005e200c032891513ea271444e8add151a1c1434684a70b66084420f8421084627840b380cf10ae02145c4405f80ca2454515860b0276269c70f82470602023c4fa889d00be)) (q (ReplayFast.packedGroup 6 0x16041e4c1dd03e202aa1e3ca1715b619fc2898b3e8337192c0288a19078e25bc3678253015a06fc45583ad0aaa0c9c4de86e50b0221c40fd819b0792070c50888c90ad62fac476850710ca21ac2998a8d10421c1431d85790a0218f432084b08c971a5c325838794220e1c50c46cd95da285233fca170dee19fa34bc69702db1cf40b642398c7a298442c87050d0e2c7a0b6c6fd064e0e4c32583eb0e7605b411c887301be1b320b6c6fd064e0e4c50a864b14221ea44b7816d1192140c279856114191b3611686a50b2e0c9c1ba4697936225bc325868d942207f45b3467f942e2b6c38b8e110c92221a325c15f0cde03642d8464397022c22318c3b902650b4637286c513462254429885f158e1fbc39283f907ee1b8465080b505a2331433c83028b570304499459b8f522842246c0a3046a1afc1da859b109e2cea237c2e70155117e36b85610e85066e2c0840903e2094a0bccae508bd0306017832719d2066c237817910e608e42d5882d010a1a740ae86310c860b2c160848d053a26e406080aa8c87087c6f3878c8c63221c4518775043e0b02237c02f032e06740b0846e8c371da4464427f942a1b1413f83d997fa244213fca150c360f641ed80ab0d8a1c84499830515da2b94130827f04620ed43dc828f0ada18c431380bb0589186e1968b2d12221b1457687fc83371c040b2819a8b7314f42a182148b431c84093459f8dfe1c044434575874e26d2210c12711ae33042ba859f084217b42fd860d13d628642768a25054304942d1843b09c609a415040d1813a03422cfca370c0a10862ba8cc1024e235c53b8a1909da289436f81250dc200ec422895f0d6e10840f688e48b2b04940f7814b104601c4447871a8aeb2e645fe8a4088432e641928b25024a056c6c980fd1335049e27e8126843b1a943c941718a7e1ca20b3c32515ca1ae209dc4f31419049e50a8b2d143101964a889331192040c13a834719f62de4113887306561a943708b670d9225bc0ad8a0c80bb019409381710d761bcc37a8b81042a04ec2f5805c8277049c0328167027621fc482413b970217ec3c940659702019437b81670276358410e413b8842254409d88fe884308d4665421d843a059c11d8b8105f70bec499421d970205c435d86f30dea049c10a85eb094101965c081670dee0ce403282750841019619c821d073226d45808910800f001c03240b9800e02e20d0c0070341148e0038a068003001c0004415800e105217cc00705f112c600384b085ef001c17b4521800e1a32181c007060503be00380ee8a3b001c3ce44b7800e190a251c0070ee1117600387fa849b001c126421d9312240c09dc9b504621092093cb8102761b346af8126827705c435d813b0bd6087422e84a4827705c40b386f50de61ab435d88870036007402185c1062204ea250c0f312a1127e25b859086ab080c136412786aa049a24ec1ef0b15126e2148dd8892f279c23ec4f9142911863fb8261173a0fea22fc2610f71049e0b881670dea1bcc35686bb110e006c00e801318ba010c6ec812686ab0d540b38231126605c422ec4f504390d560b8835504391146304890a843b14d424f4167843a059c4a886f50de630e435d86ad18e2172421480f282cf1bd437986ad0d76114400d801d0026105c0b385c888a31ab435d864b137e170a222c0a5160d1086137891106432cb450a426f936a00e43d2895a848f1414464421d8d76207210acc3100360074009881482e31bd4379864b02cf19345e1413b8dea1bcc00d801d0026049e27c87fe822f12e422940af91f6234204bc5210a461ae204ac52302e1024e2b084e0804f08d45794007842a27b434b80af0d8e001c01385630ac2282419088690f0a024c4cf8167022d024e0578247129a1184049809708ba117c04a86c70e9633540b3890d084224644ec8db50cfe044a013c9ed004e13e44ec402788c2117c22e8097012a024c0938cd502ce009a093c835015d009e228899f022e28240578247129a27b427e88c5121a01d4093813b004e001c35f82350c2a166c14a82df04de125c19485a11752171c21484450aa2161a08bc9ed09fa23140578247129a001c502821d04fa0ea408b4451815e091c4a686c7004e27b40038a0508c2117c22e8097012a024c1a78167121a1144431825314122614190886510d22a343c28ce30e9623a466a81e90efe044a228c0270a2224ba180c07503de052c20781231231049e4f6812702ce2434180847c869f12e40f8805e860302bc123894d0dbe0c94092815b16da1d42127ccb50d3a24aa0b3cd61015d04ee4f6830102761d4c4b5413b89c6043c0578247129a1b1c0138007049e0c8450486d709c21abc26287970e86059c48683ad13f2181409d87d50c35093e0578247129a1b1c230845f08ba025c04a8093094221b4434877b0f0a093c3a5890d046a3352180ca9109c602bc123894d0d8e009c0038a0508c2117c22e8097012a024c250830112d61144270869b0dae2824372832110da2194434877b151a1e14127874b121a335430a8db90c6a1c14293834f11f2162a228c3011522138c0578247129a009c00389ed0d42130c228805f0b1612cc2a884fd118a040c1a643018ea627b2057ca01015e27e44f6846108be117404b8095012613b427e84f90b3e23144ec843b06022f143d4896a88a3) (q (ReplayFast.packedGroup 6 0x247a166c0a3036d0aa601d8bce852f17f44fb42818dbe223c619890884ff2aa446b410d9432306c086827f0dc1070e08181c2826f3034092813711c904360868a370bfa290213fc6c70d922e641308a25064a2c92086c6bf021909ce07e811d0c55098e35f845682bf0ea41ce88ed1266057c4c4424f8b7a25420f9cbe1019d04ce028898912a200ec0f98a1507b201444a881331192285401d8895137a1b842f686090bfa277450880750146093a099c05112a20e64131896f075e04ca131ca1500a2254413087ab0ed213cc50885a31419093e10e896f0172285c59e8932843b166408e87de83fb0b3418141f380a2254401d86cc83cf04ec46441cd83ce02aa063c6bf01460ed411a85c7006e010418a848d029a360416f80c68293091435f8b1d029221ca0e1c1e3029906ce1928b6880a30144499419b87ae218c48c81f10821045644781f10019020e204840b03ba2462028c0510c6a020c50b8adb00061c5c37986f5110e150c50a81fd0399020e0288083064a21c40c140c18d7e08ec2f340bd89161542057c3af0d960c8c37587e50fce11345468381015e1c245768b670c4612042f884b68107020c4b740af874614b2046c6bf0146179c24a85c881071b2c37080510c6a07f450a4051835a01444c481f3142e1bac041808d13460e74383885f0fde28540fe8b6712de2cac057821d143224445a181c3075a110444340af93460e741d982d0811b28540d681fd011a22ac5b3896f064a23444388c5b01822842046c1f3142e01444c48409082202341d188ed03d2078403d408d875a06b40fe81f3142e01444c486eb0e0e214c42c844d15d2023405e88630366030408a408d85960b1c108823b052e28440468380810707cc50b805113121bac0d6846b142a07f404184ab091202bc47683a3177a0bcc0cd89a3152e0b1c1738408833707f417e8b67122209cc4b740af810612ac0d68a1503fa07cc50b805113121bac05789a3073a2d9c5958bbd12de0bf410e8910815f06b450a81fd015e165a041c1ad142a020c4b786cb03fa1b82041c08311da06b450a81fd03e6285c235805113121bac05789a3073a1c1c3c986e110be286436487ef141a066c03d854504c5020e0d68a1503fa014412789a316ce25bc19288710106234450888ab18b60302041c46b08120f3c041888e836706cc237424f80a226240f98a170dd628541d1870710be1fbc0d681fd08d62d9c4b7824f122209ce595821c849f2d9c4b786e106422b043648a191192066c506421d95ca0c9411682611b8e0aa41ca89dd09e21da45068b25119107f630585fd0bea2444508822d142507ce0d686bd0e2e017450881fd035a1af438b80030de61bd44438543039b01ec0dac703036a165a0d6c1ad142e2b6c3288649110e1bd438c853d0c9a284450a85fd0b2e01ec0dac325142e2b6c14041ad835a1afc11d81b5196a25ba0e1c6eb073a1c1c42f87ef165a0bf46b08b4314322e9457283ad0df632120dac6cb142a06d410b89dc836b1b2c0d68a1507b208ec08986bf0d6a0cac19489fb10e506b60d689a3070e06d446488dd12620f541838408836b284450a81ad134601444c486eb026206d4108822d1222298411c88590a4e2ecc09c83a311da01ec0f441b5870e284450a85fd035a268c5b3824f12dd06b650a8a11018201444c4839d0dd61c1c42f87ef142206b42358491090e28542fe87a912de2a24506819b00f6098a0cdc6d9064a2c940ad812503720bac07e8105088e0eb4439819b04ce09cc39f41ad80a226241ce86eb142a1c1c42f87ef0e06063450888870c4e1be42fe87a912de1b6439f8741075a066c5448a0c83370c942b0807b02b6040c5c688ec831b11a423a865282db0eec21d8c26822b175c5084051942a0c9c4388a1100a2030672e8a1880a301441938a15022a0f744b7859b064e014408a8a150dfa1afc11d866f0182182c30485f5122227741f680a30e2a27ec35c80dd10e5045637e8743072221043a240c187ba165a028c64b00a20c9c0c6855f02da069c4438a15136225bc5b3868d0c1617d435f823b0c9e123c48840518c9601441938a1901821a741cb8b41053a06fc13f83ee8183192c0c68321122208b40608327034e1fe446484f30ed228342ae8563110e0c14259859109262c52060c0511346192c19381b5035a03041d68393071e1bf42cf829d143202ac3e683b9017a25bc23b81cd043903061e38051134606342bf80c111da0ea40e18555022a286431b819a822b0f1c02889a3031a15fc06088ed0752070c193864b034e1bf40b6855f0ac22d0440589b1110e2834369821f017a07b44b788c9142a04541fc86911422073611d865a835b0f1c02889a3031a15fc06088ed0752070c32585550d3a1afc5a083ad07f21f94563819b14320f74346896e83371b145f5418d80a2066c0b689b112de063435f868c831b014432583c7033605b44d8896f0dfa0c9c1cb829f035a063406081f302ea21cc07e866f0d1906361e381ad064e1c0c2a7818d069506b6325805113461554193819b0dfa0e5c5a0829f075a220425888ed171a0ea40e685330fce1fb45468821035a1c342bc8a150cf61b82258cce918a9066e50c89a3064e1e4c2818cc504fa044c48840518c960c9c02883c703360e4c38084b10ad606d42c044b18c960f1c0cd838f053a) (ReplayFast.packedGroup 6 0xcbc528404d8db21d2415686f9169901060348dba801b01340068041040e088449984ed09f207aa020c00d009a0104092811d006a01d40e0404d809a049408a404d809a13d4006813d044224d4276804c827b00340f7814d007e045408e804d09da210a026c04d166a24c40bf813d10e604740a5413d827a00320bfc00d04062b4448c817787a225f2026c04d0ec62834277800d009a04f40f78c23023a05fa09ec22f12650136006828513ba05dc0ec803f009a049409e41d9801a05fe4398221126505de5ce813d89e2283208acb45137501365a2893102850106006828300de223c1b8400d808200341c3860e8083013427881d904ba076c0bb813d024202ac08e8115009a1354050825909da2774439804108a613bc25c4177809a076412e8931029601d455584f1009b05fc0ec825d03b624c412c8177022a07ac0a58d83023a049405580a113be210c0208a0d009a114a0f5c07500de0a044ef417f83b20974498817703d6052c037828102fd07ae092817e83b724c44f78965028d07660bb8987164a0a2c034806f111e21841b886a7023a048405581d91086083c14d893483b305dc4c3828b00ea01a4037888f10c21a9c1b8811d024202ac27887ff041e0a6c496417782ee0764145860f06d6052a0ecc177123207646c141778d5605dc143837882ef183c1988075065e01a43ff84f11046210a08ac76704c21f1408a828b00d201bc309888f06620cbc3d688a50ffe11c4233812509e22e8208ac7c5022a01bc14487af0c2504561308ae502ee027c08a83250ffa09cc1118233164a0f4c181411582ee027c10e826115ca076c3fe8b2506ee0f4c08e81eb044210f4120856d08ea18bc3b384c9136e1b0452c811483d709840ed8b250ffa0f4c5728377023a05dc0f5809f060600fc0a64303914a10742b6868e83b705dc0f586b703b604940a1803f1109076e19783310d6a05dc0f5809f04c22b9434781db07a60da42b68143007e22920edc17703d61f1420341778ece184c4478331065e1eb40928177029a00fc0e0c7ff09e2210a0bbc1250ece29640f7402d805a2852076c03b1c81018e0f681db015500b6031802d12f213f461f88d280c7018c4c9802d12f203b4025837f1481018e076804b148200b44bc86d909fa234c27a84ed1442158409284e50d5e13f4469802d12f213b4510812501da012c52086d9147e13d42b084e50d6e2f140bb831d0dd6024447b81e30606007c080814500c601ac4468055038105de18e80ed147e1bac04888f70096290436c84fd11a603ec0bb891b10ee17ec55f89c318390c0e07684f50096290401689790db213f446984ed09f228844f38561024a1d746b08b6d123503b616680ed060613d4654430389fa0fcc19c872104fa09bc4da83c70ce616a41d288f70a8e0c82166c4fd0e1e017413e40ed859a13d407642cd89fa09f41e385a9194e1c5a076ca4109fa234c27684f91442279c076802d12f107fe25c860282af150c29e8cba81db158405b888d08bd02de0f684b900bd00b64e888a9127a02dc16685a9142a022447b830313260e645e8871f10ee03b410885ed005a28fc02e86bb07fe155c2848cba805b00b443b839906361b2c05c86eb0bf6055c0ff84d1099a2ac2181c0b7142a022447b84fd11a60b3449e802f0606012c52082dd003e01f425f4303805e017435d843707fe155c2ec801e859b1b2c37082cd0796288216ec6fd01f6347c44083df07c2077c3bb42cf99ca234a166c5ed029e02cc30182cd04f21acc26184c5083619c450a806d09fa004c13e846314810b360a7860308760eec2708a1509ea13f42b0827d148109e621e825b066d02de05b81f789ea285205bc6cb0dc20f2c51087c3158e2a0c49e80b70772346c18b810f049207dc166872505ba1b942aa8a3f05ca09e2166c2490bda19742e883bb059909e62f68a2104f2246c1188b3d1b72305205bc6cb0dc20f2c51087c3150624f452086d70ac202dc18182cf147e32a426b43038bda053c301843b176a0722167c8a914e221643f486cb0dc21f0c54189d1082a264c1d383cb04f2246c2f68a21127a16a416785f913ce285427e851b11a630dc181801f005e1ca40fa8537106603d431084b708fe0092181c23100fa10d4394863510650b3e05184970393072419b4279944217ec274860d157e30a40e4c75d0492043c15440b78796288452085610d961b8453888590fd21f0c541893d13a222a41a9852704f232a42c28a3f074e10543868709132618d437186210dd202dc48d80b30bf6181455f8739096e185c0b68479003902de51086d70bda0c6c36580b7021e0aa41af8249075a1d240e4814f0c06118c0b6843b184232ea0e4c1c908fa30a20e4c2310bf20ba44f3843503920e4205bc6d70bda2c343b584e30d42285427e84f911a6279c03a89d70876051465d80b7029d09e629383cb144229042b086d70d961b8453888590fd21f0c541893d11520fbc51f83a7082a1c244c986e308be0eb444085e916aa0fdc1fc80ad04f20b3c0d1830287df29042f68b810a8614f439f8cbb08c618b46b0814f167a246a0fbc5ed029e07dc30143cb89da28521e3c6bb04f90ece47b893d11be264a1c3c3091261036e06d86e6846f08dc4fd43218dee0f2a08ac535001a04540ee891908110c5613087f285bf0cac25442d18842))))) (q (q (q (ReplayFast.packedGroup 6 0x52449f84f90dca24b4276893501e229e45b387c314e217b45418ac710b231ec26583e9127a164c2fa82590cca136c0e4427384be2f92078c93309f224b4078821e829306bc49180c712420c6c499808f124e13e427a892d0a6a09cc5368a79067a236c0788149141509ce0d487c3150609cc3c188fc84e7023c493893309ea13f445a81ef0a6a13e449681a9035e248c05f8289184506a60d48941126609e449f870f04e6023c4938279127e1d3449984f5050503c606389211266023c49380e901ea03c446d85ef11690a0e2b0845f069e218a13cc0c7124224cc0478927001213d427e85d30ac2127445a40c79266023c49384f909ea24b427e84ed116a24d40f780c71282174c2b0834f10c60c0420785710e89031e063893c804f1afc01385dc818f24cc276893509fa22d427c892d0f262cac2f685fd0c160eec4e1893911fa031c13c8812841324cc0d7808f124e1af458e822b041631140f785350816104417084ed126a09d41dd843b088a0c4c10481c7069e1cf41f8422b8d7a0d1c1a481050505023e0d78923011e24e43d4893c811f0ab404781af12461b2c49984f909da24b449a893d0096250411582fb178508ae49984ed126a2c2c49e84f9125a06bc49186cb096610a457e822a85f70bec57684a685f706bc5948922845706bc49186cb15da08aa156c93d011e06bc49183f30d960ab43708aed0c1224b44998c2f009613b44a0893507da10ec01542ad88ea11a404786590b5206bc49186cb12422bb45fe802711f9023e1568933127a00e44a0808f124a06bc49186cb0f522bb45fe84ed09f224e447e8935125a1aec0518141046e22bc5d442ad926624f401c8941011e249437b81af12462c2c30e87a905f624e2103c1af055a248a08ac547199d023e0d78923011e21e449480af022a24fa0d4c93509da24ca09bc1af12461b2c10340af8d960ebc19187e515060d7c3f38a8d089a1bac1ce800107061c1c38481a901aa02bc28584810a39023e18b8115126613b449a8c2f06fa11b44da89410dae13d42b08c3709f224b41818921011e0bcc577813711fa0bf449e413780ea04da181c1af1246045449f892910f202e443b85f512790456585837d022a14f42a18547178624cc59789b512820c0c18bc939127a06bc3d4892286071874379864505f71aec38b4115822a24f215bc4fd04f9045608a8941007224ca156c7a912710456378861d127a1c6412086bd12721eac490408f835e248c047893f06fa09c42128b2f0d7a24cc16682fb128213d42a38114853724cc49e81e9124206bc49186cb09fa22d40818c0110a90a265ff8924850f118c3a4427384e624b210fc8fd035e248c365821e850b06bc0bd892282931aec0a4428386522ae2140c6cb1aed09ce27c893284b306bc49186cb0c1217d42fe892d0b4a24e2013c6bf004e123a120c05d1acd08ce35e8caa831301740c441d983de1654205841107a60f4444780cb016e10fc2c841af9266076427e84f5035d06c60d88408843f2ff449e411f84c20e5408f41ed8f262502075c539075614b4075863908b9076649e81ed0b7a0762085cae5076a0984395810b0d32362a103caed1279080e278803e83db23f44998c2f03d713b401f41d983b224ca0edc39504f1076649084f5064a30bc49384ed09f224d401f892d037f1c6c59281b3811602920d7c4ed09f222d449a85951259062635d89d2829301744ea41418c8a2b2209ec105102504de30a8294824b174c1e4840e823f0f44447891917d9045630e8718814b0db417580ab0f7e076204cc3250131022e09080a5064a04c40458125023e04541a441258d7e09f208fc3db01160c946558349026209f4081823b02922cbc4da408b8366022c50c411586e20dd41aa8ae4811706cc04581b9148d022e0d9832501162c94523408b8366022c1b781bf02421394523408b82420c94354809d11ca371c350808b1b26106c10183488117048419280fd028e02740d7808a81930984572803f09aa294444686b506e20adc4b2403f822a1b7c0928b6d007e03245a5811f0835032601f811503d62c9413081db0dbe049447280c902b6050409e821f16da015420c84c50d8e2a2c09b84470312053a01fc13d03b6087c08a81eb02b6050401f82950bda2c94545826083d704f408a812506ce12ec47141db827a0454092814b1b2601d403788e3164a097413081eb0155070609e81150dbe04940e088e3164a097413081db11ca02ac61181eb837e01545e241db80de07660f6814a8383045409e86df024a364c25d81ed06ce239209ec1150dbe049438d86b7027a238c2728d930ac607b427d413d822a04943d68835027a045438d86a30d6a238c11b84bc827b0454092871b0f5a1adc09e41898c2a0a5422d85bf031104f602a8b4a809b1bf41ee832d07220e4c2d8804c822b288449a813d0db22cac130872b022a1ad419782b71086352c44680ab02421eb208ac13d0db21cac08a8a511b8e352c3d98842814301d410e80a1128904f600689a5144a070447781d912a6076c50e813d134a0e9c1cc89351446262c2d780e70ce6151a0edc00d134a289409885a904f907660e088ef033e24d20e0c00d134a289409881c112a609f41928112838300344d28a25074a04f20bfc7ab005904f64da8a0c822b01a4037811510850136174804c822b) (ReplayFast.packedGroup 6 0xd544ad8263046a1afc1a68a150652007c27a806903850d5601689ad03c20d540a642bf857e009a1aac075092d067e2d4835503c63004301887706aa078c0a6806f00d2051c4ad819f068e35b406f8b1a86cf00b44ad435586aa053403a84ff13cd0a963d882a486ab07844d6802d12b6067c013434580aa139a14ec29d004d0b5e07e85fe80af0a2c146807500ad0b061608026845f08bc01342ad807e244c4e58902854719bc0134241848222da14dc1ef0ba6008a13cc8ab081909c614d802681af052c06b814c847f191c3278cba841f01444a841fd89fa285a075ca8d01d5075e25784a31011066e15180268107174c041411f80221b8205dc05309ea2322041c19b0105014e08f80bb0d7a014a08fc61d0a6a235c061c341117902ee45b80530d76233c3d588d280ef047c13c405380a6000c0298a4f0e31014e2a18053173601da05ac649004d01de460802680cf2dec464406186460ebc1ce86eb015e0fe413880b500c20e041d881fc80c31b2c3ee844d0fa6214c29140538a7a150c030401191a6004416b402391ba009a008c6c70d92232c03b86c30d8a235c011801103ae014c03d826908761d741b681290e92019c25c84ad08b101de36288d70d920d144654059847e0c445a440538d8e008c00881d704d21b1446b86c9119610ec35786f90df6004c21580530ad202ac03384b508a5014e36186c70d92232c21d84e080471b0c363803b116e1b1446b86c91196014c459843b06aa184442682ad08f6016413381c7117a0c4432e82fd119e009c011868100ee20f2011c84d044e18d431e88d50de21af444880230e3901de1aa86c30d8e00ec45b86c511ae1b24465805311661844426847b117a10ec13382ad038e197402c8311119e009c1928227041e0a7c45d82fd0d122b74546836906ce01dc05d80c306d6235435e8ba907810dae1ce8a9886d3233c20f8d190b66235431a86f10d7a34f438e43678d8a235c36386c30d92232c21d8267038e12641b4866706ce04a21b4c43b111a0d9e03d811683af0d9c0eb884c86cf1b1c36486111195075e36288d70d92232c36386c308760d9c0e386ad03ae1d241a2c07b0ac1075e36186c70d92232c21d8367038e1acc36288d7068a22340eb80610ace13821b3c6c30d8e1b1446b86c9119610ec1a28367111a1cf40eb8aa300c1075e03386c70d92232c21d81d686cf00ec45b83250d860dca0ebc4b50856114a029c43b064a09840ed839503ae14bc5ce8d8b00a621321aac6c911961b1c46985fd1022182460188ce869f1944013434b9946009a135c525004d084e45786b882d305a410980aa841b118c0698475087619c41a2820d072a09dc13585e1129e1952118c6150462366a1a4c23b004d0cf63ed802686431aec58e824517b60ef218bc53f03f50c2e21d8a1c8183030401342298452009a184c01d0026006c20c43038a1e14ea180c4fd119d0bee3068c2909d10ab621e841c8537017458442898462009a142c48b13ae0ff422941fb83f6150c32f41fb912e151c47541258ba604940fd874284f311cc3fe42598eea009a0c2c323077e0612120c4fd12a108ae37e88810e91087e2fb802684132344013420788c20984298420589fa22da0fdc565123107b637e854b031a144c42582cb0ef21d220ebc88d06e5073e1ef8390839b18041ef87410cba126441885f28283050449883d5061210220dec40b0822298c0de82e1015506be0f78535081506a62ff80268283102c20883d7123104f629a8411026f0c2c01340cb80ba151c65140c783ae0732047c8e1004d01163268027926631144998c4f018e009c4998045127e13d427e88b5027a04dc1dd843b1386167427081230aba050404783ab0352236a047cbc3127e24cc27a81af124a1bfc047892709fa22d40f7892105360c9c2d8855103f626ac0658590835f031c047892707460e8414d88da8283009c4998137077604f421d84e10b3a023c49384f509fa22d40f784b30b22122c50182aa827b023c4938933008a24fc27a84fd116a07bc01380c70d6e1a8435784c3098a0a0c4a086e5027a236c14d800911b2162c2c889250ac612cc25c80ab1c022f0a09ec4fd116a031c0d7892302e607d41d18921124a2e141a4834b040a04f2022c933185e023c4938933004e011420884f503dd01160e788db018e0504492839f12421af458e822b04162bbc49c81af124609d4108832303da24cc01382f3008a081c4f284f50411081e35680d30e2e384432b4141804e023c49380bf127a1bdc013808f124e23f410386bb04821c5c0a0816d165a250436b8516840f24e414288fc83db07b40e78027127a087c12c86bb040d02fe0fd8387017d096612c83ad011e249c708854d03de102a12cc1af12461bdc5c083bf1249087e49e80270482081a0f6c027043e09040f6421f926613d429e41ed905e000a0e7c933185e023c49381e1039e308c10f41cf804e048c0d4c08f124e07842088919043d009e585808f124e174c4a081cf004d05261dd84e115221acc35781c704ee0e42013c027011e249c49e85d310ce2502078c9190529009e04789270a6a174c0f6843b077624f449f80c7011e249c0d7860b0bfa23f449c80a30b4619c4336825f0b06189c01389211b3a0eac49288db113612e40398458818f06bc49186cb1266031c490831b0352)) (q (ReplayFast.packedGroup 6 0x78c355880703c2163a159c22f05650dc60e982a70d621ad41b7863303c60784098857302ae09f21b7c1d305ee112a1b6c96306f625ba17bcd6116560c7a115c66b04550b460f1872884ff1fa442c8c830a720bdc1db8520821b043413f41c180ba0d2a086c2d1021a257c13a803b063e070458f8a36838309d418f810d12be00ec10b89eb038228642768a2506d70da42168786838309d40e0436987760d320e0c1c1063d028657280a304c20ed43b080a10e561a6459d41c1821a25dc4af40a18382135405040cb84e219cc06540eb87561f04075435b81961ca20f4c1e90e510bee2a182fa86a70e8c5bb4231826e08c21a6c39500ea076c4e188a680d30414034814c837f0c9401f81be8413082449883cf02da1022147c2ef00c50896112825b051d043608682d0868b059416e802f050611c2190c8c309fa277218fc01f12350c4e15a8b1d05aa2092187c30114210b9e1a482a5122d0b8617e872285af0b9c17082c084f71acc06e827b083508f611e85c2804f0b5c013427984f2009a11fc23f004d08c6118802683db07b401340418082009a186cafb004d0c1e6ed80268197032c01341b5836a009a182cc59004d0b7616e802685f70d6c01342eb8c86009a0d6c1ad004d0b964ff802685b3237c013417582ea009a16acb79004d0b4e4a78026859f198401342cd860a009a165c511004d0b263fa8026858f1c5401340298052009a162c739004d0b0e2c0802680ff01fc01342bd8786009a15dc7b3004d0ae64418026856b1f3c01342b38c3e009a158c83b004d0abe2848026834b069401341a7834e009a073c0e7004d0a7e2d7802685372bfc013429987fe009a143c78f004d0a165d1802680fb01f401342839002009a131c5d9004d09462608026805f00bc0134243885e009a11ec9f3004d08ee1f58026846b352c013423390e2009a116c8a3004d089e4cc802684432a4c013420d9156009a002c005004d07665f48026837b1f6401341b39632009a0d7c2b9004d067e15a8026831b0af401341858562009a0b7c2b3004d05b6183802682d30aec01341578c8e009a042c085004d055614f802682a70b240134151858a009a092c2c7004d04663278026822b0b0c01340bf8596009a05ec221004d02de1138026811b08f40134083861a009a011c30f004d008650a801f1236339446984f509f213b44f38a21011a008c4d680b70042020c1c440b7803e246c2fd829b1985008e00f891b1ac233944698a15004613d427c89e709da288404689790096290408c8561003e246c05f81151326220405b873507be018c25c85890f7e1bf405e816d101a1514188820d1975046636b8561023210ec3ae84e102461abc2618749050e32ec24c84b300c61efc1428588817b10ec0b680bd022d04561f9837d16ce35841f382eb05f502fe00f891b024635843ae408d803e0c940dc8595164a06cc4d64083804202fa011ca1509ea04643818ce511a6285401189ad0106290415b89b505ca285416686bd0e3a055c2a388f70736264c013823b011a27fa041c61d004626b416686bd0105008e29a81ef004606bc29a81ef08220b8435e81550642007c0928ccf022a38440ab853d0c4e1924121831314c608cc0ec89590c32178a092c01f0de61bd43888cbb197a127c189408382aa020c38c4119803e306208ac535022902fe35f85dc8043174c1f685610876343c141401f859e008405f895b02de007a05fc119004200b44d680bf147e054437e83cd03ee0fb42e98683024902fe01680bf13590546520802d135a00344bc831b033e23dc37280911429046667288d3023228fc269802d135a046451f8ce511a602fe01080bf03ee14d208ccce511a6054408c895a82a31c0c67288d30042007e1938027045a29245bc875f02a20d1c34e818d01fa253c00f415180420c9c1168b790ebe0d1c34f869d01fa007c14f894f166e0e5c18681688233067c47b802d075626b4006897910ee053c2fc89e7142a14dc53684ed09ea29c45108859055e31ec52040838a7a1db2010ca1509fa285427a8a15183a234c0de8a3f0232256c50a8993069a0c8c0cf88f701ea0e7c19f87c3089a2a0c041823504ea13541288a410dde0efc2ea8021030a0e0c169831f02a2054c16c42518a6a1bc44d0845e837b0d3408c895b1326067c47b8a150dd607d20d5c5b7004d046608c82ce82ab1c5c00186f302ad04660418a15035203f40828b1b003e096c28f84be8107285427a81bd0796264c1a6808314820efc37783230d96285411a819f11ee14d451f83a319c6214c541844d158e06141c181ab05aa15bc39384fd0c4a054c0aa855b1032205c3c88af90232367c1288298837b28546078993069a020c52083bf142a08d40cf88f703de06f44ad839f01ea1ef40878c23097d06f61e58a2101060d341a9823503de098c0de869b0d42308c1a24083942a13d404142af8ba6158414186ad0d3a0abc24d84b30922161a041c08304690d3650a834d12f10d5629a8270869b08d40068c0e854b08b40134263814e0a9211aca15046a26b427e88d3005a134a11ac9ad09fa234c4c9827513a222a451f806103d625e2040c081004d067e0cf82ce8387256c01689ac833f285427a819f0206256c01689ad03c228540e182bf147d070e0cf810312b600b44d68535162e35920cfc19f1466) (ReplayFast.packedGroup 6 0x254441380e6819301343528031119203640da80c881b30fcc141804d1222284401888c90162043450b818303e61ea41d4895112de03644c486fd07ba07e411d82d510e503665e48b1f10be1b243f78a0d0f422d0a064c87712a1013650888350062232450880b1021a02b44b7804d05022772056c3ed04c20324395809d00de08d415d8872809b02c40868075072a01344b782610192020c149404d87e61ea41414031942200c450b80b1021a0fcc14185030c3a1eac1074031942202c408683f30e0605fc10782830306163c2fe804d13122f245b38b1f1656216442d896f0d861a24282876902762ba43c585b50b6610ec2b0875d0062107c27086af02c604a40568117084e01cc34282fd12210136381817f041e0fcc2c7828312a202c408683270dfa03c41c8804d1be60454116404d87e60a0c2fe817f12a202c4086872907521ea44b7804d12222b0437087e7151a2a62026c6fd064e0e4c0d487fd01b2013436841158a8a16aa078c0b1021a0f74073c7a912dd02c61f9872101621c0c0738a1102fe0452073c22b0162039c09985a10d8a2bb410f84f301e21da2099c3f301621c0c39081158eaa083a085c3a702be2542073c34107e60a0c36286e107e602c438187210eaa083c1d381330dca1b1430585f51222042c4b783b901ce19e433e8725175e13da073c3b90dca1b14415824b0cee1f92058c223022a262450b81410162244437b83f3049a2844232828901ce16e404182b110f60b92126c3f31cba0a0a111c1151312285c1f9814105061bdc3628547163e11920a0c50304fa0fcc3908a17022a2624339829e81cf1c8414f80e705120a1c33985b8827b09ac50b411587e60df404387210ce6285c50a8115165a244413e8a15165609aa08aca17142a1b140588911022a04f443687ef16e20d6a09eca150fae09aa058c6c50e4202c43704115963e2842088c561021903c64888a0d12de10ec3fb40a78dd61f9442983f907ee1c244e782f90a520932048c4bd007b024450880a7035203f441282230f6213b427c8a1d13c600f404f807501e102461f98ae3012204f451a409182221ca408a86e5001a25d44ab831b01222842088c00d12ea255c0f08141022201d46028b6714220d640a784ed06150506519803b16621b8208ac10d028212f42e94111801a2ca44ba403d872a01d400683f3035203f40828103104a2844088822309ea2b8c0a5812312320a2c12b8291015612e4066803d0556162453984930ca60452159c03b0d8a1b243658957021a28744b0897484ef1ac45e342518b7a28ca117c0ed12ad07de0aa8396833b0674394412784ee18ca058c60b045e26b4305825112b618342fd860b09d207dc50a822f13ce02c41aa8a3e81630acc13a8005041a008c09384ed11a62884058809f0bb90ace0f78c0e83ef182c0fb42a789da2872142c5410e510a0e01081c284f301fc39442518c160082117c60b045700841b3421f874e18c20fdc42d043d078e37084f30bfa28720e6c55d0b1504ee27e813a82a72c4c4d1414993520adc50840b19046184a04fc6a10d36158c3cf403589da00d2043c133134500d629e85431741005e351832706660cd400b8847010e21cc058810d006a027c2ba8848813f0cd41998017016204343518087006a0c9c423887303c60fcc04f403588ce2294238817310a207ec01a821481630ccc19a8017010e21cc20c84ed10861584548409f80120b640024087866a0ccc00b808680ff05cc18b40358a6a1f2a00bc0850202120c00b803500fd026e4a38433135d01fe62980aa806b02c404680850202005c0ce81930a320e2c1c286b10d5600d414180130a8a094403f82e30136163c3a0409b8262043413e8572806b005c080808503260e2c04d80b50069026e35886b5070218ca01ac32d064e04040428483002e06740c983330162027c086822b08d600d404682110a320e2c0e983850a4e0c64098863502d2189c17882490136152c13e815304f215f40a2810f025e052421d81cd14660cec4f1422b80761b3c4a141cd839a07b61ab8a16839b1b94382885310b22a0c1b0897914c224020a9c6ab045626a204fc46b013e0e2c28c86b10d561ad43358379039a18cc389854a816302140808017033a064c28c838b0906074c3558153059e124400981bd02ae08bc05881ed0a9608ae09881cd021a09f47218904839b027c115857d06f102c604f83270d56251c0588793021a08ac1bc81cd0af908be0428101002e120c62180aa83db021400b810103260e2c0a9819d0a3212440098157037a189c241832d059e0b041798635070a1ac435589a912ea28d41bd824b021a301c3a481ed0af9074e166822f0581005e0e982b3054e005c141c6b10d460a1414c8012802f07840f1857306de0a9c0e98345021a012c00b8085053a0234141815302ca063e08c8886802f063c14e808d05ae005a1a2c1df03a622041a2829d002d0d161b782a703a6021414e808d068a054c08c801286df07841b7438185c604920e6c327065a1ac435588ff1286256c710895d12ae163c31e81cc86ff00ec65b42b3810a0aca1bcc881100d0dbe196832706f20dba1bdc9a9074e28d21bcc6cb06f2390448b437982f60dc63d4831e86df250c4bc897b0f4625d40678900854f074c15386b10d6a0dbc31980b503a6077c1b8810d1102))) (q (q (ReplayFast.packedGroup 6 0x6960f287288347077c394419183c21ca207dc0fb0e5103fe07f87288207040c394418f8a921ca20b2c1650e5105760ae872883030604394416182c21ca20c5c72107e1060e390856c821b1cfc086417f8e8604320bcc741021905be3a2810c82cf159408641638ba604320afc463021905161ef810c82830f84086413d87ae043209ac3d5021904ce1f1810c82630f94086412f8ace0432095c499021904a61e6810c82370f4c086411787ba043208ac74d0219042e1f6810c81e31bec08640eb8df20432074c6d70219039e36c810c81c31bf408640d980fe081a06ac5e50b4d033e18e84d8819713540df40c9845208f2063c311054102e619982d280b3028c02c40b3802e033a058c635035901e60068078812b1bcc04a40ad8776270a054c01f0165029e15b8000814326d4000409d8002268a04ac645118d023621181d680cb0c6c016801700760ebc37580650fca029c1fc83b103461f743e9835e80cb1bac1d7831b002e00ec541844d00ca0d7c06a881e8113005c6ae8a7110b21f0c2268a83063600ec1d786eb0606207c5e4835f0a1618fc077407f807e1fdc26a83fa80cb1edc032407d8a6e03d400b808914e20094209827e809b031c394402f8abe0432016c4fd0001005e03f8017000213f40188052802f01fc1d2872907320ce409880170102077c046802f0dee1a4c016846b037a098c04788a504fa0404086807d009900b61d28729002e077c040807f06720e6404686930dee04c41f980a9074a1ca403f802d00fb00c42a3402d86720e641d2872900fe005c04686f7007601f458f802c811b077c040809d026202846b181d9033203ec04a81bb00620d2c13e810d0c3a162a00bc13100fe0e9439483f3011a01fc1cc83a50e52005c19c80a11ac60e9c01d860706960d0a050c0b5000200c42a3826f0006024e30e810c802f04c403f83a50e520fcc00b80a101260962050c3a50e52005c03f86f702620fcc050816502ba02ac07380a9821a0f1c14c821481430e94394801700fe04c41f9870b01272204046c10d019609f203fc3a50e520e9c1f9897f005e023410c80170126028405480ad00fe0692056c02f02c2057442880ab010a0a740e940a9805e0864040806f03b2077c0418193019a0594242889681430ce422783a70b7a28fa03fc03100fd024e1f9897f074a1ca40468017074e00bc01d833908d611d40cd81a704c60574428808503a6198c227408d874e331a043c325026a06c41ba404d802e039c0ec804c80fb0d2c4c7830f005e005c073834b131e0c3c00b898f061e0b74026882502020762032c3af06b901360558881087100c627a800180020fcc595828280030fcc141804d0e52023401880010d7e254435d8a17016204344de88950b7a2444032896f01722624017808705ba01f443940878d42232403d809302750196056855303cd0136046803100021afc4a886bb142e1a84058810d137a22541f98283009a16f403289111312024c05c813b12de02b44644065809a0fcc1418031011a0c4400086bf12a21aec50b810b0d421a8c03280a3016204344de88950b7a24442ed82c7012604ec46480ad00ea018c4b7827f010e1f4c0a2810f025e17a41d6839281270fb421d8092809b0fcc141808d0062000435f89510d76285c058810d07da26f444a804d0a06244446484ef141a1e1c216834c811b0fcc4ee82830062000435f896712a1021e07481d114f21ca4538827e8003019401880b1021a028404389510002028c1f683270d720c441a482a3011a09ec04b81f68003021c4a880a10062000419e8a1680030fcc1418989010e00c405180a112a2016403289bd112a042c0548853150600044b780c902ce283426285a304ce21ca064c6c917fa13cc488875b119102a637587070c6a0302043c3f3010e0a0a046c0a9011a08a443982b90bd60b1444340a98622179c157818e810f00ec1ec803101420c4403280a3016204341f68237015203244438087100a21cc263821301c1032601880a106220a2415740a9806203240504087816204341f680310142028c11b8065010e22bc35c84c7058e21ca043c0b1021a0fb401880d90daa02840518237062202a450683f31312021c070869910e6123c2e38449044a03ac4b7812b02de046a075c0b1021a26f444a80b9142e13bc30e40e19312019401880a3016204341f689bd112a131c35c833101c225ba06cc0b1021a118c0508031014608dc03283ed137a22542bb825b04c221cc4b780d9110e131c35c83351312038605c813c81b30c4405185eb0852121c6b985c6815300c4050831100ca028c058810d07da0fcc21d8671142a177c2de8911046e076c43987990d720cd407080870e66062a050c3f305060284488824f13ba0fcc058810d00620194141860916ce25bc06c83fb01460fb416f816709ba1da446480a908aa21ca06cc9dd094a0fcc14186090162043428284f1119228343a78596814302844b786cb13ba0fcc10b8282814300c425289dd0142091a032c0b1021a00c437c86fb110e1a7403289dd019304642f5406587e602c408686fd010e0a0c396872f00621a7435883ed0c122d9c4b78179122216f44a8824701520dcc1ba82670321013610080eb0fcd00c650883f300620134488828301921ca406c8a1703e60192073c29d039d036648888c90b7a) (ReplayFast.packedGroup 6 0x2d41b1805a814b04444ca8327048e045c72340358002029404c8b810d7a1c5c38c80b50069029627c89e917021af438b87190a7a1bb2046c001013a004c0018283008f0ea429b860509f20bf431e82e10dc21c345dd81cb038a1a1c344885f10b22e943f787bb15d22d0c02385b305b60232048c001013a181445684f90dc20156363809106fd004e009809d16260004458811101f2258c1928b2502b606e45e2868b0262099c0528054819b024c5c0811103be162c147817e800703340018ccc819b000c00080cd0139014e02988d4819b181427e817b0117047c6fc402d820e16ea009c5ad0139000e0168001000624745c0809303620c7c38c85fd0d7a21dc47f4003813a022c016801305a20a0c0668b81012606c40018719016a0d3c35e8c39039a1fc45fe40cd8002257402fc09906ad0056088805f03be12ac32e801481331ea4276897b0196288a045c33900762ff40e1401385a226bc04981b10006004c34a4089821603ac066402d813a00b4000808901320a0c16880a7020620d408587a91202022c1a380fd0415029e3d588fe81331434044c001005a0b4414180890206026431e82fd0c0a08e4530852710b220fc0ce8bc90d0a0204255858902ce0444055823d19e50226168802d0506029c04440b381c202e2053c443000200b4059860501f2250c3708b2b01231b243f8811115c1022600080890206024404cc211068d024631e823914c2149c42c819d179202040428ae709f2260c11e822d0155022600080b301e500b6482802d128e040c00086051ca2039c04c82d5068e047442e402d920a0b44000802d135901f627c809c805b086c38182970472149c06a4001897a28cc04889570002092c03e800d119e00b401d8877029e1d5c0f1407d829201f2016c001011200b44d4800d0ed2233a016c08913c600040168203119d022603e81f3122d01f6125800100fa26a404481370445022608d8163001a039c0ee83c904ba2d141b9827706620744088812c80fb0004125802d119e00fc2768a10800300044ba4013805e162a000c09112ae000412588770bda180c0a7830f135204dc5718be500ea010406b825b10490006508809112ae004c51a8001114201f4519408382420832036c1e902c604a42054001942213d400040658822102c09e820c807b05740c240018122255c032802d119e0fcc000814900da00f44c7808312ea09440168089119d00f6168809112ae038411d80db01da029c01e40db81b6040441240ed832e06740b08234814f05c40d687a7044e066c412838f010a05740e9406d800201b44c7808312ea28cc0488957005a233c2de808983d6245a041c0010122255c0098a35139222840038a3280db0fcc0a4809112ae00b446782d102820514055808101da21dc48b808303fe1d1a032c9a903d228444d48013146a02444ab82bf007b28cc2de8916800f0ebc01683a10dd60c7400380890342019431f80f717a21dcc3e387c30a5611340774007802e2d0c00387e6805705fc20681670419004e01e89a900622844519803d1352029c04980911702255c01688cf045e245c43b8b310bea13b40858a1d03be0da421d815f00da00ac009422f812208ba127c6290c4e19c205cc333017106be0b281bb0332094c0d7838e807b12f401e41c98222072201eca11049600f4180424d826a05fa125c091045e245a0dfc137037d05d601781d0815f06440ce814303260a1452d409182ea233c51980af13520acc5fe8091122d091e070816f072205fc174810a847b0c9c10c4235810a20920d1c9ab02ba02aa0bac4fd142104ce0f88d2c81fb1cac12a82690f7d02be519830f047a272445080fd131e0e7409989751ca60ebc05785ed1662182c1fb891705ce0bcc6cd413381fa263c1878001047a04cc05b81a3049605d20d1c235068d04ce1f9830f047a03f44c78149048e04c409980ab049608d404081a305aa064c41280df028d092e1d6839d061e000429b835310be1fbc0f58b43122d091e187800102eb06e415340fd87e6052418780e101fa25d408b82d50476295441240fd861e03f434d86a107e6052400084f9165613d427689e302ea2872116c0e1028208b210cc0e1028a08620bac43b0222138207ec6cb064e05d4164882501fa2f5c5fe82e6847b0ce417f823d061e041407e82c9104908f6187833905fe0c4a11ac103061d08b60ae83928457059c5b2422582060d1a0bec613142e1adc27c89e90db605f2111c11b02c6103a10fc08502020672043c0e70236021a10cc29d0721081e48e89e9040e085651184ed142d084e27a8a16840f28d41b58cc684031a842628237083507e6663860913d217f451a860b123a285c2fa836b02f907de139893083e72e0c3c941b5836a24120f2c7810c350786276809c83bf0444074810c83b31e0402841d7821605e20eac4fd018501be0378135827a04d405541d181ce046c0bf41cf91ce184a0e3c43d187506fe0c88410837b04442c541bb810206620c2c199030a0e3a0dac5bd1359055627a809c8173055405c8165072d01ae035810102990336069815f021a071c08883fa80e701cc25c8081019905ce0b9854c821305cc084419383261ca20ccc1990e51065e0cb87288363151c39441ad8a8a1ca20d3c1d50e5102060408728810b0214394410182021ca2083c1070e51)) (q (ReplayFast.packedGroup 6 0x31628a8172817303e421d84c302fd02ae02e80a50e3a029405180ff0916031204cc0a301f203dc33880ef0172099472d408d82aa02ac04680991bf502a627a84a4813313d401086cb07b102360558033820e029c05182a50196029c06781a901aa0cac0198416803b03e405180f70ce203bc098815f04920aa4087808d02fa007404c80a8815713d4055405f87e600244c983b3000a017c0088132815702ac1bf8559122102ae27a80aa816b042c09580b4815712940a5807a8007000c0c04095833e025201bc05d014a1c5c38e80a3015635a424584311126048401b8405041a048c0a140bf814e035458e881b04161df200ac107029a04dc09e80bf051a35a423580148203053409b8183027902fe0a58107026e04f4020843080a7053409b8101017e0204029401182ca06bc0d281a704a60042001c0a301f2000a0c1cd69017d06061dd80a301f210ec3e480fc82030534080417f8146061c0e3817a820b0dfc0ad40b584be0412044c08901f202d20bec0b7019a225a015c16301c204a4015417b8146061c67f816a82f32cb451f416f82de28fa0bbc1f916cd05b60b6897882eb00ec0adc15b0dc1055e0ab8b6682df07e43c9416d8b7a24020b0c79302b72afc18f8157957e1142096c32502590006100800082a30dac000406580ca081a003c065000d053e0fd8000812b0254000407f80fe00020a6c289000101de03b8000829708c4000408f811e0002022c045000105261a48000828f09ac0004145860a00020a0c271000104f60d58000826708fc00040c981920002098c229000104be0e08000825b08cc000405980b20002092c30d000104861838000823f0624000405d80ba0002063c0c7000104761758000818303040004119843a000208bc2e50001045611b800082271184000410d871a0002083c3b5000104163dc800082071fdc0004101891e0002051c0a3000103fe334800081fb179c00040f98622000207bc617000103be2d1800081db0d4400040e9855e0002062c0c50001039e59d800081bf137c00040db8486000206ccde300010356122800081a71a64000403380660002067c113000103360ab80008197171c00040b782320002058c5c1000102ae2e480008153172c00040a78d7e0002052c6bb0001026621480008123058c078817480df0004572807701b101b600083b5051204dc14a806f081d01a607880eb187101962d4800080bf069c0d2820d04a602ac14e80b10249015e15683151165014e351869d057a068a01ec03d0419013e27e805280030194000403f83aa0272000c7930001009e0c780a6802302ac14e838e800719c4127833705da060a000c06d007e01a40008003004e013c0088730809f181427a84ef16ce2834052896e80231b2c0084027800601ec001806909ea00fc02f804f01522f7c4298a83007e01a400184f505aa026436584ef0672083c252891100ea024409b82a5004e06cc02b840710e6095c49840a98152262411e893080bf032c02f800300f6000c27a803f00d2000402782d5020608940c88211016e051c11c8527032e037c43940cb804201a202fc00300d213d4464805f122102c60c0838e80d3000c0008069115a2d1a034c00100d20c7c3d58950815324444c481290441013e054804f0426000a027c03f000604545c0804f09ea02c205ac10b01a6057c0db40a98006084c054807b000502a6000803f022a08241bf800309ea0bd2053c285110d029608d81b88123029403a839501220532052c10506d2283204cc911001a25ba048cd81123207da02bc03f001a25bc1d68129080610044c4814b00ae0c8c087824906c9023608584c3025e10ec275408789fa0272008c011117100b607f802c80db140c001406989ea000a01fc1550005004e09581d68007004c00180691702058c205803f02de05e42bf83f480d3000c0b1813503e2008c2084065800217f4054401380ca004c00181630595019e09b808a80cb000c09a801302c604ca024c081037601240ce403f881610240ee87788027004c0fe80131666004c01f8ce480c700844ad403f8026000c0b1803f09fa083a01fc0010006019406784fd00da2622009c03f0006058c009805312f607bc073811b081e008c106816d02fa04840bb826d065e0dd2009c03f0006058c00080631172021c45b87ab0026000c0b18087116e0fcc03380691191019e0888066811707a420640698012162a032c21b07560a5a031c0350005016e08580eb02be05e201fc00300022c3c01ac16303de0192009c1ef11a5000e001801f006a027427e80010006004c04e801f09fa1ea445c40358002000c02d801f013a13e408880e9186e135401f87a9053625a458f8b2b006a0dfa02dc05b03c22ad202dc09d03d6016c00f405f854a089202dcc57163d011e168822d04320b34055808109721d1a01ac11100ea0e541b4843b101a0a54034822b0ef100565a681508007000c6668003120a0274000801512020c7c27c890b163e029c36480cb122500561b880008027004458f4003813a13f400180010c0a03e40454003812202740098003002a024c0008021008e0264000804706ad0056048809d0026000c046828300020bf401a80e90222016c02f8b81021a05fc1d682ef07ee018c3f5878b0029016e08880e9073602945c086bd05f6033438b810d0a7a) (q (ReplayFast.packedGroup 6 0xddc2678193095a0252002c001025a002c0008007000a02740068155050600ec004815b0012031c2de8b8e801b02744a3828301e6002447f8031088601545fe400b8002001c00480050015002603f8075023100160038001001202a40f684a103de00341f9804100320012004c001000e007400480c703de03e410a800d07e6010400980050106364a004c00912a100760038001168e003427a804080330344106401387e6028c00280230c26073c35180b102d2032a004c0c716f9001e003809d0f02001c04e8205003a01ec14180090b7a3332004c09d00262dea003ccc7000200241208019000e1e04020401980ee010429b8d890f8e13b427e88bb0032015a004c001003a046c1f98009003e01ec0b1805b009a07a40008ae50056012200fc00702362b944a584ff0122058c02d80208013000400e811b07e62b9403b801f00f602440b1805b004200240f481630056011c2c684b302723172010c1e911fe30e40d6802b0271007e03b804112a1007601f81e5000201dc120804109fa22cc00cc5bd11a5001e5728261020e040c037807907f61a8c484811301a6362a000c08d0002001c00ac0930239004e0ed80c2800f02340038000802314d402e80a503621c62003c147000602741b68283007204fa001c53502810006001808d0002001c0098035013a008400881570b890046000808d000e000c0098035013a008408580a7014603e400880c901e202e462b84ed17fa244a009c0030002023400380130032005404e40198002029c0a482c9005a0d1a009c01302c6014400ac781014e0164008801902120ad2009c01302c60762009c0f903d2058c08580a70146004419480c9012e03c4017817103760932008c0c1016e029c07c80a30292032c0748059021605ec20b830901e233c2003c0030002004400389008023000400180210022004c41c80be802700843628bfd199100464888007965a0082001c033000302341bf8003000e0004008801512f6285c0098a6d0f862a0c27684f9144600744f440138216361c1cf81630026265200ac16d00820eac00f8a6d09da1f0c5418014803f0eac0208a6d0f862a0c27680a317fa13e45b38913121617b40e440158146288427c89e701f20722008c001000e000c00a808d002225bc07a83ab003e0cfc36e84ed09f20b1c4b880c312d100461d5801114da007e53888590a6e03d41d580251066107c31a813c8023027405a83c902c6042c008806d1312362446487c70a4e06f409d4001800e000c000816f0dca01040fa816c8003000400aca1706ae09d422180648003001c00b80030dca000404e81f512c5000600380030002007c37281f50b890006003800306fe1b940a5800103ea173a000cd890dca041c051896f01ee23242e682c702761f0c0008ac701a9001e4a1800711fe20e4031401381c204a40098010800f254400380f280230f24015400780e62542001c08d002200f400181050506001c0bb897a800f0a0c1bf8bfd05060274482890710ea2404003890309da02644894003807a000c008808d03d2058c1f9810b00560054024804d82e206b413c8009110d0056051815f01d6033400a404983d2058c024403d8006004447f803d06fe2ff4141403d811a07a40b1810b005600f4024c58b008f07a40b181670092083409a808a807b028c0b881ad024a01a461c815f002b049c0444003802205840088003001701ac00b81b4800700440468015007a000c0bc891c800703e40f483f300820014106800302da01040058b2d171d000e04f80028017017c4e888a907420efc00584ed09a228840ac8a78808324442de8a14807b23fc596895a802b02340088241002a013c50b401583d20fcc00a803d001204e4664403d81f203dc4b7401583d20fcc161809903ce0014004840100790046046804700220054020804b050601340fc8876809b0a0c025809d06fe013402984f912d2222c4c189b3000d014e10b899c809b0b1c0a6809d016a013408384f9013a042c27689df022230dc3ff808501b6087c08b817114ad012e079809c80830054023807d06410056046801102c606fc0294011808e0234008804105a2027400a857b078a028200ac09d009626bc4a3809b00290106008803e802b0014166815d033235a40c6813c8023011c046801100a607a408380a3002a04dc0a681bf0442222402080ed01ce036412f816b0316027c1fd4053808e023412081ed03d20afc00fc01f12de06544ee4011811a011c0f483f3026e040405b80cd00220494067817c808f09d4046844300a6019c05e804700c205441418065013a311c04e8b1309da22644e08007131501866fc8cc7013a09d427e88bd117e21bc45d800700c1011e08380a301ae01d405980470d460cd408a88a681af02740598b7b0187042c05181110876000427040bd813a01ce27e88b702a22df2033c08d00a602d40268163026e019c039813480a7014c04e806b002e13f406181511625005e00b80a080d70274025894680a702340f4806b00a603bc087896f057e25ea029c08d0886014a035c1e9020e01d406b806b114e02f44fe410f820e03dc2218275057e019207bc0a3142e262446486e5077e13cc50683bb087619d2077c14b04810356051866480a707a41f9827500a604dc05b80cd00ca004409280cf800a221a008c1710021) (ReplayFast.packedGroup 3 0xbdc000800500060c940a24003800600040068009000a001c0ba804a800f011400480a5014603e407e814f01fe04c420b80ad000e002c0a980170029002e01881b4800f2df404e400380020014003800b000613d42528002800f00040068005001e004400384f5025e0114008802709de023c01b8a0c801f03e405280a3008a00a407f80fd029e073c0988043010201c407d80ae801b003400280870175003600280bb0a06000a005c10d01f2029457280a3008a000c09780ff029e0314473811e800f04bc0c78285008a02ac0a08ae5001e0cc400d8431023e037c07180e501ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477559 : (runProg 6 (evenMask 217) (s2477559,get4 s2477559 0) p2477559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h22 h28 h44 h58 h60 h64 h92 h94 h106 h120 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z4124 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1641,Z2660⟩,⟨⟨Z287,Z3906,Z287,Z287⟩,(R Z996 u28 28),(R u37 Z1913 37),(R Z2881 u64 64)⟩,⟨⟨Z477,Z3982,Z477,Z477⟩,Z1202,(R u44 Z2241 44),(R u121 Z3150 121)⟩,⟨⟨Z680,Z4052,Z680,Z680⟩,Z1469,Z2470,Z3382⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z891,(R Z4143 u120 120),Z891,Z891⟩,Z1726,(R u37 Z2708 37)⟩,⟨⟨(R u71 Z327 71),Z3927,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1056,(R u37 (R u7 Z1974 7) 37),(R u121 Z2933 121)⟩,⟨⟨Z525,(R Z3999 u22 22),Z525,Z525⟩,(R u57 Z1245 57),(R u101 Z2320 101),Z3211⟩,⟨⟨(R u7 Z707 7),Z4069,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1507,(R u121 Z2523 121),Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z912,(R Z4164 u120 120),Z912,Z912⟩,Z1817,Z2770⟩,⟨⟨(R u71 Z365 71),Z3947,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1123 u94 94),(R u57 Z2067 57),(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z583,(R Z4016 u22 22),Z583,Z583⟩,(R (R Z1312 u28 28) u58 58),Z2365,Z3259⟩,⟨⟨Z754,Z4087,Z754,Z754⟩,Z1568,Z2588,Z3545⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,Z952,(R u37 Z1880 37),Z2811⟩,⟨⟨(R u65 Z427 65),Z3964,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1163 71),(R Z2217 u108 108),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z631,Z4034,Z631,Z631⟩,(R Z1365 u28 28),Z2414,Z3319⟩,⟨⟨Z796,Z4107,Z796,Z796⟩,Z1595,Z2641,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z4130,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1654 u92 92) u94 94),(R u60 Z2664 60)⟩,⟨⟨(R Z295 u69 69),Z3914,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1012,(R u101 Z1935 101),(R u57 Z2920 57)⟩,⟨⟨(R Z488 u106 106),Z3986,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1213,(R u37 Z2278 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z687,(R Z4056 u106 106),Z687,Z687⟩,Z1489,(R Z2483 u108 108),Z3390⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z4148,Z897,Z897⟩,Z1750,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z332 71),(R Z3931 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1067,(R u101 (R u71 Z2000 71) 101),(R u121 Z2937 121)⟩,⟨⟨Z538,(R Z4003 u22 22),Z538,Z538⟩,(R u121 Z1270 121),Z2332,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z716 7),Z4073,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1516,Z2541,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3841,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,Z1848,Z2788⟩,⟨⟨(R u71 Z369 71),(R Z3951 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1127 u94 94),(R Z2112 u106 106),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4021,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R (R Z1336 u92 92) u94 94),Z2375,Z3263⟩,⟨⟨Z770,Z4091,Z770,Z770⟩,Z1581,Z2592,Z3568⟩⟩,⟨⟨⟨Z181,Z3884,Z181,Z181⟩,Z961,(R u101 Z1891 101),Z2845⟩,⟨⟨Z440,Z3969,Z440,Z440⟩,(R u71 Z1171 71),(R Z2221 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z641,Z4038,Z641,Z641⟩,Z1379,Z2427,Z3324⟩,⟨⟨Z800,Z4112,Z800,Z800⟩,Z1601,Z2645,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R Z4134 u106 106),Z864,Z864⟩,(R (R Z1658 u92 92) u94 94),Z2677⟩,⟨⟨(R u7 Z305 7),Z3919,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1020 u92 92),(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨⟨Z496,(R Z3990 u106 106),Z496,Z496⟩,Z1225,Z2299,Z3192⟩,⟨⟨Z696,Z4060,Z696,Z696⟩,(R Z1495 u94 94),(R Z2487 u108 108),Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z903,Z4153,Z903,Z903⟩,(R Z1760 u106 106),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z340 7),Z3939,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1105,Z2034,(R u121 Z2941 121)⟩,⟨⟨Z546,(R Z4007 u22 22),Z546,Z546⟩,(R u121 Z1277 121),Z2342,Z3244⟩,⟨⟨(R u71 Z736 71),Z4078,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1556,Z2560,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z932,(R Z1865 u108 108),Z2799⟩,⟨⟨(R u1 Z389 1),Z3955,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),(R u44 Z2130 44),(R u57 Z3014 57)⟩,⟨⟨Z602,(R Z4025 u106 106),Z602,Z602⟩,(R (R Z1340 u92 92) u94 94),(R Z2380 u106 106),Z3306⟩,⟨⟨Z780,(R Z4095 u120 120),Z780,Z780⟩,Z1585,Z2601,Z3574⟩⟩,⟨⟨⟨Z185,Z3896,Z185,Z185⟩,Z968,(R u101 Z1898 101),(R Z2855 u120 120)⟩,⟨⟨Z456,Z3973,Z456,Z456⟩,Z1177,(R u60 (R u44 Z2231 44) 60),(R u121 Z3132 121)⟩,⟨⟨(R Z651 u69 69),Z4042,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1388 u92 92),(R u44 Z2436 44),Z3328⟩,⟨⟨Z804,Z4116,Z804,Z804⟩,Z1605,(R u60 Z2649 60),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3753,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,(R Z4139 u106 106),Z878,Z878⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3923,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1046 u5 5) u22 22),Z1958,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z515,Z3994,Z515,Z515⟩,Z1235,(R u101 Z2311 101),(R Z3207 u94 94)⟩,⟨⟨(R Z702 u94 94),Z4065,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1501,(R u57 Z2497 57),Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R Z4158 u120 120),Z907,Z907⟩,Z1787,Z2755⟩,⟨⟨Z360,Z3943,Z360,Z360⟩,Z1112,Z2055,(R u121 Z2945 121)⟩,⟨⟨(R u44 Z564 44),(R Z4011 u22 22),(R u44 Z564 44),(R u44 Z564 44)⟩,Z1288,Z2349,Z3253⟩,⟨⟨(R u71 Z745 71),Z4083,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1560,(R Z2567 u58 58),Z3512⟩⟩,⟨⟨⟨Z153,Z3876,Z153,Z153⟩,Z945,(R Z1869 u108 108),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z418 65),Z3960,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),Z2207,(R u121 Z3038 121)⟩,⟨⟨(R Z621 u5 5),Z4029,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1361,Z2392,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z790,Z4103,Z790,Z790⟩,Z1590,Z2619,Z3589⟩⟩,⟨⟨⟨Z189,(R Z3901 u22 22),Z189,Z189⟩,Z977,Z1905,Z2866⟩,⟨⟨Z462,Z3978,Z462,Z462⟩,Z1191,(R u60 (R u44 Z2237 44) 60),(R u121 Z3142 121)⟩,⟨⟨Z673,(R Z4046 u120 120),Z673,Z673⟩,(R Z1392 u92 92),(R Z2459 u64 64),Z3337⟩,⟨⟨Z811,Z4120,Z811,Z811⟩,(R (R Z1629 u28 28) u64 64),(R u60 Z2655 60),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4125 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1642,(R u60 Z2661 60)⟩,⟨⟨Z289,Z3908,Z289,Z289⟩,Z999,(R u101 Z1932 101),(R Z2884 u64 64)⟩,⟨⟨Z478,Z3983,Z478,Z478⟩,(R Z1205 u22 22),(R u60 (R u44 Z2242 44) 60),Z3158⟩,⟨⟨Z682,Z4053,Z682,Z682⟩,Z1470,Z2475,Z3384⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z892,Z4145,Z892,Z892⟩,Z1729,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z328 71),Z3928,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1058,(R u101 (R u71 Z1988 71) 101),(R u121 Z2934 121)⟩,⟨⟨Z526,(R Z4000 u22 22),Z526,Z526⟩,(R u57 Z1248 57),(R u101 Z2322 101),(R Z3232 u64 64)⟩,⟨⟨(R u7 Z710 7),(R Z4070 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1510,(R u121 Z2525 121),Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z913,Z4167,Z913,Z913⟩,Z1818,(R Z2776 u22 22)⟩,⟨⟨(R u71 Z366 71),Z3948,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1124 u94 94),(R u121 Z2102 121),Z2999⟩,⟨⟨(R Z593 u92 92),Z4017,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1313 u58 58),Z2369,Z3260⟩,⟨⟨Z758,Z4088,Z758,Z758⟩,Z1569,Z2589,Z3563⟩⟩,⟨⟨⟨Z178,Z3881,Z178,Z178⟩,Z954,(R u37 (R Z1888 u5 5) 37),Z2815⟩,⟨⟨(R u65 Z428 65),Z3965,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1165 71),(R Z2218 u108 108),Z3105⟩,⟨⟨Z632,Z4035,Z632,Z632⟩,(R Z1366 u28 28),Z2415,Z3320⟩,⟨⟨Z797,Z4108,Z797,Z797⟩,Z1597,Z2642,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3708,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z849 65),Z4131,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1655 u92 92) u94 94),(R u60 Z2665 60)⟩,⟨⟨(R Z296 u69 69),Z3915,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1017 u92 92),(R u101 Z1936 101),(R u57 Z2922 57)⟩,⟨⟨(R Z490 u106 106),Z3987,(R Z490 u106 106),(R Z490 u106 106)⟩,Z1219,(R u37 Z2285 37),(R Z3183 u58 58)⟩,⟨⟨Z689,Z4057,Z689,Z689⟩,Z1490,(R Z2484 u108 108),Z3397⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,(R Z4149 u120 120),Z899,Z899⟩,Z1751,(R u101 Z2736 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3932 u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),Z2011,(R u121 Z2938 121)⟩,⟨⟨Z540,(R Z4004 u22 22),Z540,Z540⟩,(R u121 Z1271 121),Z2335,(R Z3236 u64 64)⟩,⟨⟨(R u7 Z720 7),Z4074,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1519,Z2542,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z919,Z1850,Z2796⟩,⟨⟨(R u71 Z370 71),Z3952,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1128 u94 94),(R u44 Z2118 44),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4022,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R (R Z1337 u92 92) u94 94),(R Z2376 u106 106),Z3293⟩,⟨⟨Z772,Z4092,Z772,Z772⟩,Z1582,Z2593,Z3569⟩⟩,⟨⟨⟨Z182,Z3885,Z182,Z182⟩,Z964,(R u101 Z1892 101),Z2847⟩,⟨⟨Z446,Z3970,Z446,Z446⟩,(R u71 Z1172 71),Z2222,(R u57 Z3112 57)⟩,⟨⟨Z644,Z4039,Z644,Z644⟩,Z1381,Z2432,Z3325⟩,⟨⟨Z801,Z4113,Z801,Z801⟩,Z1602,Z2646,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,(R Z4135 u106 106),Z866,Z866⟩,(R u37 (R u1 Z1666 1) 37),Z2683⟩,⟨⟨(R u7 Z306 7),Z3920,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1021 u92 92),(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨⟨Z499,Z3991,Z499,Z499⟩,(R Z1231 u120 120),(R u101 Z2304 101),Z3198⟩,⟨⟨(R Z699 u94 94),(R Z4061 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1496 u94 94),Z2488,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z904,(R Z4154 u120 120),Z904,Z904⟩,(R Z1762 u106 106),Z2748⟩,⟨⟨(R u7 Z341 7),Z3940,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1106,Z2048,(R u121 Z2942 121)⟩,⟨⟨(R u44 Z550 44),(R (R Z4008 u22 22) u106 106),(R u44 Z550 44),(R u44 Z550 44)⟩,(R u121 Z1279 121),Z2345,Z3245⟩,⟨⟨(R u71 Z739 71),Z4079,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1557,(R Z2562 u58 58),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z938,(R Z1866 u108 108),(R Z2800 u120 120)⟩,⟨⟨(R u1 Z392 1),(R Z3956 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1141 7),(R Z2142 u58 58),(R u57 Z3015 57)⟩,⟨⟨Z605,Z4026,Z605,Z605⟩,Z1341,(R Z2381 u106 106),(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z785,(R Z4096 u120 120),Z785,Z785⟩,Z1586,Z2615,Z3575⟩⟩,⟨⟨⟨Z186,Z3898,Z186,Z186⟩,Z969,(R u101 Z1899 101),(R Z2856 u120 120)⟩,⟨⟨Z457,Z3974,Z457,Z457⟩,Z1182,(R u60 (R u44 Z2233 44) 60),(R u121 Z3136 121)⟩,⟨⟨Z652,Z4043,Z652,Z652⟩,(R Z1389 u92 92),Z2439,Z3331⟩,⟨⟨Z807,Z4117,Z807,Z807⟩,Z1606,Z2651,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z879,Z4140,Z879,Z879⟩,(R u101 (R u65 Z1703 65) 101),Z2700⟩,⟨⟨(R u71 Z319 71),Z3924,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1050,(R u37 (R u7 Z1962 7) 37),(R u121 Z2930 121)⟩,⟨⟨Z520,(R Z3995 u120 120),Z520,Z520⟩,(R u57 Z1239 57),(R u101 Z2313 101),(R Z3208 u94 94)⟩,⟨⟨(R Z703 u94 94),Z4066,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1503,Z2511,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,Z4160,Z908,Z908⟩,Z1799,Z2758⟩,⟨⟨(R u71 Z361 71),Z3944,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1115,(R Z2060 u120 120),(R u121 Z2977 121)⟩,⟨⟨Z573,(R Z4012 u22 22),Z573,Z573⟩,(R Z1309 u28 28),Z2351,Z3254⟩,⟨⟨(R u71 Z746 71),Z4084,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1562,Z2577,Z3515⟩⟩,⟨⟨⟨Z154,Z3877,Z154,Z154⟩,Z947,(R Z1870 u108 108),(R Z2805 u120 120)⟩,⟨⟨(R u65 Z421 65),(R Z3961 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1149 7),Z2209,(R u121 Z3039 121)⟩,⟨⟨(R Z625 u5 5),(R Z4030 u120 120),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1362 u28 28),Z2404,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z791,Z4104,Z791,Z791⟩,Z1591,Z2626,Z3591⟩⟩,⟨⟨⟨Z190,(R Z3902 u22 22),Z190,Z190⟩,(R Z992 u28 28),(R u37 Z1906 37),Z2871⟩,⟨⟨Z467,Z3979,Z467,Z467⟩,Z1199,(R u44 Z2238 44),(R u121 Z3143 121)⟩,⟨⟨Z674,Z4048,Z674,Z674⟩,Z1393,Z2463,Z3339⟩,⟨⟨(R u1 Z814 1),Z4121,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1631 u28 28) u64 64),(R u60 Z2656 60),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4128,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1652,(R u60 Z2662 60)⟩,⟨⟨Z290,Z3909,Z290,Z290⟩,Z1000,(R u101 Z1933 101),(R Z2885 u64 64)⟩,⟨⟨Z480,Z3984,Z480,Z480⟩,Z1209,(R u60 (R u44 Z2243 44) 60),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z683,Z4054,Z683,Z683⟩,Z1485,Z2477,Z3385⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,Z4146,Z894,Z894⟩,Z1732,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z330 71),Z3929,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1060,(R u101 (R u71 Z1997 71) 101),(R u121 Z2935 121)⟩,⟨⟨Z529,(R Z4001 u22 22),Z529,Z529⟩,(R u121 Z1265 121),Z2325,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z713 7),Z4071,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1512,(R u121 Z2529 121),Z3469⟩⟩,⟨⟨⟨Z87,Z3833,Z87,Z87⟩,Z915,Z1845,Z2784⟩,⟨⟨(R u71 Z367 71),Z3949,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1125,(R u121 Z2106 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z594 u108 108),Z4018,(R Z594 u108 108),(R Z594 u108 108)⟩,(R (R Z1314 u28 28) u58 58),Z2370,Z3261⟩,⟨⟨Z761,Z4089,Z761,Z761⟩,Z1579,Z2590,Z3564⟩⟩,⟨⟨⟨Z179,Z3882,Z179,Z179⟩,Z956,(R u101 Z1889 101),Z2824⟩,⟨⟨(R u65 Z431 65),Z3967,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1167 71),(R Z2219 u108 108),(R u57 Z3106 57)⟩,⟨⟨Z635,Z4036,Z635,Z635⟩,Z1367,Z2418,Z3321⟩,⟨⟨Z798,Z4109,Z798,Z798⟩,Z1598,Z2643,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z4132 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1656 u94 94),(R u60 Z2667 60)⟩,⟨⟨(R Z298 u69 69),Z3916,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1018 u92 92),(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨⟨(R Z491 u106 106),Z3988,(R Z491 u106 106),(R Z491 u106 106)⟩,Z1220,(R u37 Z2291 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z691,Z4058,Z691,Z691⟩,Z1493,Z2485,Z3412⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z901,Z4151,Z901,Z901⟩,Z1754,(R u101 Z2738 101)⟩,⟨⟨Z334,Z3936,Z334,Z334⟩,(R Z1075 u69 69),Z2032,(R u121 Z2939 121)⟩,⟨⟨Z541,(R Z4005 u22 22),Z541,Z541⟩,(R u121 Z1274 121),Z2339,Z3239⟩,⟨⟨(R u7 Z723 7),(R Z4075 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1553,Z2545,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z922,Z1851,Z2797⟩,⟨⟨Z386,Z3953,Z386,Z386⟩,(R u7 Z1132 7),(R u44 Z2121 44),(R u57 Z3010 57)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4023,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R Z1338 u92 92),(R Z2377 u106 106),Z3294⟩,⟨⟨Z774,Z4093,Z774,Z774⟩,Z1583,Z2594,Z3570⟩⟩,⟨⟨⟨Z183,Z3886,Z183,Z183⟩,Z966,(R u101 Z1895 101),Z2850⟩,⟨⟨Z450,(R Z3971 u106 106),Z450,Z450⟩,(R u71 Z1174 71),(R u60 (R u44 Z2226 44) 60),(R u57 Z3117 57)⟩,⟨⟨(R Z647 u69 69),Z4040,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1384,Z2434,Z3326⟩,⟨⟨Z802,(R Z4114 u106 106),Z802,Z802⟩,Z1603,Z2647,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,(R (R Z4136 u106 106) u120 120),Z868,Z868⟩,(R u37 (R u1 Z1678 1) 37),Z2689⟩,⟨⟨(R u7 Z315 7),(R Z3921 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1022 u92 92),(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨⟨Z503,Z3992,Z503,Z503⟩,(R Z1232 u120 120),(R u101 Z2307 101),Z3205⟩,⟨⟨Z700,Z4063,Z700,Z700⟩,(R Z1497 u94 94),(R u57 Z2490 57),Z3428⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z905,Z4156,Z905,Z905⟩,(R Z1763 u106 106),Z2753⟩,⟨⟨(R u7 Z342 7),(R Z3941 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1108,Z2050,(R u121 Z2943 121)⟩,⟨⟨(R u44 Z553 44),(R Z4009 u22 22),(R u44 Z553 44),(R u44 Z553 44)⟩,(R u121 Z1280 121),Z2346,Z3246⟩,⟨⟨(R u71 Z740 71),Z4080,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1558,(R Z2563 u58 58),Z3508⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,Z940,Z1867,(R Z2801 u120 120)⟩,⟨⟨(R u1 Z398 1),Z3958,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),Z2170,(R u121 Z3036 121)⟩,⟨⟨Z609,Z4027,Z609,Z609⟩,Z1355,Z2382,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z787,Z4100,Z787,Z787⟩,Z1588,Z2616,Z3577⟩⟩,⟨⟨⟨Z187,Z3899,Z187,Z187⟩,Z970,(R u101 Z1901 101),(R Z2857 u120 120)⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,Z1187,(R u60 (R u44 Z2235 44) 60),(R u121 Z3137 121)⟩,⟨⟨Z656,Z4044,Z656,Z656⟩,(R Z1390 u92 92),(R u44 Z2442 44),Z3333⟩,⟨⟨Z808,Z4118,Z808,Z808⟩,(R Z1627 u28 28),(R u60 Z2652 60),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z4141,Z880,Z880⟩,(R u101 (R u65 Z1704 65) 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z320 71),Z3925,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),(R u121 Z2931 121)⟩,⟨⟨Z522,Z3997,Z522,Z522⟩,(R u57 Z1242 57),(R u101 Z2316 101),(R Z3209 u94 94)⟩,⟨⟨(R Z704 u94 94),Z4067,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1504,(R u121 Z2516 121),Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,Z4161,Z909,Z909⟩,Z1813,Z2764⟩,⟨⟨(R u71 Z362 71),Z3945,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1118,(R Z2061 u120 120),(R u121 Z2979 121)⟩,⟨⟨Z574,(R (R Z4013 u22 22) u120 120),Z574,Z574⟩,(R (R Z1310 u28 28) u58 58),Z2358,Z3257⟩,⟨⟨(R u71 Z748 71),(R Z4085 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1563,Z2578,Z3519⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,Z948,(R u37 Z1873 37),Z2806⟩,⟨⟨(R u65 Z422 65),Z3962,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1158 71),Z2211,(R u121 Z3040 121)⟩,⟨⟨Z628,Z4032,Z628,Z628⟩,(R Z1363 u28 28),Z2409,Z3317⟩,⟨⟨Z794,(R Z4105 u106 106),Z794,Z794⟩,Z1592,Z2627,Z3593⟩⟩,⟨⟨⟨Z284,Z3904,Z284,Z284⟩,(R Z994 u28 28),(R u37 Z1910 37),Z2872⟩,⟨⟨Z469,(R Z3980 u22 22),Z469,Z469⟩,Z1200,(R u60 (R u44 Z2239 44) 60),(R u121 Z3144 121)⟩,⟨⟨Z678,Z4049,Z678,Z678⟩,Z1447,Z2464,Z3341⟩,⟨⟨(R u1 Z817 1),Z4122,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1632 u28 28) u64 64),(R u60 Z2658 60),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z4129,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1653 u92 92) u94 94),Z2663⟩,⟨⟨Z293,Z3910,Z293,Z293⟩,Z1002,(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨Z483,Z3985,Z483,Z483⟩,Z1210,Z2276,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z685,Z4055,Z685,Z685⟩,Z1487,(R Z2482 u108 108),Z3386⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,Z4147,Z895,Z895⟩,Z1734,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z331 71),Z3930,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1064,(R u101 (R u71 Z1999 71) 101),(R u121 Z2936 121)⟩,⟨⟨Z535,(R Z4002 u22 22),Z535,Z535⟩,(R u121 Z1268 121),Z2329,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z714 7),Z4072,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1513,(R u121 Z2532 121),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z916,Z1847,Z2786⟩,⟨⟨(R u71 Z368 71),Z3950,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1126 u94 94),(R u121 Z2109 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4019,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R (R Z1335 u92 92) u94 94),Z2371,Z3262⟩,⟨⟨Z768,Z4090,Z768,Z768⟩,Z1580,Z2591,Z3566⟩⟩,⟨⟨⟨Z180,Z3883,Z180,Z180⟩,Z958,(R u101 Z1890 101),Z2843⟩,⟨⟨Z436,Z3968,Z436,Z436⟩,(R u71 Z1169 71),(R Z2220 u108 108),(R u57 Z3110 57)⟩,⟨⟨Z637,Z4037,Z637,Z637⟩,Z1378,Z2420,Z3322⟩,⟨⟨Z799,(R Z4110 u120 120),Z799,Z799⟩,Z1600,Z2644,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z4133 u106 106),Z859,Z859⟩,(R Z1657 u92 92),Z2676⟩,⟨⟨(R u7 Z304 7),Z3918,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1019,(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨Z493,Z3989,Z493,Z493⟩,Z1222,(R u37 Z2294 37),Z3186⟩,⟨⟨Z693,Z4059,Z693,Z693⟩,(R Z1494 u94 94),(R Z2486 u108 108),Z3424⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z902,Z4152,Z902,Z902⟩,Z1757,(R u101 Z2740 101)⟩,⟨⟨(R u7 Z339 7),Z3938,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1103,Z2033,(R u121 Z2940 121)⟩,⟨⟨Z545,(R Z4006 u22 22),Z545,Z545⟩,(R u121 Z1276 121),Z2341,Z3241⟩,⟨⟨(R u71 Z733 71),Z4077,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1554,Z2553,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z926,Z1854,Z2798⟩,⟨⟨Z387,Z3954,Z387,Z387⟩,(R u7 Z1135 7),Z2124,(R u57 Z3012 57)⟩,⟨⟨Z599,Z4024,Z599,Z599⟩,(R Z1339 u94 94),(R Z2378 u106 106),Z3300⟩,⟨⟨Z778,Z4094,Z778,Z778⟩,Z1584,Z2595,Z3572⟩⟩,⟨⟨⟨Z184,Z3895,Z184,Z184⟩,Z967,(R u101 Z1896 101),(R Z2853 u120 120)⟩,⟨⟨Z452,Z3972,Z452,Z452⟩,(R u71 Z1175 71),(R u60 (R u44 Z2229 44) 60),(R u57 Z3118 57)⟩,⟨⟨(R Z650 u69 69),(R Z4041 u106 106),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1385,Z2435,Z3327⟩,⟨⟨Z803,(R Z4115 u106 106),Z803,Z803⟩,Z1604,Z2648,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,(R Z4138 u106 106),Z873,Z873⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u7 Z316 7),(R Z3922 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1023,Z1957,(R u57 Z2928 57)⟩,⟨⟨Z514,Z3993,Z514,Z514⟩,(R Z1233 u120 120),(R u101 Z2310 101),(R Z3206 u94 94)⟩,⟨⟨(R Z701 u94 94),Z4064,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1498 u94 94),(R u57 Z2493 57),Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z906,Z4157,Z906,Z906⟩,Z1765,Z2754⟩,⟨⟨(R u7 Z343 7),Z3942,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1109,Z2052,(R u121 Z2944 121)⟩,⟨⟨(R u44 Z559 44),(R Z4010 u22 22),(R u44 Z559 44),(R u44 Z559 44)⟩,Z1282,Z2348,Z3247⟩,⟨⟨(R u71 Z742 71),Z4082,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1559,(R Z2565 u58 58),Z3509⟩⟩,⟨⟨⟨Z152,Z3875,Z152,Z152⟩,Z944,(R Z1868 u108 108),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z415 65),Z3959,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R u44 Z2179 44),(R u121 Z3037 121)⟩,⟨⟨(R Z620 u5 5),Z4028,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1358,Z2385,(R Z3313 u124 124)⟩,⟨⟨Z788,Z4102,Z788,Z788⟩,Z1589,Z2618,Z3579⟩⟩,⟨⟨⟨Z188,Z3900,Z188,Z188⟩,Z971,(R u101 (R Z1904 u69 69) 101),Z2860⟩,⟨⟨Z460,(R Z3976 u120 120),Z460,Z460⟩,Z1189,(R u44 Z2236 44),(R u121 Z3138 121)⟩,⟨⟨Z661,Z4045,Z661,Z661⟩,(R Z1391 u92 92),(R u44 Z2448 44),Z3335⟩,⟨⟨Z810,Z4119,Z810,Z810⟩,(R (R Z1628 u28 28) u64 64),Z2654,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3759,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z887 u22 22),Z4142,(R Z887 u22 22),(R Z887 u22 22)⟩,Z1712,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z321 71),Z3926,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R u121 Z2932 121)⟩,⟨⟨Z523,Z3998,Z523,Z523⟩,(R u57 Z1244 57),(R u101 Z2317 101),(R Z3210 u94 94)⟩,⟨⟨Z705,Z4068,Z705,Z705⟩,Z1506,(R u121 Z2519 121),Z3452⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,(R Z4163 u120 120),Z910,Z910⟩,Z1814,Z2767⟩,⟨⟨(R u71 Z363 71),Z3946,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1121,Z2064,(R u121 Z2981 121)⟩,⟨⟨Z577,(R Z4015 u22 22),Z577,Z577⟩,(R (R Z1311 u28 28) u58 58),Z2359,Z3258⟩,⟨⟨(R u71 Z751 71),(R Z4086 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1566,Z2587,Z3524⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,Z950,(R u37 Z1879 37),Z2808⟩,⟨⟨(R u65 Z424 65),Z3963,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1161 71),Z2214,(R u121 Z3041 121)⟩,⟨⟨Z629,Z4033,Z629,Z629⟩,(R Z1364 u28 28),Z2411,Z3318⟩,⟨⟨Z795,Z4106,Z795,Z795⟩,Z1594,Z2639,Z3596⟩⟩,⟨⟨⟨Z285,Z3905,Z285,Z285⟩,(R Z995 u28 28),(R u37 Z1911 37),(R Z2880 u64 64)⟩,⟨⟨Z472,Z3981,Z472,Z472⟩,Z1201,(R u60 (R u44 Z2240 44) 60),(R u121 Z3149 121)⟩,⟨⟨Z679,Z4050,Z679,Z679⟩,Z1450,Z2465,Z3353⟩,⟨⟨(R u1 Z821 1),Z4123,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1640,Z2659,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477559 ok2477559)
