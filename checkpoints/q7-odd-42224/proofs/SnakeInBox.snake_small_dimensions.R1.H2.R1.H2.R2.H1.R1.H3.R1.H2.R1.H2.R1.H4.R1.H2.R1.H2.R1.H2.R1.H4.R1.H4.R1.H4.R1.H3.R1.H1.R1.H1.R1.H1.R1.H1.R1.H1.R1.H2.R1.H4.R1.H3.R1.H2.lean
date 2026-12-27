import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2469048 : Store4 := (node (node (node (node (node (lf 1335429) (lf 6979919940) (lf 117659287601196) (lf 1335429)) (node (lf 12819112095) (lf 140202833862815) (lf 12819112095) (lf 12819112095)) (node (lf 8707709976289488486564) (lf 16980484331) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1126003272882405530) (lf 8389607516) (lf 1126003272882405530) (lf 1126003272882405530))) (node (node (lf 95118293049477) (lf 15101206733) (lf 125357211287616) (lf 95118293049477)) (node (lf 106113677893777) (lf 15369789603) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953460911) (lf 17114718383) (lf 12953460911) (lf 12953460911)) (node (lf 139100905971869) (lf 9445881518900173848766) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 87421443301523) (lf 1769668) (lf 87421443301523) (lf 87421443301523)) (node (lf 15369347237) (lf 1892455) (lf 15369347237) (lf 15369347237)) (node (lf 1499315) (lf 67076786634802) (lf 1499315) (lf 1499315)) (node (lf 17114325151) (lf 3277149) (lf 17114325151) (lf 17114325151))) (node (node (lf 118757994471574) (lf 15101272217) (lf 118757994471574) (lf 118757994471574)) (node (lf 96768164659336) (lf 15638257865) (lf 96768164659336) (lf 96768164659336)) (node (lf 450610) (lf 16577650871) (lf 450610) (lf 450610)) (node (lf 9445602264933595480224) (lf 2064508) (lf 9445602264933595480224) (lf 9445602264933595480224)))) (node (node (node (lf 13221568645) (lf 8560262138234951729288) (lf 109963242962996) (lf 13221568645)) (node (lf 14966579355) (lf 1843297) (lf 14966579355) (lf 14966579355)) (node (lf 12819243183) (lf 15906676941) (lf 12819243183) (lf 12819243183)) (node (lf 16980123837) (lf 140754468946108) (lf 16980123837) (lf 16980123837))) (node (node (lf 1433745) (lf 1008921229187940496) (lf 138551887888456) (lf 1433745)) (node (lf 123708011454617) (lf 1876069) (lf 123708011454617) (lf 123708011454617)) (node (lf 106114751766673) (lf 17248886993) (lf 106114751766673) (lf 106114751766673)) (node (lf 12953575599) (lf 141304358772929) (lf 12953575599) (lf 12953575599))) (node (node (lf 118209782161559) (lf 770135) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745419427) (lf 9076870068535266394278) (lf 11745419427) (lf 11745419427)) (node (lf 1466515) (lf 2023603) (lf 1466515) (lf 1466515)) (node (lf 1581121) (lf 3219847) (lf 1581121) (lf 1581121))) (node (node (lf 10671595675) (lf 6376104027) (lf 10671595675) (lf 10671595675)) (node (lf 127555161342088) (lf 1908965) (lf 127555161342088) (lf 127555161342088)) (node (lf 855784546461073558) (lf 8389615707) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 125907840344261) (lf 109961363914776) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 110511187370117) (lf 1925325) (lf 139650057355316) (lf 110511187370117)) (node (lf 53328528777241) (lf 123710025179297) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819226791) (lf 15906480301) (lf 12819226791) (lf 12819226791)) (node (lf 12684992669) (lf 69826438225983) (lf 12684992669) (lf 12684992669))) (node (node (lf 14026940553) (lf 1728659) (lf 139652339056726) (lf 14026940553)) (node (lf 8338730055520019054755) (lf 486445941139456068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1581233) (lf 1153052362061512880) (lf 1581233) (lf 1581233)) (node (lf 106115691372703) (lf 3285391) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 1253401) (lf 9076798002144061472918) (lf 1253401) (lf 1253401)) (node (lf 15503581351) (lf 1908841) (lf 15503581351) (lf 15503581351)) (node (lf 3557064724) (lf 1859763) (lf 3557064724) (lf 3557064724)) (node (lf 106115691421873) (lf 1474612) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 981871590655615122) (lf 68725987057741) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 15772000427) (lf 16040943787) (lf 15772000427) (lf 15772000427)) (node (lf 1107989974220062870) (lf 2072827) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15369543813) (lf 98966515908636) (lf 15369543813) (lf 15369543813)))) (node (node (node (lf 86321394720901) (lf 7315628109) (lf 138550679928886) (lf 86321394720901)) (node (lf 106113677910169) (lf 1859683) (lf 106113677910169) (lf 106113677910169)) (node (lf 11879702701) (lf 201218077835366) (lf 11879702701) (lf 11879702701)) (node (lf 106115557138589) (lf 9445881521099734106334) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 10403111059) (lf 14497235140) (lf 10403111059) (lf 10403111059)) (node (lf 12148056227) (lf 1062977070778040516) (lf 12148056227) (lf 12148056227)) (node (lf 3691421747) (lf 1007667) (lf 3691421747) (lf 3691421747)) (node (lf 12819292335) (lf 3195211) (lf 12819292335) (lf 12819292335))) (node (node (lf 88520954929289) (lf 14564384921) (lf 88520954929289) (lf 88520954929289)) (node (lf 11208532105) (lf 7047258185) (lf 11208532105) (lf 11208532105)) (node (lf 103366241173668) (lf 17114783959) (lf 103366241173668) (lf 103366241173668)) (node (lf 141300197728433) (lf 1753174) (lf 141300197728433) (lf 141300197728433))) (node (node (lf 846764701413228684) (lf 69825498701911) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1417261) (lf 68726792478765) (lf 1417261) (lf 1417261)) (node (lf 855787295240175770) (lf 2056427) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15436677319) (lf 117658213859356) (lf 15436677319) (lf 15436677319))))) (node (node (node (node (lf 1335443) (lf 114912455614661) (lf 139649520484396) (lf 1335443)) (node (lf 14966595743) (lf 140202699612375) (lf 14966595743) (lf 14966595743)) (node (lf 8707709976289488486540) (lf 15906726061) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12953559221) (lf 8389492828) (lf 12953559221) (lf 12953559221))) (node (node (lf 112711552966797) (lf 15101206729) (lf 138551351017536) (lf 112711552966797)) (node (lf 123708011454621) (lf 15772475619) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953460909) (lf 1144045712696983726) (lf 12953460909) (lf 12953460909)) (node (lf 1564735) (lf 17249067261) (lf 1564735) (lf 1564735))) (node (node (lf 100615582834835) (lf 1761367) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148056197) (lf 60480119693410) (lf 12148056197) (lf 12148056197)) (node (lf 12282388643) (lf 2056439) (lf 12282388643) (lf 12282388643)) (node (lf 140200551833775) (lf 3277151) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 118757524684936) (lf 14564270233) (lf 118757524684936) (lf 118757524684936)) (node (lf 127555161342116) (lf 1908967) (lf 127555161342116) (lf 127555161342116)) (node (lf 507959) (lf 2056315) (lf 507959) (lf 507959)) (node (lf 1153027620231053472) (lf 2080894) (lf 1153027620231053472) (lf 1153027620231053472)))) (node (node (node (lf 13221601413) (lf 8560262142083443753096) (lf 117659824472116) (lf 13221601413)) (node (lf 12819095703) (lf 53332690051105) (lf 12819095703) (lf 12819095703)) (node (lf 11745452199) (lf 15906676909) (lf 11745452199) (lf 11745452199)) (node (lf 12685058221) (lf 139105000063164) (lf 12685058221) (lf 12685058221))) (node (node (lf 11678236816) (lf 1728595) (lf 139651399532616) (lf 11678236816)) (node (lf 123708011454609) (lf 59930162520101) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953460909) (lf 1153052362330144976) (lf 12953460909) (lf 12953460909)) (node (lf 12953575583) (lf 17249050849) (lf 12953575583) (lf 12953575583))) (node (node (lf 118209782145171) (lf 8191327264458147414166) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282290339) (lf 8781695141208057757862) (lf 12282290339) (lf 12282290339)) (node (lf 29140480991253) (lf 2056403) (lf 29140480991253) (lf 29140480991253)) (node (lf 4362584112) (lf 1245208) (lf 4362584112) (lf 4362584112))) (node (node (lf 10537361555) (lf 6241869907) (lf 10537361555) (lf 10537361555)) (node (lf 127555161325704) (lf 1908937) (lf 127555161325704) (lf 127555161325704)) (node (lf 1107989974220161190) (lf 17114833147) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15369576645) (lf 125354526933016) (lf 15369576645) (lf 15369576645)))) (node (node (node (lf 10268844169) (lf 1925339) (lf 105565330604086) (lf 10268844169)) (node (lf 53330676293661) (lf 1153045214564909264) (lf 53330676293661) (lf 53330676293661)) (node (lf 16040583343) (lf 130307497500845) (lf 16040583343) (lf 16040583343)) (node (lf 16980091053) (lf 69827176546398) (lf 16980091053) (lf 16980091053))) (node (node (lf 11879587985) (lf 14698602707) (lf 139653278580836) (lf 11879587985)) (node (lf 1351717) (lf 486445941139456036) (lf 1351717) (lf 1351717)) (node (lf 1450129) (lf 1153051262549885104) (lf 1450129) (lf 1450129)) (node (lf 140200686117047) (lf 3227925) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 2147688468) (lf 9076798001593970114710) (lf 2147688468) (lf 2147688468)) (node (lf 15503646887) (lf 7047274597) (lf 15503646887) (lf 15503646887)) (node (lf 103366241173668) (lf 1728691) (lf 103366241173668) (lf 103366241173668)) (node (lf 141300197744829) (lf 1490998) (lf 141300197744829) (lf 141300197744829))) (node (node (lf 1286173) (lf 68725987057693) (lf 1286173) (lf 1286173)) (node (lf 11745452195) (lf 9224444023324234498218) (lf 11745452195) (lf 11745452195)) (node (lf 12819194011) (lf 17114816747) (lf 12819194011) (lf 12819194011)) (node (lf 1026932878649892996) (lf 100066027552796) (lf 1026932878649892996) (lf 1026932878649892996)))) (node (node (node (lf 95117487743109) (lf 14027432133) (lf 139650191573046) (lf 95117487743109)) (node (lf 123708011454623) (lf 6913040483) (lf 123708011454623) (lf 123708011454623)) (node (lf 106114751783085) (lf 16040943847) (lf 106114751783085) (lf 106114751783085)) (node (lf 139101174472885) (lf 9445881521099734106302) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 945853788618670227) (lf 1769682) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 15369281699) (lf 1062977070778040484) (lf 15369281699) (lf 15369281699)) (node (lf 1482931) (lf 811091) (lf 1482931) (lf 1482931)) (node (lf 12819292319) (lf 3244363) (lf 12819292319) (lf 12819292319))) (node (node (lf 119307817394327) (lf 123709622509721) (lf 119307817394327) (lf 119307817394327)) (node (lf 15637733541) (lf 15638257893) (lf 15637733541) (lf 15637733541)) (node (lf 12617949348) (lf 17114783927) (lf 12617949348) (lf 12617949348)) (node (lf 869299194305052832) (lf 1835104) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 103364630364300) (lf 1576312652513886294) (lf 103364630364300) (lf 103364630364300)) (node (lf 97318390292645) (lf 68726792429645) (lf 97318390292645) (lf 97318390292645)) (node (lf 1126004373065187498) (lf 2056411) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15436792007) (lf 100067101294636) (lf 15436792007) (lf 15436792007))))) (node (node (node (node (lf 10872832132) (lf 119311039013063) (lf 100067638165556) (lf 10872832132)) (node (lf 10671579287) (lf 1008928926708973726) (lf 10671579287) (lf 10671579287)) (node (lf 8707709976289488437388) (lf 139104127639781) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12953559213) (lf 140754468946156) (lf 12953559213) (lf 12953559213))) (node (node (lf 918828891648401540) (lf 14027399313) (lf 117661166649416) (lf 918828891648401540)) (node (lf 106113677861009) (lf 15504007331) (lf 106113677861009) (lf 106113677861009)) (node (lf 11879686289) (lf 17248936169) (lf 11879686289) (lf 11879686289)) (node (lf 69823350956087) (lf 17249067233) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 118207768879251) (lf 6308946002) (lf 118207768879251) (lf 118207768879251)) (node (lf 15369412773) (lf 6980165730) (lf 15369412773) (lf 15369412773)) (node (lf 12282388627) (lf 2023651) (lf 12282388627) (lf 12282388627)) (node (lf 140200551833759) (lf 3211631) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 972865490711134344) (lf 1008925627905540248) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1044931881714614408) (lf 15638257865) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 105015642742935) (lf 8523849851) (lf 105015642742935) (lf 105015642742935)) (node (lf 1153027620096835744) (lf 98966247473176) (lf 1153027620096835744) (lf 1153027620096835744)))) (node (node (node (lf 13221798021) (lf 181426532859980) (lf 125356405981236) (lf 13221798021)) (node (lf 14966841503) (lf 53332622934096) (lf 14966841503) (lf 14966841503)) (node (lf 12819226795) (lf 16980484301) (lf 12819226795) (lf 12819226795)) (node (lf 12685058205) (lf 140754468831420) (lf 12685058205) (lf 12685058205))) (node (node (lf 9731940489) (lf 1761491) (lf 125358687682646) (lf 9731940489)) (node (lf 11208532131) (lf 59930430971941) (lf 11208532131) (lf 11208532131)) (node (lf 11879686289) (lf 1153052362330144944) (lf 11879686289) (lf 11879686289)) (node (lf 17114341567) (lf 17249050817) (lf 17114341567) (lf 17114341567))) (node (node (lf 118209782210711) (lf 9076798002144061571222) (lf 118209782210711) (lf 118209782210711)) (node (lf 15503515811) (lf 9076843046387410583718) (lf 15503515811) (lf 15503515811)) (node (lf 3557179428) (lf 2056371) (lf 3557179428) (lf 3557179428)) (node (lf 4362584096) (lf 1277980) (lf 4362584096) (lf 4362584096))) (node (node (lf 14698127515) (lf 14967070875) (lf 14698127515) (lf 14698127515)) (node (lf 11745468587) (lf 7449976939) (lf 11745468587) (lf 11745468587)) (node (lf 1107989974220161174) (lf 16980599019) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 13490495621) (lf 138548666662936) (lf 13490495621) (lf 13490495621)))) (node (node (node (lf 13490135177) (lf 15705260236) (lf 109963377180726) (lf 13490135177)) (node (lf 53330676293657) (lf 1153045214564909216) (lf 53330676293657) (lf 53330676293657)) (node (lf 1450033) (lf 139104127393965) (lf 1450033) (lf 1450033)) (node (lf 16980091037) (lf 69827176546366) (lf 16980091037) (lf 16980091037))) (node (node (lf 14027202705) (lf 14430134419) (lf 139654889193596) (lf 14027202705)) (node (lf 55528894341157) (lf 468429893160960036) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953460881) (lf 1007715) (lf 12953460881) (lf 12953460881)) (node (lf 140200686117039) (lf 3326257) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 204820) (lf 15101272279) (lf 204820) (lf 204820)) (node (lf 127005875298467) (lf 57731273498697) (lf 127005875298467) (lf 127005875298467)) (node (lf 12617949362) (lf 1126035161941164210) (lf 12617949362) (lf 12617949362)) (node (lf 141300197744817) (lf 1572928) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 88521223397517) (lf 12839366271999406604316) (lf 88521223397517) (lf 88521223397517)) (node (lf 15771984035) (lf 1941613) (lf 15771984035) (lf 15771984035)) (node (lf 16845889691) (lf 17114816731) (lf 16845889691) (lf 16845889691)) (node (lf 127008023060679) (lf 105563585773596) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 95118293082253) (lf 15906513101) (lf 109964048269376) (lf 95118293082253)) (node (lf 88521223381137) (lf 15504023779) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953460911) (lf 17114718439) (lf 12953460911) (lf 12953460911)) (node (lf 106115557073053) (lf 9445881521099733975230) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 29139004497941) (lf 14497235140) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148121765) (lf 1044961022799544484) (lf 12148121765) (lf 12148121765)) (node (lf 12148170915) (lf 811059) (lf 12148170915) (lf 12148170915)) (node (lf 17114325175) (lf 3260747) (lf 17114325175) (lf 17114325175))) (node (node (lf 119307280507017) (lf 119311441666201) (lf 119307280507017) (lf 119307280507017)) (node (lf 15637815461) (lf 128108608659657) (lf 15637815461) (lf 15637815461)) (node (lf 4161200178) (lf 16577781975) (lf 4161200178) (lf 4161200178)) (node (lf 1153027620231151792) (lf 1867876) (lf 1153027620231151792) (lf 1153027620231151792))) (node (node (lf 103364831715468) (lf 140202833862875) (lf 103364831715468) (lf 103364831715468)) (node (lf 130303739076749) (lf 68726792429613) (lf 130303739076749) (lf 130303739076749)) (node (lf 1126004373065187482) (lf 2072701) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1646665) (lf 105564659515436) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 11074084997) (lf 8560262142083443769540) (lf 105565196386356) (lf 11074084997)) (node (lf 12819095707) (lf 1144037465621479582) (lf 12819095707) (lf 12819095707)) (node (lf 11879702699) (lf 16980484325) (lf 11879702699) (lf 11879702699)) (node (lf 12953559197) (lf 1153060609606910140) (lf 12953559197) (lf 12953559197))) (node (node (lf 1302673) (lf 15101206673) (lf 125357748158536) (lf 1302673)) (node (lf 123705863905425) (lf 15772442787) (lf 123705863905425) (lf 123705863905425)) (node (lf 1450157) (lf 17248919785) (lf 1450157) (lf 1450157)) (node (lf 12953575607) (lf 17249067201) (lf 12953575607) (lf 12953575607))) (node (node (lf 100615985504407) (lf 712786) (lf 100615985504407) (lf 100615985504407)) (node (lf 15369281669) (lf 9076870068535266394310) (lf 15369281669) (lf 15369281669)) (node (lf 1466531) (lf 2023635) (lf 1466531) (lf 1466531)) (node (lf 9371810785588483047582) (lf 3252619) (lf 9371810785588483047582) (lf 9371810785588483047582))) (node (node (lf 118757994471560) (lf 1794139) (lf 118757994471560) (lf 118757994471560)) (node (lf 127554490237064) (lf 15638241481) (lf 127554490237064) (lf 127554490237064)) (node (lf 135802505322647) (lf 8389615723) (lf 135802505322647) (lf 135802505322647)) (node (lf 1613893) (lf 100065759117336) (lf 1613893) (lf 1613893)))) (node (node (node (lf 10268778629) (lf 1794253) (lf 138550545711156) (lf 10268778629)) (node (lf 35736342732825) (lf 53332622934048) (lf 35736342732825) (lf 35736342732825)) (node (lf 16040452267) (lf 16980484269) (lf 16040452267) (lf 16040452267)) (node (lf 16980091061) (lf 2089087) (lf 16980091061) (lf 16980091061))) (node (node (lf 10805715081) (lf 1794259) (lf 138552827412566) (lf 10805715081)) (node (lf 11476983971) (lf 59930162274341) (lf 11476983971) (lf 11476983971)) (node (lf 12953460881) (lf 1153052362329948336) (lf 12953460881) (lf 12953460881)) (node (lf 106115691372719) (lf 17248821441) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 963857191877664914) (lf 9076770979996205891734) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12282355879) (lf 9076870068535266164902) (lf 12282355879) (lf 12282355879)) (node (lf 3557179412) (lf 1859795) (lf 3557179412) (lf 3557179412)) (node (lf 4362469408) (lf 1409068) (lf 4362469408) (lf 4362469408))) (node (node (lf 10671579283) (lf 68725987057755) (lf 10671579283) (lf 10671579283)) (node (lf 11611234467) (lf 15906726059) (lf 11611234467) (lf 11611234467)) (node (lf 1107986125593821334) (lf 16980599003) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15369609413) (lf 94568469331996) (lf 15369609413) (lf 15369609413)))) (node (node (node (lf 900803498022609028) (lf 6241755205) (lf 125356540198966) (lf 900803498022609028)) (node (lf 106113677910173) (lf 1153045214564843680) (lf 106113677910173) (lf 106113677910173)) (node (lf 20401496108) (lf 1957999) (lf 20401496108) (lf 20401496108)) (node (lf 106115557138605) (lf 69827176415294) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 7674638256168252833928) (lf 14564352197) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11611185315) (lf 486444291670442020) (lf 11611185315) (lf 11611185315)) (node (lf 1466419) (lf 1007699) (lf 1466419) (lf 1466419)) (node (lf 140200686117023) (lf 3350935) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 262169) (lf 14564384969) (lf 262169) (lf 262169)) (node (lf 1035927981531652258) (lf 7047274569) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12148162724) (lf 17114783975) (lf 12148162724) (lf 12148162724)) (node (lf 141300197744801) (lf 1638472) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 103364831715482) (lf 1826911) (lf 103364831715482) (lf 103364831715482)) (node (lf 1053937981860438178) (lf 68726792478821) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12013887643) (lf 2089211) (lf 12013887643) (lf 12013887643)) (node (lf 14362935495) (lf 109961632350236) (lf 14362935495) (lf 14362935495)))) (node (node (node (lf 112710479126669) (lf 1712209) (lf 117660629778496) (lf 112710479126669)) (node (lf 106113677893785) (lf 15772459235) (lf 106113677893785) (lf 106113677893785)) (node (lf 1450159) (lf 16040911023) (lf 1450159) (lf 1450159)) (node (lf 139101174472861) (lf 9445881521099197104318) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 151734483877909) (lf 1720516) (lf 151734483877909) (lf 151734483877909)) (node (lf 11611185285) (lf 1062977070777794724) (lf 11611185285) (lf 11611185285)) (node (lf 12148170899) (lf 679987) (lf 12148170899) (lf 12148170899)) (node (lf 17114325167) (lf 3342667) (lf 17114325167) (lf 17114325167))) (node (node (lf 87971199107208) (lf 15101272265) (lf 87971199107208) (lf 87971199107208)) (node (lf 15637717129) (lf 15638257893) (lf 15637717129) (lf 15637717129)) (node (lf 4161200178) (lf 16577781943) (lf 4161200178) (lf 4161200178)) (node (lf 1153027620231151776) (lf 1884262) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 10805829787) (lf 140202833862871) (lf 10805829787) (lf 10805829787)) (node (lf 6936768500368374268044) (lf 15906726117) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1126004373065121946) (lf 8389607532) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 57179973951556) (lf 109962706092076) (lf 57179973951556) (lf 57179973951556))))))
set_option maxRecDepth 524288 in
private def p2469048 : Prog := (q (q (ReplayFast.packedGroup 6 0x118409a83fb02e60854184830d082e106409f8477083505ce17a837905de0c041a48419094e124420d413581da05e403680750622040a07ac3b500da08541bc80f4803f141c03e802d003e01dc28c813503ca076c036806b02e605d410a8005054e1204193832505e5143e05c81988a0f06a4269c13103b5120e1db8158827f0e9c283850f090504160108104827b04f409f448383ca077c09a848281eb134c0bd80f500090f1609881e486330de41e242ef85de0c6228cc0a1003201f2138c2fb04e20e0a28bc30905fe085225cc147054a02dc25c431186220c0c10a434f869e0ae2279c37107090f1e0a383c6894f0e9c27941e9853a129a040c29d03d1009e013808089470d84251425386c2094a277c37909dd145607881808a270d1c11d42d585360b5415942c38586091a26bc0d306be135a288c1a7028205aa042c3610109135e16f84d6823b118c067811d0a22001c07145118052005c23144c9873e132401541b98282033c0dc816a8a1f047426f42c9854a0334164450d86ca0e52129c2350096094a285c19100d601ea284c2d508e90a3e276828e811705bc045816a8a0f07940ee81b509bd141611884fb06a6055a281c27307050f06071800701d1050e0a183c08a030ef412340858072021227fc0c701d513f617a849089f702e427cc0c30009054e09e815289ef06340aa43bf88a6055409e80050186056a1d9c3b3077d0a3610f828c89eb069c0ee44f3836a0c841cd4085810a013a278c3650961128e0a284a288db031c05d800482d311b40b444ef86f60852086c10d022202c2276c36705ee0dfa275c0b502d905c609c8448825f04bc08e839f0056011c0b844e98086115a22ac04906c2096422a44e7816a0bf40a6833906fd0196023806489cb034c1af816a89c7005407544e1861a0e2a26fc0a109bd0a8e18d82a30591137e04b802a896b0b6c25a44dd827212ba26dc2eb06610be61b382f906fd0cee19f824684df09bc1b48380851f0e041bf821904de0eea0b6c16d029908ce048828e82ff05fc127823306a6023426442c386760b0a26cc0b502a1014e048805289af0a7416644d586e20ff2269c14900d605f208fc133023d062e05e818a89a3050c0a28004899f07ac22c82bc872f06941cb44cd83460d0a1dec33b058909d61de8274827f04fc002436d83ca0db40ef44cb84ee0e5a1fec30707090c5618a83fc86db06c423041e983d20b7415c430586da0c141c5449383ca077c0d8811a88eb0a6c16243c3861a085218ac389071a0db41b78315042909ee1e1827a88d3064400e80fe87930d2c11d41238246076a1e3c0ef063208521dac149076901be1a4847480830524118804100de00ea1e2c14703010ede1a9823e859f04e40ae42cb85960d1416743b5828e00120ddc19103750ece1db83b485e30f1c1d941bb828206ea008c2630021042e1698492815f042c057410f821e0bc21dcc1b3074e078a0fac35d03ea0b1a019c03308d105b619e82b2825b012c0b64119825a046218cc37902f50496092802a841b083418c83b907920f12264c361009a05b2263c01300bd1316174833284a302cc220424b8616030415f417f84960d1c128417982fe0d340bc44c3817e03aa260c2e1063a0cc223fc16d02d6011c23f43a1819e05aa1cfc1b1035e00aa0e2c18707e5070e0e181c5005500de009803686870e841a1839e85770ba414fc2ff053e0aea25fc365070112d614e84b4897b04c40f142f185e203da25dc0b701de03fa25cc0ef016112de1b28396896b0d5c18e82c68467093c1288233050d12ce11f8241045a0992258c27307010efe1df820c831704ec0c5815882c304e40b04239868e08e2257c03d029d12b611682570475119e0b7816d0222119a0ccc19902b512ae1a1816a823704a408d802a89530a6c16141cf8126073a253c2db05751296059815687770eec10644a3809605ba250c04902d9016602c80e08783032c0b543bd87820ec610683b10779127e16f80e2893b029409781e288b7060c22d449b845e08fa24cc29d03d60b7415e4497818e07c415e4495845e08e208fc11f0055082617f829f0571004600881ed0411118609a846089270a6c159449186ca0dfa242c38d07120c04186848489170ce41c041bb891600ac03481bb02f9122e076848a891f0444074448d83d60ae2245c1b902f510f60df843c88fb03bc0c041ab845a08ea0d4c1a90355020603f817d0302020423e4119823200aa244c1bd02d9121e1a7823a890b0dbc10a4483836a06dc015448181d202b4075447f819e00aa23ec10d005511ee09380ea88f3034c073447786ca0bf41bf4475868605f2237c46f084111ce0f582bc88e3032c0a1816e88df0a6c16982b4835706ac0154465819e11940d7846d869205c2235c0cb028605a2234c10908cf02040154465835e05a2231c11d019e03a2230c11d0055054e05c815288bf08bc11d445d869a0e2a22dc13b02a511661a7823888af098c0314237869e08dc15e4455845a093a229c13f02a911461b88354889f0a7416f82c8889b08c411d428f84e60a3a1fbc3ff033a0fda225c0b30299112605a814c815f02bc06b4447824e038a222c0930399110e174813301d600c419944418272053221fc139029d10f60e0802a8877049c196438783260e1a21cc2e301a603a221bc1eb0471) (q (ReplayFast.packedGroup 6 0x7a2172c31d07310b7e17182ca82870eb409882e481cb034c16f823101c904be1a38353078e02940d7847e8063032c0a1812f035e0e7c24083c7005a00c401b43f987f207e422a4451835205f2012c1b3004907560ea846101df011c0b440e781a6039a058c047005501c60a380f30161000e00180ef000201c21f9c22d06ba0d52005c41300160fca1efc03d00a5063e0c7848481cf039c1ef424f849e0f7a164c2c907bd113e27283de889b135c1ef417f82fe0f7a21ec44f07bd087e10f83de869f0d3c1ef43c387860f7a1fdc3fb07bd0b7e16f83de81ab03541ef403380660f7a072c0e507bd007e00f83de83eb07d41ef42a385460f7a0f4c1e907bd10ee25a83de810302041ef443989820f7a1afc49907bd034606883de819b03341ef431f863e0f7a18dc31b07bd034e06983de86af0d5c1ef435d86ba0f7a171c2e307bd0b861af83de85bb0b741ef42c185c20f7a057c2c1015d035e16080d685970b2c1ef42c7858e0f7a18ec31d07bd0a7614e83de83f70b040fd432385820c8a0fcc2c103f10fd621c83de85b70b6c1ef43418262131202dc3c700b61192094c1e503be04a40d441c3834e078a012c131074e0ee41ad849d078e00940e142e5831213d216ac00f09fd041e06582d481f7060c1df40f781f6041c07b40e7802a0b94073426b84d60d02127c2e3069e1392022c235008a093a1f8c1e503ba02940d44395831a0fd219dc379067508961128330856f053419e82b6841b0d9425b820d072905561b8815487df13ec0ac424d85d209320c0c23b06a606021d9c0a7078e03f21cbc2d70589025604a805687170f4c0b083d0860b0c141e6437b86120cca096c14502590d2e0f7834a85ab02ec071411785fa02d416a40c98766045a058c0c9016101ae285802300d5083624884bf043209a41064351892212fc17c821904e90d2e18482b886770dec0f7415f8676057a193c01505d611ea006c00d00090c96217804907d903d617a80b301e9064e0ca819307dd0ad60c782b480670d7c01941c386b6070a16fc35f064d00ce16f803280d7064403542ed814a131a122c3610489065e1ad832481ab0d7c06a4125832e0492026c04d00550a96182818b07dd0a2e187835080d701ac1bc821484f3004c033424d86160cca122c23500960932115c34b06f60de421d40fd87c603f41ed41ab845609120aac193054903f61ea80fd02aa06ac13c828b07c109e620c836509620c141f941ab82aa03f413c80fd02aa06ac12c827983e609e420241f382c20f4a0c0c44d087905560ae80fd08da10140d2839702aa065411d834b045e05ce1c584e108a1055623680fd030205cc236815502ba0fc20aac26308f20bb40d0815b03e6055223cc46d07a107ce061834d076e13840f9446d82c203f41e9446985b213aa0e6c1a50399115e16984a8872f11141f8418182ba1012038c17b00e2060213cc40f08160d9413c839685db0684176428b86ca069425f828b072d01c6043807088a30c0410a406b829201ac28a8214860b04ec27b42ed85da0c141a5836f087707bc11f415d8276057215ac13b0876056414c80b3056910ee09d845081fb03f41f14387833208ea07ec0fd07b50b3613c824882ff0b7c236847881fb05fc069835f028203f40458013059905fe0bf8347087608ea0bfc38707f205fa115c22b04750fe600a804908ad05fe21d81f902fe0e1a1dec279077905fe024817e840f07ac173820680c713c41fc402f86c201240318061005e119a21dc3e308760f6a22ec2d70a0110f627d8156877b0b5c1de8244870f0e1c13c83d8887710ec13c825907b110ee12c838784920f62145c28b03990d461b8838685db0c1c1c542a5861e0e2a06ac2a501a9087e1a882ed09a107fe10f81fe8067034c01984d102dd08f60f8823c8837096411d43fb81a605a21e3c0a5013200aa1e1c2e308750f0612c81aa859b047c21c4035806a0cb206ac0d50599070e0e1847e8067003c069816902de0d3c019805e85db0b7c24b420d85da08321a7c0d307821342193c2df053a125c268835486270af40f7c1ef04290afe0f78313057d07b60f68004864b0504244431986020f0a179c1490009095e1168256856f0adc0f3824081cb11b424f4009817e0394004824085df0654242425784ae10da159c257090d0a9e0c48388838f1294159408582d602140b44199846200120bac361094105ce0d2844482bb063c0aa4105817e0412092c0bd02b5043609c81a502b903f604581b90055007e06684b8800303bc000801f032203f41e38179004601a408c84ba8213040c07f82f501660aca07ec0fd02e600cc084810d010e0492086c19100f103f60778001003e06440a38023003a08540d4843d054e0c641bc80870376071c086811301fa0bca0b9c0ef0002007c0c88147016e12ec2348023042a0a9c18c810d010e00aa09ac03d02a103d622e8158803f0644036837b076a11f2005c01f014206a40054025869a129a005c01f0146027c04b84610142137c09a83fb01ea01bc0ba841b03ba0eb420c83bf080a01ec2738491082e0bd40b981ef001600920bac377094d04fe198821d065903d609f806b003e137c04b8461026a0fec051809f03ba0eb420c80f5080a066428784f881eb139c20b817303de07c407a4173847e12cc173834e827f007c03684df012e) (ReplayFast.packedGroup 6 0xdea01bc13105d2047401b406384be088c17381eb040e018c12b8209042a07ec1848080820b04140024185839204e40e2800a815706a405583c480bb0a3c138805c814b02940744047808e08ea00cc019079d05d619383ce823304641e7412982520f3a035c06b079d05560aa83ce817b02f41e74115822a0f3a0b4c1bb079d000e00183ce803f007c1e7416787860f3a0b2c24d079d056e14583ce825f092c1e74105820a0f3a096c2bf079d000600083ce824b04941e7400980120f3a095c311079d042608483ce8247124c1e7411b82460f3a087c11b079d03e607c810e803b00741e740f181e20f3a010c021079d040e08183ce8047008c1e7410182020f3a093c303079d045e18783ce817f02fc1e740b7816e0f3a083c127079d03fe0ce83ce81df06441e740ed83160f3a070c0ed079d037e07f83ce81bb066c22984fb02b5036e1cf81dc81b30b6c184821a81af0e9413f81ca81970b040fa40c386e2030c1f583ab07f9030e1d5838505ea0c3c1e780c3031e0f92061c0b502da0adc16c825f07d1030618583ce81730ed41aa40b185460c6c1ae81f70595029e06083ce814b120406b4099866a0e5a044c12b079d021e0c283ce810b00f426c4035806a08a201dc0bb007501c6166840a80cf08fc120822d04c9009e0c1802680cb09b4044828480c7097c17240618542051c1aa404387560f24021405f84c2060202ec36706d20eea02dc3af065d0166171833080a30b9c0f58263086e082422c822f041e0852026c3a50871012611682550475011e0f6824080870e1422f831880770a842394037875e0d7c0f14031810a01ba017c1e703fd00a60538278804b11dc207400f87b20d840248471001e00140a284a3025a00bc069825d03f20092007c1410092003c02f836108ce065c0144025805e096c02482350076094c0438197050d006e07e82ee8033003c2614011802200dc00c801b01be00c41a3805d0475006e00c8011006e017402180d9001a08e4288401180a20184231801901ca0fe4008805b018e02fc02c804708c200ac0748165093a009400d8431085a100423b804c803711741ff8427085611dc00d4061803202b42408461036203ba02dc0630009004607283f903f6018c23183c704c60044032800508c21202028c2eb00c2018c0288067000a039400c80b7017602e401284030866016c208406780a2018c07281f908aa018400c8067000a02dc05d8401085a11dc236842e80cf019c1de80e480a303940fc845500c200640618059004a019c028840b077a1042028c0e50032031c01280bf00a210cc201805b813201c4097805b047502661d68117086901c600c80dd038501460728019018e02fc0fc845500a20ef4216840108ee11b419240678152098403340618032018c0388005018e0182038c01901760182031c04300b1018607281f908aa109400c80dd084e00942158061068e016411d816700b609840ed81e3003611dc1b284b107ed018600c80db0a21016623283c700bd00de00c80d900260e7c0b44019806e006409881c280830ba420640378132016200cc019006e033c020404d875a10ba020c3c7014a02c4030403782820754070800f00260e7c23f834502d2010c023802b00e2001200dc01b075a10a200dc3bd075d006600c805b034e134a00cc1d908f605040e9817503b2039402d8051020e0104021804700ba038407580cf01960e8401583b9075a0ca401b80050032006c0268063043e109c215847707fd087e28483bd0865018e03184308083074c235846500b6017c176800f0081041e0ec82e901c6041c07582d5019e05fe009804180560104002404d864a11742144033889a05fc1898033043e113c0fb8013022601320f6c23103d9048611381a881a3048417180d101c50e560c1839487670dc407e83fc831306241d8c3ad09090e861d780a903c50db6098836d075e07721b6c3af06d909ee1d8827a81cb034c23c408b85c2034c072821f0116047a15cc361073e0e84264420b85d6088c105417f8066010c0bf421b8572086c19541df835205ea0a9c27d039503de06284fd03d101fe09883f0804f04ec0ee81df08c2009c03f837902f2116c0a980f686db0e7c055836c865f07740ef809b08c102f605e80d305c6111a08cc119065d0d7e04d80ab005506ee1bb81ba8253061409481dd015606a2189c2e106bd0a1e1368286853f0a7c18942e5845e10da0e5c35705c9056e0cd815a822b0e9408a811903960a04266435f81a610f21a5c0c506bd0b7616e829d09190a2617a8384841f083c1a5402980520eca125c2e9049503f61d680fc84cb0a241324229851208a2143c289050d0a161448284852f0a5c1ed4295852a0f6a149c29307b5029e05383da815702ac1ed409b81360f6a054c0a907b50a4614883da84ab09541ed425b84b60f6a113c22707b5088e11183da85030a041ed427d84fa0f6a13fc27f07b5088611083da874b0e941ed43af875e0f6a130c26107b50eae1d583da87530ea41ed40a381460f6a12fc25f07b503f61d183ab01f911b60c483ad08d911f60a0844e81fb03f41e583db012a0f5202cc3c7019e0164232447b85d6138a23cc2e10a2111ce1738472846f0b9c11b40a5814a09e21f8c18307e111b609883f086a70a84002423783d6133c11b823e813302642304307860e))) (q (q (ReplayFast.packedGroup 6 0x47c08881e50509017614d82d305620e140f3830d06020172052c48f0149025601083dd012a0f74064802107a204540a381ed0892068c19e811905a60b12095c3b7040a08fa077c29b02160ac405981e7090503260648147022a0732065c2b30195039e1f38001080903261ee8021060a02561e884e707c10086010811502b5017624d821480430f540108095008500861f083d5008600841ee403f80ba0bc401f80b3055607cc1eb82c501cd00fe01f815080430f2c07782f705f600840e7826f019104a602e82f1040200fc157815081df0f2c2818020813b1204006402181de027401083b482330634112409d813a0512089c299053606341aa409d813a04aa021c1170085037e0e4820301be0882021c043025207240a98119085e070c0894119839205dc089c1d3022604620bbc1c904ee072c23081e3052206aa039c08900e504a60a9804307ba048c0e4802702520bf408580b507a1054e0d680428233072425e4113837a0d7a047c0a3030e0782039c0a301fe078202fc0d7040d010e08b83d5008601641ea8001060a0f4202cc08f00ad010e1e583dd00be010c1e8805900e6139c20c81f5022501661ee8073020e05ac08c8059043a049c0a9416b85a611d2021c04307a2059e0b883dc808709841ee81f500e6035c0b381bf038200ac113804282cf01cc28981d480b3066c02c412b81de05f410f802a8233066c0b34043823204ac02182928187030c1f6411381ae044a0a2c17d043e08c403e413f81ae06fc0fd411b83220b0410b813f02ed033e00881a7010e046c018835e805304c4130802881370724027822108c2072c06b8202809f06cc0e4801102ca026c1af80cf08ca05ac0dd81450406070c0274129811204a20a0c14103fd048e09882e30392048a103c1ad03b101fe0c8807e80cb035c0e981d502d20192011c02300f901a622880690055048e0cd8331027e089c0bb410f84ee081a06dc123012e028408780da846b0284015417d81ae07040be421f81ae06fc10f417d81de01a40be420d841a068c23e4231803a00aa0dac40905ae0b0a0bbc18d036a060c11140df8396118203dc13b02e5008601080bf020e037c0bb807a844b066c0ea4223833606440ea4221836607240f1421f81c205ea0dcc01107be0fb2018c141019e00c40dc41978346069c0b6c2cf0831024e1f08197012605b41e8421b834606941fd840482db045c0b6842706e200041e580fd039a11140d181a5082e050400783bd089d05b60b68116839b06541c4416d81fa056c05a837100020f2c166838505ea0c6422f825902da0b642124093822e065c04983cb02e700041e8409384c605cc04982cd039a003c1e9417386e2117c0ca8172840b08c41f741ed888a045a0cbc15d07c100a61d080290351044e0b281968027044c0f680a5002606d60db81b50055054e0c181530429074617180d301c506be1cf81af03a2089c0f68330840705940d981d88307062c0c1821483cb080c1028494813f04c404f81e4842f0b0411242118262093a03cc01d00f1083e00e807c832f065c0ea4207862e074a0ffc197089d047e08f84da83f706f40ea41f5862e115c0cd407980f20f3203dc07b079901de03b83cc812f025c1e6401d803a0f32010c0210799028605083cc813b02741e6409f813e0f320cac1950799061e0c383cc834306841e6419f833e0f32011c023079901b603683cc80d301a41e6407580ea0f320f6c38f0645076e1cc83e283b30e741f141d587360f8a0e9c34307c5072e14083e283930ea41f141bf837e0f8a0e0c1c107c506de0db83e2836b06d41f141c585060f8a0d6c1ad07c506ce0d983e2837b0c841f1419b863a0f8a0cbc1bd07c506461d383e2831b0d5c1f1418b86ea0f8a0c1c37307c505a61ac83e282cb0d6c1f1414786d60f8a099c1d3030500de008803681b30a7406c40ab826602aa001c147000501560838164809b045c2114001809a0f841d98000809b0254000804d00a9010e13e83e280030f7400081c9012a010c1f0414b8422083a08ac3a307c503be07783cc820b06341e640d786ee0f8a00cc10705c60062039c3a507c501360318049009a0f641eb824708ba0cfc225818a809b018c02481f7007a013421d83e306a212fc13481c480d70f6422e83d6809b012402682d70a020f62026c06307ad000604a8001029e01340cd400189da0ce4245837f05f601cc0a8803d04ea099c1bf8151007a0f3417a84e7020e0004077806b020901ce0a58054809b13b42738073029a072c1b18335066e0d941b483e301ae0e0c13a821705620b641698197022a0e94026819102c205a420a40d7855a0b1406b824707b1072e276838106fe0bec155826b04e90716124804907b1070e13f83e283770d34255418f807a006e00d83cc806b00d4195407d80fa0f32088c31f02220b2a0c1c39f03a2089c199405b8306016a09bc415026e0ae208bc1c306de0eac153804380860eac26a818f09e6097c17a8117037610842038469083906ee021826101860eac02b808f0375063e1d5818e83870eac18c84f2809b088c026415382a60f8a07fc0ff079906ee17783cc8363068c127419d845e098411d419b807a0f32051c0a30799065e169831c83230b441698227063a0cc2055c2eb0449016e1d780ab00b5062e06081e8823b07241ca40818442) (ReplayFast.packedGroup 6 0x5040064001801a00041b8808a80030f2c004800d000208340728422803f007c033400d801a00d408a8038806b003402183ed00120004211812300860fb400480010846003402a818d00de06440cd82e3010e060c01a81db058e00fc0e281f680ab07f403f83ed0002108c01f818b00b900360068117001a01541e5801901660184041840480c302cc1668441003201bc1b8840b07e601ec0c4840680ab01cc006404386fa07cc004402987c200340148097033a098403782e3012a018c10a80750162007c056838680530034012c2cd07820f62006c009001a0f2c0008413004a108a006c00d005210640048251008500a6014800c808704c403782e30056038c07580d1019a05fa014c009005213c4248818505ea112c036402584a2025a006c0090086106409c83ed004a12bc00683af011d0036171806f012a0b34217822d06ba12b427783f300c205240068066804b0024021841902720fb4257806f05c601dc0128055075e0024047c131032e023a02ac01f045e01bc166842f06ba015405c40438012025c0598043088204d41f3409789220bd4036400386a6000a04ac14b0005018e0318002806700cc00140938682000a048c2bb0005022e045800280a3014400140818102000a01bc037000502360538002810f03640014085825a000a030c061000500ee01d800280ff0b7400140798766000a03bc29f0005010611b8002800f001c02040758412000a039c307000501be14e800280db07a4001405b8456000a02ac33b0005014e02a8002809b04bc001404b847a000a023c1ef000500fe28b800280731354001402b892e000a013c2ff0005009615e8002804702ec0014021818e000a00fc1f100050076060800280370ba40014019818a000a00ac1eb0005002e2218002801300242078003053a0b6c24b80c5027a055a004c3d10016000c1a58015001207da00ac003031a0a7416d819b058d002e1e880f700050026001829d0276035c1f940078552000e00380210126000c2788008800f002c003801b0845002e005846d00060084004800f89e20f82005c00b003600240108003001e13c41f6400f800600f402980088017006c00580070846049420740078006021c00440038006002c010801d001e000c003801907ba005400f802505a6008a012c3dd001200041e58129007d008e1068020803f000c1ea401d86fa064c04980fd062900660f9801580160a941e8400f8006009c003c0210126108a001c00707ba0a6c00580ff05a60224001800f012e028401581a901c205e403a81088007022407f8213024e0de407880030202040c05f801d000a05240ef4007802a0b8400580ff0112034c06d83f503a20b8c1088007016e0d3c1cf81d7000a05bc01c8078802b002c092838a801f008c03b806d0429000e1bc80028013003c0048261004a060401083d1021a0f4a007c00904c2002c083800f05d600540ba84e9013a082a007c009001e090c005826103ee007c171801901aa0e1a00fc3dd0a120f5a004c0090016016c00f825f008d009602683d48013013400480730042009407381a502c50096203816108250026010804d004a002c083805b01a601bc00580bd05c60f2c083804b04aa034c01083650016101c00f800880e7002c076406f83ee0b7c18b81b10a19012e00083d480130024002804b048a086c265405b82d60f72026c025009a0ebc0058021020e02a40f181a304c20d942658294809b013402d83d0809b009402683ca80af01cc07f80a3041e06a2026c00b009a033c1e9404d80420ebc00584dd00e6028c0d184b704ee048414b40258042024c026811700160494207802502c21062012c00b019d006e0aa800b87ba01bc00d800b0042024c02d804c8037006c012808d07b9009600d80250122015a012c00b0042009406e83ed0a0a0b3420d842e804b0084049800b02ba108a00dc01b0016009408e83be804b002c0108093084600841ee82cd083e0684256822d025610740f382d9004a0d7415a402587ba03bc07a846e801700841ee807f0016045c012400b80360254005807f018602141ee4095803601fc0108093009a004409881170742068c0b6407f801601fc043c4f1004101fe010809307aa06241f0400b87ba002c037c2fd004f1244010400b801600840498407012a103a005c00b0037008423b83dc8017009c010809302ce006c072800a80370084049801b0845009e1ee8021012602d401381670016050c1f0402780420f740498423021603f417a81950719002e20c819f001500860138021011206440d6808703b901a604b823480bb066c0c68223036e118408d83d6808706140a64027808600840c881ad004d010e02e802100860f7404f8069081e0234032406989ce0fb40428065826206440d680d7030e01fc0f0834900de02840bd806500d203cc07c409f8312008204ac19f0761020e0c7815080ff064406b81ad030e04fc0f081d9010608d202ec02100fe008402183dd00ba064404f840f011a025204fc011032202540b8808d083102560c3809e80bb11b4010c3d507ba0254010815d01560f7404a805d0a0a0f5c16c80d70276044c0e3408d85fa140a02ec04307ba0324010805d011a02ae17e83e0811b140c1f0405d828e0454046828900b9023608a814705d606340cd811903b602ac046802b0196)) (q (ReplayFast.packedGroup 4 0xb5c00d81310102060c00a8405001a102c0af82490586068c087400d8392070c0b4805e8017002c003801b002207cc0008009080a057c12483910369002e0058007075e045c009842f003604c40064011875e002401b801106d9004e0038048802300040d78027026500361b2838109220be410c82f5065a0c5c1c9826904f5002e0008007075e0074044800b0152006c0468011065a00340f1400b8002004c00380090016007c212400b8002002c0038017003f0b5c1d7804d005e014a00bc3af00120fa401e8053087e053c11381368017001c0054013800e0124205400f804601da006c0910025002e1d78056800f06240038011001d001e003800f02ca002c00681b9032209cc258838306c60bd4101809304ee0a32007c00b03e60004004840f08120264258400b8016001c032400b800e064400e800900360234029800b010a08a2006c40f07ca0644119827700bd001e0c4800f000e00440064007831207cc207807107820d9425880070002061c0988009003e0ed402d80290142005c0ef80af01d100a600081870262134c03e80a5005a06a200ac04f01bd00360d38187006201a4269400980760054020823f00420662000c0790012035c0c6819b05c601bc163800100a200ac16481f705e60fca004c001005200cc02880018002) (ReplayFast.packedGroup 2 0x1c00082610006008c01083868007006c0038001033a09840488077008e1162000c009000e0004028801b00d60004003805103f205a411682590096011422f8003001e0012004c025000f0f2c0038009003201ec0ac8059020900261e58173000f0f5407d800b000e026c0f98001000e002c0e480090812))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469048 : (runProg 5 (evenMask 217) (s2469048,get4 s2469048 0) p2469048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h106 h110 h120 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469048 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),Z4009,(R u65 Z22 65)⟩,⟨(R u71 Z739 71),Z2418,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1124,(R u120 Z2781 120),Z1124,Z1124⟩,⟨(R u93 Z1498 93),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u93 Z1498 93),(R u93 Z1498 93)⟩⟩,⟨⟨Z290,(R u120 Z2051 120),Z4073,Z290⟩,⟨Z798,(R u121 Z2523 121),Z798,Z798⟩,⟨(R u120 Z1217 120),(R u120 Z2841 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1545,Z3262,Z1545,Z1545⟩⟩,⟨⟨Z520,(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z520,Z520⟩,⟨(R u84 Z903 84),Z2594,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u93 Z1595 93),Z3746,(R u93 Z1595 93),(R u93 Z1595 93)⟩⟩,⟨⟨(R (R Z595 u74 74) u92 92),(R u106 Z2262 106),(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u120 Z2679 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R u121 Z3041 121),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155)⟩,⟨Z1656,(R u3 Z3935 3),Z1656,Z1656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1868,Z4022,(R u65 Z65 65)⟩,⟨(R u71 Z746 71),Z2435,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z1163 71),(R u120 Z2791 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u93 Z1530 93),(R (R Z3207 u110 110) u122 122),(R u93 Z1530 93),(R u93 Z1530 93)⟩⟩,⟨⟨(R u71 Z321 71),(R Z2059 u103 103),Z4112,(R u71 Z321 71)⟩,⟨Z803,Z2541,Z803,Z803⟩,⟨Z1222,(R u120 Z2902 120),Z1222,Z1222⟩,⟨(R u93 Z1581 93),Z3300,(R u93 Z1581 93),(R u93 Z1581 93)⟩⟩,⟨⟨Z529,(R (R (R (R (R Z2195 u11 11) u35 35) u44 44) u59 59) u171 171),Z529,Z529⟩,⟨(R u84 Z944 84),Z2642,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u121 Z2938 121),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z1606,Z3868,Z1606,Z1606⟩⟩,⟨⟨(R u93 Z628 93),(R u37 Z2278 37),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u84 Z1021 84) u92 92),(R u120 (R u84 Z2686 84) 120),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z1388 u92 92),(R u57 Z3111 57),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z1750,Z3948,Z1750,Z1750⟩⟩⟩,⟨⟨⟨Z182,(R u101 Z1892 101),Z4033,Z182⟩,⟨Z771,Z2468,Z771,Z771⟩,⟨(R u71 Z1172 71),(R u120 Z2795 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u93 Z1534 93),Z3231,(R u93 Z1534 93),(R u93 Z1534 93)⟩⟩,⟨⟨(R u71 Z367 71),(R u121 (R u106 Z2100 106) 121),Z4146,(R u71 Z367 71)⟩,⟨Z859,(R (R Z2562 u58 58) u178 178),Z859,Z859⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u120 Z2910 120),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1585,Z3324,Z1585,Z1585⟩⟩,⟨⟨Z546,Z2221,Z546,Z546⟩,⟨(R u84 Z950 84),Z2647,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u121 Z2943 121),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1634,(R u3 Z3903 3),Z1634,Z1634⟩⟩,⟨⟨(R Z647 u69 69),Z2343,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u93 Z1058 93),(R u101 Z2742 101),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1392 u92 92),(R u121 (R u93 Z3138 93) 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u106 Z1758 106),Z3962,(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩⟩,⟨⟨⟨Z284,(R u37 Z1913 37),Z4048,Z284⟩,⟨Z790,Z2488,Z790,Z790⟩,⟨(R u84 Z1209 84),(R (R (R Z2829 u23 23) u39 39) u56 56),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1538,Z3258,Z1538,Z1538⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R u106 Z2164 106) u110 110) u122 122),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z892 84),(R Z2588 u122 122),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u57 Z1239 57),(R u57 Z2925 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u93 Z1590 93),Z3663,(R u93 Z1590 93),(R u93 Z1590 93)⟩⟩,⟨⟨Z577,(R u106 Z2253 106),Z577,Z577⟩,⟨(R u84 Z999 84),(R u60 Z2661 60),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1339 u74 74) u122 122),(R u121 Z3037 121),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z1647,(R u3 Z3923 3),Z1647,Z1647⟩⟩,⟨⟨(R Z702 u110 110),Z2388,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1076,Z2762,Z1076,Z1076⟩,⟨(R u93 Z1494 93),(R u121 (R u93 Z3149 93) 121),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3972,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1845,Z4016,(R u65 Z31 65)⟩,⟨(R u71 Z740 71),Z2420,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1126,(R u120 Z2783 120),Z1126,Z1126⟩,⟨(R u93 Z1527 93),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u93 Z1527 93),(R u93 Z1527 93)⟩⟩,⟨⟨Z293,(R u120 Z2054 120),Z4077,Z293⟩,⟨Z800,(R u121 Z2525 121),Z800,Z800⟩,⟨(R u84 Z1219 84),(R Z2858 u103 103),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1553,(R u120 Z3292 120),Z1553,Z1553⟩⟩,⟨⟨Z522,Z2170,Z522,Z522⟩,⟨(R u84 Z904 84),(R (R (R Z2615 u35 35) u59 59) u179 179),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z1276 121),(R u121 Z2935 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1597,Z3754,Z1597,Z1597⟩⟩,⟨⟨(R (R Z596 u74 74) u92 92),(R u106 Z2264 106),(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,⟨(R (R u84 Z1018 84) u92 92),(R u120 (R u84 Z2680 84) 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155),Z3105,(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155)⟩,⟨(R Z1657 u92 92),(R u3 Z3937 3),(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1870,Z4026,(R u65 Z68 65)⟩,⟨(R u71 Z748 71),Z2439,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z1167 71),(R u120 Z2792 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u93 Z1531 93),(R (R Z3209 u110 110) u122 122),(R u93 Z1531 93),(R u93 Z1531 93)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2064,Z4113,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z804,Z2548,Z804,Z804⟩,⟨(R u120 Z1223 120),(R u120 Z2906 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u93 Z1582 93),(R u120 Z3304 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩⟩,⟨⟨Z535,Z2218,Z535,Z535⟩,⟨(R u84 Z945 84),Z2643,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1296,(R u121 Z2940 121),Z1296,Z1296⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u3 Z3895 3),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u93 Z631 93),(R u37 Z2281 37),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u84 Z1022 84) u92 92),(R u120 (R u84 Z2692 84) 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z1389 u92 92),(R u121 Z3132 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u106 Z1752 106),Z3954,(R u106 Z1752 106),(R u106 Z1752 106)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R u101 Z1901 101),Z4035,(R u84 Z184 84)⟩,⟨Z774,(R Z2482 u110 110),Z774,Z774⟩,⟨(R u71 Z1175 71),Z2798,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u93 Z1535 93),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u93 Z1535 93),(R u93 Z1535 93)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z2102 121),Z4157,(R u71 Z368 71)⟩,⟨Z864,(R (R Z2563 u58 58) u178 178),Z864,Z864⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u120 Z2911 120),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1586,Z3415,Z1586,Z1586⟩⟩,⟨⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z2222,(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z952 84),(R u60 Z2649 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u121 Z2944 121),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z1636,(R u3 Z3905 3),Z1636,Z1636⟩⟩,⟨⟨Z652,Z2345,Z652,Z652⟩,⟨(R u93 Z1060 93),Z2748,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u93 Z1487 93),(R u121 Z3142 121),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z1761 u97 97),Z3963,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩⟩,⟨⟨⟨Z285,(R u101 Z1932 101),Z4049,Z285⟩,⟨Z794,(R u57 Z2490 57),Z794,Z794⟩,⟨Z1210,(R u120 Z2833 120),Z1210,Z1210⟩,⟨Z1539,Z3259,Z1539,Z1539⟩⟩,⟨⟨(R Z436 u74 74),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u84 Z894 84),(R Z2589 u122 122),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R u57 Z2926 57),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u93 Z1591 93),Z3665,(R u93 Z1591 93),(R u93 Z1591 93)⟩⟩,⟨⟨Z579,Z2256,Z579,Z579⟩,⟨(R u84 Z1000 84),(R u120 Z2674 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R u121 Z3038 121),(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩,⟨(R Z1653 u92 92),(R u3 Z3925 3),(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R (R Z2404 u15 15) u39 39),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨Z1103,Z2770,Z1103,Z1103⟩,⟨(R u93 Z1495 93),(R u121 (R u93 Z3150 93) 121),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z4000,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1849,Z4017,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u71 Z742 71),(R Z2430 u103 103),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1128,Z2784,Z1128,Z1128⟩,⟨(R u93 Z1528 93),(R (R Z3205 u110 110) u122 122),(R u93 Z1528 93),(R u93 Z1528 93)⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z2056 120),Z4106,(R Z296 u69 69)⟩,⟨Z801,(R u121 Z2529 121),Z801,Z801⟩,⟨(R u84 Z1220 84),(R u120 Z2890 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1560,(R u120 Z3298 120),Z1560,Z1560⟩⟩,⟨⟨Z523,(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171),Z523,Z523⟩,⟨(R u84 Z905 84),(R (R (R (R Z2618 u19 19) u35 35) u59 59) u179 179),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 Z1277 121),(R u121 Z2936 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1598,Z3820,Z1598,Z1598⟩⟩,⟨⟨(R Z597 u92 92),(R Z2274 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u84 Z1019 84),(R u84 Z2683 84),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1384,(R u57 Z3106 57),Z1384,Z1384⟩,⟨(R Z1658 u92 92),Z3942,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z4028,(R u65 Z71 65)⟩,⟨(R u71 Z751 71),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z1169 71),(R u120 Z2793 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u93 Z1532 93),(R (R Z3210 u110 110) u122 122),(R u93 Z1532 93),(R u93 Z1532 93)⟩⟩,⟨⟨(R u71 Z361 71),(R u121 (R u106 Z2093 106) 121),Z4141,(R u71 Z361 71)⟩,⟨(R u65 Z840 65),Z2554,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u120 Z1224 120),(R u120 Z2907 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u93 Z1583 93),(R u120 Z3305 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩⟩,⟨⟨Z538,Z2219,Z538,Z538⟩,⟨(R u84 Z947 84),Z2644,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z2941 121),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u3 Z3897 3),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u93 Z635 93),(R u101 Z2317 101),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1051 93),(R u37 Z2703 37),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1390 u92 92),(R u121 Z3136 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z1753 106),Z3958,(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4038,(R u84 Z187 84)⟩,⟨Z777,(R Z2484 u110 110),Z777,Z777⟩,⟨Z1182,Z2799,Z1182,Z1182⟩,⟨(R u93 Z1536 93),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u93 Z1536 93),(R u93 Z1536 93)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z2106 121),Z4167,(R u71 Z370 71)⟩,⟨Z882,(R (R Z2565 u58 58) u178 178),Z882,Z882⟩,⟨(R u120 Z1228 120),(R u57 Z2923 57),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1588,Z3551,Z1588,Z1588⟩⟩,⟨⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),(R u106 Z2250 106),(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨Z958,Z2650,Z958,Z958⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R u121 Z2945 121) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,⟨Z1641,(R u3 Z3909 3),Z1641,Z1641⟩⟩,⟨⟨Z680,(R Z2351 u42 42),Z680,Z680⟩,⟨(R u93 Z1067 93),Z2753,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u93 Z1489 93),(R u121 Z3143 121),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z1799,Z3965,Z1799,Z1799⟩⟩⟩,⟨⟨⟨Z287,(R u101 Z1934 101),Z4067,Z287⟩,⟨Z795,(R u121 Z2516 121),Z795,Z795⟩,⟨(R u84 Z1213 84),(R u120 Z2837 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1540,Z3260,Z1540,Z1540⟩⟩,⟨⟨Z452,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z452,Z452⟩,⟨(R u84 Z901 84),(R Z2591 u122 122),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 Z1270 121),(R u57 Z2927 57),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u93 Z1592 93),Z3666,(R u93 Z1592 93),(R u93 Z1592 93)⟩⟩,⟨⟨Z581,Z2258,Z581,Z581⟩,⟨(R u84 Z1009 84),Z2676,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),(R u121 Z3039 121),(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155)⟩,⟨(R Z1654 u92 92),(R u3 Z3927 3),(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),Z2411,(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨Z1121,Z2771,Z1121,Z1121⟩,⟨(R u93 Z1496 93),Z3158,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z1818,Z4002,Z1818,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z1865,Z4019,(R u65 Z64 65)⟩,⟨(R u71 Z745 71),(R Z2432 u103 103),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z1158 71),(R u120 Z2790 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u93 Z1529 93),(R Z3206 u122 122),(R u93 Z1529 93),(R u93 Z1529 93)⟩⟩,⟨⟨(R u71 Z320 71),(R u120 Z2057 120),Z4108,(R u71 Z320 71)⟩,⟨Z802,(R u121 Z2532 121),Z802,Z802⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u120 Z2896 120),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u93 Z1580 93),(R u120 Z3299 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩⟩,⟨⟨Z525,(R (R (R (R (R Z2194 u11 11) u35 35) u44 44) u59 59) u171 171),Z525,Z525⟩,⟨(R u84 Z906 84),Z2641,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R u121 Z2937 121),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z1604,Z3854,Z1604,Z1604⟩⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z2276,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u120 Z2685 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1386,(R u57 Z3110 57),Z1386,Z1386⟩,⟨Z1712,Z3943,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R u101 Z1891 101),Z4032,(R u84 Z181 84)⟩,⟨Z770,(R (R (R Z2458 u44 44) u64 64) u176 176),Z770,Z770⟩,⟨(R u71 Z1171 71),(R u120 Z2794 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u93 Z1533 93),Z3211,(R u93 Z1533 93),(R u93 Z1533 93)⟩⟩,⟨⟨(R u71 Z365 71),(R u121 (R u106 Z2096 106) 121),Z4145,(R u71 Z365 71)⟩,⟨(R u65 Z849 65),Z2560,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u84 Z1225 84),(R u120 Z2909 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1584,(R u120 Z3310 120),Z1584,Z1584⟩⟩,⟨⟨(R Z541 u67 67),Z2220,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u84 Z948 84),Z2645,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 Z2942 121),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u3 Z3901 3),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u93 Z637 93),Z2332,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1054 93),(R u101 Z2736 101),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1391 u92 92),(R u121 Z3137 121),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u106 Z1755 106),Z3961,(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R u37 Z1910 37),Z4044,(R Z189 u67 67)⟩,⟨Z787,(R Z2485 u110 110),Z787,Z787⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),Z2806,(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨Z1537,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1537,Z1537⟩⟩,⟨⟨Z386,(R u106 Z2145 106),Z386,Z386⟩,⟨(R u84 Z891 84),(R (R Z2566 u58 58) u178 178),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1235,(R u57 Z2924 57),Z1235,Z1235⟩,⟨Z1589,Z3613,Z1589,Z1589⟩⟩,⟨⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),(R u106 Z2251 106),(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨(R Z969 u67 67),(R u60 Z2655 60),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),(R u121 Z3036 121),(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩,⟨Z1642,(R u3 Z3915 3),Z1642,Z1642⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),Z2382,(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨(R Z1072 u69 69),Z2758,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u93 Z1490 93),(R u121 (R u93 Z3144 93) 121),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3968,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨Z288,Z2011,Z4071,Z288⟩,⟨Z796,(R u121 Z2519 121),Z796,Z796⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u120 Z2839 120),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1542,Z3261,Z1542,Z1542⟩⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u42 42),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R (R (R Z462 u2 2) u9 9) u42 42),(R (R (R Z462 u2 2) u9 9) u42 42)⟩,⟨(R u84 Z902 84),(R Z2593 u122 122),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u121 Z1271 121),(R u57 Z2928 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u93 Z1594 93),Z3670,(R u93 Z1594 93),(R u93 Z1594 93)⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R u106 Z2260 106),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R u84 Z1012 84),(R u84 Z2677 84),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u121 Z3040 121),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩,⟨(R Z1655 u92 92),(R u3 Z3929 3),(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨(R u71 Z733 71),Z2414,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1123,(R u120 Z2780 120),Z1123,Z1123⟩,⟨(R u93 Z1497 93),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z1839 u35 35) u44 44) u164 164),Z4005,(R (R (R Z1839 u35 35) u44 44) u164 164),(R (R (R Z1839 u35 35) u44 44) u164 164)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2469048 ok2469048)
