import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2475703 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (lf 106113677893777) (lf 6778560517) (lf 7047274569)) (node (node (lf 112711552868493) (lf 117659019165736) (lf 112711552868493) (lf 112711552868493)) (lf 127005338443943) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 237589) (lf 15034081376) (lf 237589) (lf 237589)) (lf 1062944631225090188) (lf 9076798002144061472918) (lf 7986798647)) (node (lf 981871590655615122) (lf 3355738132) (lf 9371954918371161194702) (lf 3211535))) (node (node (node (lf 2483101701) (lf 13422878792) (lf 2483101701) (lf 2483101701)) (lf 11476967587) (lf 7896134315035445444742) (lf 132506789159081)) (node (node (lf 1433759) (lf 126455380754476) (lf 1433759) (lf 1433759)) (lf 468400752277372936) (lf 53331750395921) (lf 140203773485231)) (node (node (lf 10256777044239291965458) (lf 139652339056726) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 16040452263) (lf 999920078253867162) (lf 8389607516)) (node (lf 990879889489084556) (lf 1107986675685277846) (lf 15101272225) (lf 3211559))) (node (node (node (lf 1122439) (lf 109961363914776) (lf 1122439) (lf 1122439)) (lf 55528088969221) (lf 128106595147913) (lf 16040943787)) (node (node (lf 14026940557) (lf 13087801408) (lf 14026940557) (lf 14026940557)) (lf 8560118009301034107016) (lf 745555) (lf 974947)) (node (lf 13745439023113) (lf 132503030849705) (lf 8389369885) (lf 17114833137)) (node (lf 10671579287) (lf 1392794) (lf 55531981545509) (lf 3309887))) (node (node (node (lf 92919001325701) (lf 10469629980) (lf 92919001325701) (lf 92919001325701)) (lf 1368103) (lf 1794243) (lf 139104127639781)) (node (node (lf 10403111059) (lf 15302418532) (lf 10403111059) (lf 10403111059)) (lf 486415151055323172) (lf 47834326425623) (lf 2023603)) (node (lf 119309428007049) (lf 8855301943827497287824) (lf 53332690034775) (lf 3187075)) (node (lf 35736342700049) (lf 4362584096) (lf 4353927054535982596166) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 125907571875973) (lf 7047258153)) (node (node (lf 918820095555379332) (lf 16107503656) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875364007) (lf 8707854109071898083468) (lf 69826438324271)) (node (node (lf 83572884127876) (lf 15436734566) (lf 83572884127876) (lf 83572884127876)) (lf 4228259887) (lf 119311441666201) (lf 17114783927)) (node (lf 3394345040695296950284) (lf 34638307680279) (lf 53332690051153) (lf 3326223))) (node (node (node (lf 4630814725) (lf 15033491552) (lf 4630814725) (lf 4630814725)) (lf 8338730055520019054755) (lf 44535120453701) (lf 1080992019110232232)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 128104447402149) (lf 132505178579145) (lf 9372026984762365821102)) (node (node (lf 100615985504407) (lf 138553498501216) (lf 100615985504407) (lf 100615985504407)) (lf 35737416622125) (lf 53332555816989) (lf 139104597410012)) (node (lf 2214846487) (lf 106115288719529) (lf 7181475939) (lf 3326247))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (lf 88255274378863047984037892) (lf 8560226109437932765320) (lf 68726792478821)) (node (node (lf 11879587985) (lf 117660629778496) (lf 11879587985) (lf 11879587985)) (lf 96218878664867) (lf 14698602707) (lf 1007699)) (node (lf 17593863929864) (lf 132503030833321) (lf 123709890977949) (lf 17114734785)) (node (lf 1318945) (lf 35738356211743) (lf 468429893160960036) (lf 3342661))) (node (node (node (lf 110511187435657) (lf 125354795368476) (lf 110511187435657) (lf 110511187435657)) (lf 56628003282983) (lf 1679437) (lf 132507057823949)) (node (node (lf 1677893651) (lf 17047249022) (lf 1677893651) (lf 1677893651)) (lf 97318390292621) (lf 531472590289027094) (lf 1108019663920054450)) (node (lf 7969822186296669536392) (lf 417827) (lf 69825498701855) (lf 3260675)) (node (lf 87045020344130017658339344) (lf 12953460897) (lf 4353927053985891008550) (lf 3244381)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 8265006124671624741008) (lf 1026930679425286276) (lf 128108608659657)) (node (node (lf 385055) (lf 105564659515436) (lf 385055) (lf 385055)) (lf 8486322024707295297670) (lf 778319) (lf 132507192090855)) (node (node (lf 30238650343447) (lf 16913129596) (lf 30238650343447) (lf 30238650343447)) (lf 4228243495) (lf 1794139) (lf 8523849851)) (node (lf 86322065875085) (lf 531458844581576726) (lf 53332622835744) (lf 3326231))) (node (node (node (lf 13221568645) (lf 16912539772) (lf 13221568645) (lf 13221568645)) (lf 55528088969251) (lf 468418346611163204) (lf 7315742763)) (node (node (lf 2214731785) (lf 13893025846) (lf 2214731785) (lf 2214731785)) (lf 128105521160359) (lf 132505178579089) (lf 16175194321)) (node (node (lf 118208171532435) (lf 138553766936676) (lf 118208171532435) (lf 118208171532435)) (lf 35737416605713) (lf 6510321741) (lf 69827243532351)) (node (lf 6375596059) (lf 105565532897448) (lf 13060772241828668530722) (lf 3178801))) (node (node (node (lf 40134926016521) (lf 138548666662936) (lf 40134926016521) (lf 40134926016521)) (lf 95119098552453) (lf 876635) (lf 68726792429613)) (node (node (lf 1204243) (lf 16107700288) (lf 1204243) (lf 1204243)) (lf 15772000427) (lf 6241804309) (lf 679987)) (node (lf 88520954929289) (lf 106114751733905) (lf 139103322218653) (lf 16980385985)) (node (lf 53328528793625) (lf 69823216672815) (lf 9003074085041039229092) (lf 3293511))) (node (node (node (lf 7379382255801213173892) (lf 139648446742556) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 56628540203047) (lf 6241755205) (lf 132507057627309)) (node (node (lf 15944596496389) (lf 125357748158536) (lf 15944596496389) (lf 15944596496389)) (lf 130303739125901) (lf 122610110881991) (lf 1040503)) (node (lf 1270064574955216914) (lf 1499315) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 106113677910173) (lf 1728707) (lf 8781695141208057757862) (lf 3244383)))) (node (node (node (node (lf 873787397950718084) (lf 11543830572) (lf 873787397950718084) (lf 873787397950718084)) (lf 2886000675) (lf 1468220762757857351) (lf 128108608430249)) (node (node (lf 1433745) (lf 13892943916) (lf 1433745) (lf 1433745)) (lf 26940786647049) (lf 1827023) (lf 132507192058031)) (node (node (lf 47832447049751) (lf 125358687682646) (lf 47832447049751) (lf 47832447049751)) (lf 11879702695) (lf 14832853203) (lf 8523833435)) (node (lf 121506840682637) (lf 100617327796375) (lf 15101321425) (lf 3277089))) (node (node (node (lf 11074183301) (lf 94568200896536) (lf 11074183301) (lf 11074183301)) (lf 24741763391493) (lf 114912455614661) (lf 4501501009324950700074)) (node (node (lf 5436088337) (lf 126456051843126) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034123428) (lf 132506252353681) (lf 16175177905)) (node (node (lf 7895918115861830975622) (lf 139653412798566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97318524526761) (lf 53332555702301) (lf 572024230804963390)) (node (lf 3468267126628559306774) (lf 12013887643) (lf 15772475619) (lf 3326257))) (node (node (node (lf 9740205152083120300036) (lf 100066027552796) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 774711505958748292) (lf 1794253) (lf 13429788191944845393964)) (node (node (lf 3422740499) (lf 1597519) (lf 3422740499) (lf 3422740499)) (lf 1053937981860438178) (lf 6174687252) (lf 2007251)) (node (lf 119307280507017) (lf 7084346957107568115856) (lf 1135030266232520860) (lf 139654889996480)) (node (lf 53328528777241) (lf 11732696719070564040734) (lf 9003074085041038983332) (lf 3244363))) (node (node (node (lf 86321394720901) (lf 13087604776) (lf 86321394720901) (lf 86321394720901)) (lf 96218610196643) (lf 14027432133) (lf 139104127393965)) (node (node (lf 1677893637) (lf 139651399532616) (lf 1677893637) (lf 1677893637)) (lf 792728653582860428) (lf 9076798002144061571270) (lf 8523800679)) (node (lf 120407060603027) (lf 1466515) (lf 123710025162911) (lf 3326217)) (node (lf 123708011454623) (lf 6778593349) (lf 1908841) (lf 3342687))))) (node (node (node (node (node (lf 286725) (lf 3211631) (lf 286725) (lf 286725)) (lf 123705863938193) (lf 11953940561512800755716) (lf 7047274537)) (node (node (lf 95118293049477) (lf 123156577386536) (lf 95118293049477) (lf 95118293049477)) (lf 127005875314855) (lf 13758931085) (lf 9298240007367613317292)) (node (node (lf 172037) (lf 15301640271) (lf 172037) (lf 172037)) (lf 1062946280693858444) (lf 9076798001593970114710) (lf 7986667575)) (node (lf 1286173) (lf 3355738132) (lf 8265145767599913156766) (lf 3244303))) (node (node (node (lf 4630585349) (lf 1105999) (lf 4630585349) (lf 4630585349)) (lf 12013838499) (lf 8486430125394151096454) (lf 1080992019110461640)) (node (node (lf 1695903) (lf 16107536428) (lf 1695903) (lf 1695903)) (lf 468400752277356552) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 87421443301523) (lf 125359358771296) (lf 87421443301523) (lf 87421443301523)) (lf 1071953480082866342) (lf 1810525) (lf 68727664902236)) (node (lf 990878240020267148) (lf 9076626847213796245654) (lf 8302034753247350751392) (lf 3227943))) (node (node (node (lf 1237127) (lf 10201194520) (lf 1237127) (lf 1237127)) (lf 3020201989) (lf 128107668906181) (lf 15772442795)) (node (node (lf 10805715081) (lf 109964048269376) (lf 10805715081) (lf 10805715081)) (lf 1400875) (lf 679955) (lf 974931)) (node (lf 17593863946260) (lf 132504104607919) (lf 68725718491165) (lf 17114833121)) (node (lf 14966579355) (lf 11946770586) (lf 59930162274341) (lf 3350935))) (node (node (node (lf 110511187370117) (lf 13892812828) (lf 110511187370117) (lf 110511187370117)) (lf 30239321546787) (lf 1925315) (lf 130307900350637)) (node (node (lf 14161240211) (lf 15436636262) (lf 14161240211) (lf 14161240211)) (lf 486413501586505740) (lf 52232641372183) (lf 1859795)) (node (lf 6789122479188201341064) (lf 8855301943827363070096) (lf 69825498701915) (lf 3195139)) (node (lf 53328528744465) (lf 35738289045536) (lf 4353927054535982596134) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (lf 123708011454617) (lf 125907840311429) (lf 57731139051561)) (node (node (lf 918828891648401540) (lf 138549740404776) (lf 918828891648401540) (lf 918828891648401540)) (lf 6715398561535624495238) (lf 1695823) (lf 69826438291503)) (node (node (lf 85771907383428) (lf 1966159) (lf 85771907383428) (lf 85771907383428)) (lf 7449485359) (lf 123709622395033) (lf 16577781975)) (node (lf 88521223397525) (lf 34638307581975) (lf 53332690051105) (lf 3211543))) (node (node (node (lf 9463472261) (lf 15301927012) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 40136939708425) (lf 1925227)) (node (node (lf 2214731789) (lf 13087719478) (lf 2214731789) (lf 2214731789)) (lf 97318121824393) (lf 114912724066449) (lf 9372022478413690945710)) (node (node (lf 118208171548823) (lf 139653010145376) (lf 118208171548823) (lf 118208171548823)) (lf 35737416622121) (lf 8389369947) (lf 2089087)) (node (lf 4228128799) (lf 106115288719513) (lf 6778806307) (lf 3195179))) (node (node (node (lf 22541666164741) (lf 125354526933016) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552483) (lf 8560262138234951729288) (lf 59930565189677)) (node (node (lf 14027071633) (lf 123158187999296) (lf 14027071633) (lf 14027071633)) (lf 11745468587) (lf 14430134419) (lf 1007667)) (node (lf 84122774184073) (lf 106114751766673) (lf 139103053766813) (lf 17114603713)) (node (lf 35736342749213) (lf 69823350956087) (lf 486444291670442020) (lf 3211591))) (node (node (node (lf 110512261177481) (lf 126454307012636) (lf 110512261177481) (lf 110512261177481)) (lf 56628540153895) (lf 5436448837) (lf 132507057823917)) (node (node (lf 1677893651) (lf 13893173320) (lf 1677893651) (lf 1677893651)) (lf 130304007577771) (lf 531476438915268630) (lf 16980549861)) (node (lf 7969822190145161576584) (lf 417811) (lf 69825364451415) (lf 3285391)) (node (lf 87046200935750735069642768) (lf 106115221553312) (lf 131407143297191) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 10201653272) (lf 1335443) (lf 1335443)) (lf 1335331) (lf 1026932878448541828) (lf 128108608659625)) (node (node (lf 647215) (lf 13087637548) (lf 647215) (lf 647215)) (lf 1384489) (lf 909391) (lf 140203907735787)) (node (node (lf 47832447000599) (lf 17046683727) (lf 47832447000599) (lf 47832447000599)) (lf 7449468967) (lf 6376104027) (lf 8389615723)) (node (lf 121506572230805) (lf 531454995955236886) (lf 53332488618016) (lf 3244315))) (node (node (node (lf 10000375941) (lf 17046757502) (lf 10000375941) (lf 10000375941)) (lf 3020202019) (lf 468414498119122952) (lf 7449960547)) (node (node (lf 3288473609) (lf 117659958689846) (lf 3288473609) (lf 3288473609)) (lf 97318121808009) (lf 132506252353737) (lf 16175194289)) (node (node (lf 118209782145171) (lf 139653278580836) (lf 118209782145171) (lf 118209782145171)) (lf 35737416572945) (lf 8389402717) (lf 69826438225983)) (node (lf 4228112407) (lf 105565532897432) (lf 15504023779) (lf 3244337))) (node (node (node (lf 40134926082057) (lf 139648178307096) (lf 40134926082057) (lf 40134926082057)) (lf 125905692598437) (lf 1486246157188972620) (lf 59930162339885)) (node (node (lf 1543675923) (lf 138551351017536) (lf 1543675923) (lf 1543675923)) (lf 11745452195) (lf 5570600981) (lf 549504032302579762)) (node (lf 101715631349911) (lf 132504104607913) (lf 139103053652125) (lf 16175079617)) (node (lf 53330676293663) (lf 69823216672799) (lf 8707908163813707907236) (lf 3342663))) (node (node (node (lf 7379454313395251101828) (lf 94569274638376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10846928735012546469922) (lf 7315497029) (lf 139104127590605)) (node (node (lf 1946361877) (lf 126457259802696) (lf 1946361877) (lf 1946361877)) (lf 97318390243469) (lf 122610110881943) (lf 974951)) (node (lf 87421711769747) (lf 12282388643) (lf 123710025195735) (lf 3178761)) (node (lf 123705863954589) (lf 1859779) (lf 9076843046387410583718) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 12214919222) (lf 1089541) (lf 1089541)) (lf 6644097059) (lf 1468229558850879559) (lf 132506789388489)) (node (node (lf 1695889) (lf 117659287601196) (lf 1695889) (lf 1695889)) (lf 216195324652584968) (lf 1958095) (lf 140203907735727)) (node (node (lf 10256632915856673923090) (lf 126458199326806) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16040468655) (lf 14832853147) (lf 2072701)) (node (lf 121506572181645) (lf 135801968320663) (lf 15101305049) (lf 3178789))) (node (node (node (lf 13221666949) (lf 100065759117336) (lf 13221666949) (lf 13221666949)) (lf 55528357437477) (lf 128106595147973) (lf 16040960235)) (node (node (lf 5436219409) (lf 16107618358) (lf 5436219409) (lf 5436219409)) (lf 8560081976655523119240) (lf 8855446076609906966672) (lf 16175145137)) (node (node (lf 7896026205551422750854) (lf 16913399932) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751783085) (lf 68725987057693) (lf 572024230268092478)) (node (lf 10805829787) (lf 11946770586) (lf 15504007331) (lf 3211583))) (node (node (node (lf 84122371432581) (lf 105563585773596) (lf 84122371432581) (lf 84122371432581)) (lf 1026915284316102818) (lf 1925325) (lf 132507057873125)) (node (node (lf 10134659219) (lf 1695939) (lf 10134659219) (lf 10134659219)) (lf 1417261) (lf 5503483924) (lf 2007219)) (node (lf 101715094446217) (lf 8855301943827497320616) (lf 1135028616763637916) (lf 139654084690112)) (node (lf 35736342732817) (lf 1581121) (lf 1892455) (lf 3260747))) (node (node (node (lf 95117487743109) (lf 109962437656616) (lf 95117487743109) (lf 95117487743109)) (lf 100616656707747) (lf 14832771277) (lf 9298240007368016167084)) (node (node (lf 204821) (lf 14362001487) (lf 204821) (lf 204821)) (lf 1062946280693907620) (lf 8191327264458147414166) (lf 8523800663)) (node (lf 14698127515) (lf 3422855189) (lf 140202699612375) (lf 3178765)) (node (lf 88521223381137) (lf 4899512325) (lf 7047274597) (lf 3195235))))) (node (node (node (node (node (lf 141839281831940) (lf 3244399) (lf 141839281831940) (lf 141839281831940)) (lf 123708011454621) (lf 125907840344261) (lf 57731273269289)) (node (node (lf 112710479093893) (lf 125355600674856) (lf 112710479093893) (lf 112710479093893)) (lf 100617059360931) (lf 15906611405) (lf 1957999)) (node (node (lf 86321931657363) (lf 15302516836) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 123709622509769) (lf 17114783975)) (node (lf 51129505521685) (lf 294932) (lf 9371954918371161129118) (lf 3260687))) (node (node (node (lf 2483200005) (lf 1695879) (lf 2483200005) (lf 2483200005)) (lf 11476983971) (lf 8486466157489704943750) (lf 1080992019110461608)) (node (node (lf 1695919) (lf 138550008840236) (lf 1695919) (lf 1695919)) (lf 97318121824421) (lf 12396576851988690042896) (lf 9372026984762366017742)) (node (node (lf 100615582834835) (lf 126458870415456) (lf 100615582834835) (lf 100615582834835)) (lf 1450033) (lf 6510321755) (lf 8389492828)) (node (lf 990879889489035404) (lf 1107986675685179542) (lf 1859683) (lf 3260711))) (node (node (node (lf 1368199) (lf 13892780056) (lf 1368199) (lf 1368199)) (lf 6778363941) (lf 8560262142083443769540) (lf 1071986469458690218)) (node (node (lf 11879456905) (lf 12885549120) (lf 11879456905) (lf 11879456905)) (lf 1342097980676988962) (lf 6107619411) (lf 974899)) (node (lf 13745371906056) (lf 106114751766697) (lf 105181121531399715726917660) (lf 17114833089)) (node (lf 14966579351) (lf 11946770586) (lf 486445941139456068) (lf 3178821))) (node (node (node (lf 110512261111941) (lf 117658213859356) (lf 110512261111941) (lf 110512261111941)) (lf 56627600613411) (lf 1925339) (lf 139104127639725)) (node (node (lf 7748434236364146507923) (lf 1966275) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 486415151055273996) (lf 531476438915366982) (lf 1859763)) (node (lf 7969714099905612644488) (lf 1466419) (lf 69825498701911) (lf 3227907)) (node (lf 53330676293657) (lf 4362469408) (lf 4353900032388126785574) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 123708011454609) (lf 1026932878649893058) (lf 7047028777)) (node (node (lf 253969) (lf 139649252048936) (lf 253969) (lf 253969)) (lf 8486285992611741450374) (lf 663631) (lf 13503516619794991923246)) (node (node (lf 1237015) (lf 1966287) (lf 1237015) (lf 1237015)) (lf 3154468903) (lf 123159866687688) (lf 16577781943)) (node (lf 88521223397517) (lf 279253416822489110) (lf 53332622934096) (lf 3227927))) (node (node (node (lf 10000343173) (lf 15436144742) (lf 10000343173) (lf 10000343173)) (lf 24741763391523) (lf 44535120453641) (lf 7449976939)) (node (node (lf 3288473613) (lf 109963377180726) (lf 3288473613) (lf 3288473613)) (lf 128104984289447) (lf 132506252353741) (lf 16175194349)) (node (node (lf 118209782161559) (lf 126459138850916) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605737) (lf 6241869853) (lf 69827243663455)) (node (lf 6375612447) (lf 101717107875993) (lf 7181492323) (lf 3244331))) (node (node (node (lf 40134925950981) (lf 126454038577176) (lf 40134925950981) (lf 40134925950981)) (lf 125905424130211) (lf 8560262142083443769480) (lf 68726792478765)) (node (node (lf 14027202705) (lf 125357211287616) (lf 14027202705) (lf 14027202705)) (lf 11611234467) (lf 14698569875) (lf 811091)) (node (lf 101715094462613) (lf 132504104607917) (lf 139103322218701) (lf 16980517089)) (node (lf 53328528793629) (lf 69823350956079) (lf 486445941139210276) (lf 3227975))) (node (node (node (lf 110512261243017) (lf 16107405340) (lf 110512261243017) (lf 110512261243017)) (lf 30239724199971) (lf 6241787981) (lf 139104396091597)) (node (node (lf 1946329107) (lf 117661166649416) (lf 1946329107) (lf 1946329107)) (lf 95119232770189) (lf 122610110882003) (lf 16913440996)) (node (lf 7969822190145161560200) (lf 3691405347) (lf 69825364418591) (lf 3293443)) (node (lf 87046201075363972919820304) (lf 1614019) (lf 9076870068535266394310) (lf 3162463)))) (node (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (lf 2617548835) (lf 1630279) (lf 132506789404873)) (node (node (lf 1216014783430770704) (lf 109962706092076) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 26940786663461) (lf 1712335) (lf 132507192090799)) (node (node (lf 30238650327059) (lf 17047347326) (lf 30238650327059) (lf 30238650327059)) (lf 7449600047) (lf 4501428942933745877018) (lf 8389615707)) (node (lf 121506572230797) (lf 531458844581478422) (lf 15101321437) (lf 3178785))) (node (node (node (lf 11074117765) (lf 85772107743256) (lf 11074117765) (lf 11074117765)) (lf 6778298403) (lf 468418346611163144) (lf 8255299691)) (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (lf 128105521160329) (lf 123709085524113) (lf 16175177961)) (node (node (lf 118209782210711) (lf 16108011622) (lf 118209782210711) (lf 118209782210711)) (lf 11215841098488869093392) (lf 6510321693) (lf 572024230805094494)) (node (lf 6375596055) (lf 101717040758936) (lf 15772459235) (lf 3260721))) (node (node (node (lf 9740061028098951421956) (lf 92369446043676) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905424130181) (lf 1695949) (lf 68726792233005)) (node (node (lf 3422724115) (lf 139650862661696) (lf 3422724115) (lf 3422724115)) (lf 15772016811) (lf 6241689621) (lf 2023669)) (node (lf 119307817394327) (lf 132503030800529) (lf 1135030266232520908) (lf 139654890127584)) (node (lf 18143888220177) (lf 11732417495893667069982) (lf 9003056068993060733092) (lf 3162443))) (node (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (lf 10847144907794660253730) (lf 7315628109) (lf 139104127590573)) (node (node (lf 1946361877) (lf 16107765832) (lf 1946361877) (lf 1946361877)) (lf 130304007577765) (lf 122609976631447) (lf 974935)) (node (lf 10671595675) (lf 12282388627) (lf 140202833862875) (lf 3211529)) (node (lf 106113677910169) (lf 1613893) (lf 9076870068535266164902) (lf 3293535)))) (node (node (node (node (lf 872488965) (lf 12886007872) (lf 872488965) (lf 872488965)) (lf 3615787041520735256611) (lf 1468229559387799623) (lf 132506789388457)) (node (node (lf 1302663) (lf 123156845821996) (lf 1302663) (lf 1302663)) (lf 468400752277372964) (lf 1712209) (lf 140203773485287)) (node (node (lf 10256777031044749778962) (lf 16107880534) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11745452199) (lf 14967070875) (lf 68727664902236)) (node (lf 720662262378037388) (lf 828762948696850582) (lf 15101305041) (lf 3260709))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (lf 2751766533) (lf 110514274869385) (lf 15906726115)) (node (node (lf 9731940489) (lf 138550679928886) (lf 9731940489) (lf 9731940489)) (lf 8560118005452542083208) (lf 1728595) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 17047617662) (lf 1253401) (lf 1253401)) (lf 132503030849709) (lf 8389369933) (lf 572022031244836926)) (node (lf 10805829783) (lf 1458346) (lf 1876069) (lf 3244351))) (node (node (node (lf 92918464454789) (lf 13087506460) (lf 92918464454789) (lf 92918464454789)) (lf 1026913085091496068) (lf 1794255) (lf 139104396091627)) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (lf 59926672416805) (lf 6174572564) (lf 2023651)) (node (lf 119309428007061) (lf 8855234388183685070992) (lf 1135030266232406172) (lf 138554573062336)) (node (lf 53328528777233) (lf 35738356162593) (lf 61029808365639) (lf 3293515))) (node (node (node (lf 95118293082253) (lf 11274936360) (lf 95118293082253) (lf 95118293082253)) (lf 127004935774371) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 1946329093) (lf 14362992726) (lf 1946329093) (lf 1946329093)) (lf 8707655931444491223180) (lf 9076798002144061571222) (lf 8523800631)) (node (lf 10671579283) (lf 409636) (lf 122610245099679) (lf 3244301)) (node (lf 106113677893785) (lf 55530236715013) (lf 57731273498697) (lf 3178861))))) (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 106113677861009) (lf 112713432342661) (lf 7047258185)) (node (node (lf 112711552966797) (lf 126455112319016) (lf 112711552966797) (lf 112711552966797)) (lf 127005875298467) (lf 14832738445) (lf 69826438324327)) (node (node (lf 86321931657349) (lf 15435874383) (lf 86321931657349) (lf 86321931657349)) (lf 3288719399) (lf 123709622509721) (lf 17114783959)) (node (lf 144131132739452940) (lf 1499191) (lf 1843297) (lf 3293455))) (node (node (node (lf 4630683653) (lf 14362402902) (lf 4630683653) (lf 4630683653)) (lf 12013854883) (lf 1646665) (lf 1049465172316979368)) (node (node (lf 927837191354318982) (lf 139649520484396) (lf 927837191354318982) (lf 927837191354318982)) (lf 92919941079177) (lf 12396644407632502292496) (lf 8855513644349823500462)) (node (node (lf 118207768879251) (lf 16107962464) (lf 118207768879251) (lf 118207768879251)) (lf 26941189365801) (lf 68725987057755) (lf 16980484317)) (node (lf 1302559) (lf 1107986125593821334) (lf 6913040483) (lf 3309863))) (node (node (node (lf 1630343) (lf 117657945423896) (lf 1630343) (lf 1630343)) (lf 6778298373) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 14026940553) (lf 13893107776) (lf 14026940553) (lf 14026940553)) (lf 1342130966160039970) (lf 5839151123) (lf 1007715)) (node (lf 17593863946248) (lf 97318390276241) (lf 139103322218715) (lf 17114734817)) (node (lf 999887088878043286) (lf 35738356211759) (lf 486445941139456036) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 1053962173398220994) (lf 139104396091621)) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (lf 97318390292645) (lf 531476438915366934) (lf 1728691)) (node (lf 7969822190145161576596) (lf 450611) (lf 53332690001951) (lf 3252619)) (node (lf 53330676293649) (lf 12953526449) (lf 4353927054535982366758) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 8265006124671624773776) (lf 918844288368394372) (lf 132506789404901)) (node (node (lf 385041) (lf 100067101294636) (lf 385041) (lf 385041)) (lf 8486322021408760414342) (lf 647239) (lf 13503584176538449985582)) (node (node (lf 30238247673875) (lf 16912449615) (lf 30238247673875) (lf 30238247673875)) (lf 4228243499) (lf 123159866572952) (lf 16577650871)) (node (lf 121506840682651) (lf 531458844581576742) (lf 53332622934048) (lf 3277079))) (node (node (node (lf 11074084997) (lf 1966215) (lf 11074084997) (lf 11074084997)) (lf 2751766563) (lf 44535120437257) (lf 7315742819)) (node (node (lf 5435957261) (lf 12214460470) (lf 5435957261) (lf 5435957261)) (lf 101716168335497) (lf 123709085556881) (lf 16175194345)) (node (node (lf 100615985488019) (lf 16107995236) (lf 100615985488019) (lf 100615985488019)) (lf 26941055115281) (lf 68725718605853) (lf 69827243663423)) (node (lf 2080595991) (lf 106115288604825) (lf 6913024035) (lf 3326251))) (node (node (node (lf 22541666230281) (lf 16107372568) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565667) (lf 8560262142083443753096) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129204227498147) (lf 981902380672499858) (lf 811059)) (node (lf 119307280507029) (lf 132503030833297) (lf 123709890863261) (lf 16980517057)) (node (lf 35736342749209) (lf 69823350956063) (lf 9003074085041039229124) (lf 3260743))) (node (node (node (lf 6198790635083801870468) (lf 138548935098396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56628540137507) (lf 7315529805) (lf 139104396091565)) (node (node (lf 172051) (lf 123158724870216) (lf 172051) (lf 172051)) (lf 130303739125925) (lf 119311441748167) (lf 2023543)) (node (lf 1269787) (lf 3691405331) (lf 105784551419033653416149022) (lf 3326211)) (node (lf 88521357631641) (lf 1630403) (lf 9076870068535266394278) (lf 3211615)))) (node (node (node (node (lf 1597603) (lf 11275395112) (lf 1597603) (lf 1597603)) (lf 6644080675) (lf 56630687899719) (lf 132506789404841)) (node (node (lf 1302673) (lf 11543371820) (lf 1302673) (lf 1302673)) (lf 22542605918217) (lf 1695943) (lf 140203907735783)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 11879702699) (lf 14967087323) (lf 8523833451)) (node (lf 121506840682645) (lf 135802102669463) (lf 15101321433) (lf 3244321))) (node (node (node (lf 13221601413) (lf 92369177608216) (lf 13221601413) (lf 13221601413)) (lf 3020234789) (lf 468418346611146760) (lf 7449960491)) (node (node (lf 3288604689) (lf 125356540198966) (lf 3288604689) (lf 3288604689)) (lf 6789194545579406164104) (lf 132505178546321) (lf 132507057856721)) (node (node (lf 6715326495144419672198) (lf 138553901154406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11215908654132681342992) (lf 68725987057741) (lf 572024230805094462)) (node (lf 6375858207) (lf 105565532782744) (lf 15369789603) (lf 3309873))) (node (node (node (lf 9740205143287027277828) (lf 94568469331996) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 125905692565637) (lf 1679555) (lf 13429720636300764741676)) (node (node (lf 5570207763) (lf 13423370312) (lf 5570207763) (lf 5570207763)) (lf 15771984035) (lf 6174687300) (lf 2007267)) (node (lf 101715094462601) (lf 132504104607889) (lf 1008927827197264028) (lf 139654890127552)) (node (lf 35736342732825) (lf 11732696719620923834398) (lf 9003074083391570215076) (lf 3195211))) (node (node (node (lf 9887797112474236461060) (lf 105564391079976) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10847144912193109418018) (lf 7315496973) (lf 130307497500845)) (node (node (lf 1677893637) (lf 138551887888456) (lf 1677893637) (lf 1677893637)) (lf 130304007577741) (lf 122609976533143) (lf 974903)) (node (lf 10537361555) (lf 1466531) (lf 140202833862871) (lf 3227913)) (node (lf 123705863954585) (lf 5167980613) (lf 9076870067985174806694) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 1597575) (lf 1409359877) (lf 1409359877)) (lf 11208532131) (lf 127008023060679) (lf 128108474212521)) (node (node (lf 1433735) (lf 125355869110316) (lf 1433735) (lf 1433735)) (lf 468396903785332744) (lf 53331750395977) (lf 131407411994799)) (node (node (lf 10256777044238889312274) (lf 138552827412566) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 16040452267) (lf 14698569883) (lf 8389607532)) (node (lf 990879889489084564) (lf 1107986675685277862) (lf 15101272273) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 13087473688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6778331173) (lf 128107668906183) (lf 15906726059)) (node (node (lf 10805715085) (lf 139650191573046) (lf 10805715085) (lf 10805715085)) (lf 8560118009301034123400) (lf 712787) (lf 1007735)) (node (node (lf 18143619768341) (lf 139654889193596) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783081) (lf 6241755165) (lf 140204243271902)) (node (lf 14966595743) (lf 1458330) (lf 59930162520133) (lf 3277119))) (node (node (node (lf 110510650499205) (lf 109961632350236) (lf 110510650499205) (lf 110510650499205)) (lf 1026915284316102788) (lf 1925327) (lf 132507057873069)) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (lf 216197523944275980) (lf 1761367) (lf 2023635)) (node (lf 119309428072601) (lf 8855301943827497320592) (lf 1826911) (lf 3162371)) (node (lf 53330676293661) (lf 4362584112) (lf 61029808136231) (lf 3342667))) (node (node (node (lf 112710479126669) (lf 13892911144) (lf 112710479126669) (lf 112710479126669)) (lf 100617059377319) (lf 14832738501) (lf 9298240007368015970476)) (node (node (lf 1946329093) (lf 15033172047) (lf 1946329093) (lf 1946329093)) (lf 1062946280693907596) (lf 9076770979996205891734) (lf 7986798679)) (node (lf 14698111123) (lf 409620) (lf 140202699579551) (lf 3162383)) (node (lf 123705863938201) (lf 6778626117) (lf 57731273498665) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p2475703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187458e8b2904560fd456d85d8964b2b3c2918749119a091458e4acf8a462c9411982430e421c94586865501de242c5674b298e422c9e36484d68bb3176436b85d2964b148c58e4b23897e13a2590c45708c2155258fc4650aa92c76503837c9637281c4be455d958222d22acc55d08b2156258cc6c506fd2c5e3888720962b16cc5764b138a462b82588c523161f03ec5704b0d940e0dfa585c64105b12c2637582550ba12c1e1258b05859a0be2581c2cd04512c06115824b04a2257400c80e702ee067a57fc6d50dae0a0434c85ee94771b5436b8a3a8ac313142b084e495fb1c4439c4af980fa2be257dc6db13e6284c57cc1fb03492bde38a871308a51d7e407875f00091f1e40687c695eb0c1c1c74af380da0afa578c3f509ad2bbe08781448eef20343bb4aed8e0a1a5c2f64aeb833e067428c8ae9890e1552573c3a913692b9627f850109921612571c10115c32adc1bf4adf8a761c8256ec7df08a52b6e323872495b309841d34ad78c8e1ca256ac36707252b4e251843495a31b8c2fb4acf8e2a1c4c4ac4acd81f60522565c107020a0062391c6cb0e452b26036844a958f16b42d78958958b14cc26c4abb95762b0e36484d895830d9c1be4abf8222043c4b14abd847e2572549c3f915252aee26e871d07ea191c2eb4ab987022ade36884d8956b09841504ab382261c0c1c84ab1882e1792557c34b0676029a556c1d90b251e063c080949557169c2f04aa9865a0f92553c24513452a960438300954719e45334aa185060e7a54fc1df07c92a7625f84d895370cb41514a998c1e1742541c0f515052a5e37b88be952b1f642294a938b4e1712548c12d09fd2a3e0f28142951b040429a8a869517172436684da95130fe44d04a8787f21372542c12d07412a0e0ec8a7e95030fd426e4a7f80a6052253ec6f3127129ee0968a79875a0e8253bc6130ba129d604381a494e703ec26d4a7192a621c2537c0fb070129b619283ea94d707241f24a6982a20ada3edc27b073d1dae229876b0fb5299e043830294cb014c0a24a6388121752530c2d1060129162d98613148926360fb898c94bf16cc385841f0c2217ca4b7c70112dd297630982b894b7171c363871e94b317fc135829c94af09ac302829e94ab03ec1c2425f86e20efa12dc25b0016097a529c4850c7e119a528c51b0301293e04a83d90f7f1e1440387be949b095c12780188ae715cc26484f8949704a40534a4986ce0e42523c36712f1291612685d094870f2c39c4a418a461c821a0c341014d28fe388871c947b039c4af4a3b850617ca51cc697050617ba1abc3f513410d0e1ab8343014d28de064831b014d1f5638e86c90e2a1c4c26c84d708a6040c20187d5101e1f123b0c7610faa114a51ac12d083e13fa519c5a70b8d28c61c8838f022e09c41378962945f20443b14a2d884a18642104a2b877e147439f4a298e221c7a513c49509361af2512c3ed07e6175a511c0b301620f8a510c1c30a3a161250fc4bf09cd287621980b50861286e17682cb034a07ec0f780a6943303ec50bc37f0e7b1b4426d407185720aec1d6802b017a01c239dc73d0d7e1cea50ac6c50d961ce2509c6db142301f44f94a0f83fa07fc4654a0d86720ada4f5c50b13d5282e3438734941312f427e4a078d961c824f9c9f3140b0b2c1de4a03859627c2500c33f07d527fe16580a693fb1f5c22949fb8e1617ca4fcc2f1034127de30c88ce93eb05d40e349e7919a199c468419182ea06444f380a693e70efc4f8c175014d27be29984dc93db0b341e149eb83fe05924f4c3711311279e19c82f88ee3114c3b887de93cb159439c49e386ee18c616983bc85cb0b7c1728631058d278615f821f0581277e299859293bb09fc05349db859a0bea4ecc34904a60b024ebc50b03fe05aa4eac3bf13a70de41bb801893a3093415e49cf8cea17424e6c6670ba1272e38483a093930a0c15e49bb8a1614244dd49c78f1e1f3e40387ce938b107c38584fe93871c44328871e938317ac39f427984f20aea4dfc27b06e60e8a4dec01907da0fbc22549bb9342245a4dcc6f7136f0d9c1c749b584fe0e961ce86e1074926ce13d8373073926c619f80a6935f1c1c27e49ad935a0d141a488d0935b22441a988a29357094c30f82ba935314d426e47ab90221eaa4d3c3af068a0ada4d2c4b30899268e2d385fb0b91268625f84da8f4b201c3d2499f838606024cec09508a61e0440887d693370f2c1ef49998a6a077c2c749978b66184c2f749958aca163a4c9c26b0bc526462a7854908cd263e1be822b0581263610480a69317180c479498982ea0efa4c3c7010bc61b3c1c9498580fa0c0a4c1c7d30f1302543b88788930314ec2c7497f84560df24bec23706f925ee03e80ce92f309141be4977824603924bac225052125ce323872292e314cc390496f84d60e3a4b6c3f509b52526380894892d708fc1be496983ca0f824b3c4cd0dd1259611d85c692c7001404a876310221e023b3c0050ece1d924b0c3250575257e1b3837e92bb0d9c1c0495b87fe256600284530eca20343ec4957864a0f7a4aac0050ee21dba4a9c10106fd254605b894f812a0cd43bf880f0f61253610181f3014d252e30b8283057d118e2318018929309ac2f186cf071d251e08c85670792251627386d10721250e29485610b1d250649785fb1269) (ReplayFast.packedGroup 6 0x60c40f8b8a970b029c5c28aca8a0314045c6c5230e962e3458b88be971b0d9c5a48a708a0304f40c18501103e20945c5cb5f1322064c16883c097072c5c48a45018e362cfc2ce83eb075e1d2c0ad8b8289f713ec36f8500970724340cd852317062e1658b88e89707142c4c882d107820ef40ca817502ee274c17c802f149a00f44f58447089e04ec20f862496ff148c472893d13221c44168871d0782191c0ca82fe95031c2c20f850093e3263c234815b150227c44514b6781f613624f8c71b16d615644f88b6703e22dfc19d882f014d2dfe38d855916ce065c4f8882f16fd2d9e4f885230e3615645b58b2116ce0cec4178b7d814e05d41e083bf05ce0bac17486e50db6274c0ce803b01ce175c55c84d909ba1b2438e85c3125d2d9e4f8852307d60ed45b38041008a206c4d58b4d105527c638d855904020d2c03e8b8313e12a064c7846902b62a044514b3d809205924eac193020e2752540c71b08d22cfc4c7815b16fa2e2c1a2833b0e362dac5908559150201045c64a818e362dac5c284270a462e3c02180471036205c59e88270a12059422380e715012e3e38d8b6b164215645c6cacb014d2cf65a68367153a2cf41be4acb82ea0f0416682e9159606725c5c98f08d2056c41784690e362cfc5be89ec97130f5c3dfc7bf01291e164038784967b2cf43924b8789c617925c2c47b09752df638d8559167e0d2c034807d13e3033c23d85550a36066c0ce415b8a461c6c3a9855902b62df41a689f100822e0c1a68b66970708040358b81876a0faa5bec88f107203ec4ae822b09b2137436483f50e3a191c2e1889f0c3617624f8c75302b61c6c2ac8523069a27c45be83b507d61d240cc81971702206c409883301f61c444ae871d0456191c1814b81869a2dfe38d8b4696fb1c6c2ac89f1069a148c3108b67008a204c15d8b7b81f62de61158ab896cf1c6c2ac819b168f15645b58b73031e07c40538b3985960f020cdc52301ce066c55c84d904561b244b98302952f08ac4ae49f1869a08044bd45bf8de22a5a0adc71b0ea62dac59085590b7e010403189d302b626241a14631847e227a0adc71b0ab2018c590804113a62db42aa848700d22cfc5b583eb02b606740ba8177014e18c400c45bf8e362cfc3a984270a462d9c4f8888f10e61bdc1b38b390b7e226a59cc5230dee0d9c40c871b164215642848b39114209ac5a68393113e043430d816501ce0414083895d0032274c11585b716da2d1c2aa45bf897e1d2445387110b7d27c63a98b670e362cfc2ac834d13e22de4021881b102e0594073819b12ba08ac11f83030cd620aa5bcc71b167e0d342ac897b13db2c842ac8b73020a064c083801913a627b25b9cb210ab22dbc5b98b77890a155259cc61516712dd61b3896e93e31c6c3a98b3f069a109c291850916d20fac3a4815d13e220cc40d88270e220d9c25f85bf8e3a1b4c31785be93e31c6c2ac897b13e21ad45b9cb6b164215645b78555090e06745b8ca0305fd27c65b58b210ab22dbc2aa847b08fe25ec4f8842508912dbe28d8b6d033a020c4e949f18ce2121c35e819d0d3227c25b6c51b077d2dae22a845d0aa92da637a86f7116525ee25b897a96cf148c1a98621075e0b041158b1c96cb01f40ce455b819e121c03e855a96c703ec41a441387da104a5b0c523161916fe25f8b110da6136423985bf0206195c20187c70ffd2d7e0218041102a27ac4094b5d8202257a5adc36712d52d661e0833b069627c25a9c0fb15392d2e1158ac0962312fc26b4469962221dc45483b10a462d344af80fb107a040442d80e7131e224446388c108d2153c2a4850b03fe119c0b68063103a230416887d593a60ef2234c95f0202216c073898f1122207446288c1084e148c38d88cb16961f5438e84690d92155426b851b08d6164c0e4819d010627525a5c95f084e148c58e8b3d81de040c1178b29000a11cc3b784030f861f22588cb110c422342588c8a90a462d2c588898f1122207446388c1167a257c080885b0a9e15242338b5305a2274c5abc08304a20c025aac083032a274c1e14b53918e2304080885b0a92119c5a8c2d107792cf62918b11131e224438d8b4d119a094c2ec8b3d07ea20f407d84dc969b0d9c5a64b4f8d921c725a6c7251652170c1be4b3d8a46094c2ec83f508fe135c2aa84bd0a36145c59e44d38d9a134c2e44b3d903a230412985d907ea102426b89d3097e0f0c46482cd0a121c1c00c812709f92c4632385230e492b3e32385d88ba7094c2d985d2931f148c5888acf167a263c5a5cb1711a9263e2918b17131d2d262918b16968f11fc24285d29687043450f498f931e148c42988f9168622fc58d83ab111a1c6c59f8b4586a60faa4eec3a1073e04a44ee4b4386ce2ca41fa83f912661c944be837d0c8e2234115861d0bb1263e2918a070e421c94388865110a624cc30d897d111a0ebc0368353131d2d0613f839e967f07f41058558821700e40854b3d959e148c58b893c96731424385841f1672155428c851709f129f63788a7c967704342734b3988fe11ec2224b37820e05b259ac245046e2212599c879132221524c5c98b0c1a18044434b3187da0fbc222498b931621ea597c8170c1a2082596c23715812cae0808a9c93630d444d84b25825a05aa56dc4bf082e13a2567c52316362b3c592874910ee)) (q (ReplayFast.packedGroup 6 0x1c6c1b88b6d0aaa12142918a670456065c1f583a902b6039c55c415b832e1554243848505fe299c110847b16422d1c4f8815b04b9031638d8131103a03124bbc2cd003103161b88b6b16420ef41df89f316da0b34529818f032606540bb8555003211fc23d815b05ce031401f415b82b60c0a2adc66b0bb1056e017855a8263263c0ad8891148204c24b9c4c10da51dc60c083be8edf0d9c538415b8a461dbc59885230ede056c09889ff0ee22b8c3a9886c8ee3148c3b888eb1082208446b80fb170a26441688b5516f20be23b8c5230ee2126424b884501f62ae426c84dd045612f436484bf07ea0fe438e88fd120a191c2ec8973021a140c36e86d5157525ce1fc890514ca21fc30e890c8ee3148c3b88345170a205c40f88231026264407d862b09ba0fdc4fd47718a461dc440f8813132203ec4b947718a461dc441f80fb12ba136426e822b0d920fe438e88e10c8e289418186db032a0efa3b8c9770e961dc24ffc76f0a462d4c41e49d582022c323b7c76f0262148c4ea8b170e9620ca4eac52315c627545a4874b10e127ee55c84d9047a08bc26184c112b127563a589d50ea6148c5c1834b06761c6c59f80a711ca2b2a4eac74b0ea624343a98b7e92ef26441688b5505fd1dc629186470e3a1b2438884d711d20fe44c8866312651dbe098815b0a462304463881d11862b8c42d899103fe0b445aa876f0602197c468476f903a23041158ab901ce06740bb8a4d119a181c1fc876589a6135a098c15b131e148c098888f113a22545a6889f0eca20e407d895d158a137411586c907ea1c7432385d90ee221cc3b788a28ee3187445147658eca263c448874911451d964c7889d0a46225437b8891114e1c4438e87df11361d94451871b167e156444e852310322dac1a9834310e605d4095876f038e039c28b8ae903391d964c788a70e36224459f819b10e61d544c788950c1a148c44e86f70fbe1c4438e86470e36224459f813d169a227c1b388970ede039c077877112ee1d9445085b30c1e17642e786db16da0ef42aa822108b611ec16c831f0d791d963b2896e92ef2c842ac847f081e00dc2aa851b03391f7e25f8b110aca14623b7c60d0c8e2d3444f86f7112e257456284dd045608f411786cd098613041fa83f7000a17643b7860f0f8622843ef826b0bc618b4229419b875e0faa0cbc201032e2d1a098c19b0dee22d40ad88ad0d8604c438d8ac501f620ec40d855916d62c842918b3f13aa2dbc2aa8485090e06740ba817709ae0fe445b8a4d155e25da4f6c9ff01291dc60778103045e00143908b290ede1c5438983f70ee11f6655c84d9047a08bc26184c1000a15c43b787c30ff11d961e983d1172114662c6842909c9066e098871b16d62c842ac852303360d34417834b06760d3405381f116f911a62d9870b0bed066e0ad81310e362dac234850f0336010c023809d1052204c07d8ac5097a12fc41384fb09fe145c383858483371c6c2ac819b16422d1c100807d07d62dbc0ce83b50aaa05dc583848514ce094400c44698262056c4f6881b06ce1c6c59f85590a46066c23483af13da010c4118041008e20a4410881702ca14344fd86c70d922b1426b810301de0fdc57b85190fb215544068485090e299c3b282ff045600141618263043927ee4f6852308d20ebc5a6882b0e362cfc2ac819b008601040b2850d102e2cbc4c7871d0c8e20bc26f8821008e010c1b3871b027a156459085230e9220cc4fd860f105a25bc1e983d10a321554533822b157203bc5c845198a32145c5b686e10a0527ee26f8821008e0114003836717020f4c1e88b8d04562ae40778b91105a16cc4fd4b9184d60e4c52b829d00a2047419b878f100e1ed25c6ca67081e17625c0c047008a25bc39b882d0d0a16cc2f849ed8e3615640cd8b3f164227b45b7807d0aaa067423d81770ab6016c2428019059a0bfa234c71b167e0faa098c15b131e148c462881d1152230c4658469107a03ec543895d158a1374466822b097a1b2425f83f507f61c7446486470bb217e40988325135a21dc0298a65045e2b3415081e304ce2afa098c71b0ab22dac590819b06060bec03e819501060b2c16689d30032029c09880e488d31c6c234875c96e702540f489ff8efe203c3ca49778ab22dac5908a6706060bec2aa807d032a020c16582cd0a32274c00c8977014d11a638d8559103a2dac5908469069e0cf405381ef159511a638d85590a4620745b5819b169a233433584690cd6156440e8b2116e601f44f8c19d060605dc52645018cd6094c2ec4469833207ec0f789ff05fd0ad65a688cc82b7263c234815b13e214045c688a30a460ad4571886c856b148c15a8b3196a620ea15ac523056a2e042918345170a211459880fb0a0a2a7447e4b8586960cec10280a702ea0f0416882e91322067400a800d02110ad629182b51703204c5a9c0fb161925ce55c82d109b208ac17d86c912e50ad610282b517012cc61b3884510fe03ec5a9895d11fa08fc5c28904856b2434102859b07d616745c883ed07de2cc415a84469723264416883c1077a06544e9825105f114062808a40971f2e3c3904a4194822e3e388874b114d2e363a585be8a032e34291850117171d2c5c14b85892e126427d810d072609841358a5f12111406280833b06961c6c59f813d0a462e2c3a58b849717) (ReplayFast.packedGroup 6 0x183c5aa42eb85d6048c06283bb06e20054006810914220692175c2eb1162048c422818b018a03ec4ae80db12ef1f6448040db8456125c46d84990a662b1426e84bd0d9212fc1fa89f911fa191c2e182fb060624141668083003205dc0cf80db0a061f7e36e86d50bad1d8e3b1800485d70bac091818b018a0fac3a983b50fbe22ac5018b4f04a2092c176801902ee0f023efc0c5024623943ef42eb8246062c06283eb05d625dc1da42eb915620ec45a8a0301f60baa4bbc7df002a003446f883f021214cc07d81a5033e27c426c807d02ea08ac05382cb0d920bec32389f88fbf2c0450144cd8e2227e2091c18b018a048c2668b2f1161133626687d98ea62432266c8db0932126c38d8901099a1d5439f8acb0dc206940cf83bd010605dc4bb44cd8dee14cc1b3849711b612640cd887f144a24143358a270c36183c3a488eb121224543ef826b11fa0e4c1f5810d09f605740d2819f010605dc00c8a4d13b5048e0c58b2f031603141f583af099a1d2c091479984d60a7a091c7d9024622ac43c879913e62b023ccc07d15f21e641814ae98c1224ba3eccb4d15d222ac3ec4ae98c8e2ba451488e895d32ba4582879903492d3657c80e70fb2257c4554a258a662d32266c18b018a13343a48a2511ca048a512c8e50fb127e6299871c899b062c1f583af027a0b6c062871b0b7e1d544fc83f307da003400b88df115623a443c853306ce1c4451f8647099a27cc0c880e701de067c0ba80a705960bec12e8a2507a62dac46b861b0b9e1b6c1de4b6b860a0fbc1f987df0c1a2e4446e88e30e161a6430785ec944b0e3c39b82610d0a0c8a4f9c22b047e0bec47082cb144a029c36d8988899b01f457c830301ce0bae1158190856b0fe42e641918a662ae20c5c2b503160bac0648191103a231c52042eb856a23040c88a71118e031440e818b099a06840bd846702ee06941b889d5021200ec52080cd09120bac1de49d5903a062c06288c1099a2daa0c5c9d5107a2dc442d8b79032220744638371031614cc465820313e5274e36785c6831706444ea883d16e2216c538837116f2207446388c113e208ac4e98ae905f20b341df817b02ee062c2338019090200fc06189f296f3275441e8191103a231c46080c516e2216c1ddc37114e2280c5a7808705da119c0bd83ba9407274c5748a0296e303ec5b7c54116192d3e0d281a1007205dc08449c193820e9a4eac9d503220ad41b8881d118e07ec4f949d5856a207446388c1018a275254bc5c70d9e0e024eac1230fb32ba45b542b590b60a5e2a089d4832322a40c88b5d10b5064645482b5107a03ec40e88c1018a2d3c2668191039203ec37b8acd028625744688111022600840e480fb06ce207446388c506920cf443b894d009e08bc14b88cb157e0e3c299858f07a21f620c8c81d118e23040d281a102ea05ec0bb8109007200ec4ae819106020b2c16880a708ce0334244419182f6207446388c105d62a5c466823f10ee0d1c0c84b4f907a03ec40e88c7118203144ae822b13a6191c57482f914060b2c4a688cb0a662d3c5624a03940606940d082f902f605dc31f810908ce00b423e80ce93a70bec18182cd010600644e98b6d82ee0efa15ac8a91182231c40e82b5099a2db40f78b4711a1133617484cc96db207446080c516d72b2c0d24b618a662c5a5a3c34f067a029a4fcc9f90245286e0778962856b207446388c11436283c0fd81ef0a66029c16583c1031a05dc17c8a4d05692b2e08281070032274c3eac2cd0779048e0918acb168e020c17687d4968f2dc40d04acb80fa2be417f8105020e25da50dc367103a231c46080c515962c141158a1b07012b2e40e88c1018a2b2a582c12314062ba604182f10fa9280e0d08a0305f12b2e03e8af901ce0414083895d003208ac58249f98ce2197c233817b13f20f02091c30300fa048a50dc0e7034a286c266c0830fa9048e18182fb14ce020c16582cd05a2274c053801908ce05d40828123099a03924bdc06912f52a5e33b866308cd263e2af8738900712d42d147d788a61a343eb881110051ed628584b30b451e660738a9682631ed44038798818b263c09880c511222b2c57488569597148c5c78acb07ce1c6c5a387550e120dc45b6839f077a155418c822508b60b625a3c819113227a41a14acb8a462d1c5654b558a1e108c39a855f09f12d1e38d8b3f165f0eac1f54acb96a620e2062c0c5165e2b2a599c70f026a0e82598c485090e0bfa597cb490e361564291874b13aa21c2590c043008a20cc38483a695d304045b04acb818a148c4ea885a832b006c3b340c58262031457481950a462e2a4c8c12d09f506560ca881f159506560ca899107562e124c8c205032a0cec1a5859b0b2a2bdc04e899117092bde0538a5386e2010c022839c932304a40e3819302cd065610283eb0e961d4c1d483ab121a15242918af701f62ae41158a5314e2065440f8990832b0654115818314e2284c1e0899116660bc411f8a2511c1294e291830305f2191c5298a3f11d12bde41f8aca95d304c406288c711822b2e5388990957701b40b64a7186e22d42520c37113e527fe41b823f1095056e07d837e818b031409885230e360dc45b68555090a056c0218045105e0e741a683ab14ce2dec40949f181f62ae20adc71b06e22dac0ad834b13e5065e11f892e82b7))) (q (q (ReplayFast.packedGroup 6 0x2e3e49789050cda005c0068b8e97fb19bc5fe4c258dea287a611c8a30cce227a610c10d0741307e0f283e4983b0f4c1e88780952f08fc54b4c1b93f62a5260cc1d1182f06cc0a14c1586d20dac11e8c0c982703ec608c23f0709303e56c829c981b1d9c5dd4be197c213643b5c7eb0ed5302e14e802105413026029829e980f14942c74c05980624f43a6892a98071d0c600c741124d2ffe236846b09b92ff633a892e87e70fc41f986e897f71234248859097f3100c4d04bf788e613723f5c4d908e2136a3b5c76b0fd615125fac02917e71d8c3d047518ea21d3c4934bf1864a0a725f7cbed11aa1d044684bed8e8a2fae3a7893c97d3229c4998be78cea2f9637587288fdf1fbc2b74be3839e06d40a14be18982144c26c4bdf8aca048228ac4c10a4a158c28a4bdd897e130c5edc2eb02412f663bf87810f8a1d8c26184d909b611c42014bd7835606b439c4bd593da07b25e9c49309221cd25e8c3f5007d2f3e43f800d002e00543fd4bcd8f4609da5e2cbc509492f2e06e81089793130429284d8978f101430885ce978b1e443f34bc38cc21ca25c5c8c717152de60068b788c6308dc3184bc1882a1a142f64bbf846e0e125dec56902412eee1e683cf0ed92ee62d385ff0b8d2ede25287610fc12ed60868144976707940eb8866976322c400b800d002a21e25d7c0f50a6a13625d6c0ef1757040c4ac4ba987f217225d3c955174b14942988adc943708bc11e8a1a9747128c24f8b9493cb1bec4f24ba18eda2e7e3e6841a973b1c0413585ff1737169c2f24b998c162e5e1fc8a8a972b158c2b4899c9727013c0f1814895a32b442814b919132228c3368b7f801a2dfa5c7c01510192e3626184d89717005c00a800d10b92e1604a88090d192e0627d84fd008e1324265801707e12dfe00a80170fed2df637184f896f70cb41ef4b79802e00544074a098abe28225b5c26704c62afa5aac263045a0a7a4c1c48f13061072240c5d50ba212042074b518e0a1a742f64b4f924618244414b4d8382038409d4b1991fe258a585c71115fa0f841ef8721035a144c2b780b70f121fe2582c69d0b721912580c371059a092c13d82290dba0e7a57fc3ab03360fac19d8aaf02520e720cdc34503350e761b8839d07421c341de82cd05192b2e1bc8b5100292b2627d84fd0e16108a530c5b50dd129361bc837708c128b603484b7019d27f60bd825e93f70da41b5876692eb237c1df48e986e20ef2473c05d019d239637083be91c7029c470c175078117d642a823f10d117c62f886dd0be9237e0bf846091bb0b2c16687ed014d236e3af87670f362a54327824884bb0bfc17c865f0cd6005c006825c91b3231c168800d118e0b34168801510b9230638189fa803320bc00c48ab90522302449c831115520fe409883e90f3206c449485d903a21e240ac82710b920464168810901f2054407480d90562032403c833100d1fee40b87fa8fef20643fb47f590421fd246bc4971459119e41284668f87208c3e143ef808e0fba40fc04512e9109624b84248843125c2104423892e108a3f6c8250fd91076247841c8837123c20d4419891e1062233c81f08cd005e00b8466801b00342334015802a119a00cc8e50031230646f80189157239c00c483f907e0062449c8ab003121e6460801890bb237400c481191c60062407c85d003120364708018900f23a400c47fb90f200623fbc89300311fd646b80188fdb236c00c47c391b20062230c46100310fbe1f7801887e30fc400c445788ae00621f6c3ed00310fce1f980188f731f0c3dc47af8f861eba3d4c7c30f511e463e187908ef31f0c3bc44538fee114a04ac7f7012900163fb80048fbb1fdc3fa47d18fee1f423b4c8070ed11e76403879c8f4720343d1478d901a1e323e6c80d0f9916c640885b08f0f20444fe476390221d8a3bfc80f0efd1e0e40787ec8b631fec2d844538fba114a04ac78701291dfe3bf80948edb1e0c04a40058eda00123b4c769000928c637f8a3093bb0eb44ee49478e06251a3ebc4930fad174e30985d2946f19945304a338bf628ca516c3ef145928be1b88a0493b318744ec468f89261a3a252c48d09491a36249868c8ae312442b8456f892215ba253c48d094d289e30b8afe9443126c51b440f87da103a039c04100e501be020806e8977125425d4139808604e209dc043027504de021813692eb0c744ba428d808a0a32353c49b0d4d0a2e022828a85230114148458589321612267c3f1099d10361f6840c88230fb420846a589361a92354c49b0d51160e24c85828b0312642c0442587de1092210c3ef08411aae24d86aa851f0114147442387de108a3c2c31f16150eee24c8a208317169c2f141238d7e1c8206dc0db02460a5c4314123852e048c0c583eb07521e1406d8855144a21c4378886d0e2220d407d886110ba1d4c4338533158a06444fc84dd097a12fc115823f0c8e11cc1fa8865077621a2512c74910d928461b3815a94071c2c20f85ec93f712fc08984e68f0b062c597812381b6062c3c2812292ef107c5644785852e21b414b8b610ea6219a3b7c78501290bae0028a2f0f15048e06d818b02460a5c43641238e921dbc45f40db82460bac42280fb031603144bb80db032127ce384873e8f7f0dac1b4823d0ecd0f563df83d493b703ec58c43bb93f61764387862d0c36) (ReplayFast.packedGroup 6 0x30ca6dec41711f136ee028804d12c50ff61fe82470b9136e648a8017002a201a177c07b001200f401782e705de0efc0678489031e06026dbc4f709e6111a4bac379002600244ba4cc1998213a26dac6dd0daa17426d9c61f0812362c6c085d89b6319d41814daf86e20e7a09cc70f027110fe281843f09f9326e2b28563193532be3098cae9b5b1b9c1cc85028843011c2104b339666029a6d5c371168136a637384f8973717f45cd4da7850617c435982b89b4b132c09985029b47128c0f385929b43128c2c84ab18bfa169c5584d9f9aba33ea6cec4a3086d366e2b289e50d9213926ccc03b081d365e38887349b2b04345914d93808601141d14d91857200bc15f4d8f868e01746c6c25105811f6e1b987da9b17019420484489b1308cc3b3413981c204e26c3c6f9079a1a2c39b4d8580ca360e12a82c09b0311f425d4d7f8fc212926bec6850be135ee3dc8adc9af31bf460e87811aef15a439c4d7580da0b026b9c06b058104e60e081389ae317bc21f85f69adf0dcc14383a29adb01cc0b5402d82ce00b40b54d6b80160a326b4c37307dd359e3888ade96f316cc12a824d07de17ca431c86316f1290e3788a429acb223c6b1c23710e93586561871c9abf08fc1b580e90701357638986490e3d33a6328824519d1356e4fd837c8a5314a42b1858e9ab31c5c3694c618b5231826abcb0d046a091c07688da99fb14ec0798b0c8a5f14bc67e4ce7870a0df407680fd0d960da450387670e3e14bc2a18ce69aab0914328837d1aa71b2c38f4d518a52158c2c64a4b8e1a292a58ec53b1639353e69b85c69a9b14d457149c9875a27226a5c0b3149d35261d6812902d506f60b681bd02d1351e1d68283057e05b40b481bd0681351618485930b1e02ec0db876c9a8704046a0c3f9142d34fe4fd8d349a7b0c2c18385e29a770a0c38683ad073d34e61d186e7135d34de367896a9a6b03b41bf4d3386fa1b3c2e44d31846a1d9a697c60f1a5534b60808a889a5716cc37585ce8cdb154c3368728890f08042434d298d2216e45014d278d2216e42f74a678692299a243c1f1014d022e0cf819d090e022a692c5b314be321c5014d238cd6094c2e983031a4300dc241840e962b183c58a4d019a32348439087250e2619546804d218a4e14dc6794d1f822e105c3b382170bc9347605a80b10b21318e63184e49a3708541be4d17878e0f243c4877f0f62345c293853715ba0cd468cc7130c9a1c7a68bc77f0f621c8439287130e2a267432a83349a2b14dc4ce4d13846a0df2688c1e3028d343e133826312c5343623c840e9a1714cc2c74d09991e1e02683c6d109d1341607580f90ec5317662e81469a070f2c37e89b699ef0d9c67b83de9a0333f46794cff8a4e33f638a872099f71c8438f847519f3149c54a4cf7871e0a541be4cf583920faa679c3df07ca32b41e381e7133933c61998cef83ce0f9209dc1c5027533b6079838499d71e043b6876313f603a41bf4ce993a60df2673c649152917a613085e899cb08fc2e64ce3847e0a72670c781047a08bc1b5876299bf08ac1c24cdd81ce0e1266dc3cd079e267266cc3850f7e0dfa66bc4bf01f62b1266ac2610bcd334e069811a99a304340e4816a999f0dcc3868287074d33362db85d50ba219cc2074cb989fe2b943738b328ef732e42e740778efe1dec03b4cc58e2e3312665c4bf09c9332650a838e998f036408d4cc58e322672661c9fb0701330636685e0997f16e43744cbd82262acc36884e6977308fc5dc4cbb882a13aa5d6c5250a622eb265cc03d081d32de20b85e0996b100c4aa87c899671ccc2c84cb1849e095c2314caf8b6617ca4e6c61d139932b61e48cab83a60f82654c393071e1da40d9878f0239329e3b187cb083112a6254848899470c746514ca5848e0e023eac3770fa92db61bc8b6c99431bf46504ca3844a0b621a0c355068132861b383cb0721327e1fa8446993b0dc41d04c9b883232663e68a94992f08fc2e44c958966113a078c04b01e20522649c6cb0e6d292e1d5839f07420a245254c6d8c9631b2648c37306ea0fb2647c36d06de1d8a646c26b0541322e37d85650e692f0637d84e517821cd2644c4dd17920fdc4ce4c8786420a2a642c52b0e41320e09984cb1389320631986d298ff14cc25f86fb0aca2b14273813f0b1d31f64fd8bbb07bd31ee2998b5298f31b642e74c778dde1bc437a8a7d0b7e20cc48a88f9124216cc259850514be107c14385ed089a15cc222869100620fb4202801498eb150458b4c7389060692638c08b034931be26184da98db16a44b24c6b835206d42c74c698f92100a633c31306160a72632ca65035229fa631c6cd0bc9318654a85ab0ecd317e1a680da98bb0e2c1504c5b86560f341ef4c598106069262bc70d0b760a1c2f74c55845e1d8a629c781012a1d8c3db83371869314604a8c4f8f6e0cda400c65708a7114c4004c4d816e0522344c6890e6d312e19981e107c931260e88111028d311e10b86d2988b1234248858c9887050414f4c418b6618442e84c3f912e26724b6c0e712d92dae1c78b6b072130f60f0876c987710642f24c3985be11dc03b4c37810600fa61ac2a3042a0a82619c1d9028530c613b82a0985f021c2444c2d9222005c006801511252e3e6148b8e985719bc33c8c269853199c3398c27921a005c00680150031)) (q (ReplayFast.packedGroup 6 0x218a624c90d118e1ad4458845f08ba11542fc8e3d104a122c13589090c1e185448288eb047e33a4673889910c631244228d5f83fa036a624cabd04ce09ac131848b00a6357c07b8c4912aa343c70987d31bb6385271ec5f9069a226471e826b1212183c67489049c7b0d3444c83250bf208dc14e4ad1892e126424d896f071e0e444848261021a2b423ecc2371c7203dc1c246b5918e1ad442287d91202231c486874f18f6244271cc48b163625f468c85270a6e306a35ac90d0ea6243448083ab0d761d243a78915122238dc47e86b51c720faa71bc3ab19eb1c3c0968c9c8d6b159467a858e844f243435a82268d031bc411dc7411229089e340823b0c8e125c24d8e37120a182471e8909047e089c38685ed0b4a171a113c67b052602941458227077938f6482823f1466241271bc6810c8e243422e866b184622644888e3d118e38dc196848b0e8e240438f8e031a0222c271fc23f053d345620b88fc8d032434340845d1852374c68a887f1c7e22c433589051c8a24242fd85a70c8e171439284d512bd380e24c849b0e2227cc48a4d1590fe380c37986f71a29380e130890d0d0219ac482845d1852374c3238e370916126424d874712021c7c3928d5d0d961c5429b837d06fe2b7411a824713e625544588b9181a60e4a340c87f0c8e2434245845f0932115424d88991722098470188c71c8224443408e4714521c7c68c8725122a1c543a3890113e614dc4588cf3136e0cc468b4e47892e1bc43798915162a2422720c90d1722380c44c823b0c8e117422f8b8f0e82245437882611c820a0c1228e489c83245446388b107960e3c1b283bc9c770cc44ce4e038e9224543a78e0312213456484828311612e4644c890d172222644888d150c8e126424d8a290e7e245268acd151c76231a68ac64709161c94514871f1a32245438a87470e0e1c2448088fd1162251c29b8d010f0e0ca4198878097232434722890908ba117c7208b8e92cb0fe4475423b921a117422f8d1518522e445c78ca30c8e391c43f823b12ca19ec724496590fe191c4b24e49946624224b2c5f91a6e2592723ce411212391630b867a9c83191c6a9c24514653456323890d0932126c4888d53113238ec4638d151c8222c268ac48b1c8a0ca41988a290e4a1c7c68c89150e2a1d1c4808cad1a2939164cd891509161d1c680890085c30cb411b82e09c77191c71e4d539c7624347228d529c7b1d2471b4d538cd6191c71e89050b4e24443238497092a17ec2fe85c511d60fd4224806d108a354c0ad4e3d9c7a2412722c6b51219390e1b7810f072539064f98e369c7b2ee443f4e3b921a242471e8905122238ec71fc49b093227cc70189149c7b117c335860f194619ea71dc8b11222242448686471c7621fc30b8e3d122a1c4433d826113720f2c463875313f2240271ec49909361c1439f4e3b88be11542de8681121a0b3448480a505260a2c35a867a95a31c2c5684e3988ba117c22a820b03fa240429d88629c6f28a448a4b678a462d9a71ac7d50022002c053808b82ea022a719c5330e4938c657488889c5f03ec4254e2d909e31ec4934e2b870a0e5608189fa871b0e54362838c9c531e5c0f54e278e1a0a1c667814d073d389636786c1071d388e0778762979b2f345dd4ce38c12338a6ebc27d1bad388617f82f90c8e08ac2e34197832e222270fc24f060238763318e1c84bb0bfc338825c9c3b19dc00b4e1b911224bc70cc5ff1269385e35f871e9c2b01445694e139a22051468287809c23001c00887f4963f116c58f4e0f87ca0f841c2837d06662eec706c0fd13f5382e33a87289c1303ac5c64c9b99361782703cb611179381612189fa9c07191c5144e018a662c326ffc245070937f63a488bf0e9e22f4388875312e222d26fdc083060537e639c83150e6937de02781469beb1d3c45e4df387b603126f8c52313e137be16582f89bdb05ec1df4deb8c7e0ef26f4c20100f206926f3c6db077d379649983cb116d378e11e822f0ecd3786334865b1859377e2b284e51a3a106c02b87790fa537761d583a093db27b40f54ddb822610726ecca1512dd375e1bb85bb04962c0a6eac3670e0209ac1c94dd38ce2197c6164dd185a2197c34886449b9f05ec2904c798dc631e268fc7011a3d34460278d109a470d246914ccd8dd6333251ac70f146925d600789748d07011402385f08cf7125c24d85f086c719ec22d868286b70d6c04c836297c312445f04dcd86ce29ba6a2cbfb1a89351e30b8d46974712445d14d9b8df6366a4a2c703128932f63818cbc9b971bec39a4b9589222e52660c6ff198136ce12a8db29937124464d4ccd801633326d6c90b13392c061d68b00946b142451a4b798c262de2533c67114cd34963088d24990b1c546424a938dc236b22fec5fd1525362e30f8d8a9b0b187c6c24da58e122d02548c70f15212a662d98a98939b1bac4e645158e3214525e3c5b3178d2e466148b909a5f1c3c6d24d298c2a34a2615c6671a5d2f0e3758bc2985319946154c238cc230a25fecbfd18452d462dc8b5096ff22645bf48d7808e235a212c0470849108e02384229b9306940cf808302ee201a6dcc915001a36e264ac50b1929371e1f38317074a3716112828c9a13013c0258d089b87148c26b46358da6178c31a868e9b83169c2fe8ba887870b441e14dbf8226) (ReplayFast.packedGroup 6 0x1d1c48a8c51064a125c22f89090cf6315c38685ed04c21b5c14e822b0245117e58b852b097e105c272871109162c5c38f83df0a7a1ccc2f0862f0b4e200222ec8eb09361254113890d0d7a0c941a488990e22122c58b83e50a7a14ac5eb83df133634641e688b1133a02c405c845d1212105c300843488bb0a0c72242ed922224544638325092a126458b83e50a4607242d142b1933622c2109c0a31222126c24a8227121a009c35e821311620ac417688c706a621fc44c890108ab14cc58d42ed91322404192848b1a010ac64868027044e125424d86bd0146084c458834d06921d6443f82b116b62b04482822b1b690ac624c849b0e7d08ee09283a28427084c15889111c06240422e845f0932115424d87210a4614ec43182ed069a08ea176c87f014a026c22a889906b238e41f4801b18e10ac624c849b06a608ee4f987588427240448880e71c01028e0138227121a125424d86bd0e9e1d3448088c7064a028c60f8844824721fc113890d014a09841468a9919c6241206bc2690541028e486849b092a089c3a089150e9e231c3a686bd0d022404192848b08ba029404d845f08aa0f940f381df10c60f7c1e583cd177622c43d18371077a028c1ac82d919460eb411082bd00da035c47540a386e20ef45b688250146026c1a488dd10fe006c4fd837d06fe03bc6f140d79162029404d845f09360d6416c8293075a0acc1098c570fb636d413989090e1e241468a8b9a81131c3c542402782462444013874d1219009e48680d7024624440138089116208ec15882ec84770f2c11d42ed920225a442242b188aa117422f890101ae243409189110d0235344318027011222c41b383db044e1aec3a08915079632840868b6d0faa1fb4041810706060944017887f076225bc56881691212185428640899222089c24b8499011208ac1588d2f0e1e0bb448287770e52148c6f88845025a140c27d84bd0a12259426b47779202384c086812d108a1dc607d8a8e85db095c12787ec8563022448689010e8224541c388fd0aca0ac42c781e50ee10ac64868741122a159411583710d0217e4113882508ba0294051809b08be115429187290daa353425f8c2510c6139408683bd16da1f541d383a105da237413082b1051a00e443f8615034a0a7c47581c9085a16423b8c90111fa1594115858f03ce074c3b886d106f91dc62c6822b121a1a042738ab91622334c23585191789022648683710d76089c22e80a3013611541818777011200243b84777844e0bec166830301062db43f6445181762672013c0d7121a048c4888681004e2262116c0570eee1db2013c9010bf2122c24c849b045a22c42288905048a0df41c286cb0d9e274c2e486530c9627cc013891513f62a542b187390caf2eec31ac33119dd11462fc848b0c3a186c43f88eb046e25f41968aa907be0a7415181e703a60c4402689fb0ed908b61b38ac112fa091431a412381ae24340918899045a24042fc8d55120a187430d887f11d608dc1968e39009a0a8a116c5f9121a122c4ef8d55122a241430e861b10fe23ac62d823712fa0cb41b4836b07be0a8c1e78dba8247035c48682db024608b462884510cae1c1e08183848caf091c11e8635920a187443f445193be245451484750e22314c458890d0d76161c16d85f9044e209424b845d0146026c22f849908aa1c1c1bf83850d9e0da41b589fb045600143ff88050f4e18d4228852f0a26195c4318df90e6a08fc346887f04e60bec18186210bca020c475841711ba34bc47e46358fe21c4424586348e0f277c48a8a2908ea148c16d890d0916117422f84950932115408080ef01f614ac431884503fe168c28388fd18922a5440089fb1a261d9a31aca950c5a312439b8735079e15ba116c2db01ae24042998123824617e45c18901121a126424d8b0d0e4a1c8458b8a070d921c543898e03122a0df44588cad045a0f1c39f87050e0e242447e8635071609ac274887f082e1884475422d804a122c4db8a49045a085406988da9707277c5c14b7d96fa17da629c48b13be245438883cb13361ce439b8a29162e0f84316830b08ea144c5eb80b7133931463788747122931262fc862f0c5a1924482861b0c1e23ac65b890893bf1d1c486463589161c8450386c70d920e4c2f2863509c6202c2c786b583ce1e22116ccad092e122c1f083df12de079c1958909133a2c543278904821f09ac1c640d78bf22434463810f10fe187430b8621120a242447587490ea61d3c48a890112221c442d380d707fa08b2118c2511bf508b62458d9f13f60dfa06bc711162e149c2d386f3091633a41fe8d9f1aba1c7c4fd837d0da608d406b88da821f231c486810f0ea62402087c8c7121a043c3a78910821f312435a88b10dee26dc6af88450d6a22c42fc88c70dee24343a489150e223424088848b07a2043c14f829d00a6013c475877f0c2a186c3d88909120a0cdc3288a32821f17e448688c70e9224543888d0907a20444628810f03c6013c62e80bb13bd043e08781110bf224342458abf045a08c4629890500a6186c4754c5189160094605823917263142684c48b07260e3468883d107a635e46848c8f053e00940a24d5f921a231c35a88b11c7a357a709c49709321b5436c85029abf231c412845d08be11541b3853312a62c6c6af4ddb89c217926afc8991abe)))) (q (q (q (ReplayFast.packedGroup 6 0x39ba59ac96b116d2bc602f8c50959737c40bd86838aa6003202fc6f700be22d434186c39c9622f2341c5b305261bdc36186c50dd60df41158d650cea2f9c2eb852315e1017e73685b3166616fc35f86c50dde04b46e1805f166a23bc494860d124e0dfc34b860f162a2b2c34184150db225f4390871f09fa227426a86470afe258c7334b358b7e370c09685bd0d8a1bbc73a86d9166a13f42bf837f02020df44be8e4b04561fe4452893b10de258c4c289089ceb16f4362837d12fa392c11587f9153224ea02fc12d083e28d4641861114be2a045a884c9008a0a24143857f07e2029c02f800c9b871bac38d85b30b7a1b0c362837d12fa08ac3fc8a990bae228c1fa8dc317cd39ce4848e71820e016c737c1fb02c939b637a89171cd6392c48f4e6b8b7e1bd43a0891c9ccf1af4732c49d08612cce14989db166634564ff8c1e96670a4c1db89db0dee20ec37a88470b7e1bbc4278697162a345464e45bf8dea1bc44ed85bf10a624840968b331cd9398e1d581f505120e92599c6f113b6214c5998e6303fe21c436289529cc739ac378892b1cc624f2599c6f10dea24844ed88530b7e1bbc49e8c77111a2ccc284850711f224ac7328e671a0316cc30786eb1a020dcc14386e909de17ca63bc12d1c192cce3788c77166539ae37889db10a61bd449085bf025a39ac736ce0d111939ae3788b33966624ca734c97b121131de378893d13b6214c37a89210b7e04b42d9860f1c1a2234731892b18ee18343a6893f0de2276c42986f5124216fc09686bf0d8a0dfc56580e70db205943908a91009213544124e638de21bd449085bf0d8a1bbc73286670dd6340454c824f1cc534062d988330cce30ac3758a99007a201c6488d009ccf182c4994e658de2392c49f4e6392fa229a730cde307ee2a5272fc40f010e11fc0d24e5d88fe155272dc52318b107d610381f5014d182e11f860a9cb304ac0534e5780c230de0838c36939f1bac12989ce9cab005441f4e5389960fc2728c1fb014d393e0068015002e2032582c2d116093936002880895ff215457f88729c971afc4b84e498682252a351c283075a38e405386e50d46235a4bdc34f03f625ea723c6750bad391612b85d09c83041c1f94e3d850e17ca71ccd931319274613d89d09c6b095403c803e98ab1b141bf837d004a03bc62a4e1f820e016c0b64e1d80d2384a70bc069014d384e0fd816c9bf737ec4454e0d875a0a0c1d24ad995b20a6a305c6c10c1535f613084151af9380e082885c9bf71b0449888f7047e182e1fc860b0b9137c657c890891af17dc46b85ee9b77185c34b85f09b3f1a742dc85f69b2325fc15b4d698a96154c5d84d5f808a36ba6a7c6610bad2b2e35f86c506fa2b2c38f4d478dca0a0c2f98d9119dd345627b89f29a2724bc30388f49a2305ec65c4d0986e20e9a680c4cb0dd133be1ba8d6899c7003400a8017102932e600a800d002e22aa638ca8311ed314e2fa837c98a31bd43628b46989312942c64c1f8d8a0df25e2ca9b11352e0e210891b162a24725c0c74315db1d1c49d46158c2a2bb25acc60d11e92d1e4b58918966b010c02384fe96671b144b54aff8a9619945e74acb84562b2a57dc26107492bde1fa8436953708dc54d4ae58d2e17ba56bcb350c6221ca568c5930a2615c2565c6470ba12abe3238e16951f35141f04027804e38d24d8c02713612a160138e1c84bb009c12e4a7b804e387a52ec0271665292e0138cb89483009c6a34487804e121a51dc02714950d060138340801b009c0064015804e0052509c0271595277e0138aae93bb009c5c049d3804e2d62471c02711c5005e01380169337009c57f498d804e27724b2c02715ed258e0138b46929b009c5724915804e2bea1a1c027068524460138a12921b009c4c64909804e2902053c027014d2416013894c92030eec27e48fd810e0be45988039034912ae33b88fc80bf017c20384ab089d23f612b840b0bb123ae5bc8a5c91bb186420f8a3a818f031c06682be918f0c7c35448b18b72374244cc5230e5121fe0868c9c908b030c0374825882a10ca222c615096611123fccbfd114a19ac49d47f1808e26f2236c58f08da16423f6c10d0fb30dc41d147bf87f229ca3bbc6170eb51d66387837114f51aee130810d0749066e0fe819a8d030aac1f5467b868a036a2b7c41709c9126e10a89628933020c0d1449787ea286224ac52315ad04e61cf81390749122e1d581fd07d5117e2b28a1e88bb08fc6a743599c1a0e12176c0ef06fd0ac604181070349089e0738abc8427378c54a41238aca2662051c2250515026e08684ea804f026c42280a31222126c24a8227121a009c35e812312020ac444c8213118e0d4c3ec887e856324044228325069a307c4634213864a307a091c09b108a028c488849b092a089c48680270d7a0c9424587530e8e231c48a812311322c5c1f281e1039e0f7c5148d19079a1954295899c8247089c48684950936009c35e834910fe028c4888747122a1c443a988c718a2161c04d8845064a122c58b83e518b60f7c5148c4b08ea2f5c5dd87890f021fe429587870c5e18b439a856f097e1b4c052c7bf14a9026e051891109361254113890d004e1af419282130ea631443a388c7122a0bb4283850b11fa23ac22e82b109361254113890d0ea6231c43f809b0d7a02941ac82db0c1a) (ReplayFast.packedGroup 6 0x1c6420d846b1931155e2c7846d0a4a1e1c38b8c8b13ca18cc1e78cc70da5047e1c3811f0aae307c489888d11f221c449f81df130214ec54f83e1036e368c1958a4e983f35345e8cb6110dd0d661ac837c8aaf047c386838706e2155a0b7cbe702de11fc59945578aae2f366a688708aaf176c6a6850d10be2154430860d138221a42d986eb0dd213242ab8857065a08dc4be8aa918b60f7c14e836903ce2f322abc16f17ce11fc2ab4b21865a08dc55483df053a074c0f38311149d1f0e394866f0eb5047e286811f1226223447c860d138224cc3e1893f12e214cc59487250e261c5458d83f710011f0e3868d010eb5047e286812d0f86047c0ae8bf11819047e3e1870d0a1a04b408f86db0d862c840b08bd08f87047c386850d025a1b6c36186d913121f0c0ae8105020e2fc46c983ef08c2161428147c3825a333c09686eb16da307c40687f50ff61f0c30489c0983f1bac36d8007135e01e448081a504b62cd62a5855314e2003208fc50d025a047c0ae8105020e2cd2606cb6114f92fc63868d6e966b1c341b887d91b260a1c1f9411f966a057c0b0811f17a314340968ccf0e1a27ac286812d06e22d844878831112626bc00d80a900f206940ce851b0aaa11fc23d803f019e08ac1928c7d06f92eb61308bf0973319bc17f4b838aa602140d2411f966a057c286812d09be2db4667811e96d3183c3ad49c1847e0fe42e48765173216a42d58bac8ecb0fe43b28a868a2b0dc400389af00f20694291854b0aa600342dc89c1007a05bc12d8dd10eb505be615875a823f0dc43868387027a145462d8b690d960da41b58bd31706001c00d89af015201e40ce816f0ec627ec3c587811776047c2b481d303712e0e1f98045074d2da61b8897d06fa08ac11f8b69000e26bc03c8901034a16cc29189c096d31fdc4068e5f0b66391a28ac3710e1a21f443d87fb000e006c4d78079034a0674291854b0aa605bc5e785150c5616e465f89c1097a08ac26b837d07ee306a590c50d025a2c825a3cb6111252cd6286812d06e22c82599cc2b0cce103c01e8a9896431c341d041239232048c4344af19102048c42a4aeb8152029a565cdf90fae1cd2536c7d514fa0c94536893a955f0dc438687d512122abc0828e40955f01f40fd87d515f206742a5855302ee133c1f98cbf00192a1602d80a694fb0414083889294db1f541b889eb1126020c0d2819d02ea05ec2aa8b7704ba11ec18182ef121128760828107102927ae1b8812502ee03943618aea81ab03541b481031819276e205803e93831c3437489af097a016c03c8bd109ad24060fd8900935f1b144c480a69203016c03c87e3834a00fc2a9840c8d8b1c3414483a68d87057c1d046bf899604cc07283bb1a5d1a8e1ba84cb0266240407246318b7638f221ec02f007a112202fc05f0de610f44928a7d0e8e24d22dfc3ad193910f602f86f3126a1afc21e8971126d10f602f874114f9017e37b85bf087a017c21cc7471175017e21e85bf0dde017c14186310aee10e409683ad0a0e34e221cc5bf087a1d1c4ed884e80bf10f402f85bf0dea276c3778837110204b42bb85070871182e0bb80e4887b1bdc305843d0d85182e351863118ee10f44ed860a8d4710f402f86bf111625c4441463193b61bd4423805f11020eb42df86ef1c1a294c48e81290d46019c724443d887a1bdc2df874111751856122889c887b10f4735812d00be16fc7068741111110f64ed85bf0e82213a02fc05f0b7e1d2c21e86f70d86185402f85bf0dde0eac5298631025a37741d28e630dce09843a48a3516b21b141bf80e702c6012453682a08c631bd421e891f1c96245a30ac9db087a182e4288e4b109101fe2a9807f034915d600680171ca910f62df874500bf16fc37a86f313b61afc362805f087a15d42c385070a0a210430687430fc621422bac43d00be0a4c2ba86150c1626bc2848e4b1bf518562ba86f70d8615d421e805f0dea1bcc35f86c50c2a1424318892911de18343f1c37f18aa1c7c39087cb0fc611d426a841d08622874253463180be15d421e85bf1c9624ec34b8b1509e227ca30ac5b3087a017c2df89db0a1e107c30a884e8aeb10f402f86f71b8626bc31885090ae9182e4ed88491246142430588ee8c63370c14986f10d8a26bc1bf80e706fa08fc318810118a60dc453887d5077e2db45908acb101926be14989db1a2915d645b860b115910f602f85bf0dea1bcc4ed88471cda142c476860b170624620bcc55315f1017e02f81790b7e0a4c3a38197183d05e637786f70b7e2ccc578805f02f20a4c37a86f30d7e1b1421e83b1117a307c6b2823d045e15d4456860d12a621641bf81ff01ce03bc0b689550e4201243e984d5083a10ca2bac41f1a4a15d42b98a848aeb15dc20f86110ae613e45a88c79080a2ec221ec6ef0b7e05e42bb812d087326bc27d86e7138105e637a86c5123e2d1c37a86c512a621942df86f3183e08ac11b889b17062da437a843d02f215242a78ce282f32da421e86110b6607fc37a86ef155e31042ec86d9080a102467185750b4610e42f982870a4205e440a443d8c221a745a8866318ae1764204843d07de049408289ea95e3017c3a185be8d871b0c45a405f95e2017c59986f70d8a2cd409682930de21b141bf837d12fa08fc08085f5113e0dc43ea8b2116da39cc4064c51820e)) (q (ReplayFast.packedGroup 6 0x142446189c1166a23325e6c1ef03392cd6284812d06e226244bd8b350a96161259ac97b0aa6148c1b886eb08461c3c28186e3097a132426b8b8b07ea37ec16b8e3c92f71bac39486670eb50b6608f82d9008604940a7897b125623fc4418e891106249430188ff027a060c742889d12121f5457c8b35115525ee4bd8bcd05b204b44bd810d1cdb374473b497b85b205540a78125023e0e1c4bd8913111a24e473e88a70faa372453888070d07152c341497b85b204b4086897b1ba222024bdc37105b204b4086897b0a1a374462a497b870e04f4286842700ef060c73683cf079a0ef416180771ba2226a16cc11f05b224ac47f888312f63a264338e878fa234bc6b7cc5b1add25ee4958883124a180c41488ff027a060c73f8e85113a24244bd850c9d0b0cb45bd82371552316c1e78e8385463a0605889ec9cff0dc4387839d9cde38f216cc2d9179a0b641b883871226223408f89391cfa229c4198a2f12120efc538839d03f601f40bd815d034a154c6dc4e7d8c060cb45bd823715520a740e981e704d2293a739c3710e1e39061128e3c85b30dc472082d915e20b64720811f027a39ca73dc86b082e217a6b2c8fb10ca077c3e88a9f07c234bc6b24e738a1a109c4e3c3871cf639dc65f89c70aca30941c38bb71cbe1f542918e751c792ede24784bf0aca279439d87170e321a2c7398bb69cf739dc2b28cbf184a123c73ccd4d10d6398c42b4e779a9a21925dbc48f07c611b45db832b082e1f5a73ac6d50f8539ce0e981e71cd50b6616c8e6f877e08941de817b0daa0b5c00b866d0eb539b623b89e51b36159425f87170e32123c6128bb703a6079c62d8e6b998a1dbc3f5878f19a50b664c48e410a1a047c1c3813d05b2221c43e8881097e15942738e6310e628bc1ce887302ba057c4ab87fb000e029c4bdc97b0eb5398e65580d90f1e1e3432b8e629ccf0cc41f24e6399561cec1f0868b03ce1dba16cc11f05b2385c14683a49c2f0e9418e83bc976f0f8c236859106662eda6f5c0411c2d11de5bd889a85b3047c720850d05b211dc4c48a2f077e29c40bd8c2916cb1ca42a9875b08ce25ec0534957801e05dc5b280a685b3047c72082d908ef1b5471e42d982be05744c4850d070e04f41df8b6d077a05ec4ab83cd079e0ef416183bf02f62db40c1807715d60b5416c4077846e0cb4554897d05c20e1416f81e70d96040c23b8bd300ed2bae3fb8b8316fd0b661e683cf077a0b646f587290a46397c40a800715d631f272fcc45079e159454e8c250b1e334c0f3878d1775255e5bd89570fee0b54006866d1145255e5bd87f7000e228c053807912ae28b272dc6670c36174272acd4d10a939061b88e410e1e08961d382250779392e430885f138221a2720c11f1c81391e2a5819e9c831c3c71ec3a7077a38ae18e828c9bf719842e786450d5e1d6a6e8c5651849117e22f891e9b430f840ef8bd0965714d459547ed91921594141870d122a1b243f684e698af04346124b6985061c341d68dae823f047c0bc8c770a1924562b282830e1a1cd4342839f0dca235a0bcc3ad05061c340368619139208ac1be8365073d047e08f88cb02f214566a6885a89df07746d04179823e232c46a88c50bb60e1c09e8179118614244648565197e309420d87cb0fa61e4406c81a90366315c48a4179823e232c46a887716c2234c46284270c1a270428688cd0e1a04b41b886c30b661bac37484cb09de05e4022828707e2041c28a41798b662da42f9411f823e05e26e1c8670fa234bc6b7cd3507ca0f846b2c333177534d60e581db0ed934be6f183588fa30dac69a41799256220c0bc886715c604042918541070a24a411f823712462f9c44e41799106316c47f870d0bb60e1c09e81790a1a245c21387d107ca0f8419983cf17762e843c680d916451f460c18c5b11fe176c09e8d2f13da02a419980ab0fa12eae11b897d1a320e14536c36906d62eaa4f5c1030ecd1f461b8882912120ef444e82c3046e0b7a0bcc1831052220c47f8387027a137c096850911de1f441f28aa9113a1f541b886c3074205740bc8a6d13d62c5c72d88aa82f320a40bc89088fa3183462d8d2f13da0ccc02880b9186a0a8421a8277083a1f443d34d2f98b60f3c0d68bd70e76285438b837f06fa1a340778de3100905e61b883bf14e20e840bd815d02f232e248ac58f08da14943c3411f823e142421385db070e04f448a8bcd138f32ac6a689c710c9245608f8509084e176c1c3813d122a34bc489888d127e14cc4b88b0d1652281c39287130e2a084e077847304260df2697ccab1a5d34e629385370c5a1f5a697cb61138e247a48ac11f122a20cc4468d2f07ca0cb449e8e69114d34be4898427070e04f40e981e71a0234564538833121225ec49e4d01865a08dc4be83df070a0da41b58a4f02061d7c188877300ae0a6a48accab0a12109c2ed8387027a245444089c78aca32fc612841b138e0362655c3cf19550366669811b01b20dfa48acc5b0a12109c2ed8d0107ca0f8419983cf1742245465f8c7c9a03316c21381d303ce2e8465f8c5518f932fe2b28cca9743123c5d04c7d91f6226c3b682371c5625f262bc71713c924561b885090e1a31542b28c250b1e043429183a7074201140ae8915155d31563ea891d12f6314e484800f000e20524c0c56513ca366c588858d0e2e) (ReplayFast.packedGroup 6 0x28404b81ef02ca0e9c6b58072815b02b4495811f04261d6421283ad1a9a14344388399029e041c08289b3100d0e6603683ad032604a41cc839b087926ee12582b70ad70ce41a380a6887b20cc1af82bf068224f21ccc06d032604941d683990fb6201a1ccc83306be24f4094806d075a0d0415f82c1073210f425b898c86bf188449e4193875a16fc0b1818783de3a3a0acc27f056d02b60c988cb11fe047c4928213075a3a5c086812d024a04a40a78159084a245c6c884bf184a15ac2b6835f10ce04043e8837f070a26ec36583690052361c3b38b190f2634d40b883e5015a061a1afc3ad05a620a42fc85fb124627446d988aa85a70dc40c188cb105223fc1d68387027a34e4455827b1602227475183cd0fb61b7475282b704520c941a082d307ca0d7c05489ec9d4b08841de4ea387c20f7c05b832913d934e60c188290526006c75183cd0e661cc46d989230b4e1b4c2f1836906d634e26d9c4091c6a36cc1a08d849d4723fc1f083df064a02dc6c289ed1246169c69e4d91922e20a44778601082e13a436886cd0bca249c13083411b213a5e47f892505260e1c3ac89171d2e039c2868427137612fc26c87eb1d4229e443387d10a5a0dfc1c286cb0d9e0da40148d870ece25543b18a950f921e84343840304e617ec2f14a79820e29e2750c3ad13653a5e48b882911fe0eb4286806d02c612fc0e489b51d26219c0808ae307ca26ec1bf83850fd614b419280290d9e27ec11583a505822a5413085f90d0e178a749c5bf1d2533563998cd5074934e63b187a104e529e608288aa8327084c08f81931a72157c2b288c90e1e04b428484230a061b9c53c4d39832634e4086812d184a232269cc1931d2e216c69c8ea095f713943668afb0bc93a8659588c89d2f064c10983ad1a72143403689b3074a09fc40e8e9f10ba041474b4e9f80c2041c74bc5bf02c63a4e0f780a69a731d6410947b78d0e322a277c711162e365c5148df91a7106561ac822b056e098413d85e3102a16bc0ca445188a2241c479891b10d6077c3e883e509ce32ac1f084ef0da20f345dd809506fe0df43db80fd1b120cd2228c52909ce13ac36484c5091e39ec39c87351b0e077c1e7868707ca164423684508a5323b443281df09de32ac1f083cd0a51282e1e680bb198a282c4ce452988da2fec4328cc50f1214a439a868715b9315e20b84328b7f019c0fd81628327064c7498509183e39b42b28c570b7d39b65b0891e8b7f084c2df806d075a26d44d98c0d02c625960f78e508b7f2d8441841938326043474985091cda084c1d68e930326010c09281290a1204340aa8d7b0dc2053c74b8565075a3a744b285bf0eb53a5e74b8c25014e3a761df83bd02f60b4c16a8ce31706205274dcdd1123535ee74d8565075a36ac6bd80a69d370eb474b8e999b56029a74bcc251af724742dfc06d0c420d0451689e1058200d440a41938b7e084c749806d0a120eb4149811f070e04f40c98e771d22159425f8d7b079e39e40e481e703be058c43080e717760dfc3c6836b0236139a73cce77097e15946a6886109ce163c73c85231ce935ee25f85651af6074c0f381df10c2139c39c873b0d1639aa6bdc4bf0aca163c2c885351af6118e05d83e2832716fc1098e9300da0eb41d289e916da3a3c0fd8163020e1b84022827b08c60ef41df8ca3032639d274ac387136a029c00780070022208c40a8565097e163c2918e7509ce398c3fb45bf8b7e084a747ca531d1d35ee2b2886109ce1ce439d83e308da398c38b87190d1635ec19a498f897a1b244c785029d270dc47494b958e6e361c3438b949d27084c1d680890a193a466a6886a9d1f26d40534a79825a1c3c53c4ba98b4e2ea2746c66b12c60c0a744c49f0b1938ae5b089369b870dc41de839f073b0c746e242d986e20e72109c2d9042623544658b1f96c2234a547c0b916e5084e16c811f042624ac49288ff110624a43888d871b8624ac44189250c0623fc09e81831d0a22743ea8a8f122e23fc30181831d0a22743888d870e3e2c5c23a8829070e12fc2958b1f0ada303c3998e2b1cc302a44844e2b9b0e303c3018bbb133a27b42d683e50da6178c4fd82950e0d303e1ef83e1066627b258fcb170a561c4457e8735143e0f3c58f4a8f86e21c3c0968e3c8a770eec0cf421385b2084c60f888d127e21c40ef853b153e1f446978a8e84270b64109888d16ef2d8444546bf8f1a0362109c2d9023e1afc1094b359a3a0a8a58fc687154b1e1c361c78b01b1084e3618913127e24844b88533161a1b2c38987151622084c39246c3870e04f45b08937123e243c418845f0aca32fc7318bb7114a397c3ea852314fa37c235fc50905b21afc489893f11f225c42998b0d0d961c4c38a8b2901de39841be46bf85b22d8408f850913162cd4487850911ee27044988423025a1c3c1b887d50d8629f435f88930106095c0d2819d163e05ec00683a716ee38ac5524b35825a1c3c5b08371114a0cb411b8c0e85b30b6459a885b1a9a232a59ac2d910ee047c4678603027a2cd44648cc3919623542b2818310ee233c1c38c25021a07a42918cc3112239d47444e8b991617743694e8986e21f5471e4cc39196149429885230c06231411b897b119a31b44d18a950802135466141e9953a163c2c68c6b19a602e43c6879703d12cd64658877118a))) (q (q (ReplayFast.packedGroup 6 0x79c63e411f8e1a1f543138043024a054c5578909102a315436c86eb023e2402313ca2f0faa0dc44c48627102a003c4ab81fb135d189e1b88009000e26bc1cc8c508a4f0dc44c4870f025a1a8c73f894d0d8a011c05381fb02ca016c66783ee80e701cc46585271106180c47f813d1d0e219c7428a790faa2272293c8830c0623fc09e8e8710ce3a1444e8463041e24a2231c829162e148c6f8420f9052242457c854b0aa629c465c40c98fa234ba039c0c910ee083c039443b8e1e04b4525808902d210ec2114073819202b40398371011223242b283710112232440e8c25021a059c0e4858f0a6a216c4f483c48883077c5fd8396819301cc67a80c9070e04f4220887d15e2220408381050aca287c3fd8e630faa21ca220c0e7027a01dc6b28a1d0faa2efc44d443b80c633ba064cd4d015a01cc06443c586e205a40b38e170186029a064c3710112032442a88811312159465f8c25082e043443d81691c2e37aa064c37101120e1c09e860300ee39dc064816702da010c0928049178a0e6648487d500b620521cbc1df0aca0f9465583e10b2211b44a18a0a85b31c442b28b170a6e149c6c38d9719561a1c4ce81e707ca0a1605d859084b7077c1f083e50666359c4878e0f177608f469f8d2e829b0cb411b8aa9029a0a8a112c32d046e2aa456c814d83922cf2039c073029a21dc107c51501ce041c082885d0faa2efc448414d80e605341b8820f16c235344458855020e041473787fa841f01cc0a685db070e04f46a68077041e39cc432420f827a0e1c03b8b6106e201cc0a68225041e39bc50e422581ce29f4109c7d5177e2292107c70f0bb60b620f4c52312f501ce03981e9021a04b46e888c883d301cc2ed813d0a2a0e1c0c1820f119215946128cc303d214cc469420f8e1e0b6458f40cb86e23902039c0730aca12fc59d8073027a032c2b284df0bb6307c65f8999082e0dc44e38854819701cc06586d50dc232fc20b848f16c215946128183070e04f4731807710f621cc4458a2f14e20efc4c48e7502f6154c57f8b6480ef32fc2478565184a12fc5db83cf079a397c03b85310a4a083c68e8e6b0f6e2672107c5250a62180c20b848f0aca0a8c150823f047a177c39a8717174a2a543c887c719a62fe2065c07316c2176c0658398837f118c2c840cb827a0e1c65f848f0aca30940568bb70c0601dc0658a6b02c9053e3c582650ec5032e02482a104c2342203bc3cf06661afc5dd40738bb601cc44088fb1cee180c73680c906e2032c0868125072e0efc0bd84cf023e01dc476814f1382246466686eb12f6205437485530b6a003203bce7706e20e1c09e842718aa01da0a7c6270c521bac33686e90b6a338a08fc371077e05ec1de8221102a00d40d28553001a29c4321825b0dd61ba2065c8811cda39dc1b88989019202b40b2804116da39bc74e8a85102903260e481fb1552226c3ea8c52813b158c6034073825a1c3c2ed8073013a0dc405083a7044a0a3204ec09d019604b438780ad0d462d846a6886f10aa21b408f81650392083c55480c9017e34e442b411f8bb604b438780ad129a0a1421140cb8bb604b438780ad129a108c02386a3050a059410780990196113c01e8c91029d0276096870f0bb602b404e80a1023e108c2208165037e06ec27e86e70789047e096870f015a2a4427d86e70ff9027604e870f015a1a8c09685db129a108c21d844102ca072410780c9017e00fc1f785f91a9a21544368aa90c36215c43482cd0b4e388204ec70f015a1a8c09685db0426027405087ff084611040b281bf09fa1b9c36c811f074e087c1f947ff813a1c3c351812d09f62c640df802f02c9084e38780ad0d4604b42ed894d084611040b2820f01320dc40a7c70f12e6047e38785db00160a341d34073815a047c3ff814f042601ca6b5c6e719de2a42109c5db0e1e04b40248b61042511f62d385fb0bc910f637585d4842702841b883a704c20a343ea8e6f114a222c1968237053501ce05685db00e6053c38786a30509053e23e80ad0bb601cc38786a3025a05940f781fb129a011c053814f137a33bc109414f8e1e253402380a706e20e9c18c831d039235ac0a7808305f1053e00d8ad7029e22142fd843c829f180c554814f113d35ae204803f031a0efa69cc66f060511f605685db00e61c3c351812d08fa01040318b1919de25ce4b983ee963304b43878a910dce0fc44b9c21f074d0a16031812d0e1e02b44a682851bd511f62ed80730e1e1a8c0968165039207bc0fd894d008e029c38782850e1e00f4227849d0b22157c27e86e30db2132423e890904b511f62e7847d1b02196c00647ff8bb604b438784150ffd047e05685db00e61c3c096811f08821ffe548894d09f61b9c05087fd87760f161d38dc50789047e05685db00e61c3c351812d02ca07bc0fd894d008e029c08f828599de0fbc109c285074d047e387894d008e029c21d8415039217e400d811f0b7a084c01f808315ae10f62ed8b61029e2aa41ccc2d91115084e2de801b0456096c16d814f8b4e2d8451985e113462fec34383ff0cb21ffc3fe89fb0ec21c644b9411f8e1e253421d8047029e00fc041811f110a2aa444f411f8c36047a0a7c5db006a053c12d862516c20b6c4b1893117fa0b2c17f414f8c36095c08fc8891552228a039c12d0e1e108c548894d0dce) (ReplayFast.packedGroup 6 0x47c0c38b1e832b28242c741518e1e05420c3c11f00e6061c63b83ad1cda38340868194830f047c60f811f030e01cc1d680ad05b20104033806d078a04344da80a703de059c4d98c0c85b3047c0c38e6d073204342b282d91c550f1673685651d36149c1e24399823e110403983ad015a0e64008886a8883047c0c38073015a1102228c16d03f63a62220ce6d0aca0eb47158527078a01b4220810d05b3117c275848f05b111061d689bf07310f165b088f6873330340b4418780e602b43878151183d047e03983ad023e061c63b87ec830f01cc05688cf0eb2232428a856516860eb42b28527118601b40b581fb030d06562b284e70d9224520a5c2830e1a184c5bc89c8823f01cc5b4814b0dd61b5436d8073075a02b40ca852910c204b408f83a3082a098423e419582961bac36a86db00e602b40a881950aca1b541d686db072f3084612425b820a20320cac919075a364c2288dab11da26241fc80a709de019c0fd87d5143a05b20a8c3ad087604143fe414b832a1c3c0a58073075a05440368e770aca02b41c3813d1cf2334461241519cee3a44220825a829706540a8870f00e6052c03683ad015a0e5c74d810d105a21aa1cbc14b12021c3c039814b00da10940568c5509de0fd422586211239052e3878073075a02b40a5891b11e60fe474d89a1021a27a407383c5008205a20a5c073072e1594612810d029621fa1cbc70f00e60eb405688ed02960fe43f8887f09de010c3ea8a1d073105460ca870f084a01cc1d680ad02a201b43f88811015a01cc1d6806d0fe21c3c36e8901072d2046496861f08962744204881092031594039806d120105460ca870f02a224b448d88f30aca07a435f415180e6250c0a5c06700821c3c37083ad1312029c4da810d024a052c0a88dd11d39250e38786dd00e60eb405687f1072e1594480cc25021a21fe03983ad015a05ac0fd81c90e1e1b8409e89891d2921ae370898902d6385c7284397923225ec2a5855319c619843ad861d1612274440a419580e60eb40ca839710c339dc3ffc56510fe30921cbc073075a065409680ad0fb209841cb811f082a11f623e8e90832b01cc0ca806d075a357c056886088a30eb403687f10ffd065603983ad1abe02b4211811f032a01cc1d680ad1abe1142277c91b154e226a228c3ad06e236ac4c480a700ce07ec3f8816d020e1f6c1f9439780e60eb46af80ad09de11443ac842510d624b44818869072e2462435c06d075a187c4e8844b081226f46488125074114a66a6886888a301cc1d68d5f015a108c08f8195832a0eb414983710aca11420cac3ad11da246c47d88650c022a7c0ef87d1064a0f8429483710e6626341d080a900ce04940ca8bba88a3308422844ef80e60eb46af80ad09de01b4430c7f10ffa1ffe1b88dab1312029c0fd816b021a35ea3fec3ad025a10ec08f89bf020e0fba361c3ad00da1fc430f89d1137a1b0c0838425037a36ca3f8c125020a05a2361c43b023e041c08287f089df01cc1d680ad0846047c2778919125a23c42b285278c02105c04d451f84a618744ec8a670ab6018420744ef815a01cc3ad861d075a0dc46d58d931312029c1a0806703f62784160816b04aa04941f94463801a103a12dce7b197d026e04d8afa841f12dc226411f825a292a039c11f110601cc49488ff162e31d4295853d10ce2eac44e87d514f2118a039c11f00e6249405688cb11061c3447f813d1d0e219c1b8825b09de22743ea8a79041d13be43388cb110623fc7428b4f0b661bac4bd8b6d0dd2152c267425b9196220c47f8e8710ce04f429387fd14f223bc3ea860d1d0a2272109cd1d0541047e08f8b1f023e14541b8811f103a01cc46780ad042623242b28c25021a26bc738825b020a389c42e425b83f63094086816500d202f446181a50a461afa109c371131221dc38688c5025a149c3fe894d01ce041c08288c307de18343ea89c11122233411b897b0a462ae2091c51f099d047e0918073110e047c6a68855020e04141b88e270ff5048e08f812304b62f440738b6104263032091c4ef023e039c03986c31d2239dc2b289a113320fd46088123185621b2361c107020a1b0c3ff80e7097e1364291897b020a041c1b880e71822389c40647ff86e2389c50e46c386e23a6c408810d1cdd13be08f80e709de35344308c5b19e20dfc6558ce1070913be1b8812d0e1e047c0568107020a26244a68e6f07dd08965bd88a0823f047c03982251102159436184ef11151b0e08f822511020dc42b2887d00e6221c0568387027a2bc465f84bf143e04344c486c50d8621ec20d8deb0f961f4c0b287910392155a361c565143e21f435f85230a6214944bd888507f2181c4d080ef020631842e482350ec632ac36146bf897e14645884225823e2ddc05685271ca9047e6a6811f0aca0e1c09e8cbf143e123c6558c5b01b21e3c678876e823f0dc403980ad023e21ac432870d025a089442b8bd10d7e1ff6096837115021f1e1dd83be8d7f217c3068e4b08ef1bac0b7c16f0eb5047e1b88073015a1afc08f89890112246c3868d93078a049423b839986e2022448483991c251afe7368371015a1c3c09686a30c4e08945b086be8f6f34dc2e446bf86e21b1441888a50faa224c0418e71014e190e0ba8bcc8c4f04b4739411f8a4e246c08f8477913611dc55483cf079a)) (q (ReplayFast.packedGroup 6 0x106c3e6880508a105be4db826704c22dd44678a49118a060c28688c309be18344e088cd02a2234c388853313f22bf439b8c6b0c5a1a145d184690b26105470a8b7282a32314461860d138223343758b75119e26dc1318a4902a205bc4484151846e257407781030ec625ec3c58476829b05340a885090b13109c2ed807306be33dc45944778a4631ac08e4289847e0fe455e87650b9203bc08185310a4a1b1c5e98c6082a301cc0a68cf7029f22bc4568b6116f618344e088bd111e11dc45b414d80e604f40a684270a12053c0a8835e829f053c48d4225916601dc45c414d931601cc2ab850d09be04f41448225029a38aa144c14d120e23cc4e0892c844b04f40a6890711e6089452489b717ce099c13185230003368c63587810eda0a243c680010239155e45788ad16c2262c45e89c1117622dc5bd86670dd625ec447866d1ad216d41688dfb0c8a103c3578e4489df05ec723421f8be617b410f8c8688fb02e44f6447984d6180c6ec810f1c4a2e1a22fcb331856154c639414b879609ac4b78dd9021e25241b6836f036a1a2c08e878b0f1e052c3b14285816e0a12228c56513ca285439d8717071e099c3464441974610c221dc3f90b9a1d942e484750a4a1b1c2d485ab1c4a2a5439b83130f4609d21e2c41b17421f2c3e981e70f22155a1cdc38f0722045c68743998d0a09842f8435f997e2794247841b0e2e1c644c087cb0a621e1a182c0830fc50b66521873b0e2e124c5c242cf88021722164c083034a067401f851b1cb90a263b18c8f09860e4406984d88453227c1fc8894832b1b4c39785e28327159443a83cb14861b2c1c78cbf030f177c39d41518aca27946cd8a150d9225bc5db84e6829f04f40a785091166220430183cb0299053e456887b0796262c0a6c26b12de043c4a4836f142a124c3458569023a1e2c3c78c8f02971dbc1998c0a823f132c30540c7848a34ca056cdc1126501ce06383ad00e624ac489811f0e1a0a0c63b8921015a01b447c8421195e24cc30383f915122c4407781030a621494630893d0b92185c1158da6815b01cc05680c7023e31dc490892b1a9a21c41d687f1029624cc0a680e7151205e447c414d815a01cc4198a411279047e039892b1a9a21c406383ad1066244c0568387027a24e40a88921097e047c024806d11f2180420b84e5164610d42b3810d0b12128c26c80e719a6059c3c78e93060a1dba08fc073015a031c46a892b1a9a21c40a88921097e24e41d687f1023e148c299893f029a039c08388071602229c4bd8dff126505361d68833032605b40de810d039207ec27480a7082e09fc47c835f057e0c941f2411f897e2c4426c80e707ea05a40b6810d039213a42c984150852127422388f8818f01cc46a892b111a244c0568387027a3534438814f023e031c0a68427045201a4039892b1a9a21c41cc88a6829b012449088d511f210843068a9b122618344e08933097e353443888a7030e053426c80e70732026404b81fb00b6255c40340c792260e1c09e80c7084e0654114caa919e2074c68041959a9a345443840c7924235344388913070e23e4210860d13822c8449985b30e1a20cc4538187153a2c4407383f5018e0534403812502ca07bc0fd80a7127a0a2430785f2829b16cc3868373050e093c31882290bee183c16482cf0d51047e386892b025a047c0a6841f129a07bc667880700c6041c0b2414d825a2354446891311f218344e0814d114e0654220883300b624220a6c23719ba05320cac933025a1c3445381870882041c063816507ea07240ca84d6829f01cc46a892b1a9a21c44468833122602b41c3813d127239f4453839b0e1e248416c814f11f201a4484439b80e60e1c46a888d1256244c49c8e7d114e353443880ad027a0f1421d892105b2053c47c8063114e0e6c3ea8125100d10ee21d811f020e11063ea8806878b0e1c03988d5111a24ac48989391cfa02b409e86271242053c47c82d902ae018c1cdc8a70faa201c1ba8e3c873320cc48442d9827a0e1c44689391242053c47c84bf084a23544898e7d114e353443888330faa0b64499823f13460fd42258e690c490b6645385bd01b2201c092810502ca07240c3859309ae127464f41878a4614cc5f4893e829f12fc4898603082e15842728b230ace061c1fb83fb029e0b4e1b582ec829f2b1c08d814f0bc9061e58885890861047e08286a281b31024063c257186d01ce03980ad023e031c63b8187122e0a0c38680d910ce05e44778421195e34b449140d98e1a0eb406c87db14f1061e141870d075a01840c381250fb622aa0c3c70d17e20e8c1ba88aa81b320a41d681bd08a1031e08f80c710ce249446588ff00e60a4c1c387d102022b8c1bf83850a7e14b436586cf0da20da46c384db00521d7c4aa800513f61e6c56e87a71a6a1a1c13983e507c2178c5dd85fb06620922063c0ad00e60544212811f122e249441483ad097e0b642b680d900da061c09482d312461b0c30f839b057e1134225834108f2031c25d42d380da061c0948829075a17ec16980e714f20e1413d89bb0c290b4e036818702520eb43f882d281b302b4039811f11960b642b684bf03060eb41c3813d11de180420b84e9021a33540c38049086a0f8406c80b90f1a38a20c3c3ad030d0b661d68527143e23bc086806d030f05a47508a78823f) (q (ReplayFast.packedGroup 6 0xf2c681818709be09846a68857112e32841498241113e08a432c8235092a1a8c450845908ca13242a58dcf0e5213c433e87770d5a17c2120c8951122353442b88971a063284120897b0ad2148c2a983c51b4604743c7876f0eb609c459988a0830f143444d84270aca32fc0c3835e804f22446a688570b12225c0ae815f09de0584681826119420f2c03b8293027a137c284816f112a117c44f82290cb208ac11a86a30daa1b6428188a111461b542778a270c2e0aec6938355004e2baa281c4df021a176c13884230002140c291853a8d47137c130889711221254450870b0eb619b430b8d2716fd125613885fd092a000232cc6070d85117e44a88911a9a215c44b8d0319421bac120897b0ad2148c1e28da3023a1e3c3b7875b04e2117c450463584a636d22c4c073103601dc6a6858910b2223c3ea8b6d10f209440838083146e35a40d28af903de182c053461582aa057c749860b867237ba2c4c8a9115e353442c8cab0aae0f345b685891bca09141be838506d20dac08185cd8ec618d43c0458992f635a42da86610eb618744e68b09049a21e22abccab07be0f8419483310eda1e042ab85310b16331439c455795c2040c711847993f608cc1be414b8796180c23c814a80ef01dc3d145158c0a105c63144a18aca0f2c52186cb0d921c5c38c838f128e139439d85910626177c24cc68d0fae202c250878888d310242ec43c581de2e320eec3670da6340c1388cc483130de44b34171936e32fc6be873a821f0de40bb83c3002903565f3854b0aa6020c12b8a37001901de06a810f00ed054616580a6815f14d408087ed09b21e4c3b684c303ba05c42c980af0311043e0c1851480ef035403988771152231403b813d021e0f4c1e88151119a18241e285ed0ac61cc4234418b84d6062a234c367047e2af4077810309a6135c36983ff18c10f1630488c50a62149411f8abd01de040c144c4d518c217220a8c0d500e622a403b8877021e0f441e9885b118a04f40a785ed0aca23240b78b1f0dd625ec2a5855317161d6c2da807310ee207445483c51cb632c45968890829f148c2998614821f01cc454813d029e233430481510abe1594464810f119e053414488c282a318244628739142a1b1c38b838f07220894133826302a2045c08c8955174a17b20a8cafd11a628541c8810d1bb2233c46483bb02a1053e03988a9027a053c58f8073115204f42b288c90abe2dd4467814d02a1053e4628afd142a234c1c7839104ce25ec2918c6b0bd903566a680d5029e2152120c3cb0e76124c12044538b4e17ec2b189a307f20ffc1678737172a1a1c22981e706620f8a167c7170e5a326a120c3cb0e72285439d86c90e2e1c641c7897b0626148c2c6858f09ae11ac35a8adc821f169c2ff826b021e043427d84150bc9089612082ce83270a846058056829b107c540810d08d1035606a83cb00e605340a788810aca064c1af8a430e2e1c644db86bf0e760c4c29887d6829b05340a78b76829b035403983b1079601dc09e814f194205bc086814d0c1621ec2e687d50ff6041c112414d936e098426f86eb12f6053452f85230aa6152c4438c6b179e09bc2da875b1cb608ac4ae80ef0206388c3c5811c88d31c2c1c6839104c21b2c50a87370abe1a145be43bb950227141dd86e7077d08960318168837b041c24c414f8d46035206cc06301b103560398859037a137c5b088bd029e2db406a414f827a01cc43a82250b12053a0dec0731c0e01cc45988590aae05bc06ac07310ea206c4578077076211a432c88b7047e035444787d510f2018c08381bd02da387405382cb077a0f0436d818f0f85196640d88af0dd625ec6b485b50eb6396c1158cb101aa223a2abc0730aae22ca229ca3313460ffc22986588fc71b846d4455780e621d440d807707622dec44787d5029e05bc43c8063020e020c0de8e1d02da029c0e482cb07c622ec1928b9882df04140b7414f90ea053c2ab40778fc6232c441807710ce23fc74347f18666076c1f147e380ee1f8c28a47ed82022ae426c84c31bc51f8e03b87e31ca91ad60e986b48fc701dc35180731a9a216203bc0770f47232c03988b511061a8e1e58cf681ab2aa41be838503ce035203bc0770d462dda361c9a308751a8e039807710ee1b0c43a83cb0d451b0e43a83cb084e1424440819306bd1a8e0398875149226dc09e850d10f6137c0a6860b910a17343ea860b020e04143fd460b8faa181c43b816f0ff6001c041860b15f206940d181c903de05ec1f180a7064a0b2c12e88888c17148c2a9854b0eca2f3c1158a368b9b2b5c560414d90f621dc43e86eb12f6148c2a9875b1666221c1378271000101de03b814d00e622a41e883d3118a060c09e85cd084e14244648565184a0e2c2f685230c1614cc466861592f6234a305c4bf0c1208fc55e8e3f020613544d18dde8bdb163c547858c8b9b01cc45483c5163d11de0838e0282df0de40b743c5918a230c30689c1119a20743758b6d12f6154c2a58b8b0b6a2cb444887d505a232c442e8dfb006e28da03bc14d00e60f2c45783cd079e04f423484270a1222cc2b284bf00ee32fc1e28c2488d30f2c5b088bd115e0f341e788ad0c1a270445b897b0a4635a46d1862b17763224077810308a3378c6ad416f824e047a0a6c073027a05344548b7502de109c28488c9197e) (ReplayFast.packedGroup 6 0x5bc3ea8b4682e30944164415182f6152c0de4027839207bc1f180a7064a37ba000c0270b120d9c4628077027a05c41e983d10002159425f8b2b143e32fc08b85ed02a214c4292814f11222334114824518c2257436984d50e2e268c2e48a950c0e2e7a000c0270b1200040b883d107a60d9c4628077052604f4136889102a214d408083c512ba26a45e484d9045600a436486cd04e2233411a83ff0b861b5c4aa87670ec60e4c56e87ad0f420b1413a86870c7105463ea881d10b62db4294885d020e09bc29187c3037a2be436d817502a20ef2137c25100c2216c0838083007e0fd451b88c5027a17b426b855f097a09bc2038b8b02f6152c290426f84a201840838083007e103453388d084db3534464817107a20f4c1b3881d118a01dc149813d10b60b3c4668229048a257413680ef09aa148c298852509a2268c63088cf0da617242e58cc50c0e191c05488c311a21ca41dd8a271cb109b612288c907a20f4c1b388c50bda157c399873104de07a41c988c3021a09b2167c36700ee1bac4bd84950a96154c1be88c3171608ac30f85b50cc21742137c3c511920d9c114824503d2230c13789550ec61f4c3d08419048209d2137c26f0436233c369870b083e12f427c426d89f62a0420a88cf048317ec55541e98c0e1d920b8c8c500ee0a4c09e89b7149207a42b28b2b197e279408c873b0d4605c42ef87170626230c2fc88cf0bda184c5d288cd0f5210ec10a827483d329244db88c500ee04f40f4824104da14d408083c512ba26a401486d684db22441b388c510b614a4466822905da1b5a120c3671a3507a64648a4906ce0bac4bc88cc830f07741b3837f0206061a0dfc73b062606fa0eec3cb0aca0774664411594ce1d6a013c5890796000403b813d1942340c361810d004e155c0ee889b1cee1f545b68503022a287440a818700c20944041852302ca28dc0d181c902f60f8c0068325154507761e586c30aca12841828947197e1cec0f3841706260b62013c5891942043400080270db61b5436c87c709f906fe3618ba50f721ad41f182850669009e26f858900ee04f40138503022a061c29187c2830f0f2c3618d0319420f14635811d0dae1e3c136876f03ce0f8c05dc0bb0b250456081877712b9009e26f8589194204341e586c31a060d9c0008077052604f40f4842700da009c0c3889f077622842fd85a704de08a436b80ef098604543f581dd0da6079c16781be8453040c65241e987961b0c6818ca103d2061c44f8229112a181c3c98659048e1afa0f4c1e907961b0c6818ca1078a31ac2ab88950482227c3038a87020614ea182c3cb0aca0d7c65f873b142a177c1c740018002162403b813d060a23142fe850d119201b42b28b2b197e287c42d86a302320f442f685230faa2db442e8251020e020c0de803f146e05ec2038b8a8bfb231416d836700ee0a4c09e84df0a12230c1be822b04e223341fc8a8d046a091c42d8793000a1b5c3d38a4907260f4413a87d516da17f442e8647010626b4181479381de31ba36bc9550ed21d8c3c7811d012202346358d790e2e2e92138c6750a52216c08089a907ea09c42ec45298cea094c5f2854b0aa62e2c2da8528860b01dc182850d00da109c2c483cb06ce000468186c304c2009c3ce895d0eee1e4c73b86d70f471f5450e479d9a0609841e586c3084e0d9c07381030dae1e4e250835f128e079c51846d780da39dc3ea8b6d102a0944041803f146e110c20382bd19c6057c27740278c3e009a294c9cd0eb50c1628484df0b12000403b813d1a9a3284681810d04c2140c56087770a52217c18287d516da041c3fa45298456340c65082db052604f436b80d101de130c26d83f507f214a43ea8e5710191dde00d82470a521f545b6880c8daf08541e586c30d7e0014303879f04911b0e24984910e750c1642f87d516da38443fa806104a20c140af8a0d1d251afe1e5853b012202342b481d318d6290c1f18717066a1ee45d2453b823a1e2c3c7878d0ec61f3c136826f083a1db45118ad28a07340c65082db06ce0a4c2de8ac1042a0dfc656810301de0474124879d0f1d09c630e875a800316241b38077027a000413888c50a06143446484270aca2cac65f8a1f0232045c29d88cd048a0e0408186a307a217b4298852509aa31844d185cb0836192c64c46a38aca26dc39d81710bbe27da29dc565143e04645958cbf118a187c0b883d1029e17b20b8c565136e1cec0b885df119d140e46285091186125446682450c0e0fe44ae82b50b921d9408180ef0ca614946304495892a0f441e988c506ce01dc14986eb05d635341bf837d0726216c08180ef045608cc0a780050ece25ec3d3876d0a96154c13a84a3171618042c985b51a9e02c457b4495918a0d9c03b829314920bac466824508bf0fe432c42eb89be04f41bf837d020603bc11987690f1e04740a78c6a84e309c4286806d0796009c310890b0aad09c626f813d030f0f2c1b383e106fe074c08180ef19422b0408e823305d5009e1e58ac10456340c1ef826112c100062c48077052604f444888970796340c13081870a12009c44a845f0dae1b54375889f0452181c32c822b046a091c00088a104e2185c4514271857a17cc02488248003137c650810d1a060f2c1b385db0b4e09c42118001131e136c36980ef0e2e2e9a22fc8951122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea41ef830b16151ea658b852b0a7a1c4457e873707be0f842b6830b042225423d2c8390eb2226a3d1c91106051e7625f837f070a1b3c1b4836b0bc609cc5fa84da8f271c341cf43bb8e2e1c6436483ba8bdb243c74385ed0ee30f2c45e837110de243c2c388511d0a07fc45287d514e229f43b847798b0e1daa3abc72b07b61d5a3bbc7d50cf2041c3bac10500311dc630a854f14e919e63ea86788ed7170439c471d8a7a193c38e472d8e5a23ea398c05b019d1cb624984911b951b5e0bb81a08d7f06b44f646b5839e30f2351cc35186119e60cf81a502ee020c00c465987820b2c32bc905034117360bb85cd033d18e602982a08c2b37b461640a5814a056a2fec02913f517b6625815b182a29522e6c5490a9e043a2e5c1a9059d170662d83e1035a303a2d5c8fb1d0e1e8c432458b89aa0e122c4c063166d15be31083410aae09fc15c412f825e05cc07245578c420d046b980a68a771094250452980ce05b2289c16b04fe2432261c5a7082e12fc1c386d30a262e6c6c383690f1e1e94139409b8d8e130c04d4513897e0e1c04d86d3164615b466345038a1624340b3816d025237aa261c72d0bc1128631089a4893712fc2b744958a4e180420b87331981117e2938601082e1ccc2f344538e1a2a82228c30b129d10ee39583db0119103601484dc87c7095c7464133899604cc27e43078aa60c1a1ddc76b1585053e30d86bc81a326a40a4802300b102360688001107a232c0468c7b11a5023606888cb0002234421d822b107a023443b8b0f0a6a216c5b6814f119a091444889ad0cde1f541dd8302811b0004068883d119603ec468843b04560234462823f172623344f386eb1532233c206860309b213747048c190d9a0fd46f183e30eda10fe18885e2887b14d455c443b81a20004200ca5510790c1e3398728811b0344468800111960c1c41e80fb08020dfc4af86cb0da20dac50a873714e615a42c5814f07ea0f8c046440d919608fc0a788cc88030004587883c80b313742c98149016a2ffc21784a500b21de43f343e3918a08fc5c98de3119a1db4615868b119d0eee041885c811b050c0a4808d11990c1e0688001107a0c1c465435f880227ea183c0fb13e20e044ae86cb0da20da41b58a1513ca29cc2b4858b159a050c0118bda8423346471d41479a3a051a0dfcd19037d0776484834f130906fe586837f0a56306a0c3c15b1c0a295208fc3ff09b904562a986790e5103460688001022a212447f892901f60dfc3888b530da20da41b5852b0a7a0e145398a290052170c4fd875f152a1e6c68c862d04921cdc6258bba822b047c07d81150a622b8208fcb6110a1034600080d1109223fc07d837f12be0e1457086d1116a1fac539802913f6047c5d983e107ca05240598bba823f1fa4291882911fe1c6c0c1854512f6144c4918a15048a2eec730889c81a3061c0008d4d0a6204540688834822b0794566896902b629543b883e507960a64046835e81a3148c000897b1096047c4ff823f048a034441c81151075047e000884315820df41c2883b06d20dac0818767023e06fc41b81151071061e00081871a9a2d8c57041878002311457083c501f6040c08f883703ba084441c8115030e20ea108c2330ece06fa0eec00115c203ec62283c50206047c41b871b15820df441d836513f626240df8839145e0c1c5f387c3042238ba0dfc6570aad047e6558cf118b611443b640d199420434681826107961b0c0008387076607741b3852312f620e441b884b108e1f5473a87c304521b6c36c811f045608d436b80d109861e4c41f85c107f21b4c420871700ca06fc15e855f087d047e1b38229106e1b0c292853112ba117c07380ef09aa210408f8c610b9220fc2fc825100ca0af21afc6d106d20dac53980230ec61d7c3c587c5080610bc2158591197e2ef2046c6d106d20dac3df8a7308021d8c3ba878b00b202345ef8d1c822b1f541b88a71077e2db40bd883f0aea094408a42118faa0f146228ab903d2039c081884107760724108858f015215941af884717761ccc46e87cd0ece213420c85ab0bf617821ddc957034a020c41f435f8aca114c42388dd10990c1e3ea85530a96043c2ba883f0cca0b445ab42ed845e2f72175ccad1a3238ec67942cf804a292406982ea80e718bc38f4001800201cc45f892b059e235449f853312260d9c1768ae1158225c45948cad0e4a040c389871508e60bac3c38cf3078e0f7405d8780858b0b1459142d980a2343a167c2cf000223544958073117e0d9c4898d4d10e20dfc6568ac1020603bc11582eb078e2db418288a70faa0b64403430584661732175c3df07c226dc05b830709350b660418a3702a204546dc42cf80e6000444688d5125622fc489836719ee33c41bf8cad15820f1c50d42c58f96106a138cbd713d909b61e5836704d900060398001116a0d9c46583cb11fe04f4136ca4904da340a137c5b51a9d09b61ef83e106fe0c1c05b81a9020227b20b8ca3d115101de309843c804f0b4417f4001800201dc0398b1f02e2381c01381dd1cd9009e703826f079636845b08ca1106209b40868061020e020c1288e71004e0b220b8c17116ba381a0b8cb1f1c0e2f44137827104da001c03081070106094430a817084e3143421383051cd905c65e8826f02e209b2137c3cb16c2243c2ab88a484db) (ReplayFast.packedGroup 6 0xeec48d8be0813717ec2ed8889075a096c47a8423013624743878507025a2a446af89bf005a394a0edc8890d8604041ef83e10bda0e141bf81db039605e412286cb120224d229dce8716f621b445181ff0aa21dda203ca350db2101a222c41107fb01d412d85870fce0ff4481876b1261101e3878d29146a320c20f86e70992111431883f3080e00321fec7e70f6e1d5c03a825b0b0e009c41f888b07fa17ec303893702f223da1fec88b075a0dc43ab87590a76114c48f83fd11ed20fe3788711138619be39b83df07c20c2c05b8bd702630cd409881ea804f2dec41f883110de22940ff87d514fa17344498083033a06940bd81750a9e19bc4b18027185920fe304858b162d1f9e3db825b0fce31d449847e78eae0dc40808d4118ea23dc4878e870a76222a3dbc07504b6161c421885102361dae38886f10cb31dac3d44503801e001c41f411b98ea214203ac11b0796096c03a84e98e9a22ea03ac25b023601d4161c74d125d01d612d811b09d21964281874d06e221b448581ff0aa20ef43db82c3048a0df41c282d306d2039c0818767034a2eec03a833105bd140e080874d0306142c4858e87070a222412283ad1146294c28147b790da228c0ff87768f3b1f5433c81070031196612d874d10f60dc447a83f90f6e22241d6875908a6247404d89348bdb350c47a44e98236104612d874d109d046e12d811b0a460f2c2088b171179104612d811b0a46104458b893088231d5c208825b02360dc4274853b16921e72274c41104b6046c291887b162e23dc2f683f911162c443ac891e8823096c08d83cb109620ec42889c318ea20e441a854f11b9096e378843a82370f2c08d84111096240c49888b70eae0dc429d88851d0e21a40ff84e9113e1f545388ded1c9e021c1c681a5080e096a274c8851206129658b852b0a7a2eaa208c11b08220f2c25288bd138613a2252c757094a19641b8853b0f3b222c30485ec8cb30dc429d8c750cb2182440b88731cd2215232ccc7506e214ec38885870de21c7c327864917a62c5c295865914e2162c40b885503fe1f546f68bcf010e0e340d28407020a115a2c5c23f0b161eda32cc3cd079e30fc4398ad7066617a2252c7570b0e270c487824506e214ec445832d0c1217a224ac3710a7510463ab8851079620ec4e1883918ea20d446e87d5010e0e34203883f001e0dee0bb865882370f3c1e5837b109623c449888b70eae31d443484110236227a208c1ff06e229c46f68e4f010e0e340d281070821046e37882d3162e14f42958a29116e0dc4481884b0c9a2eac3c8888502360eb43ac845312321254496437b879612941bd883b117a13a64478c7510b207fc3f3437b894a23cc43d837106f623dc2f6888b075a1d64229891f07fb026c49b437b8de221ec1e683cf07961c446ae8a29162e2f4c38e852b05a60ff425f879d06f61e1c3e5878b0836046c274437b897e0fe4544810318c21b4c1bd85c88f3b1bc425f82d317a6169c369836915ba1ee44aa8103044a1e721fec6f10e222f4c2c383fd0fdf2f4c3c387ef15951ede11f87b687fb21ec2ed83fd11da1c3c3ac812d01950ff62d38dc107fa08fc11a88da91e71d5c252884310a220e43888c750e3e321441a864f0c92237466d838d015210440038908894b0f2c25288f30c0e22b443dc37110f523ce4e188f707f2031a43dc5fb0c12181c4798d3b10f512964e1885088db164423684a4928714f440049338aca32f248dc6870e6d24562368d7f0b2124460738cd8921b19a42ec49019b0e253a3f0c0fb14320fec0df464d8caa193456e44a78efe1f8425345e18c5a16b42f044c5822613123d5c05f011913166838ab287331314273438d895a19c461741238226048c1cc838c8f4307dc6a4403d807a0fb22f4c3cd079e3a1c74183e48a77142c1d6806d0eb2114c29d44c38c36018c2048c94861b04a44fa42c7882e2c8c24d810d0e6617a41d24277882e126c39985e08433017c186821904ee1e843d58763058e0dac6ac409b882e017c04d84c285b3013416c48dd86e229c46f68574912f18042fd88f090ff247c096885082471bf46498ab281c7038c0914017801a005c1f94825842a25720d8c1a917ae1b2c1c841af836206bc50a83908d7f0f841ef80b70d7d0c16121830484230ca410842ef88b20bba380c1031c450ad630382b483171c040c546ff8e12225a28ac61910fd1266375882487371c0c1cd42ef812e0bba1ddc7110775053637e814c8927124c24c448d8dfe145223ec48d08f922fe3ea8dc887c7001c1f145ff800e3a7a0c5c5ff031522e637d8cbe912f0eb471c488d8dc2351a443c05d1c6921fe284897690d7017c56a412f86ea04ba03bc5b300ed126e37f849a90c31bac72d482d8dfe2ac2412c54b1c15204602f8a4882671c3c099426f8dd609ba362c3710d89202e3848d0890071c2464e47fd8e0a367a318c70d0c611fe62de87f88cdf19bc6e947fb8cce3782051c31d01451fb603382b68fcf2db43ea82b1856221e2183c6eb060d1f1e1b5837e8f7f04041bf87bf0e791f0e0218135014d140e03683ad06e228bc1df890d0a06352406e8181014e294428e88028f7f0d642fe837e8b9732841f0895f0b962b0235dc32504560eb4160445f892a1aec22f47b98e6618b45528a1e8f5b0f2c3ac88ba8f531c4439b843b0b0e)) (q (ReplayFast.packedGroup 6 0x9c12d858701560f7c1f081850d860ca40a5888911761afc75183ad0352309467a891c81570f2c27486eb0b7a1d34436855106e22f0c6f68b8f0e5102461368091121e222c74380910156229401387f9106209b4445890f0eae096c2c3886f026603fc2e088bd142a25fc0ee413384b6046c43781ff1062009c1e588bd14e21f541b887710c2a29f42fc84ab0b9a115a055c26d0122222c4878e8704da0244445832d121e096c2c383e518b60f7c1e583cf1d0227b4055823712fa1dc414d82df070a1b3c368860302060862048cc7501220b1c1e5809103960b94388826d0eae046c013825b162e148c295853d145209c4099888f10b222cc3ea81ff02de0ac2099c6f10e220dc413b812d0e1e0e9c099860f073a0ef2099c371025a1c3c1d380450a0e191c2de830b0266264456482a308461b642648c7910ae22c414383f30816218a185cbd30abe1cd43168800854707fc1b8812d0e1e0e9c0228507061a26442d1842309721b140534277913621941ca85ab03fe3162138c3cb04ee22b413882778c1a1bc425f82d317a6009c2de825b0b0e200431786d304ee0da41518333177627ac66c42a385a60f341e783cb07ca17a4740823d17e61a8a138c6f117a6046c44a882110be24240548af912222eea048c1cb04da1d5c08d802704b6161c40b885510e607fc58b80910a460f2c43a87d506e229c46f68bcf071a120c20583ed020a06920e5cc7504b6161c1ac825b04da072c2c38271046e0f341e7832d0e221bc458b83e50a5614f45e98d191d020a8c30187ee84e31c4426f872d0949072e2c3887d039609c2172c25b02361d5c172830a858f1c4416387110de21de412d430b8de22c5c2918afd07c2157c0e487b485cb31d41e582e50236096c01387570986186c388826d162e148c295853d14520dec18583cb0a161c441ca839b111e21643ea816f10f10e6e3788bd30b7a04b438788010c8e18ac31687350abe13f44ee840518f10e5644d88650b5607fc3ea85cd10290c2e185887486f70f3c1e5826d0eae046c12d837b097e1bc45e983cf0796046c01385bd04b620043dc862f0e6a1b4c2af87b503920f941998bbb072a33621bdc6f117a621543dc81ff0e6a157c3da42e584b6161c17283598e221bc45e982708617186c28588171102101c31342e58de21c445e981ca84db1d5c08d802704b609b41858359114a0b94378861d04a6156c1fa890f0b96285c45e8101075a147c43742e5869201b417289ab117a09846814359861609b4149825b0b0e02463888c7501210c2e1858359117a1bc4185890f04da172a1acc30b121e09b408d825b06e20eb41ef83e106620ca41ac87bf1a690d661f0890f0b0e27b435f81a9184a022448f430b84da1c443788bd304b6161c138c7110de231d41ef83e106620ca413842e5875a187428584c300da12843d089d1008e0d044de82bf024a144a163c6f117a509b612d811b0eae0f2c18582e50e22009c30e826d058e223c33582530692156c1ac8c7510b2299c1818083081d0d661a4866b0c3a142c259806d0d7a12844d583210bd61f5414842c7892a0dc41d684530b7a1bc458b852b0a7a28a43238359058e1e921acc3ad14a6187412989d91b6a019c4c642c7912a2284400862f058d0c2e37888bd06e20eb43ac849508a6247c47b845f126d0b9638883cb0236072c136c8af0eb21cb2112c2d70779072e1e683cf0395046e208811a82971d3412d411b9086096c2c388510236052c3b54211829a07ae08181db84860e120a5c25b109e210c42883cf079a009c08d8835079620ec0a5883903972c5c295853d04220b4c5148d1907ca19344ce8a950f5e02ac0a6800304860b920a6c4790ecd052e40987d511ba153c1c6808708160dec22b4131880a2432048c6f10cdd01d61ef83e106b20ca469a402780ea096c013892f0122052c3a689308123009c0488b5d116d026e3a68888804f053404d80750122009c12d858703961bc436183df07c202dc09881b10d962bd44f641cb829a026c03a825b0b0e061636186f107c206c4751414d96ba026a0a5c587029504c605b873717ae0c2c098414b8e221bc43618658813701d4048802704b622ec3a688bd115e1bc43d44027830a1bc412d86090d86009c274809b0e6e1b2c36387170e320e3c1128263047e2af42e480ef12b5026e378825b0c12061401384e90d86052c04d86cb0d8e1c5c38c838f04ce1f5c1ff8c9681371bc430486c304b6061401384e902960d9c11f8d03157a08a4633826301de134c00286d3101216a434640278eae026c013414b8de2052a07fc6c30de2316c1f081b1181d026e3788c750d8622f40a589370fe21d5c2c38c5b07c2026c0e481cb11ee02543c0850b0966202407f855f0e721cec38b868c81ff1b0c0a685a3123e148c54e80ff191e0e6a04dc6f107be1b0c63a88bd0296026a0c2c25b1076210c378858704d9024612d83fd05860ff412d874d012105e6080838481370cac1fc87f10c120f846b781cb0f9a026c20e84310866129c14c846f0569026e1fc8a89030a2c42048c07504b60ff422286c30e36161c29d888903b6026c49a82d302f2344c47a83f907be0f8469980b7046a091c122875f0f2a1ec40f580910669026e12d886d03fe22241d686c30b0e1bc404d850b00da275c0b6810d025a039c48e84bf184a) (ReplayFast.packedGroup 6 0x20c0bb885c82971f5408788d902962172288c5b314ed13a639286510e421c4c2978d5689b3224446282d301fe090c26040ff9122231407f44c585a6040c260c14d04db34641368c85152902ae462822b098202ac44880ff86fa34641c2826d190a29b2055c0c5103a093c12b885d02ee03fc05588c301b607240ff883d0987014c56644c182f2216a07fc66b018a05dc05580db01fe241418f83c08973017c26484f90ae615ec00044698c3e11a2093c4cb024e13fa253ce15133a1e0424f8763009a10d2252c02d1ad904761c9838f03660472250c37f06ce223a24ac6770cc62e2a248c22b048a26b4160448f8c0a18e223cc7ab11a9037606e83be852b0a541c9446f8aca13aa22fc3cb0b9511461b88792888b06ac74044398e3e1c8423a85e1100110ce36d8a04886337b4509441d9a321c9429b8a9488230b444e982fe880f2ce4243439f8e120e7a1fec0f51b7d0fce30b83ef8e0a2b921ecc4e709ca04645d043cf8e6a1cec1848cc4879b1c2430b8a3887770fe43038a8b01de040c04d876487370cb444441b5836a2042107c61b041d0d6610481f500010d5e37a84170c021792161c3c706520f7a144c28308a61b942f941e58dce1b8c58141e18226247a0ebc2831b75073e12682b8802f1c241b88307178637b45b68016837f091c69841878d26191204dc5310a4a0a22049c54f0a92119a02ec3bd063e1cfa01fc05d04a200fa002c09b000a0d5c0498c05127d024e0df800586ae024c493818701261d0c002893b02b6075c1ef83590d960c940e781e103ca295438f88a30456191c41787a310d9024e0c380930b7a1d04376409381260d5c0c3874712461bac494409385861d1c0494187830e075e0eb8358830f00140c3896918050b764af88ba8563308c5c7865d125d092638184c4830f00140c38aed12d224a20eec06b0891061e1618093058600140ee80fb02b60f7c365836906d60f840e781e114aa285c38f81e50052061c2e1875f0f360924195890b0d69077615880fb000a056c1ef86cb14aa285c38f822b0b86191c16e8a9910d220ac0ee889e85630ac421380fb02b62c34365836906d614f452a8a170e3e00a42e18cb485630e1c3a3805f000a0f841ef81cf03c223d41cd84df02b61b3c1b48a1905622954014893519d6180469e439b800a0f840f081cf07be03ec0ad8d4106d20dac50c8a5503ca00a43b4875f0f1e1e6c0908a6504910e5664286c70b4e16b439089430e3d0e3607d8d4086f7284442c4359800a0f821abc00512d10796642826d1a320ca46d6400581360d5c002893f1422301404d8357122607941bd435786ae1d0c1ab835903ca30021acc35914222fec1bd435986b20e1c1ab874311fe0dee07d809b06f50d661ab8743142222d21abc357070e001448780fb01360d6449481e506f70f9418482df1a962b321acc00517010d5e002833d942222f219ac0f50a6a2a72185c641063e1a9a172c46705c90bce26084d885cb005400b427190de153c494411f8a62047a002c005037f026c63d892b01f6244c586815b0a4614ac29e854106ca0da41b5887114aa285c01483f5037e256449e88a70c560e346f68db8812731ec41488ff01f604f41bf8b0d0d9614f42a0886714aa285c38f822b0052191c0df889d03ba38b2002c0fb05860e1c04d837f161a1b2c1b4836b0a7a295416f8a170e3e00a42e18763000a1d7c3dd879f0f8a0f64201809306220c243f0827104910ac624882b085bf06ac60b42c7990a2562161c2c714220b0a163ca1108710b0e63d88b4829f323c0a786d28563123c66588fa85471bd466542878a3a267a13bc905000e011c40a85770b4213ea139c70913e628ac4cf42718c1a18e2136c53d0431086e3208ca284331954392414f8d82086c1c9409b8de2026c099843b0b0e09b41ef83e1016e075c0e7821901f60cac19483bb029d09b61e783cd04331bc404d813301f629540ad8a1706d200a40c38ceb0d6a0f940598acc830f17f452a413397a61c44487409b8de210ec04d81330d860f7c1f080b7039e1d34451818706521db2099c09b0de210ec3a683cd1216228c0c38bbb0d6a399a04dc09b05261c6c378843b0b0e0b6c10c80fb0e9a29540ad8ae1142e00a44fd84710fd215142888c29026508660eb80f507c20f940a483cd01660cd43df87b281371bc421d809b0e9a228c44481cb846e295204dc6f10876026c07d8ae11822148c5f382c2829f1bc439b814f0e71061615a88f6829f2f8c228414b81060c02099c86d0aa21ca436d83bf0faa05d40bb8019000e15ac11840ff8966053a055c2f3067a195a03ac0ab00ea03fc4858e8681231dec2e840758156009c048807501fe23d437888891216040457187d116ba05e43df8a1706fe14fc296822b152a0fd41fd86cb0d9e0da403b8005126a1e9c3008d870d0e09cc2f140758236096c013809101561d34444806d0c3e142c37585bd026601d45fe88a3139e094c394859d0b6e16d42ec854d0a8e113400a840907dd01d6055811b12161bc42e5807511761aec1ef413380da0f2c3d688bb123a0eb41b88453084a04041ab844a815702ac01380910dd616f412d80ff10da15440998bfd0e5104ce196886d0aa21bac1ef83cb09d20dc43948ded184503fe0a58090815702ac048802704b61d3443688a30aa22f9a055c0910236))) (q (q (ReplayFast.packedGroup 6 0x15a45eb858e88a303cc61941dd8c4212dc0ee43838a82040439183828617176c185442f88a210ba288c511085d0f361e6842e87e70fcc21743ef87de10ba144c289085d075e0eb842e8247048c217445388a610ba03bc077085d189e2ed8dc28197176c065421f843e10ba312c997085d188e582842e8c33223421746179c9210ba28ac515085d185646b842e873b176c1ce461391d610ba308c5db1c31183e2ed8e1a8c0f22c421745fd8bb6371a2fbcdd7085d17ce6b8842e8be3348c21745ef940610ba2f6cd2b085d17ae692842e8bd32a6421745e1962a10ba2e9cbc1085d173651d842e8b972f1c21745c9988210ba2e1cb51085d17062ed898a8b77174c21745b9948a10ba2d9ca5f085d16ae4e2842e85030a0421745a98bd610ba13ec27d085d107e20f842e8b431a6421745938d3a10ba2c5c691085d15de34f842e8ae316ec2174283850610ba2b5c705085d1516385842e8a87185c21745038c2610ba274c619085d11f6386842e88cf1844217445f8bb6207a146c5db051911162ed86a68523176c14844358bee10ba212c5f1085d108e2f7842e879317cc21742958bb61a92147c5db128109de34b842e835b16e421740bb8b6610ba04fc5db0849024e2ed86aa811b176c14740478bb61892022c5db0c45010e2ed84228083252c21740118c1e10ba007c5db0c51001e04686f710460044003800f01760d9c1e484e9008e024c1bf837d08be039c01288070082119c3a188191046130441840418022001c007808d0dee208c1e480bb09d2117c403836706fa08ac1ed8387013e01140208043039207fc1f2850307660c9413b82b702260a5440b40478792023437b8823008e117c4194047811a02ec0238043035a209c2bb84fb1422141c40941ad808e01143fe842f0e5618ac2a1808d06ce0dfc07386f706fa13a40c183c90176161c4118a1116be208424d84170c0206b416783c7088a11f421a4543811a0d9c1bf86f706fa009407384e903060f2405d83e1078e28445af8821082e1804591838b1a3e179c402868e89d302340088007001e2d7440742f38a560bca1e4c81d0a8602ea0d4c1a907c10d8608089a88177004400780070ad602ec45584e9106214cc04683c506ce208c014897116523214392837d09821c4c239822b0fee2a542b88de3102d02ee0088007001e22ac27488310a660234411885d06c20f1c1e4854512e23214392871308e633cc4ce83dd017515160088007001e22ac2998b2886c30044003800f1156023437b8011001e001c42e882306ce0dfc1b0837c89d313a42b5808d0dee15122bdc18f078115ce14e80b3053d15c60228041134d119e0d2819f010e05ec233456b811a0d9c008815b0a05159e02987988ac31ac439f414783c6051a2a3c0f7194915160008741105d023640d808d00860114684451390ba01d60028074811b023440d85130a871d4c41745138a2600440078007000a2172289ca530086011440588330022001c0078813075601d442e408d9036294c3778043008a202c046881307560002046c81b0e1e209c0218045101620cc0088007001e22ac0468c7f1061023640d86ef00860114405808d09d31d3c417408d811a20ca217c93509d210bc4928753119d130616984c0898b13141bf44e98a2604f42748075127114fe1be86cb0b161c82274c935085e1d1c492422586ee0892076cd5d0a5e257c56080fd01da13a411a854312b114ee11b8cec8a2721342178925000a233c3a98934885f10bc49a44d9933628bc0fa44af816210d2253c2570bad1256128860a82ab07d40aa8ae68053040c50b8029070912360cf83eb038226c2244c06d075e0b020dfc1bf1529073629a81cc890714d457044778a122c92235c0611b05073e13d81ce88ab121c20382cb031a0bfa217c42f119e1d3c49b8b610e9224e20edc0f703b510be1ed858700be10bc395808c885f24e44838741126e25c42998c850d961c4c5618b290e4a0df401284730b860b1c1198800880700bc06741d583aa37da011c5350dee03d40a4814313522f24561858f08aa10bc05a8111004611ac20187c50f061dfc3b0857107a21a220e6c1cd0b1d115629a8aac8863150454e4401875a0dcc13d87ed0dfd0d8665682ce86af101c0d0414b8cb619a400640ff8c1a1bd41358417091a0d5c2b085e70ace1b3c2d785ad1c4a0e4c18a8117094d02ae07f88d30156232c20088cd018a14cc3ea83c506c2052c07384770322358426e8ac5153a20f411e822f0c8e0fd423984bd119225542ec87df0f92100c468842714ca183c287810d084613fa0a5c7d50a2607242c9849d16da217404181a302f612540a5840b09110d863ea825716da217207fc0ab1196234c22a88908157100446688d30526031407f80fb0156230c53f81c906c2072c4484361903a1f54241843110ba020c12b81a102f605d424a8e8d02960c041818489059612bc1b0443186f205dc0d080870861120e28987d50076103c42e84830dad02ae07f88d308022334468861b092e02ac2ad84d88a5b08bc1b4837c8a3f03a43e340ff91a603142c3883d141e03fc11b851f11210b1e16982c681ff161c50788d3018a03fc28fc7d508ee144a200c23f0802234c02f8d55112220744ea81c903fe283c4b2800105960ef437085330b1e157c39f869b0eb9144e3ea81a5033e) (ReplayFast.packedGroup 6 0x22222c505001110ee28580088857167400444078b3e00221f9c4b500110fbe259800887ab15e400443c98b3200221c8c59500110d3e256800885cf153c00442df8a9a00220ffc1ff0011080e1018008859f154400442c98b2e0022157c753001109ce2cd800884b71d3400442078e960022102c205001100063a0874d000106ee2a2841f079104ce0998207001104ce02f858703761cac000890b0e9e04ca0ddc90b0376244a103c207121508c61a9870a840f1d1c48980750ea623120dfc747001106ee62285330e82243a0b7cbfb1a8a14dc67c41618cca188a0abc51f00be114407981d906fe05241c2895f0d960da4010815717b615944f28d1d1bf20f520abc2df1aed000602f800108f2055c12d885282af001423c4127837e2002076c9a314ae10ac5ce40098012249a06cc66f05f10226173866e801303b44338089024e055c465825b125610ec004888302c20364491823f0a7d036626087d514f2178406c842102de22ac041864307c5036626087d501b1058626087d50012220c5a7860d11de036606c82ce82af017c3a48156824f0024441808901da219c2608127116a0d9c5ad837f1582248c073822b0faa2db445580830c861a9a093c6f3024d055e04480ed10ce130421d892b0002096c0fe8006824f1304093800103fa1962093c4c10faa29e41b880090e121a9431c80cb14e2189c6f681fb069e01f40ab8cb908f6033a044c849000a130407688cb069a219c21d8089000d03b60808b6f087503861a38339014d02fe0fa827f14d22b9a004c4c101da058400480bf145e029a05fc1bb04bd002600488cb09820ea41b8845314e2049c4338099040e02fc42480f3046224ac3a489cb077e11140708272846310ec260800911960d14514864719be0c0a0b0c8b5024e1b62076c43b001203b2093c0091196049c26087d5090e101c0bb818d092a22aa093c43b01db130433d88ca8113130422a84070ce2197c6884009924e13041a4800510920224129861d0ab6002407684c111de18042f8400989820224129861d0ab600144248349001203b62048765075a22d45ae88670faa0b3a004c0ed09820224335825300be0f6c002884900020d244778127001205840f2845f05f507961d6876882c319ac30e82530ab60d2413b8d0d0d79049e02f84c10112094c076861d0ab60fd433583db000a21240008349024e27641d6816108be09dc2f086bd082a39920b0c2fb0981049e26080610faa22aa076c4c10112094c30e866b1b6a156c1fa805f07b60014424800106920ae41f782bb00920184036816102ae010c07684ff024e07941f840ed91de180462b891681130014424892301120eb445a8b4b01d906a61b3805f15820dfc0d4839081db0014424892301120eb445a8367087613041a4829311fe0abc1bf80e701da219c3ea8b6d1156018404182310576190c30586b7014e1aac47342af800a21244918089075a22d421d805f07b60004395829304c20abc2ae83f305020b22347cac1046a00946ae87250a7a0b1a164c36708761c6c42484c111fe0dfc07380ed10ce1aac5b682c9115515761b3805f0bf6169c560837f004a08d44dc83930bc635741e380d31c9a1a3a044c05f07b60014424800109820d242ae876511de1dac45a8371073e022435d8261105a245a3b5c05f0aba0014424843b0526130447f836701da219c3ea876b021a0e4c1308b6d056e0184455476b89821f545b688ab0bfe020c305455d80be0f6c002884900021304115824b04a222ac2ae8769824a200a3b2c6211ae908ee1ba823a8ec30ecc160474385a2198c18043f38ae209f41f947398c3e298a294c2070a51185e10385cc83af0eb40eb861700da1082260c4c111391cb632882450bf6296a260c43b11fe00a42604723825a200a386c371073d1c2e1d78af287df004405d83ee8e0b02ec37443578cde1a44174817506ad129609484a48ddf107c09345e98cce17a2376c1f502d51866141847d0c3201041d18049176910ee494843b0ea2232a36ccb5d10cd1b5e1d786a30d8b04a41d246c387d61b061df81750d4510ee02f89290876301235fc6e901c60efa35dc3ad08a518462ff84ed8252029a167cb6d115508b62768e70835306a416741978b7a065c6e685bd032e257444486110b7a065c5d48103111218442de8197121602ce135836700be0e4c5ba81b314b238fc18480b304590d8e16d83628d6b0ddc1bc80188d63039c16e4007800e317a26cc00709b105560038154891b001c2464455800e11521abc00706ad0d6600383588823001c2084407800e101a355c00712c900f6003803c8cf7001c33d4017800e005a2abc0070aad15be003856e8d4f001c74646a5800e37c20fac00703e9185e00386168d47001c4d8469f800e2972243c007090d1a760038c908d33001c65845cd800e17321a0c00706811a5e00388de8d27001c5264691800e277a1f6c00707d9118600384608d13001c4de43f1800e0fc2337c00713a5115e00384568cd3001c4714659800e266a06dc00701b5195e00389628c9b001c5104343800e0d0a038c00700e118e60038908814f001c053463191a21d1449d86471c661d2c49346298a821c92177cb5d10d900b66b5812d075600b20c7c00708f612140418175031e277c47e830305960ee417780a68bb722a46fe88ba896f)) (q (ReplayFast.packedGroup 6 0x87400e8003079606544698d4d10de07f40a3893b111609d61d78b44842b1cbc36982d9050906560ca8d670dee15946cb85330429087614c801d0aca087413a8194853300742b288c110a102ae055885a850b18cc20d87cd0acd09d61518b110852163210ec8c10a66214210ac00307a20f4c1e585650dee28fc2c7804d0b1a18b433d849f02260e642ca41958e22000c1e883d30aca1bdc25f8533071222e474582a3009a2e820a3c0030aca1bdc0ca401d80060f2c00e814707f621da0a3c72b0c52000c1e5838f028e1bdc10a83d10aca087411cc04d097e135c28c83d8843b1d3c291821d0a6a21b210ec3af03fa0fac35186c102ea1ad410bc19f0066068210ac83d0e9e213a06fc27d08c1037606f80dc8327095439c404d8e9a163a00ec38f00060f441e985650dee0074306804d1742332a026c01d0dee0e3c00183cb0aca0a1468e819319161b24273838b009a0a6a0c9c6f70aca3474142801d0c1a18242fc800307120e3c342872f03260a6c25f84e50da6106c10b86330b621f2a0c9c261071632ec212404d845608dc30485f917fa013405d86eb0ba101363048ae90e9e233200ec565071e000c1e883d3009a085400e80951012064c64586c90d4a0f6423a8e88832718b4346404d8aca1bdc0a3838f0006013413a8212809b15941c483d107a60f2c2cc85790f62064c10e84e709ca045c1c5804d18160a843b1842d042e16342c886d30cf614e4352421d8aba131c6f1419387a60f442bc87b10ee616641e5856517420f6423784c70716064c026c299066e08e45aa8762803b1bdc2b280030712051c1c783d107a60f2c10a85990af202543b987b1101210dc1c9829f053a045c19b804d07b2015c364801d19161a3431b82e2809b159404a8809009a1d8c1e784e50d921b34645821d0c6e1a321e7c56509c210b42c685910cf6354429c86a50b0e32041e744378006159413ac38b184908562b282851669051e00183d30aca1bdc089838909ce051c1c984c7042a030430242158aca044c37b84eb082a000c1c4839304c20e3c27386c919161a1421283d107a6051c04a88090f4e1b3413a82150bf21a3431685c7086e22142a1892e886f140c0088888871f000c2b286f7071e044c1c484e709d60e4c36485df19150e3e00185650dee0e3c0cac26b0c060b640ca83898da20e242734195832a0e4a16cc5650d9a0b6427241959bb606521c7c72b0aca309424d810d1a9a18a41c783fb8e9e22221c7c74f109e23d443683af00da07f40b183eb020e1ad436042d98d8e177464540558cce1ca2001c9330aca1bdc4a289e50e76285408c81170d921c6438b8685071e13941308313082a177c21284930bf216341fd8579012a0f6435287730f4e11c421b82d900aa000c13a43fb8aca1bdc4f287190e761c5c4a28119142a0e3c18986c909ca177c249858d04c21a1420a84250bf2045c3a58d1d086e11c42b384d507f620943b3474d817216323a5c56513ca1cec364871709ca106c3e688050d19084e2b28213050b15941424157866632320a2c14302ae05123a3c3a90e170a0c217434f869e103a060c23d01ee257205ec0c1017a112234fc379077e05f4053467187fe1a9a327c34b00f60c0a314c0010a09049e314868f0c92193c338852f0fa2049a347c24502f115662ac868e8b7f097c24581388a4f18bc316852684db1c3c5a0869e825f049408285bf025e029a108c26d05a60842014c00510a6000449f82d3005211cc291854110e207fc38580e70e8e05341364747917e229a385c029000a214c1bf89fb04da229c3ea88bf020e0414403447385a632143908b290e4a281c389847306fa131409346fb995a33c42ae832b0a930f1c1ef45278c0232da226c203014d08362b2852683f307e410680a6865f0fbc226432784d6014c2a4848f16aa08e4193832f0aa901ae03582ba8a9f11f42a746ef88ea18b42cb44a5812e129236cc51d09691ade3e787f282af02c42cf41338266055a093c133024d06a609981a88d1f04cc34744c582661312059c1330165008e099802281ff04cc07f42c782660b1a20ec133083909b6099826c887304cc21c43cf82660f3a1cac1330729026e099809a8d4f04cc4ac42d982660b62182c13306090bae09982ea8d4b04cc662467b82662dca057c133015d19c60998ce68cdf04cc5d24619826633ea302c1331a1d17860998d168b4704cc5c4459f82662f522cec13316d5166e0998bd88b3304cc60e4597826620022cac1331339161e09987868b0b04cc3c4458382661dba2c0c1330f01025609980948af304cc3bf456782662a522aec1330ed9156609988da8aab04cc55f45518266293a2a7c2830c490e8e1f984468293013c0a28149021a02dc55a83a280470764011454d8a861862293c6f90a4d0f6638183d8800f0f6c00343bb82660eea0d8c3db0cf506ae0d581b08a9318142b341af8dfa06ba05fc3af017d11be37d846e846318841184529875e14a229fc5090ddd0d6604c83588a03187428040018e9e0002287c5870ea914362c3850c8a17161c28745078b0e1552282c5870eb513062c3875c8977161c25d44b58b0e1612259c5870b0512b62c38580892b161c2ac40098b460022104c20900110836106800883e707cc00441f783ee00220fcc1f9001111e62a480088417082c00444538a0e) (ReplayFast.packedGroup 6 0x7d444d41f786ea0dcc40a81dd084206b4384800b11920eb414481f5113602fc19c81df039d07d600b891906ca25e20eec91d035a0eb40fa86ff073e077404f828283eb01b40d683ad0dca0d941ba8373079a205404f844b03ba10ec1be8d4d0456219416082bd0632077e1d68610839f00cc4324017835a1c2400588c9075a0dc40f286ff0d761f6c04f8815002e21940198d85019a362a00bc1ad03ca1c241d687db102a28741b886ff110e043c6d586ab02da10241cf850d039e363c44d80170422247a00bc6eb059e005a0e7c079055a101c47341ad8016232403a892080670eb4391872b01ca02b44a9810f0e121bcc1d683650d961b3c37f839f0fb6098440a85e30e120eb4342873f0066077c0c0c1bf00b900ce1f283250302082416483c902da00cc473418195be247c0b3c00100b9043e0308067021e2052072c375035a1bfc0c08375035a04941d6816701ca1b7c1d041ad824a0eb403387690de60d640b18181820a21c46a680291279059e0be8e8e82b30dcc13d839e82ab0ce40ac4153861627ca087c3730dfd042e1b9840106aa1bfa05fc0611b1902b600583ad0bf218042fd88f5118623c401c80ad017e1fd412a846b064a0d04094810b14d6058a085c03b0d72176205fc601075a002c46180750ed223e2056c06700c200e43fa83750dfe23e40058075118500e61d6827b039e1b141a0400b8e8e02fc005806d0072093444b83ad0e8e002c036810f021a04b405f82b300ce00e4111824b049a0a9c36280a71b4a08841918685045602b41168dc1123102b6660841702a500e605f800b021e04b4092810d005e01b43a386f3102a2b6c3fa400b875a09b4005812d0749002e05f815503ee043409281ad001602b40738039102a12fc6e88ac5100e1d1444940ad801606b40aa81f7024a0eb405f816d03fa02b412a8d4d101d02b60aa83ad02da07f40d681f7021a09b43a380bf0456042c1188749015a39da085c1550a520eb40b681fd017e07dc092800b007a06b43a3809f04da1b1435182bf008a111c25d84590302097a005c1ad02aa1d1c04f826d075a1b1435182bf017e002c1108223049a07d4310810b02ce14a46d28323052a116c20984bb088d042e13683ad0d8a1a8c05f8155021507d605f824d044206b40aa81f7021a09b41d686c50d460afc2fc87470de608ac02287490d5e07d40b680e7051e2c8c6e88dbc851f24645cb88ec83eb0c8c0fa40ad851e0834056428f9ba223e20d6c3ad04da1b1435180bf02aa082c0b6810b83ee0494245810a82ab055413683ad0d8a06b2136c3ad017e09fc0fa82a507d5054e44a88f111f2270c0a941f7875a07da119c74f11ed07de57386ec821f02fc1d682a7074902fe05f827f03ee02fc13f81f5075a043c340816a845b0eb4036806704da23b20fbc1f5075a04a40d6c6a307d5059e0fa83ad0a5213b40b340bf875a1b5c05f83ea82a7054c47b81618e9e23d20a9c153041a0576157893a82a708343a8410f82aa0eb41f581530ea210ec157845302aa0dc41d686a30dae04a4155816301ce24ec47a891d0862043a0a9c371075a05740a9835104da14320aec3ad02ba0d4c3b2415d80da05541d681530d460cfc36b812904f6058c09483ad025e17fc3ba415382aa0eb41f5412f9a9a21b2087c7470de60eb420b8b2310da043457383a1136617fc36f812f003101fe10481f7014d017602e893b042201fa071c53308e501fe02e8757127a058445d88a31276001442783db0982038c401807f02ba057c13984730cf2150443640e382c222ec451805d127600144278125052e11cc436852303fe1e7203fc1611176228c02e893b000a213c14b886d16da1f5431c8e7100310176002884f00ea30146a6886d00ba228c0b088bb16da18e43ea837114e207ec00c8ded184e041c5c1405d81c624bc03a8c051a9a21b449e8005109e0b6c5238dff12f222ec07383650e1237b41de89e9021e328c405839f025a054c2598c2700fe0174053410f81c624bc03a8c05148e22ec6a6886d13d225e41b2893d077a07ac4fd87e505a60da44aa8245077618ac0d6864105aa19bc06389f3014e0ffc2af80a91891038e03a8c051a9a21b449e8005109e1bac08781eb05a60c1c119837d15820d9445d8ded0e1223a44f48c2716da0efc32082d705aa29844f98019014e038c27a822c84671bac11982370ece22241478cad03a622ec1f083e5002e148c6a2428f860e1bac002884f050a0f7c1f281e716da15741e388bb0e12005c1b887590a960b942678a60821f01d46028d4d10da043c45141ad8e1217e41478e311a26170c0d685930506107c30a428586620ca42ae416196ba21b4002884f02c2228c087893b12be039c23985230a6607fc33c410f8faa1bac06a81150932043c00c4161925e058449d836706fa091c11a8b5b12be357464282d30ab1058649788a316ba21b43ea8005109e009c49e8b6d0032041c0a8808302c2003408a8b830db62814355416182c228dc128819684fb15c413e81ba847310ec55d4215800221b2109c86d06ae228a0cac2750a1d051e026867b0b1d000e10e83670dee007400183d107a60f2c2b2819511a63534612886f071607f40a38239097e0a142b282a30a62149410a8595127609d4445860d04250a1638b8c811915085610a841b19161f2c38b8586828f)))) (q (q (q (ReplayFast.packedGroup 6 0x24ec09782dc80b3016438d850f040a06460d8821100e5016600e884f00b2001446880fb0e562fb4103893b0a662adc0d440598526007442781c9036a24ec02e88d1040a008607d81910a662b340108058836b01740cdc72b17dd007600e83af01170174468401d803a0174468800b0d61007602e88d1036a24ec3a881b5127601744688745127a002c45d81fd003a24740cd82db07d61a8c1a8833f025617fc045419b80ba23440cd8072836b0174468800b11760d9c0fe81a9898a05660d8807282af0b2c039414186260c544dc4117836e06d2059c26b01662af205bc2f900e502c633d80b1016e0a82088c367022208bc1be40b5857a02d2088c36706fa257c11e82b681a7198c33b8c26816b012c069893b055e234c02581bf016a0f2c49f40d381a6012c07fc05d0589034e025825a816708fc00f80b2816b180c4a4405185621ca2025c26b0c061bdc4c381590bce25240d985af02220f1c02580ff022e138c028833307ba15e448a405198160a843b38d1d0ab9012e3018949022205642d786cf04d6261c37b85e7009604f41e383cb036609ac30186f7016a01442c1878f01a502d637b81a918161bec1bf81c10ecd01460ab80b500a204fc35b8418827f2b442c840d3823a034c4af4111822205642d685af0d8e1b3c2d2826b0c061bdc025813d12be0df40e0801f1bc61d8c3c5811d01fe186437b895f03821e2c08e800306fa08ac09f81411276062e3a288d0828305043a488d282831d3c43088c2827f24fc5f588d48223062c08882bd126104460c58095800224ba025c2c1009609ac3018113130d012e160826b0c061bdc721898702b2179c4a485af0c0609ac0a083090222025420c87cb0fa61d8c2c2804b003e313204ac309022209ac301832705b204fc04a83dd14fd0b6605b84c2812b025462742d7855e234a162c75111a105062478c0b194d04fe0a0813f003e3174184855485870c9424742c1855a214415ec36702b225f41ca42b7838232a2156c2ad109d0ace026867109ad0ab6155874f10790aae427811b0e82214a154cc030ea2214c153c11b10790a965f38072854719ac039429f8d261ba2120c6f30481094e30e86348373187c1298488835f03144fc83570c8e115406d41ab8ad20f4c63581af035606e214dc1131a0a0b1214ccbed00061d42132c47904c9093e1278072852b0014423428f84a601ca144c9e1052109c622b84610a0d099613282df04e1099661682cf10c502e605c84ae843333fc16182eb0a6e0862090c12117b61e3c2d782650f9e30ea143c55b00e509f6253807284bb0d3403941558cae0972097c74f0ea2055409741e783a6079c2c0427b862a10fa072c533032208ac6b080e513dd090e20e871f029a1b2c121837c84db07cc226424b87de0d3a10ec21d108d05561d4815506e21b0a11dc1d90a6a03ec1b38023157a151c02c422d877a0efc0e181f70c82231a0fbc54509f21f8c371843501460ef20e8c1d107a607da0a9c43b041605b204ec76302a501ce04e80731149088e65183c084130f143b18701081a25720d4c3dd035107de08881af0ad206e20fac005004d077e27781070d25070e0e186d8839f16dc1bb86e8827302ec2ea85d7002219fa052c2770e7d01ce4518073114e11cc29981be80e701cc052888f0dee04e41b3871106fa073c58b407380e614f42394073827203bc0818767014a223c37b8367004a11cc268852b0da601cc2b341cf89a2311a012c7130e2a159a00fc01f004a0a7a0e0c36f1721056637b86031325054e2cc859c82731284052c13902b20ea41d58873107203ec04e88a505e6054c32380a5039e159c45182af032227bc1158ad707ea07042fc85d8839f14f45fb41c182b204e41d48873075620e404e88a502a60294323805f01f61c4c317862d11460abc3a48b9313de14cc45383f5096e1cdc2ec855d087e00420a9c13902b20eac41c80fb013a22946b08533040e054a0d6c60d181105ae6f58476807f12fc21d809900d200fc4b6816c82b3056442b810102722dbc4528d4d0ea1056609c89e902aa0fac1a188a282ab23a41b883e9090e0c742df41539452229a09cc8a30272224400088a50a6601d40df88a68273228c23980011149043e274827c813b0004451404d8ac61c6404e8df9009a12dc33d410b8dd61c12072c3f5159d02b625f85650ba5019e1b88daf008b04e4472404183821482019c621006500fe0538deb04120e8c0b584151b2900ce036843b065d005e3ac81ad075a05640d683ad0e1a00cc141803f07ea005c5538918807f06b41d68769113600cc0d683ad021e00f41f6803f056e1b14070403f913606b4087803f006600ec1d68155002e0a0c02088650d56077c0b68d8f08860112020c89b035a043c01f828303060dc41de83bf050e054a01fc03307ea005c48c81ad001623241d6834900821d9405685a70b8a191c0e78349075a05544c281de806706b438483ad00ce24742a1862103ea226c08580330552094411d8814806706b408581ad0e56002c46483ad01ca00cc087881510ca055450e8083007e077a085c24b021507d600b891900ce24742a1862111da07761228dc083af0eb4385406783ba07d40eb81ad0dfe019c04b83ad123a0d04160822b002e24646e088ec83af06b437f809703ae24720fac3ad06ea0dcc40a81f71b1e) (ReplayFast.packedGroup 6 0x95c140862506c60b76041822c84af07f411486ab05aa1b940ed86450392060c12b82eb044e0aca12bc37104ae22ea159c0ab10ed095e4978b5b05b508a635582d50dca076c32281fd0cba022a113c39b07c9088e35582d50dca076c32281fd06ee0dc41118029044e1d04177801d0451089e35582d503fe076c372864503fa089a116c249068d08a6046832f0645089e32384650982095c0a58e331aa624c2111c6ab05aa1b940ed86450c8e11940ff81fd027a088c114814b004e089a114c2230c8e1d5c113c4cd11a5088e330865d004e23420edc6ab03fe07f434a86a10a09065e350873e813706fc0144069848a16f401481f500d2000404d80d7032e0e0c46941979a9a0aba077c00b1179026e03480010b7a00a40fa809b1386234a04dc02900d2026c0fe82af000235540ca888a8137000412285bd03ea04f43048c6d1aaa234c157852d03b6060c2de81f500be37f41ca8abd045203bc04d84d3056501a62de802903ea234434780d703fa0b6c34780d7048a16f401481f511a2084449d8751077623d400e8069075622ec0018197157a247420f854501ce14241e1822d09de04ac25a87e280d3091416d85bd03ea2344108893b0ea20eec47a822300d20b7448e85091c6e05b411388ba85bb00740018dd11176043424588e9193a17f423e4223803a0fac5b682dd04460c6418d831713c636bc1de801911761b942c481970be509e60ff80d684471b841df83bd02ea0c5c0534215969a0f020f3c17b044506e6117826312ba310c4354191881214520bfc24d04f10396284854501c905f65ae80d6805305f449e8001127e038c014417d82fe23540be80d70322214c0fe81b883b7122c4f4834283730844003893c83230e7c49e417f852e05f649f8001127905e611f817882b304045e4414d840a035a08cc51f03b60532040c379077a0efc0ab817f02fa029c19380e101020ada088c2df03710396274806d021e14fc34440d7842a21bc436815910da035c3a4887081af039442a821510de035c41a811104160642088c21517a1008601081c901b5035e1bd80e510aa035c3a340e590da04442fc860910d2039441a81e7046e0462072c21501ca21ba088c86d042a21bc06b81110022046411b81e7106a039600280fb10b6039415741e790da085443781e702b3216c03a80e302b1079e10a886f07b609743a4887116c2082c06d411986fa046452a883482330d9c42c86cb042a21bc4b882110232216c03a81588233082c1854111852621a42fa837d070a34cc26a8215140e21ba06bc11110b60464437807510e21d044364057800a180c678852d0ece1d7c3b187e50ee6015c06b81e70b020f840db846c81af0cac06b403f807e029a0acc1bf10e10466239811110b601d44388533037e21b2088c3c710de08440888293078e21bc0ac81c9023220d41e5802103f10f2e08883c710de056408c883501f607240a1810d15ce0dea08cc3c704162f44512887082230f1c437811102320f2c41a8e370616082c43281c90a6626521e5c86d01f604641e3886f000e07240a1810d01961c3c17d886519ae07e208cc3c710de044442a8859016a2dd44368733000e072468582ae822321c41e3886f05a6044407d8e01040d0446438885507b620d408c885906ce04441be8de30f79046647483ab073a1c32088c6f3016a09ac6ea8b750282044408c83d6878f1d3c43643c389fe13ec37381c3077d0e8e18583710c2d0e7e1cf800118f624fa121c353075215320a6c2431a3205340128618873f001415788d4873316841408624872b0f6c1b385da870719441c143938962141a0dec17b16da0cdc0de8460871f001442842bf800a2102144c289057d0b6e00e8888824331ac09040d39152001441d407381a601ca129c25300e506e60dc8072835f06bc039415582aa01ca05fc0bf00e5088e16d822282730b6c09c438b9b6201ca1c4c64f00e50dbe3a1807286af0d5c03940d981b201ca070c0e100e50226044807286bb16ec039435b8bee01ca1acc4d900e50d563118072869f181c0394007800e01ca1a6c5f100e5063e0c78072869710440394349886601ca1a3c60b00e50d162808072867f0f0c039421b85b6086a08ac11500e505460a8807286770f8c03941bd837a01ca06ac0d500e50ce62558072866f1f54039433394f601ca197c2db06b50ca634c8072864f284c039431d8d2201ca189cb3100e50c2e32c807281b7036c0394309960e01ca181c2db0f090c0632b807285ff29c403942fd946e01ca17dca2f00e501f603e807280f701ec03942f185e201ca17bc2f700e50ba6174807285f30cec03942d185a201ca17ac2db0cfd0bce17a807285df199403942eb8cc601ca171c2db0cf9020e0418072859b0b3403942df868a01ca12cc2db04b10b7616d835c85b30c0403942cb85fa01ca162c2ff00e5021e04380728103020403942c18cee01ca15ec2fb00e50ade181807284af197c03942518cea01ca124c25100e508ee12b8072836b0d1c03941b1869201ca0d4c34b00e5062e6f5844881d703ac577412f8316213a091c249082a048a012c655029a009200ec12f109e0174468800b11760074177412f825e24ec00e8b7110d9062e07982dc825f04bc02e818b127904be02e801d10da2344099875080b3000c11d401d8116007442780fb00b2)) (q (ReplayFast.packedGroup 6 0x3404480290086144a015c3db018a00aa044c37906ee003404481bf003102261bb800d06f200641bc800d06ee038c000889280870ddc006837906ca07f401788930e9e0062017c3db018a1314015c35701b50036017800d00561d3c02182da80d31d3c45d82991239010e1b2897c805700ac114800c804f0ebc500400d804e01a40838043011a0034015815f0e9204ea034c1070086009c046800d0056057c04480b700d102261d7806986e200a402f81070086009c046800d0a4600ac0178183027a031445e888b01aa143c001891f00d224c406c80890c06012a044c37706e21b8437285eb01121ab40a581e70845012e0d5804a81b306ac2fc80110097012c08a873316e903560c18264801b1b9c6e781a5010a003205bc10700c206540b1816d04e61232046c0b70c8e041c0178027005602340148a2901a902de06a80b7008600ac37286450772031410b40d581aa00ac0ae88d281ab02dc0838043005e009c015808d0052119422d86e50a0e143c0cf83b90c8a191c32d84cd00d224c205bc3710056176c06a8365005e00ac05b8979027618ec1bb802f06061a1402181070db61b946f481a50cd200d401b85770636175c05a83eb075e221206ac02f06ca0dc4021802b016e1a146fe82750b160abc0258146816f1314469408d86ee1b8439f83030d420234050c21111a50236232845b040e19a42838de8805700ac02dc075030200a2015c02b07b618a4015874100b900ae1ed8027005e1b8403a80290e7e130435786ad0db60d94372897906fa08ac2e882111261009e1b8802f004e0d9405b802b0422291c498402b811a01741b28371005e009c04683db00b602dc021810706f21b6c372802b014102de26288bc81431b940d2819d0a2e0ee40a580a10812102c0c3846281431b6c3728b4b0bad00ae0158035006e02dc2ea861d0761016e04680750051009e04683db0086041c1bc83710dca04f40ef8b83001a016c05b83b1014219743a08029004e187458440a186e202341ed8379020e010c02d80b7003a0ec202dc04303be041c5c1800d00b600ac0d2819d0c860b3c0e180d9014d02360178365011a02841578751098a24ea050c1070086023437280a101aa05d40bd83b903861d2409d8de9034a029c042800d0d4218c43224147898a222a09dc0c51275035610b819d0a2e021428340a180be0dc41bc81070086023406a855f06ee1b843728183027a077c5c1800d0e8a00a40e184b5095a085c0ce80a1034e23840e28523005600d401b828b0c82059413784f10e9e10d43078115828e37e434586c704f61cea06ac3af00c202da046c02f011a234c1b284c4811b02340308371005e010c08386db03be2e0c00680d5059e2f0c39481a505920f2446686470c7e00dc0b28245056a08546db88c281ab066c31440b7816e05b2046c229011902de0b184f3027502360c182b281131b6c37285cf08160242017c083020e190c021819d077201541b8808901aa0bbc1a586e50c8a1a140d282cf011a029c05b802f047608ac28d81550a4614141d883551c3e058c5a6850905b602d445b81e91159022604181070c86010c0ce83b900aa0dc404680a7016e00bc0d28115005e020c0a8808902bf03144694089811210ac06741518a36060c283818f056504560538083020e06940ce851b00aa05541ed83b11c3e058c5a684c108a502360418107008606940ce851b0772190c02a8155011a035400682e7031e1302046c043020e020c0ce83b9022a0bbc04641158dca06f4322408d86e2041c0418643008606940ce8377016e0364014845b005e08ec115851b07720154291864705e618ec191808d0a0e0e441398165169a07dc20f8115147e24c208aca3f0309036622d83b90a361b8437286a1022a19143938506816f020c0838043034a067428d83b90dc20b6406c8647090a003417e82eb016e141c291813d022a00a40138a3f11a504561c88196816f020c0838043034a067428d83b905b2121400682fd01b2190c02a8371014e016c1d8816302da2d34283845280ab038412480b680871aac02a82dd022a015414986ab03fe07f41b8804305b605440af88cd116e0864498415f86e209143968ac1117905462d082d48087015400e81ef03fe045437286db06e207f40ed8055020e018412a8151001a064c35586e70dc20e641a0861d008611ac2e882bb02be191c22f84b90af6373c2af8e3311ee126c48f419981c6234a0a8c08513b504560fe82290db6015408a866d003904560ed868300aa041c372800d02f6068c01a8115139a007208ac6db03b61a0c39480d504461d04171405583b6066406a8257039201541118741044d035636d8151022a003202ac2570332076c0e486db060e0354006854b00aa089a12bc19903fa08a600088d0833307f40c182b303fe07bc1b88365033208a412b80830675095e4be88750432222a114c1ff03fa13020ccc1fd03fe066426041bd86360b120ccc22303de07fc35581c906e21b8434d873f037a066428b8228837b0dc40ff81c904ae0c640de42578d5607bc0ff81db03920dc4006808504530c640ab8154844704f4013802883b71aac0ff81fd0392060c0ed82230452095c16a82b306e20d3c18cc3e507c20cb419888750bc2222a16ac6e10dca0a042a1842284af08a411186ab05aa1b940ed86450dc2) (ReplayFast.packedGroup 6 0x1a0bcc179000d001643b8005106d0816154885083ef304c003409580ba022a03ec09b0115001e04a8931052e0254498821100fa005c003407d800e07dc04a8b61126101ee03e819501ae052c0bb8507062601ec102425783ce0fac18e817507820b3417480d70342041c0828270840b0b3413841f7919a06f44974007800e23340a68095126207c606280dd81b60156102831c800f00144258279012a24c419b80dd04ae07c40fb80551c9e221417f8007116d037606e81071019095e0cf819502ee095a02ac1f103ee393c19382d1101a0f04041817500a9016622880f300be016429a8baf15722b0c25b82ec84db18f431d85ee839b052c0d082f10781045e0578117039909962cd855514c9095e041880c84a707ac1f5424982ee035a123c3bf02ea029a11ac1eb014d08c60ba83be845b000446941c1825207f200fc60304d6070400f822d0832179436785af195108b63e587d3191e1e4408e407b80f6121423d8403056d08a611d82c10711089e1b885cc844725f444541f98106041c0ca419196ba22f2072c19101c905a600288d282a72144111815a80470ff4011404586e209fc0228daa81df002c45e895d01ce0ebc03681530006247c2848169021a21ac130823103b9019e49881f511a6089c033837d14aa0d9c077885080cf234c1228247046a0b7c114836706d622f44aa800b0752019c13f87d310a20fac0fc8133045908a64698245045623dc114837e8483020c19b889306f205dc1df423982ee224a116c24505be08ac47b805f03ba188415c822d03de0faa116c26111ee155c2b78281117a169c2f28003083108a607382df02b6040442881e7075e1d940ee8238844f24c40fa88d3071a0fe46a088511a6604041d7824503ce0b7c1f5422386ce1d1c45e4219965a22f20cec19d10ed046e002811a838b222c05a88bc8083071402042178d3a173210ac6db032d084e468825b11a5081e284809e840701f40d041ed8e7a0e020cec0e3107a067460988cc833b0a4c07185bd040e0edc41e80fb033a14b452a815b14223364109823706ca22a43cb8a7f18ca11f40a4820303da0a5c46942138a3e03ec52a815b047a1b444aa84db0fd631a2103c2070c8e084c466860908b9084e10982290155084e10380e3107a33f4469853b04a1081e071883d01f6120c071883d1826233407d80ab15c21bac44c40e38452234c071822911a6234404d8c7504f2057c10880db060208160ba81a105d20f02101cb13054908060bb885c83f705dc19f416d8296067a031c063020e05b2067cde702ea05dc070833710ba0194041822d014e07ec1f980ce83ff041c082885c83fb05d40e3419d8c1a230c30181508307060c24a40d7833a035a0d0c1a101ad068e0d180d6833f067c06b41f383e6035a0fdc20301ad07de17380d683e311e406b41ef83e2035a03ec07d01ad020e04180d6820f041c06b41eb8402035a0f4c1fb01ad079e0fe80d6820b041406b4087810e035a042c08501ad07962a980d682eb05d406b417382e6035a0c6c18d01ad05de0bb80d683bf1cac28241dd8e56143a0edc72b0959024e395809283a71cac35440298e7e00a20e1c207005106fe2bf8028837b1d2401441b78e1200a201fc07f007d06be381829a83571bf40d54133800a04ca0d2c6f50a4d01462de8050831f0974109418b8e221cda01cc61d007105f62de818e8263186c098417b8546094a039c2a300e504d61d586c481b31bac2f440c784aa11a2052c26d01ad01e6387813507aa13f202bc005055500be5e4838115160d7c2b3401782ce00360178d4d01ae038c002885100f207ac03a82d30052003402b88bd002e222c4be8b7b15520cb411b8cf113f6074c3be855d061e30e41704057995a015a00bc709075a0e5c00b4079814a038c00288511a9a01e406b40a587b61302017c0e307b6059c260800510a2353406b802f00f30cdc53e800d16da00ac44986ab010605ec0d2402f83d601d4169802f117a045c02bcac1060a03642a4402f80520b4c0f5800510a2157c6a680d7070e1c244f98561014a1a1434d86af0d661aac18680a70152031c498805700f2222c5bd832d046e06dc2a88311005d01e61d6803903ca05f202bc00510a2353406b88f700ae28b444580790072079444940c78bf60774063824111ee0fd420a818a834f0004045417d88d6224a0bdc6ab0106190c0ce80a7060205ec1c98730822b117c16540d99b120a12017c60d053900ae0ab83bc800f0d9c08a8007005e2cb40be8205005500be262819b005215ac0178277125d00be262819b005214cc39f855f0b1e0a5c0e4802f01ad001e08a83db05260d9c05a826b01b2001c29984c51baa2dd40d98315078a066c1eb85a30f7a378c2b9419b87b61c446b3819a800f0454596892f000e2d740a64115822a038c01481bf125d066e0d780d6832f37b406b4195834a035a0c7c2b10ff624ea0a8c8d104b6234c0c7815f04220a5c15180d702a22e2c06b88d1054602ec0bd8ded1bce051c349418f91a62344108834e830f036c14b8212830b247c00188bc82a310140a8418193fa035a0aac54b01ad054604384a881ab035406b414b82f6035a0a3c40904f904ee1c788d2822b07d446640d98bf6180c44240b7846e2572046c2bf1185022614a88c880bb01d404d404380ba04ea006c37706f2))) (q (q (ReplayFast.packedGroup 6 0x142c02083650992151405d81890d2604dc27e851d08ca116410f897f0271087e1fa8d2100760d840d141e18a8a02ec26486e9058a08cc349403d807a087c10e82151ace11440f088bc843f087c01e40418afa010427e426384c60ad669082b6814702ec15885ef05520c84051421f81021b542328349042a028c0a3cd6710a231c444540a381760ac42f7841f0552074c10f80a304ba0af2040c28f05be0b7415b8d21006e043c230828f010100f622c80bb05e2051c15a803d049e1a5c47242f181760bc201ec0bb05620ad40fb824f031200f2178c09100220772177c22b05150bb62a280bb0562107c10f82b485d70a3c162426f8e5209bc10282e485d3081c1268c2c843b087441d417982f2007208cccff02310b9e596888a85c72d6416d422982960682072c2db117623d442780531b3a0272003c229000d019e07280068047019c011426580ce0992098c131000d05460a88006828f051c003417d82fa001a0bfc17f000d08ee11d8006851f0a3c00341118222001a170c329000d0946128800685bb0d74003417b82f6001a039c073000d0b661998006849f093c00342a5854a001a028c051000d073e0e78006807300e400341398272001a16bc38b000d042e085800685ab153c00342d380ce1bba167c36f000d064e0c98006859311ac00340d981b2001a163c503000d0b162888006817702ec00342c18bda001a15fc5b9000d0ad62e480068563119c00342ab8bd6001a154c5b3000d0046008800680ef01dc00342a3869a001a14ec5cb000d083e1078006818f031c003429380ce10e2143c345000d0246048800685031204003427f8c26001a139c339000d09be5e1800684db019c2cb42679846001a131c287000d095e3ef800684ab2c24003424d85d6001a122c661000d090e2ea8006847f0934003423384aa001a116c61b000d08662048006840f0b0400342058ce6001a0fbc5cf000d07d62e8800683df175c00341eb8bb2001a0e6c5b5000d0636151800682f3187400340ef8dd6001a076c405000d033630f800680cf16f400340499ace0332017c1ef03d60c740538157031a0b12003c0ef01da07d4137804901de019c0bc8007009203bc03381cd03ee00bc3a78359109d073602480ef00ce07340fb8850839b00bc077893b04ba001c0f38b2e800f03b40fa85db0092001c0778b5b00cd06ee0e681ef03750476131836d0239049e2cc8267137103be077804881671b6c1a48246809303b405980070092049c05980ed0e22001c024871d0c9208fc383896b06d20b1a0c3c2af0086061a093ca3f0c12339426a8a96809303b410281f5040e21dc093802f000e0b6c4d680db039209e405282a701f60e344618621159a012417d80d3076612444ae420581da07d41038212840307fc0414127824e31d40764127824e08140fb8218824f0a5c0038219024e082c0178101157a0c2c1004219824e081e15782da84031d4445e412781da07d463a8212810706540cf8083040103be5b080ec80cf0b6c07681f500ce222c3a7887680cf03bc07681f505b6001c1038219024e03ec2ed82430bf600040334219845a0b6a103c22d001637d2077c02f01da07d44d682db000e03bc1168207071a049a103c007151a08b41d781e707d503be07681f501de0d9c116815b024f1d3c42840ef81da07d409383af000e08cc03686210922000407741bb83d6029c0ab83c081270c7c04941338bde09b40dd832103a5034607a81d90a6a034208fc10d1ba221fa017c00701da270c01780b381da07d405940e38432222a017cd4d005d03360998850805f03b401789c3000d00be07681f504ae00bc059c213008f0abc3a8893a805f001c304824518da011c059802f109d02ce00382450c1231b402380b30e9e2144017c0fb023e00ba04ec6f106ce06e4060809c816703b40038c13054d011e02380ed000e18240fa82450166079c59685db075610bc5d683ea816703b40fa80e2808f001c3048c6d048a2ee4329804704e602cc017884e816709fc0034047800e091407689a307ea182414981f5027a02cc14081e70bb60eac14680471c6e23a412f891d07d605d41068317014e23d46f580cd040d0a361d581e707d60c941a1829d04c204d2140c0ed03ea09be11688d084af095c16d80ed03ea09bc093874f0bb61d1c445425785b603b40fa825704b60b5a12bc00704ae0b6c122827304ff17ec1228a330ca6192c3a78851005f03ec017427381da295415340ef81da001c1dd80ef11ed095e16d8007024e0a04005874f1115049e07681f5045903b6003827f024e03b20c6c18d0781049e609829481db0a34155827f04e6001c15480ed047e2c7409381bd109d049e38d825681db0aa4003828d05260aac13f83db01da0ed4093829b86e200ac0d481eb01b503b600382a904fe0eac11f829a816708fc30480ed01650a3613f828d053108d60f7823485570a34003827f05521824674829885530a5413f429b872a0df2129c1b7075236ac12f837102ea091c3518252853306f449d4295837a0b6a146cbed04fd0a061ca8978840f113c103844883f70de40fd427f84fe2fbc140819904e50a2e080843c850b33f41594281801a09ca13fc01704e509f600682779a9a0aca101c20317960652139c1c300f904a60948135051a0dcc6ee402b846200ac053426f948e) (ReplayFast.packedGroup 6 0x17e158804303ce00441d58b610876018c108805987b602ec06d81a90b9a085c36d81f705e6090a021c059008601f402c813b002e31ec41e405980b2010c14c4059852e0044108805387b60a6a021c11b00a6010c63a88d28087014c0218c7502b9014e021811b002211f402c88d302be0a9c07d821100be230c0388877076e183402980c714ca036c0868325156a1f62038c28305aa0b1c040828f03e602943268071068d017e08d815080b3010c0ae814d023608440f840438022010c02c805f0e8e051a02fc05f00860164008847d06e21d1c5b0885111ee222c07d860d00a6299408683a704c206b4150822b046e0c941748241056d016602180110e8e016400880cf0159034e10c823b03d502b60218747056211f405d8b6110a2222c07d80d3046e0e0436580ad123e17bc154821b11d1034e15882e905fe30b40768273053a07ac6f3824f0471033e00880430e8e017c02ccd670a6a214444589f1047a016202fc1810021015602a83ea8023004402f825b01fd017e02f82970321030e0c6826280bf004402f80c300f9017e02f80c30139031e0e4827909860a9a061c05f0186084407140c3802205341ed80c303e222f2061c011015205341208a1110a201cc06a82cf03f60b82054c14d014f0f6c0f840a389960cdc1f8409d80ea0672039c24103f208a40ca810511260b3416c405f8022017c039807c811f028c45440738022070c02fc05f002201cc0478279013a01d445488d301470d9c262409d85461d5c469815f0101023e0398087854e2844069408181b603840ba81a11a420bdc16e405f8022017c03e80110386017e008807300ea234c0af805f010209e4108835b0401020621382c70176046c15380d302760d9c38884c50102033c464819302660baa040c4bf022623040918b230ada0f4420d81450f9603e40a781ae80e70044157801c805705cc0e340118022069c008801711520d9c05d88d304ee1314163828f052e00d436d802b036a036c0f480c30ec100d612181f507ea191c2998b2713f100460088bed0069019e11b828a806b004401a81bd117500d600880350531013607681ea806b0d9c14b84c5002b0f6c062818f01b600bc0dd8072802300540088017115200d40ce404186ce1bc407d81d1018225745c9822f04ca0f442ce4035800623242a28035047e08cc040885c806b03640ef401580221d3c00a803511761d3c6a681e70077094413382db02aa08dc4ae80e702d900d6008801504a20914102803510762ec407d8d4d02aa052c0cb83650d260e041158d6300ee00ec01b81a2806b004400a82510e9e0d9c018c84f05b608dc53740198e9e007200ac0110e9e019c45d874f000624743a780ef002a0b8c2a28003027a1bc43a783db01de02ec16d88f50e52148c1e281ab0032353411b81e7009a05540f2895d184e039c081862b008207bc01883f70d4e159c3c6811c806303bc39481e502aa309c31585230176135c25e86c902161ad401a80d702ea00c2020c62b01de1ca429180bb07ea348426b80d7097a1b240ba810b00630ee432286850aee1cdc39a80a707a21104054898280331d3c2a28031049e08ec00c84cb0d6a042a018c0ef0e5202ec0f78d2108fe103c6cc82d700620f9c1f480410639019e008874f117600443a78003123a0044033874f01de02ec17682e306ce1ca404783f5010e07ba047c523078a0392043c22b14de213a033c0ef01760b1c12a82c5057e0b041f6822b07ea021c04787290a4611fc588809100ce22ca047c0ef16960b12043c087107603ec0f64087810e373410e40878a8a02062658379021500460088043801a2c7a020c12b02c5005603382ec80230054008803d96c222f46a6836703ce088c13a81dc802b2d8405b4011807a02040838043007a0054020819b117a222c008828b0a6a056411781170412023c093401183ce07741b3801104ba028c1398263010e08ac127895d08ae039c1244043807a010c040c647099a0ba2021c03d002a01040cd8851117a23dc44580fb00a618345c980eb0139010614782df056a0b7200ac33705560a3c16f82dd018e0af407683ed05a2005201ec45908ca00f4020864700860bd40f08465099202042a2801101762d8445e8d4d03ce25d40a580df111608dc4ae80e701ae34846f381cf048600d423040df875e0d4c06f40438272010601e8041020e1194264808116c222f41b38d4d03ce052c08781370022010a09bc4590311043e0a58229033e34840738381045608dc0f582c71115037e16382c901be09fa020c041020f2d840c24041807a010459f81830a360cdc6f9824101ae04140838460814702ec008825d04c6024411580b30702039c03d40818176142415885ef083e0aa42d583210256074c6f5820f014d01062648545007a02ec02080811ace24ea040c1e7042a07e414f404188ca151404080a308b202ec008825d0122098c1778214807b0104291803d0c8e28fc05bc33d10a100f601e81370082146c22c8975016e0b1c08781898176379c048410f818e043c138415384ba0faa020c0410c8e062405b8a2902a5078651481848377052c0dd4133831a02ec163828f02660a020c4c041027306340ee40b78422214445e888b01f602da020c03d026e010436d8049032d04de10e8119030901062648545007a02ec37481e105da)) (q (ReplayFast.packedGroup 6 0x3c1b8818d0e1e052400c808d045a034c22280a300f20c0417d80a501b500660018011042231d407d8a7f18ca031c2cf80db04d20b0a00ac003031a084c14781b101b60af40ab80a48017002c003c001000d002e001871b18ea046400a80ab00150056001871b0509003e0018086801706c4010400782d2000e00180070385000e00380470006001c108871b04160f6c0c340038006001c023400384220044001800f0016180c38886f3002a28a4390852f08ea09b414982d3034a18bc0c58735108209ec064856d09c607542ae400f8422006400382af123a31d40a6800f05f206a418e87c307aa07f200cc007055e04bc00a400f829a0f6c06d400b85b60abc003c00b000e2fb2005c007001e006400881b70756002c3134019801e001c00d801900220f6c16d88bb12be02d46ea8b750a5a1f4407e81b3062a1d9c3de83d68037004409e800307b6176c0de82db11ea0b8c6ea80b504d62dd418a81b301620f5c2d187c11c2a128c3ee8417027d003e003800f0532006408c884e8033001c0de400f8006001c007801b003e006414b801d1506214200fc1bd00a624ea00ec8f719fa210200cc88b19fa20da007c00707b6176c0de893b05b6010c4274007800e003c00c874f00220eac00188f5041a38dc48e4019802204f407786f900060f6c6a681e70bb600643a7803b0b820b6c00f8728801f0044003800f1a9a00643a7802705b6213c01780fb14ca1c3c08680ca801f001c00783950e9e00c2007c011000e03bc0018251054a1d3c00c800f1a9a07940aa8c27039a0242003c007003a2d8449d803d1a9a009200ec011000e000c00e83ab16c223dc1068e37123d00760088003003a170401488bd038a222c5ba868b07a600b40ac80ae805b004445e813d0df20f6c0f3804b0a4601ca014c3db1ace03140f380dc803b004400183af003a05e41a9828f050e063415c8d210229001e016800716c221440228049007d001e01680030036051c014819b10a2222c07d8a7f0392060417f8007185900b6016821110a20e540ad402d8036066c45e88510082222a00dc003003a0d4c00d40298006066c47b40278006058200fc5230095006e147801d02f2030a001c01b0ea200a4001801b17da353400883ab0016006c3a781e7005a24742b28c25021a23a41ce83a4800700a400d8bed027a013400886f3084e0f6c2ed802700060b6c11b801f12b9013600886f3027a006c21383db054a1d3c034852311760b6c26f8603016a1a2c025801f1792045a014c01b0ea2006c5f68d4d0052013400d8027005f03bc48e884f01f62a74291818100a100a626f804d00361c3c1568387084e00a400881d901e61be40a180d10a6a180c078802e8053006c0778029004e0b6c11b8371030227c4291826e805303ec0778251054a148c0aa81e513e2137411583f503de095c014404d804e0b6c42780411175009e3a7801b8036009c49d40458396222a013c027055d006e14b801a806b03c40a1802f9c120482013cd4d0037006c0ae801b042202a200dc011003600bc108802700160eac4458603046e0a340ee81b70c4d009e0178211117a0b9c008801b005e08440f380cd075e01b401382890d460d440ba869f048e379c37283770326224a016c70f025a14240168ddc805f004400d813d07b6044401a802f111622f40e2860304d62dd46ea8141036602c449d8685031a097411686bd093a32cc0de40358022006c08881e7075600d40ee81b707d60be4094831c806b0eac0f38152805f079c0534025875606f40f38e370302076c1f581c10685006e0178035030200fc0128851111603ec11b8a6f0da20da41b58ab903da1fac5e4852307ea006c49d817d026212a447480850442096200dc181185a097c315822502ee1a9c00d8892807f094c1d48045046a2d140ee4035806a00ba012c533004900d610880b6805f00d40c082ff00a60ba4616802f000d00d601a8851117a090401f888b00820a6201fc011019a0b7c1478309068e0a4415d806b00ca1a7c44940358a6600d41da83db018a07c401f802f0c8e081c1268d6101f615d201fc1bb005e015201ac28f009a00d419b803e806b033401a86dd0dca065c014403f80220a3c16f80cd069200fc059404d851e0334103804c808700443798603018206e413580b516ea37547218141036615543b18767009e078c3dd82a102de1a1c1eb403f852201aa012cb1b161a1c94390883701d203dc01240298dca0734172400786e20bec12f8231048e05dc18e807b000e0422008c043002200fc0eb802902ce0672021c011007e00a4077847d01760dc471b86be807f00a4008847d00ae0ab401f80fb06e2042c25e84db07ea067452a822b00ed00fe01487511a9a00a400882ad01de11f41b88181021609bc25e8b6680530044021802903ae00fc0ce800d00f900fe008804303ae0274014c0430022002c0148059007e222c1d18067038500fe0808e01038500a602c81c3008600fc02c81bd005224ec2998b1b05b500a600881e70756002c23e83eb03520c742e68135094a14340df80290b522a4a02cc043002201640ae8211074501660218011075604f423e8b61023e327201fc043002200fc0de893b0386079c15883db018a14cc14a8b1b03f2016201fc04303ce00441d586f100be089c04c809702d6247c01f847d0ffd) (q (ReplayFast.packedGroup 4 0x9e200ac005075a05ec1d0400780060662000c003011600040018007001f005c04a40078006001c4698211000a000c14b833703fd00360018170800f000c04580010006022c003801700b9001e00180a10006022c0008003001e022c003800d0012016a007c0030116001c006800902be084c007833710b9003e002829704f207e2006c00502f206c414383ad007202fc1f640078006022c00083370006001c045800d0012026a006c00700ea002e00280030012057c4548b5d04f2020a004c00304f9001e00880050006022c0c68179051e06c4143800700160fb412586bd01360034036843b006605fc04f807f02ca13dc03a815f001100360088d21081e0b2c22d809280170014008828f00c200dc08a82ba800f000c00b8198800b000c0038057001a022c002809a800f000c46880050136000c41e800b0006234408c80068017000c007883d001621dc00a8b710425005600886f301ea180c0ec8a830a6a008c19a8034801f000c0028bef0566002e001883d11a2125c1434005800a000c045400580060044153811b01f6002c12d821302be31d41088015000a180c0078089013e26841fa801b011a29fc20b80b90031006e0c683ef045a034c224806f108a02f4101400f8022000c08d82a70016084c63a821101f600540028603076e) (ReplayFast.packedGroup 2 0x3034e000c00780030002234c0038009001608440018005024a022c04d80110006001404586f30e2228a458b8297190a09e416980db0e6a0c042af802a8017000c4698211000e0004009800d0015001e001800511a600040458007002e04941ba82110029005e001808b011e00140d880db052e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475703 : (runProg 6 (evenMask 217) (s2475703,get4 s2475703 0) p2475703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h26 h28 h30 h33 h42 h44 h56 h58 h60 h64 h90 h93 h94 h95 h106 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475703 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,Z798,(R u42 Z1732 42),(R u60 Z2655 60)⟩,⟨⟨Z289,Z3991,Z289,Z289⟩,Z950,(R u101 Z1937 101),Z2804⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4119,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,(R Z1127 u94 94),Z2221,(R u57 Z3014 57)⟩,⟨(R Z647 u69 69),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2429,Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3916,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z843 65),Z1813,Z2692⟩,⟨⟨(R u71 Z330 71),Z4012,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z995 u28 28) u148 148),Z2026,Z2847⟩,⟨⟨(R Z519 u3 3),Z4146,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1174 71),(R Z2325 u125 125),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z702 u94 94),(R Z1390 u95 95),(R u128 Z2480 128),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3948,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z880,Z1854,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z364 71),Z4066,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1022,(R u57 (R u42 Z2070 42) 57),(R u57 Z2920 57)⟩,⟨Z548,Z1215,(R u42 Z2348 42),(R u128 Z3292 128)⟩,⟨(R u71 Z742 71),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2551,Z3611⟩⟩,⟨⟨⟨Z181,Z3969,Z181,Z181⟩,Z917,(R u101 Z1898 101),Z2784⟩,⟨⟨(R u65 Z424 65),Z4092,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1098 u30 30) u150 150),Z2185,(R u121 Z2938 121)⟩,⟨Z592,Z1233,Z2383,Z3318⟩,⟨Z775,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2615 u179 179),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,Z802,Z1754,(R u60 Z2662 60)⟩,⟨⟨(R Z295 u69 69),(R Z3995 u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,Z961,Z1957,Z2821⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4123,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u7 Z1137 7),Z2258,(R u121 Z3038 121)⟩,⟨(R Z674 u142 142),Z1353,Z2437,Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,Z859,Z1819,(R Z2698 u124 124)⟩,⟨⟨Z334,Z4035,Z334,Z334⟩,Z1000,Z2049,Z2856⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,Z1184,Z2333,(R (R Z3209 u94 94) u125 125)⟩,⟨(R u7 Z710 7),Z1425,(R u57 Z2493 57),Z3506⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,Z887,Z1867,Z2758⟩,⟨⟨(R u71 Z368 71),Z4071,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1050,(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1221,Z2359,(R u128 Z3299 128)⟩,⟨Z758,Z1559,(R (R Z2565 u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨Z185,Z3974,Z185,Z185⟩,Z924,Z1905,Z2791⟩,⟨⟨(R u26 Z443 26),Z4102,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1105,(R (R Z2194 u44 44) u171 171),(R (R u121 Z2945 121) u125 125)⟩,⟨Z596,(R u57 (R u26 Z1244 26) 57),Z2392,Z3323⟩,⟨Z779,(R u128 Z1652 128),(R Z2620 u179 179),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,Z809,(R Z1762 u106 106),Z2676⟩,⟨⟨(R u7 Z314 7),Z4002,(R u7 Z314 7),(R u7 Z314 7)⟩,Z969,(R u37 (R u7 Z1973 7) 37),Z2833⟩,⟨⟨Z499,Z4129,Z499,Z499⟩,(R u7 Z1146 7),Z2276,(R u57 Z3106 57)⟩,⟨Z683,(R (R Z1364 u28 28) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3936,(R u65 Z65 65),(R u65 Z65 65)⟩,Z868,(R (R Z1839 u44 44) u164 164),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z339 7),Z4040,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1005,Z2053,(R u128 Z2893 128)⟩,⟨⟨Z532,Z4156,Z532,Z532⟩,Z1196,(R u42 Z2340 42),Z3227⟩,⟨(R u7 Z720 7),(R (R Z1442 u90 90) u124 124),(R Z2511 u33 33),Z3545⟩⟩,⟨⟨⟨Z160,Z3958,Z160,Z160⟩,Z902,(R u37 Z1885 37),Z2771⟩,⟨⟨Z387,(R Z4075 u56 56),Z387,Z387⟩,(R u93 Z1058 93),(R u42 Z2124 42),(R u57 Z2928 57)⟩,⟨Z577,Z1225,Z2371,(R u128 Z3306 128)⟩,⟨Z765,Z1571,Z2589,Z3649⟩⟩,⟨⟨⟨Z189,Z3979,Z189,Z189⟩,Z935,(R u37 Z1910 37),Z2795⟩,⟨⟨Z451,Z4108,Z451,Z451⟩,Z1112,Z2201,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z625 u5 5) u29 29),(R u121 (R u93 Z1274 93) 121),Z2408,Z3328⟩,⟨Z787,(R u101 (R u65 Z1703 65) 101),Z2643,Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z823 1),(R (R Z1787 u3 3) u33 33),Z2683⟩,⟨⟨(R u71 Z321 71),Z4007,(R u71 Z321 71),(R u71 Z321 71)⟩,Z982,(R u101 (R u71 Z1999 71) 101),Z2839⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,(R u71 Z1161 71),(R u101 Z2307 101),(R u57 Z3117 57)⟩,⟨Z693,Z1381,(R u128 Z2469 128),Z3472⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3941,(R u65 Z69 65),(R u65 Z69 65)⟩,Z876,Z1845,(R Z2722 u181 181)⟩,⟨⟨(R u7 Z343 7),Z4045,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1018,Z2057,(R u128 Z2900 128)⟩,⟨⟨Z541,Z4161,Z541,Z541⟩,Z1209,Z2344,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z728 u143 143),(R u93 Z1490 93),(R u121 Z2525 121),Z3551⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3963,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z911 u90 90),(R u101 Z1891 101),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z401 1),Z4083,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1072 u69 69),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨Z581,Z1229,(R Z2378 u106 106),(R u128 (R Z3313 u124 124) 128)⟩,⟨Z771,(R Z1579 u29 29),Z2593,Z3665⟩⟩,⟨⟨⟨Z284,Z3986,Z284,Z284⟩,Z944,(R u101 Z1932 101),Z2799⟩,⟨⟨(R u42 Z455 42),Z4113,(R u42 Z455 42),(R u42 Z455 42)⟩,(R Z1123 u94 94),Z2217,(R u57 Z3010 57)⟩,⟨Z632,(R u121 (R u93 Z1280 93) 121),Z2415,Z3359⟩,⟨Z794,(R u42 Z1726 42),Z2647,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R u1 Z6 1),(R u1 Z6 1)⟩,Z799,(R Z1735 u33 33),(R u60 Z2656 60)⟩,⟨⟨Z290,Z3992,Z290,Z290⟩,Z952,(R u101 Z1938 101),Z2805⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4120,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,(R Z1128 u94 94),Z2222,(R u57 Z3015 57)⟩,⟨Z652,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2430,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3919,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z845 65),Z1814,(R Z2694 u124 124)⟩,⟨⟨(R u71 Z331 71),(R Z4013 u56 56),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z996 u28 28) u148 148),Z2029,Z2850⟩,⟨⟨Z520,Z4147,Z520,Z520⟩,(R Z1177 u95 95),Z2329,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z703 u94 94),Z1391,Z2483,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u26 Z881 26),Z1858,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z365 71),Z4067,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1023,(R u57 (R u42 Z2074 42) 57),(R u57 Z2921 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1217,Z2349,(R u128 Z3293 128)⟩,⟨(R u71 Z746 71),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2560,Z3613⟩⟩,⟨⟨⟨Z182,Z3970,Z182,Z182⟩,Z919,(R u101 Z1899 101),Z2786⟩,⟨⟨(R u65 Z431 65),Z4094,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1101 u30 30) u150 150),Z2188,(R u121 Z2942 121)⟩,⟨Z593,Z1234,Z2385,Z3319⟩,⟨Z776,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2616 u179 179),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,Z803,Z1757,Z2663⟩,⟨⟨(R Z296 u69 69),Z3997,(R Z296 u69 69),(R Z296 u69 69)⟩,Z964,Z1958,Z2824⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4124 u56 56),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u7 Z1139 7),Z2267,(R u121 Z3039 121)⟩,⟨Z679,Z1358,Z2439,Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3928,(R u65 Z62 65),(R u65 Z62 65)⟩,Z864,Z1822,Z2700⟩,⟨⟨(R u7 Z336 7),Z4037,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1002,Z2050,Z2858⟩,⟨⟨Z526,Z4152,Z526,Z526⟩,Z1187,(R u42 Z2335 42),Z3211⟩,⟨(R u7 Z713 7),Z1426,(R u57 Z2497 57),Z3519⟩⟩,⟨⟨⟨Z155,Z3954,Z155,Z155⟩,Z891,Z1868,Z2760⟩,⟨⟨(R u71 Z369 71),Z4072,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u93 Z1051 93),(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨Z574,Z1222,Z2365,(R u128 Z3300 128)⟩,⟨Z761,Z1560,(R (R Z2566 u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨Z186,Z3975,Z186,Z186⟩,Z926,(R u37 Z1906 37),Z2792⟩,⟨⟨(R u42 Z444 42),Z4104,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1106,(R (R Z2195 u44 44) u171 171),(R u121 Z2977 121)⟩,⟨Z597,(R u57 (R u26 Z1245 26) 57),Z2394,Z3324⟩,⟨Z780,(R (R Z1653 u94 94) u95 95),Z2639,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,Z811,(R Z1763 u106 106),Z2677⟩,⟨⟨(R u7 Z316 7),Z4004,(R u7 Z316 7),(R u7 Z316 7)⟩,Z970,(R u37 (R u7 Z1974 7) 37),Z2834⟩,⟨⟨Z503,Z4130,Z503,Z503⟩,(R u7 Z1148 7),(R u37 Z2278 37),(R u57 Z3110 57)⟩,⟨Z685,(R (R Z1365 u28 28) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3938,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z869 26),(R (R Z1842 u44 44) u164 164),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z340 7),Z4042,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1008,Z2054,(R u128 Z2894 128)⟩,⟨⟨Z535,Z4157,Z535,Z535⟩,Z1199,(R u42 Z2341 42),Z3231⟩,⟨(R u7 Z722 7),(R (R Z1443 u90 90) u124 124),(R u121 Z2516 121),Z3547⟩⟩,⟨⟨⟨Z161,Z3959,Z161,Z161⟩,Z903,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2772⟩,⟨⟨(R u1 Z389 1),Z4077,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u93 Z1060 93),(R u42 Z2126 42),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z578,Z1226,Z2375,(R u128 Z3310 128)⟩,⟨Z768,Z1572,Z2590,Z3651⟩⟩,⟨⟨⟨Z190,Z3980,Z190,Z190⟩,(R Z938 u3 3),(R u37 Z1911 37),Z2796⟩,⟨⟨(R u26 Z452 26),Z4109,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1114,Z2203,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z626,(R u121 Z1276 121),Z2409,Z3351⟩,⟨Z788,(R u101 (R u65 Z1704 65) 101),Z2644,Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,(R u1 Z827 1),(R (R Z1788 u3 3) u33 33),Z2685⟩,⟨⟨(R u71 Z322 71),Z4009,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z991 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),Z2841⟩,⟨⟨(R Z514 u3 3),Z4142,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1165 71),(R u101 Z2311 101),Z3158⟩,⟨Z696,Z1387,(R u128 Z2473 128),Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,Z877,Z1847,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z344 7),(R Z4046 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1019,Z2061,(R u128 Z2903 128)⟩,⟨⟨Z545,(R Z4163 u56 56),Z545,Z545⟩,Z1210,Z2345,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z733 71),(R (R (R u93 Z1494 93) u94 94) u95 95),(R u121 Z2529 121),Z3608⟩⟩,⟨⟨⟨Z178,Z3965,Z178,Z178⟩,(R Z912 u90 90),(R u101 Z1892 101),Z2780⟩,⟨⟨(R u65 Z415 65),Z4084,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1076,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u121 Z2934 121)⟩,⟨Z586,Z1230,(R Z2380 u106 106),(R u128 (R Z3315 u124 124) 128)⟩,⟨Z772,Z1606,Z2594,Z3666⟩⟩,⟨⟨⟨Z285,Z3987,Z285,Z285⟩,Z945,(R u101 Z1933 101),Z2801⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4116,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,(R Z1124 u94 94),Z2218,(R u57 Z3011 57)⟩,⟨(R u93 Z635 93),(R u26 Z1296 26),Z2420,Z3372⟩,⟨Z795,(R u42 Z1727 42),(R u60 Z2649 60),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3821,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z800,Z1750,Z2657⟩,⟨⟨Z291,Z3993,Z291,Z291⟩,Z954,(R u101 Z1939 101),Z2806⟩,⟨⟨Z467,Z4121,Z467,Z467⟩,Z1129,Z2254,(R u121 Z3036 121)⟩,⟨Z665,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2432,Z3386⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3920,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z849 65),Z1817,(R Z2695 u124 124)⟩,⟨⟨(R u71 Z332 71),Z4015,(R u71 Z332 71),(R u71 Z332 71)⟩,Z997,(R Z2034 u56 56),Z2853⟩,⟨⟨Z522,Z4148,Z522,Z522⟩,Z1182,(R u42 Z2330 42),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z704 u94 94),(R Z1392 u95 95),Z2488,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3950,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u26 Z882 26),Z1865,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z366 71),Z4068,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1044 u5 5) u29 29),(R u57 Z2076 57),(R u57 Z2922 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1219,Z2353,(R u128 Z3294 128)⟩,⟨(R u71 Z749 71),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2562 u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨Z183,Z3972,Z183,Z183⟩,Z921,(R u101 Z1901 101),Z2788⟩,⟨⟨Z436,(R Z4096 u56 56),Z436,Z436⟩,(R (R Z1102 u30 30) u150 150),(R (R Z2191 u44 44) u171 171),(R u121 Z2943 121)⟩,⟨Z594,Z1235,Z2388,Z3321⟩,⟨Z777,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2618 u179 179),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,Z804,(R Z1759 u106 106),(R u60 Z2667 60)⟩,⟨⟨(R u7 Z304 7),Z3998,(R u7 Z304 7),(R u7 Z304 7)⟩,Z966,(R u37 (R u7 Z1962 7) 37),(R Z2829 u56 56)⟩,⟨⟨Z493,(R Z4125 u56 56),Z493,Z493⟩,(R u7 Z1141 7),(R (R Z2270 u106 106) u124 124),(R u121 Z3040 121)⟩,⟨Z680,(R (R Z1362 u28 28) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3930,(R u65 Z63 65),(R u65 Z63 65)⟩,Z865,Z1825,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z337 7),Z4038,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1003,Z2051,(R u128 Z2887 128)⟩,⟨⟨Z529,Z4153,Z529,Z529⟩,Z1193,(R u42 Z2336 42),Z3225⟩,⟨(R u7 Z714 7),Z1428,(R u57 Z2499 57),Z3521⟩⟩,⟨⟨⟨Z157,Z3955,Z157,Z157⟩,Z894,Z1869,Z2762⟩,⟨⟨(R u71 Z370 71),Z4073,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u93 Z1054 93),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨Z575,Z1223,Z2369,(R u128 Z3304 128)⟩,⟨Z762,Z1562,(R (R Z2567 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨Z187,(R Z3976 u56 56),Z187,Z187⟩,Z928,(R u37 Z1907 37),Z2793⟩,⟨⟨(R u26 Z446 26),Z4106,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1108,Z2197,(R (R (R Z2998 u90 90) u106 106) u124 124)⟩,⟨Z598,(R u57 Z1250 57),Z2401,Z3325⟩,⟨Z782,(R u101 (R u65 Z1692 65) 101),Z2641,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z814 1),Z1765,Z2679⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4005,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z971,(R u101 (R u71 Z1988 71) 101),Z2836⟩,⟨⟨Z505,Z4131,Z505,Z505⟩,(R u7 Z1149 7),(R Z2299 u173 173),(R u57 Z3111 57)⟩,⟨Z687,(R (R Z1366 u28 28) u155 155),(R u128 Z2464 128),Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3939,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z873 26),(R (R Z1843 u44 44) u164 164),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z341 7),Z4043,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1016,Z2055,(R u128 Z2896 128)⟩,⟨⟨Z538,(R Z4158 u56 56),Z538,Z538⟩,(R Z1205 u56 56),(R u42 Z2342 42),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z723 7),(R (R Z1444 u90 90) u124 124),(R u121 Z2519 121),Z3548⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3960,(R Z162 u3 3),(R Z162 u3 3)⟩,Z906,(R u101 Z1889 101),Z2773⟩,⟨⟨(R u1 Z395 1),Z4078,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u93 Z1064 93),(R u42 Z2135 42),(R u121 Z2930 121)⟩,⟨Z579,Z1227,(R Z2376 u106 106),(R u128 (R Z3311 u124 124) 128)⟩,⟨Z769,(R Z1574 u29 29),Z2591,Z3661⟩⟩,⟨⟨⟨Z247,Z3982,Z247,Z247⟩,(R Z940 u3 3),(R u37 Z1913 37),Z2797⟩,⟨⟨(R u42 Z453 42),(R Z4110 u56 56),(R u42 Z453 42),(R u42 Z453 42)⟩,Z1115,Z2209,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u93 Z628 93),(R u121 Z1277 121),Z2411,Z3352⟩,⟨Z790,Z1712,Z2645,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3910,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z833 u145 145),(R (R Z1791 u3 3) u33 33),Z2686⟩,⟨⟨(R u71 Z327 71),Z4010,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z992 u28 28) u148 148),Z2011,Z2843⟩,⟨⟨(R Z515 u3 3),(R Z4143 u56 56),(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1167 71),(R u101 Z2317 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z699 u94 94),(R Z1388 u95 95),(R u128 Z2475 128),Z3493⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3945,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u26 Z878 26),Z1848,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z361 71),Z4048,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1020,Z2064,Z2908⟩,⟨⟨Z546,(R Z4164 u56 56),Z546,Z546⟩,Z1212,(R u42 Z2346 42),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z736 71),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2541,Z3609⟩⟩,⟨⟨⟨Z179,Z3967,Z179,Z179⟩,(R Z914 u90 90),(R u101 Z1895 101),Z2781⟩,⟨⟨(R u65 Z418 65),Z4088,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1089,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨Z588,Z1231,(R Z2381 u106 106),(R u128 (R Z3316 u124 124) 128)⟩,⟨Z773,Z1614,Z2606,Z3668⟩⟩,⟨⟨⟨Z287,Z3988,Z287,Z287⟩,Z947,(R u101 Z1934 101),Z2802⟩,⟨⟨(R u26 Z457 26),Z4117,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1125,Z2219,(R u57 Z3012 57)⟩,⟨(R u93 Z637 93),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2421,Z3375⟩,⟨Z796,Z1728,Z2650,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,Z801,Z1751,(R u60 Z2661 60)⟩,⟨⟨Z293,Z3994,Z293,Z293⟩,Z958,(R u101 Z1940 101),Z2817⟩,⟨⟨Z477,Z4122,Z477,Z477⟩,(R u7 Z1135 7),Z2256,(R u121 Z3037 121)⟩,⟨(R (R Z673 u30 30) u142 142),Z1341,Z2435,Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3924,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z851 65),Z1818,(R Z2697 u124 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4016,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z999,(R Z2035 u56 56),Z2855⟩,⟨⟨Z523,(R Z4149 u56 56),Z523,Z523⟩,Z1183,Z2332,(R u128 Z3198 128)⟩,⟨Z705,(R Z1393 u95 95),(R u57 Z2490 57),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3952,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u26 Z884 26),Z1866,Z2753⟩,⟨⟨(R u71 Z367 71),Z4069,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1049 u5 5) u29 29),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1220,Z2358,(R u128 Z3298 128)⟩,⟨(R Z754 u95 95),Z1558,(R (R Z2563 u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨Z184,Z3973,Z184,Z184⟩,Z922,(R u101 (R Z1904 u69 69) 101),Z2790⟩,⟨⟨Z440,Z4100,Z440,Z440⟩,Z1103,(R (R Z2193 u44 44) u171 171),(R u121 Z2944 121)⟩,⟨Z595,(R u57 (R u26 Z1239 26) 57),Z2389,Z3322⟩,⟨Z778,(R u128 Z1650 128),(R Z2619 u179 179),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z808,(R Z1760 u106 106),Z2674⟩,⟨⟨(R u7 Z305 7),Z4000,(R u7 Z305 7),(R u7 Z305 7)⟩,Z967,(R u37 (R u7 Z1971 7) 37),(R Z2830 u56 56)⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,(R u7 Z1143 7),(R (R Z2275 u106 106) u124 124),(R u121 Z3041 121)⟩,⟨Z682,(R (R Z1363 u28 28) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3932 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z866 26),Z1831,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z338 7),Z4039,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1004,Z2052,(R u128 Z2890 128)⟩,⟨⟨Z531,(R Z4154 u56 56),Z531,Z531⟩,Z1194,Z2339,Z3226⟩,⟨(R u7 Z716 7),Z1437,(R u57 Z2503 57),Z3525⟩⟩,⟨⟨⟨Z158,(R Z3956 u56 56),Z158,Z158⟩,Z897,Z1870,Z2770⟩,⟨⟨Z386,Z4074,Z386,Z386⟩,Z1056,(R Z2112 u106 106),(R u57 Z2927 57)⟩,⟨Z576,Z1224,Z2370,(R u128 Z3305 128)⟩,⟨Z764,Z1563,Z2588,Z3647⟩⟩,⟨⟨⟨Z188,Z3978,Z188,Z188⟩,Z932,(R u37 Z1908 37),Z2794⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z4107,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,Z1109,Z2198,Z2999⟩,⟨Z599,(R u57 Z1251 57),Z2404,Z3327⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),Z2642,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3900,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z821 1),Z1773,Z2680⟩,⟨⟨(R u71 Z320 71),Z4006,(R u71 Z320 71),(R u71 Z320 71)⟩,Z973,(R u101 (R u71 Z1997 71) 101),Z2837⟩,⟨⟨Z509,Z4140,Z509,Z509⟩,(R u71 Z1158 71),(R u101 Z2304 101),(R u57 Z3116 57)⟩,⟨Z691,Z1377,(R u128 Z2467 128),Z3471⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3940,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z875 26),(R (R Z1844 u44 44) u164 164),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z342 7),Z4044,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1017,Z2056,Z2897⟩,⟨⟨Z540,Z4160,Z540,Z540⟩,(R Z1206 u56 56),Z2343,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z725 7),(R (R Z1446 u90 90) u124 124),(R u121 Z2523 121),Z3550⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3961,(R Z163 u3 3),(R Z163 u3 3)⟩,Z909,(R u101 Z1890 101),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z396 1),Z4080,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u93 Z1067 93),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨Z580,Z1228,(R Z2377 u106 106),(R u128 (R Z3312 u124 124) 128)⟩,⟨Z770,(R Z1577 u29 29),Z2592,Z3663⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3984,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z943 u3 3),(R u37 Z1915 37),Z2798⟩,⟨⟨(R u26 Z454 26),Z4112,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1118,Z2214,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u93 Z631 93),(R u121 (R u93 Z1279 93) 121),Z2414,Z3353⟩,⟨Z791,(R u42 Z1723 42),Z2646,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3914,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z840 65),Z1799,Z2689⟩,⟨⟨(R u71 Z328 71),Z4011,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z994 u28 28) u148 148),Z2022,Z2845⟩,⟨⟨(R Z517 u3 3),Z4145,(R Z517 u3 3),(R Z517 u3 3)⟩,(R u71 Z1171 71),(R u101 Z2320 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z701 u94 94),(R Z1389 u95 95),(R u128 Z2478 128),Z3495⟩⟩,⟨⟨⟨Z87,Z3947,Z87,Z87⟩,(R u26 Z879 26),Z1852,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z362 71),Z4049,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1021,(R u57 (R u42 Z2067 42) 57),(R u57 Z2919 57)⟩,⟨⟨Z547,Z4167,Z547,Z547⟩,Z1213,(R u42 Z2347 42),(R (R Z3263 u95 95) u125 125)⟩,⟨(R u71 Z740 71),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2547,Z3610⟩⟩,⟨⟨⟨Z180,Z3968,Z180,Z180⟩,(R Z916 u90 90),(R u101 Z1896 101),Z2783⟩,⟨⟨(R u65 Z421 65),Z4090,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1097 u30 30) u150 150),Z2170,(R u121 Z2937 121)⟩,⟨Z591,Z1232,Z2382,Z3317⟩,⟨Z774,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2613,Z3670⟩⟩,⟨⟨⟨Z288,Z3989,Z288,Z288⟩,Z948,(R u101 Z1936 101),Z2803⟩,⟨⟨(R u42 Z458 42),Z4118,(R u42 Z458 42),(R u42 Z458 42)⟩,(R Z1126 u94 94),Z2220,(R u57 Z3013 57)⟩,⟨(R u93 Z644 93),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2427,Z3382⟩,⟨Z797,(R u42 Z1729 42),Z2651,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475703 ok2475703)
