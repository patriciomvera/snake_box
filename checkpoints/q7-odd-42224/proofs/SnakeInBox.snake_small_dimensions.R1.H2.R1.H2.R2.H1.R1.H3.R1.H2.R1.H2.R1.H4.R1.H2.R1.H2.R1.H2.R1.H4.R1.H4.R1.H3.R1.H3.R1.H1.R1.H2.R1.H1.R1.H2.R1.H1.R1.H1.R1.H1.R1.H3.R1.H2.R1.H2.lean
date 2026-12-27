import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13893107776) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 53331750395977) (lf 1007715)) (node (node (lf 14026940557) (lf 138553498501216) (lf 14026940557) (lf 14026940557)) (lf 12282405043) (lf 53332555817045) (lf 17249067201)) (node (lf 119309428007063) (lf 17114341567) (lf 7181475939) (lf 3244349)) (node (lf 106113677910169) (lf 8486466157489704943750) (lf 7449976939) (lf 16912539772))) (node (node (node (lf 1630343) (lf 14362001475) (lf 1630343) (lf 1630343)) (lf 15906152589) (lf 5704933395) (lf 974951)) (node (lf 12013707411) (lf 101167217918116) (lf 1135030266232520908) (lf 3350935)) (node (lf 1302683) (lf 35738356260897) (lf 468429893160960036) (lf 3293511)) (node (lf 6644080675) (lf 8560262142083443769540) (lf 139104127639781) (lf 138548666662936))) (node (node (node (lf 900803498022609030) (lf 123158724870216) (lf 900803498022609030) (lf 900803498022609030)) (lf 16040468655) (lf 1761367) (lf 2072701)) (node (lf 12147925139) (lf 9076653868811560468630) (lf 123710025162911) (lf 3162391)) (node (lf 120957017735308) (lf 9445602264933327044768) (lf 131407143526599) (lf 3277149)) (node (lf 125906229469349) (lf 1925325) (lf 69826438291503) (lf 139649252048936))) (node (node (node (lf 1695889) (lf 16913129596) (lf 1695889) (lf 1695889)) (lf 11879702697) (lf 123709622395033) (lf 69826438225983)) (node (lf 118209782210711) (lf 12752142506) (lf 123710025212113) (lf 3211559)) (node (lf 14966579351) (lf 55531042086981) (lf 7047258185) (lf 3219847)) (node (lf 1035927981531652230) (lf 14832738501) (lf 17248936169) (lf 1491011)))) (node (node (node (node (lf 1161964990027153412) (lf 125357211287616) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 163834346455083) (lf 123709085556937) (lf 811059)) (node (node (lf 14027071633) (lf 139653278580836) (lf 14027071633) (lf 14027071633)) (lf 12282388627) (lf 68725987057749) (lf 141304224555201)) (node (lf 119309428007061) (lf 140200686117039) (lf 15504023779) (lf 3211583)) (node (lf 12953329817) (lf 44535120453641) (lf 16040960235) (lf 12215058456))) (node (node (node (lf 22541666230281) (lf 15301640259) (lf 22541666230281) (lf 22541666230281)) (lf 129753781928076) (lf 14698602707) (lf 7986798679)) (node (lf 1220629) (lf 101167217803412) (lf 53332690034719) (lf 3326217)) (node (lf 10805797013) (lf 35738289143840) (lf 1062977070778040516) (lf 3244363)) (node (lf 29139809902627) (lf 8560262142083443769480) (lf 15906676941) (lf 105564391079976))) (node (node (node (lf 13758505101) (lf 139651399532616) (lf 13758505101) (lf 13758505101)) (lf 12819226791) (lf 531476438915268630) (lf 68727664902236)) (node (lf 47830433718291) (lf 106115288719529) (lf 8265145767599913156766) (lf 3326231)) (node (lf 4228128799) (lf 581699) (lf 9076870068535266394278) (lf 3318163)) (node (lf 25841275035683) (lf 1925339) (lf 17114718443) (lf 13087703092))) (node (node (node (lf 1695903) (lf 15033172052) (lf 1695903) (lf 1695903)) (lf 1450153) (lf 1794139) (lf 572024230268092478)) (node (lf 18143619768341) (lf 68723839311925) (lf 123709890961569) (lf 3326247)) (node (lf 53328528793625) (lf 125907840344261) (lf 15638257893) (lf 1491079)) (node (lf 26940786663433) (lf 14832738445) (lf 17248919729) (lf 1695926)))) (node (node (node (node (lf 2483101701) (lf 13422362691) (lf 2483101701) (lf 2483101701)) (lf 11879669925) (lf 15101206729) (lf 2023635)) (node (lf 1543675923) (lf 29140480991253) (lf 12839492374438441861196) (lf 3187075)) (node (lf 7969714099905612644488) (lf 17114325175) (lf 1876069) (lf 3350935)) (node (lf 15101075617) (lf 468414498119122952) (lf 1941613) (lf 109961363914776))) (node (node (node (lf 9740061028098951421956) (lf 16912449603) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 3288719399) (lf 51132995625029) (lf 16577781975)) (node (lf 29138736029701) (lf 105015642742935) (lf 69825364451415) (lf 3260687)) (node (lf 14832328853) (lf 141300197744825) (lf 1062977070777794724) (lf 3178833)) (node (lf 55528894308389) (lf 745551) (lf 1941709) (lf 11274936360))) (node (node (node (lf 647185) (lf 14362992726) (lf 647185) (lf 647185)) (lf 35737416622121) (lf 8191327264458147414166) (lf 140754468831452)) (node (lf 87421443301523) (lf 106115288703129) (lf 53332690051153) (lf 3244321)) (node (lf 10805829787) (lf 1630403) (lf 9076870067985174806694) (lf 3244397)) (node (lf 1324114368627277863) (lf 6241787981) (lf 140203773485287) (lf 12080283700))) (node (node (node (lf 2214731785) (lf 17046683732) (lf 2214731785) (lf 2214731785)) (lf 106114751733905) (lf 14967087323) (lf 1153061708850118846)) (node (lf 17593863946260) (lf 1564735) (lf 9445746397716005191888) (lf 3260721)) (node (lf 53330676293657) (lf 1630279) (lf 15638257833) (lf 13422878792)) (node (lf 468400752277372964) (lf 647239) (lf 1071986469257216176) (lf 15302312036)))) (node (node (node (node (lf 4630814725) (lf 1597519) (lf 4630814725) (lf 4630814725)) (lf 15906201765) (lf 8265082710607389065360) (lf 1728691)) (node (lf 3422740499) (lf 29140413874196) (lf 139103322218701) (lf 3260675)) (node (lf 7969822190145161560200) (lf 140200551833759) (lf 59930430971973) (lf 3342661)) (node (lf 123708011454609) (lf 119311039013063) (lf 1639378441399517260) (lf 117657945423896))) (node (node (node (lf 110511187435657) (lf 13422420040) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 50583239802948) (lf 8389615723)) (node (lf 10182836929063844724740) (lf 9076653869361651925158) (lf 123710025195735) (lf 3195157)) (node (lf 14832377997) (lf 869299194036617376) (lf 4353927054535982596134) (lf 3342673)) (node (lf 10773348921001831055364) (lf 12175328519692063703106) (lf 16980484301) (lf 123156577386536))) (node (node (node (lf 1216014783430770704) (lf 15302516836) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11879702697) (lf 9076798001593970114710) (lf 140754468831452)) (node (lf 118208171548823) (lf 833265998702641304) (lf 53332622934048) (lf 3178789)) (node (lf 10671579287) (lf 46734412161093) (lf 57731273498665) (lf 3285391)) (node (lf 127005875314855) (lf 7315628109) (lf 16040960233) (lf 126455917625396))) (node (node (node (lf 5436088337) (lf 138552827412566) (lf 5436088337) (lf 5436088337)) (lf 1466419) (lf 14967070875) (lf 17249067261)) (node (lf 88520954929301) (lf 1432213954964602910) (lf 9445746397715736690848) (lf 3277107)) (node (lf 10625756967207516225552) (lf 12027736550504854511682) (lf 128108474212521) (lf 14362402902)) (node (lf 128105521160359) (lf 1695943) (lf 1007735) (lf 12885450816))))) (node (node (node (node (node (lf 286725) (lf 12885590080) (lf 286725) (lf 286725)) (lf 8560118005452542083208) (lf 53331750363153) (lf 1007699)) (node (node (lf 10805715081) (lf 139653010145376) (lf 10805715081) (lf 10805715081)) (lf 1482931) (lf 68725987057755) (lf 141304358772929)) (node (lf 88520954912905) (lf 106115691372719) (lf 6778806307) (lf 3277117)) (node (lf 123705863954585) (lf 1646665) (lf 7315742819) (lf 17046757502))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 96768433094796) (lf 6107619411) (lf 974935)) (node (lf 14161191059) (lf 101167217918100) (lf 1826911) (lf 3178761)) (node (lf 1269907) (lf 35738356162593) (lf 486444291670442020) (lf 3342663)) (node (lf 3422871587) (lf 7969930299079227113608) (lf 15906726117) (lf 139648178307096))) (node (node (node (lf 900812294115631238) (lf 125357748158536) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745452199) (lf 531476438915366982) (lf 68727732019293)) (node (lf 12147957909) (lf 106115288719541) (lf 140202833862815) (lf 3211543)) (node (lf 120956615032972) (lf 1153027619828400288) (lf 135805726941383) (lf 3211615)) (node (lf 15369412773) (lf 1794255) (lf 13503516619794991923246) (lf 12215287860))) (node (node (node (lf 1302663) (lf 17046683727) (lf 1302663) (lf 1302663)) (lf 12953460911) (lf 123159866687688) (lf 572024230805094494)) (node (lf 6715326495144419672198) (lf 12752142490) (lf 123710025212065) (lf 3227943)) (node (lf 14966841503) (lf 55531042021381) (lf 7047258153) (lf 10201653272)) (node (lf 1384489) (lf 15906480325) (lf 17248936113) (lf 1597622)))) (node (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (lf 1433771) (lf 14027432137) (lf 679987)) (node (node (lf 14027202705) (lf 138553901154406) (lf 14027202705) (lf 14027202705)) (lf 1466515) (lf 68725987057741) (lf 17248821441)) (node (lf 119309428072601) (lf 140200686117023) (lf 15772459235) (lf 3244351)) (node (lf 15100813465) (lf 44535120437257) (lf 15906726059) (lf 105563317338136))) (node (node (node (lf 40133852274697) (lf 15302418532) (lf 40133852274697) (lf 40133852274697)) (lf 129754184581260) (lf 14430134419) (lf 17114783975)) (node (lf 29138736029715) (lf 105015777091751) (lf 69825498701911) (lf 3162383)) (node (lf 10805797005) (lf 35738289045536) (lf 1062977070778040484) (lf 3260747)) (node (lf 55528088969251) (lf 8560262142083443753096) (lf 1941733) (lf 11274838056))) (node (node (node (lf 1679501) (lf 688207) (lf 1679501) (lf 1679501)) (lf 16040452263) (lf 119311441748167) (lf 68727664902204)) (node (lf 47830836387863) (lf 106115288719513) (lf 9371954918371161129118) (lf 3195163)) (node (lf 6375612447) (lf 680003) (lf 8781695141208057757862) (lf 3342687)) (node (lf 56627600613411) (lf 1053962173398220994) (lf 17114718439) (lf 109963242962996))) (node (node (node (lf 1695919) (lf 15301640276) (lf 1695919) (lf 1695919)) (lf 12953460881) (lf 6376104027) (lf 572022031244836926)) (node (lf 13745439023113) (lf 173727132655668) (lf 141302345474257) (lf 3309867)) (node (lf 53330676293663) (lf 112163609419970) (lf 128108608659657) (lf 12886007872)) (node (lf 26940786647049) (lf 8707854109071898083468) (lf 17248886961) (lf 1491028)))) (node (node (node (node (lf 4630585349) (lf 13423370312) (lf 4630585349) (lf 4630585349)) (lf 11879669901) (lf 123709085524113) (lf 2023603)) (node (lf 1812111379) (lf 33538661720085) (lf 139103322218715) (lf 3195139)) (node (lf 7969822190145161576596) (lf 17114325167) (lf 59930162520133) (lf 3178821)) (node (lf 106113677861009) (lf 468418346611163144) (lf 68726792478821) (lf 10201194520))) (node (node (node (lf 9740205143287027277828) (lf 16913031292) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 4228259887) (lf 51132995624981) (lf 16577781943)) (node (lf 46730922074117) (lf 135802505322663) (lf 69825364418591) (lf 3293455)) (node (lf 14832328845) (lf 141300197744817) (lf 1892455) (lf 3211601)) (node (lf 55528088969221) (lf 876623) (lf 139104127590605) (lf 13892911144))) (node (node (node (lf 385055) (lf 15033172047) (lf 385055) (lf 385055)) (lf 35737416572945) (lf 9076798002144061571222) (lf 17181941996)) (node (lf 100615582834835) (lf 101716973658265) (lf 53332690051105) (lf 3277089)) (node (lf 10805829783) (lf 1728707) (lf 1908841) (lf 3309933)) (node (lf 1324114368627269666) (lf 7315529805) (lf 131407411994799) (lf 117659824472116))) (node (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (lf 12953460905) (lf 14832853203) (lf 1153061708849987774)) (node (lf 13745371906056) (lf 69823350956079) (lf 8302034753247350751392) (lf 3309873)) (node (lf 53330676293649) (lf 56630687899719) (lf 128108608430249) (lf 1105999)) (node (lf 468396903785332744) (lf 778319) (lf 1153052362329948336) (lf 15436529766)))) (node (node (node (node (lf 1122439) (lf 1695939) (lf 1122439) (lf 1122439)) (lf 15906201741) (lf 1728595) (lf 135255098540210)) (node (lf 3025491222364862709779) (lf 32988905898004) (lf 15101305037) (lf 3285391)) (node (lf 1269787) (lf 9371810785588483047582) (lf 59930162274341) (lf 3211591)) (node (lf 8265006124671624741008) (lf 128107668906183) (lf 15906726117) (lf 123155503644696))) (node (node (node (lf 110512261177481) (lf 13893173320) (lf 110512261177481) (lf 110512261177481)) (lf 7449600047) (lf 50583239802900) (lf 8389615707)) (node (lf 10182981044251920580612) (lf 9076653869361651925142) (lf 140202833862875) (lf 3227925)) (node (lf 14832279693) (lf 1153027620231119024) (lf 4353900032388126785574) (lf 3277139)) (node (lf 10773348927598900822020) (lf 1695949) (lf 1957999) (lf 125355600674856))) (node (node (node (lf 1187975) (lf 15435874383) (lf 1187975) (lf 1187975)) (lf 12953460911) (lf 123709622509769) (lf 2089087)) (node (lf 118209782161559) (lf 864792845495894168) (lf 53332622835744) (lf 3195173)) (node (lf 12819095707) (lf 55531042054213) (lf 7047274569) (lf 3309935)) (node (lf 127005875364007) (lf 14027432133) (lf 17248936173) (lf 138550545711156))) (node (node (node (lf 5436219409) (lf 139652339056726) (lf 5436219409) (lf 5436219409)) (lf 3557187619) (lf 14698569883) (lf 141304359002337)) (node (lf 101715094462613) (lf 12953575607) (lf 9445746396616225063072) (lf 3309875)) (node (lf 10805829785) (lf 127008023060679) (lf 15638012073) (lf 15033491552)) (node (lf 128105521160357) (lf 1827023) (lf 974947) (lf 13087801408))))) (node (node (node (node (node (lf 286739) (lf 117660629778496) (lf 286739) (lf 286739)) (lf 8560118009301034123400) (lf 12396576851988690042896) (lf 1007667)) (node (node (lf 11879456905) (lf 126459138850916) (lf 11879456905) (lf 11879456905)) (lf 12148170899) (lf 68725718605909) (lf 17249050849)) (node (lf 101715094446217) (lf 106115691372703) (lf 7181492323) (lf 3309885)) (node (lf 123708011454623) (lf 44535120453701) (lf 7315742763) (lf 92369177608216))) (node (node (node (lf 22541666164741) (lf 15033172035) (lf 22541666164741) (lf 22541666164741)) (lf 129754184630436) (lf 5839151123) (lf 8523800679)) (node (lf 10403111059) (lf 828761849185206420) (lf 53332690034775) (lf 3211529)) (node (lf 1794203) (lf 35738221944865) (lf 486445941139210276) (lf 3162443)) (node (lf 3615787041520735256611) (lf 8560226109437932765320) (lf 16980484331) (lf 98967321215016))) (node (node (node (lf 900812294652502150) (lf 126457259802696) (lf 900812294652502150) (lf 900812294652502150)) (lf 12819226795) (lf 531476438915366934) (lf 68727732019261)) (node (lf 98966248267922) (lf 101717107974313) (lf 140202699612375) (lf 3227927)) (node (lf 120957017686156) (lf 1597507) (lf 131407143297191) (lf 3244383)) (node (lf 125356406538405) (lf 1794243) (lf 13503584176538449985582) (lf 105565196386356))) (node (node (node (lf 1433735) (lf 17047347326) (lf 1433735) (lf 1433735)) (lf 12953460905) (lf 119311374549144) (lf 572024230805094462)) (node (lf 7895918115861830975622) (lf 12752076954) (lf 141302345490641) (lf 3260711)) (node (lf 1318945) (lf 97926090784102505085681668) (lf 57731139051561) (lf 11275395112)) (node (lf 26940786663461) (lf 13758931085) (lf 17248919785) (lf 13423263816)))) (node (node (node (node (lf 1597587) (lf 138551351017536) (lf 1597587) (lf 1597587)) (lf 1925291) (lf 15101206733) (lf 549504032302579762)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 68725718556749) (lf 1157564759124213952)) (node (lf 119309428007049) (lf 12819292335) (lf 15772475619) (lf 3277119)) (node (lf 12953329809) (lf 57729796874249) (lf 16040943787) (lf 10201096216))) (node (node (node (lf 40134926016521) (lf 15435874371) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 14698569875) (lf 17114783959)) (node (lf 46730922074131) (lf 105015777091735) (lf 53332690001951) (lf 3211535)) (node (lf 14832378011) (lf 35738154827808) (lf 1044961022799544484) (lf 3293515)) (node (lf 55528894275619) (lf 647245) (lf 16980484301) (lf 13087604776))) (node (node (node (lf 253969) (lf 1695828) (lf 253969) (lf 253969)) (lf 16040583343) (lf 122609976533143) (lf 68727664771132)) (node (lf 1252017190694215698) (lf 101717107875993) (lf 9371950412022486253726) (lf 3178785)) (node (lf 4228112407) (lf 811075) (lf 9076843046387410583718) (lf 3178861)) (node (lf 56628003282983) (lf 1679437) (lf 16040911023) (lf 12080242740))) (node (node (node (lf 927837191354318982) (lf 15435874388) (lf 927837191354318982) (lf 927837191354318982)) (lf 1581233) (lf 6241869907) (lf 141304358756543)) (node (lf 18143619768329) (lf 173731159212093) (lf 141302345474209) (lf 3178801)) (node (lf 35736342700049) (lf 125357748953282) (lf 128108608659625) (lf 1105987)) (node (lf 57727649128457) (lf 1695823) (lf 1153052362330144976) (lf 14362787926)))) (node (node (node (node (lf 2483200005) (lf 647235) (lf 2483200005) (lf 2483200005)) (lf 15906250923) (lf 14027399313) (lf 1859795)) (node (lf 3422724115) (lf 32988906012708) (lf 15101305051) (lf 3227907)) (node (lf 7969822186296669536392) (lf 17114325151) (lf 59930162520101) (lf 3195205)) (node (lf 123705863905425) (lf 468418346611146760) (lf 68726792429645) (lf 13892780056))) (node (node (node (lf 9740205152083120300036) (lf 17046683715) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 7449485359) (lf 46734814781461) (lf 16577650871)) (node (lf 46732801155093) (lf 135801968320663) (lf 105784551419033653416149022) (lf 3326223)) (node (lf 10805747853) (lf 141300197695665) (lf 61029808136231) (lf 3244369)) (node (lf 55528894275589) (lf 876611) (lf 16980484325) (lf 11274977320))) (node (node (node (lf 647199) (lf 15034081376) (lf 647199) (lf 647199)) (lf 1369121227842846736) (lf 9076770979996205891734) (lf 17181941980)) (node (lf 118207768879251) (lf 106115288604825) (lf 53332689952801) (lf 3293473)) (node (lf 12819112095) (lf 1859779) (lf 7047274597) (lf 3211631)) (node (lf 100617059377319) (lf 6241755205) (lf 140203773452463) (lf 123157382692916))) (node (node (node (lf 5435957257) (lf 125358687682646) (lf 5435957257) (lf 5435957257)) (lf 11879653521) (lf 14832853147) (lf 1153061708313116862)) (node (lf 17593863946248) (lf 69823350956063) (lf 9445746397716005191840) (lf 3195187)) (node (lf 10625612834976808763408) (lf 12027664488512367419458) (lf 15638241481) (lf 1695879)) (node (lf 468400752277372936) (lf 909391) (lf 1153052362061512880) (lf 16912924796)))) (node (node (node (node (lf 1237127) (lf 688195) (lf 1237127) (lf 1237127)) (lf 11879620749) (lf 5839167571) (lf 2023543)) (node (lf 10134659219) (lf 101716973740181) (lf 16980386013) (lf 3293443)) (node (lf 155033153003538) (lf 1581121) (lf 486445941139456068) (lf 3227975)) (node (lf 2617548835) (lf 128107668971721) (lf 16980484331) (lf 125354526933016))) (node (node (node (lf 110512261243017) (lf 13422461000) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 46734747664404) (lf 8523833451)) (node (lf 10268876947) (lf 9076626847213796245654) (lf 123710025195679) (lf 3277077)) (node (lf 87971266199692) (lf 1153027620231119008) (lf 4353927054535982366758) (lf 3178845)) (node (lf 12148088997) (lf 1679555) (lf 69826438324327) (lf 126455112319016))) (node (node (node (lf 1302673) (lf 15436734566) (lf 1302673) (lf 1302673)) (lf 1450159) (lf 123709622509721) (lf 69827243663455)) (node (lf 100615985488019) (lf 864792845361676440) (lf 53332488618016) (lf 3227941)) (node (lf 14966579355) (lf 46734143692805) (lf 7047274537) (lf 3252619)) (node (lf 819750800968704134) (lf 14832771277) (lf 16040960209) (lf 139650057355316))) (node (node (node (lf 9731940489) (lf 125359358771296) (lf 9731940489) (lf 9731940489)) (lf 3557187603) (lf 999920078253867162) (lf 141304359002305)) (node (lf 119307817394327) (lf 12953575599) (lf 1859683) (lf 3178813)) (node (lf 12953329823) (lf 7896134315035445444742) (lf 1049465172316979368) (lf 15301927012)) (node (lf 6789194545579406164104) (lf 1958095) (lf 974931) (lf 109964048269376))))) (node (node (node (node (node (lf 548883) (lf 123158187999296) (lf 548883) (lf 548883)) (lf 8560118009301034107016) (lf 12396644407632502292496) (lf 811091)) (node (node (lf 11879587985) (lf 138553766936676) (lf 11879587985) (lf 11879587985)) (lf 1499315) (lf 53332555767885) (lf 17249050817)) (node (lf 119307280490633) (lf 140200686117047) (lf 6913024035) (lf 3326269)) (node (lf 10805780625) (lf 40136939708425) (lf 7449960547) (lf 98966247473176))) (node (node (node (lf 40134925950981) (lf 15033983072) (lf 40134925950981) (lf 40134925950981)) (lf 129754184630412) (lf 102157552558725185994768402) (lf 8523800663)) (node (lf 7748434236364146507923) (lf 99517749035156) (lf 69825498701915) (lf 3227913)) (node (lf 14698111123) (lf 35738289143856) (lf 130307497435301) (lf 3195211)) (node (lf 1351717) (lf 8560262138234951729288) (lf 16980484325) (lf 12215189544))) (node (node (node (lf 1187981) (lf 138551887888456) (lf 1187981) (lf 1187981)) (lf 16040452267) (lf 531472590289027094) (lf 68726792364093)) (node (lf 1237015) (lf 101717107974297) (lf 140202699579551) (lf 3277079)) (node (lf 2214846487) (lf 565315) (lf 9076870068535266394310) (lf 3277151)) (node (lf 1368103) (lf 1925315) (lf 16040943847) (lf 12080144436))) (node (node (node (lf 1433759) (lf 14362001492) (lf 1433759) (lf 1433759)) (lf 11879653521) (lf 123159866572952) (lf 572024230804963390)) (node (lf 1253401) (lf 11946770586) (lf 141302345474265) (lf 3309863)) (node (lf 35736342749209) (lf 97926681079912863791333380) (lf 7047028777) (lf 12080701492)) (node (lf 22542605918217) (lf 15906611405) (lf 15906709681) (lf 1491023)))) (node (node (node (node (lf 13020315782) (lf 139650862661696) (lf 13020315782) (lf 13020315782)) (lf 15772016811) (lf 14027432081) (lf 2023651)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (lf 33538661834789) (lf 12839366271999406669900) (lf 3162371)) (node (lf 6789122479188201341064) (lf 12819292319) (lf 1053968771944571074) (lf 3326271)) (node (lf 15100813457) (lf 468418346611163204) (lf 1071986469458690218) (lf 13087473688))) (node (node (node (lf 40134926082057) (lf 15436636262) (lf 40134926082057) (lf 40134926082057)) (lf 3288719403) (lf 981902380672499858) (lf 17114783927)) (node (lf 46732801122323) (lf 135802505339063) (lf 69825498701855) (lf 3244303)) (node (lf 10403094669) (lf 106115691389105) (lf 1062975421309026468) (lf 3342667)) (node (lf 29139809902597) (lf 876621) (lf 2072813) (lf 109962437656616))) (node (node (node (lf 385041) (lf 14362001487) (lf 385041) (lf 385041)) (lf 1450033) (lf 9076798002144061571270) (lf 68726725247036)) (node (lf 1252047977422446610) (lf 106115288703145) (lf 1843297) (lf 3211553)) (node (lf 6375596055) (lf 1614019) (lf 9076870068535266164902) (lf 3195245)) (node (lf 1324083581899038754) (lf 5436448837) (lf 17114718383) (lf 13893009460))) (node (node (node (lf 1187857) (lf 16912449620) (lf 1187857) (lf 1187857)) (lf 1450129) (lf 4501428942933745877018) (lf 1153061708850118878)) (node (lf 18143619751945) (lf 173731159187508) (lf 141302345441441) (lf 3244337)) (node (lf 53328528744465) (lf 125358017388738) (lf 15638257865) (lf 1597575)) (node (lf 216195324652584968) (lf 663631) (lf 1153052362330144944) (lf 15033876576)))) (node (node (node (node (lf 4630683653) (lf 1695811) (lf 4630683653) (lf 4630683653)) (lf 11476967565) (lf 15101206673) (lf 1859763)) (node (lf 5570207763) (lf 32988906012692) (lf 16980353243) (lf 3252619)) (node (lf 7969822190145161576584) (lf 140200551833775) (lf 55531981545509) (lf 3227973)) (node (lf 123708011454617) (lf 119310502125765) (lf 1639370194860933196) (lf 10201235480))) (node (node (node (lf 92919001391241) (lf 17047249022) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 51132995510293) (lf 8523849851)) (node (lf 46732801122309) (lf 7010591510958326464662) (lf 105785658223678075989245982) (lf 3178773)) (node (lf 14832378005) (lf 141300197695649) (lf 4353927054535982596166) (lf 3293521)) (node (lf 10773132748219717271556) (lf 876635) (lf 15906676941) (lf 117659019165736))) (node (node (node (lf 647215) (lf 15301640271) (lf 647215) (lf 647215)) (lf 1369129474381430800) (lf 9076798002144061472918) (lf 16980476124)) (node (lf 100615985504407) (lf 864792845495992472) (lf 53332622934096) (lf 3326241)) (node (lf 14966595743) (lf 1613893) (lf 57731273498697) (lf 3244399)) (node (lf 127005338443943) (lf 7315497029) (lf 9372022478413690945710) (lf 125356405981236))) (node (node (node (lf 3288604689) (lf 126458199326806) (lf 3288604689) (lf 3288604689)) (lf 12953460881) (lf 14967070931) (lf 1148553160883421374)) (node (lf 17593863929864) (lf 1432179870104141854) (lf 9445746397716005126304) (lf 3227955)) (node (lf 10625756950164884619280) (lf 12027736546106405347394) (lf 15638241449) (lf 1106004)) (node (lf 468400752277356552) (lf 1712335) (lf 1153051262549885104) (lf 17047142526)))) (node (node (node (node (lf 1368199) (lf 1597524) (lf 1368199) (lf 1368199)) (lf 15906250917) (lf 6107603027) (lf 1040503)) (node (lf 10403094675) (lf 101716973625493) (lf 16980353229) (lf 3326211)) (node (lf 10671579283) (lf 35738356260913) (lf 486445941139456036) (lf 3260743)) (node (lf 3422855203) (lf 128107668906121) (lf 1941739) (lf 126454038577176))) (node (node (node (lf 756688309946753158) (lf 117661166649416) (lf 756688309946753158) (lf 756688309946753158)) (lf 12819243183) (lf 50583239688212) (lf 8523833435)) (node (lf 99516071190675) (lf 9076653869361651826838) (lf 140202833862871) (lf 3326229)) (node (lf 120957017735316) (lf 1153027620231053472) (lf 4353927053985891008550) (lf 3244381)) (node (lf 15369314469) (lf 1794253) (lf 69826438324271) (lf 138549740404776))) (node (node (node (lf 1433745) (lf 16912449615) (lf 1433745) (lf 1433745)) (lf 106114751783081) (lf 119311441666201) (lf 69827243532351)) (node (lf 118209782145171) (lf 12819194011) (lf 123710025212121) (lf 3309861)) (node (lf 12819095703) (lf 55530236715013) (lf 57731273269289) (lf 3187075)) (node (lf 1035923583082487942) (lf 15906513101) (lf 16040960177) (lf 12886392896))) (node (node (node (lf 10805715085) (lf 126458870415456) (lf 10805715085) (lf 10805715085)) (lf 1378130076700524562) (lf 1810525) (lf 17249067233)) (node (lf 101715094462601) (lf 12953575583) (lf 6913040483) (lf 3195197)) (node (lf 15100813471) (lf 8486430125394151096454) (lf 1925227) (lf 15436144742)) (node (lf 8560118009301034123428) (lf 1712209) (lf 974899) (lf 12885549120))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c1368301112d293e180833e9283007400d89410ec529362b785cb0be9292e208826d07f6288c2bd8191068613e423082d8949317242cf85f2948f138c0cc88c7125a173c33a4a45816a10ea521c0b5139d2906284852a947f02f40688112947b06c414c4a3b86ae14c251cc13312460b9a21ac607086a1482518c0d508a5256e10581e0925311fc50848db85760ae406b89288ba7187430f86231366219441b87830f4621ec3fb856f08be28c41bd80db0ba60b2c46d84570072076c4ad4a3781a6043a51ac5f50bee0f9c2c483ca94670bc42dd86649463117c318837b14621284512c47308e2113a4d9c61f1365278606384448ba71184318837b131e28c41d489e10796138420985d3144a115a518c3e107ba0e8246ec63106f614242a384570b762372517c305060601b2469c8d30ace156c3de4a2d869e0d441d048d391a61eba515c7650ace1dc2480c271120128a618b831900d9289e06d8116944b03640364a2387fa0fdc2fa4a21850e0b8a50fc64d143b180c21c4a1b883a111a50cc3bd078a128250bc1d70baa152250ac5750a51284e2ff8296942318dc3264a0f8a1227f2506c5090a16175a505c123027d28264ae8296940f108c2528442940b18dc3334a03808e061c0a2468f8ebe1a3c00447178eba1c5a471c3b90292238a500c03d040927fe1ab84388d4f1d7435349fd8c56172c2a349fb827e04f423983e9094127e62d6865093ef115422b84290995040e04181030081238e471805893b7276c14b49f5859e0aa24f9c2e9101d1cbe39783b893e3100c1c94903857a0aec124890293df0a0c15349ed90e227ae05a80f693d30d6c21e49e78c260a821d3c03d074d27962828507114d278e244843a93c30dec4c785470a1a0f2a4efc603087527161ad89c493bb0a644edc60b08752766251845893af071c0fa49d586e614ea356c6ad00b1274e27f853693a3076415c49cf883a10ea4e6c5690a551ca606f82bc8e4b1ca41dc45998772166439249cb834e26f24e4c47f1371271e20e8438938b13fc28e49c381b611524e0c02303ed26fe0b880f0937b1484303843c93770d6c47f49b986b610fa4dbc357087d26d601780f69367188444649b181b60b3415d49af809605124d6c0b5087926ae05a8298935315ec2fb472b8e821a6e1dc869b0e55269e025822a934b00bc07948ad8a1622b432849a3818e03c246ac18311a9236e06d88db0579268606d82bc933f1424318837b0ad615324cec6270c6e24ea4cdc0b50535266614382fb05c51c3635887590e19265e0ab8995810e01b24c9c00901761a3c3af86b6932316742f6498f89722636214844e9317035c036498985d21932130c26100d9261e2cd850b0a51261613b826300d9260e043824100d91a4634887250771260606d837b08a925fe27f851e92fb1d84349497b870215cc1be49798c6e192a4bbc07300e20caa4bac5810b0e14724b9c15d08f2132a4b8c41d088925be1c88075071d25b605a896b852e25a6305843c8cd707fc10082cd00fa0102334c66b0bf219a24b3c5ff0c0a199a4b2c68510d1258e2e782610be925860c4818b100d2506230894092bf1a14457495d8c0a19324adc4c100d9256649f806d129f082c4a749478416251a4abc67d0ca525561bd845892a7082c03649518e4e0ee24a7c30d05c1253610d814092970b4c4a4c1bd11ad228618988a08dfb12fc31686728d831b0434886fd05dd251e090806c928b122421f49438fc6003a4a0c18b022124fe143893d82420c3c17146a18d920ee4350872e920b0bf4482493b8956199a490c2e305ce0554490493986220aea49bc2e5126b048c007493383aa0c3415b4931817a003a497c49d0316104423084fa925b0c24185806c92570bec15d492983aa01b2493c2e90f41249613481bf040d248e145800e92430914036491f8a1214a248ec1c30b4e14aa48dc591123311fc3284917837a09a4103491587c60f8432849138b9619c2488c6c70e3f1d6438f490f86f618c422a490d8a8a19da485c3070c5e19c2484c4ff0aaa1482483c00f069e0d441d3490585fe01b215fc613057d240e0aa806c9203097c03648ff883a10f247ec5ab04da23ee208868b0bed23e6316845291ef0dec2a646cb8ec21b2a47ac285017e0a8a479c5b50ca523c60df8579040123be16982d50f89207e40f800e91db10441d448eb8eee213403648e98cf6201a473c2d105a61ea2372c7590dc9239602c83b911c71ab43b0872691c314242b6854891bf12ac26c48dd8946198a46dc289001d236624d84950795235e14182a091ab065403648d38aba2112468c1c3054d233e02c80350d561d7c35148cd82420b8a35ac0590d421ad2465c04701192326136833e918f06140cc806c918b069c14a48c386ae10f2460c5ab038614aa45fc1b1052922f620e860c917703dc011808c917305c419448b781860a8a45ac41709ed22ce023822a8b331a443a68598916310b430d46978012016434987610d591a5600486970d2922be2d78652915b124c24c83ca915702a415348a986c2229e00483b90d2a1d7439448a5882e09d42fa48a385aa0d0a450c31500d9227e02c82550d561d7c376489d837a070c2be489b85be089a44cc18f02fe01b244bc191067d22562aa8563108a07643d748938ae20764102489186b610e21e3c3c7001d) (q (ReplayFast.packedGroup 6 0x2a1c05481a712b21fbc3458a8a92b312244ee493192b224c40438a978fbe1dac4008a34926f122432649318ff62a5c044876b12b224dc0a08123028a0a34062876b12b202243fd8a97126e24c254bc9590fbe1dac400830f128d29ce304851e92b32a3c54b815512b21e2c3ef876b10020c44186880f00da226431b807f100e122453986cc952f1dac3fd8a9712452a6606f82ba952f25643ef876b10020224146830d061e01b4542c0471505243648682c092b32a143ef82870ed620040c38958952b147c549c60905312a163ef876b10021fec04480d1061a0c3c5424a91897e104422d84f0951f1dac3fd8923801e248c546c12305c52a0e0a28141129b048c0624937842624da498c9310289251e137825d00d903464a680d11506251c10b8936928f251c0a0494d8b62167c1e58125129a0b92068c22b008e08944d3820b041a248c036800f0796048405e80d1085a029a463c039118d2a2e0238a03082e13ec083808c8eab128c33347278772170c39387610ea92a26230841109e52a1e0a082df04451bc637887590da52a160368a83801e02f45014a7f8946113a46cc63501c20aea11fc01d003e1e0c31782c0820b0b2c17d833881130414044823f04da236253dc0db08a1292e143801d003e0ada46cc2fb0d16225a11fc105011220043fd88d914de292c11f826f0ed62004082830f00d929d601e811889d717bc27585f09497022440087fb11b204145258a6f850e29b610682e094d317243384a4b8112041423f8a4b0b22298c188880e94c718dc3244a4b8ed620043fd8a7a946b0a1c4ac4a198f0a06c43ce4137816a0a5a044c089026e04124a9c3dd07ce17ca49ac0b514111c3605a80f0826f11fc320828705f6295425083e7026e007400f82b704da0b2c4d38a6d0ec51b3605a89dc826f19041438a4b026e09ac4ac41378c820bec1438a5509420f9c23f89a7034e04dc05489dc826f04dc25083e91432298a044c105050e24d440786370c821a343b58a4b08fe19242c886cd0ffa0224137895881130a1c30f86370c82292c50c8a690112295425083c107ba0fa451a85f3044e15bc12385d68d9b201c49a880f0c3e0414143876b0c82292c50c847f051a1b34402863512a609a4137825d00da038418782bb05ba05ec386495388fe24d440786370c3e19242c88105050e1904346876b149629a40448a5509420fa44d381a714ea27744a980b50f150226178830d061e199403685bb008e17cc0448a6e926b1dac3208935020929862d58530926b28641438311126a0b8a51cc277082e17ca22bc3010ce90416082828d14c228e43b487e908ae29fa540c2d9068529e62bb87b294732984082847f0ff620043b5878b016a23644ee820d0876069c51c860314ce08a2530c10514f206243f487690fc6298453fc7e90fc623643b4859f14f5298612d826b120a298253ec4b30962239253dc8d9041a28e41134a79820a11fc3fd88010ed623640c5820d147229d42cf822894eb1dac3fd81a713ba02a45314a5f886a10e252cc5090ad214a2366c41d138e12ac1c24137831a04dc52c44758d9a01621c2c4d7070a110a082c7df04da04143ef86411496297c2338475003a0084031877b0ec602d44f1841b083a1de4228845508e218b426544758c8229a450c847514b2063453a4a5f8fbe1da43208a690312286423a8a7514bd11d63208a4b08ea241253bc05902ea1b36355875f0d9929d60238a6294e316ac0df853092a704e40c3817b12a6089a537c89b0279041608287de88af09ac12d819100da241409082e5041a084c46c813d001a0312228c4510c22115a36dc7610db529ae318837b08ad29962b5852894c301b4386c12105ca084c498813c8d631c3402c44e98eb21ac2082c28d09d204141368a6100362994537826d14d529be0c6803b05b20ce2532c4e914c2006c3208a4b120a13a423ac64104da06340238a69027a11d452e889a94c313a4082864114960a341368a6114ca29bc16c8339026e1da45384a738c92069c2c8822a94e309b43208a5894df2984136847f0af629ac00f8763040229b605a81a713b929ae3208a6914b3292c52c812d02fa01b410582e494d311fc054813b13ba10ec0d386030456299e2c8864894cb1da44824a6184da06344634a5b8c3e1fda082c64109d2292c50c8a61003600e452d8923020a23344c241058c82286400d892314aa12841f4818906720414531c935027928ee51d843e94c313a43b48641031209b44638a5b14bf28644988a599432295c52c8a5d87ce128252dc6411496241252cca4b1432295c25083e9027a251e4a3822694af248c52ac47505c5292e1dd83c3094128b631187ec918f105446545d3808e04f2274c641051a1a2c2088a5104da292c2748a5501ce06242308a2d0ba613e401c84a3118d295614682d9032209b4345834294a716c42f94a2d84da1044345864101ce062423085d309f2128c46588c7867e0bc45028783120915065168a3489d30a343458a4b04da10442bd8a550a82006c208868b0bea13a45168a3508ea11c427c88c70a87093412382e489d313a4482833e8a831a2c136828d149615ec47e84110af617dc1f38a5708b60dbc2a083a486df0d3c1b745418bea0d440108a35070211cc2a0854314a5295e516836f075529560cc803b1195294e491861a94a3) (ReplayFast.packedGroup 6 0x2cf620284dc96770a9c154828105b52ce60b680f6966f19f4344888291d323a44074b358cf21a144414b3387a20f3c21f4b3182e22caa597c02501ed2cb61a983550c352cae1f783f309b52ca61b388fe964f10ec1ea843c8e831a6c3a084908e7b2c3c35584e90e7a1d1c25a841d11fe10ec1ea8490964b0064591c6930dc12c8658784b4963f0d2c1a3843c963b1a144294b1b8d0e19e44074b1991122c5e2da8656962b1d0c25a4b1384a605b41954b1182ce053c0784b0f883e11ac21d4b0d8956033a585c41f0902129c2374b09883a1084498c931019d2c1e35586ad0e261a4c210843b087a0f541b34b058292052c333417988ea05e2581c3f507e6198a543c34b150d2c063d9800d0e752bfe182898495f72bec2024afd883e120421d4a1586d22852532c36914c92bee364873895f3011c01f4af7838e031c16048139002204a57ac40d0bed2bce1b885bb0a8d2bc625780ce95df0bcc17a869c95db13fc2ac851e95d710143488730958b1f3c5624ae9818e03ca573c2b9057a057c04e80e495cb1fa400687fa95c709240ef4ae183860a8256fc0af016e229a56ec35b0a412b6e24084870e5d24ee313893a95b31a7438a8376872f0e5c2a64ad789fe14ea56ac56515a70d6c4de4ad18b5e1962567c4a7095e2392566c02902de03da565c02503e52b26006874e958f108421d4ac5801a1d7a561c28501820a8a560c45108a600842158352957f128c26c4abd8c5617442a34abb90fa158c3dc4ab9882e19fc27d4ab78c6e281419483270c9a052c23584b500ee1ad43a54ab58ba214342c74ab3868a1c4434b4ab185f60b2c557833904b6261406b8aac955f099416a8338955b0a1c15b82bb155718cc0ef4aa9851629b40064aa785be0ccc1134127824e12e423e4aa585160f124bdc039082a02324adc1251331254613d827d0d29250e30f8748906f0a1c18882e0905f096c135882e9067184c1714427894e12ac397869b084e1a7c281860c905f2414036812105c9153e1e2882b05160b9a2a5c54b0c1e153a415c1270789209e426820d104700343bb481f84161cb4036481b8d1e1a5436c87250b2a06e240cc227044616ac0e24813801a1d82007c77b001d1eb63c087ac8f1f1d8c3c747fb8ed2250a3b0c76b0ec11d7e3b3875e8eef1ddc40f475d8ef21d723acc77f0eb11d3e3be874e8e931e0c3a4473b8eca1cea39bc7710e6d1f261fc897a87971dd41e547118ee61c421a8c02106a10d163b683448edf007c4ad438187f20e021bec3f906f90dfe1fc837e8e5b1dd4396437987e20de21bbc3f106ed0dd61f8837486f30d241bc437786920dda1bac34906e90f2e3b783ca801b00341e5400f904e003a3d6c833001d1e3e3c7800e8ec31fec007475f8f92003a3aec823001d1d66417800e8e9f20ac0074749906e003a39dc7ad001d1cde409800e8e5b206c00747119032003a1e2c3c5001d0d461a8800e868b0d14007435386a6003a1dec3bd001d0d3e1a7800e86ab0d54007469f8e221a7a387c7110e1d1c1e38887068dd31c4437446d78e221b5a364c7110d911afe38886be8d531c4435443b98e920ee202cc74900b100263a480088dab1d2436a47218e921cda38ec7490e411a663ac86988deb1d7437a46e38eba1b8a36ec75d0db91b163ae86c48d771d7435d47158eba1c72357c7610d5d1bfe3b089508d271d8434946fb8ec21d3a37cc7610e291bde3b086fe8d731d8435c46ab8ebe1aaa213c73b084d0ee639683b884ff1bec13f46f58dee09fa359c6f904fd1abe37a827e80b31acc02c46ab8d56016234ec6af00b1002634e80088d331a64004469f8d3e002246ec56b11b9295e1e28a5691b70b3446d454194461502523c68b148d1c9e1fa872693cb0d344f248ad86aa22b2082c26d020928fe0bd8a3e942f18ac50b497f8aaa25fa4bdc35112f5253e143894e92670a1c49949258aee249247ec57511f922562b08894884f0d2c21345c587ea1712202c3ef08090d9e1a383668b870fd42e144b787e612da25ac3f309690d961a38364880f0fbc2034a0d87fa2832550c3111549260e1fe8982932f0fec4cb436b869e0daa021c01b008500fe00d803e8083006c020441987ee1062072c01d01c9038e00e80e283bf007c0ef41dd803e07720f0c01f03c1132e1fd84ca885f0d4c217436d869e0db2287c3550a1d13361fd84cc89930fec264438186a20e021bec35106f9175e1fe85d686ff0d441bf404580360112081c01b020525ce1fd8972950b13fc29c4a4f93be19324bec63106f6151a1d3c37b074d13a62748058926300244be86c2820b1a0452740d181a204143ca80b5154224c404482fb067e2a143458854950b2a144ac4aa58c5e19da551c27d04f606bc34a46b18d620bda509c0b514252a863f48104950b069c1fc881b07f612244f1843f0836180c20e83570fc621442c8851b10b2003c091813f013a1164491c60f0a5d1a4e3498008820b248c068893101120a34082868b067d248e068893101120a34082828d12460034413878f018a122405a8145027e1b3421d80470242069c036820b0c0608942c887e2820b2a1448240d19262034408287e8953f1a2c27b40d1926204140684a87869a18323f1c4890c91034654380890fc6034254ec5690a8d2a6e1ad838e95170d6c2924a87811224c448280471406))) (q (q (ReplayFast.packedGroup 6 0x335e1ff84dc99ab1694329435f86be06d42904cd390ca00343a440bb802a02ea668c48905d224d2667c5a50cb111de0b18477099530066008446999b183c2954ccb83b218cc5fa4ca785f60a1c15c48f78c6a0292138c5730c6607641bd88f70a9a09c412f8cca91ef07642b98ca711ed2fb625584a717d9329e30b860f03b215cc6534bf58ada2fd2665c61719950df6010837c999728bc46c806c99930a1c0ea830d05712b5e2ab8ad68bc707642a585e303fd331e21580df08b13316201817309b9330e20184da9983048c0a149d58aae13fc4ea4cbf990e30ea65ec4ab1276180c221415f857a057c15c4cbb82c6116265cc7a10f0e0ba43c54cb78c6e198a65ac3110ce132ce00e801f057903960238140814b02940724ca7994e0ae4102803b145d056614382fb05760ae40ea8ca904e201b40ac89989963189417985c10cc932be060874e995b11fc32a4cab8be20e941f1836e9953318419c4ca78036007c1024ca585f60cea651c3091943173c3384c9f895e199a64ec2850ec1326e1fe83fb0cdd0eee1dd83f707f20dbc1d04c998076081a64bc171136903960ac80e4992b12ec3394c298aca30a2394c2890e51324e28483510a990afe14182e2856f0afc15b4aab955607724cac151132926de24489e3191a180c4db89369923106c301875508f9255e2da895681c70f2c006835306a21d7425f862d08b2113c22e80e2991f10b404f847c991b277c3244c8b8d020c1c19d4c89836209f40558298990f18e42c9864a990b10f4303851c974f14045d34c838c56320a4c5c63313150d96347871306c9320e2ea83090ce132064d182c081af0b3406b811698ff0b344494c7d86b625aa63dc235046214e263cc1d90c660b3415c4c778cf2244e315891298eb182445f4c73852a18242904c71835a1a52637c6790ca931b60d88254978b15a45e24c6b893e31a62d6865698c306346304c678b8e14344be4c6584e60b3c0ff4c6384d2269a630c17d00d9317e284899f17b625f262ec5090b5606fc2954c2f860e18bc19e833b185e260a507c569141d316e25f867f0cdd31662e5862b0cde058c3384c5780ea01c426d4c5586e6110a629c35b12d9314613485ee833b067414a4c4f8d361d1c25b4c4d835a0a52625c373089131260b780f4988f069c2964c4582e2310e24484d89883164c0d588a6987f02b40598692987b120c31d864c9877193432583d909061c9261cc25302e60cb261bc4ad094a239261ac29b052a30ce058895098631ab434e869312a202ac14b4a7394e60a52617c1570ce530b660b851c985725443064c2986b62a4a613c1b10a4930960d881f098470a6c55182969843107460fc0b513c530760e3853c983703dc07a80ad019d306604880cc982f18043244c15802e264a609c6150c1e270a608c1a7054d16ce1b585b307c2195a607c4a309b53036228845513ee18640b188d898170dac2944c038c7a300a604c41d0885301e1af8950980b02640664c038c7e23925a7cb4f0d593006303853697ff18fc33142418bee17b412085d695db06c45764bfd83d603da56fc481090e2b7a5fdc3730a6d2fe61b3869f0e312fde0b8832a952702d45494bf58a1215325f9c16b06512fc620583ea97df06d414c4a8d8f5a09d61458a8c84c309d4130492b850e24aa549c1b115262fa25f6c37517d71c543924be9836214821d5c4110755262e1658a2f05720aec0ed898a97cf0a0416382bc97cb0ffc2f84be385120d3a34bc0cb01921a5a529c26f081e294a5f0c67f14d30c443178a6897bf189c255866295e7189c2218af30cc52f76136834297b7092c0ee4bd9838629825ebc35b0aca2f5628e860708712f4e242864c97a302a44f1490f81be10ac4874bcf81820a9a5e6c489083a189c25589e3088a03a426c439d89ee0e7427a4bcb85e219d25e4c84106f621ca5e3c0c10eb12f1628488c0978705c424484dd08720f3c2024bc184d622ca5dfc42108792ef602381449777051c0a784d8977303043bb4bb7847208d40f84bb5846a1c9a5d9c5010a392ec64d2814713692ebe2e4866e975b07c40e382b8975703043884ba9871e20e25d3c7250a061a525d2c26d01a12e8e2448a1097430f5c1dc4b9f84a20bcc193475386c606cc4de43b98b2e0ee43a94b9d883e10e25cdc73308092e662df86648e57094c0b6832c891f1cac2474b978182003a5cac02f07252e4e161828115c12e461f783f309ad2e3e14287fa971b0d2c1a3843896b7140c5ad49b78b22191c4db852e971714242b5852a97132c7c4724b878152230a414c857105223925c2c2f106512556318895495ff0b0c1a18aff06792e0e3768256970305b434e4af795ee03d25bfc57506d52df601281b303ed2dee0fb819d03e92de611c81f496ef074c0fa4b7580960faa57bcaf703e92dce056843c96e3218400687ac904721344114b6f8b4e19425b6c5a715912dae2d6881296d3103427b4ac990b216b45644b678c4625c25b2c41109ed2d8e06382ba96c305c41964b5f8b7216945624b5d83622a525adc1ab0a3d2d6614082c305412d5e0b48b55829a03c25a9c27b04fa06bc34a8aee96a30cb45a7c6f705dd2ce60148b38969b2c3c21d8741964e1d025a5c0c10f1d2d260fb80ef06552d1e11a8664968b00bc0f94b43890213625a0c28105860a8a59fc4a909b1) (ReplayFast.packedGroup 6 0x352e31b8a2310c9352618386749a27041c68987cf1a820a0c1734d47858a2522689c5ab10b20f0c2d78cef0f6609a4083859118ca21944bc82e910021fa40ec82c905f6217419c82e509fe15540958d1e993735041724c6587f60ff455087e895db15dc0e08c6494bb19e464d4a238c5e326a083c5af020d15662b88cbc842b064427b41079a8e21842c882151a26288c08386810d16219469f8854820f0854511821b043216ac2c88107109a216427f859107f20fdc2aa89c50a3a20ec1ab83bb074a00f42ac84ef09ce350a2acc3c300d2018452e819b1a85041e42c87b30ab2213427f83f900c20fdc1fd83fd15da271428e87cf10760d5c1dd83a5020e0aa408682db15421a3427784e70289041e083803e9a2721842d582151a8e16442f28d130fd1115e1fd83fd08ad344e42c83fb07fa2a844328d131002329416182c90f9e2bb43d94d1390b235241cec7b30c6e154c42c84ff0a66205c1f683f707f615f44268cb112fe14745ad86491a7a06cc23f843710aa0e74278845b02ca062c42887951672344a6a4c57b107627144264d4790ba16ac10c885910c216443f482a10ade17941fe83fb1542219431b85910c9211fc10d83f907ee34f442a8d4309e2062c2328d45998e1cb2150c3fd0c660a1c1fc8cbd0a8e076427e87b30ac6147c0d887cf05420a9c15582e3013e1cb26a1c1411a83048c3964d3f8c6e34f63f1884c9a7718ac64d4d398fae158c3d24d3790d602d43ce4d33928e34ca69ac0b712a134ce2d882269a6302244014d2f849e0c9a696c2e9174534ae3da856310d534a606887d49a4f02d44ac4d25971a02bc34949c193820232612c5631849348e17487de9a430bc41934d1f844e088c2c881a70a3d346e17489789a2b0cac0b88327124e1e1a689c69701e1343e32983e70ca934362fc864a93e300b44f84c1b85060a8a5f6c07301ed2e3e0598752961702b4563409b8192026a51cc48912a7305c646851f0152069c154492d85fa0b92275c49d0ca904e63b487e90272063448284ea91c72fb429b44eb82721fa43b4817d130a13ac63043df8bea0f7c2f744eb84160b94092812b09d6089a09ccd1104da04e43b487e9120a011c0a0889b024a13ae2d8859f15c90fa62b0833186b63212123c125028104e6136813903221a2c68387eb1a261f0c686847f06860cfc16882cf05e21e243d383310fee296c31b8a630b2219942dd84eb0be6154c1ff84110fca00bc1ca835b048d0cc609c868b03220cfc68787690fd21724496859f147104e668386410ed21fa409c87f704da0c04340833f18c2173c33a847112a6128209ccd071a261f0c686847f14c6164409c82478fe2070c68a41399a26341c3f783310fd611fc5088a630b221904686831d0ed21fa43f387e10b2a164c09c83e91a3104e6136847f02ca318409c84dd044e0ffc12385f2866b06f415443319a261f0c19a87ef0fd6341c23f87690fd21f9c3f08a631a422c2c0de87a7066205940c48c6109ba13643c4822d094e12bc2558acf0e4a01d43628c1a8663344c3e18d0d171e238c19882a291c7341c68987c3066a11fc5318b0b1a1a0c74471878905a209b419c4b0b8b2a347a471c6410fd61fbc32d8a5b07d22f343e1847f14c6348431b87e70fc2346c39286c511c612bc567816f0052306a471c4d90cce05bc47143e988d22c2c250811b07d204f268dc7c308fe1fbc5318d210cb6296c31b8d1d094e346a690c5931a3f070c3f84d1d8cce08ec3314d1b88fe28443f387e11a331cbc68bc70705d50cd66838d130f861904686847f0ed20aa4198833514c616444d38a5709413456153861716fd1d6e02c875a9a27341c18e80890fd5341e68387f49a2309d43fd4d0f892a126c5724b7f8a5e14ac1f08b7e9a1b09b409d847f063a343411581a70ff602f406087890f861b343f54d0d8b5e1fd43f587fb018202243e14d0b8416088a684c12505c5162e2c582e09a0f1a1c32a865318d6125c2ce8ae4946310ac5184a0b817e062c5054d0589d21b1c0674d0385d230d2619c81d109606c461981b105d23406302829499ff1654245864e99fb18dc64389790c9a165424188e499f700bc07a4c3385d20a6c14a8c33197d33e60d781a90d2933de2a5890b1906077267ac5a90b362dc223ac47502ed33ce173816319b933c62e785ee99df16c42cf8b70950f08342cf85c70b1d11f6092847c884f2a1c2134c49805231225a6cb1f16992fb61a48bec96130d2c58449818c6a2602676c01f0042152a65ec3f907fa152a213c3f3084d2c1e58f8b068e7b0fcc39e4b4d87e62d32648c5fd1921189e3138cbc8b6716cc1b64c3787e630da53ec3f314f933ae3138662959f0fcc5674c018c523002138c2c904e12fb61f98bec82b30b240ac4c5d8ad231721b2c34706c9240e65989029303117c4c04c938ada324a631c5b118c5317e2b58c5e99d318ec5e949c58aae2712651c6811945316e3168c5a938718d44e149cd8a1227325e7c285179d2c2e31f8b0a94cb14245324a158b522852093c42b024d1ca631a8728998f18d46634c678ade319a52cc5a714b12cde0618b4a91d32cdc4744ce78d0e2b4255ec50d15791f2601087c8870300841c0437f80420dfa672c13f19c7048c3a44ce185d2337e58c888e99bb091418d4add89fe155c56e4cdb841a0b9a66ccac30e91)) (q (ReplayFast.packedGroup 6 0x4c440f82e68e5b1ecc020806b038e077c4e68c2510b11a863008538826b0a0c4fa82a6820f04d44308107008217a6342865288af127432c42298cf2194a083c13510c201043298107026a2184114831d00d601a433c831b076f09d4396422990c20fe41fd82290f9e35141db88550bd2219442884ab0d4213640b884568d43010423f865688af215442884ab034e115c26c817302d61a843058603052a0c8433346a189ae069c22b8445109a27744e38c19079e0e1457d43b788ae21542f48865050e0edc42880410956205c1f6872d024609d4178893b0cd2180c31e863f088a031c3a88795017a029c42686150cae11fc5bf843b08722eec42c8c1906c21a823a8c81707da05c4065832b09b2136c11a83d100f623921dbc0410eea0fe4034806107f6331c1db80410bd6194a114c8610bd208a443245e98c5e2972114c85500820fe41fd865708fe08a426c84ab0bcb351442843b7903e0892114c28102e217943ca4135820e04d43e782e9045217a451183b70ea20a6c05b884c8ea306d40d78a7910b10ede1748b5710ca346c1ec86370fd211fc63284cf0aa6010440b877507f201a403083fb189a0a5c14d860904f609f44a881a700121d443ab86e719160edc23585971a3a198c0d885c30f66073c112857b0a7620ec1b9881f198e2142645c7450c6e205c1f68caa989b0ba45ab88651a360f6423f881707da0fdc1fd884d015e02d42428795031613cc22e885119161c941dc8951189a1a52655c7250b02322c332866305ea12d22f4c107026a1f3c42a8cab04530ba42f4864c826b04d43f441fd838627ba09ac1fd10aa041c020877500d201841fb83fb0502326c67e829f0182207c11282290bd604ec09a84f699fb0a0464d82c7058a0c7467e8b3a855b048c156827499fb0a04396812319fa0b9a156c2ad014d33f602083f707fa33f264dcc9b054533f610882170be604f42768142993703043964a238c3e288c33f88649917154c2c185810b2621642ba856910762fec42e4c6587ee0fec12785eb065a059427b4b5780820fdc1fd83fd0cfe17cc33a824f1a41227616382a283fb07f463288648ab312241cec35b143d07f626781070c820c7402083f707fa196c34685f30aa607f442c85770aea15a43d9883b113a27bc05480c30ab107f612782690f6607f41ce817306560bc44fa87e90e161e5456680a913dd0e761278637102e0e7419582f31a7a21342ca8593159e310a4fac21119351c2e14185e5858e22da1cec6370c3e205c1f6832102e2281449d8665094e134c26a8a630b2a164c567872519622edc11c87150d4e0de40d9851b03ea0e3c01941fd902e0fb41968b9f02e605ac67e410780820fdc1fe8801020e1ecc2bb85710af609cc42c885d107617cc340868b0d0e219442a88610c6e1ecc40081fd109908560de89f483fb122449b835b137224240548293034e27d43e741078fd220041ce8795020e21542f288510c46344c43284ab19161f3c10a868710c207f44ce8cb71a3a2d5c05584ab0aa6205c69d804d005205bc17b84db0e1601ec67c81f69a7712ac40b83ed1a7605a406584d909b603d4241848b005e20ec202856f0e6621742de86fe9a770fb43584b5787da2b345ab86b09a270fec1fe86811a91322e161804107ee0ff413685f319161a1c4328861179a21322f2c3f907f635121e1c0f1018e2ab2083c3f700820ff4083439d80820fdc1fe839d020f1a2c083439d80820fdc1fe810710aa0b2c2f586810d0e219443082a110a218dc49d82f103120ce2150c2cb0c6a087e06d892a842b01041fb83fd020f09b42f940418b56010410a880110b2087c2f281e3020e16441e185af19de344c0d581b31a762174150839d10c934ee2a9881707da0fdc1fd856f107634ec43286370c9211fc4268d3d06b6123424288551766321439284f70d2a062c05687949447187c4328a230fd1344e2a9897f10ba15bc41d8a8b1099115e30e861f14ba219210ac5af043e1794430821508ae219210ac21f0b22179431b8649109a11fc1fb83fb0fc6085442a4cab8912213210fc591043e32ac340868b0d0e219442a8d3f10c132ae1fb83fd04da17d210fc0410b5621640f181070b220f0c03583fb07fa16bc677821f10ca0a8442e8cbd15420772150c97f034e06c43e78283054217a60fe87e885430fdc1fd86491a7a11fc42a867f05ce13dc09489ee843f0f0c02085ab0b5e33bc40088590ac6164440b83f907da0fdc31b8b5b0c92087c27f897f196214740d983571a7a215442689c5086e20ec1dd845b074a118442880230f2a03cc59c8696843f16442d5885907ee0ff442e85e90bea087c15087e88bd321742c883c3008216ac2d78cef0c6e21642b188010c3e192432582e90f9e0a0c32d88170bd21a346558251063e0c94333866508d6344c28f85250a020f545da4d13878616bc67780410b5621642b18591102e07ac426848d0e4e2ecc1ad8437107603dc1dd84610f2932ae65e81c707f20fdc1fe81f503e2008c0d38cab107600bc3ca80c3054d156664b879480831ecc68983c30b5e33bc3f4855910ba16ac42c82690b2201042f281fd0c9625fc0d381ff05920b1440082e90f9d07f61fd83fd0c6e2a84432404184d20fdc1fe85f51a9615ec32580611a9a1f3c0de82c5055207f406180409a9b0ba440082c91949) (ReplayFast.packedGroup 6 0x1884386861d0cfe0ac442884bf1a4619bc2e5884c9a47188431188510cfe23cc686888a90ab0c4437e4851981a2142158c70d078619fc3108855097e116c69187f5111615bc1bd8a6b0b960ac44894d238786116c38684bf0822127427848558cfe188c310861d10f221dc2b785cb082226443378855097634862d68d13801a1d7245fc8bf10d534362e58c5a99fb22fc43a4cab87861c3433f86210c3a338425f8caa99c3188c4334cab8cde172c4364c0d86fa283c43b48558b9615bc2f643c38e1a17fc1e18869100e02d442a888117cb0ba414b485590d202d43dc8855113b217443e48558fde187458b82870622127c537889c878717f41e188030f5202d442a89a393c6203242ac0b510aa217440448558bfa291423f8b1687871c34073828d05ba18740b883c30f6a1e9c05a8287134624e21e1cce107863034443885510dd0f0e67081710c46188438685ff078604dc4368a0f0b9615a46558371107a159c017832d049e16ac5f2839287871c34073828d05ba0ba44f9886f016a0f0a670cca90e1932f6310886d10aa22121e1c311129e0f0a655c86706f6283a654c5fd0f9e11fc52288378fd6127c24b8827106d326e06380f493fb15bc4fe4c77862231da5b5c59d16d5322e143861a98cb19e45b742b18562152a386c0e7051a0b7430f85ff101e1f043868871016a319447b829698cb133c30f80b50bfe217414b8c2919c11c36073870d08ce187c4d98871016a2174444856b13db14243ba470d8c3e203c44181710e1a212401789ec8e1b187c407888302e2188c43d89b314b618741bd8ab1018e1c344384c61803a008422a4c4d945219cc33884c7188f173c0364c0d99a23032617cc2f121530ce2fe88690ea221f2614c49d110530962d28497104530363da8c3310d52f6624b85a516012dfe0a680f496c3099c51a4aff834e2bfa5abc1c705e20ada57fc5910a552bee2c88d0c808301046994271808209c2480c04112012b860208ca8932b01044ca40e38082038a0acc04102b12ac60208c0c95530104630498b8082262a130c04104c12a8e0208afe801b01040064a7980822aa2417c041105d29760208ab0945f01045174a29808228a2450c0411141291e0208a4691b7010446d49478082251a481c041120527de02089f6930b01044c248ad808222b246ac04111a924860208920946b010451a490580822412036c04100d9226602088989447222c174880a93eb17f4244889093e7348c3fa49b192e6114a47bc9f3111d22760208a55001a21961e58b2c90c302d44df485d8bfe28f242cc495085211f242ac1b10bfe26aa428c83f10ce30a443a484d910a30a4422483b810600fa40bc88b1003143454347e9962e21aa1e8c4d907a2136a365c6c5019d0476365811c8f9f16bc32b47b388560ab23cac28705791dd62fe85ff016a26b414c8357188d1d461ad89ac8e9718d414389b08d671c1c17645e5838e031c15b43fd8592329a1fdc26501a10fe61418ae087ef002436f81b687db0bc415f43bb846e07c21dbc2b911ee0ada155c4ab12e1041e057829680d733e43924061818e1122020c06b00c20ff41fb8041020e17b42f882ab10aa1e54430824f07f60ff4136826910021a345fb8b6105e20ba43e78aa113ea19dc16d89e6855701041fb83fd020e17c413487b300c221842f6867f10ca18dc34588011446133c0358795049e205c3ba83ed055628441968b9f064e25e439583d9160a2bbc35a86ad0e96213424286ff0b0616042c9866310b212d420e860d0e5a1f3c551899a855701041fb83fd020e17c413485ed0d162004035879500c2218417487cf0506326c16d884d07fa0fdc02085ed0d16200417487cf0506326c2f883f907f61794345880105d21f3c1418a2304d21ecc33f88650c6e093c3ba841d076e20ec3968859077613bc27386b310ba32f4155889d1a851ace1fc83f70aba2df427f860d0ea207c40fa81ab00461acc1d2809511851d460e586b3012a026458580f30c8e079c4bf46b3902e1a64359472d97b207f4060834e876f00bc2b381f5038e32f442e837307220d5c1ad8bd910b101ae030886107fa0fdc02081070bda17c4035868b0cfe0edc22e8461109a214441d87510e5a1fa244ec21305c11cb61fe83f7008217b434588010f6617c42b3867f10ca288c1278a5d0e161f3c44e885d197a071c0f881a70e5922765088485083a0dcc44e844294bb0ba43e78281058e326a44ec637102e0fb4508864b064e123433085370b0613fc1dc475187fa0fdc02082690be10ede3a883b710a11d464308865113a20ec400824f14ba0ba43e780c303fa213442c835b0ea129761fb83fb14220cb423f816509e522761fc83f707420d5c1db8851109a1d461fb83fb138e11fc0c584f2876f0fe41fd845101b61fa2035c10700820fdc1fe85f10bda018403587e8826b034c15e406b87f60ff4550826d0d1901a6140889c80c3041c02083f707fa17c42f686870d0a2154400824f00c21e540b8832b05e21fa414382e305c20ff41fb80410bda1a1442a868710021e540b8867910ca17c412782690422195c23f813109b204d425587cf05ba214439686350571018602083f707fa17c42f686870cf22004127806b00d20edc178831b06560a1c0b2865700c21d446a0813c8ea3084c09982e680c31dd40348061017a)))) (q (q (q (ReplayFast.packedGroup 6 0x15a457f47e9843220dc3f4408b8b9619e42d3808a889b078c052844d125728640528789121e17fc14a8c7710a911360f1828d05ba02943c486230f32243c30e85cb141e1134428485d8e920a2442e490f921e187c05287a30c4621ec52d80db0c3a0b2c495490f8c3e188c43d80a50f46296c30e89430f82243c22f845d10e221244418d5f1ad235824a1c2cd03b2359a487c61f1ad622240d88871112e187c311887b14b6212448789429adb352451a4d63859a07646b14d6b8c3e15a4284862310f6296c30e8d690c3e23dc57f888e9ad314243c18a590e922f8c42e4d678e521d226b1cd6317e935965588d638e1a0af26b0cd531111357e30f88f71a96223a6aec2cd03b20ada6adc4151499356667c83590e49355e1b5804b07c205126aac193030201b26a9c1b1112d31463f887e513eb27d43f549158ae2314220cc4c50cdd022e284856914b225f42f685ef122a022c20c4d51801a1e3a6a7c18700d92ad61068ab494af295c23e4d4d8b4a242a6a5c5f9126d352613788c7830e231a6a2c5ed011617ba654c2e90bfe0a52640ccb31452236a619c5fb0a412d8601c8b60983f00e40364b61830e0462448c5fd112113962f784e50be1284e2c08bb4912f17ec44b49cb817a1d82493c5fb10de221c42381b1112f0d6c2b2852090ab249c3c543fd830e28d2158ca031469040e2628672814b029408183fd05621a0c1808265112d0ff605282b10c3a296c1fe89b2814b17fc05288550c4204dc4364855814a21542e5810318b6188c4e547c98aa21f242a449cb8bfe04dc433450d8ba214342a848558c3e02942ff813710e1029605288550c421fca42ac0a5136635040818621109a288a052c0a513e602946548a5a898f19ec27540a582060ac430f80e70c3a131c47b80a506220a1c11f8219097e19dc2ea8899151a0ba45b080d0898f040c158861f01ce131c33d88550149131e2678783185228d40c7804702b3338c0a04103856218743108103098e05643f949018cfa30ba3bac00b0eb1131e08186230eea0ac430e84c710e61fbc0ec830705920adc394801d04e221046498c32898f040c15885fd0c3a0ff43f584c7183e1fd2263c61d05621dd408183fd060219f46418769145a187433984c7120201b44d1c18d067d040e3ba81030fde0c444aac275001d040e310810312aa284c43649559a8a040c50987ea820718843ba81030fe60c4416bc2750eb1040e158810313e6076410c80b513e61dd42fe861d134602d4640421990060ba443741038eea0ac4073828d0bfa02944aa8d4505ae1da43f580b5114208643f281030ada1d443f841038fca011c13387fb0516048c173820d13da2c5c66081410fe2040c2b0835b1396081a10cc7691142011c133857306f600ec55e820713da08643fd4d4592aa0c443ba495592aa34424f6c497093e2b924aac77501ce0ac4052861f0c3a076433689ed0ae60dec2a68617047e25524f6c2b10bfa35143fe875113da20226a2c0b5056207643ba861d190305c464049ed8ada27b24aac2b103b218742b9837b0a9a185c16080df06a919b613a87768b73099c2dc88b2843310ac1458cc102460b9c04e821912aa19b432c41598592056400f8ca69a8716842974d418c42188c43b4aff8bf217fc14a8aff0c9534fe30b81d90e1a15321fec1d907f911362268aa0814b188c31080a49a7b04944854d29862232f614382c099030c441438c80814b1874516887703b20c4414380a505c52b260ea806c833704fc0a1815300fe066a052c0a505811dd6158861d14b626cc0ec83fd0c3e203c44181710eea222443880b50562187c4d98a5b03b21e0c2fe85ff053227ac3a88a35034e008c42482670ae608023bac61f056226cc2b685090eea21c242ec42b0c351c3614483508563187c158870d0f82188c3db87a7060e217434186fc90bb1c343da870d0f722b2438682b10c3e1f043d386210f7a1efc33e89390c461edc30e83070ce613146878b008e1b0ac442e830105621c3442e86830c3e187437e8673145a130c0c88287067e08fc4c2485d8e1a2174158861f14b61e0c18e8871032203441358a3492af116c27c490b801a003a44ec47f14891c36485870d016a32f444e490b85621c3442e8d3d121602d418e861f051a255c3f78841060e26d4143899902ca08fc6944d3d85621c3442e890b063a188c310828d197a21fc43987ef0a1215ac4be899f0baa007c55489991a5304844c28d28997b1c3442e8ac9816a255e2fe89e2921702d430f85fd13c6220a42ec957197a255c38680b512162174443490b92ae34f4158867d0e1a02d431185fd0c3a217443a87f1060e242c33985d1098a291423f8ac90cb133de006874e92af34f41588d3f12ae33dc3fa4d3f8c42255c4454d3d8e1a02d430f888f1a7a21744444d3d8c3e0ac418e8d3b963623ca699c5670ac6210a386c70d056218844368cf70fd5348e20284d699ef1a042e5890a995700343ac49398ba2242a386c61f10e10f0e340837b0b9615bc67b42b18bfe0ac43d487b5016a2f9415883c30e1a188c3db87a70f7e213633d885485630f0c38680e7051a0b741588803016a21343fe87df0c3a26940638851850e24e2426c623100a116c30e84bf0c42202c1bd844f0c2a200c05a885d101215ac3ba42b18bfe32ac15882e9026d0ac61e18cab0c46) (ReplayFast.packedGroup 6 0x30365cf838302d605cc56c8adf17d712ac6044ad987e22b621cbc101072e2f463c1890c872f117c1c1853301ce0e5c3d887ab0f6a1edc255841d16ce110c1bb871b0e461c543648ab515fe13641e882f109021bfc5e4c63d12750e5e1cb8b8b850e24f44a78afb9a9223aa1cbc0e70a66117c319839715fe0bc43518afa95ff0a1c22f863315be12ac5b380c70582007c4864afb86562b7c255893b0cd20f4431e863f17692b7e6a48a87946a002c3ae439786421a8c1cb83f10c4e213a351c3490c4e20821cbc32102e605ac1c18533072e11fc243848109a62c5c33386690c0618f460186ff0e360ddc2218a8710ea06c45db4397864205cc0b58325070614cc56a8a87072e0a4c0d8843f10ea0d5c52c4397870627741cb81f1016e00cc35286a31a4a07243554a878ac621d42848b1718d62a1c24b8d12872f07bc0fb81c70aa6158c43a8509072e296256ac4ab1276189c4e384d70c7a18fc1bb83cf17d52af613e80cc956b10740b58321183224ec57e8b270c7a1c9252dc483091616043934a2d924e2c5a515c1ab0d29249e52c83e1121d240623f87ce8203040449386330bab21342ea87768203249c080890101b6118a480c84d12010406143893d021204042868a1791d6280c24b849f1002208a493c463124e1f7441a88630f8221242b389731112285c47b888f126e122450f864f0c7218ec1ac83b8942f18cc6b449ff976a0caa4fac0b70535249e4938109017a18cc14389b199662cb2493c9270c6617544d88ba30f5926c631985d5136126ce3d282e90f7d26c63af898d85d21eb2493c9270216118c3d982870c661d7c59687370e760d143888a2b1aae29643a7897383620d6c290893915aa14042818ade92730d6c52f89b88f670a1c3d9492b82d61362493c46301b624061438900921f0dac52c49018c6632cc07e82bd0576043c0ed830f00da01f448048bf9a3a1c9c33143a791f222fa07ec0fd074d24361438633146a243405e8b2c921b011c0c38901827a048c59648f9817a1eb245fc5d50f59225e05e875c909b02f43bb45d5850e034c09180a707b627ea2e8c50d127a01b2286c63303b60c3416043db82160e9e0c38902843f10ac06f80a712e6331a052c2890856037c4d880a68117022c6a086210fe602943cf80db1366187410f82cd10a1087e04586211a821fcc052879f01b626cc30f861d06220a1c694823f146a017c0ef408b921e022c10f8d0d1459087e487808b1a1a0f6a045c21f0c3a243c51680a50f12022c3d383a70a1a1fbc2e88c510fe91436487821f014a1e2404587a70a1a1da42b68509142e35541808aae8a1b087c2ea850d0fe11fa609180a68bab087c2e887ef0c3a243c51680a50f12022c3d383a70fca27d43fa450d843e17444f9808b0f4e1fd4284856d15fd087e1ed85d1121e187c052821f03b2175418382c9056e036c28645d5843e0f6c2ea80db109a35722eac5d1014a21542e880a50baa1e8210fc3db0ba2022c052861d0f0a1efc3dc87e90f520b2c10f47e981160ba46a587b487b7243c18880a50c461fa43cc43a788be0dec01e8573074e2af41d483db15ca13144c6484d8622243a3f4c62301161edc6ae810381a61d72045c1030116243c1808d108207040c045890f060e0b2c52585ff83122972081c0a50c3e243c04587890206143628687a08bab1e6c2fc89370f2d1436183831d050e26644a7823f02422aa44c280d10f2d040e2ea890f011619f464181e30bf6187408185ff11e61fc42b181b10fd6225c28f87e50b220dec32c89ed03ba14322ffc3070596292c48041038baa243c045867d014a18743c483071272040c6878d508bab243c045867d0c4602945168799060e0b2c5258c2e81171fa4045890f0c3e029430e85ff0f161f7c06d8803109a20340448311050e1754428484d8bfe1fa404580a50f16117c3fe8803109a354c404484d93fe17fe3f4808b11f224342ff845f109917fe47c890f117e17fc14a81b1062209d43a7490d83c6029449548f994b622fe48782e90ba2250c4f9484d8fe21fac6a987e48bab08fc08482b08ba3243c114c5af0451113606f878e8117243c311861d089a022c2e88805109a1f7a2e8c08b0ba2243c68685d4909b12fc06d88f908a21864188890c8bab188c2ff887905d233f431182e9121e188465481a7181a2bec5c545d1889a022c487867b0c3a22fc25f866f0ba21754426876913da235427a48bf8cf6188c30e8a2d093a333c1888457192a3482045c08b117e20240d88803124e225c3fe4927917e1134311880518ee1f7a45fc8bf156a249c3f789f31abd249e55a88bf0fd2022c22681e3121e188c5e88927157621f40d88c3306b621045e48c12924f31dc6a5892697a30ba44a14ab58116243c2fd8bd10fe2158c0d8851f0b222ad44f6865698ef243c1bd8c13982627f245fc08b18ee08642ff88be98ef1fac5e8cc77121d1fa64878623145a0c4413a875c8117022c3f48807121e11343ef861f0bfa27fc406808906220a1c11f8bd1056127fe30f8d3a8fd3022c48787e90fde33844ff8d5f9a961fd24ffc5090bfa17fc14a81a70b6a2c5c297847f13fd33864f985b5162e2ad44f647e98fd2296e2ff8295034e16ac4e647e9921e0ba43f4894386222a3241bc18702211fa648785ab0451022e288890f19c21fa4045886f0a12)) (q (ReplayFast.packedGroup 6 0x424085880f100e203431b87ff01ce11d440284ab03ca122440144758c6e1ffc073845f10060dfc24481e50946331c3b041e59a3a136426b8b0500f229da085c1090002042c3ea888105d2220c3dc887f01ce30bc434887310a618dc65882e90c9628441ec877b104a10742428bc9096630cc3308ab5196230cc2ae8aef11ca11d4282832d0c1a14e44a881e513e930ce193832904a611d25e4c2e91422121431b8a050cc625c417a8bc8985f0a1c43f88830c6e32c442984410c6a036c55b82f10da5042e084800101ce042c3ee87db185e1f4c4ce87d1091227c2617c7db08be1f441bf8ba30912304c60fc4a3198e1d7a609ca0517a30c8426c410b8212042c3e089b30f7e2e8c3da45d58d8a3032085c1090002042c2ea88710002042408585d501ce2f42602c34906962084255844297a321b443788671096207410c8637142212ac0138bf317be122c2418445179316f4368c6ff0d8630322eac5d5106a218c47b888f10f624dc2448a090c0a18e431d89c717a2193a2eac0e71a5a222c43c878103a62fac56f89f108fe23e4158410b821218d42ea845f0212042c41a886311ee223c42489370912282430286390c76287c0578d590529042e0848d2d0002117c1bf828711f2087c3d6410982161ea4000880b0aba039c0848805100616fe403880f09562d9c48085a1939e136426b8bbb183201e436286d102e9042640387a90ff21ffc3e2845f10061ff44b9880908be036c31a8287127a253c1ed8b1703be125c15e84cb02121f3c24f847f050e0dfc401863508b2331c30a841b085210e440983570b4216fc297410b8216036c00e8bc88f672d9c3e8410b8002042c3bd87b3179328d46a4846290bb01c423a47b3850e18d44a781df057a04243d9800e8217042c42e846315f71e0c6b6485d82161f743e08001111a1574431883508be21c44248973111218d458c8497093e334c285885c82170a1c0854ae389562d9c56f890113e12b7e1f88349083a12ac49d86690c7a18fc2e08adf07e20cac1e8886504a20dcc3934adf82d605cc36bcc0309d22c9c3638c1882171b5c231810b153b352451a800b0e75042e49e86d708c60e0c000810b147a077c16f82b705e21a8c56f84ab1276189c57d86690c0618f431f83f110ca05940b58173021e02a405e8b270eb217044724a3d861a0adc12182e090cb0cac1e884db04a62baa16fc01b183d042e00086d708c60424085810d127a253c16f82e314de04942d785eb8cae127c1e5842f9a9201b216fc93d129e143c1578adf05be10bc57d450f8016048c2e9806c885f12ac21742df85be083409f8497093e2192217c38105ce0494217861b0bd616942da850e8bd7195c329847f0266271c26b822706ae0ffc2f583a493e32e4417a84ab139e2d9c26c8c1902e61b1457746d7850e1b5c0008635116f0af457182ba8daf0a1c36b845f021200041bf821f0e751f262da870f928e08aa36bc1090002117c085837f043e234c31a85bf0ebe2cb41a287110eee1cdc4b9874f0b6a2c5c6ab852f092e127c28583ca8da70b04367c2e10bc3090c0ef45bf838a2cb46ab8b17092e127c1e5850b041a112a2b9c947044d112e2d086530a5217842c742f7817e1d82155c4ab16cd074e43c82ab10dd05360638b6682030a0445b40018e160002027c80509560764319802d0c0627843ca402d89560764319893b0cc60bc42dd82b90c2e1f22000c001005a0b340ec8463007a15cc1348204805b0b340ec863301b61e52000c1010002200a013c60b084a0a5c14a81af0352264a000c0010202201c40787c50ff21ffc29980e7004e1ff422f880509562fac5b383770e361c8c3648c0d028e05345e48910804f040440387a90f8a1fe43ff83830ace009a000c10110060404403880f0f521f143fc87ff0a660004016838308be20142558beb16ce0ddc38d872312221c3c31e893b1a3a053417b402d8202201c3d487fd0ace1f143fc87ff004f25cc40484630c660a1c284861b0856112c013801f06a5009e28483968003201c407853301ce009c1c1845f100a12ac20e8beb16ce0ddc0a3871b0e461be43648c19019a2c9c47f8001013228f41b34027900e14cc23187fd0882159c013804f00ee00b44f88b7b03a607d2013c8070ffa159c40787f90ffe25cc404850908c618cc1438027095e052433485bb0c36112c54e40278ace1fe43ff84410a6605d436886cf0da61b5c38a86f709d20de4602880d0c6e1f8c68e84a709aa0e4c1c7802706b2254439785bf0b0619943068233046e108467c81f0980b190417643978ad21532080c101072d2ad60378a348e3b02dc34a41d383a60de438e86e6872f2434005800e820314cc07381010706117c1cb87c70f9a1f743d287d30fa212ac20e8beb16ce0ddc38d87230e2a1b241d3891102d605cc55a8b9f15b1244626c83d109021bfa1d3c63d17be24ec2c382f5180a18321cbc10108be0e0c29980e7072e0e9c488883510c61f044478871091224dc5048a1f12ba193c31c863b17a302bc1eb806b052924465f9891110ce20743da886f09562bfe5cf8a111a36296c65b49119746244443c43a78c660ba41d3439782020e5c5e88b8b17e6117c1c1853301ce2bfc3db891189562fac5b38377122230325f9c2f517e5303660c80cd01320a5a57fc45f0a66303419482f115fd) (ReplayFast.packedGroup 6 0x2ad427443fd850e0ba44c687810246029c1fe89fa93c303ec220828713c224f460284ab0002253c51e80c716ce285a51ec94f050e24f450b863309560a1c486801b003e0444160816505e20f445a1832b127619a431e8bb493c30a1c49e894f0eea28d40c3850f0eb11b5e07d80010dad20de67e88668e1b31d429046d788ee21dc36b801d12191b5e4a78287127a1d74005850f030e174207dc0fb0bd704c4143877b146a253c49e81870207143c00740fb8206272c07d42ab8c6a036c558870d0ba903ee081800101f60a1c2ea88050956200c14385d5100a1dac5b380c7127e020a081c103109a1c2c29980fb0556040c0a3820301ce077c44b42ab8c6a036c45b410381f60004081828705461f4414385d50fa612ac4b880c7022a044c00d817b0105040e14382ab000203ec0814083850e04540898a3d010601b2081c2870baa040c3db893d09562fac5b38373018e1ebc08a8a3d05bd040e14385d501ce077c54381030225175631a80db0b7f0454089808312050d961eb83648b4318dc2558a110916120c6588cb717e616f44728173065a10be03d84da81f703ec42680fb050e0aae49e894f11d6061c084c50f0eed03ee08489cb021203ec101c0bd0e7503ee08480fb058e051e05e875e81f7039c0ef810901f6000405e88970c6a14cc0f2830f179104260a38109018e036c15588048213051c29980e70212080c40284ab16ce16fc2d084891019080e31a81e482131dac2998001040604243fe8c2f1009080e187830d00da0b7c41b414798ee12ac20e89e118ee0b1c0738beb0492051c15782030f4a2b8c3ed42038c262fac1b9824901ce077c3d787bf129e29bc171893d0f9e049424f8bd90bd5077e5f583f109562d9c2208c05083a2b7c17a82f313e21754243848103be315c36b842f11c9077e24084870aba0dcc1f884ab03ee07d40d881af0a6a198c31e8adb0e4a1b2438b8c191651051e63b82c709562d9c5f5853301ce051c3d281df15bd051e5f5837307e212ac5b38441180a1074299800101ce32f43d7828703ca24f44a782f105be24ec33481110b8205940a3820309b532f60738beb07e212ac5b3824908823014299838100022b7c2ae82f105ea330c2ea8cbd0222059426d832d07fe0e8c1ab88ff016e02bc1498c1903e2338636181cb0d2532f601181f5038e32f22eac2f504a60c7c2ea8aee99870dcc571884698ef31dc143893d19862a1e0c38a86808701f40214cc3929e143c3ae4b43894e2d0a63bc0db0c6a14cc63b80db0c6a00044fb80a506a1270e30c870d138531de0338287061e040223bc635014a11dc00d835106a6270a5e4c35113ed11de31a80db022205ec0c389f7004228d20efc2f103c9042606d863506fe270c4fb84510c32019c23b810183be0b0207ec4250122111a000c0fd0002042408084631792312e05e8748979300f45e480d30e912f263c182cd19c1040622f837f01b60b3463b863501b60402124c4ab17910406166814d050e24cc124830f196601b207ec1010002042407e8bdf81a6003a07ec0fd02621dec1668463007a33825cdc14d17bd296e34986e1039d03f622f837f01fa04c605e800e820304c408482cd020104c600081310ed6296c25184ab100a18d406d845f06fe1164663835294b704c452d80c701b6200c5b3880496af110c30186070cce2d5c29d4a5b8262042452d8463118f1dac1668933127e0984463806c828f18f436b8bbb028e121c4888b9b09b52f7e0bd806c94b704241668635050e32cc499874b061e01b44e5814c885f16f45ef40bb81761f643e58c4b0fa502ee60280bb1116288c31b8a11196e25e41edcd1d14b502ee60283db088a11243058603084a0fc41b98663108e16f41748c3b052a0a5c35d80ba87b7213c43c883f0c6e0ba45088cb719622fcc24584830b7a23940b98cc284930b340a6893f085d04c6098824901a61dda124c13102120b34499893f11d621340a6c037030e043a098c1310492117c67e84ab029a0f6a67ec7d31a5a21e21edc109007a0b341ed800b017a3386087817b030e24cc03643db82120f6c01e82cd126626c40878c5182f6353a1edc3db0f0126c647c83db9a5a1d7a124c109059a00041bf84630c6a036c12484a308b2331c30c89b08493042423181310491087e144821e8493036c31a828707b6036c31a82cd050e24cc3a5830f196601b41788037140a23e4087413198a204c4069845f018e0922159c2ab10ed09261598b670eb9080e03d832a826309240848c51007a080c17882cd056e24fc21781870262043a101c109059a314401e8ce1021e02f4054824908be04c410182b389561d72098c61305660b8c09887ce84071d7c4b38299034e15ec1014ce18212314422f82cd02ca061c0bd8cbb926601b4005875d159312ac48084d8849331440848287049110be5258ac9056d092616682bb057a0924659830f085d32a6480843a8eab106c301875508b1320e3328cb10b7a2b3a628c1090002118c06d837f059a314463bc0bd050e18d465982bb06a60f1422c830f09953146231837f01fb0a1c06d8635059a32cc15d82bd01fa087c124810f006e0d4c65d806c985f0dcc5f541098e1604225e4cba30912304a387c5ab0e1d22de14388b693eb222c5118ba288eb0a1c17085e10571079614386d28217031c4b841098002))) (q (q (ReplayFast.packedGroup 6 0x11da2ccc6551a1e3094329450d8b3a208a18dc0bd0516048c13a82e7041a082c18d813d027e012c24b800c88930a2c0918cdb00190f6e21b8ba70a4102ee05d80010fbd0e5e03d889e83bf13fc2aa84a712120d6c1b081df0cca16f42cc41df8c7a1974471411583660452085c04f0f5902ee00080e70f4e17ac22081df018602ec1788d1081771fac12487f509560f6c05d810b070611243f941df83be0bc413a862683bf039c00087eb0f4e077c28683968c4f00043fd410b8ac61f8433386690c7a18fc14182a70216069c1b08bb70e4d16664bf890906c216622f5c0010b831fb4225c7fb009f02f402744458cce19a4301863d0c7e1704432816b08890e5e3d387eb08960e5a1acc56b06b1178e090813e8ba304c4027800e8407080c027873a8b4311fc24487cf1019013e14580d5009d15360618c1a8a1b0e0c299800103a61fb2256c28b009d0c6e0aa831a88ef0d6c49c89b9087206ac0d984210d321af405c444b8f861f843f387e51a5a159c4b987f5089328b43f8444582e61ad46018adb09ae10be1e7843887b702ec0e941df8f861fb40ef87f2872f1f0c3f087e70fd61f9469688d30fea25cc3f887cf18d627b4285820d06d6112a1c2c54d17b6151a1acc50912390ad603b842e856710e4392801508421aec05c41d388821a8c5f5893b07e20ddc31e863f15aa1c6c24386fe822b0d8c2904111895e129c1ad852112721804280848709a6199437f832b176e094c356410b8cce1804608852081f70bc454740bb895624ec3138603088a2b7c3f540838fd62e8c3fa404f88561fa2016cc75052a0a6c1af827b04fa264a013c295053609ec13e8c148003009c4388027009e00b416680271106218c41a8001017618cc0ec82b510f6020c01e884906fa2fd4444856106b626ec4e380af016e11fc243848909022e9c44785af0a4215c432881a70bc502ee0138883005a0b343c188630002039c44680fb10f610740418023007a21242ad83730886286c1c984ad018e1344201843b0152306408986c7173608b42744083804e000401682cd08ee1d22016c027005a013e38587dc805b009c44187c10002013c016810b010600e401380ba810721ec424883510c6159c4b9841d010610ec05480bb00be01740c3850f0e91042e57d887b10c620d4424837d0ace25cc44485090c661e0c04189cf01521d24069811102f6061c03681db072d00b6319802c809f009c441810b0c6a013a085c02711060004016804e81771e0c51a404f81ce1f04446887b009e2bec424408388fe122466f404f883a218c2ae883506e625cc5038443143612b4027835906ba020c13e80af052e10ec47b847f1631020e4f280cd19c214ea027c9c709a20e3a016c749017a0292013c70b004e00b402781d9059a2f7c31982bd0512003a027c001004e03ec016887310fe0b34027877b146a04c45b0404f8002009c0168869083a21042ad8373088e031c027802307220d6c1d3887c809f0b340988114805b009c1668001009e020c013800101760ad416688370216031c016410b83b218cc16682bd05121ddc3af8d2d0f5902ee041810b004e0b3400080e703a6006c01b803d0176031c499806d147e05ec1c2811283a7020c08588370956112406387b309560f6c6028b6703a6212c10c85a0817720dc25580bb05660ff428687ca8893020c01382cd00021122286c8471a5a20f2224c477022a0e164d8884c82170e14013404f82160ad4027410b804e202c1c288050956200c08582cd09560ff446387fc870b000407dc63501f500b625584450c0600b2041c02701060b34319850d12190ad60ec8633059a036c6b242ab817a1d3a07dc2cd055602f407d4083870a17440418027007a184c16685eb127a007415a857b04c20812041c635004e0b34000844910da21dc422835b056623fc063893f0152020c00d81148ba30e143648001004e0b3401e84770c6a1d742558001004e0b3401e84770bd6031c00e8b670ba221aa364c3850c6a112443688770dae2112224c0270d9200dc00d86350c260b3449e806d1266031c069875d09561122364c635004e0b3400084770eba12ac22480c70bd7009c1668001022e061c0b286350c2624f465d444996ce11241b9883c81f70b341a880fa8ba315e4483450d803a007c3ca447781a602f408a43fd8ab60dcc03043a7837e15dc631836b14c10e160008027059a0a1c6648cb3127a01b401b8187022e034c596406180c22d5a07dc0db1561009e2f5802710060a1c013876b01f6202c00083a7100a12ac5b380c70ba2272c0c38b67018e044401c807d0ffa051423f8384874f0a1c49e863301b611dc4fb80bd06a1009e01380c3004e0e9c42680bd13610f6e4fa886c874f0e9c013884d112e02a420e8ca8874f0a1c06d8635004e000405e893d1791009e03480270f5603ec3d283fd0f6e12ac1d387bf136618dc68d8a1107b632da1d3c02707fa1edc14384ab0f561ec407d87bd0002039c3da8beb083a25c4063893d0a1a1b5c3d7837705be1c6c39181110d9205941d346d7895624041c2c41d070a271a1fec00108ed0e9e1d38910804f01a436b80fb13c2009c3ed82490fa1009e0738441180a12ac1fe80c716ce111410c802687fb110460284ab07fa2fcc5cf89fb15fe21ba4fdc4ab01ce2fac696897107e21e0460686c7131b) (ReplayFast.packedGroup 6 0x33a104c17109b212ac26e8b2b16162e3417982f515de13a402c86ad0d8a1c0c37580cf05de26fc07a832d187e227c22281e9075e0f3c10484390c16181c0d244458d6a1ce444f802f080910be0b884dd0d921af41958669065210043328235169d10065c68603085e134a1cbc90101f60e5c20081e30d7a05c426e86c9168619a45c6844d079e197c21c440181f605c41cb800509ba100466286c90cd2078c320832906562e34369439781f605c422283971202148a369c4d3168e227a291c7af0656093c5a187ab0f621b2426e86bd07fe11341e783d30872180c30386650a4616ec3dd85a70d5315d42f8439781f605c42228329000a24043d587b10c82137420086c9072e1994269c63d0c7e0bbc383872e889b101439987310dfe1aac31e8b98888b001407d890102e20cac129825111722cac32086c9169d0e1613a875e84870bc43e18287056e0b8415d81df84862aaa088cc830f3d03ee00080050f0e044459b80fa83a70b1460d40fb80021e143c381bd01f504460888001000a2cdc3c34111800200143c3811105e20afc0e9847f0cae16742d6808283a71e6c178878903a627c43cc81df06f611120efc6350502078c22686d283a71e243cd846713e21e643c78635014904460f180010f361e343c9864109a61e742b181d306b6044429086010ccd074e3c881df0f3e074c2b787990c620dec22282db070a185c1514445843e1e3a0efc1df0889134e00081e303862cea07dc7850f0e0aa41628788800b0004002880301f6203426981a7100e1e2c40184890c6e02d43fc87ff0fc616446108afd13c610fc402841b06ae146c1eb8809077214c449185810ad215d465b846706fe29fa035c0b500d5168628d8ba080d72bf4585806a89a70004403878b1a4e203218dc6b5159e1ce469140fb800a03ec002880309a60c6c2d08806863700043c58807016a2bf421f8b0b063500d621f84dd01ee01d4599838b080a00d4354873886371f3c18d86dc85db1c04176431b80320d5c0d387f90ffe15fc18d8809035a22a236ec49f092e204a269c005100600043c58807016a1fe436682990c0a182c13d827d12ce24ec4d684af09a627ac078801312611a8e51a826f1165145e4938b6e856b1a5439f8490851f242c22483c6848f125c12340078692001c5f580ce81770d8421f4083824a3542012c49f092e3542002c001017600143cb8869103a212c10c886f02e20cb4041824f050e2fcc45c8d1b056a16440d382251166082c49e88ea800b02ec0008005004a1e6c4298825110202d414b8637126a182c13d827d090a123414d89ad1a36006428d89510d1e1c9436c8581037219943958aee804b009466880b510621a8c24389da804b34b43d040058176000442a82e9110205c405a80f705d220c442f802500220a3c57e89bf0f021fd438782f505e6218424388650a2e2ad417982f515de300c36286dd037200140d088bd019d219600880b5036200a401781a9160d218600880b5148a10fc26e8b09071601d40d488ce8e1f0ba43fa81a7016a2bf40b880f710be20c41468d1503d621842438517110e0a1c3c0893d146a011c387486182e22914364865f8c061d12012c0b515fa05c407b89bf0d9a0a6424386050cbe24744328029004a254457789108f93182c13d827d0ea21a4c3528034820f09f40834745872e199205dc0bb10d22404000879b016a2c2c3668a45139e10fc301841f00321fbc0d3877b104a214c000879b050e24f451a806f008e1f2443e81ad0d2a1d145778667162212d215ac171052a0a6c61a827b04fa02c4577869300e60ad43618b0d01e91a8e0b889eb026e266c430832d03d6247432f40bb920202ea32fc60b04f609f44d680130d261a3c361871306ce0e2c1c384db17d62bc228bc171165602d443089eb123a1a8c14c81ad13620bd458489ad1256145c62b865f0c1926c605a8299035a1a8c0b88b2b10c227ac4bb892b0c06327c584492b8ea226b401a85170d4a183431e86fe923b182c13d827d0ea226b41b186930d4a1b0c01a804d161a315a05dc0010d9202ec49587890fd605c44f588610d9a291448e8011161206b43f8492b81760a1c49e892b0f6a253c4758267008e1f3c24f84971046209c2d2822692571b242f5892b02e227ac43080b50d9a291426e8011139e10fc5848b33019e0e2c0d686c30df20d9a495c00112561f3a499c50f0f1d24ae24f849708921e3a48ec7cf093e125c2da84490e761e3c2bb81bf016a28ea488c6650b021c9205dc00112021b2405d490d8c7e129c333434b86960d1c40e89ad0f19238e31f84a717a2199a463c2f1063e2eb2432c56303622a54292851f002e2e9c64480af0f2d02ee3e7849f092e11243c787770d9a218452281af03522c22000c0bb00021fda3f4c7cf092e127c313c4490e9102ee05d8626866b252c3ea42a5850a02fc152431b8a16350a05dc0010fd60c6c05d800106691ece05482a88e4f030c15443358fbe1fd43938d2d0f86030c19a472785a634b43e147238aaa274a36bc56112711b26257892a872f0cac26e8235072d1af60b9832b00f61372351c0b717dd1a660578bbe8cd30fd41f986688ca319443e1431b80020c6c3fd425984b2342a328c2d305060a8c05f87fa817702ec313c0010fdd153e09e813f0096085c2a784a08bd702bc56344778aca)) (q (ReplayFast.packedGroup 6 0xcac1278253014a29f4439419b8246066c66080a7009610b422440fb863a196c0008007000a1f5407d81a703c62e5c59d40fb800e196c18e80050faa03ec5cb81fc81f70c7432d8001000e03ec440879b0c6e0bd417981e3104a214c55d887d03422ce44de83610486121447285010b26147a121c9cf16161934682832101e1068618e865b0002001c07d88810f3621f40f18abb171e209442980ad0342123424283da83430c7432d8001000e03ec440879b03c62aec43e8435015a18dc42980050c9a298c21c831f0a2607c40fb860d0052068c37a8aee800f196c18e80050002001c12482b30f0e1f1c3e68243075e05c41948445015a02cc1cd83f7090e10cc0cf81a109a618321d7c2b30cb60c7400282430f4a09243ed8007034e0bc43e1828705c629bc3b38125146a16e45624243863a196c000800505661e1c0b8876704921f6c00381a704860cac12787c30b5e08ac0238a348487196c18e800504920acc000878702e2078c16e87cd000e0bcc17a8243018e312422680f48567196c18e8005000e09241d782b309a210040b883290cd224041cd444582e20ca43348b1f088910060b881a71062217c19484450152148c154439b8736100426e444582e20cac07b89770cbe121c2698667095e111232fc9df0735134600383af05660c7432d8001034e078c59d80a902e22ff45fb42b38566001a1d7c00704920ebc17881a705060acc2688523057e0a9c04f80a90cbe0b143fd465f82e20bc400380f70022197c23f86570b5a162c0928b008cbf05c401a45238fea0b143df44d18cb6001c124831d05660a0c0d38005054e02a40b88b2b02e20bd41798acd01ee113635681eb16a10ace14181a7166e0a9a124c65b063a00140008637091209243c38171089a134418e865b000200141248007034e0bc43e182b305b9134618e865b00020014124878702e2122431b8bcd0fa6113417887c3050e18d415d80df0ebd0ace1438a6f18c634245624249891218dc1598171049211361cd84890c6e05c43338a630cca2fdc35e8b8d09ba160412883d3159d0926159844d000e069c18e865b0002092414182a7072e0b14229cbcf0ff5092618e81e3167602a417a82f3091218dc1248acd137e2c2c5818d0485671224003865b063a0014000878d0f262844531828311c62cdc468879d0a36164c2ca82b3087d113600383af834e235a1cccb6301e10e363d9843e800f196c18e800687172b0c3d64389983625241cb4241838609021bac8d10c2e2302120c5ab118217c4112820b141907460598b2e82232cdc60d40cf8416206204cc5ab0bed01d621580df08a5001e000800501f61a341cc800702220ebc22684890c6e05c417982f503c62e8c3f18b03182609245c68b0b0cc201d4244809880eb05c426e83d307fe2d0c5858b8d0b220bcc17a83b90afe160c2c2838900ea331407b80f50166033c36186c70df230fc372871f06ce0dd421c860b034a074429985370aa609021c4cb0b171a05c417982f515de1aac35686c50dc61cc4067840501ea26fc1c5838d071230fc21c85370c1607440d2444d8fea06f416282a9085f03043d643af8f1206f41628b37055104460f1811102e20ebc31b84890737199c1f9839a875f05c40f1883110be10bc194848709a224ec333832b095e111403980f701ea02b41d741118f1a1e8431b84890fc616441418a050cca1af459b85bb11a21e7448a85950221001e000800501f61a341cc844d000e148a2c3c02f0ace07da003c17105e60bd400387bf0f561ec43d3863709121f8c140839711a21eec1248b0b01332d0c26e85870b2a164c03a87250d9603d2003c099000d161e24486371686082447282ef8b261922104c5950c910266244863702e20bc45d187e3063e2c0c5e68b0b09ba0f4c04c802918922b340f781f7018e02a40e3855d0ac60a0c10481fd0fe1082616086330c6a21da04cc2f305ea2bbc35a86c50e72033c67d8404800f05c417982f51062217c3c082090fea121c240858705de30e41968aef11ca1ad43628739000e136c255865f0ac614042908437086226fc3068099019d197e3c088870b56070c3514007890e001c4da840485df0bbc4c687028b0f134c61c8c028a470bcc17a87930f1a1e843c287890c6e12245d187e305020c8418f84dd07a62cdc468879d0ac61b5c2c981f700ea0c6a226c001000a03ec3468399089a05c429187bf0f6218dc244839a8a472fdc1288253049e22e40b8866909a2199433385bb095e13a438182ef09121f8c2c88cd70be5134631b8831085e121c269444d8f261e343d087850c6e12243f182830cca1af43648581166e23443ce85630dae16545db831a87331e1c3ed81710c6e12245d187e30b222f3426e883707fe0e6413485f70af615dc3e586d70fad0e6e364874487331e1c0b887db09ba0ffc4718c130b2218dc3e387670f4a0b741cc82f10f860a1c31a88d9118e154c4a385f6873313741e986bd0cca34546418a12843f1d044ef40fb81f60a3a052c635043e0294233839b073217c2147c77b0f9e31ac24b828e888b19a4369439781821cea07dc90101f5001e2198b2b0d6a1ce43568481090e134420284450cc6159c07a81f3000e239461f85870346183207dc0fb072e1904002820982e2136425584dd16160bd4104807500f603d419683af8d82) (ReplayFast.packedGroup 6 0xaac016802705e20a1c37184d306be1b0c4a487da8d8711fc36146e3855600b4013847f05e20d7c36188470fb61b2c1ad87bf138e1d2c43c46c394220ba43d9435f92220aae016802705e21e2424d8a0c805b187c32d831d0002001c3cb402785e2009c3ce87f1050e062c5378d0919ee012c1558144804f0bc418e835f0d86009c57882e913e629bc143818b0dc623e44d740278d8600b41af82f10e3620743f587d1050e25dc26987b50362009c3864977850e134c695471b85e23444178871b0fb60a1c26989498d961efa38dc2f1050e134c578871b0ac62a7238dc2f1050e134c5088a6f0b721d940c58d091602012c0a280bd077916e60d885b90e191c3e14384d28d870d7c1fbc91114150d7e3c482f1141a012c3c7800b019b048c387402d85e200b43f8828714de342456c8cf6805b0c7456b802d19722bc41748061831623e4467402d85e2344456b82f10c3e01843cb881d107a1f4456f8287005a1ed4166874b051e219c43684ff07ed00b60d8802c80c32b5c57182f115be0a1c06688470fb61b2c3df82cd0e960a3c43c80611115033630f82f115be0bcc17a8637190e25e45088b0304121214578810706be10744a4897710221bfc38d86c306ee03342234977883a0d6c4dd80b713be183414885209293187c20e8107160613fc330860d102209ec39786d10d3e02dc08a894886bf187c31b8b03050e2b7c267835f117e0d344bb87ab068e2fa245fcb030dfe2c5445f470d83621c321afcadf0a660d7c41f863515f71d2c06d81e486bf13fc56e835f036206b440d87ab0e962082578c18b0bc92b8e1788ada95bf0a1c2aa85630ac2211463c87ae95af2b5c178891115b7283456cc36d14752b5e3c48a0b94161fea1fbc37307ee0ff256ac1bd05b52b3624683b8958f0c3444c4abd861e251a55dc0a91845284e4bc8a1107b211ac5094ab787b2123a558c20b00961be2065c0f50656032c128825315571aac3988406951f1abc3064a8b8eea29061748a40950f1604282853694ff022c002485390a61f4a520cd0319f202ac6114a3f977207f251ec5b10bed108e2358423088528ee20685b116e928b60c180d6942f14242b4834f0a5127ee17982f513f60cb2269c461059a00f43a5828f09a519861b983af07ef198429b406186e6022c03083f6941b0a1c5378d091aa1281e2ad8555108527ee42e81f693f323d43d649f78b2a14724fac1bd13dd27c650d80f5005e00a456c49ed91322ef2256c0df095927962b08a8a93c318cc6b149d58c5e27524b9c68711e50c6e5c8831a843f18dc10f45658aca25ca3aac5fd0ea90ab614482ac91531a1445449df869a2e9a4edc62f189927561668c8093a7184c69f411f8512047a47ac2c711e90ebe31483ae93a318a44ea49bf8c5e322a4d8c497162d051e061814680eb18d403a44198c5a10624d0c62f1a5121463178850931b16bc67749718b4e33d22f2c1470de90e6e13e829681c30074070806c85670e6c2f282b28da319842c086d112e112ce11289a7041608341e58898848718dc3328007099e090c1938235156d090e31b8a050cca0c9c19484b3048515b62b68a4092ef1e3463c882c9293107414b829b0c1209ec13e8539039e2c9421e493396222c3c5c44865818e286a1c4c2c50711178e2f18932843f18f431f8603043d1b2e42f883105e60bd449d80b50d962ce41908aef03a227ac4a88865053124ee3fa828705e21e840c58a6f11f224ea49ec28314de10bc49dc6e3093626ba495c2090c9212145da85011766147c21b8bfc924f052c33348259a122092104c48d0411247631a89a092230b1c08848ed8ece1d7c55288b08b6f125423e45a38b6e168c56248e38b2217b246bc47d00962b120d0c1670341233e37587ac918f003439b48bd893227e2454c6530caa343c2ce84931aa121ce42783f507e633aa41bc42d08f920963a08397104a0922357c72b173e1ab4357819f034607ca14fc7690506114c41b829f10c3049424a813f10ab063c490485383862f3c3ae472d8ed21cb241bc453053e1fec412c65d1033330402584488d8f0a0c36347b38316051c37a865d0ebd1dd60b38b808e8b2dec5bb4741872e27ba362c283195e1b143a7471f868e0d3428e470f85ca1c1e10586f99132050237ac13f02461d7a375c1230cba04fa372c02f03e91b8e6848b708da700644a846cb8e5604dc5a9899a8d8b002c36246c78eea2f1c3ac86c58246197466086c1827e197e02389208cbb125424d844882972e7c194814b186516e621b829a8a9f15ec130852303aa07fa08fc0dd023e029a291c57b04c2326403644d387020f6a226c11703aa23521fbc4ff06e61074306844d15ae32c413d86c70dca073a030c60107ee0182268c40d06d5113620e80610c1a286c2598abc888b18dc33244018b2225fa1fbc65d0a6d0f6e2bd88ec875f107462a439b87fa156c1b9866118010ace1fe855b06e6198429e428f8c662742124c1bd0e75090e03b80a5846a227a003c0070cb60c7400287d5014a1ee40de8b9713dd06860b686ac814b001c05280fb851e2202052c31d0cb6000400380fb000a1f5431b8a050cca0c740f18283172e068423f8a63014a0b6c15141a185060c740cd800e814b07f443e81e3157616ec32088250ef6196c18e85910b2a160459d81a7176e003c091854f02ca))))) (q (q (q (ReplayFast.packedGroup 6 0x199433384310b022d32026c1bb03c60ba402687cb038a0372067c7670dea05fc44c8947019d03763b3831d01ce078c16e824105e21f0c1438a6f1a122b142d889a704ba251c3af80dd1559090631b861f140a128c12085910b3e16c43248ac508fe11f4147c6150c2223b2120c61f0c6e19942dd8a050946001c12087d907ee032a120c4110ece15bc40085f104ba251c44c81210ebe080e32e83db0282028c46b40cb8c3e18dc3328a05196216f41d3404d8c3e18dc0dd82e90fae08240f18d390f8e1d9c5818007099e0d6c01785e3072a013417a82f30f862ad4555404d8c3e18dc5818a050cca25d437f87330e86101c026816d019612d20ddc61f000e196c18e8203037609040f089b3037e0e4405a82e9051d09060dd85ab04820ba41a4839887ef02a41f2c75f07b71d9c14581230cba215437a43a78c3e18dc5818007099e2ce458884e912661d1c24689cf16410e663b386a30f850e463b385ab0aea29841b4875f08920a2c091865d1a1210b43518650869306ec12082e90ece187c31b831d01ce078c16e85ab000e069c3af81230cba08741a486650b760d343e5802f0b0e0c9407b80a90dea09d456387c2869b1044354434982460a2c17882b305ca02a410b8cc0843b087412e86f885670bc4190883307321f0a120c2030376187c00384cf063a217c41887db016a2ce410f8241051e211c2b3802f136a1b2c0b383250cca199c5bc873c851f15d4530835706d223fc21f87ad089221e423f8126848302d43c081a713ba1eb423f89f3024628d40c780e4837706ec30f80070cb6070c3a0857704d22984120841109a106ee0f1828d0c3e001c32d831d01ce16ac5e281c303fa0fe405482db037610442ba8241199a2984295826f04ba0d5c30a88ff10a6116c0708c61157a07920ddc61f03fa02a40038203178a1b1c2ae81c3051a14445e7842f17561cdc31b802f136a32c41908325034219942c381f516f61b6c29a81bb06ba0e42101c61f0bd2001a0f0c3a7136505de1f2836a82972bd46054021804e00842f4802c804305dc01385ab0f0200843df885f019a00b426781e102961fd44b389110fb6231435141e1927600b20bbc177040603340168a1103c211fc1fb8af083c305dc0f0863700420334013802d142211fc242848d12f20a3c2e082f10c3e18dc14382b301b618d416083490ad21b3a1a4c28701b618d4160801f08ba0d2403a8b2c8693164425184c10cc616ec4a384e4851f0d243f2828f0693187c58182f305ea00b42678567069a0d241a3838f12de2aaa1a6c5670c3e10740838b03004e144401684cf0772160c306866104f60d341298aef0e3a308a1a6c10705e60bd419689fb10ba06bc5918744851f187c58180cd10221dc451a806f14062aec57741778042033401684cf0eca062c508817708fe0bc43d3828714de34245808a3b07ca0d3c05e814483c300b406681e1051d080e31b82030c6e187c01684cf124d0a3e30f8a1108fe281419484a302ca2a220f0c1e1004e15d449480cd004e00b457889110e590786066802d004e18dc0108a1108fe12142468979051e078417884610c6e0acc225861f1606144414380db0c6a237416081c707b60ee41a4834d105a157429d43db8b02198c2518ac08567225c0c586eb0eb90a3e30f82f50042033401682b307b60d24604818b051d0f6e20e861f16060bd406680270a2200b41dc86d10b06198c30684a315120594196825315de34d461142b38c3e2c0c3d586d10316198c147c4a31511080e30f8b0283c3080c3db4021819a009c01681e1074e00843fa41e183c20a3a0bbc63702ed0a3e31b81e30f650086166857708c200f41ed8a2d00420984483820501a611320f0c02d019a0a3c0138577056606fc53081e118c60daa0f0c2690b5615dc2308411007a17c41ed88f1049615140f042b3850e0bc44bc8591059a292c2bb81bf124a333401b88da851f0bc430f87f5050e0b343a5870f051e21e442382b311150336013802d019a1b8c2f4c5a70bd11b8e18e8cb9166e07f2066c02d11521e4c01684cf0f421b8c01682f10f121d8c506849b009603341de47b3805a133c0bbc61f02ed009e01680270f2e062c42686eb0eed1bc620880618af617c2013c02700c21fc2328ccf308f90aae3ec837b0fa5090e01e857b05a6245a013c02700c20aac3c4802d12be1fd43d387e70c3e0c7412189f30ca10aae016878912be0aaa2f1c48517390aae3fa893f03161f0c06186eb0ff50186155806084ab0d6c2b089e505263212030c027005a133c0308857110e24bc3d940618bc6009c01684cf0f662504030861f0c6e0ba40bbc665064e0ca411a8077160a095437881769283018449fc56305d216e450847b38bc600b43d989110bc7009c01684cf0f261e842f1892f85d21b8e31b861f124e090a2f1c7870f4218dc0168b370dc60c34187871b128e226403685e3008e11fc09e8a6711351c6e005878e8dc72cdc506804b0936330456d894107791b0e49f894f11d6213450144578d0a12746848457199e2db2013c2ab004d0d7e342892e8557257c0164027805a0c74013847f055621bc31b835f0fa20864326435f85560d7c3f542ab805a009c23f82ab0fea18dc36189890f851b0e14184d385e2125424d8a6d15c90aae155802d004e11fc26988870c6e24444c487d689a7) (q (ReplayFast.packedGroup 6 0x187c003801b05e204b40528a8d0c6e2c0c075412d85061cac41240eb8036187c00380a505e20cb40968a8d12f228442198437091a121431b80b3015a0bcc17a84cf113e13a435587470e9a03ac07a81eb03d207b40dd85970b061604331853913e212d20ddc9df0a4103ae054828d01d604bc0fe86c4825f0bd430f856313be2a3a096c61f05e2029454680f1023718dc58140f180362844246861f12f20cb407b8073163e0bcc17a8007099e087c44f8aef03a226d40f581e90e2e2f4c5c48c870b061614583836712d20692030c61f0cca018433340cb8076023200dc01b014b187c4af800681370b142a7406196220292026c5e313be1484620851c8037187c02681bb000e006c2c8859f0b62032c531809b08fe03c40928121024633dc1e58b01128e092409782230416018440f88990152105c046803b07d21cda078c59114c611fc30f863716060134141800701e20bc45028665023605040a1816501520cac07b8b11046a01cc44f411b825a0132065c2830f0210bc4308b708137078c2d8859f0b2201340dd861f000e133c31b8a6308fe1214246820302360494090812319ee0f2c1a283510ac62e3c1aa89470442281433285bb041a090405480cb16220cc43ac809b0e6e15bc68f854b03be151a120c34500c2051468f81650a0213fc4ff42218242167c2d881250796251c0918345037633dc08d8591009a187c00384cf05ea0c84106809b1a3e1474105881f086e226420b88ba81372c0c30486070a0213fc4ef88bf015a026a106c221025f04bc4f742038b22298c23f8637009a0a0c0dd861f000e0d243a783450ac603c41788665025a05040a1816501520cac065892a825b0a0c10d82e681e3342417283cb04361c1a00dc61f009a001c00d865d0f5a03c430f80070cba092439d8269045604ec4f740f18c3e11fc5858b8d000e197424d804d050606ec31b8a63160603c4096813302420dbc1a8874f0ac62e3c1048593041a281433284a30b76080c28d835b176e1cdc1d384111692093c12983250be629f4273875d074611440118c9a841b187c003865d09361254178831f09a629bc1e58947044e08ac40f81a7082e2702078c61f0c6e2c0c23f8a6303c62c2c5c680070cba126c0dd80e706de0d443a78563171e08242c980f1140a19942dd82030a360d6c5db8737074e10440548b49049e17cc27684e7027a2be41d140f18c3e06ec3a78563171e0d4423f8b0b009a0a0c00382f105ea0bcc18f832109a620cc57b8023005e00a439b8ab308220e940d5856f03e2072c3ac401b809a06ec120801b01e20494090812304921cec6318269044a22cc10683cb103d03c631b82830c3e001c07886650b760d2412488ab05650d26141800b0182330432f86ea85671cec3a782690de21cdc147c56106b60cc4323843e81e30a0c1788d0901e20e5c06083890ff509061418781085e01140fcc1230f59011636081428037078c02682830376187c003831d01ce006c17882f505e60c846848045015203c4091874f0ff629bc0fc801d003e0f2c1608a3b0c660d5c59d8759034e24220fccd0901e2048c090806105c103c61728143027e085c10984b2808b187c0e88637160606ec0038b3901e203dc4da802304ea0d443a78737082201143ae8d0508b6108446183a2808b158c58f89cf0d2e191c5ad401b8c6e01340dd861f000e0c740738a050cca128c2dd801b019601140fc847d0c2a184421683530d8e0d4400f855083f307e4060881883f31d6440081f903c60a0c12082e7008e0d541a8820b042e28d416d81dd13ce1542120c141031e05fc40f8572808b187c31b86650b76001c09281230eb2200402281f9879633b451d856f06d9011609081230c3e18dc33285bb140a128c0f1894703f204a40978227103e105c04685f109e60e7c022401b809a0a0c054801b024a050c1738217054d006e05980ad0152187c31b86650b762c0c0f181bb000e039c00d8143027e012c023816508920dbc01f832b06a21d3c1a2824f0ac60824101835b0e6e10441d184ef0be5006e30f86370376048c026874f0412158c1a28351016602b40548665140a2c0c00380e703f2006c101835706b610dc39b8a6308220e8c2c9851b08b62edc3ae8a7d0052094c0fb42038bc625d44ef8725145614820fcc1230242078c18e894700c2089c0238a3505b6306a030c20b13da207a026c61f000e257c02681bb0c3e001c267831d01ce26cc03080b505d20d2c42f8887043e07e44c68495024a080c1788d09050e27ca101c46901ce0d2c05a8667192226b45228b27169a0d8c248850118561cfa0fcc4cf01ce0d2c05a885f043e1e043d6828b024619740fc866705e234241728ab114f107e613487ad011e02d42518b0f03f2069c1128c63041a20dc5b841f981ce0d2c05a89dd0532182c13d89ad164e0d8c15a40618c3e1f6c31b80610b22167c2d88649158a11fc147847d0946281417887c3050e3422030c63704d2187c06e85bb0ebe0a2c091865d07b60184054809d0946139450282f105661f0c41981f905810186134875f07b6028c23e844914761034030836c81bb1d9c134861f0cca198c17884a30f860a1c5378d09158a012c113875f0416048c44c8202809b187c003895f0376187c00384cf009a217c41888870fb6158c05a81b10d962a4c10f89dd152a) (ReplayFast.packedGroup 6 0xc3c188630012078c12487dd026e0c9c1308605049e059c0b687f7113e07b44cd864b045a0c3c0d38591116601b2124c049000606f45e78748825b01b44508ca081d310544d440cf938a211a05dc4870175012606780490cf2002432a86531a1e125c19481711a99038e2ce8b6c819f131c024c00904fe033c12487db0fea039c09b867f04f20c4402486fd10f1033e13f80e301d2090406787d481d3038c13f812d01d202d409b8605133625ac32581a70a3616444e6877d0d4503a633f800901d210446978a4c81d3002419487cb0cfe039c0b28d0d08ca0df43e98a0f0fae0d6c4e3847f11fe13d4074832389462d9a096c12d06620c8a1a4c67f15210cc605a80090652059418f8331068e23fc4104331816a0e0c49a848d026e181413d827d133625ac32580190a362fe2191c31107090c7e33f8411097e255a110c4a3075d04b609680e704421104232867f0c5e002449a832908fe059427a84fb0976103409b827917c20402159c77f146908860458009044221dc4278821107e04dc193855b0c1209ec194896d02ce05b463d835d1861088600482b30652059c11042b3868e25b2110c4bf0cfe0024194893502ca11fc45a82210ee6276a110c009065205b40b28327097e19fc1bf862f126a11fc45a84f7081a072c11680e108b218642148c5b0b9204020e5c69d1482227a096c67f00121f343e387cb0fb218842ad8329064e072c63d82b3005e0c7c3e984bf0259072e674860109fe14143268acd0c9504b6004832902da059c2ad86210f8e1f3418e80e705661ab40f182dd03be269461f8507039604b429c41df818e2142071c27f03be038c00484110cfe0ca41938165049e1f0c05a893512d611fc1ab8b651476292425d8ae481c719fc071837d0442283c3e187e518a61fc2110c0e708ca1fb413081650fe61f9420e8373033e128c27a889d0f85038e33f84bf04c2059411084bf088219fc42c86fd18b60c540714321824619741a4431f82ca10743148373075e111c1c984a301d20ffc4e7847f09ed0be618882b885670024194832702ce05b444f427f84fe0c441408003047e0a04317829f84ea2cb213fc009065205c43f78223853e088a130c0090651092645c88808483002445c422395861fea110c49b16d1038e2e480e28013002400182f1015908361f883f3033d002611482f100122a320d1c4710ca904061e5820c809318bc3c08441034619fc02f805d031e105c3398671192a128c2e485cb16e2126c0248ab908ca032c5b380c70201087e20f843a841b00345964203893622020f6c00319a2220c05a8641063a23dc41a8863141204dc23f8485091a09e413d827d133625ac00c8357114e15fc51d8d0919a506e60ae847909910376207826f1479033e668877b05d202d414b86051336192c0d385910d45002606e82e9016a000c07382971412181413d827d091a266c0f6834b12d6192c00c851b0d26002434787090dbe1c4c17c8367046e08cc06781b883df0fcc0e841ed82922d5206ec0dd05e20e120f4cce9114d077e3e18cd10fdd02ce42780b283a30fc40d2cc09109d068e33f86730ce2130c62340cb84c2032a0cfc623181103761788003015a0bc413a80dc825f02a44e7875c81bb0a0c00180dc825b16ec55040f1863a03ae60d8ad5054d03763fd823f0c5e2cb2067c5670dc902ce41088e4815b09d43a4401b99d2321c00d88e4814b2fb4196406199d225740d288a6803712341b08a1e8007187c05280ed0036001c2678003064e0ca403b8167015a02cc3ed8831025a02d4128821f00c102ce056801b0c3e000c194816702ca0c9c03b80a501da18dc50889790cca11fc242848d046a16040978b88815b029400d861f00060ca40568165000e10bc46740ad8036187c001832902ce05941938077014a03b431b8a1112f2199423f8485091a08d42c08b89015202b40598437027e048c06781fd10521cec1a285630099033e0f1889e80070bd417980eb025a006c508847f01ba033c0b2812f02da0bd4179812d0036284424684850c3e25e431b80a501da001c2678b1f17121dd42748059190e160c2c087470cc62c8420e88ff0c1a067c00187a4819f0bd417980eb025a037400d8a1108fe0bc430f80a501da001c07880a9016a1f0c1438d09019e012c5378ac4825b187c05280ed00361f6c41880b5133604dc4b5827b0032067c6188775065a01cc4f540dd8036187c4bc859114221234242847f0c6e03ac17982f5014a03b400384cf025a05940b6812f163e2e243ba84e90b0616043a386631642107447f860d01ba067e369899a825f02a405a86f4825b187c07580a501da001c07880a9016a0f92075c0eb01e706f46a3845281db2c0c31b885e81d70bc4052861f000e03ac0b281d10c6e2c0c30f8007014a0a0c17880eb02ca074400d8a11091a121423f89790c6e0a3407680a9015a02cc0778433025a0c8c179877503421bec079412d8f4e3424537814500962c02079c61f025e165c1da85830d2a18340d1819f03dd03b630f8007014a0bc4075816503a2006c508848d090a25e431b812d05e60bd414684cf171213a402c8c870b0616043a386631642107447f860d00060e5c0fe87ba80070bcc3ba871700062694079801306cd000e17987750e2e0bd407680c90d5e09fc2b3800306cd074649e87f481d7))) (q (q (ReplayFast.packedGroup 6 0x202c10e897311150876002821c8453011c48282d6843b1dfc40585ab04da049c0a187d902bb0344436412795520984105812b044d00162678005063a050c3ec808b144621b40038229111900160a187d9063a133c04581270cb60012093c88d024e1fcc0a187d9099e216c416886d02ba222c49b848919d2181431c8a1f0c9e168414a415d86220a1c317867905c619cc6848afb02b907ce31d84830c91050e0a187f282bb057426441f188fe164453141ed863e291c1a441c990fe1a2445e86550ca6124c2d28caa835f0bfc4c2416f8c5a19c20b4c2630675050e6a3828102860bec17082c30bc20adc5a0809d0eb1059e05f8a368287202c0a1875911ea1e7a0a1c00310d9049e43680030f3d03be130814080c3059c01040538446340a024c0490f8a0184061805303fa2022029c80d1006122402980490ffe1fe432486030c7218ec21c864f06c23462030c053101a200c24480490f8a078c531880f0ec20c840f6827480a72034401848900921ffc3fc80530ace018440480ef0f1615645c786451616049a077c48901ce11da030c04902861f12029c7fd0b2201243e2880d00c2164c077859500a503be2b1880d100612241b181b314be26f2030c76b10120c840e1857500c22f3c666829d1659014e02487c500a61c2c3ef40618aea0dd2029c16f0cb601243e28803101a1ffc3fc878b00a6050c40440538912158c585804d0a26146c03d805300c2095c0fb8169080a2bac3988afd0d5603bc59f416989ba05a40e440618dda1bcc355872102d22cf2029c48900f62c2c02981af045e08c40f981c9080a1ccc37b82eb00c1072626b84dd01de2bf44e78c4e835f01ec58581f103ee0724453869515fa1cd40778b3c82df20344018489099e01243e287ff0ff2203c30f863700021e2c58581431012158c5c7820905de049c026851b00f605bc5db866504660eea0b7c48906362b3c0b48c4280f705bc01484dd00f607da0a1c1c3179e1d82093c20906b60132024c80d024e201c1ed88090ff2200c1b68089091217ac0a180490152272c4ac8c8d087e278c4e7878b035e06a42c8835707ae106c402869f0a62248c38c8367070626942b48467018e0dfc22a40498ed60ed43b0828b0091050e3b581a713ba1b343b080a90f1609d450188a08093048c0244127901a34c41fb8803016a049c3fe89b502ca1dac1da87610516048c05181410096011c2248143191e34241738a35097a3372093c3f7100620341ed88091a6215d410e80b506ae0da447f88050ec2049c1a6421d843a29821cdc0ab07350fde1fb878a83d3041c0f443f7899e25841db880c87cb272c1da43db8362158c40683db0f16200c05a899b0d9a191c54a43db901a022c3b583b702ca062c4b08c5100020c4c10582e10c26200c24484d90946173c33b43b7939634c41dac13f02461d821d3c46d0c190d362248760843b02243b5876102460d3410e87fd01a205940c5878b073f00bc4f5434d8b560224091821d01a20d342a188988733022c214844f131e131400040d58856035422a43978ed61d9c1748780872b022c31187d28723172c65a438b810a0e921c4c55f0dc90db653f880e8663027c171432195861d82177c63905dd0be631b861f140a19945098326819b03343cb42db876e20ca14fc62f05f109fe325864d07b22a1c1dc42679a1229e2130caa9041624b211fcd010c9502662bb809883370d6c2b089bd015e02dc0dd893882db06546aa800082930a0416182b8825f05245bf407f87ea1d6c2e2404980fe2482009c28915310026392863b1875000e001812f0092002418e819b0fba23dc009816d02e22fdc4f581eb12021b320b6c003025e012418e819b0fba05b447b4013800604bc024819b0fba0c7447b878304fe28d411f817100060124097831d03361f7447b87c10f0609fc51a826700de27ac00985af1165004e3e080b5106a069c0df82991112182c3e48013135908fe02388831852063c0ac4223836a31c20cdc283025e000c18e80e70446223c63582490e920c840cd84970891088e001812f106a218c004827f04c2220c0b88489049207f444481d30f82158c5c78bf716262c2c6228251053e164c2ca8933186e08fc11180f4853f158c2448003025e20d4646864916b62f5c3018c3f0e662f0a13fc12f00061fda130c3210e9104be114812e8377121c2408437037508fe1288489161631140f5802f086a2f0c21c87350e661cc41b086950d562d6c25485930dfd088e5dd8d04825f012409782e912860124097831d13e5050e25d85b6825f04bc1c283110f8504be18e80e70506088c0a1862d0c5e08fc0de82db07162b0c151812f001d08fe5e782a7001e1eb4097c489025d050e1418003063a039c0a1826105460b6c188823f053d098614180c1165a007400f89a10ed1050e14181bd179e0a9c596800f06a21eb4054801d02e2122421d812f1886106c4ec407f828601fc09f422385060c8411183c5165a0ef41e3862f15c9088e00e801f1342088a120cc170a3d07b618882da809301240018167111e0124001824102db220c59a84ea82cf000c024883510c600240b687c102ce1f74193826104a22a2a0b3c1ed05020124001800902da1f0441a886306520c9c395816704a2006c44488d1049303043a441ed82da0124001831d01ce0b6c66c416d8092) (ReplayFast.packedGroup 6 0xbfc17e810301f6151c0c6831d172e1f5432ec0d110d11946157861a860716142b48213024203ba0c0c303030215a2322c37b01a918ce159866e8c63000c43445c787960d2212fc2c9194a0bec4cc833d04be171a15ec3f705660f2c15e462b86fe13a615982bd8ce235142b7421f92322772011c1d9072e13a410f82bd00462ba22e5c54705c50c0e308833b0606172a308c2cb0c170cf41a182770ae517fe1cb8ca6847b1a6405b89de810f0cf411e8153010e01b2003c007174908be003822e8bd7001c2ff4129800e04a20b4c00702d1049e003812683db001c0f640ef800e03ba0b6c00702d9098600382608bd3001c62843fb800e0fea096c0070259011600380448197001c065409b800e026a291c0070a45142600385088a9f001c2a745e1800e1a8a2ebc0071ad90ac600382b08b9b001c52b45cb800e3552020c007008109c600382708b8f001c4ca45c1800e2aa22dcc00717c5112e003844a8b6f001c59645a1800e2a8a2cbc0071055162e0038aa4869f001c1a74355800e0d521e2c00707890f1e00383c686a7001c1a94585800e20ba1dec007077915f60038a5c81a3001c0684573800e28ba2b8c007145115be00388a08adb001c4a3456b800e260a2b4c0071309157e003866a8aa3001c4cb454d800e23522a5c007124115260038a348a8f001c482406d800e01b22a2c4890c9d150e09c87de895f12bc58284d884530c74299878f0c3e196c11480008a6b1e3c299c0030eed0e462e783090ce900161c880048a4315b4002451798fe0012284ca1700091416665800489e7145c00244ef8a6622da23ac53308e9079629981e486b30d6400244ed921e0012275c8e1000913a64e9800489cf356c00244e5922a0012269c9fd00090f0e1e1800489a3343400244cd93c20012264c5330bc1131e535800484e309c400244bd9002001225ac981000912ce649800489632f1400244a998ba0012248c97d000911f6489800488ef247c002446d98be001222bcc670009115652c800488a731640024451941e0012226caf30009112e4c580048867299400244318a66234a214ca4d0009103e4cf800483b7076c00241d783ae00121bdc37b0009101e2e6800487f3171c00241d983b200121fbc62b00090f6e3188004879715c400243bb8a6615f21cbc63300090e062b5800486ff15bc00243758a661dba1b3c55100090d262a580048643152400242d78a8e0012159c5cb00090abe2848004853b14cc1c0428f8a66175a131c53306fd087e449800482df15a4002415d860205ba032c59b0bd9018e242821e80c30b4460d405b88fe339a010c33f067a09cc16c401f81622fba005c57714e1001e3b480070015007600180208017007400f800b050e0b0417d876100ca018c02d815d0f02018400e801f13421e0c005828705820bec3b0861f04c600020aec01d003e26843c1800b050e0b0417d87610c3e0bc43ca87730c8218dc0ae80e700022f9c16684cf072e249c3b2415d803a007c005828705820bec3b0806500c6016c030c28f0e35001e3b4801d003e26843c18287001618cc31a877902ba0bc417d82af0ec2001c3c08061133a003a030c781000a01843b3854d05461c6c0018bb880c3133c31b87790c3a1db43b982e900c2284433386651a3612c42de8ab6800f1e0c00587610c3a098c3c1800b0ec20194031805b000e23aa131c00b0eee000c114c5e9004d05763b48a4b00c6016c0328229053a0b0c3b3831d06421e040ae806304521da414e8635003a007c4d0895b099a0644319800514960b243b2855d0ef2098c15982d70ee10c8634484ea85af1a2c5b242b383220dcc017839307fe2a7a14ec26300ca018c02d800b0ec20a3e00188ea84c7292c00e801f13421e0c143800b0ec60b2c16387610eee009c010851108ae0e5a114c7691496187400e801f134208a43b182cb000108a63b486350ef2007400f806300b601944d087830016003c1148781179a23aa114c7690c6a1de400e801f13420a1c13186870caa194c6878a550451098e3c1800b001e1d840b88ac88453162c1e5415d811223aa0a1c2950c0a16e43264005800a21fc0a1818b02ba1bac3ac41c984ba33c20a1c86d0f3e000c405800510fe050c3ec81c911160644044877f045208ba12bc0b5051e314a0e4c79f0006072440542338ac6277448d8a94839300140e4414b8b4e22b447d814a845f05144a680ee80e301c41c942298efe08a210ec0b712d6006414d4207807a0b5410341af84461c920cdc45f144d04a6094826082bb02f43ac400582861f6410e822f0f7a06c4002880b03361a1c44585630d02223431b877f035e0a64054815d0b22167c2d88649195611fc0928261027d05760a1821d045e0014405826d0a221dfc09382330566241419c815d05b108ce0e28bc0835f050c3ec87bd036214443bf86090a3e1fcc2c881c50d450576002880b03361a1c44581430fb209b43bf818902b9066e11787bd046621140a187d9043a06c442d819b10d905a60d7818d155224140b441af867a06bc1a14233800a202c3bf822f0466095c482829d04c60cec117814305660b6214ec00510161dfc117823304ae241455488c884af050c13b818d06860cfc17d82d884670014405877f0312352448288c8845f1fcc002880b04e61dfc16482fb129e2b8210ec885000a)) (q (ReplayFast.packedGroup 6 0x187c31184e310c602cc0dc87ff00061e4c22e8a310e2103b609b8143071e03b209bc143026e217a08dc85f0812046c43141c987e20fbc0e444e387660ec41d6805700aa014430f862309ce218a1ccc39910c503b607688628733217c1f983f50c6e13820a1c143163a138c66a839889eb18b42048bae89c7050c58e8ad08733050c1d584e282870e6400087cd028613dc3ff82cf09e913de0a1839900021f34598879305a613d6561871082871ec41cc862109ee13d41d983b1075a015c02a805107e60fd41f781430cc6135c27f886308fe319441444f78aba0e6227ac6010bf2050c1cc420d841a212a278c4110bed139e20480b289a70fc41f782648733134c1cc8839056315841f883ef0561134e1cc83b300a2015c1d683b100aa134c41444e18c3e198a269c839029612c43e6439987660ec41d6805700aa014427087ff09a61f344258003041a1e4c05983db06f6117c265839909ce009c28880e30a11139e26987cd10960ecc028805700aa0eb41d8820d0166218c1ed85af005a18aa269c4d3072e1f9a269c4d3109613843ff83b307620eb402b805500a2000c013820d0f26115405984cb069d134e26982850e21134e431884b09a613843ff80030f260ecc1d883ad00ae0154028861b041a02cc265835489a70ecc1d883ad00ae01540288615041a02cc1bd84d289c30fcc27083ef0d0e195423f84d689c31a1c27086551a1e138e24981e689c31a1c66a44df80da15a420385f489b711840cb849c80470f2c01143fd8c4a0ff2268c31d000d133e1f88d0487f70c741fd4335829615920c0c2cb0301032e02e80ca82ab055419a44cb88be19120b6c05f02d900b6343802c8987133c3464463899e118a233c4cf08cd128626784a08983133c265400f89f2003a25fc4f7001d12ee27a800e897313c4007449d89f6003a0cac195001d06660cc800e82ff05fc00741838306003a0c2c185001d126e25c800e892b125400744938926003a0cbc197001d117622e800e88b7116c007446188c2003a20bc417001d104e209800e88231044007449989c6003a229c4e1001d1146260800e8887130c007440d8976003a204c4bf001d1006206800e87bb126c00743ab8932003a1c8c409001d0e3e33f800e8317062c007418f831e003a1b6c49d001d0d7e26f800e86931a2c007431f8d0a003a108c67b001d06e6341800e83230644007415d8d12003a082c10503221a042e083911946184c0c685cb0b9e05740dc41ef87f22642016c6790d0a00b20f3c00d0e21067e0cf884e83af06fc290414b83de003c0f387b1070600041e5814b10c60acc33f88a509a20df41a481d708a601b20a5c1e70f6207bc1f983f1011603b458e814b0ffe1f9c58186690c060bc4221884f0e9608420a5c08b0002079c3d881ef001e03b41e583f107de052c42b856105630e3c1ad884a829709cc0a541ef83ce1ec400081ef0ac212a442b41ef83de099e1ab83f107de0e3a0f7c84b07e20fbc0f7885704cb158454d41ef800209920f3c00107e20fbc0458567071e0d5c425835b03de215c0f3800f04cb1154103c85f03db12245c841e780021154000808b01da134443141c98ace2e520d7c3f107de155c54d413787e60fbc26b8489109500c624484d68003212c018800f000213fc42b8b9108fe122458b885e8063000427f885703da218c01881af11fa07243c94031800207b443182070a0e182440a805107ea0fc41f7808b1072156c42582950a7a0a5c09b81070726005434981e70d4a00c2103c95f10be0ba452887fe83db000430083f307ea022c33140018116000442b85550285000613287b10aee0fd41f8808b028614fc2ad81c7107207b432d80ed0562081c133800085631e4c4b981c983921ffa0f6c08b10c60ac410387931096000c0f781ed0ffd0ac600782b10f262cc43ff8863001e0fcc1f784db02ca0412158c269007a23c2133c2730cc1081e2bb8461007a10441d583a9053a099c43182b10ffe09cc47d8527040d0ac6425801d05d20d7c42f4267882219fc4b1854d063d0996045855d028508463c981c98006212a0d7c67f0b56104423085750bee07242b6854d098613e20a1c3f107ea14da081c00310dd00b6045800106da040c01687a282070db40018a7f10e103fe0d783b881f708442c2400f801e21a407f8267100e039c016888301f61f540618955062a0c4c2f4810281f703ec13287b905d20f74158887d0362050a158c451056217441be43dd84ca1ee42b388410563352434a4267801e062415887d50116041413342b184da0624168865f067103fe00787ef0c4203fa133c00f01ce21a407d8883000200b4098c189000d03fe07f85eb000103fe098828704ca18bc18882b10a92079453784751a12061c137804701fe242c1ee808c801f21a43cd8003100e09b443480fb0c8218c400387d505062e5c200800f027a051409284a0801f011c007854704cd1006025865d027903a6074840109cd0cd60a88a2084cb0cd4403868f0d2e09943ea4697972e0852347c2610cbb048c007426581f6201c132865c8c63049c13085b10b3e34f219ac6310f361a3c19a466b859a19aa347c6310f361a3c16687ee8d2b15bc4aa468f81160c74318879b0002003c3f7866b81a6214209ac2890269112e0c9844a8ccf08ec2e2466185aa280232fc547031a) (ReplayFast.packedGroup 6 0x18e432585830b020f6a1fec34917b901fe1b984ff06b60ebc50d89d10a6e25bc0a7823912ea01fa0cdc19b01b605b4481411f81a602f40a6811f00d9006600c80170535070616981c087f3000c3d1831d106a0fc444788f707d611fc0c580030f46312c67243eb820e33a43268a1f0c9e257431c83d701fe0a521edc55b17f50ece0c7806c86f70f7441142ff858616840aacca502aa15a210cc40d076507fe25583fc834706f416281d9079609a40ff410984d226a2078c3ff181d01d61ed837b14490026004880307f20864438826d0c6e07bc5dc847f0c921644093833f05fe0bf4084400987f208644388a3f10d6009c03a8637103a07bc5dc847f0c920bbc2ca89f50f6a00240b884d913de069c1f5807b17ee0944567407580ea08644388a3f097a009c1418d2b037a07bc6318823024a12540788d0880eb0fe410c8871034601d41f6c1bd07d901d63da807507da0fae17887eb14de0c740e18777004e0fac0b881ef177211fc25688df10cd01d631b87b51962187c40e84a90cca16f43f583ed034e070c3bb886b004e25fc589859514fa2b3c4338075198e116c13143f98b3221ba1f6cbb913dd0a8e5dc82a2843319b41808803062a15bc18982f104322ee43bb850f031e061c45c879683470fe424784c709460fe40d183ed095221c2247c48f093207ba254c61f1409123e247880307f20a0c25482e7057e082c07885e90f2d12a61fc84a90972131e15f84c70add134e2b685f2898f2ee42e940f185e203c445c44b9898211c40f744a98506058c1714199830a0664036448f89520fe415f41a390de068c24744a985f61faa247c86f0ca6343c286440b92ca194c32a8d0f0b3a102a10cc3f901e30c7407882190fa103c62478283147e2ee407880e7004e21c42b78047030e04f2247c30f06220c34438806d008e123c3e881ef177211fc09e8165031e237c43384ad0eed123e18e8219843211f60168598875310441d4447b882e003a23cc191067d11462d8859f104508062bd84f0807700ec100442d84d217d214bcbdd067606642a340978116088c28a827d0c1a025c14b4143872e050a0f7c283177207bc40c8776882704fc1fcc1230eed0fd61ec845087d71fac14382f11a12208c1fa83dd07d61f421fac6411006207410c83f487d734245dc8823080216c402583eb19820d3a0f7c125008900261ee84950011072e2ae81e31a560abc2b3883d142a104c41188030aa6072c20881ef10de0fe44bc85910a521fac1cb82870c3610b41a744518b02092a209c55d097907be18f8b6f03de102e2498822839715740f18d2b0ace20f40e5886f06b20fce3e883f1805a23ca0e5c1e31a561574401881d07f20fc40e583f287f30ba41f943f18ace0fc441e41cb819a22e40b8832d18720bcc17a81ca87eb1cac520826687e712c43e843f197161faa1f7c2e910a50f8e174801c87bf11e426043c3832216821dcc3490332061426f406587f201921d9c3f70c650ec61c7824f0ada0c9c2218bca8013112429940018002002207fc00101fd08f6000823c839700040e541e9800207a213fc00104fd0eb60008aea837700040dd404d800201321d1c001114d006e000801a834300040d0439980021dd2035c00100d50e2e0008d04870300044ef436f80021ac2176c00114ed0ac60008cbe854b000461d4271800230c20bcc00102f1099e0008aee84cb0004472424b80020ee2117c001091d08360008690840f000434d41ed80021bfa0f3c0010e5d074600086b4839300043564059800201620d7c0010d5506960008724833f000440d418192a20bb20a5c50503b21ca41be414383b213aa09bc1990ae5046e0ae865881db204c006822881b3060430840b388260e8a02bc22f11920156023854680a311ec30d40318186000c5a5400190960364018862110960fcc1f881a5006218840a1811b006202cc41c8263026e1ffc00087b1039203b2000c3b300a2015c1d683b100aa212c0188621035e20a42ad80010f9a0fd41f88c1d15d904de018884b0166098c00180ed8f26117453d87e681671f9c22d80750e2100c6018885710960fc41f780b304ca20e2059c0b31096050c0cf885e816704dc05980ed029620e2076c0310562215a059c1d1026e00c442b80ed109617ec30f80b310c620e4159856106b6238c28e41d18062215c42583f107de154c1bf8a9b107104de1f883ef06ae04dc0e8855306fe2ea20e8c03106de00c442b80ed1096050c42f83e107c617b42fb82b3080e218c31b887309a620e422d849d0aa212e20cfc1ed082102ce1bf80ed07660ec41d6805700aa014430f862310c602cc3f382b306f6115c20c847d03ce15c4205838b07bd052e09b841106fe212c1f981d106f6116c1d04031855e00c441c814b0f9a1f9c1cb828102de1c440cf89870a5216a445881e6833f00c441c84a90f62159c1334031833e1ec442580310f26000c3ff83b307620eb402b805500a2083405982710fcd067e0a183990766014402b8055075a0ec40188793041a02cc0f1884b00060f0c3ff403190960fcc1f88031033d07060e082a48063212c1c0837b081e0abc248824b0062036422f845100da0b7c20983a881b3050c103403188be0dec0a1885f10960fcc1f784c701b201b416f83a90062104a076c84b07660ec41d6805700aa014409b80ed0c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x1af40fe879d05de082400d832b02ca05ac0318265045a1e3c13a83150a1d018e0fe879d0912107c031844d0c760d6c04984d7094a1e643c484ad0f1d024e26a840508de1ccc049811c80371224018878d03fa1e7410480cd051a006c35e832509ba03f420f8063089a0d6c1b184050e6a1aec05c40fd8f1a0334146803103fa1e7400d83250912082435e80fc84130d8450e820881fb122426e81fd0f3a0bbc3c680fd13720eb207ec78d03ce1afc14680fd017302e4047878e81fb122400a86d70759006e24482ef0d7a0ca41938a1f149e352c674864f0ab205ac1b083630a2614641068207034a006c1d686b70e8e1c5463d84d701720ddc07e84b6806300c43cb42f98c6e32c417982f88a4f188439144638822118a181c0890fc60c0c2c8812701a1148613685f68a0f124c67b44fb83c610a469544f7892a080a27ac2af11810d360c583e5092a0f741a644db8822136a274c00d06a11336001879c898323043e544b38f32000c4334481877a0f14250420389020eac101448186da2dc203cc6210d4101c603c807088c7060c0074017939e271c00b80b88393347407d81c8842f187c2448277094e347410b414b82960764259445980061e1a223c4e30ebd109618982e0863703ec68e831a84bf1a1c12f402b80560e4c03c80f48473007403f4173894e2ffa0a7c16b02e6072202cc62106e614dc11c82a514b61b9c2128059088e053c62a444d890210e211bc4390842107c1d141cf846e073a1d9c3f709d10e060bf83b280fb104403e429393921962120c0b507d102ae14980ab0482147c2458380888309a42bd85ee88770e3c27a44298006009a089c36d022509de17786490b2a079a0c9c02d16dd02360c982770119107631c863b03491056303842107bf27dc02643a98ace2d120c2c15d0ca902ce1a4833d030a0cea01cc41d08c2017c01c80b3170e0462043c0870675054e0a9806c830b06142b44371882e12fa1b2c34904010bde27f853918f608dc19342ed838e2a140ec4235846a171215bc38f085108d611d8235064d0a9629b853b0472073a0cec39b14b609ec0ce4135859a0e5c0ec813509650a2614a8c7314e609ec13e801906c907864e884fb07b5066e253863f1686347407d84af05d905b620e84ab0899032e20a80ca82b70a1c16d8ca6829b15ec0a6411384221952087c2c7050211742ea40b380da0b7c0ca80b3022e0dc443240db858e0a042df40a7859a029c0b6810f01b6056a087c16d014e065401b811300261f4420e87d7059a11843e580db021e02a44f4416d8226039c01387dd13aa0a243af41638dd2079a089c0db0226004c22084cd053a144405381e309ee05343e8801d023e07820a6c03d08c20ea208fc31f11e5044e3ee866b0ebd029e05380db81a61d7a053c2cd014e0adc0ea801308820b342f481470226043c01e8462814f0c34166830f029a01b2009c2cd0a0e004c22f80a704c607643948350814f141c08f80a70a0e036c31a816d08b2058c11482cd078a2144260416d8a0e186421586350b6d004e053819b0a0e0594009816d1709066e053850701b60b3408b803d006e270c48e81d503b2066c0364229814e141c31a80db059a11744e1891d03aa07640ad890300da0a940cdc16304c629ea0adc037032a045a053c74b0a0d004e2f587610a0e02f416686350bd61d841448729002617540ec845f04c60b342ea845d01b610ac0538cc702b621441ef416d8bd608a40b682f703a505b6114863501b617ac16687c501160a1c3a5885119921e5418782f1101e0764036803702da200c0cd810f022e098c054845d0eaa278c21d8901101908a6166863501b61d2c664830f00da05341748635059a036c3a5830f199201b401b8851029a022c0b68229021d0bf601682fc8453047c47c8229189505360a3814c8a0f141c335875c8a1b105c04645078bd6201443d894b0fa6141c43a85050a13201417483f110f1141e2f5880510f6039c28880268a0b007443344fb8472296a08fc289059a247421581d5023d070639b85eb0ffa0b34073866b1092070401344f9859a156c2aa88430383249401b87370512275442481c10f9617ac3fe81e309f20fc40f044f9803a20f227bc5770fad0a9601e8461022d02b632685610916192c2c980ad012e0a92278c4690745060e0ca818300d913ae24483ea89cf0c4468442fd80060bf2271c0bd04ea15bc1898315030e143a232c4bf0976104423244df8822127226cc6b303cd11ce2308a7485a30b440cb83fc86d7345c0f34331805a0bf64798026849310442f6421785de298c07d85950635056632a865314aa038a050c0a1066103ee07d84d882a316042e14129835e2e0a07dc07909ad03be01688ae815b08fc2c9829518e6301c0004081859207642ff407d88020daa02ac08100fa0e92020c04107820f24313404180aa010409480ad19a6049407780470b16172a056c04b02b1010602a8ce504c205442e0812b024a082c0208cd280ab338c13080ad07ce334c239847101f6173402a813c81f7338c130831d02760922056c0fb1782151c05640fb863a0bf467182e5042e03ec093831d0491131e0d98aca897310440c584610939127e3d1800310e10bf64078547008e0bf42e08ce30493203c09e80ef04921f742638cd3093e12e2263c2470973223c0448870891f) (ReplayFast.packedGroup 6 0xc741bb80190aba0abc2b3831d0aa6072c00e80030dc6076c42382e90981076e1cb84cb06a612d2071c5630aba159c0f187e50fda11b43f840c988aa13b41df83e101c50166081880c80570dcc4e8856103c20164064802a82a70ae415d81db02a50dde404842910d50dc62aa855d0f750d460cb88a2868f0d6c639414d801a053c580835102990cae0d087fc840712cc402411f803a00641c784b9023e13dc53487f4825b12541ee800c80c304b43b0877703160184268814680c304b43b0877703161344030875e833b151c464412d8eee04b43af870b0ff504b6174801d00320d4c1aa89bf0ff50416141828b0ebe0cac3bb8105003204b41a383e30ec104b61de83c7078a1eb4101818501d90416145832b0eee0a0c3af8345020a1d841b882e907d611fc141828b0ebe184c19581050ec20dc41c78279033a110c0968be50152280a1b8c3c7078a1eb41018c6e86570a2c1a3876105061ddc3af834506560dc21a3c28b05061d7c0c4834709a20dc607787ac868f0a2c3bb432b85d213aa15bc7c51a622032152ca631019097e04587c2846b01243d440f7915603da114c7a900061ed210cc411056d058e10c8018823f0db425c41178bd61fd2020c65509262dac329403999aa0d1c283865480330cac3ee883500321fa4447804109d621c200cc019023e045a00cc88910e2045c3fb894f00321f0412f880f06561f7404580030f460b34114818302c626ec4248461007a00e20b1c0a91852339208bc117046a1e8a08bc0190f821fdc16681170316312c2394117822e0cac3ee87f700321f042f5880f0452223c020808b106a21245f28a090c0a182413d864b07b20dc4444813509f20dcc24782a50846058a1b8c32b0fba010463e8870822f0cac3ee888f008220d4054818b19ca11fc1f588708033045c24f811701ce0cac3ee831d106a1fa444788f706e222240d88c750ac631cc643829b052a147c00c827b04fa16540f4899286e30c7419587dd0fd223dc447883510e213ac1fc436f8ac61c32019c489006610e40d9841486570cac08b4347875631a2195c87100061e8c38587f6864f155415942d5863a0b5447387a4864b154c2aa8417056617d218fc19911910bfe2c88224812f025c14440a58732029217bc9790c6e1994254846b07e90046008816501a1085e31b861f142212bc68b82168003158c0018000847716ac23b4201816a266c5ae864713b907b65c789ab0302266a0d4c42b0ca1028e051835282e709a41004167858e059a06bc1a904f60a5201cc0d7007201b2094c4030752161c1188128824f022c2578127121a129c0b9823b01f60dba093c1a512a2022c25781ed039203fc3668426810709b42688189024e167c2d8808304c10ac62be828708950ab648684a71a3a0dba14fc2730592008a11ac8710006045a116c20b0449073e1cd81ce842329bc684814e839f014c1588cff0839040e08187a083431e44001883c833b19bc33985cf0ade0e041b84077836206b40da84ff0aaa022c13e89510d261bbc3ab86e1033a0c9c1948c7b00ee31b20cec667039e14e2097c08b0aaa0ba464384ff12fe242414d82950b2a0d1c00c827b012a25440f486930eae264c144823507b60bdc293853903420e1c0ce832901ea04bc39584ce83f70ba42e483b10b3e17cc20b856f0ce107462aa81a282670a0c66d8a6d026604842b6889a80c301843b0416b838616d429741698fbe05863f5815d80061e220a4c14910d5053e006853482931334404411d832e15f2019c48914be2512000c48905de08242ac864f143e30e46748001075a146c1b181ed0d4e13740a7803304a207da01ac45d0975004605a8959091227ac008803482331f7c00987a88083190402088f6822f0104407409d822e027408c4111888e1f7207ec4110aea17da075c31f115d03a600487d081c7038c32b40e1849e0e22043c34902d100c60e88738804b1a1c457401b816e1d4a002c0050f1600c43ce801b010e1e2c343802505fe1e1a012c7850ac61e5c3c680250b2216742d685250a3e2d6c5ae8d5106c60d8428080af09e100963c586870cb21a1c66a8024810f069c50c8b590f0d00c600289730f15006e002825f0f15001606687a30622006c33c86710b9200143ce802516dd001606687a3062219c42dd8673000a0a1c18e8031010e155427f87910a72071c4d0829f02c20b74134812d0af603a40d3803a8037018c00d82f118d62832031c063042205743d180dd819a1e2a031c65519aa018a05cc41106fe0ee2031c49300c5021e188808701721644018862f010e156c1c184ff0a220a1c65a86730b76173c2e485390a4e071c1b982b905821e6407084c51aa203741dd81fb0bc102e64e2879681270dcc29340878c5e0012031c3ab1aa100c630f86210c461e8c3cc80310f42021c3c880630f2d021e159867908320dfc22b83b30b5a3542031c61f0f4619e43108cad070613cc448879c8063187c3d1808b0f0e0a0430e80310f160c1c16181490d02021c15d40318f2e188431187990c3e1e8c159806300621e4405c843b071e024c20c857114a6354205cc6410912352c44886e30f39024e1c784090ce9018e0458787166e185408882ad06a900c61bf8490803703343d1831d050600c400d80eb18d6139c1888a6f1aa1006e3cb87a1006203343d1878d0912)) (q (ReplayFast.packedGroup 6 0x17a028c045030e011c0138247063a01741468027002e044a022c0e7004e0414028804514d901460828027063a015c092812100da014402ec01918d603b202bc105004e039c17180458ade0cc400c402785d20a3401388f9020a015c0fc8045002e13da02bc2e907820f2422487ac804f0ba4081401780ba007c00b8073004e0c7402b405d803e005c039802700ba000c3178005011616bc01688f3038a1782045c2cd0026077c5b340738002007c00187a111f21eb43fa8275061a0c3c2f4850e80bb005c000805d003e000c3d0831d00e610a400e84ab02161422039c01909c61eb202ec0ef002d015e0b484e30ff5009e17e8018802f007c00087db00061e1c02e802718d6005c2f4824700ad017e22483c6802f31ac0018787020a017c122824d0f9e125c2d380171589017e1708d09041e2b12013c01f00061e1c013811080bb007c0018787020a00043ed805f009e0174090807305c6009c2b7801880bf007c001805f00e6009c03bc0190ade0e12039cc6b1362015e224875e809f011c036401785ce163c09183548003007c00085fd0116097c1ca89e3015212b43af4001803e000c00082e90ebe1e1c244804f09c6005c3e980190d7218dc25784ab0391005e3c3808f009e005c3e94001803e00042448b8d09d500063e1801f00061e1c05387a5003e12245c68c3d0c9a18e42a28a1f07ae0004125401f8fd6007c00c83110cd9014e159801880a3082c21240298226006200fc02900a221ac013801f00a5014640e802900ae144403b881d0052015c028805300e61ed43f580e705e216ac0df8269050e269c10840778c6e187c17b864c80e70be43958a410732099c1944053863a00a4320865b00a5015e1748a3f0fa1014602887ea80a703a4261805280a3033401486370c9a11fc361402990de00a423e87d0805300a41f687b4806300b4568402990de102c0528077050621bc32d805700e6009c435817117ee0bc417982f5057e0b843f5803100520f341e883cf07a612ac28e886709fa209c31a80508063240426e40298052069c15380a9192e2ce401840298b0e07dc0148030814b01dc141886f0012196c02b8073004e21ac128825312ca16bc0b8865708fe237c36484dd035e1cc406480a5017e1012064c1a703d603da05fc02f136a03d4048838a814b0f3c1e9852480ef1f4423e886e80e721bc51f83f280a703a41c7801901d621bc31b87d100a61644324847f03dd014e3e8828301d20e3c00c8053019a009c46880bf0eed014e3e880e703de12541ee8133029d00ae1c78018803f000c40e801f05d2073a00fc0e70696007c1748c870006039c302860904f6257432585910b2a01dc117846908d600ac00c812f071e0acc1d885f3080212f40a7402b81160ba414d80b10c960be4254866305ea00ac39582708057022c17482f9053602c41cd800300a609c43ab839902a20cb42aa8073051203d4015893080ef0ba4302864b12ba09ec643839b036206d41488053033e11a4235807700320be425480a504cd01de17486050c9606c42c88c870cb60e3c03b83f705660af40fd83b10be61004580401f85d2022c643839b00060a5400f80c90c0218dc31d801901c6193c11783d50a3a15842aa832707620e3c10c83250a921f92071c1ad0362067a064cc870c9a192c2ca8515074e08ba05cc409003102ce18e8637060500c601884048147116c24d800e81070b0c1a485a1026e02ca030c0e70105015e06480190aba159c030855303c6015c3fe84f50f8a019403a83f1101901d6320823480cb03ac25e82b70b56028c40985ab01d62034208806505e2162c68440658c6e187c33285bb0be209bc54b40578192159c071807500ae1f2c1a485ab04da03f202bc5530ace157406480e300ea015c1a480eb00ca211c13685ab09a217bc203819880cb0d2420885ab0a41015e41e84110692019402b849506f5015e1a480b909b6015a03ac0e3019204b40a3807512e621ba0a3c9730fb501d609680c912e6154c0ac855d0ace211c0a3823b06ae0da44e3843f094221e405a807508be1e820a3c567028d05662b3847f0326051e423855d028e25c425e80a316e1051e4ad87f4825b038c064855d0ace04b4064855d0ace00642a981470f9618dc15787c3072e05640b682aa82b30e5c157861f05ae16ec0ac87d3183e32da0acc63702d9051e00c863700c20c0a096c83d0fd6256c15784bd142a208a051c3690145038e2ae84b10193158c2ae856700c2078c4218809019202e407588871a56134469c8349078604e2064c56300c2202406487f103c634e42b18caf1681032600c85630192221c31b80611012078c1818d2a8193158c3f8856300c22024343828705f60562030c019063a158c03083768147012c5f8406181c6006403085630aba159c18e81cb0146032442340a38006175c06640618032157415780e3072e028c18e85530c6e072c0d48003003a033417484bd02da062c0308147025a1bd2071c0a30032038c0f0831d039606a400e82e90f8507862ae831d0fea11541ab81cb1202271a0edc0eb108d06a62ae84b081c713ec00c40a381c600642b181a910ea028c43c83ef0a09028e2ae8563035221d41cb8455096623cc01685b90fa619440518068835315741cb8563063a076c0f08455069e16e40d441e186ee00620edc0190ac6) (ReplayFast.packedGroup 6 0x15b4269812f05be232c0364035806a030c06781a705520b1c0d580390fca271404a40cf806a00e406781ab8b2203b60158283012a036c1dd841704de17da067c97f012b014c082802b05060a3c0d784bd01b607740b18a53019d00d601580390ac6062c0e785930b2a08fc0d8851b0a2a06cc0d587c70f96045402680ed13d2025423f86430c1a0e5405c8034847f00ac12a87cb0f862b7411f4255804e0a5414d836f086e25720e7c02b0072073c0d887cb0f86271411fc053035d073e4bf8053035e1f0c3f28255047d059e147806c821f0a0c06dc28f04e201b2027c27103e2013c0a240438072073c3e280c300ba010c23080db0fbd010e061818b0ffa0d6c3ef810f100a271c3b0847f02ce010c0a241158c0e108408a83de84e70a0c1478271009d036e07b80db01a61d82126cc2d0c920bbc1b0863b06d5073e0c583b6829309340ad806c814b05c40e740a184d20a5a042c25d0ada067c05240398072052400b80a080732024050886b010a00e4443814901661f5a129c047028a04f40918480810b202408980a10072221c404886b091205243eb8085031206340be879d1a6e15a403686cd191a082c0d382fe82b30cf40ac856881430284129425b84d20b2419c425390d620240c882530072221c0a487d7011203442b4833302420842129c253014301143ce825b031602841448272814302843a7427384e604fa144c49507ba29e43a7425b863a0ddc09287f084a720240c8886b010b20245ee8039110e05243eb8253067e09ac12d808504f5094e19780d08073094c4048149002e094c404801f166a00e2129c68704a5086e2cb80e50282151c10d82e482930524404828905861fc2148c4bf001217ca128c6370906129c128428f850607c2146c28303e209c42b489a300d90a266578c1a84f7172c090806c82ab05543054275831a01b20a8c1510571099e09681de82930c741bb8149050607c4133827100da011c0c3813d04e7048c3a7427182b623320f8c17103e1099e061814884a7194c32a8d0f0b4a125c67b4111822222ba128c4af0635092e001805c84770b5c0e2837c826704cc0c9834083e3082c17040cd850e075416d8cc88123221c00f880d019a07c4144899b012107c640687f50592045a0ccc0470f5a0a2c09185ca822f09a40d3811702fa0ce418287f4822f211c2a787f4819b221c00f880d10de314c048c1170f41021614387f0810712544c6800983e20022006c0450199002624a80090106177c2c485d90496104401583e701d62dc42a08ac508c2208c0a78088801300ac0e2849507ce00242cf8d128013167c07580850496104401583e719ee09442a985e706fe15ec58080090476066419f400989fe0f9c006834516e2164423f824908c225fc0d881ab03662b1428e864905de00241b0863b139e0e8c0c580910646003a128c00d069e13a420885f5074209b42308248810b092c208802b07ce166c2ba84e9001a17d41a783a1074a0d7c23080850352054c124424b8b560f9c12582510b12125467b4251849621ac421802b038a21d412883af0946091c3f8425180560f9c0b1859f19ed092e015824b140e1584699805304a21eba125c59f04960f9c24a88c68497094c1ad824a84a7164423f8bd50497125422841c58172040c0e241af81ee06ba0ccc3490932092c0cc423b847604da067c4e9001a0d541b34083819e020c2ef85db0b2211fc531812f0332298c0c1c137067d033e2c483e701d612545b840838106094c163858907ce125457240838306020c13385ab0306094c07585890bb60f9c2c88009003e04bc0298271110e263423880a5019d09c623f8c8d0152074c24a837112a633da133c5ab0bb6164423f80eb101a20240048a6300a615544a942538b120f9c24a82488307060c2c8847f04ce094c0b4426781d6099a0c1c59108fe03ac0c18267825e298c3fa418383060b442d585dd0b12176c1f3859108fe099c007847115c9099e07584610012099c02987e5138a1fc2133c01f0549094e0cc83fc82a705640a9806c84a30f2c08281c508a610b2123c02b048d092e09781a88493053c409424781ee0712122c0f7026606e211dc3e70b2211fc07584950b3e298c5b8423984da17ba11bc0eb101908be02985c6808320344748040844307dc5de42198bee12fc0bf856c84270dfc12442118282084c17241af824a06ba035c0b500d62772107c12319b5082614d8295016e09ec1d141fb824a11d20fbc0c10ec107be0bf806c83d7063c24a84be83c302e4110880483bf167c26941cf825e06ba049c5bb0126014a0e5c65b0985072632d828e803319dc00c41c58cde00620dcc673003106be3388018835319d400c419f888600620c9c1b9003105c6189801882b70c5400c4159861600620a9c3090031054618b8018828f0c6400c413786020062099c307003104be2e78018825b172400c412586220062089c6810031044633c8018821719f400c410587ee0062081c62d003103de317801881eb12bc0e440ed971a08da071c629047101fe314807e8193123410440bf872e054a052c46108c5026620f844c811f0bec0ad408b84e60d9202fc2690131007e214801e803b007400f405d803e200a02bc40d00310116001801e804f0a34013804500a3007c001801700c501160138045008e061c12380510782))) (q (q (ReplayFast.packedGroup 6 0xf401980a1016a150c164829f0696010c0aa8555005a02440c08117053101e6000863d09b100ce1348001101a1ff406e85af005a02d42208033043d00f601e85eb1a0d00f60008039101a1ff43ef81190b5e00b401e857b059a12ac2208517040a16ec2aa81c700f2138200ac0390ac21c7c00a40a181de1e82019c6590dba069c2c68224801f0d2416780a0800703342e0400180060004089800e80430d6c01940038006008400040a582560b9204ec0b10139008608980db02fa0634036812f035e09b4073802080070004001811304da02e2001c0a50006078c000831d01b21e1c16c8287012a09ac0c680d10f2d036600081130002062400080e31191029600080d90f2e06243da8137155d008609b8113014a008430980f9831a025206dc11304da060a06cc0030002036c08980d881b7036c3c3878504d20fec0c680a50c26025206dc31d02620b5206cc0f9017209a43c240038002000c06c80db021e10bc0c6825281f302e40c4815881b70004085800e81b3000401c80db022621bc3ed8831063a03643d080f9020f158c0d881ec81f31efc13480b905921fd206cc0d90fe9038e09b800081b7009400040b986760d0c0c68152814b044c09b80a5067e06e40ab827480330a2c1074001803200040018017037a252c056401586b602645ea8487002902b603489ee8033006403bcb1b115d010e1b181b51211006600c824b0006010c3d080010032252c0394043803200040018043007101be1158047012a0a1c3fd404380e6010c2c881bd04d2053a021c05d00861584244807312961e343f1863b0c72043c03b80c900dd010e02e848900e6078c021878d0192047c0f982ef021e01dc037c06f02ca0eb426e40ab94720172021c05d00e612241698952803300040018039101a010c00c40a78c8e190c056409d94e602ac54a4043800600e400081e300ba09a400887c5008607443ef404383c6017413480110f8a06f424487f902b6010a049cc9d054d00663c5805d03c620342448019037a239c03fc2430355006640682690f8a03440c3817b00da04bc0bd818700da05944068489013a05c43098abf003101a6060853480030444000404f813a013a020c0e700b10006000824b00fd0006049807f0082000c000806913f20162034c07300050006000828100d2049417181230f1d01a614080f7058e061c48180f900d102760c38094812701fc0208003002e05a40c3810e80ff08d400140418006010403bc10f166e094a020c003006f01cc11a403581ca25340a240038006064c01a8037035204bc18f40378326067c2b4847880270b2c0cb8012806b04dc00140298322064c0828137067e15a40cf81b8802704cc2b4819f0489003e09b828c801309b454040038052010402e8003001e00e400480b9006e018c009802b006a06f414082c5028e0524291806d0342105c0b3847f070212fa01bc039001e0104004802b08ba02e402b819508f50026015805d0006002403184b3002603dc3118269006a06f414082c503a2068c03f81a1013615ec208815f0bea16ec176403580061e343c3802707d612142468107043a321c10481ad0745004e0ae805c8013017400480370026252c0538027006a062c1668461007a02743d6403783c6252c0538027006e0df403b8555112a08ba03bc01302a2164406d807f03810026004887903c6252c3ed8027006e00d64238561006900de0c5814c806b024c07184e502c62632004c18b006e15542b080db0012167c2d8803502c6231a01bc94b006e05cc03b409584e2025201bc2690316011c01b850c82e7009c0a8859102e6036c3f6807f0fc90546083871f14e6193c3258223091a10720a3c14711b1052607b815080af02e408181c5029206e2020c057008105460ea815083571ff40b3c35b0719015e015805681b7014c2724057801e00e413480db02ce1ff42bd841102e617d4004805682cf01740f181bd0ff2047c0adc591029f09cc115411f86b615845ea85e3091a005206dc26900ba19043e282b701b61e2c12b87fd0af610440b985f500af167c2d8812f1026015c0f581ef097d036e0c583e4819f07dc4fa409f836208ca01ac46109bd003e01a800f010708a43c24035801e00e401a808300b902560f8806c80c7018c3d040838006018c02c8083012a1e1c067828301b6011c0728145013e14d204ac1b104a9020e015847f092a0f740a7812d038a12cc4e3835b034210440ef819f048e05a201ac029001e00e401a87c500ba0254015847f092a0f740418249025a071440289c706b61ff420884d3033e056c0d44035901a003c01a878a812b0254067c17f031e059a04ac2830442036a021c24d0c9d00d601c85630362080402e400f806a003c01487be801f00d40c5804300ba03ac01587db012a1184208849d001e13dc0cf8266812b030c0758039012a069c15482c70fe90256075884715ba0252021c039006a010401380eb10de010c08f8846808706c42b18346806b0174021818b006a033c0a6c46100561044007849d033e015c1ee8083029a04b426940ed891a18e40f440cf806a1eac02180390c821ebc2b0835b0192178c00a85910b26069407687ab13661e946398699044500561ad856107d2149428e8bb3002a140c11e820d0db206da01ac043031600ac01a8461082212740078083033e) (ReplayFast.packedGroup 6 0x366082809900a600ac11d40cf88b21f12066c26901a10076013801c8177125405f40af813202ec05785b28193041404c805301260c8203dc015019201ec065c01701de1f1203dc0c9002e017404c880d046a0f2c05c806780f6019c1ab8591091228743f1404d803e0132064c0c900a6024c08980390471032600a80c9002e1f7a064c02501920054053c05d00e6203411a86370fc6164405340c9802a1f0c3f580b30fe902fe2cb82610435021e04380a382ee08aa032c397058a028a000c065000102ee0b58000817306fc00040b191a20002057c359000102ae0e18000814f075c00040a581fa0002051c14b000102862d18000813f04d4000409d8ca2000204dc143000102661578000812f103c000409382de0002048c4330001000e001827e80bf017c000400b80160002047c9b7000102365c98000810f2984000407b8a5a0002036c575000101ae294800080cf14ac000405b8a5e0002026c5310001010e2858000807b230400040398b560002011c5770001007e1b48000803715e4000401589620002007c1fd0001000e2888001802a017400a881d004a0054437801f001e000430f8039063a005431b80030f6a34ac00d81b11912008a00dc31d0035000e0018042804700f432482ef095e01ec0118595055a09945be8231098d00f601c8563001e06c4241803d013a2d72001c003003d00f6007848b0906000431b80150072164c0538647012e0692001c0e705920bec001825a804700e4000800f0c6e298c1778595024d006e00d847f002a03a43e8804d05060cdc151402182fa06342b4854700da082c0528226803f00543cb85eb0085006e0008637001e187c01c864d14c60bbc17585950e061bdc0438206802b016c0108001003e20342d787f9001e0054033801b01321f14140865701421b7200dc0670042000400f805b101a16bc3fc861f0072003c00a856301ba1c2c3e281b1003600b401e809f0cb206ec21a86dd033610e42bf802280cf000400f87df00b70084033883100b62e32033c025008600040078021002a007c03387a101321f6c14082c3004209b401c800f002a158c0f182fb0332023c19c818d017e13fc2648d1e80cf008413680430072003c00a856303120b2c19c8573008e25ec42383350fb6030c3938145034e11fc49c40438002007c2a1403d84fa02bc14c402386c2079c35982088043008c0f186410002007c0078235007a008c00784890072000430f8b8d0ac6298c2ca85930c6e193400f806b0042010a01ec00f007a019a043c4a701e9008e011800e80cf003c000861f007218dc24484af171a193453185950b26007c175800f0912000400f87030e0a081c36a84a7168603ec0ba400f801e017403c808d10dd01363e88bb90825003e000800f003e019c1a6400f8002007c0338039001e0244049804d14c611fc043809b0f89013601c8001001e007c03387f901ba158c04880c9009a024c28d82010f8a0a0c04d83dd092a0924050c20f0ec1026e0fb83b4809b158c5c7811516e60132049c0670002007c00780390122063c04985910b62167c5318249010e165c3e282830a95024e1c0806704ba082c113812b05ca0c340b44091801e000403380dd003e1fe4406809906da1f7c3e2894f03ee0242033c067011b01fc00040878ac6309c21b8b5c80cf0644007803900ce03ac1368349010e024c0cc819d0362105c4bd808d108e043456e849d102e13da033c00f0002007c03180eb1062026403385428133041c01c40938fb6066406181f90279019e0c882fb14de13dc04982c300f20ce40cc856902420502007c0010132003c00f80670f8a1ea413480d103160e044a781688133000400f823700cf0004033807f8322187c03f408b84d615a409085470421019e0c8800f0072019c075826d06921efc1a88063016a02640458241033a076c02380ca813302d40758a43137221e40ed845b082215ec24e80a30a81022e07588310b220f6404588470ac20d6c569843d035a06d420f84210569024e0c887db0236086c5af409187020ed2007c001001e007c3d48001003e033a007c0010c3e0644007807f84da0d2419f82f1088a28142dd84a30522105c0ce400f80f2003c3df407986da0612033c0eb0fb5008e01180150912000431b8039003e00f403c835b073a2e3403340798002007c00a8023007a00e42448b8d042e0002021c251008500f605980008047005424480010c6e00e400f87a90ff209a401180dd00221f1401e835b0ab2019e04c80439a2e09da01ec1bd0002007c1348641039600e43fe87df03460b140e8809b0156019c2c88441044a16340e44023891200e401187c511de06f403f40238912000431b803901a2008c3fe86d70fc6069c2c88033845a17a2011c165000219040e584890002298c26e859107fe042200ac01510de009402e40158002007c00a8023006600943ed842f042900ce134880d0f8a16bc0de822b012604ec32b40158002007c00a80238f7e00943d44015800200e400f826900660e0c2b0835b01321a6401e84670696010c2a182c902aa00b43d08015016a314c3a888ff00462b4c05d8079083621e413180ff0c6a16f422784a309c1010e0008039101a03742d7802d016a0a4a01ec03906b600542c8803d0bd6150a01ec80d023200b448c89c68067000400f82690072)) (q (ReplayFast.packedGroup 6 0x3400b8011002a001c015800b01a6049400d40018fea00040048011001a005c00a801f04c60064015800b0f86009c218862119d21e9c3f087e50fda000c05b80d701da0faa00cc00708ba040c06a400b801601f402f4015800e00740918019031602f4071813e801b008400680148043001400382b707ca00e405c82690065004e06580ea80231fec010801101521d7c013801d0536069c00940218022001c00289ca802b00141a680068023001401c80150021007e003802b00720214052401380720a1c037826f0129004600380130f5a1d7c00e80270022069c14a827912ba11fc0274013800a1d82008c0390049003600280368013001402e400380021f843f683730005001e0048007015602b2003c005001201440398045000e003401082dd00210036003802b00721044006806d0bda12541ee812d1aa100460b0800101ee07ea004c0050002001c03b878b00ba00243d48059046a007c01587c5056e02d4006832b136a07840b280d108ca09bc02b400d805600e40368411014a08640cf856c801300143c5805d03c6008c0058269001a0d5c3e280b5087e11fc018805900220022003c013000e007e0028068802703cc003400d803e00f2003c0050002037402e800d019e02d400380eb046e0adc00480830aba004c101829d11fe0d5c014832b136a0dcc038802c8053104403683a5007e20ec02a80348027001402e800d019e0374003800905ba00a4009402d800a000405a89b5176203d40bc80d1039a0382014c005000218d43b080df09dd00260028039046e02e413480d1044a082c1c04007800e0014320802900920022014c00500e9001e0778006802700140b4400984d20042003c041000b001400f80ab000e00e413680a300b50016002802d001200a40c980128053001401480eb0fe900a6002800900521f0a016c005001200b403c811d0fe900b6002807e8053065c08e84d10fd50026136800506920644014847905f60022012c355069e016a002c005026e044c01c826d067e05942e0812f0be603c40d44005804a00040178005005a001c01d82cb00c2211c0ff82a110f100ee01680610fe900b600387c305960a840164005807604e40178029008602cc3d087bf016a26d40b28004807700bc3ed848914c6164401d81388087001c0598846805f00940008139000e20f402182cb03fe0a84433402d80021f2c0ff87d28053001c010c2690172008c0434007804a001a00dc00101ee0792003c00700da036a003c007031215f409c40078096001c00d842f001d007e0588354803702c4055800f01520d5404740078096001c4ad801b19de00ea00dc01b0166007a00dc95b014200ea003c7f50096122400d82d90f860c740448007005200842c885b10b3e323405a8d50805302fc0108046803709a405c802d0002006c033860f0c2e00a42cb802e8097010c058877680871fac17d895b14de208c2d8803b80420012017c2e70b960dd401d402d8172006c2d8804c8053185c0218100800b0a1c4a78999005e09ea000c001015e00042d78005002b03ac00b8653005a1f12002c0150562000400a839700a20014014805d0f8a0a1c04e841b12022912014c02500030054000870b00020054046801500d20a041cb81d900ca074c162809715cd000602580150002027c014803700a5012e00a8001013e00a4025801d056e0f9411a818a8097029c0c584bd01c61792014c00105620052000c00100a600a40008015002e08d40ec80c8805300540008029050e02544cc818d005f048c0628252803f0c7414380f9000d0006035800d002a0e5c00f805d101a1f1406e80b500021ff402587a905ba159c01780f5134a0344063824f13ae1e52025c1d901360f2c06680b902fe0e042b5855f04b10006006837f0001007e0358015003e0e5c14382fb0102256c03d804b01160264031408b83220034003404b92b60bec0c88a6f158a0f74025407b801a1f444ad82fb032229bc41180e90097012c541401f80d60054006807b003e256c17d8090803f0644006800712b60bec53780a1158a0f7400f407b8fa2256c17d80bb14de208c074801f803e0e445ba406b80f6029c0458015072e0a1c17d808100d6024c3ed87a10133211c3df80b50ace00bc4d280c70582071c1d481f5034e093c67781990455024e059861f0c6e12242578937001a1e1c3d287cb179a159c01782eb0e02039c38a81a706f204a41c9406b814e005417d807b14de208c2d880210126012c2d880990eee048c0a083e100d5022e00a807b014e0bec04580c1012333bc537809116e103061bf861f072e026431b816d01660dfc04c87d3055612442dd8c1f0cc5022e1bf809914de208c00f85b100d501ee053895b0029011e5ee808b0672151c0238aa701c9005603d80eb002901a60558b3b00d20362058c285018202c206cc1f71675005600a80d881cf024c13680878072021a06cc07b01ce014e02980d881d312541ee84f70112208a06cc09301b1014e029802b0072084a073c0e901cd03d60b2818b073e0372074c0f500f6064418e80e9000e1fd205bc35d016e23fa074c07b0322097c437863701d103d612f807b0fb618dc0c880e981260d241368039067e28cc2f7400986920022073c7c3003a1f7a071c49507ba2b1205dc5b10b3e02ec41140db8692104413680390bed) (ReplayFast.packedGroup 0 0x400780c3000d000600280130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h3 h14 h22 h27 h28 h44 h58 h60 h64 h66 h78 h81 h86 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4069,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1019,Z2022,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z364 71),Z4151,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1265 121),Z2330,(R u120 Z3299 120)⟩,⟨Z582,(R u93 Z1583 93),(R u57 Z2493 57),Z3601⟩,⟨Z790,Z1817,(R u37 Z2703 37),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4087,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u86 Z1121 86),(R u57 Z2074 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u65 Z421 65),(R (R Z1336 u94 94) u122 122),(R Z2376 u106 106),Z3328⟩,⟨(R u93 (R u78 Z628 78) 93),Z1609,(R (R Z2565 u58 58) u178 178),Z3649⟩,⟨(R u1 Z821 1),Z1865,Z2784,Z3958⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4107,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1165 71),Z2170,Z3158⟩,⟨(R u78 Z472 78),Z1393,Z2415,Z3422⟩,⟨(R (R u78 Z702 78) u94 94),Z1657,Z2632,Z3746⟩,⟨Z905,(R u101 Z1892 101),Z2824,Z3998⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4129,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u120 Z1215 120),Z2267,Z3231⟩,⟨Z538,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2463,Z3500⟩,⟨(R u71 Z749 71),Z1729,(R u60 Z2661 60),Z3868⟩,⟨(R Z969 u81 81),(R u101 Z1936 101),(R u120 Z2890 120),(R Z4036 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4073,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2048,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z369 71),Z4157,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1277 121),Z2341,Z3306⟩,⟨Z588,Z1588,(R u121 Z2516 121),Z3608⟩,⟨(R u78 Z796 78),Z1825,(R u101 Z2729 101),(R Z3943 u27 27)⟩⟩,⟨⟨⟨Z158,Z4091,Z158,Z158⟩,(R (R u86 Z1127 86) u94 94),(R u121 Z2102 121),(R u57 Z3013 57)⟩,⟨Z440,(R (R Z1340 u94 94) u122 122),Z2386,Z3359⟩,⟨(R u78 Z679 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3665⟩,⟨Z866,Z1869,(R u120 Z2791 120),Z3984⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4113,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u71 Z1172 71),(R (R Z2195 u44 44) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z497,Z1425,Z2430,Z3430⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),Z2642,Z3756⟩,⟨Z918,(R u101 Z1901 101),(R u120 Z2834 120),Z4021⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4133 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u120 (R u86 Z1221 86) 120),Z2276,(R (R Z3235 u64 64) u191 191)⟩,⟨Z547,Z1513,Z2474,Z3506⟩,⟨Z765,Z1750,(R u120 Z2674 120),(R Z3906 u27 27)⟩,⟨Z976,(R u101 Z1940 101),(R u120 Z2900 120),(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4079,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u86 Z1103 86),(R u120 Z2054 120),(R u121 Z2937 121)⟩,⟨(R u1 Z389 1),Z1296,(R Z2353 u14 14),Z3318⟩,⟨Z594,(R u93 Z1592 93),Z2541,Z3613⟩,⟨(R u78 Z800 78),(R (R Z1842 u44 44) u164 164),Z2753,Z3948⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4099,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u7 Z1135 7),Z2122,(R u121 Z3039 121)⟩,⟨Z454,Z1384,Z2394,Z3386⟩,⟨(R u78 Z685 78),Z1639,(R Z2593 u122 122),Z3689⟩,⟨Z879,(R u37 Z1879 37),(R u120 (R u86 Z2795 86) 120),Z3988⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4117,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1187,Z2218,(R (R Z3205 u122 122) u125 125)⟩,⟨Z520,Z1432,Z2437,Z3471⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1698 65) 101),Z2646,Z3813⟩,⟨(R (R Z942 u3 3) u27 27),(R u37 Z1907 37),Z2843,(R Z4025 u106 106)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4139 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1225,(R u101 Z2304 101),(R Z3259 u125 125)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1553,Z2482,Z3548⟩,⟨Z777,Z1765,(R u120 Z2680 120),Z3916⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u120 Z2908 120),(R Z4044 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u86 Z1109 86),Z2059,(R u121 Z2944 121)⟩,⟨(R u1 Z401 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2369,Z3323⟩,⟨Z598,Z1598,Z2553,Z3641⟩,⟨Z804,Z1849,(R (R Z2777 u22 22) u56 56),Z3952⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,(R u7 Z1148 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨(R Z461 u14 14),Z1389,Z2409,Z3413⟩,⟨(R u78 Z693 78),(R Z1653 u94 94),(R Z2616 u179 179),Z3696⟩,⟨(R Z887 u22 22),(R u37 (R Z1888 u5 5) 37),(R u86 Z2799 86),Z3992⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4121,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u86 Z1209 86),Z2222,(R (R Z3210 u94 94) u122 122)⟩,⟨Z526,(R Z1444 u124 124),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u71 Z742 71),Z1723,Z2651,Z3823⟩,⟨Z952,(R u37 Z1913 37),(R u120 Z2886 120),Z4029⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4145,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1235,(R u101 Z2317 101),(R u120 Z3292 120)⟩,⟨Z573,(R (R Z1579 u27 27) u29 29),Z2486,Z3559⟩,⟨(R Z782 u14 14),(R Z1791 u3 3),Z2689,Z3924⟩,⟨Z1005,(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4070 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1020,Z2029,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z365 71),Z4152,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 (R u93 Z1268 93) 121),Z2332,Z3300⟩,⟨Z583,Z1584,(R u57 Z2497 57),Z3602⟩,⟨Z791,Z1818,(R u37 Z2706 37),Z3938⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R (R u86 Z1123 86) u94 94),(R u57 Z2076 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u65 Z422 65),(R (R Z1337 u94 94) u122 122),Z2382,Z3351⟩,⟨(R u93 (R u78 Z631 78) 93),Z1614,(R (R Z2566 u58 58) u178 178),Z3651⟩,⟨(R u1 Z825 1),Z1866,(R u86 Z2786 86),Z3959⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4108,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1167 71),(R (R Z2191 u44 44) u171 171),Z3166⟩,⟨(R u78 Z478 78),Z1421,Z2418,Z3424⟩,⟨(R (R u78 Z703 78) u94 94),(R Z1658 u94 94),Z2637,Z3752⟩,⟨(R u86 Z908 86),(R u101 Z1895 101),(R Z2829 u56 56),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4130,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 Z1217 120),(R (R Z2270 u106 106) u124 124),(R (R Z3232 u64 64) u191 191)⟩,⟨Z540,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2465,Z3501⟩,⟨(R u71 Z751 71),Z1732,(R u60 Z2662 60),Z3896⟩,⟨Z970,(R u101 Z1937 101),(R u120 Z2894 120),(R Z4037 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 (R u86 Z1051 86) 93),(R u120 Z2049 120),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z370 71),Z4160,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 (R u93 Z1280 93) 121),Z2343,(R u120 Z3310 120)⟩,⟨Z591,Z1589,(R u121 Z2519 121),Z3609⟩,⟨(R u78 Z797 78),Z1831,(R u101 Z2736 101),Z3945⟩⟩,⟨⟨⟨Z159,Z4092,Z159,Z159⟩,(R (R u86 Z1128 86) u94 94),(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨Z443,Z1372,Z2388,Z3382⟩,⟨(R u78 Z680 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3666⟩,⟨Z868,Z1870,(R u120 (R u86 Z2792 86) 120),Z3985⟩⟩,⟨⟨⟨(R u86 (R u78 Z293 78) 86),(R Z4114 u106 106),(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,(R u71 Z1174 71),Z2198,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z500,Z1426,Z2432,Z3443⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1677 1) 37),Z2643,Z3757⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),(R u120 Z2837 120),Z4022⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4134 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u86 Z1222 86),(R u37 Z2278 37),(R (R Z3236 u64 64) u191 191)⟩,⟨Z548,(R (R (R Z1521 u14 14) u22 22) u29 29),Z2475,Z3524⟩,⟨Z768,(R (R Z1760 u66 66) u106 106),Z2676,Z3910⟩,⟨Z982,Z1957,(R u120 Z2903 120),(R (R Z4041 u27 27) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4080,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u86 Z1105 86),Z2055,(R u121 Z2938 121)⟩,⟨(R u1 Z392 1),Z1305,Z2358,Z3319⟩,⟨Z595,(R u93 Z1594 93),Z2547,Z3632⟩,⟨Z801,(R (R Z1843 u44 44) u164 164),Z2758,Z3949⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4100,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u7 Z1137 7),Z2124,(R u121 Z3040 121)⟩,⟨Z455,Z1385,Z2401,Z3388⟩,⟨(R u78 Z687 78),Z1641,Z2594,Z3690⟩,⟨Z880,(R u37 Z1880 37),Z2796,Z3989⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4118,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1199,Z2219,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z522,Z1434,Z2439,Z3472⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1703 65) 101),Z2647,Z3816⟩,⟨(R (R Z943 u3 3) u27 27),(R u37 Z1908 37),Z2845,Z4026⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4140,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u120 Z1226 120),(R u101 Z2307 101),(R Z3260 u125 125)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1562,Z2483,Z3550⟩,⟨Z778,Z1773,Z2683,Z3919⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u120 Z2909 120),(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4084,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u86 Z1112 86),Z2064,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R Z410 u137 137),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2370 78),Z3324⟩,⟨Z599,Z1604,Z2560,Z3644⟩,⟨Z809,Z1852,(R u120 Z2780 120),Z3953⟩⟩,⟨⟨⟨Z186,Z4104,Z186,Z186⟩,(R u7 Z1149 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R Z462 u14 14),Z1390,Z2411,Z3415⟩,⟨(R u78 Z696 78),(R Z1654 u94 94),(R Z2618 u179 179),Z3703⟩,⟨(R Z889 u22 22),(R u101 Z1889 101),Z2806,Z3993⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4122,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u86 Z1210 86),Z2254,Z3211⟩,⟨Z529,(R Z1445 u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3489⟩,⟨(R u71 Z745 71),Z1726,(R u60 Z2655 60),Z3824⟩,⟨Z961,(R u101 Z1932 101),(R u120 Z2887 120),Z4032⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4146,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1244 57),(R u101 Z2320 101),Z3293⟩,⟨Z575,(R u93 Z1580 93),Z2487,Z3560⟩,⟨(R u78 Z785 78),Z1799,(R u120 Z2692 120),Z3926⟩,⟨Z1011,(R u101 (R u71 Z1999 71) 101),(R u57 Z2920 57),Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4071,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1021,(R Z2034 u56 56),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z366 71),Z4153,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1271 121),Z2335,(R u120 Z3304 120)⟩,⟨Z586,Z1585,(R u57 Z2499 57),Z3603⟩,⟨Z794,Z1819,(R u37 Z2710 37),Z3940⟩⟩,⟨⟨⟨Z155,Z4089,Z155,Z155⟩,(R (R u86 Z1124 86) u94 94),(R u57 Z2080 57),(R u57 Z3010 57)⟩,⟨(R u65 Z424 65),(R Z1338 u122 122),Z2383,Z3352⟩,⟨(R u93 (R u78 Z635 78) 93),Z1620,(R (R Z2567 u58 58) u178 178),Z3661⟩,⟨(R Z833 u145 145),Z1867,(R u86 Z2788 86),Z3981⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4109,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u71 Z1169 71),(R (R Z2193 u44 44) u171 171),Z3167⟩,⟨(R (R Z490 u66 66) u106 106),Z1422,Z2420,Z3425⟩,⟨(R (R u78 Z704 78) u94 94),Z1659,Z2639,Z3753⟩,⟨(R (R Z914 u66 66) u81 81),(R u101 Z1898 101),(R Z2830 u56 56),Z4019⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4131,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u86 Z1219 86),(R (R Z2273 u106 106) u124 124),(R (R Z3233 u64 64) u191 191)⟩,⟨Z541,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2469,Z3503⟩,⟨Z758,Z1734,Z2663,Z3900⟩,⟨Z971,(R u101 Z1938 101),(R u120 Z2896 120),(R Z4038 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4077,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 (R u86 Z1058 86) 93),(R u120 Z2051 120),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,Z1288,Z2346,(R Z3313 u124 124)⟩,⟨Z592,(R u93 Z1590 93),(R u121 Z2525 121),Z3610⟩,⟨(R u78 Z798 78),Z1837,(R u101 Z2742 101),Z3946⟩⟩,⟨⟨⟨Z160,Z4093,Z160,Z160⟩,Z1129,(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨Z444,Z1373,Z2389,Z3384⟩,⟨(R u78 Z682 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3668⟩,⟨Z873,(R u37 Z1873 37),(R u120 Z2793 120),Z3986⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4115 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1175 71),Z2214,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z514 u3 3) u27 27),Z1428,Z2434,Z3469⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),Z2644,Z3810⟩,⟨Z924,Z1905,(R u120 Z2839 120),Z4023⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4135 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u120 (R u86 Z1223 86) 120),(R u37 Z2281 37),Z3247⟩,⟨Z551,(R (R (R Z1524 u14 14) u22 22) u29 29),Z2477,Z3545⟩,⟨Z775,(R (R Z1762 u66 66) u106 106),Z2677,Z3913⟩,⟨Z989,Z1958,(R u120 Z2906 120),(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4081,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u86 Z1106 86),(R u120 Z2056 120),(R u121 Z2942 121)⟩,⟨(R u1 Z395 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3321⟩,⟨Z596,(R u93 Z1595 93),Z2548,Z3633⟩,⟨Z802,(R (R Z1844 u44 44) u164 164),Z2770,Z3950⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4101,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u7 Z1139 7),Z2126,(R u121 Z3041 121)⟩,⟨Z456,Z1387,Z2404,Z3390⟩,⟨(R u78 Z689 78),Z1650,Z2613,Z3691⟩,⟨Z884,(R u37 Z1883 37),(R u86 Z2797 86),(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4119,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1205 u22 22) u56 56),Z2220,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z523,Z1437,Z2444,Z3473⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1704 65) 101),(R u60 Z2649 60),Z3820⟩,⟨Z948,(R u37 Z1910 37),Z2850,Z4027⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4141,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u120 Z1227 120),(R u101 Z2311 101),(R Z3261 u125 125)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1563,Z2484,Z3555⟩,⟨(R Z779 u14 14),(R Z1787 u3 3),(R u120 Z2685 120),Z3920⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u120 Z2910 120),(R Z4048 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4085 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u86 Z1114 86),(R u57 Z2067 57),Z2999⟩,⟨(R u65 Z415 65),Z1317,(R u78 Z2371 78),Z3325⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z1606,(R (R Z2562 u58 58) u178 178),Z3645⟩,⟨(R u1 Z814 1),Z1861,(R u120 Z2781 120),Z3954⟩⟩,⟨⟨⟨Z187,(R Z4105 u106 106),Z187,Z187⟩,(R u71 Z1161 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R u78 Z467 78),Z1391,Z2412,Z3417⟩,⟨(R (R u78 Z699 78) u94 94),(R Z1655 u94 94),(R Z2619 u179 179),Z3742⟩,⟨(R u86 Z901 86),(R u101 Z1890 101),Z2817,Z3994⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4123,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u120 (R u86 Z1212 86) 120),Z2256,Z3225⟩,⟨Z531,(R Z1446 u124 124),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3491⟩,⟨(R u71 Z746 71),Z1727,(R u60 Z2656 60),Z3854⟩,⟨(R Z964 u81 81),(R u101 Z1933 101),(R u120 Z2888 120),Z4033⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4147,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1245 57),(R Z2325 u125 125),Z3294⟩,⟨Z579,(R u93 Z1581 93),Z2488,Z3598⟩,⟨(R u78 Z787 78),Z1813,(R Z2697 u124 124),Z3928⟩,⟨Z1017,(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4072,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1022,(R Z2035 u56 56),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z368 71),Z4156,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 (R u93 Z1274 93) 121),Z2340,(R u120 Z3305 120)⟩,⟨Z587,Z1586,(R u57 Z2503 57),Z3604⟩,⟨(R u78 Z795 78),Z1822,(R u37 Z2712 37),Z3942⟩⟩,⟨⟨⟨Z157,Z4090,Z157,Z157⟩,(R (R u86 Z1126 86) u94 94),Z2086,(R u57 Z3011 57)⟩,⟨Z436,(R (R Z1339 u94 94) u122 122),Z2385,Z3353⟩,⟨(R u93 Z644 93),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2586,Z3663⟩,⟨Z864,Z1868,(R u120 Z2790 120),(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R u86 (R u78 Z287 78) 86),Z4112,(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,(R u71 Z1171 71),(R (R Z2194 u44 44) u171 171),Z3178⟩,⟨Z493,Z1423,Z2427,Z3427⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1666 1) 37),Z2641,Z3754⟩,⟨Z917,(R u101 Z1899 101),(R u120 Z2833 120),Z4020⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4132 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u86 Z1220 86),(R (R Z2275 u106 106) u124 124),(R (R Z3234 u64 64) u191 191)⟩,⟨Z546,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2473,Z3505⟩,⟨Z764,Z1735,(R u60 Z2667 60),Z3904⟩,⟨Z973,(R u101 Z1939 101),(R u120 Z2898 120),(R Z4039 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4078,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u93 Z1064 93),(R u120 Z2053 120),(R u121 Z2936 121)⟩,⟨⟨Z387,Z4167,Z387,Z387⟩,Z1293,(R Z2351 u14 14),Z3317⟩,⟨Z593,(R u93 Z1591 93),(R Z2537 u81 81),Z3612⟩,⟨(R u78 Z799 78),(R (R Z1839 u44 44) u164 164),(R Z2748 u125 125),Z3947⟩⟩,⟨⟨⟨Z161,Z4094,Z161,Z161⟩,(R u7 Z1132 7),(R Z2112 u106 106),(R u121 Z3038 121)⟩,⟨Z450,Z1374,Z2392,Z3385⟩,⟨(R u78 Z683 78),Z1637,(R Z2592 u122 122),Z3670⟩,⟨Z878,(R u37 Z1876 37),(R u120 (R u86 Z2794 86) 120),Z3987⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4116,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1182,Z2217,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z519 u3 3) u27 27),Z1431,Z2435,Z3470⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),Z2645,Z3811⟩,⟨(R (R Z938 u3 3) u27 27),(R u37 Z1906 37),(R u120 Z2841 120),Z4024⟩⟩,⟨⟨⟨Z334,(R Z4138 u106 106),Z334,Z334⟩,(R u120 (R u86 Z1224 86) 120),(R Z2299 u173 173),(R Z3258 u125 125)⟩,⟨Z557,(R (R (R Z1525 u14 14) u22 22) u29 29),Z2480,Z3547⟩,⟨Z776,(R (R Z1763 u66 66) u106 106),(R u120 Z2679 120),Z3914⟩,⟨(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R u120 Z2907 120),(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u86 Z1108 86),(R u120 Z2057 120),(R u121 Z2943 121)⟩,⟨(R u1 Z396 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3322⟩,⟨Z597,Z1597,Z2551,Z3635⟩,⟨Z803,Z1846,(R (R Z2776 u22 22) u56 56),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,(R u7 Z1146 7),Z2135,(R u57 Z3106 57)⟩,⟨Z460,Z1388,Z2408,Z3412⟩,⟨(R u78 Z691 78),Z1651,(R Z2615 u179 179),Z3694⟩,⟨(R Z885 u22 22),(R u37 Z1885 37),(R u86 Z2798 86),Z3991⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4120,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1206 u22 22) u56 56),Z2221,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z525,(R Z1443 u124 124),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3475⟩,⟨(R u71 Z740 71),Z1712,Z2650,Z3821⟩,⟨Z950,(R u37 Z1911 37),Z2858,Z4028⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4142,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u120 Z1228 120),(R u101 Z2313 101),(R Z3263 u125 125)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1574 u27 27) u29 29),Z2485,Z3557⟩,⟨(R Z780 u14 14),(R Z1788 u3 3),(R u120 Z2686 120),(R Z3922 u106 106)⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u120 Z2911 120),(R Z4049 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4086 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u86 Z1115 86),(R u57 Z2070 57),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u65 Z418 65),Z1328,(R u78 Z2375 78),Z3327⟩,⟨(R u78 Z626 78),Z1608,(R (R Z2563 u58 58) u178 178),Z3647⟩,⟨(R u1 Z819 1),Z1864,(R u120 (R u86 Z2783 86) 120),Z3955⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4106,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u71 Z1163 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z469,Z1392,Z2414,Z3420⟩,⟨(R (R u78 Z701 78) u94 94),(R Z1656 u94 94),(R Z2620 u179 179),Z3745⟩,⟨(R u86 Z903 86),(R u101 Z1891 101),Z2821,Z3997⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4128,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1213,Z2258,Z3227⟩,⟨Z535,(R u93 Z1487 93),Z2462,Z3495⟩,⟨(R u71 Z748 71),Z1728,Z2657,Z3866⟩,⟨(R Z966 u81 81),(R u101 Z1934 101),(R u120 Z2889 120),(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4148,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1256 u27 27) u29 29),Z2329,(R u120 Z3298 120)⟩,⟨Z580,(R u93 Z1582 93),(R u57 Z2490 57),Z3599⟩,⟨(R u78 Z788 78),Z1814,Z2700,Z3930⟩,⟨Z1018,Z2011,(R u57 Z2922 57),Z4068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
