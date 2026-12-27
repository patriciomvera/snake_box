import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2425602 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 117661971955796) (lf 286725) (lf 286725)) (lf 6912548903) (lf 51132995510293) (lf 16577781975)) (node (lf 918828891648401540) (lf 62125695688745) (lf 69825498701915) (lf 3244315)) (node (lf 117108525670547) (lf 1859779) (lf 130307497435301) (lf 3342703)) (node (lf 6241361933) (lf 1794243) (lf 130307497500845) (lf 131952670539816))) (node (node (node (lf 2483200005) (lf 16913268832) (lf 2483200005) (lf 2483200005)) (lf 26391030824968) (lf 47834326425623) (lf 69827176415294)) (node (lf 927837191354318982) (lf 16174686377) (lf 140202699612319) (lf 3195197)) (node (lf 5838725143) (lf 125908377215173) (lf 9076870068535266394278) (lf 15033491552)) (node (lf 10671579287) (lf 15906480269) (lf 110620845065368920025317422) (lf 13422362691))) (node (node (lf 1630343) (lf 129204227498147) (lf 119311441764505) (lf 17249050865)) (node (lf 936845489248239752) (lf 12752142490) (lf 53332488618016) (lf 3227975)) (node (lf 17593863929864) (lf 7896134315035445444742) (lf 1080992019110232232) (lf 123155503644696)) (node (lf 2617548835) (lf 62127843385361) (lf 508967238280806448) (lf 16107044931))) (node (node (lf 110511187370117) (lf 3288719399) (lf 4501428942933745877018) (lf 3211529)) (node (lf 46730922074131) (lf 17248542897) (lf 15772475619) (lf 3342685)) (node (lf 120407194837147) (lf 128107668906121) (lf 1639371844329750604) (lf 125354795368476)) (node (lf 6778331173) (lf 1728595) (lf 2023669) (lf 14227767375)))) (node (node (node (node (lf 1335429) (lf 131955623329876) (lf 1335429) (lf 1335429)) (lf 10847144907794660253730) (lf 414377900465750036) (lf 1702429936633856090)) (node (lf 647199) (lf 97318524526761) (lf 69825364451415) (lf 3277089)) (node (lf 117108525670533) (lf 55531042054213) (lf 9003056068993060733092) (lf 3277179)) (node (lf 86321998758028) (lf 1679437) (lf 8855504637150434525356) (lf 1597612))) (node (node (node (lf 11074084997) (lf 16913301604) (lf 11074084997) (lf 11074084997)) (lf 128104984289417) (lf 47834259308566) (lf 1153061708850118878)) (node (lf 2214731785) (lf 1466515) (lf 9371954918370892693662) (lf 3326269)) (node (lf 118208171548823) (lf 117111747289221) (lf 9076870067985174806694) (lf 2064519)) (node (lf 14966579351) (lf 778319) (lf 132507192058031) (lf 1597519))) (node (node (lf 40133852209157) (lf 97318390292621) (lf 123709622493385) (lf 3162371)) (node (lf 1812127763) (lf 1564735) (lf 140752589668568) (lf 3244363)) (node (lf 119309428007049) (lf 44535120453701) (lf 7315742819) (lf 16912678936)) (node (lf 11208532131) (lf 123709085556937) (lf 141303419363537) (lf 17046683715))) (node (node (lf 110512261177481) (lf 4228243495) (lf 122060489244826) (lf 3211535)) (node (lf 15944596496389) (lf 17181425848) (lf 1876069) (lf 3277151)) (node (lf 10671579283) (lf 8560262142083443769480) (lf 132507057873069) (lf 139648446742556)) (node (lf 95119098552483) (lf 6107619411) (lf 2023651) (lf 15033172047)))) (node (node (node (node (lf 1335443) (lf 125358687682646) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 1098997070630109380) (lf 17181941996)) (node (lf 1302673) (lf 16174686383) (lf 123710025195735) (lf 3309863)) (node (lf 954848893111279748) (lf 46734412128261) (lf 61029808365639) (lf 1409159)) (node (lf 2214846487) (lf 6241755205) (lf 69826572574827) (lf 14228488276))) (node (node (node (lf 13221601413) (lf 139653412798566) (lf 13221601413) (lf 13221601413)) (lf 8560118005452542083208) (lf 9076798002144061571270) (lf 1148553160883421374)) (node (lf 5436088337) (lf 507942) (lf 53332690051105) (lf 3326271)) (node (lf 18143619768341) (lf 8412634141899923931268) (lf 132506789404873) (lf 11543969816)) (node (lf 53328528793625) (lf 1827023) (lf 8855513644349823500462) (lf 14362001475))) (node (node (lf 40134926016521) (lf 130304007577741) (lf 1008925627905638600) (lf 3227907)) (node (lf 10403094675) (lf 1564847) (lf 6913040483) (lf 3178833)) (node (lf 7969822186296669536392) (lf 43985364631620) (lf 16040960235) (lf 10469531676)) (node (lf 15235080355) (lf 132506252353737) (lf 8892402629997261095088) (lf 116561655005256))) (node (node (lf 95117487743109) (lf 12819243183) (lf 53332555767885) (lf 3326223)) (node (lf 46730922074117) (lf 1597507) (lf 59380406698052) (lf 3178861)) (node (lf 1286173) (lf 876635) (lf 139104396091621) (lf 109962437656616)) (node (lf 125905692598437) (lf 14698586323) (lf 1859763) (lf 15435874383)))) (node (node (node (node (lf 1089541) (lf 139652339056726) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 1098995421161226388) (lf 69827243532351)) (node (lf 1433735) (lf 11879686289) (lf 123710025162911) (lf 3260715)) (node (lf 2080579607) (lf 97926681115943859833552900) (lf 56631426072614) (lf 1105999)) (node (lf 4228112407) (lf 15906513101) (lf 69826572574767) (lf 15436447846))) (node (node (lf 7231862348606289805445) (lf 163830319898658) (lf 9076798002144061472918) (lf 141304358904033)) (node (lf 14026940557) (lf 12416516248) (lf 436900847076114464) (lf 3227973)) (node (lf 144128933447761928) (lf 12027664488512367419458) (lf 132506789388457) (lf 10201194520)) (node (lf 53328528744465) (lf 62128917192781) (lf 62129856946225) (lf 15301640259))) (node (node (lf 9740205152083120300036) (lf 1062946280693907596) (lf 1008925627771322520) (lf 3293443)) (node (lf 12013756563) (lf 17114325151) (lf 6913024035) (lf 3178845)) (node (lf 1270031589472165906) (lf 110514274869385) (lf 1071986469458690218) (lf 13892812828)) (node (lf 2751766563) (lf 8855446076609906966728) (lf 1007715) (lf 126457259802696))) (node (node (lf 95118293049477) (lf 12819226791) (lf 12839366271999406604316) (lf 3227927)) (node (lf 5704425477) (lf 811075) (lf 130307497681093) (lf 3211631)) (node (lf 6241361947) (lf 1794253) (lf 139104396091565) (lf 117659019165736)) (node (lf 1026913085091496068) (lf 14698569875) (lf 16980549845) (lf 2064463))))) (node (node (node (node (node (lf 1161964990027153412) (lf 123159530176596) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 3154436131) (lf 50583239802948) (lf 139654554501334)) (node (lf 253969) (lf 62125695639569) (lf 69825498701911) (lf 3277083)) (node (lf 86321931657349) (lf 1613893) (lf 9003074085041039229124) (lf 3252619)) (node (lf 3394345040695296950284) (lf 1925315) (lf 139104127393965) (lf 16912810024))) (node (node (node (lf 4630683653) (lf 139653010145376) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 52232641372183) (lf 69826371108926)) (node (lf 1187857) (lf 132503030800529) (lf 140202699579551) (lf 3244349)) (node (lf 10256777031044749778962) (lf 117111478853765) (lf 8781695141208057757862) (lf 15301927012)) (node (lf 12819095707) (lf 1695823) (lf 110621361574202983892762670) (lf 13423370312))) (node (node (lf 1122313) (lf 15772000427) (lf 123709622509769) (lf 17249050849)) (node (lf 1204243) (lf 12752076954) (lf 141302345490649) (lf 3342663)) (node (lf 101715094462613) (lf 8486430125394151096454) (lf 1080992018976014504) (lf 125354526933016)) (node (lf 6644080675) (lf 62128917192721) (lf 62129789599792) (lf 16107724912))) (node (node (lf 110512261111941) (lf 4228259887) (lf 14967070931) (lf 3227913)) (node (lf 1946329107) (lf 17248493745) (lf 15504007331) (lf 3162463)) (node (lf 10537361555) (lf 8560262142083443769540) (lf 1639370194860933196) (lf 126454307012636)) (node (lf 55528088969221) (lf 5839167571) (lf 2007267) (lf 14228774996)))) (node (node (node (node (lf 1597573) (lf 16913170516) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 50583239688212) (lf 140754468897004)) (node (lf 647215) (lf 11879702701) (lf 69825364451359) (lf 3178789)) (node (lf 954848893111279762) (lf 46734143692805) (lf 9003074083391570215076) (lf 10201653272)) (node (lf 10537304204) (lf 5436448837) (lf 9298240007367613317292) (lf 13423181896))) (node (node (node (lf 13221568645) (lf 139653278580836) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 51682885550102) (lf 1153061708850118846)) (node (lf 3288473609) (lf 303125) (lf 9371950412022486253726) (lf 3211583)) (node (lf 711652314142883974) (lf 125907840311429) (lf 132506789404901) (lf 17046757502)) (node (lf 14966841503) (lf 909391) (lf 140203773485287) (lf 1695939))) (node (node (lf 40134925950981) (lf 130304007577771) (lf 123709622493337) (lf 3187075)) (node (lf 5570224147) (lf 8523341871) (lf 140752589668560) (lf 3260747)) (node (lf 828746454143238280) (lf 40136939708425) (lf 7449960547) (lf 139648178307096)) (node (lf 15235063971) (lf 132505178579145) (lf 132507191877809) (lf 17047249022))) (node (node (lf 110512261243017) (lf 7449468967) (lf 53332555817045) (lf 3244303)) (node (lf 1946361877) (lf 17181425840) (lf 59930162520133) (lf 3293535)) (node (lf 14698143899) (lf 647245) (lf 139104127639781) (lf 11544100904)) (node (lf 125905424130211) (lf 5839151123) (lf 2023635) (lf 15034081376)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 972894631594852500) (lf 16980541676)) (node (lf 1433745) (lf 11879686313) (lf 140202833862875) (lf 3326247)) (node (lf 1237015) (lf 55531042021381) (lf 61029808136231) (lf 1105987)) (node (lf 4228128799) (lf 7315497029) (lf 62129856929839) (lf 14362706006))) (node (node (node (lf 11074183301) (lf 16913399920) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123400) (lf 8191327264458147414166) (lf 141304359002353)) (node (lf 5436219409) (lf 507926) (lf 53332689952801) (lf 3350935)) (node (lf 13745439023113) (lf 8412670172895966150788) (lf 132506789404841) (lf 10201096216)) (node (lf 18143888220177) (lf 1958095) (lf 9372026984762365821102) (lf 14362894422))) (node (node (lf 40134926082057) (lf 792728653582860428) (lf 1008925627905638552) (lf 3252619)) (node (lf 12013707411) (lf 1564831) (lf 7181475939) (lf 3342673)) (node (lf 972878684850667656) (lf 40136872591368) (lf 15906726115) (lf 13087506460)) (node (lf 15235113123) (lf 123709085524113) (lf 9445818464107209818288) (lf 117661166649416))) (node (node (lf 95118293082253) (lf 11745452199) (lf 53332555767837) (lf 3178773)) (node (lf 5704458261) (lf 565315) (lf 59380406698020) (lf 3195245)) (node (lf 18143888236565) (lf 12175328519692063703106) (lf 132507057823949) (lf 11274936360)) (node (lf 125905424130181) (lf 14295916691) (lf 1728691) (lf 15436734566)))) (node (node (node (node (lf 1409359877) (lf 125359358771296) (lf 1409359877) (lf 1409359877)) (lf 26391030841380) (lf 1098997070629994644) (lf 69826438225983)) (node (lf 1433759) (lf 16174686381) (lf 140202833862815) (lf 3178801)) (node (lf 5838675991) (lf 117111747322053) (lf 60480052314150) (lf 1695879)) (node (lf 6375596055) (lf 14027432077) (lf 69826438324327) (lf 16107536496))) (node (node (lf 1122439) (lf 163834346455083) (lf 9076798001593970114710) (lf 17249067249)) (node (lf 11879456905) (lf 12819194011) (lf 53332622934048) (lf 3293509)) (node (lf 17593863946260) (lf 12027736546106405347394) (lf 128108474212521) (lf 13892780056)) (node (lf 10625473221738958618640) (lf 53331750395921) (lf 62129722499121) (lf 15302418532))) (node (node (lf 84122371432581) (lf 1062944631225090188) (lf 1794139) (lf 3326211)) (node (lf 7748434236364146507923) (lf 17114325151) (lf 15504023779) (lf 3195229)) (node (lf 1270064574955225115) (lf 128107132035271) (lf 1941613) (lf 116558702215196)) (node (lf 55528088969251) (lf 8265082710607389065360) (lf 1007699) (lf 131954818023496))) (node (node (lf 112710479093893) (lf 16040452263) (lf 12839352759550854397980) (lf 3277079)) (node (lf 83418980732527781374738436) (lf 1614019) (lf 134706081112293) (lf 3244399)) (node (lf 2214830101) (lf 1925325) (lf 132507057627309) (lf 123156577386536)) (node (lf 1368103) (lf 1744981) (lf 16443547861) (lf 2064591))))) (node (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (lf 6912532515) (lf 50583239802900) (lf 8523833451)) (node (lf 385041) (lf 1369121227842846736) (lf 53332690001951) (lf 3326235)) (node (lf 117108525703317) (lf 46734412161093) (lf 9003074085041039229092) (lf 3187075)) (node (lf 10537353364) (lf 1925339) (lf 9298240007368016167116) (lf 139649252048936))) (node (node (node (lf 4630814725) (lf 126459138850916) (lf 4630814725) (lf 4630814725)) (lf 128105521160359) (lf 51682885648454) (lf 572024230268092478)) (node (lf 1140957193) (lf 16174686353) (lf 8265145767599913156766) (lf 3277117)) (node (lf 87421443301523) (lf 125907571875973) (lf 9076843046387410583718) (lf 15436144742)) (node (lf 14966579355) (lf 663631) (lf 132507192090855) (lf 647235))) (node (node (lf 22541129293829) (lf 15771984035) (lf 123709622509721) (lf 17248952545)) (node (lf 1543675923) (lf 11946770586) (lf 1153045214564909264) (lf 3162443)) (node (lf 119307280490633) (lf 8486466157489704943750) (lf 1925227) (lf 126454038577176)) (node (lf 6644097059) (lf 101553310987325458780586000) (lf 62129655382064) (lf 2064451))) (node (node (lf 92919001391241) (lf 7449485359) (lf 14967070875) (lf 3326217)) (node (lf 46731190509587) (lf 12752191664) (lf 15772442787) (lf 3211615)) (node (lf 120407060603027) (lf 8560226109437932765320) (lf 132507057873125) (lf 131951865233436)) (node (lf 6778298373) (lf 6107603027) (lf 2007251) (lf 14362001487)))) (node (node (node (node (lf 1204359) (lf 139652204838996) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 134704738771141) (lf 140754468897004)) (node (lf 1216014783430770704) (lf 11879702697) (lf 105784551419033653416149022) (lf 3211559)) (node (lf 954846693886673028) (lf 55530236715013) (lf 9003074085041038983332) (lf 10470088732)) (node (lf 1302559) (lf 6241787981) (lf 1957999) (lf 1409103))) (node (node (node (lf 10000375941) (lf 131956831289446) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123428) (lf 135804653084887) (lf 1153061708849987774)) (node (lf 5435957257) (lf 294932) (lf 1843297) (lf 3244351)) (node (lf 963857191810515078) (lf 125908377182341) (lf 128108608659657) (lf 85772107743256)) (node (lf 18144022470681) (lf 1712335) (lf 140203773485231) (lf 14227767363))) (node (node (lf 22541666230281) (lf 130303739125901) (lf 119311307448473) (lf 3195139)) (node (lf 369309464572100627) (lf 8523341855) (lf 140752589619408) (lf 3293515)) (node (lf 972861642219094152) (lf 44535120453641) (lf 7449960491) (lf 92369446043676)) (node (lf 11476983971) (lf 132506252353741) (lf 132507057856689) (lf 13422420040))) (node (node (lf 7379382255801213173892) (lf 7449600047) (lf 53332555816989) (lf 3260687)) (node (lf 46731190542357) (lf 140750240546992) (lf 55531981545509) (lf 3318163)) (node (lf 14698111123) (lf 876621) (lf 130307900350637) (lf 11274838056)) (node (lf 125905692565667) (lf 102157552558725185994768402) (lf 2023603) (lf 15301640271)))) (node (node (node (node (lf 1597603) (lf 131955757547606) (lf 1597603) (lf 1597603)) (lf 26940786663461) (lf 1098997070630109332) (lf 2089087)) (node (lf 1695889) (lf 97318390276241) (lf 123710025195679) (lf 3195179)) (node (lf 17044108140563) (lf 97926090784102505085681668) (lf 60480052543558) (lf 1597575)) (node (lf 6375612447) (lf 7315628109) (lf 69826572574823) (lf 15033794656))) (node (node (node (lf 13221666949) (lf 139654083887216) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034107016) (lf 9076798002144061571222) (lf 141304359002337)) (node (lf 2951695242168969035784) (lf 311318) (lf 53332555735073) (lf 3178821)) (node (lf 18143619768329) (lf 1630279) (lf 128108608430249) (lf 13087473688)) (node (lf 53328528777241) (lf 1712209) (lf 1974385) (lf 15033172035))) (node (node (lf 9740061028098951421956) (lf 1062946280693907620) (lf 977398781112287384) (lf 3260675)) (node (lf 10403111059) (lf 2089151) (lf 6778806307) (lf 3277139)) (node (lf 972878684850651272) (lf 43985364631560) (lf 15906726059) (lf 109961632350236)) (node (lf 8338730055520019054755) (lf 132505178546321) (lf 9445818464106941382832) (lf 123158724870216))) (node (node (lf 112710479126669) (lf 12819226795) (lf 53332555702301) (lf 3277077)) (node (lf 1946329093) (lf 581699) (lf 55531914428452) (lf 3309933)) (node (lf 51129505521691) (lf 1695949) (lf 132507057823917) (lf 13892911144)) (node (lf 125905692565637) (lf 14698602707) (lf 1108019663920054450) (lf 16107044943)))) (node (node (node (node (lf 2483101701) (lf 126458870415456) (lf 2483101701) (lf 2483101701)) (lf 22542538801160) (lf 1761367) (lf 69827176546398)) (node (lf 1695903) (lf 132503030833297) (lf 140202699612375) (lf 3326257)) (node (lf 2080563219) (lf 125907840344261) (lf 135805726957799) (lf 14228185172)) (node (lf 6375858207) (lf 15906480325) (lf 69826438324271) (lf 2064556))) (node (node (lf 1237127) (lf 11745468587) (lf 123709622509781) (lf 17249067233)) (node (lf 14026940553) (lf 12013887643) (lf 436900847076114464) (lf 3342661)) (node (lf 13745371906056) (lf 12027736550504854511682) (lf 132506789159081) (lf 116558433779736)) (node (lf 10625756950164884652048) (lf 62128917192777) (lf 62129789829200) (lf 15435874371))) (node (node (lf 92918464454789) (lf 1062946280693858444) (lf 6376104027) (lf 3350935)) (node (lf 1220629) (lf 12819308721) (lf 15772459235) (lf 3244381)) (node (lf 1270064574955216914) (lf 128107668906183) (lf 62129722712165) (lf 117658213859356)) (node (lf 6778298403) (lf 8855378520966094717072) (lf 811091) (lf 16913072200))) (node (node (lf 112711552966797) (lf 16040583343) (lf 1826911) (lf 3162395)) (node (lf 86321931657363) (lf 1630403) (lf 130307766132933) (lf 3285391)) (node (lf 6241394717) (lf 1794255) (lf 139104127590605) (lf 125355600674856)) (node (lf 2751782947) (lf 51132995625029) (lf 17114783975) (lf 17046683727))))) (node (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 6912598055) (lf 46734747664404) (lf 8523833435)) (node (lf 647185) (lf 1369155862660497424) (lf 69825498701855) (lf 3178785)) (node (lf 117108257235077) (lf 55530505183301) (lf 8707908163813707907236) (lf 3219847)) (node (lf 10537353356) (lf 1053962173398220994) (lf 9298240007368016167084) (lf 1409091))) (node (node (node (lf 10000343173) (lf 131956697071716) (lf 10000343173) (lf 10000343173)) (lf 97318121808009) (lf 51682885648406) (lf 141304358887647)) (node (lf 5435957261) (lf 1466531) (lf 9371954918371161129118) (lf 3309885)) (node (lf 118207768879251) (lf 125908377247941) (lf 9076870068535266164902) (lf 16107233392)) (node (lf 12819095703) (lf 647239) (lf 140203907735783) (lf 1695811))) (node (node (lf 22541666164741) (lf 1053937981860438178) (lf 119311441666201) (lf 1157564759124345056)) (node (lf 1812111379) (lf 2588700) (lf 123709958062288) (lf 3195211)) (node (lf 119309428007061) (lf 1646665) (lf 7449976939) (lf 131951596797976)) (node (lf 441375855776923683) (lf 101553901283135817486237712) (lf 132507192107185) (lf 2064579))) (node (node (lf 110511187435657) (lf 4228243499) (lf 14698569883) (lf 3162383)) (node (lf 5704425491) (lf 140750240546992) (lf 8634112179769926238370) (lf 3244383)) (node (lf 14698127515) (lf 8560262138234951729288) (lf 139104396091627) (lf 16912711708)) (node (lf 10773348921001831055364) (lf 5704933395) (lf 2007219) (lf 14362992726)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 783718705347707014) (lf 119311307415701) (lf 17181942004)) (node (lf 1187975) (lf 132503030849705) (lf 105785658223678075989245982) (lf 3227943)) (node (lf 954848892909928580) (lf 55531042086981) (lf 1892455) (lf 11275395112)) (node (lf 2214846491) (lf 7315529805) (lf 62129856929895) (lf 1695916))) (node (node (node (lf 11074117765) (lf 16913317990) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 122609976533143) (lf 1153061708313116862)) (node (lf 3288604689) (lf 4228177943) (lf 53332690051153) (lf 3277119)) (node (lf 1253401) (lf 7822338331541218279556) (lf 128108608659625) (lf 92369177608216)) (node (lf 53328528793629) (lf 1695943) (lf 140203773452463) (lf 14228676692))) (node (node (lf 40133852274697) (lf 97318390243469) (lf 123709622395033) (lf 3219847)) (node (lf 10134659219) (lf 1432213954964602910) (lf 1859683) (lf 3342667)) (node (lf 972878684850667668) (lf 44535120437257) (lf 4501501009324950700074) (lf 11544002588)) (node (lf 12013854883) (lf 123709085556881) (lf 9445818464107210014896) (lf 13893173320))) (node (node (lf 86321394720901) (lf 11879702695) (lf 51133398294557) (lf 3293455)) (node (lf 1677893637) (lf 17181376688) (lf 59930162274341) (lf 3342687)) (node (lf 981871590655615122) (lf 745551) (lf 139104127639725) (lf 13087604776)) (node (lf 95119098552453) (lf 14430150867) (lf 1859795) (lf 15302516836)))) (node (node (node (node (lf 873787397950718084) (lf 16913186902) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 9002984002601856041108) (lf 69827243663423)) (node (lf 1302663) (lf 132503030833321) (lf 140202833862871) (lf 3244331)) (node (lf 1677910035) (lf 97926681079912863791333380) (lf 60480052543526) (lf 13422878792)) (node (lf 2080595991) (lf 14027432133) (lf 62129856897071) (lf 15302230116))) (node (node (node (lf 13221798021) (lf 17047715966) (lf 13221798021) (lf 13221798021)) (lf 1400875) (lf 9076770979996205891734) (lf 17249067261)) (node (lf 9731940489) (lf 12416524441) (lf 53332622934096) (lf 3195205)) (node (lf 18143619751945) (lf 56630687899719) (lf 132506789388489) (lf 109961363914776)) (node (lf 53328528777233) (lf 53331750395977) (lf 62129856946257) (lf 15033983072))) (node (node (lf 9740205143287027277828) (lf 8707655931444491223180) (lf 1008925627905540248) (lf 3285391)) (node (lf 12013723795) (lf 17114325167) (lf 7181492323) (lf 3342675)) (node (lf 1269787) (lf 43985364615176) (lf 16040943787) (lf 10469629980)) (node (lf 1351717) (lf 132506252353681) (lf 9445818463007429755056) (lf 125357748158536))) (node (node (lf 112711552868493) (lf 16040452267) (lf 51132995575837) (lf 3211543)) (node (lf 5704491029) (lf 680003) (lf 59380406452260) (lf 3342701)) (node (lf 1946378261) (lf 1679555) (lf 139104396091597) (lf 116559507521576)) (node (lf 774711505958748292) (lf 14430134419) (lf 16980549861) (lf 16107823216)))) (node (node (node (node (lf 4630585349) (lf 131956428636256) (lf 4630585349) (lf 4630585349)) (lf 26391030841352) (lf 52232641470535) (lf 69827176546366)) (node (lf 1695919) (lf 11879653521) (lf 122610245099679) (lf 3178813)) (node (lf 5838659603) (lf 112713432342661) (lf 9076870068535266394310) (lf 14362402902)) (node (lf 3468267126628559306774) (lf 13758931085) (lf 69826438291503) (lf 17047060606))) (node (node (lf 1368199) (lf 11611234467) (lf 119311441764553) (lf 141304224686305)) (node (lf 14027202705) (lf 12752142506) (lf 53332622835744) (lf 3211591)) (node (lf 17593863946248) (lf 127008023060679) (lf 1080992019110461640) (lf 117657945423896)) (node (lf 1335331) (lf 53331750363153) (lf 62129789829168) (lf 15436636262))) (node (node (lf 92919001325701) (lf 3288719403) (lf 8255168603) (lf 3178761)) (node (lf 1677893651) (lf 17248542905) (lf 15369789603) (lf 3277149)) (node (lf 10671595675) (lf 128107668906181) (lf 62129722662989) (lf 123155772080156)) (node (lf 2751766533) (lf 8855446076609906966672) (lf 8188084306) (lf 139651399532616))) (node (node (lf 918820095555379332) (lf 1450033) (lf 53332690034775) (lf 3195163)) (node (lf 117108257235091) (lf 1728707) (lf 134706081079493) (lf 3309935)) (node (lf 6241361941) (lf 1925327) (lf 139104127590573) (lf 126455112319016)) (node (lf 3154452519) (lf 46734814781461) (lf 17114783959) (lf 17047347326))))))
set_option maxRecDepth 524288 in
private def p2425602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7a1ecc3ad07b104b601e812c825700f4095485984e621622d8c3b30b61083e01f820e842300fc10844a78762129a198c2fb066116ce1d985b289cf0c0427344ab876212aa252c3b1094912a61d884a8868b0bf41a2434185fa0d021a1c2fd068525d613b897491a70ec4469486f807a21ba4f3c3b50b8527962ca89e389a2145a4f0c601067e147a4efc3e30236109a4a3c33f128d277615882b300ca07ec089822b121e052a336c66d011921160ff884493b7191445849d98c76261a4ebc3e70bbd275608d82b493a717a42f0850a8c9b193400149d18166211a4e7c05d045527362ca861e9397019445f49a1847626824e4c5bd0b8a16441418874938f243c0c549c581ba0ab2120c24104a9270e23e86308d170c241a84649828e13220f3c00303ce1924382868a9383058c16049bf822626f60fd82b4937708fc15f46c786e6168436387070df1247e06e82ab123e05524dcc06b02a926de12182be936b078441349b38206017c0a549b18aea14324d6c5510aaa26b431542918522261a4d7c1d1039e17d24d6c5ed057d26564ca82b2908b211404649ab8a1a268c2a049a98bc214a24d3c3ff08050a4616a82910c76237c0af82c3058217b415389750c551a1e343808c934b12dc1a484249347136c3008528934307f40e3499f811a06ec343c6670e0a1a1a4cec57503e214324cdc5fd0b5618aa4ccc63d130d10e610085950a3510ce21985eb0871265e300833f08712656089814e932703cc20249918226010c0a6498f83f6080447a8798931b0a0414186af859e1abc046466d8dfa19b24c5c1e10f2d0cce17d833293130b24175498785aa0baa466c03d0076233438549858a62169c2ea498383c2236a4c0c2b705dd25fe1f1840287ff17741ff84f48a0f07c426d850692fb069c050428d853e0a324bdc0650181088e11182e48a1b14342f1850692f30f8c2144977877a17124bac557048d25ce184891892e307a411f825292df08fc0ea496d87d211fc212496b80e6062a4b4c7050c92000a35cc7030d71259e13085be92cb046c09e496380d608ca4b0c1170279198e381866292bf17f427185f492bb1794307495b886e10e41fa84a692b30a4c17349578bf2255620c841307de115a367c6cf06e5254e0f0822092a3156c309494f8bd610424a6c3bf06a9252e2f78528883703cc0a044138826179420d494987c60c24203494780d60d9a4a2c4d709b221224a1c5db0809250608c81170ca524fe0f082ac927b0ef41ab493b88fa10ea49cc11b056524de19b8518926b0a6414580a0908f0a14423808c926706d426046698cd20232498c4d10a2924be09380da925b160c47f492b87c61012494c52b0a09249e0768914924b0ef426046c98d920dca491c4b10275248618484f6923f010c110491d81ee246e2398916923313d42ee8406922f0c242054915836a244e029814092230a4c12e490f81ba24360eb82ac921714bc282490980fa062a483c0f3080d241607982ac92070b24480c27f05c91b2e30883a10315195e1b986570d9523fe03e825c91fb014c09e48fb864a142247cc24304b523de1de835491eb136c300833f0a5a1492479c52f045923c6100821a91df080410e46af8cda1bf43574673800603ec32487050ce523b6193841091d70fc420c48e989b60c84296850891cf17ec0f9832d0a110a3e14780a0907317ec41c48e5820e105a471c06106460d9a470c30310f9237e152829101411b161ea80a08c97192c362837291bb1654241862291b7134427948d9868a14d41a048d78aa216cc13e8277057d23562a3854b09e1234e0d28465094d23461f18426919f0d4c0568350917f0a4c45f48cd889e053213cc2790465232e1908502919316542de48c78c6e1832462c33f0875230e36383729183125c2ff862c917f07a411548bd820a22ee2fc83ef0829226616888989173221c40548b78906188245ac5e10c1d22ce2f7841491630f4422784cc915f18dc17482db85ae0b6a456c233039208d2455c2c9058122a626d8502914f15fc28248a58b4e18aa451c2c10bce183a450c33f0c0210da44fc5fb0642142244ec01711370bec17e836691330b4c050428d851a028244bc2d50581225616a862c91270fc420a489186d20d9c1cb8332911f17e4307487f8bf617bc26f887f082d19fe383867e911b0a4c150879a911717dc2bf860c911307c429d822e910f11cc20546958e0e1a52442c2b7052608aa3d7c7af002d220e26884f491031c743f180a090ff03fc00b487d87c6101a34cc6fd0d3121ee15085ce90f306940b748778b2e163c43ac08d06e619a438386c690e70c0c20b487187de10da437c1a101aa04aa436c483097521ae0d1846890d3156c30648678402145a14ec575053a097405c85d690cb0fbc218486381fe0fcc20a4861808604fa42fc08d00b2199c382865e90bb057c160485b80e60972338c6c30cbb023432e867090b30734108485785360baa42ac303080d214e2ba850490a3156c308484f87f217d2329c003011a193438386688ca3000c3298650909b15c4305484b861e212600183730ca21c0c364465b8006197432d42db85b60282423c6670e0a1a6a1c1c383002d2116334864f8c9e19340fe8002908708041584841823610a241fc2070b2e145a41ec3b908ea130241dc46d08fe12ea41cc3210821) (q (ReplayFast.packedGroup 6 0x2b7e27885dd08052b762a585de90ef17142df83c3077221da56dc5e50a052b66040818a95af1f5419f880e95ab0a6442d4ad387ce101a568c191033612ea567c4ed0bbd2b3626984f095971b2426a865094a31b5c5498a5110e9078e18981e312312b261b986f4958f02bc0a0459d8b3a187a562c1b1023204fa561c5910c3d2b060298354957f02c42e24abd874a0ea425b4abb8266087255cc2f705e6100a55bc3a5075616f20edc4d503b52ad626d852d0a092ace1fa85f4956306e4557c04f0281231630088c4955b163c28a4aab94e62122554c2b113f20aca553c4df0a152a960da813a822b038408a813a9547157c2ae84ef0d9e196c1f380e1080d2a863fd80150016004c39a47a98fc61ea2426c5f71099282e54d8a0a953f01340d98140953b15e42c18a98953715c42be8a998fee00540058013002d282e41387ef0aee00540058a0a950315e45404a978f3615c43cb4a9584fe0baa549c2cd059619a20edc1db09e52a460d88a8f833204ea546c1b7098128962e28a25078619a2538ca7314e12a2e10d801d043d164e32686510cd2164c3644a8980a60872543c6370c86208a542c3a50756170a541c38d0716102a540c57f104d29fe17f83010be929f600186a694f70e941d484be94f30e4c2054a778c6e1ff253ac3b908e212da539c4050722101a538c6570dbe11e236cca590cce19b436c86e9091a0f8c43e8405072211e2537c6430c82207a536c38b098129ae0be840494d329642464a6785ee0bcc2034a2f8c0214b45174a6584fe086a531c7e90c7e1fd2530c6370c8220d252fc79f105629762bf8a5b8bee184a52cc3e508ba101252bc3e508d612042304a558cce19a435a864d07ce10142038391062d1a1e0c981950c4106f634381bc94a70eac1d4861c944b17142df83b9144929462cc861e949b1dd45264a4f8abe1b22526c00b002a004c3794a4b85920b92524c5f30875291e361833c948b165430e4a4381a20432520c55d09a613ca51fc3e508d6101251ec5910aba16fa51dc4f30436133c0fd8520947315ac30947a980161ea251bc1b1027527fe00589fe946b15442d84a3381da11cc2024a318a3e149413d85b2945f0cfc26d88f50a3e09ec2d9820f0aa207242824a2d81ce03e44244a2b861213d2514c46b08e21b3a513c3bf076e2862512c5910dad288e19a835094431964360833a943f08042688518943b068c0d58468943715e43084a198902121c43a4a17809a06e40a04a1580a608824a5c94b0875284e0a0813b009a2502508c3e7022e0332507c78f0f3615dc501c00b1405283602682830441282e009870294130f9c2024a07877221d2502c47d066a10ca501c013002a1bb2500c55b0b8927fe00a80130e0927f602988f68f5300543d449f983fe27e24fdc93913be0b2423e862c93f307f44a04671874e19c419e49f78342035409649f585e21acc32948b38bc622ca4f9c293056e0b922c2c32d006e161412e49f18536191417549ef855226dc00949c1855227024f6c2a9082627ae06882c093b30aec1708258925f10cc21a86010685236615482a70701230e07f892e90b30e7420c47cb8f560b023ddc05d01810a2e14582990f751f1e2f682c08f8717ec28547bf85520fcc092816901b51eee44c80a102be0b0a3dbc1550296110409647b38bce17cc20c47af8e9a07843b045238a4617a429347ab82da0e023d4c0130e191e8e2f385f3054e1dbe17d84188ea708f411f86e301410a4631d8290802f1c9c00b47218e421dba39ac7290ea51c7638587348e1b1c743d747098e3e1c22383c7250e0d1c1638687048e071c8c38146fd8e561bf2379c70f0de51bb638886ec8dd71c5c3754789875e23621c3c71b070d1ace38c86b285fb010417e42f18e260bc238ac03f10b10d161d7834486830ebc1a04343875e0d0a371c71b0dc50cf61d3833c86770e9c19d4339874e0ce219ec2f506790cee17a833a86730bd419c43878e2a0e1a00ac015070d002e00583868027004c1c340178f86005a3b7c7b7002d1d4e3e380168e6b1cd400b47098f66005a383c7bf002d1c163a980168e071eec00b46fd8f96005a379c76f002d1bb63c480168dd71e8c00b46e38f56005a359c7a9002d0e061c0801685fb0bf400b42f185e2005a17fc2ff002d0dde1bb801685f70bec00b43018602005a358c6b30d611aa635986a88d3b1acc34e46938d661a4a342c6b30d091996359866486e71bb41b9408d8dda0232001c6ed00051aee37686ba8db71bb437546558dfa1952347c7030d1d19e638186788d831c0c36046d78e0e230a326c7070c991b5638386f28d9b1c1c36d46b78e0e1ada350c7070d41199e38286668cfb1c1433e466f8e0a1b8a304c7090c110fb636b83ec8cd71b541f643738d9a0dca046c66f0119199e333808c8cb319ac04640038cb2000a32ac65500050a464ec8290928b03cc4b946c787561b1a46bc2f91289226e1d988d690ff0c0443f4891913622424e5c2b71395276614d89d88a0f14bc28349e987e211a2471c44d11c523e62b788f891b30bf446c43ed85ee0fb21e3c3a5078d0c5e17983168b430eac2d045a38756168a247c3a9091d12361d4848c86330bcc18c431585e60c521e2c3a5078923a62fd88e891d717e4475432f85f60cba036c03b00d90f761d683dc87b70eb41ed43df875a) (ReplayFast.packedGroup 6 0x271e4e389ba97f30964129855b03ae13ca4e3cbf9047e2fec4e3825297f7003c11f828a936b26d43c0425b83da096c5fac56d17e92fe6007807311312fde2c1856f00292fd62c08014929b01444a64b7f81e62bfc5bf82ac97e703845044bf185060a0450c45b78c0e120430e85b7096d2fbe16a82be95b70cb43d949558bf610644aa853715b52fb61848b8297d7159c3084be980f209725f3c62104da18725f2c5650a092f8e11e825292fb059c16042718aaa0afa037c06f031502ee01d82ef05d209c405d897c97c3077c0ec865097bf120c2128b690676015c33286c292df0a9c27181e912dd15ee10082b48ad315ec2b48aa097bb059c0c44bdb82ce11a256dc5ef15b52b962fd8ae50a052f6615b806502952c0e0268b5c8b0b0bdc58143298652161257cc04f1299284617a8af88d8b0a5c36247cb81c22842272c00d0f9509162728244977b00fc02085228b170ebc1d985228b0f161c1bd858a94ab299c52a4a5194a629424e4cab713911b661d486d890ef2a1443b4b038bba2c0a2c9c3ab0b251616018858497530bcc5d44a278752289a5a5c3ab1695281e1d28a06960f17dc5834a19875228625c6c1f317792be61d48af88d8b14ac362496985e625a20bac63302e92bae17b8aea968b14bc5c649cf85022d1247fc57b11fd251629689448f470aa43d142418ada090214ac295139d2e9629d8ba49253136c4944245854e091252bc60714ad230e1fb88c2941f2a745074b6f8ae22dba51cc5f714712a762b78a9c953715ac54d4a9795022a5a5ebc6411435280e3c78a028f7f03fc3df478980821e221a2c04106890d0e0208342848307b4120402f8bc217a4018802f0a152f560c5818500f2058c37e4bc58ffe002c5e24bd387ca0f9c32d8aad8d861b3c19c8aac97a308f415f4a2b89a228aa439c0dd10e52f3e12182c4979b0c8420b4bcb8ade18325e4c11b15492f1e1de8350861b0c340f284f4978b1ffc00a80130df92f0e2b786108f9705b41548011000e0e143e5827505892f0619b8b2d965a10a25dfc5e90bc214125dec53b064a2e945d0850c97370a7c5cd4bbb8afe09724e7c1ef139d2be6241848115f12c2e2978b0a9773156c2de4855899e177442a850896ff07745bf434180820d025dbc5f308612ed614f805d04692ece271820b0a412ec61988418975f0efc25f4bad89a224da5d5c3bf06ad2ea6183830d10912e9e0f78234974b018c1928364974707cc11a4ba187320f7a5cfc33f06cd09d613a8246973b04442134b9b80d208d25ccc52106ba14a25cbc105089a104a5cac0ef009205025c9c4930c592e4611680bb04612e3e07b80eb0e792e3626d81f303d60bf42924b8b90561f7c48e880c93ff1d644ff45278c0214d419f8526971315fc4634ab38bfe2aca1fcc3f901a211a25c3c0f712552d6e5ad82b4970b078406f82ac9707101c5c0c5dd09e12dfe2778aa307ca101a5bec2ad058e039c07c86a30d4a194434c8a4103fa13540e3821b04be08ea5bdc46d090212ea335c6c90cd618142ef4b7983f608aa5bbc3bd096d2b2e2698aca96d705ec0bf84c0914b11b424084b682eb2dac2fe88a511be0b5c0ba4b75938a10524b4c9690d6a0c525b9c5fd11492dc60ee865096df14ac5b7494981ee25225b7c4db130b17dc28148ff852e23fa092c1250295251626d88f515c22782362c4db0aea07c4283850504ba1a0e01885fb073e0cba0bac98516d61b12052c0ed055a077457f894502ea25a432a865f0da21a0c5b7840508160f9418784ef014a06d40d981ad078a164c2de40a5828204ec02c8119014a05740c14b6f81da05f42378141154601645b6c0ab015a17120bac0ed07ce045c508840502ea04ea465c5fb11952dae2d385fd0c5206ac3154b69815a02a425f4b6782c211a25b2c2970b9d2d8e049806c96c30cdc2154b5f823604fc0c9893896bb06e409f4b5b842e04f25acc1a902552d5e15a851916ab044c19a843696a704f407080f10c992d460848330969f078427b4b4d83c2086a5a5c5990b2221d25a4c027006608c25a3c3bd11912d162cb85c296870cdc1aa49318b2a24c25a0c053040223bc15a81df03b2250257dc30309e12516184894503ba241c2ee83e515f52cfe1de84be967b10dc21881a91677033c0954b39939a176428a4b37866e146a591cb230a052cc63028b30966b0f8c2124a4f8aba293a599c3ef08212cc63038874965f044c2194b2d8bba1452595c4e10be900ae083841700560542594c6070c392c9e19188e4940f0f0c503491581d62452592c335085528b6235847114592c8e01b832e96430cdc28a4b1f8cb61af258ec3bd0b8504462ed8ae28217042c003811096370a7c1774b198b7213ca58bca7d058d2c5610089d4962709f42d84b1181e624fa587c61b097d2c3641f89409617136c2924b098be61052583c4190a02184a582c44d082d2c0e1f183e70a322c0632686bf06710a8e13982a295ff07941564afd93821cd44ddc2a713750a8e0e68246851f0a8c1474afb954613c257cc3390d821b2257bc1e109e92bd6082841495e71044578c415006a0cc2577c0d702592bb62f685f10a3e14a429a81cf041d03a602380e902812bae1f483eb1091091612281d495d30c5435b866095cf17ec190850915cb178c2f784168b5b16b43154ae389061872570c27b041d))) (q (ReplayFast.packedGroup 6 0x304c1f7843f12ae2c1c01b8330825b03143f383b1075e044c21987a7025e110409187e30cee03e432640958ba6044c38d87f30b2a0ec41d78433185a16d43ba87a706ea08ac11683610a7e0254222844100be1fac1978a071192156c28589d3182d02563e780430ba61e9c1d180950e7601b408b8019161a196c1e086cf0b7a0e4c1ab412b82561fea06ac7fb01ba0ab40eb80d502570b7c30740d58eea0254115822d004e0d840a2806c814b1fec2e9827f05c221a42df409f9852174c04e82c90ff61dd41d783b30fd622dc24188dd0bb2176c30286070fe6109c08f82b103f6162c29785350fde1f3c04f855b1352184a04fc3a309e613c40ee8ba8813b1fec3ba812b0bc217ac09687ff013e1cec1148643013a1f9c301811b056a07ec2c5852f0a6a1d6204ec09f0e7604ac2e9812d0ffe18043f9841d0ff608a432187eb0bd6178406a87a70746184c2ad88c907720ef43e7809d0fc603cc51f878f14ba1fbc26880a5155a0df635482c6813b0ebc04e83b1087e2cea114c5e10c1e1fea0e6c2b705d104b63fd83b10766303a04fc12b0eea0adc2f687fb01aa174c1be809f013a0dfc1d683b1057e0b045fd82a3048e00440b78c13182a0b942c585350c0208a4096814b02a60414228412b813e0dfc613891f0ffe04ac5ce81cd05820b0c1538bfb048d07363ba82b706fa02740e682bf054e0aa40b789b30dc507363ba809f06fe27440e68b8c93a31fec3ba80d50ba6027c1bf89d097f727cc3ba49d18fe627445c64b9d8eea0adc3fd80d50ba6027c1bf83ad07622e744fb8c130fd627cc172827f17f60afc12381cd18292fee2e983af07620ecc2f885f30a5210c43f984470b2a2c743e74b9d8eea027c1bf82c105860a9c5c6c9f3048d04ae04e8b8d10de04ac06b82c0971b247c3ff87fb184e1dd41d783b3171a1fcc5fd871b0b1614a429a85e30bde1d645a8c6430c1d1d663e787e70e76174c1ba87eb08ae0ef424184bf13be06d43f1841508222d443ac4b8d984e247c3ff8c430ba6165415a8205171a1f9c61487eb09062e72614c7fb075a0ec46094b8d8e761fec2e985b50eea03543d383af012a0ec420e8c3d086610ec0ab8c2907ee0fbc1a384430fc627443e586e300322e3432d87ef0d860ce44984c438e761fec2e985b50eea03543d383af012a0ec408d81170fce30f4219843b0e3630a41fb87f3068e110c2ca89d10dc600645c687ef1262278c19c82051883196c3614c27984e1dd41bf8c4113e60a8a620c775056e0ebc04f83b3057e17c415382110446147a613c1fb0e76309c4ea87e6984f1dd41d783b10766309c61e886f185210ec29a85ef13c130f61d7809d07620b042f982a9025610ea614c7fb075e0eb41d8886f086610ec1f78c1308b1309e04f82110e2a073c15f4c0d81521aba605c0df01de196a5fdc775075e0ecc26d852f0a3d2cee2198b3b08292f7e16487c68eeb03543ba4b7d866e109258cc0310831252e18184f6923f0ec41d982d50c611c6e1d783b10766252a06ac7fb181a1e3c3fd837f06fa0dd43f7893f16fa1f8c2fc80d50e7603ac0778c3d13fd03563f78b7d0fc6174c3fd83b3076230443ff871b0fe6078460586430fd6247c06a8c2905921f9c45b84830bb22c64311471b8402279206ac09f04261fec1bf837d06ea26ec10787ef16fa1f8c2e983b3076230443ff893f01ba302c32187eb0b6a0ebc2c5854315da0b0415f80d5185211343f384830e3627fc3a9c17f02f612ea38dc71b013a02544e0814d00c21d4a5bec5d3127e07843d380f716f9247e097891f0ba61fec1d983b118221ffc3f7893f01ba078460586430fd6084c2da83af013e2d344a988f103f6010c00d87f30b16150c1a38aed17f60b7c16080d5029a111c22687e70fc60f8c5ef40d583c2174c1be87a7013a27dc06a8c2902de1f8c0b88b7c97f7037417282c917fd247e2e987fb07660ec460887ff0fde24fc06e81e11816084c2da83af013e09fc17082e3169a254c47881fb00861fcc2c5854315da0b04613873b123e2fec0a54c27927e254c00d8b4d0f4e0e8c6138b85009a0b344224c0b8ff6302c3fd8c41111e1f8c0b885d30f4e1fbc0f08b7c981717dc605860c98831fec1bf837d06ea27fc30787fb0bee17e43f787e3187f03dc49f4c3d82e21fec3d3861314ba156c3f781db170a2c5a61dc6a3058d07361d783b303a607342944a6b82f629aa61cc103031530de2ed8a44986b13540e34c33839a083a613cc2712721f9a618c5f90c25306e02b86630cb12fa60f78be88fef07bc016825c8ba7306c3fb83ad0766174c3fd49a98bc626a2617c69b050d30b61d783b10bc2179421d4c2b88421462614c3af076218042208864984f0ebc1d883b310860ac415987f303f6044c4a54c2384c208722e9c6411846174a612c0790212062a611c29b0f1d30860f0821c983f07ec15882c905cd307606282b498370df41bf8a0f0ff5306608b82b4929718044a54c178bde10ea60ac9d10fe5304e32184ca98230b54607c6370c5d27464e887ef181b17dc3098c0b8afe1e3a4e8c78f09a20e8c153823f03d226ec1498bef059209543ff855b0b2a0acc41f86230b7e16f40cd89d098132c6c44c82e8980f0ef42de4c05900a03cc3a14c0383c22092600cab901ce19325ffc14b17fb044c1594bfb888e27da4b7c20b12dd) (q (ReplayFast.packedGroup 6 0xac41598207040a2502064c0df019204ea668c43b199f21bc2344ccd8ae6140a665c10102121c82664cc770825324e20a84110746040417d4be589ba2f92573c3210a76227c6498ae69133041c44c4cc7806e0bea648c04b1921331608081090e391e3e3c7861299870bcc17c84f50f7133060b1870694ff002c00a8a7e997f0704156419183220aca188c311081532f60ff82b0832f065c1594409861e157c20448a78a5e229a5e9c3e317a5300607c8c00928f14d44a34b898bee2e22640cbe3190131e655c8c7887770eac1dd4ac9874a2b22565c2f915952f563ac8bd4928f111c4a3431f8a6a0c7a65dc1e111e12c9e2268b268f4f14ac3d347f38a5e1fca1d9c52b07652a362fb8a8c960f17f4583422989d208a22b4c5790ad131de1cf8c76986709cc61948a789b6229a62ccc590f2e32a62fb8ca8878b16fc2e1838f078932e6089814c94e3181430385db14e11b6e36d82088afb15f450148538026002c4294c6f8f161e3c6374cb785e60be42784b8180a6087a204cb81081132d6032815499670c3c2014cb185ea0be428a4caf804a102a656c031065d32ae2ba85d68db71b6c3484a7194e2250a654c57d0c252a0e20584c1028202b4541834f078e0164369c6650da5212e0ee884a994f0ee42c94ca596d204fa651c1fb0dbb010c11744798ca21b7423c4ca18ade090c12a4c9f861e102a64ec4710772130264dca3f1091326626e8504992f19343308058992b181c240862085ef0bdc17987ad120e1cca638c39118e1324e083887e992301444224b398b2a2ce2647c1e9041608ba546c4dd151932362fc889287db196c1f64af195e22cca645c1c10411322607c8afe95a7039c5694be387560ea43114bbf83e22efa144c28917c5321e2418b76988b0afc62282c498b3280c51c87968e030a9c62c43bb940e1684363870107761972642cbfd11412b261c78ac899070c942864c638b2a318a640cb4b1662187a63fc6230c42181c5a54a0981ce2822622c1a302dd213e154884e965f07f462246818b2a188a0c1c2a902c62f3c009415d8402146c15a8335165d029e23980f718f21014340865907ce06dc0ae84c1014e060a4f1c20113c531f613082b098f7224401b8366989f087c5458056945f17dc19f86010a5a136c51781c9189d2b265648560976f17b45db4c1381fa304a63cc0f7055a10141f38be098ef00c41984c75929623aa609c2a9024e304a620cc41067531ce2bc861292ff0c3c4bf8c71872a13da570c16703090726292851f03922b82637c56f0026002c3754c57815e315a513ca2706a131b6347820898d70ac4159811f108931a63cb83090f15319e2ef86170a2d3196289862298270fdc6094c638a2e17645224c37986e109a57ac5f915e931860358c5f864214ec1b34c5d87c2109262dcb69043d31662fc85f498af02cc25f4bcd8bf62f323b7c2ff0edd31565b4822098a70bd417b87b109061092628c473170d2e3601d8b8c989f15c429b8504989b160c3094c4b91a60612624c703188f29743764c45818a19ca5d7c1b7175d310e370870108f60dc42d04c3d82b60332616c483166928861d38a2098531d84613ca5d0e9d305e0828c1680f701ec0c54a2d83c20c2427a89a712e6134c26a8a2c934f0c244d38916982f03f4081870c97b70fc45ed4c1583ba1932609c16301b52fee005801517f523962fd88e4981f214427848e5865a2392604c2a50bad2426484832e980f0cb40fa87c296cb14cc5b248a78bee07c445348bd888222f25fdc0130e392fde0a78155025201940504bf58016004c00a8702973f0b242c6847d0c5d2e760338154971b019c0504b59893a18b2460c63d11812cee31a86288f1314a43c48520960f16ac2708528955b163460342478b06091a502c11314092a362b5850a94630c9c28449ef8b06184203ac0750315230616a88c093a7002c00980150e112746009800b002a1c82493c9270fb9271e31b88de864f0cb419383870026005417d49b38bc610624d4c013002a002c383495b8bf2255e31b860e926b2984307491f864e160428648df8bee183a46eca5d0f29232652e8798915f1cd444cc3230825214e00a86ea8fff00f402084368ff7066409f47f389b607c4284420f8392083a3f7c5a70a411fae4c5876a8fcf0aa439047e396b210c23e7c4c108ba123a3d3c1f109b6214a1bac3ef06e9025604a8c088177025405d428d812a0a323c7c09517ed1dd604a8bf484b7025412d4759812a271a0bac09502e90a3e04a828e801702540054013812a004a39dc09513dd1c6e04a8934851702541454015812a005216dc09505b50a4604a82908dc702544ad45d3812a237a2c5c095115d117e04a88988143025405043b389b615d4465431f80c60c7c5cf43b18ade2f121d7c07d04a600cc0c5432b8b0207d4195850c875b0c0c20943a3882200d420a438d8aba21d205fc4db147228c205ec0bd017e08ca1bfc2770b650dd621f883886c30fd45ed4229952e1e742ba8832825b20442bf8792825712ec1c684be81ab2a5c30940a58b22153a04fc0ad0b8502563fd83b10766025460887fe813b0f0c5464095813a027c3f385d305921fec1d783ad07620dd415982b1022607ec38d8433185a1fcc2ca89cd040e081431185d908be18140cd80a501aa04ac04a81d7055a04b439d80f30fc6) (ReplayFast.packedGroup 6 0xe3607b84731a9620b44438313081228fc4a18a090fe21ef463081af036e350c5a584b30b86187c2de8263071931866a5882d0fe21ef426084bb0786121c5a58c150c3d2a4605284af104a352c417882d0fe217e4548874501d606d409d883d12a20ab4307861303ca18dc3cc88310ade160c08b8b7b13522b2c57d88ea952302946a5882f0bf220b43f887bd1266204c30787990c6e184c418856f0b0623244d487d9089a3232464c3bd114a321c2418475097e2ebc0d78b4b1a02170a257c8c9105d08de0528cc10f3104562268c60819701ac15b8234814b02943bf879901ba3502052c0a510621e6414989870c6e20ba052c0a5100e03746a5882d147e1e643f887bd022a08dc64e84af098211cc3b18a91104a356c06587449ab705045bf85c50b7a355e0558b4a9523297441744af814a1e646a5882d100e045411b8c9d1522037451f87bd078612bc5a58943081628246ab861e9ab32dc45204d57905e201c06e87f10f7a29744128313182b0ab460a8a92846f02944038a91096208dc48281b514121e643de882f14ba0b1c4128d5596e21a8a11bc7990e8a08dc052880701ba2a44258840b1286045451f8799036e35546a0c2ad1a8220ba6aacd4b105a1fc43de877f13e60b2430f85991696211c1c98a2495230454052880701ba352c4168a3f0f321fc43de8a751522350c0dc8745019606dc3b14d53859227ca6a1cb4b0c3a34044a184b50b852a466a5882d014a201c53a811501ba28fc3f887bd097e0f0c63f8b4b0c3a0b2c5984115814a201c06e8d4b105a28fc3cc87f10f7a121c53a8cdf0ec6032c3a281b1152220bc08a862114ba1814156882516e21b2266fc4731a852f3e10482b0912f2d2c68085be8e0f0bbc174829908bd08de3b180cb81fa040c66f40a58f32029444b8707047e0374392882f0bf2297430789bb05920b7c170845f055a075c60182b104a61dfc0fd80b7117d02966a9876307f6037400c8107006600b43a2882f0bf229743078c3111f2156c2c189a908b620940da8d4b105a1fc43de8637106204ec156883d180607743bf829304a608dc08b8acb109218142ef84f1019625a40528ba8912f354c3b180ff0e8a06d406882a901ba352c41687bd0e4a225c5e78831105e30c416085830592117c4d480a3027627a408c847d025631fa6a9c1090202337a660c759030a30946604d5195c226a242ec5e708be0b4442e4d4d85d235341774d4f88be21726a6c2a508bd352e4178d4997ae1e626a3cb7118752e8e02f8ba292670fbc22084148c1718cc305466f859632f22cec11910f20aca1a7ca2103fe0ad20d6c119035a04ea18bc47301da050409d8887147e250c25d8933069e02b408c801f07160c5c35a866f0cce192c24782cb0b3935162ff862a9a8706bc25d493388e624ca4a5c55b1295350652e8c029a7f28e419688eb001534f6082818a9a770efc25b47758eea2a9a69cc6410c192e7e19b8b9e9a6f06e402684c1016608825cbc31b172d2cae2fe8b2a9a6b15242ef423180d614d41184c9b81e624140f281dd00ba0c3c5048c9a9217136c4854c838a76320a199c031073e0cca699c0fd0206037449f86f29a630a04141866c824f0fdc09384369a5f0ad415881990245253e2f0894e9a5b2b9c29d8c6111ce07ac17e4d2b83f60ac2694ca87111d322e1c380150016004c17d82ff08212c862f58a7e842f085c645465384020ad442181990cda19ec07980f901ce194c09184d91641349e0288d258506087a329c20110860ad406281990ca52d760278b5c9a4703ac5e44d2183ae223411a4b5382360f8c21489df056a24e40fe820103fe0674510833b009a2d4c35f4d1f8c2e177a68ec1a505812e7e08d8939165a2e7c2154d1b911a2fa25e8c2bf19ce18aa2eac3d50ba92e4e3ac87309677120c21542d18bce0b445e84b1396762c4c5c949e793ce0d9268cc64110992cee2498b3a9a2f03b45e44d1594c2223a3f7c5fd0fdd344e1f888389a2315c43094d0f8b0215b400945b98b7223c25e7c0d101a62f3a686c379070a1622685c2690d5d342621e8b329a0f0f8c62084890d922124360811f067610a2620c3e311a2109408f8c409a0b109c21281211441340e2ca82010af6318c502851a9a0318743118263166132ae29c8caa934f0c2448c80e701f233bc4d34cff83360aca3fdc1930ff532161f7843f190933f61c884f099f71f74474882e8ae715cc2eb4cf98236205a64cc56d193133de23e842a999b0c9c666493b92762cfa67ac5eb083133ce17a82f30f432f1c3d04b7183ca2dc25b3c4a116cd33c60ee8c9699df11c4235840119c933b60ef82ac99a317942f0804108761c7a42ec85d0141283e54e8a0f0ace1e6a02ec0f316fe2e0a01cc05d03de00e2637c78b0b0631ba54dc3f5093a3342505ca9b1416159c4134ceb90d22fb2674c47d11a1270e2c689c299cf155c13b85b094ff0e1c53f4c35986a18b2671c3e5080929fe0098a7e993f11c464f4a8f834a1194252487983262a3a0e2c1c50bbd0a3e1478ce28623119443c42a38aae0a8a0e2c1c5056903c60788310986b11f44ef423b847630d2672cacb09e9338e03480c099c309ac30f46d98c3e188413586d8995b0e7c6564b239646141266fc7590e0d33764288cdb8612336649082ab1705335e428892099ab0034002871c99a7)))) (q (q (ReplayFast.packedGroup 6 0x3c66a8939001e0014006872119aa046c1a4841d08ae114c1af842708fe121423e884109621bf41fd834705920f2c392833b0bfa1afc36086310d6e16342d38727081a1c3c581834e881b0d1c020803f0e261c6429a8b0b0a4a1c8c2678a4f0efe13c42de838b06290f2e0078005001a1c8466a811b0692107422b845306be109c242847d108212c437e83cb0e4615ec3bf82b50e1e134416483470e3209a4289885f015602b42e187270a7a107c181840d09e2156c3058728883f010401d8365083e178467a441f8c5a172431843cb801e335408d8349083a115c2298005001a1c841af8841084e12141a3804100761c642fd8321056a09a428982010e1e1dfc29d885f06ca02ac4f3872712aa10642b283cb0fe10d7e0078005001a1c8425886fd02360f8449c82b5059215c423e8485083e1b8c0dc813b027e006c05580ad09820d7c05282050bba0f8438c8b2d0b1a18c42f0841906060c8439188d509e20e54575435f86920d7c2c685a70b861c9a371c7191a1515c649c811b056a09a41f483eb0bba0f840078005001a1c8425886fd068e10ac2b88201040a1ab437189f50efe03bc09e477f8036007415646e38e2621e43fd801b192d1ab60dc8ca48ae309a41a38349001e00140068721008200fc38987190e4a0cec2fe86c30d821a4c1af85a70e4e15c43878209161607043918a4f09e515c636086c304d21c4c38c8b0303fa196432d80470ff50d7e2fe803f177a2e641af89b289630d1c08d848312722cec21382cb059a176c15a8ae30a2616343928a21177a2c0c29a870e86931ab406e84b1001e20b466a8005001a1c6408683490c2a15c438f811b0b3a24e415a813d027609a460645718bfe1b8a1a4c4b1001e20b466a8005001a1c8439583490e3e1b8c2f085708d5b12c4007882d19aa00140068721008200f4356871f086611f425d81b50e0a1b8c2ff8c4a8dc701040078005007a003443884370e1a0f844c946ad811e026404b86e31102003c4168cd5023612c4002800d0e4224e415a826906921ffc05282051a461dfc1f586ad033a06c425d46ad8e261c6435782cf03721ab409d813f003619423bfc11b056a08043878205127209a4020803b1082109c19b848508fe1c5c3bf8c5f0e46276e0778afe8fff003c002800d0e4220b466a84b106921bf420e808f0132025c371888112720b242fe87ff094a18b4436c6370e511ffe6468728869324e408d82b504d21c4c2418b3b059a21b425b84270372176c1f48ae30b1a144c39283bb14422ef42c8834911aa1c9c29587228dc7003c4168cd509621a06079892a8963003c002800d0e4220b466a86810e3e1b8c25880dd0ffe224c079870c8fff003c002800d0e4220b466a86810e3e1b8c25880dd011e1ca43ff818b0c2626a61d083870ade02023ffc00f000a003407587048dc712c406e8099012e023c0078005001a179c0798881082624e407582c90e0a1bb44be82bf04860e1c1cf818a8d03010401e86810bc2179421b4681808200f4219847d0e521b8c3ff85ff0c1e234c320872717be1a022b8c041007a10cc23e8871166617fc181872b11a62f7c34086210e521c9c2ec86130ab615c427887228963003c002800d0236167409e813b015212c421382b307d60ad413482ad003a07044fa46e3812e010401e85eb12ae1b8a491c9df0236248a4b5c119146d20c6181833109e214d426880a4905f003c002800d1a66311c391482d807600f4394881d104b03740a6481d807e00ec0078005001a0ab40eb86ed14ba1c8c49f88850e1d201e5b887228fe30fc41c342478132003c61882bf12fa09c412383868fb3190430746818c0217fc05286810e551dfe38982cf0d5a1aac328867f01be045c61e46978c861842052c82f1352029440e86970e4a190c3f8877f099a13243078611076a11f42fc85f70ab625ac403882518061f644ed83d3105a13cc2e285d904fe0bac16482db0c4220c24d4c697014a2074227844b0fb2201c548877f1352300e417860f0c2217dc2ad896b124220924d4c0a513522072548c0a5103a1fc44d4c643105d1fc634b82b715211ef615b80948f3318ac316879912ea0afc16182a906211e6600882a706220b023a2c2a105d51a5e34b8c61100d1a5e41780a5103a190c46f8cc11a922094052881d0e8a190c07987f10f7a20b4308855b055a2e0c0f281dd061e13b43cc8c0313de17844d4845b162620c46a0884b1286282451e85911ab208e630f82630a9e1a5c11c4d4187fa177c3028a71109205e43e54cc1814a207432186110ade1e62425c2ad0816338c50481e51095321e0af818698c320bc2fc8c03814a2d4440e4ad5970613b41fe85de95230bbc149879892d7300c2bf87988ec718dc16a89ad0c6e0b5446385e70bc22f421c6c1f50a1508de1e182830b8902960528807071a08dc3b148138ade30c2257c55b1861029640982ad071a1d8c41781d7095e1e64601877f052624b4052896b0ade35424b5c38d0ec61c943098ad510b9204e2578825105e0e343b18813014a1fc439280e701f206140ab8a5705560ffc6778403061e2b2c279855b0c261e644b5885c902720c41c68763014a1c9431b818b0c221e644b5825105b60baa1c6cd4b095e20944178a91100e11cc07b892b10260e3441886370bfe183c16a85e717a1102632c8d5910e9) (q (ReplayFast.packedGroup 6 0xd0a01ec52b014900ee2878540801f143c301400d85aa3512002c051095a023c01f803b0e261c640078005001a00f4382834f055a1ca437681d70c86222c4f7872300fe079449f81dd11f21c3c1c3835f052608bc22d8cd50d2e183c5eb855b0bc217e4393870d17da2e0c38b830f09da14d40528b1317a61cac6a08992807b014404c8097011e00f444080410e51051e17582e905260ae2020c5f916a100f60b88051095a00f406e87190e26051c3958a710082055c15683fb001a0014086824f05920acc1588621038211f452c84c9088a113c38f871707c621f408f830b1555093e01e80dd02ae0fec0068005021a0ba415b870f127e1c8c46f8728828f055c01e80dd055a0fec0068005021a01440b8800f028d01060ab803d01ba0ab41fd800d000a04340288171001e010437e814791820b5438f82e9028e132423e88d10dda047c20f404180a2055c1fd800d000a00f408680dd02e212b4020803f0e261c64538824f0b1a166c2c885470e4a1c9c29188b10a561c5c66d8722849f187c30e82c908fa19241744157849e014201ec051049e00f407982ad02e2023c00287290c2206140c583a102ae02043e5841e807b1c44028803d049f190c394403d80a2233438b870b06921c7c01d803d02960adc387840d13e212c439183fb000a242404b808f008200fc17581850316059c03e824704a2093c1c384cb0a1a12ac58385408963014466d855b0d2e1ca2206c7130e320b2416f82b30562047c0908c91081a1c8c644830912a621140598356881b222c39443dd8bce2c221a7c0dd0132025c047803b007a03dc07588810e16112c0a64349807600f4222814c848f0e6c1ee4051881a0c0c007800d000a0d3c386872100a211cc123812f06920264020803f01ee31445048a3f055a1c7c39481d7004a111c376835f0e2e1c3c48e830509621c8c2a28d19171215fc2d989aa89631c4c38c8657109219ec229c1fd1a5d1036007800d000a0d3c386872100a203dc44340518e520014006800f0e0a0d3c386824706921c843898719081a1c7c223871708a6051c15b870f145a1c8c25881d703ee0ab45c48c4b00a21904445405197121cac38987190e4e19bc2b280a50b2a23bc02886528acb2e242fb8099008200fc01e8601134610ec2d985570be62f2c28cc2df057d12c61238349088e1c5c007800d000a0d3c38687130e321c8422982b70e1e28b439181471a321c442fb89090afe143428584db0a81114e123803b007a052c06e82ad03ae114c1af871088a720bc123440d869e0d2420e8451068e091c002800d001e1c34097803b007a114c0eb82ad01ba03e4073814b056e103438744538e220d3c1a4841d08a20d1c002800d001e1c34123812f14ba1c8c644835f0e1e24fc0f080e7081b103461d442d843602ac10e440d8e26198c32881fd04360874055805686bf00fc01d8884869f1ca42fc8349048e110438f844d0e2e003c002800d0e420d3c382881d0ea62dac24183bd12690d3e0478005020a34f46188ae11351091e1a7871f001e33541a48005001a1c84123835f0e1a11641a380f3083604ec1568117003a1034229842d08fa1c4c38c803d0982264c05683e10bba23140528cd30c360abc28b442d81e60ab409d81170859114e25d842d88e61c4420fc7290e2629741638d550e45103620d80f3055a007409d81170e26003c002800d0dfa103423e8b690e5218dc30785f70e4624fc678440d807a3344394800f000a00344ab86fc879717fc31b889486bf0d3c38f8349087e1c5c1f78247001e001400687210e5230c42ad835f0e4e15e4388435f808200f459f847d087618042ff80a5168e1caa1a9c05311dd091e0078cd5079604d40988005001a1c840da8705036206e41a4803f00760ab40eb82470e1a116408683530562103438784b10e261c6429a853b014a1c8c6448cd286a7003c66a8117055e0b24156834f0e3e00fc3898719083e0d7c395835305961c9432c88f5100d107e38782b91202087a1afc86d08a60baa1a9c34703ae1c4c38c803d0e56312c1658cd10cba19643618be116e20ce438787230a3214ec42a4247801e33541e58131055a075c09a8005001a1c840da870503720d3c38f834900821c4c38c803d07de10fc38b835f087618042ff80a50e560d4c16482cb1682091c387435383721c4c38c82b119a600941ab8353096631921afc34f0e3e0d2421f8717001e33541e58131055a075c09a8117000a003439081b50e0a06c40dc803f007610b41af82b1081a1c3c20f84b1845e114e1498710883f0ac40e087130e32107c3918aff19a6196c39286c30a660cf447b8726883f010401f87130e322c2c0528cd3004a0d5c29c83bd0e4d1036389871903be27e21afc349001e33541568117000a00341af82cb0dfa256c394435f8592075c04b808f0e261c64002865906be2dc462588d3094e1c8c2078379030e0b0416180810be209343e143cb800a0034007872119aa06d40d881b90e320acc15a82690cda1a941634247801e001400685ed048e0afc4be86ed0526090c175838711fe191a1afc7190c2a1aba1a7c00f19aa0d24002800d0e421c6420e811b08ae12c41a780dd0b3a04ec0dc89391a160ad21a7c00f000a00343908cd50692107422b84b108a6046c1af8427069e04fc0dc8485023624e437182b4869f) (ReplayFast.packedGroup 6 0xad408d811705620b244108a6f150e1ed43f4822306ca08945bf81d286cb203c27380f3055a075c53786410c6e1ed43f487d50a7e02fc40d8c8900ba3054181879501460d945d083df07362442112c82119b6074a111c2250445089e401874101e60ab40eb877b14de2a1c3da87e9044e08bc29884db0962206c3ea8b7f17d914c640187410f6a1fa43ca853116fe297440d45318f2a16543da87e90b7e16f40598a5d10361344644883f057b334c1668846844f0a4c3ca40d7844e0af43ca80d700be0a9c3f340d785260adc11588bf03ae07bc156872101ba035c0a54227844e0af60fd82b1059227cc3ca42279006089c3ca8293056e08ac03287bc844f0adc0eb82ad01ba03dc3af82bd0226052c5ec82270f790af615982c905ca0b0413ac15f0519074e40d870b0f2907461648d2a83972b4c07c8aca82d713a44da890509d226d415684e9136a28ac07c878109d226d43fa80a584020ad4421819911e2308413180ab1835026614f897a803300644194011802208fc3ac8c4480330af400c816b106a1edc41784e90bde133c2fc860f006e15542ad81cb002e026406181d1058a0b0416486c7102a230c3a380a505621f6c27882750fea2a74126845b13d2061c23e876501d6188415681c10c0a2ea20e8c0170f56034429841cb89d2072c0e881d309c60afc46d845f05c20b7c4da822d045601a4020482f904e2a0450584df09ca005a3dbc2bd106a006454b87b70bf21d1c2aa87f50f8220bc164845f014624e44ed881519a6161a3dbc5f9006e15542ad87b7102a156c36382c9105f1554160879b141e26ec3d547b787de1edc2fa46c78f82120c1598121056222dc31185d90bb6181c302826b084a144c1dd86c719fa12da3dbc44109ce253c2688afa8b0f0fbc27385f48aab0a9c1548016803300640b5c385141e20ca01bc5f914de183a00cc555106a20cc00385f90c1e00dc16482df08be0b4c170816b00321d1c02d87b68033028c00c87f50f820ac4554879b03f60a543c0416b805a00cc129879a806f17e43078a6f057e0b0c2f983a30b0e1d9401b8107105e1d1c0da8b7a806f0afc2f982c30bf2106442c832d006e00c454c858902d61c6c1294555906a15544194841818202822aac55506f2283a2aac5550bf22a641f888410eca042458c8bdc908315542fc8a9907e20e8c22d860f0c8629bc00c855b0fea1f044178d3f0832209c2c4830300620c8c12587db07b22d3c27887810bb2135442a874701d6210242ac97b08be27ca420c1b50276050408b804f182a250467082b0905f00642ad87f50f8203740838747036a2a5c1568bc90e4a05040ee8815022e10fc3ed804f182a2504158826b0c3e17643028ba909e11ef622f82e4857b0af431b8832800b00143de4707800a1c1a416c00510b920760028d4c900f00146a747ff800a331a3fdc0051a591fce0028c92851f001414747f1800a2b9a3b7c0050edd1fbe0028bf6812b001404a428d800a0a320bac00502e91eae00287aa8fc7001446c471b800a1c6a3d1c0050f450bee00282fa860300141804381800a0e023d3c00511390e0e002838285ff001417f428b800a0a2a1bbc00506ed1e26002892e85b7001416d4291800a0a422e9c0050ba5162e002858a88bf001422f477f800a21fa050c0050141161e0b38586857b0f2c16a89ad057a2fbc16185e70bda17cc15382a90c5a005c18884650b0f0424298c85915310af616a82bd0c5e18b438f851c857b001416a83cb0efe26b423281a515320e7415e89ed08260c440828530857b001416a83cb0efe069415e844b0a630ba43c482ea857b0b541e5877f057a185454785ff07de003438a87a712ea345429885fb0b0d1e9e12582ea8eff0b5416085e70c1e20ca1e5c80907961d9441982d513821dfc3cd4789851a0ae23bfc9bb0ec72a7400b816700f2061a1e5c2d502e203dc419879b152e18dc1e58815127e1e0444689590ec611cc4cc881e879718dc16a85ff07961e6424e8a9c8ec70adc3a380ed12551cae2fc8d088e53082c1a74687890e1a1c25d4727887e10c2392c0eb15491c8e3f184368a1f143c3b1471f8a1e339a052cc8501491c6648580a48e2f2cac05247158a1e2f42118c23101491c4e3f780a48e23143c51a470f97660292385c8a701491b8e64780a48393072405246c5945e029235bcb6501491a5e3d380a48ca7266c052464991520292305c7f30149180e4a380a48c031e24052431f863e02922fec997014902fe05f80a487670ecc05245c9918a02922d8c96f0149149e29380a48b5f2c2c05245ab968a02922d4c6c50149169e4f080a48b4b2dcc052459b928a02922b8c929014915965b780a482eb05d4052454195da029229fcad7014914d655a80a48a6728ec05245078a0e0292298c95f014914be47480a48a5b23cc052452b91ea0292294c8a10149083610680a48417082c052433f867e0292292c5a90149148e2d780a48a4316ac052451f8b4a0292271c4e3014914762fe80a489cf180405244e18a66029226dc52f014912c629a80a4883f14b4052440d8a6202921d0c50f0e290e1e28785b08423143c108435f8a5202921a7c52301490d2629080a4868b149405243438a3e0292127c5a70149055e28e80a48133143c273409789c20292047c4db0149014628783448083143c29f403f8a1e))) (q (ReplayFast.packedGroup 6 0xf6e25683da87bf12b41ef43d9895a0f62253c4ad094d129625684a4895312b4254405d898e0172265c4cb00b91326264805c898b131402e44cd899a0172248c49100b910f621e805c888b111402e444388860172227c44f00b90f3e1e7805c87af0f5c02e43d387a601721e8c3d100b9126624c805c8937126c02e4495892a0172249c49300b9125e24b805c879b0f3402e43c98792017231cc63900b9130e261805c8c7f191402e444b8896017231ec63f00b918d631a805c8a2b18f402e44498c860172068c44900b9022e3f085f90c1e03443b987a506de0dac0458089074a190453b87f512a227221d3cb5100b903461d583a50e561ce4068827f0542170c3fa40d184721f3428a868b074e017428a83ab074a29ec2de81b50ab6184c3ab878d0bce0b444038be90b6201cc359818b01a2061a395c6c70fea2a1413f89810f1a29dc6a98be28d8f190415089808d171fd40ba868b0ff90e9e11c87cd07520e9c363844308921f9459a87e08d8f08e43e6864307560e94266861107a21caa2b2c4e7067e0d1211cc56504710a462fd81f10e3108e63fa82910ff2298c3fc83a7074a21343f6835106121f8411c878c85231b1c3b982910aca1fd4150868b8ff22f8c32089888acb0e9c1d28ab70ab61fe41a886130bee17e43f683090fc10a461d383a505220c0c1a842918aca1f841d583a505221fd42de855b18621fe2148ca7b07520e9425b87fd02fa0a422b2c3a7074a159434587ec8acb1b1c3b9851509b61fe404783ab074a15944c2872b97721fd2363c347074a0e9c560873906aa0d44181804300961b1c3f083090fda1cac02e851507520eac3fc8565096e1fd42008b1d04320ab2395c51507560e943fc85f70aca1fd42de864310d11b1e18187a506d60ea41d383fb0e561ff43da805d08961b1c212842b07d6044c3db81e103b21e523dbc82505591ed61d483a70f6a1f9421283e10ff217e41d483a5096e29ec0be87b708311ed63da87f88f6f04143ab47b5888217e4599472b87520e9c1d287f90e56017452984b714f6176c0be84250eae22f43f2472b8bf20ea41d3844b0e561f9462e84108d8f14543f283ef09ce125c3c4811305660b2436387f5150a09fc31e82ea8d8f125c31c86c68f2b2c7c18c477b823610aa28ac51509a21fb43fc8a5d0f190a4614887568ebf0a8429f47418a6e1c844654515874e0eac28a43b1986231341d847138e26220a390c321089a1dfa389c8ef0696287a36dc1e1170a2854326828315262aa2145c28b04a51b1e218862f007e093a329c53b11f50456137820e80a30c842fd806b0fe204540f581f300a21e9c1f780ff082d15de559832684eb0b9413a81848acf137c180453f856e258a298c03d011e1c4a287c28b0e36092464344a392ea0d7a15ec33f024d08d61278628844f10fc294405d80ba1e520e9c06502a5051622687fa80bb208402e81d3044e1dec40985f90c2629742c189d107e205140f781e90e42218c07f844d176105161f8823914ba206c2fc86130b06156c113877b056e0a4c0a28235164e00c41ec8854846b20c40658330828b0fc42fc88eb082203fc0a28107089a08d411587210082082a0e9c05d1042089c2fc87410c1e2a1c0e9875f0e8203ac11c881f0bf21ed43f484a30b2a0ab452e86131036156c0f2839b0b7e16f405982bc89471d04075877b0bf21ed43f4870b10360ab40f281dd0c26156c1cd8223035a2db44a0865918da0ad21cdc2cb0b32259c1584223828204f40d9894083a7208402e839b1026089c3bd8293125a274452e8c311036156c0e984f10606088c47541d390420174113877b14ba206c26881d28737017441082270ef617e40eb81f103de07a440d872107e60e6c3af8ccb08320c0c44181d2873703ac15642398bf231ca113cc310ab615fc2b78583103627440f08b4f06062714475422589ce0cfc59e41d3904230c42fc85b1189a15bc66581d284471d6466541d395c2274202ec05d03a61dea02ec821044e017206bc45f0581017611280d71006208440f805d05aa0e6a02ec8230f6a1fa402e822313261774079894314120ab45bf81dd10962dc42c882391479017607982ad0f6a1fa4308860f0bee206c64481dd00ba1e5418784ed0ade160c6a0845b13a10e6e1b2880f0c1e178461a43658bfe18b4251828d05d5089606b874103a600143bd41d381ae20840e9881f109a206c40182250f6a1fa4308855b0ace15dc0ed84f709e60ab44e88023061e134c073845b1091089e5eb8794844b078468c881a83a7035c41081d303c2088e40d888b0f29074e06b882103a6208c40185b505aa0ab406e80f70ebe1b2c57089d10a1e194a0e9c2231005035e4108a8701ae200c0e98223855a03dc07380f90f6a1fa416386a30d4219440fe82b1085a2a4a0e9c1e111ba206a06bc77b01ae1d0440180f3104229bc54382ad03a6010c09e841b0232046c08b8223044a0b2c29880f304460ab43f483650c3a29a4374866d0366089a1b2c0f3055a20843da87e90b221e54113870b02fa212c40d422790421ed43ca82c70e161a8c5b8881a844b273430f86210562166453481c10db5088e3da87e90bb629ac53841d38ef6035c3a0882114de2a1c11381fb05620ad416481130236203c0e985950742318c28d82bf08fa0cd42f68a4883a7035c3a0880303f6) (q (ReplayFast.packedGroup 6 0xabc592834e8097107462988f10662000416582cd0906012c08888ef05060f0c15785c3096e171446884270a8e0e541f486570dbe0a1a088c483083a314c0e18a211a0a25b408885911696281c09584b708ea1fd20e1c483083a314c42587f5167d012e0258483083a314c478833100020b2c0e188ef16d20abc0fe88d1084e10ac2ed83eb15c60f1c35f86f9067616845d78d3b17560db462180250cb50f1e0ef864c850f12dc25f81b708f5070e241841d18a60b2c16687950cce1a6c1e38421084e109408f82af050e2a2c10f864d069a070c25b84bf0bbe1fd423a87fc884319641f58be0878f0b3416586670d36197c5108b3b055e0a1c627404b89060004478833105960b3447d87950cce023436686d10dfe23e415a821d0436047c0258a211a0a2cd44b685db15c616841b688f3078e23d2025c483011a1bfc20e8c530096193421084250bb6177457181c70a9a1682210c483083a314c210834d096e12fc3fa88a508ea1ff436b8add104523e600082cb059a120c47d841d18a60cc4157842708560fac47c8a2091f7120c46e8c5491f3000416582cd101e088446e88f78cce30ba47ac4b702fa12fa479c7f508f612ea478c001059a120c20e811b18a6109c35682b507d623c446587e091e3120c08d842b066a000415a81fb0662109c2ed8ae30b1a0d3c16582cd0d5a023437f869114420fa42ee841d18a608240e088f3167e23c409b82ac91e716842a384f311e61df4270882691e7136c01e87808663120c198811b084e10ac15a85db0a262b8a198c001066222de10083bb10e321c415a43bb890617741dd842490e330ac633433186620f8c000848311a230b41578c67077717642888ae2873f0004241839e866300042418331073f30dc1578c6286630cc43bb87810bf21f62198c3310bf21cf4363880886630cc43ec874686631b1c185c80900330064309408380d611340aa405581fe0fcc0038af51a7a10640c2844d073e05944388330800324e4241841d18a60acc45b86230242047c2ed86070c0a0ac4212826b0a260eec25b80830cce023468287fd0cbe1a441c88357101e015400082088107120c45b8607083a314c311860505660484158826b0bb6109428983bb096e12fc08f808316d206dc1ab83910cae1b2436f847b08020c2c65f86508df702c425b40838106120c20e8c53116e188c46e85db0c0e181421283bb067612dc35f86c10dae1bec1ca85c50b4123c61de8b7716960e441ab48ef8906237462d48e9856e0a8417248dd8906315a46cc44b0829235e31f82e68db704ec36d813c8dd3195c374487b8c7e21ea469c0a90d5d009e3cf80270ed123362ba86b69197077c07782ac8c9f0acc15881170c9d21b615480d702d20282420c2b713b91ef6487822a85171c641d0886d0f79060e22f82ea804f1d64013837b070a060c37e824300f20a2c0198bd4804f143c5ea8027178a0ebe0b3818700e601e43f180d6804f1d6403e818702c6057c37e8033075e009c12e823d07322102464c7cd0b8a329c2df48c5809a3492461cc2113220ad2460c3d10ee522c63208a1b0f3d22a61378210914f0a3414f815f01ad228608180fd0df90d9e1b4839706cd22760fd8348808b0a0c02282209133117c15f48138146204a44bc20117590f6e04983da810f14f404348858bfe125c316488180d208ba43fcd1d0c61213631e884c90f31194253436f87a20dba43ac5fb17ca28c211ac51d046921c651c8ca9002521b605b822a8113139c1f7808890bf0c5435cc6b90d9121765748058890b0cdc1de8b43085210ac02483eb090a216e328865890ab16341a146db815206f2037c06f0db5088e0378222839701bc0e540a580de0292425c06f11910c5e0378316909301bc6a0440980de1022423c06f1a0d21160378d30905f01bc527482580de326a0c9c06f0325208e0378d00904301bc677481f80de212240dc06f19c9204e0378cd2901f01bc648480380de29c23fec06f16611fee0378aca8ff301bc63547f580de267a053c06f014d1fc60378bd28fdb01bc5bf47e980de211a335c06f0cd51f9e0378ba88fcb01bc51447e180de2112357c06f0d5d1f560378b0c8f9b01bc55147b780de28920dec06f03791ed60378aa88f4b01bc52a479580de2a4a3c6c06f10e90dce03783728c9701bc325465780de195a36bc06f0dad1b3e03786ce8cbb01bc32e466d80de19b2334c06f0cd10236037808c8ccf01bc33346c980de1b2232cc06f0cb11d7e0378a128eaf01bc4c6472780de235a38bc06f12811ace037885e879f02441e784cb099a11142554577879a1332233c4490c21118e2ad8b468757118c2fa43a988ce17d21d2c3d3098901be03787f886df110c2664363867e110c1b1436b87de1c5c047857681170fbc5784089867e1c9a043c3d10bad01be3d2836f06d6022404383a907560e94045875f0c8229dc22487f5157a11cc3ab86230b861ce4164827f0ab61e3430989c10eb220b4359885b006601ba3afc75f0fea2f5c3c64773889e13323afc3ab074a21442de4739956e225a18bc1b5062d064e0c9899e847308e44d3419183260642395c23914591a2e1bc8ccc80a31134028428f81220a3a323c53d0ebd191615b8cb4857b111c15e46438a722672263c44d113112b6256864688a312b42284459895a116222bc4ad08ad) (ReplayFast.packedGroup 6 0x46c4de834e839f0cb41f887e30bf617d426f80d989ca1bb2024c3f1065a0c0c2fd865f0e62036406e840f0092073c1b5c7e30be9073e1f8865f0e620d1c04784df007e1bb459e83f90f2611f408d8b6080931e1c28e85ff0f26046c19b89d5040a081c2ce8429027a233c1f5804910b5036619685fb112603640e7851d0a2a22da0e7c3f1092611a43d585fb09be215206cc3f1065a0c0c2fd865f068e115c24e85ff08d22a6c19a803f06d6036437681cf0a622f1c3cd465f8cbe1e7242ac7a30be913e62ad84fd09f221542de465f8cbe256c3cf45a389e22b3426885a28cbf197c3c9804b06e11c0623e8b7c8cbf0fbc220865f0bf6239443186ed0e021e6c68c879c8e03137c2fd83ef0f3a237c38086370892184c27384630f3d197e1a3865f0f3923be15280c08cbf11042fc8b330cbe022a46ec491099122de21e844b0f262e7c39848b384d20822010c01b0042087241cc5bf107216f2438c63f057220723afc8cb120a07645ad875f0e2e02bc55f46778cee0a0c10a86691a5e048415a48658f2a1ed2425c61d0c3e0b3424648418ba60baa21bc43707ea129a043c63f010d1b7e1f7843f0dbd0e4e1c9838f06ad20e605987e8904718ec2654807887a2cca3fec7d90f350fa61f484128ea712c40e146fb861e144a37cca090a8a1e1c0798905147e102c0eb8303151a1e5c64f8b710d911b7e19f85290afa219236dc0df0fc115f60d484a68ad715ac2be43979666022c1cb84cc8da30ef458e89c3096d1b36225814e8d5b315c3f4428f87aa0a3a34dc545103d06860d084688d23025c2ac43a9875211a232fc39d0c25017e02f8ba68ca71b1c3ee410781fe041c384461780d6113c0a945cd80ca2de22e3c8151032279440845a18fb61f5c4f287de8aab17d431883f10949152e40581070e6914ce48d87da8a230fcc17f407b820601ea213c3d301410fa61f9832305fd070e271820b0ac906f608982b481df041c030814c816313341eb845e809b0004139872d02360acc16482cd05961b6c06f80ef0a2201343a6822104e61cb408d80b1027e000415982cd05961b6c06f80ef0a2201343a682b50eca06f405580ad009e170c3aa858d0c36165425881c2837b199c34f82c681630004139872d02360acc16682cb0db6037c0778511009a1d3415a82c90ea204dc0de80af016208843b285c50b86163430d85950a8e109c0e183e90962136c3aa876106ae0c1c289c37d0d9d088631f8744809b1cb415a87510fc2013409f80af04411446139872d0002046c15982cd05960aac36d434b82360f8c48380f312f20ab409e813b004a2d6c1a580a90d65143e22789b884e709cc3a6874f052627cc164884108bd120e224800484e71d44000827309061d9c28982b3024214443b2861f100603e43fc82830a1d14462898767090609cc32082b30242084c3a888df0ec21ebc64487f90146117c28882ea8a271d9c139821300020b2422482eb04fe143c3b2854d0a2309fc46f860f0c221d842f0855b0b8e17344f185328a1f112442885be89070004212c3bb0eb509ce13982011086186c43885dd0a221092139c2130ea2000413987610f5e0eec3ad83e319121d9c22484830a26143c6388cb28a2707f426a8d1f0561143e66b88468907181456e43bb8ece0dc62fc83a684e700040958766839b2f8432c412b8892237a040c7650a1e1e6a000c04b00020e7c19887c50592120c30a827301021d9c14381d7025616d425682e9056e1e0c0f08829109633ea095c1d7106623a43c181e1105208a42fd857081030e7c19881050906000409781710316012c1fd87c50592107409580a316d202041a087dd077e07340fd82af084e0f842ed8ae30b1a0d5c18184190bc615520e6c615039902065cb84c715fa0202095c483059a0b2c1dd8795011a1fd436686ff025611ec3fe837107d22b8c6828b3f0b410eee1b687f509750e7e198804b00020b2c16684831016234415782730ca60f8c1dd8483166a1f14164861508e211ac1cf878d039b073441988e911de1e0a0e6c5b51a4e12b40e687828777181456e8ae2873f0eec19d8ae30d7e181436b42738662012c00082c9073e09cc41988e90f050eee30b85df0776152a215c72d17263312198c04b00020b2c1668483083a1d2408d89df0d5a0ad4213842b101602340fd83e10bb60cd43488ae30b1a0cc4289834708ae197c06e82ad042e04f232fc415116615562f0835e8a97152c19d84218d821b22198c48302361ab421582cb059a28841dd851310e109ce45b80008223113441c404b80020b24241804b022209cc3c086410a9a0ab414380dd0e9a1b2c5708beb149909ce00082c9066223c408882730596120c36384210aaa194e1b683e30806269468244218d8e10843b284730aab202400cc5f90031108615b802d85ca0a34453815f0aaa0614016818684e710843a3411191e20cc400082cb059a0b24241841d0222028c46e83c30b8612fc2e2858d036e156c32f86530e5a184c2f185e70bc20afc40382730c01197e0008483059a0b2c19888f102220db41e188dd0b8a156c1ca85c30c2e012c61886130eee17dc1f188d108d61df464485df023e1fea329c55b056e184c17289f30bce229c3a7454d8c82346442b87ea88432f5c39840d381a627aa1e3c1f30ca50db637d84ba850f1d4c15641c383f6))))) (q (q (q (ReplayFast.packedGroup 6 0x20945f9894306da164c464840904be153a030c79d11be1e5c0b8879d0f0e184403084650c1e179c455806680c31e743c38a03141e1514412837d0fc9001e3ce80bf0c22156c0e18791083a02fc030874f02861cc410a800709a213cc0eb84f106260c3c138876b01da1e1c0ee83651466101434a846f10921e7a1b2c0ed068e1e1c2c287f103f6081c3cd888d044614f436e400784e21dac20e80bf03861e44030874f02861cc410a84e909ce0cfc258895d0a521c8c43780070552035c034889084e310740e1879100c21d3c0a18731042a09be076893e842b1e1c3cb83170255050e05f800500c2070c05f88df0ed61d3c3cb8c3f0f21018605f80610c1e179c0a182c912f9050e5fe8061017e237c3088d0d03861e5c0a1873111820fd41f5852910861daa030c0610e62085405f88df0f2e070c3c880f3127e1dac164826f09920bac24c828c84df070c3c880bf01e6237c3cb81710f0e09bc3cf82cd058e1a8c34f867d055a28fc0ad87cb16e109be16480bf11be1e5c0e1879101e624fc1b2876a842b018439880bf11be1e5c0e181438f2202ee0b8878700cf03cc15982ad022e351a030c0bf0176050c03082b707d6185a030c2150d960534033806115b1050e05d80bf11be1e5c16482e905d60adc13f876b1976257429440bb817e237c3cb8113025202ec15b81430ed61b2c50182b305920bac308827f0592154c2a88cbb09ce0cfc1af826f0a8209c205dc2ef01760ba414681550592085218fc8a705d5070e0e182a38bf21e720e1c0bf0c1e1e7205fc0bf0f3e18dc3ce40bf817e1e6c320879c817f02fc1bf40d9969a30740108283047502fe2fe86150ebe16d425684a309ce0cfc0e180d9063e02fc151431f867e139c1fb84e50a5215f421842a38ebe0d9c0e1833f09ce1bb4391831f00c617bc2f9836918f615942d383df054614645cd436783860cfc2738603057a01ac15b86ed0ffe0d9c1b48bb507bd036619f85550ad6238c06c44a3886e165430a875f0b6a12b4109841d068e1e1c16682cb09461e5c2fb89511071128e2ca84a3126117f63af841d068e1e1c1bf82130a7612c43cb859509a220fc21b8931059a128e19c88390d8215742af882f1422181c52244378b2a2ce41598a050c450dfe2da876b0946210c30a833f09ce1d7c1bf82d30566044c21b85fc89471dac30a875f0b6a0b241bf84a30582103c3668433066a10e2366c1130af5128e2f685f30af62d5421c437f8ebe139c19f837f0be217cc1538bb70a52103c08982b5058607ec251437f857e0b0420786cd0aae0dfa3afc4490f391b7e0de85288d9b139c2188bb70bde0d7c362cc33057d1a562218497073e2212122c1b1059a091231ac4e918d2221a2cec44f02a9162e0da89248b131e6c3208a0f0c1915ae1f78225191a15520d2c1a50949109e26484cd0936109a2aac4e70dbd11462e281b7035e1fa21fcc64d10c90e960688d12873f0e9416d431b941219346008caf055908ee15a82b1033219a432c86950c9a2dc411d42458232065c243819e83ef0b2449c406f83ee1cc446580530f0e190431b879b0f3e19bc1228797184207f403742458f0e28e42fb800f0c261e442ad80f30ebd07de3c380290f221e7422486410c6e1cac3cd879f0f2e0e7c2fb879318b2184c1fa855b168e023c27385f515c2040c3f1407583b62c5a02dc55b08cd00a602d82b70ed600a4082865f08261e2c18183210f2e262c27b855b18621e7202dc1050052197c209878b06460c6c5ce8ad88053113432f878a8007137c01484df05920bbc1598113029e0ac40fd800317fe1e7422f844915c201d41fc805b08a2280c60982450dd9000e16484df17fe15540b8800300530b242b5400380521e1c3c880f901ce117c03282c70d4e07dc0df80028aab137c2aa87910b1214c43ce458985920b7c2b5c2b30226053c36684410f26000416a879e8aab137c164879d0a62112432082df0f360acc156811307f2075c0a5878b00860ef41ab830318d22a346548ae1140514c646f898109fb1e5c49f876a89bf0b2410a82b701ba130e15882ad03f6075c214c22b065f019422f4215820603f4376810501ba1dac49f87970f3a17dc46f8ca90892190431b88430f361e7c00082ad0f260ac448686c5042a1e2c19783bd14022a9a207c1a510f10fe608983eb0ed60fe43cf80010f26111c0a7815301ba010c49f87970d8a263c4218903043d0fe631b82d505d10fae15b806b02a6111c3c980010f3e18dc58d858a873b16f413287e8872f1fec3354217842e1a3c32c434f8cbe003c3cb85f90c1e184c320879b0b120e741cb8635100e1e7c1a78792872f0e7432f87310ab60d1c1de85bd0b8a1634132839707de216406e893f12d62ac43f443978e621e4c22b83311272253c208879f059217bc2f9887f0aa90d3e1988448839f10f41cb400f801e1e7c4e3879c81ab137c15385f4801f003c3ce81cf0e9e17ec274865f068e30c406a860f18b2156c1f888eb09ca2f6c208810909861f8c3768b4708ae137c2c341cf8cbe1cc407585fb0f0e1e74688861311be1e6c2ad856b0892116c1de81b512d616f42e28141107a355a024c491199e1e22007c3270f3a073c2f680490f3e17ec32f8731068e3444309879b0ab613f444d834f07e20d1c0078b47087a12444f4886f0f110d3e27387930682) (q (ReplayFast.packedGroup 6 0x278c41488670402146c26c87b90402306415a811b0946080415882c908922a52251cb8115162c02242c74913c60da43a14463867e139c6958344850b13442ca8931107e05d419c86c30d821a7441785bd0b7e0f0c14241e381f2078a02bc66100ae19a46118952884f17e4201c4630c2506ee1de866d14321e343448b3f114a06ea1fec44907c21d1c399860f0bf217dc39e874307fa1d2c20184270e7e1214308855b09460aac6448a4112fe236c27984d5108d128e1f182ad10062b3c43e44858e7a0f8c6448733171e2e1c156887d14e611bc0bc81dd09da177c302881f08bb047c066442788061cdc22180030c22160c2b788dd17f5100e30785f70e8617e466e873c87fb183c2f088950926000c5e186110b062fea1f5cbd700050f861cf83df8c7a18421e4c639092e08d21d9c57f00050e7e2bc8002872f15d4001429d853a000a132c5c504ca16f20f8c539177d067e29d81f10195065e24382cd15a2065c0c8819e871b0ecc001437f94c20004224437d8c7e175c26584950ba50da652e800283db07b4001430189c60c021b3c1f100050d96456821086c32f9c1b68668869f26c4001434b871a000a19bc2cd0fc20ad2198c20110ce0ad426c8716863f0cdc57c89d502360814103848486330a6c00142e1873e18b2151c6c10cb109c640a89250fa5085615b821484bf1344184830f0fe1085617482ef05b20a320e7c2f30d720c620dbc65102421962095c12b098105d62408b288257117425f40bb88d6100a037c40307ce0f9440f402984d61c5a007c3310e7d001e1e085c480071e74001800706e21e42003c79d00061124308855b02561e5c014800703561e2a001c0070f1600a43ce800f00061e442fc895b069e1e7c1c282450b1230c44478175077a156c03782cb0b7a171430d86ac800700a43ce80070f16000c3cd864111be1e5c42881aa8007001c3c580290f3a1e1c0018c5900cf1fb40d54003805203cc05d89230f26000c3ce80670f3e18dc2ff8b5880cf00a407980bb12461e4c033800e8177001c3c58029077a04bc1fd845901e61e7448b892b132612dc3c983e108fa1e246678c588053000c3ce800f000e1e2c39881b7005209fc17282b700de1daa014c79d0e6206dc22480070f1619043cd83bd0b8a156c52d879d036e18dc3cf86410f36001c3c5800f00521e4422483bd0b8616442e287870f2e31a411c8c890abe2b4c15581dd147e207a001c00f01761cc40db82df05c2000a0dbc0070f3a003c01487910f16237c3cb8c6910a2336205dc2c90176001c3c5879d02561e5c22486110ab624e43c981ab0f2217e40e741ab81e62fb205dc2c90f3a003c0ba879101761e5c46f86370c821e7c3cd800100ce1e4a05dc1750f2202ec00741758f3a001c3c585f912b60d3c3cf8385147200042c486130f2616d41de855b0aa2154c12285bd0b8a2d1c158826b09ce07ec1a4835f0a860cd41098af90fd1003e003878b001e1e443ce874f0f0e03dc0ba8731035611cc10a86370c821e7c3cd83bd124a221c0d781b7147e250c1828b4b0c3e170c16580a70fd10856003800f0f221e743a780f702ea1cc40d5863511be1e5a0d5c79d089204ac00284fc82eb03dc003879d02ea17dc3cb8c690c6a101c22485dd181d05d6003878b0f3a03dc0ba863508e6162c3cd8a971a7105d6003878b0f3a11240958ceb0f2d003e3a7879d0546001c3c583710ffa0ef45b582ad001e197c398400f800e1e2c3ce837105461ff43c381b50b16003c392883d172a11b43cb8117069e077434d41438dce06d441e858b167e11b41cb848e801f001c3c58a39001d001e003879c80c325ac09d88d30279001e003879302861e4403080010256112430a86110ab605d43cd8d0d073606ac3988939059a0d2a0d5c44f0992133425583b503562a542e24175800e1e4c0308001025611240a1879107a205d43b9873082eb24e448282c904421faa030c17500c21e7c31b81430f22001c3c9860f0bc227ec398844f099a109c1e482d70b5a280a0bac0610f3e18dc24988df0c2234341e8882280c31e7c31b81430f22001c3c980610bc217942fb879718a21d3c4fd87310c22156c10a8b671a1a05d42e988db055614c210ac55b0c6e283c10a858d0aa216fc501827f0d96137c17542158c5218ac16c84a4831f11fc6204143800e1e4c2fc8371000201864ab879e800f001c21f87910f3a111c3988443083a1e1c030874f01921e7c2ff863705aa1e62064c1b508e603cc18b8905048a24fc4ed81dd147e2fcc54184c10f9a19441e1839b0cb10186003843f0f221e7422387310886018431b86410f3e1e6c033c79d0f0e05c40338797195203cc51f82c70d52032436787e514ea1be423e8361140503262a286050b22280c30e847d06c1019e0798a3f048a24fc03387ed193e0b2c16388390d4a164432b406182e2001c21f87910f3a111c398844311be1e5c03080f30f0e241464f8a3f01922fcc6a340c9920a07740f280f30f3a1e1c308855b170613b41fe85df0c1e178405f8605112a1e7a05fc81f0d9e1f2c34280c9031e056a030c0f30f3a237c3cb893f02e21e1c23e806106f20e24308855b141e25ac48281e503ba28fc5c184ed017e0ff42ef860f0bce050c0e1c81f0d9e1f2c342815a82871dac302879f05aa0c7a05fc0f3170613b451f81dd03ca) (ReplayFast.packedGroup 6 0x1604001425d8b06000a12ac255000507d612e800283df07bc00140e183ea000a064c297000500de14c8002803303844b04017906600643a380170eca084c01b81b501d60ab40a0801d019217e440484731505032600b876500321d1c01b80eb17921f041c980c9061500de00b844906c620544ae80190e8e0a2c01b88090eca03b4199813b0226000c38588270c22156c50781ab092217243ed433380321d1c14580371012005c3b280ed089205f42058003111a1c2c0a388270592117c18483330fb50d8e00c8747006e202400b876501da046c1f18a6b02750cce00c8747051612c403483d301820ccc1b1893910290066419828b002e1d9400c8005101211241bf80f7102a221c00183030e16180c2998826851720cc00c8809111a000c41983c50e8e001422482b7002e1d9407b8473055a221c20281d7004a0f7c3ed891d104e2a5c2fb8bbb051609521efc1d7111a000c1e28747056e0d1c035819f0456209c0fd81dd0b090f1641983c507be0e4e41a895b07250f7e41a85e70bc2298416a8714878b04bc00b87650f820f142fc85f71012209c1c38c890892000c0a383cb8592204c22f43c5802e1d943e083a7070e0c2a1c9c3cb118d0e1e00080c886c31114264402d84fa0e1a00bc833005a1d1c00c880901e60ab4001883302e21f0452e82c7104e1a8c5b880c30eb21d8c00b4353905a000a05fc0f30bb618142038a73004a02fa13ac8030db1005e3ac8d1b002d00b615b827501ba0ab40eb802d05920ac40fd842905a60a321a6c11302520acc1468a4a84eb09d4197c2c9065e2ffa04dc2b701361fba19cc441067108f611e800286730fbc599886307460bea16ec487140d085631b821483d3354c158402b8bf20adc27480030d8e07a4135802b183d07a60eb81ef03d20ab4441851110e500ae31b85f9056e13a413581fb07420ad42e385a104aa044c1f780cb0ab6160c0158831082109ae115822d00d60102129c26b04da0ac210ec19d19fd00861008021127d014629d805082e7094c00141598786170c05784bc818f12043038a570d0e0d8451f84bb0cfe05cc063815882bb165401d41558c961bc42b140a58c0a2b0a04fc7f5015202bc10f40478e5a046c3ae403b814a011c01d809f088a210c164886702ba176423e84970932187441a863f10810296023803b013e111400189e31a06057424b80a5089220da052c445014a20dc24b84c8814b16d4445882b110a17fc052849705b60b5c16e8629098a02e438f871104b1033e0a980cf02a9029617782e905320b6a04fc03b13c60294100809f043e0874096409f814a00ec023812f04020ce428d809f0b860d3462786d307890ce601d89e3014a04b413f88430592080417584490a2a20dc21c857b0846318a096c817102204b42fb84490c19027e141809e843b0a0442182b503320a0c32c821d19620cc608f8be085db17ec2f78b270e4105ae00188430592215a052c03b008e08040528817106618fc59b88c10fb90296052803b0426112401b880902d6237c41340a5873e00ec1ef402183c2008405242a38eea000a14dc805102220a445e876084331f3c25f403b90ce13644218201056a06646588047025e00ec0eb821b05da211433d82191a5e031415642198332047c151403b8536000c0e6886709b2133c4218201056a066428d8cb1008e04bc198803b023e0a8c10c821a8547098c14186590ca20084676403b84260d4c13f8263050619743618339068e0ef401d85bd0ab6097428286830a19086643384d71086080415a81990a36278c023812f0546047c1a982630506086432e86c30dee0ce41de85bd0726158a1a9cb1d0b860ce41e186c30cca313a151c1df10ce135c26c88430402278c6588047025e1934151433180062974419429b839a210c10082b5033216d417681d71a320a6a176c21b085a098c47b429b800607342ba88430592219c2ec8201056a0664658804705360974175863b106e00040ba861d0596205c23e815d0882202c053876700f22bf2151c2ed04c619da0e6c9e31052073430a89e310860b24100886709ae0ad40cc8047025e0a8c3ab82ed963a087c2df85c3015a0e3c62785630daa1982151c6370402209c175827f0536262c10d41cd93c6210c164886709ae176410082b5033232c4023812f042620ac02581750c3a0b2c408847d02ba110422388050fae029c0e688270c82153453282ea839b2c746938bf10fea3272023c201056a12146588b15039a146c60c811910ce136442184a304c6137c19c835300a6011c151893d004a0cc2023c2010946098c08c82ed06721afc361864d0cba011c0108ac685db098c08c835311ee0a8e05782ab1225073617684a50f8a121410088c50546306415a8b8106a6046414081cc894b0da425242a38402231460c8cb110ce146c15a84d909460ce408c82810545138e16484ab800618fc42b42ed8402121410984ab0f8a20cc433863f09b23064421851b0592128c13f82b905d912ae25285f709562134252848504261f6c01d835310ce075c26782290a0912ae25285f709d2213440a8443089205742488a0b0c19129624284a50955137e35f86c30c9a19740108a168957278c41483eb104d129610084a518320ad465888670a36231408d811909b2128c140865906621b040238339043a0ef40128356894b))) (q (ReplayFast.packedGroup 6 0x5b2001c1fb000501860358293056e12c42b1805f019e1bf202bc64d00ad013607b8a3e808f0fbc21f8b74801b00343ad82670ec2011c3a687af00c21da4026875d127e03741f787670bf208d2101c2e309ad01863b3800d12b61d6a023c561001a1d6c023872d056e01842a283df01e30b2416a845f056612b4089831080c3011c3968213001a1d6c2fc821506e21da4026875d0c260ce42ad83c90ac5011e133876113b600343ad804700c20eea023c0f1008d01862b0876504ce084c3b0800d0eb61d4416482d508be1da4051804d048a029464a83cb05620acc3ae8113022e0fbc1138755077a0e6c2af878d0406207a023c561001a1d6c14982c30f8e15fc121823f05820aa4382804706e200a41948769009a09d2023c2c3047e0b041548705048608f42bf85f3025e00343ad83a304c61d740238457009a24e415a832304d21ecc06e806084c717cc006875b07461584149843f04c627fc1ec8469093e028403887ba84c7137c3b3426185260b92078c213001a1d6c13085e101e2098c3b3888f0c2618dc2ad8769079315843b282670ec21d440268b47050909861308263801a1092130c00d0eb60f243b4895b0ecd067e12985bf04c2098c158408d8fd2199c04688390b8a1ad437f83b9033d0f26097886f0ac21d94109800d0eb618540268245081e1d741f7843b086a0cd421f8755077a2be41cd855b18621d9a1cdc39b06db1fa42e2431188960adc0e942e18606288c27c416b8c7e05aa16dc63f103909d6403875c84e708fc1538899006e09520b6c4c109760e2c23f885e82d31974377407785520afc160823d02da05a40508411051a01dc0fa426786d21d9a11ac613129610620e3c3970ae1067e18a85a2831f0fbc11341238526067a014c2d50a2a18b40148986815312c40358753057a1e9a006c00d0ecd00a624d83c4801b30a40068769031e00a43a8893f191203cc07381c705960b3409180a90569048e0f082af0246308410d867b015619b20e3c2b1015307f458b400d831e1d7400680f101521d940148c290ea218cc2d283c905920b6c051893f1912078415882b301ce20840c9cad10fc1063e00680f101521d9461480290ea201343b486330b4a08d416482db08fa028c468812119121fe2078c51d09ce1da4026875c815300a4614893f01e61cb40f08a4101ce3224006875101521d74139876901e203644bf8cd70eaa31040c7844f08fa0b8206cc1e109aa07f415881c704ce03620c7c18f103d03c60148c29127e03cc39682730c6e1da2054c02918520784109800d01e2112411c80a90eaa17bc2f985e507ea0fdc19f8c4518660d7c2ab858881e300a4614893f01e61cb40f0800d12ba02a40788cd70ea903c6222895d067e0af4294843102260c4415982c9114502a649f80f30e5a039c0f08c89001a08e44108755067e111c2948431022611f415a82b309760db40ff819280531d3401480a907be1d32054c74d005202a43b286410e8902a639680f3055a1d343a880f10ec2322403382c70d46198c5b88117003204ec054805881e300342724029801a1d4416482d508be0ac4159876901460a7c0fd81130b520ab40eb852d056e1cb4014876509c208bc05b839f03e900a61598119056207040528275192a02fc528861f08e203c4014452d801a1d442968b9104561d8427084b100ca1d943aa80670e5916a606e80f317b21cb22c4c4df13fd15861f5876686e718fc460400d8ece309c00683eb0ec9012e2b083730de9003600684490c6e1da42ca81cd0ec2003431b8769089227940fd85b50ea21d340258285068e0c2451583bd0082075c1ab82930db900363b085890e9a0014396800d09a220fc3a885a90ed216b43f682b3059a20e22d6c75102321fb441c45a98526261a006c58d0b2a1da40068c110eba011c67445a1807616e446d45898ec221444c14583918a1c5a2c0c3bf1512285413088f68aff179c16043db87b61742151c1ed0545115626684cb092211522bec51f10f515ce4588836879b0f342b943658c7e10f446e4033872e0d3c2818ae500661dfa119c365046515e600b878081cb0f9c0728404882b129c21d406f948213dc48c84f50abe208426a806e87d30e1429841e987d21052001c1e9000507c60f88002833f067c00143af875e000a02fc05f000515d646680028adf301c00140118022000a1d8c3b100050a4614880028adb182c00145078a0e000a2b5c9b7000515a637180028ac716c400145559796000a2a7c6b70005051e0a380028a9b309400145458e0e000a2a0c5a900050b4616880028a67343c00145318f1e000a28dccab000500e601c800285130a2400145199932000a27ec64300051396385800289bf313400144d79942000a267c91f0005131634b8002894b1d6400144a38fee000a195c32b000512662b480028483090400144859786000a21ccbf9000510a64dd8002852b0a54001425b84b6000a211c8570005104639d800287bf27cc00143c58e36000a194c32900050e4e4ec800286ff25c400143639396000a199c8bf00050c2e444800280e701cc001407180e2000a126c24d00050946128800284930924001424b8496000a121c24300050a662b78002852f15b4001407980f2000a11fc23f00050a4e149800284af095c001425984b2000a03ec07d000501de03b80028517) (q (ReplayFast.packedGroup 6 0x222206c40d0ba9072e0e584f0858b0ca426440b9858a119426580b906fe0c8c3d5451f80e6003228ec0730315092600682490585006e011801b1279146e08289328a2f08fc00881670589129e2988510844b0fbc0c78089044a06a464684a6862306a4253418780fa07d2016c4f9005a13920b8c0eb0621043e0b8810e80ff05c403f416f82e205ba085c171021500360c3800c831306240064185830a0032039c073001901e603c800c8207040c00641098212003207ec0fd00190406080800c80fb01f4006416782ce00320b0c1610019057e0af800c82cb0594006416382c60032256c6150959129e30a84a68953185425445158c2a16ca013c631004d13e6314802689cb18b401344df8c56009a26ec62f004d126e24d802689b3145401344c38a42009a250c4a1004d0b6616c802685af0b5c013449d893a009a25dc523004d0b5616a8026849f093c01344a58c4e009a24bc63b004d125631b80268927147401344858bfe009a0b6c2f302d909ce1658c7c806717ec019422783da09ca05dc3e50175007e00f885c81030c6404040ef8bf6089a008c2a70021021e15080868193113407740718192146a01cc07100710eee26e83ba83e30e5c0f842bd89ce0af20f9c1f3190511fe00b89b4848f02e4123414585da0512235c493004d118e2fc84de885700342158ae0879f03d4071881e86f717ec1bd868a875f195c304438f89b2145a048c091051a01c40f781f486db0e8412b435d84fe07d21adc0c909c2017a1a9c2430d210cce1c5838f09ed0ca624b8026842b120c41441bb854218fc4c0400380060ab20cac333004d000e0eb806b056e0a4c001822a80f71d0c1de87b9042a1df403d84b70982065419482c905aa009c00080a50cde05740dd8671060a289a194c3bd098212dc0ca877d0652196463c87f486530ef43378281139e009c28e86d080f71d0c10a877d0f7211c4239800d094a0ca41a9856b138225f4381807b17e90d4e16482d5004e02940d3866f037508561de87b904260d4c235847110520f7c10a82c9004e02940d3815507350d4e14982b704261ee425b84c1032a0b9416482d508be009c03280c7014a0e6c5ff815501ba29e2125c0a308be0f7a0e7c3bd0b7a099410982450b220e6c1258b6d03722eac4928b950722073a125c0d906d900a6125851d0051092e41484490426183c2f185e70bc20b442a282b906a6003407b82ad03ae0d6c0c188990496119a1adc44907c200dc17584d7059216cc15881fb06920d7c2a1835b06ba13321a9c4490c1e0ebc2428353079e2fd2063c46b018d115e1f888d888631f8410d418b831600321edc63f06dd0f563208319073e060c1ea8c0887770a5c2b7437d8c7e17ec32485250a3e0c9c1f8837d07ae172c05084950992112c15c83bb11ad045608a83db041d10966198558882b000440b440f8bc6118c2b282c90d8910061f087dc87e717ec476434b864a0d2a1f4c49106c10f2608d88008777125443543b18ab606aa1a6c70f0e52139c1a0432985520a9c19485e7069a0e9c39a434d854e0ca415483b10e6a0d3437985e70c1e184c31b855b004e312449f8c8903c22d3c073840109e60c3c06387fa87630a9c19482a90bce1c3460b876e869b0aa415383290666009c000870905520a9c19482fd070217cc2f683df056e0d34169841486670b541ef432980f230e2191c28d03de05ca171c3ef087e2f32113c321074a0a8a0d3c21d03222cfa0a1c9f7058a0b0c0d38aee820b04140064047801a14443f940278f92009c3a58573106a011c113883705c603cc4828a87127e075c0f287850526019c3ef81430bc6178416884d70b66051c16483cb056212c444e4311835a067c1118b6d0d65050e41b804702850b8e41b80471a5220320a1ca870c1d01861b3852e80ab0ab40da8141003a1c9408b8d2312d6077413a8b710c9a195437381430cc208641e18058808f009c3a58573106a015441b80470f92018452f827592d60ab44ed80670fda07740cf80d90e2e099e359813c81b306e45b6841a80c3009c3a58573106a015441b804712d620341b48c311056156c4ed819f00c202360dc8b6d0281018604687e912ed015615580270e9603cc40680dd106e0da441585f918620ec42ad8c74808f009c3a587c9119600ac02386510d46015407582c680ab24fc113404781be045c5ad82ac805707640fe82ad15760ad2013c83714be011c406802b0f0a24fc07b8026808f00ac3c280611056078441b85f90c1e0ab406e8641106a2a1c023800d00aa34f42a686fd00fa0fa45e288eb191a113463b404783c229042d082ad0f9205fc0bd80f501c60364492865b0fbe1b0c023833b103225b441e881e805700ac41b4263864a180a0a2c5fb0642051407f83f3160900ae0158a870009097e252800c8153111c27380a8846b01945ff4227905601861b48836805720dc52f8061001a084c2b985790056203411a87df061224f40218226846b0184006806b044f0adc1ef82c905622ffc0fd833311410186015880d042615cc2bc8c8909d21f2407b847318a2221c5c582ad080a206418181dd04be180a015c027106e17e43078a6105260adc01587df077a0b945b582c9098500ae41b85f90c1e29843208293056e0fec27487c9068e1134030802b000609ac0eb82ad1482220c0bf80f502f6) (ReplayFast.packedGroup 6 0xfd424e833f087502ee18480bb15be11c40e543d382c206120c4c16703ce062403c87e280ab03ac02a43a78bf2085213ac0f304e90e7612f873501fa0aa40f3438f873a17120c8c19f03221fd211ac25d04690836249820c868b130c1a9433981ee0ab2197c16703110b0e28f8a430315098e16a826309b20bac1e2849b116a13920e9cbfd03a5098e131815385aa0b0c146849b02a50b0e26c82ea857f0a4c175415389b2054c27285ed057d0a6e24984c309bd098e3c184d905aa0bac1e2849b09ba163401d849309c9061e26c849305aa0bac0c383c480530ae40a3802905dd098626c824d85aa051a0a5c26302960282125c24f0a9d08d614c8a4c84430ff43a4420b812e0cfc10541cb8612072c5f641e784c6052c130818a839f125c20681ea835f12dc37381af091d000e0018828838312ec0134187893613920a9c2d5044103a626c82d505d101ee16482350a4100a616c83c4803b03740c2400382a600a43208827089212543dc8003036a03ac3928141022601ec1098001070e0ab408b8811100a00740f381c101d2063c2ca838e81d300a424a84490f72000c0a9807b070e2014618855b036a2dec3208827039e1f5a03dc0290892054c00181b5092a2dec3208827107a1ee43be8387100a03ac01580e8800700a424a84490e86061c3be80011022054c3208827000620142fc844100f608562b1833880f710dc16483de80071d0c07b824b00f6000c3eb418780521904413849502a611243dc800102ba19bc4088187100a17e423183ef08820c045794187818e14b20adc5530aa2169a0a9c153100a30c423182990429054e0148449092a054c07982ad03ae28fc12287b9058e1a8c34f867d02b61f2c5f0877d0526135c0c38bf5076e02e4309418784ba061a0a9c24d02a60edc30941538052112424a80010e860a6c4088641104e004416386a30d820b0c3be82b707be092c164845f00f60acc03287d70226111c0a942c38052112424a80010e860a6c4088641104e057419e82c30fae0af408187028587253403d424d8532097410acbf50173059c28f800d08be09341614029868a00a43a1821501721ee41c38611053209742218bf4842b00a43a180b90f720854447832f10090d164478804842b184414c825d0c1e2fd40c1c2d502ce15fa014c005005102e6308829904ba2fd41d385e1068a184414c825d17ea0e9c014821508aa01a62f285e70526051c0c18a1d01720f4c03484ca88ab00a41f082150c220a6412e8bf5111e30143a18827074e0a4c109855b073f223c1db8455030606b41da80a307350d16235834480531df4308888f100a0e7c29880f3152e156c3dc88cb055a07645ad81190052285c0cf81cc8a63184414c825d17ea2a5c2ad874307d2067c308829904ba2fd4447880508b61ee4221852d814e128610e8cde88db03cc5a9805312c90e7e308829904ba2fd4447880510220e7c6288443876e183a21fc4a108ca0f1428f83f78a420baa1dbc5e705a2059c28f80d6873f1df4014c611111e201454b839f074e178416880290e22057411ec23d10850d1616a84e4839b1e9438b88fc81d306d407487b91226285c09d8bc912d61f5c08981171022164c0e6818e867709cc47b42bf89ba0afc272871f09250bfe03e818a8583058c0c440d781ae057c050429f853e1482131c2d904c5052e16b814a84c7057c160426180e6028211ec2c909bd07ae249852103d508c608d81130f8a0abc100864f0d7e205c0c7833d129a1f72106c24f09bd082e24984c3084a0d7a0f5c24f092e137a0e2cc511015040e03c8103031505163ee82130f8a07140a28748838b162c0da80eb0e4a25ac23a846d172a050408b8727009e20fc3ea87e90f1a08141c7854710ed052e11e82be828b0adc2da8545095a0b54130412580122d244548ba280c31e0c3ee88290a76051403081eb0a760492030c08f0f061f7429d8565102e1d24030880b07c6046c15a89df12f20cd419d83450d86124c3498939059618640e28208828b20a43c187dd03f6083440b8231028a07ec03582b502260adc0a94145841607ec131814500d6113c4058c51056e0ad408983b70295098e0fd823193aa1d22106c8290a7616d43e282310e92098c21f844310160cbc1064263811e082c13181fb0dbd098e2f283f7078e0bfa118c263015107ae035844f056e167430b80cf022626f41188b4903d61cd2092c08f0aca205c0a2806b1016000424982b70a7e3144118828d0b5603f409243b782060e6607e8734841b1d24105820d03f6023c15a82b10226046c16488170b4e0cfc1db8735078e07cc5d285e50aa20e642e48515093a2a821dbc2a902c60b02197cd17062d026e15b82ad01ba026c19782e5051a057c0c2432f855a037415b832e813705443ee82ad056e038c07a80f70526202c2a2852d02f603740008b6b16f6205c1db881b0882026c1f783030c8a105c16880a082a30ab406e82b700d616740008817088e054408982b503f6151432384ac8a2f01cc03c845f08521cd4154816301ad0f76068818b030a0f7428b807902c61cd2296c1bb01e20b92294ccc903150eae2fc8105191a14c2180c3ef164e0c4404482bd09ce1f8c18083aa8a4b0a64618452380761e0a290c2d905ae0282265c24d018106a616a84de834306a40d04225887e0892188c18f0622)))) (q (q (ReplayFast.packedGroup 6 0x77416381c3017e1a8c26989d716e102a63a487370a7a0f52040c01b0002020415b83eb06b6205c05487dc81030adc446865300d614f41198d2105ce190404041198cd21964326868f0412306204bc4b10aca149c04b827d0a29032e2d3815b0aca09ec28a40c58056232c1fc407b862201ec04440818036000c11c81510fb901ee232818480b306c40dc84b5071d011624b881c805b0204175402183c201ea00dc263000600b402c801b008a008402ac0eb127d00863a48021092e20cc16a842903c229041fd82ad0b4203d4071817f02f624943ee8055102e20ec0b68119103501561f7818f057a02240948735093a2c9c0b7857e8043008402a893f02fe05ec49282d5041a20ca02ac49303c21f143ee819302b220ca010c74909a20804010889704ce205a022c02d00b2006c00187c504c6011416a80c5092e015441940c5857e1e0a022c02d00b201143a440ad8962032a022c02d00b202b200dc003005a016400d80c5008904661dc8c71098103163a48b850f8a232c0158b16808b000c016805904c6006c3a48121092e20cc3e289db018a06341de813d01be01140ee864d0d1a046415a88b30565046608c8134808b1f141de813d01be276c5208131056a0acc5ae81fb04d20b240228925167e04ac638821d0f19011606e81b1026e058432e8355008a291a098c3bd0232046c0998131127a04ac10c83070dd104f64ed82ad12d604d409e82b505662d741348216826b077408d811716e2193437386bf04320cf409a8354831b1e0c3ee84b108860ad415981fb04d203ec0c6813b0372079a0c6c29301ba037c0b0813f008608bc2b481ef0e6a0bfc0c28165002505863e281b903620bfc0c581850cd22a8403c81650c9a06fc39a40c5805a0164001801b0e92098c09089db092e20cc3c182930f8a0fec268883f018a0d1c18f8041102e0fbc0b081d703ba0aac03a81b90e2e04f465182b482c312141a3803f077a134441f8883055a290406f8161056a08143f381a502550586089813112750316268883f13b605840ee818d032a03140d2c1b903620ff20cac1310189063603a81b90e2e079a0b0c9db11b6220c2af82c7062a1aec353412180360932062c9db03ba0aac03ac13b022e1c5c328808d078604ac417402381be25a200dc02d00b2041403a87830006063424b883303c20bfc09787c507f6098c15685a10926008c2a187dd0036058416480c5056a07ec09080fb8926025c2618348818b0abc0628199043603ec422867482c30ac459782b28047041403a878303c2125c41985a109260ab417f87c507f61134461819503f607f40ff81a5102e008c02281219542062c0c2816100e611940e080a0808b124c04b84c306be009c19a8cf680470784520812f02260314090814d0ce6010c011804512a62d3c3fa86690abe16ec09586d6834b124c044833f094a12741af809715410636001802d00b2041403a8783031a0b5408282ff05360bac55083d30789065616482d905ae0acc5c68cb8831b0784097807b8e26008203ac2b700f60f7a02cc495111d00b6001802d00ea202c0c68749187e098c00187c508e6322434081b501ee221c482830903ba0c6c0a081ad009a01620c6cc3f015b06543c1407580ea02b20c1c3eb0af102b624a824c80eb00b40018075092a098c0f083390f5a02b424983eb1012056615682d501ea038c0bf8158815b000c0f0849500760a7c11e4075815a098c001876d0eee03dc23983eb0af2221c18782ad09de0134504809d033e1284204402d84c6000c01687c51016063424b883300ea1d24588827480eb000c131802d031a125c419880b039e1e0c0f08a4103c61f1449f80e707fe01bc18780750ab613ac2ef818308b60eba0c1c263005a1f144058003031a125c0e7878303c624fc07381e11042060c06e88330b421cac3ee824b0926130c1058027034a0612125c02d05fe2a820e7c2b707be0b2429082b100ca07ec5ff8363052a0e620c6c80b031a1d24588874910161f143c182750af2073c21d83b10495073e40587490f8a24140f281470592204c290418d8f8a04bc002878303c208e43ee893f0042078c0738821031a20cc0c9c24f0632073a0c6c021092605640c1c2c90a420ac415980a3032500b60168003127e03740c1415989be1394175858d08fa09fc1e28159169a06343f04183892a18440c5807304a20fda016c263000611c40168439092a183c308825d0532060c3d44439892a18442ad8cb707d615e430785e504ea1254308829904ba156c1f5857909262fec05d873708aa1cfc21f819f09f213942c682c910720484159402d84c611c4001802d0eda1ddc397827904ea15e213cc31904f100b624785b5005a0a4c24a860f0bc210e4308825d053210fc3d4443989a2125427c84e50e3e14840398438805b1254247860f0bc216d4308855b04ba0a6465b802d04ea10fc5fd448f852609e42bc4471815a12543078611030608d211ec58d0479115624e8ccf0395110e089811b031e205a21dc24f0f061f7415081ce8353124c24b824f03510ff635782b2853f236c2f0886884f3125c16a82ea84cf121422083ef16ad02b615b849505d20a7c4c040598cc21b9402c848f015a12e2119c2790465079e4b58266803f007c27841898bf223ac3d98b210831002e082818903ce002c3d141cb8926) (q (ReplayFast.packedGroup 6 0x15c00e801b0eee020400285b5095901ee08481010e3901be3a4806f003a006c02b880b102e0414220807b0a5102a622684410fa501be00e80010035015e03780570f8a0fac3e04057803a0fec0378081015200741fd806f0102015c00e83fb00de0204001893f00360074000800307f601bc04081e301ce0b1c351867908a6194204ec1fd003a000c3f08651105e08da037c00300de007400d847301ee250c3438c9f009a027455c80e516961024165861e815330fc001409b80ce184a037c06f0136000c0f2801d147e327c53380b301522b4c27689d68137000c00e8a3f193e299c520851280df0aac07c80e7003a006c0018cc3018e290437d806e812b028c64040878f2a32f2034c33b0861019e2f382d101ad00b6039851f05860aec1914025953e1c5a011c18b030a01e40b1870c803b0074011880b004a008c00e844908ce183c12e8299076e1ea200ec02500ce01a400e88330c7e0b6c28b80b107ae23bc0a484cc803b01a40338025005a000c1f0844908ce11fc2ad8a0f1242048422784c9127e119400e4069805a015c1104067804a000c01681e11986290400181e1003624fc33780e701f20b1c35186a50ca21a6426a89a080af2c440014037806e0f140af845f049100b6012800300ae15e41f083190c7e1e0c4c0822101e601a403381ab005a0484039828e80d303cc1f08681122e205c1b7812080cf0f843e2855b072a021c3ee830912e6101c0ee81e507ca0f9c23c4057804a015c3c18467017208d202bc01b0006015c15b809500b7026c0eb813880af088402b800315721fb456f830f06262ae403383e51325015e110800300460bdc3f680250036000c079890510062b52012c01b0006008c01287ad00d2078440583e1101202ec07580f501c619bc0bf817700b613dc27981db0bb21944326813106660c1c02b85c4826317742ec801b000625a43fd800708c2122c32c40bb800624fc034c0250046202c01180250eee0a4c00d83e1089220244c08b8f0e7a0ab40eb84d70c1e119c2ad825d0f5201a41cf402581760884001826f0049019e5f980b31209009603380250af218fc1f080bb04420f6c0a380ed83ee205a012c0bb0442000c0768a6700ce0d1c3f68905170600940ee817080cf02ec11080ed000604c40338917024104c605d822101da006c001846f08ee019c2bc812107c218fc18487c512e6252420381e503ba176c1f3881f0ca2051c0d688d50dce0b24534862480cf02ec11080ed0006299c03380bb044203b4001801b14ce1dc43ee82930892119c3f6860f073e31ba05dc003187e04c407b82ad170e075c09c80bb0ef104e615b829307be0b2422f85cd056104c600180f708ee11bc09c82ad07c6252457f817914ce04c41b9857908ba02ca09cc1390ef2120c40b4139888a02ec15b83df0592074c22f40bb8f0611241f480ba815b0a4c05641318ee2120c3ee40b38006077400d8b710c9a207c4178591014a28f42de80b30f2903c600d8003103e19340528a3d05061e5202ac01b000613442ca883f1071008e0118055089603c2058c45f0845008e01181310c7e015422580b10845008e09c8371068e006c011800300aa112c09783fb0f8a07840ae82ad01ba03d4071817702fe230c0fe865b0ca2193435e813d062a157c1c584f30b8a176402bc28300ae1e5410e8620827b000c00d81e10f8a2d3c27a882f0bb21774230847d0912022440b413980aa008c001844b03c20dc43e287dd055a037407a80e302ee05fc46181fd0ca20eb400d800303c22d3c27a882f0bb21774230848b0fc2203c1e08356805b117c016413383160614039815f0572117c1e282e482630dc441940078506001a08fc11f036d04ae3e287dd00a619bc111412188021f6a02ac0550006008c1108371127e037407583dc80ab08840118055024204c409541218006037449f40558046015400140f1820a034612f80d08047008c1b88782817708d43084023817603c401140d18316104c0c2807902c60bea011c2210176000c00d812101a20d1c1fd83710f8a276c09984d10b2a279441f83cb040a04dc16688390ab6157c09c81d71106008c156413986e20a4c0688255047e04e403b88ae8273128c0698734826f24e421b88168267006c001812106e21f1414984b10886158c15982cd059604cc09ac129025504ce15a81fb13b603ac15681d703ba08bc08c8043036604e2090c0bb01e2048204ac449012903c614985b507be260422480f0826314940c582ff18ee0622090c22102420dc4095825f025104ae28b818a825304040848734824303ac00d800301760a4c1b887c50fba0ab40d689db03ba048409480850b3209cc0cf82cb0b86157c49c8c7f076a205c23e843d00b904a60d68223009e0462090c7c50036000c2da804113ca07ec26880eb0fba0c341038205055a088c0eb86dc817f0ae42a240bb8af20f843c181bb07c21d2405d80bf102e138c49c40bf89c210f40908365017e12642be41218c7e15da05fc3e106ca2a8205dc3e10e921f1400189db079612aa040c57901020fac40540818102060c3c140a9803618142894081911a15e40018c8901020c2448e823915a6077405d855b01520bdc58b40bb8176000a054c0030472075c48e82b705ca07d4039845e8103000c00d8c8901020bdc05480f3070e09141568c9f147e) (ReplayFast.packedGroup 6 0x5d638c8002811f023c00141718a6a000a0b7c5af000505b600d831682c3107c001415f8a5e000a0adc59b00050566295800282af0e34001403d807a000a0a8c2a30005053e2a08002829307cc00141478a66000a038c071000505065538002827b1464001413b89fa000a09acb23000504c6472800282430c9c001411991be000a08bc229000504561958002805f00bc001410d8482000a083c89f000503d600d87a481e30d3c00140e78f86000a071c8e70005035e185800281a70a5c00140c98a12000a05ec537000502ee192800281670a2c00140b18a02000a056c32d000502a627f8002813b140c001409b8a0a000a04cc50b0005024e286800281230e5c001408d8a72000a045c29d0005022627d800281070c7400140818642000a03ac53b000501a62fd800280b7000c249808f0bf600f41cb824f038e0dec08a834880af000c047856f0bf6089c1a9851102ae17d2025c0030bf611ac1f883a88083000c31f803d072e0c641be85ce805b0cf433886c103721b9c10c402183fe0a0410f401f8006023c01e8493049e125c0f58349068613e404982a5081a083c1a0849d10e900761ba8002803713a4001c01f05f20bcc17a801b000600843998af70eda00743e289310d8e1f0200ec01f00421ccc02b87ad0036007400087b1074e1f12010c01f0036007400087b100ae1eb417982f5000600b439287c5022617e43ec87c11262063c3d0401f80ae012c00f812f003a006c001802d0002010401080810eee27942da8595050a0a4c15b81fb040a05d45a3826b0aba157c0eb83cf0559010602b804b003e202c00d801d00022004001802d07d6202402081e10cde24fc52080f501c605ec0bf80690fa2111c19f805b097a0ee41e1823b03fa1f8407882cd1929016e00e801b08fa12042438433013a06f2020c01d00ae012c00f880b07d6202400d800110021ddc02d87d1077a000c01681a7114a010441786c1067a0d442778b6b0559016e223806b015a0cfc2588c7a809700b402d801b003a000c0f08213003e04bc0008021055a037407a80e302f605fc03480a9009617e41f58c8d08c6004403a827113a6155412181430192053c0fc820280eb006c00e8001015222ea025c01b003a000440b804b0fb901a6016817f02f6006c00e892516d6065c1df80688097007400d818f06220224025811308ca0acc164857e80b7007c02d85f9003a006c001800100ea1f642bc8427050901d600d801d0002007c02d85f900ea118c3bc84410096022a03ac01f0bf2006c00e83eb042a0adc2bc8001005a158c08380830fa60ef40d388a5095e010202dc7830036016c001404b803a0c0400d401f805a015c00f873d171e007401681b500362dec3928003127e0ab408b8aff0122020200fc01d0036000c00f804b111e19043a3802d00ea078449f866f050e29045b5848105b901d600e801b0006007c025888f0c821d1c00085f900ea100c1424075803a006c00f804b111e19043a380010e7e17e401682250e6e0ef40d388a512a2010600e83bd003600042de80410735007e02585f9005a000c075893f005a00743ec81b501d6050400180570af220f404c895100ea0234268801e8133007401681b5003620f45bd83bd167e013c2438b4b1772184a03ac01d005a06d43ec857901d6254403a82ac80971d2400e801b000600b40da80eb127e1e0c156813b16f6276c14981170096024641e80b2809700b4075801d036a006c09d81170006276c15681dd0caa193402b8b7b1a460fb432881d7028224fc3c18833012213442ef866b0c0a012a048c04309c2110c11787dd03f6013c037c7950561012e025847514da13c2025c01d005a06d400d8b7b00962b241ca84c08083164402040558b020d5a016c057005a1eb417c82f30006015425784f080ab1f14016404196da039a016c04100ae007400d8003005a2e140f0893f005603146058b031a6e10b43708c71055e325423d402d8036000c020801d00de060c02b80990eee00b40cf824500aa276c05880bd03ba06e408c402d8ab601bc020812f013602ec016809101a6043204cc06f0306026406b80030082007405880bd03ba07940dc81b1033e015408c40d78036000c00e855f0aba16dc28940998082007403781830132016405ec01b0082007403781830162091402a8075800607940ee801b003a09140cf8075023220e406f83c30c9a12fc346861b179d02c600182ad09e6276c16380df09aa29f204cc4af00dd025e06e851c80df010400e801b000601bc4ed809703c22e140628b03046210b204bc06f0f060a4c28b837f026901be02b880a805b117c169802c8083015c04b80410e7a17e4090404180de000c04b801d0036015c06b800100421ddc04089e5056e1b1c1ef828503f60d1c22f804100e602f404c40978e9201bc04b801b003a041405880010f06205c15b83df08820b244ca40d1820a113406840b180de0084001409780ae000c39e8021016101be03780970bf2035c090c4630c260a642158bfa81af17e4082818b0206035c63b88eb094e106206bc1050bf211341d581e8812f01bc1f5801d0036015c39e88090002200406b877705260adc1ef82c9014a325415881fb012e1f4407380430f7a2ffa073c01d077a000c1aa893d067a0c1c21040d7800624fc06e80bb80ae008e12f80228163))) (q (q (ReplayFast.packedGroup 6 0x97c01180fd0e1900861de805313fa2b14010802c8097097c0ad4013801a012c009405783321aba025c213009600c40a7855b002e015c239801b124a0ef40cf845080af084c0e7801b0e920ef407980d9033e17144b587e88097084c1a38193006b006c00b4013801a004c0bb84930002023c01a87d1068200c40a783430ab62ab400b40358526000440082130926023c09181930e7a005c49c83c9056a07ec13480d702de1804021833506b216345af813f0ef6074c0dc84b30ab61fa42e040138352005c24980010026156c05980d30f52127401a87d1077a16f42c682d5004d00d60ac89bf0395004e0f1800103a600c43a980bb0e1a0b5403b401181e6091446582ad142e07640e682cb0f6900360d2800c801f05840ad804b054e103a006c00f003e105402b800f0002004c018880b0f8a1e0c006833908e601340ec852d06360214043400d8fba00c43c1800110161f1428b8035095a20cc06381a70cde00341c48011152a2c743db854702a90046164809508bd00365508103001a00440b18382806b000401e8319006a045404e807d03ae06ac156837701ba0b0202bc00f003e000400780130062202c3a487c50fba1e0c0798053142e006406240318002078c149808b03a5004e008815b03c60a4c0e9814904aa020c17d82430025003e018800f012212b420a8091000200e42ad812f08b6151415b880b0f8a045c3ee8783034e0ef43378007014e16f40c88c9d169500c60188414806b0004047803d0632027409a81d700ce025c156403187ea139c007845b0002023c018803510161f143c1866f0a5900d61db810306d5002e0f18293001607d40398066801f015c01a800f01c602e201cc08f02c2032a01ac3f509ce015c04884ad070a000404780350bce022405482d1076e032c28a810b08b20d0c05880a1017e0fd42b1803907021eac234842f01b500d61fa84e700ae02442568001011e17d406a87e3006a0ae40ad845901620f1417740358002023c0ca8183060632b401a80c9065d015e02b805b001e0edc071ccf90e4903265c788b880b7016c02b40b1893e068421a409d81e2022e65681f480b700c42f0838500020b441db805b10161d24493878280b7023c0b085a7067e056428a81c918660c6412a4031870a0004047817703c60a4c0e981f504aa32b401885a70ea609dc1c0851503c601dc436808b05be2e6a02bc379011e016c02b81ed02e202740d585eb0f561f1c23482d30951015e00582b90002023c02b409d811e05840b8809d0356213c3ff405b80160ae40008379011e012c02bc135007a071a025c4e7011e058419f81c902e1002e0f1817480030694000800b030d007e05980d31541002e000805b1066124c058804b0fba0ef400f8069011e002c5b582ad03ae015c16a842900d20fec427854b0191015e02b8aa1024202cc04c40c985aa10a403483f1109e17d40bf8380816f01a41f8884f01aa04c41c040b180d2023c0bb80e303c606542b180c9109e0bea02dc069031e055c02d400b803e041417f800b01a60d12025c493003e023c226816102be02c40e481ab01c20fc417e804181fe065a000c7c50001007e00f80e70f89007e073801e8053125408c401f81da007c26c804103c600a2020c4d9009600a200fc74901da01043ee8493003e20cc1de80b70f06232c4fe8053158a0084016811b13aa25945ae86da803f125c127818d003d01060af81d7055a037402040ed8002039e0ed8c30811b023400b404b8926023c0bb80e301921f8c02540b780d207040f48194816303840d581e30926023c03481c905fa051c04e81210986109407d404181c206ac288806901021062000c0410002112c047806901ce075c0d580e1055a1cd428880dd05521efc0f8841708ae161c1e2801301621044121845f0286096405b814c81cf023c1fd80e701fe152c11f82a7085207440ea40e78002023c034845700ae2a8409080e680af023c06481ef00221cd406982a900ad0006000881707de139c03483fb01da03fc06a854a81db01a449940c980d2032409e812081bf059c0064041808220cc3a480ed03ae078c156878301be283406240ed8e92057c094812501d603b43c1802b119604aa076c08f00d205dc07181c10e6a051c154884f0f56161c07687c68253057c3ee88330e9201a40df81650f0619bc46581eb0ab6001c062871701be23f2092c1290266023c0bb80e3024a1cd20b2c00902ee0a4c09e8164838f12b42a2416582ee0d342b48b630a2904960808069032a05dc09e812102ca061202ac4ad05dd010604780690b6a00f40ab8091038e063c04e81d700820c0c3a487dd0f06014c122805481cf02cc0734003824a000a030c5670005006e00d8060839b006c0e641f187e6000a0f7c3bb000507b61a5800283d7089c00141e985c2000a0e3c1c7000500ce019800283cf0f3400141e585c6000a077c0ef00050386070800283c70d9c00141e19a26000a091c123000504b600d812c83bb0bb400141db8766000a0e9c5070005070e0f8800283830a4400141bd8ade000a0ddc4cf0005055600d8154836f096c00141ab83da000a0d2c3690005065e5e68002832b15b4001418f898a000a06ac0d5000506362ba800283130e9400141118222000a0c1c3c700050146028800282ff2b6c001417b8e82000a0bbc4db0005) (ReplayFast.packedGroup 6 0x8c23e821d004e1fa42f680a30295008e1de8b3f00b212da00fc4290526078c0fa807700e601e403082fb00ce026200ec2d50526000c00e80b301a602e4429401d8852078c0fa807700f21baa009c0010526078c15b83df0a420194039822b074205ca008c011001a00a2008c833001a09e2005c00b002500360d28001001a16542da84ad00220014291400d801a004400083fb002e1f1429187831086167c1668035009a029a00bc00100060adc00b808d0542078c09d8091045a32b41b6401180020034008859500360ef42e1801d02ba069c13987e8803b02bc055841b0e91004600683fb00260fec17b874900221e0a009c0030026005a00dc0030fb90056034804680270a84009400f828a0002006c1a5001e003400a800100061f143ee880b082a148c3c183ef088216542cf88430262186c1668baf050e045c32c81eb17c2030c39a4015801a202c034801c801b003c00680030fba1d2448a8782801b0ae40068319038d003602a80910019003e007880a8027078c00b808d0025003e007801b0029003e00780150b6a12b408282b713020ba414681a30309005600a800e803b146c20a4015802e0a8404682b711d20b2415881fb03c608b2007c00f002a006e00080030289005600080030526078c3ee8b470ab60052007c017011a003c00080690006024409d81e30f8a1f743a4809b015a06d40308b95079601da007c017011a002e00082a10006024409d81e303ea02b412a8073074201b41174003834a000401180250f8a0074007801f1016002c00d800301ee205c41987830a460f8c2c78407170e0e4423786c90af60cc4156401f83ba062422780ef003e06f428880410e69008e00080250046006c41985950006148a011c023004b007413080010e92006c41985950a4600042ca800100ea084c00780eb004a0a4c0f18031035a00842ad814904aa00b403f4021833e20e200dc01d0035000e000801d089e003c03a82b70005002e00e84d9089e0b12001c06b0a1e000c005401d8042205c00781c5003a008e226808100d2044426381e102a21442010c01d00020d1c0078021101611cc07b81230f06080419c81df03b216142024021888e0fec034808103ba079407f854b0042121405b81508043000402887830102057441980bd0065007600e8749102e348c007401d801e1d243e2841d003a05b4405400f806a003c00d88330046000401087828047145c018402185720574074401b817a0082007c0010036003c09781230f8a1e0c2918201108615ec1298199013e008c419815d0b1e0b3c3ab86ab0d6201bc3f2831a804716340488319017a17442e783b5161e125a007c001024603443bb800f1012210c2bd803b02ba09b40cc825f0d5e028c11b80670296156c2f882a903da1c32007c091017a003c0bd80228037000400d83470f8a1d2428b80f300620ae43c1852300220114482883303be07642cb896b142e03d2018c00100ea0a4c0f1837f05120844117888100c621b439a401b8036202a016c3a1110100960f18075016600b200dc01b010201a401281ab02a202e40a04025810200c403d80248063000401880dd0212040415682f10de6077c0ec8b5b1086285c01d826d0e2d00c6040802580d210642f5806908321ecc2f783f10a2206f40f780b314fd006e03a808100d2078c08381bb027a024c2f485f1017229fa00ac51703e9003e05d80e1012500362a2803705ca117c03983930a3d00060d280008017033c087400788920462000c00d030e002c000800d0036202c3e2878301ee003c3ee82ad03ae077c0ec8025106619bc09587490072005409683e3125629cc2378019000e047c018401982aa181469a401581ee0ab40ef841d088a00f4671894318f2102c07286e7060a005400c403d81ee0ab40ec81df03ae11bc23b803d000e00c4025805d08fa1ce4166811d014a0062025c3b5048e0d742e2403d82aa18142a385491096275c5f086e680731f7433787c50ab6007c00380310226047c40b844509220fd43c4403181ee0acc3ca833706360f9c0bc80cc804b000401e83190027024404e400f82c20d1c000880b01ee1e0c3e280211066004c15681d703b219bc0128749089e003c2ad8039025a0f8c4958c41030211f410e805d076a29ac07a828316da02d2007c161001e024c470812c804b00945ad401b80160034000880b00361f743e2821303c6053c00b80310ab6007c0cf845b009604e43a4404b81ee06b441c85910096102c4a1830514a2013c0d9841a809711dc0be878d009e106a00dc17704260d1c00d8021002d006636b804b103d004e07c8cec8017002c009805b0f061f743e28019006a1d2200cc053119600ac00c8b1680df07f40ec821a80b70004405404b83fa349c0374013802600d628b810301be062c07e8735047e06da010c63f07a20c6404885d680270034005800110161f141108783068e012c5a9812c8017002c00940158b22212a009c0310172007a005c3470426002c0488034801b00340148013001a1e0c00a87dd0002202c0d48833077a0084628847318f201340d789248043000440587c500fa06a4419802100b50056000880b002a205c6288783002a1f14000880b102e01f6236805b8e92040c1ce401582c2023c0ad85a702b206ac26181fb056a044c0e5801f002a00b604180928047)) (q (ReplayFast.packedGroup 4 0x34004800b800e1e0c0f1813880130034096800d000e1e0c000800b001a001c00485950006003c5c78cb10fba1d2440581ad0042004400985db0c0e29cc00c40138002165430e89cd14d20b2c0b4401183662aba007c0010526078c005800d000e00242ca8003007e10f41f7874901d604dc16581ad059220e4214855b03ea01dc39a802f0e45002e006800700121e0c00080070b2a000c149800b0f8a1d2440580f3100618744e68a59033a123437286a1058d002e034843d07de07c41d18015021a01246454009801a15e41f08005102e15e41f084450f06000418c8003007e023409d81c303c60adc02f8127002e08b417d806907de26ba002c005001a15e41f0800b0f06000418c80910c7e023409d807103c6173c0f38303076a0f5c1ab8043045e0e8413d821104ae002403f400b87c2006a002c579001a21c431f808d000a002a006c00d00520044006801d001e006c00085230f06165c0118000801f000c0078012803b0044006801d00360ef400f80010e5e273c011c2010af6210c6938056803f00040018cf3003a148c3c18597040215ec465802b0b050076001800f003a1d241de829303c6084c2da8003003e1484051807303ea156c05985c504ca008c1ec87e9018206c40cd8860803f0ef4109801f0ab625dc0cf85bd0b1a) (ReplayFast.packedGroup 2 0x34004800509b2003c000832906c1000626c8003000e00043ee85230f06205c2c682010015003e006800502a5002e00082b1126e0b242ee870109b900260068261000b003400280010012001c419816b000100262ca8213000e148a002c00d001600040018009000a0034003859504421f7408d8bc08013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425602 : (runProg 6 (evenMask 217) (s2425602,get4 s2425602 0) p2425602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  intro h3 h22 h26 h27 h28 h30 h44 h52 h58 h60 h62 h64 h80 h90 h93 h96 h110 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425602 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4132,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u27 Z926 27),Z2135,(R u121 Z3039 121)⟩,⟨(R Z296 u69 69),Z1189,Z2385,Z3445⟩,⟨Z473,(R u101 (R u65 Z1704 65) 101),Z2586,Z3825⟩,⟨(R u30 Z672 30),(R u101 Z1898 101),Z2798,Z3995⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4151 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2185,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u96 Z1226 96),Z2424,Z3599⟩,⟨(R u27 Z512 27),Z1752,Z2642,Z3926⟩,⟨(R u71 Z742 71),(R u101 Z1941 101),Z2829,Z4079⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1056,Z2253,(R u96 Z3305 96)⟩,⟨(R Z386 u80 80),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1813,(R Z2698 u124 124),Z3953⟩,⟨(R u1 Z814 1),Z2030,(R (R Z2883 u64 64) u184 184),Z4095⟩⟩,⟨⟨Z182,(R u7 Z1135 7),(R Z2299 u173 173),Z3352⟩,⟨Z444,(R u96 Z1641 96),(R u121 Z2525 121),Z3749⟩,⟨Z629,Z1864,(R (R Z2777 u22 22) u62 62),Z3974⟩,⟨(R u26 Z879 26),Z2064,(R u121 Z2930 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z940 u3 3),(R (R Z2142 u58 58) u170 170),(R (R Z3129 u29 29) u62 62)⟩,⟨(R u7 Z315 7),Z1209,Z2394,Z3472⟩,⟨Z484,Z1726,Z2591,Z3870⟩,⟨(R (R Z703 u94 94) u110 110),Z1905,Z2802,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4156 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1015,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3258 u125 125)⟩,⟨(R u7 Z339 7),(R u121 (R u93 Z1280 93) 121),Z2433,Z3604⟩,⟨Z526,Z1756,Z2646,(R Z3936 u62 62)⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1973 7) 37),Z2839,Z4083⟩⟩,⟨⟨Z156,Z1105,Z2260,Z3317⟩,⟨(R u1 Z398 1),Z1553,(R (R Z2484 u80 80) u110 110),Z3665⟩,⟨Z592,Z1819,(R u37 Z2706 37),(R Z3958 u62 62)⟩,⟨(R u65 Z840 65),Z2048,Z2893,Z4101⟩⟩,⟨⟨Z186,(R u7 Z1146 7),(R (R Z2325 u110 110) u125 125),Z3384⟩,⟨Z451,(R u96 (R (R Z1655 u80 80) u94 94) 96),Z2541,Z3754⟩,⟨(R u93 Z637 93),Z1869,Z2783,Z3979⟩,⟨Z891,(R u57 Z2076 57),(R u121 Z2936 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4141,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z969 u91 91),(R Z2164 u110 110),(R (R (R Z3208 u94 94) u110 110) u125 125)⟩,⟨(R u71 Z320 71),(R u96 Z1217 96),Z2409,Z3505⟩,⟨(R Z492 u90 90),Z1730,Z2606,(R Z3902 u22 22)⟩,⟨(R u7 Z710 7),(R u37 Z1910 37),Z2808,(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4161,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,Z2217,(R Z3263 u125 125)⟩,⟨(R u7 Z343 7),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2439,Z3612⟩,⟨Z547,Z1761,Z2679,(R Z3941 u22 22)⟩,⟨Z765,(R u101 (R u71 Z1999 71) 101),Z2855,Z4087⟩⟩,⟨⟨Z160,Z1118,(R Z2270 u124 124),Z3321⟩,⟨(R u65 Z418 65),(R u96 (R u93 Z1581 93) 96),(R u57 Z2490 57),Z3689⟩,⟨Z596,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 Z2729 101),Z3966⟩,⟨(R u65 Z853 65),Z2054,Z2908,Z4105⟩⟩,⟨⟨Z285,(R u71 Z1163 71),Z2340,Z3390⟩,⟨Z455,Z1659,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3810⟩,⟨Z652,(R u37 Z1885 37),Z2790,Z3987⟩,⟨Z903,(R u121 Z2096 121),(R u121 Z2943 121),Z4122⟩⟩⟩,⟨⟨⟨⟨Z35,Z4146,Z35,Z35⟩,Z982,(R Z2168 u110 110),Z3227⟩,⟨(R u71 Z328 71),(R u96 Z1222 96),Z2415,Z3522⟩,⟨(R u27 Z499 27),Z1737,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3919⟩,⟨(R u7 Z722 7),(R u101 Z1934 101),Z2815,(R Z4012 u22 22)⟩⟩,⟨⟨Z87,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2221,Z3298⟩,⟨(R u71 Z364 71),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R Z2457 u44 44) u176 176),Z3635⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1787 u3 3),Z2686,Z3949⟩,⟨Z776,Z2025,Z2863,Z4091⟩⟩,⟨⟨(R Z164 u3 3),(R Z1126 u94 94),(R Z2275 u124 124),Z3325⟩,⟨(R u65 Z430 65),(R u96 Z1589 96),(R u57 Z2503 57),Z3742⟩,⟨(R (R Z620 u5 5) u29 29),Z1848,(R Z2748 u125 125),Z3970⟩,⟨(R u26 Z866 26),Z2058,(R u57 Z2923 57),Z4109⟩⟩,⟨⟨Z290,(R u71 Z1172 71),(R Z2353 u62 62),Z3425⟩,⟨(R u26 Z460 26),(R u37 (R u1 Z1678 1) 37),Z2573,Z3820⟩,⟨(R u30 Z662 30),(R u101 Z1891 101),Z2794,Z3991⟩,⟨(R Z914 u90 90),(R u121 Z2109 121),(R u121 Z2978 121),(R Z4128 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4133,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u27 Z928 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3050 u91 91) u124 124)⟩,⟨(R u7 Z304 7),Z1201,Z2388,Z3446⟩,⟨Z477,Z1712,Z2588,Z3854⟩,⟨(R Z674 u142 142),(R u101 Z1899 101),Z2799,(R Z3997 u62 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1003,Z2188,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z334,Z1227,Z2427,Z3601⟩,⟨(R Z515 u3 3),Z1753,Z2643,Z3928⟩,⟨(R u71 Z745 71),Z1958,Z2832,Z4080⟩⟩,⟨⟨Z141,(R u93 Z1058 93),Z2254,(R u96 Z3306 96)⟩,⟨Z387,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2467,Z3651⟩,⟨Z575,Z1814,(R Z2699 u124 124),Z3954⟩,⟨(R u1 Z821 1),Z2031,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4096⟩⟩,⟨⟨Z183,(R u7 Z1137 7),(R u101 Z2313 101),Z3353⟩,⟨(R u26 Z446 26),(R u96 Z1650 96),(R u121 Z2529 121),Z3750⟩,⟨(R u93 Z631 93),Z1865,(R (R Z2778 u22 22) u62 62),Z3975⟩,⟨Z880,(R u57 Z2067 57),(R u121 Z2932 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4138 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,Z947,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3205 u110 110) u125 125)⟩,⟨(R u7 Z316 7),(R u96 Z1210 96),Z2398,Z3488⟩,⟨(R Z489 u90 90),Z1727,Z2592,Z3896⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R u37 Z1906 37),Z2805,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4157,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1017,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3259 u125 125)⟩,⟨(R u7 Z340 7),(R u30 (R u26 Z1305 26) 30),Z2434,Z3608⟩,⟨(R Z540 u91 91),Z1757,Z2674,Z3938⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1974 7) 37),Z2843,Z4084⟩⟩,⟨⟨Z157,Z1106,Z2262,Z3318⟩,⟨(R u1 Z402 1),(R u27 Z1571 27),(R (R Z2485 u80 80) u110 110),Z3666⟩,⟨(R Z593 u80 80),Z1822,(R u37 Z2712 37),Z3959⟩,⟨(R u65 Z847 65),Z2049,Z2895,Z4102⟩⟩,⟨⟨Z187,(R u7 Z1148 7),Z2330,Z3385⟩,⟨(R u26 Z452 26),(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2547,Z3755⟩,⟨(R u93 Z641 93),(R u37 Z1873 37),Z2784,(R Z3980 u22 22)⟩,⟨Z894,(R u57 Z2080 57),(R u121 Z2937 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R Z2165 u110 110),(R (R (R Z3209 u94 94) u110 110) u125 125)⟩,⟨(R u71 Z321 71),(R u96 Z1219 96),Z2411,Z3506⟩,⟨Z493,Z1732,Z2613,Z3913⟩,⟨(R u7 Z713 7),(R u37 Z1911 37),Z2810,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4163 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,Z2218,Z3292⟩,⟨(R u7 Z344 7),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2444,Z3613⟩,⟨Z548,Z1763,Z2680,Z3946⟩,⟨Z769,(R u101 (R u71 Z2000 71) 101),Z2856,Z4088⟩⟩,⟨⟨Z161,(R Z1123 u94 94),(R Z2272 u124 124),Z3322⟩,⟨(R u65 Z421 65),(R u96 (R u93 Z1582 93) 96),(R u57 Z2493 57),Z3696⟩,⟨(R Z597 u80 80),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 Z2732 101),Z3967⟩,⟨(R u65 Z856 65),Z2055,Z2909,Z4106⟩⟩,⟨⟨Z287,(R u71 Z1167 71),Z2342,Z3412⟩,⟨(R u26 Z456 26),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3811⟩,⟨Z653,(R u37 (R Z1888 u5 5) 37),Z2791,Z3988⟩,⟨Z906,(R u121 Z2100 121),(R u121 Z2944 121),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4147,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R Z2169 u110 110),Z3231⟩,⟨(R u71 Z330 71),(R u96 Z1223 96),Z2418,Z3545⟩,⟨(R u27 Z503 27),Z1749,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3920⟩,⟨(R u7 Z723 7),(R u101 Z1935 101),Z2817,(R Z4013 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1047 u5 5) u22 22) u29 29),Z2222,(R u96 Z3299 96)⟩,⟨(R u71 Z366 71),(R u93 Z1487 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3639⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1788 u3 3),Z2689,Z3950⟩,⟨(R Z779 u32 32),Z2026,Z2875,Z4092⟩⟩,⟨⟨Z178,(R Z1127 u94 94),Z2276,Z3327⟩,⟨Z436,(R u93 Z1595 93),(R u121 Z2516 121),Z3743⟩,⟨(R (R Z623 u5 5) u29 29),Z1850,Z2753,Z3971⟩,⟨Z868,Z2059,(R u57 Z2924 57),Z4110⟩⟩,⟨⟨Z291,(R u71 Z1174 71),(R Z2354 u62 62),Z3427⟩,⟨Z462,(R u101 (R u65 Z1692 65) 101),Z2578,Z3821⟩,⟨(R u30 Z664 30),(R u101 Z1892 101),Z2795,Z3992⟩,⟨Z917,Z2117,(R u121 Z2980 121),(R Z4129 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4134,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z932 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R u7 Z305 7),(R (R Z1203 u22 22) u32 32),Z2389,Z3449⟩,⟨Z479,Z1723,Z2589,Z3866⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R u101 Z1901 101),Z2800,Z3998⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4153,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1005,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u7 Z335 7),(R u96 Z1228 96),Z2430,Z3602⟩,⟨Z520,Z1754,Z2644,Z3930⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1962 7) 37),Z2833,Z4081⟩⟩,⟨⟨Z153,(R u93 Z1067 93),Z2256,(R u96 Z3310 96)⟩,⟨(R u1 Z389 1),(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z2482 u110 110),Z3661⟩,⟨Z587,Z1817,Z2700,Z3955⟩,⟨(R u1 Z827 1),Z2033,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4099 u62 62)⟩⟩,⟨⟨Z184,(R u7 Z1139 7),(R u101 Z2317 101),Z3359⟩,⟨Z447,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u121 Z2532 121),Z3752⟩,⟨Z632,Z1867,Z2780,Z3976⟩,⟨(R u26 Z884 26),(R u57 Z2070 57),(R u121 Z2933 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4139,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,Z2157,(R (R Z3206 u94 94) u125 125)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u96 Z1213 96),Z2404,Z3500⟩,⟨(R Z490 u90 90),Z1728,Z2593,Z3898⟩,⟨Z705,(R u37 Z1907 37),Z2806,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4158,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1018,Z2202,(R Z3260 u125 125)⟩,⟨(R u7 Z341 7),(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2435,Z3609⟩,⟨(R Z545 u91 91),Z1758,Z2676,Z3939⟩,⟨Z759,(R u101 (R u71 Z1988 71) 101),Z2847,Z4085⟩⟩,⟨⟨Z158,Z1112,Z2264,Z3319⟩,⟨(R (R Z410 u25 25) u137 137),(R u27 Z1572 27),(R (R Z2487 u80 80) u110 110),Z3668⟩,⟨(R Z594 u80 80),Z1825,(R u37 Z2716 37),Z3960⟩,⟨(R u65 Z849 65),Z2051,Z2898,Z4103⟩⟩,⟨⟨Z189,(R u7 Z1149 7),Z2333,Z3386⟩,⟨Z453,(R u96 (R Z1657 u80 80) 96),Z2551,Z3756⟩,⟨(R u93 Z644 93),(R u37 Z1876 37),Z2786,Z3985⟩,⟨Z897,Z2086,(R u121 Z2938 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4143,(R u65 Z33 65),(R u65 Z33 65)⟩,Z971,(R Z2166 u110 110),Z3211⟩,⟨(R u71 Z322 71),Z1220,Z2412,Z3519⟩,⟨Z494,Z1734,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3914⟩,⟨(R u7 Z714 7),(R u37 Z1913 37),Z2811,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4164,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,Z2219,Z3293⟩,⟨(R Z360 u136 136),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2450,Z3632⟩,⟨Z551,Z1765,Z2683,Z3947⟩,⟨Z771,Z2011,Z2859,Z4089⟩⟩,⟨⟨(R Z162 u3 3),(R Z1124 u94 94),(R Z2273 u124 124),Z3323⟩,⟨(R u65 Z424 65),(R u96 (R u93 Z1583 93) 96),(R u57 Z2497 57),Z3703⟩,⟨(R Z598 u80 80),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 Z2736 101),Z3968⟩,⟨Z859,Z2056,Z2910,Z4107⟩⟩,⟨⟨Z288,(R u71 Z1169 71),Z2344,Z3417⟩,⟨(R u26 Z457 26),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3816⟩,⟨Z656,(R u101 Z1889 101),Z2792,Z3989⟩,⟨Z909,(R u121 Z2102 121),(R (R u121 Z2945 121) u125 125),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4148,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z331 71),Z1224,Z2420,Z3551⟩,⟨(R u27 Z505 27),Z1750,Z2625,Z3922⟩,⟨(R u7 Z725 7),(R u101 Z1937 101),Z2821,(R (R Z4015 u22 22) u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u93 Z1051 93),Z2250,(R u96 Z3300 96)⟩,⟨(R u71 Z367 71),(R u93 Z1490 93),(R (R Z2459 u64 64) u176 176),Z3641⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1791 u3 3),Z2692,Z3951⟩,⟨(R Z782 u32 32),Z2028,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4093⟩⟩,⟨⟨Z179,(R Z1128 u94 94),(R u37 Z2278 37),Z3328⟩,⟨Z440,(R u96 Z1637 96),(R u121 Z2519 121),Z3745⟩,⟨(R (R Z625 u5 5) u29 29),Z1852,Z2754,Z3972⟩,⟨(R u26 Z873 26),Z2060,(R u57 Z2926 57),(R Z4112 u62 62)⟩⟩,⟨⟨Z293,(R u71 Z1175 71),Z2382,Z3441⟩,⟨Z467,(R u101 (R u65 Z1698 65) 101),Z2579,Z3823⟩,⟨(R u30 Z668 30),(R u101 Z1895 101),Z2796,Z3993⟩,⟨(R u27 Z919 27),Z2122,(R u121 Z3036 121),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4135,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z935 27),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u7 Z306 7),(R (R Z1206 u22 22) u32 32),Z2392,Z3469⟩,⟨Z481,Z1724,Z2590,Z3868⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R u101 (R Z1904 u69 69) 101),Z2801,(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4154,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1008,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3245⟩,⟨(R u7 Z338 7),(R u121 (R u93 Z1279 93) 121),Z2432,Z3603⟩,⟨Z523,Z1755,Z2645,Z3932⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1971 7) 37),Z2837,Z4082⟩⟩,⟨⟨Z155,(R Z1072 u69 69),Z2258,(R Z3311 u124 124)⟩,⟨(R u1 Z392 1),(R (R (R u30 (R (R Z1524 u22 22) u29 29) 30) u32 32) u62 62),(R (R Z2483 u80 80) u110 110),Z3663⟩,⟨Z588,Z1818,(R u37 Z2703 37),Z3956⟩,⟨(R (R Z833 u25 25) u145 145),Z2034,Z2889,(R Z4100 u62 62)⟩⟩,⟨⟨Z185,(R u7 Z1143 7),(R u101 Z2320 101),Z3382⟩,⟨(R u26 Z450 26),(R u96 (R Z1654 u94 94) 96),Z2537,Z3753⟩,⟨(R u93 Z635 93),Z1868,Z2781,(R Z3978 u62 62)⟩,⟨(R Z887 u22 22),(R u57 Z2074 57),(R u121 Z2934 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z964 u91 91),Z2158,(R (R (R Z3207 u94 94) u110 110) u125 125)⟩,⟨(R u71 Z319 71),Z1215,Z2408,Z3501⟩,⟨(R Z491 u90 90),Z1729,Z2594,Z3900⟩,⟨(R u7 Z707 7),(R u37 Z1908 37),Z2807,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4160 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1019,Z2214,(R Z3261 u125 125)⟩,⟨(R u7 Z342 7),(R u27 Z1358 27),Z2437,Z3610⟩,⟨Z546,Z1760,Z2677,Z3940⟩,⟨Z762,(R u101 (R u71 Z1997 71) 101),Z2850,Z4086⟩⟩,⟨⟨Z159,Z1114,Z2267,Z3320⟩,⟨(R u65 Z415 65),(R (R Z1577 u29 29) u32 32),Z2488,Z3670⟩,⟨(R Z595 u80 80),Z1831,(R Z2722 u181 181),(R Z3961 u22 22)⟩,⟨(R u65 Z851 65),Z2052,Z2907,Z4104⟩⟩,⟨⟨Z284,(R u71 Z1161 71),Z2336,Z3388⟩,⟨(R u26 Z454 26),(R u96 (R (R Z1658 u80 80) u94 94) 96),Z2560,Z3757⟩,⟨(R Z647 u69 69),(R u37 Z1879 37),Z2788,Z3986⟩,⟨Z902,(R u121 Z2093 121),(R u121 Z2942 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4145 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z973,Z2167,Z3226⟩,⟨(R u71 Z327 71),Z1221,Z2414,Z3521⟩,⟨(R u27 Z496 27),Z1735,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3916⟩,⟨(R u7 Z716 7),(R u101 Z1932 101),Z2813,(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4167 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,Z2220,(R u96 Z3294 96)⟩,⟨(R u71 Z361 71),(R u96 Z1437 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3633⟩,⟨Z557,Z1773,Z2685,Z3948⟩,⟨Z773,Z2022,Z2862,Z4090⟩⟩,⟨⟨(R Z163 u3 3),Z1125,(R Z2274 u124 124),Z3324⟩,⟨(R u65 Z427 65),(R u96 Z1588 96),(R u57 Z2499 57),Z3706⟩,⟨Z599,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 Z2742 101),Z3969⟩,⟨Z864,Z2057,Z2911,Z4108⟩⟩,⟨⟨Z289,(R u71 Z1171 71),Z2347,Z3424⟩,⟨(R u26 Z459 26),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3817⟩,⟨(R u30 Z658 30),(R u101 Z1890 101),Z2793,Z3990⟩,⟨(R Z911 u90 90),(R u121 Z2106 121),(R u121 Z2977 121),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4149,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2181,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z332 71),(R u96 Z1225 96),Z2421,Z3598⟩,⟨(R u27 Z509 27),Z1751,Z2641,Z3924⟩,⟨(R Z728 u143 143),(R u101 Z1938 101),Z2824,(R Z4016 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u93 Z1054 93),Z2251,Z3304⟩,⟨(R u71 Z370 71),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1799,(R Z2694 u124 124),Z3952⟩,⟨Z811,Z2029,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4094⟩⟩,⟨⟨Z181,(R u7 Z1132 7),(R u37 Z2290 37),Z3351⟩,⟨(R u26 Z443 26),(R u96 Z1639 96),(R u121 Z2523 121),Z3746⟩,⟨(R u93 Z628 93),Z1858,Z2765,Z3973⟩,⟨(R u26 Z878 26),Z2061,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4113⟩⟩,⟨⟨(R Z295 u69 69),Z1182,Z2383,Z3443⟩,⟨Z470,(R u101 (R u65 Z1703 65) 101),Z2584,Z3824⟩,⟨(R u30 Z671 30),(R u101 Z1896 101),Z2797,Z3994⟩,⟨(R u27 Z922 27),Z2126,(R u121 Z3037 121),Z4131⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425602 ok2425602)
