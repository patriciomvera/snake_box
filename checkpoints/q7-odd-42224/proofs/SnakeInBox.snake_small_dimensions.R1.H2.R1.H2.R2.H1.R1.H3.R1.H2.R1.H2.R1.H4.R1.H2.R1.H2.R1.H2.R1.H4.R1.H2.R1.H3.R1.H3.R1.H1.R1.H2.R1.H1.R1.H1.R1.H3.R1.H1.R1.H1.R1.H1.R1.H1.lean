import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2481744 : Store4 := (node (node (node (node (node (lf 155653) (lf 1053944579064430763) (lf 51132995575837) (lf 3178789)) (node (lf 5436088337) (lf 4161060886) (lf 6913040483) (lf 1409068)) (node (lf 120409073885339) (lf 15436677319) (lf 139104127590605) (lf 120409073885339)) (node (lf 1351717) (lf 51132995510293) (lf 16846250171) (lf 1351717))) (node (node (lf 13221568645) (lf 7449468971) (lf 139103053717709) (lf 3309885)) (node (lf 945853788618670227) (lf 33539064438813) (lf 55531914428452) (lf 2080894)) (node (lf 1302559) (lf 876635) (lf 140203773452463) (lf 1302559)) (node (lf 125905692598437) (lf 47834259308566) (lf 69826438225983) (lf 125905692598437))) (node (node (lf 9740205152083120300036) (lf 3288719401) (lf 12913153249393756520478) (lf 3293515)) (node (lf 5838659603) (lf 11732696719070832476190) (lf 60480052543526) (lf 5838659603)) (node (lf 14966579355) (lf 15906480325) (lf 2056439) (lf 14966579355)) (node (lf 6912598055) (lf 123709622493337) (lf 3162371) (lf 6912598055))) (node (node (lf 918828891648401540) (lf 3959840787) (lf 53332622934048) (lf 3309935)) (node (lf 17593863929864) (lf 125907840344261) (lf 128108407095464) (lf 17593863929864)) (node (lf 123705863954585) (lf 1728595) (lf 8523849851) (lf 123705863954585)) (node (lf 6789194545579406164104) (lf 16846119067) (lf 3162383) (lf 6789194545579406164104)))) (node (node (node (lf 1204357) (lf 26941055082509) (lf 123709890978005) (lf 3227943)) (node (lf 11879456905) (lf 34638710399003) (lf 6913024035) (lf 117660227125306)) (node (lf 981886983952621714) (lf 43985364631620) (lf 1067481769849749676) (lf 981886983952621714)) (node (lf 24741763391493) (lf 414377900465750036) (lf 8389607516) (lf 24741763391493))) (node (node (lf 882795696314450053) (lf 11879702699) (lf 9298167940976811344076) (lf 3350935)) (node (lf 15944596496389) (lf 1423171021246398492) (lf 130307766132901) (lf 15944596496389)) (node (lf 6375612447) (lf 1925339) (lf 901200) (lf 6375612447)) (node (lf 11611185285) (lf 8191327264458147414166) (lf 69826371108926) (lf 11611185285))) (node (node (lf 110511187435657) (lf 3288670225) (lf 140202833862871) (lf 3244369)) (node (lf 118207768879251) (lf 1613893) (lf 9076870068535266394310) (lf 118207768879251)) (node (lf 1318945) (lf 1712209) (lf 2056419) (lf 1318945)) (node (lf 95668787273890) (lf 1008925627905540248) (lf 3227907) (lf 95668787273890))) (node (node (lf 385055) (lf 12550824099) (lf 123710025179297) (lf 94568200896536)) (node (lf 972878684850667656) (lf 125908377247941) (lf 7449960491) (lf 972878684850667656)) (node (lf 123705863905425) (lf 6107619411) (lf 8523833451) (lf 123705863905425)) (node (lf 32438747504683) (lf 68725987057755) (lf 3293455) (lf 32438747504683)))) (node (node (node (lf 1409359877) (lf 130303739125901) (lf 121510733455517) (lf 3244331)) (node (lf 1204243) (lf 4501284810151336165402) (lf 15369789603) (lf 139650460008506)) (node (lf 51131384602653) (lf 128106595147973) (lf 8523735147) (lf 51131384602653)) (node (lf 10773096719422698307588) (lf 118761551708356) (lf 1153060609606910172) (lf 10773096719422698307588))) (node (node (lf 40133852209157) (lf 12819226795) (lf 53332690034775) (lf 3293509)) (node (lf 10182728842672787832836) (lf 1564735) (lf 1062977070778040484) (lf 10182728842672787832836)) (node (lf 6375596055) (lf 6241787981) (lf 655408) (lf 6375596055)) (node (lf 8412490009117514285188) (lf 9076798001593970114710) (lf 9445881521099733975230) (lf 8412490009117514285188))) (node (node (lf 42334217707533) (lf 97318457409704) (lf 1144037465621479582) (lf 3244383)) (node (lf 1253401) (lf 46734143692805) (lf 9076870068535266164902) (lf 1253401)) (node (lf 18143888220177) (lf 6510223433) (lf 1859763) (lf 18143888220177)) (node (lf 26940786647049) (lf 6376087635) (lf 3293443) (lf 26940786647049))) (node (node (lf 1433759) (lf 12349489316) (lf 141302345441441) (lf 123155503644696)) (node (lf 32437673631771) (lf 1026932878649892996) (lf 15906726115) (lf 32437673631771)) (node (lf 6644080675) (lf 14295916691) (lf 8255135803) (lf 6644080675)) (node (lf 10994736874783114616866) (lf 68725718605853) (lf 3227927) (lf 10994736874783114616866)))) (node (node (node (lf 4630683653) (lf 1062946280693858444) (lf 123709890928797) (lf 3178813)) (node (lf 3025491222364862709779) (lf 1126004372998078634) (lf 1876069) (lf 1835104)) (node (lf 120957017759898) (lf 8560262142083443769540) (lf 8523735087) (lf 120957017759898)) (node (lf 11611185315) (lf 47834326425623) (lf 140754468831452) (lf 11611185315))) (node (node (lf 40134926016521) (lf 16040583343) (lf 53332690001951) (lf 3162443)) (node (lf 47830433718291) (lf 69823216705583) (lf 1892455) (lf 47830433718291)) (node (lf 10805829783) (lf 14027432133) (lf 811091) (lf 10805829783)) (node (lf 56627600613411) (lf 123709622509769) (lf 141304359002337) (lf 56627600613411))) (node (node (lf 95118293082253) (lf 483379) (lf 53332690051105) (lf 3228003)) (node (lf 18143619751945) (lf 11953868503918762827780) (lf 128108608430249) (lf 18143619751945)) (node (lf 10625473221738958618640) (lf 12396644407632368042000) (lf 17114783959) (lf 10625473221738958618640)) (node (lf 26391030824968) (lf 14832853147) (lf 3211529) (lf 26391030824968))) (node (node (lf 2214731785) (lf 4228177943) (lf 9445746397716005126304) (lf 1376296)) (node (lf 10404368998033204142098) (lf 179227241021511) (lf 9224444023324234498218) (lf 10404368998033204142098)) (node (lf 11476967587) (lf 981902380739747986) (lf 16980598971) (lf 11476967587)) (node (lf 129204227498147) (lf 68725987057741) (lf 3244315) (lf 129204227498147))))) (node (node (node (node (lf 286725) (lf 1053944579064422562) (lf 68725718556701) (lf 3227941)) (node (lf 5436219409) (lf 12416524441) (lf 7181475939) (lf 1523770)) (node (lf 102815008776339) (lf 15436792007) (lf 139104127590573) (lf 102815008776339)) (node (lf 24741763391523) (lf 50583239802948) (lf 16846119099) (lf 24741763391523))) (node (node (lf 11074117765) (lf 4228243495) (lf 121510330736797) (lf 3326269)) (node (lf 15944596496403) (lf 68723570860077) (lf 6778552356) (lf 117661166649416)) (node (lf 2214846491) (lf 181426532859980) (lf 131407344877742) (lf 2214846491)) (node (lf 11342749829) (lf 51682885550102) (lf 69827176546398) (lf 11342749829))) (node (node (lf 92919001325701) (lf 26941055115281) (lf 12913288357932669026334) (lf 3342667)) (node (lf 5838725143) (lf 140200551866543) (lf 56631426072614) (lf 5838725143)) (node (lf 12819095703) (lf 13758931085) (lf 2023651) (lf 12819095703)) (node (lf 10847144907794660253730) (lf 119311307448473) (lf 3187075) (lf 10847144907794660253730))) (node (node (lf 918828892453707908) (lf 1532083) (lf 53332622835744) (lf 3252619)) (node (lf 119309428007063) (lf 125908377215173) (lf 1925227) (lf 119309428007063)) (node (lf 88521223381137) (lf 5839167571) (lf 8389615723) (lf 88521223381137)) (node (lf 8560118009301034123428) (lf 9224371956933029675162) (lf 3211535) (lf 8560118009301034123428)))) (node (node (node (lf 1335443) (lf 216197523944275980) (lf 139103322218715) (lf 3309863)) (node (lf 11879587985) (lf 67624193450011) (lf 13060772241828668530722) (lf 123157785346106)) (node (lf 1286173) (lf 40136872591368) (lf 1135037413930401964) (lf 1286173)) (node (lf 55528357437477) (lf 50583239688212) (lf 8389607484) (lf 55528357437477))) (node (node (lf 1122313) (lf 12819243183) (lf 8265136760400524181660) (lf 3178821)) (node (lf 46731190542357) (lf 1423205656064114732) (lf 128108474179749) (lf 46731190542357)) (node (lf 2080595991) (lf 15705260236) (lf 901168) (lf 2080595991)) (node (lf 15369347237) (lf 9076798002144061571222) (lf 141304358756543) (lf 15369347237))) (node (node (lf 110512261243017) (lf 11215841098488869093392) (lf 140202833862815) (lf 3342673)) (node (lf 118208171548823) (lf 46734412161093) (lf 9076870068535266394278) (lf 118208171548823)) (node (lf 18144022470681) (lf 53331750395977) (lf 2056403) (lf 18144022470681)) (node (lf 1384489) (lf 1008925627771322520) (lf 3252619) (lf 1384489))) (node (node (lf 148437157003280) (lf 12550824083) (lf 141302345474265) (lf 102264782405656)) (node (lf 972878685320454280) (lf 117111747289221) (lf 7181459499) (lf 972878685320454280)) (node (lf 725166411895472272) (lf 5839151123) (lf 8523833435) (lf 725166411895472272)) (node (lf 32438613270563) (lf 53332555816989) (lf 3326223) (lf 32438613270563)))) (node (node (node (lf 2483101701) (lf 130303739076749) (lf 139103053766813) (lf 3309867)) (node (lf 1543675923) (lf 4501275802401721630746) (lf 15772475619) (lf 1638472)) (node (lf 2213753419977885646860) (lf 114912455614601) (lf 7449960495) (lf 2213753419977885646860)) (node (lf 10773348923200854310916) (lf 120960574963908) (lf 140754468946156) (lf 10773348923200854310916))) (node (node (lf 40134925950981) (lf 16040452267) (lf 69825498701915) (lf 3211591)) (node (lf 1237015) (lf 4228341807) (lf 1044961022799544484) (lf 1237015)) (node (lf 6375858207) (lf 6241755205) (lf 1007715) (lf 6375858207)) (node (lf 1368103) (lf 123709622509781) (lf 9445881521099197104318) (lf 1368103))) (node (node (lf 24740957888517) (lf 97318457376912) (lf 1144036915530088606) (lf 3277151)) (node (lf 18143619768341) (lf 55530236715013) (lf 9076870067985174806694) (lf 18143619768341)) (node (lf 53328528777241) (lf 53331750363153) (lf 1728691) (lf 53328528777241)) (node (lf 26391030841380) (lf 6376087579) (lf 3326211) (lf 26391030841380))) (node (node (lf 11678236816) (lf 1458340) (lf 9445746397716005191888) (lf 125354526933016)) (node (lf 32437539397651) (lf 1630279) (lf 15906726059) (lf 32437539397651)) (node (lf 2886000675) (lf 14698602707) (lf 17114833147) (lf 2886000675)) (node (lf 10994736881380318601250) (lf 53332555767885) (lf 3277079) (lf 10994736881380318601250)))) (node (node (node (lf 4630814725) (lf 1433647) (lf 139103322218701) (lf 3195197)) (node (lf 10403111059) (lf 1126004372998078618) (lf 55531981545509) (lf 1867876)) (node (lf 990879889489084556) (lf 7969930299079227113608) (lf 69826438324327) (lf 990879889489084556)) (node (lf 125905692565667) (lf 52232641372183) (lf 2089087) (lf 125905692565667))) (node (node (lf 40134926082057) (lf 1450033) (lf 69825498701855) (lf 3195211)) (node (lf 2080579607) (lf 69823216705567) (lf 61029808365639) (lf 2080579607)) (node (lf 12819112095) (lf 14832771277) (lf 811059) (lf 12819112095)) (node (lf 3154452519) (lf 123709622509721) (lf 17249059068) (lf 3154452519))) (node (node (lf 95118293049477) (lf 417827) (lf 53332689952801) (lf 3342691)) (node (lf 17593863946260) (lf 11953940561512800755716) (lf 128108474212521) (lf 17593863946260)) (node (lf 10625756950164884652048) (lf 123709085556937) (lf 16577781975) (lf 10625756950164884652048)) (node (lf 101716705222823) (lf 14967070931) (lf 3227913) (lf 101716705222823))) (node (node (lf 3288473609) (lf 4161159206) (lf 9445746397715736690848) (lf 109962437656616)) (node (lf 102815008792731) (lf 179227241136199) (lf 139104127639781) (lf 102815008792731)) (node (lf 11476983971) (lf 1744981) (lf 17114816747) (lf 11476983971)) (node (lf 129205167038635) (lf 53332555702301) (lf 3326235) (lf 129205167038635))))) (node (node (node (node (lf 286739) (lf 1417261) (lf 68725718491165) (lf 3309861)) (node (lf 2951695242168969035784) (lf 12416516248) (lf 6778806307) (lf 109963645616186)) (node (lf 120409073868947) (lf 1646665) (lf 130307497500845) (lf 120409073868947)) (node (lf 55528088969251) (lf 50583239802900) (lf 2072701) (lf 55528088969251))) (node (node (lf 13221601413) (lf 7449468967) (lf 139103053717661) (lf 3211583)) (node (lf 46730922074131) (lf 68723570860061) (lf 130307497681093) (lf 125358553464916)) (node (lf 2214846487) (lf 1794253) (lf 139654017663150) (lf 2214846487)) (node (lf 15369314469) (lf 119311441748167) (lf 69827176546366) (lf 15369314469))) (node (node (lf 110511187370117) (lf 3288703017) (lf 12913288357382577635358) (lf 3178833)) (node (lf 10256777031044749778962) (lf 140200551866527) (lf 60480052314150) (lf 10256777031044749778962)) (node (lf 14966579351) (lf 15906611405) (lf 2023635) (lf 14966579351)) (node (lf 127004935774371) (lf 123709622395033) (lf 3195139) (lf 127004935774371))) (node (node (lf 253969) (lf 1466531) (lf 53332488618016) (lf 3187075)) (node (lf 119309428072601) (lf 117111478853765) (lf 7449960547) (lf 119309428072601)) (node (lf 123705863938201) (lf 6107603027) (lf 8389615707) (lf 123705863938201)) (node (lf 8560118009301034107016) (lf 1810525) (lf 3244303) (lf 8560118009301034107016)))) (node (node (node (lf 10872832132) (lf 270240719472721932) (lf 123709890977949) (lf 3326247)) (node (lf 14027071633) (lf 4501284810151336230954) (lf 15504023779) (lf 125356808634426)) (node (lf 18143888236565) (lf 43985364631560) (lf 1957999) (lf 18143888236565)) (node (lf 55528088969221) (lf 990910679573217476) (lf 68727664771132) (lf 55528088969221))) (node (node (lf 22541129293829) (lf 16040468655) (lf 9298167940976811278492) (lf 3195205)) (node (lf 46730922074117) (lf 1423205656064114716) (lf 130307497435301) (lf 46730922074117)) (node (lf 6375596059) (lf 1679437) (lf 7382630448) (lf 6375596059)) (node (lf 125905692565637) (lf 9076770979996205891734) (lf 9445881521099734106334) (lf 125905692565637))) (node (node (lf 1155085) (lf 97318524526761) (lf 140202699612375) (lf 3277149)) (node (lf 86871620378770) (lf 55530505183301) (lf 8781695141208057757862) (lf 86871620378770)) (node (lf 53328528793629) (lf 5436448841) (lf 2056371) (lf 53328528793629)) (node (lf 26940786663461) (lf 1794139) (lf 3260675) (lf 26940786663461))) (node (node (lf 1302673) (lf 12349489316) (lf 141302345474257) (lf 1245208)) (node (lf 1269787) (lf 125908377182341) (lf 549499634860179498) (lf 1269787)) (node (lf 2617548835) (lf 14430150867) (lf 8523833403) (lf 2617548835)) (node (lf 58827831877675) (lf 68725718605909) (lf 3277077) (lf 58827831877675)))) (node (node (node (lf 4630585349) (lf 792728653582860428) (lf 123709890928845) (lf 3326251)) (node (lf 1812111379) (lf 4501284809600976371738) (lf 15504007331) (lf 1736788)) (node (lf 3394471143134332141580) (lf 128107668906183) (lf 8523735143) (lf 3394471143134332141580)) (node (lf 95119098552483) (lf 120960776315076) (lf 140754468946140) (lf 95119098552483))) (node (node (lf 22541666230281) (lf 12819226791) (lf 53332690034719) (lf 3227975)) (node (lf 17044108140563) (lf 4228341791) (lf 1062975421309026468) (lf 17044108140563)) (node (lf 3468267126628559306774) (lf 6241755149) (lf 1007699) (lf 3468267126628559306774)) (node (lf 25841275035683) (lf 119311441764553) (lf 9445881518900173848766) (lf 25841275035683))) (node (node (lf 42334217805837) (lf 97318323159184) (lf 1843297) (lf 3318163)) (node (lf 13745439023113) (lf 55531042086981) (lf 128108608659657) (lf 13745439023113)) (node (lf 53328528777233) (lf 5436416017) (lf 1126035161941164210) (lf 53328528777233)) (node (lf 22542538801160) (lf 4501428942933745877018) (lf 3350935) (lf 22542538801160))) (node (node (lf 2214731789) (lf 1507492) (lf 8302034753247350751392) (lf 1277980)) (node (lf 50031738724379) (lf 56630687899719) (lf 16040943787) (lf 50031738724379)) (node (lf 3615787041520735256611) (lf 14430134419) (lf 16980599019) (lf 3615787041520735256611)) (node (lf 102816082665643) (lf 68725987057749) (lf 3326231) (lf 102816082665643)))) (node (node (node (lf 2508919334607006007301) (lf 4228259887) (lf 123709890863261) (lf 3244349)) (node (lf 12013723795) (lf 1126004372998013082) (lf 6778798148) (lf 1884262)) (node (lf 120956816408716) (lf 8560262138234951729288) (lf 13503584176538450182190) (lf 120956816408716)) (node (lf 15369281699) (lf 51682885648454) (lf 69827243663423) (lf 15369281699))) (node (node (lf 9740061028098951421956) (lf 26941189365801) (lf 69825364451415) (lf 3244363)) (node (lf 47830836387863) (lf 8523341871) (lf 61029808136231) (lf 47830836387863)) (node (lf 10671579287) (lf 15906513101) (lf 679987) (lf 10671579287)) (node (lf 6912548903) (lf 119311441666201) (lf 17249059040) (lf 6912548903))) (node (node (lf 112710479093893) (lf 417811) (lf 53332555735073) (lf 3211631)) (node (lf 13745371906056) (lf 11953940565911115702276) (lf 128108541542600) (lf 13745371906056)) (node (lf 88521357631641) (lf 123709085524113) (lf 139654554501334) (lf 88521357631641)) (node (lf 128105521160357) (lf 14967070875) (lf 3326217) (lf 128105521160357))) (node (node (lf 5435957257) (lf 4161159190) (lf 9445746396616225063072) (lf 117659019165736)) (node (lf 102814874558611) (lf 127008023060679) (lf 130307900350637) (lf 102814874558611)) (node (lf 12013854883) (lf 51132995625029) (lf 17114816731) (lf 12013854883)) (node (lf 129205167055019) (lf 68725987057693) (lf 3178785) (lf 129205167055019))))) (node (node (node (node (lf 141839281831940) (lf 33538393350181) (lf 105181121531399715726917660) (lf 3211559)) (node (lf 10805715085) (lf 1531963) (lf 7181492323) (lf 116560715481146)) (node (lf 981871590655615122) (lf 44535120437257) (lf 139104127393965) (lf 981871590655615122)) (node (lf 55528357404707) (lf 46734747664404) (lf 68727731888189) (lf 55528357404707))) (node (node (lf 13221798021) (lf 7449600047) (lf 139103053652125) (lf 3277119)) (node (lf 46731190509587) (lf 68723570745373) (lf 130307766132933) (lf 46731190509587)) (node (lf 4228128799) (lf 1925325) (lf 7449747505) (lf 4228128799)) (node (lf 125905424130181) (lf 9076798002144061571270) (lf 69827176415294) (lf 125905424130181))) (node (node (lf 110512261111941) (lf 3288702993) (lf 140202833862875) (lf 3211601)) (node (lf 87421443301523) (lf 105015844126878) (lf 128108608413863) (lf 87421443301523)) (node (lf 14966841503) (lf 15906480269) (lf 2023603) (lf 14966841503)) (node (lf 127005338443943) (lf 1008925627905638600) (lf 3219847) (lf 127005338443943))) (node (node (lf 385041) (lf 1466515) (lf 141302345490653) (lf 3219847)) (node (lf 972865490711134344) (lf 125907571875973) (lf 8255299691) (lf 972865490711134344)) (node (lf 123705863938193) (lf 5704933395) (lf 8389615675) (lf 123705863938193)) (node (lf 1400875) (lf 53332555817045) (lf 3260687) (lf 1400875)))) (node (node (node (lf 1089541) (lf 270242368941490188) (lf 139103053766869) (lf 3162411)) (node (lf 7674638256168252833928) (lf 4501284810151336230938) (lf 15772459235) (lf 126456320278586)) (node (lf 33537319477269) (lf 43985364615176) (lf 7449960551) (lf 33537319477269)) (node (lf 55528357404677) (lf 120960776315090) (lf 8389361724) (lf 55528357404677))) (node (node (lf 22541666164741) (lf 11745452199) (lf 1826911) (lf 3227973)) (node (lf 46731190509573) (lf 1423205656064000028) (lf 1062977070778040516) (lf 46731190509573)) (node (lf 4228112407) (lf 5436448837) (lf 7382630448) (lf 4228112407)) (node (lf 15369281669) (lf 9076798002144061472918) (lf 9445881521099734106302) (lf 15369281669))) (node (node (lf 24740957921293) (lf 97318390276241) (lf 1008928926708973726) (lf 3211615)) (node (lf 117658348609682) (lf 55531042054213) (lf 9076843046387410583718) (lf 117658348609682)) (node (lf 53328528793625) (lf 6510223437) (lf 1859795) (lf 53328528793625)) (node (lf 22542605918217) (lf 6376104027) (lf 3285391) (lf 22542605918217))) (node (node (lf 1433745) (lf 1507506) (lf 141302345474209) (lf 116558433779736)) (node (lf 17044376608787) (lf 954875284611965060) (lf 16040960235) (lf 17044376608787)) (node (lf 2885984291) (lf 14698586323) (lf 8255266875) (lf 2885984291)) (node (lf 58827831861283) (lf 51133398294557) (lf 3211543) (lf 58827831861283)))) (node (node (node (lf 2483200005) (lf 1062944631225090188) (lf 139103322218709) (lf 3178801)) (node (lf 1812127763) (lf 855786745484361882) (lf 15772442787) (lf 1753174)) (node (lf 87971467575436) (lf 128107132035209) (lf 7449927727) (lf 87971467575436)) (node (lf 11342749859) (lf 52232641470487) (lf 139105000063196) (lf 11342749859))) (node (node (lf 40133852274697) (lf 16040452263) (lf 69825498701911) (lf 3342663)) (node (lf 1677910035) (lf 8523341883) (lf 1062977070777794724) (lf 1677910035)) (node (lf 10805829787) (lf 414375151351136268) (lf 1007667) (lf 10805829787)) (node (lf 2751782947) (lf 119311441764505) (lf 9408965512754617893054) (lf 2751782947))) (node (node (lf 9887797121270329483268) (lf 1466419) (lf 53332690051153) (lf 3195235)) (node (lf 18143619768329) (lf 55531042021381) (lf 128108608659625) (lf 18143619768329)) (node (lf 53328528744465) (lf 6510223377) (lf 17114783975) (lf 53328528744465)) (node (lf 26391030841352) (lf 14832853203) (lf 3178761) (lf 26391030841352))) (node (node (lf 5435957261) (lf 4228276247) (lf 9445746397716005191840) (lf 102265856147496)) (node (lf 10404224882845128286226) (lf 179226167279687) (lf 15772442795) (lf 10404224882845128286226)) (node (lf 11208532131) (lf 14698569875) (lf 16980599003) (lf 11208532131)) (node (lf 102815948431523) (lf 53332555767837) (lf 3195163) (lf 102815948431523)))) (node (node (node (lf 11074084997) (lf 7449485359) (lf 139103322218653) (lf 3277117)) (node (lf 14161240211) (lf 1126002723126591642) (lf 6778798116) (lf 2064508)) (node (lf 120957017759884) (lf 745549) (lf 140203773485287) (lf 120957017759884)) (node (lf 11611218085) (lf 51682885648406) (lf 69827243532351) (lf 11611218085))) (node (node (lf 9740205143287027277828) (lf 3288719405) (lf 69825364418591) (lf 3260747)) (node (lf 5838675991) (lf 8523341855) (lf 60480052543558) (lf 5838675991)) (node (lf 12819095707) (lf 14832738501) (lf 67076786634802) (lf 12819095707)) (node (lf 6912532515) (lf 123709622493385) (lf 17249042656) (lf 6912532515))) (node (node (lf 112711552966797) (lf 3959840803) (lf 53332622934096) (lf 3285391)) (node (lf 17593863946248) (lf 117111747322053) (lf 128108541313192) (lf 17593863946248)) (node (lf 123705863954589) (lf 114912656949392) (lf 2056315) (lf 123705863954589)) (node (lf 128105521160329) (lf 14698569883) (lf 3244301) (lf 128105521160329))) (node (node (lf 3288604689) (lf 3355754518) (lf 1859683) (lf 102266124582956)) (node (lf 120407060603027) (lf 14362935495) (lf 139104127639725) (lf 120407060603027)) (node (lf 8338730055520019054755) (lf 46734814781461) (lf 17114816699) (lf 8338730055520019054755)) (node (lf 1053937981860438178) (lf 68725718556749) (lf 3211553) (lf 1053937981860438178))))))
set_option maxRecDepth 524288 in
private def p2481744 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x203e1f3880d87e6190a405c5110c5920261798308900f174431a82f8900b06f424084c2900710cc21d86e8900300d40ab80e08fff00ec0ec47fd805e07523fdc367016e02623fcc24903b11fde1b383848feb141c27f832a8fe70d3c37447f189d2001c30981f08df3025c07c86f901891fbe2a783a68fdb060413947eb856e096439e87e904f50b462ca85990aea15dc283832a803b02bc02982d10066062400e47e983761fa20f4c1e90d811fa60db87948fcf091429847a18f2a06ec11e81d68f1306dc0c181d48ccf1b1417d4665896612c41a082ee827b155c28f84c8813704f404d80ce8cc7152c1c7465f87520eac2ad83008cb30d0c1c94657868a1e22320c5830c820a6a32ac4830a7d040e242853e818f09ac1b880c7020602821f8c58f0b160fc420285630c79150e2a98392899b13342a184d08c830414006463b83f60caa314c5770f41174e31485d28c4718a431146158c521852306c6290c1917ee31485fa8beb18a42fa45dd8c521772191c655064501ae32a806a800f195400346318caa18c22e6c65f0b99122e331848a8c13198c30446038cc6180a2f8c6630be118d633186348bcb199c2f2462d8cce18ea2e2c6670b89186e333862c8c1f199c30d45e18cca17822f4c6650c1d122e32c848a8bcb195c24543238c820c8a035c5e900d517862f0806a8ba3179403540078ba2001a2e6c5cd000d174e2e980068f430dbc3d047e584ca1c8239ec2590e791f8e24084c08b1b1e5c2c647e18ab60bf426447df86c602fc1cf45e78bce01aa3eec01b03a91f6e1b3853e8fb302fc13f47bf89ae1efa2e2c5c5000d1f5e28a85a48fab14a4298851104921ba23e9c42f0b6d1f461fa85888bab070c19185d50c191c36045870c8cb714ec24f45f9800e122c2e986290cb5172607c80070b9217e23e7c5630b111f3602580ea8f9715842c445c78b8e01aa1bfc37f07051f2624884b4875f0ebc03547c7836e05d22fec50d09a505660358159075f178433285fc83bf077c18d43a9875215141d747c58ab60bf41d747c38056039a257c4d5095d1a4612082490c4f0b04313806a8bcf197c2f3429d8736130a14bc29d0a9a0a5a345c68b0d2210dc344437f8a720dfc25047c181920eaa3dfc48d09651b5e28686d68b6b0bd43dc45b38b6a15042d947bd8b1a1eee29a83828f730d8c1d047b7865210a23dac3510a611ece2b0858c8f6302cc1d547af859e1daa0fbc1f702fd1eb61b4843107391eae2b085a68b8319942e080068c5f198c317474f86a214ba2edc6630bb50f5e2a585950b260f5c3a747a98ace1e9e1fe858c8c87190c19147a584c609ca3d1c36d076a0e3a3d0c40f07c51e7e1a9830c8f3b0e442a982728f3709c42a983908f33121c24486b88f2f14d41c24795817602dc3604773859e1dca3c9c351061d1e4605f827c8c2f0bd4261424b8496185c035478f8e52152c3c745e38bc601aa3c7c2e907251e3624084be8f17152c1c9478986820e4a3c3c5730d4105060a081088f0b01ac32286650bc11e0e06480a0867b0fdc1c2433b867a0cec2cc478186c60e123bfc2450ea51df60d582728ef70d0c25a476781561d9a3bcc35108c91dde2a682728c7b18f4191477586c60e0a3b9c48109391dc616784a28edf06cc0e9476d87ee1da23b5c4a10a720e1a3b4c2cf07151d9e0a98765807603823b1c4d7096118fe0c481d88b9f0c8c2e7863e8ec306ec159827a8ebf00ec06e475d85ce12ca3adc533093d1d660de827a8eaf15843954755893e14cc2c54753837a074a3a8c1bd03a91d36207874c8e9f0d14279832a84db098c13646278bce197c313474d86de0e4a3a5c48d05c613542594639834e0bb425945c38b8618e419147498902127a3a3c3570a610c0e18184d905fd1d160a083dd08a11d0e1b1839e8e8315b4146473f8a6e169a39ec2b704f91cee1b083aa8e730b8c25747378a2a14a239ac2fd076118ee31d83228e6713ac14a473185860b14039472f856e1a82396c36d071d17562ea86428e5710dc2d3472785360a7c09d872682cb059434c47298aea15dc1954727846201ca392c36d0ab20eb2391c48d095d1c860cc82728e3f06ac38ec50309611c6e17e855b07591c662b0858a8e2f0dc41c847158ace1632389c2e309651c4634e870f8e061a6a386c22b027601ca385c3fd0e130a9c2c74707832e09b2382c69d0e071204250470184ca09b237fc36f071d1bf60bc81b08df715641d546f98bde17de33385f68def140c2c946f587ee0e2a379c54d0b2d1bc61b183868b7316e434c46ef850619e2376c4970aa91bae15b85a68dd301ac19185e30cce18ea373c4250b291b962b985928dc70db41d646e184ce09ba36fc5790aa91b7624684d709951b6e09e809b01991b6628a852a8daf10bc2d146d5884a165a369c1bd09811b461b683a68d9f0dc41c746cd88061632365c06b0082178433285d68d93130429d827e8d8f0a0c13a46c58c6e17ae03585d50bd51b0e004800b03611b06003806b0b8a199c2f145cb800e17262e585c88d7f103c210832a8d7b01b403782c68d770b5435cc00706461724331863c8d6f159c2c546178bc2199430b46b5859e0e0a359c1790019171e2f185c70b8a06dc00346b1817e0e82357c1c10a2e1302356c39f0a7a09f2355c34f07f61192354c3eb08621182353c2e30719) (q (ReplayFast.packedGroup 6 0x42b3858b0b120ffc151868107da02d41fa82a50bfe026240dc27903ad202e316845d10621ba2400c3f50f951fe61b3825d0a7d1f7611386e88fab0b5c0c6876a8f8f1544139478584b21d9615b82948ebf0d941c140b5814a02b41c085ff01691cd60a780bb01bd191628885a4816b1a6c0f686448133159c0ad869b016a16241f6809882b70ffc2c441238ace1f4204cc1ed02b6090412483af024a048c3af80dd005e074424f8827094614ec29c809902051bd615b827a816b159c2c483f507da0ffc0f680b5014a02b41c08645893a120c35c40b5816a07b624281ec8bff06ac149415b8a6214ac040815b024a048c3af80dd06b200bc32485cb04c20d9c04c415b82b60ebc2ff85130c5902d63b280db01c200bc01a80b50482074424f8827094614e4374832d020502d6298852b06b2192432386450b9618b405a85130bc11a3e24684d50961000600086788d1b0adc2d2468b8ab61cd2344c50f097d19fe33985cb0c7f00bc31f4673830606dc0e9460184f61fa413e41938c02064a338c15301b50006000869e8cd302ec12c833b856a09f2196c0a5016a036a168c52b0a6208940f7c78506b1000634a800103de19ac2e185990b2a0b443348729065a140433982450316208c16886690dea16542ba85990ada0914284853103b20adc19d807d0b4e10bc40184790ce107be00081ef0b2a15242a085730aea15dc195859905a20cec280867f0d1a09140c5881b0a561ffc0e9849f0d1e143434281b30a72208426982f305fa0c54344847d0d160e723b3c24303b11cce01a815101c11bd62b682b9047a169411281d283df170c0f780ad0b2a153413981810e7a1fac06a87f883df210441988450dea07bc16884ea83df17ac32585e30ada14c429581ef06b214443b2862d10860eba37ac8450fa9194e16886808bf70ac42d745c38f0e1652275c2450d010006000868289371464120852a88bb0afc15e85e287a704bc06d4001800219b216dc15508c90366298880b06ae178a009c1d30026075a000c001015a036414887eb006a09240ec821383020a4a06cc0ad014a03643f5803502ae09241ab81d903ae118c297846502da10cc288880c836b122426140d981561e1c2cb81b5048a14c41ab80d8836b19d414986810426047a06cc0ab015a029429581b5029e03640ec81d7044a05b436041b58f0e165c298852b069e06d2107c26704e506d633a8293023e0604026821303a61a04112820b041e13a40da81730c86172c1f385d1086a1182149c28504e9000641a800110020a42000c001052316e435041ef86620cbc1c54171844e14aa000c8250002053c3b280db01c204bc09880b5025600bc23083f707e605c429985350ade0e1c32185c30ba618ac16d81ed830a127a0b8c1710a7a0a5414781b50c8607b40f782af000e18820dac6230ba607ac1574171870e040c0b8825f0b96170430e862b05b6209c0c582af05220744274852a82e31ccc29f41038c86170c2e9862b000b097c08182da80032094000824105260014316834f0a61001612080050a6e14ac113822504f500163278241104a00141b18367088a06d441c802f104a190c2e1862b02e106d60dd81d682e3188c2fd88250ba606d40eb81d30076061416d86f501f20f4a002c241104a0e1c326800508ba05c429f825f0b9618f4149c5130a5505c6120817105251176017801b03b105c60da817103a50016120800504c214fc149c29309ca14aa149c2410c7a14ac1208517044a122c24d81d2800320942f180010a6a15bc326862c8003179c32985e30bc218ac30c882d0002096441685f7104a13ac29c8363088a20e43168767005e0374070815301f20a4c0f684e9055e14a4147845d04f21f741c5429385260a541578279048a075a3b3c5f7104a17140f787c70ece0b6c37a47c781f20f4c3e34839869e0fcc22f44eb8bee209419e853f0c9a03e431684e509d60a4c2958245055d0006002800104c220e2326c38506660e1a203c5cf0c9a101a41ac835108b00d4070808100fe14c2303c5c50c0d20362e9880c906b1f5442088330bce194c12c88411069210e1b280f507de20fc1ea48358ada0adc3c885a7107e11023eac7d501c200bc3f547d5904a21042b688330bc617dc2f0861902a61f5429e8367106a03e415782b7051d1f56412838507e611743ea483b8a06165a41cc8250bc6174441d85c50c6a00ec3af8351061e0c341b380b905960bec41c853e908315b42e482bb01b520fe1b283cf070920b6412882c810b055c042483d86ca0f9c21983d487a7097c0c1816f055e0a4a04bc3d3012d0aee2b68131057520ee2f085e30c5617141b38385070e0ccc16d45c9824e04a42d343af875e056a04bc0970b9120e6243862c810b00d41248357010920de2b6843b057520d6122880b8a6214ac1a7880a906715b415c88318a321692416c82d0a7a097c130838705ae1712416c831104e20b43b54831830a06342e283670a7e126c1c3482f904e128c416c2d50c5920ae28684ca8bfb06cc2fe48298a2a168a413c483093d20961b283e70709208e288852a85770aec2d344af85c212ba410c49f03a611fc0d984ca80e301c40368252903f15d427d8596903b053c06d481b8b2a1b643c3481986c60cf240bc18b093d0cf6055833c902b15b439548138ada1f5a408c2450f69) (ReplayFast.packedGroup 6 0x166634a82cf001e258c340818b06fe1ebc25083f307ce14ec04c809304f9002e246855b12aa1df4004800b06ea24d405086810aaa1a0c076855f0b32096414782a30d3d258e0d4827292c309ec13e80c10b8d257e28681b30999257616b84a0919f171442a836704fa024c1c245998ab6123446783a50aaa24dc2bb832b084e14042cc48cf8ab6233c00649578d3a255c21b80e30cf21a540de836303ee1bd43a182b10d0609dc131895912aa1a6c240895b8a7e1674260495981fa033c2a580a092af1a744ab8693077a1a5a4abc0e3060a0f1c33c8695037a1bd43418263126a255434d82cf0fda1c0a4aac84704e5233e1ba88cf014124d61ba893492a72314013839092a3130429988289207240c1cf494f891e13e24a6c4250cc624ea4a5c8af03ad0de61ef8378925b13544964147828e0a6a38bc1af033a0b8c38b800c9287090c4a149498106118a4a3c84308c2117c2e48945810205624a1c8af03b125062bc893a908f0674423493f8ed21a6a1a9c15506a524f61f288b28edb0fdc3b6837f014e02bc0c285ca927716f42ca478b884a047c2ba857712761e2c494834305e11b9e2de86e6927715dc2ba832b084e017408f437f859e0dfc3b449398b7a1bda49bc57510ed24d607e80a0926715ec2be832a926313f425a492f85da0e4238ec57d089a16da0d6c2ed035a12d20d0c1a10e39012602480728607134c18184ca925b123417187390e9a219a495c3750aa924a6174832a924f12442aa492585d2141425b491d88462472491c12f01bd24861f28394914f229c1d3491f822e047c1ec8108923b0bac1ca4347804a0d1c17745998b7a166248dc2e307292466230833108c50b6e1ab82da922f009c178491587ee1de2489c5d30c6d24460d182748c0b001c3028190921f0bd41ce490d8302242e16484a2921310142c7490788061f2a482c15308c1240e29a8828920315e42cb48ff833a06bc47ec371001905ee0bd81c891f706ac3d247ef8fde134a47cc1bd050123de1cc84c28a37146c31648f5812609fa479c25d016e09fa37ac2590de923c61a8852891df063416b84a291db138426746b186c61ac2475c53b04f509a613487208e1b1f2c3504195838a0652044c13f0e1a08ac03980890136039a474c4fd0a0a0caa3cfc593068a1652379c6f304e5021e01c879e80c3046408e808700c11ede19387b691cf098c13748e5815a1f523fbc0a50fed238e443849f11c3060413a48df86c610dc1ce48dd85da150a46dc2cf070d22f60ce82729087169c11385a290570f943e547c186ea1f020fbc73f0eb106561348495032a07da3d9c1b31055160e01b879e84ab02942c1425187ea1eca037c25100de095236bc55b0dad1fee2b888428f530a943d4458384ba1fea082c583020920f62b5883c895f1234257478386ea1e0a09ec49302791a261b283670ba618dc32182f70d1119c617183908c8302fc33843db86a20c2219cc33906bd051e0a383db08a10416082826b001600241948641117a0a7a18ac3b1062a0eaa11fc23f0a55219626b886491b313ec2c948d781561db246ac495038a132a469c2f107250d4e1a9846291a3120430b42d3859a0b4c35c48cf8e8a0ec2466c5610b4516be01081e0889f16bc2d68147089d232e1b888c90aa609c2464c19703460032463c885072123161c8838f067e0bc2461c26704e1064e0c983a08daf0bf43f086d7074d23062b087d68e0f0994383477b8af21dea45fc2b7102522f611881fe917711742f1843b0b4d05f60be88a291730f0c1ca477b84c60a6a268c55b09b20bf42684347868e1dea380c19d0e0122de150828e916b0b943ce47978f2e16221c3c3870a721272459c35108bd026624180988c57145426045c187d610cc22f41398b8218ac16c40e981d604e407448b180f601f429848af80fa01e423148ad83260e72455c759037a14ec26048a981561e02221c64f0885171e0dd85c691230f9444848a7828a0332450c0bf05ea2282452c2651147099c00648a184fe227e29e83a08b6b02fc2da489d81ba226e05280ad0b89206e40d80de91330cbc3744897887210c437448958a661272449c887093922461648392911f158c2c5488d8a321444374488b86a21cda444c2f506191e3628a878c910f14cc2c4488585921272441c35108c5220617a84c490f715a443d487f86c60e721c6c36d071921f628a87d70b5215a4401487b8ad61ba243cc0b3075121de249855490eb103c1c7487385ca0e423f9c3570fe521c605f87910a7a0e7a437c577081e1652436c53510a11ffe12287fe90d71abc3ca4869867e12da433c4fb0a020caa432c48d099d218e059842f0cbd21862a9838e90bf0e4c256859690bb0f0c1c8485b8b8a18cc17b40cf84d603f414d409d813a033a42cc5470aa2132426984d902fa072242bc5370b491dfe0c5877e90ab096c12e85c490a70b6430d85d890a310dc2d1484f846e0722426c2cf1097127429c8382909309bc13a826704ca211e0d7800c908b139429f484184b20adc3ac4835856a0acc2e8437786ee099c2aa458d88061632418c483102d00060008682905b07b435d4001800219b23edc12502621182000c0010d29098613087da9043089410f81d28d9b159c15286cc8ec3120c24e45ff84b21d820c9c539098502d62e08192813318f424285ca8003))) (q (q (ReplayFast.packedGroup 6 0x1692325c20b03ce0a6231dc4270c75130631186428447088c260463b8a02165a2fec5dd0c95167e2bc85948b0322bc06f455d8c5e0b6228dc2d50715141e1f9834f08c913de24784b08957141c2cb445b8ad610cc2d343d78666128a0a3c1470d410a76171829d0e950f1e171879d053b23fc1c8426b83021e9201cc0390b8d09461b7887482f30a942c541478112002a083c361074d031e0b681c281130a0c38386e112220032005c00b0d31008e17a88ac803f10dc459400b811219d4005869f07fa1f2a005c0890cf2008c00580c70d2e051c15882b70d0615e4131877b04e60a6404d8179003e0e3c1c8840f0842009c195863b09ea07f427b81b102f6028417184ab0aba0bfc266401f86de0dc40068107003e04dc0734147886e051c356872b0e7e0e3c06185690ad609ec1f281bb0fe6117a0a3c54506c2153c14e839d0e7e16a434e82f30a35031e011867900160db41c78391081e10841958575028e0ac415b868304c609cc14c8027018e07ec37e415590c6169a0a3c36d028e1a0c2b682590e7a169c3ac80b3085e1a743e2865e828f0db41c7840f06da0e44164826304e6060401380c70d3623140a38704818f098c1b6871712aa031c06484510cbd0226011800b01a2042c4a6869f0ac2055434b84370eae251c15882b707ca1a0c331839504c60e3c0678273053202244aa80270df9055634f867906da0e3c1c8842308220cac0aa82b1056e1a0c13582630b0209cc14c80270d6505561b687ab085e1e2c38f815512aa09cc34e85fd12a5022613485530a960dbc1b88251001a247402d832b03f60a7c0448215004e24842c4425184d2154c2a5836f06e2003414c891d0c75051e38d82fd028d07de28a8950821f223443d85a481970d8c1b380c4808b0b2402280288163032c1d44023801619e401180b081c706f426286c905e621e2011c023056e1a0c158869502160f1c1318579053624ec1ec842b0b7a1e7a011c69507ee042c071842f086e1a5c38f81550d3a156c2fe87c10d26008c34f8251122a2554087893e82ab06f447c88eb0e89038e1fb85a70e7e118422f85350ad215ac13d8155029a0e0c0dd889881631a5433c800b01a2038c15882b7057e0af434181f70d361ebc2f6842f086e16842cf869701621a4c22b869d0ab60bf41d383d70fa21a7a1ebc2630af20a642de83d688af06f43f141f7801619e407182b70d060af415f86750d2a03443d785ed085e10dc34b878b04c62552071c69501a21db434d80e3085e10ec21b86970ed21a742fe855b0d2602c416783f508ae1a7c184830f08b600e434185ff0ccd038e34a85a70e7e14cc2b4827b04fa1c840dd81b701c6030406185d3101e17b2071c6950f561a7c2d3856d0d061cfc13e80b303ee1a742af86970ab6038c34982cf08b51db633a80d10eda10bc21b86970f161c7c4aa478b86ea0324135865f0e361a0c420869c8edb1eac2d3873f0d3e157c13d827d037624ec1f287db0bd91c7e2a3871e8ed312040de88f90e8b02cc1d482f309851c860c6895c8e3f095c2a987b104f91b9e009803e8bfb0bf43e281478166051a28dc5fd04f5051e2ad828104fa06cc29b873f0b4a10bc28687ee81c71f1438d87450aa6051a005c69901c60edc1e1800b0cea1a5c34984370a360adc34186e70d3e0ff445946e78d2e15e449d84371279146e21b83530d5a1cac39f85a91166030c13d822507f621ea071c0e30d31128626a848d0e3d116e2bc893b07ca0e0c1b084a081c7002c33c869501c60f1e400869e81c71a5433a83f7078e0afc15e80e30d260ef434b843706c61dd446f846108be0e141978155021a21ec22e8807107a146c2d140e3878e0adc34182bd057e1a5433a86e70e42055422d85d10eda1a6c47d80e28e431a5448a86748dcf1a5433a83f711650f1e34a867507ee008c1de8697086e0d8c3ba84610e7e0e1400c8155029a2582011c6950cea0fdc34980231166116c1e3869b059e0dfc1c1830f0a7a073c13d43c7878e038e275853080471a5448a869280171a6400583b70216034433c8697086e1b9c34f85610eae210c4a382b1056e0afc1f283f907d21a0c131826f04e603940718181023e25640118955001a1a6c3908681128620c437446e780161b9c212826f0a9a24ea373c3c301ca1e2c37346df804a0bc2005c6990cf2002c36f82b70ed120de006881583521a023d7c3e507ea250434f45ed88c2251422f426b84d617b236fc00b0dbe1a4c1de8697102a1da647386828dbf09d4370826f04ca00340d488110d0117b606489348b9b244c17c40b1859e0dfc3b48383030a06341b385cd0bda02c2005c00b0d31166626784c902ee213a14ec1bd03ee23e4475829c8943098c050827308fe060425043c78efa153449c40a184c61b7a005c957097219e434a800b078e1a5c18284370e86237c06182f90c66028415e8279100e22bc0eb819980fe2522050c4370e5615a42b588390c59002e34a80e301ca0ef42ad869300161544131826704ca1a0c006856d056e1bd42ff8837001e16940d981b70a1a134c17980870bd6171c45d8261119e1394407400b8d2a002c15b8683126a255434d8199001a09a405041998d2a258c050c68103161dc2005c69500161a6c2cc88110d0209cc2ad818103320dfc00683e507ea0dd405080ff023e1a7c49b805f0655) (ReplayFast.packedGroup 6 0xc0e181869c8fc324b434e468b8d161a720cac1950d391b5e36b869c89a3134434e47dd90ca1a723e4c7e10d391c8e391869c8f6f216434e44af895e1a72347c68f0d391d2e3a5869c8e371c6c34e41c7838e1a72263c4c70d3907160e2869c85fb0bf434e45218a421a7228fc51f0d39125624a869c8aaf155c34e455b8ab61a7226bc4d70d39136626c869c89ab135434e44d389a61a72266c4cd0d39132e265869c899f133c34e44c989921a72249c4930d391236246869c89bb12e426e430189720c0226fc4b909bd1ec62b985948f43074c03d81d48ea300ec3a845818356123c498415782ae16023b1c749003612722e0c0bb1039113e442874c86a70d442e0801f086e0fec2318353029a2234427852e824f0fdc2274125824e0492388c3f50b1d1c161b683b7071d1c062b283e90b1118fe122863e8dd715b437541298176036c1e981290d591b8605d814b01b5185e153858a89830a9c38c444f829a1182188c56702f10ba6171842511710b7e40f82ed03631d3419541a98f121e820cbc8e90f91048e0c58754819f099402ec19704e5002e34f845500161a541fa80cf03521a6c091826311f609cc0ce805d0b1d048e00586950d3e048c34141a98d3e002c34a83f506221a7c005869507ea042c1438589110e14d42b185650706205c2c782d5028f130415440cf8d3e002c34a83f5039619b43e885350ace158c2b286830f2e1fdc1c180ad019e20b434d40cf84c60a1449e405d915a098c0a3895504be033c07e83270f6e0182005c1cb001601740bbc6810fca0a4c0d48087801a0a14370405d8d3e072c005805d010e072c14981af050a1c02043c2050d36244c18a8891094501760e5800b0aa600ce142826e8017002c02e868106e2154c019869d0efe255434d405d86e2154c3f28963001900ce019805d00160db422a814706de113a02ec42305be22e2019c00b06da1a5c22a814706e20dbc0e5869300461a742278423006624741ca800d05920ba43f2869b1226128a019c45506da051c17f836f089e108c48883710aa6153c072842304e6255408f88ed00be01740bb81b0801711540058697028e021c1e1869300461a7430b844f082200cc1c9891104ce099407287ef0019113e2ab832b0af6147c2df844e8c2f0f0c211839312220d0c09ec0e5023d00ce2ab83c3082215f41c989110aaa039424687b0804706f417a80230c2e1eb426284390a76122424388eb04fe089c0608032810f1a5c1c7839108461044164832b09c604f4382869d037a1c44171869305ea008c30b80870f5a0c24262843911d60d2c3ee47118fda1c42382c55710ed04f61c783e50e0a1a7a005c69f076e0e3c1f2842308220cac09e800b0ab611540a388770e0b098c188c6830ace1622005c693076e11540e5830100161564368842f116504f61db838f0846104419583910d3e115417183110d3604f434e8705126904f617e813d028d1c161b6839105921c743f2800d041e03240c0871b0e091c3647484b48ddb12343b1431187ca1c341b683b707220b7c18885590da211344a1893306da1c741db8391062207a400682650dd90f760c181890d7105061ee81408633090412485e683d30dd406483ac8067021c37485e306961714019830c81e315b4147874101e203cc0f440c584fe09ec09780c483bf077c18c494385be0caa3fac7f50d01073e0e780c6928309240eb4155856e0552346c56d0d1924fe1678692874b0e9417f493d84be1c0249dc0bf06c60e843ef827f0f2206dc0de81bb0266201c17c8035113a18ca49cc729084f109c33a49358efe1a02380c6e10e020032491c24904821ba2005c00b0d411d0e31786488b4b10dc1d144bf8a1e12fa15cc2b9051a08842d24325864a0ca428445cd86c61d0c1ce80c10b9924861cf839d0186201a42bc24510ad213e2d185a9043a21ea067c57f019e03f442748ed8aae23b2488c91104e9244e34d8681031619e2488c911004e244c11782f1064a239c370811f023a057408449158ae6165a489c911033a1b843c549118a8609ba438c2730c76207c438885e91bf047c467c137021122b634f868105461a0a44fc8470e95226634f868110f31a0c35bc2a30d6d21de2bd887690eb049c491410f869a0d54087487186de0caa27bc4fd09ed213e16181ff053d0c56443849e858f0ec418a8300827704ec163452386c20cf227ac273109e09ba119c4f50466148a431c3650709215e0c581d287a7049c1e9425f835e09ca0f5c25f03d61d023afc3ed0ebd213e0cf8284901f10dc43847ef804a047a3e2c2590f211f061e68928897f121c25f47b3817e1eca0aac56d02aa1cf23d9c89f0f211ec6117811e8f5f0f3c1b4839c8d6b02fc35a895f05011eae2bc883a8f3b0bb41ca478b804e003201cc03300711dee1cd88048edb012c02188c48e3f067c3d246b590ae1e421bcc09f06f10c6e35a83ff0e3d0126024831a824b04942e4853704f91da6096812b0e7e09f20d0c4d703411a261b186888003072c000471d878621ca36fc5590e3908be1a186de82f708bc0bd41a1891a06821c4c53907111d5e42a827c8e8b0b241f287748e3f0b3c38bc387093a029405680988bab12743b084850baa23aa2fec03f0bfa0d62383c1a90f4905ce0b981c28dfb00ec0eb41ef806a00ec0f746b386c6243a32fc6f50f66)) (q (ReplayFast.packedGroup 6 0x128a0ccc52b033214a20fbc3e111710666041824a83270ecc1c641738b721a620b6c417077e01ae1c7806b0729019626c806481871e2c2a140bd85ea1ebc1d0890f0c5a02f4221405383261eb426180c10f31013e029804f04b2030a0b4c3b30e59058601385ae82af193441f80f18c5a110a061c1eb01e101de0b4816100e501d61ae847a80d70dc4172800c80cb12540e28742803f0f143e64003886e000c035887f00ea1a7a001c01f00d6000c15b869f00ee030c03280bf00ea1692061c8e70d0e1a1413783c30aa621cc4524077886e000c15f806b003e1a7c466815700ea16943d6827906661f2c1fc87fd1119002e005867480eb10dc466800304ee15840b9801f057a0adc03b82ad00ea06641fc83e902da0e6429f80c309ca0be431a863c82db0e7c13f836b097a0be431986370c1e18b430684e90b160aa4105816d038606242e24157886e02fc0ab8077074505ce035817307fa1a7a0b9c06b086e05cc466869e82e7000c15f8437057a0ab42308153003e083403bc43704ee0af415f8807044a12f40fb401f91e2000c2ce801f0a2201ac34f8003057a0afc1f483f91016066406c406b80d601dc00182bd057e05cc0cc874686671bbc336420d8f5a08320d3c1a712390ab64a3846082e710dc0b9880712421eb4436820d8a2222343f9891908be0fec0ac4173886e0d4c495406b80ee000c15e82bf086e02fc1cf83a302ae14d41b4880710a201ac01d894480d710dc05f83a3000609dc13f8077073e14d442882bd057e055c035860b08ba183c40383690b0a0adc0e1817302da007c1a9888d066a0364156820d049509de29e8277073d07de0fb827e844b10dc29c80c3073907de47b895a818714cc25d885080ef000c21b890304f207da032c8e70cd5000e40784370d5a1cac2d4873f0186030429a856b0ad209ec1ce8225097a1fcc22f80650bc201ac490887b0bae182c199830f007200f400181c280cb10dc2d4873f04f60894032407580ea01dc23149478102117a032c0650e5606642b585690fe614c24a2c35111662234199830e9257056444147fd886e252c0ccc43703310ebe06d83af01b91c86133892a8a5b147429641b5817e02ec2e887950c6a06d21c4c0af05ae0e2439046bb8f9e07b42c48533093a1c8435d418d831a1ff244ec795113a178a4a0c03512810eb62a982670759250e26d87128ba70b3c24e88db09461d8429c8485002e029c1c185d307de10043214871850621c2016c249005a0762239c42f069211ca49ec16700e524de1f0859491b30f8446c493587ca11e2468c41b0b2119860de88d08abb1574318c77f048a062c18385310a560764410883109460d441a780150a3a0b6431886608abb09140c58307093614c40ec881709460d441a78357002a14cc16c861b117503ce07980f50d710c1e0c5824503b2128c29888b1002a0c1c2ae4347891a1a3c1a384b4926706f401d87510dfa1e240c4823d04861e52498c559089216c2461c40b08360caa353c36f08121a9a429c41508120caa32cc0610cb20472420c81f0c760caa1d3c55b06da0e9a317c62f0c7910e6429804080630bd41a8888907420e8c018836b08721b02257c50d09910ebe03c83ae87c30f84420819d095d21060d783e0895f230c2ba85770f0e0cac42084af0d26003449886790af21a0c04883e1030206ac27581d303b21cf415d8038926306941f0484187c221040d28678908315e434188410f0d230e2bb886687c315243948501096a0cfc37943df87be0f842aa489f888a194432786350c5a0bdc25f4871834a230a434c409071d0a761df829c8e7313542468738874f0bf41d3408d88ee02342394699882e16520b8c21d02e10ae62b682b8877b109443841e9877a07a222ac3bf113d0f2e22a83ca885b1154216442b88aa10aa214c45508510f2622a83c88b7b11542de45bf88aa16fa228c45508a111ee23d869888eb11d434c447988f21a6223bc4770d3111ce239869888fb11f434c416982d21a620afc15f0d3105860b08698881b103434c440b88161a62237c46f0d311026204869888d311a434c43b387661a62238c4710d310eee1dd869887730ee434c43c5878a1a62236c46d0d310d761ae86988897112c34c4447888e1a62224c4490d31119e2338698882b105434c441d883a1a6220dc41b0d310d6e1ad86988833106434c416782ce1a6220fc41f0d3111ae235869887830f0434c4417882e1a621dfc3bf0d310d161a28868925b1404257489f8a9615d444f47438ab60bf4267465f86da0e4a127c2b70cbd0936127824d00e507ee0fd84fd042d19fe33f81d7006a17422aec32f05b21d0c1ac43f18b1614cc24e849f0b1e24241f8801b0806157248ec4db0eb924461e1829c8daf136436b48ed85461c620fec1fd00e52356248800c917312342aa41e985fa07a2453c3b50e35227e35f838e9123038406e81510f2921de41986078dea1cf40e180b70c0d2196103852a90b302fc39e484f86da156c2aa40f1854203c20dac2f7036906a6399803b03520372376c43b0b9211821d3c3b5074d12e6122852a875b229c1d64233897208ca34ec6ed0d3920b644f869c858f12e4163465f8cbe1a7235ac6b50d39207646a869c8343068434e429d853a1a723dfc7bf0d3916662cc869c8943128434e47ef926e1a7236ec6dd0d39) (ReplayFast.packedGroup 6 0x179c32884450559014e28781bd04b21d6415a827f0bfe034c3d6858100a5034e28784bb073614fc231807f8ae21fca009c2590eb21cbc009866c80f3056403c807f03ad004e09781bd04b209fc05f80b30eb20ac42ff8287016a1434009842f0d2e156436f85b70a9615cc37d83b1058e0bcc18084c3100a0c141da85390912034c06a8035005e06d206ac0e112820352069c14901a6035c22c8001070a075421486a503020d12009c12f037a096413f85ff016a06f40e582850026035c47081d4802706f44a084631106149c00981b4825f09643ac81bd04fe1bd40978173056219b4397869f017e06342b989310d2d05ce09781bd04b21d6437a81730e5e19d434f818d083e1ec20b9c2590eb21cbc09781bd04b209fc059875905621bd405a850d031a16cc217817308921a7c34b857301820d8c3598549073a21fc349868109760f14150853f0ae20a2c12281d3041e0f740a4805508020452107c7c303ad0636148869e82e71a5434f857302e505e612c87590b9622c441a412f837a159c097818d02f2096413f80b30d2a19d41e0841902ca0e5407386cf0056008400681d70fca13aa0c6c12f037a1bd435081bd04b209fc33680b3017e1a5434b836d0766156422483aa825f09640de827f039604bc3368285031a212434d412f816a09643ac82b1056a159c07180d10d9a06f413f82870cea143c0ad81ab0d6e14fc097868083570d9406585f50c8504be286848109761a6c0d5877d0fca083c2a3854d001a12942db805b08ce050408e40e384b21cbc3ac40b5816a10bc18c86d30a66168c35040b588ca02d409783bb01c50c6623280b5025e0eec22480e285cf1a0c29e859e84f31a6434a412f837a22ac26286c9025e1b4c244853308fe115c05a86970d362204060839b0d26168c17381d503ae060412484eb0d2220d42e58011003609e2173c6930a5609242758691106a172c0088015035609e6378869505c60e7c386421d8d2a1c943504197832e1a02088c01303ae172c45785d0816b12e413c86d3090e122429c8533115606f4364812f098a115c23280d105ce000c060839b0222074c00980b48223087412483190d22187c14481110fe61c041ea83eb055d044622f846302220562173c2e7043a09242f5863711e20bda173c74f0a5e0bdc1ab86370bba0daa13cc59d0da614cc23f858b0d3e157c2bb82e704ce1df413c42e7839600340d784b1096a0b9c26f455f8a06157a2c1c3b706da15643718671060111963368465037a02fc36444658cda06f44a0859d0396160c36986c9060a00ec37e875108fe121c05d893309be09040c0868108ca003c00d830f069a199425984f70f821ba22c1c1bd128223cc36984c50d9212242c182f701760904362459d88ae1a6a2c1c6fd0026216a06ac0d501a6004440d821d0f29160649180128aef099445e455f89721a02041c4810f1a1abc04145498dca13fc46185948a8b096429f4541926e14f646c88c28a3b06ac3404517835e13543ae44e785aa1eec0ad44e58b021a0221dc83b0d01087e1df841711a5027e04f8392826b14c410f8528824b10ec15f87db0ed2049409a419b83361a020c6c1bd031a25040f687950482145c29544e187c21bda1fcc391071e0b241f28892861b23940ad840307da1ae405283d3075d0bee1fc858880f70d4431686e90c660bec186807b0f6912be12c82b70e81129e42182ad0bc506e624481b90c55129626284c30a1a17ec4754473814a0ffc04c4465837a1b4c36484890f2900c617a8583114202fc0df81c1006106462b085890a52168c1f2847282df05bc0c842f985f214aa1dec5890aca1aea16ec481059e0b54344415586da055206fc62f05b9020601b830d0102037a1d2c3b30da10e0e23283cf08c50d4e1038748869f0f9c1c14223844e088a0aac3b302a90d0e150856d116e07ac079427984e606040d2867909d61d4a127c15f127901860018696804f009c34986950d020184127869b02da033c1838678849f1154212839f108104de123874680c31a5403086810d3610943d18697000618c433c80cf08f60b2417284a3001a060410740838a2a0bdc31b87370a56020c1a785eb057e21f2013c0270d2901861f086d5084a207c31d82df026e018449484ad01fe09cc0eec265001904f613c83b0826f109440f81b0804f1094182802707260e542a1847b0a9e15142a583a504e60ef40c0869b09c21d242cc4027884a0c1409b802704ea09cc430826504ce0034012813d0525009e01381dd0daa0d0425682f083bb009c212854b0af21ca41f085770cb20d0c36188de826f0b242128305026e09cc1378181034a23240d181dd0d360dc432c835301fa1b5448a86830e0615242a0855f049e1a8209bc0cf084a15342a9826304ce1b5432b800d05be009408f811d026e0c9408444958ada093a23dc3930a860dc4464827286ab0d54298424b8b06092a218c4310b990da62a484930b261e7c284414f829e0afc1b444438fda196a21bc1530ef10fa61ca865f07910f6e44a858a873f0efc353439d89ce21121c6c89712410dae37381d686d302ec3b4843b02690b6616c8019002a03821a9c3930cae245c1394335894e1294257852885f312743b084810a3909e617983da84ef158c2b2863c84bb095c13940118022005c0ea422584ba23d2106c38111c2)))) (q (q (ReplayFast.packedGroup 6 0x91442b87e70eb607b4194835905a219242e4832d0b95041e06883e5083e11ac233846101561a5c1c2855b05fa041a0e4c2c303910c2e17a830a872b0f541ca40d589e603521b4c3e5086e1092128c7ef0d7d05161b483a7028a094422841598ca605642c9450581fa0032213c4270a090de62aa83790535125e24984e109ea134c19382fe837306e424b450987ca194a282c4110655140e17982fd0d621a5a05ec2f5097e02f2216c42f064e1acc34b410b821610b20b5c10b02d5018e0858062822f045c33a411b823619d208ec11d0ce9057e0af867482cf059c33a441f883e19d220ec41d0ce91036206867482bb057433a405980b219d202dc05b0ce9058e0b18674884b109433a405f80be19d2211c4230ce90406080867481f703ec33a40ff81fe19d207ec0fd0ce913fe2cd85bc89fb166c2dd44518b36114227cc59b0a49114e2cd845289ef16dc35044f58b5a1a82275c5b10d41139e2d986a08897112c35044e18a3e1a82161c2c30d410b1616286a0889b113435044c58a421a82261c5ab0d4112ee2ab86a0895715f435044a78af61a82252c5590d4112862bf86a0892f14e434440b5816a07c2027c2a1009d12462408762891f0ffc27343658f1e217a1a7c365069d121e2a989548873005421c43ad8a8e0eb2224c48d0a2d10ae2ba842a888f123c24341e98ab607a2215c4fb129d088611087f0849f093c33a4421888e1a82113c421044d0dae1c485c706d50f9e39886a0825704ac37c4329865e128a193c4490d4100161f380048463154c1184253871e2184118422986de0f04434408b81aa01c411482530406022c1938329123e10aa08fc11f0ce9046608c8674891312440ce8712890f04bc0d6441382f613e2208c4130ce90a36208867481eb0a3414781f101ea10c2232c1c502fd118620f867507ca22a43364103859e0b5416b810288bf1f2c34f4445801619e221dc90d04e503e612c84410c9e17dc31680f909d21d920cbc2e3073e065a218c3230c250a5e329841b08161ca43fa859282cb059433a409d81360a7c14b81430139088e1118133033110a647e838e883322c436540dd8d96037220ac3e108750f5620c8674878f02ac3cb43bd88060b741ce43ab8836089a1cec40307790e6e152871483c308dc0f042e585ca150a19ac2c910120cd21ccc265124d0e5e24f849d031e061c09c413182620e821b4c36d114d0d9e4708770868b221c40b433b88621ae2192c56f0ca904c609880f0833714544328748832f066c0cb431f835a15440d5412d84ce06aa08ac12d022902e605c80a301b505e624b817909f10c66205832a85d309643ed833a85bb0d9c0538384843b0634006821d0d050b1e28e80d309690b0616b82dc815b0b5c056876a82b3056435f42b58a8608c41c942ad902a22d2145c21d043223f2118c18d046209ca140c267106d08c640a88fc845708c4115801884d31054195424d85fa1a5a102c2050649090e1028368847b1c7c340422789561a020d6c1ad0d0107ee0fd8680843f258c340421d8e0e1a0210cc2690d01085e1268680832b0654340421589421a02108c8e90d01083e10288ac8403081444c41ff840a244a0fcc4f50d0107d627b868083c71eac34041a183421a020ebc9250d0106d647d868083571df4340406f840a01ba082c2050209067e10284ea831b1f94340405980b21a020c1c2110d01018e102806282f307e43404173840a142a0acc4ff0d0104be27e868082230814284405b80b61a02086c20503fd03de102820081c7085c340405f80be1a0206bc5050d01035610c868081a7140c34040cb833e1a0205ac6b703e502562bc829880ff00d43b3402f837a23cc05a807f019607543d08821005e06d447c827f10aa0252065c1bd11e606240c185c50c66032c4758281098602fc17b40cb830606f447981890b8a089c04a827f01761e54121867e812b089c31286330a76096426182f70fbe168409982c080ff06f401d875112661bf43c4818911f2090c11e85cb10ea174203cc41704e60e3c32b81a50346087a029c4e10d01012e0fa8680804f07840f1804b09b9006610a8680800b0d94219856b063e168c28c883d0dda129c412834f11660ab423085d10c3617dc00c810d012a172c00280f68047145405a40138ad21912008c0e3002204bc00585730cea06f42ff82590eb20ad400980d100f20ac413f80b50a1a009c21785b70ab21a5c011839b072e1a4c402869b00a60ba42838694804f004409781bd0bfe09643ac82b50026034403c80b50bda118c01383e70a1e1fca013c12f0022002c33a807f004d0046071801301a206f409782590eb20ad4158827f0dea17fc05a87a901a60fdc0658011044a1a7c06a8681037a09140eb867302f103562b9850d0a1e035421785b70a8e15643be86970ef61a6a06ac3f708c2117c41c810d0fe606ac2b883d481a704bc06980d500ff08140718573002606f4097825904fe02cc3ac82b50dea17fc05a86950a1e035c1e183c704a21a6c3fa8481100a165c17983e5043a1a5c1cc839b0a7e01fc22f40d78d2a0c0434980230d2e0edc10e40d5825e004c07180d3037a09643ac82b5056209fc2ff86950d0215cc05980b50a1a06f40e5824503a619cc0c089130b061a5c13980c10a8e1f4c08840d38f521a7a065c781104a0e1406585f30be2) (q (ReplayFast.packedGroup 6 0xbc203ac0750002111434f80010cf21a6c1fe87a90d060d142508263051609ac05dc49f00fb11fc24084bb0aa901d6000869b0d2a111433c83bd0d3d01661e084a710a6198a019c0cb0d8d0006088866d00fa00040e5869b0066016405d829100e902ee05d87870d3200ca05dc05900660444336807d0002072c34d80758d3e0a9c1f883db0b1624242c786b7059214dc3ad827707ca1a0c0c981870c12098c34b844302621f640b881c280b301d4148805880eb00cc1ea85c300b31a6c03e803307aa04443368001040205a425082630d2e110c13982b1071e2322019c69500b20a44019807480b31a6c03e81110cda1a540f0869f02061a6c03e805900020444336869503c21a4c35b868311c6123c1f283ed041a1c5c1be80bb0d2e02fc3ef812902ae077c1d740bb84c6128425283270772081c23a814902be059c39380e100e603f401588c902d5016634a81110cda01f434d80bb01e21a7c019c2910d36044433680ab00fa0e1c16b82d50dc21e1c0f0869300b21a5c05f83630fbe1e0406d842f02ae0f940a484e30b2200cc23c40598f0e129419383b905f213ac11c80590b3e04ec23b4059864e129405586e107ca230c3fb886300b2138c270809902a21abc37440f183c2040a05dc1110d36000403e866d0d2a078403a82910d3e123c100814307ca0fb438b82c905ae0e0405d8697017e1f7c09483af01e2077e289823e81771a4c0e583270772081c23a81df0292140c06d80e109021abc05d8418840f0c9c25284a106920d74294850d07ce13da0a1c48f0fee212c18a87cf0b120b5c0c385650d7101d603a8787053101d634d807d022219b434a81e10d261a7c03a86970d6e1f7c341842f04c608cc15882c3058a1e44039853702ce0d7449a858880eb0c9c1dc8075028621e203ac16700e907860f0869f0f0e0a4446d80ab05310786167875f0ee2236c425849d031e11ca0e6c4030e1105ae25082c309ee08b40f04143864e129425082f909de13aa088c0890001040e15383f080fb03ec03e8001014f032c188808d8f4a1a0a03ec001019601f41d283c1076609cc1b382070eee19b434b82570a8e11a414d879080fb1a5403e8403000202241e3866c80fb1a5434d8001002e1a4c34a801f0cda051c24783ed047a1a0c2b382590b161c5c1be83250206095405b828904f9019e3778274803f072c0b286ef003d0006000867880930e6c20286e880670d6c08840018d360004019869f0f0e0a4413c8291052e062c3c380670cda1dc43bf8693097601f434b832705f20bf41dc84eb09c20ea44618143009101f60c5865b0ee224ea033c291052e067c068818b0ee21dfc0ec8831094607b400a8067105e17141f780a710c5019e2ec865d007e019c03e852c809311dc046816a8067000402483110d06098c019405981b60e14059873a80931a6c0008049078201641f2837b060e094a058c6970d260bfc33084930825016634d831504d6163c025c2a50d05012634d80010d2a100c18a801703fe1a4c025804906920d7420186cd0d06119c44985890f9e14c403982d50aca0484491404b88060162024c6970d260f1420186cd0d06098c02588930b120b2416a82770c6a0bdc40282fd0162012202cc781014e0e72000c6790002139c34f400180b219b434d8001033e0c1c0c5852b062a1d6c32d88e500fe19cc0e98821106218043f4830c8003139c34f80590d36000434a83d5056a243414940018cda084c00040358a1a131429581cd0fc500060a383ed07ca07b424788e506f6128c4138755105e0e0432186b90c460aa414380010292057c0b380e1065a01cc01a821b0bc5051e0a3858e80b3139c02c869e827f0a4434c40fb8d3e0a4414b409b8976129c24b40598d3619e402c81ff01361a541e0890b0729026e34d858502ca067c00b83150d260f941e282010fce098c2508349023e11f423a804d0986192a02cc67902ca0d9c34a869b002e01642c5858f0ace0f94341811f04c6119c07d834a80b307b44778165028e0f941f683ff0b0e047c08c805900b613cc0c087770136120422b87f90a1e1ae204dc693013607a4278409b89761a4c1e2869701361734073842f08ea0d2418b83130a52143427b84cd027e08d403944f387fe0fb40f688ef104e1ae404884f1831a00320a3c8930b121f3c16a85650ace051a277c239058a01ca273c41f0522170a238c4f109de1f2214cc41f0b2908ce25084e7053213ac11984ba88cf098c0254367874a0f5415a83bf06cd112e211805f023d081e1d283d504620efc10343bb875e172406d429b856213aa07dc4a1058a03ea025c4a10586012a07dc0fb05350d2e02c807281630eec22580b080ab0d2c02a40d581aa0062209c4bb09c2129c20984d288c3016c08f404b80960a621c7c0fd0535081e1c9838f045e11c408f416d840e128a02ec417077e05b4430805c874b0f541294367845e047a18dc0fd02310be619384a509e904c629a85630aca0bd41668131121d0a5619384a50749089646589530f3505161da814480ab0fec02a82cd066d025e2b68295012e169a049c0890cf1005e34d82cf070e123c3af84a30ec212742e980170c8618b429d85390132188c32e83db0636024c336836705061bbc0ff827d044a0aa415981cd0e7a0be2221c4430f211146117811c85a3062c03f88e50ee2) (ReplayFast.packedGroup 6 0x1a0c480826304e601e41b888c880d321640aa8696808b000434d803d0cf2022433683050ee201140c08187031e09cc13188770d05009604480010cda1a7c27f869b007a222c12183510a52144409a8137004a1a54001814f0d2e199c1b6855b06120284166868310061baa02ec2d1060d00f602e803d0029017634f86790d2600f4034805d0d2901a60008093007a19b433c86930132136428180690d2e1f7c05f86b5087e16843dc82bd0a56091c403406987720eb43f680010d36128c24f875b059211fc023403d80fa00f2020c519047d00f600080030d361a7c34986790d2e02243368083028a1a540348181030e063c020402580020d4434d85290a221f9c09b8771000a009416788db030e063c31e86b9061e176c052803c80cb20441834015848a1a6c0c580010aba0b443f381d909460ca400a404789b20ee417e80650dae0c741ba804700190266000869b0a2a12043a484910d5e14ac294849d030e091c197835910d6029c32382bf0ead005645880150bf901f634d818b0aba01a634d8001000a04dc012875b104e20bc40580691175015e200834d066d01563e484710e8608dc27c40458d361dcc349404391961db2013c2a1004d00a62b68544804f096415b84af0d1a13a41a1402587e6015a00cc42305d60ad2003c4bb09261384265400180021a6c0038019004a00a43498027008a1e1c044866d11ae1a540a984bb06a2072c21b83e507d60fec2318529026a10bc28684f705621754164847a804f1a4c1a8869b090213743a48181030e015424e81370a5214c409a850f04760d4c10480270cda054c1c182d30dd2028c0778112804f0a0c01381e504e2010c0be4029804a006400380010d3600a4022c70b0d3d00a601484bb060a02243368153008a1a5403e86970d561aa405c8641072e02a404c407d86da0ed417e872d075a0942022c0890cda00a401bc0ab07ee054c40c890501b61a5c21780b30a461a2a014c305039601d424081530e92061c24e86ab026e00a41cb843901460382014c2c10679009600c80070d3600a43c380370d2a10942cb820508f60b24251818104e601cc133826305ca009422888cf023d00de01b866d0032001c000869b008a12ec09b807d0302061c0c78041059e236c1a7884b0ec202944064041826e072c3498503015a1e5402040ad843608fc28687b704e5029e365889c80fb196c3b8849f015a1a4c23f848509b2140c26784c90366143413f823f0f29011633681cb0902127c3b98187031e04dc357886b0083011444d85d90bc6010439a40458b820372014c0370d36000400c80070d3e19b401482010942098c13980cf0302068c47e80ba80531a6c34a83f502850066058800100fa00a40a986ab00321a540228007039608f43418259014e1a5c01887d90c8202e40df80a90c0a04e438740a781961e1c0e584a506da029a058c69b0052120402280190d2a1e1c2128597089e1fd2014c07d000e02c434b84bb0396032c11e82730d06154412b86690f8a1f6415981b300520c0a058c00100fa006434a8045000e02c40a9836d09761e1c0e580cb047a1a0c053c0a70d260ed44398072814f0db43bc888307ca10bc2cb87f5014e18a2058c36d09761e1c0e584250b2e1fd42268629074e04043498683014f0d4406886db07620bcc3348531026a092a01bc089000d006634d8001008a001c03e801902a60fdc46b80ab0c820cf43708507120a218c34980db0d2e0d8444f842f0a0602cc25283b08033072c11e868304b219a400c87df017e1e443ec842f0f720ac41598037097a066201bc787097613dc014c50d0331006611e86830cd200643b986930902032c039805b008e221401440198d2e032c01b869309b20194139807304ea154402d87430f92076c0e384e10406006201bc2cf06a21e4c1848037026a199a03ec00700eb0224336405785aa212a022c69f0d360004003804500ae034406580a703f208c411e80730a8e099c1fc868300b6159c2c483e5056a0b9408e82c90d260f2436d81410279015e00080570d2901ce0678067914609ca02bc3f50d360f1c0a34045839619b40658066800f19e4000869b000e062c0224007806a001a01fc5950b2610443fa403581a205da003c007006a157434d40358d36000401a800703fe00fa003c0350cda01d4000869b00ae001c34a4057800201d434d8787031a08c411380570592128c24e807d04ce003438e869306a21e4c0e8853080af1d3442e83910fea0cac1db80b0800f16141fb82dd071200fc0c280070b8a172c31085d90bbe0fdc16d838905ba174c42582d500ae01cc2e8824106d501ce1fb814d05d2049c1558114807f0fdc1c482dd09460b54413837f05b607b42e286b90bb200fc0ea85c7086a049a01ac0010d3600d40ff80458aba1f9c3bf8771102e0ca425d847f0a721a4c41888570fce12e40d981bb06ae14341c6824d09a500d6336807500021a6c01a842501c900d60c687870d2a040c2a3826704c6003402d881502221fd40228411023e04740b1815d028201cc01a822b09ed04460c686f30116038a022c771094601143494103831a087c139800d03021d2441380910ee207b4251869305aa0b5c0f4833b0d2d03c631782d881cb0634118825307260f0c11780f1023e0a04072827481e3094c1e18231072609bc10f80e50896))) (q (q (ReplayFast.packedGroup 6 0x12ec24686b7002a1a0a01ac9110001005e0008025002e19b400d81b5006a01641e08229006a0e94000851d091a084434181ad096a24a4270839b02f20f942144035888a1ea434140258002005c3368025006a0a7427e84c104520f041ea8165072a1c1423e8477067201b4229403580361304222401b8002123426b86390506069400d40258002158400b866d036a00d401b83c1074a017433c86830bfe1bd4447890904b20adc01240378ac2111402587a6806b000428e848d09ae18e4141801b90e207741384019836a000200bc69f01a2005c00c81cb050a239c43c401781a2005c0bb40198cf2005e000848d09ae18e40d28072802b000413184a104e623fc2aa400b800206ac0968577001a111c46e80190069001624c8001800a006c00b8001002a000c34b836d076e1c141c8833f00161ca427f815880171c141b683b707220cfc0058017002a1a7c08587a907b21a0c13187830439006e00d8005800a1a5200dc0150036072c0bb401b8002005c336814f00360194000801700061a5c336800b002a0514349843709fe142200dc69f002e002c1fe80608017001434a8017002a0004005842509fe194a005c0170016006c3368015006619e200dc01b0d3d00d6146832a8037000400b869b029e000c2b08005002a162c030870105f6006c15482b710661bac46080130baa116403d80f0800b0014000869b002e00d400a869f09fe000c01f88d70d26020c01b403f8ca624e401f40058cda024c00b80010d3601041fb8005014a0b6c16e8003008a049424d86c08083010403a86788083010400b8001106615b401a80150006096437a868d0dd60adc39e81b70a2210cc0958785051e07c415785e90c3101060208001002e005427f86830af200fa022c045030a20bc2f74045836e096c06240418d3e00d600b8801000100960db80f4802f009400b869480470d7c23c401780020104011803502ca005c00a87cb07ca04640768045008e1a0a022c2190089011e34d80010f960fb40f6856102b600042b085ff0d1a1e14274843101690106011803502ca1a7c20f80150082063408f81190fea016c07f800c8083047c2cb805f0e5100d600b866d0396005401a40178002008c00a8679006619b434d807d0ac2005c2c5848f0d261f2c1f6871700360b241c082a910660104023407d80020054019866d0d3608f434182b70dea1a343e2881300fa06cc286869709a22134349407d80021a6c01182b70dea1bac34687c50cd2204c419801303660f3c28686970882101c268865105aa0f5c19886930c12073c187407790b219a439e86eb0d1a02dc07c401b8d360054000861d0c3e180c2e78483104e1d8428884ed003605ba030c7cb0001008e030809300c2009434a80010d3601dc34f80950936008c00a85d30d260294048884b05ba0b542e580990c220c840f880a300f9029605787d4812310041f780010d3601dc34f80950936026404880a5090615a43fc40a588020fbc00a80010c8618540f8821d014715b407987848133000435c85c50026208c124845c812b0054000869b090a061412d81b70dea05d413d821d0d06079c1588267012901f610e81e90d2e10f42e64077920e0002030c66d002a018433c8069004a1a5405580010d361b842b688330ff6216415b86f50dd61f5c22086510c9e1824063882e80d308f43414065802a000434d84810a2a1abc0cc4061800219b401286950d36018400a869f052e02ac472806507ca0e141c5851b127e0c140dc810680cb000433680250d2a1a6c03080ab0e66239434f801500ca24043fa81ed070e0f3416a8069111a14a424d81ef112101a6055814b07a60cb400986b880cb000433686950d3602ac39988e50fd61a0a030c001004a01364838694804b000401281cb00ca0184000882b00990186000802503960184032c3c1077e19b414288e7003d018634f8015082e094a026c01504a5010e1248354804b19e40008025077e0054021804d0e32017602583a4809b00042c284fd077e00543e583e5032214540ca82ad0851010e012869f08aa105c1df8015009a165a012c0150d3600941e08283044a010c46580eb01d223144638077042e058424081c6809b1bfc3fa4025804a19b2022c11f0232016c28240418d3600042b080150902145446082231051009600a80cb00021e9400fc0690d05005634d801f008a1a6c00f818b004a000401e8041009a19bc3b88014809b1a6c000805d003d00560008025007a005400f404180021a6c012803d003e01041a2818b07ae20c40f6812305460a9c1f2824502ca047c026820b03e6184c19183ed0d2901161bd830700fa007a01ec5610fa21a5200fc001004a1a6c33c801f007a1adc3e5868307ca098c21d847a807b009400b8694803f19e401e8001004a007c02286930f960efc1f280cf00d50116000866d007a00942b0869b0d2a073434987cb091e0fb4020871705920e0402280478cda0eec05980bf0d2e0ee4023854f0e35011600080250ac21a6c0cd858a803f19e401e8001004a15843498617003d00f600080250ac21a6c3e88695007a1ed43e5858b07ca11ec164816c807b009400085610fa21a5434987cb07ca1e8c03040258d3600f4012818b0ee20192012c001007a19e4012869f011219b40228695060a01e60348078808301040004079882e) (ReplayFast.packedGroup 6 0x40c1bb8118809f0104072826508c9012e2cf840b0231011607680e5011219b40228683092a21642ad8696808b01043d24033815606a2013c10300c2234200cc01d004d002634f80150d2a00242018709008a002600180330096013c00c80510012000c025804f10f20062004c14b02ca12ec07284a104c603c41398009001a01ec390837706360bfc20e84130655014600180330096013c00c811d01ae052c0068267001221e200cc135003204b40c6800d02ca016c2308117081a1074084832b00e20352027c04b009b0a14149826f00ea2292025c015000600cc34a801f01da0394020807d06820b2402684030eea1a5c025832b01220a9c3de404b802a1a5420180ed01ca010403e82c9097612ac1b9855504c6012c3de404d803e03b4072804100fa0d0425d804d02e613842538007103a13240d9804f05fe0c9c27b82b104ba09ea027c041023a019a026c01b049e007c07680e5008201f41a084bb01720cac255840d06ee0134230800c809b007c02080e504ca071403c403380661a7a013c2b7004e013c1658056808b005434a8043826a1b340464033808a00cc0018043009a01b403a808702ca23b4341800d10560c6a026c04304e6098c4768682808700cc33c804d0ac2126c0c6813d0032095c1338683001a0adc37a873d0d1a003c08e8013036e0aec04b82210d26010c04a8260809b005434a40338d3e00cc022c015009900ce00180150d2a158400f804101ca03b403e8341008a00cc05c866d0656117c1e683ff00ee01a2022c0410e321e94107404380861742004c4bb01ca12842aa80150109000e00184bb008a014433c8009033e014c3da869280a719e408184bb01ca035c077811d02960034133837704e60cac0c0876f000d002600a80e501a604d40a08137024603e419f82ef01c6063400c800901150146020801f01060184081805101ca022419586930cda0ddc00a8695023a140c00681c501b5011602280150d2a024c029869e8127011434f87a900321a0a022c045088902160a5811506ea03f41bc829f05860724003810c808b03b402080150d2a0394022869e80ab1d140704053854e1c42022c07d05920fd43dd87d0807f143409c4035807e011200dc4bb098a0212001c0350006040c27f80530b26165433c811907ca067c24d83cd024a0362001c0e501da010400f807d00061a5c2ad801b029900f62ca810b084d005e00d8016806b1a7c00a803c803f0104074401b81ca035c02a40178ab6039406b82fd0b32037200ac093002a007c04d803500360bfc05086bf003e006c05084bb014a02a41c981b106e202c40308016814b040c072836f081e0ddc089814302a20032050c0e50106104a04dc09309760054081801f01ca0edc1b680ad0e42055a049c015003e024c20b83c1016a052c2144093802a040c27f886f0232164a042c1c701d501fe04d80d7000d01e60bf83df0306046a02ec05d07d1007e00f8015020604fc03c866c80a30d44028407980f212ec03f80850cf220443494085820603940768093008203a4062808301520dbc1bb815680ff035c08e814f11fa044c13380ba80f3034c088869306d2048a02cc0d3025d014607680e502b1007e00a8051082e007c036807511fa029200fc01500a201643368079050a09b400f407980f20166088810101de020c1954051802a0164028866d014e056c03a806d0302040c001807f010a1ffc33e4085820603942ad8721016101fe072800d0d46099c42740518cda016400a815b019e040c072800300a2204433e807f0ab60db442787210142050c33b800d054210940a8407f8206039433e855b06da213c39080a10286095c33b800d056e0ae40f5800f0c0d0146072867b0d4618fc2ad836d01421a1415b873d0fd6116c00980b700fe021402883dc80b3010400a80c501da039402c80830152103c08184ff0b29056e06980e5025f04bc09684f0829b1a4c1a8814c82b303a40a6807c82af050c006400191aa00020aac42b0001054646e8000829f1224000414d866a00020a5c5770001052618f8000825b04b400041478a820002002c0050bf105160cb800082870e640004141858e000209ec1ab000104e62af8000826f085400040d381a6000209ac51d000104c60d0800080a7014c000412f835a0002095c1d7000104a62728000824f078c0004123882a000208fc2e70001047622480008233219c0004115890e0002089c1f70001044639c800081bf001406f410b91b20002083c2df0001040e1f0800082030e7c00040ff9286000207cc347000103d60fd800081e7069c00040f184be0002077c92d000103b626b800081d71b7400040e98d3a0002072c48d00010386391800081bb1a3c00040db8fba000206bc4d50001033e3a58000818f246c00040c58f7e000205dc82d000102e60fa8000816b1e7400040b1908e0002057c955000102b64978000815324a400040a78fc20002052c3650001028e40f8000813300142f24095800a122a049c639000102460978000810713ec000407d8966000203dc4a9000101d60d7800080db0674000406581ae0002030c5010001017e256800080bb0bb4000405989620002023c4b50001011625b800080830694000403f85c2000201bc2e30001009626d8000802b005434f40178002123425a84131251005601280170002)) (q (ReplayFast.packedGroup 5 0x1c0e94005825a04d413a8005043a000e0088002800b0014199400181120002003c1bd0005001606880018cda003400280070002002434a80ab003a0a9c2c640098002001c002866d001a002c34f82a70b16163c29a83e5080a005400183010d260a5405e86968003001400680fb00021a5402180068003000c09a80050cda00341bd80090cf2006c180869309be0a5401d80b902561a5c185888906560bd4164832f079a12ac1b784210812006425f807d01be027c00780008013000c00b869f000e0014336800d00120c0434982950d2e0bd425f800305ea02fc45087b301020e841d181c107a204cc02486268013002401b810102520caa005c00d0025001e0268005001a0104273869f003e000c00680410cda04b40058695000e07e403981150d260c042a3805b085a16d434b83b10db603340af8116803b1a7c009c291028d001600180050d2a19b40098679005e05da009c003000a19b402080070d260c041e580310d2e0eb41394007808209cc039855101e500163368005009a054c003870b0d3e004c349877907ca0104081859700c2041c03940078196005c00e869e800b00142228425000e0a4c0a582670185001600580410042001400f869e804301042df842500260174039401f8f4a21e200ec7a90119004e02087c70025006e01b8101077e0514094826900d5003600d800d0cf2067c00e4007820610941398597000e017c1c9401d8db2000a006c041001a023200dc177001a01a200cc40907c5005e0698059025a05240004015877e031a009c04101fd003645f80028013032c01280650069001e1b88114800b040c01e40038006002400d80050976003414880a100fe131c003400d8522009c33c800d0655001e270800702f60552006c2910206102c2108591007e13d2002c0030012006c00a8695020619e424d80050d260034341873d01660aec00980170232006420f8596802f091415b83cd021e14c2009c103002a039409a8141052e0eac09182ef08de11ac01080e70525003600a8695000a1a4c33c810301ca0a1c131811f002601bc122801f023224041f288c30836107c237846b08da0b7400e80330cda03c41778063008e060403681d303b20034015803901ce023c09080c903fa0272009c103002a034c09a8127075603e407a8318800b005434a86790936035c09b80ef002e0914339869706c6008c34182b70e7a00a400980c10576001404c85e3031200b2011c0150d2a007c195811900aa028a00fc263020a02ba00dc0030012040c0728131003e0184041804509760a4400d804b01ee013c028800d023a0cac205842109d61af409d802280a3) (ReplayFast.packedGroup 0 0x28001033e000c3418263000d00060008678800f000433c82730302)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2481744 : (runProg 6 (evenMask 217) (s2481744,get4 s2481744 0) p2481744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  intro h3 h26 h27 h28 h32 h33 h44 h52 h54 h56 h58 h60 h64 h74 h94 h96 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u90 := (R (R (R Z4019 u26 26) u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481744 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1073 u69 69),Z2347,Z3488⟩,⟨(R u7 Z343 7),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u57 Z2490 57),(R (R Z4002 u32 32) u96 96)⟩,⟨Z635,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2796,Z635⟩,⟨Z864,Z2135,(R u121 Z3149 121),Z864⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1145 7),Z2372,Z3603⟩,⟨(R Z436 u74 74),Z1508,(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z4078 u32 32) u96 96)⟩,⟨Z705,(R u37 Z1885 37),Z2850,Z705⟩,⟨Z903,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3231,Z903⟩⟩,⟨⟨(R Z164 u3 3),(R u56 Z1189 56),(R Z2404 u39 39),Z3668⟩,⟨(R u27 Z509 27),(R Z1577 u32 32),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u27 Z509 27)⟩,⟨(R u71 Z746 71),(R u101 Z1937 101),(R u121 Z2935 121),(R u71 Z746 71)⟩,⟨(R u27 Z935 27),Z2262,Z3317,(R u27 Z935 27)⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1254 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3824⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1750,(R (R Z2699 u120 120) u124 124),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z791,Z2064,(R u57 Z3106 57),Z791⟩,⟨Z1017,(R u101 Z2322 101),Z3382,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1088,Z2356,Z3501⟩,⟨(R u71 Z366 71),Z1450,(R u57 Z2503 57),Z4057⟩,⟨(R Z651 u69 69),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2802 u120 120),(R Z651 u69 69)⟩,⟨Z876,(R (R Z2142 u58 58) u170 170),(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190),Z876⟩⟩,⟨⟨(R Z87 u74 74),(R u71 Z1158 71),Z2376,Z3613⟩,⟨Z451,(R (R Z1521 u26 26) u32 32),Z2580,Z451⟩,⟨(R u7 Z714 7),(R u101 Z1901 101),(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184),(R u7 Z714 7)⟩,⟨(R u90 Z907 90),Z2218,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u90 Z907 90)⟩⟩,⟨⟨Z185,(R u56 Z1201 56),Z2414,Z3691⟩,⟨Z523,Z1712,Z2641,Z523⟩,⟨Z758,Z2011,(R u121 Z2939 121),Z758⟩,⟨(R (R Z964 u67 67) u91 91),(R Z2274 u124 124),Z3321,(R (R Z964 u67 67) u91 91)⟩⟩,⟨⟨(R u7 Z314 7),(R u121 Z1279 121),Z2468,Z3941⟩,⟨(R Z596 u74 74),Z1755,(R u37 Z2716 37),(R Z596 u74 74)⟩,⟨Z802,(R u57 Z2076 57),(R u57 Z3116 57),Z802⟩,⟨Z1025,Z2332,Z3388,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1112,Z2362,Z3521⟩,⟨Z387,(R Z1471 u157 157),(R u121 Z2523 121),Z4064⟩,⟨Z668,Z1847,(R u56 Z2808 56),Z668⟩,⟨(R Z885 u26 26),(R (R Z2167 u74 74) u122 122),(R Z3205 u122 122),(R Z885 u26 26)⟩⟩,⟨⟨Z156,(R u71 Z1169 71),Z2383,Z3639⟩,⟨(R Z461 u26 26),Z1553,(R Z2589 u122 122),(R Z461 u26 26)⟩,⟨(R u7 Z723 7),(R u37 Z1907 37),(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184),(R u7 Z723 7)⟩,⟨Z913,Z2222,Z3260,Z913⟩⟩,⟨⟨Z263,(R (R Z1230 u96 96) u120 120),(R Z2432 u103 103),Z3753⟩,⟨Z546,Z1727,Z2645,Z546⟩,⟨Z769,(R u56 Z2028 56),(R u121 Z2943 121),Z769⟩,⟨Z982,(R u37 Z2287 37),Z3325,Z982⟩⟩,⟨⟨(R u71 Z330 71),(R (R u90 (R Z1338 u74 74) 90) u122 122),Z2480,Z3953⟩,⟨Z602,(R Z1761 u97 97),(R u101 Z2732 101),Z602⟩,⟨(R u1 Z821 1),(R u121 Z2100 121),(R u57 Z3124 57),(R u1 Z821 1)⟩,⟨(R Z1046 u5 5),Z2339,Z3425,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1128 u94 94),Z2368,Z3598⟩,⟨(R Z410 u137 137),(R Z1495 u94 94),Z2541,(R (R Z4072 u32 32) u96 96)⟩,⟨(R (R Z701 u74 74) u94 94),Z1865,(R u56 Z2815 56),(R (R Z701 u74 74) u94 94)⟩,⟨(R u90 Z895 90),Z2185,(R (R Z3210 u94 94) u122 122),(R u90 Z895 90)⟩⟩,⟨⟨Z160,(R u71 Z1175 71),Z2389,Z3661⟩,⟨Z497,Z1568,Z2594,Z497⟩,⟨(R u71 Z736 71),(R u101 Z1932 101),(R u57 Z2926 57),(R u71 Z736 71)⟩,⟨Z921,Z2254,Z3293,Z921⟩⟩,⟨⟨Z287,(R u57 (R u27 Z1248 27) 57),Z2439,Z3769⟩,⟨Z557,(R Z1734 u33 33),Z2683,Z557⟩,⟨(R Z779 u32 32),(R Z2033 u39 39),(R u121 Z3037 121),(R Z779 u32 32)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z2311 101),Z3352,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z339 7),(R u27 Z1358 27),Z2485,(R (R Z3984 u32 32) u96 96)⟩,⟨(R Z621 u5 5),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2748,(R Z621 u5 5)⟩,⟨(R u65 Z843 65),(R Z2112 u97 97),(R u121 Z3138 121),(R u65 Z843 65)⟩,⟨Z1056,Z2343,Z3445,Z1056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1075 u69 69),Z2348,Z3491⟩,⟨(R u7 Z344 7),(R u90 Z1434 90),(R u57 Z2493 57),(R (R Z4050 u32 32) u96 96)⟩,⟨Z637,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2797,Z637⟩,⟨Z865,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3150 121),Z865⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1146 7),Z2373,Z3604⟩,⟨Z441,Z1509,(R (R (R (R Z2567 u52 52) u54 54) u58 58) u178 178),Z4106⟩,⟨(R u7 Z707 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2855 u103 103) u120 120),(R u7 Z707 7)⟩,⟨(R u90 Z904 90),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u90 Z904 90)⟩⟩,⟨⟨Z181,Z1194,(R Z2406 u39 39),Z3670⟩,⟨(R u27 Z512 27),Z1594,(R (R (R Z2618 u52 52) u59 59) u179 179),(R u27 Z512 27)⟩,⟨(R u71 Z748 71),(R u101 Z1938 101),(R u121 Z2936 121),(R u71 Z748 71)⟩,⟨(R Z940 u3 3),Z2264,Z3318,(R Z940 u3 3)⟩⟩,⟨⟨(R Z298 u69 69),(R u121 (R u90 Z1268 90) 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩,⟨Z582,Z1752,Z2700,Z582⟩,⟨Z795,(R u57 Z2067 57),(R u57 Z3110 57),Z795⟩,⟨Z1018,Z2325,Z3384,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1099 u54 54) u150 150),Z2358,Z3505⟩,⟨(R u71 Z368 71),Z1463,(R Z2511 u33 33),Z4058⟩,⟨Z652,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2803 u120 120),Z652⟩,⟨Z877,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190),Z877⟩⟩,⟨⟨Z141,(R u71 Z1163 71),Z2377,Z3632⟩,⟨Z453,(R (R Z1522 u26 26) u32 32),Z2583,Z453⟩,⟨(R u7 Z716 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184),(R u7 Z716 7)⟩,⟨(R u90 Z908 90),Z2219,Z3247,(R u90 Z908 90)⟩⟩,⟨⟨Z187,(R Z1203 u32 32),Z2418,Z3696⟩,⟨Z526,Z1723,Z2642,Z526⟩,⟨Z759,Z2022,(R u121 Z2940 121),Z759⟩,⟨Z970,(R Z2275 u124 124),Z3322,Z970⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z1280 121),Z2473,Z3944⟩,⟨(R Z598 u74 74),Z1756,(R u37 Z2719 37),(R Z598 u74 74)⟩,⟨(R Z805 u96 96),(R u57 Z2080 57),(R u57 Z3117 57),(R Z805 u96 96)⟩,⟨Z1028,Z2333,Z3390,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1121,Z2365,Z3524⟩,⟨(R u1 Z389 1),(R Z1472 u157 157),(R u121 Z2525 121),(R (R Z4067 u32 32) u96 96)⟩,⟨(R Z673 u142 142),Z1851,(R u56 Z2810 56),(R Z673 u142 142)⟩,⟨(R Z889 u26 26),(R (R Z2168 u74 74) u122 122),(R (R Z3206 u94 94) u122 122),(R Z889 u26 26)⟩⟩,⟨⟨Z157,(R u71 Z1171 71),Z2385,Z3644⟩,⟨Z493,(R u27 Z1564 27),(R Z2591 u122 122),Z493⟩,⟨(R u7 Z725 7),(R u37 Z1910 37),(R u57 Z2923 57),(R u7 Z725 7)⟩,⟨Z917,Z2250,Z3261,Z917⟩⟩,⟨⟨Z264,(R (R Z1233 u96 96) u120 120),(R Z2434 u103 103),Z3754⟩,⟨Z547,Z1728,Z2646,Z547⟩,⟨Z771,Z2029,(R u121 Z2944 121),Z771⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 Z2291 37),Z3327,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z2482,Z3954⟩,⟨Z605,Z1765,(R u101 Z2736 101),Z605⟩,⟨(R u1 Z823 1),(R u121 Z2102 121),(R u121 Z3132 121),(R u1 Z823 1)⟩,⟨(R Z1049 u5 5),Z2340,Z3427,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1129,Z2369,Z3599⟩,⟨(R u65 Z424 65),(R Z1496 u94 94),Z2551,(R (R Z4073 u32 32) u96 96)⟩,⟨(R Z702 u94 94),Z1866,Z2817,(R Z702 u94 94)⟩,⟨Z897,Z2188,Z3211,Z897⟩⟩,⟨⟨Z161,Z1182,Z2392,Z3663⟩,⟨(R u27 Z499 27),Z1569,Z2606,(R u27 Z499 27)⟩,⟨(R u71 Z739 71),(R u101 Z1933 101),(R u57 Z2927 57),(R u71 Z739 71)⟩,⟨(R u27 Z922 27),Z2256,(R (R (R Z3312 u96 96) u120 120) u124 124),(R u27 Z922 27)⟩⟩,⟨⟨Z290,(R u57 (R u27 Z1250 27) 57),Z2444,Z3774⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1735 u33 33),Z2689,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R Z782 u32 32),Z2048,(R u121 Z3039 121),(R Z782 u32 32)⟩,⟨Z1001,(R u101 Z2313 101),Z3353,Z1001⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2486,Z3987⟩,⟨Z628,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2784,Z628⟩,⟨(R u65 Z849 65),Z2117,(R u121 Z3142 121),(R u65 Z849 65)⟩,⟨Z1058,Z2344,Z3449,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1076,Z2349,Z3495⟩,⟨(R Z360 u136 136),(R (R (R Z1445 u91 91) u96 96) u124 124),(R u57 Z2497 57),Z4053⟩,⟨Z644,Z1818,Z2798,Z644⟩,⟨Z868,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3158,Z868⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1148 7),Z2374,Z3608⟩,⟨Z444,Z1510,Z2573,Z4134⟩,⟨(R u7 Z710 7),(R u101 Z1891 101),(R (R Z2856 u103 103) u120 120),(R u7 Z710 7)⟩,⟨(R u90 Z905 90),Z2198,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u90 Z905 90)⟩⟩,⟨⟨Z182,(R u56 Z1195 56),(R Z2408 u39 39),Z3689⟩,⟨(R Z515 u3 3),Z1595,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z515 u3 3)⟩,⟨(R u71 Z749 71),(R u101 Z1939 101),(R u121 Z2937 121),(R u71 Z749 71)⟩,⟨Z947,Z2267,Z3319,Z947⟩⟩,⟨⟨(R u7 Z304 7),(R u121 (R u90 Z1270 90) 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩,⟨Z591,Z1753,(R u37 Z2712 37),Z591⟩,⟨Z797,(R u57 Z2070 57),(R u57 Z3111 57),Z797⟩,⟨Z1022,Z2329,Z3385,Z1022⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1101 u54 54) u150 150),Z2359,Z3506⟩,⟨(R u71 Z369 71),(R Z1469 u157 157),(R u121 Z2516 121),Z4059⟩,⟨Z653,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2806,Z653⟩,⟨Z880,(R Z2164 u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190),Z880⟩⟩,⟨⟨Z153,(R u71 Z1165 71),Z2379,Z3633⟩,⟨Z455,(R (R Z1523 u26 26) u32 32),Z2586,Z455⟩,⟨(R u7 Z720 7),Z1905,(R (R u56 (R (R Z2882 u52 52) u54 54) 56) u184 184),(R u7 Z720 7)⟩,⟨Z909,Z2220,Z3258,Z909⟩⟩,⟨⟨Z247,Z1209,Z2420,Z3746⟩,⟨(R (R Z540 u67 67) u91 91),Z1724,Z2643,(R (R Z540 u67 67) u91 91)⟩,⟨Z762,(R u56 Z2023 56),(R u121 Z2941 121),Z762⟩,⟨Z971,Z2276,Z3323,Z971⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u90 Z1336 90) u94 94) u122 122),Z2475,(R (R Z3945 u32 32) u96 96)⟩,⟨Z599,Z1758,(R (R Z2722 u54 54) u181 181),Z599⟩,⟨(R u1 Z814 1),(R u121 Z2093 121),(R u57 Z3118 57),(R u1 Z814 1)⟩,⟨Z1032,Z2335,Z3417,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1123 u94 94),Z2366,Z3525⟩,⟨(R u1 Z392 1),(R Z1473 u157 157),(R u121 Z2529 121),(R (R Z4070 u32 32) u96 96)⟩,⟨(R Z676 u142 142),Z1852,(R u56 Z2811 56),(R Z676 u142 142)⟩,⟨Z891,(R (R Z2169 u74 74) u122 122),(R (R Z3207 u94 94) u122 122),Z891⟩⟩,⟨⟨Z158,(R u71 Z1172 71),Z2386,Z3645⟩,⟨Z494,(R u27 Z1565 27),(R Z2592 u122 122),Z494⟩,⟨(R Z728 u143 143),(R u37 Z1914 37),(R u57 Z2924 57),(R Z728 u143 143)⟩,⟨Z918,Z2251,Z3262,Z918⟩⟩,⟨⟨Z267,(R (R Z1234 u96 96) u120 120),Z2435,Z3756⟩,⟨Z548,Z1729,Z2676,Z548⟩,⟨Z773,(R u56 Z2030 56),(R (R u121 Z2945 121) u122 122),Z773⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R Z2299 u173 173),Z3328,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z2483,(R (R Z3965 u32 32) u96 96)⟩,⟨Z609,Z1773,(R u101 Z2742 101),Z609⟩,⟨(R Z833 u145 145),(R u121 Z2106 121),(R u121 Z3136 121),(R Z833 u145 145)⟩,⟨Z1051,Z2341,Z3430,Z1051⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u7 Z1137 7),Z2370,Z3601⟩,⟨(R u65 Z427 65),(R Z1497 u94 94),(R (R (R (R Z2562 u52 52) u54 54) u58 58) u178 178),(R (R Z4074 u32 32) u96 96)⟩,⟨(R (R Z703 u74 74) u94 94),Z1868,(R Z2832 u39 39),(R (R Z703 u74 74) u94 94)⟩,⟨(R u90 Z899 90),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3226,(R u90 Z899 90)⟩⟩,⟨⟨(R Z162 u3 3),Z1183,Z2394,Z3665⟩,⟨Z500,(R u27 Z1571 27),Z2613,Z500⟩,⟨(R u71 Z742 71),(R u101 Z1934 101),(R u57 Z2928 57),(R u71 Z742 71)⟩,⟨(R u27 Z926 27),Z2258,(R (R (R Z3315 u96 96) u120 120) u124 124),(R u27 Z926 27)⟩⟩,⟨⟨Z291,(R u57 (R u27 Z1251 27) 57),Z2450,Z3820⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1737 u33 33),(R (R Z2694 u120 120) u124 124),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z785,Z2055,(R (R Z3050 u91 91) u124 124),Z785⟩,⟨Z1011,(R u101 Z2317 101),Z3359,Z1011⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2487,Z3991⟩,⟨Z631,Z1799,Z2786,Z631⟩,⟨(R u65 Z851 65),Z2122,(R u121 Z3143 121),(R u65 Z851 65)⟩,⟨Z1064,Z2345,Z3469,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1087,Z2353,Z3500⟩,⟨(R u71 Z362 71),Z1447,(R u57 Z2499 57),Z4056⟩,⟨(R Z647 u69 69),Z1831,Z2799,(R Z647 u69 69)⟩,⟨Z871,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3168,Z871⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1149 7),Z2375,Z3610⟩,⟨Z447,Z1520,Z2579,Z447⟩,⟨(R u7 Z713 7),(R u101 Z1892 101),(R u56 Z2869 56),(R u7 Z713 7)⟩,⟨Z906,Z2217,(R (R (R Z3234 u59 59) u64 64) u191 191),Z906⟩⟩,⟨⟨Z183,(R u56 Z1198 56),Z2411,Z3690⟩,⟨Z520,(R (R Z1600 u91 91) u96 96),Z2630,Z520⟩,⟨(R u71 Z751 71),(R u101 Z1941 101),(R u121 Z2938 121),(R u71 Z751 71)⟩,⟨Z950,(R Z2270 u124 124),Z3320,Z950⟩⟩,⟨⟨(R u7 Z305 7),(R u121 (R u90 Z1271 90) 121),Z2464,Z3868⟩,⟨(R Z594 u74 74),Z1754,(R u37 Z2714 37),(R Z594 u74 74)⟩,⟨Z799,(R u57 Z2074 57),(R u57 Z3112 57),Z799⟩,⟨Z1023,Z2330,Z3386,Z1023⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1102 u54 54) u150 150),Z2361,Z3517⟩,⟨Z386,(R Z1470 u157 157),(R u121 Z2519 121),Z4060⟩,⟨Z664,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2807 56),Z664⟩,⟨Z883,(R (R Z2166 u74 74) u122 122),(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190),Z883⟩⟩,⟨⟨Z155,(R u71 Z1167 71),Z2382,Z3635⟩,⟨Z458,(R (R Z1526 u26 26) u32 32),(R Z2588 u122 122),Z458⟩,⟨(R u7 Z722 7),(R u37 Z1906 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u7 Z722 7)⟩,⟨(R u90 Z910 90),Z2221,Z3259,(R u90 Z910 90)⟩⟩,⟨⟨Z261,Z1220,(R Z2430 u103 103),Z3752⟩,⟨(R (R Z545 u67 67) u91 91),Z1726,Z2644,(R (R Z545 u67 67) u91 91)⟩,⟨Z765,(R u56 Z2025 56),(R u121 Z2942 121),Z765⟩,⟨Z973,(R u37 Z2278 37),Z3324,Z973⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z2477,Z3951⟩,⟨Z600,(R Z1760 u97 97),(R u101 Z2729 101),Z600⟩,⟨(R u1 Z817 1),(R u121 Z2096 121),(R u57 Z3123 57),(R u1 Z817 1)⟩,⟨Z1041,Z2336,Z3424,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1127 u94 94),Z2367,Z3545⟩,⟨(R u1 Z398 1),(R Z1494 u94 94),(R u121 Z2532 121),(R (R Z4071 u32 32) u96 96)⟩,⟨(R (R Z699 u74 74) u94 94),Z1863,(R u56 Z2813 56),(R (R Z699 u74 74) u94 94)⟩,⟨(R u90 Z892 90),Z2183,(R (R Z3209 u94 94) u122 122),(R u90 Z892 90)⟩⟩,⟨⟨Z159,(R u71 Z1174 71),Z2388,Z3651⟩,⟨(R u27 Z496 27),(R u27 Z1566 27),(R Z2593 u122 122),(R u27 Z496 27)⟩,⟨(R u71 Z733 71),(R (R Z1931 u54 54) u166 166),(R u57 Z2925 57),(R u71 Z733 71)⟩,⟨(R u27 Z919 27),Z2253,Z3263,(R u27 Z919 27)⟩⟩,⟨⟨(R Z270 u5 5),Z1235,Z2437,Z3767⟩,⟨Z551,Z1732,Z2677,Z551⟩,⟨Z776,(R u56 Z2031 56),(R u121 Z3036 121),Z776⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z2307 101),Z3351,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z338 7),(R u27 Z1353 27),Z2484,Z3983⟩,⟨(R Z620 u5 5),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u101 Z2745 101),(R Z620 u5 5)⟩,⟨(R u65 Z840 65),(R u121 Z2109 121),(R u121 Z3137 121),(R u65 Z840 65)⟩,⟨Z1054,Z2342,Z3443,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1139 7),Z2371,Z3602⟩,⟨(R u65 Z431 65),(R Z1498 u94 94),(R (R (R (R Z2563 u52 52) u54 54) u58 58) u178 178),(R (R Z4077 u32 32) u96 96)⟩,⟨(R (R Z704 u74 74) u94 94),(R u37 Z1875 37),Z2843,(R (R Z704 u74 74) u94 94)⟩,⟨(R u90 Z901 90),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3227,(R u90 Z901 90)⟩⟩,⟨⟨(R Z163 u3 3),(R u56 Z1186 56),Z2401,Z3666⟩,⟨(R u27 Z503 27),(R u27 Z1572 27),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u27 Z503 27)⟩,⟨(R u71 Z745 71),(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u71 Z745 71)⟩,⟨(R u27 Z932 27),Z2260,(R (R (R Z3316 u96 96) u120 120) u124 124),(R u27 Z932 27)⟩⟩,⟨⟨Z293,(R u57 Z1253 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1749,(R (R Z2698 u120 120) u124 124),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z788,(R (R Z2060 u103 103) u120 120),Z3105,Z788⟩,⟨Z1016,(R u101 Z2320 101),Z3375,Z1016⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2488,Z4001⟩,⟨Z632,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2788,Z632⟩,⟨Z859,Z2126,(R u121 Z3144 121),Z859⟩,⟨(R Z1072 u69 69),Z2346,Z3470,(R Z1072 u69 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481744 ok2481744)
