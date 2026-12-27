import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 102265856147496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 15906611405) (lf 130857454665904)) (node (node (lf 1302663) (lf 14228676692) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 53332287234073) (lf 3449251)) (node (lf 31338296188951) (lf 94905178124557991190806554) (lf 53332690051153) (lf 3211601)) (node (lf 53328528777233) (lf 55531042021381) (lf 16712016103) (lf 10469212167))) (node (node (node (lf 10000343173) (lf 13087637548) (lf 10000343173) (lf 10000343173)) (lf 89464347826477860678582308) (lf 12396576851988690042896) (lf 1859795)) (node (node (lf 14027202705) (lf 126457259802696) (lf 14027202705) (lf 14027202705)) (lf 12953460909) (lf 6376087635) (lf 3424537)) (node (lf 972865490711134356) (lf 1423205655862673436) (lf 6913040483) (lf 3440993)) (node (lf 123708011454617) (lf 8486430125394151096454) (lf 9150634525732254580904) (lf 1695751))) (node (node (node (lf 1368199) (lf 116560447045686) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 14698569875) (lf 8389615723)) (node (node (lf 46731190509573) (lf 125358553464916) (lf 46731190509573) (lf 46731190509573)) (lf 12550856883) (lf 68725718556701) (lf 3195179)) (node (lf 121506572230805) (lf 105015911309487) (lf 13134568226422340206628) (lf 3539303)) (node (lf 15235080355) (lf 119311039013001) (lf 139104127639781) (lf 94568200896536))) (node (node (node (lf 7379382255801213173892) (lf 138550948364346) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062944631225090188) (lf 972894631594852500) (lf 16980590828)) (node (lf 30238247673875) (lf 11437260579666835947558) (lf 139103053652125) (lf 3440961)) (node (lf 12819112095) (lf 1597507) (lf 131407143297191) (lf 3219847)) (node (lf 15369314469) (lf 1925327) (lf 7449960495) (lf 94568469331996)))) (node (node (node (node (lf 1597573) (lf 11274936360) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 663631) (lf 1007667)) (node (node (lf 1695919) (lf 15302418532) (lf 1695919) (lf 1695919)) (lf 35737416605737) (lf 136903762026697) (lf 3547567)) (node (lf 84628054252196339615170568) (lf 1126004372998013082) (lf 12986944728738332016672) (lf 3473749)) (node (lf 53330676293657) (lf 125908377215173) (lf 136904835915945) (lf 11543830572))) (node (node (node (lf 11074117765) (lf 123156845821996) (lf 11074117765) (lf 11074117765)) (lf 89464347826477860678565896) (lf 15101206729) (lf 16712130791)) (node (node (lf 10403094675) (lf 14228774996) (lf 10403094675) (lf 10403094675)) (lf 11879653521) (lf 14832853147) (lf 3277083)) (node (lf 10404368998033204142098) (lf 4362592311) (lf 6913024035) (lf 3539297)) (node (lf 8265006124671624773784) (lf 57729796874311) (lf 7449960491) (lf 14228185172))) (node (node (node (lf 40133852209157) (lf 16644489270) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064422562) (lf 12544200349672429731908) (lf 1007675)) (node (node (lf 117108257235091) (lf 125359358771296) (lf 117108257235091) (lf 117108257235091)) (lf 12013838485) (lf 139103053766869) (lf 3424567)) (node (lf 720662262378037388) (lf 860289795624386718) (lf 128108474179749) (lf 3309935)) (node (lf 55528088969251) (lf 8560262138234951729288) (lf 15906676941) (lf 10201096216))) (node (node (node (lf 95118293049477) (lf 12885549120) (lf 95118293049477) (lf 95118293049477)) (lf 7449468971) (lf 1540279456575832086) (lf 7449862207)) (node (lf 3691192343) (lf 11437260579116744491030) (lf 9298167940976811278492) (lf 3211591)) (node (lf 14966579355) (lf 811075) (lf 9076843046387410583718) (lf 3441021)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 16040943791) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 125355600674856) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 1712335) (lf 1666398938913718322)) (node (node (lf 5436088337) (lf 2031811) (lf 5436088337) (lf 5436088337)) (lf 106114751783085) (lf 136904298930329) (lf 3244303)) (node (lf 88520954929289) (lf 8389140539) (lf 123709890896033) (lf 3408215)) (node (lf 106113677910173) (lf 125908377182341) (lf 15638241449) (lf 12483354682))) (node (node (node (lf 13221798021) (lf 138550008840236) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 1728595) (lf 136905775456473)) (node (node (lf 12013756563) (lf 15302516836) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 68725987057755) (lf 3457315)) (node (lf 120409073885339) (lf 4228309039) (lf 15772475619) (lf 3457381)) (node (lf 6644097059) (lf 99135754527523827993837576) (lf 1941613) (lf 15301927012))) (node (node (node (lf 40134926082057) (lf 109963645616186) (lf 40134926082057) (lf 40134926082057)) (lf 95119232770189) (lf 121510599237843) (lf 16846250171)) (node (node (lf 117108525703317) (lf 126459138850916) (lf 117108525703317) (lf 117108525703317)) (lf 11946721428) (lf 139103322218709) (lf 3359035)) (node (lf 990879889489035404) (lf 4362477601) (lf 1062975421309026468) (lf 3391859)) (node (lf 55528357404677) (lf 745551) (lf 15906480301) (lf 13892780056))) (node (node (node (lf 647185) (lf 125357211287616) (lf 647185) (lf 647185)) (lf 11879702695) (lf 5973385289) (lf 210014103650366)) (node (lf 100615582834835) (lf 1107986125593821334) (lf 6510338139) (lf 3424585)) (node (lf 1318945) (lf 1859779) (lf 57731273498697) (lf 3383707)) (node (lf 30239321546787) (lf 7315529805) (lf 16040960177) (lf 116558702215196)))) (node (node (node (node (lf 1409392645) (lf 100067101294636) (lf 1409392645) (lf 1409392645)) (lf 57728185999399) (lf 1712209) (lf 2023603)) (node (node (lf 11879456905) (lf 13893173320) (lf 11879456905) (lf 11879456905)) (lf 12953460911) (lf 1117015867454554264) (lf 3375377)) (node (lf 119307280490633) (lf 4362444829) (lf 1013431976714698912) (lf 3539287)) (node (lf 106113677893785) (lf 1630279) (lf 16712016073) (lf 1105987))) (node (node (node (lf 319495) (lf 13087719478) (lf 319495) (lf 319495)) (lf 1044931881915941000) (lf 745555) (lf 136905708339416)) (node (node (lf 46730922074131) (lf 2031823) (lf 46730922074131) (lf 46730922074131)) (lf 1499315) (lf 68725987057749) (lf 3424553)) (node (lf 981886983952621714) (lf 106115691405487) (lf 1876069) (lf 3408231)) (node (lf 12013838499) (lf 119310502125765) (lf 68726792429613) (lf 16912449543))) (node (node (node (lf 92919001391241) (lf 123157785346106) (lf 92919001391241) (lf 92919001391241)) (lf 130303739076749) (lf 121510599237781) (lf 8389501021)) (node (node (lf 14295474325) (lf 138553901154406) (lf 14295474325) (lf 14295474325)) (lf 34638441930775) (lf 139103322218653) (lf 3277119)) (node (lf 6375612447) (lf 12953567392) (lf 13208337187768711561254) (lf 3539315)) (node (lf 15369281699) (lf 1679555) (lf 139104127393965) (lf 126454038577176))) (node (node (node (lf 1187975) (lf 13422362691) (lf 1187975) (lf 1187975)) (lf 12819226795) (lf 5973286937) (lf 3252619)) (node (lf 1253401) (lf 35737953558553) (lf 6510338079) (lf 3195211)) (node (lf 18143888220177) (lf 55531042054213) (lf 15638257893) (lf 3506559)) (node (lf 56628540203047) (lf 15906513101) (lf 130857723298000) (lf 16644276252))))) (node (node (node (node (node (lf 1106053) (lf 105564391079976) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 14832738445) (lf 129757943038128)) (node (node (lf 1433735) (lf 15033172035) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 123709622493385) (lf 3482023)) (node (lf 31337759301641) (lf 855786745484361882) (lf 12986944728738600517712) (lf 3375445)) (node (lf 53330676293661) (lf 117111747322053) (lf 15638257865) (lf 10470088732))) (node (node (node (lf 11074084997) (lf 109962706092076) (lf 11074084997) (lf 11074084997)) (lf 89464347790445215167578120) (lf 14027432137) (lf 1859763)) (node (node (lf 1204243) (lf 16644636744) (lf 1204243) (lf 1204243)) (lf 11879686289) (lf 14967087323) (lf 3473689)) (node (lf 972861642219094152) (lf 1564735) (lf 7181475939) (lf 3473761)) (node (lf 123708011454609) (lf 1035941177349128326) (lf 1925227) (lf 1105999))) (node (node (node (lf 1630343) (lf 123157516910646) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 1744981) (lf 8389615675)) (node (node (lf 10182728842672787832836) (lf 126458065109076) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282388643) (lf 123709890978005) (lf 3309873)) (node (lf 88521223348365) (lf 105015911309471) (lf 13134550210374361710628) (lf 3211631)) (node (lf 12013887651) (lf 8560262142083443769540) (lf 130307900350637) (lf 100065759117336))) (node (node (node (lf 7379454313395251101828) (lf 12885450816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1062946280693858444) (lf 990909030104334484) (lf 16980590812)) (node (lf 1677910035) (lf 11437260579666835947542) (lf 9298167940976811344076) (lf 3506497)) (node (lf 14966595743) (lf 565315) (lf 9076870068535266394310) (lf 3375485)) (node (lf 125905424130181) (lf 1794243) (lf 7449927727) (lf 100066027552796)))) (node (node (node (node (lf 1204359) (lf 13892911144) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 647239) (lf 811091)) (node (node (lf 927837191354318982) (lf 15435874371) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055115281) (lf 119311307448473) (lf 3293449)) (node (lf 84628054252200188107210760) (lf 1126002723126591642) (lf 12986944727638820388896) (lf 3490133)) (node (lf 53330676293649) (lf 117111478853765) (lf 128108608430249) (lf 12214255623))) (node (node (node (lf 13221601413) (lf 125355869110316) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 14027399313) (lf 16712130743)) (node (node (lf 12013707411) (lf 15033172047) (lf 12013707411) (lf 12013707411)) (lf 12953460881) (lf 16846151899) (lf 3178785)) (node (lf 102815008792731) (lf 4362592303) (lf 15504023779) (lf 3375461)) (node (lf 8265006124671624741008) (lf 44535120453641) (lf 16040960235) (lf 15033171975))) (node (node (node (lf 40134925950981) (lf 138550679928886) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 12544200349672429731860) (lf 16980599019)) (node (node (lf 10537312403) (lf 126458870415456) (lf 10537312403) (lf 10537312403)) (lf 1458340) (lf 121510733455517) (lf 3473719)) (node (lf 990879889489084564) (lf 1581121) (lf 1062977070778040516) (lf 3342703)) (node (lf 55528357404707) (lf 8560262142083443769480) (lf 15906676909) (lf 13087473688))) (node (node (node (lf 112711552966797) (lf 13893107776) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 1540282755513368598) (lf 210014909087838)) (node (lf 3691175955) (lf 855784546461073558) (lf 9298154428528259072156) (lf 3260743)) (node (lf 12819095703) (lf 1614019) (lf 9076870068535266164902) (lf 3473789)) (node (lf 15369281669) (lf 1679437) (lf 16040911023) (lf 13087506460)))) (node (node (node (node (lf 1597603) (lf 126455112319016) (lf 1597603) (lf 1597603)) (lf 31338833174565) (lf 1695943) (lf 2056439)) (node (node (lf 82209907429036952849055752) (lf 16912449603) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702701) (lf 136903761928345) (lf 3260687)) (node (lf 119307817394327) (lf 3959791645) (lf 123709622460577) (lf 3424599)) (node (lf 106113677910169) (lf 7822338331541218279556) (lf 136904835899593) (lf 12885426183))) (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (lf 1044931881915957412) (lf 696403) (lf 136905708339416)) (node (node (lf 7748434236364146507923) (lf 15435874383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405347) (lf 53332555816989) (lf 3309863)) (node (lf 102815008776339) (lf 4228309023) (lf 15504007331) (lf 3506533)) (node (lf 87650737709102135901454371) (lf 99135754527527676485877768) (lf 68726792478821) (lf 15436144742))) (node (node (node (lf 79790579942186610048679940) (lf 12482895930) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 130303739125925) (lf 119311307530437) (lf 16846119099)) (node (node (lf 10268876933) (lf 16644866148) (lf 10268876933) (lf 10268876933)) (lf 1343636) (lf 123709890928797) (lf 3195197)) (node (lf 1302559) (lf 11806208975238511067168) (lf 1892455) (lf 3424627)) (node (lf 11342749859) (lf 876623) (lf 139104127590605) (lf 116558433779736))) (node (node (node (lf 647199) (lf 126456722931776) (lf 647199) (lf 647199)) (lf 12819243183) (lf 5973385241) (lf 1720442135247568958)) (node (lf 711652314142883974) (lf 1107989974220062870) (lf 6510338139) (lf 3457353)) (node (lf 18144022470681) (lf 1613893) (lf 57731273498665) (lf 3408255)) (node (lf 30239724216359) (lf 7315497029) (lf 15906709681) (lf 123155772080156)))) (node (node (node (node (lf 2483200005) (lf 102266124582956) (lf 2483200005) (lf 2483200005)) (lf 57727112241161) (lf 53331750395977) (lf 2056419)) (node (node (lf 14026940553) (lf 116561655005256) (lf 14026940553) (lf 14026940553)) (lf 106114751766697) (lf 1117012018828214424) (lf 3277077)) (node (lf 119307817394313) (lf 8389140525) (lf 1013431976446263456) (lf 3318163)) (node (lf 106113677893777) (lf 6912811079) (lf 16712016041) (lf 1597575))) (node (node (node (lf 581639) (lf 109963377180726) (lf 581639) (lf 581639)) (lf 32438613270563) (lf 679955) (lf 16712007896)) (node (node (lf 15944596496389) (lf 16912449615) (lf 15944596496389) (lf 15944596496389)) (lf 1532083) (lf 53332555767837) (lf 3457321)) (node (lf 1286173) (lf 106115691405471) (lf 59930430971973) (lf 3424615)) (node (lf 15235063971) (lf 119311039013063) (lf 15906726117) (lf 16912539772))) (node (node (node (lf 110512261177481) (lf 125356808634426) (lf 110512261177481) (lf 110512261177481)) (lf 792728653582860428) (lf 119311307415701) (lf 1711436586065690716)) (node (node (lf 14295408773) (lf 16913465468) (lf 14295408773) (lf 14295408773)) (lf 31339772698647) (lf 139103053717709) (lf 3350935)) (node (lf 6375596055) (lf 106115624206496) (lf 13208364209916567142438) (lf 3252619)) (node (lf 11611218085) (lf 1794253) (lf 9298226494919463764140) (lf 16644243480))) (node (node (node (lf 1302673) (lf 13423370312) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 53332287332425) (lf 3260675)) (node (lf 18143619768341) (lf 31339772715033) (lf 778331) (lf 3244363)) (node (lf 35736342732825) (lf 46734143692805) (lf 136904835916005) (lf 3539327)) (node (lf 88858040197222780681601030) (lf 14832738501) (lf 130857723297968) (lf 138548935098396))))) (node (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 15906480269) (lf 1007715)) (node (node (lf 1433759) (lf 15033983072) (lf 1433759) (lf 1433759)) (lf 26941189365801) (lf 136904298930389) (lf 3514795)) (node (lf 31338296188949) (lf 1126004372998078634) (lf 12986944728738600517664) (lf 3391829)) (node (lf 35736342700049) (lf 125907840344261) (lf 15638257833) (lf 11275395112))) (node (node (node (lf 13221568645) (lf 13892943916) (lf 13221568645) (lf 13221568645)) (lf 89464347826474012186542088) (lf 15101206733) (lf 1728691)) (node (node (lf 1543675923) (lf 138551887888456) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 14832853203) (lf 3490073)) (node (lf 972865490711134344) (lf 4362592315) (lf 6778806307) (lf 3490145)) (node (lf 7084274890716363292816) (lf 1646665) (lf 7449976939) (lf 1695879))) (node (node (node (lf 1122313) (lf 125356540198966) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 46734814781461) (lf 1007723)) (node (node (lf 86321931657363) (lf 16644735060) (lf 86321931657363) (lf 86321931657363)) (lf 12550824099) (lf 139103322218715) (lf 3359031)) (node (lf 121506840682645) (lf 864796144299262110) (lf 13134568226422339960868) (lf 3244399)) (node (lf 8338730055520019054755) (lf 7969930299079227113608) (lf 139104127639725) (lf 102264782405656))) (node (node (node (lf 24740957888517) (lf 13087801408) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 1540282755513466950) (lf 139105000063196)) (node (lf 30238650343447) (lf 11437233557518980268054) (lf 8265136760400524181660) (lf 3522881)) (node (lf 10671579287) (lf 581699) (lf 9076870068535266394278) (lf 3391869)) (node (lf 11611185285) (lf 1925315) (lf 13503516619794991923246) (lf 102265050841116)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 778319) (lf 811059)) (node (node (lf 2214731785) (lf 15436636262) (lf 2214731785) (lf 2214731785)) (lf 35737416572945) (lf 136903762026649) (lf 3162383)) (node (lf 84628054252200188107194376) (lf 4362559533) (lf 123710025212065) (lf 3539285)) (node (lf 87045020344130017658339344) (lf 125908377247941) (lf 16712016101) (lf 12214919222))) (node (node (node (lf 11074183301) (lf 126455380754476) (lf 11074183301) (lf 11074183301)) (lf 128104447402149) (lf 15101206673) (lf 16577781943)) (node (node (lf 14161191059) (lf 15034081376) (lf 14161191059) (lf 14161191059)) (lf 7084346957107568115856) (lf 1810525) (lf 3359011)) (node (lf 120407194837147) (lf 4362592287) (lf 15772459235) (lf 3391845)) (node (lf 8265006124671490523280) (lf 44535120437257) (lf 15906726059) (lf 15033491552))) (node (node (node (lf 22541666230281) (lf 105565599039546) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 12544182333624451366932) (lf 16980599003)) (node (node (lf 14295408787) (lf 16644833376) (lf 14295408787) (lf 14295408787)) (lf 1458324) (lf 139103053766813) (lf 3506487)) (node (lf 990879889489084556) (lf 4362592289) (lf 1062977070778040484) (lf 3482023)) (node (lf 55528357437477) (lf 8560262142083443753096) (lf 16980484301) (lf 109961363914776))) (node (node (node (lf 918820095555379332) (lf 116561118134336) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449600047) (lf 1777753) (lf 210014909087806)) (node (lf 3691241495) (lf 1107989974220161190) (lf 9298167940976408625308) (lf 3375433)) (node (lf 14966579351) (lf 1630403) (lf 9076870067985174806694) (lf 3506557)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 1076488969238724782) (lf 109961632350236)))) (node (node (node (node (lf 873787397950718084) (lf 16644374568) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 1827023) (lf 2023651)) (node (node (lf 10805715085) (lf 16913031292) (lf 10805715085) (lf 10805715085)) (lf 106114751783081) (lf 1117015867454554312) (lf 3293455)) (node (lf 88520954912905) (lf 8389091373) (lf 1013431976714764496) (lf 3473751)) (node (lf 123708011454623) (lf 8412634141899923931268) (lf 136904835899561) (lf 12886007872))) (node (node (node (lf 73735) (lf 105565330604086) (lf 73735) (lf 73735)) (lf 1044928033423917192) (lf 6107603027) (lf 16712122600)) (node (node (lf 1220629) (lf 15436734566) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 68725718605909) (lf 3375401)) (node (lf 120409073868947) (lf 96111964126363120197550110) (lf 15772442787) (lf 3539301)) (node (lf 11208532131) (lf 99135754527527676485861384) (lf 59930565189677) (lf 2031623))) (node (node (node (lf 92919001325701) (lf 13893058618) (lf 92919001325701) (lf 92919001325701)) (lf 97318390243469) (lf 119311307530389) (lf 1135045110511911098)) (node (node (lf 14295441557) (lf 138553766936676) (lf 14295441557) (lf 14295441557)) (lf 1499191) (lf 139103322218701) (lf 3277117)) (node (lf 2214846487) (lf 106115624206496) (lf 13208364209916567371846) (lf 3473779)) (node (lf 11611185315) (lf 12175328519692063703106) (lf 139104127590573) (lf 123155503644696))) (node (node (node (lf 647215) (lf 16644571200) (lf 647215) (lf 647215)) (lf 16040468655) (lf 6510288969) (lf 3195139)) (node (lf 819742003801809030) (lf 9076653868811560468630) (lf 794719) (lf 3490121)) (node (lf 35736342749209) (lf 46734412161093) (lf 57731273269289) (lf 3441023)) (node (lf 56628540153895) (lf 14027432133) (lf 15906513073) (lf 125354795368476)))) (node (node (node (node (lf 4630683653) (lf 105564659515436) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 53331750395921) (lf 2056403)) (node (node (lf 11879587985) (lf 123158724870216) (lf 11879587985) (lf 11879587985)) (lf 11879686313) (lf 1117015867454455960) (lf 3375385)) (node (lf 720660063086346376) (lf 8389140509) (lf 1013430876934635680) (lf 3375457)) (node (lf 123708011454621) (lf 98531217785703672605851654) (lf 15638012073) (lf 13422362631))) (node (node (node (lf 1122439) (lf 12214460470) (lf 1122439) (lf 1122439)) (lf 10994736881380318609451) (lf 14698586323) (lf 2056315)) (node (node (lf 46731190542357) (lf 16913129596) (lf 46731190542357) (lf 46731190542357)) (lf 1466531) (lf 68725987057693) (lf 3506473)) (node (lf 88521223397525) (lf 106115691372719) (lf 59930162274341) (lf 3457383)) (node (lf 11476983971) (lf 114912455614601) (lf 16980484331) (lf 85772107743256))) (node (node (node (lf 110512261243017) (lf 126456320278586) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693907620) (lf 990910679573217476) (lf 139105067180253)) (node (lf 7822122132367603810436) (lf 34638307680279) (lf 121510330736797) (lf 3375425)) (node (lf 10805829787) (lf 106115624206496) (lf 131407143526599) (lf 3449251)) (node (lf 95119098552453) (lf 1925325) (lf 1957999) (lf 138548666662936))) (node (node (node (lf 1433745) (lf 1695939) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 53332287332377) (lf 3326211)) (node (lf 13745439023113) (lf 35737953443865) (lf 122610177917086) (lf 3342667)) (node (lf 53328528777241) (lf 55530236715013) (lf 128108608659657) (lf 10200743943)) (node (lf 100616656707747) (lf 15906480325) (lf 1071986469257216176) (lf 94569274638376))))) (node (node (node (node (node (lf 1335429) (lf 109962437656616) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 1695823) (lf 1007699)) (node (node (lf 1695903) (lf 15301640259) (lf 1695903) (lf 1695903)) (lf 35737416622121) (lf 123709622493337) (lf 3522821)) (node (lf 84628054252200188107210772) (lf 1126004372998078618) (lf 12986944728738600452128) (lf 3424597)) (node (lf 53328528744465) (lf 112713432342661) (lf 136904835915977) (lf 11543085063))) (node (node (node (lf 10000375941) (lf 116559775957036) (lf 10000375941) (lf 10000375941)) (lf 89464347826477860678582280) (lf 14027432081) (lf 1126035161941164210)) (node (node (lf 10134659219) (lf 14227767375) (lf 10134659219) (lf 10134659219)) (lf 12953460905) (lf 16846135515) (lf 3522841)) (node (lf 972865490711117960) (lf 35738356211743) (lf 7181492323) (lf 3514795)) (node (lf 8264866511433774596240) (lf 44535120453701) (lf 7315742819) (lf 14227767303))) (node (node (node (lf 22541666164741) (lf 126456051843126) (lf 22541666164741) (lf 22541666164741)) (lf 1053937981860438178) (lf 51132995510293) (lf 1007707)) (node (node (lf 10268876947) (lf 138552693194836) (lf 10268876947) (lf 10268876947)) (lf 12550824083) (lf 123709890977949) (lf 3408183)) (node (lf 121506572181645) (lf 864796144030826654) (lf 130307766132901) (lf 3285391)) (node (lf 1351717) (lf 8560226109437932765320) (lf 16980484325) (lf 105563317338136))) (node (node (node (lf 95118293082253) (lf 109964048269376) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 1540282755513466902) (lf 16980476124)) (node (lf 2080579607) (lf 11437260579666835849238) (lf 9298167940976811344028) (lf 3547567)) (node (lf 12819095707) (lf 680003) (lf 8781695141208057757862) (lf 3416479)) (node (lf 15369347237) (lf 1925339) (lf 16040943847) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 123156577386536) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 909391) (lf 679987)) (node (node (lf 5435957257) (lf 2031683) (lf 5435957257) (lf 5435957257)) (lf 11215841098488869093392) (lf 136904298930377) (lf 3211535)) (node (lf 119307280507029) (lf 4362559517) (lf 123709890961569) (lf 3359063)) (node (lf 87046201075363972919820304) (lf 117111747289221) (lf 15638241481) (lf 12482723847))) (node (node (node (lf 13221666949) (lf 16644407340) (lf 13221666949) (lf 13221666949)) (lf 128104984289445) (lf 8265082710607389065360) (lf 136356019617974)) (node (node (lf 10403111059) (lf 15301640271) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 53332555817045) (lf 3391779)) (node (lf 102814874558611) (lf 4228341815) (lf 15369789603) (lf 3424613)) (node (lf 1335331) (lf 99135754527527676485877828) (lf 9224444023324234498218) (lf 15301640199))) (node (node (node (lf 40134926016521) (lf 13087752250) (lf 40134926016521) (lf 40134926016521)) (lf 97318390292645) (lf 12544200349672429617172) (lf 16980598971)) (node (node (lf 10537345173) (lf 138553498501216) (lf 10537345173) (lf 10537345173)) (lf 11946721428) (lf 123709890928845) (lf 3522871)) (node (lf 990878240020267148) (lf 4362543137) (lf 1044961022799544484) (lf 3359091)) (node (lf 55528088969221) (lf 647245) (lf 16980484269) (lf 10201194520))) (node (node (node (lf 918828891648401540) (lf 123158187999296) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702699) (lf 6510288981) (lf 210014908956734)) (node (lf 87421443301523) (lf 1107989974220161174) (lf 1826911) (lf 3408201)) (node (lf 14966841503) (lf 1728707) (lf 1908841) (lf 3359103)) (node (lf 1368103) (lf 6241787981) (lf 16040960209) (lf 13892812828)))) (node (node (node (node (lf 1089541) (lf 138549740404776) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 1958095) (lf 2023635)) (node (node (lf 10805715081) (lf 13422420040) (lf 10805715081) (lf 10805715081)) (lf 11879702697) (lf 1008925627771322520) (lf 3326223)) (node (lf 119307817394325) (lf 8389091357) (lf 1013431976714764448) (lf 3490135)) (node (lf 88521223381137) (lf 8412670172895966150788) (lf 128108474212521) (lf 1597447))) (node (node (node (lf 188423) (lf 12214362166) (lf 188423) (lf 188423)) (lf 1044931881915957384) (lf 5704933395) (lf 16712122584)) (node (node (lf 15944596496403) (lf 2031695) (lf 15944596496403) (lf 15944596496403)) (lf 3959840803) (lf 53332555767885) (lf 3408169)) (node (lf 981871590655615122) (lf 106115691405495) (lf 8634112179769926238370) (lf 3359079)) (node (lf 11476967587) (lf 114912455614661) (lf 68726792429645) (lf 2031751))) (node (node (node (lf 110512261111941) (lf 116560715481146) (lf 110512261111941) (lf 110512261111941)) (lf 130304007577765) (lf 121510599237829) (lf 2072701)) (node (node (lf 10537312389) (lf 16644882534) (lf 10537312389) (lf 10537312389)) (lf 31339772796967) (lf 123709890863261) (lf 3326269)) (node (lf 4228128799) (lf 12953567408) (lf 13208364209916567371814) (lf 3506547)) (node (lf 125905692565667) (lf 1695949) (lf 130307497500845) (lf 125354526933016))) (node (node (node (lf 9961593105864873607174) (lf 138551351017536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 6510288921) (lf 3227907)) (node (lf 819742003734659206) (lf 35737953558569) (lf 6510338079) (lf 3539273)) (node (lf 53330676293663) (lf 55530505183301) (lf 57731139051561) (lf 3473791)) (node (lf 56628540137507) (lf 14832771277) (lf 15638077617) (lf 126454307012636)))) (node (node (node (node (lf 78582687194285503361908741) (lf 11543273516) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 89462576903014139050622984) (lf 53331750363153) (lf 2056371)) (node (node (lf 14027071633) (lf 125357748158536) (lf 14027071633) (lf 14027071633)) (lf 106114751766673) (lf 1794139) (lf 3408153)) (node (lf 7969714099905612644488) (lf 8388976669) (lf 1859683) (lf 3408225)) (node (lf 106113677861009) (lf 927851487757353094) (lf 136904835670185) (lf 13422878792))) (node (node (node (lf 1237127) (lf 13893025846) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 14295916691) (lf 1024123)) (node (node (lf 46730922074117) (lf 123159530176596) (lf 46730922074117) (lf 46730922074117)) (lf 1466515) (lf 68725718556749) (lf 3522857)) (node (lf 121506840682651) (lf 106115691372703) (lf 13134568226422340206660) (lf 3506535)) (node (lf 12013854883) (lf 119310502125705) (lf 15906726061) (lf 92369177608216))) (node (node (node (lf 6198790635083801870468) (lf 16644522042) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1062946280693907596) (lf 990910679573217428) (lf 139105000063196)) (node (lf 1237015) (lf 34638307581975) (lf 139103053717661) (lf 3408193)) (node (lf 10805829783) (lf 12953452704) (lf 135805726941383) (lf 3187075)) (node (lf 11342749829) (lf 1794255) (lf 7449960551) (lf 92369446043676))) (node (node (node (lf 1695889) (lf 14227767363) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 48933972287513) (lf 3350935)) (node (lf 31337759301653) (lf 1531963) (lf 1843297) (lf 3178833)) (node (lf 35736342732817) (lf 55531042086981) (lf 128108608659625) (lf 10201653272)) (node (lf 127004935774371) (lf 13758931085) (lf 130857723101360) (lf 100066832859176))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9c232418d80ee0634355c68d0ebe1aaa538c5dd0bf529be03e807b06911b6620a84110a351a4e36c807686131d1c34943038612187c1814a6d8b62196a535c4a709520c1a534c4f510b1299e2e885fe94c3068c1af4a5b94b629821cbc36b072d299609d84ea94c70a0c2ff44458c1611142a14a618c02180c20085ab07d1297e0cc81a109cd297619f833d0115296e1b5836d078525ce152897294b3105c208860093b310cc23444ed8b1e152a273c4ed07b6139a02bc05713b1295e12081c494ab0aa402d823689e310e4278846494a718fc3374a5181d20422527c0df08d12936070810894971c3c37647138a0a1a0634087129493184c523c5cd0cbd045604b8021022a017a522c097004204540304a4380460b4a520c7370d6928fe201806c947b166c31d46fd8dfa0f5251dc48901b928e615d82d0946f14842b989e31416150251ac4df08bd28ce20f83b294630bac11582ce945f0b3c3128460945b10cc2388379089a25ec29f4a2b8a4e14a43ad4a298972112a513c59912b12896303844a944703940708678944307bc178495d86f2257250fc60f0895287630988ee83fb07f449b49fb81d20b8a3b5c39b0ab10a4614f829101151cc632d876b0e611a9e24089fa8d431d7435046898d121a9a347c68f00ed286e06a82cc9433036416646bb8b0e18ca341c6830d75285e0da893691e7187c309800f014e23cc178827d05dd285630f82ca8d731d7435c4a1383c20b2a508c1e705a1283e2bc854c941b02f44fd48ed84520d4c47686b88df71bec1ea490d8d761d343514705921a1c12505c72d0d6d2576290853e8e9f1484219844d12ba1d3c3814a098c2618d23a7c7710e9d281e2498638940b11f40c4810693df02bc4f74a03897627f2500c5430c1611324fec47b13f927fe1bc896893fb0de422749fb82fa014408649f9892218da4fbc17d021927d615386028223044411849f38b3a180a4f8c06b04c527be0b281388d4b1c9c35248e78c3614b4473865e93db23b435049e993aa078c4f449eb85720bc24f4c2350a9a153c1fe80250725279e0fa82e093cb00dc01c82e493c715cc0fa8220934f07d42ba8224835b06b433083fb134d27862c686348e1f1dc438749df85820cdc18349dd8152276e25481368db31a4c3a386d893b3078c11a49d78a560e242be854e93ab078c1c8854e93a716f42fc49d18bce14c42b149cf852e022a1c1c38308b926961558299011506b633386630b7a17344d241a9835201ec0d649cd8866119a4e5c3b1011e0eba4e4c5210aad271e304866e938b09fc13a82368e0f1d7438349c3865e0b8a4e0c0d505a10d061a0808b02560d0c1834341847e0d024dfc3890a9526f630d8664937714bc2a649b98df20f521a0c341060926de2448638936b233c18d882893670ae416649b184820c2a4bec33912f926be27a866e935b05744cec307061605844ce49ab8b3e257a4d4c5990c65269e32589a58c9a0fa24d1c237036a08e24d0c62b0c71267e14b8236933b09e4045499b8a56152a4ccc1d505a1265e0ea82ca932b171c2a6499387fa0fec32f4991892218ea375c7470dd5263e47b8558931b23dc2a1498b8c520e8a4c4c2ef0c260c1a3b5c74d0ed5261e14d81db047126161af816106ad260e0d08491024926061b5836d079125fe12d825d080a01b24bec33b011525ee398874d0e1125de1008977067a0bce30c82f292f309cc0b0808a92ef0cf417549758822104c1e54973852a022a396c7670e5925c60e982ca92df0af4165496d8b9e19824b5c3cb07920fd41cb46818d021c824b4c4330899249e493870492cf0afc06382cc92cb0a6c0ed82308d831d8436049638c9e0aec185496185760b2a4afc4930c752206440801492bb10cc308495b88520f2a4acc48f0c75255e3d488a901152556249848b11891cbe3ae872e909f213c3c8801492a707841694951854e08da4a7c2a70c0125363158636929718a42bd86329293165431d49478ede1c724a2c6130c6d250e15f82cc928323d435a493f8a5e153a49ec0d51277186416646c58d8a1dc434e493980ee0f5434787610df124de17682f102d603ca49ac37308c1188631084530a9d24ce269845e92631634319492f8c9e24b626f8662925718a42bd863492531b8c392c7270e49249e3b3871e924b0afc06682cc8e771d7439d46cf8d121b3a491c4bb030614123b7c7710edd248617e8352923f036c169491d85720bba48dc64f0c4d246627a8504922f1dd4364c75d0d9124563ba89138eba1c4a488c43d0c4d243e2d88660921b1d9c34f490b8e9e184234bc0d905a119fe03b867f0d2d242625e8504920f06f41074905832a068c04549018b1a2402481c5cb03ce1532480c5cb0a991c2e05a82cc8d0b1a1438548ff8866112a47ec26304be06dc12447658ece1d9247dc48d0c6d23e629081cd03ea15042ab88f78e561cde3b8873691eb1dc436248f3802a083405382f091e3001400781ec8a6f06ec29b48ef8b3618d2476c75d0dc119e600080770cea1d843474677800219e433b48eb8e9a1cc2372c6890dc923a63b3870491cf131426a83e891cb02d4168475b80020f5433b875b0df5238e21682a90c012386428885b10ae0de422443e587ca005246fc60d05c113de074847708d10c9e07684f7064e2376233860f05c512ce25984f10a09) (q (ReplayFast.packedGroup 6 0xde450040b1951e02d405e87fb156a02c2547c861065e19241588a8f119e2b0c5634a8f865e1924547851709de19bc48a8692951f0bec236848f151d16a62d48abf1532217a550c00915412b1e17d89fa957f2afc1978ac695af22e433385bd0b9a2a5c565c64d0cc52b1e3ed8ac7119a192417d88b90562198c333864b0c9a2a5c1fc851909de2b2a54bc009152d2aae45c8ab715552b2e565866e95ab13cc27c893895a701340c3810c95971dec36789fa957f16a45658abe836708ec29481b295a3011c1124acf904a1734557c009155d2b36008874c95970cbc4488789158e21bc43682fb056219244fd881d0d8e1b2439687750cde13bc28b848f10ce199c2d885c710e207341bc85770a892b161588ac49593004c00880090ea92b1e15882fb158b19244fd8ac38d921dd44d747898cce198c30f878906be2b0612b82ca8f13198c32686670bb217144358ab700261e2255fc8910f8d2af6186882e952b035c06587588b532a544308abd06030c3441842698c9219b418082690b521d2603b87490bc92af655e830f0ff52af655e80b1019629143af40b182960b3405882bd0ebd2a5655c8a949547215455b8aa2957b01a406b815095770afc06582cc950315dc5404ab98b9e199a55bc6630cce192c32685d900112a5654a88f301ae2ad60a8802905a52ac631486ba952b2a5455883d700fe021c1ef806f02a20534065813895632a14558881b0f8a0ca414486630cce18f4325864d15420fe42028151029a032c09c81690a3221640c483530dba1dbc534866e9567160431a4ab18cc6199c325864d061a1734557c01100261cf2556c649135d23960e388e49557198c333864b0c9a176454b4aa993ce25041104aa7861e1fe2552c01300221d72551c6630cce192c32685d91543004c008884e953f004c00887508f53004c3d44a95952a20bc41888f31122207254ec7c515370c4c3de4a9591e62a6c54a4a9383e62a4a54dca9906261fec44887e6953321344488860951f2a3c4524a97802600443ac4a9590be0c4c3fc4a9383e2288a548c1cd146d2a3e0288a8d81d22a22446c88d10c12a2e366871708d12a26084869d11ea270a543c46f0fa92a1617b82f90f7d23ce47987e1061a1f924dcc0e9020d262e2bd852b1303153c2a6890787fa0e4a479c30f0632206a44ac6290b0218ca448c6670cc628242f9835e911b25143314889839a08a2442c61d08bd220644188ab0f5619e243ec2410df2004a43dc2c714d6137409780110ca20c1a432c52d0c4d20e616382c507c5208620083fd08c504ce32987cb060d03be163843f01de04cc059456b8952194c2b58805858a0c2a3f5c62508c515ae32983e30f960b1c18545678ace18542b547cb826a0f8a3d4c0110ee11e6e27a8a528f2f0dac231478980221d523c2c00b11e51e0e0408980802b1eb400a475f8f761d7a3aec77f0eb91d663db87588eaf1e343ab47558f2a1d523b8c7a911011d4e3d987528ea31e0c3a8474d8f621d323a3c7850e8d1cf63c4873c8e4f1e7c39343e98f4a0fa236dc0330db50db6021836c86c31e641b047678826262a3b0c041120d0e8e20983a2873f104c1cf43a188260e8238dc7a50e350e76205836507390fa63cd83e88027004c1f4400980120fa2008c01107d1005644280148ebf225400a475d8f9600523acc89100291d5e41c80148eab219400a4753911a00523a8c7eb00291d3644480148e8f201400a473d90420052393c87b00291c6e43e80148db71e5c00a43e387c600521b6c36d00290d861b0801486df0dbc00a43d987b200521b5c36b00290dc61b880148cfb1b6c33e46d78db61b5a03bc71b00ed1a2e38d868a80031d1c00046e78ec226e233ac7610ce91b4e3b086d28d0f1d7c343401f8dce007a35fc6e70d7d1a663ae86988de31d7437846958ece1a52346c7670d191c5e39387168deb1c9c37a46918e9a1a42379c74d0e791ac63a686f283671dc40d946118eaa1842357c7570c211ab63ac86108d331d4c30846958ea218420d9c6ad03651a4635881b28d1b1abc0d940938d32024a03bc69500ed1a1e34680768cf71a4403b401f8d0e007a000c67b000119f633e800094e711d45394a5b94b2296a479c01111e5288e01b8a2293d300244f4434185820d02515c29f14c10f5620783d4941b0da451549ad88f628320d6c36b0359260604389ac92d726044b548f98ae623e2349c4730d25239e1b888e693130b044c44a558b3a29524ccc2bd1331270e15889c283f700e40fd4421881210822f2c40f0bc9014e01a8052873b00ec1ce491d8c562472522c2bd132d262e1b6898a87270dac1c94063807a018a02fc03d00bd018601e8060885f104421740f3807e03ca07bc03f01ed03d601f80f4920f09dc483420d80820832105c0410415083e020820e872b0dac1ca453786e214da27ec41509f90e8e1b683a2873f0db41cf45ed882e17b21d0c36d0741277601e8a44822b00f408a414182822772349c43301d2119a184c30900ed0cd6349833495070f1c44c46758cea0002540c379076129fe0fa82248da31dc43684979813a25e2485c77112150a4e1518293011529f612083048df3194418243d587aa179437c87610e8529ee200840304bd29e6160865104860c1253bc3f7080217fa53ac1bf0c4d111622284488d571aac03b4a738a06) (ReplayFast.packedGroup 6 0x2fbc1bc84ad17e714fc5f8c97b08912fbe238839b086614841bc8a2d0a7e1cac399870f0dea11a423283af076213bc20c80fd0a2a12443e24bed8b3620025f5c705020d2386219844310a211c44704be990aa1984333864d0c9613545504be7819a036c4274be5890a18da5f1c6610cce192c5e34be188ce2bac0834bdf891e18ca5e3c85509922f1a5eec17d020d2eae1cd8baa97b7171c33081ad0c36152a5ecc7170e7d2f5e0f08595059e2f5630c8634979b21545ea864d0c962f3455084d50ccd2f563318661098a2f325e9c4d10cc52f462bb8051179f08a4486810a8e471ac439141d783ae07a41f24bcd90aa17042e98aa0978b0b3c51782bf057a2f125e5c52b0ad12f26312845e978f136c5504bc587220daa5d1c311174518e62cf863897870de42bb89fd12f6151253ec2c514f92f06163812f060d2efe4fd8b8997121a4a4e7c2a9139d0e8631985810b320e825dec1db12c12eee0ed8ade95ef00b406e4a6385720bb2528cbbb017a15bc2c0859b0b32163446c8817114a235423f805106f214845de884b03ea0bec52885210d3a1a7c35187370e5a1a0c35885570a7e089c57b85dd0b62298a5dec379017a2c7c2a1897b12d12eee46784bb176b05f423e8919097602f45da49b98e1a1a244dc4bb985f62ec625d80bd176223fa5dbc2b916fa247417881b5067a08325dac71f176723a447f4bb188fa1c34344817d1371162e37986ca8adb00bc1ca41bf8c32188c2b1856d0b1606fc1054baf8c1219b2071c0e701c619e25d6c2b3056a19d25d5c5751756183430589e7171211925d5c1f505ee15643a0873f0d9e1c5c4f3860f08c9299e151842714cd2ea606a8a38974f11f438986929497145c28e84ef0832119452583b2974b1a843904ba386360c7440d87e5168a07940ea884f168e250a5d0c2b9059a2b7c0ea8b6e973f0bec5624b9d8572042c08680df016a0bc45be81ef038e087a5cdc4970c752e66150835e972f16e457f4b958c5215a42b18b9384fe082a5c8c44d171f1c140844b8d8a5e240a5c5c429091e14725c4c7170d9903ee23984b90cb61d8c3b4876d0e1e1c1c39280fa970f0b3416982bf057a079c0f5873c970b1f8455d873c96e31fdc06b8b7097071f8c06b87569703035c393496988e625a25bfc0cb05a12df615c82ce96f71ac43844b7985f60bf441a4b77857e0af43ac48ff88e623fa07dc4b9086613d4514846701f61412562c32f15892dd625c865b0ed21c1c39782b915be0b340e380b50a82182c5144b7388fa28a25b8c7f701961d4a0adc52b120505560aa815b0a092dbe06b80cb0ee12db6135826704412dae13383d496d3182c2ac4b678df6149433b4b4585960b4c15f82bd16892d960f382ca94031cb44748381039e28025b1c2bf0eb910d621a844896c317843364b5f8fe6032c06b801496bb0ae44d982cb03d6079c0ec873d01961f825adc2bf0ead2d6645788870f5e24e25abc64d0f112d56387846896530d7c594835896a70b8454982e28cf7061433d4b518b1e0e4a57bc419085222940288af6969f22f4009800900221d7a3d4c8a90f512a96326864b0fa200245524b4d8b8e197a566c5c715992b262e68ac8959b22c42e6801300122b325a5c5c710552d2619983310d1d2d1e0658b4581ae213a552c7d10c9619345524b4383aa27c40094b418196035c3ae4b3f84ce19b259ec4af0a092cee01b803502150fb61f783ed089d2ce61b783710c4d1aae204840d0a1105660ab81590cdd063e355818e966f103c206866a937b26f42a840b18162205c59ac6670cc6192c32685cd0f13202c3c44b338eee1bcc2aa4b3193861b145024b2f8d321dd2596c0d7165707941694aed81d213d45764a1789fe125a3c4c009002600443a340b181621e2442588c70fba236c3158b1113c218dc2b785990b02235423688a511b22c7c50b4b29867e269235dc48f0d752c9e15c830d061e2b7c16688310ff62c8e0f281d516452c9616681b5005a2c8e065875e96430c8c48e4b1f838e2b7a58ec4f50cd52c6e21986948f131e2456b44ed81be0bc21c2c38509d92c6632585c10cc92c5e37e80e70cfd1ea600487a8962b0d7c1ac833f05212b9657288ca96272064588c62b0c692b264358ac895cb10cc5724a9f80122a7a587c037006a04223c4c0b10f11285e02883790a42150c39986f50f230e6c1d847898f221e2450b4b0d86f20ec42a18b0b8e5a1bba583c70911d6150a3c4c62b0c6a0ae43c486670cc62b7c16685f30b7a17343268547005a0d7c0f6886b00251e463c88b0696131cd42a147918cce198c3c8864b0c9a0c34567c5cf159d2c1e33386630b7a17343268af2960b1afc3448afc942f224441a47918c5618d415c87911546199c56f8a1705992c0e3248325135d2c062d88aff839a150257ec2b90452089c0e381ef059e0bc405a80df02112bee17682f102d62be605380f295ef0de41da4af5831205ec3f94af3907e004c00480110ead2bc60f282ca95df1c942824aed886611f4502846715d71c3c34e4ae984fa2b9e0da820c95cb11f405e84bb08952b8e13e820c95c314ac2bd854c95bf0ae41654add8cd624542324adb86f2150a56cc67d158f12bc25b86fc942f00b42a381ed001e285a55fc4ff156b166424b45a9838e0b2a058c5a9118e1f7405888da953314842ac4a8f8aee))) (q (ReplayFast.packedGroup 6 0x77c18f884f168e1f925fec4f710c230c44288801054e30bc5fe4c4b80460182617cc2f018a13dc4308c4906be1f940b88c4b10ae02f4260810d17661a7a625c8511002121451e4c2f90a22004062846d185e18ea624c19d06bd2ff65fe8c4786460d5a622c5df12712fd61cd846a90a3214442e858110a22fd2534c1f303e219e21fac2a10b96152c2a6860303d20fd41c94851818a13b441982fb09ee21840fa8851188a11b4247848910b2215c21984b901d2311c17282af18921c0c3878a6898931c2c2254c4789da20cc0628c4508da2144247848910ae03a421986cd0e2e29a65348466988b2144615c5990c752146276883303ea031417d8851183715d42c5c0e908f20e6c60d84690c1e182c172858b0ab1306e38c87150d9e1bcc172860d0ab1213e15e82bf109d302e5e688fe9803062423e84b90a092e2e5d6868e8d7718a435d4a5b891e10a41e183cb004a017c04b80991716146c2518a5a97fb13dc430863f09da20cc06280e910b229a44d7877b0ef21b3c38b8c0a97d306244d7810b0d121dea4a3c66f128e14125f3c5b303921d6a585c0e907362762499c0d91265257e074810a844f089c4a082e690a704242d2c0b9017e19d2062c0c510a216643e280c512be2142062c7c5018a1694400478f8a7e2c2c1d745a58b4a28f23a4c1ef038e08ca2d2c3a517ce123442b843309ee2184248885909722ff423684ed106618fc3c788530e061c1c387876f0ed21c844e6846514a619ac32d8be902aa0e6c19885a5083e1d225f3c48d10ae10cc27b88610922216425c846d17ce112c05a895297fb12445344be990b213dc430846d091a29a442b84b90a052f9e27b88610922123442c8c4510ad2f8e30b846094971ce44748448818b03143e248e1864605c41aa40c5818a2ff228bc58d0c75031627b88611862031442b80d5018a215c49d88fa818b2f9c1cd857509da20cc0fa84f710c210cc2388be310b2068447084ad0982292c28b87e5008a049c4c180c502da03da470c63b07360e944708c0097c711c4219839b0aea13b441981f5074a13dc43084ff17c52f9e236849110b2123442b843309ee21842ba83a509da20cc0fa839b17c712e4470885b17ce11241b98be90e2a2f8a5f4c39b0aea13b441981f509ee218437985590a3e18142c6854b14d216c4232865b0eca1c42340c6810a052f9e219839b0e061c3c5f148e18a721484470855916f71bcc38444ed8c562c4431b846d11de16644f085811002214442d885d09da1f1447d849118362fa442b44ed9622160442e862b13c2216c2cc885111de200431b846d0ade01442768859090a215c1cd8379187a0ec45bd896889db18ac4f0885b1622160442e859911de20042b7863709ee218427f80f90a42214415c839b09da125c2ac87390e5a2e5c5f344ed83de13b46154be7903626cc56f81d517cd311625c88e0988718ac47d49a9891226a2610c19b032229746104c418c5630fe2ca8634987b02d44d94c3b86560cb449c49b78b3e26da61cc189123130de010802d046924260be8908986b02d45be4c3396f60ed2490c9210e3d29ce3928a7308911a06340846498632e8c4264c2f8b3e11e44284c2d81b2117a60dc9e110b623ec60d4c2b83ea20cc0f7839b08ea13fc42f82b909ee18ac1768861064629a4613cc2714a530a631589ea984f24542354c258c562f925efc59917bd24fe2c6893e98470b0c316820705e92f665ec846a98430a441ab4c1f87f60e5a603c6cd0d921c5c3ba8c06983b076c1654b47968e0b325f6cbed0a95249e493844894430abc5104c158c8a305260dc37910ad30662198464982f0ebc2aa87370dd9305632389389827033c1664c118a62189a607c4c908bd30360748c0b88ee27ec3078466981318ac47742758b1a152c1fa86030bf209d42f64c0788ce181c4d74c05873211aa601c59912bd2ff642e8ab38c522aca5fdc6130a9615344c98bed80620e4a5f4c39b08662f3c5f1ca6908c92f3e2b8852118092f1e31485890c6924a6494835295472a8c40d492191d2112a446c189124108a607482fb179e08a40b886b50d6e0d6447a872d0646150430689fa89ef223442c8bed0f8a11dc5f4856f0b3616342cc85811002216c428885d00a20e6c5e38857092e10cc1bc894d076220cc376870f09ed2f1e42a8be30b7a17345e38acb15412fb65f48c0117d22ff45f6848d10ae124c428837917f62004219846d17d215bc1cd852118061194602c7110e2a1cb435886f30a860ec410a8558980722345344bfb8b362fa25f6cbe9111a253431b88330c3218a4534885d17f62fb25ffcbff0aa92fee5f48bfb1803163442d4bff8e7e1cec38b877508ca181c58e4bfb83ea2fa42b7888d10b214842cc8851073611d42ac87390e7e1cb438b84650866215c5fd85b117c52fee2d48540942b285433042a583360a941af4bf98c9619825f7c43308962f342324be9962220cc446863b141218d423686630c3218a425682cd10ba29a405a845910ae10cc22587030e1e1a4c23287c50736124c4284bcd91d21c42446c88d0c7618d42478bf8911b2f3442d888d10ae2fec247885117d22fbc5fec58110b92fee31b8a2717f318a442e8bcd10b6223442b885117de2fa62d88be897ef0144084488d890a195c268888c97eb2174314863497df15c4290843308e2) (q (ReplayFast.packedGroup 6 0x1a0424287d312d22762340c925092d0d3e05187c90f9e11b41b9837906fa1f4c33a8485019a1a3c3ea8463083e13d40c584ad0d02181c4a3423b8b3618d430c8bc70c76325411d8a7118ce20d41a7881899471cb42a1434f86320d3a633c46d05f21d5462f89251945317e290857106f22c2c4b4cca10a851dfe3ca878d05f21dfa2dac86b0fa20be441f41038b36312c60486350c322f1c13f829d055218ec236810502a625a45fe81c703c2040c3eb87cd0fb21f1c3e185710a420e6c19485590e721cfc39d872d0e2e1dd41bb87d5090a2b6c3e9437789ea26bc3038464820711b464a823b073629c42b8852101fe156465187390e7e1cec242872d0dea1c5c3ba8ca509e213d4232846b0c0e0d9c01b810301d2150c2a083b3107a20d440c83770b6a107c647893881ff0e6c1bc85710a4203fa5fecbfd046925a66048bc704fe0a5c4b8820e81ff03fc2ac478f85e205ac17640ff8e721cfc474871712d203fc4ec427f978e166c31d810504fe121462f8419084a1e3c4f0861503c22f5c2a7802f0725317e3018c5f0c011e3e2cd863b04fe12142368c4b020a2c446338c95194608ec3c78a7190e20be4422478f86f20e6c2b885210f1e305c2d88a7098cf1f343e987d70fb2319c1bc839b0ae214842ee878f0b6217ea633c7cd0fa61f5c3ec8379073615c42908c1684ff166c0828c0904fd312e2cd8105054e18ec5e38c0911c609fe13f85fb0c020fe4217807d18cd09fe62f8603195a01f413f8c4a995b17b41ee842f18cf026c6334c5f8b5617bc2f68c5f00fa312e4e28c4b046532ae2fd860107f2027c21748e3854e32ac11982370046018403e88e3085a17b42d5860299570a9c62f8513085a0d7413e820f000e01844d14c5d8c063174300468d8fea035c63e423b90e60be442341cb856214840fb823b039615643468738995311a4653c7170d5d329642182f910dd328e42082f910d931fe1ee8c7e99431c5c3994c9f873603a45ec8554993b074c0ef836e9937118422f83fb0729326601f804105e12dfe15f8b7e992f212c17c8876992b219c17c883a992715c429083790e0e1cbc4fe82c391ca150a0fec2c303f92da65b48468992305741ac4101840a0bc2079c47d020102be05780f2991f0cac2f1866c991b078c11c4c8b886624860c184bb12412d8e16982cd03a6077c5b14c8992c22e8a4acc59f12b1318e3f888bf02fa318a642cabb132a00544b8c2bd12e1265606b899499070cbc5564c7f87ce139263ec74d01961fd263dc323128d1fbe32787ee936f1f8c55d834f057a1d5c5c1899583be0b4a1a7c7e315760b2c16681d3170504162cf863b162212242478105132a0d3c17c8843108213d4641434f932a04141a789b6932b167c31a81050c26186430a863b091e12242368bc7162231ec4db87dd0f861f643e98433132a1f5c2908b2f018a2ef416582cd0f82074c5a083190f792cbe3248b0305622cba63dc2f91086210442584f50312320463e499583c22652082c59f0c6a184c30c863b091e12245888c7b020a316c437887710da31fc41a4c81895a198a63fc4f50cc60b3434984ad016a302a63dcc5b0f8d04162cf863b091e122462d886f020a21b262dc59f0c762f1c58882a718b6074c63d82370782180430185ab0bda0a041ab4c7b841e09f41ab4c5b8b3e316c31a41058b3e18ec236810189ea10cc63f8105020231ec51449b7944e1f521a7c4f5136e320c640834e9907062463f49b799060be46428adf1082316c4db4c8583b63214643c31b104d32160ed859f0912268418d881899071f4c4db8619059632060ed831b0f810d3e27a863f097211bc56f87c306520d3c4a34c7f88ee12e463ec5050e3a1c7c38788e9139a03fc47f43fd87fa0e5a63dcbcd139931e622f845d019a0daa63bc31f16bd31d613c824698e700f4020823698e3167c5884c6f866e0d5a636c7030e1e13d43494c6b8fe60c7c4144c6996921a3c27c866e924324842824c67846e31964d1820e85b313d4387876f139a0b644d74c63917e231c3f884f5097a251a630c4bb128d2b0e074832f15860ba262fc6030c0209fc62ec5ab0bd9316e30c82ca85d30ac419782e8950f2a1c2398477117d2a1e54387d298b3016c11c41ad8b8e06b4330861b0aa105960c482fd185d03ce0b280f2824b018c0924c57824200840924c55804a0e5a629c80d08de203a628c4c111fd2a7e119809904690efe1df839e8fdf0aec18342f38fde2a7a175c2f305d5313e39d87750e7e1c5c23286070cd52ffe1cd847509ea2ffc302860b15b9313645c85c10ba62a5a618c8b90b9a16f454b4c2f80a212040864b678c9e194c5a741c584f209f40e24b47810e02241a44b4583b225ba50fc52316cd049e093815f024527c62bc899a82b715e40ad498789c2291a4b2c26304b616fc124476183361d8242fc2a704652146062885e90030a744f847618322022a2c4cb6908c9155e4f381f50c1a155a27bc60913f513b647a88e9143e0b8a062c4ed106603144b282f9109a214440084f710360a6c0ed82cb05a6213c0108027130e08c412d85890ec113de27b8861063e2d1c5a287e497fb0b3c0108060968f214440084f7168e21824b2c4f710c221444008ba3109a0a9c27b886110a220045d1884d17fa0114276835706be05841a4827d12ca08c440d8b4783a6) (ReplayFast.packedGroup 6 0x14dc0f281d5124a0dbc31341a5810e01fc208841513f2121428a86d909a606923c8c57312ba0de46778733115a1bd44fc87d100a211fc3c84a598a4215cc1ef83e108220f5c20b82a11732180431b8599113229644568c4913f2121417987d1115202f45164a598c7e021c03f84ff19de22a447d87d114b2069a677c4b918171cc44ae4a5981b226cc60d883e853b187c56f81e503aa0b343c2871a8493202c12488b9053a166c52c4249901620941f083d7049222f460585da90bf16440f0885e981733bc67842498386302c42a8249061a21aa124c411082e0922605c087129f193c15d830b0cc6050416642499816253a0e1c08907c209242e781c3048d1dae41f81f50ed509261f083d70492176c1f08089168a091a678c31b10d533be2c882a714b1008608c802100bd0926124825312c1092604483e10492070e0e18ceb836e0b2a605c59b11712a7e27084cd002526c66058692932f136433142a5854a25f44a44805891e0e7a130c2c5132d09060b88352838b201412081c503aa1744130487d9836219a402c00d000e26c412081c5002620140958ceb001a001c4d885bf0025099e135826704450f1653d84e286830714120800d000e26c41e283408a6b18ac54f43cd8c9e19821e2ccef196d0d060ea8260838b003400389b100d6071443e4259879a0f142c383a2838b0904006800713620b140358067002625f429a88050ca2059c1a08347038a0a0412c85ae99df17642e28012984f203c40388170ffe204c3df84f5073603a46134ced83aa1a5a675c29304bd33a6249839e946719842008662809f013c5194ce7865e0b82672c003001a1c9a66ec2bb0599336e26484db15e526c60988653107226c2500c0bf1401334616982cb057a2e0a5adc78d107e336c0b88199033a066c3e1884319ba0c8c4be88330c9233444258b5b108211f425c8ce189ea251a5adcb5b01b233841694ce387221faa670c2cd04fe19aa1fcc60107f217ea66eccdb0f1a20fc0c889a506ad336e5cc8cdb19b9337e2e68af299bb1e3441f8cdd106625f41ac4cdd86be20fc3c68cdd10322d6c4d2835902ce0534013806f080a25a418a884a99bb2d6c0a58cdd02ce0d6266ec78d107e26941af4cd383b20b42665c5bd0ccd2d6e66582cd0576334c335c2bd16b509b6337826d0cd501360c3804d0215336e155835e99ab0a9c1af4b518aa215341fd8b509997335440c81451996212c3c6883f06be0d644d2833b062a20ca66cc2a70ffd20163288804999713342708ccb17f22bca66bc4dd09962bca665c40119953356150814506bd1be62d686f899a733444258007000a04ec4198315103207945c182d299a333442e685bd15e6333e3268cce99a3199c4b484cd15e6192c6664ccf899a198a666c6630cc2261c665c4cd0b7a2bca664c5bd0cc1331e1948844998b12f40c184f508ea251a32acb3907ca0f8c32a4cc38b9216ec5a74cc1836a1d7a65fcabb12e226543af4cbd83aa07943af4cbb8a4207d42b985590e821cec36787751973271c4f348898aee2222226c10b0d8a0b9a161c70d0e6a0b0c2264cb78ba216fc5a74cb5848616fc2f385ae9967124451e4bb780b2047213ac5c904e92eae3158bb68ecf0bdc5d543a18ece0e82099c00b0265327e20984170acd26e617d89b8973b18ac5ce4b5385f62d4a62fc035196503fe23c80fe988311e464f42d988de0b62534c03914d1038e01b80e296630be45984ad5881a2b52576c47918bd2b0e3248ac28163084405849e985f22bb243ec2c510f9015e02b89e883fb00340fe49079882241a585c471161520062e8880094b7166452d43a180860e820d9c2b703651e16002878498370bec60d41338ca604ca4aec57112b92dbe07c8102941f14ac50743858b920e12593c311164d1e0e03d878293e3171c4f84b4b81b22dba5a0c0cf16812abe2e78b4a954320945574a9790aa2a82077c8b9152d032606480ee877f010c1df4b678ca22d9a427c2bb109d1d9e02187668747010c1d14cb3809a011c5c54cb193f61ab636786ac8947128c27e4caf86f2184c33086630b6212b45f8895c96f71484219839b08e20de42ac8b7b089932b6238839b086614842b883790a861cac399870f0dea1a1423483b1089a037c02280b502453256485872a98eb034c0ef82ce98cf1cdc3404935816a24d2625c243061530fe04d805e986717143304bdd81d211dc5ee49ed93da041a60dc1f5183519e6025867897fb1b841a94bd78a4215c42a0433986720c2c0db824695b713d45df4133826a0b1c007800507ce04cc63a830a953f0cdc16082ec8b2f245458e40578b2e015a538c3370c9e29c249bcc99126d0e7e021839e80c32a7c0308234953330cc2244a718582277c05782ee92d31384333494986ae0d6414a8760920f16544a48c3f03c22f5c30a82390a9e153422d89068473001c0108c37005e08e42a782710a56083a3bfc0bd14051a062b88a9883fb003c0fe45b58ae2148456d434f883e142216dc12f029d09fe01887ea847715c4290876a83f314842b8832908ea13d44d7839b0ef21ddc38b86f308d607de16d85588207312c2cd81050c7611b413f82a9053a302431a8bc70c32185c2da877f139e054c081803903de2ff40e381d303be078411d87cd0fb21f1c3e1875d0fae0e6c19481f905b607dc2b88521069e)))) (q (q (ReplayFast.packedGroup 6 0x233a681c31d118d34064638cc58c7e331267fc4f5155a24544e64a7388661dcc3bc88e90e2e29ca67ec1d303be1d622a8c971059a15441654c118c96304265dc533197533ee06680db1671014e1d889cb00a533e626d8cee805f00bc2a74cef8012004c6774551805a1d621c8c2ab0c0507a61c881e90aa133de0cf8193011533d62df80ee99e717242dd80ee99e330843fc45d78bae170c0774cef80221d72673c0090022004c3a64bcb8af62f2a65dc2070ad132de23784751135327e00580030ea5322626684e115e5308626684e101dd301e2e085508773117c1dc846297eb136c5ed414f8296053c0af809503552f6e0088009002600525bac391071a0fa4008801306d52d1e008801300121d4a5a1c663146613240774b2980261c9a564c5bd15912c562e684230bf10bae01f804105d52c36452896d10452b0606f8ab783de0c8c1754a9f836a082a54bc47911412a0e54188070ae2204a541c5770ae6228203fc07f153d0a9603f82a4838b01fc0e2497380fe25ca1a0c07f0681252603f8948835b01fc0d64a5d80fe30823b0c07f0ec1296603f8bda939f01fc4e74a0b80fe2d0a4e0c07f1651269603f8b14801301fc004401180fe00424cec07f156d21ee03f887a852301fc148401380fe004a4c7c07f14b925e603f8978852701fc149497d80fe2692473c07f11cd241603f890492eb01fc4ce48bd80fe25f2045c07f011504e60a48151095204e245cc45d005e117a45ac4c909b603ba2b6c45d08be264c2b648b191d614fa050c09b014208da298c5310ca232d2456c64b0c9a03ba454c581162122663258c3290d7282c2a1485588fe228a354caaf0b9620c2094c6a9025120fe4b68826904b23143fc84df11b5202e10b810a87df14141f785088fa3137c26484db05e51dae46d882f0c9e173c332473585820bc220bc2b91425104627a8c0687c3077c0d243df8736119219cc339060d0f5e06789b2866f07640f58335887e0dba156c43309ea24820e1c2bb1431069606982d28113223436e88f50e1e3032043c1b5126d01fe45c807f10d6022445680870fa212440d240879172105c208808700fe21ac2fc85991132160445a8089115a0e6c2cd880b12ea22c42ff82a1104a0734290856f00a2306c23c883f184a2c34454408981121f4403f886b0822021c20b88b90bfe0a8441285f90b3222642c088b50b36202c2b7897511620ab40e188bc855b13d460d839b00a212040e68521172e18fc39587350e662ffc387876f0d7e1bd418a826708d626bc02780e70669070e04488b9082e1044043807f10d617e42cc84ff0b36202c44c8581116a1f4460d883f129a125c31585ff054220941ef83e107ae29c442a866709be0c4c1794089810e022445e82ad1172105c20880870bf2160445a85991132166c4058975116223ec31b88a908da253a044c8b9082e1044043807f10d617e42cd880b12ea22c42ff82a1104a160445a85210b3222642b78b970e561cdc3b584170822021c03f886b0bfe0a840e1882480ff22e40438411082e01fc2cd85f880ff0d2c45c80870822105c19b88bd0bf21604044807f107d253e1bc843309ea0e6c5e78464811322e419b88bd082e104404385f90b0222d42cc8899101602244568c1b0fa2124431b82ad8c261982044c80b1172105c20880870bf2160445a83290b32226404482ac866f0c6c19b8824855b25d415688b0866f0f7c1f083d7063a32241798abb066d0ab627a839b19750a7606f846a81130d2c45c898f0b36160440582f7107e01fc4a788bc80ff021c044807f0822105c2ff82ad053a19824a7c3e107be0f5c45c898f0b36202c17b883f05720bf43e8831d129d263e20b8411010e17e24bac0870822105c45c858d0bf1258e012805e929f304c17948e18576304a3d2c1e714711e860c5867e8f2304bc16d871b84a20c2a36cc1f505cd14de27a8bf483bb07740138262880f0ac467343358f42101c19a441381b226ca19bc1d503ca1c6a124cadf15ee26ca0fcc4f5135e238428241c387be0f841eb831f062a0bcc54b8199066e0d62043c087117106960d086d8810f0f7c1f0808711622b342e58cc3104a163431a861907be0f841eb831f168a0b3416582f3005a2aec38d40878492070c2d883e107ae14e40d285db03f217cc209862b0c6e0ae429c8211010e2b7c166802d03da06d4178810f15f1105632783048827160445a8415104a104c144835710d51056043894f168d104e41f8825082621ac17b8a90882720fc41283df010e0d7c1ab8a9105f61f444b38199026e258c5a341f98a720f841eb85db042216c4209807f08222c4441f81f9116a15cc0fa8a090c7618d430c8663059a0b2c22c802d004222a41fe8515150507e62098089082e18a42b18c9f0a66082a0d2c24907be173c65b81a5156622d20d2c5b10ae614840d286190c5620fc0fa841503f2226460d839b0fa2156439c872d17ae071c4e041f98422166450d81f8882b16c44548515082a226228ac5210736263c4ae44158c32104420b8599158218020d2c5730c7e084452c886b034a22642cc8a0717be1f44456818903f222a423e8b75097220fc27a8ba683f3104c03f841109120f0c4ba838b00bd069652c886b0aa618fc29c82110f2222a41cd81a5115a13d420a883f065207e465d44158f4a0f8456f82b9053a) (q (ReplayFast.packedGroup 6 0x12e416c8a730e3a056234dc86710da1a6c40149e5840e09dc6a6849308da279417b8d5484ef3534249846d040e09dc40189e58ffe20341948ab31163201c6868d47102d09de6a68ce9092604ec236820701f209dc43488630f2620d44368867086613d445888770c7e12e46868a7302b2352438f887311d20e74224837910e122c66a68493040e09dc433886d106a11b4067869b95760b34169861f05760af44268755065e07ac458887084ef33a4249846d1aaa09dc067869b118e0c6c4138abb059a0b4c15e81e50ee11a6e34d88a5131733745d1469b865213d4686876711b20e7446a83291a1a22ec3dc8893086613d455d82cd05760af40628a0f0ebe33fc5978a73002e03ac29285238a462b621cec6290af6262a13bcd550652124c09d846d01f2033c16682af0c3e0aec062869b13ca2c0c3bd87790d9e1c5c18689e704ee342c5c3840b1aba0e7444f4d5d92da35724f2c037082227926aec46d105622c62bb88b09ab725b44164d599096355e4708ba29aab04ec0678abb059a334415d866b018a079418688189aa7193c4b64d51902a353e43a82f71091353643a80cf05a60b3455ec2bb16ee21440f28abc8d372aec16682d305760af442b8771061a079441344458c9e198c6198c20818705841a3400186f223a422289fd089207240e7843700021a6c0614b938ad2158c0da8b929a97071c2a14d4986620ccc27a81f5073615d468587150e1e1ac4379871d009e156c0c68b490bbe343a6a3c80710260e6c68589130eea26bc31e8d3f8cc628cc33084cd0b7a1e22686c4f5097229cc3cd48b186f210cc27a86630cc212b42d88a73089226bc38486051161262e2958b950ad2001c0da898a8e372144158839c8dd309843ac871b05a10e7621984f516062cbc3bd87730ef2148c47487171a160e743678d3f0dd212dc686471b825e02cc0a4861d0e3535160f282d08dd721243da888f0aa620bc16886eb03da14cc0db8d411a870c344284d41905e0c6c46d864f06160c14098812b068e01f41408d4100fe30c42d74d4182a21994202806e9a7f10cc69e838108911bae21984f50276005c0148151095a1bac69e82b3056a271c00087730d3623a4061844a9a7b0b8417181f101d619d400086e90d360e740618bee8dd710cc36386cd082223a438b80eb0896342c061839d0dd61a6a69dc2e105c603ac5344d398bba07bc2b34d378702150a69ac82b06f2208a699c12f178218740594d318dba32e647a876f197134ae3ac882f06360c3446d8851025e193c0a4814b060e0c2c201827900de01ec1a3483386520c944194c9d83d607643ac4b5581be2d5219acc9b0062118202ec2b900ba34ac64e405d80ba015401e80d5059e074c0f08335193534be05a89fe993b035409182cf18ea00fc0e98c9d06d61182696c46f118934ae06380f1024534a62cd89a0946b273469446f98cc6198437c8c2081a3034451a4d2988d60e6c44d42eb807e0104040808305d61cd41a24d278b8e1982649c2b90c56247417680df03de12ca5eccc930e412d762378922956f0c3c1868b5c853b1c3c14e8ab6896708ec23a839b17b1081e103894d0965348e0ea80149a43034426f8aa7910a198a259c8cd154e21d21f7c3ef096624e2553cd211a4621444d980d1154d348e69080d51a4534962908573172d348e16082cc9a4326cc05a88c509ea11bc21983d712421fe268ec31d0ff12b8e06f8ae2837b0b040de4b3d89e62cf24c6c5cf04c518464c6823a892b1bcc3084207892a30241034d198b36273c11b4495892a2332647c1d303be0052645c0c701a6005255bc76f156d125624a887495d3074c0ef8770892b081c2368495091613d41eb8ae898c30c7446d4ae9936625c405a80c701a61d446458770956f1c3c39b84650c0e182c3378ab70ab11e5e1b78796869f19b464785df15a9081e103846d069e200c437887310ea18ac249848d10ce21b427a8433073611945e78d18869f0d3c68e8c6093d7247457489ea97e314841bc8bf10a8534763158adf1366031c069810f1a420052630c8cd069f081c68e862b1a460d3c31582b9164e0b341658851021e3484571434f892618ac23683d7069e2144324832509ea2c0c3bc87171a16344c0c18c609a3b347446280d51365348e15c82cd0596031c06980d5021e1dc4690c1b513d5347e16680c701a603543b887f1148a0c644134d1d857211b41eb87f91a3713d421982cd016a24821a7c2b9059a0b2c08789eb036a0d3a68cc9e110e1345e4b685cf0c96193433384e117b52f3e1bc8bce95c70b0439a8ae305dd34563fc848d0fe10d9e327883e82b309b4282850302b202440c64365869a141213bc36506ce13d423241bd837a09da689c7f707361fb20dec2f5037a0c1209cc13902ce052213bc2f5060a09dc1064d1183ca00521a7c2b91932193c4d980c701a62ce20c0c181069d343e28283ef1a1b12bc3734d0b89ea3062608c0370076276250dc1c90ced0e4e1fd839288a3132426d84511822189c1f48009002600441b84a0f96062182222c3790e5a23a422289fc92ab05dc282439393e2171c1c98031141d081e15c862d08da22a4466887507ae1fe40c18a1b12aa13d425d85050e3a1c3c4e680df13d6081c684cd070599286e45484958572125450d88c49a0f031c0698758892b110c24a4d05863a) (ReplayFast.packedGroup 6 0x11460db8756864f0c9c44a8846864f12ec31b863b0c3216342cc884510762f6400e417789ea05da0cbc0d3165505de0cb87f102ee00040608326888b0aec16682cb018e034c1a8c1d50ea10c9e2378327112a1fda193c3290ece30ac3f642c7912a2362061c1f50186192420389170cdd0a3e44a88c2848b198c5198661099a16f43d4419789ea00040bb82f70652030447080c505621924337877b0d9e270c4f380df019e09141698abb059a048c0cb82bd0046018c30c87530b0e281a122c0cf024109061cf839c8443198c33084cd037716f4567418b858e04bc625801082ef000410387e3040e355209fc64f0486094c6448664823f0c44061c8e1018900060008874812707d44e4407783ea101a000c0011029006603b86c3051d00060008183040e353c5078329111e231400c88d309ea11bc00e8929050e12ec19481831246251c38e871f0c0e1914323876f197223a4338844906fe0f5200cc001063a006446d401d89ea2d7200cc30f06322144417864f0f4a079c2ea866301a6341c2978b5080031fe440a80cf141e081c6a78001118a0ca400c88b7111e236c46984f508de10cc31f84b90f36251c3bd87730ef205dc0c583510d9e1afc47487650e2e28a4224865b11ba029400e853d0a7629a4110401991b60c4418d88510f4a20ba000c8c5040e353c0678a0f065203e445b888f0f6a13d423784330186234c08f877b0ef21b3c38b88dd01d6000415782bb16ee0b84428801703e22cbc29185ae80030ca41038d4f08de13d408f877b0d9e1de438b88dd01d60c9c3bb86f30ee61cb435f86e50ede033c06188d30f6a223c45b80f905a2071c09f88d700020064222871a803311bc6a7882f0dd60a2412040018e5a23a42bb837900022a3c2a18545096e12bc2d388df0dce1bf450f81f30d1e1e840258019051a107c049413f865215cc29089e70aae178c4f18451051a2e2a08fc207019e11bc061832901822c0c4d788510c7a0aec168813f048a104406f811f00461ba40f681bb036e3502122cb0310a20ca44d7863d057604fc27a89c7040e033c23780c311a6353c07c89e711ae122c22286ea827f1edc0cb8975027e198a061c4f5111e22dc6a7832901861dec3bc86e50d9e1c5c392832711ba03ac12282d1055e187c5bb82e10cc6005c2568a69031614122d7c77b0d9e279c2378a731a7909166a78abd03b2079c0f5882f05120d4c0b88d2a818713d458189af0ce2214431e85dd05761e9433182d109c230840ec81eb0a5a17042d78759048a04bc5e08347018601ec03781488c0b26640f2875889170de42bb847b06521ed445b866f138e19c430286070c921914170885103e60aec22282c3105e1b9414483530bca1e843a54451839e34da1d5cc9d05a105660ec81eb0ea5023e047850a81830304246815911990ea62648bf482b30304246815910e906060fa823a82b303042468815040e056406084430916123468a8849065206044518cc511b5060610380c1091a122c0ac84431a2a2124451846d065213d43b388d70cae0c3c18c8851105e193c3b582bb08a222d430a8cb48183056410380c110de1fcc0c08d05108622fc40786590926227417b832903ea15d413388c916f608ec05a8741059a1b3c15789e684cf163452c4181818223320bfc28d02fe0d4a060c15908da081c0608835100621b43f388750926219c0aacb6b09ea12ec3c9886310d229cc58c8aad135e19c4381870d0e0e213438786bf0e420aec68589cd0a060604165815508360ea41d581c704ce30525b5c323065e213415d8b6b10ee0c7c16582cd103a079406381d50ea92dae15d864f059a0b2c18280c701a606dc3aa4b19886613d425d8a73155a2134490c377089503060ac846d040e03043ff880d0fbe0ca425d8183102a13d41d3c433128e192449080c506ef02d466e40c182b211b410380c109260ddc1d38b6b06520bdc58c4b6b863a212a58cccff1632340444d4b19830612ec18e8893114a13d42198b5d0ece251c38e87290e3e1914323876f0dca23a4338835316d611221d3c46d0fc634543fd87ed065234321bbcce9092611b41bb82f710821f8c41d84f516ba1c7438f870f0ede23a46858b030736031442382bb073a0e9a1bbcce9092611b458c8377065220cc420883b0c9e13d45ae871f11d20aec69383a7859a34bc422437799fe060c68d887f114e226c27a876711860e7446085771a8e1b7436f86e311ea1c3c3b7872d0e4a0c9c4d78377138e06042848d3b0c0a0e9c0e785429a8f060c187835306cf031414483669a370c3c06282bb1a3533fe0c18837108220ec25d84f5086614144a3871d0e521c7c32286470e1e1dbc37288e91a1619c41a9844907362dae1ba8b6a9633124c23687e30fda0ca427a876715661fda3d0c1770f4103061038d4f02b211b45078329116e223c46287f90976060c27a843316ba251c38e87290c1223d438786e512420c9c1a980c1051a34ea507c207109105660ac848d10ea0564507848d11b60c4456cc1c310a1283e0ac84df1432187c33149e58cc62c6430e864d16ea118a34dc64f0cc509de015839482b3056413b886e8cb32acc46542d98cb2112213bc0cf05a62aec16682bb057a216400a830d03ca20a20acc13b08da081c07c8d4d092609dc4f288690f2620d4436886709ea033c34d88770c7e))) (q (q (ReplayFast.packedGroup 6 0x193c55142ad828e0c941948323109221444178a790c9e1fbc33184a9184228cc2724147924611f40a382ad0ff10c861d6868682ef2aac44c8c20828f248c0bb814705f22aec42482b90aa1051e0bb8147095a0c84417830d0aad0c860ed8663100222b20a3c923031211f40a389870ef1051e491818902ee13cc394871f0dca23a41a98283028e20bc1868851135e11f43038920828f076c2e7826300d22ddc168814715ad05de0bb881483af0c8459f801882ef04ec49181890cae0bf4223871d0e521dbc372812706a60a244478177096e0c844d74177905e173c491818908fa191427a83eb0f6e19bc31e864902ee1994428837306fe3084266818b11a6075c0684645911e049c09d865719c20c8632486450c8e0c8436b86fc888f248c22386dd0ede1b4a210c88f09ea1aac284866f0842191468787008d0f108438086ff0dce1a1c3228b608da7062423e84f50a0a27c433744479246062423e82fd0f6a04ec060835305060a24143828d09e612b425b84470da6223c4178ad50b9e198c2d1861f0c9a282c54a82cc8da71aac32b850908421c0437f86d30d0e0c840a982ff016206ac03e8095111e20bc68785cf0b4623f2223c92309e612b40c482fd06a60a34143828908fa1aac3da813b1392111c27a86570daa19bc3248320888f12dc0c4847d167a1aac3bd87730d121cb40b280bf0172111c44788d3143e15dc2a146d580a2062417e87b508fa1b5418489f10cde1dec34480e7021527c6256863d0cc527262e38666855b02f415649878e4a2462491c0c10faa22c449189550f7a2a1c09149558f26251655284e112531734333492783a6077c3ae4917922e2d8a491c32306521f0c31582b9123a0bb416682cb014e06d4016875c92370b4431182bd1729245e4b88b4091bf0c3c3de48dd8c9e002c33086631466094c2e2856b002122c606087da8df70c743f945e18bc21bea023c0470219218e37986a2848b193c1224393969a0e4c4f847a18b8a090c12e4793930e198c33084cd0b7a33ba3bbc5d90cc913ce23e8c3886cb191c27983650cdd1d2e0f582d2866f0e244eb833708c1030606086e900011c6e31182ce83ef0e6c2b885210d2a32a439c81f68dd70afc06382ce8dd325c41f08967002912562908494883b193c33184cd09c233245ed40d18a5a301a060c0c10002107406846c3887a303a068c8750182000406880d50c0b262c16989250b5f25c40ef875e81a3030400085af01aa0b4c16681db0c4a0aec06888f28b5f16bc09d80010182110c18780d51a3e0b4c0ef884e8b5f03042218d15018224b42c3c61f182510762468a3c8183000420e80c10002161c18e80010182161c6ab897107c2259c3a8458792e20f844b3875e834b02d416940c18182069400040c18b0e11b40604587800228f42c340c1818200042c3849310ce10cc2cd8ab304ce18d443988710b4f15c465740c188de03041948587000225c44b383e10b4e048c3a845a79826162630c88ee8b0f0a3c00045578d362142245c4f912a906964b889670ee22ba40d2441d92e2259c1f08754874f1924670428f92e2341c16982cd057e33f2093c40f081a19c2060c001040e20d44208a0f018226dc4198a3d08da048e27a83a681ef049c07b812281830aec4b882cd18ea031c3ab40018182000406a886f051e216420e830d105110764cc82d3124a3442060c00110de030446789b50622216415d82cd0596031c0698d228183000445f841d101e030413388c90aae122c41445578aae07346568c2b1139155e44a88ca8a931fcc29ecb5f15763444169441d8002233208fc149029601ac128856b09c5030e3bc8777003b1c5c379832680030004061801d0182047c06a8461083a18dc31d86190b32148e19a82ce883b1e545e285490c750c9e23a85750736162208fc6170186030431b40c390ea007600e841d102e030c18e87de8187007420e8326803b1074103801d05ee212c08f82071ab1007620e801d0002030c291853b81aa262a291c7fb061e0354283ccdd0189047e18e87e28187030400e841d040e3564194811f01850b1e18880c481870b1c27a80c2891725144b6441d803a0004060828f018a348420e830f01aa2664169892503ca1d4220ec30f061a1f82147c0d519b90556182848b06150326162891a803b007446d8d571a39007640a8a0f0652000406082071a9e13d469087f903060c3c428801d1a6234843fc818309ea1ed444788b7040e353c194864f003a1b7437188f50e4a198c3b784ad116a26bc33889c70a0e168c32382e305c203b40f985e507aa1d2c20e867e803b193c3fc8d4f06320d4c41782830cc6173c45a864b01aa2ea415d82430c0a0794182825f019228fc03e83468003000400e8803040e20d4060828f10da18ec2cc8867196e0552147c001003a03043f38c130c3218da00ec001040e00743ff828f09ea20341948c53074f12ec0c183a6851f00743ef828f064f355c40b428f803a1f7c00e80c100020a3c44a8812851f007410387ff00020304406828f0c2634fa147c3290aa618cc2cc880708f622c20bbc9470a0a181c493401d800203040bb8327051e340c18e82c709ea0ca417b8cb900390a3e27a82f70652148c6a386dd19720a3a291c46f1a35007638e801c864f05dc0008207064e2102245c167026d0c9e10380c1064d) (ReplayFast.packedGroup 6 0xc3c18c813b0886236c0e38851102a20bc32786630b9e2eec0ee826304ba0374201806d047e02a403d83470fdd03860e382f915be2122058c34b0886011c091855709e60c04060854911b6062423e81c705a602d40708127095a12dc10e80b10352050c13481c7111a0a0c126898d105d0876023855709e60c041a580c10a92071c16980b5024e12dc23e80e103120874134c6dd0dc21b8c3b786a10e4a30bc210421d816a049c25d888d049a0c82093c47d01c206243da821d088e09a4086888d0d3a1a7c350824d0ede23a4390812706ca2894227850b0a0a0d8c1f68687105e0d3c1bc88d702b6234a180c30109e713cc35b866f018a0c3c02381c705960b4c15f80b513d2334220ec41d0ff51ade27980c5008e071c1a580c105960b4c15e8b4111bd19be58f804689e713cc02345578aae011a304c7250d55155e19284f310a1152617e87da89e70aec2d443eb952a1fe2190c82f0a921fe210ec47d01c20874134888c86030d2c45841238aae0d2c0608406808f0d2c22180190cde03043ee81230d6e011c15d82b91066182442540478696110c00c866f0246011c062830f0ff612bc18040478696110c00c866f008e205c5de8831197e0c643fd40478696110c00c81230cde011c062830f0ff60c8441883eb095f0b2c59182cc87d72aec15e8b2d0ebd0d0616582cd157600b40ea8654808f0d2c2218019024619bc06087dd0d6e1b4c23e81891176224c3dc82bb07d612ec25784b70ff61b4455d82cb059a00b405a875f01c20d044188289111a051c02380df109618ac39a43eb8696110c00c8123057619bc06087dd0d6e1b4c23e84f30e3a1c7c3b788e9059a02d41f544f38696110c00c866f018213cc3ee46d386460c94194886110960aec31582ef05da037c36887fb017a12ec5028ba509e51b4615d8b2505951ade3ee82fd0206205a322c31b063a262c3228ba28cdf0d2c221866f0aaf155c25c871f11d2262c05a88fe8c1313d456d869304cb24544e3404788fa1b7437082650d42011a2f0c2610f4a240c06b80cb06e1011e05f804684cb1dbc47a8b5304ca182415a82b30cda19dc2f0466f803203043ee8407863a1ef418d8ba31316101c3e043c58ad60f122abc4f5180115261308a94883b035c3af440784c22d02091c01900ff01fc18d88da80ff31843fc807f11b620bc1308a95131501fe5d188da803303044918019024601fc20e8407194a0bf431588ef101d101e20383191052162460e441d86460ca41928843027f031415c864f0fde04fc1824407901e101c421854910520a240bd80bd0839152605e817b02761074141896d0b9e193c326864b0cce122e272827b94f6100c53b827b11f9107654380e9028d101e09d8319057218ac41482cb148a26cc01680dd014e2474178827d1566083203fc01900fe101c1868858880f10743f943ad8d6a1adc47a8a0105590e9e4ec8aeb0211051e4f6835280ff01fc41441238032233203fca450a910066491847d0182051c00c82f905fa0c244d98adf005a01fc09d80dd014e2474191812280ff0be417e830913662b7c016862b11de1f7c0eb80cb0c9a192c3a3807f06ef24a4009430996de1ffa00cc14712460064184832306520c94062831906ed04fe4d980a9027d0dde15d864f060a1fbc66e80a9027e33ac5c1430986320c22047c08f04d10c261848321861a0312094c1290c9a192c66f848a8613337405a89e919ba02d4327847d025218ac47781d701c202d4327824b031211f40eb828906a61b8413486a1095a041c33280df0576193c3158adf05e20bac01681b503da2ce42e085d302660042134c6e30e4a062423e8447064109960938b53055a182463441d79a7e1f7a094cccd0fc500660a380c100320c8c1948325018a193c15d87ef060a04a409d8cdd015204fc06e8af1103104a615d864f060a1fbc09480a9027e206453e8b82827f18ac56f82eb005a06dc59c4129857626cc09f82d08033051c491847d06ee12ec00c83ad0dfe02d407083a7143a3202070c18915a60a3401bc6a117f90066491814706ee12bc25b84bb095a062423e86570dae0eb432487010aae08444b886d30df226dc1588b31006e039407080190dba23d4368876f080e049c336866f04d60d3c184812904d100660c4803706a6075c3bd87790d9e1c9420386ab04ca00620ebc12703ad155e06086d5156e155c3b9c64d0c962b3c33347019246051c1bb84bb075a1bfe4d986d5958a1b5237cc7e90196035c1b046458df225c45de864505951be63ef87fd04c2032c373c0d70e8d1b5e491814706ee02d425686630c3e0b321d6c4ad0759023e37086e30d421c94047810c8dab1b5410f43a78fbe1ff44b685cf0cce193432584e10f110dde1bb80c5031211f41d346d58c9a192c567848a8da713e44b88adf177619160168b848aaf2b7c4d982b90c56155c00780868aaf00b44b681ec89f325c416982cd03be076c15f873c89171f8c6448666888f13e424589470e3e23a4512437786ee11f4279871d0e3e1dbc47483eb944a26ba190c47d0a162cf436e86df0dc21dbc47486a1064100de01b803500721132190c47d1676049c086844f07da0d8c190421f92da206207ec1f3043e03f4173413f903204fc3f142ad975a2d4a0a3c2ad028e0c9419483231092214415c864f06321be43fc43ad8cc6)) (q (ReplayFast.packedGroup 6 0x49a13ac3dd04e90b6e219840b081e103456e4147828e0c6c18e82d90fbd051e55982db01f200640a382ed891e0e8452d414785b6051c1ea80190b1a0c6c188831d018a07140ee8c1b0fda208c0f385e116fe33920eec78d0fc6178440c414785b60bfc0ee8146856b079451c4147828e234444f82ad983621120a3c065063a18fc00c844315060c6c18880c5057607142908147112e20ec43c879d03ea03a4219847305ce1b1c36586cd0d9e280434a86f30e2e0b0c15982b5012628d41bf82ac838b0aec3fb81c5105907761948833198e211c41d8a83063611fc028881910760de4290831d073609841d882ed03ba1bba17fc2ff05b5051e23f805106f210cc1cd83b10dde23a4396814685ff0c741f6862b0c6e11b4588856f0c7e0d0417f43ed868e0c6c415434f869e1b821a0c34b0c560bac15c83ed0636208c1a0826113662aec5c043ed886618ac31b846d06960bac588856f057218fc032805106f20c6c2018341105a0e6c5e783b107da2762201c2b90c5603e44d98adf016a2bec0da8ae317210bfe21987f70fda1fd468982ff00a20de41d883ed81be0a3437642ff88661fdc3f68d13179e11a216dc2db00320f142c6831b06220c743e080c50f7a1e945c68b4085b70b6c45485810c5200644fc8bdf073e0c7418d87bd0f820c4406282bb04c22d045ca8a390c3607943ae82ff0f210b6e00c8a2707da006418d8311063a031415d806b1506100c60982da88070aec3ec87c30f9a1f043de852103ea0de41308b4105a2071c30843ed8c5600644fc840687ab18ac4f043c58922145a1b2c1750cf50d8e3fd80cb08390d3e35086b915f901ae15d87f5105609843468a3903ca01ac3a6434795be26cc0f281d518f90c0615d864485b711143f0406b801601aa0e2c1c5193e2dc451c81e50ea601ae09782ff05b6052c035806712ea194c0c542ff898e135c0c5c18b0ca20042176c7e316fe2e0c51c42d99576023c16582d3057a1b9a16bc2bb16c907460da87508247264c1cb40ff8c02180c2de85ec80cb03fc09180498286006200fc06503a2012400f8b08858f16744e78c5901150ab633e85df09f61bf2091c0ff11b6048c07f82f910920ae417e88150636307441740ff824603e4081801902460bf417c83090c5618dc247846d05721c2c40384330c562acc4f0881310220e6c07f89ff03de1c0c5aa82f084d330dc0304213957624da0a1cad709aa13140778c3117f1048e0a1812304260a3c1a58d508427006410981430246124444a412382460ab2109c21304d20a3c134821319660062134c1230427050c1a582ad1aa200641098a2710760bdc403421385b20064219847104d2184c109863f0c920b1c062899112c215bc65786610a8e0bb2109c2690c3211c400c84910a2e0bb41bc8cad038e0b3c05a81270e9e084c16b87fe85db211417b881085b3211c17b8812858f205c17b884a855b2a143e1428d8e6e14843408a21121509a64fc801884a307940ea8758847b238468e41ab92ce32720a1c1ab02860f5c3fc82b9047a093618c882e847b2914684421d8b3a256a0eec72d1a9506ae0d5814283a710cc23883de835700640d4c62b13f1050e0a187da834b022c1408600829f071c0d2414785b225720a1c103028622a43ec4143803218ac31b848f0f9a1efc15c85530286278406f87d7123a0bc413e81ef041a049c0da8c348287289c31b89e10f9a11b43eb839b179e2762093c57116f5048e08187da81eb33f440a40e18a4215cc57f408f811e076c0e981df0e79023e3fe81e503aa1d1a00cc047011e203c1a5844301c2233c00c81c701ea233208fc3190fe503d62c482ca81c3011c047880f190a1bea047c047119a011c04780e1039a232418d8267119d038604781c712c2011c07088cf1052031468b830f0fe50386023808f038e1bec09d80e116be28e416340e1808e20a413082c6811f0d2c22180470032233c163834b008e110c00c88cf0636023a058c1d91375023e1a58443008e0aec06087d5011e006446786fb02761eb4414826116be26cc168884303ca0054097811f02e203a407a80fd095a02c407040fd825e053c16d80b300d61874220818a81eb0d2c0608443150d038617e8147020e0384276869c8163110c02387ad0696006406088cf0df620a409d826116be0aec16881e5002a04bc08f8171150e0d2c06080470faa02fc17e808f0886006446786fb1052098415d813b16be0b440f2801501461e9446489b3108618fc44187ab01ea02c41a986dd0dbe1b8447a876f0eca1ae4529866d0cb603f44f185b30b6e17941ea87450e86128433b8bad0a4a1a62058c82904c2005409780a310860bfc467834b01821f5417e88830f561eb44558283050e0a3409187650cb616cc0588153068e01f413c81ab078a052a058c7ab11561a3c05886c10479048e36380e1055a039434740f58696030402384430032233c37d8261057604ec5af82d103ca005409789b31a660c0c128814902be03d2070c6c70d3e202c17340b191061eac455868f14d222041568bad0a4a1a44365408f808e0c9442c82bb0652210c19188cd15be18ac48e89b305da00b405381b50029011e02381c705a6023c27980b1102a1fe44b88a94811f02d4180818909e6011c2ab80e108fa12ec0918283011e0d4a091c34b0182011c09184f30162) (ReplayFast.packedGroup 6 0x2b7c50c8925126e036c0e844a1906e101c4414487890a22520bac43f03ca0dba064c40f17fe22aa051c1750002028c00c889b118e203418d88270192210445f8051118e18fc17e840688ab0b4c16582bd1695101e19480e9096d061660d889a8193032446340a3814605d600c8211118e128447740a38146071c00080191136231c4068407108213444208329101a0bf4028834108da03a460d88c30b02115434e8109016a246a051c0010032229c43f889b118e2304406834100a215dc17e840710820ca418d882709a211b424381e503aa03a460d87711186028c31485811726115428f869d0d6a1cac08582250a8605d40c2837d14d1134644a8c1b1185121e19482fd00a20d0423680e91836230c314858108aa1a7435a8109044a02d40f7871b0ad1115607488f50a1634e4173440780320c6c41380c997420322201c0a713650d16018836a85ef18ac498423d89a2256431b86170c2615b2103c5210d5a279a0c5c5cd1549017607e84dd0996062a000c23d0696017400088c501aa03042438207068a236a103c05d047a000429d88c48003017400081c1927a23ea0a3c3c517ca289c30c86170a45000611e805d00020d2c0608147196620320a3c34b1082030417b8147118e27e4309862911860f144608403107d051e1a580c1092218dc30c8c1301930c743f8405d800208f43e987db00ba1efc48b87bd01920c3c3e240c992c23374066892680bb06a420387dd0f860bdc02e86370c76184c2c687d7080625b43e0405d890a1f54194846d09121f3427a8766800308f41a580c9028e0004462881500ba121c1034001847a051c064834b0382123402e800083830d2c4068cb30181051e06487db18121efa064c23d028e03240e088c511b603541a580c1090e0d1626886c3110a30c432f41c1819208441a58000819308f40a387d30fb61f7406481a995661f620c1c0db019a1d72064cc250faa18ac3e4877d05720d2c4d4863512aa1f344f086370ade1ef43eb846d030613d41cd8bff19260a742ef85e30dda1c7402783ef02a60b3415c80db019a115457d875d038209f40648344800306a4000421d8c5608722c4c0d303d60b3a2abc03b0072156211ec019047a236c00c8048847b08f45d145498622236a292c5b70a7d08f600c87db003208f2080c62d0201145607a82d28a1723d43b78baf13f50c9655d8550827f0d2c1918325027d1146191832910661fbc15d864f12c23374182802d01521142017c2d1005e260200fc0bb003d13ce2b88bf089db11bc68543ef8d560fba25bc47717d1007e1be801e895f11d4539408985f202221b4c369143d08e62b8851483c7078c11c4245925e0912049c57301250c265bc830887ff067c5db43a989a20ea21f6c62d19750f5e29c86a88743171c6614351857a33b21a0c805074109de1ff827685870ae4335421d8c5a235a0a3c2b9063a0c6c20389b307ae259c16580d306a21f8200cc147043a0064134c959120d015e2ca81e100c209a438d8056843b051c0328019088612bc161834111a232cc60487d7108a0e8c074821d113e2c2c38c86cf1386031432783ec86832f1c0a3421d8b360872161c019095e051c03282c3068230246598a3d11de2f1c23686130fb2211c4cb80e90fee05ec05e8beb13fd0d065e3895911410b0e00c84af028e01941618341096d08762478429043a2f7c1e186131326315225bc473181228f4477848f0c2620ec4cb80e90fda05ec05e81070d3e23a464088fe868315c423f814711de10cc65742c3803212bc0a38cb306820b0c48b88f2895f051c25b84af11a912de25b8019028e32cc3ee84730b3618d45e38b11144e186446c884b114a2c2c5768711038e23a469782ce851b10cc4ff828d0e0512de0a384af8b36084431a84a18c321912146c39b0e1e293c146442192f6257217fc47113fd051e0a3826708420bfc00c87bf092218dc4b3861918260b2c3ef8319011d11a607c82ec883b192c20e44478a420ac44f38b1b0d8d0bfe00c8a27028e099c17f44458ba62a8217fc42105fd110600880091651108600c814701f2110c1d680c5061e0c3414384d90ee6265a20ec64d159d0eb632782bb044e25b43318661146613142de80110012004c0f680dd05a10a1e4798365075a198c1438660875b192c32682f286cb13542ec866685ff00640a3844306ca124417f858d0b8e18cc4738bfa85ff051c00c8491112a0bfc4fc86190c26304c3fb83191ab50bfe00c865700ca0eb417f889f13f2184c58684038512243c54842ff83ea006417f89f90c260fb63308663146616f42628ce685ff12444fc861905fd0eb60d4883b108a27e42ba843308e232ba1b2c019028e25543de82c306321f021a0c64f0cc2198c51985bd098a33ba161c5cf12da199c26a8aa4850f171426282f2844f136434d41478032051c21983410fba22ec44987b9102e019422182ed114a11fc028839f07da212c1948c1b01d223643148581048223542bb8379172202e405f8227089a042c0f786890ad2147c31182c2844f05d40c28a69044e0a1c1d68a1b06c90eb6534868f075a08921f6cb1107da163446a43ed86f215dc028847f0c5622a458882b911b229443fd84af073620c41d88289160a1bda1a0c019028e205c2488637078a06a430c8629144e235442588d9114a07d417fccad11ca))))) (q (q (q (ReplayFast.packedGroup 6 0x47e20889fb04ca3032035c2b900d5032617c806b05722122057c001006e04fc07c849d00ae047c2218657015e214418787f9104a036455340af806e205409f88cd00ae00040c488a3023e03e424e88d30aee014417e8657015e0324417876b0b9e22d429884f511a6228c40a857700a211e43db88d70b42306c1cd8bff109213442ee84190bfa29e41a1829281930a240e688ec815f0aec02b864f006e20540008189114611e427a805105fa1edc07c832306520cb419587ef109202bc064862d18460bd467d81ef05a61b0c0e38c31044a199435e84ad15dd032602b864f006e2054000818909ea110c451805108f21ed4447865711ae06f41cd8bff0c2e032426885df0e42107c1f787f9104a30b209fc057006e050a08fc03700ae012602488c4806f000402b8037027e071407c8a3d0206302447786190c26307411e8851023e2b1418789b6823f20a4642811e847b337410fc4590cc50716134823c827f04fc01b800101f2125c51e413f806e015c00c813f10a223bc3098997043d04fe32782bb12c233743318a330cc22ba426280a9002204a62d6830a806f015c133813f00ae000401b885105d604a440381c5113a2e7c187883b08261fb20e2c2f7061e1fb2094c2eb0c920a1c1628129101e062427a8947095a2ae418687fc8253192417e8051038a04ec26f80d9125a332c33389b30c9a1734094840717b5071602882c50c920d3c18781c4869f2bd43158b110ade0d3c14483a1061e1f821d0c62b0c6e2ae422c89b2869f0bf41a78352850f0bac17b8037050d0d1e3f18c1b0fed0a1e187828685ef12144cb861d12650bae07c82f705d6125c1a3438d803222fa1a3c649112a006440688bf11860bf402884f516062b1425b80c31082037c0f78c2885ef006444d42eb8032087c4cb84d9048b192c32686670b9a1ea210fc30f0fe100de17b84430c9e03e41a582bb17a60b141758309043e091451986610cc62bd42de84c9002200243c48013159e1c9c02880e9051200da10fc1290632087a175c62b15be26cc1758afb036a33ea17bc0f906960bdc00c880d1082226c60d88c3068e125c44a434781f20eb217bc2bb0c9e18ac56f89b305d62bec01681b5167223740f6413f827e015a160c63b08ae18542a5423d890a08f209fc13f08a10a7615d869683fb036c066875882cb1944432406b924a154202bc06b10a2015c2a4406b80ae236c18d82bb063a0c841664057800201ac0b282f7053a2294467848101f20d2c0fe884b192e0ca4074841100ae07bc17341fd8032231c3dd80f90c5607f4258429d82ca205c00082fd02ca0bdc467806b053a21445628b2710950a7600c88c7119e0e7c452805105fa12040c4829d11b218a42bd852b0ad207bc160884b065203a422642c18a5615ec314894b05820d1c4cd84f707410d1e1c6845316ce189a14ec4f5114a01442408189073615d460d884b05fa0b5c14e88310d3a1ad41448b9c85ef01ac13481650032231c00082f710960d1c40b42f782ca0064463848505ee01aa0b2c06b02ca142c5d1426189ea09844d7450b83c22582258c595134207845be845b01b603341b8854e83bb17242a541d181b6033400a41658a1601ac00081d117460bdc4a582c501f20594613853b03120c2431f84f5135e251c3bd8779097a0c6c3678717181a16340ee4165858a0594194832d06561ffc41d88370f16210c4238051031212c227bc65312210b1623c84771139074628584f700d600045d1839f03a20b1423680f90a46174c61342c58c5215ec295856317262e542a6854f0c420b1428f45d383a2148c184863f0a7613d44d7877b0ef20c6c18e86cf0e2e0714606881905760364508453b913a210c60d88ca8a4711b40b2839f06520cb419587ff107620dc3c58843057601440c484b1108e18a42bd852b0ac62e4c57086210a9e147e2d586270ca62dd2258c4f5073615d425884d117fe106c20f8c4483a30b040e8450b89ee121428b806a8a13306c411430986960be418444f780d62e8c00c82d7190d128600c880c8603174430141658c7e2cdc455877903121822064c48100a21a843788165126a0ec2051ccbd106101ae03580a30602205c302897101910c0603588a5000211e405182fd00a20c04425832901d20d1c4678407082213da1a3c8a51836121c46c4037806e042a180c06b0146000407c862b05720b34165892501b6330457d40c9924a036c3af406b819201ac1808ba280d7227c31f800105fa0144188831b063a2144415806b068e2324203884481930c4442880c90601098620889151819032618888510146000428580c882eb22e463c40c9873e0bf418e831b0c7e03e40ba81c500ba13d4064847710760ca40748217880e1044044821705cd032615d869701b20bf431f80f90696014406484071032211c13081e50c5216044e8875719ae03f202ec2bb0d2e03641a589b504c2079402e8014819318fc17e8051094215dc60d80c90f16142442141c585fa1f8c3f687f300a2101a0bac31d0636121428f81751836121c0e2417585761e7c41187ed04c21a5c0ba89328a3f0aec50c87e28a170c4442882c10002028c0e8c0f903a11426028847709ea062417e863f0ae60e6c5ff85df0bc6134420d841f096230ec49c80e7096d12c627884b10e251346284872307650746315831d1316) (q (ReplayFast.packedGroup 6 0x199c30e864d0c96118c41080090729007e27a80e908f215dc028817d17a2042c145869d0d4623d43878683181a119c11283330c1610ec00f8a6882ab14841bc857710d6269a060c155018224ec477415582aa2acc433880310e6051c3e38c1b106a03044d942878aea08ec520822482ab16640aa42698b1e29620aac0c117aa0b32060c0c110ce16640aa863a8133026403e842b18b9085e390814282ab030443384930f8e16645888835091221b4247886f08da02d46368433145223fc43b84ad061103061d28217018205540a38496830f2c1c17f40c1830e085c31b862b01820cb43e34155830e055424687c715be0cb20c3c18710e21634134863b065221c2134c2170182085c0c38871074a16345cd4187842e09a40c382691812200c62187c70c56085c43780b516220ae406c858115f61f9c43981ef0d4e218c11d4269842e21bc05a8835028e1f1c240828701d221b406c87e717ba1a74387826910062f1c29b887284d3051c3e3883518362acc4394217828e0bb4436826910e202d4143862b1152302456f82b9042d0bb624282ec84d309a443684850a2d09a61348443068216341d28803028e2c443e38835073a0c92143c1470f8e0cb441a847f06f210cc07482ff17221c0c028870f10062c2c5e38872830f051c1494177850e02aa09fc1b5027d02fe25c863f09ea10cc02e80e9174e1a4c1998331030e1c64388868f0d9e23a45b980bf02ed0cb65b78b7910050cae41a8ac5173e2dbc401432982aa036c066845b127e1d52192cc1b10e50bb651e82ec828f0c9443680d5091a051c0604025804a03da192c0c1078a030424886370c3221c419281c7059e02d431588350c5221cc6598a271006219c0fa8126864b18a44398491195a289c433431d8c8216cc32d431b8856180218cc4f508d50c4606c8150861f132467c423184fa08c20dec2b90c5606f457d40ab817a2f7203fc0a9015601fa0aac02d019a1d540ea82c9036e207406680d902aa0c3c1848876861f0c7c3f341558fce1e54187884d0ad60554327831f10ed0c3e18987e685db200c3e3848717ca18ac176887310fa20d2186c3db07ce176a184c6670cc619345644301819a28e217cc1eb03b20dba17bc9d703b207ac1b6418d869a063217ac4c90f110bae63386ec83bb2dd40ee42c599922d0a151c0d717090a7613e820e85272c4455a894c851312ac27e42878d3e23a4132c0bd18a1098621589f2849b20543fc82b9064908f62778bbe841b16f4566405b80b60f1a0dec1bd0419084e04782ca838b135452441b1884e0a8c180418b85fe2f340e941778b4a2eb40bb8694831310cc5f0417f8bae20ba0bdc0d71a8905de0d882e482532cdc31f88ba81fb193400840d18ca204a2023c04706d2150c5f3853e80ff1944625406597da1532024c64b19cd011e25a8434806f062c3334001803200dc424832900020be407e805d119900de024807f003200dc0328389008e20bc2ea81e701a222d44de4047803201fc02480650632011a08fc1b515f5019603f801900ca1fe408f8177105d047e00c80650ff201fc024892f1a85019600c88d301fa0064466800102f604ec03f8049006e0ae418c882f17762054032811f095a136c26488b5115a05fc187885082ff20bc15c88cd0a62090c46b81550a4215cc066843f08c20b441b981c70286328c38f411f823e198a032c01900fe20bc032800102f6012432b88b70f6a223c23684f5061e21443b584ad116a11640a185a30a620714168871d0e521c7c46b8947038e1c3c3b786e50d7e1cb429085730c0e191c338817f16da15042a1846707e62c5a0a1c4771231047e30e8383115903f600c814300fd012603f8019009102be15d892504a20b2a03fc01900fd01760748477023d015e66483a90cc5006601b8019015e006401b848900ba08444b889250c72186416581df011e0c6c3af401981fa006401b800101f201740828841065203a402b838d150e047e27a811e827f18ac15c821281fb00dc638805c81131224615405d8112017401b80af9352184c3318661099216f43e88319159d0226000805d09420bf4057838d01fa006442084f506522b141b3808881fb03e43158adf057226cc57d81bd036a22a410640af800211a401b405d806e04fc2448895006e04fc2448057129a0004057805d119e205c46c884b08ee07d419480e908220b9a02ec00101f218fc188831b063a214407e832901d2017423b826080bb01743f940fd857603e41a5884310321f8c0c4847709ea036414e835103ca1d5c07e84ad18f621ea10bcafb037a2b9a09fc00101f204fc31f823d061200644068841065203a402b8a87071a13d410b423d827e18fc01b800101f218ac56f82b9136600b457d81b5037a083435d8a8700322d2c3b88c63014e2c820dec62b05722bec042827d15f2247209fc019118d02be4a6830880af289c01b40478886195c11e4037837a2144057803700ae195c09f88cd008e0c3c462823d8ff2209406c89e4837b02bc01b88a3000211e402b86570c9e06f409f88cd008e062427a88c50cc612b445a88250a0a1ca437281c506a60c64141882f03ce1e820e2c3230652212453c824c837b00dc032c00105f20bf40328849102a032603588c4815f02bc01b88a3000211e409f88cd008e231427a8001019201ac424832901d2) (ReplayFast.packedGroup 6 0x184c4b641c5801a002c0018166834b1e3400182c31931059e000875482b318ac3db4141850217b209ec35f06b20a7c45e41378232066c3b088bd065904661ac835f055622f204bc59d054e0d5c1af809713460a7411b409782c2025c1e081a4821f0a9c2cd863b19aa0d5c0878161117a022c13e82811a3218041e08328821f01f403d809718ca3462072c0551919029e246863a801f003c162406380fa02140d3401f81ca05cc083400f814e211c03180f9001e0bec409810311ad003e00788d1003e230c1178063014e211c1aa800f11a2043c4f088d6821f003c11788d10c3204f45b288d9063e20b200fcb45124a0564087400f814e211c03188d7003e03a44658119105a003c3d98a2711422a5c09b88c3049e2f944098a830c3204f417d81cd00a20b3446c80b50b722a24114885d0506298445e413780c6235c00f88cb144e2a5c4508119105a029c4238379026e23642dc81410c320b2c16681c7016a0bfc38488eb0a8a15bc1228a8282830de421980e90c6a23bc2b7881305f60734028822917220a0c05e8c490fed04de03188d7003e232c5138a971142029c42380e90cae04dc3fb80bd05fe1c34344813d11de204c17d8bf6827b184c0e286630cc213140a0401f8232235c29c806301f2029c423813d11b2007c30c861305960b343318661146600b42de8b47099a13243fb88c301ba0d4c08188f0803f04f446c8119105a235c03186350c6e23bc2cc8813039a029c42382fb114213fc29c80f91166222c24b801f0fee036414541418b7a2d1a09ec119105a018c0078323014e211c18f87f7157604f440982fb00b9046608c88c30612050446c800f00c61ecc1a78a2b117a0c5c42e414180c604644618309069e0d940a086630cc213142e28b46828319343258b4681a30aec66e8961067605040688338826f236400780a7033a089c26c835f0cc6199c139864d0c960d245a38167080a053208cc925064a2914087c10f05a5018e3d9800f0fb20d0c416806312f20664089826f0fed018e4b3834d11ae300c3d9800f068620b41af897d05560cec0b5885d024a018c09b811c80c7018c08c8a42869b25c41f08752801f003c46183590f660d341a887d906ae25cc4a48195069e1fda1a1c967148a0c941a1430986121fda1aac35311950d363d98355069a232a1aac81306a21f6400788c3014e211c17d83590f660d5c14c87610fee0d4e27f8ae50e0a02aa1a8c3590f6633dc196c29906ad003e1ac80a7108e1ecc492824f1026003c16982cd02b20c9431282bd105a0d14230835506a20d4c17d832c86a722840b8884706ce1af4352835306590d9e468881311120144196c32d0fb10d56141835686a7204c450805105f611b44af43518912235a196c48d11ad003e492800f01b603643a987f7057a2914165882d036e0c14137c31310b9093e49289710ea6077c48f422f91a21fdc1968abb02b104f64ca89710ea5003e1ac80a7108e003c42e82b10c3e0b34165861306ae04f4197824f0fb208bc3fb8a19033a230c56d88ca845f04ec1ab800f10ba08bc46c824f0c9619345a380a7108e184c30f82cb059a04f43d9834d0fb2029c423832f0562232c137892515b6230a137c02d01ba136c494424f8c26187c16681170c6e235a117c61f05960b3412787d912ce033c192822f0fed093e05388470c26187c16582cd027a1ecc4be80a7108e06440ca87f7119605dc4618925064a08be189882c827b04f4409822f0c6a235a09ec2fb11ae1f6408b8636826f033c18987f6801f187c16682cb0ca204dc00780a906060d5c127826f048d04de329861f05960b3401687b30ea606dc1818137027a04ac4be8354826f324409b433f86be0d6419f8972869f232c572817d0976085e3838216869b0d5c1ac82991209043e06d8752814f235c1a682b905960b34016862b0c6a18dc087834f0276037405382f1045a27aa1a7c62b0c6e043c15c82cd05961fdc5b88abb010d0d3615c82cb059a00b4315892501aa021c3a9410f8c560ae416582cd12ce00b4087875312e227aa1a1c2d301a61d4a196c2d305960af45b8432583ca07543a94309957629145b88b2b0ea50916122863a858b000443942459322238a111c0c110e9072e56b82c50c9622d2089c35f06ae067c45e40e1861207044068c0311360384460892b0b1a278458888c31322185442088bf04ea07d427a80650186171c3cd88c681c3300c44d880d1566230c0e580e10c6e27e445f84f50446231c3cd80c303ea0d7c420811702262eaa111cc0311362acc461835706be09140c9819f022e0d0c4ab89b305a60a0442081c70bfe07d42d8832c81c32acc4618c031136184c315884103021ce439d872d0eea0d7c0d088bf0f36231c4b68661104e16c407041cb85560a644ab819302a60204150882705062034601889b13820d6442088bd02d6215c0e5812598ae04920e5c64903ea14840e685770f4e21fc453846d092222fc00e84f507360604174832503961d0439f80eb0bc61afc37a8223009e19e2122c2450cc50d0e1fb842e804b326c230800500490d0669285b90e61007627a86cb003a1b32196c23b11ee2f5a184c9ab054e166c6598c7306110ca61fc8cab0c020d74537842e864b2ccc339430986ae0d7c67b828119550bb61f48013001200441b5836f08b90a2e26f8225925a))) (q (q (ReplayFast.packedGroup 6 0x1442ba83b30dda1c3c39b84650c160ede205840f0aa90d060008222856b18ac195429387760edc230420181b60ad2088c405040204444bb415d82be05744c44015802a2332138c271153d074615c897707fe10140418a31023906d62908c9517ad043e29781c480c70de43a7401580c61f5400a82cb05a6034c228401580c61f544b3844d021e114400a8c13148a31aa087c0630faa113406981e5059a20a415d8315018901fe21984950301018e03188c9168a11344f0858d0c2a186448182cd18ee20a2031c00110de03e40878829148a074403f896105960b4c228802717320a84031896480ff06d4000886f0cb2043c41481e508a20b3452280150152074407c8b990542018c1ab8161007e027c149834900fe050453385ff17b6094c329830a83a3291409d853c821f06d445f800110de043c32c844d0c7e0d0426081d10fe50fce17d807683a3113418a81d086830d0422641d1826e2142087c80f07460004437880f03a234a408741d1836a00040e8859f10de2c4408741d181f2125a0dac1b508d2203a0dac4f70cb2122407c83f30c560ae449282cd059624dc0da81d088d325c4234448b86aa18d2114c2d3038e08a222dc45b059d114615e82bf00290bde17b80cd066d1136226800110dd11364668659119a233c25a849d11921ba44078451095a12c4226863711f611b424988bf091622742198829039a13ca226c4b5093a232429088cd119e1ba440785730c32184c49e82cd0cc222fc05a85b1145a113225ac8cd0faa12d427bc94d0c6e0d5427b8a3d101d13de4668c2b07e512d646688cf04ce23343ea84b509ee147c40788bf1192166422884ad09621fcc05e88ff0e061cdc38788f5119a2c4431a884306aa03a417d8693012619a436c451f8746167c588809689ef12d424b44b782de0d6225ac451119e0ea625583a888a31144467408785960b3401688f1010e07b2258c8cf08a2233c27084cd17b612ae3258cc8867b0cf4250c19300f1122e63f85cf054219841e6864d091512764b38b45002a322c3a5448785721622234c925002a323c48f445d8bd200fa0bcc10d021205e4511445380b60c1a19ec36f06ae0cf420244518cce198c326864b0b9a2f6a226cc03113910d61cd89d919422572213c70f0e6e2da204ec35904e2057c04e803e867f04f40898193049d000e001833e827b000c09e4137800604da08cc0030231025e0018096821f000c08742f980060be21a2c0030689044e0018112858f000c1634175800605d219bc003066d101e0018796880b000c67b42a580060a921fbc00312e50f96001865487c7000c52e43d98006273a1b8c00317890dbe00189c086d7000c4d2429180061f2a137c0031071093e0018290845f000c1b541c580060dc20b3c00307c5056600183e48273000c1b7408b80060f62041c003131d0206001897880f3000c4be405b800622f201fc003011500f6138820a801f20d4006cb5b0fc5002e2ce842b00b5000e0b38003001a002c00787b7007a0224393403d801a002c001800f0f6e00f40e0875c807b003400580030f6e1d1c0ac803398360fa2007c1c5001a000c0058079010602044ab80330eba00fc393874702721d34007800d0006002c01e8015045e1d4425d87b70b1a0e6c3db800d0006002c01e801508f618d430c82cd09ea02d45f74139801a000c0058079010602044ab803f0e4e1edc006800b000610cc1bc803d002a11ec0ac822f0ea212ec22487030e6e01060c083e8807f1edc249804080670034001800b007e1c9c0ac8079010602044ab874705f600f400a87b70f321e8c01981390b2618d43098bb1017e1d443af86610cc617041274139801a000c005803f0e4e01e4041808112ae05643a382fb007a00543db87990f4600cc09c86350c32184c05f875f12da07b416541398b321eda020cc2b0f6d00fe006800b000603e43a3803d0f6e05641d28c1b092e0e8201ec7b702b2020c0408079001a000c005803d08da1214247849112ae1c9c3ae80e9000210cc3aa81670e8e09bc02882fb0e9a0de45c880b5017a1d44169819d03da0b3462483590576095409c403d82ce0034001800b038a1edc5138727007e00f44c1875d0e8e056460d83a0801f1ec4020800e8283154c0a040978aa6025a087c553021d02662a98098837b154c0de42f785ee003a1f9c5530a750d1e2a9834681ff154c07f43ef9562003a080c101001d0cde19b800e87270e4c00743ed9726003a120c241001d0fa6559800e87c3154c54143c587da003a1e0c531001d056e0ad800e875b266c00743a3978e003a13ac55304e906fe0df800e87432254007439d8aa61e121cac9d7001d0e364a5800e8413082400742038406003a1c1c561001d07fe0ff800e86db17ac00743698bce003a1b3c55d001d0d96299800e840b081400743558c52003a1a9c585001d0d462bf800e869f154c2d0434d8afa003a1a1c583001d083e2a9820e865b159c00743298aca003a192c569001d0c262af800e858b14ac007429f8aa60e8a14ec579001d0a2e2c0800e84e724ac00740438aa618ba020c7b7008601043148bca84df0e943db815905aa010c1088c1b073a1eca0b3c00d0006002c0b387b70b36010401e8950849f133427083e8848b16ec2fc422f833200f401f80cf023906960288a7e82b31e340ac81a4844f) (ReplayFast.packedGroup 6 0xa5420244cf8d360f34535820c890f052c013814c8123024428242df83de0b7c602832c88a70b142a642dd8c1e0b7423342f58b7a0bd2187c5bd061d0d3631f86490fba259c40b85af12c22182048c0910a050c160d0835c860729141814263854e098c1ab410984d62b52046c107011a042212dc2a112ca096c13c8356860724943a881e5123d0a5e1cf832c82e707c4038834d016e042c0b983ce847f139c0ca81a3049e016c01f823f14f60c0c25484ea84df0c14185833b13b508d61378452839f073c56841d194de069a072c203133d01560f0800700aa03942438235052e083a078c0c701e207420aec36f18de057403c4411899e10421fbc59f08a218ea131c0830346000a12ec35706b206541fb409584c6097404a84f782c213da27fc32f19c1133e04f88c4896f06540d1803e8823000443641ad835a349a19bc07d085d02661e183cb0132258a0c2c19d19a9027e04f85991136166c40683e9030a0d5c1af832301c21f4c19b8c1b10810cde041894d142e068a0d2c1f505620bec0d2894105c106160c28857013e1634460859b101a15bc1f48283054201e441381cd08220d641b783231082038419b87d288230a0c040819302be1f4c48e83371081061604f85991136166c406858d07d2258415d813702320b340e3802d016a0614150807911e2064c06e418582e20d5c0898c6f00b61f4c42081a305f630bc48681a4813f12dc208818510ae016c08c82ab013e18020c2cb1108220c8c07084b70c760fa40c2880d054e180466a8097142e133a208c4b70c6a18ec2368b111082143c42b832f01c21f4c0748185101a0a9c081835d0c02270c20884ce830b2c44420832f01c21f4c31d83e903ea2b0c0c244b78c6a2c44420863b07d2177425b850d101a143c42b832f01c213fc3e9450f8c26186408c83570f0601e20c2c44d08a206143e9450d854e0d5a25bc5dd1622210431d83e90646050407085ab0fa603a427f880d054e040c30184b71136241c50b839b118210b4290857100b6155442b87410d9e270a25bc0e102060a9c3e98b111082017425b44ff81d211b460d82fb0db2226c36686c908a21c5c3ba84f508ce181c33944f784f200fa25bc59d09ed12d609e83570346016a1c9c409072510c60ce836e81e7068c0ca80f2881f0ae410e8626848b0da4122440d83460aac1ad418f8962130c579408d811a063a205c43308e2112a204c2670359006600c80c082f3000443a407180e205e205fc071017d055e0388156808f01c402343ff80e21d6a1e9c07118bd0f460388ac6879f01c453440e380e2038a0c7c071031d0f260388b48876f01c449c43b380e219fa1cec0710d1d0d360388a92867b01c450641d98346020a0d6c1ad03ce0764417864f10a2187c166831307d50cde158832f03ea0bec55443358c3e0b2c32583350a8e184c30f8667116a0b3422c8636866b192c3268b750c26186c2a5863518990b6e4d9839d0491058e19e836e8253032c06b8075000229143aa407580022072038c071116d01ce0f086ea80e301cc44b8071114e11c403888a702c622ec31f82da80e7166403888a70866058c45d840d081e102c1db846d0c7e2b72038c8b7066e0f4c1e883cf00ea01cc038840d081e102c0948897066a0d5423a8c4f17fe0ffc2ba84b4866b22dc31a83350f9e0cdc094889708ea22dc2cd880907660a2a19ac8fb116d009606a848d004a0cd45be4129916e04a40e087ce82530cdc23b8163081a102c1a6883d01d204a4235434d916e18ac4d44337869a22dc24283b7129a0e8451e88090b320f2447d80d5066d0f2644b883d18361f3a1dbc63b116d0d3645b84850a2e22da19bc61700490bde1a6848305ee0e241ca833707920f0c0f081eb01aa30fa144c34d058a26fa0c6c4970ccd058e45b8267116e0a240b1818d115e14841db873f0e2e102445384b70b32166c44b880908ea0ecc2188c430f9d12de45b8b11086211b431d4431907a06340b18289115e14841db873f0e2e102445388b7081a102c232846b086203a43e7848d01aa30ac0124409881a102c2378c18851322dc0c6856f16220a2445785710ae6225c4048a3d0002025c434428984ce22da0b1c8b702c6000443482890f9e123c0d0863b002a17dc1af4289831a0f4c1e883cf00ea01cc038828908da11442428897114e0ecc20484b59012241c5ac4289881a102c31b86190c260b3433180b5095a0ea4453847317dd058e0008869096a198c1448163096d12d626284b5096e13f227bc4290c0506361f488b681e700fc03c836d0c0102fe07980be82af055c0c641a58aea06920eec3db03b905760b0815c893313fc24c41a789fe069a274c4ff09d1139627f84e489c713fc271442f89fe10ba273c4ff09cd005628d801489b3146400a44d78a3a00520d1c1a3002906560ca8014898f131c00a44c5898a0052261c4c30029135628780148343068400a44d38a220052267c513002910b62168014885310a400a44b58a1a0052212c425002912c62678014893b135c00a449789aa005224ac4d30029124626c8014891f124400a4485890a00520cec19d0029120e241801488d30da44e94461854e044a228c48f002904a64898128889b264400a42a5854a2142094c77502511026207840b081214842b88379182d0ffe2908571076d0ece206840b0812)) (q (ReplayFast.packedGroup 6 0x6741af412780f20d6a06bc35901ae0d5a088c4a309ad027604e835681af065403c40a9885a1362052c5550ab209ac0fd409992ce084a03ac0a501f201d42218099105e035c3fe81110b3202a450b812681af01d4417859b022101d604c80a501f220bc03a87fd000230244778103103a2064562805d10a20c8c2874075904e01d441780d70112208a06bc82f07d2029406b8831183620640ae813f062e206a09fc82f0fc2029407c8adf027e0602088c0d710620264052882f103e1e1c05f8b1281bf036455d8a1908aa06e41a287ea81af01d44178099014a037c41580d70fc204443fe83a312e213e40dd88270392316c41141c98efe1c2447585b512ba071c2d88a148377249406d873c822304440dd8005014a026406b87e102fa20bc07c84770392209c12484bb017a23fc4dc88188393122406d838b17c618da0ddc82f0222022441780a501f2037c06b8211022206ec33184ad0fc2026441380bd11fe1c34344859916260bec05541bb8c3e184c16682cb0c6e23c451d41119046035c3f0882f01be20ac04c80a507d2044433086630b6206ec264882708421dfa088c21101be029407c861f0c26193c16580871036071c40c832f0349035e41780df1056026455d81111046072405a80d901ae209c39e82bd0596071c1f485b50e661a144fe84ad03ef1dcc33141c9859a187c11041118222184c1104111905e04062cc863481bf099c4174099905e0724139882f03ee1214413846d013216c403a81c902021ff405280df104601441aa80f9105634d42bb81111032021e15c808683ef20bc0e483a08133026441881f703f1081624286368393026441881c90cc2026441881c903ef192c326818d1541072604c8831083a16c441781f7090a209c228882303922064589856f040a20ac2908c3d1459081604c83d6839316c441781f7090a209c228882308da026441880a501d210d40e4882a83ef20bc052894d103207dc30980e903f216c4102882b040e209c23984351856208a103c09900ae20c2102c099106207dc30981f903930724262866283f30264330883083ef18dc41741c98b8211120c0c7e1054626ca088c43305f603a45c880b5017a1f840ce835f050608a204cc82f01321ff42cd83f7104604441d1882f0c76121441380a516162c4a088c82f0b3601d431d8485104e029438888e904ca06143f04099905e029407c8211022220ac2c683d5162606044118451085202641f7418184220e9460d838d090a0902088c82f00ea02941f481110b3202a4411881908f218ac4a6843102ba12143f0881b104e190c05e828c822320bc0528b130c76306c228882281330a7c04c40a9814a20bc14585990a1102960e480a9105e02940fb87c10222000440e818104e6300c07a4181904e07e423788190ffa0fa4601818083f312b425d87e1033222420e4c0a9105e07dc41387c102221ff43158635051618ac31b849308da208c1cd84ed13c22f3c41540a9905e1f0424781270f8220bc24780a5074207dc41381110ffa07d460180a9104616c411c8aae814b07dc41388310f8204443fe882f014a11b424784930972208c21981c9103218ac4f0882b1a6a112438187090e6e1ac4588828b073608ec27982151501072641787c1014a124c411883103ee209c24784b908da04443fe881f0f0e07240fa839b0aea0604025837306f60dd40fc87630b1a18d430a863f14da152a0fcc70f0e6e109c278855901d60cf2025c575073607d421984490e061c243878737084e1ac4278855901d60ebc1d885290a4e106c02583fe830310cc411882b1a6a292c0c041c987d220ba052c82f014a049e4a68818814b20bc41881f7104e1f0408887fd074207d440f8787180618ec411858d08e20e6c4158bcf024e08e465681d313b2006c05285b70b66072427d83fe83ef1f0441781f70b32163447d8617004902a61e680a9103507de053882e822320bc2cd811083bf0ea42b64111820220bc08881df000226ac31d8b13103a208c24684610736209c21980f5103613b441582b10c921c5c29086ae83bf040441788310222000431f84f5103a26ac0538823196e209c0e982a7097212bc387871d03f10446226882e82030e8c41740df88a20fba054cc0310460ac40008649065e207407081c1086611c406f883101ea02a441540f58b8e27842c6861504ea019206fcc0310460cbc000881d01c211c42198649056202a4415858d0c76123c25c8c8309ea12ba054c1f7040d01ae40a892512e203d40fe82d2800705e440a8263102a02a40808003053e07bc20b8adf11a608ac11681df00d626cc4628499016a25ac08840c98c02180c2d5814081532054064881502f22b7c07a81db105e037c30989b30152277c102885081bf000c3ed881502f22b7c23981e111a6071c08082b914c60bc404180df05da2954451424d89de0052119c49b09ad0816189824c820320541a9821d040a0ae4080878f07b208cc20180f48007205400181788063002c01882c681e3125c262801080073024108800301e203d228dc31310a10bb61cd89d9194216d214ac15902ce022c27482ec8223049c451400380060a540884139887e04e228cc4830852135a28bc3db084a13640b7c16f09f9144e07984d88a231f9c08c87e48a0710a42fc443b887603ac23344eb8fa61f140e187bc852b) (ReplayFast.packedGroup 6 0x1d20f9cb9900e900ae015885a82470e1c09141f1880a0d720e8c2bd19a505ce0b986350386198433180f312da25542f9835706be058406881d083cf198c51984e4806f00dc18786608387070c03a864f0f8a251454d41c38c9e2a9432581b18bb20a8413d8ab882e71f6c0d481730fb618dc0d88aa50b9a25a44d9803708b20b6a0d8c7db00021f1c4b6807501e618dc5888599142e29c44968a9c82f7329c232411f823e06f20b9c8ef0fb5021603e8085034d04d604183568217114461540f381e600de01b866281e703cc2de8497154a1982079c4c5092e33ba058c1e700e901c6522807480d3172c03a40678e06112a015c8d50576133a00bc1f50ade122c05888d304be01d42bb88a3043608642b781f503de0844033801712ce1f6c00288510c920cbc158800110ea0a8416a80f913f61b243ba802b065a177433984ef09ea10a4079801506b613642418a6f183e017c1e3402b93f61b243ba800110ea0a841cc810b118a072c066843f11b60a4c1dc879b0c0612c42618cf4802f07d42b78219043602c446985771146097c0338851065e0ac403a800110ea0a8444781f103e607bc12880710c46186415e8b77064a0ca400b819707320db43ed896501d227ec0858069004e00ac36688c50ff228bc352846d090601340b9407184a221441978071148a1d62085c43301d227ec2398a8a80e3214415881970fb627ec36686a5002e001c447817b05a21fe405a81fd00e211cc462406780ea000443a888f03de00e419f82bb0fb6042c1288067026a080446280bf1aa6236a09ac7590386295a033c3c1054210a407986030b9e174446d80ef00ce1fe40d888c509861462085c075000221d419f87db05760f04150810b0852180c2e785d111b603bc329813500ce0c2c3fc8253060223140d8c4c1017a0962085c075000221d419f87db054206c41ad817109ea11dc074810b0d3a23d4387876f08ce3034303827e836301d40008875067e1f6c15d83c105420c8c02d842b0362180c30080ef0b9e1774329813511b60c2c31f82530cda0c0451c877b118a02d4190868908fa27da12fc25f04f10a5618f88da84f309e43fc831f050d09e613c828795ae236a12fc25f0ff209e446d84ab184109fe27a8477163a177416f42798482000409b887484d70da4077425f84be146a131c9150ce5097e125800110ea0aec18f88db0c9e0f3461880d114d509660748473171e23fa124c1cb118908d6618866082db131424b80ee80cf194c0ce84c7026205342438067046905a603a82a1096902c60b480b103ea0b142b7890300ea05b4120c31510a105b60998c9d12c102c62b781f503de02c4059c2c519e626fc12040b183ea02cc4628169111e15bc01c8cf3017e1f6c0588967075a0d1422941698ade296446d40b383ea07bc12482c5000221d42b78cf304b203bc1c284250c0601e407982c5075a114c1fd84d909ae05b40b4839f09360c9430c86170162327468380b284b30b141ee824508520192124c56f03ea07bc17b8cf304830eb45ba8369052d08fe5a289671a0e083e64e82d2838b240c03a41c386ca07120dac1b5102e083c019884a836b205c0008877129a083c02881c311aa06d40e687fb07d20a1c0f78535062603120e1c1c3041f022445241c3902e0f544258c1b04e506d624687dd0912229401984131095069615380ab114a166c27a81d30e221c5439686f3034a241c46a41a584761d242da4105888602ac07c8a17147902ae604884b0b3e26ac31d87dd020a11b424480e9118e13d44e687190d121b3c05589c3054a1fea0cac5dd014318041fc809b885e028403e809b031f268c10741478b362c4451e8145812e285a08ac1470f8d01b62568b99031e104452f814509ce08fc1208195034612dc26984d5018a093c31b83570c320d5413c82cb16ca0b343248a7b038e076c0f280b5022a0e5c036825904be16c40d287c30fae1f3421982b1036906960e181a50491070e4038811086611cc27941a587e62ecc3634145948a067455d814505a60794131418f973229141258443038224940c7819d07c6070c5ad8455018a023c0f28b9f0eb9063e5cc827f06ae0c8c49281c1148a092c14a80db0306116413581590c76253431b81a3096a063c1aa84f712fe03140e3808f034a16643934295924a291416982cd03ca1864045816709d2081213fc925038229141278195032209ac16982cd03ca213c4928a45049609ac16982cd011e07943ae8b9f058509ae06d84590529098e045816709c509264258317001909064a684d506d508e61758a80845b0dac03a4221879e0b9c11082e4830301442bb847f06f22a641da86ef11d21cb4500818081c70df4071422b854201d20aac05102a908a626d8a46832701ec0c9816d0249089638c80e78d121b3c02680e6839f15cc27a847701d207d417286d905ba1c6434486bf009a073c110cbad0791039e0fa82e50db20acc198833307920f4c42940538d621bcc02940a587360f7c235843901ce0eda029c0a500a61a2c35941098a42155c34081090aa907e606c81f8842b0854110821509be286422a8b7701b209fa110c2210c6e184c49642218912084a10ac8c5013e21b2109c0d909be272411242078c9e102442d41fb800621220fcc7eb143106ee30b817483730be416841818c1610dc2928046827f)))) (q (q (ReplayFast.packedGroup 6 0x16342cd8810818f0ab43eb4099839a025e2da87330dea1cac3878379073632b4238843303a6123c1d7850109e500c60c78236801701ec130800b00620ff2045c0c906b901b63ac806380da01c407880d3018e018c601872680c7022c208802700da03c4063807100c62d040698751097611bc36d8361012e0de408081170c6e253430c83550eae012c04c410183e60452078c09700da01c40318b410116104405a80270f7a03c43ae82bf0596071c08087cd14061c2447585b503510406031811500e203c43ae82bf0596076c3df81c701161044013806d16821ef425d8097016a11bc219844b0e061c2439b88eb020218ac1aa87c30a4215cc04985410bba16c411585990bf503c6036811500e2018c5a087bd03ca0b2c4b0861910a205cc078409780c6022c01380970c3218dc31a81390fae164c50b4139822a025c30c863700da045c0f9409780c601c403682cb054207943eb80c70e99018e08a806301f2009c1f4822b03e61664615813906ae2c4404b825f02c20504300842b00b6069c4288b5b173e0b6209cc063022a0fa411581f30b320d5c30185fb02c210ac22e814080c7009c07c808b027e022c208802701f20454038806d016a285c31d822703e6018c0b884b9027104fe50b863682530bec0bb4115811610440008027022a01b409487e702fa12ec05a8139842e23fa078c3170fb901fe3f480be80db0b4c0f282cd057e0bac09c875f09f21d1c161807f0eba0bec0458771004e01b40bb875080db03c409c806d05a604fc12a824f0322054209fc0f105d613e416682bf05a607943a382c300fe1d7417d808b0ee20abc013835706462b6a09cc2cd0c3e0b7203fc0f105d60b4c0f28b87059a0afc3a68167058613e43a3861f055e3374428808b004e01fc0f386610332095c1af407f8ee21d7c32183e9180601fc39340f180020bac16981e512861d52051c7eb0066118a045c08b044e0b740fb86370c3e1164166408b804e04fc0f281d50272006403681c1124a03c40ba80a302ce022c0ac875d143211b431f82f302fa12f427a8947064608ac1ab413f92c204fa0aac17d02862e945ee413f8886009c428896f027e01b41658455124a070416983010c4a036c0c1817d02ea1d7c161846d0c9212f427f413f92de0004013811510a204fc15c832a827f045442882b5059e036c06683e4827307940ea813880670bac01982d0811f212c04787dc81fb1fb41a387bc81e30afc0f282c9080d023e60d88a48067079409c4027806630ac01340638fba29441b14027803200cc31b8619059a02d416581db004e0d54290820900e209cc11582270606311c036885103761924158841100c61f3440382fb086632c2020c2fb02a900ce242848f08a208240198041041211442478033027e01c44528279011e1c9c14f84c5092e0022047c279091e121455d80f101f900ce03882d3059a079415f808f0eba00cc393413f84120064115830310a20ac409f802707d2148431f84850822123c22884330082242c3e687ed0e060992104c01900e208c432b806d0376104401383e903e6068410487c3001a02f4031810b107508c61188637129a184c4258663146609e42628af284631214228848f041220ec02082cd05a6079416141bb840a12140dd4209803226cc1728208804f00040608071004e0b345c382d3057e07943a64027821608c412e8811113e09cc10487d7108a306c1aa8205004e18da139c1a103e5097605882a10c460b7a020c001018211b420880b5004e010416b823104120b643ef881105261ffc139881716162f34132423183b6097413d835f096e277411842d7816a0b5a149c27905b203f426284970f1109e632582f681fb0a7c333866301ba09e414980fc85af0fa4031c41105fe1c24475895d0b6a16c40e3822b03e6025406b404181e61efc1a681db0746241c16587d7055e018a013c071082202d41088209004e03cc3ee87c316821ef4260840b0e061cdc02087d705ae092e18b8850804f0844104807108da02d4028831d05760b24428830f0586009c125431d882202d415082cb038e0ce41aa857506390ce616581c70542104405a86350ade0fa418ecc1b108a14840c3430f85f62a320c3c379030d082603882b90c5608b40de820915f506c6158832f15b501d60d8807480db01b403a430d8eee01d2181c4b500e90c06181807483d307a403a425b9aa601d2125c25b00e9025604a8074832f065c03a4201840201d2043c24b010d034612580d085ef30cc03a4227844e01d20adc15b00e904f609e807485e3092c18642ed849623c2175c99900e902be057807484a3094403a42d785ae01d2172cbbb00e90b7e480807485bb25b403a42db8f4a01d2163ca1100e90ace53e8074854b092c19c4133849604ca151c3f500e90a865b28074853f267403a424f849e01d214dcaab00e9095612a80748487090c03a425784ae01d2149c5c500e909fe2e1807484f70a6c03a41ed849607b2037c24b00dd091e125824684f3176403a425f8b7e01d212cc5cf00e907560ea807483cb079403a41db83b601d2110c8e90e5a112c3058afe8413082425b404d809a088205cc0b91499094e0f0837082130e6c237843309720de42b884490e061c24383870f0e6e1ac4475876903a6272c1d7895d063a0fc4084421b862e214418f8219977a) (q (ReplayFast.packedGroup 6 0x18ec24280f5007500ae00c810b113e0fa446a80490fea00ac00a8211006a031a015c00101820fa400a87d7102203240818a3d054e30241fb846d090a211444f809f01d22c2c1cd80bd0e320e9c3448045020e08dc018817104fa0d7200cc0010182005400c8037013e012c13387d708fa01243fa817d017a00ac40881031812211407484f5031100ae00c80370096099c00080c100921fd400a87d7013e0fa4108804f113e00ac01a884505f60fcc36289ac8093333c106866112d20122027c0150fae11f444387af07d21664588884509ea03a417d82250d25012e00080c1006e027c00c83e9002a1f7446a87b9112611f41ea884b01d213d40d289cd102e1c6417d80e6806f00641f48015006e23542c683d50c76122401dc08f120e205a01bc01907d200540258037007618ec615894d0b1a034a01dc0190076199c565820c8077122400c804b006e0fa400a84db0992115c106803b13c22fe4673403b8c2a18ac318854b01a500de40880c913c20cd45a685c70581006600c803b006e0004060809f0096013c26d8b34809f013c3258b56809f198c17a86608097000406083e9002a166c51e82a7143a3024244892d0452026c045808501fd00de00080c107d2148401b8019102e166c1538c09015613d442588a50ae20654620403b806e006400080c10076041440b403b88860004060801507d2051c00c8037088614e400a8b35095a00ec0eb80bd006a1ffc27a89b08077018c30f864b0c9a197416682cb0f120bb4016896901b900de00c8001018200543ee87bf07d228f460480370886051201bc015006d006600080c1002a00643ee83e900961f3401d80378fa6070c01b404b87d215cc2908015000203040e187930f7a0b742cc8c2b0c6a11b424486190fa610cc38584bb009e112a00dc64905f60cbc2234019803614e400080c1002a018c1f4804b0276014c03385990032146a033c6350c7618643098489114a087c166405380960004060801b042214e404f80bd097600d45dc805280b316c4110405387d215cc2908063109620ec2cc88ff1412013e384866111d62c0201ac063002a00d2025c00101820fa400d80150096027c027800d16222afc4a6404f85f6013c09b81b110a1013e17d87810fd2073c27a8b888097018c10880010182110c025800d05f606d410a80890fd9012e315841313521fb200dc2110a7200541d2806307d2006c025804f042600d407e404f80c6073400080c107d20e9400a809f142e01044a6800c8097023c3fd894d0826285a00dc063042214e400a801b006b18ac043401d87360ae4315857700a2120410881bd15f606bc0f7823b09661cfc37a83b1009e038a00dc00101820fa403183a5042214e400a808f0392027c00d861f0c26192c32682cd059618dc06d845906ee07b200dc6610cc616f460d8cda803308440ae82bb12c2337404782ed005a1a6c32781ed036e09ba00ac019002a163460180a7013e0fa41ea863b0c6a03d4236848f0c2a09d403285bb0036007403c8153006a205c42588a50f72224c5a7857503ea13d41cd849f03a61c5435886f3009e156c2f185df07660edc1e88375009500d600a858d18060fa431d848f0c6a185413a80a700ca16c4151846d013e03e431f84b90cb61d8c3b6870f0ede1c9460884b90c7e13d44d78505012209b418f8156803b00542c686350c2a300c1f482750c76123c1ea801d085e01f403d819f03e204641a4401d802a163460183e90c6a185413a80a700ca16ec300814106ad006e153809b01161804202811b1389005600a82d50036166c00080c1180628f4153801d0746123c0f88405054e00c40458059085e0f740a083f8803b006c51e848f054e300c2cd801505aa00741ae811b01ca2714050401d803628f424782a71806166c00a82d505020284245401b9806005400d8019003a00d442880530072229440b832f01c200ec1f4405391aa00e618a8062806b0064012c03902260aac02d401d8382005400c83e90036027c65b8025113e1ebc44388110aea07d427a839b003a074c38a86b10de6013c2ac855b0a52149c2f1802b05d203b4075839d076619d41e8837b009500ae0318657018a081c01580278d3603441e640258032006c00a83e907c2027c012880709ea062c0a78096804b018c04f83e90a4232dc01a81f5039a009443c84f50866009c3318661146612b42d885bd0882150447c8bf3093e1cac39985df07020dfc38786850876112c1ff80b50366141a013c61f0c7a193c2c382cd10a21fb405a82b10976242c033402580c602641f4401b8032123c0d0863b004a0d7a00ac01b091e300c00c8a3d0c7615bc1458025060a0c8c07080150106211441d87ff0132009a00ac01b091e300c00c81a1147a18ec012830500a610b4088801480a701ec0b58124804b068403c85f70326005200dc3e901f2009408088510032300c0b1884510761ffc32485210ae228f4236848d013e0de421984f50736025c0e9818b02f6006c38a82b700a5040600c802502c63364089403986b212840894025980600e430b862b108a20ec01d8025108100ee23a894e807300e400c88fb013d00e601d839b08f6000427680c1179e00e201dcc03107600040b180c08073058c4224035807600d401c82390f39029638780a481e3258466e82ed15ed034e063889e8193) (ReplayFast.packedGroup 6 0x54072803d0956002421185cd014a17e42ee8a330c36184c31e864f064a03fe1cc80ff013b020c04e40ff918a214442484f509da0cbc131403d807a108c2558008807b0d0c044801508d200242e68387026e180c2fc803d0706058c24c83c281cb00543ac4087807203fc088864d002a205400180410cc61984153808706be27741ab816101ca03441a440ff81be04443268393002a104407f8131017a1f6c0208139804a146a07fc657012a03fa098c089082212ec044801511a601040e680c91785016602086630cc212b402c4087854e26cc66e835f059a0d5c043816106910446255801501de173408883cd0262214209bc35313e904c6189804082230444333412f86860c6a096c3430a05047e4d98adf057218ac08f412b8276069a06ec13b01b901260a48048824b0534024412382960122090c49d0091046e26380488233064402441178336012208ac1990091032e0658048819f033c024411389ba0122088c4e1009104260988048820f04b4024410582560122081c12f009104063308667094e192c1fd80110012004c117408d961e0232005c2a9001502b600a80ac81ff005414340fd8c4a06e202ac59100a903d600a8ad6815f018c05740f1853a0912072c35301c903b60318320813314b404c40eb802a33ca073c06304a1038e00a81ac81c3005461840df802a228a06dc0150f69036600a87da81a7005444740cd89b60c3204ec2b914c6027417740c98b6216e433088da818f0f740ee403388be2f2401940c58c3e0b42060c151009102ee18f806d832e259c038806c816f0a6405b8356817310141af85f1065a06fc13882ca816f0db413e832c815b0aec46d869b079a29ac61840ab83562582053c36f03b2035a052c42b072102866798288813f012418a8ad88137104c024404d897a13d423b82fb01d2055402e8909017602dc199871d0e5223d4344804c813309fc0f4403584e200d454f4097802a228c2bb88d2812b1334024409189960122047c36d0bf50226044808b898a2b2a044c4ab002a30c40c680ee810f0db430c862304060d4c194408581b20122040c3c30796048c62a407f82420efc08e4075802a2052033c27b06bd014e24a8048809f0674024404184b60102024c0150ff100ee01d80d6808f0b142048adf1366103c05682f88083096433080010c96005443a8075115900e600a81ca806b0cdc2fe40318e5a23a450080b9008d007606d81e90c460b1a00cc2bf019a0b1a00ac015003a1f2401a83a5003201040188443142e18ec2c6828b02121f5a018c015003a00640318039063e13aa00ec0010182012404f804f095a037c00c8041009e12f401a803107d215c41d2801509ea2ffc2ee85e300a600743ef859b1812028200ec7e9074a03f400e89b280a7014c00c8041009e12f400080c107d200d41d2801500f20a9c040815f0fbe247407e40538032010402784bd095a00040608049013e00c401a8539074a014c01c851080a70c4413b81f8809f006401880630b720fa401a863f0cb61da43978bd7038e2584015404987d2006401880410c7e00d425c80630b72302a022c35f012a0d5a018c3e9006a0114027857500a2000406083d5110e1ebc00c804109ea2ffc2f185df009200c43fa4049873612040be890900921342027c3d518122042022c019008200d431f83a50002030400a8045019218ec50b86350c32018c50c831f09020e943f187df073603a415380a1063217742cb4045806a00540638045008200d41d280150b1a18ec50b89e10c32006450c831f01f9012e22d854e8093106c20f80a50e39011600080c10b1a00d42ba8041045601a42fd85dd17fd010600c8001018200e406b80c50077016c0d18118806b000406080351856122404f810b0b32006400a80631622010401d831f0f7900ee01b803b0019010600080c10062006201dc78100fd00de25c8bb4806b006400080c1006a00c43f64035863e018a018c137005700e442840198002030400c810b0062229401b87ed027600c400c810b006a20ec45283e9002a00ac29c80010182010451e86370c2e184c0ef803b013d01060188019021600d441d8015027622941f4802b00020304242809f00760a9c50e835f09aa198a01dc7cd0a72201c03180f10036214201ac02b0a72302401a4037833a124466780d71996145c22040318032042c00a8031147a18ec1458037102e2534047403780020304018863b051600ac29c80190216005407986370c2e184c0ef809f08fe00da018c02b00320004060801508da121404f8031008200ec02280f307d202f402487ff05fe2f34585404987d20de450e88ef0c3216a42da87330d0a320422740458fba205c42580bd05fe1c0c3878b0b074500ee020803b0c5600c400080c10032121404f846d0056005407983e914e202f44288649051901060158045005615dc018800101820064242809f002a010407983e9017a148403181cd030d010600c810b002a0122018c00101820064242809f0056042c00a8031008a0104024c08f07d1010600080c1003200ac022801501e60fa40068063039a0102022c2110a7200d2018c03107d100ee6048816806300040608019006200ec3ef8491166900ee00c80010182121404f846d005623bc01bc4330b4d00c63fd8185102d00ae00c810b002a0fa4015858d07aa))) (q (q (ReplayFast.packedGroup 6 0xc031884901ba01ac17d8001002e236c5cf805d10a20c8c100864f05761fbc20a80cd05660a4412180ee802f000c06e806300d6000400b80218f6a013200fc09101dd005e00b8003010a00a200bc4110027005c00a834100421f6c0008037000602dc44787b500421f6c42480bf0003000400f84108003005400180270002004c020824a8027004c000c0010042020c3ed4021800601b2000c00300da0004111800300720344010802b0065008601080591091008600082230072013c001813d0fb600041118039009e214419782b10046002c0108429047a1362010c0230016016c019801f0002088c01c804f014a08cc20c80208047214402d80010446000c062822b006210a401186030e820d0c3678076806300041118039009e000c115805b042200cc0528021083217fc3018031069e048408d826a8063007c11940218fb6228c02880c506f2025c10887b5111e00841da84bf0dee1bbc344803080b700041118039009e000c033881480b3000405382228083000c10c88148073000c000822302d2214418b80338006009e03188db04f205b414d4023885217fc30185dd01260d0a00fc341003e008c1258003015d009603189b300e207f200fc003002a007a011c003009e00ca00fc8db00ae184c10283a90535006e3158204802f005446d80030081004e40a89710025000e00d831f002a007c462801700060d0400d804f00a6021406082770fd6118c18a861d087a214403c805b0676008a00fc01b063e0314001801b003e0d0400b80df01f2110c0528379002a16e4053804f004a03cc03a81cd012e01442a2872b0e661c3c37a83b508321a4c24d824c802f006c0018341002a005c462831f009e014c28c401780360c7c00184290682007c07c801b018a029c02780f3004a01d404380270686017c07480390a2613bc34987190e221a24367872d1386214402c801705c50166027834b06460cc4199807f016a023201cc003002a002c090811b04d604b2013c0c5039a000c2148341003616e432b88f9146e177414185ff06b602e4178816e804b0a9c04e402389fa02a200fc341002a1f6c00a801b0cae0094008401b80060224040400380060c7c00180150036027c462401b800618fc06285b9004603ec06c401387d6250c28a4003802a008c06c80d30002088c0408039049211f404a817d0006084400d801301e5006e06280050ae6025405e801505f607d400d8851015a193c19180c900b22a44363869f050a0b84086801f07a5000e04080010446025400a807500060a9c1af8357004e05841a4807d0255025607a8015012a192c67840238046000409c8222804700540008223051e008a03cc35b060e041403c4049810a044c1c780a280530b4c49280e68047045406782cd19ba0b4c15e81ed004600a408e80c1009212a44f740958cc203d404a80e081e7005442440e583fe07f206ec06300da1f6a00bc2e70c1a005c5cb40d781e61f7205ac0b502450346027813c804f193c01340c5802a234a05cc4d9001617fa03fc105009e049a019c0850066014c051848300fd02de1168119022e093c09a40138572004a040c01511b500ce0428053006501fe13b80c0801700540bc84010112002c04085f300fe0f9c532809c80ff100400a80ef00fe046a052c01510aa0362010c015004102060528089002a00ec0408601002208aa040c5f509a60d7a005c0810802130c00540a58112005446d80a5080216ac077831f0235029605b80a5068102de00a828101ae05e2052c4b703e50276027835e811f00440364087802a205400a808385fa0bec43a80a71091020612f801501120a54029407f8076022403dc0150496236a02fc47301b100f603e807b06921032016c85115860362010c88f0f6a234c451881503020362008c24111b5002e00a80ee80130a640474005800a19343308259001200143268663094a00441af835702c20344005836d06ce103c1a4400b8072021c004801108220d7c1ab8161000a19343318095095a0e6400a83430112180409783bb077a04ac041896701ee02d40054011800a1934331809504b2021c01c826906860a9c14c85f10022004c311861905720af4105832880270b2c16682ed005a0372008c079053200143268663095a00241cc801500720224202835902d601fc05a8411001713d46968bee801300143268039010e09a41a18089002a002410e8661016e002c0408499080a0d7c15380b8801710ac2fa8012801300143268039010e0d0c33184a50012002c00880210112058c134801509320204215809c8043021c1a180b7041500461b28a748017002401c808704d2080c008800b007d004615380110a190026002864d010e09a401c83430cc20cb42f78081002a0224004816309310026002864d010e0d0c330832d0cc612a4192862304b20f9c1b2836d048e0c2c2f880090027261401f401182c20d7a004c07b06920d5a002c0870686004c0048005004212ac00884230b9a2c540528667026e0db41fd83c700be058c10586610c36184c19240218026002404383430956004421185cd014a17e41848a330c7a193c01e4013804212ac519801280430d9404383430c2618f4327864b0026108c2e680a5020204dc2fc803d078a0f0c1e383ed0042031201ec5dd0072022400a80fe801300e404383430112) (ReplayFast.packedGroup 5 0x7600b80070fb6205400e8849063e009200ec88f0041005e10d8007802a001a009c00300be047a003c007001a004601d8010801b00c40244007800e004c46d87db000a003444787b5017d004e462801d010a004c2318113012203bc00b801100060214009809b0576010c0314013887e01da001c3e90005002e15f80cb0599000e001804711b6000c15c8079063e001656f89b301960172001c00500060026039808b0469000e001808d011d001e0678012800705e40178009005601ec002802f00ce0f6c001806500c2002c0148179005600dc0278233007a17d42f7835b052e0f6c13e820b000e00fa017c039068621240158851065e0ac401b88150fb60bec46d8179000623140028429177e27ec27786c70a2623a4132811a805705e4017804100130014001806700ca020c030802b001210941fd84b7046501060178039800a019c01c402f80820aec001806700ca00a4017813300b901061a181790082236c033831f0051010632983e70576010408482a512c100de0338353003e00dc01a4039885201b401c80ee806700cc1694049885208ac0138602800b001400188c511b6212402488db111e1ed405f8011011a1f6a024c003118a223c3da80bf01b901060768058806f00dc0208051057e0124117403f80de00fc083812480070fa44478003000b00140bc401980e6015a001c3e911b600640014001821e0002046c0ab000102262858000808f011c000404b80960002043c2530001020e075800080ff02c4000407d847e000203cc2a1000101de07e800080e71024000407181c6000202ac055000101b6078800080d701cc000406984d20002033c2c50001019614e800080c70594000406180ca000202fc417000100be017800080bb3274000405b9302000202cc2db0001014e42f800080a32d14000404983c60002020c953000100e61c28000806f284c00040358a9e0002019c1eb000100c62c780008057152c0004029838a0002013c0690001008e2c88000803f0784000401d8712000200cc00101360ae418f82a08007000400180dd0fb602ac00840138002259c107400391b60d0400180010026007c00c8b4503f9006618f800103a200641638759003a338c261817e803f008442440138002005c042801300a6013c091831510a20aec08183aa802f000404281d100320b1c3ac809919c6012400f4013810a21241088013173e2142009c001053a0b14063815b05760b4464e81330166028407780eb06d200d2001c00101f20b1440a835113aa07845bb8395059e039403040018002223c00180628003004c208800100060092000c0130002000c03188c48003)) (q (ReplayFast.packedGroup 3 0x12f40a1800d0e39002e028800b0ebe0d8c0194001800201c40404003802a01f2000c0010cae000c00a80108007009c03f822b0089000600b8001001e03cc00a808d10a2000c0fa84f50186320a007c00f063e003c00080dd01a6036c02680f2801f000c00b80010aea0d2c00781f501b20bec2c54001803a000c03a806b003e001c0118055000200d402d822f01aa021c15e804a803b01d4079808900a607bc0164017800e037a006c003073613d438787370ede0c9c2358ac1135d001e03480170216236c00b8007063e003200bc01511b6005c05d8006802f236c0038017003a1f6c46288150252212415c831f00f1) (ReplayFast.packedGroup 2 0x1a08003000a001c06b8001001a104400580130011002e00280010016236c5288b10801b001400380010036006446d4005802a000415c8079063e00140004007802a01f400a800700e2236a003c001000a1f6c0be80071146120416a81fb0c7e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  intro h30 h43 h56 h58 h60 h63 h64 h90 h92 h120 h122 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z948,(R u101 Z1939 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4086,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),Z2241,Z3333⟩,⟨Z552,Z1473,Z2437,Z3690⟩,⟨Z773,Z1732,(R u120 Z2678 120),Z3897⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4004,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,(R Z2034 u56 56),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z370 71),Z4109,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 Z1223 120),(R u37 Z2287 37),Z3434⟩,⟨(R Z595 u92 92),(R u30 (R Z1525 u26 26) 30),(R u57 Z2490 57),Z3760⟩,⟨Z803,Z1814,Z2697,Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4041,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,(R u121 Z2109 121),(R u57 Z3110 57)⟩,⟨⟨Z458,Z4134,Z458,Z458⟩,(R u121 Z1274 121),Z2348,Z3519⟩,⟨Z685,Z1590,(R Z2563 u58 58),Z3792⟩,⟨(R u65 Z853 65),Z1862,Z2784,Z3941⟩⟩,⟨⟨⟨Z189,Z4063,Z189,Z189⟩,(R Z1127 u94 94),(R Z2167 u122 122),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z496,(R Z1363 u59 59),Z2375,Z3616⟩,⟨(R u71 Z739 71),Z1659,Z2639,Z3868⟩,⟨(R u90 Z905 90),(R u101 Z1896 101),(R u63 Z2821 63),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R u65 Z23 65),(R u65 Z23 65)⟩,Z961,(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z332 71),Z4092,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1193,Z2263,Z3339⟩,⟨Z570,(R Z1497 u94 94),(R Z2460 u64 64),Z3712⟩,⟨Z777,Z1752,Z2682,Z3902⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,Z996,(R u120 Z2054 120),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z418 65),Z4115,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u120 Z1227 120),(R u101 Z2311 101),Z3446⟩,⟨(R Z621 u5 5),(R u63 Z1560 63),(R u57 Z2503 57),Z3764⟩,⟨Z807,Z1824,(R u37 Z2716 37),Z3922⟩⟩,⟨⟨⟨Z156,(R Z4047 u60 60),Z156,Z156⟩,(R Z1075 u69 69),(R Z2138 u58 58),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z470,Z4147,Z470,Z470⟩,(R u90 Z1322 90),Z2361,Z3575⟩,⟨(R Z699 u94 94),(R Z1605 u127 127),Z2583,Z3824⟩,⟨Z868,Z1868,(R u120 Z2791 120),Z3946⟩⟩,⟨⟨⟨Z290,Z4068,Z290,Z290⟩,(R u7 Z1145 7),(R (R u43 Z2194 43) u59 59),(R u63 Z3231 63)⟩,⟨(R u43 Z503 43),(R Z1367 u59 59),Z2379,Z3644⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1678 1) 37),Z2644,Z3876⟩,⟨Z909,(R u101 (R Z1904 u69 69) 101),(R u120 Z2836 120),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3993,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u101 (R u71 Z1988 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z343 7),(R Z4098 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1210,Z2268,Z3385⟩,⟨Z577,(R u30 Z1504 30),Z2476,Z3718⟩,⟨Z787,Z1758,(R u120 Z2686 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4015,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1017 u92 92),Z2064,Z3086⟩,⟨⟨(R u65 Z430 65),Z4121,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 Z1248 57),Z2332,Z3483⟩,⟨Z635,(R u63 Z1571 63),(R u121 Z2525 121),Z3780⟩,⟨(R u1 Z827 1),Z1842,Z2753,Z3928⟩⟩,⟨⟨⟨Z161,Z4053,Z161,Z161⟩,Z1108,Z2144,(R u121 Z3149 121)⟩,⟨⟨Z479,Z4153,Z479,Z479⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2367,Z3589⟩,⟨(R Z704 u94 94),(R u30 Z1620 30),(R Z2592 u122 122),Z3835⟩,⟨Z883,(R u37 Z1879 37),(R u120 Z2795 120),Z3950⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4073,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1161 71),(R u43 Z2225 43),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z522,(R Z1391 u92 92),(R u43 Z2383 43),Z3654⟩,⟨Z758,(R u101 (R u65 Z1704 65) 101),Z2650,Z3881⟩,⟨Z919,(R u37 Z1908 37),(R u120 Z2889 120),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4000,(R u1 Z40 1),(R u1 Z40 1)⟩,Z979,Z2011,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z366 71),Z4104,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 Z1217 120),(R Z2272 u107 107),Z3392⟩,⟨Z587,(R u30 Z1514 30),(R Z2485 u128 128),Z3724⟩,⟨Z796,Z1765,(R u120 Z2690 120),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4037,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1022 u92 92),(R u57 (R u43 Z2076 43) 57),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z444,(R Z4127 u60 60),Z444,Z444⟩,(R u121 (R u90 Z1265 90) 121),Z2341,Z3510⟩,⟨(R Z651 u69 69),Z1581,Z2541,Z3786⟩,⟨(R u65 Z845 65),Z1846,Z2771,Z3935⟩⟩,⟨⟨⟨Z184,Z4058,Z184,Z184⟩,Z1121,Z2156,(R u30 Z3178 30)⟩,⟨⟨(R u90 Z485 90),Z4160,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1347,Z2371,Z3610⟩,⟨(R u7 Z714 7),(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2618 u59 59),Z3841⟩,⟨(R u90 Z899 90),(R u101 Z1890 101),Z2799,Z3955⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4079,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1169 71),(R u43 Z2232 43),Z3322⟩,⟨Z546,Z1400,(R u63 Z2392 63),Z3663⟩,⟨Z769,Z1726,(R u120 Z2674 120),Z3885⟩,⟨Z935,(R u101 Z1934 101),(R (R u120 Z2906 120) u128 128),(R Z3977 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,Z950,(R u101 Z1940 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u71 Z328 71),Z4089,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,Z2260,Z3335⟩,⟨Z554,(R Z1494 u94 94),(R Z2456 u64 64),Z3707⟩,⟨Z774,Z1749,(R u120 Z2679 120),Z3898⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4005,(R u65 Z64 65),(R u65 Z64 65)⟩,Z993,(R u120 Z2049 120),(R u121 Z2943 121)⟩,⟨⟨Z387,(R Z4111 u60 60),Z387,Z387⟩,(R u120 Z1224 120),(R u101 Z2304 101),Z3436⟩,⟨(R Z596 u92 92),Z1553,(R u57 Z2493 57),Z3761⟩,⟨Z804,(R Z1817 u107 107),Z2700,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4043,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1058,Z2117,(R u57 Z3112 57)⟩,⟨⟨(R Z461 u26 26),Z4135,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u121 Z1276 121),Z2356,Z3550⟩,⟨Z689,Z1591,(R Z2565 u58 58),Z3820⟩,⟨(R u65 Z854 65),Z1865,Z2786,Z3943⟩⟩,⟨⟨⟨Z190,Z4065,Z190,Z190⟩,(R Z1128 u94 94),(R Z2168 u122 122),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R u43 Z497 43),(R Z1364 u59 59),Z2376,Z3618⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1666 1) 37),Z2641,Z3873⟩,⟨Z906,(R u101 Z1898 101),(R u63 Z2824 63),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4093,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1194,Z2264,Z3357⟩,⟨Z571,(R Z1498 u94 94),(R Z2461 u64 64),Z3713⟩,⟨Z778,Z1753,Z2683,Z3905⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4011,(R u65 Z68 65),(R u65 Z68 65)⟩,Z999,(R u120 Z2056 120),(R u121 Z3029 121)⟩,⟨⟨(R u65 Z421 65),Z4118,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u120 Z1228 120),(R u101 Z2316 101),Z3469⟩,⟨Z628,(R u63 Z1562 63),(R u121 Z2516 121),Z3775⟩,⟨Z809,Z1825,(R u101 Z2729 101),Z3925⟩⟩,⟨⟨⟨Z157,Z4048,Z157,Z157⟩,Z1076,(R Z2140 u58 58),(R u121 Z3136 121)⟩,⟨⟨(R u90 Z472 90),Z4148,(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z2362,Z3577⟩,⟨(R Z701 u94 94),Z1606,(R Z2588 u122 122),Z3825⟩,⟨Z871,Z1869,(R u120 Z2792 120),Z3947⟩⟩,⟨⟨⟨Z293,Z4069,Z293,Z293⟩,(R u7 Z1148 7),(R (R u43 Z2195 43) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u43 Z509 43),(R Z1388 u92 92),Z2380,Z3647⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1692 65) 101),Z2645,Z3877⟩,⟨(R u90 Z910 90),Z1905,(R u120 Z2839 120),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3994,(R u65 Z33 65),(R u65 Z33 65)⟩,Z972,(R u101 (R u71 Z1997 71) 101),(R u121 Z2935 121)⟩,⟨⟨Z360,Z4099,Z360,Z360⟩,(R u120 Z1212 120),Z2269,Z3386⟩,⟨Z579,(R u30 Z1508 30),Z2479,Z3719⟩,⟨Z790,Z1760,Z2687,Z3909⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,(R Z1018 u92 92),(R u57 (R u43 Z2067 43) 57),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z436,Z4122,Z436,Z436⟩,(R u57 Z1250 57),Z2333,Z3505⟩,⟨Z637,(R u63 Z1572 63),(R u121 Z2529 121),Z3782⟩,⟨Z833,Z1843,Z2758,Z3930⟩⟩,⟨⟨⟨Z162,Z4054,Z162,Z162⟩,Z1109,Z2145,(R u121 Z3150 121)⟩,⟨⟨(R u90 Z480 90),(R Z4155 u60 60),(R u90 Z480 90),(R u90 Z480 90)⟩,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z2368,Z3599⟩,⟨Z705,(R Z1631 u64 64),Z2594,Z3837⟩,⟨(R u90 Z892 90),(R u37 Z1880 37),Z2796,Z3951⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4074,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1163 71),(R u43 Z2227 43),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R Z541 u107 107),(R Z1392 u92 92),(R u63 Z2385 63),Z3656⟩,⟨Z759,Z1712,Z2651,Z3882⟩,⟨Z922,(R u37 Z1911 37),(R u120 Z2898 120),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4001,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,Z2022,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z367 71),Z4105,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1219,(R Z2273 u107 107),Z3417⟩,⟨Z590,(R u30 Z1515 30),(R Z2486 u128 128),Z3756⟩,⟨Z798,(R u43 Z1773 43),(R u120 Z2691 120),Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1028,(R u57 (R u43 Z2080 43) 57),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z451,Z4128,Z451,Z451⟩,(R u121 (R u90 Z1268 90) 121),Z2342,Z3512⟩,⟨Z652,Z1582,Z2553,Z3787⟩,⟨(R u65 Z847 65),Z1849,(R u120 Z2780 120),Z3936⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,(R Z1123 u94 94),Z2158,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u90 Z486 90),(R Z4165 u60 60),(R u90 Z486 90),(R u90 Z486 90)⟩,Z1349,Z2372,Z3613⟩,⟨(R u7 Z723 7),(R (R Z1656 u94 94) u128 128),(R Z2619 u59 59),Z3854⟩,⟨(R u90 Z901 90),(R u101 Z1891 101),Z2804,(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4080,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2234,Z3323⟩,⟨Z547,Z1402,(R u63 (R u43 Z2394 43) 63),Z3665⟩,⟨Z770,Z1727,Z2675,Z3886⟩,⟨Z938,(R u101 Z1936 101),(R (R u120 Z2907 120) u128 128),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,Z952,(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z330 71),Z4090,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1183,Z2261,Z3337⟩,⟨Z558,(R Z1495 u94 94),(R Z2458 u64 64),Z3708⟩,⟨Z775,Z1750,(R u120 Z2680 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4007,(R u65 Z65 65),(R u65 Z65 65)⟩,Z994,(R u120 Z2051 120),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z389 1),Z4112,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1225,(R u101 Z2307 101),Z3437⟩,⟨(R Z597 u92 92),(R u63 Z1557 63),(R u57 Z2497 57),Z3762⟩,⟨Z805,Z1818,(R u37 Z2703 37),Z3920⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,Z1064,Z2126,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z467,(R Z4137 u60 60),Z467,Z467⟩,(R u121 Z1279 121),Z2358,Z3572⟩,⟨Z691,(R Z1603 u127 127),(R Z2567 u58 58),Z3821⟩,⟨Z859,Z1866,Z2788,Z3944⟩⟩,⟨⟨⟨Z264,Z4066,Z264,Z264⟩,(R u7 Z1135 7),(R (R u43 Z2191 43) u59 59),(R (R Z3209 u94 94) u122 122)⟩,⟨Z499,(R Z1365 u59 59),Z2377,Z3619⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),Z2642,Z3874⟩,⟨(R u90 Z907 90),(R u101 Z1899 101),(R Z2829 u56 56),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z339 7),Z4094,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1199,Z2265,Z3382⟩,⟨Z572,(R u30 Z1502 30),Z2465,Z3715⟩,⟨Z779,Z1755,(R u120 Z2684 120),Z3906⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1000,(R u120 Z2057 120),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z422 65),Z4119,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1229,Z2329,Z3477⟩,⟨Z629,(R u63 Z1563 63),(R u121 Z2519 121),Z3776⟩,⟨Z810,Z1831,(R u101 Z2736 101),Z3926⟩⟩,⟨⟨⟨Z158,Z4050,Z158,Z158⟩,(R u30 Z1087 30),(R Z2141 u58 58),(R u121 Z3137 121)⟩,⟨⟨(R u90 Z476 90),(R Z4150 u60 60),(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z2365,Z3578⟩,⟨(R Z702 u94 94),(R u30 Z1609 30),(R Z2589 u122 122),Z3830⟩,⟨Z877,Z1870,(R u120 Z2793 120),Z3948⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4070,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1149 7),Z2223,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u43 Z512 43),(R Z1389 u92 92),Z2381,Z3652⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1698 65) 101),Z2646,Z3878⟩,⟨Z913,(R u37 Z1906 37),(R Z2858 u127 127),Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3996 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z973,(R u101 (R u71 Z1999 71) 101),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z362 71),Z4100,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1213,(R Z2270 u107 107),Z3388⟩,⟨Z583,(R u30 Z1509 30),(R Z2482 u128 128),Z3721⟩,⟨Z794,Z1761,Z2688,Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4035,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1020 u92 92),(R u57 Z2070 57),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z440,Z4123,Z440,Z440⟩,(R u57 Z1251 57),Z2335,Z3508⟩,⟨Z644,Z1574,(R u121 Z2532 121),Z3783⟩,⟨(R u65 Z840 65),Z1844,Z2760,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z181,Z4055,Z181,Z181⟩,Z1114,Z2147,(R Z3155 u127 127)⟩,⟨⟨(R u90 Z482 90),Z4156,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1341,Z2369,Z3602⟩,⟨(R u7 Z710 7),(R (R Z1653 u92 92) u94 94),(R Z2615 u59 59),Z3839⟩,⟨(R u90 Z895 90),(R u37 (R Z1888 u5 5) 37),Z2797,Z3953⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4076 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1165 71),(R u43 Z2228 43),Z3319⟩,⟨(R Z544 u107 107),Z1393,(R u63 (R u43 Z2388 43) 63),Z3658⟩,⟨Z764,Z1723,Z2657,Z3883⟩,⟨Z926,(R u101 Z1932 101),(R u120 Z2901 120),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,Z2026,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z368 71),Z4107,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1221 120),(R Z2274 u107 107),Z3432⟩,⟨(R Z593 u92 92),(R u30 Z1516 30),(R Z2487 u128 128),Z3758⟩,⟨Z800,Z1788,(R u120 Z2692 120),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4039,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1047 u5 5),(R u121 Z2096 121),Z3105⟩,⟨⟨Z453,Z4129,Z453,Z453⟩,(R u121 (R u90 Z1270 90) 121),Z2345,Z3514⟩,⟨Z679,Z1584,Z2560,Z3789⟩,⟨(R u65 Z849 65),Z1851,(R u120 Z2781 120),Z3939⟩⟩,⟨⟨⟨Z187,Z4060,Z187,Z187⟩,(R Z1124 u94 94),(R Z2164 u122 122),Z3192⟩,⟨Z488,Z1353,Z2373,Z3614⟩,⟨(R u71 Z733 71),(R (R Z1657 u92 92) u128 128),Z2632,Z3861⟩,⟨Z902,(R u101 Z1892 101),Z2806,Z3958⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4084,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),Z2236,Z3327⟩,⟨Z548,Z1411,(R (R Z2434 u107 107) u127 127),Z3670⟩,⟨Z771,Z1728,Z2676,Z3895⟩,⟨Z945,(R u101 Z1937 101),(R u120 Z2908 120),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,Z1958,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z331 71),Z4091,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1187,Z2262,Z3338⟩,⟨Z569,(R Z1496 u94 94),(R Z2459 u64 64),Z3710⟩,⟨Z776,Z1751,Z2681,Z3901⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R u65 Z66 65),(R u65 Z66 65)⟩,Z995,(R u120 Z2053 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z415 65),Z4114,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u120 Z1226 120),(R u101 Z2310 101),Z3439⟩,⟨(R Z598 u92 92),Z1559,(R u57 Z2499 57),Z3763⟩,⟨Z806,Z1819,(R u37 Z2706 37),Z3921⟩⟩,⟨⟨⟨Z155,Z4045,Z155,Z155⟩,(R Z1072 u69 69),Z2135,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u90 Z469 90),Z4138,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u121 Z1280 121),Z2359,Z3574⟩,⟨Z696,(R Z1604 u127 127),Z2580,Z3823⟩,⟨Z864,Z1867,(R u120 Z2790 120),Z3945⟩⟩,⟨⟨⟨Z287,Z4067,Z287,Z287⟩,(R u7 Z1139 7),(R (R u43 Z2193 43) u59 59),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u43 Z500 43),(R Z1366 u59 59),Z2378,Z3620⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1677 1) 37),Z2643,Z3875⟩,⟨(R u90 Z908 90),(R u101 Z1901 101),(R u120 Z2833 120),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u37 (R u7 Z1974 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z341 7),(R Z4097 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1205 u56 56),Z2266,Z3384⟩,⟨Z576,(R u30 Z1503 30),Z2474,Z3716⟩,⟨Z782,Z1756,(R u120 Z2685 120),Z3907⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4014 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1009,Z2059,(R (R Z3050 u107 107) u127 127)⟩,⟨⟨(R u65 Z424 65),Z4120,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1235,Z2330,Z3479⟩,⟨Z631,(R u63 Z1566 63),(R u121 Z2523 121),Z3778⟩,⟨Z811,Z1839,Z2748,Z3927⟩⟩,⟨⟨⟨Z160,Z4052,Z160,Z160⟩,Z1103,(R Z2143 u58 58),(R u121 Z3138 121)⟩,⟨⟨(R u90 Z478 90),Z4151,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),Z2366,Z3579⟩,⟨(R Z703 u94 94),(R u30 Z1618 30),(R Z2591 u122 122),Z3833⟩,⟨Z880,(R u37 Z1873 37),(R u120 Z2794 120),Z3949⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4072,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1158 71),(R u43 Z2224 43),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z520,(R Z1390 u92 92),Z2382,Z3653⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1703 65) 101),Z2647,Z3880⟩,⟨Z917,(R u37 Z1907 37),(R u120 Z2888 120),Z3970⟩⟩⟩,⟨⟨⟨⟨Z35,Z3997,Z35,Z35⟩,Z976,(R u101 (R u71 Z2000 71) 101),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z365 71),Z4103,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1215 120),(R Z2271 u107 107),Z3390⟩,⟨Z585,(R u30 Z1510 30),(R Z2484 u128 128),Z3722⟩,⟨Z795,Z1763,Z2689,Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4036,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1021 u92 92),(R u57 Z2074 57),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z441,(R Z4126 u60 60),Z441,Z441⟩,(R u57 Z1253 57),Z2340,Z3509⟩,⟨(R Z647 u69 69),Z1580,Z2537,Z3784⟩,⟨(R u65 Z843 65),Z1845,Z2770,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z183,Z4056,Z183,Z183⟩,Z1115,Z2154,Z3158⟩,⟨⟨(R u90 Z483 90),(R Z4159 u60 60),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1343,Z2370,Z3604⟩,⟨(R u7 Z713 7),(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2616 u59 59),Z3840⟩,⟨Z897,(R u101 Z1889 101),Z2798,Z3954⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4077,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1167 71),(R u43 Z2230 43),Z3321⟩,⟨(R Z545 u107 107),Z1399,(R u43 Z2389 43),Z3660⟩,⟨Z768,Z1724,Z2663,Z3884⟩,⟨Z932,(R u101 Z1933 101),(R u120 Z2904 120),Z3975⟩⟩⟩,⟨⟨⟨⟨Z61,Z4003,Z61,Z61⟩,Z991,Z2029,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z369 71),Z4108,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1222,Z2276,Z3433⟩,⟨Z594,(R u30 Z1520 30),Z2488,Z3759⟩,⟨Z801,(R Z1813 u107 107),Z2693,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4040,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,(R u121 Z2100 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z455,Z4133,Z455,Z455⟩,(R u121 (R u90 Z1271 90) 121),Z2346,Z3515⟩,⟨Z682,Z1585,(R Z2562 u58 58),Z3791⟩,⟨(R u65 Z851 65),Z1853,(R u120 Z2783 120),Z3940⟩⟩,⟨⟨⟨Z188,(R Z4062 u60 60),Z188,Z188⟩,(R Z1126 u94 94),(R Z2166 u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨Z493,Z1358,Z2374,Z3615⟩,⟨(R u71 Z736 71),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2637,Z3866⟩,⟨(R u90 Z904 90),(R u101 Z1895 101),(R u63 Z2817 63),Z3960⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4085,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1174 71),Z2238,Z3328⟩,⟨Z549,Z1447,Z2435,Z3689⟩,⟨Z772,Z1729,Z2677,Z3896⟩,⟨Z947,(R u101 Z1938 101),(R (R u120 Z2909 120) u128 128),Z3982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
