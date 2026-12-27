import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105564391079976) (lf 155653) (lf 155653)) (lf 6644097059) (lf 745549) (lf 16040960177)) (node (node (lf 112710479093893) (lf 1695811) (lf 112710479093893) (lf 112710479093893)) (lf 15771984035) (lf 5704925204) (lf 2056427)) (node (lf 1237015) (lf 34638307680295) (lf 6510329936) (lf 3309861)) (node (lf 990879889489084556) (lf 140750441808032) (lf 9076870068535266164902) (lf 11275395112))) (node (node (node (lf 4630618117) (lf 1597612) (lf 4630618117) (lf 4630618117)) (lf 25841275035683) (lf 7315497029) (lf 974931)) (node (node (lf 1695889) (lf 13893173320) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 123709622509769) (lf 1153061709118554334)) (node (lf 118208171532435) (lf 106115288719541) (lf 9445746397716005126304) (lf 3326269)) (node (lf 10805829783) (lf 46734143692805) (lf 15638257865) (lf 688135))) (node (node (node (lf 1630343) (lf 13893009460) (lf 1630343) (lf 1630343)) (lf 100617059360931) (lf 1712335) (lf 2056419)) (node (node (lf 11879456909) (lf 15436734566) (lf 11879456909) (lf 11879456909)) (lf 106114751783085) (lf 14967070875) (lf 3293443)) (node (lf 101715631349911) (lf 1392794) (lf 59930162520101) (lf 3260747)) (node (lf 53330676293661) (lf 98530627489893313900199942) (lf 16846250155) (lf 100065759117336))) (node (node (node (lf 110511187370117) (lf 125356540198966) (lf 110511187370117) (lf 110511187370117)) (lf 101716705222823) (lf 14027399313) (lf 7986667575)) (node (node (lf 15944596496403) (lf 139653278580836) (lf 15944596496403) (lf 15944596496403)) (lf 3691421747) (lf 69825364418591) (lf 3227925)) (node (lf 10537361555) (lf 69823216672799) (lf 61029808136231) (lf 3195245)) (node (lf 123705863938201) (lf 468418346611163144) (lf 69826438324271) (lf 100066027552796)))) (node (node (node (node (lf 1335429) (lf 11274936360) (lf 1335429) (lf 1335429)) (lf 124256223805603) (lf 1695949) (lf 17248919785)) (node (node (lf 139271) (lf 1597524) (lf 139271) (lf 139271)) (lf 130303739125901) (lf 47834326425623) (lf 2089087)) (node (lf 47832447000599) (lf 279253416822489110) (lf 123710025212121) (lf 3309863)) (node (lf 120957017759884) (lf 565315) (lf 57731273498697) (lf 12080701492))) (node (node (node (lf 9463472261) (lf 1409108) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 14027432077) (lf 1007667)) (node (node (lf 1695903) (lf 125357748158536) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 123159866687688) (lf 17249067201)) (node (lf 7895918115861830975622) (lf 106115288719513) (lf 6913040483) (lf 3178821)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 15638241449) (lf 15033171975))) (node (node (node (lf 40134925950981) (lf 125356405981236) (lf 40134925950981) (lf 40134925950981)) (lf 8486285992611741450374) (lf 1712209) (lf 16443547829)) (node (node (lf 11879587985) (lf 15033172052) (lf 11879587985) (lf 11879587985)) (lf 12953460911) (lf 123160135155916) (lf 3211529)) (node (lf 101715631349897) (lf 16778608794) (lf 59930162274341) (lf 3211601)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 7315693645) (lf 109961363914776))) (node (node (node (lf 110512261177481) (lf 13087801408) (lf 110512261177481) (lf 110512261177481)) (lf 1044931881915957384) (lf 5839167571) (lf 16577781975)) (node (lf 46732801122323) (lf 3691405331) (lf 123710025195735) (lf 3277079)) (node (lf 14698111123) (lf 4362592305) (lf 4353927054535982366758) (lf 3244399)) (node (lf 106113677861009) (lf 119311039013063) (lf 16040943847) (lf 109961632350236)))) (node (node (node (node (lf 1335443) (lf 123156577386536) (lf 1335443) (lf 1335443)) (lf 29139809902597) (lf 1794255) (lf 1153052362330144976)) (node (node (lf 385031) (lf 15033983072) (lf 385031) (lf 385031)) (lf 1062946280693907596) (lf 531472590289027094) (lf 572024230805094494)) (node (lf 84023517438318590189256710) (lf 531458844581478422) (lf 123710025113761) (lf 3211569)) (node (lf 6375612447) (lf 1614019) (lf 57731273269289) (lf 12886007872))) (node (node (node (lf 1105927) (lf 15436447846) (lf 1105927) (lf 1105927)) (lf 88859811120685952419553286) (lf 15906611405) (lf 549504032302579762)) (node (node (lf 5435957261) (lf 1695828) (lf 5435957261) (lf 5435957261)) (lf 16040452263) (lf 1794139) (lf 3162371)) (node (lf 13745439023113) (lf 101716973658265) (lf 6913024035) (lf 3211591)) (node (lf 53328528793629) (lf 125907571875973) (lf 1925227) (lf 15435874311))) (node (node (node (lf 40134926082057) (lf 12214362166) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 12396576851988690042896) (lf 974951)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 1826911) (lf 3162383)) (node (lf 972865490711134344) (lf 434205) (lf 486445941139210276) (lf 3227987)) (node (lf 88521357631641) (lf 44535120453701) (lf 130307900350637) (lf 117657945423896))) (node (node (node (lf 7379454313395251101828) (lf 12885590080) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1400875) (lf 5839151123) (lf 1040507)) (node (lf 29138736029701) (lf 3557072917) (lf 140202833862815) (lf 3326235)) (node (lf 1946378261) (lf 35738289045536) (lf 131407143526567) (lf 3252619)) (node (lf 8264866511433774596240) (lf 128106595147913) (lf 16040911023) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 12081004596) (lf 1089541) (lf 1089541)) (lf 10773132748219717271556) (lf 1053962173398220994) (lf 1153052362061512880)) (node (node (lf 9961593105864873607174) (lf 15436636262) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 9076798002144061571222) (lf 572022031244836926)) (node (lf 118207768879251) (lf 135252279746726) (lf 141302345441441) (lf 3195197)) (node (lf 6375596055) (lf 1613893) (lf 7047028777) (lf 13422878792))) (node (node (node (lf 581639) (lf 12080144436) (lf 581639) (lf 581639)) (lf 127004935774371) (lf 663631) (lf 2007251)) (node (node (lf 3288604689) (lf 15034081376) (lf 3288604689) (lf 3288604689)) (lf 35737416572945) (lf 14967087323) (lf 3227907)) (node (lf 13745371906056) (lf 833265998702641304) (lf 15772475619) (lf 3342663)) (node (lf 18143888220177) (lf 1026930679425286276) (lf 7449960547) (lf 85772107743256))) (node (node (node (lf 84122371432581) (lf 13893025846) (lf 84122371432581) (lf 84122371432581)) (lf 468400752277372964) (lf 123709085556881) (lf 8523800663)) (node (node (lf 3025491222364862709779) (lf 125359358771296) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12953460905) (lf 69825498701911) (lf 3293455)) (node (lf 972878685320454280) (lf 69823350956087) (lf 1099005867797004484) (lf 3277151)) (node (lf 123705863954585) (lf 44535120437257) (lf 130307497500845) (lf 139648178307096))) (node (node (node (lf 95118293082253) (lf 126456722931776) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 14698569875) (lf 8523833435)) (node (lf 46732801187861) (lf 16376070325) (lf 9371954918371161129118) (lf 3293473)) (node (lf 121506840682651) (lf 141300197630113) (lf 9076870068535266394310) (lf 10201653272)) (node (lf 8265006124671490523280) (lf 8560262138234951729288) (lf 140203773452463) (lf 139648446742556))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274838056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3422904355) (lf 745551) (lf 16040927409)) (node (node (lf 112711552835717) (lf 1597519) (lf 112711552835717) (lf 112711552835717)) (lf 1053937981860438178) (lf 46734747664404) (lf 2056411)) (node (lf 30238247673875) (lf 34638307680279) (lf 6510329888) (lf 3211559)) (node (lf 120957017759898) (lf 1153027619828400288) (lf 9076870067985174806694) (lf 1409031))) (node (node (node (lf 2483200005) (lf 13423181896) (lf 2483200005) (lf 2483200005)) (lf 30239321546787) (lf 14027432133) (lf 974899)) (node (node (lf 1302663) (lf 13422461000) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 123709622509721) (lf 1153061708850118878)) (node (lf 118209782145171) (lf 101717107974313) (lf 9445746397715736690848) (lf 3244351)) (node (lf 14966595743) (lf 55530236715013) (lf 15638257833) (lf 1106004))) (node (node (node (lf 1122313) (lf 12080283700) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 1695943) (lf 2056403)) (node (node (lf 14026940557) (lf 17046683727) (lf 14026940557) (lf 14026940557)) (lf 11879702701) (lf 9224371956933029675162) (lf 3326211)) (node (lf 119307817394327) (lf 2048170) (lf 55531981545509) (lf 3293515)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 9224444023324234498218) (lf 105563317338136))) (node (node (node (lf 110512261111941) (lf 126456051843126) (lf 110512261111941) (lf 110512261111941)) (lf 97318121824393) (lf 15101206673) (lf 17114783975)) (node (node (lf 29138736029715) (lf 139653412798566) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 105784551419033653416149022) (lf 3277077)) (node (lf 14698127515) (lf 11732417495893667069982) (lf 4353927054535982596166) (lf 3244397)) (node (lf 106113677893777) (lf 468418346611146760) (lf 69826438291503) (lf 105563585773596)))) (node (node (node (node (lf 1597573) (lf 13892911144) (lf 1597573) (lf 1597573)) (lf 29139809902627) (lf 1679555) (lf 15906709681)) (node (node (lf 253969) (lf 14362001475) (lf 253969) (lf 253969)) (lf 130304007577741) (lf 52232641372183) (lf 69827243663423)) (node (lf 47832446984211) (lf 531458844581576742) (lf 123710025212113) (lf 3195179)) (node (lf 1302559) (lf 581699) (lf 57731273498665) (lf 12214255623))) (node (node (node (lf 13221568645) (lf 14362706006) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 14832738501) (lf 811091)) (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 123159866687640) (lf 141304358772929)) (node (lf 7896026202252887867526) (lf 101717107875993) (lf 7181475939) (lf 3195205)) (node (lf 999887088878043286) (lf 97926681079912863791333380) (lf 128108474212521) (lf 15033491552))) (node (node (node (lf 22541666230281) (lf 126455917625396) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707362447494) (lf 53331750395977) (lf 16443539636)) (node (node (lf 14027071633) (lf 15301640276) (lf 14027071633) (lf 14027071633)) (lf 106114751766697) (lf 123160135155868) (lf 3227913)) (node (lf 119309428072601) (lf 16778608794) (lf 486445941139456068) (lf 3244369)) (node (lf 87045020344130017658339344) (lf 8486430125394151096454) (lf 1639370194860933196) (lf 10201194520))) (node (node (node (lf 110512261243017) (lf 109964048269376) (lf 110512261243017) (lf 110512261243017)) (lf 1044936279962468488) (lf 6107603027) (lf 16577781943)) (node (lf 15944596496389) (lf 11289650596080848748562) (lf 140202833862875) (lf 3326231)) (node (lf 981871590655615122) (lf 4362592289) (lf 4353927053985891008550) (lf 3285391)) (node (lf 123705863905425) (lf 114912455614601) (lf 17114718443) (lf 10469629980)))) (node (node (node (node (lf 1597587) (lf 125355600674856) (lf 1597587) (lf 1597587)) (lf 55528894308389) (lf 1925327) (lf 1153052362330144944)) (node (node (lf 385055) (lf 15301640259) (lf 385055) (lf 385055)) (lf 129753983303820) (lf 531476438915268630) (lf 572024230805094462)) (node (lf 84023517546408279781031942) (lf 4353710854812276670486) (lf 141302345474265) (lf 3260721)) (node (lf 2080595991) (lf 1630403) (lf 7047258185) (lf 1597447))) (node (node (node (lf 73735) (lf 17047060606) (lf 73735) (lf 73735)) (lf 88859811120685952352403462) (lf 14832738445) (lf 2023669)) (node (node (lf 2214731785) (lf 14362001487) (lf 2214731785) (lf 2214731785)) (lf 1071953480082866342) (lf 6376087635) (lf 3187075)) (node (lf 18143619768329) (lf 106115288604825) (lf 15504023779) (lf 3227975)) (node (lf 35736342749209) (lf 125907840311429) (lf 7449976939) (lf 15436144742))) (node (node (node (lf 79790579942186610048679940) (lf 13087719478) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786663433) (lf 123709085556937) (lf 974935)) (node (node (lf 3422724115) (lf 125358687682646) (lf 3422724115) (lf 3422724115)) (lf 12953460909) (lf 53332690034775) (lf 3211535)) (node (lf 972878685320454294) (lf 173727132581916) (lf 9003074085041039229124) (lf 3277139)) (node (lf 106113677910173) (lf 40136939708425) (lf 15906676941) (lf 123155503644696))) (node (node (node (lf 1207006482650996740) (lf 117660629778496) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 163834346455083) (lf 102157552558725185994768402) (lf 1007723)) (node (lf 46730922074117) (lf 29140413874196) (lf 140202699612375) (lf 3178785)) (node (lf 2214830101) (lf 106115288670369) (lf 135805726941383) (lf 3187075)) (node (lf 8265006124671624773784) (lf 8560262142083443769540) (lf 17114718383) (lf 123155772080156)))) (node (node (node (node (lf 1409359877) (lf 12215222326) (lf 1409359877) (lf 1409359877)) (lf 10773348921001831055364) (lf 1679437) (lf 1153051262549885104)) (node (node (lf 1187975) (lf 17046683715) (lf 1187975) (lf 1187975)) (lf 4228259887) (lf 9076770979996205891734) (lf 9445881521099734106334)) (node (lf 100615985504407) (lf 135252279746710) (lf 9445746397716005191888) (lf 3244349)) (node (lf 6375858207) (lf 46734412161093) (lf 15638257893) (lf 1695751))) (node (node (node (lf 1122439) (lf 13087703092) (lf 1122439) (lf 1122439)) (lf 100617059377319) (lf 647239) (lf 2056439)) (node (node (lf 5436088337) (lf 15301640271) (lf 5436088337) (lf 5436088337)) (lf 1369121227842846736) (lf 14832853203) (lf 3252619)) (node (lf 17593863946248) (lf 864792845495894168) (lf 15504007331) (lf 3162443)) (node (lf 35736342732825) (lf 1026932878448541828) (lf 16040960235) (lf 92369177608216))) (node (node (node (lf 92918464454789) (lf 12214501430) (lf 92918464454789) (lf 92918464454789)) (lf 468396903785332744) (lf 14027432081) (lf 8523800631)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 11879653521) (lf 53332690001951) (lf 3326223)) (node (lf 1269787) (lf 69823350956079) (lf 1099008066820260036) (lf 3318163)) (node (lf 123708011454623) (lf 57729796874249) (lf 1067481769849749676) (lf 92369446043676))) (node (node (node (lf 112710479126669) (lf 139650862661696) (lf 112710479126669) (lf 112710479126669)) (lf 15772000427) (lf 981902380672499858) (lf 17114816747)) (node (lf 46732801122309) (lf 16376070325) (lf 9371950412022486253726) (lf 3326241)) (node (lf 121506572230797) (lf 106115221553312) (lf 9076870068535266394278) (lf 10469212167)) (node (lf 1335331) (lf 8560262142083443769480) (lf 9372022478413690945710) (lf 11544100904))))) (node (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (lf 3615787041520735256611) (lf 876623) (lf 17248936145)) (node (node (lf 112711552966797) (lf 1695939) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292621) (lf 5704810516) (lf 1007725)) (node (lf 30238650343447) (lf 30239992635415) (lf 53332622835744) (lf 3227943)) (node (lf 990879889489084556) (lf 1153027619828400288) (lf 1908841) (lf 1409159))) (node (node (node (lf 4630683653) (lf 1409103) (lf 4630683653) (lf 4630683653)) (lf 56627600613411) (lf 14832771277) (lf 1007715)) (node (node (lf 1433735) (lf 117661166649416) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 119311441666201) (lf 1148555360443678942)) (node (lf 118209782210711) (lf 101717107974297) (lf 9445746396616225063072) (lf 3277119)) (node (lf 10671579287) (lf 55531042086981) (lf 128108608430249) (lf 14362001415))) (node (node (node (lf 22541666164741) (lf 117659824472116) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 1827023) (lf 1859795)) (node (node (lf 10805715081) (lf 17047347326) (lf 10805715081) (lf 10805715081)) (lf 106114751783081) (lf 123709890977949) (lf 3350935)) (node (lf 101715094462601) (lf 2048154) (lf 59930430971973) (lf 3342667)) (node (lf 53328528744465) (lf 98531217821735768159698950) (lf 1941613) (lf 10201096216))) (node (node (node (lf 92919001391241) (lf 139650191573046) (lf 92919001391241) (lf 92919001391241)) (lf 828759099802173576) (lf 8265082710607389065360) (lf 17114783959)) (node (lf 46730922074131) (lf 3557187603) (lf 105785658228184424664121374) (lf 3211543)) (node (lf 10671579283) (lf 11732696719620923834398) (lf 4353927054535982596134) (lf 3260781)) (node (lf 123705863938193) (lf 114912455614661) (lf 13503516619794991923246) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 11274977320) (lf 1204359) (lf 1204359)) (lf 55528088969251) (lf 1794253) (lf 17248886961)) (node (node (lf 385041) (lf 14362894422) (lf 385041) (lf 385041)) (lf 96768634470540) (lf 531476438915366982) (lf 69827243532351)) (node (lf 47832447049751) (lf 531458844581576726) (lf 141302345490653) (lf 3309867)) (node (lf 2214846487) (lf 680003) (lf 7047274569) (lf 12214919222))) (node (node (node (lf 13221601413) (lf 15033794656) (lf 13221601413) (lf 13221601413)) (lf 56628540137507) (lf 15906480325) (lf 811059)) (node (node (lf 927837191354318982) (lf 139651399532616) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 119311374549144) (lf 17248821441)) (node (lf 1253401) (lf 106115288703145) (lf 6778806307) (lf 3227973)) (node (lf 1318945) (lf 125907840344261) (lf 15638012073) (lf 15301640199))) (node (node (node (lf 40133852274697) (lf 139650057355316) (lf 40133852274697) (lf 40133852274697)) (lf 8486322024707295297670) (lf 53331750395921) (lf 2023543)) (node (node (lf 7674638256168252833928) (lf 15435874388) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 121510666272924) (lf 3326217)) (node (lf 119309428007049) (lf 532533) (lf 486445941139456036) (lf 3293521)) (node (lf 87046200935750735069642768) (lf 8486466157489704943750) (lf 15906726117) (lf 13892780056))) (node (node (node (lf 6198790635083801870468) (lf 12885549120) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123400) (lf 5704933395) (lf 16577650871)) (node (lf 29139004497941) (lf 1482805) (lf 140202833862871) (lf 3195163)) (node (lf 1286173) (lf 35738356162593) (lf 128108608413863) (lf 3309935)) (node (lf 123708011454617) (lf 128107668906183) (lf 16040943791) (lf 13892812828)))) (node (node (node (node (lf 1597603) (lf 126455112319016) (lf 1597603) (lf 1597603)) (lf 55528088969221) (lf 1794243) (lf 1071986469257216176)) (node (node (lf 647199) (lf 15302418532) (lf 647199) (lf 647199)) (lf 129754184654988) (lf 9076798002144061571270) (lf 572024230804963390)) (node (lf 87421443301523) (lf 101717107859607) (lf 123709890961569) (lf 3309873)) (node (lf 6375596059) (lf 1728707) (lf 7047258153) (lf 1105987))) (node (node (node (lf 188423) (lf 100067638165556) (lf 188423) (lf 188423)) (lf 96218610196643) (lf 8707854109071898083468) (lf 2056437)) (node (node (lf 3288473609) (lf 14362992726) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 6376087579) (lf 3195139)) (node (lf 18143619751945) (lf 864792845495992488) (lf 15772459235) (lf 3260743)) (node (lf 53328528793625) (lf 1026932878649893058) (lf 7315742819) (lf 17046683655))) (node (node (node (lf 79791760533807327459983364) (lf 109963377180726) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786647049) (lf 14027432137) (lf 974903)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 69825498701915) (lf 3244303)) (node (lf 972878684850667656) (lf 35738356211759) (lf 1099008067021611234) (lf 3162463)) (node (lf 123705863954589) (lf 44535120453641) (lf 15906676909) (lf 125354526933016))) (node (node (node (lf 86321394720901) (lf 123158187999296) (lf 86321394720901) (lf 86321394720901)) (lf 11745468587) (lf 14698602707) (lf 1007707)) (node (lf 46732801155093) (lf 1507509) (lf 140202699579551) (lf 3244321)) (node (lf 144131132739452940) (lf 141300197695665) (lf 135805726941351) (lf 3219847)) (node (lf 8265006124671624773776) (lf 7969930299079227113608) (lf 140203773485287) (lf 125354795368476)))) (node (node (node (node (lf 2483101701) (lf 12886310976) (lf 2483101701) (lf 2483101701)) (lf 10773348927598900822020) (lf 5436448837) (lf 1007735)) (node (node (lf 1302673) (lf 17047249022) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 9076798002144061472918) (lf 1153061709118619886)) (node (lf 118208171548823) (lf 1107986675685179542) (lf 8302034753247350751392) (lf 3277117)) (node (lf 3468267126628559306774) (lf 55530505183301) (lf 128108608659657) (lf 1105999))) (node (node (node (lf 1237127) (lf 109963242962996) (lf 1237127) (lf 1237127)) (lf 127005338443943) (lf 778319) (lf 2023651)) (node (node (lf 5436219409) (lf 15302516836) (lf 5436219409) (lf 5436219409)) (lf 1369129474381430800) (lf 16846135515) (lf 3260675)) (node (lf 17593863929864) (lf 864792845361676440) (lf 1876069) (lf 3195211)) (node (lf 53328528777241) (lf 1630279) (lf 15906726059) (lf 11543969816))) (node (node (node (lf 110510650499205) (lf 117659958689846) (lf 110510650499205) (lf 110510650499205)) (lf 468400752277372936) (lf 15101206729) (lf 7986798679)) (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (lf 12953460881) (lf 69825498701855) (lf 3178773)) (node (lf 1270064574955216914) (lf 69823350956063) (lf 1099008067021611204) (lf 3342687)) (node (lf 88521223381137) (lf 468418346611163204) (lf 1957999) (lf 11544002588))) (node (node (node (lf 112711552868493) (lf 13422362691) (lf 112711552868493) (lf 112711552868493)) (lf 11745452195) (lf 46734814781461) (lf 17114816731)) (node (lf 83417800140907063963435012) (lf 1999029) (lf 1843297) (lf 3178789)) (node (lf 121506840682637) (lf 140750441873584) (lf 8781695141208057757862) (lf 10470088732)) (node (lf 2617548835) (lf 8560262142083443753096) (lf 16040960233) (lf 98967321215016))))) (node (node (node (node (node (lf 1204357) (lf 109962437656616) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 12175328519692063703106) (lf 17248936113)) (node (node (lf 918828891648401540) (lf 688195) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304007577771) (lf 1761367) (lf 999532)) (node (lf 47830836387863) (lf 34638307581975) (lf 6510215200) (lf 3260711)) (node (lf 120956816408716) (lf 1597507) (lf 7047274597) (lf 12080021511))) (node (node (node (lf 4630814725) (lf 1695916) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 15906513101) (lf 1007699)) (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 123709622395033) (lf 17249067233)) (node (lf 6715326495144419672198) (lf 106115288719529) (lf 1859683) (lf 3350935)) (node (lf 14966579355) (lf 55531042021381) (lf 15638241481) (lf 14362402902))) (node (node (node (lf 40133852209157) (lf 123157382692916) (lf 40133852209157) (lf 40133852209157)) (lf 6715398561535624495238) (lf 1958095) (lf 1126035163149254866)) (node (node (lf 11879456905) (lf 14362001492) (lf 11879456905) (lf 11879456905)) (lf 11879702697) (lf 123709890863261) (lf 3178761)) (node (lf 119309428007063) (lf 16778608794) (lf 57731139018789) (lf 3178833)) (node (lf 53330676293657) (lf 127008023060679) (lf 7315742821) (lf 13087473688))) (node (node (node (lf 110511187435657) (lf 12885450816) (lf 110511187435657) (lf 110511187435657)) (lf 1044936280432255142) (lf 1728595) (lf 17114783927)) (node (lf 46731190509587) (lf 3691405347) (lf 105785658223678075989245982) (lf 3227927)) (node (lf 14698143899) (lf 1581121) (lf 4353900032388126785574) (lf 3211631)) (node (lf 123708011454621) (lf 119310502125765) (lf 13503584176538449985582) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (lf 55528894275619) (lf 1925325) (lf 15638077617)) (node (node (lf 647185) (lf 15033172035) (lf 647185) (lf 647185)) (lf 129754184655018) (lf 531476438915366934) (lf 69826438225983)) (node (lf 84022336846697872777953286) (lf 531454995955236886) (lf 123710025212065) (lf 3178801)) (node (lf 4228128799) (lf 811075) (lf 7047274537) (lf 12885426183))) (node (node (node (lf 107761535877253) (lf 15302230116) (lf 107761535877253) (lf 107761535877253)) (lf 56628540203047) (lf 13758931085) (lf 679987)) (node (node (lf 1187857) (lf 688207) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 123159866572952) (lf 141304291655872)) (node (lf 18143619768341) (lf 106115288703129) (lf 7181492323) (lf 3342661)) (node (lf 18144022470681) (lf 112713432342661) (lf 1049465172316979368) (lf 15301927012))) (node (node (node (lf 40134926016521) (lf 105565330604086) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 53331750363153) (lf 1040503)) (node (node (lf 1204243) (lf 17046683732) (lf 1204243) (lf 1204243)) (lf 11879686313) (lf 123160135041180) (lf 3195149)) (node (lf 828750302635278472) (lf 532509) (lf 468429893160960036) (lf 3342673)) (node (lf 87046201075363972919820304) (lf 1646665) (lf 15906726061) (lf 10201235480))) (node (node (node (lf 7379382255801213173892) (lf 13893107776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1044936280432255112) (lf 6107619411) (lf 2056315)) (node (lf 46731190542357) (lf 3557187605) (lf 123710025162911) (lf 3244315)) (node (lf 2214830107) (lf 4362477601) (lf 131407143526599) (lf 3342703)) (node (lf 123708011454609) (lf 119310502125705) (lf 17114718439) (lf 10469670940)))) (node (node (node (node (lf 873787397950718084) (lf 139649252048936) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275589) (lf 1925339) (lf 1153052362329948336)) (node (node (lf 647215) (lf 15435874371) (lf 647215) (lf 647215)) (lf 1433647) (lf 8191327264458147414166) (lf 572024230268092478)) (node (lf 100615582834835) (lf 101167352037526) (lf 141302345474209) (lf 3277107)) (node (lf 4228112407) (lf 1859779) (lf 57731139051561) (lf 1597575))) (node (node (node (lf 319495) (lf 105565196386356) (lf 319495) (lf 319495)) (lf 100616656707747) (lf 1695823) (lf 2007267)) (node (node (lf 5435957257) (lf 15033172047) (lf 5435957257) (lf 5435957257)) (lf 35737416622121) (lf 549490837693284378) (lf 3219847)) (node (lf 17593863946260) (lf 864792845495992472) (lf 15369789603) (lf 3293511)) (node (lf 53330676293663) (lf 918844288368394372) (lf 7315742763) (lf 17046757502))) (node (node (node (lf 79791760605864921497911300) (lf 12214460470) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 216195324652584968) (lf 15101206733) (lf 8523800679)) (node (node (lf 5570224147) (lf 139652339056726) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 53332690034719) (lf 3260687)) (node (lf 7969822190145161576584) (lf 35738356211743) (lf 1062977070778040516) (lf 3211615)) (node (lf 106113677910169) (lf 57729259986953) (lf 15906480301) (lf 126454038577176))) (node (node (node (lf 95117487743109) (lf 125357211287616) (lf 95117487743109) (lf 95117487743109)) (lf 11611234467) (lf 14430134419) (lf 8523833451)) (node (lf 46731190509573) (lf 16376070325) (lf 8265145767599913156766) (lf 3277089)) (node (lf 88521223397517) (lf 141300197695649) (lf 131407143297191) (lf 10200743943)) (node (lf 8265006124671624741008) (lf 8560226109437932765320) (lf 131407411994799) (lf 126454307012636)))) (node (node (node (node (lf 4630585349) (lf 1409091) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 7315529805) (lf 974947)) (node (node (lf 1433745) (lf 13422420040) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 9076798001593970114710) (lf 1153061709118619870)) (node (lf 118209782161559) (lf 135252212498582) (lf 9445746397716005191840) (lf 3309885)) (node (lf 10805829787) (lf 55531042054213) (lf 128108608659625) (lf 1695879))) (node (node (node (lf 1368199) (lf 12080242740) (lf 1368199) (lf 1368199)) (lf 127005875314855) (lf 909391) (lf 2023635)) (node (node (lf 9731940489) (lf 15435874383) (lf 9731940489) (lf 9731940489)) (lf 97318524526761) (lf 14832853147) (lf 3285391)) (node (lf 88520954929289) (lf 16845725851) (lf 59930162520133) (lf 3244363)) (node (lf 53328528777233) (lf 56630687899719) (lf 16040943787) (lf 98966247473176))) (node (node (node (lf 92919001325701) (lf 123157516910646) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277356552) (lf 123709085524113) (lf 7986798647)) (node (node (lf 115459056910483) (lf 126459138850916) (lf 115459056910483) (lf 115459056910483)) (lf 7084346957107568115856) (lf 69825364451415) (lf 3195157)) (node (lf 10671595675) (lf 69823216672815) (lf 1892455) (lf 3178861)) (node (lf 106113677893785) (lf 468414498119122952) (lf 69826438324327) (lf 98966515908636))) (node (node (node (lf 95118293049477) (lf 13423370312) (lf 95118293049477) (lf 95118293049477)) (lf 15772016811) (lf 5704925252) (lf 2089211)) (node (lf 83418980732527781374738436) (lf 1499191) (lf 53332689952801) (lf 3227941)) (node (lf 87971467575436) (lf 140750441873568) (lf 9076843046387410583718) (lf 11274616839)) (node (lf 3422871587) (lf 647245) (lf 17248936173) (lf 100066832859176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc32472c4d30a05 0xd5c473c48f0c5e 0x1242474c10d09b6 0x18b418548eb8212) (w 0x11fa476c22b0aca 0x79c1c048ef873e 0x7940ea80ac91e3 0x1b443b9870e91e7)) (q (w 0x1b0a47ac0990576 0x1cfa47bc0030d8a 0xc20386b90ee2 0x23ee080830c91f3) (w 0x1ae600186bb0d71 0x1ad435dc7750da5 0xdf247ec0030132 0x17542aa48ff865a))) (q (q (w 0x23b632f88ec9203 0xc2a481c3990905 0x7bc05649058456 0xb4c1c0490783b6) (w 0x242e103824c9213 0x1b6a486c0790199 0x1ce4362c0990d8a 0x243e03c82948db7)) (q (w 0x197c2b2862d061d 0x244e0af83449223 0x15c36887730d8d 0x11a424049158132) (w 0x180c3008554922f 0x24662c788aa8c07 0x106248dc34d1079 0x159248ec4c7098a)))) (q (q (q (w 0x1344348491f8456 0x248e26c85029243 0x24960d280db024d 0x249e299859f0af5) (w 0x1cf2494c1c10a05 0x26420386d30eea 0x24b60d3816a9257 0x9aa383c76b0e0d)) (q (w 0x2002497c5ab0662 0x2122498c32f0662 0x22c405649338b4e 0x161c2a749358f46) (w 0x11741fd49378a52 0x222644480169273 0x24ee1988333106d 0x9a2385c7750e15))) (q (q (w 0xb6440e493d8b56 0x1dd4376493f859e 0x25061e3857e8ddb 0x186a4a1c6650931) (w 0x1754169845d0d5a 0x251e2348482928b 0xfea4a4c2c50159 0xc5a4a5c4410886)) (q (w 0xb84185494d8476 0xfe24a8c655129f 0x254e00b83910726 0xbca4aac6670d39) (w 0x8d4134495785c2 0x256649b8876846b 0xc6c4adc63b0689 0x1cd63b5873492bb))))) (q (q (q (q (w 0x9ba4afc6670635 0x9dc1474961859e 0x259613a834292c7 0x1a524b3c19f0689) (w 0x57c4ae496989b2 0x25b60f0815092d7 0x12624b7c2770691 0x57c05649718c86)) (q (w 0x13b4332869e92e7 0x25de141834692eb 0x6124bcc15f0355 0x1cf4203497b8512) (w 0x25fe31b82fc92fb 0x127a4c0c2750159 0x9d44b94983878e 0x259448980ac930b))) (q (q (w 0x26262338498930f 0x21d24b6c4a712d9 0x261a4c5c1df03c2 0x1a524c6c63500f2) (w 0x1a5a4c7c6230c52 0x1ba30ec6990c3a 0x9a41958029017e 0x2dc1ee402984ce)) (q (w 0x11a4247406f87be 0x69c26084f88d2f 0x16cc2dc854a8d33 0x2d405983708b73) (w 0x7cc04e81f89323 0xd1426086a483e7 0x264e3ba86b483f3 0x101a4cac5290a99)))) (q (q (q (w 0x1ca2359c6b30e76 0x3ec1d5873b0ee6 0x19cc240847f080e 0x265e34386270cea) (w 0x266606482ab0159 0x266e16e82c90159 0x2b24cec6410d39 0x46c05642c7858e)) (q (w 0x13a423a8494933f 0x266c27886a29343 0x268e2f786630c32 0x1b724d2c11d0931) (w 0xc07f86b10ee6 0x26a606480ac934f 0x1dac39249ab8346 0xcbc17b49ad8dae))) (q (q (w 0x10624d8c649135f 0x96a4d9c4310b7a 0x5aa4dac22b0b22 0xd0c1a08683034a) (w 0x162c1158258936f 0xd401b830e9373 0x241632f89049377 0x19a41e3859d0afd)) (q (w 0x18942a649bd8a66 0x27061d88558937f 0x4e24e1c5d50aad 0x21414a49c580a2) (w 0x14a410f8566938f 0x101c35f87409393 0x1d0611b83188d7f 0x9924e5c5ad0c35)))))) (q (q (q (q (q (w 0xad41bd413f827e 0x273607a848284cb 0x15524e7c0850311 0xcac18d49d18b3e) (w 0x16ac2aa49d3823e 0x4f24eac6410c6a 0xe6424249d780a2 0x276e0de89d693b3)) (q (w 0x12124eec11f0635 0x18ac24149df873e 0x71c09b49e18a9e 0x279610f825893c7) (w 0x18ec4f3c11f0935 0x14a42a549e98c86 0x27b6234847e93d7 0x27be1e584af0935))) (q (q (w 0x219239fc73f080d 0xef42bc49f18caa 0x87c1de857e93e7 0x27de07789da93eb) (w 0xc624fcc59b0aa9 0x14a42b149fb847e 0x27fe369809893fb 0x177430b46b78d6e)) (q (w 0x280e0de85069403 0x281616882c10159 0xc32503c3bf0acd 0x972504c1090cc2) (w 0x8942b34a0b843e 0x283e3178480941b 0xe7c4f54a1185e6 0x284e109895693d7)))) (q (q (q (w 0x2856082810311f9 0x106250bc6270901 0xf1c4d085790a72 0x14bc29888f89433) (w 0x287631982f69437 0x287e234839f0905 0x2534510c101026d 0x289607a813c9447)) (q (w 0xbf2513c34d1099 0x1a041a24a298c92 0x28b650e831a9457 0x18e424c83ef093d) (w 0xd3443d4a2f8c66 0x28ce22783e09463 0x1fe251ac2e1061d 0x1d142034a3786a2))) (q (q (w 0x28ee19682f49473 0x126c24e847509f1 0x28fe193894c947b 0x12ec520c4330991) (w 0x15e2521c18302fe 0x26fa522c6630bde 0x12044dfc68705e2 0x1b2e3b886ca948f)) (q (w 0x72a524c06b04d9 0x1cb2525c0f501f2 0x1ac40014a4d8ee2 0x7740c446b18ee6) (w 0x19c434a4a4f80f2 0x294e314868694a3 0x295623784d30919 0x18dc2f785a10af5))))) (q (q (q (q (w 0x17c42bd4a578c66 0x29663198637047a 0x82252dc1610305 0x16fc1414a5d84ee) (w 0x29862998a4494bf 0x132e267840d0995 0x1192267c5a70aa5 0x184c30b85a7084a)) (q (w 0x1322531c0ad0be6 0x10542644a65882e 0x11a42484a678816 0x157431b855694d3) (w 0x29ae313847e8abb 0x29b622384410c31 0x1a86351863b0d41 0x1242351c0650199))) (q (q (w 0x2b2537c469077e 0xb5c4a44a71823a 0x1e042cc87989293 0x29d627886a094e7) (w 0x24644034a779336 0xe441c983f29233 0x16642c6881494f3 0x24743ed49199232)) (q (w 0x142c3504a7b900a 0x268e2f786ab1346 0x29f601f80410b01 0x110420985db0c21) (w 0x1aac53e89a30812 0x29122edc5ef0cc6 0x176c4d185330886 0x198c2f785a114fa)))) (q (q (q (w 0x111c22286a08bb7 0x12742ee89209347 0x19a41e385330af2 0x10ac21283f294fb) (w 0x17dc538849c94ff 0x286420c850b08be 0xf1c4d08a7f07f6 0x1252285c4a70cd2)) (q (w 0x29fc26484bb0972 0x17de2528669078e 0x132a4d0c5dd0d25 0x106250cc1df03da) (w 0x186430d84310b76 0x2a0611d831894e3 0x155a541c5a90ab9 0x242a542c42b0862))) (q (q (w 0x21dc49e828f04ea 0x1e4443c8587127e 0x142c2fb493d903a 0x149c2ab88768a17) (w 0x11fc31883990a8a 0x24f4285887308d2 0x21a433886870b8a 0x19542c2879110de)) (q (w 0x155a285c06b109e 0x12e435245458a66 0x117421284c90aaf 0x161449f85ef0c2a) (w 0x1062543c6630cfe 0x21a42f785cf0aae 0x198c33f881d10de 0x24f22abca870862))))))) (q (q (q (q (q (q (w 0x21e42c388770baa 0x1ac285887b0aae 0x142e42782e1103a 0x1a1c2abc5c50ab9) (w 0x151c313839910ee 0x3d44ab8481090a 0x213c2c2850b0f86 0x153417884808a17)) (q (w 0x171434386250c4e 0x151c2ea88768a8f 0x46424c4547903a 0x18ac23e854e927b) (w 0x2a2629f8630950f 0x2a1c523847f0d0a 0x189c3434a4785e2 0x121424085491517))) (q (q (w 0xb845238957151b 0x9ec1a14a8f8caa 0x1f8c26284191523 0x2a4e437886901f2) (w 0x2a4a54ac17b0691 0x131c26284190d02 0xd12549c86f10d2 0x2a662648a97897e)) (q (w 0x21dc2ae89d50856 0x151c40e8a93151e 0x213c28583510fc6 0x21dc1cc855c93ab) (w 0x1062549ca8f090a 0x27545494a9b8d02 0x16b4427850b0a8e 0xeac393872e8a17)))) (q (q (q (w 0x1a1c00184210d86 0x1214240862708da 0x2a3c4ab820b0422 0x151e433878f079e) (w 0x1cb43b887630b95 0x108431883ab0b6a 0x10c0aa472d88fa 0x1cbe187825b0202)) (q (w 0x87c11589bd10f1 0x11a443984a50e5e 0xbc4342872d08fe 0xb8432a8867079e) (w 0x151c07a87c301f6 0x19bc54c472f90ee 0x1cbc4cb86870836 0x1cbe4368867079e))) (q (q (w 0x9ec4cbc6810685 0x131c262841913ab 0x21bc434872f1527 0x151c07c87e3103a) (w 0x9e42e14547951e 0xec42aa80170c6a 0x1552397c5d51386 0x91c2bd89c38c66)) (q (w 0x1854161872f0022 0x132420c845d0bd2 0x2a12397c5330baa 0x163c43c85330b0a) (w 0xcd42a3859510ee 0x142c400884f05da 0x2a5e25e8a96950b 0x21bc4348a850e5e))))) (q (q (q (q (w 0x163c43c85850f22 0xcd42a3859510ee 0x142c400884f05da 0x74c1c0450b903a) (w 0x132c3d588dd14c6 0x186c536894508c2 0x151e16985d50b4e 0x241c397c5f30d41)) (q (w 0x129c19c4a638a1e 0x16b40f383850a46 0xb4c2228a6d0fda 0x5b42664a8588ba) (w 0x10242088a851533 0x2a760d68380950b 0x1fec41782131329 0x16142d685a70b8a))) (q (q (w 0x209c4108a710c2e 0x131448e85eb14ee 0x117441387851042 0x2a7e1a887e094ef) (w 0x2a862d085ef0c31 0xec3be896d0ef1 0x298c1c0496d807a 0xb4c07c80f512da)) (q (w 0x23c43fa4a638d5a 0xd4431386870a92 0x298c5088481090a 0xb4c27e86890a8e) (w 0x1ab41768a850d5a 0x298e1a887dc8a8f 0x151c2ed883114ee 0x29343b145478d5a)))) (q (q (q (w 0x14fc07d85cb0756 0x27b431884810842 0x266c1c045db88d2 0x20ac250852309de) (w 0x247434385b10bb6 0xf3c1a887dd03ce 0x208440f845d0d5a 0x193c33888270f0a)) (q (w 0x151c419881b05c2 0x15d42b8864694ef 0x133413484bb097a 0x1a42fd80cd00f2) (w 0x15c6218809f03de 0x15d653c83bb07f9 0x12f42b785730c8d 0x10453883cd0976))) (q (q (w 0xeea2b7c6190726 0x15bc1fb43bb8722 0x192c2ba84a10776 0x16b430d843105da) (w 0x4ac0d5456f88ba 0x241c05685230942 0x12fc25c82b10666 0x2c538826904de)) (q (w 0x15c42b78007000a 0x18644a2864b0b9e 0xbb454285ad0c36 0x4ae356845d05a6) (w 0xd1a28ac5150701 0x12e42918907055e 0x29e453884bd097e 0x117435686190a2a)))))) (q (q (q (q (q (w 0xb4c2d6812b0076 0x4ae17686ad150a 0x33421980790999 0x145653c8a70868f) (w 0xb4c3568a190701 0x15c62eb86168adf 0xbb42b9c33906f9 0x4ac2b782d30d5a)) (q (w 0xdea095c54714ee 0x15d616c85478666 0x118448649459432 0x194c32a885c921b) (w 0x102420884c894ef 0x5fc2f8897294f3 0x25ce2eb84330c2a 0x24344b983cd07ed))) (q (q (w 0x2a5c26484250856 0x25ce53c8a670996 0x10cc0bf89850521 0x29e42658a970992) (w 0x24344b98609150b 0x16d42ed49738996 0x11a4551c6870c62 0x1e343d3867105c2)) (q (w 0x1aa44b987950f6e 0xf3c2528a770702 0x25ce0958a1905a6 0x17da53bc2e11209) (w 0x10c426445f78b42 0x2a1654b8a85154b 0x8ac187810102a1 0x132c4868a84954f)))) (q (q (q (w 0x542554ca1905a6 0x28644b98aa9007a 0x19c455149738256 0x11a41c086a91066) (w 0x2a9c4184aa3903e 0x195417084a50bee 0x105c25e8976954f 0x10cc04384c90012)) (q (w 0x266c164815f02fe 0x2a9c4158aa305ba 0x206c3fd865505c2 0xf3c4a289730f0a) (w 0x28640958a790996 0x28641698a84928b 0x4ac4a2803b00ce 0x20bc32084ce92e7))) (q (q (w 0x163c13e8a8f0686 0x20c451780ad002e 0x17dc34c815f02c2 0x1aa40a2882b02fe) (w 0xf3c1c0837b1546 0x1fec0338a1914f2 0x10c421582e100d6 0xec54b84c90866)) (q (w 0x132c32a806114ce 0x25de109882e8bef 0x266c551c15f02fd 0x2a5c26484330bee) (w 0x251401d89731036 0x4ac53c84cb1432 0x251632789f08bef 0x25ce16981e31219))))) (q (q (q (q (w 0xd024f8c5c50d0d 0x74c0568aa784ea 0x132c53c8a8502f2 0x17bc4ce8a449553) (w 0x2aa401f8268933b 0x132c4b982d30b5a 0x2aa61698aa8948b 0x19c434385c50529)) (q (w 0x1aa40be8aa90f6e 0x291419c837d06f6 0x132c17682d312e6 0x15724b9c12b0bee) (w 0x17142a4882f0b4e 0x121431383990d0e 0x1ef407a89570902 0xce41bd4a459036))) (q (q (w 0xec55481e300d2 0x17dc52282d312e6 0x4ae176812b0996 0x17de26484bf02fd) (w 0x1b5a4b9c48b0acd 0x26b404c46d78ed6 0x5fa522c365135b 0x2aa60af8341050a)) (q (w 0x2aae20484110999 0x2ab633483c70939 0x1272557c22b1181 0x25b224bc4970c7e) (w 0x17d434e449d82da 0x4ae095850a8c7f 0x16142d48a8f10ed 0x132421283468a17)))) (q (q (q (w 0x1e445428a9700ca 0x7444c08290868f 0xd1c4c0c17d03ba 0x1e4453c86870b8a) (w 0x17542ae43478996 0xe641cf88771563 0x142c1a3862708fe 0x1e444878a84868f)) (q (w 0x17544c085d50996 0x20042cc8a8f10ee 0x132c3c88a79068e 0x142e0e88aa8868f) (w 0xd1c16a82c3015a 0xd1e265879114f2 0x260636887730de5 0x37a542c0990396))) (q (q (w 0x9dc00b80ad0242 0x1e40bd807f04ea 0x29e45338295051e 0x89c50a4ab38996) (w 0x82c512825d038a 0x24fc4008051138a 0x15742c28ab3056a 0xe8434388730b8a)) (q (w 0x119c31384690732 0x255c240848510ee 0xd1c3e180f513be 0x1e44427886b10ea) (w 0x4ac3c7886710da 0x1ba43b58712868f 0x9640278111057a 0x26ec115830f136a)))))))) (q (q (q (q (q (q (q (w 0x2a5c4e384c88e27 0x2ad611182049567 0x2a5c2648431138d 0x19a42c14ab78996) (w 0x134424b4ab98a66 0xb4c55b4abb8f4e 0x164c5474347868e 0x14041e8848c956f)) (q (w 0xd841af871287a3 0x1b0c393875c8e27 0x11b4235800309ce 0x284424082110416) (w 0x26064c080988ebb 0x2af635485ef0c25 0x8ac2b285b3080d 0x166c39388310e8a))) (q (q (w 0xe6c001855d0d86 0x18ac236846b0732 0x120424282110416 0x209440f878312ae) (w 0x171455b882f0caa 0x13641e84abf8b32 0x17da560c46913da 0x132c21583b7005a)) (q (w 0x1c4c48245f794ce 0x20c42cd855c8e27 0x3a417885f70e26 0x2adc41782e1157e) (w 0x171440e8a19025a 0x195456086710d0e 0x1fec4118599105a 0x20cc40e8a190a8e)))) (q (q (q (w 0x12e4520817e8bef 0x266c0af811d0356 0x2864265878514f2 0x20cc560882b0bee) (w 0x20b44118655103a 0x1c4e35483808bef 0x266a520c81d1432 0x2b1633f8ac39226)) (q (w 0x1e1453c85f71482 0x1fea2fbc4cb103a 0x17142ae85a9157e 0x20bc24086270d0e) (w 0x12141cc8823156e 0x17dc40d87bd01ea 0xd1e09583471036 0xa4a2fbca8708fd))) (q (q (w 0x29063408a950b9e 0x21bc1a88a930fc5 0xe0254ac34710d2 0x2afe1698ab78d5a) (w 0x2b1e27084df1255 0x82c236846b11f1 0x2b2650884810422 0x15be54a856f068d)) (q (w 0xe12565c1e7157d 0x2b3635685a90672 0x2b341478275120d 0x1fd42e2855d05a6) (w 0x189c1cc839f0d0e 0x1df407a8481090a 0xbb41a887b90fd2 0xd1c54a8acb1556))))) (q (q (q (q (w 0xe02095c56f0256 0x2b0c55b456f958a 0x24740f387850d02 0x20741a388271042) (w 0x16f41a143478256 0xd1c53145bd8d02 0x26cc14a412b8256 0xd0c54b82d500f2)) (q (w 0x29e4533867f130e 0x171455943478f22 0xd1c43d86710d0e 0xc6c285833c920f) (w 0xb5416180ad024a 0x21cc3368907127e 0x1e4453c82ed1582 0xd1c43d864f0256))) (q (q (w 0xabc2fd450b90ea 0x29c430b82910b42 0x132420784250866 0x241e53c8a67152e) (w 0x84c50882ef148d 0x10ac2ad88770b2a 0x190431a84bd0992 0x24fc16a8801130e)) (q (w 0x1714285886b120e 0x1abc3c88a790d0e 0xd1c43d864f0ce2 0xd1e07a8a1085df) (w 0x132421882d3138d 0x3d409b44bd952e 0x109421886168a17 0xbbe25e82ee920f)))) (q (q (q (w 0x2a4a25ec5eb0d39 0x291e177886f10d2 0xc5a478c6ad11e1 0x2b4533c03d007e) (w 0x2a4e08f849694e3 0xbbe1778acb148d 0xbbc523c3510fc5 0x2aae2ca8876952b)) (q (w 0x2864559c32906f5 0x2b06333831e956f 0x2b0e01e803f0f6e 0x133421884330529) (w 0x10cc1484acd952e 0xb4c5664acf8862 0x19b4092831a959b 0xbbc5668a9495a3))) (q (q (w 0x2a56194837e85df 0x10ac2ad4a199432 0x190431a89b30992 0x20bc1a28341152e) (w 0x5e43fd83470426 0xdf41c0832703ce 0x28643de88271042 0x166c09289ee9367)) (q (w 0x1204233899b0b4e 0x157448b882b0cda 0x2084264842b0862 0x20bc07a88270f0a) (w 0x27be3de83470426 0x2474515815f1335 0x1e144108a9713de 0x28664d98a19104e)))))) (q (q (q (q (q (w 0xb141bf81d314e1 0x28643fd832705ae 0x2b216bc8271366 0x6b40f181d31446) (w 0x12524d9c32706f6 0xf2c3488a1989a2 0x166c4198a23895e 0x1a1c2d986a90b4e)) (q (w 0x120433984670c42 0x245c415866d1592 0x106c21584310aba 0x209440f87830992) (w 0x3d441387851042 0x1ef41a38213105e 0x2a5c4d987fb0d5a 0x1e1455b87bd01ea))) (q (q (w 0x25aa4d9c2d7104e 0x209c1ba899b0236 0xb5e4d982d70f0a 0x2a5c4f782d90ff5) (w 0xba4b5c9b305ae 0x2b400b80c713b2 0x5841a182a70502 0x28ac340817b02be)) (q (w 0x1ef407a896b123a 0x1e1441089b305ae 0xbbc40e8a63104e 0x117428e412b8256) (w 0x1dd43b342d7894e 0xbbe20385e50e7a 0x243239ec4d10d29 0x11e406f490d80ce)))) (q (q (q (w 0x5c20c815f022a 0x9d413b827b015a 0xa5414789c700fe 0xd0208ac29500f2) (w 0x173c20c816312f6 0x261414644798bae 0x58c54d491d830a 0xa244b5c3410686)) (q (w 0x21408a891d12f7 0x4ac527491d923a 0x17b62f685c2930b 0x21a409589851239) (w 0xd0a48ec79110de 0x19bc1a1498584ee 0xa444d9c5c50d0e 0x2b413a834102ee))) (q (q (w 0x21bc48e81dd03a2 0x87c187491d8f22 0x11e408a49ef8202 0xb5416180ac822b) (w 0x1e4448e8aa91537 0xa144b54aa990de 0x74454d496b810a 0x21bc3c8891d1552)) (q (w 0x2aa63418344923b 0x5c20c8ab782c2 0xa5413b827b00fe 0x25ea566c28f138e) (w 0x2a2c240497b810a 0x21a456685c51517 0x1f0c07a879110de 0x6140af8a9a95a7))))) (q (q (q (q (w 0x2b5e3c8886f15ab 0xc2c281835f0eb9 0x82c1288875142a 0xb0c40088f30096) (w 0x21b4433878f059e 0x3d4170879110de 0x414084801d035a 0x1954512813712ae)) (q (w 0x25ac56b81ad01ea 0x21bc434812b15a6 0x291c427891d0f86 0x1dcc3af85ca8ebb) (w 0x62239dc4070e76 0x11e4566475f80f2 0x2b4e091831a88f3 0x4ac1a884790fc5))) (q (q (w 0x2b5e3c8886f10d2 0x261a56cc6710d0d 0x5c216802f018a 0xd140b181610832) (w 0x9dc56c887b0cfe 0x2b342e2897b051a 0x2b5c3c8886f10d2 0x25ee1a887e313aa)) (q (w 0xa42566c62d0a99 0x25ac56a4ad78bae 0x21a4437879112f6 0xcf418c496b8256) (w 0x261c15f82a90c76 0x25ac5234ad5815a 0xc7c130833c92d7 0x2b5431d81a10636)))) (q (q (q (w 0xbb448e80c9130e 0x25ec3ae879110de 0x1542130ca4712d6 0xe7c1ee475d873e) (w 0x25ae13a828e923b 0x293c0c1815f015a 0x45444e8ad90b8a 0x134435241158256)) (q (w 0xe04354811492f7 0x1654547411584c2 0x9e613c828e951f 0x294256ac0b704bd) (w 0x2b6e1b0830d0332 0x5a56ec22b04b5 0x60c03f816112c6 0x22f42ea8adf8312))) (q (q (w 0x22142a3880b151e 0x2b8e356852095c3 0x4545708ab310b1 0xa3a08ac2610256) (w 0x2b413a862713e2 0x60c240807902be 0x11e43e380f50312 0x294223cc1150256)) (q (w 0x1ad40014ae189a2 0x8f611e82b295cb 0x2b9e31e86330ab5 0x189c34385c515bd) (w 0x4ac07a88850902 0x45623c81150f9a 0x16cc2d3859b1445 0x11e6564855d0cda))))))) (q (q (q (q (q (q (w 0x1a921b1c9ad06c5 0x288e33389ad8cfe 0x1cb251bc713146d 0x96c315847f07a6) (w 0x1cb611585690aca 0x28de08a8a3704c1 0x1fda54fc655153d 0x16142cd85b3123e)) (q (w 0xe64210855d1592 0x1a1c24084850c56 0x255c10987f50baa 0x1fac3f2877b0ce2) (w 0x1c9c3b74ac986a2 0x89c08885e50dd6 0xc3448284d90b66 0x19c452886930616))) (q (q (w 0xc4c986e495bf 0xc3c10281111327 0xf7c02786b695d3 0xc3f483bd0d6a) (w 0x87c11189bd0afe 0x166c299866915d2 0x13643fb847d0fe2 0x16d4348872d0c62)) (q (w 0x1f943bd85b30b6e 0x26235bc7f50fd6 0x2d437486d78dae 0xc3c12c825b0222) (w 0x264210806e95d3 0x1dd43a286d3080e 0xef436186b50e4e 0x26f42bf80030fd2)))) (q (q (q (w 0x19a4574821f0446 0x1fdc3f8859b0a66 0x1a4439684d909aa 0x1fd43f587e50ef6) (w 0x1aec3b046b58d6e 0x107c05d85cb0132 0x1ad434785030a02 0xd7c3f5877b0d6e)) (q (w 0x26f44f78a7c8d6b 0x16cc34846b7894a 0x1adc3f884d90bb6 0x163c2cc87f70fd2) (w 0xbc456f86b50b0a 0x4b43438a8f0fea 0x1fac3f2877b0ce2 0x3ec1708adb06a2))) (q (q (w 0x1ab43f945db81d2 0x1f6c56483810bb6 0xd443f083510a8e 0x4541308a37153e) (w 0x1fd22edc2611566 0x17141cc85491506 0x2b243ed8ad9090a 0x255c1a887130ff2)) (q (w 0x123a35ac7b901ea 0x15e235bc4690212 0x1ad235dc669078e 0xd4408a82610bb6) (w 0x45454f83510fc2 0x1fc423c87f48d6b 0x84c2e284210732 0x1a1c242846708d2))))) (q (q (q (q (w 0x1f9c35684811422 0x3d43f587e50ef6 0x1fe432786710f72 0x176c08a87db0e26) (w 0x9841bd83270702 0x1fb2130c3510d6a 0x45608a826106a2 0x2492130c5290ac9)) (q (w 0x111434c4479807a 0x1a661578a5e8bb7 0x17ea1e5c3930795 0xe4c1e445fb888e) (w 0xf361c983cc8793 0x13ea27bc44509ed 0xe441dc44fb888a 0xed61c883b48773))) (q (q (w 0x13e223dc39508f5 0xfc12644f9888a 0x91e01f8246849b 0x92a124c03f0491) (w 0xab4485424b807e 0x49e01e81268d6b 0x1192094c03d0251 0xec03644658882)) (q (w 0x1c601d807080db 0x26aa1dbc391076d 0x111c4cc46c3888a 0x1cb62d18a588da7) (w 0x4423a2c6491201 0xd40894111806a 0xf0601c83c08227 0xf121e1c0390785)))) (q (q (q (w 0xcc02943c58072 0x156019805480a7 0xea202bc03300ad 0x10f427243a98712) (w 0x138e21e84e289cb 0x1792273c43d09cd 0xe241d545e5887e 0x114621c84508757)) (q (w 0x11ca2f3c43f0bcd 0xdc1184473871a 0x43e01a810e8463 0x24ba119c0370465) (w 0x161c4ca476180d6 0x15162cf85449217 0x2452492c80b14f5 0x1a0c0fc49158066))) (q (q (w 0x24be1c78a1a83f3 0x23a2177c43f05dd 0xd450a48e98cc2 0x14565368514932b) (w 0xa35ec6bd0005 0x1b5404c40038d82 0x1b4636880988d83 0xbaa04cc6d90131)) (q (w 0x1d0c20342eb8e2e 0x1b563a98472880f 0x1d52239c75108e5 0x1dcc36846d98ee6) (w 0x1b3e3ba86ce8da3 0x1c6236fc7750dbd 0x1dd439547178eea 0x1cae3ba8ae48e33)))))) (q (q (q (q (q (w 0x1cca3a1c77512f9 0x1dc437047338ee2 0x1b9e3b886e68dc3 0x1c1237fc7710dfd) (w 0x1dc423947058ee2 0x1d463b5876488e7 0x1cda35ec76b0d79 0x1d6c3a647378eb6)) (q (w 0x1be63ad86f88e9b 0x262001c75b0005 0x1d6c20340998eb6 0x1b3639386cc880f) (w 0x1bc2375c7270dd5 0x1c9c37d46f18e4e 0x1c8639387208df7 0x5a1cbc397002d))) (q (q (w 0x102c00b43918722 0xe561ca80168817 0x5a1c3c387002d 0x105400b43938726) (w 0x1c9e3c98016882b 0x5a3a9c883002d 0x21fc00b4755910a 0x1d9641080168eb7)) (q (w 0x5a3b5c805002d 0x225400b4771913a 0x1dd63f380168ee7 0x5a3c9c899002d) (w 0x20ec00b47e7911a 0x20864348016900b 0x5a41dc853002d 0x224400b47c78f8e)))) (q (q (q (w 0x4e0098418802f 0x1062005c00b0831 0x1e5c20c4015802a 0xf061c583c08833) (w 0xf121e1c38b0785 0x10ec1e043c58716 0xf0e21d83c28783 0x1d521e2c43b0789)) (q (w 0x110c1e547558f3e 0xf2622183c88797 0x1ad21e6c4430799 0x1e541c346b5807e) (w 0xe4e0208392870f 0x1d4a393c0310e4d 0x1e7c20c47538f3a 0x1d6e3cc875a8833))) (q (q (w 0x1daa3b2c7850ec9 0x1edc3b8476b8f02 0x1dce3d787728ee3 0x1e4a3bac77d0ee9) (w 0x1e9c3f3477d8f66 0x1e5e3d188888f27 0x20823d1c7891009 0x1e3441d47e78f22)) (q (w 0x1f1e3bc87c6900b 0x1ada00bc7ab002d 0x1aa42b746b78cc2 0x9ec00987e68adf) (w 0x9ec005886f04ee 0x172410d482190de 0x1ac435c86fd0e7e 0x9dc3aa80ac9077))))) (q (q (q (q (w 0x543b9475584ea 0x1e5a429c5d50b9e 0x9ec00588698026 0x105243fc8b104ee) (w 0x18f42c0488382d2 0xb84186457d8afa 0x1f6c10987f4910b 0x22360af83409113)) (q (w 0x14b43184891815a 0x28e435f86d511ee 0x224244ac4d509b2 0xd12448c2c105a2) (w 0x16c06648998cfe 0x25f633f8342913b 0x266634181670689 0xb8e17182e50d71))) (q (q (w 0xba4d5c1631551 0x118406649ef8512 0x19a41e54a1580ce 0x130a50dc4970932) (w 0x28de341816909d2 0xd12261c6830985 0x27540094a598c6a 0x9dc4cb801494bf)) (q (w 0xd0c13b8248932f 0xc5c18d863b0cd6 0x151e165854694f7 0xb04502811b14f5) (w 0x29f6194854706f6 0x2a0e1c3875311f9 0x2a3e46c85951021 0x17d633185f50af1)))) (q (q (q (w 0x15642aa842d076d 0x2aa61d08484953f 0x1a7a559c2231329 0x140a564c6b709a2) (w 0x89c5594adb89a2 0x21a600a88689567 0x2b7e00a80130ee9 0x15e4572c6450929)) (q (w 0x543b24ae9878e 0x1db42f24aeb8026 0x2c3f34aed8132 0x1e8a577c0150026) (w 0x2bc600a80130016 0x2baa579c46d0901 0x40c06c4aeb8016 0x11412d40d988da))) (q (q (w 0x4dc025899495eb 0x71409e4af7827a 0x13744954af98096 0xe7c4f04afb89aa) (w 0x14a42b34afd8b2e 0x2bfa580c22b15ff 0x2bfe32f822b0b16 0x2c0e36087330785)) (q (w 0x2bea4b4c65912d1 0x153a582c44f0896 0x3bc2404b07873e 0x2c00988049613) (w 0x1fca585c859002a 0x2bc20ddc1c70376 0x1acc3a34af19082 0x162c2a64b0d88a2))))))))) (q (q (q (q (q (q (q (q (w 0xd743604b0f8a52 0x17742bc4b1186b6 0xcc09c4b13877a 0x2c56f4b15806a) (w 0x2c5e2348b0895bf 0xc7a577c86f15dd 0x235258cc21f0202 0x2c4344b1b962e)) (q (w 0x2c7603c806c90d3 0x133a58fc4a10929 0x11ac24044cf875a 0x54009876a9643) (w 0xba591c80b0016 0xe3c3184b258732 0x10f43484b27871a 0x26040e74b29887e))) (q (q (w 0x63c0c88694839f 0x27fc579872a9303 0x264e4c981129657 0x2cb623584d5096d) (w 0x6cc597c199026d 0xae40e183709663 0x1d5e3ab84e29667 0x2cd61c683890905)) (q (w 0x97a59bcb2109c5 0x121259cc045004e 0x10f42824b3b8842 0x10742424b3d8872) (w 0x2d062288506967f 0xbe25a1c4d70a05 0xcc09d4b458642 0x14c42b34b47806a)))) (q (q (q (w 0x2d2e028825a9693 0x2d3612f813506e1 0x2d3e12c801d04b9 0x4f25a8c1bf0a0d) (w 0x4da5a9c04b0386 0x8342a64b55832e 0xd841af89fe96af 0x2d6e32a883496b3)) (q (w 0x1a5a5aec45d0a41 0x6e409e4b5f8ca6 0x115c2904b618096 0x21a6458886896c7) (w 0x199c5b2c3210631 0x2c6658c825c96cf 0x4da5b4c0850869 0x7f412e4b6b837a))) (q (q (w 0x1fc0174b6d84be 0x11410a825e96df 0x2dce1e0856696e3 0x87258ccb190275) (w 0x2acc1864b758dfa 0xc841bf4b778616 0x260e334898296f3 0x24aa5bdc4750c8d)) (q (w 0x2df645d88930f5a 0x2dfe58a8b351255 0x2e06299859d0aa9 0x2e0e2e289d90ab5) (w 0xeaa5abc52d16ad 0x275c09e8485008a 0x2e1e4dd878a970b 0x2e261c6838908fd))))) (q (q (q (q (w 0x14025c5c13104b5 0xf825c6c439087a 0x41409d4b8f80a2 0x17843494b91836a) (w 0x2e56235847e9727 0x9725cbc0b90279 0x1c5415e4b99857a 0x2db25cec0991737)) (q (w 0x2643958715057a 0x8544f04b9f93fe 0x192417b4ba1874e 0x2e96183825c9747) (w 0x1ae25d3c2d30229 0xc625d4c73f0a5a 0x2dd25d5c259043e 0x6344eb4b758d62))) (q (q (w 0x14bc3184bad938a 0x2ec6295854a975f 0x9625d9c29d05dd 0x18c25dac2a3053a) (w 0x6642814bb788da 0xcec17a4bb9831a 0x2ef623684829777 0x11425dfc2d1121d)) (q (w 0x71c283847f083a 0x1d1629987449783 0x1204247812f0a05 0x2f0e234865909b2) (w 0x2f162a5862b08fd 0x91a5e3c39f0b2e 0xb4c1c24bc98562 0x2c841cd892a870b)))) (q (q (q (w 0x2c4c3484bcb890a 0x1a42589c659091a 0x1a525e6c65909b2 0x19c45e7c3590cb6) (w 0x2f4e115825c97a3 0x15c616a845b0ae1 0x1caa5eac1090621 0x267a5ebc2e705d2)) (q (w 0xca418c831b048a 0x2f663148692933f 0x2f6e02280eb0279 0xf025eec45d07f9) (w 0x1ccc39f46db8db6 0xc325f0c3c117bf 0xb1a5f1c2e106b2 0x81c14142c785b6))) (q (q (w 0xb6e0b083448507 0x10d2141c2ad0505 0x1cc41e04be588aa 0x11b42b38be78e56) (w 0x4425f4c62108d2 0xc2c35e81970dd2 0x134450d4beb861e 0x14cc2bf4a1b8202)) (q (w 0x2fbe0e3837097db 0x2dda5f8c3bf0ac5 0x2c3a5f9c62f0c42 0xaac2fd4b0f8426) (w 0x1a42155c61b0c22 0x40424b4bf58cf2 0x2fe64c7830a97ef 0x152a5fdc4690919)))))) (q (q (q (q (q (w 0x18f44f34bfd8732 0x18943434bff8c8a 0x300e1df83e09803 0x1202087c0d1021d) (w 0x87c2b44c0588ce 0x30260de8502980f 0x11a4605c0f50901 0xd6c1ae892a981b)) (q (w 0x3046600854a981f 0x304e26d84d31255 0x24aa60ac1ad06f5 0x2f5c1874c17883a) (w 0x2e965d2813a9833 0x306e07280f30e55 0x4245374c1d8272 0x83447c4a6f8cbe))) (q (q (w 0x18bc2484c1f8b8e 0x308e5eb89fe9843 0x4e2612c1c70a05 0x88c47e4c2784a2) (w 0xefc24948fd844e 0x3c4071872a9853 0x1afc3ac84e69857 0x30be1678612985b)) (q (w 0x1412618c6291411 0x1a72619c0b70166 0x1a6a61ac5ef0cc6 0x298261bc4ed0d4e) (w 0x10bc1db4a618b36 0x151414a8c39805a 0x2f2435d4c3b8baa 0x21a5e4c533137a)))) (q (q (q (w 0x30f60c1817f0866 0x271a61fc1d30159 0xcb41334c41859e 0x78c61f4c4385b2) (w 0x1d162cd8744987f 0x1592107c20f0d71 0x1b02622c29d0532 0x141c28180bd0336)) (q (w 0x6840aa4c478536 0xd645284c4982b2 0x17e62fc869c9897 0x141a4cfc66b133d) (w 0x198c2fc4c4d82e6 0x14ae2958ba88bf3 0x152a5d4c4d50a05 0xbca627c4830c56))) (q (q (w 0x38e10982e501c6 0xc3a172c6a906f9 0x128c0934c27984e 0x13b4332849f092a) (w 0x541ca83930f26 0x2dea628c4190026 0x16025bdc67d0cca 0x160633485a5078e)) (q (w 0x2b7a4d4c19f1351 0x3b43e747ed8fda 0x31c1354adf81f2 0xac1dd4c5384ce) (w 0x315600482488057 0x160a2b6c56d0795 0x4a262bc57b07da 0xac1f94c59834a))))) (q (q (q (q (w 0x316e20484410886 0x317622384450d35 0x2d644ff84dd0d29 0x17cc34e4c5f8cb6) (w 0x12d625a815c98c3 0x1a921fcc3c707f1 0x178c3494c638d32 0x3162632c65706b6)) (q (w 0x11ec3234c5981b6 0x191e33f869c88f7 0x1f0a633c6710d21 0x31ae3df8c69869a) (w 0x13644b486270919 0xe741d188f898db 0x16242948a06873b 0x281e0b081868747))) (q (q (w 0x141a637c44f0a09 0x127a638c44f0392 0x277a639c4770246 0x2b440564c7581de) (w 0xf2602083c898ef 0xb1611d82c504cd 0x149c31589030ab1 0x2fb62cf8bec98f3)) (q (w 0x2f824fdc63d13f5 0x25025f0c4d909aa 0x250611f85a513f6 0xfb624f83ed0931) (w 0x31624a0c66b1281 0x19ac5f649fb8cda 0x18f44e14bed847e 0x5400987708c7b)))) (q (q (q (w 0x4245b549c3918a 0x31f631d834298f7 0x2c1a1a4c27b0691 0x54a583c5290b12) (w 0x308a63fc101035a 0x922611c04b008a 0x129c5ee4c81840e 0x231400589c297bb)) (q (w 0x1fc0b087709387 0xf2a641c1890306 0x1041e643cb8082 0x15b601f856c879b) (w 0x17d2575c82715d5 0x19b463945f58a72 0x28de23b8a3698e7 0x2cb2267c5d3099d))) (q (q (w 0x14cc4fc4b2d8cf2 0x279e33689e693f3 0x2a0261bc665186d 0x1aa46304c858cce) (w 0x316e62d894a990f 0x9e24f5c58913d5 0xba406c42798ba2 0x2f262ce8bc881b3)) (q (w 0x31024cec6631339 0xc9c1624c418bae 0x214e2eb8852858b 0x25025f0c43d17c1) (w 0x10f457d4941864e 0x2a0e3938a8295f7 0x2b1a644c6590d21 0x19845ea4ac7887a))))))) (q (q (q (q (q (q (w 0x2fce1c68bf297ab 0x239a47ec03711f9 0x10f460948e78cc2 0x31b632c8c6c9827) (w 0xe72582c43d1609 0xcc611439d8712 0x311e59e8c469847 0x2f2a5f4c62b17d1)) (q (w 0x2cd45954bcb966a 0x225621e88949657 0x2cd622184470af9 0x322e01f80410af9) (w 0x30ea06cc0e501b1 0xe2c5f04c3b859e 0x32360268a3297c3 0x22525f4c38d17d1))) (q (q (w 0x58c2614895964e 0x173c2f485c28987 0x196c5f14b2784f6 0x197c115830e97c7) (w 0x14ec52e4c8f85c2 0x32464c7890494bb 0xc6a649c1090789 0x17e41234c958652)) (q (w 0x15e4320853b12aa 0x1ae22fcc6630afa 0x4ea64bc2110416 0xd644304c9980a2) (w 0x1ba40894c9b91c2 0x78452d4c9d8dae 0x24f623b893c94b7 0x327e0f180750311)))) (q (q (q (w 0xa32650c1630689 0xd9c0954ca384ea 0x13142638b0a994b 0xd0c1408804994f) (w 0x9fc1a14ca985b6 0x216a656c6811957 0x12f2657c3670256 0x271c40d44bd8cf6)) (q (w 0x4ea658ca970992 0x32d60e28cb38096 0xdd456c85c51961 0x32c6657883505ea) (w 0x28e465bc72106a5 0x1a5415286909973 0x56c219817e9977 0x2cb62588b2d0992))) (q (q (w 0xb4c65ec07f0529 0x185a65fc5c51036 0x141c1488449055e 0xb4c0d68c3f02fa) (w 0x5f45968cb882fb 0x21442e485c71036 0xd9c3c6885910ae 0x216c56c85c502da)) (q (w 0x5f6657885f1962 0x5f4596ca2910c1 0x2b120beccaf106a 0x1322562c78d10b2) (w 0x17cc35084b9120e 0x2b143548381187e 0x1e3442c817d10ca 0x2a8a478c8f102fb))))) (q (q (q (q (w 0xb7456c8cbf010e 0x21643c6899b05a6 0x5f40f384c711e2 0x17ac53a408790ca) (w 0x329c478899b010e 0x1e3442c817d0d5a 0x5f60af8182810f 0x23c62c9839f189d)) (q (w 0x58c58586811951 0x175c2e78b0a920f 0x1fc483818294eb 0x21c40d8189010a) (w 0x5dc53a8290810f 0x241e13a834102c6 0x109e30c84270c25 0xbe253ac67f190d))) (q (q (w 0x329e1a28ac58c6a 0x266c61f89071035 0x21c42c878d03a6 0x241e05e8ad4810f) (w 0x1c0e39587030465 0x2e8256ac0e515e5 0x2b341794af381e6 0x58c341896e959b)) (q (w 0x29962078a6492df 0x32d409c8c2b13fd 0x18ac347848c9857 0x198448285670ad2) (w 0x32a62c8822b077e 0x1efa519c04f1465 0x21d2657c1c7069a 0xdc2658c847069a)))) (q (q (q (w 0x19c44b44caf995e 0x289e513887a997f 0x212c660c34d10f1 0x297611c8a5c9987) (w 0x265e4b78085132d 0x3316316861f0615 0x232a475c46911d5 0x822663c80d0b2a)) (q (w 0x332613b853b0486 0x2a6a665c12b10e1 0x9dc007828d111a 0x214c1494ccd932e) (w 0x25bc13b89970022 0x188c18448538012 0x4cc12e43098622 0xad44f243118612))) (q (q (w 0x92e154824a8c47 0x1ff24b7ca9b15ad 0x3d43ea4997869a 0x57c61e49e59196) (w 0x33340078009015a 0x2b5e322849e8013 0x1a9261ec66318b9 0x1114223867f0cc6)) (q (w 0x334656c88c4999f 0x333e46085c5199e 0x16b445089eb1161 0xba4081830e99a7) (w 0x335e31982fc99ab 0x231462ec67f18ba 0x202c587884115b2 0x333c2e2860919a6)))))) (q (q (q (q (q (w 0x1fb2304c5d5117a 0x1464289834f0312 0x53419d8a230d5e 0xe6462d83f705ea) (w 0x27ac2a588411142 0x11142048447161e 0x110c20884130882 0x162c458886f0a52)) (q (w 0x1fb2587c8bd1016 0x1a1c0c486271612 0x104c2048aa503ee 0x171420880a90142) (w 0x3342669c7cd1162 0x334e2e28cd30d4e 0x334a66cc34d1081 0x22841cc83f700d6))) (q (q (w 0x11042c389eb0a96 0x22f429485c50886 0x17542e28b0f1162 0xa261438a6d0512) (w 0x29b414486a919a1 0x333c2e282870c12 0x16a46214287904e 0x1826035894a8513)) (q (w 0xbd24a5c0d1061d 0x1aa44d14a6d8646 0x310e109825a961f 0x26ca667c5c515b1) (w 0x1a844624287850e 0x26ce22284470c9e 0x305626c8c150a05 0xca4668c66d13b9)))) (q (q (q (w 0x334c60a88b499a7 0xca430686a9118a 0xb4c4134cdb9172 0x336c66fc61719bb) (w 0x336e1438441088e 0x336c66fc6ad19bd 0x336e1438441088e 0xddc09b810114f5)) (q (w 0xb4c30b8115035a 0x1e7c0558441088e 0x3d4127886f050e 0xbd21bbc8b1104e) (w 0xddc4208a7b8642 0xdde4378cdb0f9a 0x26ba66dcbc31161 0x22d433485830c6e))) (q (q (w 0x110c223832f182a 0x127c23c834499c3 0x22d2671c443088a 0x19146718cdb99b6) (w 0x110c22385830c82 0x19163e68b0f118a 0x1f34322866919b5 0x191658788c519c2)) (q (w 0x30ac39c8c931465 0x3c45c888f711fa 0x1e6c21b805101c6 0x89c11582231102) (w 0x4544584c2b9426 0x1fb461587cd03be 0x19144208351104e 0x166c2d088bd1142))))) (q (q (q (q (w 0x1e7c10f822b1182 0x1044204858519ba 0x21bc1bb88590826 0x317c36f80fe8c8b) (w 0xc3c024804f01a2 0xb845098c4306a2 0x3fe338879b086e 0x452615c32f1829)) (q (w 0x324e41387ed03be 0x22f4450835101fe 0x104c204859b0b42 0x1954437879f0822) (w 0x159a07fc12d0b0a 0x22f429486310912 0x230465488a10b4e 0x2104170830f01fe))) (q (q (w 0x19544b4835f1856 0x2c3c46286710b0a 0x324a07fc86f19ba 0x104c20488b106a2) (w 0x1226437879f0822 0x11143198639093d 0xcbc17c8c2b8886 0x77c0b58ca69927)) (q (w 0xcbc649811906f6 0x3fc45a84891082 0x21642088cdd0152 0x4e207fc86f06ee) (w 0x308c5eb825b0046 0x32d41af836118be 0x1e6c21b830f0612 0x2be45ce44899102)))) (q (q (q (w 0x1e6c21b8023169e 0x1442d388a098bf 0x26541068b9f117a 0x1614440879b086e) (w 0x21025cfc103020a 0x2e7c57c82fd05e2 0x404615810518be 0x19c4244835f116a)) (q (w 0x16144378b0f118a 0x317e38782bc973f 0x96c12c804b1739 0x1e6c21b835f173e) (w 0x23143388489020a 0x16144378655161e 0x3fc3e6837710b2 0x168402888a0973b))) (q (q (w 0xbf44204b9f84ba 0x22d46158b9d129e 0x3fc3e684890202 0x195458788c50ce2) (w 0x1614437837710b2 0x3fc3e684890212 0x2c3c46286710c8a 0x216432a886f0b0a)) (q (w 0x337c45c40ff86ee 0xa1c220844701fe 0x28ec42040ff90de 0xe7c4ef893705e2) (w 0x2843aa828e86ef 0x22c2244c79f0152 0x2284405886f06ee 0x168c2d688bd1182)))))))) (q (q (q (q (q (q (q (w 0x3fe07f880b0b52 0x152412e83dd00a9 0x1ccc36583c5042a 0x1cfc6328bb50546) (w 0x2b642e485c715f6 0x25a434984d509fe 0x10dc1b581c714a2 0x19c432788810f36)) (q (w 0x191619282f486ef 0x17242e38afb0a05 0xddc1b8835b0d0e 0xad433888810f36) (w 0x2c3e61582fc86ef 0x2f0c65a88b50202 0x216432288b10f9a 0xddc0e4837106b2))) (q (q (w 0xad441382cf1016 0xddc51488bc86ef 0x8ac18443778b0a 0x1abc1bb8616973b) (w 0xa1c22084470d12 0xdde27e80ff06ce 0x3172615c2cf104d 0xcc40fb460d8c1a)) (q (w 0x12240b082f50306 0x1fb414a8a7900fe 0x104c204834f104e 0xa1c20880a90142) (w 0x231430684fd06ce 0x60c0a0833a8913 0x58417a863901be 0xa3c03f875505fa)))) (q (q (q (w 0x1e7c05480a1052a 0x209c3f68a2314f2 0x11142048447069e 0x12241b384110826) (w 0x13f41bb88c50c1a 0x23121bbc0ff050e 0x122632789b30d4e 0xc7c2d78b1f18b1)) (q (w 0x110c22284470b06 0x87c5cf82488c1b 0x1fc14a82b50c1a 0xd141a189850eaa) (w 0x18d431c864905b6 0x28417e86370c66 0xa1c3cf80ab0152 0x1f34191880b0b0a))) (q (q (w 0x209c3f682f5064a 0x10442098409069e 0x2a61bb88b901fe 0x138c2d68c031141) (w 0x2f405a87591016 0x2ecc49586bf0572 0x1a5434985b3053a 0xad430b86a7118a)) (q (w 0x1e6c21b8441088e 0x12242c282871102 0x2f4c405460d9172 0x26440e187cd0662) (w 0x1e6c21b82ef1256 0x7323cfc3711102 0x1e7c04682a317aa 0x1afc379875909c6))))) (q (q (q (q (w 0x1a5434985b30d66 0x138e1b88881086e 0x1bce46286a718b9 0x12242c2860d09c6) (w 0x202a271c8b905ea 0x19fc1988c3d155e 0x231418487cd0d4e 0x18364c0818d0366)) (q (w 0x1acc115870f0575 0x6642d98bb30612 0x1a9c46286950d26 0x18341b882b50c2e) (w 0x111c27180930116 0xa1c44084370882 0x22e45c82f50912 0x22f445088ef1161))) (q (q (w 0x160a271c5a90b5a 0x2304334860d95ca 0x404184821f0456 0x111422384a3092e) (w 0x137c379479f8886 0x202c19d879f116a 0x21641b384b309c6 0x138c52886f289c7)) (q (w 0x3fc24480a905ea 0x22a271c3771172 0x22f434384e30b92 0x2a442c834f1452) (w 0x268a045c0ff06ee 0x138e33888c50d4e 0x2314379c6a70d41 0x268e222844706b2)))) (q (q (q (w 0x21644d184e30115 0x3fc1bb88b90152 0x1b02045c0ff19b2 0xbe2054c0550d96) (w 0x111c4d640ff864a 0xd344208cd7088a 0x1844169886f0d5e 0xa1c22084470c2a)) (q (w 0x1e7a1bbc8270116 0x125c08f88591346 0x22c2271c443088a 0x202c27188b513da) (w 0x11041f986090732 0x27b2304c86f0886 0x22c445e879f873e 0x21bc1a688411452))) (q (q (w 0x202a304c6091142 0x22d441384e3059e 0x1852271c86f0c12 0x111c22082871856) (w 0x216614283428c13 0x210417e81890c6a 0xb7c1a7834d0fda 0x138c28c85130c12)) (q (w 0x10241bb86ad10de 0x104405580a10826 0xa1c04586110c2a 0x22f2050c4470882) (w 0xf7c1cc839f1562 0x87c59a88c1077e 0x2ae028859904ba 0x22043cd86bd05d5)))))) (q (q (q (q (q (w 0xdde1128ad505bf 0xb7c1fb80d31205 0x96412e820d0086 0x2dc4294863106ee) (w 0xb7e22184410b1e 0x15e40c4864110b1 0x144c16f88c10cd6 0x28a445e8c5b0a32)) (q (w 0x111c23480ab1142 0x231433882b50886 0x1224167880b0d4e 0x1044204834f0fda) (w 0x21bc1a688410826 0x2b5a055c2ff0d5a 0x111c59a8579062a 0xb7e3368443088a))) (q (q (w 0x27fa1bbc63905f9 0x70c48c8b6d1836 0x1444e2813b1302 0xddc24a84a11142) (w 0x23046328b0f0202 0x2ac45a866d05be 0x1e6c2218437088a 0x231433882b51102)) (q (w 0x1854167880b0d4e 0xd3442082f50912 0xa1c30886ad10de 0xcec45884470882) (w 0x1f341a6884105ea 0x1844356886f0142 0x111c0458615059e 0x2ae41382870882)))) (q (q (q (w 0x288c352833b1439 0x1abc1a688410cfe 0x111c16982cf10de 0x18540558827088a) (w 0x1104143808b0c22 0x124a045c0a1088e 0x81c12340a18202 0xa1e29682048157)) (q (w 0x1cfa16fc6cb00a9 0x5cc2404409992e 0x104e1098acc8823 0x10de19481df06f5) (w 0x110618c89fb062d 0x962221c1730a05 0x1fc0c344458542 0x12261df848c888f))) (q (q (w 0xe00187010431 0x151a271c2cb0229 0x23dc39c454783be 0x1c0633689d28c13) (w 0x4ea3cdc6e70225 0x314036425384a6 0x14e43408b268f9b 0xd441a687e28a73)) (q (w 0x209e1a6881c9017 0x21063f086610fe1 0xfe242cc5db0931 0x23ca1fcc063075e) (w 0x22c056486f8116 0x22060458986815b 0x266a450c08b1319 0x22c51e48b18116))))) (q (q (q (q (w 0x22e60458a9a916b 0x15ba45ec08b14e1 0x22c53e456f8116 0x5604580149183) (w 0x2812448c08b1121 0x22c52f48c58116 0x4e045801291e7 0xb1a005c08b0015)) (q (w 0x22c4cf42c78116 0x261e0458c3e9207 0x31424c6c08b18ed 0x22c4d4499b8116) (w 0x25260458948933f 0x214a4d1c08b1999 0x22c4b748538116 0x26045800892df))) (q (q (w 0x1fea045c5331201 0x31641a2490192ee 0x26ce10f83169353 0x1d6a4e9c64f1461) (w 0x302c43849fb802a 0xfd2502c621069a 0x1a9c34f4a1d8086 0x297e2f78c36947b)) (q (w 0xf1c2f785a10bf1 0x193c4674a718d52 0x54005877c94f3 0x17bc4aa4a7d8026) (w 0x242441849558d52 0x1402557c1ad1537 0x25545024acd88a2 0x1954502808715af)))) (q (q (q (w 0x2b0c4c34ae594f2 0x20c43548c871212 0x193c3268ae510c6 0x29e432a8651140a) (w 0xd4456b87e0940b 0x2b5e5028a790caa 0x2b5c572c3510fed 0x22a2502c651140a)) (q (w 0x281256bc5990b2a 0x1202502ca790cfe 0x281650280f50c42 0x4c0058015002d) (w 0x4c00a879294f3 0x1aac4ba4b0f8016 0x2c9e0b18a78963f 0x21c2043c0870fc1))) (q (q (w 0xd344394b35869a 0x2f565278880973f 0x23ba601c5b31765 0x7740ac4c2b8c42) (w 0x30f603380ac986f 0x1a82033c067186d 0x1f1a61bc5dd09a2 0x90c2bf4c3f8016)) (q (w 0x2f5633f8bd48487 0x243616a81dd1219 0x130a4cdc00b1335 0x543b94c51952e) (w 0x2b262dc00b0026 0x4c3e34c5d83ba 0x19f4279869a98ef 0x30be2d18c2e990f))))))) (q (q (q (q (q (q (w 0x324e0f481d70159 0xb6a653c42b0991 0x19ec31f4ca98cfe 0x193464a89d28c7f) (w 0x194c46b8945023e 0x274e3278a050fb2 0x333602c81dd02a1 0x57c0564cd99102)) (q (w 0x13142638b0e99b7 0x19ec33e801499bb 0x20745618bd499bf 0x21c409583510fc6) (w 0x28141a687c3109e 0x2f564e986550c9e 0x31de005801518ed 0x1f3a670c07b0311))) (q (q (w 0x57c4c388c5022a 0x19fc1a289651586 0xd9c1a887b90f7a 0x19543278a050f82) (w 0x23024e9cbd513a6 0xd443f8882b03be 0x281432689dc940b 0x194c5ea832914ce)) (q (w 0xd4404349d393a6 0x274e4e98bd50caa 0x14e1ef806f00a5 0x90a037c16101bd) (w 0x216406f42438a76 0xc6a42cc4770246 0x91418f4a058296 0x244c0564bd58cd6)))) (q (q (q (w 0x290a672cbd519c7 0x45c0b080df140a 0x32ec17786909487 0x8fc335831899cf) (w 0x1b72675c32b19d3 0xd343d146dd8d62 0x47c335831a99db 0x6dc2814cef8952)) (q (w 0x33ce1d0847e99e3 0x33d61cf85f713bd 0x2bc467bc42b005d 0x293c0bf8a65097e) (w 0x14672881900ea 0x622532c34d0f46 0x1e8c578808119ee 0x29943408683069a))) (q (q (w 0x19ac52184a9023e 0x29961a688189487 0x52c0a68a431346 0x84c67a4a4399de) (w 0x33de1c9849e99df 0x210a67cc07f0f2d 0x83435c4cfb869a 0x33d407380f719fb)) (q (w 0xd3c3ef4cff93be 0x290e5218d019016 0x6dc681c10f0901 0x10745ef4d0588d2) (w 0x140433b86790786 0x13644b48c6d13da 0xe453487a497bf 0x31b44454d07806a))))) (q (q (q (q (w 0x10ec5814d098716 0x342e26c8bfa9607 0x1ce43758d050a05 0x13646858b5f0786) (w 0xd3442688451086 0x4b452183cf094a 0x211a521c55f05fe 0x1cdc3844d05869a)) (q (w 0x3412119c233078a 0x325c12c47099486 0x18c414d82a108da 0x28e42f085b50d26) (w 0xf74024839b05c6 0x32ec26a84ff07c2 0x1b5c1e286710d0e 0x1bd437b86fb0e66))) (q (q (w 0x21b4243855f0396 0x17862cc88670f1e 0x178426e818f14a1 0x21d4435887b0952) (w 0x2db4119825c8bc3 0x23405c804f1466 0x21ac24385990bc2 0x21d42af82ff0952)) (q (w 0x1ce43758d02809f 0x342c5af83c3031a 0x129443984d908d2 0xbfc096804f079e) (w 0x13e43a887b0abe 0xc7c301803f1141 0x166c308861b0312 0x4ac28385c50892)))) (q (q (q (w 0x1abc41386710d0e 0x21dc299816d009e 0x21ac2cc887b19de 0x12a408f8a0510ea) (w 0x1c2440088370cd6 0x178626e85028467 0x8cc252892310e5 0x21ec4008837009e)) (q (w 0x21c40b6870910ea 0x1c2441b880b0e12 0x8ce0df8c6e809f 0x1a4a027cceb009d) (w 0x191402746038ce2 0x1bee1a787da809f 0x1fe2384c34f0fe5 0xd3c3ba4737869e))) (q (q (w 0x290e26c8b5e940b 0xc7c1a182ad0491 0xc7c103834298df 0x7243738b109a07) (w 0x245c5af8503021e 0x34365c6835d09b2 0x43a61ec03b1879 0x72436b84810dd2)) (q (w 0x18742f18503036e 0x343e21d846909b2 0x344601a80390925 0x344e3fb83bf0fd1) (w 0x5fa68acd0318dd 0x1bd40e54d1783a2 0x2ee408780bb0dce 0x43e48b85030a02)))))) (q (q (q (q (q (w 0xe3444584d90919 0xdac2814d198716 0x24aa68eca511a37 0x3f41cd80d3175e) (w 0x1b7c240847f0032 0x31cc4ff84670f46 0x134426a84dd093e 0x299463889a31a3a)) (q (w 0x129442183cb107a 0x5b4096866d023e 0x319441f88390f0e 0x210a5d7c84b0ce2) (w 0x2ebc4228cbf1a1a 0x4b41a68787109a 0x1fba5d7c04f05fe 0x2ebc6804d1f86a2))) (q (q (w 0x2ec5424baf9a0a 0x140c28089811a0b 0x293c0564d219976 0x1f9c4898965000a) (w 0x134424f8c730c86 0x21c41e5812b1a42 0x4b4336811f094a 0x268c338878f10da)) (q (w 0x13646904a4f8fc6 0x209c5278d2390e6 0x19c43c7886d025a 0x20dc43d887506a2) (w 0x170a027c04f175e 0xab464045c384f6 0x2ebe1a18319149f 0x1754692c8b90529)))) (q (q (q (w 0x277619289dc9a4f 0x1fc2027c645009d 0x19b44ee4d29869e 0x34ae26c8d1c93bb) (w 0x3482696c5df1609 0x2bea697c5030822 0x34c63498c650bbe 0x119c313873d093d)) (q (w 0x31760e88c5c8e7b 0x2112699c34d0fbd 0x34de26c8d35869a 0x211269ccb351085) (w 0xd34425883d1852 0x26cc2b34c299a6e 0xbd24d9c48d0c56 0xb340564d378656))) (q (q (w 0x11c406884909a77 0xc7c62a807088e3 0x29c04e81d102a2 0x47c33683cb116a) (w 0x15641cc847e80e3 0x34f6224850698ab 0x18418f82410f45 0x299269fc151187a)) (q (w 0x24cc42483b11562 0x9042b383930a52 0x774056831f043e 0x22d41de80411a7e) (w 0x1ff42c7866d10b2 0x157c0388325023e 0x32041a54241809e 0x27a424b85db063e))))) (q (q (q (q (w 0x47c336855f07e2 0xae415b86da8697 0x87c294825d0ace 0x119c62a831f1092) (w 0x1e1c4f38bff0c72 0x54402183cf107e 0xfc6192866d023e 0x185440c85d51091)) (q (w 0x15a415a85290bba 0xc7c10f825d0ace 0xd2c1f883bd07d6 0x62c0e881510086) (w 0x157c0388241014e 0xd343fe858f0cda 0x1c60278325023e 0x158c11285df11f1))) (q (q (w 0x3dc20e892f0ace 0xef4240847f01ce 0x134424c849708ce 0x7044948ba90a0e) (w 0x1ff42c780710fbe 0xd343c38839107e 0xc94027866d023e 0x1c669583251a6a)) (q (w 0x1a0c05384f90931 0x3452120c2490c86 0x19c469084d112e2 0x5b43c7886d0cda) (w 0x13640878b5e8493 0xbfc0b6824910e6 0x157c027812d148e 0x43e0388325106e)))) (q (q (w 0x40408f8a4310e5 0x3452038c071021e 0x268c336831f0482 0x90605e8504821f) (w 0xc941a680711085 0x47c087882680e3 0x13c09687e31a46 0x19c43c7886d0abe)) (w 0x1c4192883706a2 0xe3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163423802697231364241838096388),(4,783715956098834576),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(20,574464631271698236443915821190),(21,125358017388681),(39,76775054664260659010805878),(41,653663775507530689626870317060),(42,9740205143287027277828),(43,9740205152083120300036),(51,7969898764533234868369),(54,756688309946753156),(55,115459258237075),(56,345764107070236193553441262346570323255393),(67,106115086336028),(69,1099005867931246765),(76,14942214005766452543494),(80,680108421227929670),(84,1582206226354241226135316910358532),(85,819750801170038951),(86,95668115996806),(108,382836206641291283),(113,454892702174224403),(127,134152700993689),(136,10256777031044749778962),(137,10256777044239291965458),(138,53199119357142800555049013),(147,819742003801809042),(148,963857191877664914),(149,121501739647029),(159,55617081717386495095152791),(190,120957017776285),(221,1008892082800304153),(231,1947304459941199242945950717706246),(249,1008911880453062808),(252,140204243271899),(263,982954919004746136508650536964),(280,10847144912193109426215),(281,436900845800628241),(282,8560081979954259320968),(286,8781690607368437842089),(288,436900844190040081),(289,9076843046385531412643),(291,819750800968704162),(293,1035927981732987047),(294,1035927981531652258),(297,1807965588250882678806),(304,4353927054535982620710),(306,106115221422129),(316,1058471818326024355),(321,128654404575399),(323,3726467505962992566307),(324,1031430429688012966),(341,77380624464303882124443856),(354,1044941228704391337),(355,97318121750662),(363,8302034753246343725209),(365,16778502291),(367,14647039066893768007684),(369,14647012061241271173124),(370,140200686059696),(373,14757638481938244452370),(375,33551602663466231138893870),(388,34088551759894),(392,257510268550921167363929022489),(419,46732801245209),(420,137454725472410),(433,193137991266166129909121024006),(443,1728693),(450,1153027619828375712),(451,89070240825411),(456,887298196832829572),(457,109412279795844),(458,950348591616016516),(459,1022406185653944452),(462,2150185509078721673959301611405318),(465,4353895527688249614374),(468,11953868503918762827780),(469,11953940561512800755716),(474,125358017413317),(475,112163609419908),(476,125357748953220),(477,125358017388676),(480,179226167279687),(481,179227241021511),(482,179227241136199),(484,14362935495),(485,15436677319),(486,15436792007),(488,35666890770368059539005509),(502,74357535088955371766227094),(508,574474001664461018863875989637),(515,14942340130748496445506),(516,17614096554156082120614530692296097798),(517,923326993851793540),(520,46734747377693),(521,3984965149811403989012),(522,986377388634980484),(524,128657491853447),(531,1153052362061488304),(539,869295345208893593),(544,828762947891454104),(545,53332622417941),(546,3837206520499544596516),(547,990887036314665093),(552,1513254010118275088),(562,1008921229187940496),(568,531472589483319315),(569,14647120165776485146642),(572,100065961246871),(573,75566940623001157042356370),(580,4353895523839958990921),(587,999917878962077846),(590,1013420427614150680),(602,1270067323734286354),(606,140754603131115),(609,999920078253867165),(613,15034196124),(615,1099004218328064201),(625,477897147441575265350059556917),(626,12913288357932669026334),(627,12913288357382577635358),(635,1008928926708973726),(636,1144037465621479582),(637,1144036915530088606),(645,382835107532316694),(650,633895425966095133300089233584),(661,2048768509300306193827614299308036),(668,15772475565),(674,1062976521021980841),(675,869289847180992665),(683,127558718357613),(686,129757943210180),(694,128106528039079),(695,1148524018590261382),(696,1153052360249286801),(697,77378373718302819108585624),(698,106114214789273),(702,1071984270166769830),(704,8781690628810659405990),(732,499958389490360388),(734,1941739),(737,9224444023324234498221),(749,139653010940059),(752,69825498185759),(754,1648378493627318318),(755,1648386740300103726),(758,9224435015574619545770),(762,1148547113166889158),(763,3837377677627759034389),(764,77380661366798129219289256),(765,1144045712696983726),(769,69826908110910),(772,12064467880474358890500),(774,609138438938069845619039060134),(782,69826371108926),(785,797228950245154852),(798,135805525623013),(799,1153061708850094311),(802,12282405017),(803,140754603131118),(843,531476438915391510),(844,131403183644834),(848,140754603065566),(849,62870636635070971071570060),(856,14351864145614343290884),(857,14352044320389790793794),(858,126456052408487),(859,423386199433338905),(860,14647012050793696116740),(861,8781695141208057897161),(862,14794586003383372529668),(863,14794766178158820032578),(864,14610172612439680614406),(865,1004400035360940166),(866,15089787958356128956422),(869,3252489),(870,3350793),(871,3219725),(872,14351918195407746891782),(873,1076457628526428294),(874,14757800630218742456338),(875,14794640053176776130566),(876,3187039),(878,10219793473103403728900),(879,3219733),(880,3252501),(883,3252503),(885,3350807),(886,3219739),(888,3350811),(889,140203706294494),(892,3318049),(893,92369446248488),(895,3252517),(896,118209782292633),(897,2068969203979851894350259825983492),(898,3252519),(899,3285287),(900,123155772080193),(901,3219755),(905,140200685994144),(907,3219773),(908,3219781),(912,3350845),(915,89070240825351),(917,14499438098204019703812),(918,134705677983913),(919,140754602934447),(921,3252551),(922,3285319),(923,139648446742593),(925,32947139744651717431099458),(926,609131486396797644528505479230),(927,14610298737421724516418),(928,1107986675685204131),(929,14499618272979467206722),(930,127008962420909),(934,3318097),(936,3285357),(937,89070240825423),(938,52292351196454935610835076),(939,14462679751585358856222),(941,900808995714924616),(942,3984965149813551734820),(943,990887036516016273),(944,8449514108801221181593),(946,94568872820868),(949,756693807639068712),(952,1144003375592931454),(953,1026909785281298532),(954,729668911339962396),(958,1035916984536039526),(969,963859390498111574),(971,89070240825428),(973,14647102133782165250066),(975,55531176370249),(977,810737003167514676),(995,729666712316706840),(998,756693258285949060),(1011,864780198695960640),(1014,1053962173263609884),(1026,819744202422255670),(1029,12886179893),(1040,8043699256026075586624),(1043,12886310965),(1053,148380726074083323128878091581093799051268),(1056,963870386285371420),(1065,95118695833700),(1068,76775866352538295909933203),(1076,128657491853396),(1079,1013405584475791494),(1087,981896880564035668),(1088,1125995025135698054),(1089,986377389238960260),(1090,531458844581601302),(1092,8412471988114417819676),(1094,11409809565),(1096,7121240444705097097350),(1098,11602029752402043787644045980056605914803732529156),(1100,2089114),(1102,62870636635070970534658181),(1104,1103477026998820998),(1112,106114751643782),(1116,97318390186118),(1118,828762948428349584),(1120,7121267466302190198918),(1122,869292046472691846),(1138,53332421566496),(1139,423386197889835030),(1140,436896996973273119),(1141,4353823461296977666073),(1142,4058752127206357917737),(1143,55531042127945),(1144,486444290798067732),(1145,119860459053203),(1146,23575861470592067547824134),(1147,15089733908562725355524),(1148,2150158270771006118228631549427716),(1149,680108419080183858),(1150,1582191373794258791636246970105860),(1151,1153027619627073705),(1152,1026915284315185189),(1153,8523265057397478129798),(1154,463904850171019305),(1155,468418894219214865),(1156,140750441783456),(1157,59380540940324),(1158,905318643394617489),(1159,1062946280693801105),(1160,4058752127205888016406),(1161,16778518685),(1162,193140408490553001469529890820),(1163,5839167508),(1164,126457260343401),(1165,109963242963009),(1166,3837377677628564643910),(1167,35667370430758769427669033),(1168,1004372544080232558),(1169,69825498636320),(1170,8634089657919538003996),(1171,9076870067985375895718),(1173,2150158270771006118235229424582662),(1174,1004422574141300882),(1176,833265447134036008),(1177,1049449226176331828),(1178,95668115996756),(1179,56631627382820),(1180,8560302678878136615048),(1181,833258850064269364),(1182,9076798002144061104275),(1183,11879653440),(1184,8523364146487569604777),(1185,9408839395470833500310),(1186,17047142519),(1187,47834460618772),(1188,869292046204256390),(1189,4353679326865300561939),(1190,828762948495548566),(1191,531458844581601318),(1192,34088551882790),(1193,574469467638996418572978274436),(1194,1148555359436677303),(1195,30240126828564),(1196,8412580045369423429668),(1197,2023578),(1198,101167351939222),(1199,140200082071702),(1200,1044936280230928520),(1201,129754184655011),(1202,16778649773),(1203,16778535071),(1204,572024229395619902),(1205,129754184671405),(1206,1013420426136879128),(1207,7563944286425543966854),(1209,292185285143130409415026720791),(1210,1153061709118447831),(1211,1026915276597567525),(1212,999887088878067862),(1213,1148555360443678815),(1214,2089130),(1215,1859765),(1216,572024230804463647),(1217,8523395679382683590806),(1218,16778633379),(1219,869290396399935622),(1220,9076798002144061079635),(1221,725165861937872960),(1222,7932928714643535429766),(1223,69825297104947),(1224,35738288791561),(1225,1744450650320982405170890815881220),(1226,1582191373794443236556237485244420),(1227,98967321321512),(1228,1794207),(1229,631420150498008126055739801686),(1230,1153061707910537414),(1231,797232802361991302),(1232,1076430138118160446),(1233,11611168925),(1234,74357129233564152391524505),(1235,1703885825068828578298268649308164),(1236,137453316014231),(1237,1794205),(1238,140204243271902),(1239,134153372082329),(1240,125907034874009),(1241,3732416498465357942767889226063942),(1242,3800358072196287201288),(1243,93468958580882),(1244,3800484172986323378212),(1245,64874877435911),(1246,1040457422434017446),(1247,486445941139087381),(1248,9003056068993060774021),(1249,1144042962843959422),(1250,328785314464317460),(1251,1062962223813861533),(1252,6161744002556537643078),(1253,9445795929614049476777),(1254,382851052867067929),(1255,990904629574500509),(1256,9003074084491283415209),(1257,974901),(1258,1925293),(1259,328785314934104084),(1260,13221142548),(1261,3578997135614385790996),(1262,118209782390937),(1263,55531042054164),(1264,3837377677627759034388),(1265,436884899660742676),(1266,1026904284635504661),(1269,486445391383535689),(1270,5839167556),(1271,8744639491584524615813),(1272,1941626),(1273,9076870068535266394183),(1274,9076843046387409543207),(1275,3579051196402905620505),(1276,134156258173157),(1277,70730204146716229030150216),(1278,4353927054535982620742),(1279,14462598659850004201478),(1280,1153051260939010159),(1281,53331682893849),(1282,729668911339962433),(1283,120956816351372),(1284,391847256133091353),(1285,752158315597078536),(1286,35667149065323534627446819),(1287,5704671252),(1288,46732801245204),(1289,454893802491289620),(1290,7416383839136856023180),(1291,8255086612),(1292,9076770979996205891679),(1293,65289927305007552445276183),(1294,7969930299079227113481),(1295,454911396825079828),(1296,83015275585556),(1297,140203706269879),(1298,382835107532316680),(1299,139650863104126),(1300,1876149),(1301,1925274),(1302,101167352160406),(1303,9039904513445946638473),(1304,139650862661685),(1305,3837359656632314044433),(1306,531454996156563478),(1307,1013430877136019603),(1308,15053020595190753755202),(1309,12953493673),(1310,1148555360443572446),(1311,869295345141883030),(1312,1058467420078162077),(1314,311984466314865308045613858822),(1316,70125113957525223174881433),(1317,713079154663467799570886598672),(1318,3252549),(1319,126455314186407),(1320,69826907979838),(1321,884787),(1322,531478088451285062),(1323,1148552610657673382),(1324,2007194),(1325,1013430872974762131),(1326,127005204226211),(1327,1148555359436939479),(1328,140203236565190),(1329,11544002613),(1330,12081004609),(1331,12349530247),(1332,531472590490353686),(1333,8255086660),(1334,12282405033),(1335,3800421139085892444185),(1336,9408879927316784357544),(1337,109962438172777),(1338,140204242903215),(1339,463904850171043881),(1340,1053965472738410592),(1341,12953510069),(1342,1053968771273293926),(1343,8560284664479895593158),(1344,1107986675685253289),(1345,3286111874179291240596150509764612),(1346,1582186419313723367543556622385158),(1347,3837377677628765667349),(1348,36876591420795475506798642),(1349,7248453652),(1350,55531041759252),(1351,1026943871617933408),(1352,16779141293),(1353,8191327264457341984921),(1354,1153027619761160345),(1355,1810651),(1356,121510666272797),(1357,1153047961397362790),(1358,140750441807905),(1359,9003056068993060765828),(1360,9445881510651823202480),(1361,87971601817740),(1362,130307162087642),(1363,11745468570),(1364,46734143291397),(1365,1026926275203694633),(1366,8523395679932774949014),(1367,1153047961396887585),(1368,127558718357677),(1369,1582191373794258791633498526580740),(1370,29620711947609596695445539),(1371,14698127507),(1372,8781690636508180562086),(1373,7969885235041178214486),(1374,9408902454662783312048),(1375,123708011552928),(1376,140200014823574),(1377,12282028158),(1378,16845832373),(1379,2576128491667288936085706539925510),(1380,633902378359595103555808583705),(1381,123708011552925),(1382,12396648918378820993040),(1383,995408229403304106),(1384,118209849516191),(1385,1108003718182658195),(1386,5704458259),(1387,125357748199465),(1388,1040492),(1389,14966071328),(1390,3837386668332527419400),(1391,83566440718357),(1392,122604070289470),(1393,8302034753246813757600),(1394,126454307012661),(1395,135805525598404),(1396,609138438975003869461706629321),(1397,128657491853484),(1398,274854729019061305799199555590),(1399,1053962173263904832),(1400,1053962173263806516),(1401,3837377677625947004933),(1402,3837107435809445978117),(1403,12961311734124079252163651856108781572),(1404,436871705521192977),(1405,2576128492272046993798200480104454),(1406,3726625148992582090772),(1407,463926291654434857),(1408,35667149065325183895003177),(1409,30830265051100522454581254),(1410,2576128492272047016320048250077190),(1411,463926292661215268),(1412,46734747344921),(1413,1053962173263822902),(1414,262470492148165809933201719312),(1415,1053962173935091798),(1416,119688341966159519812812806),(1417,4990047236500343923828957760905298),(1418,1677885447),(1419,47834460299289),(1420,609121811521793427190948503560),(1421,8486466100307448537113),(1422,52292240511490192059736196),(1423,1148555359034204353),(1424,6107602964),(1425,1053962173263708200),(1426,76974941839429),(1427,8634085144973324542048),(1428,69827176611919),(1429,1724197948860421944642633392504836),(1430,100067705651254),(1431,427859558866821140),(1432,427877700808679444),(1433,292768063391211537),(1434,12885590069),(1435,105784551419031454325391380),(1436,3837233542096906035205),(1437,59929088598036),(1438,6510207008),(1439,46734680629268),(1440,12396648908482947579920),(1441,53332421115935),(1442,134153372098741),(1443,2147688455),(1444,4353900032386247475235),(1445,3837251552646923583513),(1446,257511175503540295367609491477),(1447,468400752277372933),(1448,53331682893841),(1449,292756517445337105),(1450,283744370790965268),(1451,486445941138989091),(1452,118479416146543790589607942),(1453,100067638698036),(1454,9445746397716005068960),(1455,51682885672982),(1456,184663529318678545),(1457,9445746397716005101728),(1458,1107991623487627430),(1459,1148524020133961894),(1460,71334740861516989100040349),(1461,436865108451442708),(1462,468400752277348360),(1463,882800645257625733),(1464,3837377657284981891077),(1465,807172572763133262769930436646),(1466,247607957051727731906119254020),(1467,19607695129203419520865495694713159684),(1468,1153027619761332384),(1469,1148552060566462679),(1470,564532698138107373520033136656),(1471,17614096571487847502423012084151386128),(1472,1099008066954502345),(1473,9003042556537058533396),(1474,802215371738705572508440141844),(1475,100063477383175),(1476,696387),(1477,31433584114150981452881941),(1478,794703),(1479,3837283095438648746009),(1480,436879402505281544),(1481,4686022498755132506159),(1482,6107603012),(1483,220690126978818056),(1484,752698978318211617057430175752),(1485,1819489437118480400),(1486,463904850170945558),(1487,117660629778485),(1488,3837377677625946963973),(1489,15369437365),(1490,257510570782376071020819980296),(1491,58337054090504974547550261),(1492,69825498669088),(1493,74355727132334728994431012),(1494,328785314866995220),(1495,9224480048819295674536),(1496,486447590608248900),(1497,33551602663466231138893873),(1498,499956736397221924),(1499,4501537032622934736915),(1500,6509813783),(1501,864791196161343640),(1502,46733807747091),(1503,1062955626542637201),(1504,831925025987217026776547139600),(1505,572010484829167641),(1506,486445941139349572),(1507,486444290798067753),(1508,69823915659915026832359586),(1509,2150145891370502493887248864509958),(1510,572024230268117079),(1511,572024229194113079),(1512,69825297129527),(1513,3837386668332997222408),(1514,127005875363990),(1515,14499438109751106387972),(1516,572022031244574771),(1517,184665178854596613),(1518,8560302670631463493768),(1519,2576118588751437603389817395626046),(1520,38387305919409498479984711),(1521,571992890495377430),(1522,8707854107422362206348),(1523,212947450041573385342862540804),(1524,2109625640120602663034315274764292),(1525,160627567726412864958653021312499385942020),(1526,1040457421293019305),(1527,436884902143983641),(1528,35667370430758769427931209),(1529,205521622862499596563317391364),(1530,572022031244836955),(1531,999917878962077719),(1532,4686004471159463534630),(1533,531476438915391558),(1534,887268507200036962),(1536,884835),(1537,33551713343930673396203569),(1538,14160666644),(1539,6161744005855139651654),(1540,53332622417945),(1541,46734747541529),(1542,47834460495897),(1543,21103644591356310488466182758950109190),(1544,59380608049220),(1545,2150175607069896720337866078683142),(1546,7121271971548869959767),(1547,17614096561584326929975633642000613382),(1548,973056536625205464232729034756),(1549,118780098020886115820675078),(1550,973046562987099060803037364230),(1551,148379895306585960579731324446134734209028),(1552,531472589483565078),(1553,1582191373794627758048966672064521),(1554,53332622712857),(1555,292170473846228521325665894420),(1556,4665484107629630720885549167026198),(1557,65427720544329),(1558,2555846082063747991168796903096350),(1559,9445804952208480247977),(1560,553990587083579417),(1561,53332622319625),(1562,140754603163879),(1563,140754602025055),(1564,13423386765),(1565,1040457421427155113),(1566,905319193217540233),(1567,70730204146695338711990296),(1568,112711553065117),(1569,3837377660033761067016),(1570,4353900032388126613551),(1571,14610258190179724689414),(1572,972878685253345416),(1573,572022030170857527),(1574,53331682893845),(1575,3984965149813551693844),(1576,122060489244829),(1577,1044936279962468497),(1579,74357719596934553291792550),(1580,117658147291287),(1581,1053967671761666148),(1582,783714856385847430),(1583,1747431843080552464),(1584,1153061709118619823),(1585,77078245480477030331277474),(1586,572024229798092847),(1587,69826908110942),(1588,105563317248024),(1589,105565197107224),(1590,572010484829044798),(1591,75566940559927119403303062),(1592,53331213426705),(1593,999917328065290387),(1594,454910296507785241),(1595,1053962173263577112),(1596,9003056068984536997908),(1597,3579060193705750372372),(1598,2023594),(1599,972878684849709079),(1601,76774906892133191512203390),(1602,1148519072331587753),(1603,9445881518900173824215),(1604,572024230268092503),(1605,130857454854279),(1606,3837359656632313913361),(1607,463901001746030614),(1608,4685936917165052977193),(1609,869290396399902854),(1610,1107991623487398038),(1611,119988322805682997972582406),(1612,328785314934104086),(1613,9371972910221762240575),(1614,1744480360882367976155257424183302),(1615,990898031430869125),(1616,16779010205),(1617,96768768712844),(1618,121508987576373),(1619,123160135155909),(1620,17114046611),(1621,16779141295),(1622,1925295),(1623,6641512467009475428400),(1624,123158188687456),(1625,184665178586136593),(1626,436871705521209361),(1627,224854423273500),(1628,262470492037476332793594544156),(1629,572024230804963375),(1630,1062946280693801093),(1631,69825498636350),(1632,126456722931765),(1633,126456723570790),(1634,54429986775078),(1635,125355600715860),(1636,127005875347619),(1637,121508920295477),(1638,7969700589106730508421),(1639,1941631),(1640,118209849516185),(1641,118210453495961),(1642,531454995149824019),(1643,2023605),(1644,619035308020229926192705224837),(1645,783712657228300422),(1646,8634089657922625970262),(1647,140204578537635),(1648,990904628702060689),(1649,1125995574891511942),(1650,75566386945921430771073158),(1651,2576168112700570624422408457125954),(1652,127005942538409),(1653,127005875314841),(1654,810737003167514689),(1655,3837377677628094717993),(1656,53332622712863),(1657,46734747705349),(1658,468429892288585764),(1659,609133602644441503856929685636),(1660,6383303118964600709204),(1661,12080283713),(1662,982954919004692093313122091012),(1663,8052374134706397737965214496956422),(1664,105565197140033),(1665,1126035159055098006),(1666,1643068315886424186586741948481542),(1667,117655663714311),(1668,963840145755758654),(1669,4686004472810408943686),(1670,2576106206328656323493960536489990),(1671,1416237532560520225133355185105765709159522310),(1672,64877494984711),(1673,8486403079599613861916),(1674,9224480048819228442774),(1675,716158662750707852),(1676,963840147165290563),(1677,53332622712895),(1678,572022030372421697),(1679,10469670965),(1680,21103969179240354176954260094869241862),(1682,1062944630419587206),(1683,1031419433027993734),(1684,117658213859393),(1685,572022030372364353),(1686,21103746035596512866925192324785225734),(1687,172883715516336981417867634206484530921478),(1688,1416263397509954253663455898288411655410941958),(1689,98966516015132),(1690,117659824472129),(1691,100617462030489),(1692,12886376532),(1693,6530931123547442233478),(1694,14026547232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1c4228d0d197d 0x334417f812d05ea 0x43c69588c6821f 0x43e038834d19a2) (w 0x140a124c34f0fdd 0x2d7c0808153035a 0x13644388cd110e6 0x1c40278cd110e6)) (q (w 0x18d45d74071821e 0xc942af82f90c66 0x1c443a834d108e 0x43e0af8d1680e3) (w 0x1403f8ccd015a 0x2f545328cc90f46 0x2114335811f10b2 0x1c4027834d1096))) (q (q (w 0xd2c40587de8697 0xd2e322834f1a56 0xf4623483d113d9 0xe521f8c34f0fed) (w 0x1264321847719b2 0x13644d18873023e 0x3484405882709a2 0x13c096867106a2)) (q (w 0x19ac3c8878f10da 0xd2c41b807110f2 0x11a43388d2e80e3 0x1e3c436812d0db7) (w 0x2774439887109b2 0x1914658834b00e2 0x28605089b280e3 0x1c21a5c03b02a9)))) (q (q (q (w 0xefc050485999d6 0x1c0403840a18b1a 0xcac0278154916b 0x2d7c59a492980e2) (w 0x2d7c421492f89b2 0x13644948101125e 0x54a494c8b51a6a 0x4044a680ad03a2)) (q (w 0xec032806b1852 0x1c4195804f1252 0x13e42c8d01116a 0x21cc43884d90db5) (w 0x21b4038812d0e02 0x34dc658804f0f1e 0xec45b7404f80e2 0x1b6e0278a3080e3))) (q (q (w 0x13c36d86451099 0x1b6e23b806e809f 0x216642d88ef10c1 0x22d636b82b9169d) (w 0x44437286e917ae 0x10fc2f1838b09ba 0x159c174898f006a 0x24145ce88ed198a)) (q (w 0x1cf442c88ef8456 0x24a6027812d0b22 0x127c31a85db0689 0xd6442c846705fa) (w 0xf3c1e5804f1252 0xe7c39e847e90b3 0x203440983590e7b 0x13c51488590ffe))))) (q (q (q (q (w 0x216666b83cf0796 0x127c26886711a41 0x1e3c17e86330c72 0x5b4096885910da) (w 0xf3c25483cf0796 0x21660278335028e 0x201c1ac891911dd 0xd64477492990aa)) (q (w 0x2174407892f8b1e 0x24a60968929094a 0x24a443584a510e5 0x1cf242cc04f10b2) (w 0x22ac51488df19ae 0x218c25283590796 0x216443c88d5119a 0x1cf60278335028e))) (q (q (w 0x24142478d0f10b5 0x25a4636898f0c4e 0x187242cc4d91a22 0x18a41858d0b0ac2) (w 0x4b442c494d979e 0x20341ac894c92e3 0x216a4a6c4d90ffe 0x25c41ac878b1a1a)) (q (w 0x1cf44a6804f025a 0x190c06f4971809e 0x15924d9c16105b6 0x21dc29486310d16) (w 0x324434b83031452 0x21c4115858f08d2 0xcd44b8884f1002 0xc0e39e84d9009e)))) (q (q (q (w 0x2334431835917bd 0xc0c44b88bf10f2 0x1cf424384a9079e 0xe7c4114303809e) (w 0x33d4411468b905e 0x120239ecad7105e 0x2f5c236830d01a2 0x1dca4b8cb890e56)) (q (w 0x9541b849e78db6 0x1cf41ee83df09fe 0xef456b88230d16 0x1cf652884d1093e) (w 0x5fc01784bf194d 0x279a25fc07f0312 0x95467a49e790a6 0xf741ef84ff06e2))) (q (q (w 0x268c3ad44ff873e 0xef44f384ff0db6 0x12fc52884d1093e 0x13fe56b86690e7a) (w 0x1b6c4d184bf19ed 0x13fc528882909a2 0x129433482fd0c72 0x13fe0a3814d0296)) (q (w 0x1b2c02a801b1741 0x6dc0e482270d82 0x16541b8825904be 0x1b2e1d3854e836f) (w 0x268c1778297048d 0x171c2e484d518ae 0x1a1c52885dd1056 0x18dc31986030ce2)))))) (q (q (q (q (q (w 0x12a444588d305fa 0x2bb227fc55f09fe 0x187433b8b87087e 0x13fa39ecbcf131e) (w 0xc0c02783351452 0x268c25f880489ff 0xd6442e86db1036 0x51c0a6814b09fe)) (q (w 0x10ec5ef44ff809e 0x279e2438d091a16 0xef42ee85a10af9 0xc2c246861d043e) (w 0x13645e786290c4e 0xf3c2af89e710b6 0x177410f857c93d3 0xc3408588fc9487))) (q (q (w 0x13c4f44a478616 0x13fc24384a90606 0x2c0c0e4850293d3 0xd6c3c5885b1a16) (w 0xf3c4f4835906ba 0x13fc24384d90952 0x13fe181855f009e 0x1e2e0278a290669)) (q (w 0x8c23686e101f9 0x277c370c47f0e7e 0x1a1c2e385c909aa 0xbb40b68a510ce2) (w 0x204c2c98cf5073e 0x2024401880d06b2 0xcd43ff812d0f16 0x203c2528807009e)))) (q (q (q (w 0xf3c254478b89fe 0xd643c5848713ce 0x13c27f87ff101a 0x207227fc3030abe) (w 0x268c40e478b897e 0x52c36d878b0fce 0x17923c5c147029a 0x187433b830b044e)) (q (w 0x27a626c8969131e 0x2aaa120c0b90481 0x30cc120825d1452 0x27a41af83071606) (w 0x4341e187330ed2 0xf3c26c86971a16 0x21c43c584a910e6 0x13fc3c7884f1002))) (q (q (w 0x13c19a83030abe 0x1ba445a872a8607 0x6642f181110dca 0x2e7447682e705d2) (w 0xd6411589051922 0x2e74662897289ff 0x1a5e115858f1922 0x1e2e02782fd0669)) (q (w 0x5a45ac7451059 0x20b425f89a300de 0x5340a5878b0c72 0x20d2037c303028e) (w 0x40884147869a 0x27fc36089710dce 0x330a000cc711772 0x121c096814d91de))))) (q (q (q (q (w 0x246402781470952 0x1e2e49488d48607 0x2332494c85913cd 0x12943c5892910b2) (w 0x13c0968303079e 0x1af437180fc8607 0x83410a846d0dc7 0xe7c67a89df08fe)) (q (w 0x17144fc88488f17 0x20f433886870f16 0x4b41a687871072 0xf72494c30302da) (w 0x112c1cd859b13e6 0x13542ee85b30e76 0x19c43438a510d26 0x14f441c883f107a))) (q (q (w 0x18dc325834d0737 0xc0c25486691252 0x24a42cc891a9253 0x279c69a491b9a72) (w 0xf0a494c3cf0abe 0x129449446098c12 0x89c0e4873c9253 0x253c47489718a06)) (q (w 0x216c42188c709b2 0x157c48d84a51252 0x2a12181c04f0606 0x2ae428383bd1466) (w 0x2ee42d985dd160a 0x19c43438a510d26 0x21ac2cc8cef10ee 0x219c436816d0952)))) (q (q (q (w 0x21e444288710f1e 0x253c113821f14ee 0x1ccc3b489e89237 0x12944398d0b0786) (w 0x21c453b891b079e 0x4b4181884f106e 0x1e2c4554303809e 0x246e46f87b1112e)) (q (w 0x2f4208cc1190db5 0xbd4181492989b2 0xbd441a430380de 0x13c1818359069a) (w 0x9d44cf497380de 0xa4c14a8189030e 0x1e4408c87e700fe 0x1a1c41385c51346))) (q (q (w 0x12a44f4c6710256 0x341428044a990e2 0x21cc26c89f38a06 0x5b409684a9094a) (w 0xd7c1b0878f10da 0x20da254c04f109e 0xc0c25489f985ea 0x1ff2181c06f12e6)) (q (w 0xc0c400834d05ea 0x17dc57e430380de 0x211a254c599073e 0x21d4037834d05ea) (w 0x24a4407406f8606 0xdc18443038ffe 0x29ac3494929806a 0x28ce3a287f492e7))))))) (q (q (q (q (q (q (w 0x1664477878b07e2 0x34a43ee84a50fd2 0x1f943f783591a56 0x4b43f087df0ef6) (w 0x1bc027880b069e 0xc2a1f8c06f0df6 0x3dc55446fb91fa 0x12042368c9691df)) (q (w 0x1cea555c0f91422 0x141c225873f19fe 0x11b437d4ab98b32 0x2ae40df84110c5e) (w 0x16cc252886b11de 0x1a4c43984d509ba 0x219c4368cbf14a2 0x1bee33886870f1e))) (q (q (w 0x8cc22185b31795 0x33fc39f48ef98ce 0x171c2cc88ef09aa 0x110c48b48ef8b92) (w 0x21ac252887309b2 0xd7c514887711de 0xd4441b86fb06c2 0x219c43686710d0e)) (q (w 0x21c4027884f0f1e 0x1bc1f888010fc6 0x21d4037870887e3 0x8ac1d1406f87e2) (w 0xfc6151873c8747 0x18cc31c89a51171 0x1bee03f82fd052a 0x134408c89a3100a)))) (q (q (q (w 0x20d468e85c51036 0x2174338834d0d0e 0x13c3f0878d00de 0x184038473d9a56) (w 0xdbc2f088fc80e3 0x6dc07480fb0572 0x22a44a782131426 0x24a443e889f107a)) (q (w 0x643cb41b786b2 0x20a406889a71346 0x253c08c8a130446 0x221c42188cb17c6) (w 0x17861ac8929025a 0x4043be806102a9 0x20c45f181191346 0x177430641559096))) (q (q (w 0x18a44c7869309a2 0x19a4184830d043e 0x217637281108c1b 0x5361ac89190299) (w 0x14cc41e85990735 0x4b40a68669069a 0x2f220a6c48706b2 0x14f4532884b10a6)) (q (w 0x24bc67d814d069a 0x21220a6c12d090e 0x6dc1a688390f16 0x6de1ac892915ae) (w 0x18340808ae11559 0x1bc0db8155078e 0x4b4243892f06b2 0x13c19a814d0bc2))))) (q (q (q (q (w 0x253a0a6c9970e7a 0x1364474885912e2 0x5561ac88c71086 0x13645af8c7f1245) (w 0x1bc09681551a6a 0x53439e804f066a 0x25341e889e682ab 0x554406880f09b2)) (q (w 0x1cf41ac804f029a 0x2f5c3178cf2829b 0x31c400089ff061a 0x10f411382231252) (w 0x2ab4080860c8003 0x2e240004155878e 0x4041bb84988003 0xd6424380010612))) (q (q (w 0x152000c4dd09a2 0x89c363825d169e 0xbbc3598bb3011a 0x6de2e486930b8e) (w 0x21f445486710d0e 0x2b5c48d86690002 0x121c49782ed06b2 0x6da000c4d5087a)) (q (w 0x237c33886870b2a 0x41e78155112e 0x312c268843d09aa 0x4b4243892f06b2) (w 0x53439e806f1452 0x6de49788cc8003 0x12640a28141097d 0x1e5c17a82fd0c72)))) (q (q (q (w 0x134441481191346 0x40db866914a2 0x1cf41ac806f025a 0x1b2a000c487029a) (w 0xef42b34145842a 0x2e740dbc101092e 0xe6e294858b0456 0x268c3b580050df5)) (q (w 0x171426887fb0232 0x4338868714a2 0x53439e835900de 0x18cc123857a8003) (w 0xbf42d082970c6e 0x171c4d188a505de 0x1774415878b0b92 0x180c2ca86710d0e))) (q (q (w 0x1e9449788d311aa 0x312c26a84d91a12 0xf4651482ed06b2 0x4b41e88cbf118d) (w 0x53439e8359009e 0x13c00083030002 0x16643c58a328003 0x1f743fb81550fd2)) (q (w 0x2944694892f09a2 0x1fbc4058d33197e 0x43ed877b0fca 0x1bc096873d06b2) (w 0x2f447a4001869e 0xa745ec830a829b 0x28a441b43038532 0x136443989e907a3)))))) (q (q (q (q (q (w 0x1f8c4388a510bc3 0x21ac677878a8c1b 0x21cc1cd887902aa 0x165452884d109b2) (w 0x219c096860d10ee 0x21c4027884f0f1e 0x4b42f089f28737 0x1f8c438878f10da)) (q (w 0x20041cd835f06c2 0x4027884f00de 0x18c41d2852a8bc3 0x3a407d8a8708fe) (w 0x183617082131426 0x1252130c22b04c1 0x21e433483c706ee 0x20dc3c5886b04c2))) (q (q (w 0x1a3c34688730c1a 0x27cc26884d509b2 0xd7c2f088770b2a 0x1bc096839b06c2) (w 0x213c3c7886710da 0x4438804f1002 0x11fc1138c168737 0x19e418581bf0362)) (q (w 0x140c28086270cee 0x6da0d8c695131e 0x8ac2c78b9d198a 0x5cc4ef8876836f) (w 0x20dc2d98ab91452 0x19c434383510d26 0x6dc43c815510d6 0x134426a84d910e6)))) (q (q (q (w 0x1e3c433886d0362 0x5ce438804f109e 0x107c2d9846b0e75 0x19c43438c671a5e) (w 0x219c43685010a7a 0x11420d8c8710f1e 0x17920dbc9ed074a 0x19c43438c670b8e)) (q (w 0x33fc0db83c11602 0x1ce40d888770b2a 0x1b14360876d0e8e 0x14040df80990da2) (w 0x219c436812d0a06 0xd7c1b088710f1e 0x6c6027884f02e6 0x57428380b102e9))) (q (q (w 0x1bbc360846d037e 0x2c607c8aab0902 0x15a448883bd17ed 0x2b20dbc22b0b1e) (w 0x2ab408e89b704ea 0x2074495886b015e 0x1a1c2e388ef0b92 0x19a449e8a2910ee)) (q (w 0x2c441b81b710f2 0x1364347868d10e6 0xd7c0d884d109aa 0xe6c0b6817306c2) (w 0x213c400879110e2 0x443688670f1e 0x4a000c06f009e 0x1e2a058c1610692))))) (q (q (q (q (w 0x18401741738b2e 0x11a423681108363 0xd261d8855c837f 0xe6e1868a1b14a1) (w 0xbbc3b7844d0d89 0xa8c2b0844d8bca 0x23a4246861d0a0a 0x189c33b86790616)) (q (w 0x13641ac8bcf0c52 0x183623784b68bc3 0xd642c7869709fd 0x13fc45a88da89ff) (w 0xd34423812d0f52 0x1a3645b888f1022 0x153c1ef82510611 0x126431683bd0202))) (q (q (w 0xe7c1bb839b092a 0x1eac3348155114e 0x223c3d484ff11b6 0x2944268812d116e) (w 0xbf4423425186b2 0x1e7c453439b869a 0x27b2363c8d111b2 0x1fc030802f0732)) (q (w 0x1b2c16d80168d97 0x20b446489a30d8e 0x1fcc1cd863511a2 0x23645478251069e) (w 0x1bc1a688470d1a 0x21d4408804f10be 0x328a000c0011192 0x10f430e406f857e)))) (q (q (q (w 0x3a45de4251887e 0xa8c0128972857f 0x1ba436f86d701fa 0x94406881110dca) (w 0x1ba415186d68737 0x120431381bf0d26 0xbea1cdc2510736 0x1584185468d8662)) (q (w 0x279c685861d131e 0x141a363c35909b2 0x1b2e0e48371017a 0x18740e483bf07e1) (w 0x178436388e91a16 0xd64128892909b2 0xfc614c814c8393 0xdc4283829d0299))) (q (q (w 0x178626e8cf0829b 0x120423f83a70dc5 0xc32363c62f05ce 0x2fe21cdc30b0736) (w 0x7261ac84d90392 0x7041b883f10a0d 0x1b2c2f0830b0736 0xe244f641c186b2)) (q (w 0x94449481c10392 0x164c67a41c186b2 0xfc62c389fc8737 0x29920a3c331028d) (w 0x1bbe53282f50662 0x1e8c1cc805f16dd 0x18bc08c89a308fe 0x93c09687df0382)))))))) (q (q (q (q (q (q (q (w 0x1bee19882f48383 0x1f9c03f893f0529 0x348426c88730232 0x1a1c41385c51346) (w 0x1f8c3c7886d025a 0x24ec4fc473d8ce2 0x1dba39ec73d0edf 0x51c17a479f86a2)) (q (w 0x213c0a3c34d106a 0xd3437d81c090a7 0x34d20e0c8530dde 0xd6468481c90df6) (w 0x7061a788530382 0x1cf20e4c6351309 0x402781c10f3e 0x19c62480ac809f))) (q (q (w 0xd3437d884280cf 0x13e000804f10e2 0x7061a686fb108d 0x602788750002) (w 0xba027c7310785 0x13c53446ef875e 0x14b43428630809f 0xbf4426473d96ae)) (q (w 0x30f403f86ee8f3f 0x9ec13a87711386 0xd0c16d815f02c6 0x37a377c9a3068a) (w 0x33c0b086c711f6 0x1e2c37788ac81bf 0x165431a812d0ff2 0x21343cf864911c2)))) (q (q (q (w 0x226c46788331462 0x21ec1a780010f6a 0x1bec40b46c78002 0x4518884d0d8e) (w 0x1b1e1b48baa8003 0x19e426a8d1b0d29 0x19e426a86948ddf 0x1e7e03f87c68f17)) (q (w 0x2caa0a6c14d0d25 0x7407a804b0416 0x21660b18c7690a7 0x243a43ec0450279) (w 0x1d3a452c88105aa 0xf6422880570d9a 0x141c09e80b7167e 0xa842b248b5890a))) (q (q (w 0x2bec3a78acc91df 0xd1c3e148fb8d8a 0x2b54204491b8002 0x2862204c0f51642) (w 0x169c63384af0796 0x157457385b30b36 0x152421088770e76 0x121443984670732)) (q (w 0x17146068b210902 0x3d4433886d0d0e 0x246c3e188710ce2 0x246e000834d10e2) (w 0x17ea497cd310fad 0x7c45a493b855e 0x8445a494d827a 0x253e02884508043))))) (q (q (q (q (w 0x12124b8cbd716ed 0x300a4b9c13d003e 0x1b2c3498caf1a62 0x186a4d2c507083e) (w 0x2b4436385851172 0x26941ac88350cda 0x1e1c3c487fd067a 0x34742e286711072)) (q (w 0x71c28384490dde 0x17840a646c78f7e 0x20f41cd8848829b 0xb3c30d85ad0b52) (w 0x141c69a84490d8e 0x1a1c53285c51786 0x1b1e3df81c70ce2 0xe6c2e48bb511f5))) (q (q (w 0x16cc51487d50b2a 0x1a1c34986cb0bc2 0x1f143bb87bb0ce2 0x34f430b45e18f96) (w 0x141a4d2c6870b8a 0x17744d249a7883e 0xad40e386710d26 0x1abc36385e117de)) (q (w 0x23ea2f0c0011236 0xe6c2e3825f016e 0x107c51487d50b2a 0x1a1c1b583690a0e) (w 0x1f143bb87bb0ce2 0x26961ad835d0f96 0x1d3c0898c9908a1 0xd6458886c50dce)))) (q (q (q (w 0x23524f3c35b06ba 0x2cb418f866b0cda 0x40410f858f0b2a 0x12c65a825704be) (w 0x2b54283841f13ce 0x1a1c1b48b291786 0x95e33881c706b2 0x1a1a4f4c5c90d0d)) (q (w 0x27a449589f38b8e 0x95a4fcc6711752 0x4ea12bc1c7168e 0x171c05b873f0f36) (w 0x2ea428389f90b92 0x204c6958ad50f37 0x202433886871452 0xd741ac82571006))) (q (q (w 0x95e0e38b4706b6 0x27e6028859904bd 0x1b1c2f082571349 0x95e000891b0d5e) (w 0x1f5461785c9125d 0x1a4c36585dd1452 0x19c434385c514a2 0x17863e287770f7a)) (q (w 0x53634a843d0299 0x17840e38b470ce2 0x29b43e045e1849e 0x18bc1188204925f) (w 0xf5460d847f0ac6 0x4ec4f183d907b6 0x1c143a3811308a2 0x2c4436889ff0dce)))))) (q (q (q (q (q (w 0x71c1ad835d06b2 0xaaa1edcad51712 0x8c42af85630b0a 0xf0423f862f040a) (w 0x306c38387350756 0x44c37286e90e32 0x31c409e813b01e6 0x16d42db83db016e)) (q (w 0xd741ac873b0b62 0x2b545c485c506b6 0x141c20f84491752 0x2b54347879b038e) (w 0x2ca468e8d2b1712 0xd741ac824f0d0e 0x2d1c33881c706b6 0x17841ac892f038e))) (q (q (w 0x246c35786c704ae 0x175430d42058002 0x95e079887c8463 0x812155c0351939) (w 0x1212102c68906ce 0x171c2e483db8dc2 0x1bbc51487d50a92 0x1f143e58ad9069e)) (q (w 0x1a241b3891b0002 0x2ca415545b7840a 0x34ac57c89e315aa 0xd741ad83590ce2) (w 0x306c10687f48bc3 0x3454372803f19ca 0x32d40808113063e 0x141c20f89e7015e)))) (q (q (q (w 0x3945948d2b1712 0x2d1c3388ad90bc2 0x93c1ae8359038e 0x18d4319824f0676) (w 0x16dc1a782fd0c92 0x1a24000820505ea 0x14452420586ce 0x268c2e2876b0bc3)) (q (w 0x1f6c3fd8ad905b6 0x310458546c78646 0x206c3f0827b02c6 0xd0c1a286c70676) (w 0x18d4102835906ce 0x1a24000834f05fa 0x2bea102c2f506ce 0x141c2d982b7083e))) (q (q (w 0x1a4c5f786cb1712 0x19c40e3869515b2 0x5360a681c7168e 0x16dc0e38b47040a) (w 0x26ac57842058ce2 0x1a564ea8c410b6f 0x48c45c8cbd0f45 0x20d4336831b15a2)) (q (w 0x268c2e2878906b2 0x1f7c5e18845029a 0x19c456c834f14ca 0x8143df81c70f0e) (w 0xd9c34480011236 0x299434a87de829b 0x246c102833d069e 0x5341b386890002))))) (q (q (q (q (w 0x8161298308829b 0x171417e86351149 0x211c3848ad90f56 0xd9c344814d1236) (w 0x27fa0a6c14d105a 0x10b401741c38386 0x45e08b8a2c84a7 0x158a34ac4690911)) (q (w 0x24e2370c38b071e 0x11241fa46ef8b5a 0x23604681cc8e0b 0x2ba20e6c06502b1) (w 0x7840ac47078cd2 0x1c26263818882b3 0x1a04009479b8016 0x131426380b18162))) (q (q (w 0xd1434180b090fb 0x58443e8a07010a 0x12043158564925f 0x2696028825c9273) (w 0x278e0b0887d0305 0x60c03f81610f45 0x152a4f3c9a30312 0x22e24fec389071e)) (q (w 0x1fc146817f02be 0x21f457887a304f6 0x7844f384c5098e 0x1e241a787df1346) (w 0x281c04280b09433 0x10fc21e8c889437 0x2aae02c80cc9467 0x271a519ca331165)))) (q (q (q (w 0xee40ea80051172 0x4c00589fa9573 0x70e0d981c293f7 0x42418489f50921) (w 0x27d6319863708d2 0x31ba566c5c50c21 0x131c57849a99352 0x1fc3b54ae193ce)) (q (w 0x131c4e74ae98312 0x5660358158939f 0x2bb6585807f0e11 0x2bf65988b2116fd) (w 0x9d413d841910dd 0x562580c28f138e 0x2f5c1864159894e 0x2cb64ea87ec960b))) (q (q (w 0xbd2055c2ad0155 0x19ac1214b3f865e 0x18fe331863e8487 0x22125bfc665190d) (w 0x166c045488593a6 0x2c0e01c8b028117 0x1a52346c6490d19 0xc9408b46958cba)) (q (w 0x2eae354837e822f 0xfe251ac9d31469 0x19841d143f98b4a 0x9862c582608747) (w 0x320a2c5c0051a4d 0xe3c2954bbd9346 0x196632c86968a57 0x552226c43f0899))))))) (q (q (q (q (q (q (w 0x198452341558cb6 0x214e01988528d2f 0x98247dcb8d11f5 0x164c3ae42618cbe) (w 0x6de32f81b68ebb 0xc3225bc46b096d 0x64e0ca8193131e 0x6344c086290619)) (q (w 0x65661e83f4831b 0x1d7a523c1230db5 0x12841e5475f90de 0x196c5ec8a089797) (w 0x62403f880497a3 0x2f662e4854a97ab 0x2f7e2c685871151 0x2f8e4ea89ab18ed))) (q (q (w 0x2fde26284c70015 0x4245e88a430611 0x115c2eb8b689487 0x2f46237848e96d3) (w 0x28225fcc68f0ac9 0x274c48d4bff9842 0x2ffe0848bfe9237 0x2652506c3c11419)) (q (w 0xc2c186822f045a 0x296c4d18bd49807 0x62252dc7e103c2 0x2145b485d71572) (w 0x2ae63de87b917c6 0x206a5eac34f0c8a 0x2f543e08a5b94b6 0x279a5eac359069e)))) (q (q (q (w 0x305e40c87df03c2 0x2ca43a1875719cd 0x305e1a78c168eaf 0x2f546358c21869a) (w 0xebc3e34bd586ce 0x268c0428b69140e 0xd3c3de87b917c6 0x30be03589609853)) (q (w 0xd3c322835914b5 0x30a46108bd51852 0x5343e74a5b97aa 0x193c34483670002) (w 0x131c5f187bc97ab 0x2f5452d834f0f72 0x2862614c6451843 0x2f546148a65069a))) (q (q (w 0x27545854c219842 0x1f8426284c71036 0x3084614c359069e 0x102a52dcbd514b6) (w 0x281c55c83af12da 0x2f8c04284c716d2 0x25b63dc87bd1346 0x281e00680050f8d)) (q (w 0x25b61a7896d17a9 0x28645324ab98c8a 0xd344b68bd51572 0x2ae62d6861892db) (w 0x164c3ae82f1189d 0xbd43df4be3873e 0xd9c127833b069a 0xa5406f879e9843))))) (q (q (q (q (w 0x18e43e287770b8a 0x1efc3dc89a305fa 0x1d5c04982ee81bf 0x193c06f86868f3f) (w 0x1ef43dd82cf0ce2 0x1f04610834d069e 0x2c2c2e285c281bf 0x131c31b86350d0e)) (q (w 0x1fc0c482fd098a 0x17744d189e3100a 0x784349881b106a 0x193c3f08671069a) (w 0xe2c57f4c21869e 0xdc2624c64f09fe 0x2ecc17786f7011a 0x94426f84e10d7e))) (q (q (w 0x193c349879f011b 0xe7c2dc8b951712 0x19c434989e914a2 0x2fdc0c4479f8c9e) (w 0x278c29c875b00fe 0x208c45581e11346 0x16c45754bb38fd2 0x20ac26284c7011a)) (q (w 0x20c40f0815505ae 0x129c26884fd0fba 0x170e2e785c297ef 0x1df426284c70016) (w 0x278c31b863505ae 0x1fdc17e81e11346 0x27a44f9808c989f 0x312452886710d26)))) (q (q (q (w 0x13f432782511252 0x14e466e82d698ab 0x55462a87f103c2 0x27a45fb8a19189e) (w 0x1a4c2ee8a5109a2 0x1e7c5d984a70ce2 0x9444948c49069a 0xb5e27e864f0b2a)) (q (w 0x225c0aa89ed1115 0x2ecc25382d70712 0x13f452884d10f3e 0x165412889291892) (w 0x2f541a78c210c9e 0x51c3ff42d781be 0x296c4b682d701be 0x2e545c483da828f))) (q (q (w 0x24921edc39f160e 0x18dc31a851d0b86 0xbf4253845d03c2 0x1ff43fd88070fb6) (w 0x286637d883c8b87 0x9a419882cf1031 0xef42b3821f04d6 0x129c2d6806b0dde)) (q (w 0x177c1ed85c31432 0x193c4f4834d0a52 0x1f72135c5dd0ce2 0x16b4198815912c2) (w 0x14e4587415980d6 0x23426284c702aa 0x1f7c40c8c171096 0xe642dc81591072)))))) (q (q (q (q (q (w 0x129c2d6806b17ba 0x9ac3cf8bb30b86 0x1a4c4f484d10bba 0x193c27e825114a2) (w 0x2bc2046c34d0ce2 0x212c26284c70a72 0x5643ef8819182e 0x278c5744155869a)) (q (w 0x14e40f089a3124a 0x5543fd88150fb6 0x2342c385931766 0xb5c06f8bd5069e) (w 0x2360a38a5b12da 0x37e42583c71089 0x62426284c718b5 0x14e44f1877300fe))) (q (q (w 0x1fd40f0882f1346 0x237c5ea87d5069e 0x25b4430889309fe 0x23432787ad1176) (w 0xd3437d8848828f 0x2340a388130faa 0x51e2d68c2e811b 0x21fc1a141558662)) (q (w 0xbf426284c70c6a 0x278c3cb807f0312 0x20a459a88431346 0xd3c3f781e106ce) (w 0x2360468bd50f9e 0x5661b38a2918d5 0x245c59b4251811a 0x2d4c59886d70eb2)))) (q (q (q (w 0x19c4594814d09fa 0x7540bf426b8c9e 0x1fc2c5815f05af 0x1f7c4d1892f0f46) (w 0x28a4532814d069a 0x9aa1edc34f0c9e 0x193c3388a5118ca 0x22e44378aa289ff)) (q (w 0x1e8c03f82950586 0x268c3c4814d125e 0x175c2db45c38c9e 0xd343ef85c30b9e) (w 0x34922dbc34f14ca 0xbf22e1c00500fe 0x1d7c3aa46ef8c6a 0x1bbc1a1875f84ea))) (q (q (w 0x1e7e0b0815f0b86 0x14ac39f8cfd0a9d 0x97a2dccb950b72 0x1e4c563804b0572) (w 0x171c2a484a1176a 0x1d6c56c845d07ea 0xec2dc8399073e 0x2944594814d0f3e)) (q (w 0xe4c07980e50d26 0x1dcc4f48595070e 0x268c2db815f0b86 0x193c33883db02c2) (w 0x57c0b085c30e4e 0x146430b496d9346 0xe7c3ad845d07ea 0xad42ca89e90b72))))) (q (q (q (q (w 0xdc41c98773070e 0x2c41dd806d168e 0x60c0428079035a 0x4b44b68187088e) (w 0x93c4d183db029a 0x19c434985dd1652 0x25b607980e50c9e 0x25b4261c3770985)) (q (w 0x193c52884d10b6e 0x2da42d083b892db 0x1e7c4f1c4191916 0x5842e1877d0a72) (w 0x268c0a6816302be 0x193c33886930bba 0x1d5445c82908f3f 0x28660c281e503aa))) (q (q (w 0x160c0d583150675 0x220431a863b05ee 0xe4c13a875510de 0x6ae03c89a3072e) (w 0x6ac147888d1171 0x278c223824f1432 0x111c4d1877d0a72 0x13fc3cf84c31436)) (q (w 0x13442ee896d162a 0xd9c0968a510d26 0x16dc1ed864f029a 0xa1458041ab8ce2) (w 0xc561a081870306 0x57c45c875f051d 0x130e4d5831502c2 0xf401f8cd7063d)))) (q (q (q (w 0x5842e188050986 0xd644d5831502be 0x16dc327814d0356 0x26ac18a41ab9346) (w 0x1d5218ac64f029a 0xa3c487827b0832 0x170c3b58c41059e 0xc540b1815f02c2)) (q (w 0x1df20d5c9a30356 0x8342d08259044a 0x1d6c541845d07ee 0x2c6402180510096) (w 0xda41b58c2912b6 0x2b540a6835d06b6 0x1dcc2ca8af30726 0xd1218ac64f07b6))) (q (q (w 0x2c741fa44c38dde 0x185c28b851302fe 0x9ac22e8b4d056a 0x15241cf8bb50eb6) (w 0x294434985dd0b72 0x165457989e9062a 0xeec39383930ee6 0x131c4d183db025a)) (q (w 0x2b545c4814d10fa 0x19c45948ad9049e 0xb5c2e1426b8c9e 0x193c0a6826b00fe) (w 0x275420c8d2484d7 0x193c0a684c7098a 0x9ae135817b02be 0xcea16bc07f0525))))))))) (q (q (q (q (q (q (q (q (w 0xbd4167833f0d8e 0x130c0bd82950526 0xd9c09681ab04d6 0x16da0d5cccf0b6e) (w 0x245c155426b8986 0xd741ad836b026e 0x152a18acb5306b2 0x2e54295854f183e)) (q (w 0x2c440ff86b8867f 0x96423e804b0c62 0xcfc1b4831504be 0x19c44f4859515e6) (w 0x72417e43158c9e 0x59c59641c98eea 0xbf431a8965015a 0xd6e00280770106))) (q (q (w 0x14401783af0fd1 0xc7c10f825d0086 0xbf417a86330676 0x59c3f6824f025a) (w 0x9ec15a88b9034a 0x141ad8293052a 0x1fd42ca85b706ce 0x2b21adc26b07b6)) (q (w 0x22e4479807d12d6 0x5a445c8295001a 0xd6c0e4800d02ca 0xd6e0d585b704d6) (w 0x20c05681670fd9 0x1fb2041c00500ee 0x5940b480ad00fa 0x9ac04181c9001a)))) (q (q (q (w 0xa54147827504f6 0x16dc1ad87db059e 0x12120d5cccf0356 0xa041a141c98d16) (w 0xd76340876506b7 0x1403a8cab0159 0xd76575868106ba 0x16dc27fc6ef0685)) (q (w 0x1d94004851384fa 0x5dc1ae807b0102 0xd760b0815f02c6 0x1fea1adc68106b5) (w 0x14b42a4831514da 0x2c4460786b9172a 0x2ca42db814d1852 0x20bc4f4881f0f06))) (q (q (w 0x193c3438ad507b6 0xad45a643158ce2 0x1745da80cd15fa 0x165419f868b0a92) (w 0x27a440f87831652 0x29440578019105e 0x17632786710d26 0x1743fd82c71139)) (q (w 0x118c56a8687062a 0x21bc0568189015e 0x193c0a6834304fe 0x1a042d8867107b6) (w 0x20aa02ec019000a 0x1743b243158932 0xd740b0815f06b6 0x18c429f868680bb))))) (q (q (q (q (w 0x3c289886e86b7 0xcfa289c64f029a 0x4ec0728043164a 0x18cc18f8101026e) (w 0xcec141801905fa 0xbf417a86350686 0xd9c09687fb0b2a 0x207c3c18b290b6e)) (q (w 0x19c41ed882f13d2 0x27b418a43db8c9e 0x10d430b83990a32 0x2f3c2688ad90b8a) (w 0xd0c40d8479055e 0x18cc31a86390646 0xf6c16382fd05ea 0x115c33885b7025a))) (q (q (w 0x140d6864f029a 0x144c3b2800510de 0x17457584c70312 0x57c0b1814d06ba) (w 0x6ac135864f02c2 0x33202ec1ab0fba 0xd3c02e406980d2 0x6ae3388b2880bb)) (q (w 0x9d43f0878d19b5 0xbd414783230986 0x243c19187e084d7 0x9ae167826b05ea) (w 0x1fc218ac9e71031 0x1fe43f987f714be 0x1e0433f888086bb 0xf6e3ed88170ff6)))) (q (q (q (w 0x19fc261c6a712e9 0x20cc416882b0a27 0x16de13982868a2f 0xc3a25bc675096d) (w 0xa0a100c61f0402 0x131c5de45b98b7e 0x237441987f91386 0x1b1e33f86810d06)) (q (w 0x1d5644587a51255 0x1a7403a850d0311 0x273c4cd40759446 0x1c9c03c879a8eb7) (w 0x9ec44089ab05b6 0x1e0c3bd87a9130a 0x217a3afc3430062 0x1c24587479b8eb6))) (q (q (w 0x2b0c44080790986 0x57c1a1827b0f36 0x1c2636389ab068a 0x2a9425f80c7121d) (w 0x1c2400b879f8312 0x1e6c561888100f2 0x57c28b898504f6 0xd0c1a289ab05b6)) (q (w 0x1d43b246c78d8e 0x2b0468180ad0b72 0x20b440d8ac30cce 0xd140af82db0686) (w 0x217c576880480eb 0x17bc353869c8b73 0x257c5608323149e 0x4f402388228e13)))))) (q (q (q (q (q (w 0x147435c8c1b0942 0x2bc22c86c113fe 0x3c0fd84c7015a 0xabc2df869915d6) (w 0x20ac33284ed0d4a 0x11665a3882d103e 0x12fc17a805b0675 0x1d6c3d58017015a)) (q (w 0x11644c2827b04ea 0x56c1a1836701b2 0xb6c4d5812d05fe 0x1bca22cc34502be) (w 0x2bc36045bf8d32 0x7ec13e80090d72 0x36409b80f30b7e 0x1e0c40f8b5f09a2))) (q (q (w 0xd140ad8343105a 0x19d431846f38212 0x2f5c27282010eb7 0x1b044ff87590d72) (w 0x273c20c479b8dae 0x3cc3cd80af015a 0x341c24881370716 0x56c02e8b5f01b2)) (q (w 0x121c1a2815f1356 0x9ec330810908d2 0xd5c22c86f304ea 0x1e961a1836b06aa) (w 0x5c056807f0f3d 0x261413a87a50f56 0xd0c1b584590de6 0xb6c4d5835706aa)))) (q (q (q (w 0x21ba22cc34502be 0x1a941578699001e 0x20b4415866509da 0x25d428c84968de7) (w 0x14020879309da 0x94c487451990de 0x29e40fb899f018a 0x14640fbc7ab002e)) (q (w 0x1bcc4c2827b04ea 0xb6c4d5834306ce 0x94e1a2817702be 0x16fc007827d0159) (w 0x20b40f28b5f09a2 0x11e4129815f0686 0x31041ed4519868a 0x4ec079879b0096))) (q (q (w 0x1e5420c80d9026e 0x7944378b5f0062 0xd540ad834f06d6 0x9ec23489ab06ae) (w 0x198428c834304ea 0xbfc23c82530212 0xd1422c812d00ba 0x261413d827503ee)) (q (w 0x5dc12981090a32 0x26ac16d815f08b2 0xbfc23c834306ce 0x1fb20fbc12d068a) (w 0xbc3f48167075e 0x2bc021804d015a 0x2d7c06c879b0276 0x1dd400280190106))))) (q (q (q (q (w 0xd540ad836b00ba 0x26143bd87e506ae 0x1fc408484691082 0xd0c13d82750986) (w 0xd1417f87dd0fe6 0x4ea00cc34f03ee 0x13945ca879b003e 0x2bc36b875916be)) (q (w 0x340678165015a 0x210423481090032 0x1fcc13a84c30fe2 0x7dc3f2877b0fba) (w 0x17417f835506ae 0xd0c1a2834f06d6 0xab443780748033 0x145c2438c591582))) (q (q (w 0xd0c1a2881b1586 0x1e3443785b880eb 0x2b0c43786c683ef 0x834304849084a7) (w 0x2c6412c839f0262 0x2b5462d859504ae 0x24945c489ed122e 0x28a40c4855f098e)) (q (w 0x2b04191821f149e 0x11a43298c5912be 0x1e43af8253090e 0x2b0c333888110de) (w 0x261413d827503ee 0xd3c02e812d00ea 0xb6c4d58343068a 0xbc1d788a687b7)))) (q (q (q (w 0x2a3c58c804300a2 0x28a417a83231022 0x199c00b8a7900f2 0x261413d8275015a) (w 0xf6c41687ab10be 0xd144d582db02be 0x316438443af8686 0x1f843f986670986)) (q (w 0xda40968019075e 0xd0c1a2834f06d6 0x270c43789ce8033 0x1fe413d82751356) (w 0x643db88dd1066 0x1bbc1a7805d0686 0xebe2688c248033 0xd0c1578cd70d4a))) (q (q (w 0x3644b9872a87b7 0x2bc4ff84599836 0x1e0c00781fb015a 0x335c3524479903e) (w 0x11e434c850309a2 0xdac1aa835707b6 0x57c0ad83430032 0xebc51143db868a)) (q (w 0x130e1a182af08f3 0x11e61a1869908f1 0x1d2409d894f0a0d 0xc8c3fd81371836) (w 0x5422081010836 0x7ec10382811a06 0x130c05680af08f2 0xf6c40d8ac30cce))))))) (q (q (q (q (q (q (w 0x1740968783103e 0x26ac1a1801906d6 0x2b2103c34502be 0x181c48789c70832) (w 0x26ac352869f0bfe 0x9d413d834502be 0x134466b83db8686 0x81c00c836b0a06)) (q (w 0x13962eb85c2840f 0x1a7c2ff86070529 0x20c28184d10d4a 0x26141a2836b0eea) (w 0xd3c3ee827504f6 0xf3c1dc45178686 0x1a7c2ff8451086a 0x141c26884490d4a))) (q (q (w 0x2bc362874f0a06 0x28a4056841b00fa 0x340b2816911e6 0xd141b58517000e) (w 0x6427e84cb0ef6 0xd3c10387dd04ea 0x1e1ab83550686 0x141c68980430e09)) (q (w 0x27b41cc84910276 0x12ac1e684690212 0x193433286630fe2 0xd3c1b5812d000e) (w 0x1e103801909fa 0x3452041c0830529 0x20c3ba80db04d6 0x1a7c2f785ff0c0e)))) (q (q (q (w 0x199c28184d11446 0x9ec13a80070fc2 0xdac10387dd130a 0xd0c1a28019069e) (w 0x1dc427289c2800f 0x9ec4d582db02be 0x1c41987f9130a 0xd3c02e83450686)) (q (w 0x131c67040078dde 0xa0400a886f015a 0x1304496401984fa 0x9ae3298bfa840f) (w 0x10f413585131165 0xd5e02e88c30876 0xd5c45b81c71679 0xb1c0344007800e))) (q (q (w 0xd5e5fd88b280d3 0x22cc3aa43b98876 0x2f5c10086308a27 0x15941eb83c08403) (w 0x21bc57043d78ad6 0x14660c78b548a2f 0xb542b5c5d7121d 0x22040b18af10b73)) (q (w 0x29941a287df13aa 0x181e0038789069e 0x181a304c5d7138d 0x130427b4607869a) (w 0x19fc30346c7834e 0x1741b38007144e 0x1ea40e38b46800f 0x1bce2638b628c0f))))) (q (q (q (q (w 0x1c165ae84ad0a3d 0x1c263d988811061 0x2ffa3a7c4d116bd 0x2f2c24c47558cc2) (w 0x8341434759893e 0x18e43198758850f 0x1d7e63080ac8eb3 0x212a3c9c3c314d1)) (q (w 0xba3cdc8df0c92 0x30042a6479f80b6 0x32f4216879e8a9b 0x57c03f80ad059a) (w 0x1e8c13a827b15e2 0xb6c1a189ab068a 0x32f23d2c9a30f12 0x102c13a815f1a76))) (q (q (w 0x268c16d8343068a 0x140078764900b 0xb1c1678841801a 0xd0c15786a4858f) (w 0x1d617f807490fb 0x1e2413a827b0a2d 0xbf453289ab0686 0x222e4a684848a2f)) (q (w 0xa6415dc7110575 0x223632a8309160a 0x1e9617e87a514c9 0x107422880511721) (w 0x25c423f874913fe 0x95c28382b717e6 0x20d432a8caf1666 0x20e441f8787025a)))) (q (q (q (w 0x2bc244ec007038e 0x22f44d588b90ad6 0x22744b2891313aa 0x211c3d28997067a) (w 0xbf453287890a2e 0x20aa28bc367025a 0x15ae26884ed0d6e 0xd0a2dfc5bf0685)) (q (w 0x623d2c63318c6 0x2404e83431356 0x15ac43e886f0b7e 0x210428b86331036) (w 0x4a427687a48013 0x257c48982db0e82 0x18cc09680090646 0x2f5c3a440198a2e))) (q (q (w 0x266c61886868ad7 0x243c0c485c5098e 0x2b443782cd00f2 0x310420c45bf800e) (w 0x9d413d81f70b7e 0xd141a189ab02be 0x6449789a309fa 0x131c262841883ef)) (q (w 0x1d0627687588b7f 0x244c094848704a5 0xbfc191895f190a 0x4b400c892f03ee) (w 0x6627e816d00ba 0x17409680750011 0x4b45dd400989fa 0x17bc34e407586ce)))))) (q (q (q (q (q (w 0x13b428681299352 0x62451e89a3025a 0x2594561886f1142 0x17400c800900ea) (w 0x1e92004c5170c66 0x114200cc82d075e 0x3cc3a480030736 0x207c417850708b2)) (q (w 0x2bc06c81c71116 0x9f400a80ad0836 0x57c00c81fb0502 0xd0c4d5834502b6) (w 0x181c42085170c92 0x206c1278009105a 0x661b3812d1776 0x36661284d107b5))) (q (q (w 0x1fc3cf842d1009 0x1eac00b8a79015a 0x57c4d582db1346 0xd0c13d8275068a) (w 0x1e9a06cc63301b2 0x18e43198041093e 0x2406c851682b7 0x114200cc0750032)) (q (w 0xcfc2838749073e 0x106c57980e51836 0x2bc0808015026e 0x16540fd8d030502) (w 0x20bc23c87fb015a 0x130c3c1881f104a 0x29b40e3891312fa 0x16e453c4075905a)))) (q (q (q (w 0x1a7c2ff88a481b3 0x3620fbc6331446 0x134444089d5184a 0x19244d5807503ee) (w 0x6402e8ac30c66 0x1e8a004c5170012 0x244c45082db0b16 0x29943c4864b1346)) (q (w 0x2dda004c5170012 0x2200cc0071666 0x2ee41554009869a 0x135c2e3874280eb) (w 0xe9435c86d116ae 0x11fc3a587490e8e 0x9540288a871782 0x36615b8ad5184a))) (q (q (w 0x1cc4241801f17ad 0x331418583d70c5e 0xd7447a829d0532 0x4243f5877b0fca) (w 0x4f409b8991020a 0x93c27e865500ba 0x7de1a7800706e2 0x4243f88a5f0e81)) (q (w 0x264415d42538202 0xc2409d8b050532 0xdc43bd87e504a6 0x1c0fb80f305fa) (w 0xd3c3ef824f0caa 0x4244ba87f083ef 0xc32129c6a70fc2 0x1f8432a8253141e))))) (q (q (q (q (w 0x27d2129c34f000e 0x8bc3fb835d0b46 0xbf458283090386 0x7dc12980f3025e) (w 0x1dec3f2800700ba 0x1f8432a87df0fd6 0x8120e1c4fd069e 0x2ccc1b882b7132a)) (q (w 0xdbc47e831083ef 0xba417381f70366 0x1fd42ca8af30032 0xcec3ed8ba31666) (w 0x1f940038367025a 0x6ce3f086550fd6 0x1fdc13485871391 0x12bc517898307da))) (q (q (w 0x1fc424f8943077a 0x18e43fa81010212 0xbf4514888d0c66 0x222c36584d101e6) (w 0x1fcc1b88c25056a 0x6cc12781c30376 0x1c09687e10caa 0xd3c3ef877b0fca)) (q (w 0x1a9c4ba81288367 0x29b409689850cce 0x1dd2094c34f0fba 0x17fc68a808301b6) (w 0x1344511869f0bde 0x1fcc1b88c25056a 0x261453681290376 0x199c4b289d5068a)))) (q (q (q (w 0xd3c3ef87dd0366 0xd9c004880b000e 0x2a444e140098cfe 0x5fc5de8163098e) (w 0x2eec31a806f10de 0x24bc3b8807f05fa 0x2dba041c9a30f6e 0x12bc3b883e707de)) (q (w 0x235c24c86db093e 0x18e444681010212 0x222c17e80f30c66 0xdc44d1889b0f6a) (w 0x134400386cb038e 0x20cc04188dd184a 0x24432812d06ce 0xb9c00c412980ba))) (q (q (w 0x71c094825703ee 0x21944a2808311ba 0x230c0038367025a 0x2402e88331136) (w 0x30045fe802e8033 0xa4c14685c5018e 0x58c26389c304f6 0x7942ca817f177a)) (q (w 0x23841918881102e 0xbf451482f50c6a 0x1edc497877100fe 0x1d245e040839346) (w 0x2d5c5e386271836 0x226c3da8a8b0d0e 0x31e2ca805d0012 0x304c06c80750275)))))))) (q (q (q (q (q (w 0x31c2e385c915fa 0x2ccc56a8c25056e 0x205c2ca8af317de 0x71c51488e114da) (w 0x6417f808311ba 0x230c3da80071066 0x1cdc02e80091136 0x83a003c00900ba)) (q (w 0x1c5134019842e 0x1e02e800906ce 0x160a004c5cf0015 0xf41a5405d8bde) (w 0x176331805c80eb 0x8c2041c0d30c61 0x3bc63d40c78b52 0x36619182fa81a7))) (q (q (w 0xa42094caa7130d 0x23ca0d9c27b1122 0x18d44b241bb9356 0x7de33383188387) (w 0xd4a102c67313e5 0x246c43d420f8e2e 0xc3c1528c22842f 0x8be1158b9d04c2)) (q (w 0x1a7c118c1a70689 0x98443c42538ebe 0x2692140c5dd0bde 0x3cc55442ab8b22) (w 0x12c60e8730856f 0x89c0cd8b030786 0xc3c50482230456 0x42423484910d6e)))) (q (q (q (w 0xc461de8a1c8577 0x2bba1a5c5ef0c8d 0x21121aec5d90ba2 0x1e221b7c9d30ca6) (w 0x4421b8c791069a 0x446187830b032e 0xebe016842f0775 0x28921a4c5ab0691)) (q (w 0x14cc4e843bb80a2 0x208416b87e687af 0x1f9a16bc9a30162 0x6240c1807f02c2) (w 0xf9e66583db9346 0x3174000827512f9 0x20743c883e703c2 0xd1c43843e793a6))) (q (q (w 0xf9e10983e70f86 0x262c1f6c3db104d 0xfbe66584fd0f86 0xb5a217cab1104d) (w 0x268c2ea87e7146e 0xec44a38873104e 0x10bc07a8399075a 0xf9c43b8ccb0b4e)) (q (w 0xfb2217c3ef10e2 0x10bc43589d7035a 0x332c1f7887101ea 0xb5c1d9843487df) (w 0x1fc0c3816306ba 0x141c22482db0fce 0x19fc4d183db035a 0x21dc43882170256))))) (q (q (q (w 0x209c1f7887507ce 0x27a41cf833e830f 0x141c05e825e842f 0x140a16bc1c50096) (w 0xd7647d8afb036a 0x2ed4349829b0889 0xcfc2a482d706ba 0x2bcc4f48205042e)) (q (w 0x2b5451488770b2a 0x193c33880010f86 0x1e3c436886710f6 0x21c427e8187106e) (w 0x1d2c09a8b4086bb 0x88447c86b91642 0xb5c56a825904be 0x2c8448b8c2c8443))) (q (q (w 0xece2808507026a 0xecc228820f0e91 0x24c110829904b6 0x6d45a0422185ae) (w 0x1c3c38a86d10e9a 0x141c0da83b287b7 0x1b4409a8b428767 0x114458687471642)) (q (w 0xf6c15e825f0766 0xcfc2a482d70442 0x21da09ac59515aa 0x1f0c09a82219452) (w 0x5b43c7886d10ce 0x1a240c3883710e2 0x13586ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(1,163423802697231364241838096388),(3,5704785945),(4,1067472972145860741),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(12,119989614136321549866778630),(16,240186059840861427951269478413),(20,574464631271698236443915821190),(21,125358017388681),(39,118479084213250051027828758),(41,653663775507530689626870317060),(42,9740205143287027277828),(43,9740205152083120300036),(46,1148544913740710054),(51,534850852282905445654659661958),(52,515043811100873989199422914694),(54,756688309946753156),(55,96218878648460),(56,8449514104402369257605),(58,118759605084295),(65,4501537032622733172755),(67,106115086336028),(69,134155922612397),(70,125352848924696),(76,14942214005766452543494),(80,55617339742085306919870537),(84,1582206226354241226135316910358532),(85,100067035119783),(86,95668115996806),(88,981896880563921043),(99,9445764404414980137129),(105,3579060210200169652249),(108,134152700993705),(111,7416487432919978786868),(113,454892702174224403),(127,134152700993689),(135,87421711753356),(136,688330328327437770552456183826),(137,10256777044239291965458),(138,53199119357142800555049013),(139,100617461899411),(140,118208037331091),(147,819742003801809042),(148,7121222423708645408902),(149,121501739647029),(154,261362946977894181637608783512197369503748),(159,55617081717386495095152791),(162,3837377684775725506565),(163,905324691782443161),(166,1008876143438897217),(170,905323042515001497),(172,125904282460184),(173,1103503964563890262),(185,2048733841840828639859839821086726),(190,120957017776285),(195,864777444413317161),(198,4686004453566807547935),(201,4686004453566807531547),(202,534852968530387177594783252633),(213,8523792463),(216,905331287509794949),(217,71335294196267611172470918),(219,67103352950386161659338793),(221,112161797152915),(223,10256772556582583205911),(224,1008899235531980865),(225,16443105453),(228,1026930677746671636),(230,7969822195093433688209),(231,1947304459941199242945950717706246),(249,1008911880453062808),(251,140200082071718),(252,140204243271899),(256,65300800039084272446061023127299735556),(258,876645),(259,122606016749714),(263,216058330251292),(267,166075077070097017428718789764038866812932),(272,105565263790144),(279,160630393045845194110829033518820856348681),(280,16779042975),(281,436900845800628241),(282,8560081979954259320968),(286,8781690607368437842089),(288,53332622581777),(289,1044962120432017571),(291,819750800968704162),(292,10469670977),(293,1035927981732987047),(294,1035927981531652258),(296,83571407069208),(297,9445881521099733336198),(299,382828510462550021),(304,495452590638030889),(306,106115221422129),(309,51682885673030),(316,1058471818326024355),(320,77077839408846501140946985),(321,128654404575399),(323,3726467505963193909283),(324,1031430429688012966),(341,3800358068347996520473),(347,46734143332357),(349,19607877717934596599143690807701348358),(351,46733808017427),(354,1044941228704391337),(355,11879653534),(363,3837359639037846167569),(365,16778502291),(367,14647039066893768007684),(369,14647012061241271173124),(370,140200686059696),(373,14757638481938244452370),(375,33551602663466231138893870),(385,4686004453566807679023),(388,34088551759894),(392,7969930299079091871753),(394,990890884806713396),(415,141574247866755143292279379746247659274244),(419,46732801245209),(420,1062975419631083653),(421,140754603131111),(427,7895737939986469216326),(429,4501537034272001007666),(430,76773873802378328452628521),(433,193137991266166129909121024006),(439,14362771575),(440,12886376583),(443,1728693),(450,1153027619828375712),(451,89070240825411),(456,887298196832829572),(457,109412279795844),(458,950348591616016516),(459,1022406185653944452),(461,55531042054180),(462,2150185509078721673959301611405318),(465,3800484190580187258921),(468,11953868503918762827780),(469,11953940561512800755716),(471,15302434957),(474,125358017413317),(475,112163609419908),(476,963835197752254543),(477,3136275284443231682585),(480,179226167279687),(481,179227241021511),(482,179227241136199),(484,14362935495),(485,15436677319),(486,15436792007),(488,125906966806580),(491,1099008066954502313),(493,6186375113058238554946178446917638),(502,8117432171532124684341),(504,531485236082286662),(508,69823436044571310682349701),(515,14942340130748496445506),(516,17613995142108063862262410956039725062),(517,923326993851793540),(520,46734747377693),(521,3984965149811403989012),(522,986377388634980484),(524,128657491853447),(531,1153052362061488304),(539,869295345208893593),(544,828762947891454104),(545,53332622417941),(547,990887036314665093),(550,18445188629502782599727253331441336326),(552,1513254010118275088),(562,1008921229187940496),(568,531472589483319315),(569,14647120165776485146642),(573,75566940623001157042356370),(580,4353895523839958990921),(587,999917878962077846),(590,1013420427614150680),(596,454910296507883556),(602,1270067323734286354),(603,51683154108442),(606,140754603131115),(607,8264920555728881647749),(613,15034196124),(615,1099004218328064201),(625,477897147441575265350059556917),(626,923333041971241093),(627,12913288357382577635358),(635,1008928926708973726),(636,1144037465621479582),(637,1144036915530088606),(639,1482922),(645,382835107532316694),(649,529870376669163829950157144080),(650,633895425966095133300089233584),(652,34636696854548),(661,250093812170447533423001124868),(668,15772475565),(674,1062976521021980841),(675,869289847180992665),(678,59380608049188),(683,127558718357613),(686,129757943210180),(693,12433402773495636606980),(694,128106528039079),(695,1148524018590261382),(696,1153052360249286801),(697,77378373718302819108585624),(698,106114214789273),(702,1071984270166769830),(704,8781690628810659405990),(731,737844303674773939675023573027),(734,1941739),(735,1053966022695166087),(737,1062944630419726469),(749,139653010940059),(752,1126029660825821317),(754,1648378493627318318),(755,1648386740300103726),(758,9224435015574619545770),(762,1148547113166889158),(763,3837377677627759034389),(764,77380661366798129219289256),(765,1144045712696983726),(769,69826908110910),(772,112711754424477),(774,549490837693325338),(782,69826371108926),(785,797228950245154852),(798,135805525623013),(799,140754603040999),(802,12282405017),(803,140754603131118),(812,4685936913316762279977),(837,1026930677746671685),(838,125906229469337),(842,463922444504834121),(843,14456936645536870513363243336462368772),(844,131403183644834),(848,140754603065566),(849,62870636635070971071570060),(856,14351864145614343290884),(857,14352044320389790793794),(858,126456052408487),(859,423386199433338905),(860,14647012050793696116740),(861,8781695141208057897161),(862,14794586003383372529668),(863,14794766178158820032578),(864,14610172612439680614406),(865,1004400035360940166),(866,15089787958356128956422),(867,123160269340827),(869,53330676531217),(870,3350793),(871,3219725),(872,14351918195407746891782),(873,1076457628526428294),(874,14757800630218742456338),(875,14794640053176776130566),(876,3187039),(878,10219793473103403728900),(879,3219733),(880,531485236149411907),(881,1338767789881998520019520950681604),(883,3252503),(885,3350807),(886,3219739),(887,2056373),(888,3350811),(889,9445746397714998100125),(892,3318049),(893,12148088985),(895,3252517),(896,118209782292633),(897,2068969203979851894350259825983492),(898,77379554490089514397335704),(899,71939646596774211337511113),(900,1126026361217089638),(901,3219755),(905,140200685994144),(907,3219773),(908,3219781),(912,3350845),(915,89070240825351),(917,14499438098204019703812),(918,134705677983913),(919,140754602934447),(921,3252551),(922,3285319),(925,32947139744651717431099458),(926,35667149056307537937506339),(927,14610298737421724516418),(929,14499618272979467206722),(930,127008962420909),(935,122601385664534),(936,3285357),(937,89070240825423),(938,391851654649405465),(939,172883715516359266756832274683508545830942),(941,531478638207057970),(942,486444290798067748),(944,8449514108801221181593),(946,94568872820868),(949,756693807639068712),(951,864784047455862836),(952,1144003375592931454),(953,1026909785281298532),(954,729668911339962396),(958,1035916984536039526),(965,572022030372397118),(969,98531808189608669645176854),(971,89070240825428),(973,1103508359388889140),(977,810737003167514676),(995,729666712316706840),(998,756693258285949060),(1011,864780198695960640),(1014,1053962173263609884),(1029,12886179893),(1040,8043699256026075586624),(1043,12886310965),(1053,148380726074083323128878091581093799051268),(1065,1724197950976484900374946167070729),(1068,8633995047142119637016),(1070,14462634679850527547410),(1076,128657491853396),(1087,981896880564035668),(1088,1125995025135698054),(1089,986377389238960260),(1090,34088551882774),(1092,8412471988114417819676),(1093,3579051178260359749652),(1096,7121240444705097097350),(1098,11602029752402043787644045980056605914803732529156),(1100,2089114),(1112,106114751643782),(1114,29319587252308867069149188),(1116,97318390186118),(1120,7121267466302190198918),(1122,869292046472691846),(1138,53332421566496),(1139,423386197889835030),(1140,436896996973273119),(1141,4353823461296977666073),(1142,4058752127206357917737),(1143,35667370430758769427734575),(1144,486444290798067732),(1145,119860459053203),(1147,15089733908562725355524),(1148,2150158270771006118228631549427716),(1149,21103644608686866427977736255699025926),(1150,1582191373794258791636246970105860),(1151,1153027619627073705),(1152,1026915284315185189),(1153,8523265057397478129798),(1154,463904850171019305),(1155,468418894219214865),(1156,140750441783456),(1157,59380540940324),(1158,905318643394617489),(1160,4058752127205888016406),(1161,16778518685),(1162,193140408490553001469529890820),(1163,5839167508),(1164,126457260343401),(1166,3837377677628564643910),(1167,35667370430758769427669033),(1168,1004372544080232558),(1169,69825498636320),(1171,9076870067985375895718),(1172,4161200135),(1173,2150158270771006118235229424582662),(1175,123706669244563),(1176,833265447134036008),(1177,1049449226176331828),(1178,95668115996756),(1179,56631627382820),(1180,35667370430758768555114516),(1181,1144045712696983723),(1182,9076798002144061104275),(1183,11879653440),(1184,8523364146487569604777),(1187,47834460618772),(1188,869292046204256390),(1189,4353679326865300561939),(1192,34088551882790),(1193,574469467638996418572978274436),(1194,1148555359436677303),(1195,30240126828564),(1196,8412580045369423429668),(1197,2023578),(1198,101167351939222),(1199,140200082071702),(1200,1044936280230928520),(1201,129754184655011),(1202,16778649773),(1203,16778535071),(1204,572024229395619902),(1205,129754184671405),(1207,7563944286425543966854),(1211,1026915276597567525),(1212,999887088878067862),(1213,1148555360443678815),(1214,2089130),(1215,1859765),(1216,572024230804463647),(1217,8523395679382683590806),(1218,16778633379),(1219,869290396399935622),(1220,9076798002144061079635),(1222,7932928714643535429766),(1223,69825297104947),(1225,1744450650320982405170890815881220),(1226,1582191373794443236556237485244420),(1228,1794207),(1230,1153061707910537414),(1231,797232802361991302),(1232,1076430138118160446),(1233,11611168925),(1235,59929893904416),(1237,1794205),(1238,140204243271902),(1239,134153372082329),(1240,125907034874009),(1241,10537320595),(1242,3800358072196287201288),(1243,93468958580882),(1244,3800484172986323378212),(1245,64874877435911),(1246,1040457422434017446),(1247,486445941139087381),(1248,9003056068993060774021),(1249,1144042962843959422),(1250,328785314464317460),(1251,1062962223813861533),(1253,9445795929614049476777),(1254,382851052867067929),(1257,974901),(1258,1925293),(1259,328785314934104084),(1260,13221142548),(1261,3578997135614385790996),(1262,118209782390937),(1263,55531042054164),(1264,3837377677627759034388),(1266,1026904284635504661),(1268,8188108877),(1269,486445391383535689),(1270,5839167556),(1271,8744639491584524615813),(1272,1941626),(1275,3579051196402905620505),(1276,328789163828871193),(1277,1053962173263970376),(1278,59380608049219),(1279,14462598659850004201478),(1280,1153051260939010159),(1281,53331682893849),(1282,729668911339962433),(1283,89070643503128),(1285,752158315597078536),(1286,6612357716075587688611270137028643),(1288,46732801245204),(1289,454893802491289620),(1290,7416383839136856023180),(1291,8255086612),(1293,990911776400056467),(1295,454911396825079828),(1296,83015275585556),(1297,140203706269879),(1298,382835107532316680),(1300,1876149),(1301,1925274),(1302,101167352160406),(1304,139650862661685),(1305,117656267997263),(1306,30240126844950),(1308,15053020595190753755202),(1309,12953493673),(1311,869295345141883030),(1312,1058467420078162077),(1313,574474000999981850562608422937),(1314,311984466314865308045613858822),(1315,118209782194323),(1316,70125113957525223174881433),(1317,713079154663467799570886598672),(1318,3252549),(1319,126455314186407),(1320,69826907979838),(1321,884787),(1322,531478088451285062),(1323,1148552610657673382),(1324,2007194),(1326,127005204226211),(1328,140203236565190),(1329,11544002613),(1330,12081004609),(1331,12349530247),(1332,531472590490353686),(1333,8255086660),(1334,12282405033),(1335,3800421139085892444185),(1336,9408879927316784357544),(1337,109962438172777),(1338,140204242903215),(1339,463904850171043881),(1340,1053965472738410592),(1341,12953510069),(1342,1053968771273293926),(1343,8560284664479895593158),(1344,1107986675685253289),(1346,1582186419313723367543556622385158),(1347,3837377677628765667349),(1348,36876591420795475506798642),(1349,7248453652),(1350,55531041759252),(1352,16779141293),(1353,8191327264457341984921),(1354,1153027619761160345),(1355,1810651),(1356,121510666272797),(1357,1153047961397362790),(1358,140750441807905),(1359,9003056068993060765828),(1360,9445881510651823202480),(1365,62870636594534725597626501),(1366,8523395679932774949014),(1367,1153047961396887585),(1368,127558718357677),(1369,1582191373794258791633498526580740),(1370,29620711947609596695445539),(1371,14698127507),(1372,9445804936813304217769),(1373,7969885235041178214486),(1374,9408902454662783312048),(1375,123708011552928),(1376,140200014823574),(1378,16845832373),(1379,2576128491667288936085706539925510),(1380,633902378359595103555808583705),(1381,123708011552925),(1382,1153052362061512813),(1383,995408229403304106),(1384,118209849516191),(1385,1108003718182658195),(1386,5704458259),(1387,125357748199465),(1388,1040492),(1389,14966071328),(1390,3837386668332527419400),(1391,83566440718357),(1393,8302034753246813757600),(1394,126454307012661),(1395,135805525598404),(1397,128657491853484),(1399,1053962173263904832),(1400,1053962173263806516),(1401,3837377677625947004933),(1402,3837107435809445978117),(1403,12961311734124079252163651856108781572),(1404,436871705521192977),(1405,2576128492272046993798200480104454),(1407,463926291654434857),(1410,973056536625236998775969464324),(1411,463926292661215268),(1412,46734747344921),(1413,1053962173263822902),(1414,262470492148165809933201719312),(1415,1053962173935091798),(1417,4990047236500343923828957760905298),(1418,1677885447),(1419,47834460299289),(1421,8486466100307448537113),(1423,1148555359034204353),(1424,6107602964),(1425,1053962173263708200),(1427,8634085144973324542048),(1429,1724197948860421944642633392504836),(1431,427859558866821140),(1436,3837233542096906035205),(1437,59929088598036),(1439,12953493657),(1442,134153372098741),(1443,2147688455),(1444,4353900032386247475235),(1445,3837251552646923583513),(1447,468400752277372933),(1448,53331682893841),(1451,486445941138989091),(1452,118479416146543790589607942),(1453,100067638698036),(1454,9445746397716005068960),(1455,51682885672982),(1456,184663529318678545),(1458,1107991623487627430),(1459,1148524020133961894),(1461,436865108451442708),(1462,468400752277348360),(1464,3837377657284981891077),(1465,807172572763133262769930436646),(1466,247607957051727731906119254020),(1467,19607695129203419520865495694713159684),(1468,1153027619761332384),(1469,1148552060566462679),(1470,564532698138107373520033136656),(1471,1153061708313092311),(1472,1099008066954502345),(1473,9003042556537058533396),(1474,802215371738705572508440141844),(1475,100063477383175),(1476,696387),(1477,31433584114150981452881941),(1478,794703),(1479,3837283095438648746009),(1480,436879402505281544),(1481,4686022498755132506159),(1482,6107603012),(1483,220690126978818056),(1484,752698978318211617057430175752),(1485,1819489437118480400),(1486,463904850170945558),(1487,117660629778485),(1488,3837377677625946963973),(1489,15369437365),(1490,257510570782376071020819980296),(1491,58337054090504974547550261),(1492,69825498669088),(1493,140200686059680),(1494,328785314866995220),(1495,9224480048819295674536),(1496,486447590608248900),(1498,499956736397221924),(1499,4501537032622934736915),(1500,6509813783),(1501,864791196161343640),(1502,9371936876480968237182),(1503,1062955626542637201),(1505,572010484829167641),(1506,486445941139349572),(1508,69823915659915026832359586),(1510,572024230268117079),(1511,572024229194113079),(1512,531476439183843350),(1513,3837386668332997222408),(1514,123153825669144),(1515,14499438109751106387972),(1516,468429893161033796),(1517,184665178854596613),(1519,125357748199527),(1520,38387305919409498479984711),(1521,486444290798067765),(1522,8707854107422362206348),(1523,212947450041573385342862540804),(1524,2109625640120602663034315274764292),(1525,160627567726412864958653021312499385942020),(1526,1040457421293019305),(1528,35667370430758769427931209),(1529,205521622862499596563317391364),(1530,572022031244836955),(1532,314472437127551913360682901542),(1533,531476438915391558),(1537,19608202219155280939571775580621897732),(1538,14160666644),(1539,6161744005855139651654),(1540,53332622417945),(1541,46734747541529),(1542,47834460495897),(1544,59380608049220),(1546,7121271971548869959767),(1548,973056536625205464232729034756),(1549,118780098020886115820675078),(1554,53332622712857),(1555,292170473846228521325665894420),(1557,65427720544329),(1561,53332622319625),(1562,140754603163879),(1563,140754602025055),(1564,13423386765),(1565,1040457421427155113),(1566,905319193217540233),(1567,70730204146695338711990296),(1569,3837377660033761067016),(1570,4353900032388126613551),(1571,14610258190179724689414),(1573,572022030170857527),(1574,53331682893845),(1576,122060489244829),(1577,1044936279962468497),(1580,117658147291287),(1581,1053967671761666148),(1582,783714856385847430),(1583,1747431843080552464),(1587,69826908110942),(1588,105563317248024),(1593,999917328065290387),(1594,454910296507785241),(1595,1053962173263577112),(1596,9003056068984536997908),(1597,3579060193705750372372),(1598,2023594),(1606,3837359656632313913361),(1607,463901001746030614),(1609,869290396399902854),(1610,1107991623487398038),(1611,119988322805682997972582406),(1613,9371972910221762240575),(1615,990898031430869125),(1616,16779010205),(1618,121508987576373),(1620,17114046611),(1621,16779141295),(1622,1925295),(1625,184665178586136593),(1626,436871705521209361),(1627,224854423273500),(1628,262470492037476332793594544156),(1629,572024230804963375),(1632,126456722931765),(1633,126456723570790),(1635,125355600715860),(1637,121508920295477),(1639,1941631),(1641,118210453495961),(1642,531454995149824019),(1643,2023605),(1647,140204578537635),(1649,1125995574891511942),(1651,2576168112700570624422408457125954),(1652,127005942538409),(1654,810737003167514689),(1660,6383303118964600709204),(1661,12080283713),(1672,64877494984711),(1674,9224480048819228442774),(1676,963840147165290563),(1679,10469670965),(1686,21103746035596512866925192324785225734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1842e181d1097d 0x96c16f86f480c3 0x64405c88fd0396 0x185422485010a0e) (w 0xad443688670502 0xf1c52a88728767 0x21e42be88f9077a 0x9644dc821f0446)) (q (w 0x213c32a82810766 0x33c19f8549022e 0x21b443389a30fce 0x4b41ae816d0f1e) (w 0x165427e85c500c2 0x20dc4358a2910ee 0x1da2030c871030e 0x96c2f380b505be))) (q (q (w 0x45e11589b9176a 0x8342a48be908fd 0x21e4130822b022e 0x191442780610b42) (w 0x4b451488770b2a 0x20dc438878f026a 0x21ac1ae8689030e 0x45e2fb89e080c3)) (q (w 0x165443883a7042a 0x4d42e48060826b 0x61c41b82210b8e 0x4d60c383d080c3) (w 0xa060b6812d02e5 0x2bcc3428ad5042d 0x4d443b82810f86 0x21b443380610b32)))) (q (q (q (w 0x207443881870f1e 0x11fc1d28cb880c3 0x1a1c31386730cea 0x61c0b6886d10ce) (w 0x20dc110887100c2 0x174c0054061830e 0x271c53e41358b9a 0x330416986830d02)) (q (w 0x171441883510fee 0x61c3378686830f 0x1a0c3408a7c830f 0x61609481848443) (w 0x233216fc34f10f1 0x1f5a1aec7d7000e 0x21e446680070c8a 0xe9c35c43b394f6))) (q (q (w 0xf9e35688da87a3 0xfbe1bd82d31061 0x10be176879b05f1 0x1a72164c2c906f9) (w 0x3bc54644458cca 0xa6c1ed82bc88b3 0xdf41f38b0917e6 0x278412c83a5056a)) (q (w 0x4dc4eb8ab308b2 0x225c3d880ef16c2 0xfbc0d68367117e 0xecc431859515e6) (w 0x261a1edc8cd102a 0xf6c3fb82f90386 0xf6e41883ef0f66 0x1aa4471820515f5))))) (q (q (q (q (w 0x26ba1f3c8970f62 0xf6c3eb8c930386 0x28ec1f787b31062 0x139c1af8b9287b7) (w 0x1ca436c86d10d66 0x41400f841d0756 0x140c50183d9016e 0x4dc2428b21142e)) (q (w 0x7e32a80ef027a 0x1a4a1ecc3db085d 0x2c7c47142ef85de 0x2c7a1edc66f0ce2) (w 0x6e465943ef8cfe 0x14640c888e6885f 0x4ea0c8c105026e 0x20544558051155e))) (q (q (w 0xf6419787d7065a 0x4f407787f688b3 0xad41c081ad03ce 0x14422c830704ba) (w 0xcbc3eb88ab1232 0x218c356832d102a 0x20c222cc3d90766 0x4f40d68479957e)) (q (w 0x13bc458449181de 0x117435683810a46 0x8141d544bf8942 0x2d64210892b0e32) (w 0x2b645b084851642 0x79c12b87f701de 0x11641e784bf035a 0x22fc44b87b30f62)))) (q (q (q (w 0xcb440a832f0fae 0x238c1b0835f07b2 0x23341d9886307de 0x14424888cc8757) (w 0x333c30b44599156 0x79c3fb845908ba 0xcbc3eb847906e6 0x1774356832d102a)) (q (w 0x19541ed83ab0d26 0xfbc47183b310c6 0x2d7c46643ab87b2 0xd1411086f309a2) (w 0x79c1c088b102be 0x235408486ad0f66 0x218c19787d70756 0x23321edc3d90766))) (q (q (w 0x23541ed87f7162e 0xf6419787d70756 0xf6e66b869e8757 0x19bc47183450982) (w 0x29f42e2868715b2 0x175c41843ef8b7a 0x15ac22843ef87de 0x38447e8051061e)) (q (w 0x31ec26d842f0276 0x1a7c33288d50212 0x22fc44b87b10cfe 0x10be26881bd17b6) (w 0x17ec04f80a703e1 0x20c416983810c2e 0x141c224842f013f 0x20543fb81bd1812)))))) (q (q (q (q (q (w 0x1f5c1d588db065a 0x218c1ec8655065e 0x106c20783ef0766 0xa4449d8616885f) (w 0x1124418808505a6 0x2abc2834459881e 0xfbc22c83ab11b6 0x2a742824459885e)) (q (w 0x1a8223cc4490c1e 0x6b44c382af15b6 0x11e2248c56f12fa 0x124422c447989a2) (w 0xeac46d87b3085e 0x185c23c86a0885f 0xe044c385f30c26 0xd140af88b088b3))) (q (q (w 0x11e621782210f66 0x1ecc65589870701 0x11e623c842f0442 0x10bc23c89ab14f9) (w 0x1124344809e88f3 0x1fdc3eb81bd0a0e 0x2c6c466409f91b6 0x27c471869f0cca)) (q (w 0x1fdc1108c0909a2 0x20c204fc8db0fae 0x88404f84919522 0xeac1f7842f08f2) (w 0x124204fc3d9065e 0x1a1a1f7c40f0442 0x28a446f442f8cea 0x2f45d2869288f3)))) (q (q (q (w 0x171c1f3844d0096 0x107c26a84dd08f2 0x225c3d885070a06 0x238c338832d102a) (w 0xeac46d809f0d52 0xf6432a832f0fae 0x27fa1f3c3b310c6 0x6f40e281b5041e)) (q (w 0xbb445f87b107ce 0x1f5c1d588db06ce 0x269a1f3c3d9065e 0x2d3c12e88f90266) (w 0x16cc14e810305ce 0x1a4c184830b09aa 0xf9c1af82271976 0x205445f88970f62))) (q (q (w 0x1aa44718671065a 0x1f5c1d588db013e 0x218c1ec8655065e 0x133c11043e78766) (w 0x58c3fb42218c82 0x11542838a7d037a 0xd1449d86150892 0x237c3cd82210686)) (q (w 0xf9c2c285951232 0xdd4196881505da 0x236c04f86a907de 0xf6419787d70756) (w 0x238c33886870b8a 0x29f204fc09f0d52 0x1df413d815f09ca 0x32a41a183451356))))) (q (q (q (q (w 0x19540a688e30cfe 0x268c27e83b310c6 0x21e41a787f71062 0xb7a110c8cd013e) (w 0xd7443c42df813e 0xb54555435d813e 0x1fc353825308c6 0x18d4046877d11c6)) (q (w 0x28a44d1892f0c66 0x4b40f0883105fa 0x236c16f87f706ba 0x27c43c87b30442) (w 0x8861b38cc3013f 0x94e35482d308b1 0x4a413a81770521 0x8dc13342df930e))) (q (q (w 0x27c572884a86bb 0xeae07a8a8a86eb 0x27c42581870e11 0xb244c343b386ea) (w 0x78c1d942c986fe 0xdd6110887906ea 0xdd41108a9b10f1 0xece0e18ce286eb)) (q (w 0x20c40c38bbf0e11 0x88443c83510fee 0x19c44f8809f1096 0x21e41ba86a911c6) (w 0x6439f409f8442 0x324c0a18a3e830f 0x88605983e08287 0xe021bac0f513bd)))) (q (q (q (w 0x81c1a243d985b2 0xd0a008c01107cf 0x1a7434f80110d32 0x16c13440118cfe) (w 0xfbe095893480b7 0x3400b8bc31269 0x2b043db800f000a 0xfc051809b014a)) (q (w 0x1e3433687a7007a 0x1de4194800088ab 0xf401f8ac108aa 0x11563c68a670c9a) (w 0x1de4194832506e1 0x1c49a445994ce 0x3c002800d0fce 0x116405280a30136))) (q (q (w 0xf842248ae288f3 0xf860f383bf00a2 0xf843cc86ad16b9 0x1e042c787a708b2) (w 0x19ac04f8a67064e 0x2b044d584fb03ce 0x11e4336803d007e 0xfbc05184550f1a)) (q (w 0x11e4190878906ce 0x299c051809b014a 0xd443ba43e18f1a 0xc843c483e107df) (w 0x140068a6708f2 0xf418f878d001e 0x1eba1f0c78d007e 0xd3c3f344558032))))))) (q (q (q (q (q (q (w 0x11e61a8878888b3 0x125c1cc89ed0f4d 0x1e64268844907ea 0xf414085030a0e) (w 0x10401d87950062 0xbb403a83310f02 0x124651487ae8503 0x26c0d681f50502)) (q (w 0x3400b87970146 0xf40a8800f000a 0x2aec28142818076 0x12fe020803d122e) (w 0xa06140832f00e9 0x1ebc2d48ab10f09 0xe641fa8799073e 0x77c3d3833513da))) (q (q (w 0x13442248775092e 0x12fc281850701f2 0xec01e81ad00ea 0x1e2400b82ff0082) (w 0x3400287970502 0xf40a883e1001e 0x1aa434f40758076 0x136435487708503)) (q (w 0x3c002800d0d6e 0xcd6003879107c2 0xb9c35c871b06a5 0xf843ca803107eb) (w 0xcb41158780897f 0x18cc33182f9013e 0xcd425f830f1592 0x1e4407280f30212)))) (q (q (q (w 0x245c07a8789000e 0x1adc26c877101a6 0x1400683e10caa 0x140068017001e) (w 0x34e0078075140e 0x24d217cc59b0f5d 0x26c05280a301a6 0x13e425c818281a7)) (q (w 0xddc24d43358bb6 0x6b405183350cca 0x134428181bd0eea 0x281c020803d092e) (w 0x34007801700ea 0x119c6054377800a 0xf4006849b0f2e 0x130e020800f000a))) (q (q (w 0x1e2426186650669 0x6b40de877506ee 0x1e9c24b84d10a06 0x28c020803d01a6) (w 0x281c002800d002e 0x24d2069c00f00ea 0x28c04d84d90d6e 0x126c3d383e1014a)) (q (w 0x104321803d0c76 0xddc33f877086ef 0x5c03a8a0701a6 0x1d60078005001a) (w 0x34e48580270a95 0xdde03a84870955 0x740fe80190435 0x292c1a3813910a6))))) (q (q (q (q (w 0x6f40e3879506a6 0x1b5c38e86f70d82 0xc415086d10dfa 0x2b540da879d038a) (w 0x3400b8a070f2e 0xc34187800f000a 0x2aca10dc3e10caa 0xf843ca879d0422)) (q (w 0x12ae16c82688543 0x1ebc2b385ab18f1 0x325c00c83c10f02 0x56c36286c10e72) (w 0xf43db833506be 0x28c3ca879d0062 0xf6219ac3cf07c2 0x99412e44c38d52))) (q (q (w 0xf8417f87810672 0x1b044de845484cb 0x1edc19a835f0f66 0x1e7401882650986) (w 0xddc3d3803f0f2a 0xf8432a895705da 0x325c255878084cb 0xfc01d87950062)) (q (w 0x26f43d943358b0a 0xb6419c44558f5e 0x1aa4261c38106fe 0xcd4360835f0ee2) (w 0x14006830704ca 0x40c17f879d0062 0x3c503895705da 0x16b4255426587c2)))) (q (q (q (w 0xa843c0803f0076 0x1e5c257826512a2 0x6b41f0807512ae 0x71c3c881b5038a) (w 0x3400b81bd0eea 0x86c099812f000a 0x9b2132c00f140e 0xec19682d90b5a)) (q (w 0x26f43d7426d807e 0x8ac55987b315e6 0xfc3ca879d04b6 0x163c22a42a187c2) (w 0x120219ac03f0b2a 0x1ce41e085670c56 0x8ac12e829b0d8a 0xf843ce8031120a))) (q (q (w 0x265414d825c88ab 0x2bcc10688fd16ee 0x11543d989bd0f5e 0x9b43c083350542) (w 0x1e543ce83cf0f2e 0xddc3d38655007e 0x71c3c881b5038a 0x40c002800d002e)) (q (w 0x86c099812f07c2 0x9943c4800f140e 0x86c25780748437 0x9960288adc8437) (w 0x140c268815b05f9 0x5c10d8377007a 0x9b60078005001a 0x10401e8c05093d)))))) (q (q (q (q (q (w 0x1400687710cca 0x3d456d87a7001e 0x1a3c18385648543 0xfdc04f85851806) (w 0x119c31583991306 0x302c2428449016e 0x1e543ce803d0a0e 0x3d41f080410076)) (q (w 0x74150850309a2 0x3d4512813712ae 0x1e5c257826d0f12 0x1400680170436) (w 0x19540078a0700ea 0x86e1bb87a707c2 0x2c2400382e1097d 0xf8417480f30c5e))) (q (q (w 0x140068a070f2e 0x24d2136c21b001e 0x86c317826d0902 0x86e05280a30136) (w 0x9b612c80b504b5 0x1e24150c32f029d 0xc1e0ef803b007a 0x34002834d0fcd)) (q (w 0x15245294335801e 0x1e9c47489ed0d2e 0x8540b98799094a 0xcc432487810f5e) (w 0x1e7401882f505fa 0x1b2c09680750f2a 0x1f9c19a87890436 0x3c1f08797002e)))) (q (q (q (w 0x1b8a1bbc005001a 0xba4240847f004a 0x1e54018862f05ce 0x1bec3c0445587c2) (w 0x1e7406884ab91fa 0x12fe3c483e10f2a 0x12fc240846d0955 0x1e241f087950f3a)) (q (w 0x12461d384908957 0x12a43d744bf890a 0x1bec51487990f02 0x1d44f687a7094a) (w 0xcd43c487970436 0xddc0078005001a 0x2ee424884aa86ef 0x1154186830b06ee))) (q (q (w 0x4b436583350f12 0x5c3f387970436 0x19540078005001a 0x2b6c24f433587c2) (w 0x1e9c233836b0cca 0xf44f6847f06ef 0x3400b87970082 0x1e22233c00f000a)) (q (w 0x9c0128957097e 0x14006879707c2 0x245c1bb4491801e 0x1e5c020803d0902) (w 0x3c002800d002e 0x179c13083c286ef 0x1d0c23887330ece 0x1e9c26988f90e7e))))) (q (q (q (q (w 0x5cc39e8799094a 0x1ebc20e82050b2a 0x28a428385030f02 0xd341b584550df6) (w 0x1e543ce803106e2 0xd540a6812d00ea 0x5c1bb847d0922 0x1954000833508ce)) (q (w 0x1e5c3f383e10436 0x1d6007800d000a 0x58c04289d50831 0x4ac0ef81830312) (w 0xc1c3b2879706ce 0x1410d877500ea 0x116403ac00d001e 0x536007800d000a))) (q (q (w 0x11e40a68b3f0435 0xf4150407580ea 0x1de403a81ed0076 0x17a42be414d962e) (w 0x11741fb41738f66 0x5ca10dc0410076 0xfc10d879914de 0x1eca0b9c3e10082)) (q (w 0xf84537839f05f2 0xc41fa82ba8437 0x1e02018c3e10f2a 0x86c3cc80310b5a) (w 0x245c079839902e6 0x281c2df8ad513da 0x140068775060e 0xbb41b3814d001e)))) (q (q (q (w 0xc61f0865500ea 0x1344243870500e9 0xf840078a070d6e 0xc1c01881e70d5a) (w 0x3c0a6877505da 0xc603a8005001a 0x14006849d1409 0x15a20a6c007001e)) (q (w 0xefc34a822b186e 0x1043538a61013e 0x19540a6879907c2 0x53c198878107c2) (w 0xec01e807503c2 0x1f9c00387790eea 0x3c002800d0ee2 0x1ecc4bf805c82e7))) (q (q (w 0xfc0b987af0746 0x1e040a687990082 0x1d40f0814f0662 0xd3c3ba803b007a) (w 0x1f9c003877907c2 0x1400687710062 0x28a4046403f801e 0x29cc01f800700bb)) (q (w 0x1dd40f0814f0662 0xec01e814d069e 0x1f9c003877900ea 0x3c00680050062) (w 0x18d41f3815a8063 0xf4006816d05fa 0x2afc3c2403b8062 0x34007877503ce)))))))) (q (q (q (q (q (q (q (w 0x1e4401d8075000a 0x13b462587b68077 0x1de4251849709a2 0xc43d3803b000e) (w 0xf8432a8041007a 0x294051893500ea 0x2b2c3c840318136 0x341f7878500ea)) (q (w 0xc43c4800f000a 0xd9c0188370800b 0x16a430d4005800a 0x19fc222400d85b2) (w 0xc62cd809e801f 0x17ea01dc55f0795 0x157c1e6403d8abe 0x106299809e807f))) (q (q (w 0x27a03ac5ef013d 0x15fc04f409b8af2 0x2962bd809e8147 0x27a0a6c57d013d) (w 0x157c126415b8b06 0x86e2af86b482e7 0x27a126c5a1013d 0x19ac04f42a18b3a)) (q (w 0xbe62af85ae8577 0x27a183c5a5013d 0x168c04f43358b3e 0xdde334809e86e3) (w 0x27a1d1c663013d 0x14ec04f423f847e 0xf362f8809e8797 0x27a1e3c3c7013d)))) (q (q (q (w 0x15dc04f42398472 0x916122809e87c3 0x27a1f3c9bd013d 0x2a8404f43ef94ae) (w 0x11162a2809e8833 0x27a22ac55f1231 0x1cb404f423d847a 0x119e2fa809e88b3)) (q (w 0x27a238cabd013d 0x240c04f44799702 0x1276589809e8923 0x27a254ca61013d) (w 0x2f2404f44ab986a 0x134e4ce809e897f 0x27a26bc6bb013d 0x1d1404f44db9876))) (q (q (w 0x13ee2c0809e89cf 0x27a282ca5d013d 0x17e404f450d8a72 0x14ce4a0809e8a2f) (w 0x293a29ccaad013d 0xfe404f453b8abe 0x92e2af824a87f3 0x27a121c243013d)) (q (w 0x29c404f454592aa 0x15de31f809e8ad7 0x27a045c08b013d 0x157c68a4579924e) (w 0x157e2af8bae8af7 0x27a2becbed013d 0x1c1c04f457f99d2 0x160e521809e8b03))))) (q (q (q (q (w 0x27a1ebc3d7013d 0x1c3cb409f8696 0x162e0768b6a8697 0x166e26e89810a05) (w 0x264a043c087109d 0x231414a459d806a 0x14218807f02be 0x2c8456a88f88b3f)) (q (w 0xf045a445a195e6 0x2b600280ac8b47 0x1b0a2d2c0051101 0x1401445af800a) (w 0x16e600288b08053 0x22e22dfc0050da5 0x142b745d9800a 0x45600281148adf))) (q (q (w 0x102a2edc0051181 0x14448440b800a 0xe5600283948bd3 0x10522f7c00512a5) (w 0x141cb4415800a 0xe460028390872f 0x220a2f8c0051189 0x1424845f5800a)) (q (w 0x17de00289868923 0x267a2fcc0051319 0x144a445fb800a 0x183e002896e8c0f) (w 0x19a31fc0051925 0x140344067800a 0x138e00284e280d3 0x4a2331c00518b9)))) (q (q (q (w 0x140d94129800a 0x61600281848367 0xb7a129c00504a5 0x1416442df800a) (w 0xece00283b28593 0x2e9a0a1c0050285 0x259c1bd4005800a 0x75c2f84669815a)) (q (w 0x2a2335c38506fa 0x26e4621829b016a 0x274c1878a77032e 0x2b2054c22b05c2) (w 0xdfc15481a10192 0xafc07d852a816b 0xafe08d80ac8193 0x15fa34bc2750159))) (q (q (w 0x46c18b457f8656 0x1a661998607062f 0x1ad62c2858708e1 0x16e235dc0750d35) (w 0x1b2e1be86c383ae 0x17c4142815f0309 0xccc52441858bd2 0x179e15285e68da7)) (q (w 0x124236cc5f70add 0x2dfc1e4449183d2 0x7360f481cc8db7 0x420f4c5ab1381) (w 0x463548a750db2 0x174613d85d10525 0x232236cc33704dd 0x7043e946e3800e)))))) (q (q (q (q (q (w 0x28ec42341c18dc6 0x175c2e78b268dc7 0x1bce41682df0252 0xb2c37981151191) (w 0x28ec423882d10ea 0x1fca37bc1c110ea 0x257237bc6f706a2 0x1b8a382c1a1033e)) (q (w 0x7060e088750dee 0x28fa371c2cb11fd 0x4fe31f823b027e 0x1bde169832f05c9) (w 0x211c1a78b3f10e9 0x24c177470786a2 0x2c8467387570336 0x1c1c3e980ef162e))) (q (q (w 0x139c46c89e9040a 0x19c4464882d111e 0x24e1a888470c9e 0xbbe112873116e5) (w 0x8141cf85a10e86 0x12043158b21090a 0x16cc48f885e8e0f 0x236439d8649168a)) (q (w 0x1204210862b0e0e 0x3bc58b84851642 0x22dc44787a90fa6 0x2cfc0e088110b1e) (w 0x19c432780930d0e 0x21d41a888471192 0x177449c4093869e 0x217c468822b001e)))) (q (q (q (w 0x19442c78321122e 0x1f4c255837d01de 0x237437b867f0d52 0xd3c43a82d30126) (w 0x20444168351108e 0x20b2049c8c90382 0x6ec00b41c18c12 0x6ee41689a300fe)) (q (w 0x5fc0c481630991 0x1fcc37981c10376 0x20b4049887505a6 0x6ee46487d3000e) (w 0x95c4eb80e5042d 0x2f540ef80048383 0x232441688dd0002 0x6ec09680930fe6))) (q (q (w 0x57c2728a788003 0xd144d589d5002e 0x19fc41689a31952 0xb4c197837a802f) (w 0x85e3f981df105a 0x211c4e987130001 0x20b416981df042e 0x60dd80930fe6)) (q (w 0x4b45ea801711b9 0x24c3f9800110ea 0x17a414640018376 0x26d41e98afe802f) (w 0x1bf4178821c8127 0x24c49b41bb8d62 0x27e1d1809e8127 0x1a4c348835f158d))))) (q (q (q (q (w 0x61e0c3873a842f 0x158a178c44b0a0d 0x1b4a2f4c43b087e 0x274c0d5460985b2) (w 0x21b40f3856e8da7 0xd443f546f3869a 0x1b4e36988c30de6 0x1b4e3698b8d0001)) (q (w 0x10ec21c85891239 0x1bce2cc8b8e8b13 0x28a384c1ab1185 0x1d4a051c377078e) (w 0x1c3e00a80130016 0xd142f9800f0d8d 0x1aa42fb872f0cfe 0x2007c56f03ce))) (q (q (w 0x1aac00041e783ce 0x1aae35680008adf 0x2284c5090001 0x78400041e583ca) (w 0x1a9e353800083c3 0x2229c4530001 0x115c00044c7898e 0x13b6276800088af)) (q (w 0x2275c4eb0001 0x13bc00044f189e2 0x143e287800089df 0x222ec45d0001) (w 0x1444000445f88be 0x118e23180008a23 0x2253c4a70001 0x128c00044a18942)))) (q (q (q (w 0x7b60f680008947 0x2262c4c50001 0x76c00044e989d2 0x7660ec800083b7) (w 0x20eac1d50001 0x7ac00041ef83de 0x1496292800083d7 0x228dc51b0001)) (q (w 0x1484000451f8a3e 0x147628e80008a43 0x132a000c5230001 0x13f427b44cb89fa) (w 0x13e627e84f889ef 0x11920f9c4fd03e5 0x13f4264446589fa 0x7d627e81f48993))) (q (q (w 0x12ba0f8c4fd03e1 0x13f435744af89fa 0x148e2d48ab089fb 0xdfa356c6a90e5d) (w 0xccc0e646af864e 0x18262d68608839b 0x1222034c09d00d1 0xca4365409d8cba)) (q (w 0x4fe199813e8913 0x9920c9c65b0325 0x63c0c642658b22 0x63e1b384e2831b) (w 0x282002c3670009 0x6f400f40a18cae 0x85e32d8216803f 0x1862117c65f045d))))))) (q (q (q (q (q (q (w 0x138e05685b9079a 0x164621e843b04d5 0x10e432fc5931239 0x1c3e546c78876) (w 0xbdc5a2832510da 0x1c4e22e861a8d97 0x161c29486510bd1 0x230c32781aa8bd3)) (q (w 0x10ec21c86f28e2b 0x1c6627687088de7 0x1c6e5c686a70e11 0x21b400389dd0f95) (w 0x230c28988570ade 0x1c6c32786530caa 0x23c369883f171a 0x100c1ff8097012a))) (q (q (w 0x117a38dc8af080a 0x2b461e83fb0a02 0x10f421c8539023a 0xfea29cc4a5078e) (w 0x13bc0568c3d08be 0x14e45c6872d894a 0xf9c02084d70562 0x22ca158c2a1078e)) (q (w 0x10ec158826b84d6 0x22ba158c8af087a 0x15ac43645398b22 0x144c12788af000e) (w 0x100c15887cb0a72 0x23c04b809507fe 0x6aa2c8c715080a 0xfe438741ab8caa)))) (q (q (q (w 0x125423a8477072a 0x6ac461846709da 0x8e442b8b8d0942 0xddc1e383e70a66) (w 0x25404785390a26 0x101420183ff012e 0x1f2c003886d0542 0x164440488af0562)) (q (w 0x12a436d81348563 0x215c0d588c300ea 0xcd454f855501b2 0x20fc32480410e36) (w 0x156206cc2b10da6 0x10e41ee83990062 0x20fc32480410876 0x36440485990da6))) (q (q (w 0x22ba06cc2b1113e 0x12841f942b18d8e 0x10f41dc8335878e 0x2e3422e824d115e) (w 0x144c1e384d28773 0x23c32786531186 0x100c1ff8097012a 0xf76126871b080a)) (q (w 0x128429285af0a35 0x19c451986c7113e 0x186c03a83cd1186 0x22bc215842d0c22) (w 0xfe606c88bb0e36 0x9aa215c4a10929 0x10f421d83fb078e 0x12841354467915e))))) (q (q (q (q (w 0xfe41da802b08ce 0x364457843d0876 0x934158889e84d7 0x22ec5c6826b07f3) (w 0xfe445d426b81b2 0x2b342a543f981b2 0x227c03a8593073e 0x187c32783dd1186)) (q (w 0x36445d871b115e 0xac445d43dd87f2 0xee444f42b181b2 0x9ae13583dd0562) (w 0x9ae1358b8d08b9 0x10e4135865f113d 0x36445d88af0876 0x5060a082fa81b3))) (q (q (w 0x19b424a86390d95 0x1284369883f115e 0x6840a0812684d7 0x50422e80008283) (w 0x20fc38d863908ee 0x9ac25084970da6 0x125433287088283 0x128406c86510282)) (q (w 0x6862f480d88283 0x6845be86490d95 0xffc04b8095011e 0x20fc45784050806) (w 0x7bc000426b8da6 0x76c00042b188be 0x1264387812708a6 0x1a7c321867b0cfa)))) (q (q (q (w 0x128438d81ab1186 0x181a093c26b10ae 0x7b40ab8383023a 0x2b208ec4a100d6) (w 0x190c24c81210be6 0x199434f86a1024e 0xcb408e81ab1186 0x9ac42b86d3107e)) (q (w 0x47638d84a10562 0x4862c7822b0ad1 0x364328843f0876 0x49c08e8808824f) (w 0x20fa08ec26b10ae 0x22bc00386d300ba 0xf94266851a82af 0x14dc5bd8559075a))) (q (q (w 0x9bc154817300ce 0x1c6c32485ab0ec2 0x1ac13581410942 0x1c3e588090662) (w 0x364369883f115e 0x47443681571186 0x215c0d08b7d0242 0x23c21f843b04d6)) (q (w 0x100c1ff8097012a 0x19e06c8651080a 0x215c0db868d1011 0x1c3e584a31526) (w 0x16245be803b087e 0x2544578067113e 0x23c04b83ff0806 0x364369883f080a)))))) (q (q (q (q (q (w 0x10ec6038288823b 0x1634369883f087e 0x364328858916fa 0xffc2018095115e) (w 0x23e202808f012e 0x1f2c42b84a31525 0x23c40486f3024e 0x227c01d811d10da)) (q (w 0x194438c80d900ce 0x10f4457835701b2 0x2e3406c86510876 0x1ef4003881c80cf) (w 0x2562ec8294811f 0x2e404bca0b0639 0x12c09c813d0202 0x8144f485a081b3))) (q (q (w 0x4760338595142e 0x4240c8822f0271 0x122454a412180ce 0x50611f8578824f) (w 0x26520abc0671229 0x19c41d419180ce 0x6ae0338af68343 0x1cfa135c0670d81)) (q (w 0x19c368428980ce 0x26603380988563 0x1b5a17dc06713fd 0x19c362431d80ce) (w 0xe0e0338a3886af 0x1afa1dcc0670e85 0x19c35943dd80ce 0xfe6033840687cb)))) (q (q (q (w 0x24aa1ffc0670e75 0x19c5ac440380ce 0x101e0338b2a880b 0x73a21cc06716ed) (w 0x19c52241cf80ce 0x10f60338bf28877 0xe7221fc06711f9 0x19c542439d80ce)) (q (w 0xd8e033836288a7 0x214a233c0670a55 0x19c204447580ce 0x122603388f88813) (w 0x2c3219fc067067d 0x19c11744a980ce 0x7e033801e845f 0x322054c0670151))) (q (q (w 0x19c38340c980ce 0x70603381c0899b 0x73a033c067030d 0x21fc52041878166) (w 0x293414444d390d2 0xe8c35d43a98752 0x7bc16e83808a27 0x7bc0ed84e285bb)) (q (w 0x29fc01544e38d56 0x138c19a852507f6 0x117412684a1078e 0x14ae26084f88057) (w 0xf1c24b82450e59 0x47e253811f07ce 0x916340868310d1 0x125e26384c509a5))))) (q (q (q (q (w 0x60c0c4816119f1 0x242e144d39346 0x2754434400989ca 0x14e64b285fa8a67) (w 0x9d44f780c50159 0x14e414a828d085a 0x1fc31a815f0a66 0x286c3cb82fd088e)) (q (w 0x10b64d189ab09a6 0x16920a0c2bb0281 0x13b434f44478cfe 0x16b438944d38cca) (w 0x175c2e788688a67 0x15660f383808a73 0x17541c082df1a3d 0x210a2bcc82905a6))) (q (q (w 0x210a2c4c57905fa 0x15e62c486490af2 0xba431880d7061d 0x233c33885df073a) (w 0x2d5c2a584b116fe 0xb4c30985c50a72 0x1e8413085dd1052 0x228c115858f0ca2)) (q (w 0x232c294824f05f2 0x11741fd45798af2 0x1f429c80948b13 0x9ec4348275015a) (w 0xd1426081a70686 0x9d427f40958cfe 0x17c40f7838089ff 0x1fbc24b842c8b23)))) (q (q (q (w 0x2f3c42d4497869e 0x125e24b88708b43 0x13e427f80ad0b22 0x25604a81a70982) (w 0x13e426581d302fd 0x132c28789088997 0x91434188990866 0x2b2219c095068a)) (q (w 0x24240f7c1db03de 0x132e04a834104ea 0xe141978c090f9d 0x1fbc26584f90346) (w 0xd143418433085a 0x10ce04a84d11132 0x216c1928c250f9d 0x21c43278a5106b2))) (q (q (w 0x132c18d85a08997 0x256c337867f119e 0x21c426881a9068a 0x12e421682488997) (w 0x185a124c87109f2 0x226412444ff8bb2 0x125c21980950996 0x42448840958866)) (q (w 0xf6a124c22b0b1e 0x1e5a04ac0950cfe 0x1a1c16d85c50bc2 0x18d41a787ef1346) (w 0x254467867105fa 0xdf438285f087b7 0x19aa1c2c321070a 0xb7c1c04433865e))))))))) (q (q (q (q (q (q (q (q (w 0xb4c33886870b8a 0xf6c4388095119e 0x177413083cc892f 0xd0c122845709fe) (w 0x132e16e80ad04ea 0xee420289a109fd 0x7c45d480af0196 0x196c3d088870996)) (q (w 0x32e1698381035a 0xe0406586ef12cd 0x10cc1c2885b0ce2 0xb4c24b8095119e) (w 0x232c40683db10e2 0x171437188cb0b8e 0x15e2065c3db10e2 0x186c06584e70b4e))) (q (q (w 0x141c4638449083e 0x20341c081ad1246 0xe1442d85c50dc6 0x21c41698095119e) (w 0x25ac05640cb87b6 0xe0406582dd03b6 0xf6c43882d30b8a 0x32c56c88ce8197)) (q (w 0xb3c4e54095812a 0xdc416782668197 0x181a16ec323047e 0xcb41be837f03b6) (w 0x181c56289668647 0xe16196837d06fe 0x20a2050c4d90141 0x13bc0004095812a)))) (q (q (q (w 0x12a428343db83b6 0x132e2758512892f 0x2de41be87050b71 0x108c30845138642) (w 0x79405644238aa6 0x16462c68bf08af3 0x1f640038a3b10f5 0x3bc24245a18df6)) (q (w 0x16862d088ce8b4b 0x10de1a284370881 0x18520d9c5cf0365 0x129c29243e187c2) (w 0x2bd22d7c45d03c2 0x2adc4e145c3842a 0xa3c03f827b0ee2 0xb4c4d189c7052a))) (q (q (w 0x12ec25c8c508b9f 0x12ee2e784311386 0x58c13a860f1385 0x4a40cf85f702ee) (w 0x6ca0cfc4bb177a 0x105c058877100fe 0x2c64d1819f081e 0x67e16880770529)) (q (w 0x152c0a283a50911 0x8145ab86870c4a 0x8341738ab48367 0x2e8225dc6b908ce) (w 0xa7c18545cf81ee 0x12ec101822304e6 0xfe414484890e1a 0x6ce10281b30b92))))) (q (q (q (q (w 0xc2c08182230e55 0xfda101cbd7160a 0x168a139c0c3017e 0x41413581910e66) (w 0x3c44ab429f8212 0x2c43fc40f18422 0x168e1a884bb9066 0x4e22f0c457076d)) (q (w 0x2f4a0c3c137030e 0x114c28142b98572 0x113622685008bd3 0x11322fdc0bb0a01) (w 0xc2c24682a30ac2 0x43431386790cee 0x239c4b4861d131e 0x121c32a89291a32))) (q (q (w 0x16cc2f2410d89b2 0x12362fd8502889b 0x24c43e1832d0f75 0x12342e488fa8ac3) (w 0x100a2fdc20515b2 0x5bc2d9844b0c1a 0x140c1198ad90a02 0x100a0b7c67109b2)) (q (w 0x114c225810917a2 0x140c24685010b66 0xd6426c865515b2 0x8ce086835f06c2) (w 0x319a107c20f0809 0x8ca225c4d90caa 0x136468884871a32 0x20a2119c44b0caa)))) (q (q (q (w 0x5bc633442d885a 0x136468884871a32 0xd7c1b086550466 0x107c56c416f821a) (w 0x1d1c280816f08a2 0x34441af848d0562 0x4341b084d90caa 0x18603087e2821b)) (q (w 0x31f20b7c48d0bd1 0x117430842338156 0x10431e809a8897 0x17a635589088a03) (w 0x183640581ed0fba 0x19c44f4835b067d 0x434306435b8b2a 0x1aac1bf87e28c1b))) (q (q (w 0x43419781ed06ce 0x232308c60d0fbe 0x23230fc12d1746 0xcc43ed865909ce) (w 0x1f8c1ac87dd0c3e 0x18343ef812d0c22 0x185c2ee82168c1b 0x1fd422e85c90b8e)) (q (w 0x12c0288a290fd2 0xe043ed81ad0276 0x171435582d30646 0x1f8c338877b0fca) (w 0x1c3ee8ad90212 0x18343dc810d0fde 0xf4c0598156842f 0x4e409b8027184e)))))) (q (q (q (q (q (w 0x273407a8a6912ae 0xb84084865508d2 0x4e635583d8804f 0xd841af80270fdd) (w 0x42410b87df110a 0x1562013c60d0f72 0x5f42dc41578d56 0x14920bec1e702ae)) (q (w 0x4340be421788ba 0xc8e197837e82fb 0x148428f845d0959 0xf2c11c80a287a7) (w 0x7ac0ec80ac8473 0x46c131814e83b3 0x50c19586070d32 0x50e0a1832b06f6))) (q (q (w 0xcac34c813f06f5 0x73415f8152827f 0x4fc11d863f0656 0xacc31f413f8286) (w 0xd7418b82c68287 0x9ba0a7c32b046e 0x4fc5cf415380be 0x21120e6c6fb108a)) (q (w 0x118c06641eb973e 0x73638081cc846f 0x98e03584a70b11 0x46e192811b1459) (w 0x98a137c3c902b5 0x11044ad42638b5a 0x1a62308068857f 0x35e06b810908e5)))) (q (q (q (w 0xc5e23484d90939 0xd0a1aec3990aad 0x166c22943d98156 0x19e45d48cbb091a) (w 0x3294414444189aa 0x191404744739032 0xc1c11c44ad9032 0x209c25688288473)) (q (w 0x12b63558532860f 0xdf41bf82a70bed 0x17dc1568436854f 0xdea1bcc34306f2) (w 0x244c15383790b72 0x16e2153c3070686 0xa9c53141db83b6 0x2d41be42a79032))) (q (q (w 0x1ef42c587dc816b 0xde631f85f703de 0x26dc0ef850b0f79 0x4040d68379055a) (w 0xa0a156c829060e 0x69405642838b82 0x11cc0c481830182 0xc6c156837b0552)) (q (w 0x18ec18c83071032 0xa0c4db82f5054e 0xa9c31d83190636 0x36c1a040c185ea) (w 0x18ec18c831b0506 0x30606082f5054e 0x6961bf81db06f9 0x1aa405a41db8d56))))) (q (q (q (q (w 0xa9e2cc8b4a8507 0xaa65b2828312bd 0x206419483ab0f79 0x20a406083070642) (w 0xc662dc8380855b 0x1ac43948b85035a 0x1214108820b0842 0x244c156834715aa)) (q (w 0xc9c3fd881f0f06 0x3d41a887dd0a7a 0xc8440c83290f7a 0x84618380c11052) (w 0x19bc34380f51705 0x1ef410886410c6a 0xc1c19088190652 0xd1a108c8290182))) (q (q (w 0xc9c3fd821112ee 0xc8440c83290f7a 0x84641480c1060e 0xde61a38ad5192d) (w 0x157413588ef0061 0x20cc1cc859b0d26 0x1aac3548af9090a 0x3d433985b50b66)) (q (w 0xde42e2821113a6 0x206419487bd055a 0xc1c19387fb0642 0x1e0c40f88290182) (w 0x8442c2855c8423 0x284424289010732 0x17141bc8b3b0512 0x1ef407a8b21055a)))) (q (q (q (w 0xc8419487fb1032 0xc1c41480c1064e 0x1fea060c81f0f06 0x16142d48031123e) (w 0x30440d86550aba 0x20bc2d985b50b8a 0x245c1e042118b8e 0xf8c00e8218855b)) (q (w 0xab41cf8375160e 0x11242b28563045a 0x1ccc309861b0bba 0x23c3fd82d90dfe) (w 0x30440d8655025a 0x28ec40c42ad8a52 0xab42d6882306ea 0x1fec16c86b50d52))) (q (q (w 0x11c2156c12d011e 0xb641ff82ad06e2 0xa24096808f0b8a 0x20cc3fd8b3b103e) (w 0xe8c58b84cc855b 0x1e0c00780110fba 0x1654096808f103e 0x20cc060881b0caa)) (q (w 0xab459d881f07fe 0x1334015868a8023 0x195440f8783090a 0x165429e80c11036) (w 0x4b404786ab1056 0xc1e2028438855b 0x195408e8af905ce 0x1e4a08ec5951742))))))) (q (q (q (q (q (q (w 0xab450f81090242 0xee432a83ff023a 0x4459d82890e66 0x1e0c40f80c11036) (w 0x255c0de83528023 0x12141d38549116a 0x206c1fc871f000e 0x207c1ff80110182)) (q (w 0x12b40e4411d9676 0xffc49f853d023a 0x171440f80110ff6 0x2cec096808f000e) (w 0x4764ec82108023 0x4608e8b210021 0xb9c17483d10905 0x1d427d41218c5e))) (q (q (w 0x87c111822d0ff6 0x1ae408880c11036 0x11b441586e71046 0xffc1cf83a70c5e) (w 0x121424089170512 0x207c3c18b211676 0x44060881b0caa 0x14f40e442119066)) (q (w 0x2c8440f8b3b07fe 0x87c23681108393 0x12b4304810d0902 0x1ef42e2893f0392) (w 0x1e0c14481210dce 0xffc29e808d103a 0x1954590881f1676 0x84400880c11036)))) (q (q (q (w 0x120423681b28023 0x2e84590881f0f06 0x30440d86550b2a 0x2cec1ff80110ff6) (w 0x2eda008c81f1642 0x163c48f412185d2 0x47400841c98caa 0x47615a825c8023)) (q (w 0x2a2a108c00f104d 0x1e0c1fa40118022 0xab6060881b103e 0x23e51d86fb011d) (w 0x18c407e82e70db9 0x9429f86850242 0x8ac1f7437988fa 0xbf4068830f043e))) (q (q (w 0x2d5c31486750912 0xe9434583790d0e 0xd3c40f8783004a 0x8142ca801105da) (w 0x20cc060881b0caa 0x1fec003853d011a 0x5140d943a7811e 0x2e5423f862b08da)) (q (w 0x207c3c18595074e 0x23c3fd8655103a 0x20ba1d3c0c11036 0xe9e1d383ab9452) (w 0x96a1e8c2e91295 0xd9200dc01b0046 0x24141878197054a 0xd9c2a48ad914a6))))) (q (q (q (q (w 0x1ae43918261074e 0x6c3c183ab041a 0x8ac2c783d1103e 0x1954008808f0ff6) (w 0xcfa1f7c0c11036 0x2f5c3ad43f597b2 0x171c15e87110772 0x26e4485826d176a)) (q (w 0xfd423e83a507de 0x6c1d5852904c2 0x1e0c115858f07a2 0x1fec0088655103e) (w 0xd9c060881b011e 0x3bc02a43ef874e 0xd6c5eb82ad0d92 0x9b415a84711066))) (q (q (w 0x1e0c1e8825904b6 0xe9c1b382ed103e 0x30440d8655150e 0x9404787fb0b2a) (w 0x9342e2839f0022 0x1561f7853d0d16 0x29a4419856b1055 0x18c418083050d26)) (q (w 0x1ce433a844d0786 0x1ae447b84890ed2 0xe9c32a881f0f06 0x206c113822307de) (w 0x89e04787fb0182 0xcbc0ef8bab1065 0x4843de87dd0ce2 0x15411380e501ce)))) (q (q (q (w 0x2a1c1d385c70a7e 0x1654060881b0caa 0x44012808f0ff6 0x14f4345839f074a) (w 0x23c3fd85950a9a 0x16540088a8708fe 0xfd202ac08f0ff6 0x1ef2113c62b08da)) (q (w 0x11fa180c0e5167e 0x207c3c1835b844e 0x8c04787fb0b2a 0xa221f7c01100aa) (w 0x18c21fcc6730cea 0x1ef407783f9055a 0xc0435c82f5065e 0xfbc23e83a50a86))) (q (q (w 0x1e0c02a8023041a 0xbb40088655103e 0x30440d808f0ff6 0x1561d583a706ce) (w 0x9f411583cd0565 0x15d43b280ad0ff6 0x16c4575808100f6 0x16e40ef80c11036)) (q (w 0x2a245ca407b843e 0x1ec24485cb08d6 0x58c0b0815f0222 0x4ac0c1818902fa) (w 0x1a1c4138a6503be 0x1f7407a87bd05c2 0x30440d865501f2 0xfe439586e50ec6)))))) (q (q (q (q (q (w 0x3a407d87830d72 0x207c00880551032 0x3e410887dc80f7 0x23e02a88190022) (w 0x55a03dc07b1066 0x17b20abc15f0b72 0x72c05780ad04fe 0x14d40ab859b0a0e)) (q (w 0x57c4178aeb0d02 0x27a42e2841f02c6 0x4ac3388ad90306 0x209c532883303be) (w 0x1bd403d841b011e 0x3ec40f87830d72 0x1f7407a87bd01d2 0x206432a801101f2))) (q (q (w 0x1ee060881b00aa 0x2040568cad15d5 0x5840af8765193e 0x4ac0c4818302c6) (w 0x1ef44138a6503be 0x4407c87dd01ea 0x1ec0fd80551032 0x1a1c2e483828023)) (q (w 0x11c1ef4055840a 0xf1417386b9073a 0x178c3998cd50616 0x135434982890546) (w 0x19540868afb06be 0x69c29540478b26 0x46008882880f7 0x672040c0070119)))) (q (q (q (w 0x236082819309ba 0x1c2c39580190b6d 0x25440cb82fb04d6 0x134a00cc2e1146a) (w 0xc1a047c67f0d4e 0x16b430940c18e56 0x69c27b40e9927e 0x2f6c0d540f98982)) (q (w 0xc3c136829e81f7 0x1cac5eb82a5041a 0x33541e087310406 0x1954115826115fe) (w 0xd8404641578b2a 0x317c12e408d836a 0xce40ed417d8562 0x20d40868844836b))) (q (q (w 0x231c086885a83f7 0x84637281108407 0x15e213ec45d0bc1 0xd74242427f83aa) (w 0xa9447742ad9516 0x11b423584888567 0x13545fa430188fe 0x11bc0838402860f)) (q (w 0x2761df809d0926 0x41e22e824d0669 0x23ea19ac2d70951 0x1e8a1aec48d1976) (w 0x1f7c03889a31952 0xa32038c34f14ca 0xb4c008439d8bb2 0xeae00387be874f))))) (q (q (q (q (w 0x2bcc1ad43ef9086 0x30621adc597073e 0x196c1b08405087e 0x10de558801087f3) (w 0x14c4112873516e5 0x44e089859d0dd2 0x15426a8cbb0bf5 0x123417d42258c9e)) (q (w 0x9407e42fb9976 0x2012c91713da 0x129c1f740fd83b2 0x2ee05d822087df) (w 0x88620584150991 0x231a226c9790159 0xe5a237c7d1000e 0x1c3ea43cb8796))) (q (q (w 0x2c009839288e7 0x70c31f447d802a 0x70e19789af06f6 0x13e0848c1b009d) (w 0x672249c6a90955 0xd845dc8193031a 0xb7c08a418d89ba 0x4ac34381850b8a)) (q (w 0x3f622e80fc830b 0x420c9c65107e1 0x29ac4f4419d8baa 0x19541bc43f1874a) (w 0x130612684d686f3 0x193c3ec80751445 0xb6c1e544dd8ca2 0x13cc27a80110012)))) (q (q (q (w 0x1f0c26e834f0f72 0x194c3e886410a8a 0x26328864f0fb2 0xf2e61581590fa9) (w 0x1f2226ec5710021 0x1d400484c10796 0x194c3e8864f0fb2 0xc6a004c7cf0ca2)) (q (w 0xc8415440b5816a 0x1efc32680090f86 0x2632787d913a6 0x138a154c5d30845) (w 0x1f0a1e5c45d049a 0x24840db442384a2 0x28a43ea44c18ce2 0x1aac1c044e384c2))) (q (q (w 0x6c1e88bea89e7 0x163c11583bf0902 0x61400844f58caa 0x1ee4634834d09ef) (w 0x18943df87cf06a2 0xaaa271c4e30392 0x61446544fb856a 0x98431288770fea)) (q (w 0x441a8834d0392 0x2e9414d8190830b 0x4be098812f0036 0x142e1558b4f17cd) (w 0x2f6c04a80ef0355 0xe040d681e70fea 0x142c14d82b50d56 0x1eb448881090ad2)))))))) (q (q (q (q (q (q (w 0x335444981c90a62 0x19542c788ed0456 0x6c4eb452b90ee 0x311c39986b90782) (w 0x714099817c8a6b 0xda414d852b0a6a 0x14c408481050a16 0x72447689110ad2)) (q (w 0x212444987ad19aa 0x8ac2c7865504c2 0x2be2099c4e3030a 0x1ce439583570036) (w 0x2645cd417d8e62 0x275c00d81ba830b 0xdb44eb41bb8172 0x9940dd812f030a))) (q (q (w 0x41401a822b0b1e 0x6c5cb412f8536 0x1ce43958357008a 0x41409783c10e62) (w 0x8ac01a850b0536 0x15a447685310b1e 0x335448886e10392 0x14f4115858f0caa)) (q (w 0x138c12484e30266 0x1bf405782b0820b 0x9d40af821d015a 0x1fd40088259169e) (w 0xd3c1b483450686 0xd5464d867f069a 0x24440cb803505fe 0x23b40e485310456)))) (q (q (q (w 0x232a097c2610b1e 0xd9408683c109ea 0xc7439c8725025a 0x15a4370810506ae) (w 0x24440cb80350caa 0x18b42c788ed0456 0x9840e485310c56 0x3c3fa4133825e)) (q (w 0x2122007c87706a2 0xd7c470800f167e 0x1a5c00b400f90ee 0x26cc3b9807f021e) (w 0xd4448087f51346 0x2bc1368b3f1092 0x414127800f0266 0x23b411589110202))) (q (q (w 0x98409788770b1e 0x134413a844c801f 0x2efc12985a318ce 0x404082865503be) (w 0xa3c2c7822b1222 0x5e00785d505a6 0x9d431f80050fdd 0x184169828f002e)) (q (w 0x3c2ea810506a2 0x108423f8842802f 0x1aa4426830707fe 0x9d431f83810d0e) (w 0x195437081051362 0x14bc315862504c2 0xb4c147858f0392 0x4be00780110baa))))) (q (q (q (q (w 0x156c1cc847f10e1 0x5c09788370c92 0x17540e4862b0a4e 0x472007c00f0022) (w 0x2dc28340178086 0xda412e411d8572 0x1ce428383c107aa 0x163c1b5811d06ae)) (q (w 0xd540cb80350456 0x8ac48886550ad2 0x4762c788ed001e 0x97435c8c3304d5) (w 0xdb4281412f969e 0x474085848b025e 0x65c298800f06aa 0x7242b488ed006a))) (q (q (w 0x163c32a89110dc2 0x163c476400f8456 0x84c00d80a8806b 0x42e04a88428153) (w 0x20f408ec3bf0ad1 0x16bc435412f908a 0x2422099c12b0fc6 0xd441a6813303da)) (q (w 0x8ac08e800f020a 0x4ce00886550b1e 0x169c1fd80170c35 0x4cc45184a708ba) (w 0x3c08280110baa 0x19542c7822b023a 0x122c3488a30802f 0x323c0e485690c4a)))) (q (q (q (w 0x163c32a86ab0d4e 0x232a0ddc00f0456 0x14a40dd80170266 0x169c30d40178392) (w 0x7b42f4413388ba 0x3c082834d10e6 0x5e01f80170022 0x414007832f03b5)) (q (w 0x28a413088d28377 0x212210ec017108a 0x92600b81bb04c2 0xfcc1cc89ed1085) (w 0x4bc49984a708ba 0x1954124853d0376 0x3c082822b0b1e 0x6ee10e8017007e))) (q (q (w 0xd41ac80711099 0x163c32a8837025e 0x6ec00b81050456 0x30f40a840179452) (w 0x9d40ec80fd09e2 0x19fc00881010686 0x129c64d86a71222 0xd413088a910ee)) (q (w 0x87408e81bb002e 0x8ac2c7865505fe 0xc6200bc00f020a 0xd3443d81ed0d56) (w 0x134427684ef0d22 0x19540e481b70c4a 0x41400780170946 0xd64047884c80e3)))))) (q (q (q (q (q (w 0x1c40078017006a 0x23e00786aa806b 0x5c25186550981 0x2bc208ec105001e) (w 0x433d867d084a 0x213427684d30a3e 0x1c400b84a3023a 0x23c082800f03da)) (q (w 0x28a40388035106e 0xd413088e0806b 0x5c25186550982 0x6da01ac105001e) (w 0xd427681050946 0xe0a00bc00f002e 0xd623581bf0dd6 0x15643dc81090fe1))) (q (q (w 0x1a8427684f10be2 0x9045d240718ade 0xe3c2b3408f8096 0x2e412e41058716) (w 0x2ce22980b30173 0x47635584ef0631 0x2002097c5a31461 0x420a8c84f039a)) (q (w 0x2a450941b7851a 0xb844e989bb0456 0xa8c15289508153 0x6fe13a80108377) (w 0x22d20c7c18f0021 0x3d45088a25003a 0x7264b18010803b 0x7363aa83bd0b05)))) (q (q (q (w 0x4210ec3f90611 0xb4400842418bb6 0x94e16780108493 0x42132c2cd0021) (w 0xa5400842758bae 0xa3e1478010851b 0x4203ec07d0021 0xa440084085810a)) (q (w 0xa4e14980108523 0x4214ac2cb0021 0x1fc008427784ee 0x9ee13d801080ff) (w 0x4214dc2c10021 0xb5400842a38586 0xa1614280108563 0x42145c28b0021))) (q (q (w 0x1e4008407780ee 0xae64b0801080f3 0x42160c9650021 0x176400842c393aa) (w 0x45608a80108597 0x42166cacf0021 0x208400842cf91e6 0xb4e5df801085a3)) (q (w 0x4216ac9090021 0x9e40084355930a 0xd5e4d1801084f3 0x421b2c60f0021) (w 0x2434008408b8116 0x5560aa801086d3 0x421b5c4e50021 0x1bc008436d8a46))))) (q (q (q (q (w 0x31e063801080df 0x421c5c5470021 0x167c00841298252 0xf5626d8010871f) (w 0x421fcc4e70021 0x14340084005800a 0xb7e16f801087f7 0x421d9c3b30021)) (q (w 0x1bdc00844218a0a 0x11363358010884b 0x42229c5d10021 0xb740084447888e) (w 0x10ce219801085bb 0x420cfc19f0021 0x14e400840cb8196 0x122e27f801088d7))) (q (q (w 0x42058c0b10021 0xe740084147828e 0x70e0e18010873b 0x21da008c0710021) (w 0xd2c3e3407188e6 0x232a1a5c0130016 0x17145ab407180e2 0x216c00387c088e7)) (q (w 0x39c24044c1909e 0x2ee408940e788da 0x16541cf833e8227 0xb762c382dc89a7) (w 0x21321a5c0150695 0x138e2d084db825e 0x13961a28c590af5 0x139e3e480071145)))) (q (q (q (w 0x2c8a22dc45b0991 0x6fc14744f584ea 0x23841d284cc89ff 0x41c1fe858f0b4e) (w 0x18841cc84a108ba 0x121446b88ad0086 0x245c4eb813d0902 0x205c44d87b501de)) (q (w 0x1336097884d0b42 0x2c600380b110f5 0x233c26685058ff2 0x4bc514884c899b) (w 0x55c11585c28a1b 0x12ec43d45238b2a 0x233c0038b090977 0x12ce26685030966))) (q (w 0x16541ad820d0669 0x2e140778352866b 0x141c56a8489066a 0x1c84467800704ae) (w 0x12cc1448383149a 0x168440b889b0f6a 0x95e097884d099a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9445732883617782431840),(1,163423802697231364241838096388),(2,106113610194997),(3,5704785945),(4,100615515463704),(5,128657491853445),(6,9445795941159391469737),(7,495452590369595433),(8,631421358242938823009944961047),(9,128657491853459),(10,128657491853475),(11,60480052191273),(12,144296506416699916336662265421263611674628),(13,468396903785209861),(14,3579051185407722258457),(15,2028481146727829771642927361236998),(16,240186059840861427951269478413),(18,83419091669712796024766482),(19,702631366697082908),(20,70125077059533476128407693),(21,77379665139018312492826720),(24,15638241382),(26,262468981064669255241939746839),(29,13423403111),(30,1144045712696524903),(31,14362927207),(32,15369789542),(35,11602029736067659326807038243826720089420366741510),(39,160630226608409319519566150775684569669638),(41,653663775507530689626870317060),(42,1837535724955189314),(43,9740205152083120300036),(45,8560081976655522963589),(46,99514325671960),(48,864744459064385564),(51,2211045117289995720523604235010054),(52,905316444572622988),(54,756688309946753156),(55,11745435788),(56,125357211713636),(58,17114718310),(59,9731940485),(60,10537279629),(61,139652943274081),(62,13758505101),(63,10537246853),(64,125352849088577),(65,4501537032622733172755),(66,13758603405),(67,100059853537308),(69,16376438886),(70,572010482681241625),(71,2109610787559476386281439214379025),(73,3800484182882397790244),(74,17181352020),(75,609122116668293296292033273864),(76,1823983139865886726),(77,9076870068534930620518),(78,1315888263552598450917190089326914755518136326),(79,17181958246),(80,55617339782617703767531593),(81,8560307181928007909478),(82,9076870068534930358374),(84,257522661737780766182893494296),(85,100067035119783),(86,11678236816),(88,1144000625471299609),(89,17281262133321416560663844531669762054),(90,9445840957362845180071),(92,3837107435809244585992),(93,468414498118836241),(96,1416257944351127874002426289137878434924511236),(99,1153047412648313001),(100,2048768509300564448245748093591558),(101,1153051260939215017),(105,3984965150914137309189),(107,119989208389033215431745559),(108,609122116668086096073014280209),(111,7416487432919978786868),(113,454892702174224403),(115,5704491027),(116,9445804952206466949184),(120,247727119315181573),(124,122609909063777),(125,1338775221149491351533018643898388),(126,77379443782593026330927200),(127,134152700993689),(130,531481937547124774),(131,968384433957421152),(133,17180557364),(134,69825498636343),(135,87421711753356),(136,688330328327437770552456183826),(137,1315885541293723928161204074642488987777908740),(138,792721501052207157),(139,468429892288544804),(140,118208037331091),(141,100617461948569),(142,1004420927356928096),(143,574473397164594660909236666464),(144,4501537032622934777875),(147,140750441865369),(148,106113677893786),(149,121501739647029),(151,17046683701),(153,9445795941158921568352),(154,130307497607301),(156,106114214789216),(159,106115154387097),(160,1071982617677865062),(161,71938207503009891828899993),(162,3837377684775725506565),(163,110513268007065),(166,1071984267951915110),(167,1044935730206630041),(168,7084238822330750910504),(169,8560118009301034016901),(170,110513066680473),(171,17115859182048210539405743432115732484),(172,125904282460184),(173,9076870065234516426854),(183,240188779739515140628271005702),(185,819750800901554279),(190,3646313413542624195870713176633063569656791046),(194,2361403943107344596998),(195,1947269792179342745701316231856134),(198,572022030372102175),(199,869287647553167413),(200,163424709612943488351884935172),(201,60480052568134),(202,534852968530387177594783252633),(206,1941733),(207,129755325276293),(208,18112881600836621668677578244063543300),(210,140750441873504),(213,1338775221149491351533018375421956),(216,905331287509794949),(217,160630559199374383529059530216852787609604),(218,7121262966551390388320),(219,11812552844),(221,61026586763311),(223,1433771),(224,20272836556408327138342669462131646470),(225,106115020226713),(228,15839133859),(230,70122383470058209267867673),(231,237703832053155936910962720774),(234,88521357631584),(236,95668317397088),(237,12953518176),(240,88521223381088),(242,88521223315552),(243,106113677893728),(244,9003042556543233237125),(245,117660630548566),(246,106113677860960),(247,106114550341728),(248,5940563246247708852321),(249,864779649611399265),(250,7084274890716363227233),(251,140200082071718),(252,140204243271899),(253,7896026217644439642164),(256,65300800039084272446061023127299735556),(257,963870384339034196),(258,876645),(259,122606016749714),(263,314456115116137903747263234054),(264,970580657284504473229456506898),(267,9445723876418057928800),(269,100067035111527),(270,21102833208305177705690436478886264836),(272,995384587889705057),(274,8275537591935824196998132763181062),(275,2109620688360445503514210801336324),(279,2089338273013363050635665013391369),(280,16779042975),(281,135801901220007),(282,8560081979954259320968),(283,6493974569610130817120),(284,968384432145981542),(286,8781442908838841098342),(287,100616656707686),(288,106115154313369),(289,1044943977483362406),(290,16845996116),(291,819750800968704162),(292,12953460881),(293,819752450236145767),(294,15638012006),(296,83571407069208),(297,1450153),(299,9371513501276717711385),(304,495452590638030889),(305,905332388095271008),(306,11879653521),(309,1783450743219552262),(310,468396903785332753),(311,74357719574409956944035942),(313,8560194582591139094669),(314,1941709),(315,1400995),(316,129207985635491),(317,1925291),(318,114912186630240),(319,95668317429856),(320,1148555360443547841),(321,1148524020200956055),(322,11879669901),(323,3726467505963193909283),(324,1783483732595408962),(325,15906250893),(326,15839133836),(327,15839133866),(328,129754184630412),(329,15839084684),(330,12953460905),(333,12953460911),(335,10779734354274032176319467837779868041422905065476),(336,128108474212454),(337,1450159),(339,328785315336847385),(340,77380255538428507475165389),(341,3800358068347996520473),(342,127558717448212),(344,1450129),(345,4353900032388126728239),(347,46734143332357),(348,127555698237576),(349,16577388646),(351,1112490275312550040),(352,2048175),(353,235),(354,1044941228704391337),(355,11879653534),(356,140750441873565),(357,1450142),(358,121509793628330),(359,14631403667),(360,981896881839104064),(361,129755325374609),(362,17181450400),(363,3837359639037846167569),(365,16778502291),(366,824258248953372773),(367,1062955626743996573),(369,14647012061241271173124),(370,140200686059696),(373,14757638481938244452370),(375,7950996749916597936591788721905699),(376,53331481927712),(380,1049464070926041191),(381,970583378696047932070993051654),(384,262468980806378809413255348228),(385,4686004453566807679023),(387,572022031244861531),(388,34088551759894),(392,7969930299079091871753),(394,990890884806713396),(395,4990047234985534171455083749498965),(396,140750441676958),(398,1805968741356404742),(401,1153027619626942617),(415,17282012679046653944604089284296753156),(419,46732801245209),(420,1062975419631083653),(421,1053962173263577153),(426,2048163),(427,1335453),(429,30528513220560976718536710),(430,172883715516359265245601150130835203276806),(433,19345137646807024857645062),(434,112711351648396),(436,110511455936657),(437,112710546333829),(438,15369535657),(439,14362771575),(440,15637749862),(442,454910296507981849),(443,16577650790),(444,148379895205151626618045507609904248168454),(449,1837526928123854914),(450,140750441849001),(451,89070240825411),(453,106114214764697),(455,8154384224616642207877),(456,108312768168068),(457,109412279795844),(458,116009349562500),(459,124805442584708),(461,55531042054180),(462,11409801356),(465,17114783846),(467,1581233),(468,262470492258837264976979705860),(469,810731501515186228),(471,15302434957),(473,137455396429968),(474,125358017413317),(475,112163609419908),(476,1769972933713297474),(477,3136275284443231682585),(480,179226167279687),(481,179227241021511),(482,179227241136199),(483,118210990497894),(484,14362935495),(485,905329638778912864),(486,16040452198),(488,531454995149791251),(489,77379443800614570726457440),(490,125907504537702),(491,1099008066819792998),(492,137451168661671),(493,77379222417164391754752096),(494,1806001730732261442),(496,71335183583371458252169318),(498,1751958535203815490),(499,1031442525658071142),(502,8117432171532124684341),(503,8006792250477536354356),(504,6778691661),(506,17282012711235815049118109347317071876),(508,15369412710),(509,1925222),(511,4021867644610805334082),(513,262470491963644309505084358662),(514,14462819345579271913478),(515,210463710579953930965620932612),(516,2150145890765781361194148189904902),(517,112710814679172),(520,46734747377693),(521,3984965149811403989012),(522,120407396073604),(524,9445881498006969516134),(528,11342733414),(529,105563317854232),(530,140200686035097),(531,1153052362061488304),(533,74357129229057803381424224),(534,120958427045972),(535,884827),(537,140750441848985),(539,15571132612),(540,2393487760056462351299445629517828),(541,38083524784854321131028486),(542,25087498400989216531152900),(543,163424709428498568361369796612),(544,314472436869243434437026447366),(545,53332622417941),(546,1062975419295539302),(547,17114046608),(549,9445804952208547586144),(550,140750441873561),(552,1513254010118275088),(553,15772459148),(554,109962437927015),(555,14027432032),(556,134701919838310),(557,995415378443247713),(558,14027399264),(559,114912455172192),(561,14026940512),(562,941364485729419361),(563,30529029805961730265759748),(565,15906586708),(567,117657945423937),(568,9408902454660233035878),(569,1067410293069783075),(570,210465826642909663278395498505),(572,1099008066820055142),(573,75566940623001157042356370),(574,128657491853511),(580,262470491963644302907209203716),(581,1153052362329948318),(582,6510329873),(584,869295344202227814),(585,140204511338598),(587,262472608100382519462348455952),(590,4990047234985534171455083548172370),(592,119311441666144),(593,119311441272928),(595,119310501748832),(596,32039854998554296940249104),(597,140754603163750),(598,8707768532430694457440),(599,119310434631777),(602,1270067323734286354),(603,51683154108442),(605,139646432968732),(606,140754603131115),(607,69218936178212807294337126),(608,105565331324982),(609,9445602260535011967128),(610,121510732996704),(611,121509793472608),(612,121510666272865),(613,9445881521097921052768),(614,1143983581027368985),(615,1099004218328064201),(617,2048733842747781322038237747789828),(619,8781695138458540515430),(621,17047126142),(622,140753461944465),(625,17047036030),(626,75566940487869525365293159),(627,109961363914817),(628,122610245099616),(629,140202699612256),(630,140202699579488),(631,122609976205408),(632,140202699120736),(633,106114684551264),(634,1067481769178365992),(635,7121150344669298163765),(636,1144036915529629793),(637,6530611312989726621721),(638,141304291393633),(639,15839133871),(640,8781713156156524380262),(642,1143983580289138713),(644,122610379333728),(645,1159778960949404999199102971141744199848837126),(646,17047527550),(647,122610378874976),(648,122609573568608),(649,140750441865397),(650,633895425966095133300089233584),(651,77380661366798127004450918),(652,34636696854548),(653,9445732885817342951520),(654,8191345279406278180960),(655,9445732885817342558304),(656,9445732885816805687392),(657,2089338279058619450611052665053190),(658,9445723876418527690848),(665,9445795925764081000544),(669,94019519832167),(686,129757943210180),(687,9224480023530461003879),(688,833265441161150488),(694,128106528039079),(695,141304358510688),(697,77378373718302819108585624),(699,140754603040870),(701,9224480022979698409575),(702,1031433178601300070),(703,100616656592998),(704,71939646556238516089069670),(712,4353927053985891147849),(717,572024230804987935),(720,139650124816510),(722,46733807820825),(732,12953460894),(734,1941739),(735,131403519107230),(737,3837377653436489867269),(743,3837377677625947037701),(754,1648378493627318318),(755,1648386740300103743),(759,70125667436400930001584260),(762,120407396147332),(763,106114550341789),(764,968375087236759696),(769,69826908110910),(782,69826371108926),(785,797228950245154852),(799,106114550341785),(802,12282405017),(803,140754603131118),(817,95668317429913),(820,9224241332749740654736),(842,463922444504834121),(848,140754603065566),(849,62870636635070971071570060),(851,17249067104),(853,17248559200),(854,140202632290479),(855,1153027619761234080),(859,423386199433338905),(860,14647012050793696116740),(862,14794586003383372529668),(865,106114751668377),(870,3350793),(871,3219725),(874,14757800630218742456338),(876,574462213383183537285148901512),(879,3219733),(883,3252503),(885,3350807),(886,3219739),(887,2056373),(888,3350811),(892,3318049),(893,12148088985),(897,2068969203979851894350259825983492),(907,3219773),(912,3350845),(915,89070240825351),(917,14499438098204019703812),(935,122601385664534),(936,3285357),(939,172883715516359266756832274683508545830942),(942,486444290798067748),(949,756693807639068712),(951,864784047455862836),(952,1144003375592931454),(953,1026909785281298532),(965,572022030372397118),(971,89070240825428),(977,810737003167514676),(995,729666712316706840),(998,756693258285949060),(1011,864780198695960640),(1014,1053962173263609884),(1029,12886179893),(1068,8633995047142119637016),(1070,14462634679850527547410),(1076,128657491853396),(1090,34088551882774),(1092,8412471988114417819676),(1093,3579051178260359749652),(1098,11602029752402043787644045980056605914803732529156),(1100,2089114),(1138,53332421566496),(1141,4353823461296977666073),(1144,486444290798067732),(1154,463904850171019305),(1155,468418894219214865),(1157,59380540940324),(1163,5839167508),(1169,69825498636320),(1176,833265447134036008),(1177,1049449226176331828),(1182,9076798002144061104275),(1183,11879653440),(1187,47834460618772),(1195,30240126828564),(1196,8412580045369423429668),(1197,2023578),(1199,140200082071702),(1203,16778535071),(1213,1148555360443678815),(1214,2089130),(1215,1859765),(1220,9076798002144061079635),(1228,1794207),(1237,1794205),(1238,140204243271902),(1245,64874877435911),(1247,486445941139087381),(1250,328785314464317460),(1257,974901),(1259,328785314934104084),(1261,3578997135614385790996),(1262,118209782390937),(1263,55531042054164),(1266,1026904284635504661),(1268,8188108877),(1269,486445391383535689),(1270,5839167556),(1275,3579051196402905620505),(1276,328789163828871193),(1277,1053962173263970376),(1278,59380608049219),(1280,1153051260939010159),(1281,53331682893849),(1286,6612357716075587688611270137028643),(1288,46732801245204),(1290,7416383839136856023180),(1291,8255086612),(1296,83015275585556),(1300,1876149),(1301,1925274),(1306,30240126844950),(1309,12953493673),(1315,118209782194323),(1324,2007194),(1332,531472590490353686),(1334,12282405033),(1339,463904850171043881),(1344,1107986675685253289),(1347,3837377677628765667349),(1349,7248453652),(1355,1810651),(1356,121510666272797),(1359,9003056068993060765828),(1365,62870636594534725597626501),(1372,9445804936813304217769),(1384,118209849516191),(1385,1108003718182658195),(1386,5704458259),(1387,125357748199465),(1388,1040492),(1391,83566440718357),(1395,135805525598404),(1399,1053962173263904832),(1400,1053962173263806516),(1401,3837377677625947004933),(1404,436871705521192977),(1407,463926291654434857),(1411,463926292661215268),(1413,1053962173263822902),(1415,1053962173935091798),(1418,1677885447),(1419,47834460299289),(1424,6107602964),(1425,1053962173263708200),(1431,427859558866821140),(1436,3837233542096906035205),(1437,59929088598036),(1439,12953493657),(1442,134153372098741),(1443,2147688455),(1447,468400752277372933),(1448,53331682893841),(1451,486445941138989091),(1453,100067638698036),(1455,51682885672982),(1456,184663529318678545),(1458,1107991623487627430),(1459,1148524020133961894),(1462,468400752277348360),(1464,3837377657284981891077),(1466,247607957051727731906119254020),(1475,100063477383175),(1476,696387),(1477,31433584114150981452881941),(1480,436879402505281544),(1482,6107603012),(1484,752698978318211617057430175752),(1486,463904850170945558),(1492,69825498669088),(1493,140200686059680),(1494,328785314866995220),(1496,486447590608248900),(1498,499956736397221924),(1500,6509813783),(1501,864791196161343640),(1505,572010484829167641),(1506,486445941139349572),(1510,572024230268117079),(1511,572024229194113079),(1515,14499438109751106387972),(1517,184665178854596613),(1519,125357748199527),(1520,38387305919409498479984711),(1521,486444290798067765),(1522,8707854107422362206348),(1525,160627567726412864958653021312499385942020),(1532,314472437127551913360682901542),(1533,531476438915391558),(1540,53332622417945),(1542,47834460495897),(1544,59380608049220),(1546,7121271971548869959767),(1548,973056536625205464232729034756),(1564,13423386765),(1566,905319193217540233),(1567,70730204146695338711990296),(1570,4353900032388126613551),(1574,53331682893845),(1577,1044936279962468497),(1581,1053967671761666148),(1593,999917328065290387),(1594,454910296507785241),(1595,1053962173263577112),(1606,3837359656632313913361),(1607,463901001746030614),(1610,1107991623487398038),(1616,16779010205),(1620,17114046611),(1626,436871705521209361),(1627,224854423273500),(1629,572024230804963375),(1635,125355600715860),(1637,121508920295477),(1639,1941631),(1641,118210453495961),(1642,531454995149824019),(1643,2023605),(1647,140204578537635),(1651,2576168112700570624422408457125954),(1654,810737003167514689),(1661,12080283713),(1672,64877494984711),(1686,21103746035596512866925192324785225734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c19acb4510c9 0x23842d9864907f2 0x21ec33982050d0e 0x13342d08817000e) (w 0x12ce467812f109a 0x143447085951821 0x205c283841f083a 0x4bc42684cd0b42)) (q (w 0x233a12bc4b304ae 0x10fc19a441f800e 0x226c2d0881704ba 0xcd40dc8504866b) (w 0x192415b80510b32 0x21342d0881715aa 0x62c15a88cf025e 0x95c20f887b0b72))) (q (q (w 0x235c25083da8317 0x117405887f9162e 0x1aac2dc818b115a 0x62e467841f10f6) (w 0x1aac456819d0265 0x62e0c5841f10f6 0x18ac1fc8c450309 0x3bc19a84810c42)) (q (w 0x95c3da81af0372 0xadc56a864910f6 0x168440b859900a2 0x2134467818b0a0a) (w 0x144a0c5c41f025e 0x55c01541b98d56 0x6e458b886511ae 0xd6c45680b10ff2)))) (q (q (q (w 0x226c3da88cf15e6 0x21ec35588e10b2a 0x62c2718817083e 0x6f425d40b189b6) (w 0x2c612b80b1038e 0x10a406185a708c9 0xe9c30b8613051a 0x17745dd819d0d52)) (q (w 0x93c09683f9001e 0xd4441b40c385fe 0x33ea0c5c06102af 0x2c4061818b000e) (w 0x71e01884708317 0x191a12bc2c90fd1 0x1441f1839915ce 0x11242d38a0304ae))) (q (q (w 0x163c2ee86170c26 0x1aa41d381c7001e 0x67406183390316 0xbfc12780b1025a) (w 0x93c09685728187 0x3064388418b85fe 0xcc02282bd053e 0x2ed412d826d04b2)) (q (w 0x163c1158655020a 0x2e740cd822e838f 0x2dd42858109091e 0x3354082804504aa) (w 0x18b42b382e70c5e 0x42465a419b8456 0xa740be81850782 0x159c0cd8b9104ba))))) (q (q (q (q (w 0x3354082862d05ce 0x134404741058456 0xe04350843b035a 0x24141878197054a) (w 0x17741158367020a 0xe457f87ac811f 0x62c176808e8073 0x3c1d380b10d52)) (q (w 0x23e32a80390b1e 0x186421380af08c9 0xbe45c8829d030a 0x93c1e780510556) (w 0x71a082c5dd0456 0x3c01c8105011e 0xe9c05886a906ce 0x2c00985ee8073))) (q (q (w 0x19f466f83e907d6 0x106428b8427097a 0x1d4354824d0926 0xe404f408f8746) (w 0xe606180b10d52 0xd8a04fc0850311 0x30e3c584d51976 0x4a2082c4910481)) (q (w 0xb7c2de827510b2 0x4a61d3800503be 0x5f631f86830581 0xf340a1856d0c29) (w 0x24f424f84a50076 0x3254043810d0fe2 0x4bc03d863b0852 0x25f41a1836504ea)))) (q (q (q (w 0x5ac06d82cf01ba 0x75c0df834102fa 0xe9c1b381ed0c7e 0x143f7407b86a2) (w 0x1ee03d80db86a2 0x3762ca89bf0825 0x36c0d6801d0fdd 0xd4403d87b9049e)) (q (w 0x4bc16081ee825f 0x16f413a87ed0d06 0x1f6a06dc35101b6 0x6743fa85c501ba) (w 0x225206dc0db06a2 0xee417d8067068e 0xa2417189d30b36 0x6411685e480cf))) (q (q (w 0x26439583630eda 0xc1c15282fb091a 0x166c033878b09aa 0xa640c2401993a6) (w 0x19e22782a713f2 0xd341a8807b0fc5 0x7da06ec7b90133 0x19fc1a183290a76)) (q (w 0x48c1038280825f 0x199c097857b09ca 0x2be2091c67f068a 0x1ec3dc801101ea) (w 0x17740dd81970876 0x1f8400b8c8f14ee 0xd9c3bd87f90246 0x140c0ed41238fb6)))))) (q (q (q (q (q (w 0x140d6807b0672 0x1f8400b8a770d1e 0x4be09187db05da 0x14ec3f68275051d) (w 0xb0c2bd831f0d06 0x19b460687f08287 0x6b409b81010286 0x3d409783a7000a)) (q (w 0x1fc40d68922800b 0x1ee4669824103da 0x16091812f000a 0xa540df80db051d) (w 0x740f740db800a 0x6b403d87b901b6 0x16002824f031e 0x13b40088b5f0fe1))) (q (q (w 0x1f8435685f309a2 0x76c1c0832103de 0x143ef8425074e 0xe43dc40118ade) (w 0xc8419787db0fc2 0x4400287df065a 0xe400840db8ff2 0x28ec3ef40118ff2)) (q (w 0x4600887db000a 0x1f844af828316cd 0x143ef801101b6 0x1b0c17240118ff2) (w 0x1ee406d87f91756 0xbd43ef40118022 0xe0a091c00501b7 0x1fd2097c3530e42)))) (q (q (q (w 0x1f9402a81439452 0x172c1cf852282d7 0x1d440b58401172a 0x19c41a9871d0e42) (w 0x5c2ef8ad9004e 0x1ee419687db0ef6 0x1f7c19087e1065e 0xd9c00280110246)) (q (w 0x19143ef40058fca 0xfd41bc8b208023 0x14a40a281210366 0x9e2c786850ca2) (w 0x1fd401380110fc1 0x1f6c3f2877b1452 0x1ee41a687df0df6 0x9e00287e3000e))) (q (q (w 0x1f8c00380110f71 0x9c3434011800a 0x285c1e884888247 0xe9409186750ce6) (w 0x14a42a580d316ae 0x9c32887e50ef6 0x1f6c0a1822b0b1e 0x1f843ef80db0662)) (q (w 0x1f8c00387b90022 0x143f1834d000a 0x461298532800b 0x17d4163805b0159) (w 0xd1c06e402782ce 0xab202dc24f1112 0xc404c87b901ea 0xb5202dc00500b6))))) (q (q (q (q (w 0xfe2069c6ab0796 0x115c24540db800a 0x19f43f684f104ea 0x1d425585770d42) (w 0xe8c0fc40dd8d4e 0x1404087f900ea 0x16c3ef87e301b6 0x1f603e828c8247)) (q (w 0x2b20a1c2750562 0xd141a181a7037e 0x48c3f68143135a 0xe8c03a83fb0cfe) (w 0x1f8c06d80810ff2 0x48e02d87df000a 0x23c3dc835b0fd1 0x143f2877b084a))) (q (q (w 0x1ee2047c3a7049e 0x1dec1ad82f5065e 0x32dc11241678fca 0x1fe4338864f0b36) (w 0xd9c3f2877b011e 0x16c3ef812302ce 0x19c406e87f8811f 0x7043dc40dd800a)) (q (w 0x76c1c0832f035a 0x16543f2877b01ba 0xf2c1c040dd8d56 0x1aac00280dd0fd2) (w 0x16c3ef808f074e 0x36c3fa408f8246 0x16e02d87df011e 0x23e1e681bf0479)))) (q (q (q (w 0xcb43ef818f03de 0x1f6c16c800503b6 0x6b408a40db80b6 0x2fc334401d803a) (w 0xae431a8459051a 0xb64002837105ee 0x16c3ed832d0b8a 0x1a1c00e80bf8fbe)) (q (w 0x1f6c16c836701b6 0x2fa06dc67100b6 0x1ee4338868700f6 0x1aa4323407b81b6) (w 0x1ec3fc83a300ea 0x1bec3dc4005800a 0x1f6c00287e3000e 0x2643ef405b80b6))) (q (q (w 0x1f8c00387b900b6 0xb1c03e4005800a 0x5a40b280ad059e 0x16e1a18345037e) (w 0x1fba03dc5c5051d 0x7bc1c04005800a 0x2fe0f782d480fb 0xd9c19989310ff9)) (q (w 0x2c605887d881b7 0xb2c05681bf036d 0xb6c3b8807f021e 0xda41ab82fd0c6a) (w 0x1c3ec834f000a 0xd3c00240dd919e 0x5960f380048247 0x37443d8b3f0161))))))) (q (q (q (q (q (q (w 0x11fc10a82268163 0x45e1cf80dd822e 0x23842ca80b1115a 0x1ed444d85a1102e) (w 0x2c626d8a29119e 0x88c4ab8b8b1469 0x78400241678416 0x5ae26580b082d3)) (q (w 0x1eec0bec0071019 0x1dac1c7809e8317 0x328465485f71646 0x9dc13d88990cfe) (w 0x121204fc97d037e 0x6f407781750042 0x302426882808043 0x1eec33f809f000a))) (q (q (w 0x27e66b818b1002 0x15a0bec17d1001 0x4ec07580b7008e 0x6f43bf8803026e) (w 0x574010880c808f 0x15e190817c8043 0xb4c17e86350765 0x19c400286870b8a)) (q (w 0x11c0818020816f 0x1542e486cd0de2 0x280c5d48ad9040a 0x200c05b81bd1812) (w 0xcec04688130ce2 0x2c451480570ffe 0x2002010c7bb013e 0x274c5ad404780c2)))) (q (q (q (w 0x27e0df839c80af 0x187205bcccb106d 0x32ec2f186250566 0x29da075cb8702de) (w 0x63400780eb0d1e 0x3ae2378872801f 0x98a09dc4e710d5 0x4c1a58b230726)) (q (w 0x204a0aec0150016 0x232a0b7c5870b1e 0x210a0c5c8770102 0x130a0c6c0ef01da) (w 0x120c7c1bf03de 0x2f320cbc3510716 0x2145f2419b8ce2 0x18d41ec80a2834f))) (q (q (w 0x43446982fd0c6e 0x26ac00240a390c2 0x69e1d681a68367 0x2bba0dbc4f70009) (w 0x67400281a70366 0xfec05b883706a2 0x6ee1a88046834f 0x26609681290131)) (q (w 0x4a625084e90001 0x12015c6ab0055 0xd440db41898312 0x2c20dbc3670ce2) (w 0x1a9c05841c189da 0x131c161834a838f 0x4b4091842d098a 0x1a9c058805d1086))))) (q (q (q (q (w 0x42c27e88430216 0x1761a683670d12 0x1e5c264815f06d5 0x19fc6548a97068a) (w 0xd3c0028357085a 0x210c02e80b10d4e 0x210a02ec34d0216 0x86c148412386a2)) (q (w 0x78602c802e83af 0xb2c0b1845b1555 0x1fc087817f015a 0x9442241e78cc6) (w 0x1efc00280cf0232 0x166c26c82fa804b 0x211405886df0ce2 0x1408c8ca9004a))) (q (q (w 0xc52012c7bf0f0e 0x43c04f866303ce 0xd5c01287a300fe 0xd3c1a680050f7e) (w 0x782012c05d000e 0x111c1ab87a300f2 0xd3c1cc8005148e 0xdbc00480b108fe)) (q (w 0x18844e9864f00ae 0x2602e8007004a 0x9619080b516c9 0x19b409284ef0931) (w 0x2d627580b0813f 0x12087c97b0161 0x174438411984fe 0x206040805c824b)))) (q (q (q (w 0x31a0f0c66d15a5 0xb6425640c784a6 0x53e2d4814e83cf 0xd208fc2a1023d) (w 0x129c07e4035871a 0x7de1c483a881fb 0x16420fcc3ed1015 0xd7c18142078cba)) (q (w 0x61e58a8186844b 0x13a113cb890601 0x166c17d404f8cc2 0x276688809c845b) (w 0x2c2117c67f0161 0x1994058423d8cce 0x95e33d80b084ab 0x2c212cc67d0161))) (q (q (w 0x1aa4058426d8746 0x1d603a80b084ff 0x2c2140c5eb0161 0x15bc05842838be6) (w 0xa7e27880b0853b 0x2c2150c6a10161 0x1a7c05842a58d3a 0xaae34d80b0854f)) (q (w 0xf2058c6a50161 0x1a2427c403d8d12 0xace34484fc855b 0x120b0c1610009) (w 0x57c002417782ee 0x5ee0bd800482bf 0x120bcc1790009 0x214002416382c6)))))) (q (q (q (q (q (w 0x77e0ef8004810b 0x120eec1dd0009 0x1fc00241e383c6 0x1e603c800480ff) (w 0x120e9c1d30009 0x131400241d183a2 0xae62638004856f 0x120f2c1e50009)) (q (w 0x60c00241d583aa 0x6060c080048307 0x7ca002c17f0009 0x5b40fa417f82da) (w 0x5b60b681f083e7 0x177403a8529040d 0x7d614182a483e3 0x2ae2103c5bd0915))) (q (q (w 0xadc29042bd858e 0x75405642c983ca 0x70434a8872859f 0x23ac43942d389a2) (w 0x82216cc3bd078e 0x117c06642098c82 0x1fc03780ad03ca 0xb1c1aa87e700c6)) (q (w 0x18d452c815f02c2 0x33603c80cc80c7 0x6444428519030d 0xb6e0b08a2a8323) (w 0xb7e07a84091421 0xab2171c1610fcd 0x2c20d4c49b0352 0x93422542ad845e)))) (q (q (q (w 0x14840ea82ca85cb 0x8241aa42f78c36 0x18fc19c420984ee 0xa9217dc37d0702) (w 0x1d413f830184da 0x11f404d4303845e 0x9b4320825904ae 0x8ce15d8232860f)) (q (w 0xc5622e824d07f9 0x49a18fc23d054d 0x95c62d43358d56 0xd2c577433b84b2) (w 0xd5e14182a0868f 0x2a2a1b1cad900e9 0x2541a787c301de 0x10c42e28347056e))) (q (q (w 0xd8a1b2c5bb0bfe 0x2a5c54c43638b8a 0x5c59143698862 0xd8c1b482b71616) (w 0xc942dd85dd0862 0xcc617a83650662 0xd8e2b080170f81 0x2b6403ec28300f9)) (q (w 0xcc430085ff0b8a 0x4c1cb815a8663 0x56e005847d002a 0x1aac287835703dd) (w 0xd9611e82a486af 0xda60e082550555 0x11ac1b5c351056d 0x17145e2836f8216))))) (q (q (q (q (w 0xde41cf836e86f3 0x95c4fd436f838e 0xdac41e425984b2 0x10c42dd833113f6) (w 0xbf441e437986de 0xadc15583510c66 0x9641bc89fb0972 0x16f41b781c70862)) (q (w 0x1d4183830084b3 0x10c412c858517be 0x16f462d4259838e 0xaae0e3843102d6) (w 0xaac34a84d10541 0x22a40e3836911a6 0x10c412c833b1196 0x316c1b588488557))) (q (q (w 0x96415585bb0662 0xa8212cc19d0862 0x142415042ab8382 0x54009839107e6) (w 0x17342d3813508fa 0x96422e81c70862 0xe9c2538346826b 0x11f422e861907e6)) (q (w 0x54009800b0722 0x3443a7800085fb 0x19d448b848902d2 0x81404a83a51532) (w 0x854578854b0d0e 0x129c4858213041a 0xe1c39385c5068e 0x10c40058013002a)))) (q (q (q (w 0xd5c1c0400b8a52 0x9342d68b230016 0x316c17e85850c16 0x96422e81c70862) (w 0xa82005c5bd026a 0x16f458740d1853e 0xa82005c4310016 0xaac0e3800b0972)) (q (w 0xd2c095400b838e 0x145457884a710d2 0x96422e81c70862 0xcc430085bb0bfa) (w 0x2c5c3df41358016 0x42a17ec12b108a 0xd5c09482fd06a2 0xadc198845d016e))) (q (q (w 0x96409a84b901fa 0xd3c0e3800b0506 0x172005c135056e 0x4a6128805d800e) (w 0x60a005cccf0015 0x10740fb413582c2 0x8ec15f8a8083ef 0x11dc0f483948477)) (q (w 0x1fc0c441e98c72 0x1d413f82a484b3 0x1dc218828c857f 0x26c1b483c880ef) (w 0xc0603a82a485fb 0xafa198c3c10325 0xcee1368075060e 0x4421abc59b06b9)))))))) (q (q (q (q (q (q (q (w 0x1cc439c8bd70dd6 0x18b42988bea86bb 0x6c1ae83c10ace 0x6e2c7822b07a2) (w 0xdae2de827515e1 0xd121b7c0790159 0xd741e0437982be 0xe0e11782c086bb)) (q (w 0xed21c3c22f06f1 0x1dcc02c802f00ee 0x140c48a1502c2 0xb2c056807903ba) (w 0xe0c1a78355070e 0xd9c0c58071045e 0x1660f180ac805f 0x2802012c23d0049))) (q (q (w 0xac1ed80170b72 0x2b2038c45d0942 0x7a0c5c34502be 0x88c2444389962e) (w 0xe3604281888717 0xa84152825501f1 0x59418c40f9845e 0x5c03a42a582be)) (q (w 0x144430b43198bba 0x13541ab438f8702 0x13a462d43938ce2 0x2c2de82750a36) (w 0x218422e84a100e2 0x1aac19688130642 0x232a038c02f10ee 0x1c445489d701de)))) (q (q (q (w 0x6b417a832d1026 0x1c6017887702ca 0x1c44698b171195 0xe9c355838102ca) (w 0x612038c02f10ee 0x83c21e4185844a 0x972107caf90902 0x2db2112c43f030a)) (q (w 0xb5c2838b75017a 0x12c08188cb01e6 0x1eb457c81c5196a 0xcb440982ed1126) (w 0xbd4190886100e2 0x872025c02f10ee 0x83c112843f0262 0x8c24288ca817b))) (q (q (w 0x6140228b3904be 0x204c01c808d0096 0x218432a8071065a 0xbc17a88770642) (w 0x2b5405e40458f5a 0xbb43d688cb0712 0x12c022808d0caa 0x204c03880391126)) (q (w 0xbd41908861065a 0x28a022c02f10ee 0x5bc4098ad70b0a 0xc84038832d008a) (w 0xe4017887705ea 0x2184038832d1026 0xbc43b82f50642 0x12e13f8432808b))))) (q (q (q (q (w 0x70c01783a710ed 0x1143ea802f10ee 0xe0414f85b8805f 0x92414d818a808b) (w 0xdea038c8770702 0x1ea051c295064e 0x16e40568a8b037e 0x77c0f181d313ca)) (q (w 0xbc424822f00e2 0x21dc13f88771196 0x1ee13b822080e3 0x57c1a082850009) (w 0x2f60ef837b0b72 0x1324166807700f5 0x624002816302c2 0x6dc424407b80f2))) (q (q (w 0x21dc4658071005e 0x4c61c180ac80e3 0xb320b7c1e303a6 0x57c26480ad037e) (w 0xd34038420f82c6 0x2122038c02f1092 0xbe038802f06a2 0x7ba038c29f01f9)) (q (w 0x1abc193823d1502 0x17140f340fd853a 0x934213833a843b 0x8bc0fa422184fe) (w 0x49409581f883eb 0x19d4097422582d2 0x30443438205074a 0x11b40a283f4825f)))) (q (q (q (w 0x165406e41458c56 0x21ac433878f073e 0xc64245425d9002 0x4427800b053e) (w 0x129c22e86450a4a 0x20dc09281c704ba 0x20040b4802f044a 0xe0c1b78188844b)) (q (w 0xe1c056425d870e 0x8bc1aa42858706 0xd343ae883c8537 0x149c067847a859b) (w 0xfc419f826d02d6 0xe7c4f583690a96 0x8543c3883d045e 0xc644fe82cd0426))) (q (q (w 0x192c0e3802f0b2a 0x20d45f18854819f 0xcee1178364859b 0xb364858075059a) (w 0x27ac1b2c0750675 0xb34109883d106a 0x33e0e3802f019e 0x149c1b4824704dd)) (q (w 0x9b4117835503ea 0x20f41cf80930a9e 0xc6417f81c7069a 0x1e1c113426f8b2a) (w 0x84c2a48215041a 0x17242e3826f044f 0x20d4583836484df 0x89c0e3834d107a)))))) (q (q (q (q (q (w 0x33c2e385c904de 0x13740ad40cf805e 0xfec142824702d6 0xe0c11783550676) (w 0x56e03a826d038e 0xbe423182b10c35 0x17140e3815b050a 0x118c158861882d7)) (q (w 0x71c0ad828505f2 0x27ac0ad42278632 0x5ac017822710aa 0x33e06782f5064a) (w 0xa0c61e80cd0159 0x2c14f82cb0916 0x129c22e85250002 0x8940b481c7019e))) (q (q (w 0xf9437e8218819b 0x2ec4011852d0192 0x164c47885510a96 0xfc45ca816b073e) (w 0x200c0178807073e 0x122a064c0cd0efe 0xae4005815d0502 0x4292829f016a)) (q (w 0x32425381c708ba 0x4941128169019a 0x122c13a8aee8193 0x33605a8283040e) (w 0x33e0ea81e50261 0x21ac22e80d10915 0xda443989ed073e 0x2c1a382570502)))) (q (q (q (w 0x4c60e382b70572 0x4c4067c0cf04b9 0x4c6064802f024a 0x139c22e80d1040d) (w 0xda423789ed073e 0xae41a582570502 0x49406781c7056e 0x326064802f0262)) (q (w 0x85a067c17d0f75 0xc6415040d1894e 0x277442741318382 0x4c606481570262) (w 0x652038c0a700e1 0x122c1418075007e 0x129c005845d00e2 0x27b41cc839f10d6))) (q (q (w 0x494017813110e6 0x76414182aa814f 0x4c60e084a30a3e 0x1c428d80cd03b1) (w 0x21ac253845d01a2 0x4c443989ed073e 0x71c092802f014e 0x12040808988814f)) (q (w 0x117400081ad026e 0x219c3c7835b10d6 0x21ac250891710e6 0x954433878f06b6) (w 0x71c48b88730382 0x1f0c064812501de 0x322000c02f014e 0x600080a7869e))))) (q (q (q (q (w 0x600080a71001 0x1482053c16903f1 0x2bbc05a82c9059e 0x3262de82750506) (w 0x16b422e80110c32 0x29c3e1837510d6 0x24fc0928837016e 0x34649882f4819b)) (q (w 0x4c61cf85931789 0x9540e086ef054d 0x4941cf89ed10e6 0x396072848282b7) (w 0x4430c800b0191 0x56c43585ad08ba 0x4017893f019a 0x3361a880c9838e))) (q (q (w 0x6841dc81fd0421 0x172431780f7150e 0x12145ca80e70b8e 0x54432a813108fe) (w 0x27b4433878f025a 0x1f0a07bc593073e 0x93c1cf80f70b4a 0x146c250887282a3)) (q (w 0x2bbc07780b5122e 0x2c2de82750f86 0x21ac22e801102aa 0x324000802f02a2) (w 0x71c0668837024a 0x32611782a68023 0xaf2066c1c104aa 0x1c622e807500e2)))) (q (q (q (w 0x2b403c845f0d45 0x5a41c38383058e 0x1e4032823682ab 0xd3c142825302d2) (w 0x139c2e2813080cb 0x79403c8069051a 0x4941a78253050a 0xbc000801100ca)) (q (w 0x460e380708003 0x594032c29d05a9 0xd443df40698002 0x403281ed00e3) (w 0xd443fe406580d2 0xa740f6832280d3 0x16f413a8c7682b7 0xe9c150838f016a))) (q (q (w 0x56c3dd829d0632 0x21a032c00100ca 0xa741b381a50652 0xcd441a415d8002) (w 0x40ad815d06a2 0x5760b2838082b7 0x943df83a706a2 0x56c3e08001053a)) (q (w 0x3b44ab406580ca 0x3ea076c15d0426 0xc641c78b8908e6 0x165414e810b01de) (w 0xa5c0d6815d01da 0xa7c2dc838103de 0x9d458540ed853a 0x3b4141848b040e))))))) (q (q (q (q (q (q (w 0x16e41c081ef0a22 0x3b614e829f016a 0x3b41508283017d 0x2fe0178001053a) (w 0x7ba022c29d0089 0x2fc11e804503ea 0x116000829d00ca 0x2fc022822f063d)) (q (w 0x1160328001053a 0xa0c245820709e9 0xa7c14e81ef0a22 0xe9c14e8381016a) (w 0x1f415040658002 0xa7402283a700ca 0x63c1a140458002 0xdf2032c22f053a))) (q (q (w 0xccc032407d852a 0xa7403e829d070a 0x1f60f8884480cb 0x3f402280650001) (w 0x1ea000c0450002 0xd72022c2850562 0x14a41158aff0242 0x2d61a7804480cb)) (q (w 0x2405fc1bb106d 0x17145ab848881db 0x93457786150962 0x1654433878f07f6) (w 0x1224472801a81f7 0x18bc17384810822 0x3f60738655120a 0x2b4230814301f5)))) (q (q (q (w 0x2c207dc02f0596 0x8bc13680fb0462 0x9c414340fb8706 0x1d9c1a186b917ae) (w 0x8ac07e85e70ed2 0xe7c43580fb002e 0x8bc07385cf040a 0x165418c83f101ba)) (q (w 0x219c0238801109e 0xbc09280010f1e 0x2d605a800081f7 0x191405f40fd81f6) (w 0x2d40a1c7c30002 0xd3c0ee40b581fa 0xa144b381f281fb 0x245dd80fd045e))) (q (q (w 0x3ee07d80b50002 0x2c20adc1dd0509 0x2b414180ff0c6a 0x134411e811b01fa) (w 0x30fa058c1ad0a06 0x5e40b08163086a 0x1e41cc82a70bfe 0x8bc15682c3068a)) (q (w 0x1ddc142829b01ba 0x112426880b102fe 0x16545c485070a06 0x8f40d681250012) (w 0x50c05a8001005e 0xd3c0ad40b181f6 0x2d405887bb1002 0x2c845b084a88163))))) (q (q (q (q (w 0x81407789f707e2 0x49405ac1bd0a0e 0x2c40008867008e 0x7dc60840fb805e) (w 0x3f62178507040a 0x3ec07fc0070249 0x2c6058817d0162 0x45207dc26d0601)) (q (w 0xd4449f883702b6 0x46e12780d1106e 0x4920a1c0790509 0xa3208dc7c30236) (w 0x4bc2e281438286 0x49449f801d10ce 0x25fc04d412f849e 0x1d4435865505b2))) (q (q (w 0x161c2c9884f04da 0x20dc097858505ba 0x93c092893f003a 0x6f4077888a825f) (w 0x93c092812f02b7 0x46c000802f0162 0x1bec004411b8162 0x2bc0d68496825f)) (q (w 0x8141a78285008a 0x1f141f88131085e 0x50a022c125025e 0x1142e28253069e) (w 0x46c0588001005e 0x2b2022c11b01fe 0x342057c1dd03a2 0x68c02c40b186ce)))) (q (q (q (w 0x8bc0fa8381054e 0x9fc22640d184fe 0x1660e9805881ff 0x21e1b38025010d) (w 0x46e03a83a70441 0x1eea097c1df06fd 0x4be097837d052a 0x4ba098c3a70229)) (q (w 0x9fc16a412f84fe 0x1140b5c1df0287 0x9fc0b784c282f3 0x58c13d8c7682fb) (w 0x5f20bfc3450686 0x1140bc87bb064e 0x36a097c045025e 0x4bc022807106a2))) (q (q (w 0x1c407f804482f3 0x2a2038c12f02f2 0x24e10985950126 0x9fc1d3838305f5) (w 0x11419480a9849e 0x1dc0c4407180e2 0x92403c81e30816 0xd14142817f02c2)) (q (w 0x1efc1a8822f0536 0xdf2038c04500e2 0x1c403bc27f074e 0x4b40be4071808a) (w 0x78c05682830676 0x1e613f814303a6 0x342097c2490509 0xd02068c12f047a)))))) (q (q (q (q (q (w 0x1e4022412f82ee 0x50e1a8807980e2 0x424081831d0da9 0x13609e8137009a) (w 0xa9c0b9802712b5 0xa0c268832715e2 0x30241be82750b7a 0x8bc1aa80cb0c32)) (q (w 0x16b408d85070892 0x1c403c81bd0286 0x11413f82950002 0xa8412a807c804f) (w 0x3024268822f054e 0x1c40178027107a 0x9fc00080790286 0x9e0a187fd008a))) (q (q (w 0x9fc01c831f1069 0x9c60484d1045e 0x4038814300f2 0x1bec4064027808a) (w 0x1c451d87ba80e3 0xdf42ee836280e3 0xe9c07d802501f2 0x8bc1a2836704fe)) (q (w 0x11401380010096 0x8619680208097 0x9c000812d00ee 0x11203bc04b008a) (w 0x12c00080770072 0x1e413f808680f3 0x2d203cc045004e 0x9fc012810b10a2)))) (q (q (q (w 0x12d2012c03905da 0x1bb4039817501aa 0x172422887490d9e 0x2be409b8bb901fa) (w 0x6f42818bdb13b6 0x1e2039c5951406 0x9c0258077004a 0x60178001008a)) (q (w 0xb840b380f10181 0x8ec02c40258c9e 0x213c4ee8872804f 0x12e157803c808b) (w 0x32a02cc1a90929 0x2b6428385c50892 0x13fc05740778002 0x1a1c1a885c500f3))) (q (q (w 0x1dbc0008671022a 0x10142ee860280fb 0x7141c983b901d2 0x1dc1f885c50b8e) (w 0x4327802f15b2 0x1dc536884e80ef 0xacc3c7886710d6 0x20449f807d0846)) (q (w 0x32dc02a40778002 0xe7c0a88b95010f 0x108c00e883700ee 0x2004433893f00fa) (w 0x4338802f0102 0x1f6199814680ef 0x2c604c80b11079 0x14c1898bf90789))))) (q (q (q (q (w 0x1b34398822d03fa 0xd402a83b90006 0x2e5409080230c5e 0x166c4f689df08fe) (w 0x17243c38839106a 0x1a1c17a85410b8e 0x2c42c9839f0736 0xccc09f809900fa)) (q (w 0x19c4327802f025a 0x2001c0770002 0x28ec3df4023836e 0x21e1c9808680a7) (w 0xfc4338864f0f0e 0x2e240008ad90b8e 0x14c0ad8a3b005e 0x20403b80030046))) (q (q (w 0x31d41a940538002 0x15451d87210f7e 0x14c1cf8b89172a 0xbc04080030046) (w 0xe03b80010ce2 0xbd2029c09900ed 0x1dc02987fd01b6 0x8417a40538006)) (q (w 0x14c3dd801d0ffa 0x20403b83a70006 0x65c09240038002 0x8403888428043) (w 0xc092880d025a 0x64c347830c8043 0xd5c1448be101ae 0x2b6410285c90726)))) (q (q (q (w 0xbc32785290c62 0x14e17080010ce2 0xb8a02ac5dd0661 0x1c60c4818300fe) (w 0x1de1d386ab02b9 0x55a058c3a709e5 0x283408340c1869e 0xee424483990e62)) (q (w 0x2c84242886b08ce 0x1724579835b15aa 0x245c56c88730b8e 0x219c327802f0b2a) (w 0x407780810f1e 0xf430a40cb824a 0x21cc22e85ad020e 0x21ac1d781bf04f6))) (q (q (w 0x544146828f162e 0xbc56c85c5127e 0x108c0658801024a 0xbba065c0010102) (w 0x245c59084890772 0x12dc26f801a81ab 0x193c35e848905d6 0x96c188856681af)) (q (w 0x5c431880d703fe 0x19c432780d5150e 0xcfc1cc84d30002 0xbc2ca85cf01ce) (w 0x7fc182870281af 0x96c53486310532 0x10c1de846904be 0x41c18a83f310e6))))))))) (q (q (q (q (q (q (q (q (w 0x129c22e80d7049a 0x21ac1cc853f0a92 0x219c07384d3067e 0x171c065812d0f1e) (w 0x193c2ca85cf0b92 0x4338802f0102 0xbb40008ad9024a 0x10e000808102ae)) (q (w 0x158407b814710d5 0x55c400812d005e 0x404081250086 0x32e05880438196) (w 0x20f206bc04303da 0xbc1a887bf18ea 0x2b6410e87fc81d3 0x35c00080e906a2))) (q (q (w 0x14a406a40f78086 0x1efc07380ef0796 0xd442e788390f0e 0x2b641e785c70b92) (w 0x10c32780e90196 0x3dc2ca800101ae 0x31d440340cb805e 0xbc35583850f76)) (q (w 0x3a606b80cb0086 0x185c015873100a9 0x11740f3880f0772 0x2c5c59083a70d56) (w 0x17142e385c91712 0x10c01780ef15b2 0xae07483cf0002 0x204015856103b5)))) (q (q (q (w 0xae02180cb0002 0x1d5c67381af165d 0x2c844ef846701aa 0x2c5458b8ad51712) (w 0x171c338864f01de 0x42e78ad90b92 0x156017802b0b2a 0x186c2ee82610499)) (q (w 0x134a06ac45d0c2e 0x1f0406a87c901ce 0x173c02a87c50eee 0x6e456c85c50b92) (w 0xac2ca83a70d56 0xbc00080d70196 0x1aac04a402b8086 0xac091802b0086))) (q (q (w 0x1c2021c0770057 0x72414781bf0232 0x15415b82d080ab 0x1714147828d010a) (w 0x2004338893f0d0e 0x4021802b0102 0x6fc097829080ab 0xac08c82a300ef)) (q (w 0x16f40d98346812b 0x10c015809504ea 0x514072833e812b 0x822065c59515e6) (w 0xd1a06ac1c90c46 0x1c415c82b70586 0xac2e2854901aa 0x16541f880cb012a))))) (q (q (q (q (w 0x10c433878f0846 0xbc00080550102 0x120a04ac00115b2 0x15240a2833f0106) (w 0x20e2ca82150a82 0x5ec43583990361 0x28ac58389590fce 0xadc57783fb05b6)) (q (w 0x20c06a80710572 0x5a43c788670b2a 0x19c4327805513d2 0x254015802f0b8a) (w 0x2b6402180010102 0x5843cb402b8002 0x1560c4818300fe 0xae01580430249))) (q (q (w 0x13545d4848d0395 0x1c7438f83dd0df2 0xd4c01580010102 0x2b642e485c70102) (w 0xbc338859b1712 0x10e01580010c9e 0x12941f986050b01 0x13441cc80df049a)) (q (w 0x45c1ab80dd107a 0x43388787108a 0x256015802f1712 0x313426a89070951) (w 0x32e01580010886 0xd44dd838b061d 0x2e2459084810c5e 0x25408b8064806b)))) (q (q (q (w 0x4b400086710f0e 0x43459f802f1712 0x26456c85c90b8e 0x193c01785950b9e) (w 0x20d2032c02b0002 0x2640218065167e 0x334c4224065825a 0x1941948c150386)) (q (w 0x401583a70132 0x77c098804280cb 0x256000812d0102 0x20c01ac0cb0069) (w 0x171c3c38835022e 0x166c5c48ad90b92 0x16542e783510ce2 0x4327802f01ce))) (q (q (w 0x25409384330056 0xaa032c12d00ca 0xd402240038006 0x39c2a4859b09b2) (w 0x173c08b80dd06ae 0x165456c85c70b92 0x219c3c781570c9e 0xbc0968065008e)) (q (w 0xac00086710102 0x8b2022c003049e 0x8c021406589aa 0xb7c08b80868047) (w 0x17242e386710102 0x193c5c4859515b2 0xc015802f0002 0x1c445ca83b88087)))))) (q (q (q (q (q (w 0x24412d8b990a92 0x10c01980370112 0x17242e380810046 0xc5c4859515b2) (w 0x1f02011c02f0002 0x166c2e485c7006a 0x45c07385cf0ce2 0x2e243bb80dd0a92)) (q (w 0xbc2ca864f15b2 0xce01580010006 0x7840b6819f0f8d 0xcc190837b15a2) (w 0x7241ab84d90fa2 0x17143bb87bf022e 0x2e2456c85c90b8e 0x16540118351074e))) (q (q (w 0x19c43278003005e 0x8c05a802b0002 0xc015802f1712 0x2d42114023808a) (w 0x114011804710ce 0x4040802b005e 0x442001c003049e 0x1b9c35c822305ce)) (q (w 0xce04282448047 0xc1078345000a 0x52002c02b00f6 0x60c02a808502c6) (w 0xe9c1fd80050312 0xde0ef80358006 0x1c7438b806507b9 0x2b6410283530b92)))) (q (q (q (w 0x19c4015864f005e 0xdc3e740438002 0x8401540378006 0x78c04780ac8043) (w 0xcbc05e404583a6 0x216c01080931086 0xdc001802f0f9e 0x840ef82408043)) (q (w 0xd52010c0030f9e 0xc02a81890066 0x16e403b80ac8067 0x9201bc1d303c6) (w 0x410980e305ae 0xc010802b0f42 0x1e84021802f0b2a 0xd2012c3670006))) (q (q (w 0x944068295008a 0x210a01ac00310b6 0x1401940459476 0x10bc4df804c800b) (w 0xdc05685c5052e 0xc0d681d303c6 0x14c3188005005e 0x234338864f05c2)) (q (w 0x203414a802b0002 0xd401785870a52 0x1e84010885b004a 0x9440680450006) (w 0x62002c00310b6 0x19c456c82050b92 0x6601780010056 0x4b419380270145))))) (q (q (q (q (w 0xa642e140258042 0x1724061840316e2 0x8142cd82d70032 0x9400240198d0e) (w 0x1e841b38042804b 0x38c00c40278006 0x203466380270426 0xc33887a1004a)) (q (w 0xbc00282ff06ce 0x8401580010c9e 0x66510831a800b 0x1600188870009) (w 0x1600280030249 0x32a010c2c1015d 0x384244820d00ce 0x141c5a38ba90b36))) (q (q (w 0xc0de807317b6 0x1432785950ce2 0x96017802b0002 0x2032013c04907bd) (w 0x171c2e480251476 0xc3e7884315b2 0xc0928001005e 0x961a880048003)) (q (w 0x2cfc42140018002 0x40128003024a 0x161a780048003 0x140008003110d) (w 0x2001c53d0003 0x28a4000400587f2 0xae19980fe804b 0x2017c5ab0001)))) (q (q (q (w 0x16a40004033875a 0x10e0ce8000806b 0x2022c5370001 0x155400040498aba) (w 0x14e2a98000809b 0x202ac3b10001 0xc49940658b4e 0x1ce21b800080cf)) (q (w 0x203bc00307fd 0x9e40004081899e 0x21e54f80008107 0x2044c1590001) (w 0x31c000408f86da 0x24e1a480008123 0x204ac3d50001 0xf9c00040318062))) (q (q (w 0x2be25f80008147 0x200fc003003d 0x10400040b588f2 0x2f61eb80008083) (w 0x2061c57d0001 0x140400040c788a6 0x35608f80008197 0x206bc1410001)) (q (w 0x53c00040dd8552 0x22e045800081c3 0x2071c1330001 0x3400040e5888a) (w 0x3a60d38000801b 0x2001c0030711 0x16c20a400183d2 0xa3461c802d0472))))))) (q (q (q (q (q (q (w 0xa3a02dc29501ca 0x28e05180ab074e 0x1efc41e89f70ff9 0xa32055c3511086) (w 0x1ce03980f79872 0x28c07cc031074e 0x80a02dc68300b6 0x16c051c1fb036e)) (q (w 0x9ec009405b8086 0x24c14780330722 0xd54057829501ca 0x392009c0b50c6a) (w 0x3e205ac29501ee 0x333c051805b0026 0x842114013804a 0x18d424280f500e2))) (q (q (w 0x171407280bd0732 0x19c41a886870842 0x2405b8837017e 0x4c0028021824a) (w 0x101c1af84388027 0x3c44ab8af90416 0xb8432780f5011a 0x236009830280b7)) (q (w 0x4540ee80c50db1 0xdc41a8828504ca 0x20dc09280130376 0x4e002808d0012) (w 0x10403a80310149 0x18d4045408d84da 0x21a051c0af06aa 0x2fea043c3550c6a)))) (q (q (q (w 0x1d404d83bd021e 0x2be4e9826d0082 0x1cc40798201009d 0x13841af83c3030e) (w 0x42435b81cd14d2 0x59409c404f88d2 0xf8413440bd8026 0x1ac22e826304a6)) (q (w 0x20dc00382510086 0x22a062c12506e2 0x1c2031c12900c6 0x2dc03181690842) (w 0x4c05e80c5069a 0x1efa045c11b00c7 0x49441b800702aa 0xf1c000842a817b))) (q (q (w 0x613680410382 0x49407a891703d5 0x31405787d0818b 0x405e822f06e2) (w 0x22c00881250536 0x604a801300c6 0x60461c828b01c9 0x4608a82c702be)) (q (w 0xbf2031c3ab106d 0x9b40208075038e 0x71c06e83068117 0x22c31a804100ea) (w 0xe9c021861a8117 0x34a04ac6ab08ba 0x4c0da40af8026 0xae457840bd8002))))) (q (q (q (q (w 0x134428e80c5856e 0x5a422e83fb179e 0x20d41f780630ce2 0x108a069c125106e) (w 0x28c439804f014e 0x219c3c780b70ce2 0x494069834d109e 0x4c1e7824d015e)) (q (w 0x9a027c00100ae 0x10404340278742 0x2c52c804c810f 0x128c08e851f054a) (w 0x1aac01881650082 0x26c119814c8017 0x13204dc0310082 0xa940ae8a590c02))) (q (q (w 0x1aac00583c90136 0x4c05e80410062 0xe52005c04f0002 0x26e321847706aa) (w 0xc401383bd0195 0x66442e40278086 0xc2c18482e917ae 0x21141bb80a5043e)) (q (w 0x28e3c388390082 0x28c24383c90195 0x2f3c34985dd004e 0x19c42cc80310086) (w 0x20f43fe800706b2 0x49402b8837106a 0x5a41dd8422800f 0x20040fc8027835a)))) (q (q (q (w 0x1c1a680b710d6 0x4c027800b024a 0x10c17240018002 0x22a003c075038e) (w 0x4ac434400b8062 0x2a027c2b70572 0x4c0008007800e 0x2b642e280b48003)) (q (w 0xd3c41b8013012a 0xce2005c00106e2 0x4c0ed80b103da 0x41a788370016) (w 0x2005c013000e 0x1ca000c00b06a2 0xc41d3800b8086 0x600280008027))) (q (q (w 0x26642fa819f0159 0xd542e282c1068a 0x8433886830d0e 0xcc13a804880af) (w 0x934161886900e7 0x12602a804880eb 0x1a442688c730f46 0x37c26b82430bba)) (q (w 0x1561268041108a 0x1a1c18b85c5036e 0x193c15d80410ce2 0x15c0108075049a) (w 0x4e01080130002 0xc9c1e48c530bf1 0x8fc1b880c3058a 0x21a4027838c80af)))))) (q (q (q (q (q (w 0x210c0d981650586 0xae41c6404f8252 0x6cc0b282c315e2 0x594094813080eb) (w 0x13e009804f00ea 0x1ba03ac12901d1 0x75408c85bf0052 0x8fc06b83710022)) (q (w 0x40415a80968023 0x14401389c5022a 0x44400833d0b32 0x108c07a807510d6) (w 0x13c0928837016e 0x4c09480010576 0x171458b80548023 0x193c42187bf15b2))) (q (q (w 0x4400083510ce2 0x275c0d680b08053 0x1efc41e87fd031a 0x4014805706a2) (w 0x440ab80110026 0x5bc09840118252 0x8bc15f401386ce 0xa600080110576)) (q (w 0x24023823f0119 0x1c01480110002 0x49403183510022 0x41400040118052) (w 0x134424e40298022 0x1174422851d08d2 0xaec02083ef01aa 0x4d43d140418062)))) (q (q (q (w 0x31412c8041010e 0x840b4803107f6 0x8609288370ce2 0x2dc0fc804702d1) (w 0x15fc0148021069a 0x20da010c0010022 0x3040104031869e 0x2400340218052)) (q (w 0x240234041906e 0x15fc0148007009f 0x601080010022 0x8400083510081) (w 0x1ea000c0050052 0xb041bc818b0b72 0x1e0178072800b 0x1432086350101))) (q (q (w 0xb0c4348275006e 0x19c02940118366 0xcc00286410c6a 0x6cc1b58af1006e) (w 0x6dc00940218586 0x4601280110042 0x252009cb3b00ed 0x46008802180ca)) (q (w 0x1efc421801f1069 0x121c1a888390f0e 0x3bc00c401f8022 0xc9c33687bf037a) (w 0x7c008812306a2 0x4dc56a81128033 0x6f42c7802997b6 0x210c3fe865101de))))) (q (q (q (q (w 0xd4400088390f7e 0xf3c00f82ff0032 0x6601284870022 0xd440c689171089) (w 0x1f4456f8916803f 0x64091801f0f7e 0x4a00cc0250022 0x5c2ef801b1642)) (q (w 0x20e43c388351086 0x194433883510d0e 0xf3c03480a90002 0x4403e8cd3090e) (w 0x4e00c8b3f025a 0xac00dc35103f5 0x1a400880190026 0x6c054401f8022))) (q (q (w 0x6e0088013003e 0x18fc28184d90705 0xd444228241035a 0x4c00c80110036) (w 0x157a008c019167e 0x440104013845e 0x7bc1b984fe8023 0xa3c10d82668033)) (q (w 0x2a00dc0010086 0x4414a800b806a 0x10c01b837a803f 0x34b2010c339074e) (w 0x5c5018c090bc6 0x1ff441a883d0f7e 0xd4400088390f0e 0x8600f80210022)))) (q (q (q (w 0x216c40682e1001d 0x441b384551086 0x84096801f0cae 0x132007c1230002) (w 0x177c04e402b808a 0xce0418014805f 0x441e80a11089 0x32342f1802e8083)) (q (w 0x231c1df819b09b2 0x14321863b00b2 0x21a420d8275006e 0x12bc3e781b30586) (w 0x115444386570076 0x210c00888a306a2 0x231a017c001003e 0xbc19480a119a6))) (q (q (w 0x400780111146 0x1643218004801f 0x4401d81b3006e 0x7c05580010cda) (w 0x2b642e28021095e 0x443df8bc3108a 0x6dc0074005801e 0xbc403b4005800a)) (q (w 0x19c42cd84410166 0x8a010c0010cae 0x195c0c2826b169e 0x400b85e30456) (w 0x8c2278b508047 0x178c2ef802101ce 0x20d408680170456 0x166c56c87871072)))))))) (q (q (q (q (q (w 0x1ff432b86710b1a 0x334c02040218002 0xd9c00f80210652 0x264008883d025a) (w 0x1ff2002c00f000a 0x5f2006c449001a 0x10c006400f800a 0x20d4501827f0072)) (q (w 0x1400783510f7e 0x3e00280d1001b 0x9fc60484d10191 0x3411e83510f7e) (w 0x1132006c00f000a 0x3e13f80a901b6 0x34007835102d5 0x4fc009400f800a))) (q (q (w 0x3c000823d0652 0xb52002c005001a 0xdf402186ab0032 0x9400286ab074e) (w 0x36129801c800b 0x219c1a8804f00b6 0x3e00281250f1e 0x4601a82530035)) (q (w 0x6440d584750171 0x3c40b385e306c2 0x5c115858f14ee 0xbcc0078011019e) (w 0x4a4433833706a2 0x18c07a84c105c2 0x1400081250846 0x4e00280be801f)))) (q (q (q (w 0xd4400980610019 0x6fc08c400d800a 0x10c1298115051e 0xac56987e68027) (w 0x19b402180650092 0x8a427d4017800a 0x2eb401381cf022a 0x1e3c1a880f513ae)) (q (w 0x45200cc0050002 0x18d416582c10232 0x128400b809b013e 0x6409d80650092) (w 0x3c021866d01b2 0x4c067858f067a 0x108c006835101ea 0x14092812900c6))) (q (q (w 0x9cc0c4400f8002 0x1241fb806d0f9a 0x5e021845d00ca 0x275c1df80bb0031) (w 0x251c1cc80170276 0x163c00780eb007e 0x2dc1a88013019e 0x4a403180f5001a)) (q (w 0x140008423024a 0x74009400d804a 0x93c1298025106e 0x3e00287c3024a) (w 0x38c17b829f0595 0x71c021806508ba 0x6b406683d28027 0x4c09d89d705a6))))) (q (q (q (q (w 0x71c41b80b701ea 0x3c4008047004a 0x400687c3024a 0x1694092400f800a) (w 0x3c3e1808f0732 0x2c5c0144013800a 0x163c0de89f70006 0xe000865101de)) (q (w 0x71c58b80cd01d5 0x4c40081250006 0x1f0c3c78867001a 0x222001c005001e) (w 0x17ba001c00300ba 0x7240a581490126 0x20dc0fc800b0022 0xd40218009016e))) (q (q (w 0x2e002800304a6 0x17c01681d704d1 0x8d2006c0030002 0x105c1db803d00d6) (w 0x3e0008003081a 0xedc148840f0095 0xca008c0011872 0x71c0078011000e)) (q (w 0xe4413e80910c2a 0x94c047800b001a 0x3b2003c043006a 0x5a4038400b800a) (w 0x2c05b883706a2 0x312006c003000a 0x5a403f8259018e 0xd3401887a3001f)))) (q (q (q (w 0xc003800b001a 0x92c147400d800a 0x402182770412 0xe42000c007001a) (w 0x23c19580e102a6 0x1e001803504a6 0xc0028351014d 0x2c05b8837001b)) (q (w 0x460028001000e 0xc4007401399da 0x4c0028003069a 0x4400080070016) (w 0xa4c04280148003 0x9dc1aa86830d02 0x10c002834d0062 0x1e2000c0110002))) (q (q (w 0xd440fc804304a6 0x140018837016e 0x1c005800c800f 0x1e00280b7106e) (w 0xb6c0b480c50305 0xc1a6803102c2 0x40038009000a 0x4a)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h22 h28 h30 h44 h46 h56 h58 h60 h62 h64 h74 h82 h89 h93 h95 h106 h120 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z827 1),(R u37 Z1875 37),(R u120 Z2889 120)⟩,⟨⟨Z291,Z4082,Z291,Z291⟩,(R u93 Z1067 93),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z493,Z1352,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3495⟩,⟨(R Z700 u74 74),(R (R Z1656 u94 94) u95 95),Z2645,Z3900⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4004 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,Z918,(R u37 Z1911 37),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z322 71),Z4104,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1146 7),Z2254,(R Z3261 u95 95)⟩,⟨Z532,Z1421,Z2485,Z3604⟩,⟨(R u71 Z736 71),Z1727,(R u120 Z2679 120),(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4024,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z954,(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z363 71),Z4123,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1210,(R u101 Z2317 101),Z3325⟩,⟨Z578,(R (R (R u93 (R Z1494 u89 89) 93) u94 94) u95 95),Z2548,Z3666⟩,⟨Z774,Z1787,(R u101 Z2746 101),Z3943⟩⟩,⟨⟨⟨Z182,Z4044,Z182,Z182⟩,Z1001,(R u120 Z2056 120),(R u57 Z3015 57)⟩,⟨⟨Z441,Z4157,Z441,Z441⟩,(R u57 Z1239 57),Z2401,Z3415⟩,⟨(R u93 Z631 93),Z1572,Z2613,Z3811⟩,⟨Z797,(R (R Z1843 u44 44) u164 164),Z2821,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3988,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z859 u82 82) u89 89),(R u101 Z1889 101),(R u120 Z2896 120)⟩,⟨⟨(R u7 Z303 7),(R Z4086 u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1112,Z2185,Z3211⟩,⟨Z503,(R (R Z1362 u28 28) u155 155),Z2462,Z3505⟩,⟨(R (R Z704 u74 74) u94 94),(R u37 (R u1 Z1666 1) 37),Z2650,Z3904⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4008 u22 22) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,Z924,(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z331 71),Z4108,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1161 71),(R (R Z2270 u106 106) u124 124),(R u120 Z3299 120)⟩,⟨Z541,Z1426,(R u57 Z2490 57),Z3632⟩,⟨(R u71 Z749 71),Z1734,(R u120 Z2686 120),Z3925⟩⟩,⟨⟨⟨Z157,Z4028,Z157,Z157⟩,Z966,Z2011,(R u121 Z2981 121)⟩,⟨⟨(R u71 Z368 71),(R Z4133 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1217 120),(R (R Z2376 u106 106) u126 126),Z3352⟩,⟨Z589,(R (R u93 (R Z1498 u89 89) 93) u94 94),Z2560,Z3690⟩,⟨Z778,Z1813,(R u62 Z2770 62),Z3948⟩⟩,⟨⟨⟨Z186,Z4066,Z186,Z186⟩,(R Z1019 u82 82),(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨Z450,(R u57 Z1251 57),Z2409,Z3427⟩,⟨(R u93 Z644 93),(R u30 Z1608 30),(R Z2619 u179 179),Z3821⟩,⟨Z801,Z1849,(R u120 Z2833 120),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z878,(R u101 Z1895 101),(R u120 Z2906 120)⟩,⟨⟨(R u7 Z312 7),Z4090,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1126 u94 94),(R (R Z2194 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨Z515,(R (R Z1366 u28 28) u155 155),Z2470,Z3546⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1692 65) 101),Z2657,Z3910⟩⟩,⟨⟨⟨Z88,(R Z4012 u22 22),Z88,Z88⟩,Z942,(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u7 Z338 7),(R Z4115 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1174 71),Z2276,Z3317⟩,⟨Z548,Z1434,(R u57 Z2503 57),Z3644⟩,⟨Z762,Z1754,Z2700,Z3929⟩⟩,⟨⟨⟨Z161,Z4036,Z161,Z161⟩,Z973,(R Z2034 u56 56),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u1 Z389 1),Z4140,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,Z2382,Z3382⟩,⟨(R Z594 u74 74),(R u62 (R u30 Z1519 30) 62),(R (R Z2567 u58 58) u178 178),Z3701⟩,⟨Z785,Z1819,Z2786,Z3952⟩⟩,⟨⟨⟨Z190,(R Z4070 u106 106),Z190,Z190⟩,Z1023,(R u57 Z2080 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z454,(R u30 Z1305 30),Z2418,Z3449⟩,⟨(R u30 Z658 30),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2633,Z3854⟩,⟨Z806,Z1854,(R u120 Z2839 120),Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3999 u22 22),Z35,Z35⟩,(R Z885 u22 22),(R u101 (R Z1904 u69 69) 101),(R u120 Z2910 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4094,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),Z2219,(R (R Z3236 u64 64) u191 191)⟩,⟨Z523,(R (R Z1389 u89 89) u95 95),Z2480,Z3599⟩,⟨(R u7 Z723 7),Z1712,(R u60 Z2667 60),Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4020,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z947,(R u37 (R u7 Z1962 7) 37),(R u121 Z2933 121)⟩,⟨⟨(R u7 Z342 7),Z4119,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1199,(R u101 Z2304 101),Z3321⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1444 u124 124),(R u121 Z2525 121),Z3651⟩,⟨Z769,(R Z1762 u106 106),(R u37 Z2712 37),Z3939⟩⟩,⟨⟨⟨Z178,Z4040,Z178,Z178⟩,(R (R Z992 u28 28) u148 148),Z2052,(R u57 Z3011 57)⟩,⟨⟨(R Z410 u137 137),Z4147,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u120 Z1226 120),Z2388,Z3388⟩,⟨(R Z598 u74 74),Z1560,(R Z2591 u82 82),Z3754⟩,⟨Z791,Z1831,Z2798,Z3959⟩⟩,⟨⟨⟨Z287,Z4074,Z287,Z287⟩,Z1056,(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨Z459,(R (R (R Z1337 u74 74) u89 89) u94 94),Z2432,Z3473⟩,⟨Z682,Z1652,Z2641,Z3896⟩,⟨Z810,Z1868,Z2850,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3985,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z828 1),(R u37 Z1879 37),(R u120 Z2892 120)⟩,⟨⟨Z292,Z4083,Z292,Z292⟩,(R Z1072 u69 69),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z496,Z1353,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3500⟩,⟨(R (R Z701 u74 74) u94 94),(R Z1657 u95 95),Z2646,(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4005 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,Z919,(R u101 Z1932 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z327 71),(R Z4105 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),Z2256,(R Z3262 u95 95)⟩,⟨Z535,Z1422,Z2486,Z3609⟩,⟨(R u71 Z740 71),Z1728,(R u120 Z2680 120),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4025 u106 106),Z141,Z141⟩,Z958,(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z364 71),Z4130,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1212 120),Z2325,Z3327⟩,⟨Z579,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95),Z2551,Z3668⟩,⟨Z775,Z1788,Z2748,Z3945⟩⟩,⟨⟨⟨Z183,Z4045,Z183,Z183⟩,Z1002,(R u120 Z2057 120),(R u121 Z3036 121)⟩,⟨⟨Z443,Z4161,Z443,Z443⟩,(R u57 Z1244 57),Z2404,Z3417⟩,⟨(R u93 Z635 93),(R Z1574 u29 29),(R Z2615 u179 179),Z3813⟩,⟨Z798,(R (R Z1844 u44 44) u164 164),Z2824,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,Z866,(R u101 Z1890 101),(R u120 Z2898 120)⟩,⟨⟨(R u7 Z304 7),Z4087,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1118,Z2188,Z3226⟩,⟨Z509,(R (R Z1363 u28 28) u155 155),Z2463,Z3519⟩,⟨Z705,(R u37 (R u1 Z1672 1) 37),Z2651,Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4009 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z332 71),Z4109,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1165 71),(R (R Z2272 u106 106) u124 124),Z3300⟩,⟨Z543,Z1428,(R u57 Z2493 57),Z3633⟩,⟨(R Z754 u95 95),Z1735,Z2689,Z3926⟩⟩,⟨⟨⟨Z158,Z4029,Z158,Z158⟩,Z968,Z2022,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R u71 Z369 71),(R Z4134 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1219,(R (R Z2378 u106 106) u126 126),Z3353⟩,⟨Z591,(R (R u93 (R Z1499 u89 89) 93) u95 95),(R (R Z2562 u58 58) u178 178),Z3691⟩,⟨Z779,Z1814,(R (R Z2776 u22 22) u56 56),Z3949⟩⟩,⟨⟨⟨Z187,Z4067,Z187,Z187⟩,(R Z1020 u82 82),(R u57 Z2070 57),(R u121 Z3040 121)⟩,⟨Z451,(R Z1256 u29 29),Z2411,Z3430⟩,⟨(R Z647 u69 69),(R u30 Z1609 30),(R Z2620 u179 179),Z3823⟩,⟨Z802,Z1851,(R u120 Z2834 120),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3993,(R u65 Z32 65),(R u65 Z32 65)⟩,Z879,(R u101 Z1896 101),(R u120 Z2907 120)⟩,⟨⟨(R u7 Z314 7),Z4091,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1127 u82 82) u94 94),(R (R Z2195 u44 44) u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨Z519,(R Z1367 u155 155),Z2473,Z3548⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),(R u60 Z2661 60),Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4016 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z943,(R u101 Z1940 101),(R u121 Z2930 121)⟩,⟨⟨(R u7 Z339 7),Z4116,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1177 u95 95),(R u37 Z2287 37),Z3318⟩,⟨Z551,Z1437,(R u121 Z2516 121),Z3645⟩,⟨Z764,Z1757,(R u37 Z2703 37),Z3930⟩⟩,⟨⟨⟨Z162,Z4037,Z162,Z162⟩,Z976,Z2048,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u1 Z395 1),Z4141,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 Z1223 120),Z2383,Z3384⟩,⟨(R Z595 u74 74),(R u30 (R (R Z1521 u22 22) u29 29) 30),Z2588,Z3703⟩,⟨Z787,Z1822,(R u120 Z2791 120),Z3953⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4071,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2086,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z455,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2420,Z3469⟩,⟨(R u30 Z664 30),Z1649,Z2637,Z3866⟩,⟨Z807,Z1865,(R u120 Z2841 120),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4000 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z887 u22 22),Z1905,(R u120 Z2911 120)⟩,⟨⟨(R u71 Z319 71),Z4101,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1137 7),Z2220,Z3258⟩,⟨Z525,(R (R Z1390 u89 89) u95 95),Z2482,Z3601⟩,⟨(R u7 Z725 7),Z1723,(R u120 Z2674 120),Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4021,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z948,(R u37 (R u7 Z1971 7) 37),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z343 7),Z4120,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1205 u22 22) u56 56),(R u101 Z2307 101),Z3322⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1445 u124 124),(R u121 Z2529 121),Z3661⟩,⟨Z770,(R Z1763 u106 106),(R u101 Z2729 101),Z3940⟩⟩,⟨⟨⟨Z179,(R Z4041 u106 106),Z179,Z179⟩,(R (R Z994 u28 28) u148 148),(R u120 Z2053 120),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z424 65),Z4148,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1227 120),Z2389,Z3390⟩,⟨Z599,Z1562,(R Z2592 u82 82),Z3756⟩,⟨Z794,Z1837,(R Z2804 u126 126),Z3960⟩⟩,⟨⟨⟨Z288,Z4078,Z288,Z288⟩,(R u93 Z1058 93),(R Z2112 u106 106),(R u121 Z3142 121)⟩,⟨Z460,(R (R (R Z1338 u74 74) u82 82) u89 89),Z2434,Z3475⟩,⟨Z687,(R (R Z1653 u94 94) u95 95),Z2642,Z3897⟩,⟨Z811,Z1869,Z2858,(R Z3980 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3986,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z833 u145 145),(R u37 Z1880 37),(R u120 Z2893 120)⟩,⟨⟨Z293,Z4084,Z293,Z293⟩,Z1105,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u62 (R u30 Z3167 30) 62)⟩,⟨Z499,Z1355,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3501⟩,⟨(R Z702 u94 94),(R Z1658 u94 94),Z2647,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4006 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z328 71),Z4106,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1149 7),Z2258,(R Z3263 u95 95)⟩,⟨Z538,Z1423,Z2487,Z3610⟩,⟨(R u71 Z742 71),Z1729,Z2683,Z3923⟩⟩,⟨⟨⟨Z155,Z4026,Z155,Z155⟩,Z961,(R u101 (R u71 Z1999 71) 101),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z365 71),Z4131,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1213,Z2359,Z3328⟩,⟨Z580,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95),Z2553,Z3670⟩,⟨Z776,Z1791,Z2753,Z3946⟩⟩,⟨⟨⟨Z184,Z4049,Z184,Z184⟩,(R Z1017 u82 82),Z2059,(R u121 Z3037 121)⟩,⟨Z444,(R u57 Z1245 57),Z2406,Z3424⟩,⟨(R u93 Z637 93),(R Z1577 u29 29),(R Z2616 u179 179),Z3814⟩,⟨Z799,Z1845,(R Z2829 u56 56),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3990 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z868,(R u101 Z1891 101),(R u120 Z2903 120)⟩,⟨⟨(R u7 Z305 7),Z4088,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1123 u82 82) u94 94),(R (R Z2191 u44 44) u171 171),Z3227⟩,⟨Z512,(R (R Z1364 u28 28) u155 155),Z2464,Z3524⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1677 1) 37),(R u60 Z2655 60),Z3906⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4010 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4113,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R (R Z2273 u106 106) u124 124),(R u120 Z3310 120)⟩,⟨Z546,Z1431,(R u57 Z2497 57),Z3635⟩,⟨Z758,Z1750,(R u120 Z2692 120),Z3927⟩⟩,⟨⟨⟨Z159,Z4033,Z159,Z159⟩,Z969,Z2026,Z2999⟩,⟨⟨Z386,(R Z4135 u106 106),Z386,Z386⟩,Z1220,(R (R Z2380 u106 106) u126 126),Z3359⟩,⟨Z592,(R u62 (R u30 Z1513 30) 62),(R (R Z2563 u58 58) u178 178),Z3694⟩,⟨Z780,Z1817,(R u120 Z2780 120),Z3950⟩⟩,⟨⟨⟨Z188,Z4068,Z188,Z188⟩,Z1021,(R u57 Z2074 57),(R u121 Z3041 121)⟩,⟨Z452,Z1288,Z2414,Z3443⟩,⟨Z652,Z1614,Z2630,Z3824⟩,⟨Z803,Z1852,(R u120 Z2836 120),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3994,(R u65 Z33 65),(R u65 Z33 65)⟩,Z880,(R u101 Z1898 101),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z315 7),Z4092,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1128 u82 82) u94 94),Z2217,(R (R Z3234 u64 64) u191 191)⟩,⟨Z520,Z1375,Z2474,Z3550⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1703 65) 101),(R u60 Z2662 60),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4017,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z944,Z1957,(R u121 Z2931 121)⟩,⟨⟨(R u7 Z340 7),Z4117,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,(R u37 Z2291 37),Z3319⟩,⟨Z557,(R Z1442 u124 124),(R u121 Z2519 121),Z3647⟩,⟨Z765,(R Z1759 u106 106),(R u37 Z2706 37),Z3937⟩⟩,⟨⟨⟨Z163,Z4038,Z163,Z163⟩,Z982,(R u120 Z2049 120),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u1 Z398 1),Z4142,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1224 120),Z2385,Z3385⟩,⟨(R Z596 u74 74),Z1558,(R Z2589 u82 82),Z3750⟩,⟨Z788,Z1825,(R u120 Z2792 120),Z3954⟩⟩,⟨⟨⟨Z284,Z4072,Z284,Z284⟩,(R u93 Z1051 93),(R u121 Z2102 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z456,(R (R (R (R Z1335 u74 74) u82 82) u89 89) u94 94),Z2427,Z3471⟩,⟨(R (R Z674 u46 46) u142 142),Z1650,Z2638,Z3868⟩,⟨Z808,Z1866,Z2843,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4002 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z889 u22 22),(R u37 Z1906 37),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z320 71),Z4102,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),Z2221,(R Z3259 u95 95)⟩,⟨Z526,(R Z1391 u89 89),Z2483,Z3602⟩,⟨(R Z728 u143 143),Z1724,Z2676,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4022,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z950,(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z344 7),Z4121,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1206 u22 22) u56 56),(R u101 Z2310 101),Z3323⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1446 u124 124),Z2541,Z3663⟩,⟨Z771,Z1765,(R u101 Z2736 101),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z180,Z4042,Z180,Z180⟩,(R (R Z995 u28 28) u148 148),(R u120 Z2054 120),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z431 65),Z4152,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u120 Z1228 120),Z2392,Z3412⟩,⟨(R (R Z625 u5 5) u29 29),Z1563,(R Z2593 u82 82),Z3757⟩,⟨Z795,(R (R Z1839 u44 44) u164 164),Z2806,(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z289,Z4079,Z289,Z289⟩,(R u93 Z1060 93),Z2126,(R u121 Z3143 121)⟩,⟨Z461,(R (R (R (R Z1339 u74 74) u82 82) u89 89) u94 94),Z2435,Z3488⟩,⟨Z693,(R (R Z1654 u94 94) u95 95),Z2643,Z3898⟩,⟨(R u1 Z814 1),Z1870,(R u120 Z2886 120),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3987,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),(R u120 Z2894 120)⟩,⟨⟨(R Z296 u69 69),(R Z4085 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1106,Z2170,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z500,Z1358,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3503⟩,⟨(R (R Z703 u74 74) u94 94),Z1659,(R u60 Z2649 60),Z3903⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4007 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1158 71),Z2267,(R u120 Z3298 120)⟩,⟨Z540,Z1425,Z2488,Z3613⟩,⟨(R u71 Z746 71),Z1732,(R u120 Z2685 120),Z3924⟩⟩,⟨⟨⟨Z156,Z4027,Z156,Z156⟩,Z964,(R u101 (R u71 Z2000 71) 101),(R u121 (R Z2945 u89 89) 121)⟩,⟨⟨(R u71 Z366 71),(R Z4132 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 Z1215 120),Z2370,Z3351⟩,⟨Z582,(R (R (R u93 Z1497 93) u94 94) u95 95),Z2557,Z3689⟩,⟨Z777,Z1799,(R u62 Z2758 62),Z3947⟩⟩,⟨⟨⟨Z185,Z4065,Z185,Z185⟩,(R Z1018 u82 82),Z2064,(R u121 Z3038 121)⟩,⟨Z447,(R u57 Z1250 57),Z2408,Z3425⟩,⟨(R u93 Z641 93),Z1606,(R Z2618 u179 179),Z3820⟩,⟨Z800,Z1846,(R Z2830 u56 56),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,Z873,(R u101 Z1892 101),(R u120 Z2904 120)⟩,⟨⟨(R u7 Z306 7),Z4089,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1124 u82 82) u94 94),(R (R Z2193 u44 44) u171 171),Z3231⟩,⟨Z514,(R (R Z1365 u28 28) u155 155),Z2465,Z3545⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),(R u60 Z2656 60),Z3909⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4011 u22 22),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z935,(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨Z334,(R Z4114 u106 106),Z334,Z334⟩,(R u71 Z1171 71),(R (R Z2275 u106 106) u124 124),(R (R Z3313 u124 124) u126 126)⟩,⟨Z547,Z1432,(R u57 Z2499 57),Z3641⟩,⟨Z759,Z1751,(R Z2697 u124 124),Z3928⟩⟩,⟨⟨⟨Z160,Z4035,Z160,Z160⟩,Z970,Z2029,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z387,(R Z4139 u106 106),Z387,Z387⟩,(R u120 Z1221 120),(R (R Z2381 u106 106) u126 126),Z3373⟩,⟨(R Z593 u74 74),(R u62 (R u30 Z1516 30) 62),(R (R Z2565 u58 58) u178 178),Z3696⟩,⟨Z782,Z1818,(R u120 Z2783 120),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z189,Z4069,Z189,Z189⟩,(R Z1022 u82 82),(R u57 Z2076 57),Z3105⟩,⟨Z453,(R u30 Z1294 30),Z2415,Z3445⟩,⟨(R u30 Z655 30),(R u30 Z1620 30),Z2632,Z3825⟩,⟨Z804,Z1853,(R u120 Z2837 120),(R Z3971 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z884,(R u101 Z1901 101),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z316 7),Z4093,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1129,Z2218,(R (R Z3235 u64 64) u191 191)⟩,⟨Z522,(R (R Z1388 u89 89) u95 95),Z2477,Z3559⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1704 65) 101),Z2663,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4019,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z945,Z1958,(R u121 Z2932 121)⟩,⟨⟨(R u7 Z341 7),Z4118,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1187,(R (R Z2299 u46 46) u173 173),Z3320⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1443 u124 124),(R u121 Z2523 121),Z3649⟩,⟨Z768,(R Z1760 u106 106),(R u37 Z2710 37),Z3938⟩⟩,⟨⟨⟨Z164,Z4039,Z164,Z164⟩,(R (R Z991 u28 28) u148 148),(R u120 Z2051 120),(R u57 Z3010 57)⟩,⟨⟨(R u1 Z402 1),Z4146,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1225,Z2386,Z3386⟩,⟨Z597,Z1559,(R Z2590 u82 82),Z3752⟩,⟨Z790,Z1828,(R u120 Z2795 120),Z3955⟩⟩,⟨⟨⟨Z285,Z4073,Z285,Z285⟩,(R u93 Z1054 93),(R u121 Z2106 121),(R u57 Z3116 57)⟩,⟨Z458,(R (R (R Z1336 u82 82) u89 89) u94 94),Z2430,Z3472⟩,⟨Z680,Z1651,Z2639,Z3895⟩,⟨Z809,Z1867,Z2845,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4003 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R u37 Z1908 37),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z321 71),Z4103,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1143 7),Z2222,(R Z3260 u95 95)⟩,⟨Z529,(R (R Z1393 u89 89) u95 95),Z2484,Z3603⟩,⟨(R u71 Z733 71),Z1726,Z2677,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4023,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z952,(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z361 71),Z4122,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1209,(R u101 Z2311 101),Z3324⟩,⟨Z577,(R u93 Z1493 93),Z2547,Z3665⟩,⟨Z773,Z1773,(R u101 Z2742 101),Z3942⟩⟩,⟨⟨⟨Z181,Z4043,Z181,Z181⟩,(R (R Z996 u28 28) u148 148),Z2055,(R u57 Z3014 57)⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4153,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,Z1229,Z2394,Z3413⟩,⟨(R u93 Z628 93),Z1571,Z2594,Z3810⟩,⟨Z796,(R (R Z1842 u44 44) u164 164),Z2817,Z3962⟩⟩,⟨⟨⟨Z290,Z4080,Z290,Z290⟩,(R u93 Z1064 93),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z462,Z1341,Z2444,Z3491⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z1655 u94 94) u95 95),Z2644,Z3899⟩,⟨(R u1 Z825 1),(R u37 Z1873 37),(R u120 Z2887 120),Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
