import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2480236 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12081004596) (lf 155653) (lf 155653)) (lf 385065) (lf 6376054867) (lf 141303419347177)) (node (node (lf 647215) (lf 15033172047) (lf 647215) (lf 647215)) (lf 11216124826914795094032) (lf 53332690034719) (lf 8523726942)) (node (lf 2214797321) (lf 55530236715013) (lf 130307497681093) (lf 3227943)) (node (lf 53328528777241) (lf 6241787981) (lf 62129722712165) (lf 11275395112))) (node (node (node (lf 2483101701) (lf 109963242962996) (lf 2483101701) (lf 2483101701)) (lf 128105521160357) (lf 123159866572952) (lf 2023635)) (node (node (lf 3288604689) (lf 16107044948) (lf 3288604689) (lf 3288604689)) (lf 4026966036) (lf 8265145767599913156766) (lf 141304157569248)) (node (lf 1946378259) (lf 56630687899719) (lf 1108013067185963206) (lf 3326269)) (node (lf 123705863938201) (lf 663631) (lf 139104396091621) (lf 85772107743256))) (node (node (node (lf 1122313) (lf 14362001472) (lf 1122313) (lf 1122313)) (lf 128654538793122) (lf 1810525) (lf 1024123)) (node (node (lf 29139004465171) (lf 138553766936676) (lf 29139004465171) (lf 29139004465171)) (lf 8187772954) (lf 141302345441441) (lf 3244301)) (node (lf 88521223397525) (lf 128106595147973) (lf 7584161865) (lf 3244369)) (node (lf 1017911383730454691) (lf 62128917192721) (lf 62129856897071) (lf 139648178307096))) (node (node (node (lf 110512261243017) (lf 16913031292) (lf 110512261243017) (lf 110512261243017)) (lf 909359) (lf 105180088500219139439820828) (lf 68727664902204)) (node (lf 99516071190661) (lf 17047216286) (lf 15772459235) (lf 3162395)) (node (lf 253979) (lf 745551) (lf 1080992018976014504) (lf 3342691)) (node (lf 125906229436579) (lf 6107619411) (lf 8855513644349823500462) (lf 139648446742556)))) (node (node (node (node (lf 1106053) (lf 1409103) (lf 1106053) (lf 1106053)) (lf 843811) (lf 9076798002144061571270) (lf 9445818464107210014928)) (node (node (lf 1433745) (lf 15435874383) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 69825364451415) (lf 9445881521099734106302)) (node (lf 119307280490633) (lf 11953868503918762827780) (lf 1062977070778040484) (lf 3195179)) (node (lf 35736342700049) (lf 7315628109) (lf 62129722662989) (lf 1597575))) (node (node (node (lf 4630814725) (lf 117659824472116) (lf 4630814725) (lf 4630814725)) (lf 1044936280432255140) (lf 6241869851) (lf 2056371)) (node (node (lf 11879587985) (lf 125358687682646) (lf 11879587985) (lf 11879587985)) (lf 101716973740181) (lf 53332690051105) (lf 3219847)) (node (lf 120407194837147) (lf 127008023060679) (lf 62129454243941) (lf 3211591)) (node (lf 1008894837821505680) (lf 1712335) (lf 139104396091565) (lf 10201071640))) (node (node (node (lf 22541666230281) (lf 16107044928) (lf 22541666230281) (lf 22541666230281)) (lf 130303739076749) (lf 68725718605909) (lf 1007723)) (node (node (lf 29138736029701) (lf 139653412798566) (lf 29138736029701) (lf 29138736029701)) (lf 4362575901) (lf 9445746397716005126304) (lf 3244303)) (node (lf 121506572230797) (lf 119310502125705) (lf 132506789404901) (lf 3178845)) (node (lf 55528894275619) (lf 123709085556937) (lf 69826438291503) (lf 10469507100))) (node (node (node (lf 95118293082253) (lf 13422461000) (lf 95118293082253) (lf 95118293082253)) (lf 16040452267) (lf 123709890977949) (lf 141304224768221)) (node (lf 2080579603) (lf 4362567712) (lf 15772442787) (lf 3326235)) (node (lf 12819095707) (lf 1695949) (lf 8255283307) (lf 3309933)) (node (lf 99517145063557) (lf 14698569875) (lf 62129856946225) (lf 13087604776)))) (node (node (node (node (lf 1204359) (lf 15033794656) (lf 1204359) (lf 1204359)) (lf 3288670245) (lf 1108007568621101254) (lf 9445818464106941382832)) (node (node (lf 1433759) (lf 16912449615) (lf 1433759) (lf 1433759)) (lf 132503030800529) (lf 105785658223678075989245982) (lf 9408965512754617893054)) (node (lf 119309428007049) (lf 112713432342661) (lf 1062977070777794724) (lf 3326251)) (node (lf 87045020344130017658339344) (lf 14832738501) (lf 13429788193594314408012) (lf 1106004))) (node (node (node (lf 11074117765) (lf 131953475846196) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034107016) (lf 14967087323) (lf 1126035161941164210)) (node (node (lf 1812111379) (lf 139652339056726) (lf 1812111379) (lf 1812111379)) (lf 828761849185206420) (lf 53332622934048) (lf 3285391)) (node (lf 1286173) (lf 1646665) (lf 7047274569) (lf 3162443)) (node (lf 303139) (lf 1712209) (lf 130307497500845) (lf 13892780056))) (node (node (node (lf 9740061028098951421956) (lf 1597519) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1062946280693907596) (lf 68725987057749) (lf 16980599003)) (node (lf 46732801187861) (lf 8389107741) (lf 6913040483) (lf 3178773)) (node (lf 990879889489084564) (lf 128107668906121) (lf 132506789404841) (lf 3211615)) (node (lf 55528894275589) (lf 123709085524113) (lf 132507192090855) (lf 13892812828))) (node (node (node (lf 112711552966797) (lf 126457259802696) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 139103322218653) (lf 140754468946140)) (node (lf 712729) (lf 1630403) (lf 55531981545509) (lf 3277089)) (node (lf 1318945) (lf 1794255) (lf 7449960491) (lf 3285391)) (node (lf 125906229502117) (lf 46734814781461) (lf 508967238281003088) (lf 11274977320)))) (node (node (node (node (lf 1597603) (lf 16912842876) (lf 1597603) (lf 1597603)) (lf 7046832169) (lf 119311441666201) (lf 811091)) (node (node (lf 1187857) (lf 14362001492) (lf 1187857) (lf 1187857)) (lf 98968060313746) (lf 123710025162911) (lf 141304224686305)) (node (lf 972878684850651272) (lf 918844288368394372) (lf 495453140528414790) (lf 3309873)) (node (lf 88521357631641) (lf 14832738445) (lf 132507057873069) (lf 15436144742))) (node (node (node (lf 13221798021) (lf 13422362688) (lf 13221798021) (lf 13221798021)) (lf 96218878664867) (lf 14967070875) (lf 2056315)) (node (node (lf 945853788618653843) (lf 138553498501216) (lf 945853788618653843) (lf 945853788618653843)) (lf 12416614568) (lf 123710025113761) (lf 3178761)) (node (lf 33537319477269) (lf 360328107062231048) (lf 62129454227497) (lf 3293515)) (node (lf 811043) (lf 53331750395921) (lf 62129856929895) (lf 125354526933016))) (node (node (node (lf 92919001325701) (lf 15033983072) (lf 92919001325701) (lf 92919001325701)) (lf 3288719403) (lf 68725718556749) (lf 68727732019293)) (node (lf 99516071190675) (lf 68723570810909) (lf 6913024035) (lf 3211543)) (node (lf 1302559) (lf 8560262142083443769480) (lf 128108474212521) (lf 3318163)) (node (lf 95119098552483) (lf 1728595) (lf 132507192058031) (lf 125354795368476))) (node (node (node (lf 385041) (lf 688207) (lf 385041) (lf 385041)) (lf 62126769446953) (lf 1135028616763637916) (lf 69827243663455)) (node (lf 1252047977422454802) (lf 46734412161093) (lf 486445941139456036) (lf 3260709)) (node (lf 53328528793625) (lf 1925339) (lf 15906726059) (lf 3187075)) (node (lf 8412490009117514285188) (lf 46734747664404) (lf 132507192107241) (lf 126455112319016))))) (node (node (node (node (node (lf 286725) (lf 1409088) (lf 286725) (lf 286725)) (lf 6912598057) (lf 6376054855) (lf 141303419347121)) (node (node (lf 1216014783430770704) (lf 15034081376) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11216124835161333678096) (lf 69825498701911) (lf 141304358887647)) (node (lf 18143619751945) (lf 55531042086981) (lf 130307766132933) (lf 3309863)) (node (lf 35736342732817) (lf 7315529805) (lf 68727060930667) (lf 1409159))) (node (node (node (lf 4630585349) (lf 12080242740) (lf 4630585349) (lf 4630585349)) (lf 128105521225897) (lf 1794139) (lf 2023603)) (node (node (lf 5436088337) (lf 16912449620) (lf 5436088337) (lf 5436088337)) (lf 3557064724) (lf 9371954918371161129118) (lf 3162371)) (node (lf 6107144219) (lf 1468220762757857351) (lf 1108016365787996358) (lf 3350935)) (node (lf 123705863938193) (lf 647239) (lf 132507057823949) (lf 92369177608216))) (node (node (node (lf 22541666164741) (lf 15033172032) (lf 22541666164741) (lf 22541666164741)) (lf 95119232770189) (lf 53332555817045) (lf 8523833451)) (node (node (lf 46731190509587) (lf 139653278580836) (lf 46731190509587) (lf 46731190509587)) (lf 67074236170266) (lf 9445746397716005191888) (lf 3326221)) (node (lf 88521223397517) (lf 110514274869385) (lf 7584161833) (lf 3293521)) (node (lf 1351717) (lf 101553310987325458780586000) (lf 69826572574767) (lf 92369446043676))) (node (node (node (lf 7379382255801213173892) (lf 17047249022) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702699) (lf 105181121531399715726917660) (lf 68727664771132)) (node (lf 99516339626117) (lf 35738221944865) (lf 15369789603) (lf 3195163)) (node (lf 778271) (lf 876623) (lf 1925227) (lf 3178861)) (node (lf 99517413531813) (lf 12470404365078758055954) (lf 9372022478413690945710) (lf 11544100904)))) (node (node (node (node (lf 1204357) (lf 1695916) (lf 1204357) (lf 1204357)) (lf 843823) (lf 999917878962176198) (lf 9445818464107210014896)) (node (node (lf 1695889) (lf 15436734566) (lf 1695889) (lf 1695889)) (lf 97318390276241) (lf 69825364418591) (lf 9445881521099733975230)) (node (lf 119309428007061) (lf 11953940561512800755716) (lf 8707908163813707907236) (lf 3244331)) (node (lf 53328528744465) (lf 14027432133) (lf 68727060930637) (lf 13422878792))) (node (node (node (lf 10000343173) (lf 123157382692916) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 6376087635) (lf 1859795)) (node (node (lf 14027071633) (lf 126458199326806) (lf 14027071633) (lf 14027071633)) (lf 101716973625493) (lf 53332689952801) (lf 3227907)) (node (lf 120407060603027) (lf 7896134315035445444742) (lf 7047274597) (lf 3227975)) (node (lf 1008894837821472912) (lf 1695943) (lf 132507057627309) (lf 13087473688))) (node (node (node (lf 40133852274697) (lf 16912449600) (lf 40133852274697) (lf 40133852274697)) (lf 792728653582860428) (lf 51133398294557) (lf 1007707)) (node (node (lf 46730922074117) (lf 138554572243056) (lf 46730922074117) (lf 46730922074117)) (lf 8389140541) (lf 9445746397715736690848) (lf 3260687)) (node (lf 88521223348365) (lf 128106595147913) (lf 128108608659657) (lf 3277149)) (node (lf 29139809902597) (lf 132505178579145) (lf 110620845065368920025317422) (lf 13087506460))) (node (node (node (lf 112710479126669) (lf 117661166649416) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 139103053766813) (lf 141304224653533)) (node (lf 204819) (lf 4362469408) (lf 1876069) (lf 3178785)) (node (lf 14966579355) (lf 1679555) (lf 7315742763) (lf 3162479)) (node (lf 125906229469349) (lf 981902380672499858) (lf 62129856913457) (lf 109962437656616)))) (node (node (node (node (lf 1335431) (lf 15302230116) (lf 1335431) (lf 1335431)) (lf 2751766537) (lf 1108007568553951430) (lf 9445818463007429755056)) (node (node (lf 1695903) (lf 16913129596) (lf 1695903) (lf 1695903)) (lf 1080961229026295952) (lf 123710025195735) (lf 141304359002353)) (node (lf 828750302635262088) (lf 125907571875973) (lf 1892455) (lf 3178801)) (node (lf 87046200935750735069642768) (lf 15906480325) (lf 13429788191944845590604) (lf 14362402902))) (node (node (node (lf 13221601413) (lf 138550545711156) (lf 13221601413) (lf 13221601413)) (lf 1400875) (lf 14832853203) (lf 17114783975)) (node (node (lf 5570207763) (lf 125359358771296) (lf 5570207763) (lf 5570207763)) (lf 99517749035156) (lf 53332622835744) (lf 3293443)) (node (lf 18143888236565) (lf 44535120453701) (lf 7047274537) (lf 3195211)) (node (lf 2885984291) (lf 53331750395977) (lf 139104127393965) (lf 10201235480))) (node (node (node (lf 9740205143287027277828) (lf 1695939) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1062944631225090188) (lf 53332555767837) (lf 17114816747)) (node (lf 46732801122309) (lf 35738221977629) (lf 7181475939) (lf 3195157)) (node (lf 990879889489084556) (lf 8560262142083443769540) (lf 128108608430249) (lf 3244383)) (node (lf 10773132748219717271556) (lf 132506252353681) (lf 140203907735787) (lf 10469670940))) (node (node (node (lf 918820095555379332) (lf 131954818023496) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695688745) (lf 139103053652125) (lf 139105000063196)) (node (lf 253971) (lf 1728707) (lf 57731139018789) (lf 3326241)) (node (lf 35736342749213) (lf 1925327) (lf 7181459499) (lf 3309935)) (node (lf 125905692565637) (lf 51132995510293) (lf 508967238281003056) (lf 117659019165736)))) (node (node (node (node (lf 873787397950718084) (lf 17047060606) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786647049) (lf 123709622395033) (lf 8188084306)) (node (node (lf 2214731785) (lf 15033172052) (lf 2214731785) (lf 2214731785)) (lf 1482805) (lf 140202833862815) (lf 141304291885296)) (node (lf 972878685320454280) (lf 1026930679425286276) (lf 9076870068535266394310) (lf 3326257)) (node (lf 123705863954589) (lf 15906480269) (lf 139104127639781) (lf 16107233392))) (node (node (node (lf 7231862348606289805445) (lf 647232) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129204361732267) (lf 14698569883) (lf 8523849851)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (lf 12416516248) (lf 141302345490593) (lf 3211529)) (node (lf 51129505521685) (lf 468414498119122952) (lf 7047258185) (lf 3342667)) (node (lf 6644129827) (lf 62128917192777) (lf 69826572574827) (lf 126454038577176))) (node (node (node (lf 110511187370117) (lf 15302418532) (lf 110511187370117) (lf 110511187370117)) (lf 401455) (lf 51132995575837) (lf 68727732019261)) (node (lf 99516339626131) (lf 11658900736126696718364) (lf 7181459491) (lf 3227927)) (node (lf 2214846491) (lf 647245) (lf 132506789159081) (lf 3342687)) (node (lf 99517145063587) (lf 5839167571) (lf 140203907735727) (lf 126454307012636))) (node (node (node (lf 647185) (lf 1695828) (lf 647185) (lf 647185)) (lf 62125695639569) (lf 1826911) (lf 69827176546398)) (node (lf 1253401) (lf 55530505183301) (lf 468429893160960036) (lf 3309861)) (node (lf 53330676293663) (lf 1053962173398220994) (lf 16040943787) (lf 3219847)) (node (lf 3154452515) (lf 414377900465750036) (lf 141303419363565) (lf 131952670539816))))) (node (node (node (node (node (lf 286739) (lf 1597612) (lf 286739) (lf 286739)) (lf 843817) (lf 51682885648454) (lf 141303419314353)) (node (node (lf 1187975) (lf 15301640271) (lf 1187975) (lf 1187975)) (lf 97318524526761) (lf 53332690001951) (lf 140203773386943)) (node (lf 17593863929864) (lf 46734412128261) (lf 130307766132901) (lf 3326247)) (node (lf 53328528777233) (lf 6241755205) (lf 68726792478821) (lf 12080701492))) (node (node (node (lf 2483200005) (lf 13893009460) (lf 2483200005) (lf 2483200005)) (lf 128105521160329) (lf 6376104027) (lf 2056419)) (node (node (lf 5436219409) (lf 17046683732) (lf 5436219409) (lf 5436219409)) (lf 32988905898004) (lf 1843297) (lf 3187075)) (node (lf 10404368998033204142098) (lf 1468229558850879559) (lf 1108016365720846534) (lf 3178821)) (node (lf 123705863905425) (lf 778319) (lf 132507057823917) (lf 11543969816))) (node (node (node (lf 40133852209157) (lf 15301640256) (lf 40133852209157) (lf 40133852209157)) (lf 130303739125901) (lf 68725987057755) (lf 8523833435)) (node (node (lf 46732801122323) (lf 131956831289446) (lf 46732801122323) (lf 46732801122323)) (lf 8187625498) (lf 8302034753247350751392) (lf 3162383)) (node (lf 86322065875085) (lf 114912455614601) (lf 62129453998121) (lf 3342673)) (node (lf 29139809902627) (lf 101553901283135817486237712) (lf 69826438324327) (lf 11544002588))) (node (node (node (lf 7379454313395251101828) (lf 13422420040) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 105181121517887267174711324) (lf 563017030879117372)) (node (lf 702645114753925252) (lf 35738154827808) (lf 15772475619) (lf 3244315)) (node (lf 10805829787) (lf 876635) (lf 7449976939) (lf 3195245)) (node (lf 95119098552453) (lf 14698602707) (lf 1974385) (lf 98967321215016)))) (node (node (node (node (lf 1335429) (lf 1409108) (lf 1335429) (lf 1335429)) (lf 1324114368627277858) (lf 1108007568621101266) (lf 8892402629997261095088)) (node (node (lf 1302663) (lf 16107044943) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 105784551419033653416149022) (lf 9445881521099197104318)) (node (lf 101715631349897) (lf 11953940565911115702276) (lf 1044961022799544484) (lf 3260715)) (node (lf 53330676293657) (lf 14832771277) (lf 68726792429645) (lf 1105999))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 1044936279962452104) (lf 6376087579) (lf 1859763)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 101167217918116) (lf 53332555735073) (lf 3252619)) (node (lf 119857237680274) (lf 8486430125394151096454) (lf 57731273498697) (lf 3260743)) (node (lf 1008894837687255184) (lf 1827023) (lf 139104127590605) (lf 109961363914776))) (node (node (node (lf 40134926016521) (lf 17046683712) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693907620) (lf 68725718605853) (lf 17114833147)) (node (node (lf 46732801155093) (lf 139654083887216) (lf 46732801155093) (lf 46732801155093)) (lf 4094074909) (lf 9445746396616225063072) (lf 3293455)) (node (lf 121506572181645) (lf 114912455598217) (lf 128108608659625) (lf 3293533)) (node (lf 55528894308389) (lf 132506252353741) (lf 110621361578709332567638062) (lf 109961632350236))) (node (node (node (lf 95118293049477) (lf 123158724870216) (lf 95118293049477) (lf 95118293049477)) (lf 1071961176731410602) (lf 139103322218701) (lf 1153060609606910172)) (node (lf 5838675987) (lf 35738154827808) (lf 59930162520133) (lf 3211553)) (node (lf 14966841503) (lf 1794253) (lf 7449960547) (lf 3211631)) (node (lf 125905424130181) (lf 51132995625029) (lf 62129856716849) (lf 11274936360)))) (node (node (node (node (lf 1335443) (lf 15436447846) (lf 1335443) (lf 1335443)) (lf 7046766629) (lf 123709622509769) (lf 1007715)) (node (node (lf 1695919) (lf 17046683727) (lf 1695919) (lf 1695919)) (lf 12148170915) (lf 140202833862875) (lf 141304359002337)) (node (lf 972865490711117960) (lf 125907840311429) (lf 7449927779) (lf 3244337)) (node (lf 87046201075363972919820312) (lf 13758931085) (lf 132507057873125) (lf 15033491552))) (node (node (node (lf 11074183301) (lf 139650057355316) (lf 11074183301) (lf 11074183301)) (lf 7181000739) (lf 16846135515) (lf 17114783959)) (node (node (lf 221203) (lf 126458870415456) (lf 221203) (lf 221203)) (lf 101167217803412) (lf 53332488618016) (lf 3326211)) (node (lf 51129505521691) (lf 44535120437257) (lf 7584161893) (lf 3244363)) (node (lf 6644080675) (lf 62127843418185) (lf 9298240007368016167116) (lf 117657945423896))) (node (node (node (lf 9740205152083120300036) (lf 1597524) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1062946280693858444) (lf 53332555702301) (lf 17114816731)) (node (lf 83417800140907063963435012) (lf 68723839311925) (lf 6778806307) (lf 3227925)) (node (lf 990878240020267148) (lf 7969930299079227113608) (lf 132506789388489) (lf 3277151)) (node (lf 10773348921001831055364) (lf 8265082710607389065360) (lf 132507192090799) (lf 117658213859356))) (node (node (node (lf 918828891648401540) (lf 138551887888456) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446959) (lf 1135030266232520908) (lf 140754468831452)) (node (lf 712723) (lf 1859779) (lf 59930162274341) (lf 3178789)) (node (lf 53328528793629) (lf 1794243) (lf 4501501009324950700074) (lf 3342703)) (node (lf 125906229436549) (lf 50583239802948) (lf 508967238012370992) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 12080119860) (lf 1089541) (lf 1089541)) (lf 57727649128457) (lf 123159866687688) (lf 2056439)) (node (node (lf 3288473609) (lf 15301640276) (lf 3288473609) (lf 3288473609)) (lf 33538661720085) (lf 140202699612375) (lf 141304291885280)) (node (lf 7969822190145161560200) (lf 1026932878448541828) (lf 1108016365787996386) (lf 3178813)) (node (lf 123705863954585) (lf 8707854109071898083468) (lf 130307900350637) (lf 16912539772))) (node (node (node (lf 1122439) (lf 1695808) (lf 1122439) (lf 1122439)) (lf 129204227498147) (lf 16846119067) (lf 8389615723)) (node (node (lf 29138736029715) (lf 126459138850916) (lf 29138736029715) (lf 29138736029715)) (lf 4026875930) (lf 141302345474265) (lf 3227913)) (node (lf 51131384602653) (lf 468418346611163144) (lf 7047258153) (lf 3178833)) (node (lf 11476967587) (lf 53331750363153) (lf 62129856929839) (lf 131951596797976))) (node (node (node (lf 110512261111941) (lf 15436636262) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 68725718556701) (lf 68726792364093)) (node (lf 86321931657349) (lf 12819218590) (lf 13060772241828668530722) (lf 3277079)) (node (lf 270367) (lf 745549) (lf 1080992019110461640) (lf 3195235)) (node (lf 99517413499043) (lf 6107603027) (lf 140203773485287) (lf 131951865233436))) (node (node (node (lf 385055) (lf 14362001487) (lf 385055) (lf 385055)) (lf 62126769446929) (lf 53332690034775) (lf 8523825262)) (node (lf 2214797333) (lf 55531042054213) (lf 486444291670442020) (lf 3326245)) (node (lf 18143888220177) (lf 1679437) (lf 9224444023324234498218) (lf 10201653272)) (node (lf 335907) (lf 50583239688212) (lf 132507192107217) (lf 138549740404776))))) (node (node (node (node (node (lf 141839281831940) (lf 13423181896) (lf 141839281831940) (lf 141839281831940)) (lf 385059) (lf 119311441748167) (lf 141303419117745)) (node (node (lf 1302673) (lf 15302516836) (lf 1302673) (lf 1302673)) (lf 132503030849709) (lf 69825498701855) (lf 9445881521099734106334)) (node (lf 101715631349909) (lf 55531042021381) (lf 1062977070778040516) (lf 3162411)) (node (lf 53330676293661) (lf 7315497029) (lf 68727060930661) (lf 1105984))) (node (node (node (lf 4630683653) (lf 12080283700) (lf 4630683653) (lf 4630683653)) (lf 828759099802157192) (lf 6241869907) (lf 2056403)) (node (node (lf 2951695242168969035784) (lf 123159664394326) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 101716973740197) (lf 53332690051153) (lf 3195139)) (node (lf 87421711769747) (lf 1468229559387799623) (lf 1908841) (lf 3227973)) (node (lf 1008894837821505688) (lf 909391) (lf 139104396091597) (lf 98966247473176))) (node (node (node (lf 40134925950981) (lf 15435874368) (lf 40134925950981) (lf 40134925950981)) (lf 97318390243469) (lf 53332555816989) (lf 1040507)) (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (lf 4362575925) (lf 9445746397716005191840) (lf 3211535)) (node (lf 121506572230805) (lf 128107668906183) (lf 7047028777) (lf 3342675)) (node (lf 55528088969251) (lf 101553901350691461298487312) (lf 69826438324271) (lf 98966515908636))) (node (node (node (lf 1207006483456303108) (lf 13893173320) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 12819226795) (lf 139103322218715) (lf 68726725247036)) (node (lf 810731505810817156) (lf 4362567728) (lf 15504007331) (lf 3277083)) (node (lf 12819112095) (lf 1486246157188972620) (lf 7315742819) (lf 3244397)) (node (lf 125905692598437) (lf 14430134419) (lf 62129856946257) (lf 11274813480)))) (node (node (node (node (lf 1597573) (lf 14362706006) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 1108004270019068102) (lf 9445818464107209818288)) (node (node (lf 1433735) (lf 16107823216) (lf 1433735) (lf 1433735)) (lf 132503030833297) (lf 105785658228184424664121374) (lf 9445881518900173848766)) (node (lf 119309428072601) (lf 125907840344261) (lf 1062975421309026468) (lf 3309867)) (node (lf 53330676293649) (lf 15906513101) (lf 13429734148749317144652) (lf 1695879))) (node (node (node (lf 10000375941) (lf 126455917625396) (lf 10000375941) (lf 10000375941)) (lf 1044936280432255112) (lf 4501428942933745877018) (lf 1728691)) (node (node (lf 172051) (lf 138552827412566) (lf 172051) (lf 172051)) (lf 101167217918100) (lf 53332622934096) (lf 3260675)) (node (lf 119857371898002) (lf 8486466157489704943750) (lf 7584161895) (lf 3342663)) (node (lf 1335331) (lf 1958095) (lf 139104127590573) (lf 10201194520))) (node (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (lf 8707655931444491223180) (lf 53332555767885) (lf 16980599019)) (node (node (lf 46731190509573) (lf 139654889193596) (lf 46731190509573) (lf 46731190509573)) (lf 8389107765) (lf 1859683) (lf 3326223)) (node (lf 720662262378037388) (lf 128107132035209) (lf 132506789404873) (lf 3162463)) (node (lf 55528088969221) (lf 132506252353737) (lf 110621361574202983892762670) (lf 10469629980))) (node (node (node (lf 112711552835717) (lf 125357748158536) (lf 112711552835717) (lf 112711552835717)) (lf 1450033) (lf 123709890863261) (lf 140754468946156)) (node (lf 253977) (lf 1614019) (lf 59930162520101) (lf 3244321)) (node (lf 999903581619609754) (lf 1925325) (lf 8255299691) (lf 3244399)) (node (lf 99517413499013) (lf 51132995624981) (lf 62129722499121) (lf 13892911144)))) (node (node (node (node (lf 1597587) (lf 16107536496) (lf 1597587) (lf 1597587)) (lf 3288670217) (lf 123709622509721) (lf 1007699)) (node (node (lf 927837191354318982) (lf 17047347326) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170899) (lf 140202833862871) (lf 141304358904033)) (node (lf 972878685320454292) (lf 1026932878649893058) (lf 7449927751) (lf 3260721)) (node (lf 87046201075363972919820304) (lf 15906611405) (lf 139104396091627) (lf 15301927012))) (node (node (node (lf 13221666949) (lf 1597504) (lf 13221666949) (lf 13221666949)) (lf 1342130966160039970) (lf 14832853147) (lf 16577781975)) (node (node (lf 14161191059) (lf 131956428636256) (lf 14161191059) (lf 14161191059)) (lf 101716973658265) (lf 123710025212113) (lf 3350935)) (node (lf 51131384569883) (lf 468418346611163204) (lf 62129454227529) (lf 3260747)) (node (lf 352291) (lf 62128917192781) (lf 1957999) (lf 123155503644696))) (node (node (node (lf 9740205152083657170948) (lf 14362894422) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 1433647) (lf 68725987057693) (lf 2072701)) (node (lf 86321931657363) (lf 68723839311901) (lf 7181492323) (lf 3277077)) (node (lf 990879889489035404) (lf 8560262138234951729288) (lf 132506789388457) (lf 3293535)) (node (lf 10773348927598900822020) (lf 8855378520966094717072) (lf 140203907735783) (lf 123155772080156))) (node (node (node (lf 253969) (lf 139651399532616) (lf 253969) (lf 253969)) (lf 35737416572945) (lf 1008927827197264028) (lf 2089087)) (node (lf 712735) (lf 1613893) (lf 486445941139456068) (lf 3227941)) (node (lf 35736342749209) (lf 1925315) (lf 16040960235) (lf 3252619)) (node (lf 6641602578041397330052) (lf 50583239802900) (lf 508966138500743216) (lf 125355600674856)))) (node (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (lf 468400752277356552) (lf 119311374549144) (lf 2023651)) (node (node (lf 5435957257) (lf 15435874388) (lf 5435957257) (lf 5435957257)) (lf 4026966052) (lf 122610245099679) (lf 141304291786976)) (node (lf 1269787) (lf 1630279) (lf 1071984270166999238) (lf 3309885)) (node (lf 88521223381137) (lf 1695823) (lf 139104127639725) (lf 17046757502))) (node (node (node (lf 1630343) (lf 688192) (lf 1630343) (lf 1630343)) (lf 128654538801323) (lf 9224371956933029675162) (lf 8389615707)) (node (node (lf 46730922074131) (lf 131956697071716) (lf 46730922074131) (lf 46730922074131)) (lf 8187772970) (lf 141302345474209) (lf 3326217)) (node (lf 51131384569877) (lf 468418346611146760) (lf 57731139051561) (lf 3211601)) (node (lf 15235113123) (lf 62127843385361) (lf 69826572574823) (lf 138548666662936))) (node (node (node (lf 110511187435657) (lf 16107724912) (lf 110511187435657) (lf 110511187435657)) (lf 7449468971) (lf 68725718491165) (lf 68727664902236)) (node (lf 99516339658901) (lf 17047216302) (lf 15504023779) (lf 3326231)) (node (lf 6375612447) (lf 876621) (lf 1080992019110232232) (lf 3228003)) (node (lf 125905692565667) (lf 5704933395) (lf 140203773452463) (lf 138548935098396))) (node (node (node (lf 647199) (lf 14362992726) (lf 647199) (lf 647199)) (lf 11215908654132681310224) (lf 69825498701915) (lf 8523825246)) (node (lf 1677893641) (lf 46734143692805) (lf 486445941139210276) (lf 3211559)) (node (lf 35736342732825) (lf 5436448837) (lf 1941613) (lf 10470088732)) (node (lf 6912548899) (lf 1761367) (lf 132507192107185) (lf 139649252048936))))))
set_option maxRecDepth 524288 in
private def p2480236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeec25a46ab8c9a27fc17e89d110c6225c4ba87370d56206c31485b3056619d405d86ad88820ff2355c64d0ffe2744431889712ea0df444a86390c520ab415980bb13de0fe41fe81c7039e18641ee83df1362001c35586ad0e6a0d9c2c088cd0d320aec45d80df13f51cde17e84eb066227443268863112e25d41be88950c9e070c4fc894f09fe1f84464857f11aa1cdc40d81ef00e20c6c1ce47378e6e0ec44e749ff93a219344ff81e3103527fe17e89d10c9a18a44ff82b7109a1f04159864d10c6225c4ba8639017627bc1fc83fd036218644d8857f00d728043f0806b13a9280616488f893ff27444fec62905591cde17e83310e6d27e64f784fb019e030c30c84d309aa001c1fa86ab08961ab44fbc73506cd23e60bf82e88e6f1cdc326852709d62744431889712ea0df444a86570c520abc15981c3044215842f285a709f613fc30c84d307ea110433a86991176110c398c36711f21cc239bc527017627dc293863901760fe430c83fd136215fc220864d128222c44fc89d110c6225c4ba837d0f3e225432b8629055a19d44688223109a27f4466869f094a206c39b824d059208cc15f49fd8c9a225c3cf88630c4e18742a88699065a108420749f98176193429384eb10c6225c4ba85610b4e27e41fe8441103619d4302869904aa22ec03889fb925e1f824fcc0bb13ef070c4f749f587b60fd24f9c4d109ed14de17e853709fd27c622989e893df13ec4f6c61907f127ae17e894093d30bf41fe49e7830227824f2c2f707f92786027810493b318942ac850893a3193441a89e113a221324e7c64d0c4a18744e78337063e14824e7c62505ee0bf44e749d18c9a0b1c431864f112e23544ba8639135e0a840e180bb13a227624f1c54d0a11278632688350fc2277e16688de93bb0b1c42649db819a0a8a4ecc81b00e205544ebc253023e08cc16149d18c9a218c44b89750b66206a4e7c50711851aa62d98674805f0c44017839c893318a4156886301761e7c15580e301be036c45287c1003606bc035884c87931c7416d406b90c6193c44b88d50cea25d432b86390c4a05c40c68177031222ec34c88cd139e275c28788c300d60fe417e8877079227441ce406b917604c41be88970f3e22541ed83df11621cdc17e830710ee001c1e484150d4e0e7426286a900d61264363809704ae020a39bc3dd0c320ff427b84630b021d2c358c3670d621cda4ebc39502a6047c162823304a6206a4e7c6250a4e14d44e749d585d609bc40d89d380e209524e8c0711035273e28488c291d7189427088eb0cd92736189850c9397185427c49c98bea0cdc4e3c5b7063e14924e2c1ed045a14242868393005a0c62487c19d121d270e2a283bb0679270633a866f0c9e23aa4dfc4df0c6e0ca42a58520937b18ec4bb497392e619bc1c889749377161c33049b983da08b24dbc0a9012d26d62cb86088927124c1f28408936705c417442898512025a4abc64d12ad1a96352873106cd26c630d83ed09ed26be163829e935b134427c49ab8ef61a9a4d4c27d078217da4d3c32f0aa60caa4d2c63b0cc125ce33a86710b2e169c4b941ad865225543158520834f069c04381ac9347027404d82ea934315942b684f6933f05ac21c84a2933b0cec04f83369337033415049998c8e0afa4cbc8a10d32226a4cac5db051218424bcc41b12f1264e34c894493230f64206498f8c4a19ca4c6c3290825262e23887a09313138c28449878e660d9a4c2c3290c6e14824c1c553108d15ce2b982c493031a544bfc4970c6a1a2a4bec627081925ee22883fc92f3068408a46b78d6e1cea4bbc4830cfd25d632789738ca20dea4b8c47103420f3c20d84cc92df0b5440c496d89be141a4b5c2d3054925a60ee82b292cf07c44b2c5af0a11258e0ee82ac92c31684284495f851a16a4309495d83c60a34118495b87260e4433649598c9a19b24abc5d70d111cb63b8872c92ab0ca431b840e92a719043314951928221024a7c4d10a5613ea4a6c01b12970bbc178835691a30adc468494983b60ab24a3c295055925162d4866e92870d641ab838b063925061ed83f8927f0b5c333493d8c6a103249dc6d90dc71dec3714939852e0364157493790060a34424493587b20fe2499c5af0cdd24c60f38559045524be22983fc925b1b64384c77b0e1124ae314867292530adc40e485590aa006a493c79110f6025a492c69510851c3637387710e19248e41685551061248615b87e6923f156415b81eb045917062e085b9123b020c1b386c70ef61cca48dc64d0cdd246622981870961245e26f854d0a3924560bf82ec922711ec33d491188ba198a487c1a5012d2436299887092170f6430d49098106015436287790d71241e15b82b4920b1cbc367c0830d6e1b3a481c2f707f124062d281f10a1123fe0e6829e837b095412881bd048123f60c682e891f7037c15748f98d4a23de3b1859091eb061c17448f3800e020c353877b0d8d23c600388ef8d5a1aaa476c66f0b52201a475c46708da0dea474c08701120b72473c30311cb001c1b386ab0eee1cd2471c6410cc1238632082cb0cc1237e06882a091bb020c14088db8d8a1de438948d983c60ab246bc1a30336025a1bbc37700352356235847306f511561db84550969234e46988bd0a5e22fa469c5350a562312468c2ad055e036407081db0035) (ReplayFast.packedGroup 6 0xf8a1b3c73906cd020e36680828d8b1b1404146b38d92020a003c6b3000d1abe35780068d6b1ad40034973801e2712399c3a70e65252e17789729287252c4a148eb85ea23aa0d6c6370359142e2a6850a935b14ac4d649a785e2269a4b4c29512d1247e030891e8b9b0e9c2e643c587420f122e5c3a70b95173e1d385ce89230e94248448d874a1232247c3a5091d0f0e1d083c2878f0e841e34963852a258a18cc2ef0631019601e806480c700f403143d787520f5a1eac3a907a917861d785e089470eb425143eb85e60faa18bc2ef062d0c6e177831a89430eb4250432f85e20cba195c2f10655178e1d785e2865b0bc4196499f875a267a208c68d08221322565ca130cc52b2622e8a44958f18dc194851a94330ca450c4ac58aca19ea365c6cb010526ae07c800713561b62561c3df0c351a9e353800695830b3c14f4abf8b7e19f255ec53d0a8622fa55dc5f10bee16ec13d891c957308f41264ab788a2197a55ac2fd066d2ace32082cf0cc12ac617e84fe8d6f08341b386b70e092abe3208aac93af275c0a94aad88a2198a555c4e303812aa61678a9f14892a9e312851c8d47001c0ea86a30ef21bd254fc45908920b3c15080d3018a0fbc16786410c36198414f81b50ace239252eca9f14b92a962e2820c953f04c454f8a1e851f0a3c1438096953f112454f4aa3824a0b0a3b0c00709ba1ad43918760954308f40e04a9f859e190415f82c1141a0a7c0d980b502c2034c477c125000e23bc37242e188f619fa16fc2e101220b7a399c3670b961ccc3bd876c953b106c1e784c48e2f1c5c3b886f095370e5c1cc825095330b643314a97882e103208ec06102392a5631586270af92a4e31d865e95230e341cb860e951f16942884a8d859e23fa545c3db07be03e2544c48b09122472543ca5f07e92a1623d84ae9507138c28746eb8dd6020a199c4af06661012540c6350d2129fe26f86370a4929f626f863714f716dc2924a7981060644375c6c50ef21baa53bc5a503ce144253ac0cd141929ce2ee868888230ec42db85f48817102c310841094e318dc194841094df02ec4f246cb8ee21b2a536c3c104f617d2535c1c304550c76177831c94d3153c2eb861094cf04c423c4a658ba616643074a638c6a125c20a897d0d152986276861a94bf18641f884fa94bb1f2452dc2d911bd29662208a1e8a17079c26f850a94af16dc33e4a558c5e1032489c5b71225294e3f78a51840a222a486c90d0a8e14c43fc490d921a1faa347c0d1139d1a36347861d0d19293e3318a4d8c2e0fd2525c37908e929261dd85f6948f155428349b980ba26e2522c63b0cc5290e26f8a30948311ec20643e187c211f42024a3f8c7619fa51ec069033e055a51dc7790d46001a393c7770e4d28e612d85f2946f114450f46bd8eee1af24e5c6670cbe0a744e54a35907e1144519c6410cbd28c631985d70a3528be31984e70c6101ce1cc8072945b190422b866294570b54426473b8e760d9a514c441144f15fc3394a25858e0a82511c3bd0679288622886410596198a50fc2cf12a528763158524943703340824a1980c20d5a50bc4d709b2239250ac45107ed284e30b83f6942303bc07588f2941f07341514a0d859e0a82505c2fd13e528261dd833e940f0bdc2bf850e91b709fc46d8082940b060425a46c78d8e020a4eac4d10a312746326802f11491aae0e689ae81cb05ac097402f8c9a00bc35589d10c520ab415980e50fc225d606f82ba91ab01c412946ab8c9a00bc3ff884d0d5621dc431889712ea193c4ea88d504de09e4466881b0b4e0f2c03881bd04a209a4306854f13b3081446448d593a2276415589d50c9a218c327889711aa21344ba881b00e2055c4fdc17105d527664e889d50c9a218c3cf8629055e036c07189fa93ab193407287e0922b0b2447a40e58c9a00bc3ff884d0592218c44b8975093223342d380e511ea22ea468c0830e7a1de43624499859208fe13c82e6805f1934431889712ea27443558877047e00bc461423f8b5a07ac4ec402f91a209bc326823f0f82213401787e100d70b2448a402f8c9a2134468826f005e070c4e88863112e25d43cf864f0c52189415980db01c6006c17581c1093216cc03548d1805e070c3268863112e25d446887e1103627062d989d291a319343558877109a00bc0e1823f0f82083c44a817f018e04140778041004208ac2ad8553119a2324175820b04fa242211fc64d13a21e7c431862911a101ae131823e805f19340358535119a00bc40d495f830e0bb2072c699138100be32686ab10ee156c431889712ea0f2c2d389d10f3e193c31481e312be0a3446882b30cd2274c126860d005e09a40728015048101ae326884d13a2218c44b89750f3e18a4035857f1036078c46882b30f8228043f0849913a901ae326884d13a2218c44b89750f3e18a427c84d5103616cc0f188d105661f0405d806a9407114c1fb49fb8036077440d49cf87b60fda355c64d109a1934431889712ea1aac46185ad13a218a431289cf0ffe07ac284850f055a0e5411182551035273e3268863112e25d435588c30b5a274431489fb139e0b9c16487e11036037c4ffc1f1056527ee312826f103607c412a89f9872a143a4e7c64d041e274435588c3057618a44e782ac93cf152428449cf83e2206a39bc0c713cd1aae29d86aa8e6b)) (q (ReplayFast.packedGroup 6 0x1b2c3aa8b8317492ea609e83f6974f0f74091844b170e10ba5d2c64701e219fc5d1cb8709192e8645981f110212e7e3238b7715762e4e082804313892aee5aa8b830c8e2ddc5b786c70dc61b1438e85430536060455d83df158b049416d82c095772d545bb83f7089e12b42548abb158a1d3a58bcb171726033441a8b9f10392e4e0178b93144a20d45cfc6950d2620ac4188b9d831a2b625cdc17705d12e66440869911192e5e13882e697272e4c40e4b95909a1a4c4244b93854607344018b8f10892e4640d88c3171f16bc3394b798a862d5436386b317021a9c395804f07760cfc19e83df01da0be41938b790c352c5e3238b77162e033406589c51716207258bc64717062c5c0248b0f020a0624075867f170e207415181c5039603c4353875109192c5e5c1864716ee2c5c500867f0cfa08145c380eb040207f458986c70b761b8c5c6c12515e52c5e40e864716ee2c5a5c5c27703120baa5c4c74f0eaa12344e7838512812e1e1ee842507ed2e165b886a696d32d545b44b7b885a2dea5c1c64702c619fa5c0c6c50d8e1c9435383df07ee0fe41c2830a96ff057c33f4b7d8dd6065a5bdc0b511dd2de626b874e96ef0e9c1d2867a96eb191c5b9c4870cfd2dc60e384d514be186a591c5f70be60edc5914b6f8c8e170c33e4b6996da2d5c5b489ee96db071c0e786a707be186c27883f896d72d5c27f8b6986061d3a4c7c98f0a1d2d763f78b5c96cf1fbc0a8815712d201c40368765052e04ac15980170492193c3394b658b6e14725b1c1ef05692d860668a2496bf16244fb4b5d801e006400b876496b7084427d4b59896617b43404b578b02134c27c4b5587ba110c1fb4b538bea12ac3404b518b7616042f94a47861e291a5a7c30f0a96141a5a6c0911697021c1494b498c9e166c339481f801e207a57ec83d15f92d1e292888a968b0f6c59a4ad1801e2b4256fc5a90b3e16cc338888f0ca22b7c00b801900352d0e1e6861296830c7c2db851a967f0f1459ec6a50e792bfe4128afe967715dc2f04b3985fa0cfa59bc18d02fe1f5a59ac0c714052cce3238976966307d44e64b2f8c8e2afa596c0c501a62392595c2fd09f52ca635a8b278886113c39d4b25877a0ecc5884b238b761d3a590c31f066d2c7e17387a505920ab40ee81ef055e1e8406d877c963b1acc3958324963714fc58cc2fd13dd2c5e15181cb13892c562d486749627020c365870f0dce08dc09282c4962311fc243891c961f01240c58104961b013c2a2821e943b28742094acf95be2b3a585c80b102e169c56d4b09819a0a8c40581cd0cea19c4409864f0ca216b456dc00f15b52c1e13d821e960b005c3b84b0387be0fda580c8250cea19c42cb85a70ca22bfe00c8017001e1e4257ec019002e003c3cf4afb8ce2194433a85b30b3e20f456f80190fd12be633f8af7885a0492386c1250e1a08da57ac42d024a1234374875a95e7191c33e82c504be15c4578c0830ee6172a577c2950f552bb6315851a95af2b7c56b4aeb904e258c3bf8ae9852e036c1574ae7876e2472572c40b081a00fc1f283e700320bca571c57115c3001c387823695bf19c433a864f0ca216cc0074add82ae054c06d812e95b7005c00c875e927702d4092893b01f12b6613c82ea95af19c433a864f0ca216cc56ac01915a7005c3be4ad18032005c3bb499188f626424e1c04f13852b3e33886750c9e19442d9881f8032207a4e2c20113892b3621688ee938b07f450849a785fe0ff2482c3a3120a0c9a4c3c2c90f89218e286850907260c62430c6330bba146a42fc8b30a7a1fd242ec7ed11e5216e13a85831239216631d8a3f05d20b9c331815f084a123405086cf0eb5215e2ee84e50af92156205840d0c6e0cb2429c4c7098a0f3c34d485189a6186a427c4d50c3520de3338661089a117c31e89f68a3f147c30f8522903f005c3bf4805947623c437a89f70b1a07523f4c0170f3d006e3cd801a8f971e5440f47ab8f3a20123bec77d0f551e7e3c387e88f231e143e5477f8f2221523bdc7930ef51de63cc87788eef1dfc3bb47718f2e1dc23b5c79f0ed51d963c087648ebf1e0c3af475d8f161d723c7c03706311e261d589a686f71e3c1bd47238f1a1c8a178c03f05e10cbe1d5832e86570eac195432d87560cb23acc78f0eb10c9e1d18326864b0e8c192432387460c8a1bdc78906f5006600c837a801f003c1bd4017802e0dea00dc85f0035207e42c801a900b218400d47ab8f56006a3f4c83700351f2e40f801a8ef7215c00d477990ba006a3bbc7cb00351dc642d801a8ed7218c00d47658fd2006a3afc80500351d76427801a8eb3214c00d472390a2006a1bac37500350bc6178801a85e70bcc00d436b86d6006a177c2ef00350bd617a801a8d6b1c8c35a47218e461c8238dc7230e351c4639187108e0b1c8c38246fd8e461bf2379c7230de51ba639186e88dbf1c8c36f46c38e461b0a35fc7230d7d0d9e3ac836681071d6404140078eb2001a3a6c7590e991d0e3ac87428eaf1d643ab46af8ee21aba37cc7710df113763bb84dc8e031ddc38046f78eee1bda36dc7770db51b563bb86d48e571ddc39546c98ef61b223a7c77b130d1a9e3bd86a68e8f1dec3b246d38ef61b4a362c7790d891ce63bc876a8e0f1de438346e18ef21b82366c7790e9d13763af84dc8d931d7426e43e38e8e) (ReplayFast.packedGroup 6 0x19c4327865115be2c2a5efc5a10b5a2c164478019001e005c00d4887917e221c2d38019001e2c125b4cb69178b16a45e24b93879e13225b4c8170b42204a584c7dd0b421f6255dc41510811d1e5db87470176033406380cb15761f1c33a8157073619c4583c64f0ca22bfa55dc0bb0a86191c5bb86710c520acc0e189c501fe2c1a3a3c64716ee2dbc3a38b830d8e1b3c3ad8abb16d2191c5bb87471726063458486749577191c5bb8b8316de1d1c367875b0d8e2aec5b4cb770cfe19f45c3848d0b760f6c5b44abb8c8e2ddc3a38b93031a2aea57dcafb10052c265ef881d0b5e2c225efc81d141e21125dbc02f0ce12c8e13c8802963f071c27c439d80921c7a0ebc1d7073a1ea256ac7b10c9e194456a47e9830a12d2303c5f716460f04363439d8fd2191c5db87bd0d321edc33f87a50b5224543d0839d0176055c0a8806d00e2047c30387a7058e0b02303c7b112d219cc5ef877c873b1a643db89150f4216a451287a7073a19cc137864f0ca21ec45698b910c0e055a569c1dd13a600621cec5a90ce6194432786290d321edc3d882eb163e061c25487a107fa0bdc1ce815712d2181e56983c8873b1ec45c882ab003201c44e9860707392ede3f486470cee1ec43d785e504f21a7c252867d05ce16ec3d282c705921e9c3d08bb701762f9c0ab89690792193c3288ad3806201c45694bb785ce0b2432382eb16fe19fc5c38bb717da12341ef875317df1b6c07c4bed970e0fdc58bcbb917691fa63d787c1005e1a5434987a90f6e1ef413c8b1717d61e843f480bb17ce1e9c16389af018a034c5cb82ed038a1a9c0c786c697cf2f9c33947e98f5209e42a18beb162e1ebc5aa87e90ce615fc4d485f70be60edc13086c70dc61d3c092864917d12fae164895e97cf0f240ab82490f492e4606d80e30ef92e1635388f10d8e16f44fb47e9944e1fa258bc17b15b11fa62a182790bee0f7c1fb84ad15b1075e58b81d70176031c05f80cb0fd22e145c883c917ce1a643ee888f102e055c0a8896900e207bc124801b0ce604ac327801697cf220c45b87d71022055c2d4896900e207bc33987cb17bf193c5f34bdb843e040c1754b918176150c5f1804904f62f6a5c2c02f17a6150c4928279179a2e440ab867307922e14124839b0062026403a4b918fae1a543f04b858ce60f242bf81c30bee17cc58683a104c21b1c36280830e7a1dcc1e1835f0d4e07fc2e747e9818e02ec5c88b850f9220f41e48bdf1006055c018867312d201c432786510fd12fa62b882c497cf194400b4be584ba19f25f1c64716ee27125f0c44309612e163238b7716ea19dc25280bf018e063434f867f17162b64175847f04e21b1c3718125170a14cc5794b858c8e2ddc06580bf01762e14339862905760aba5c2c5a10b52204c5c286c69723031c05d802f172219cc5efc7c90792200c5eec24902ad2f5614b82b2890312042584b91805e031c05d8b9d172214f45ea804904ee2f6e10f8bd983860f225c8cb9107912f5605d80c7017e032c0178b9d031a19cc1e4857f03862f5430a8b9116e213fc47883f306060bf43a08bd7878a12d25c8cb910ce52f5633983c90afe13e45c8cbd517221a4c40b4bd583e209240ab87d887930aec15a41d7962e0f240eb8049161e249438fc1890209075e38f8bd303ae2496492884c97a72f44466869911752f4634a8693116d075e2a18279179a075c5e7c3a1074e17d25e6c17715b1075e2a18279005e075c339857f0bee2ec61c0837f07f9075e2a1802f15b205fc0eb83dd17620ff413c854316f227120ebc17f04f200bc1fb83f917620d9432584290ce615fc2f981d7178f097c16241d796f200bc14d86c501061bd45e3877305fa2c342e781ff03ad2f2e51385f6976309e45d88bc988c61d2c36585bd0d612f1e339873d0afe0f0c2fb4bc58b5e22fa5e1c18d17792f060218104958b0bcc17a86308e3f2d5414d8ac500fe05e44f0810502c603a40b08043096612c4229844f0e3e0bac13c8721878a1d0439f88f10e9e192411a82c48e3f1c7c324873b0e421ad416d81b705791c7e16282c117821cec11a82db000e1c7a5e0c72105b515ce2b9861a977f1cec35286b50e4a213c1854ac5958a06345c98bbd87420e942594ac5853620ec5ca820115892eee13085f49763289c2f94b79808600a410f4ac596aa1b1c56286170c922da65dc874e958b1b1c362871d0a862da45bc86e316aa2ec4021810503022b125d8c1fd0d4d2e261db844f095d2de6002800116f10f263238b7717060f2433f867d171628045c38b8917622ecc2e485c7176e12343a886e30e9e2ee41ef8b8c97730fdc1c283f8976f0f6c4a083f7070a2ed6358874b08c52ece5c386c50d961d243aa848d07b625041fb838508c52ec65c5864716ee2eae0c68b929713191c5bb86770bca2dbc2dd869f0d8e1b2c2528b8887930f245878bab0e8f012408280a301422c3c5c185430bee17d410f85650362191c0758b9f0e8e2db4353802907fa0e242c94b9f8ea22e921e4cb9f07922eae421869910910f263238b7717262d545c1864716ee0a6c0c08bab0cfe19f425485c904be0fdc1ef8af3057e049437083c897572e0c3238b770d8e1b8c0c08b5517560f7c0928baf8c8e2ddc5d6c20515e52eae5aa8b7707ee186c22784a90e9e15b433d4b9f973e2e0c3238b7716de))) (q (q (ReplayFast.packedGroup 6 0x2d544848003004603c41fc83fd06461864227820d0e9e289e2dc851890af289c4d4441184ea3032043c08711461efc42b8410970f304c4194411810e10444254b3d867e21d22dac20103fa191c33f8b8701d62ebc50886c70d96010c3718755020a04940c08ba48ae708dc16144638c520aca208c0870f7e228c2da8b611066104423180bb17b201f403b8177180a303c4608573119e191c5ba867f117211ec5dd84c88ae7206406387df0176055c0388151023e09bc2f2857311722eec2648a65092a2fea2b9c0cb017e22442b986150c2e19243258c1511e2071c27d8303167a301a5ecc7bf019602fc05d8b611066224460180bb0f7e2f645ed4c039812305a5d5c1890d65118e04387bf08c605dc6028b6d842e0412231c08711461efc44884630c8e19f413086470cfe28041ce8bab1765118e04388a30f7e16d42088b6110661e744498891119e300c45c8b6d1182118c12b827100d61f7c40c85a503e22e141e484c901b6038c1e783cd0f56304618c8a8288c7228c3df8b61106623044488c11003a010c082817f0fbe118c1378c0f1032036c2d281f10f56274c27189010a1e30762aa831888c7010c082817f0002000c1ce86cf18321b143a48b7907f20ff41ee846306be2c4a608c8910f7e0e744e24b6d9122300c45c88cf073a2d84419879d11262eec2648b6d04ae09c403587df170a20625ddc3b1079e21d40278b38970b126c24a809700d22b725b6c8910d9e1b1c3978c1916da2c6c43a83cf099211ec24b88af07b6101419284d10c3510463df88cb04f201ac3ef8bcd16c220cc4488b85017602fc065815102ae3044460881900d22e7445c8411119e2dbc5dd44118f7e032c05f82790f3a224c4488411012e095c5ddcb8b1815104624d816908212e163df88cb04f201ac3ef8b61106622445dd88c1170a20625ddc2011775306e02181cf043d2eee1ce8bcd0d9e2eec60cc6170c92192c5dc873a97770e745e686c716da2eea600c06d007516d604387bf114616d442bc84b0a7a230429988c709be150c46585271032240441980cd0a7a230429988c709be150c46585271032240451288328e4306c410f45b5810e228c2da884b0f7e300439080bb018e1f7c0a88157019a20cc0ac807700fa1e744498177181e230440c807100d201b404b88571706233a42bc819023e031c3ef80cb017e232c44988910d2e22e42b986390c2a185c324864b182a23c40d781c70f5613e40ff812b002e15fc463823b10ad30563a089f7180e113c1fa4573819602fc5b888f10e1615ca603c30305fa0fcc5eb4573858a08dc2b584d30ae60fc427b472180ee232c4488b83119e1a5c45c817916aa058c07489e1020a058425884b300860e043904c0582ee0baa600c7bf18021efc6038c05017602fc0658c15182f303c4604c159122212c604c27704e2302a602c8cb112230146044c1392022062604c89111721a5c42588cf073a09c43238a01176619fa603cc091182301c608c0bb181f303c1e44c079196301c3df4c0f83e22062604c8cb0f7e224460480bf0196303c45c86971096233c3238b8b0cfa09846054c0f8f7e212c606c18d05d5302e36786b311e213540e38b7109f6192432583030e7530264658c079122301c45c86971096233c035839d0c8e19fc33e82611765301e4488c059096300e5878baa8b6b021c3df88a30b6a30064198b61109516d604385b510312ffe0e1821e8b6b021c2da884a97fb02fc0658bf796e223c25b5cb5716d616243a74bc98eda173a2dac0870f7e09e403587df0b6a23045c2c1f117ed2d2e2c4858109ea1cec35a83df161b02fc1fc45b589d6021c3df88a304f201ac3ef85e50d361a842528bcd112622442da8b0d08460f745dd81c30792038c06d87ab169600643298b84969701c44e988d502a6098c5a5812e977709e410f810105d523462f985f704c223441e14b8583860f2405d80e301b60fe43d584f509d208f42f985b70af92c3613c8b8516ae2c3410f8049179216243a7873f0d8e0f0c5dd4bc98be62dac13086c6970b09e40e181cf038e0f2405d839d170a16242c084f50d4a0ff43a48462970b17cc2fb8bb117922c0c5c24bfb9126006400780170f5516d62f28bfb0b6a0e6c0ab80e301b61eac0ebc29503ba075a5fdc79d17ee09240ee81ef02ae036c1bb4bf78792038c06d87ab159f0a540ebc2bb0559021e0eb87b3010e21ec567880c810f021c29e85470a66150c44e8869113e22842d084df169e2fda5fcc5b7158d2fde5a4867315d7194440f4087810e209c5758997107e0b1c47e4aeb904e20fc3a3c279058e0b9a043c29b0e8e19cc3278651103e021c4cb883f031a2804175880d0fa609bc03889d302ae07bc1558aea810f2034339864f0ca220fc2f280870fa605fc56c4087903e21ec038815702a6036c071812f0efe0244043829315a51d1e3a3889d0b5e20323a3c80d0e8e22942bf88790b5222845fb883e903f21ec40f4bf796de09e434f82eb171617dc25281770d8a1cf45fb8b0d09fe0dfc1e14bf7839e27123a3c6950d2620fc44d8b9d1141075e0eb874715af1ec456b87a495ab194432787b1001e2b523a3c1d70e8d2b7e2d0866c8e8f1d1c56f4bf58c9e194457e488797be221a5f9c3cd099105f6024817d02092b7e56f867497e31944585cb0b17cf16a42d98b0495bf) (ReplayFast.packedGroup 6 0xb2c16884510892116441d88030f92210c5ed82731092107c2da884c883f1e1c41e841f0b321bb41d883cf1072013c19f82f705fa21140f884e10a1d1bb62648a65050e2e1220fc6ed0992131c1d883cf079a107c41c8afd0c6a013c19e83e5063e104a376c49509362bf40388adc84e7190433082cb0cbe1164401844917b61144168883b0dda09ca5b3c49716cd30de2288a44981f0e1c0dd4129800604a460787b2986b0c1c0e789ee986718b42718b91056530c614b877c981f1ea416587af0c822e5c330866308a20e2422487b715761ef434b87c10cfa0ba4173856516fe09dc48e4abb979a1ea2094c00302522aec43c8827181e0b3c3208a0d053e287c33080bd019207141c488f113ee10a41604b9f907e0b3c5cb8b9b1846283414f86c7017a03245cf4c0f907e0b3c43c8641181e226c61888a10d2e229433e8565134930c61678c1f8c82160c3304c0f831a0a8417680bd019209dc1388b9b053e302e3638b9f838a1a9a55dc641157614dc4cd86610cc620c44118451071211244158697103a20d45cb8b9b184619f42b2891c957714dc4cd8bbb103914de16582cf103904a600185370252228443c8641107e0b2c5cb8b9b1846198433186cf07122aec39d8445084a226c34b8a3f11492aee41f82cb0c8219842b2867d114a1a5c47e889a8377163c1b38768832f0acc14b8295003504a63208c17109220ec09486610cc61174228838908921f244218697109a065c39d8853017e032c1f786b50c3606ec15f48538e9e303a0cbc57f0b0a200c42281f10792036c0718c1f0f3d04a641d88490c82195c16888030f922e7c32e8c29108a16142c6812910861a5c4268197017602fc0658b7102a21ad408f873b07ba0fd421782fd08f6122441c8abb10a5065e1fb83fd07ba0f7c183873b032e1ad4024872101420412094c57f0f0e20f441d8849094a1a7433b8c2b017602fc065815702a201a403680710252025c12b8c0b0092062c25a80a50e42087c35a84f50e7630be1ee83f4981730ac06580bf181605e4616c163096104a6094812715fa1e7c2e98653047a13a42be4c2b96aa273c58789e90e9e1cfc3a883c5096a12bc0bc8490985307c41e480bb01b6038c60284e30f3d2e7e40182d110762124320865f08a2112422c88430d2e21345ed85b5970616d43a78b9e832f1d3c3a8873b0de62e0c0cb89e1020a19fc021848d07b625040768bbe97b720ec05d80bf01960fcc5ed8c2783e20f222dac7c9107621242da8049020a0284051821f0386309c42285a50792036c071879f09c6240c28483ed0aaa0cfc41c4c2789a626c2612c3ed0c3516d65c185b49843171c33e4c178c820b2c5cb86610cc6117422883890892305c5cd8c21123a308e13b818905d930861d38881111a19f434b8894982f15fc32085650b0a19f460b8c211846233440d87e103e20f2406d80e3183e1daa611c6970fba205c0f883c901b6038c567801a98431f5c4088ba1116e0f2460a80e3183f138c28785090c0a15544e98318982f22fc4598697118514de0018bcd0a6e20fa604c1b50c3526ee2dd867c8a6f190429b89bb0cc611746048844982b1f5c06d80e30f9530264018c090f91303e5c18b9e9807013c19e4bdb908a2c7c60742738c82197c2248c130b7a300c13945bd88b2162c32f44db87420e942574273820a01244f082730e9e1cfc60a4273820a01244f0827309b608d42ba85bd17b61b1439e8c158786085c2fb4bdb82c20b12139c1050092010c4f08bdb04e62e04074816114761cf41e18be90be11bb6376827304f605745be4c038c82161c32f8451089211646018c1387420e9c2f84c03963e300c05f80cb07e6303e27b84d311c9300e6018b1f89aa2c7a29bc2d110061f2429b8c0983e2301e1e480db01c62b3c3cf46ed8bee17cc051815d0dd930162bf865d13ca143a29bc80310760b4432088450b0e197c2248459180a0f240e181ef03ba13e45ab853709fe1e7c30c8307015a2efa602c7c901b6038c0eb879e8ddb065c5be86ed0b7a1d3a601c9e1020a010c0248bdb04e6086c27c8b5709fe186448e80e9177d2f6e2fb85f307861d0439f873d11e21d3c07485bd0d892f6626f854b0a112f36165823e97770b2c13c8641179a0bb40c48b970cc2198c2c5858308922f3c48e4ba590122472481c3c90a1e02ec481485d910a2472001c08700061fc43d187fd10ba2e9404387a30fe21ff4001885d0a6a1fdc5dd867496cf1054263485d8fce1ff43f78b670d3221725b3cb6716c21f925b3c7fd0ff614d43fb87ed17b219dc323869f094a2dbc33f867d140217ac3e182eb180a06245d987e301762d9a5ecc02f0ce62eee2d787e2975f0f943184ba58ff619d433885a70b2e19445ae400380061ff433a86710c9e19445ae85b30fc5000e00187f0931b07c43f140038f461ff43f780030d321f9c42ec7f516c2063450087e505d61f0c13787e316ce16a406d80e30ce61d94327865115a5000e00187e690af241419e471f8c6e2632001c7a30ffa2d843f280030176031c3e18b670fc5000e3fd87fd0fda000c33b864716de2e0c500869f0cfe12945d9841193461c7a001c7ff005e1a543fa885701de10440c6810516aa1fb436386cb0d9e1d5460c8003008a0eec39a84b3089e12443a783db01da217426d861a80071acc380872b0d8e)) (q (ReplayFast.packedGroup 6 0x1ac43aa849090b709f42c5885a98cf08040fe88f298cb11442584c638b0a071c4724c61817e032c3534c5f86fe247262ccc5905cd31762228c5b8c7e198a62cc211053d315e13b818f05d91216242847d1239315622083f698a7073427f4c5184ea216c48e863d0cc1313e2e185bb123931360f2806d04aa092c2bc8240989714a42df89d4989311043314c478c2a197a622c6710c0219ca621c1c30565310633986250a1130fe1dd84b2987b0b4c1744c3b895617d261ccabf0c2a1462619c5ed15ce190c33e4c2d85d61a044bb817b031e170c2dd8645123a181c5738389095d302e60585069847190c6114c2b87b61012614c27505d52d7e2c08b5e984f1a043218b109847191448e4c1b89ca18c260bc6450cf52b9e1e08ae69823086c0824b2d8886113c5964c0b80720c622a2c3bb0a8a17d2603c453139d2ff60668a0e97ef1684337894b0c4a141a5edc4df0a412f3623d885492c3155c4b04bbb82f60ba2148c1d105450a261488288974b072c6054b9f86462e4e39589f696db161c4704add87fa2d5417c891c959f07c45474abb85fa14fc554c4f70c320fd2551c4e312011ba615f82c10ad60494374873a94cb031c0bf89e0946f112433149d7855e0ad414b829503e207d43af48e38fb6038c567474b81b60aca2e0c56d0c35123e2fb85f307820edc2e043e987d20a5c318406b80d6000c471848f0e961eca247c48f0f4e150c3de85470f5a149c29987bb0a7a1ee451b87b7079e0b3c3d786410f4a16944eb8aa90f81275e4eb8aa2891f150c55d86ed0c8214cc2a3853d0a4e14dc5b68b931336198433188231042207441583890892308c5cb8b9b123a1b3c36385650ad61cbc3ad86e30cfa2994192848f106a101456e8b6710512e4e4cd882c96db14dc5574abb94ea20c2471c06b0a8614cc29e852711c62274450889f09be24044064a9f872a055a534c0bb1281238e03585430a6614f429388e30f721eec3de84df12021e924ebc697155a1eda471c00300d614f42a385330a86275c3208a9f16da198c29e85470a66150c40b89d708a2112422c88e30afe19042a38527157629a441c884d10860f3c5c989130c1129a63208c23172e2e6c5d28a6910352aee2bf85330a8e14f42938abb102a18cc26f8b858bae14725b6c00300d6150c54f8c171005238e29e85470a66150c4eb88e295bb1a5c453886d116a0ca45214a9f8a7a151c299854313ae190429386ed0cc61984228844908b215fc3b48a9f15ba221455d81bb14d2230a56ec1f1184e240454784df09c600dc567c7db01b61de255dc52710de22f442f83cf1547175c3044a9f982e21144238a1f89be24023b4c8bf10e61da446249d78596211441c88471092200c2d2876983e22f622b9c3df07f101ae001806b0ae61ecc3d787a7153e287a2b9c06b000615cc3a5c879173e209a2b9c5370c82266c37686630cc2208c40e844908b2308c5cb8b9b15ba2472035c00300d615ca384c15d185915ce3d987a905961904331845908921bb43d0866115761ef42b9815b0f5e2e5c48e827705cd056e0ad82e88ae715fc3d482cb0c8216143dc87a503e2309c61985090a1e038c2aa831900e2275a155c7090eda172a094c2ab04a901ae0948003107e2f3441f82cb1736308c5cb86410cc2198c2b9806a8b1f038c06d877e80d7227441f8b9b10f2308c5cb80830ed20e24406858f06ca01ac05d8c2680d721e46118b9b172e1b2c3a58aa308c205fc5b6806a954706345b682ec8ae721e4041870f07120b2c3208585123a109c214884f0ae5159e2b3861a8ddb1904168891082b7056c16046e184ba1cca20fc4d309ed09ce43988ad137e2312094c0030c8204a413986ed0dc2198c16582d110921f244018c29108a16142c6841f08460f741fa83f705fa02ec41c815702a201c408f8afd085e11ec5c9884308fe11f442688410c6a174c3298686883f20ec4fb8aa3083e2ff402483fd020a13d4050821e883f20ec39d871b13ee200c48e82831836107c05f8bf6883f212441d8b83109a30ac20f884295472b3c05f80cb15452b3e1fb8c3507be2a8e0fd88f094c30e9c1d184cf09be14644444853866e2192370c00308b21124228845d04e61bb432081290dc2298441d88490f92210c401884d154606ec4fb8bfd10a52a8e2bf85650b0a19ec422847b03e2309c26480db01c60f3c1e68c110f3d29a62b2867c94c31904534865d18462e5c5cd8b8514c129a61d3867d112929865cd8b9718461164224891c8dc3000c228845d04e61bb409486e110921f24421841f1005240e4fb84d511e11b8632e8c23172e2e6c37084590892117432e864110122b745d246e18cba308c5cb8b9b15461164224845d0dda19045c286e101760fcc613885d123a0e841d1888d0f9e0cdc1e4815710ca070c12383cf129e29a444446e18afe24743e78a6110ba163c0f8876307921b8438380db01c61c8c0d784e3046e240a530ca6107da27bc0e18ace94c329841fc4acf8792036c0718acf0e452e16224845d0cba19041b18add8ace15ac36586e714ca186a551c4590892114422e865d0afe190444086cb123a1b9c2b5858511662e841e48c1509c6240e4818a6587be2a8a376c6411776161c42288030dda198c1688c290f911bb65dd88030b0e21140f8845d0b6b301c3e442738006190409486610cbe) (ReplayFast.packedGroup 6 0xdcc20d88670a0a0ed42bf867312562a26314810b05590ed644782790a860e7c2fb85f301460ed42e185bb151219fc3228d268a0b223c10785e5168e31cc33985050ac10dce0b8806b841e01aa1b4c37106e60da4220847115a204e40bf89cf0f62351c43f4d339126193404a8093075a0ebc102888b0c6634ca6a8c747111d353e69b8c2d10fd352667589f69a77120c48c4d3581c20ad2529c171000529460f58960911f294c69a888f07520ebc306880b051a1fbc6398a5094a720f469d88931a92294a6a5c4710ce935261d48d35075e223c34c860f04de0dc41b983ad06d20bac1738171099211c41648ad094a7223c69d8893107a34d44058d49104a294c6a588970c9a3536349866e9a97223c4418d351a9619bc3028371012a0dcc1b4891516662b4443f80df1a6e25a43f7824103c609326a5c3ab075a352a529c88f110634d41d583a9075a0ebc3d8818d05d609bc3078693112e294c6a5c6270c3a18e44bb841310fd294e44783a91a6a0ebc44187b1031a0bac137860f0d26225c33984410962220c241887f07560eb452984210815294e2a7855b14a5352641e8d3b1126220c43d8d4b1a9200ba6a5cd3b112634d43378883107a223c69d88930d26225c6a4c39f1a8b2dd44d78a25058e191c160802505ce0ba405881b29a7720f469d8883059635126a3c3ab075a105c2054d45873e351444b863b05ce19fc33e89a5148a0ba42b2825d071210945bf80a11239351669a888f07520ebc34b8d250c1d34ee69d883c9a87063c3674d4188a234fe17e8a4e9a77190469d4d3d85960b9a69dc2cb155a21ea67bc1e519ed2d1e30e862507560ebc1028b469a730eac1d786250c3a149269bc3ab075a0ebc1028d31111534d6405888f0afe0dc45f38ce311c220f2699c2dd0d2134c631b8a1c9a5f15fc4704d2d88e611ac00c4d2b81be0ad2694c539039e0c1c6864d2782ba2472692c26f05cd348e16a8c369a431fc429e889c9483290433f4d1f818a1a9a5a9cb5305d534760578c669a370b5462c4d19838613e268bc83104f21f9268ac7f504f222da688c59d1a21344e2d9859f003134462d880189a1f20c455f882e9a1b161c27f4d0b8cde0e5c338492b92560aca511c04d1445292e1b78a4a9a1316bc32886729a0f156418c4c95819a0a4464a82a29a0b032c61a4d03817e2c0a623cc47193a13e405d81c305692ede2388bb6973f2e7c28c4d01865a104a094c145025133fe133824a99fb14ec67dc2fd193133e62cb867499ef01b412a4cf581061dca60ec50f0a120e4460e4cf38b2a1422678c317007533be2cb866e99db0f9c20644458c76326c4d286630b1a111448e4ceb839607144784ce9892e105c26346eb8dd6064a673c1dd03de1eaa672c5db0c15338e2d5859917f5338629a85f498670e846194c7387560ebc28f4c2d890630b2628c27d18a115d61d0857491a32f3c4684bb3874a2eca489c6371225123e5e7848e97db0e945f64b25874a2c92627c3a7189d2b9e1d08ae6890b0e942424a89874a2a225d3c64b174d2c461d28b10973f0e945cf4c4d8a9231ca4dcc00d1899021e107808692e726e44b94a2d85a228b263ac5ab18e928de31f8a369573167455c4a0b8a5a282a637c63518dd279e26f89e68e970a5c3a54b4f89be2d3a523c5a3148d31e62a78c7898ff168463f4b9181be2e425f3c59f17cd2f7e2cd8bde90c313944304adb90162b6a3c4c03f0f110cbe01f832e865b00fc1964ab983be2ae20a4c11f02920946162823304a1336e44b800f19b5289e1ee83df0d6a1cbc39d8323144d2cae268852d1655337e2cf866e99bb15fc3334cdb912e006400b876a8aeb17bc2ba461f8c3e14225cfc48308fe2e7a4dcc5591371336631c867299af193c66ac59b0cdd32560e48c94865700fc1954cd38c5e1022668c0c713e1333e273851c999b0ef40c784b486030bec18088e49997120c4bb8617080933264cf8412887f11a421f4cc7852e036c158491386522b1c4898408998b172433e4cc38c762afa660c1db03d21daa65fc77b12930a544a44cbd81c61e7a65dc4410ce132e62db851e996f161c3dc4b7396e61b1a65ac4d10a5213e2659c587152532c62c38ab6995f0a5c3cf457595ce17b42ba41b3831e0afc0d9825911e532b636586e7123a049432482c0995716844a5866f0c4a143a654c18d13c1329e28e83470a492a6631d845715313296016831c99470b64169884a95a31f445684baf85aa08fa4dbc165136d148e31b85530652148a50ac451142a327430b8c05155927e632a8635175d0e6e1cd89f8928f07844a34ca18032005c007837b05322b1264fc59915713276509865e817b073405e82a2993718f42c2866099330fe464bc61909ed325627a8b4b07ba0fe2223c44708fe12c2649c3bb095d240e269890298b7161c333444d889a316a648c2d9053d323e09c813f0969323651d87250611322e16988de92af1a4c3198956990b07240e88c84991303041504c87839223c2642c2a101821a9a641c64d0d2619c2640c1cd050131fe2a4896c943f152450f4c7d88e6169c3394c7b84aa092c2cc824098f317442728ac698ef1744272851c98eb0a344e94c7389be16940f3850898e3027404f85f6861b008c1864a438a92290a637c4970d2e1a1a636c321080919961fa86170cc931ae146860a98d3)))) (q (q (q (ReplayFast.packedGroup 6 0x348c3ef4e0185ae114c5224dff875636ba6fec3d90c2e0b842094dfb8cfa33142e28b109bf318bc6fbc41308f637426fac4a905d137ce3bf8963101937c668588b70b2e11ac69c4def8b4a37b614782549bd7028c53c4de985ce0ba413b86ea9bcf0b2c61b4de59b361ff461b87f09bc7308c30d4de19aba237a6efc6730ce2168434f4ddb91021fd46ed87d71bbb0b4c6448db51b732e5c6dc4ddb8fea220407d81311bb1026e04d86ea9bb3191c163808b172e056c37580a105cd375e2398cda9bab18746c3409585d602542598277167d017e01e805e985b09e42a18c2c9ba716842aa85089ba3191c33f4dcf8b5e2a0a6e6c3af02d2053a6e5c1e103ea1e7a516ca2d109537260f787ca95930b5c5644daf85d2061c6d787d29b8f036407089150eed37163e581ef1021370e51088a49b8318ec4de889905962ab26dfc77b03de203a6dec4530d1d36ee4f488448f2303743c84db985d236de0b981830d6536d6675829e9b670b1c4154db1890630aa58ec3a31639332e0c7817b172e203c4048b1d19952e4e2418977199627d425786430c8a0c941bf8b9288af115c16b8a449b5f30dc3ef4dad830e022a6c8cd91171d36ae22989f11b26030c06781c711e136a6359827105d536466c88da7872236226d2c4411b0f361c3384da38d0209846114da1966622ba6cecd9d0fe1367e59988289b3b21e4323808b135e289416082e7039635fa6c3c6731b0b16a434f42a5935e289417381cb1b0906ce16381b305ce0ba43f686471b0d06ce0d981cb01a60a924b7c96f1001366e3f282d50ff93666323867c9b2f0b1c40041b385420a7c06281cd0c8e022c44281b305cd36561638790965b073417e84fb1b262c6c26984d51659364e17e8a8713d1364663f869f1265363e63f859b0d3e19ba6c6c17b09612dc6165853710651b4606a8b7114761b426c5c2c70fc9362663f85a1063200e44f34d87944a26bc06280d30365361606281b29b07055c01d8473062d306e3278c1a9b03070c4d74d7f816206ca6bec0370a1935ce00780191ae5209624b8d670bba2092674c6530caa0062412c4970d2a24f420583e5007e1ec4674846d001e2092591c57f0b5e2c8c2fb4a738ca629ca6bdc655093a1a426bcc39108e931ae2a88c6a9aef195424e86869aeb15942e74c0181ba30024b2c1e712c935ce00b877c9ae309d41734d6f801e005c00c877091af1f0c46b87e29adb20442cf8d389ad7177c3c441b382f606ca02fc05f012d151613c85449ad315943704cb9863e32e26b3c64d0d2a1a1a553c5d70aa22a9a3c4c5250f1214726b2c541066d2a9e5538c6e9ac717742728ca69ac3177427285248a6f0a6c16385371095357e41f82d51145357616382cd0f91356e163883e9ab30e4433a4d578b36143a6aac46b0ce5354e1f386309aa30c9c19b4d4f882a132a6a3c00f002e00643bd4d39802e003c00c87ca9a5b151c29e886e9a4f0f142574d13802e006400787789a2316843374cbb8aaa219a655c6950d2e232a518c54f1461328e00c875c9943241419d4bf788f632ec2584ae58a8e150c4394ad38d262b7a540c32d081128ae2cf881a936f226c23887d2929722ec23887e0921f19c42cf88ed88d6207a475c8ed10e9235e235859f16b9225e26f81e70a19224e25a8425092100ae0158d2c911f00ac689488b80563442441c02b136d21fe0158caa90f700ac650486780562fda144c02b051120f60158ad2801f00ac00740178056005a412c02b15c900660158018851f00ac147480b8056252a3e8c02b11d51ec6015890e812f00ac04b47598056235a200c8c705aa211a1d7c14f02ae10dc09743ad92de200a1d5cca30fbe0b543e443a99456233a1cfc03307360c621b8cb69103216944654369901a2e3c44e409589620e0425940938b5219ca045c2c705d100ae1b4809501260ea41d6883d0116209469c82dd1016078c1b8826f073e1f441648a01122a0ba43d8888302e20adc262802b05690e7e1b481e3073e224c04a874b13721d644b182b70f6203c41d5887f112e27445404371811620941b4883d1a72202c0f1839f11260dc404982e705d60b240b887d10e9604bc0a880df0f6221ec0c688830756349c5db43ab911e0da41d583af165e191c445867f10ce21fc07884010f62186c15b84cf11b2188c2924d39901621ec1cf8893111e351c0178b2f1a72222a6a3c88f0756025404983ad075e353c316862305ba1a4444b85251a8d353e045882506d2078c43d8441111e025404982b301760b744e7887f1502225c4338d47965e222a540c3ad075e2a02693c695112d1fa60c7835184fa0baa084c18f04fa0bb2045c83d144a26bc163888f05ce09f413a8d2680c70f043f4402b86d2022c113822900560d4408480629a6f1ad43974d3383d234d21cfc39f10791fbe00386fb03a50e7e165839e86d30da43f7439f911e0e7c32086610b160b04173815b0cc610a46284d3183d60ab2693c025073e0ba4057815d11e706c44794c738b16199a1b4c83d06d20b2c447823f10792ea6071806d02a9117e2c5845f0ccd2d1e22e8a9290cf0eac1d683af1a610da61b4883c8a0b060425843b582722ea21b9c0c505410da64498d51104a34cc44b83691106223c13c8543073e353a1b4c87b111e09e4175817105ce081444583a9075a0da42628d3710fe) (ReplayFast.packedGroup 6 0x2e242e54407907e20ec087810b083218dc41c8547080e18b414b82950f3e191c1008b75003a19f40fe85b70a4a0c7c51186cf18ce2dcc5618e610ada2c9a203c547107e101c422892d10060acc31b81c303ba364c3cf844108a20f9c05c812b02ae212c60d807115f924b67378802880f27fc40141119bf2144c49687f102220ffc5c983310839044615c892d0fe237e4088810f02161fcc20c86370fd6101c31686290c5e0a9c6fb86470cfe19f423d85b704c2104c28e831f0a4e310c3fb82fd13422c9419b4c439cae1f8a203c92d0fe610643f582b91bf2042c20385130fda1fc43fb853b1886360e17e84ff1b2613ec1c484430c2a134c26a89f70cfa0984380820c880f24b43f987f11bf20ae4087810b1caa30dc3fe82b303ea0784203492d925a0ffc20e8d831bf139be0f782b29ccb0f6c7328e6d860e0fd2732c1fd01ea1abc36b80d5139d397e07a8c669a3b34741fb4d838a260cc45c98879090619fc30b8c2d080a1a04450831f0b6e153c28f4ccb93fe20325c9cdb112ee0e8c19286430c8a2e4c394844f0e9d24b66fc82b9125a0a9c14a82970222043c0858ccb1cbe22643bf84191b06203272fc6230c5a397c20e86470cfa329e2db8ca69cbf0a9c088810f021610647288df71b07360c21b4df7852a0a5c317862305e237da6c1c06d1b0539466968e59100e397c3238213042219fc728833e99970a9c14a82970c5a0444087810b199610642a589cd0ef5332e14a82970c52332c3bf880d1caf364421b4ccb89d618a46658c3705ce09e41b889e70d3e205c49988ca99970a5414b86291996364421b82cb0f55332e40388090ebe0074165820116ea07f440c8ddf0882333473086c6925b37e415c8e570a26042c07d892d1cca107443e833118ae0ba40bd8ccb172e0acc359896903de1b6c734c77b015a03e2732c513021e042c07d84191a5a2e5c17482e71776063c13c89051cca21a473584ab042e0cf2732cb970a260ba40c78bbb05ce09e461b8e6b074a144c4828d2d0566070c72f81ef03ba3994734875c9ccb35e473288c09cd719fc3408643074e2bc2496c10b01f624b420e889911520cc4159887d0386398c13b8271101e37440f781dd090e1dec734c6b3015a2fba733c30709f5398e29e82eb043e05ec0c782010d661af4029801f803e30d2496c10f021603ec20c892c9af30bf419b833b0956129c175821b1b2510de0368157029e00ec21b8d78925b34b431b8131056624b443c88691cc620340ee8dd10efe11fc24380ad07ce390c05c831f023e288c3238201058a19f40fe85711625398e1598e5b83de2032496c2b31a5a396c73181dd1ba2121c733875d015a0f9c05c811f0c8e0804162867d03fa03e42b8892d046d399e1d281c31cca393416588c09ccb121c0e185131cca110425484a702ae0bac124807104ee09c433989050c9e194419b82fd1add399631b8ccd1b261dc41f380b91836047c0958d6f0c8e0804162837d0cfa15c45884e638386397a730c6a707be02bc1fb4e5f9a5a204c40488071cb2397672684fb0c2a19fa72dc2b3038634b401881ef02ae11044098d93100d396640982fd100d347626d84b102f6063c68e4e579caa042c4ff82b303ea0784407810f0216203461b84071031395608589ff056607d40f0880f021e042c2038e5385962062203c63709be191c33e85b714fe101c17886311836194400b84730b5a055c33a839518fe1a7a728c4ab05d53936243847f05fa13ec6c9861509a6113c254867d0e9e0bac13082770d8d37e66fc83ff090610741988e4d11121fe4423889f0cfe2e4c61686430c8a113c3408e4f84021cca726ce4d1bf1392e2418e4a9c9b120c1028e4b8fe239166d885170d0137e615c810f02163914455889f08320cb4438890d1bf2392c45e8e4d0c3a0acc0e18ab11b2615fc22084510ce6231a726c2fd1bfa0fd4220845102a2231c4cf84130566189c0e186730afe2ac26fcc6231bf1392e4ff88149c8b3914724ce49083208143f94e49840a1faa722c2b902160cc4722841c9c8f07d40f087649b97372c1594e459c8a188c15981c31c8e08143f88b2b0fed391e1028e409c8b0cc41968e45040a1fc43fb853105fa13446fe84fb14160fd40e1857f0882114449587fc9c8b37e44ff82b303ea07843af8e4387ce332405c4e4193fe1f8a71fc3dd0921045e05d8116974b2e5c5d24c01862607cc6004e3d830e114c39a4e3b916e2cbc45a4e399bce20ca702ce05113138de01e81189c6b20a4719c87d1a8938c600783189bb7376c4214e2f84660702700c7db113e38044634e27922a389a152c2a5105d38b61ed833313e938ae3f287ed1a89389e3e387cf1a8936766ce88269b23364449942a59112191c1524dad9b5a389a6c8cd910d3d38a60e681ba9b8322bc70087d49b4337046d04d9d9ab63672713c4571065361622086710ce636144004e25814a12ca711cc891b6925be419896f186d38862208dde9bc337843e44e1f9096387629b8c369c37291c57e42a5858e0a941744e1988fe2f82045c8850116289270bc4530fc1385616482c70f8d384e15a81db03d21f2a708c1db03d21dfa707c2b503b607a43bd4e0d913224643ea4e0b81c20ac2704c719050135fe59988988117009416386470582022c6bf82e69c0f36b43e94e059052348c4574e038f8e)) (q (ReplayFast.packedGroup 6 0x9c0c281751cbd0bfe41f87c908a620e42a38daf103a0bfc1de818513e212ac591884505fa364c649c213067d2c8e41c854713e208144238dc509be1a7c4248b23100607c453e86750a1e03841c8831893e319fc1028681095e324c32186450766393a1dec83f10720bfc229883b096212d439a8487077a21246e2884513e238060618c6685ff033c17f892e9b8b168424387871076081442389e71b1207d40f0836b015a319a6d7cde1107d36b60888dad122a1f0a6a1c17b1a8536b60888dc51bfe38340c38bbd1b5a36bc56c82eb05ae232c13b88a31032246424384831b5222bc20c88750a8e08146d58e01143e2302706c0fb0f8e1f4c3ef863b08a226f451f867d1b8211fc24387c508321f342a38ccd040a39cc7388e010fb237f650f87dc9b8b04446e283ff090610741988e2510f21f4c0c38deb95b219fc3218645012937160888dc5083a21f444c87d50662114c0c38dfd15b222b41758e0d096a153c137827704e2121c1d8880f0d9e16a43a2860d078a16dc1bf8dd9949a19f26e2c915040a1f6c20c8e2701f61f146e2810b01b203844b187769b8b1f342a387d30f9e0a6c53e87d91ce611046c386290c7239d4159492d8fe626f43fe4445890e0b2c1008c570889044649688430fea2204088813101f637146ec882a9b8b037c15a8ae9055e0a546e24b2d89aa134c594492d925a1f9c3f88b2d1b7f379c3fe4b2d925a36fc20e83ff0fd61fc43f6811101f637ac06f82b5055e070c3148b2d0fee394629d82fd1c6b253c6c14deb925a38ac3f34dbf8fe20cc420c87f31c962e4a596c7eb0fe21f9c3f68ddf088211cc2358b5d0b3619bc34f8d890ff20824105899e94ff12c46f584ae925b29fc088892d01be0ad457482af052a2bc63cf81ef100529fe088892d01be2bc453f84190662037c7128ae9055e0ad414a8dbe94ff037c20e8a7f15e32ba415782b5052a396c3bf4a7f81be0abc15a8df703ea07bc728492d81f62bc441d881d107e081453f8331083224b44204a7f84020814423883f107604c420e88390c6e151c59688451bf2212c31d8451156e28fc33e87090aca16dc5928a7f096a0c7c5118a789bf320ec41f88390a8e2cb44228205108e137c40185af1b2218e4328864f0cfa2bf42db84730a3a19d42a4869e95e337e42898af10662106471a88791132120c33f8c2d0c86191407b80950402063c7354e35883238d269bcd37064938d61988513172638d2578caf11b3939e619d8337042e12b41754e77999a1c24482833b066e085c1d982eb184612ac33f4af195e2151c6224b41839a0bf45078d9309f60314069844f088618545bb890295e337e45a0813101f635e4411896f104220cc31d8451156e28fc33e8ccd1ce615fc23f84870aca20b47388831037615244f3837d15e225b2738c63b0b7a313a6bcc53718b12d065a08c459caa20825a0cdf9083a18dc09880fb1ce206cc41688011ce611046228d870c4a18e433f867d168235e2622c82d104615842d48b01188a181431c8b0713a639d633f81c31c9939ce17e8d9313d20fd40e381cf07be1abc36b80d49ce337e420e863709be395472b85491b1231f431c8e6596ca19f272bc69f1a2e20c417383bb1b2e2c8c6c8867508e62c1a72ac2c718b139260c786cf18462c9c257837f07e938961028b929bfb39244554df9943a363e102889e97b70814444882f10e22cb445e4af183e60c6250ec2050549267e66687090d8e1acc73086db000203e2088c1110fea0ae410288b5133e217c2a188b7143e20424cfc0fb0216044444d82b9021e267c20c88a70fea210c0988881143a22e451f848b153f08041658de8943b03ec20c88a715e21fd410288b507b6220450e86230c3a0acc0e18bdb116608040fe88e70b6e147c18f8405091219e430d856d1aaa1ccc2f2869f153d355618189f519930e2427f48e78d0219f424486150c8613ec07a830711cd2f6e6ef844108e611ac5ed4a1d8fea081445a83db1439329e69c857f1aa92f6e69c89f505ee363a578c7f51086081445a88810262149c2a7854b0d3e345445b88b305d62a7c45c863b0b0e19f45bf85f70b862bb605186ea953f081445a83db02620a6c50e861d0ce211047324a1d8c8e186c33e84cf194d267e20e87f51086226c4368547040a22d40988a1d133e0c7c54f88b90c7619f42db8e550c6e137c28e4a9f90da210c44d8a9f116629f44084a9f8a8e220417e8e24933f18dc6fe899f117218ec51f867d08f616dc5768412933f18dc436889b133e2f6c45982fd07ea11046648670933f18dc436889b0d3e2a7c45982fd07ea11040a8899f082618ac313851b0bf619ca54fcd8918fe11cc54f4a1d883a1fd4421889b10da151c10288b5143a0c7c6e88af1117237e472ac8b305fa0cec165821705cd37e645c85491a2a34f2578c8b50fea21b42a3889b1102191c100867d1022058c53e88b30ac20bf42f289a1133a2bc253ec9ff0c52364250ec63714fa22e431d8a3f0cfa11ec2db8a1c94fb18dc4368a7d1166158417e8df894fb191c53e867c9c4b0cec4ce8dd10402058c10b86eb05d537e66fe83f508823114664c1510c4e3322203c59f002e003c3ae4111857237e4289811110761f9c41f8407083a2104198892d9b620c94394872b0ede24b2621c0a11c4924b624189770d02190c322874f0402) (ReplayFast.packedGroup 6 0x2d8e31783e7102225a46e482b2868727fc40840b782ea1fd43ca8811040a22d41a180bb016e2d8c50788b296c716bc5b189bf17b20fac0ef81f306e90d0e0ba87f510860d0c35588b2868705d43fa8205116a204414d82b90c4218ac08885af16c6152c4b68521068604625b1c6271b212d065e6867e937b20cc4de88289607120c33f86170c86191407b84050d0212cc130851707732b9c2e587330eea0ee4367473187061cc2579c63b148a37d433f4a99989e308c33e4a898d0219fc3228c4e943b1a0433f85c31712308a4f8cb5905d5271e0628b02925b0bdc42bc05b00751116070801a876703845b142ff8a7e39ca0d9cdb119721a020c2c597161505d608881b30fce111441f8453026220ec0ba847b08fe120c4208a7b040a211c31b8a7119da20e417f884b0c7630dc55b8a990cfa207440185650766061409c8dba830b137c6e581f1017628520bac4530cfe12c425786170c8619140c2817507ea080462f444583661f9c088883f01f61114422853d1ba211ec2438483108208144238a7110722d0473982fd094e0cdc19f804d04022412222c7c9107e03ec222847b0906210453d892d10ae387c4e3485788f6120c420892d14f6215c4e3c81d01be372a496c78707ce21544aa88ab840a211a42bc483108211ec102884714e218dc6fc4445907628fc33f884b0c7208046ef84410e1229fa1a0c2eb1232111c25a8487054b096c10bc0a5010630cc70441b3922a044407d81b30f861f4c10b8dff1c061f7c31d8451137a28fc33e8dc1040a11ec23f84870f8a1f6c53887cd0a8e39cc66687d91ce237f210bc1b30fa61f0c10b87d509060bec1524217822206cc3e187d301f60ffc10287db042e1f6429e834108f6121c53888570f990d0629e867f0c72185430b82e11a3a11046c387c4842f06cc07d87c30fa60ffc10287db137e271c3e641b3842e06cc3f887f30906392c496867f0ff22e4c31c83311c5a1a0419584410b6e19c4339851f0c021a7a0d9c2171b42085c6bf82170366037c07d8445054a120c10288a9115614f44f882b30c5a188c14b8295143a1dec323886b00b619f440785b700da149428e8341007527c629e8483090e0e940e18e4d1cc609dc13886cb101e1b744b481ef1cd10a9633f82050d02185430b86430c8a0e9c10082a5115214f41708d1d164e113c66942a58d020e9c33f86450c86389461682a51c59111607d82fb0906081445589f110d61ca440742fb8d020e9c17d42178366085c3f88dbf0fda037c0888657088a1fdc6e8847b14f60acc0e1894f0ff229c4579494f89a214ac23f894f05fa0c0c5cf867d157e17145444b9f8c8619e45cf4af38fd614ec6c148718cae16fc54444458fda037c08882fb08f611147238a7b0565111606f82971c810bee33f86810c72185c32186451bbe098422084af09620fd41bf8d430e750b860e78e66842f06cc06f811105c221e46c7821711460bec44e8445147d0bee4518637147e11ec52a8cca842f0ffc6c786370a2621e408888711a422274323867f08f629c4205840d10d20c7c1ec8a23090e080410b8e7705f62c44611885090e3037c4df8a7d10190b8608882e1040a2bcc6e8887108f629c2579c3ff01f637444f88de710e927c624382050a8e215a438cde7118d0b8607d81b301be04444f882e10662374423d83a5090e29c44388a7b8c462952438c205117a0acc0e188711cc60f9c05c827704f2047c5794871902a25a40f7877885c303ec06f829b05c218dc4388dd108f6201c4b4840b081a00fc31783e71cde0bca438cd2d01f60ffc1028a1d1ba1215e1d2885685c334b410288bd065a21c473988150882361c6ea86270c720b8420449f1840a037c08889f1137e20544ff8b651bed27c61ff80df01f627c453e8807040a271e2a389c7143b0e942438857840207f44cf82178952129c1758277042e215a4f8c205065a21c44e3847b0815271e33f89f10c7238820d9c1b3138e1fb43f887f30906392c5c9867f0c861914716868104c2113c59387331a8630fa4e3c1b31caa367a152c44f0e6506ce0d98de503660a946bc8e38854b209c68d88a2836738ac08882051b3a06cc1528637065229c44aa847b0c5629ec34041b39b3a287469680fb17b618dc62281b3180220b4312863905fa39cc33e89c71cf13116432882110de31640e68a0f1cc60314069827705c6319c2438dea980334b407d81b3105a36147394a1d943a39544134a1d840a28744df82a496cb016c6004a1d988a36b450e84730b5a18dc26f8ddf0cea18e434f867d0a922d926d6c547143a362472a8e5699a71ccc6a18ad8951326b44a783030e610ef63118cd2812b19fc34086170c8619142e485bf012a05ec7244111877a210c3fa81110fae226c4408ddd1056204456488b915120cc420c88a7040a22d4192848b0e5222cc42f8dab908632844408dab186a397a6d5cca1019e3802650c27703060baa394c54b09be259a192c20507b619fc2028639064a361c0fe87290882398406789ce95131074421889b11020ffc4368547040a22d44088ddd10562a2445982fd0c8e0b24100815b05ce09dc10b8ca0951336440f88a8914f90ef60888dad0fce1f2441f83bd16471bb442543b38a8e114c25a8735076627dc6d581ba877b20fc3e4845310760bfc20c884109060f6c4fa84b107ee))) (q (q (ReplayFast.packedGroup 6 0x27562a9855b1c75115e03b889b1086220407d82c708ad0ac614b80d9056108c60f480591a4a08c24c1c9390f9525be0dc861a8e0b13846ab4517914e220407d86470cfa2e0c1308b410fae0b2417482c11b6e04845f7445785ce0ba4150825b0142057406886ea86830adc1a044478a76268220ec54d0a1901f63638c85053d01de05b807700fa20fc45184570fa62bcc16a8175904e2904406407d80ee02dc03e884b14fe260a03ec41d14ae01f41a18dc11742381203ec3ff041e03ec37c817500fa38e415b89d500c22a7c228844682eb083c07d81750e0a25bc28b8061153e11440454a9f8fbe037c08c441d883a295c4258a7f94b6267a52bc187187a114c10780fb011526f605d82b4883b10744c1c7c91c3e24a440e80df056a078c401441d80fa260c20e8331179a2e7c4de8dc114830adc4f8498388321c144c189d493e3078c69549d59c72078c15a80bb01b2037c07087770fbe1f344a3845113d21f624c1c2b71c711c163e2896f0a2e037c15a896f03d6070c10787051ca630da382c6f910ea39444604517856e25ba03ecd2300f905d6691881880fb22446a24077816e01dc41f8b7310f235144134077816e01f44cf807d02ea01da1f5c52b13a906ce29d8d9280ef20ec05b820f01f601dc2418dbd1b6225dc07b868107d606cc28b864304c220e4293884714fe153459388450e0a360c17dc1b1041901de41d80b701f6210440182fb1306114c06889c7054624bc01480769307200c41d87c9130621143578077018a0f7c2b982a309e22646323861a85f706c41048a57108e27c441c407d80fa02dc14d820f01f6022c2298343056e24e44a482fb0eee1f540f48b6285f72d045d0408b8df20d0c223407d82ea195c05b820f01f6022c1a18801153e11042298dd50f8e1e5441688291046264459386df0dfa01f407c8a8b000a000405781d307f20bf441082fb08f6253c52042fb88861a0413082fa80fb110c03e848705f5264632184d30cfe264430d4a9f9046083c223cbdb143a2a7c0c38447054b0bac15284b4948329c44174a1d890e363210bc2eb096a097410b49f18aa606b2045c08b1c660d0e37c848316062e7c07b8db10d02063c1908261143a39aa17dc6810df22c9c17d871b1a8616fc1758c4305010bee22786810df22c9c3998d4313e1022e1ff8175016e03ec1a182fb011630042208dd51b0e189c31c8a4098031be44e3870901f201dc36e82070d962f6e0c782eb014a12d2045c0d301160a8a357c0d3052105d605b86af02ea209c5b9c2b7129224e43bf8e111a6905d635780b702ea267e494881d0683252449c8d330f3d05d65b986af016e05d420e8331173e20a415b8ba103c6258c6e382b482eb2dcc05b8175056e078c5b141758df21abc05b820f02ea1f1c0c38453068105d620c86af10420ffc37c8b73016e083c07d8795105a0bf40ba88e78a760bf437c864716ea19fc33e81b104c226844cf8b25164e0cfc4d186ce8f2b16bc0f3879508d611cc58388e715fd2dce5b9841d06622f365cf880e97430adc06f8ae91c1d2e7e2418e4517252dce35780b710020adc4a48b6303d237dc15780d90ebd2d8e15682b501c237da5a0c0df056e23ec15a81e91bed23ee15b88fa965b0adc6984a9f8df22a7c1fb8617151619f436e82610d952a7e37c80af01f21b6436e86d30d96035413080271bb11abe357883f10bf21e46a246af868602dc42f86af083a21041f58db08d5f20ec05b80fb07fe106441c8a5714d2211417e81c903a201dc2b9c0c50ae501de35a86af0d4e1b7407c807d00ee1c245b98a7d8c862c9a534c9831bc1295e41d82a301a2034c06287c91306211429d82fd1b262cb427d49838b5e079c3ca846b08e62bf432788e789c224cc4b0869e90bf1be46a2408b83a2022a37cc3a7074a1a0217dc20f09d616bc0f382fb0362217c1508bbb01a6031407c81d50df21b7242fc29d0f2a11044e3870907fa03e40148e610db10bee10782a301a603143ca844109b61c2417d80f908fe1b6436e8d1f040e1b2c0c782eb042e12d23cacc410cea155c34f43eb89061a040d98517130506ce24186810366145c4234343900620246a241758a7638d2088c7d7182a2ba46e482b4816f05d444d88430fea220408880fb016e22e468d882b147e0d0c453848b15922a7a1a1c811147e11ec10288b50c6e33b456487d701be0c9653d82b3081607bc0ee82f0816f05d43fa889b040a22d408880b707d620ac1a188b310be1e54453881111ce02ec06f89eb064a1f5a473c1750fea229c40883db040a22d410081fd11ce0cc452b83259b56122c1924a5782ea20444b488430fea220408887d70c8e19fc30d80f701ea12242698b1304ee268c175821f02e2070c08a874b00b61f2a473c8a710da0cac17e89f5088237546c386250c72295c29247958f2a2554219c64716810d0e44d84eb09be0d0c4538811174216bc394850f14fa0bdc534434389be13ac1a18811174219443278a1f0b5e143c69c869f1ab10fae0ba8dda816f05d444d83d90c4e02dc05d881118aa361a1a1c9bf1b22204205bc175016e20ac313862107b218bc31580fb11021fd4421889b040a22d41a188b310be2d8c45388111b0e0acc2208433038608040fe89f507ee0fac473830705fa02b42db886d11e21abc28e86d70a9e035468a8db705d5) (ReplayFast.packedGroup 6 0x361c33e862517f1299670c89ad129e12cc34085650e611e564158e1910460a9650e82a482cb20ac0c6882305d2059410e882d05fa14ec27d89ef09aa134c06580bf165108763ca8d9682cb06cc416879510010256372802110560634532816501762784082882115b220c44158ad7089e110432b8c0d043a20046c38625160e0254523882c95af2c6c532cb3514ca34ec48c83d9104220a423d871f0357081441740959046303456b809504e209dc4108b93105e20a42a78ac70b6e309c33e416580421f1c41586e5031a01dc1078b1b08822d4c175820f0cae09bc40085a91b0e193c583800300e205540de8165011206aa58dc20f031a340c58d8b539a2e0baa58dc5e5031a287470c8823181a2f6c13886cb0dce04945d64923924620824c2c669010d1d162d386748dcb01dc37287bd00421e9c3db874516a61e8c3d78b610882114c56e87a10f722e4458d87bb0aa2139c1a18e510f6a26143d64b6181761ebc32b8bdb07ee0c1430b83db0f7219fc33e87b50366253c2db87ad0a461eea5a9c0770f461edc3d387af0116110456e87b916361eec5a98b61056624ac3148671068639442fd87b50a461eb25b0c1db03d21df25a9c0770f6e1ebc14b83431ca21ed43d686370652390a58dc657135a253c2bf8cd90cfd2b762d081eb0aae31023a2c7450176083c03b87b70dca1ef401087a70f5e195c56e84530f422e445a987b916361eb404a87bb1726153c27389850f692d4e15d894695bb02ec5aa87bd0f5e195c5ed83fd07ee185c30c867d060a1ee429e8d93012a0c0c27c8261153f1594399430581760fdc30b867f07fa0bdc50e87af09d631fc3dd8dfb198a0be45d88305096a2e040c381af17221e823a2c0770dca1ef401087a7041e01dc3db87af0cae1d143dc853d153e2b5e17e8e5c953f1eb404a87bb1726153c3da863706520aec290862d055d02564a780948e8b01dc3a246e58042179403b87b70d3e1b942208ad694d32b542d987a48dcb2f6c5348b5507ee0ff430b83db0cfa2afc54f87b50b6e1eec181838705f21ee437287ad09be1e8c2a98ac694d32f6c50e80bb14d21ee429a8a5f16ae0fd41818a8908fe2c446278b6094d31e9c0458745841e0f240f887a48dcb28742a1827916a617dc13085bb0a2e2b9a010c85f00ee1ea4421883f00422e7c42580cd0dca114431d883b156e19f45aa83fd0aca13d460746e588a22b722e4c6cf16221d1469340e78b662bf205ec5ad0ce5008642f8843107e01dc5e68b630b92114c3d480cd16aa21240e180bd0fce191c5ba867f100624dc25485a914d209340828845046600840e48c0111de0b1205ec843107e114c3e4844f0882070c14d80bd01ce200a2e4c0770f52210c066884903860fdc1fe8d030c2e0bdc014867d0cfe121c2e487e700aa060440189370b5229a412688450466072416288f10dca2d0202ac3fd096a041404f8bb1066a0f1402a86bf0e89172641d81cd161e33ac42286b318fe17244234c01958613c42b940e78f0e19cc328864f15fa01c446a89d304c6090400a800d01ce055c441815497df11cc2358afc96c7217c421883f00ee1ea456e844f088203345aa85e50d3e19d405e87e716662d8c42040bd8afe20ec05e88450b5e200a56ec0cd16aa20ec1fb89cf07b2185c420867f0cfa2afc23d84870b8616ec42383b9096a062c56e871f10712f3642f883f173f01dc4ed87a896c7191c597867f0cfa2a7c42384a90b6e148c082804b10712a7e33e8a9f0cfd171e2e389f696c309d45a947278e4e0c225accadf1b4e31fa5a0c3dd07be0492581c30307f92bce22783b709692a6661482eb1532121c5ac4a9f890e313a53fc47308d635ca52bc4e10a1128ae23989dd8b6619ca4ecc61711eb085c33e485f80ee217c3db8b61113523ce30b864317d9217e163885f133601dc3d78d448b370e1466445178c8a11fc33f40bd8a7a073415184ff09f2009c48180bd018a1eca22bc025015e115a03bc0771176213428b8dc3119d145e03b8517106a166c37fc2b7129224e46608d350ed5166e03b87ff00ee213445d88f30b3623d43f0459b80ee22ec42688a511e62eec62b802f0a2e20d444a80fb0262037c2cd88c30dfe21dc40d8d8712d21104235847319b6167c337869f14fe070c0f78a570ed609c405686cb0dba319c5458e6c8b3722940178ddf08d611cc66d859b09c219bc4ec869e91e701dc42688a50a2e20d44ee88cd1456230c479807713ba233442688bb005e145c41a80fb0262037c63e86ff10ee206c6c385a9088211ac66d8a7f0386295c13782e3096a0ec410288c90a9e17443064a7f8566188c10288c90a9e31da52bc8951cc51bfe03b853d005e145c07d86ff1ce528ae452802f109a377c47988a5005e11ac63e8cdb09c227664ec88770aaa240440d49d9866236244ec49dd80ee213401785e50d3e2756338866f1a1628ac66d846b11e70b243f046ff9b4a206a28bc077114a01dc42688bb112a27741508bbb053e034c062845785ce0ba4050825b11e501f60b9807c846316fc61c40b783b208aa03bc0771136210c05b845710560adc28b89d50dfe1f5c1648231056e25244c146ff856e037c49c8e128a2f191c440820f0a2e19fc33e83ff07b603d424485b704c20cac30d8515037215b445a820d0a3e1bfc293874f0d4e1b245dc80251aa9)) (q (ReplayFast.packedGroup 6 0xb9a488c2bf036e083247ac15d08ad23ce5cb82e902be37a218ec95b0639239e64b83fa90b724e404a47918d32155c2d087d10a0d1d5e06b87908c0701e40c945c78c7619f21e5c45b06060fd21a4c0e10eed0d0e3ec89f1102507a616b8910813b0f6c6364095812a078c0ed81e90ebd02563f181ef03ba1d92027c04f013a1fd433b8021105601dc3db881103c60d0c45c80951402191c077867d0cfe03c407581b104c2229c3f78349004a06245d94343809e19dc04e80770f6e220431d867d05962e6c522866105ce0ba4224885b060b02840dac25d11b905960c486c6813b19dc03b804f0f6e083c010882b1022280415d8110811707844c4404f8cee008403b809d009e1e9c045818d02ca02fc06583430fde0fbc0da8990811719dc03b8021009e1e9c0c6856d0eae0baa027c3cb0cee02746f3808b060a013c0c681c3056618a40b280bf01961be470c83430882113c1f78d870c8e377c30d890310250f2e04583050176059637c8164809f063402743438c8e0f2a0b2c18d1c320bac08289a30686113c32381650cfe121c152434394260f2a182c09d011619dc03b81c3041e0f2405d818d18223032045cde7013a070c33b802100ee1efc18287a30b8e022c15984410c520a5c14a892b1bbe19c43be83430f721a7c30088e70c0608ac02e87ac8b8f19dc03b8de70f7e0c1404e87a30b8e1e843d781c3004202ec5aa808b0882113c323867f095205943de87a518ea2b546c345c78cee0084229808a860b19dc03b809d0386379c3df820f07920c143d08b910176191c5ba867f0cfa1e942e384410952361c175864f0ca209bc447883c8b8f06bc5aa87af03862f6c1fe83f705ee00a41ef8dcf0d4e23c43dc86c70606171a182c0bb0f5e24bc0c38453194200a456c8a1d07ee1ef46d483df060a23c40e387b880570534235802b111e08f412948718fbe331c15a89490907120c3ef403380660c623cac9bd07f9027633b809c806b0ab41578ae9006a07743d5432587ce0c923b0c9ff0c5a24023abc27717c515b60658bc089fb1694309409d80ee025404e84fc8907038c3d5409d841e120c0c6809d0c7611441e5c67f08fe0e941e5409d831a083c027c891009e113c22186470cfa19fc1758165090e0a9404e8105019602fc1f7861b0372285c2b689030ec11cfe2c2865e8dcb163432f44fd80ee0254241818d0dca13f4229804e8dcb1ff43f6863b08a219fc23f83ca89fb13f4606827704e2191c33f804f089e2c6a27ec18d173a1ff43f6863b156e19fc2c5847f02c9120e51087be8797287447a43b98eae1c0a1ccca9b07322a4413481bc817b11cc05e40958dca280404a435f8c2e23cc5dc8da2842f2c5c5094095842e1b9403b80950cae204432380ef0cfa19fc0788261114e044415d81e30692062407e8bb2869311ec175826f06920acc05d810513462eca1a4c6230c5e29542098421068e0d24115411192c6044219cc21f04c2040c5d9422181b60882152c6f915ad0886071801a842f085c372818d0442013c70c86f908a6113c0b287dc84431794372818d05d601dc10b81a7012a195c027844108a6113c323867f0cfa129c12e800316362b7411089a30fb214ec59c42178dca0a9434f818d1c32013c220844f0ce219d4328864f0df20594585404f831a12d450e8bdb1c320bac37c86470cfa17b410b825d0672013c3ca43398df21b1c39f835f06fe2a641dc42a5812a0a9424186e5067208860c682eb04de1be42208add0886113c10785e50c8e19fc33e84870b6e097446e89a3020a02ec06580bf07e613f42f286290ca2193c15982af1616078c110880715b60f2c30644fd9b0e19cc409857f120613f219cc6e5012a0a94241844115ba083c2f28077066210840c682eb0df2191c33f89770cfa11ec24384a704ba23744d1810507e60cfc19c853b063e102c45444838dca0a94241820f0bca2f6c0c684b5143a386437c873f06fe27641fa44838dca06341528ccd143a1be410785e515ae0baa152c5e50dca063404a865700ee29943f682eb1c320a943f58a7d088221c423d84830fe61f8c5408d870fee189c4a7871f0ff12b5e3238be511b929f63f582eb04de38643f685e5143a12d45ed83b10e7e0dfc1c183f50c2e186433e84fd0b6e1fdc2d085550c190a96372818d14ca386417585e500ee0cc421082a5088221c423d84830fe61f8c6c38dd512f921c622784410fda1a0433f825d0c72190c3998ddf10e21fda152c7ed05491cfe1e2873f0e7a1d3c362864318412996372818d177a04c4175827104ee29942278ad7160e121c3678a7d0bca2c6e33e818d177a121c36586e71c322c446fd856d15862e32540cddf16921894313861d0ca22a042aa8a4712022b6a540c421100e21ac50f8a80960f2ef42f284b3078a1cf45ba86c495af1b945328dd1094e013c2a38ca907e60cfa532c18d05d609dc1388e19177a179450e84b50d8a1b1c39e864714ca0f141af837f15320ee433e4a9987fa07fc6304a65831a0bac027818d04ee1e5608280cb13890256010882b0dca063470c8823012a20c4579816585d609f454c4095804220ac3728095031a17940b287c7018e0876229892f020a008c02a4165804220ac37280950fca06340b287e51042156c2f2882b1046195c1748795088208744168a65105e2e4c4148d970c8e) (q (ReplayFast.packedGroup 6 0xe242128d68952f133c68c4a818d8a1cf41e34a3d89ae14624c4c2751311163e15a82ad052a163a4fdc4e119e5263e01c82ee931716a46a546e987121ba2479c2cb11e523be298852b10dd1e262c684f686bf27ec0014073800a0d7c03983510f1209d406580bf0df2284407781b70d8e1b8c3238af905891e2607e82ea86bf28040024073800a0d4437c804f094a01cc32b835e8bd71054538424783c62d242d78b291882088c41e423b801e006456241b99afa218a039c5e510b1017e02f8354800b01cc5c6804f094a179442c88ef0372091c36c8005153e191c16385ea800b2dbc02784a5171a001416386f905ce0ba413e815d0dd500162f2885900e6013c2528b8d11de06e412386d911f61be4238864716de19fc33e8d0f170611ec2db8a9b105a001413e82eb047615fc33986250c4e187454b878891f71be46cb840310011b6647d80df056e0a5c54042478bca216402784a5171a01cc47781b9034211c433b82df0c8e1f8c3c087ed16de19fc33e815f0b6e362c06f815702a225a451e806d023e1d94162874b024e08cc12341b98bca216403987a30f4a06e429785350f762a6c3dc41b98bca2164039804f094a2e3447787a50f4611c45b78b2f17061eec54d87b9037209f4175823b0afe19cc312861d0db123be3e787a10f86191c33f87c516de057c09682b703c60d2649c894906920ad2390c5250ef108c654d87d8837314d43d7800581061b3c36587030eb61b741188a8b041a00140d881b901f235546f146d98f5e2bb404d85f50b6e14742928553063e0cf43d6423b82ba026657685f680e72e3402784a50bca216433b820f04f20b7c102854304021be417382eb02e2057457686eb013617d42fb8099043e1c842db857f0386262c039812d08e21d1c0e1857f105e191c11d882d17b2263c41082f7067d08ee2778b530c361b64545412d9aba1f1a039c07308e2037c49540738bca1f6c3e289bd0c8e19fc23d812d08da19a42338ad109ca15f4119823b058a0a4c21680b504aa23bc00e8072825b24ac33980d901c2189431486510eee04b400981c102de08e404b498b931601aa123c24704da025a5c6c2c905d235c424c86f91b6e1c0459789118c8e24425c0c2c905cd2d8e0d887ee91cf0c0c2c488e6953f2a7c40042318b7e08c254dc54d15352a7e293852f0a6a2a7a5b0c15f1ba12d4e0e784ef15861a9a42dc85b0559057e17482e70142057a22bc29d08ad289e1ed8a2680fb0b4c03e48258c6e2092558c53b156128662a98a18967b077c6e745c989b61722548c63b1521209620b882495db0e8457648eb8d3223aa4ecc69913b11cc61d08730954f18d45534343856e0d0a46bc39711ad286620c8a18883b137c20e4b398c66358a44bc54d112d2ca62358d088eaf037c3ab4b1b8c6a35ea58bc6351aed29ce3198a72960f18cc6b0437189d60dc256ec5a919c52a7e416882f1537137c4b243fb8c320fea54cc7d9171e1f121e1c5f30bea0e0c1e14a8984fa060c1764a7d8afe17ca42cc8590672232c0788891151229f40658351009e129407780fd1852284436587550c8e06e46e8861b07ba1232544c351009e12940bf80c7185203c407786cb0eaa2e8c33f8a8908b6284a53ec351009e12941afc0ef06be29f2540c09505690ce642c833911eb20cc29b88f488f30bdc23c48f59122100e17482a111ea0a7a19cc33910b2232c3df82b708060b243ef894f81be0ad40f1881888071efc15b8891009e129417382e91ae209f440c81e31a561f7c0b98db70d961b6c3808755129e16fc2978231957e1a041188645080612324a7c20f0c8e2a2c4b7820c90b32a044468339041e0c16165863b0cfa013c252830505ce097442c43058c7628fc33e82e705d2122c182435183120d422f5c67d0bd60b9a1c6c63b0cfa253c330433986720e343fe874711952a463218645042d29f633e867f0b862eca10bc617042d0e3619c82d513360ce41c6888d0ff6377416a863b009e16f625288f2871b2ebc3f682d50c7629142de844905ce0ba45bf8c5086732a44465838d16de1ff44488339118209e4175818902ee05fc07d8833009e129440c81f10c8e0f2433f80bb17650ce62a1827905d606240bb817f009e1294323867d0cfe170c5d9833902ca071c630438d95221ff44658a7d118e19dc34d8a991182191c26f854304f20bac17387bf1122013c252867d0cfe2dfc2e1838d15da026c2fb821f0afe070c2878bd905ee2cf254cc6470a8609e4175817105ce1efc448804f094a19f433f8b7f0b8611ec1c6809b15da087c2fb84f5167a106c53884c7115e11e622089f4871b11ec0b88891094a04c409c813d1942273c36788af0eb6105c24684c70996108c1c68478952329f431d8a810ff60b2c5228b97134a11642248a9f0cf923ce479867e950318ec33e82cb05ce17a44d24a7d965e2992372c4590dc9299610287fa8d6f13dc20f84d50d6d05960bb816480fb0b9c174827d04ea01f2529c47114a529562d781f10d5224cc3e8850f0c9e194471848eb8cae23ac403864f0ca21aa450ec017001e328a50bc67519f22fc2203c807111e101a4dec9870d5227c433889bd0cdd27c6327865115a11aa623686a893b316a44c9867508da2b524dec59f08ce2b420afc15f0dd526260bb8baa89071f7c06d848292ef10b4399494f8bd2) (ReplayFast.packedGroup 6 0x6145b841ab85ae0a020c2c19303560b2442c82470aae0612123ce5315461d84165848283570b240c98e53041e064c42c80fb143e07c41e480bb073a06aa110c17113c106ae02784a50c8e0b2c33f88c702c633145d94193859201cc0278193058e20c40d587fb0fba11c40f584eb16d2205c339892b0c52088412388d883570b24027819300e603ec3ee84711692083c32b84eb010e05c45b4881705d607c4594826f079220f411041938b421a6433a8471140226f20c1c183030b0b2c3fe418383d60adc165887080670e54019417580e6057c2758175030a060c0c9888d1bba20c4173826f16d2205c0f8824d04662662099c13502660fda0c9cb9f02be05d40c98699035629542d087d103060b9c13783390a92081440a433996860c120d5c1850306057c0ba85a1173e1a6464586470cfa0b9c2db826f0c1615240d54305981614220c9c18302ea01cc0af8b9f03260c14418833100e613ac5b48817040a1da2182cb9f02be05d40c1819300e622346ee8184830706140f4807303061fec46f8831036b111440b4183830a05d4039815f173e06d43f68182836b1a642d0880b0f21064e34c8cba830b06145cf84a50e2d06160398b9f094a191c0c9417582be05d40c288910ffa206418288331bba06d2182c339143e081446341b5830a05d43fe8891173e12941824185959206d45cf84a5030906d631d8b770c7616f45cf417580e6083c0ba889105ce0ba405086470cfa2dfc0da41858c7601cc564819282eb18ec564820f00e62e7c252819282bf001c3d981850fe22dcc4138d5b000e057c3e98b9f02ea11c4252880d071a22844cb8b14871b001c0af8b9f10f21294173827516c105d600381850fe2057c3e987b3071a357c0ba438d800e228c31d818502be2e7c252838d032506160038645030a356c4134185800e20340af87d3173e122c238889d0a7a1ecc0d08879094a037c4b48157030a080403682790c8e1dfc1758b7f0e96026c5ff46458916001c0af87d3173e129417382791142265c4c5880c8917001c5cf815f10f21294451863b11e5057e00387b302be0b243f8889d16e621e4413807d03070b9c174818302e62b5a192c2b70ab625720afc007113a21e45cf880d02be228c24c8185894a22844cb89930d522baa0afcca10c760b5c3308c9b05d22e5c226858d02e62472003c007030a1f6403988bf173e057c34c8a8082bf001c5cf818511820b2c0af418580e6001c45f8b9f10262b244608699162a264c35484670c9e35ba003c073173e07a40038325030a191424586810d321b8416386f18d322762370c6d913791a0624587dd0db219e616388308917122c3fd4645830a2e7c25286f905ce0ba4050815d04b61baa245c6990fc6262c3e141858592001c0398184891320bc1948828888b0adc0f189631272111415a4325800e07a45cf83250912122c3fe87df103229045b8448b859612260af87fd0fbe22442018833056e253a0afc4a50c761be451f867d02be0b9a192c07305920612140c2d31065061637c82e705d2060c0b9825b11b9001e6cc8647000d04e634c898a800f14f410280730272073450786af04c207f40628a5f000e122209cc67f08f616dc5cf84a5027207a4140820500e60c940c288c510e620c43ee841b01be068423884c512f20d141a7851e864b14f410086f9040a01cc17e86f11342172c3b787750e560c9c4ce8b830d9d04e65cf81e9050214f437c84a51942081409c867d0d02185432282e102c6080436587551cbe123209cc1390a7a328437c80730c2a190c170820103fa172c3ba87730d9e03cc00341398b6e04e403984a50cfe11ec1928185091619e20c2c69911d6106c1e784cb098605c423382eb04de061233cc8c510e622b420d8a70891719fc65086f900e60f6c24583b505d609c404184898ee621442e543258a7a328437c8073172e0ba40b986cb01061d543b985cb06ca134c24682e11cbd0a061408d990dc20c9443a82051ba2106c3ef81a1118e0ce4252847b14e22a74457844108d211bc4fa8bfb0606158c24443259b32374425283310d561b8423d8679064a1bc4457432590321f7c3ce883301be0c92378c53d05fa19f44d0867f040a12244fa8d550702324a192c417064a10ca370c4a505961c5a301c449185d122637c80730912122c35886e10e661bc430182ea8e2f1be4182cb9705d205746f4428185920a0209cc53d194201cc17e813904e20c1430a8b5a860b14f437c867d0cfe26842e5877502c61b3a140cac90df208144638ca1067201cc2528b9705d20a040b8817310ea020c20d83cf0ee60c1423d867f0d02190c2e543058df229c426288af0882273c0678e5e85030b9c37c82050e2d07a60f48b9f00e61ef414087bf0f5e01cc18241e980e61ef45cf82810f5e2e7c25287bf0c7607a44794a8188e22c54409496b81a225aa4ecc7c708e22c0238bc27105fa328429e807305d236e40b9872b027a0c9c19b833b1502086c1c18ab0827b0bf44f5813b13e904e617382eb027204f41fe4185830a183a140c9d90f49057e12e815e832719f417382e904ba02845bf82810e2e064a5d5c01100121df24b8c69912e12e7e33b8077009e1eca4aec06112b92e6e105820914212e4e0f182ba971b11640dd4b538036077440b487390d201cc4394aeb8c9e2baa57cc9a5148a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d40228a16830b088c045404382ca010c16587d08203113c22183f30291010e0b28e5316e204c400189f11122010c45c818d01de03c417580eb010e04043fe856d1315040612d889101de1b1c07888af0c6a09bc45c820f03c623742f286a1008a31840d78185137226cc344404595e6096c07780830e061acc36380f116aa15d448e82350ae20112043c18d05d6000c5ed89a31886113c22181050922032c3a9875111e21b8c3a781b7024a1924162404382ca27c408087fd112203ec4c580cb00860414078817105c622bc04384110882150c5bc83fc820305945b88e5303c612944f88891026203bc07888af092e08ec0b8818905c603f4080821711f210444bc83c30e96276431a87ab06360a544f643c3892e21d41e185eb082a231c49e8515121527b62bf88d11182138c4fc888a8823232c655841091f3125c31a868b0d2232ac2db89790be615fc1e1874b063601b4071825102ae12f453d431b8f560a5418d43c3894a224443a83c30bd61cf4463820b0d890c6e198831b1506230417e833b07f20c7c47c423b82ca394c5b881e313e20bac13789ed1372096c07888af041e12943ce889102621d2c3d581af052a08ec4658351142f03bc04187030d661b1c0758c61041a011410b85b90a2a186c1ee8b1292f314bc2a08979118d27b60b28b711ca627c4175825b04de03c445784970c6a03bc0f1820f11221a2c3488cab0b6e26cc1a880830d8e1acc3818045035e0612022c72b01d603c463088f1041a0414022852f00460c8c4f6851893e30b2c0b249d980da038c6e648d18bee33f45d888d0937301b467f89b884771a5c11d49b380da26e4134824a93172e2c4e2431b85ee0c6c1fc84e307b218c2144c289051a004400480130ebd25fe5f38b0b0b2e205a386c693128910361f2849d081905fe44a89c482cb000c386889505d205fc0b240ed81da240a203c8070b66101a49ac9350c6125e62f5887491f30f64209470d91f21c32022c0450209085e324864b042d25762278b02871f18d44c08497071e059c6b3826b05b90e3e31a8981092e2d9c4748d67099217f41c783d68e1b1c3447e888102c9221e5ef88870b2e22fa4adc16705b91c36001870d0d2a2edc3e781648eb31a5c1e784971a9d135e23d809c887f28dc30a84d109ae198c5c68660808b012c0228b9a8477125c31a8c6f0bb60b743ac8169087e08ea4a7c9b300d5252e624806a8e1b1c3444881648823104424b86350f3a1a1c13585d305ba1d640b4894b087e2fea208c41112fd059607782e905ce03ac07e825b0312059436786e318320b040928b4108520fda21fc3e5087d1c3632080ef05820afc1738a370cc203ac12d81b70ad61c3211dc6870ba608ec4a5c46f17e524264a5867291e700bc33748eb92b616b44b648df8d262c52439c3c1096921c61ec8b34901714bc2a185410a6a1fe43f587f70e521f8a3b4c5470a6614f45e287688fb30acc5c982ae8fa30b243ef4791886219c238bc57b04d2178211dc37b04751bc634a8bb68dc30f741fb423b802e08ea354cbf70d151a063ef864588de22e22bac6cb0eaa2d540828491096630fc484802307f2185c30c85748b7b0e941c6448b946e2392222c87d1239104634b84970d1a175c24b861d0c4e298c680438d87460a96615887c84db2f0c440425181c639ba0a1c0e3158902e622c8c728007094405c82e902ee05fc17380a10006064c02784a50c8e19f433f825d0286059405f86e315ee0b02128c0b905d205dc0b882e70142000c0c9807301f618ec522867d0882097403588dc83272ddc31d88908293240c27d41478c762dda001c0b900060b9c039820f05d202840bb82a482871be40a1414580e6205a0a1ca91176619fa001c0b9009e01cc00180fb1402195c1748a530f89000e32b80fb14020ba40b8800308e211b43ee89f1132502e6164804f00e602e43ee82cb0fbe1a644de40b98326013c03980b908e20504323867d102e050c05d80bf0196051408f82c504c215c40db8ae0828b25a45d48155003601c43a582490ce6193c32880168287013c05c86470cfe19f432b84a5071905062388699142e19c205cc19301f6216472982cb0f3a191c05c811f0282339c0f1812b024e1ff456e828f029201ac0a18250828302e4729885902820b2c146804f094a064c323867f0cfa16dc0a3811f0822051412582330589051e146879d04da26e463d87ab00d2049c04b414181720b2c0c980fb0ffa051c03581410791051e05c819301f6051c1e440b98596191c33e85b70cfe1e747298859009e129405c828d088a1d64136c6470cee03bc16f80f101d609b41198af5058911167298859032602e40f18c75051a0b2c323867f0cfa013c2528445193e2fec234815101760e360b1826107191116241814f00da06163a587aa81730b2c3ce8e5310b2064c02780fb0ffa02e40ee818500d6066c3ac828f0472092c0a583c8830b0774234846f15ba006411e8253029a0f2205cc185059623043fe853d1a0a191c33e85b71122394c0c9804f01f6120c1e48ce7052e02e40b882eb04ee271205cc003029e11a423782490486005c54a80b888230a540f182b2873b165c568438d88222eca19cc603120613ec63184f6850314ec17e8cfb0cba0ff2123c00900da07bc6f641938592013c0398b71058e1bc441841858326) (ReplayFast.packedGroup 6 0x5e43d48d411a0a196c681858282f3114409880fb05fd050e0e5881d107e129432281f10e96050c06f89ff12d218b43cf850f11a200b4036843706f2292c12c4143841e0aea052c1cb103a20fc425820f107202942c3884503e21d2c0a188e70791050e0f8874b01be2d944b4879e814b20e42e4857f039620744258849028616140bc858d014905e629e884b107e114418381cf150e27ba0a1c787108a19140f885550e42040c3a5861f01160aa40a140a5909220e405281790a9e22aa0bcc1cb103a20e4252857f02f2172441d81fb0f3e02b4341820503fa211c28f88e5063e0ca41f0884083f7072c40e80df12d105e606f805b03de091c0cc8436820715543b040a5909220e42e48677039620742bf883f1096083c41d87a9014a21140f8855507921d2c0458cbc814b114429e8d03067213d405281fb0e260a0c10f8179078a2cfc39e8b550d8a040c2404179896a05e42f547138e261c64362874302f22f5a0fdc45104b607ea2f5c4af096a040c5aa89cf18d107ee0528d03043e07ec47288f116aa1d040818bd68b93212c41f8451094a072c40e820f1076213431d80770f52340c48488450a7a341437285eb0b0e160c19c84f5014a1724485c2610cf9172622885c9162205e463240a58316012425a80a5043d2426252807703e20f243a588e7817628542718cbc8b071b9417e8338887f239c41f41cb909623e441d85370de2070c0e581c50c8210fc330858b0b0620fc245c373091510fe48488470c8220ec506883f0cc610fc1f7861a9213200c42288490b4a279a47cc1cd0de1109e213861a91cf212c29b8aae91a3210c42582b3052e0a543cf8641155a08c4036825504a6098c120449389be278a204c3e50812124c24e807681cb10e407248b387ce103a27ec4fd004a266433e80af03622b8a453c00d03c230722b6c45f0ad9039e0738802911f084c17d47d184ce15f2322c9d701c6191239fc6410c35039e2cf80e68e43189432986551c351bc629b829e8d53032c4d3468597ea11cc3e446838bae22aa010c0211099191657489470f3d17ae31e873e8bd30b2c2e6c63b147e19f417389a50bd22be20f4c1e90f6516e671782be8aeb16e451e456d889a0b9c174817318a1145629a8d0c89fb0afc12f867c8907154420ec633170910460f38802880b19d43388651111d0f0e1ed840501ea34da1c7c40501ee2c7219dc55709f90c6e328812e84db0bf429d89ef018a034c0808d9284b305540cc812e84771934339423583ea078417942319ca6200a10bc641057e056c173825911b906f61d38cf50b9906de515890f0cdd05fe2ce8a5682cb161c44e40fd83ce1c12043c64d15a500d60e88c868007000c01a81650596233c01789d5010e1a7c2f2881b1b0e110445d818d112a03bc1758bdb04b623742b6817e810f000c01a81650596233c01789d5094a2f4c07e8ad9010d03f6001803502ca0b2c467802f13aa12945e9881b05921f842388b8f118603bc1a889090afe0b8c07e8216810f000c01a81650596233c01789d5094a2f4c40d82c90fc211c45c788c30a6a03bc1a88a2b1212167c66d8423112a0bac13a86c7142e06c45b5404581c6036c3b5403582ca021c4c38003006a00bc3868111166e05944c3800305921f3c3ee87d715b21f0c175835104ea011407786c70196284410481b10fb608d411841118d2a0b244de40ff837a01a404b4087800600d4017816501fe021c0c68111036e36ca043c16501fe365c0018035005e021c56c8d8b05d60d4413a8111036e0b1c411882b008a03bc06586c71736284441781b1153608d441641b78d2a11c41c786748223059416380f1105103fe0988003006a00bc0b280fb0de203fc0bb8189031a0b8c0db8881102228ac08882bb03c603f4075823b088211ac1fb83fd1a720f7417b85630e0a22cc29a88e7060e247410388e4847719cc5c7857f042e22ca07fc003006a1bc432b808715b203fc175835104de09d411d831b04da2ef431686230c5e0a5414b809504de03ec07880450176032c1e489b905e21dec2098b9b0d0a1c8218dc13111021fd450b81e3035e1d2c4dc87ca8477021c00182eb04ea0d4456c823b0636108c5de8af301de03c407586cb0eaa1244258804501960fbc363891d0d4e19244b7431b810e2b6401a80030de208ec1368297012a00bc07f86230d520a54317862d177a0bac1378351145603ec18d80bb01960f24078833b0b3e33dc1788377160e2e6c3cc433b801e351c178841317361a0c390431b977a0bac1a88ad900060112136c0ff177a0bac1a8800315b203ec3ec80bb008908ee0018035005e1bc404380ff14562b64098865711021fd40f1874b01e20bac1a888a704b609bc50b81af0f9626cc67b8b1b1ad903fe56c8003102220243f180ef01e20bac1a8880f04b6011436386b3019603fc630872b173606c41938815046a204c0f5841d137e0bdc4038541067508d629a8b6b14be192c4274087800600d43788131005e06dc13682eb01de03c4075825b010e23742b689c4842f14d446841b797a219c46f8866e8087320c349846b12fe19ba01ac1650086189431486390caa194c5b88e5313e22fec0b282c90fbe01c401a889101f60aec10781e318ea0acc46580bb090606bc0e08233058a047c0db8171031a19140a941b786a20594164800305d6)) (q (ReplayFast.packedGroup 6 0x18dc00344378aa2001a200c54d000d0dee2a98006866b152c003432f8a9e001a196c5130bc109662928006845f147c00341f98a3a001a0d4c521000d05e628d800682eb175c003414189ca001a089c4df000d023e289832e811b144c2f140858a26157203ac513065900fe2a48006807b144c2af40138b2a1822008c4490dc1002622b815d05d10016047808d010a249c01e8013001200443cf8003007e1e7403a8005026a1e6c16481410eed01d601f879d00260044004803d0ed600bc34a866f0ce2342c23381a8807f004c00880090f3e1e3405a403d8026004400487cb007a24543cf403d8026002400887cb0f3e00f43ce8a210efd00f6004801100261ddc0bc803d03f21d5a01ec013001200443bb878302ea05e401f810f02e2004c00480110f961e7c3bf803d0f1a01d41078a410f0a0bac12d826f044e08bc0e181e70a4e0a8c3cb80d3018a04040898bdb0e122372089c53500260044004877f0f961abc579817902ea1e341518b5704da0314080878b096a12c420c83c1090a1e4a03ac179007e05c4009800900221e7c03b82590f0100fe009800900221e7c0bc8077011e0234042803f007a044c03a83350f020ae4159862d0c460b7410287990ebe255c58385210a4a1e6c14982410a4e16dc13c8a7d04990cd60bc803d02260adc3c281f98026002400887cb00260044004879f0f1a10da03ac179007a044c009800900221e7c03b81c300ea0adc3c28d95053d01d632680130012021401f8781066a07e405e807502ae11ac1bd8b07040a001a19ac64d007e28ac1028799160e0dec2358bdd047505e60098009002205e2148c9ad005213da064c0c9052106a61bd859f0f0505d60098009002205d40bccbab0efe000c3c3417580260024008803d02ea05e408a417580260044004877f02ea1f2c01f803d02e206a471b8335096212d423d83b108161e4c15c89f505ee0d543c582fd0e6a1e5c3cd855714ee1e0a19ac17102ea1e14009801100121dfc3e58441089e1144221879d0f3e01dc326833507e610045c787828803004c00880090efe034c062803f007a1e343cb8401029209b429389430f15100614e82e8866b004c008800902ea1e146ca82a08353004c008800902f305d43c280bb054236543cf41758536004c00880090efe1f2c01f803d0f3e05d408a80bb0eae1ddc48c845308f6273c205879282eb004c00480110f9601dc3bf808d010a05c40d4878300260a6c3ab8e37056e1e0400880090f3e05d43cb89ff0c5228840bc879c82eb004c14d87571c6e0adc3c0801100121e7c0ba879d04b319340bcc70d15b21e6a0bac01305361d5c71b82b70f0200fc01e845102f212c425a878b08f60ec41aa840b05ee27d43c94135800605d2003c847026a231c003882f0c82100444482a1113e1984331829f01a60fbc6048258826b15b4464864d026a22d434a88150b92167c2d983348b9315b44648135116a1a54003882f113e28940688d4b0fb50a1e1438ce48adb001c41784fd858e13c2140c0cd0502266a278ca25078a26ba214c4f118490cd619a8670878b191c27e430b878209ec2fb42ff88a2161c4e5845100850aae06982a0839700d44fb4135908e072c09a42a998ae2e920e5c007058e20ba09ac007105e2224214411181c20aca027c2d70ad9010e2c38c9c800f211c09a88c7000e15fc0218111113e013c464802f1a99056e3498958822315fc462889f108e22d414d8135118e2224027800311921eec48a87db102a0bfc11d815b038607c415484410ff2202c45e80ad0e121fa413c8c67003e087a021c0070afe211c09a88c70086231444f8073119200bc34a866e8087211c1558847026a231c003857f00860f1445e40438d32227c42384eb02be23ca003c847026a231c02188b5113e000c3dd81cb000e23240178695176e044418588c513262052185c84705360b9c40a827902b61fe20e5c043116a211c09a88c70b92232434a830b008622d44238135118e1724464869503951726423889f118e01cc46283c58d321722021c847122a211c2528135118e1f6c17f889f009e00bc464804308822f6c3848815108e000c3dd81c3053622240ad870d03e20aa43fc88bd11a602b4633830709fd010e42380030f7604d417f88c7078a0a6c339881502b609243fc804302ad0c2e236846706163354689461f888215fc54945c98b4219bc33a846d06150cd62338d1283730ad4156862d03710c2e328864f1a25027e22980c7020a24bc5aa8a130962172419a809f01de008c1bf830b0e4a1b3436286a5184212422f5c45d196517262298a048b07195c4c2431d81c20c741aa4429853e10a41504437944a26bc214c2c71776115a0adc82f056e078c1588949056a03843bc4135911202d632082cb0582056c17486610cc602d421481350dd10f1606f889f00061eea17fc13105fe0ad4156829511c50bfe46382ff0f76037c15b82b30ff2188c3148297052a1de402183c500da2052021c84702e2068403b8ad9008623121e2c3af02ae37340a7816b08e201dc34586910cd61a4c38b825310290bfe42382ab8006227a154c1ef03ba1de2141c1fd055608da12cca0d0cc60e2424583ef0acd07ee2ca85a3001d072e4ac85af1029050e174898905cd02960528a3510950296401857f109620fc22881cb107602942a38143108a) (ReplayFast.packedGroup 6 0x220d2c1a50011066e0cd8008833b0674004446988d20022233c467001112fe25f8008898313040044417882e002220ac4150011106e20d800887a70f4c00444b9897200221e8c3d100110f3e1e78008896f12dc00444bb8976002224dc49b0011125624a8008892f125c00443cd879a0022237c46f001111b623680088d2f1a5c00441a1834200220d1c1a3001111c62388008897b12f400446998d32002234ac695001120ae27389b480431a4c34c80208f0709e467047598b5a154a285c1390a161d3639488088df7006400b800f0e45142e285800902721364432837b10762f0c3d78061058e0b9c1378a6b135d142e37c850a8def14d42f8463788ae14b619481a88a1721e41d283a3054a136443288791076000c3d7806108362254326813909be0dec14d83290bc610242a78943062221ea26cc52d0a8213643f68139182615fc404887907460e8419b82f705fa142c442452d8a5a002426c87ed066204e444684370df222540ba8637065608ba296c3a3074214b417b86f71aca223237bc4d90fda04e437b853b110a176440446f78a5a0bdc1d183a1066d1ba62a08c128a5b21e41d183a10a5a2214353c53b156914b626c87ed0272100426d889102260e9c1d0855f0a0e22342bf85410be1136609c83a30742151c16987af067a0cdc17b887905fa16f444284d9001214b4298c89109b7114426d452d874e157c44685451075136626c86f90272115c44a802f092e26046b3826b0dd1136644882131581118622084da85a7151c601428787460e842968ab483ab0e941d0882f095d04e643c813900121e0c44a875909a2221426d844108a222443268b8f101104e63ac84d1110a1e0c44a81d5111a04e44048287108504e63ac81d5111a04e426c807b07460e84432853110f20a7c150899b06e60cf401286a704261aec0284139901204e43e782d3107504e609c82cf11210756252875909a2136430a83a7074214bc41d82050be20b1c1b1836106b60a7c150802503aa1bd437d86f714761d343b380c50182118433185928f071d6430a8b768eb31d64442852b10211d663ac888d0a5e20423acc82b0fda204429888650f061d64421c7af10f220de001883a8f0700243c187af178620ea417c45110f11e0e3c1828d10111e0e030893110111d662ab841b00c20f3c1ac808f0eb2225441d8879026a0b54169889112e21f3a3acc3cf0d2e26543c18758905714cc40842878d2e16941e7841b0aaa184c143828f0f06126c26548158a660e9c1d082790be920461d183a70a310c6e4d781cb156501de18d80970152054a010c02100ee000c42f88a480ef002403b87af1a8a1f020e5c1cb03751fd60e68c908fd30b541b9829f146e02e460f8d48851701b442b40099086002444080b4850b0a2c14280968907139424147d78b6e0962393c5350cc2185427b84f90cce117c41b802908ba1c9a3e5c55913991ede58b832a8bbf0dec2ef465b89c60bd204dc03f0226107202dc2d908ba199a004c843102a1fa445c80091056204403b864d0e1a345445b80fb0fea016c436854711022e0417587d701be080410284df02ba026c576821f0bea0cf40e185b7063e0acc3168258822307bc08843b585d60ed4173405b80b6204444d80030fd21fd445c8b9f005e22ec38688b70a8634541008b8105d608143eb815d15da28ac2fb865b194d016e408889b00061edc3f487f5117200244158b9f005e22ec38688b70a863454440882f12d208045c082eb0fae05c40ae809b022a087c02d81c30e961f2a423c329116520be408889b00061edc3f488b9001220ac5cf802f11761c3468a80df17021f5a2b6c5a10ad920960ba86868fd32094004882b056e252449c87e91c25209642188158f6e000c44d47f989c629423f4c009105603844c145c38b8628e23edc1cd0f770b3414f47b182e60ba23ccc175086e1e623cec32f0f3705d43ccc6890d0e182c0b6826505b91e2e131878a80130024421479781a603440628ae1159a0b12004c881144a0b1c00489ae846b15cc0698902800b001411a4433800a10ca3c9c005131d03fe00280fe8f1b00146f7478b800a220a177c00505dd0bd600282f486eb00141ba4787800a25321bbc00506ed0bce00282f286d700141b54785800a2152147c005051d1e0e00287b0812f001404b478188a2199a0b2c1651141121e2438b7f09611de63bc877f1b2a04d23bcc0050ec21df433b807705ea0bbc1ba877f02be01cc09a84eb0036221c34c850f0cea07c423889868ec3000c3bf40079ad6001a249c493000d120e2418006883b107400345138a262cea3afc8eb000d1d0e73280068e7b333c00347299536001a390cb59000d1c7e39480068e33362400347179836001a389c917000d1ba641280068d9b31ac003468394e6001a32dcb39000d191651880068c6f2a9c0034633912e001a2f1ca19000d178638f80068bbf244c00345238a46001a2eeca1f000d176662680068baf2b1c00345d192da001a2e4cc79000d165663b80068adb279c003455f98fe001a2aeca43000d154e5a780068aa32f64003454f90c2001a2a6c5131219142e28580068a9728bc00345499392001a0d6c1ad000d14964df80068a43255400343298652001a28fc5d9000d14762ef80068a37177400344e78ba2001a272c4e7000d137e319800688af))) (q (q (ReplayFast.packedGroup 6 0x27e40eb4185928e222c0c2808b04462ae20c2c9471116061441e40ed90960a1c320820f035e0a6c29a82d3050e14d442581af053613940188641041e004464c8cfb0dca0c1c41c837b0c6e21040768ac30fde13e2143c84b0c82083c0ee81af126e212464f8c7515fa108c143884d156e08ea143c2a5108a190410781af0536120c14382d389a226b464c8ac300521fba152c55715450a1e293852b1546211211dc0311526116407780f11b3237441308ba30ea61d443808aa50e9d064e06f81390f5202ac06d80e30f3e083c0ee81af01760a6c015840501de064c42686471b32374413080f103f624dc42489c10b522fd433941fb8bca2afc34f820d07722e8a0c9c20f035e19dc3268b95171e211467e85351072064c1bd84e50c6e075e0788840832700c464c8303060e08ea09cc03101be02ac06d80e301760a6c00181e90efa1f040d781dd052a04e42bf81930f7e19340158671171e237c34a87b90f7a14d464c8cfb060e0c0c0eb820f03f608ee2688cb5144e186c0e986fd183107ee3d681af09be0dec272854b03f218dc1ec85b70f6a0fdc2f884a70785064e697813981be000c07180db0efa07a43e0813903aa1efc0c9828d0f7a258c111808b196e23820c9c00301be038c06d877d03d21f040ea81930f7d07560ee802b0475064e00180df0f4604e413782cb0c820bb40b8894a828f08e404b413981be000c07180db0efa07740f487c1049a09544e981bf029a33a433987bf0c820b2c14a81dd0b7102ae3d2800310050206248807f80621d4c3a8872b0e9e0c8c2ba407b88a22b2a018c879032621e41d283a3054a00c4322883b015604e4411836300f602041ad836100fe21e40a38865050e217403a80030f5e105c1de8205165a1fb20a3c0ab06c60d841ad808100fe01ec0a3885d040a20ec0558139104621e400186f70f5d051e23080ab83f622141d381fb110a21e41d183a101561a9c43240ab815621e40188353112102ae055814705a621920a3c1fb110a1ba443c40ab87460e8417b81d50156149c1978852815707ec43c80ab062e32940a3841b106e1eba0a3c879074a0e8c1ac8329054902ae055803111220e4c3048175028d0d4e26d83ce85a707541e7832f10f20e941c68329082a0d4a0fdc53110ca07ec3f6854709b2208c43c811307460e8437c82d303aa22543d784df0b7a0cdc20b849705ee33b4285850d0a2600fc446450b83ea142a0fdc53110ca13644118113015610040f588630a121be433d8895111a05d42ae87b703f514c643c83a507461494152444583d60ac20c9c0310a6102ae1b1807b01020d6c1b0807f03aa02ac446819310ba184c43288791086111437d88230272149237dc83b0c2621940ea80ab111a0d8c03d808100fe0d6c1b088791086111400187af0326217429282050def247c3f6461383aa1364411887906c60d841ad808100fe01ec374885d01562234309867a815700c434b80aa8cf7150428941d58062075444843a7911a064e0188891074e0e840c946459122125c0a3c1471129184e0f888088a270e9c1d183a114c20cdc50385f085a70e8c1d082d28a17078439144618a56134440841938b0e1bda055c1931129021e26380ab098500c60188087111a2e6428584610c9e33ba285c031010e2e644468b1510111186018846d105d021e28580310c26179404388950c9a18d434a84970d161a1c13585130cdd021e322883a806320ec043850b0272208c2308bbd178605c40c387af0f9e0adc06f8ae902ae252415a80310e45021e3f6883b0a161d3437d836306c20d6c040807f00f60e941d383a1102219ec25784d1112a110440a885d010e22323a6c5330a151bee30a88110a15184e309887c8c8b01cc43c4613908621e22a7c3cf0c25142e37c88950a1621941b1836106b6020403f807b10f21ba442e86450d26153c41d464586c601ec040835b06c201fc285886510f21ba442e86f9112a1934322866e8dd30e8c1d086a68c8b15fc39086e91119153e4468541179e09e43a687ec8a170d8c1b0835b010201fc03d883b10f2000c42184450a1614940af450b907621e400187af06c601ec040807f06b60d8442184450832115c1948409112a142c42e83350eb2153c37d450b90761914411850b0fda21e400187af06c601ec040807f06b60d844218445112a00bc20c8457065210241d383a110121e0c5f3888d00421e72322c83b074e0e843c98645065e0dec19a885511191e4e26f86f911291916322887910760d8c1b0835b010201fc03d80730006057c44688430f5e044c6e9855f088a078435087928c8b20ec43c80030f5e191420c85bc90bf139431b48558fda09e467088848c8b225443c864506c60d841ad808100fe01ec42185210889211e1ac83570716003a322c83b00061ebc1b1836106b6020403f807b0c5618bc421844506520f942a786450df622343ac8885074e0e843c187ed10120adc46c4843874a0e8c615482f88ce1bea10bc2cb042d027e0c0809e8e4f161c393426d89b209b23d8c2c90f611b6610786d88d431064423469d8aae29da252c4a50d391086252842088ef129423b4475894a11d234fc4a50d3d132e25286a087ab12941ea41a7894a069a251c4a50945128625284a08013132c00444c5898a0022264c4c90011131e26380088987130c00444cd899a) (ReplayFast.packedGroup 6 0x9406183f50d6a112c22d8316845b07ac15b805904590ea615b84448063179433488cf075228dc1b9867908b228941f785e50c822acc2b380308cf30dcc51b8663149e199c31e838703960a7a334c02113a23442322cb1510350b561078d2105aa026c452461d904e184e16384028c0f068c04b45078a0e0e2c30445bd892a051a2c7c46708da207a0dbc1b7101915ae2c78ae91c21048609081230a6106de2b588a3036e15fc2de45e983e215422b5c0b5107d0e7e0898551073e143a0dbc1b70ad6228a0dbc1b70b7b19bc33a864f0ca2207c23684730b7a1f4a0dbc56b114616cc2cf881f0ca206dc3e9867108ce16f648a883e8ad7238441f4553851e183a2a7c9d1126514ce00a8ade89b7044c0f58401123e25cc43143d387a6002210bcd3d05d2028410b44118ab6153a1c4c4db0ad60afa144c2890c2102ce01a84ef0c3602cc15041bb871206ea093c83f082203ec0af803f024d104641f81e9107e10442f488a2882320fc34c880d162a28044db439588ce11b40c9412788220f3c093839488231044251c0150d321c821cac8a3002a1a643af839485ab20fc10785270a66150c2a38d21114221a40898a4705aa0f3c1ca84119146049e09385cc837715940dd4395802a1a6456f882b08ce207a16ac533041e34842a388690a86228441f83951146203400a871f104e00840db8e06824f0b5409343958a6617a441f4127824e209a1c1c1e105e10c6e00a8d1083ef0e0c2c841df914a2334001802f172a251440d41a78e5a1d52009c4e70025051e26f8824827308f42cf824c824f177440641078b6e05e200ac01513a2049c08381e103be23ec401412793a200540e181f303ea200c6cb8135135e209a083c107002a049c20887e6824f041c41f89d10c9e19440c98139002a070c326820f024e20740fb89db0f521eec15187c90176051c038867502ae008434f81a0824f00540f88802820f193c32889d103260dac0d3801502160814083410b824e209c08587e4824f07ac4c641078c9e19444e88193020e00540f889d1063600fc09388668637051440641278cd200540f889d10272154c32686510c3a189c312803f0abe1a641ca880d026a000c4c381e917222ba40aa8157021e06a4093832b09461e12083c9d1041e18e430e8625020e00fc3a1403180620c6a0e5c031039516e601887e8880700c420145ad80621c9a11ac0310469050e0188142809f00c4027409f8062027a05ac03101690aa601882a8891700c4245458380622d7a10bc031042d15760188bb4820300c4080433980620ce2298c03111c90526018814880fb00c403e451380621ada285c031152113c601888dc89b700c471444d98062240a260c0311cbd12ee0188d42893f00c453c448380621baa230c031144d10f60188c94887700c446d430180620c02202c031164d0ee60188cac874f00c463343a5806230621d1c03116950e860188606873700c45be438d80622efa0ddc03103750d9e0188b6a86c700c448e436180620d9a1adc0310d490d6601886b086a700c43a7431780621cea176c0310d9d0b4e01886ca850f00c436340838062020a11dc0310d89088601889f683f700c435941dd806220120eac0311421069e6c08014821704d40f38d9681db2ccc0fe89aa80ef15043f5401581da194432786250216069c57e881d107e16b41cd850f0722200c00a82a1017603443e489d311aa05543c58156802b193c6ae867504aa094c0108b4d04c6090400a8076834f042c07689d10ca2193c31281070b4214240d381350592365c43f812d004218144e98afe834f209c6ad84f0820f041c41387f10e8e2282085c62512c22744328864f0c72042c57e85ad034d042e312896101da2744328864f020e207c45085ad165e124a083c13500e619e2076c0ed03aa18942d6850f072224aa076c9d113fa18940ea85ad0a12143c1c88675021603b41c5839b0c9a18e408387e712c2069e2498abf1091042e0ea85ad0c4a03b44e887f112c2124c59788a081db18940ea85ad0a12143c1c8830f07160bdc1cd89d10c5203b406d80d9055a02ec32686390c4e19d42c18171034e12ec2608785021621a44f087b2821702ec083895081db27440ea85ad0c4a143c284838b061e0e4405d82f70736193431c862713fa19d40768941020e20e4420810b0f5208842c1410b821610ca083c003026a07a408580df020e261c33f825508f6181434f84c481db075431285ad0a1e0e44284803705de19d4107839b0ca218a441f880d04aa09bc30280ed05ce0b243e941d593a206fe328864f03272bf400b8019001e1de209cc6510c9e16b42d78ada8057036c07180df015604e43cf81dd052a00ac4ba82ac830b10ec21e8630828f11cc052846e81db138c5a68147154200641cd88d501da054a0a3c43d025d03b65a680a9028d00ae09c80df0156036c071879f03ba06bc3d480bb041e03b42bf819307fe08ec0c28845037e161c425802b080a0754339884d0c722dbc07781fb1ba106fe06d80e30f3e0a540ee89371092327c41e812904aa09340a58069047206fc04b89f9093e0b7c0b7423b81b6038c4a4879e832704e442080df027203c43d4418583ba06140458a8306da341a076c0df02721ea405580db01c61e7c1078295035e02ec0c9884b0c8203b442284e3156e004411d884d030a)) (q (ReplayFast.packedGroup 6 0x4c1ca412782261efc4678b33170e228c1e7884b026a0eb41d583cd09ce179a08bc2050226149c20e81ad0432085410782730f7e233c599841b024e212c1ed8135076a1f7c0d0838305360a8c15c8116870720cc4808e5284e708140898527083a06b42af869905ee0b5459989f5008a385a0d6c5430a8e149c10287a5035a044c1398743070622bc43380210f110e0e08984570a4a06a443a80150ada157c01c8721004220841458382835b14f42938d2d0f7222a420c81ac8e87086469e874310811e263c988288e87081422b8547040a14f42a187890f1618ec08985270e851e96102853d041e1e9442280031a411e962a3854304e61ebc29287a510711ebe13988410f4b000c16a401382260dbc00983cf06091e7659480aa8bd317a4055479b8032003c00b82f08f33000c3dc46d9883a189436c4793920202aa3c4c5470a4e1e2443788a9157a0ca40ba822e8f1722c4461852510ed1e2604d82728f0b1ed400188988ecf21a422888748ebf005449941e783ce02aa340c75f08da1a023afcbfb08e22b423acc3cf0d2e130a3a7c19d00111d3654780aa8e43005439046f7819602fc26c453f8a7e0bf468286f707e91d1e00187a68e77134417e830308c11cb609a809c8e4f11fc60b472382f6063c143471988860fd237fc3f507be0f7429846d989be1e6a36ac4df0f311b2e1ee844b07e9181e00a8471171d170e0cd8606870b0f3c1c245c18b5e02aa2b7cc7100a1117e00a845f017a335c47644f3877e17da250c47d07850e8e0c08453019a027c4ed80ef141e03240e4892f16aa340c02a84b5074623c427983c10b8607ea21cc6cb091d02ae055880282d710e40b584a0884f179449b855b0c1502ce31d89a50b0a163414f8a45016613bc2138220891f14bc24745018ade1702242c17b05d50e3e1ed853513520c0c199827504c217ca199c485071d0c260c78872828b0c240138023020902ae05580b5103102ae19989150f8a051440680030156096c20184410daa204c0af881b0df6200436c8c830a011bee1638373053e2eec1748035014207ea36ac6a7015613ac36a82c718b20a7c0d882ab06e61a8a36ac8010db20fec280c7e304f2205a201c00317b61c240fd86d50db62a2c1fa83f7004e02bc47880d5036226ba199c14504de0ccc220846708da11c456d880d130e02ac09a881b0d2a1404201881712fe174c1e7860e8807051413c82e908061f8c0b88801056e046a280c80d130e04d440d86950c9e158c3e28cd5100e204c72c853b07ea0ff412d861707be033c52f82bf03622b82199c3331036140440b86990a662034363c00302bd1406199881b00e62032199c64d0d8d051669e881905ce0bac6cb8987101a000c05586a70db21f8c0a2881b0a0205ec0c78201040a12ec0fd87750db60ccc281881719061a4c0a384411509140e40585f71aea17d2199ca8b095a12ac19983f7015e03e2280c4710d8d001600282b2820f15fc2818501020e17c237cc4f7083e13442e7463f8c7a18fc11046f78c320f7c375c78906710fc61f8861a885310a464c445f802a19c2226c2d908be0b642268e23183e0882374c0210cdd1b3e1bd885e846312ec2024145901a03ec09a815f028a08c44c38015017a0fec238846b16662b6c102880f0b921c62365cc430875072e2c2858d03951b1e34a86708d8b24543ee46b7904e04d441a46b3858e0b244148ba10fa9046e030841b023506760d2819d012d1ac622886788d4f000c017801502bd1a96236846716090f460d283d10011139e238846f08d2232c2738bfa8cf70f3c266411d88360472304c6430b810f36089803f0b4a18241e783cd060919a61e78608878b0a741e246018146127c25840a5814a1f22199c0a307b60fd4199838e8baf24843d441ed83da1f2a051c0a30961164605d8c0687f7168433940a3814612ba1c2c3cd06310a2e14b8d52848f033c18383fb05c1040e1818530808b0e140108835048e230c00a85a10ce60c0427088a7008a0a2c43b810310350a2e1c28021106a091c4618015088a1ffc05e8331040a1c62123c8a5070a008441a84450ffe17945ca802f00061f0406f824710ee0a2c0e182b31036188c2d48673040a0c0419785948517091c43b8385004220d422287ff0a7a00bc63e828b0afe165c30085fb135a13e427f8b1f19b6133c2698303060e108c2eb853101ea22c2145c24710ee0e142f28b95004220d422287ff0a7a1a6401786570ce611041808563051626b427c84ff163e172430c8303060e22c42c883f68517158c2f2828b16aa25741ad88f68517158c43b8003106a11143ff853d0bca297c1fa82f706060c1c1454591878611f40578530851720d43e080df0262206c2c889690ece1b5406a80ad0ed607bc1454247805e091c5588a290365091e1c285e5172a008441a84450ffe1a6400187c101be00bc0e181cf0566206c14b82950b521dac339824708822f6c0ac89e9015e0e9a1c2c3850b2e27443374645879e179e0d0841b09990e16322830188d6375a060c0210d3d016e16c86610c2a18f431f82a109ee199c02d80c1070a0c0464645678f82000c4524445888a229228cc1eb13f5111637f87c1000621320dec5350b0e326204ec32109a20bf404e85191416267419b816304c226842f381bc87df14ec17e84f719f613fc20f861909aa) (q (ReplayFast.packedGroup 6 0x1e642bf87c9026a1f8435287df00061e842f285970b4e2c245688a0b08ce12543e6841b0eb11e6635287df0f9204d43f0869512351e4614684108ef708143e1477786e60a7c5dd82a88d4b02d43e4452b8a5613444d8439984d60672178c273057219bc22085bf0c4a2744328864f036e1a9c3bb86a5072a2fbc0c9884505e21f241cc828f02b203b612382ad01d91a963bb82730cde16fc0db86a70c9e274431282b901f60e545f786a505e21f240638d05161e2f8a3bbc2730cde06dc353864f0ca2274415c87e703260a341cc476b82c612423b4c1c30c460aca3aec7bf0006228a2c8c7ad000621a2274c1b50ff5121e17382e904b6028464043bd80321da211ec4e9047a15f21b5c55713f50ce629e833885e3149c29e85af10890ab61ef80c307ed0a9e22087e10fbe1c34339801b0afe09e456c84ad0bed02ae3ae80ab0f5608c605a879e81570bbc3bf82f5032e02ac3b8419783e2170428740ab855a0dd41bb836b077a0bc417a853d032e070c15382af0c46080410281a9065e02ac5ab879f122a2b641188402854f0dac1bb837505e60bd4153879f03261a9c3b58631040a137a0cbc37506ee0dac1de82f105ea0acc311862904021e7c0c98205122a1dac3868403032e096413c8ad90b6e12b467043bd96ba025448342ad86d60ddc177837505e20bcc05d80df0efe11dc3bb85910ef610643c887710f321e943d5848716ba025415b82ad077a11ec48c879e890f106422980bb066203ec49783070606284c1fb861907be121c2bf897f163e118429044878ce600bc24380ec8f4b0b4403d47998a7a14ac2f18b5c8f230bbc17a81f10a1e170450a87aa8b231dfc06f85910eed1e362ce893907661dc23c5c6a511391cee183873a8f132d5c27f89ef09f6162408084d50dfd1da600b800f0ec31d843be426584ce099412546a58f322112015c6ed00561f22055c6a50155181e30380aa87330e64055475f93ba02aa2a7c54f015504e609c80aa8223044405543b3876602aa152c2a501550a1614280aa8c6718cc05540b7816e02aa2eec5dd01551b3636680aa8c8b1914055433b867602aa3a7c7d9015503fe07f80aa81fb03f4055470d8e1a02aa0bfc17f01551a7634e80aa8e8733dc055425184a202aa192c32501551ca651580aa8e4f1e34055471f967a02aa38dc93301551b7e4b280aa8bb3176405546d995ba02aa094c12901551b2655c80aa8d8b2b3c05545b1907a02aa2d7c967015516764b480aa848b09140554243848602aa11cc239015508f611e80aa8493092405545998b3a02aa036c06d0155094e12980aa849f093c055407180e202aa037c06f0155152e2d880aa849b0934055425584aa02aa206c599015507660ec80aa83e707cc055428d851a02aa00dc01b109202d4465401b91420dc400d88490d4e19cc2208849036a1fec48a810f8402100a00dc8a106e21b242d487bd036a1fec2bf80ab0ed216bc5e28be70ca2212436388cd09be1a9435e801b003a0384362846b00da055c0b8810f081a0bac456827701ef03dc260401b96a6006c0cb82950a9602ec06f83d914061f7235ec29701b20fa454b82b28d4b24e44b183b300350dc632b88a110921a9446686c7026a0dc445086a70ce611c416487dc8d4b1a5442486a70d4a1af433846c9836a299219cc2fd0671016e0ee805a87af0f5c00446bd88ce25fa1d1cb3307451a9633786750c9e1a92196c26b0659078e0f180aa836b212430988311142000c0da87bc8c8b13a4550406980d202aa304c38b0ba10216113822900c20212125c24b015507960f280aa8bcf190c4dd45cd87ba2a2c36f8316838b071414f45bf8ebe02aa147c28f015516ce52c87c90c8a20e22d5c893096516a64508003109116964ff80aa84ff16fc625820b0e4e0c8c397872b0e36160c2f885f3078209fa2d1c7d70cf904260698c3480a31e9c16381e90f82193425187b319160a843d080c501a62eec4d780ab03860aa43d1870d0f7a04242d086bd006a01443dc8b8f0e5229fc297817f0e0a156417b8a090f5916860848bbb05ce09d40fd44a389461a543e0859f83d21ea2251c4a30cea128c5348670894711b42518ad50a49154e2cf80aa8a671a64292ccdf0155128e23384a286430c841f545078b5602aa273c5a30a0d128e2368d72883b15fc0f8850e83eb07d419a89cc83df07bc05543cd8606293437243b58c7633142e643ad8b6602aa049c09301550eae4b180aa87072e3c055433d8e5202aa12ec5f704ba17c2186c5a501550b561e7874e85732c5405542738b5202aa10cc5530155085e165821680630cf41868336802714f400988450a7a004c01888c3041e1b1c690403180262af42a1853d0a4e081420e8625108a02d446086930db2051c3c888868027004c05a8543006221220f8c1f1015500c6102803105a906b605a884c806306b41ed8013040a150c29e81fd0402086410281130a4e107442680310f2620d210cc63b0cfa186c30485cb0d921db2009c205022606b42a3852700262b9443a841d10ee2ccc2514013840a150c00988cb022e077e41886131091045e38f80aa8027081408b801304e6077c16a4013822e004c10ac8a303bf000c425412788d21a02009c2050226149c20e81ad0a86004c0ef4117840a044c293841d035a150c08b8867024d004e29985a11666) (ReplayFast.packedGroup 6 0x16145cb8bbb0941052e07f87b30296058430e83b31be505863098827028b0adc0a2414b856e18720a2c1e3056104e60b0893a81ff227401c802f01fe228c09c8693036d04e60ef88a3027215fc01c802f036e1a540c6864d0ce6110425a85ef05d504e629a8039005e06dc34a818d13522e740788c2901de0bac11d82ed01061c94397875b0e0616ac2f683b70776051419184f707d6135410640ff81fe04a60b288e081ff06dc01c802f0a4a1a5a01cc1770071030601082b88073228c33b80c11ab60b24413800701fe07a40af8b73002a0e0c30387f10072117a07fc0c10592001c6ad8827036e191c451867703121fc40f1856b0e96050c44e80ff0b521a7c55f80ef01e219fc5b7835105da020c3ad8703091a0834215884e81ff19dc16f81e30c8e0a34139824d04aa1d0c33f877908f6167409c82390252052c0b780fe828719dc00a86070f3a02f434f836b032503060a188fd036e19dc45181430182209c34f81e902be06ec3f8810b14a20ea415b87f90c5a382c3bf41bb82be06dc33b88a302860304413869f007300541028b330abe15b408988990072078422b828b0efd050e0db88a3132e050c11f87f10376057a0a1c8a3036e265c3238189157e2dbc0a18701122106ee0db8997165e0cf20c4c8a3036e062410780fb0cee06dc16480070376179413c869f06360d7a0ddcd5b104e0b2400380131146191c0db81df132e09cc0c6867f0cfa2ccc5ba8517171630342db826f04e208ec17682870e921d8c0dd84b5076218340df803f0aaa17145928868837f1dd445181df04e603ec44e81bf0ce61ca423583bd0ac60d4c0fb85cb06fe27ca0dfc0fb0c52193c32882510b620ef43bc837d015a2c441f1850083771104232867306fa06fa0c4c2e711fa09e44cb41778c8e0b2c3318441037603ec4a781bb036e19dc32b869b0bca0b2c17483b5031205dc27882e6837706dc32382cb0cc619dc32b869b0bca057c27581ba85271a5c0174267892e00ba037c2b3052e167426f867312361a54054806d00de11dc1bc8431048214741338690815309545a6826305260904054836f06f20ebc23b415782ae001a0a8c151000d0e26425853715660e24560458f88d6001a038c071000d077e00d81de824f049c00343958c4218ac32385a2863711c415fc75d1095048e15f82c1046e048c167415b8d32056c23382b882b71a6418d815b0d320bc20adc3950b2e1a642ea867508e21e440ad802f0d3206dc2c786c71aba20721cac15b005e1a641ca458f82b600bc2c78699036e1b1c40e88ff0fcd175634c815b005e17541cac193072a1d122eac15b005e1a642cb858f036e1b1c41c85d505e220722eac2fd0d32175400380d10d5a19d22eac69908e20ae22c7c8450d8e2272299c5d50fa10e3617e8303060e0e32098c6570882119c340858f0ede04c20adc2730a6611b40ad45338a661e6440f8afd0d32195c641877b0d011e66139846702b51dee64582f115fd1dbe3478afe8ebf119c2368afc8a67193429947598b2220e2387c785108104c6233846d1a8d049e09881268df7105c262445f805e11c434f845f02bd1a9640e8a5910951726549884a8b7b02943f34567891a1d443718353024a2fa2204c4090fcd149616588fc8813000c3f843618b7a00ba0d6c41900c2156c2e48457065206b42048846859f0d8438741d595f611b42338bf501ce19ba0d0c1a1000d032615180c9087a072416781d5031631c450d4483802a0e0a222c76f03f6173c5364301883206b622b8482805f00bc41a8613109901163c085870d6100be0d684450ffe00bc02282050a9e177434f4045888a21343ff802f008a233413c8b810133181c0034045805e1a642a7402f909a159c0d6802f0bca0114003891517a60bc2017c44511861ffc4528201035a00bc07d853d119a09e456c8b8102ba001c18086710ce61a7c2bf8098835b06b4467430188e20c0434f85248d0711b43af452593a2149230acdd110690b3e1308a3881670b3c059410785ee2c8408345a7895a0cfa0ddc9a50c7619f451f84250375001e00387d28943317462b8362800f1f2400380b50fbd120e1bd80610d9e1a843c3422186e628dc05c8c1f1b6a08821cec4a10a610d2648289c3093d0a9e17b85e2828f1924428412d8c2a192c08184fa800f001c3e440858cae19c433784670aa61a02003c0850d4e04b409a87e1028e1f74003866f0ce61a5422082a6800f0214353812d026a1f840a387dd047e1f0c09681350fc2001c34a866b010a1a9c0a387dd00061e841738d7106922a6437d87c6800f0214353812d026a1f840a387dd09be195c3388d0b0882001c343851b15a2119c153cd710805001e04281350fc2137c21884770d02125c24d8683028208fc3e1800705b9051e3498147190619bc6858431073904b600187a10d4e04b41a487c300260804153866f0ce6110420186950d321f8403987dc854f000c3d083490f861a9c32b857f04e617043ee86c704f217dc175815d15da0a9c20140858f92000c3d080850ef604b41a4c1e3056e0d2223ec47d17c102163bd87c905d20b9c3e48483031e083c04285e51776082c27840858f92120c35287df0d4e000c3d087dd1ae208143e182e70c2609bc3e38403056e078c22083830109120e3e480030b4e1f746b882e705d209f40ae84828b4f))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc1dd89f51aa10296425844d01490df60e6848310890dc62bf81e70a110dae2bc825486d309bc113434985aa0d221afc14104fa0ac412c826706550d76038825486a3038c06d879e865b0ac419682aa8693163c57e42d98652075a06bc0dd01ae1e7a02dc2d9193632443fa8c890392016a043c4c7010e0cee0cd80968667068c16f84c882cf059c004841503ad0c8613384d710810c6e2068218829f16dc1908174800f053c003415382a6001a0aac155000d066e0cd80068347068c003430588e2001a171c46f000d0b7e234800683330664003406980d2001a0a6c14d000d01b6036800681bb037400340e381c6001a0cfc19f000d035e06b800681b7036c00340df81be001a16ac473000d04ae095800685a719dc34f42b98cee1292046c677011900be348802e85631a1c01742ab8d1600ba154c689005d0a46346802e8517126c017427d8a3600ba13ac49d005d09c628e802e84bf176c017425b8ba600ba0bac175005d0946349802e8487137c017423f8caa00ba11cc653005d08b631a802e841b0d241cd41f78c3211820fac4d1052107660ec864483d711641e641e18a8228220dfc41b05a906ee1ee8718800b18bc00241938aae08b20c7c2b709b5062608981f482ef106c1e8416f8aae14620b2c28d0675058622b86a082bf1b1c0004135826a00020a5c001107d050e22082cb0ccd04c605a87fc825319b4236887a8217056c1b841078ce219bc6858553026103fe1ff832a81f3097c57140bd8b86001a058c495005d028e001800080a30004001805081371a5401740378c8e242a009c09b0bca00040098b71014626bc1b982ab006d028e5b887768137000400981df16e2026a041c01301060004163809b85560dcc4d785a1036223c2041c001058e0aac1b98bbb135e0aa401bc03703621a8a01bc2c7006a1c5424340138062000441986a70026083c48a8007006e020c0ef870d005e1b1c08581430e35020e48a8a9f0106096c61482611875020e0b186a70006100c2208443089e12a41c182eb105a09f416983630dba2a2c0a34037806220cc0008013122a083c35386150106077c5c48a9f006e09d462184030882110c1c1882d014602c40bd809b09a60d8a058c0030f4e245413a84030886310c5c4820f05d212cc61f85ef1042144c17b83ed0bc6051c19986b28147110c621827517121344104809b096617bc65a84f70522074c1f983ed0dfa0e9430d409b85c605ec1dc83630c922b0a041c9150d4e09cc64186930daa1104037c20b080500de175891517122a7c01b80398976026c2014037953e000c1758485122a001c35382610416081c2fa85f3067a12b405e882d0b9a0fdc1fa8027015e13b427a812d0c35004e0008031106602c401b8dd1005e00e40ef8d1710661f9470a82c90106004c03785f304c2100a037c0a309622e2424286a7000602f4100872306c61b4c03740838fca004c353844115b212b45e54037806220cc3f2801300021a9c00180370882129c1c1815f005e00e40ef8d17179500de01888330fca004c0588e1500021a9c01b826f05c6345c13c8271096a09cc01c83b1005e1b1c32384eb010619f42b185b7164a248c30640378162385416487e5000200c441986a700061e9c01b81df04e600e401786c70c8e0fec041867d05d613842db81710afa08f41198757058a047c0a7806d0486307201bc485000601cc1848ad9095617d42fb8565006e0984169823b06c61d5436b87630c962d5407c8593004e03542768ac281f327d471f83f4806f0c240398037070e1d443aa83f50dc60b4c30b8b41178d02f62b18581010620b2058c001006220cc35b80391a2e0b9a04dc4ad080a17d42b285f681071e7405e8afe80df0f743258b5507ea10bc01380b101a900e6353870c806f113c1ae82790a862e241db84910bee0e1c4fa403185960004228866318ba1e04527863d070e0ba4173835304b61c8a000c61d006e00c410287f116e61ecc00085251145000601b8001006208143f88b730f6606340f581b709d600e4017864d0d26077c1b48441122a1cd400388690ab219343ce872902fe207a018c06f104e00c40008083022e228a041c06f000200c441382cb0c8219842bf85e880df00c400089af038615442bf85c11566228a01bc083007200dc0174031807200bc01880b5114600de34a81b6806321a401c802f09be000401887f1006e077c1dd854103ce18cc0838492806f000401885d90fe100c643480010226026c0188037007e0c34182403790d2151c04d81df036e132c13c8a490afe00c410780f90002044c01c802f01fe209c0f88197073e0c6401b806f04a503fe6ad82e6813700e401785b702ea15140ef403186fa03fc2a38001022600e401784df09d6026c12c81df063e0eec2a28a49006209842b287250e72173a07fc00104de09e40ef830d007e182430640f980020054041c0b51145000644e80ff029634840b081df02ca001c09487f104f21ecc01c802f036e1a54355882701be081424282eb031e080404187730a060eec1db8869163a00040e181cf05661304317889908321482000c2d30dba08ec35c821f16ae014c1b1800107c203e20b2c14b0fe205840ef8279007200bc0b281b70592257c34a416582c204a609488a282c3052c3f8889d007200bc0db86930d2e228c47082cb0b1a) (ReplayFast.packedGroup 6 0xd7c114406582b621d417e80df052614f40d08b2b048605d40d4815700d201b40328115082e0cac27d84cf04b106a6220812713ea08e41e888ae80830d3c124834503be01040aec9d101360212020c001034220cc06f81a9083601040e183df000206a420d80410882049c0ae84f513ea22bc10283b982820ca416343b184ce00241e883b10b6e1e0a0aec2790a7a03ec2fb820105d60574576404181be14f40d08279043e010408a41a981be09e400081a10ac221d40d481c3039e071c1dc83df82ae01b41c382b2877321d400082fd0882049c1f1856306ff162437f41a985fa14f459589ef09f6090c52f84cf07ea06a42a4844106560ec413386fa869f000412486ab068b212c04d81d48687090c11c835e846b0bf429d8cfd09fe13dc20f802509aa08d41ad86f503a5092605a87e703420004124881d02960d0c4248293068a106c1e784cd001205b414583b504310d1606f87e710720d1441c82fd0fce14f40d0834f07ea110432c815700d201c40368065022a105c195837f09de073c56186ea86ff0a4c3f3853d040a13ec26782c715fa0d7611f8360868b0d7417e86650c0611641a2435d85fa14f4301834f07ea116432e8344869f18641ef82e10dd50d1617e853d156233f427b81cf06fd0d0e0a58001070614f42c3881d01be2c7c69481a1146611040ab806d040a20e41a2816106850d1641c841b10820f0c08a847b098a0ec41a783450be216dc11743438b3a1e7a124c7e7151a00020c6c28b037d000642280010c2620b2087c3ad06b90006000884481c303e41cd40d984b60c6a000c0b51182057c12888bf0002043c3c580e101b21dc41d582b709321fda087c10f01461ee2087c8c102be094445f878d056e1fdc13c8b81000323040af8251117e27441dc809b00021e2c1a18ad90fed0006460815f13a205c40c3818d0f72037c2ce800102ae19cc036824917aa1dc2000c187031a1ee41a187f70882043c00043b98cde19c468585530b1e35ba128c25105e10ede3168b31070d0e9620b828b08150e5e06f82b4870f0a5c577436b8b0e28ca125c36b04950be63148673079215fc2a9820f036a13dc27f841f075213540e984230dea1ce41ad83b704ba1be42f842c7848609f412c417982f20f4419540dd80da03740ab41db8ffa21d446082f900c2247c451883303b6106c16342f982261ff443a85590c6e0be44574355857e150443a85430ffa14d4460891f0a8221d42a187fd114601841aa841b10660b1e42582c7054202ec06881a102290d562a088750a861ff429a88c10a5e044c2938637115e076c17cc0f10f7d076e48f80831095027e5a2809e836f0a540ed82b2814b02943f3416d804e15fc2208a93004e0f341c341438c3e009a04ec0a303d1009e0ad8293004e050c12f816d08620b7c0df809d07721d7204ec14302b60274352416d828602742bb839702b62fec52c8afe82870a4c1cb814307a2189c11f823902d9050e01382930882050c218843505be0d84158808f0c4606dc0a582f913ea273c17b80bb0e9e0f3c20d800906aa043415742f982860b7c0db814b0afe11040ad86a503561a3c3338832836f15fc220884102b624fc4574143881a056c1cb8bfb0afe050c57e416d8f36099c02dc22d0825009e18683970afe11040ad83e300b622740138577013a35bc4168a5b05bd009e1cb805b074a2274437815b088215fc1f182930afe11041e888a9139e27d401382f902da02bc10488f10c7e197a0b6c293072e0d842068d6e80b70a4c1cb805b0a4e23bc29d8d2d02ea0a640b687ea80b710340ad81b705260e5c1fd805b07a221ac434844107b615fc1f18a1d06c2134439f405b836e056c220857f07c60e5c2bb809d02ea287441089ad08460b7c0e8805a87f708fc11c8a1c836f0a4c1fd82fd036d0fee2bf8441155206da1f1c8751182228c29d82fd15510f46133822d056108a6007879b0032005c17a8258813b08a40ad83d1056e027442583af02ea0f36186815e813b08a41e882b70aee0e5c1e6809d05be08145ae409d87a217ec11482b70bfa0e5c2bf844102b6299c21882d1134a097c0ce8009061a02721e6c57f08820f321e8c5770bf60e5c2bf844102b60ea416f81b7057e0ee43d480c719390ee62bf8441127d0a262cf80030b9108a62ff85f904520a2418685fb0afe11040ad81b707721f9c4258205079b2a4c0ba43b98006057c3d183b5840a05d2144c5ff0bf215fc220815b0512147c12f822915260eba144c5ff0bf20674144822983c608a2144c30d0bfa15dc2fd83970afe11040ad809d001210c45fd80b515f902760ad8417083606dc14481750a9a08143fb87f3013a1faa1d7c2050ff90a260af85c882db10dc12182b1055212dc0b6828887530ef457e43a5847e08e46b742998486189411f82390f3605e2006c00d05310e6e32382c516f619fa1c4c849070f056c4254383908a0bf42c3853b037a07ac30184ff09ee00941bfc0af09b10df625883d9044311ec2f041c5865e19a2052c0a511fe2112052c14b014a212401f81c510960dcc11081c319d61d3417b86030cf2116431f83888443029437881c59092008447f8845007e219a052c2a102960344052822110960c141be829e814b0a840a580c501a6150c05281c50d6a1cbc14f81c3039a211424185c102261544220850f1072)) (q (ReplayFast.packedGroup 6 0xc01380131039009e0a58003002600262de8a5b1095000e004802702b606d402180010296000c251805f045a105c074830500fa026c13389d107a208b4155826b0b6e0ffc0588177012e021c1d282b7063e0fac244405f80020024021814b004e000c251815b0c2602fc04d89d1041e041c08c811b0836018402f82b7076624e44a4885b01221e1c1bb8623065a0dea02fc0270136017a08dc09b0351046609f811c820f026c4e880c3020d02fe41482b7076624e465f40278086050c0008009008602fc0a58119004e0a4c0da811b00fa20cc0f182b7029e21d403081250592010a013c41704ce05740da8027027604f412f8175012e01d41d2415d823601f441981e3056e053c43a8061059204920a7c2fd07de1b2c2c0858906a60b245448d7105d205cc143411996da046209ec1a507a504661078216817f052c0018119052606d405f8b6d115e184c41981e3056e030c164811d027a21d208cc1190287052c00180b5019504660a580b5115e046c0a181b5004e21d429d813f0231009e146841b079e009c2084143823601f441981e3056e0b2408e81ab027b0184092c36905cd047609e82e88237030c47a4119829e1cb4366835d0db1030e0f182b7072d02c60ad809b13a208b4133841701d20f44155846d04d6256c47483d68123018420d847b18560c7c08d811909720c72043c22d04ce0f44155826b12b6046a02fc9d1020d010e0218344809320e417e87948087052c024845d001200040438293036a010c004805f133d021e02f881d0296012422e80090002021c424809110720f3c3c883250286103428387a915fa031c05889cf098610544204091841e14ec22e82fd023a0fd41fe86cb055a16140678a5f03620772043c14b009200041c1808680871ea40638042810f0b442d6405f8296296c024c14b000200240438293036a0e0c41c85870296012402f87a9146607ac2248641011e0fb40a380eb0719023e29a8587037a1bdc27b4087801200040438849126e023c06188390ab60f3c3c8861102860242061c14b041e078c06187a905fa057408e86030afe16142c68359049a1b9c119864101de0b0c5a08b0d024905760a582fd0a76083c0f180c30f520a6c08e858d0cba180c68186a916c6052208ec2fd0a762aa430184590469030e06f89210569023e49b88490296195c107881d0d4a023c3d482811072156c1e787910c220246206850704be2bf4058833306761322047c8490cae16cc29b82fd0ae6180c14f81cb05fa180c11a84590cc9021e0a5800900020e0c2c38049146619040a581e3010e00ac23140879072017c3d480f1088221042958267082a0f44138808680bf083c0d080df12420472024c58715662072004c0c300d6030c00487fd13a2026c337868302ba19c2004c0c30fce00240a5800100920a4c0c684e88093117416b8001009e34fc27487eb08360f3c04881a3051e199c2bf81670c1e099c058825b04be023c5ae819d00be0e44024415d88ce049e2a98b5c81870574004814b0006030c0cd80ca818705b40ae800901860a4c24c801a8187052c0ae8009024e126408581df018604ec1d781748277105c133822d12fa0f42061c001115e030c43a841b079e02441da8219004f009c36c80b10985030e29e82c907b60f2c17e89eb13ea1b2c06180cf027605240e388f10e820b9413b821b078e0cfa0d5c87503532744337867108ce101a09fc2fd13d604fc4fa41a382ea33740e2419b85ae11744a9418d85ae117462d416d8002052c0ae800902da026c0cd809b03560a4c0a5845d03be34fc2d6416d80020574004816d045a099c20b81a3031a20cc4e8810b07a20aac135819d0761068e133800102960b5c22e86ab1a7e208433385ad0afe059c0ef416d82ba0004004816d031a20cc0ad8d17170106360c6814a833720cc0c6c1cd12d505b60a5816d08ba0b5c20d86ab1a7e20820b6c14b08ba0b5c3558d3f105227d433388210b5a0bdc2bf81df02ce0f3c048847b043230ac12f831f00bd059e1e78091037e097c10c415d824e0d12048c0910319049e0a586ed001103a604d89d104ce0f4426383990555012620d867a80130124004806b88121e8a024c00900020124035814a8197128c3df406b8006128c15f80cb00d605c416582e88197000c06587bd0526110416f82e302da0ef411c825b07a21e144fa82fd0b2208140e240cb800602fe2518b6d057d01960718760809305740048001109601240a582930f52019405f8839079e01ac0cd81a3012e097c10c831b0a0e0ea411f83d103ad02fe05f81cf0f52032c0b8853f13c211640578338817f0a4c05f8839079e032c0cd81a3051e025c12f82190c2215fc4d6832e8197019403540bf8a7a1ea417e89ef017e032c558858d067101963d4829308820b7c171816d075208e412d83d1108227d417e8839079e086414581670521012600487a900022124032814b103a1ea402481c301b300ac1e440698a7a16dc10885f2809314f42c38a330892110458f81eb1a0a14545ab836707e614c403581710336068c08280e9012e012412b828680cb0004020cbfd02950026124800902ba1ff2004c24903420d3c0a5804102b60a4c419806508360f3c2668009024e0a2c06c406581be0a4c0ad8001034221d417e80650386118c1da81a902ae0814038824306c2) (ReplayFast.packedGroup 6 0x9c02b80bb01ae0a8c5aa895d035e07dc0a383f906b214c41a984f50eaa03cc24780f50ed6310c1434057809213443d4820f0d5e009c41c806100ae0dcc14f81c90d6a017c1ed81470c361014325810313e9017e29a86af06e60a7c0e486b50e5e00d43a9820b06460fac2ba80f9080a1c243008491085a192c161405789a214d4357820900ae0f6c0a3861b0c9603d4298812d053a257202bc53510721ea4420841900ae05c408a405795e6134410581f7028e186c325807f0a6203cc57385aa8093083c3d486af004e20e402484531b7a03441fe82a71081012610787a90d5e009c41c837b0486018402480bb01ae06bc367873d016e21042db826f0786273c2538ce080ab0c0c55440498f52083c29a86af004e20e41bd8061009205c402a822b04de0a140ac805710820f6c0a3805f04c2081c2fa84ab0785017e29a849f078233842fb85b70b9e1624117876d063e0f841a94055841e14d43d486af004e20e40e181e505462d5c52f8301018a040442087091aaa0e7442782070c96127c573836701422f246704049841e14d43d486af004e20e457980550092070c0f282a316ae0c04062810110821c2425a847d073a081c57340558f52083c357802710720184137828502b2066402a40578832045202ac7a915e61abc0138839022a106442083db08fa03d40a3839d062e081c36186bf05da2b9c0338057014d01261bd80610455009e29a82fd04da15cc0dd81e1039200d451d85830d7215ba011c0230146000c01387bf002e008c00982b703c624541cb402780be008e00b80030002212c0138003002e083c0a58049010e06040638451020a0154011897a810f052c49b8a5d103a078c2288a33005615fc12a806d00cb06dc65782b2809311441b58000804f1ea4013814a808306b44204027841e212c2288027036a01040f18921008b0c940244041903a212c29b8044804f114429a858705fe20744948c46802f005c20480170fce000c013804109d2014e12880828083005c3f38003122a005c3f380030002052c01387a30106274406f80410ce611042c782d516ba01bc00185e50486050413e82c703f215841a3834b080604540b88c288083037c2ce89d10a6a01042bf866b00a601942688a0b135a13dc3f581c305ee0acc14b876500da215a032c42301be090c35e80950eca0ad4036815702e204346148af300760bdc2894041922a0102029c3ad024d010633788d70ce1005e00b80270002014c051884904a2010440e4053802e028c00b8003000214f40a58053030211540638737168a114c59a8b551072210428283d90e1211ec04085e080a7000400b802f0295011e338866f0b1e039a017c0fb05762ff440e83ab06a20abc15a829715e1005e0a5802f004e000c043825103be09e45f58087005e005c15d83ab003e0f243a781ef1861007e06d8064802f021c013825103be00bc000800313a2037c2ce8097003e134405686730882163c16a8047002e0244184853d09a20b8413c821f0406014c35d86b906ce08ec0bd8480815b037c29e857f015a1da427c401f8002000c01389d1010e14f412881df005e025c06f859d04f20a6c12180ad0ce611042c782d50612011c00b801f0123070c159829706ee01b4048401f843e007c02986bb0da60d9c37080af01a9011e29e82fd1b262aec2a281e1088e011c0e3837e815b037c2ce82790a7a27442bf83ad0aa619ac52480170d7a0dd4036815702e22b6204bc0df0b3a19c43378d0b0882163c2bf85531576005e00780170155021e017807d8106000a018c66f0ce2163c4bf402f805e009c00180010062052c2298251109214f4034c063048e0ab438483a6806300043ed881c805f1ea40138003000200c412888490a7a037c2ce89d1029601f431182970f3e01b40f780910afe039c043858f02ae05540cf819901ca025c0348265005d02462ce892b0152094a043cab109fe24b441c407d84a2212429e80df0b3a274408882b30f3e070c056820516ae090c043857f0b1219cc220834903661c5c1ec83f5060e01f2043c0ad0a7a2ac458f84ff10720c0c1838161073a2102018c14b103a00c429e8109039a283c062810114be0fd4276861b0ad207f4096407d90720ee442081fd073900c629e881d0212073450780c50202297c1fa830304da081441c8b1f09f223c426784d3073a210410087090c6e11141978848804f009c018404383921cea018c7e7000600c43fe4027804e00040018043010e052c29e8171012217941da82eb122a081410082770486100c03e8767065e08bc0fc8329099e22bc17080f6812305c456c81de810f010c02fc14b1442000a013c05f004e010c0a580030996021c51087fc810f052c0018a21057e000400183b50bca2454102820101be090c201844102ae0544038806d00fa21d4197822f03f216543cd84e502560bd203ec44f088614f417e8087156213ec03e84d3008e1cc419f40878422084c2d382ea80fb0bf40a480af1631010e0a580430005002600980091039017e001802700be01f404382170ff9021e00d8031122a0ed415f814b01be08141008243080611040a8815700e2021c11f82390451021e12182a9056205a40b5827505ba1b6411481410a6501f6000800300be04c402f85390073052c13c8ad9030e080401c405f8296010e59185bc804f))) (q (q (ReplayFast.packedGroup 6 0xde01b80030c7600440008cb1008900de0088003000218ec2288a930b1a16146588205008100460a5800300b6020404881a1000201540af80111526110402e881d01be054408f8001000614f45498449163e18ec37280030c7608046cc82c50ae20b3c11b401180b6000402a865711f2000c000805b0b0a18ec02a86e5012203ec29e8081006e13441708ac30da2004201bc00100aa000c02d863b006e161c2c286e5000636646e8897700e3000c6cc82830589016e040809103420154001815f0712212c18280a1103a00040e680030a7a2dbc0388b1f16ae1abc15180c500b5028606f80a10b3a055c0a880e700da04ac3cf4071800215fc050881d039a0a8c05d80708143037c038c1570ce601c45fa40918006057c00080550b3e083c040802e811f07bc07182b280bb14f462983f3141d016e5708b8307350156001805d00aa057c02d881c80bb000c0af838900aa207402e808f0006057c1c485e7170637445b78647000214d402a881d0102024455483030b9a213c3cb8bec8123000c0af83890bce374402a881d000214d404084250aba0c0c2cd83c51931023e00085810b12000c3238b6f1ba22e0c2e6884f13221e5c27782a280bb000c000853500aa057c40e86af019a10f464c805d06061b84048405d8102000c00080cd13b6142c2144055800602040af87e70186167c0008055071207ac31d893703c6017432f857f049a08cc6e88095085a0b1202ec0810006057c3f380c30b3e000402a838903d618ec224809480ab000c040815f0fce030c2cf8001014218ec1c1858703d620e45498449011e0bdc02e80548143000c04080c30b3e000429a81e302be212c1828d9901e22cbc05085b71082148c41c82fd13d22aa405d857f1255028600180010a6a057c0408dd11b3203c40778b2f16de179c21285b7108212342ae85230ea60c0c2cd838110721c04447833e80470eac011409581e203bc6e88d9901d6159a048cd03012e276a040c00302be052c0408091012a277c40e40978002072404b409586821f9a048c14b0006057c0488003000214f40fe8201012a02bc0568aa9055a0c0c47880970e160d9405040af819e30d2056c45b0896000c00081fd0402025c05684d30c862b0a056c45b0896000c18b8711014308dc32381210589025e00185e70a610256000853d012a212c0fe82010afe16242c08097048e0ab400180010dfe14c427683dd1321025e220844b0ce60c5c31c871103fa048c11b81370589025600185eb00010246001815f0296021e3768388802300440ff85308103000c2cf815f00fa0e24040814b018e000c00080ef0a6a191c5b78ba701e2374455f848d0ea61d4438082fb06cd0206001815f00fa0e24001859f02960004063817d0a6a34145f1407d8dda052a02fc27b09e50176661800280b702cc0004045802e114400184e90002057c3f3804500b60cc417e842113ea0fd442083d90865016e001815f0cae0ae441c845100062a4c2bf84270b6e171a022c4510002297440e892903c6011200bc14b0006057c00b87e7133e24dc2748003109620742cf827303c60954029810f00da2fd4032814d0ce5005e001815f002e1f9a025c6470005005e001815f09d2005c025857f00b5012e000853b0095016e000800304da212c010867508820f144f440178006057c49b80170006212c41c859f04e600841d189db084e19d41a481c30af6093200bc0031666057c00b800100061abc268864713be36645618b750412038202bc269011901562cf80f11082105402a862b0a4101561bd841506521b3c2ef835707ce01741794053818e060410e4051865237441ca8220808308046cc85170e6500ee121814104fa07e2013c453168a1414420847b10e21782011c3510569005e02088388007005c0018023004e00ec02981b48077009c0018915004e028c0118027002e000c000803b00aa14a410589d1041e052c028829b0412100c2208443089e19cc2bf89ad009607d40e981f70dea051c1ad4055802e030c03e8026809308cc15e403b8046009c4e88017041e000c000814b0106030c02480550f5a015c33982d50075015e041829b029614d42bf83ad0752015c3c283db01ea051c1c78c9909fe00945b1405784860f9413a83290825015629a82fd077606ec19b804b0afe160c339872b088227d4193404b85fa06ec554844f0469012606181e3048627441b78553028209f411e801f05660ad414b81f90efa0dec112806d19e100ee2c783a8804f008c00b8027036a094440e803113be052a018cb9513a200c2013c14b000214d40018023002e009c01d818108a6334406380f1166a03bc57985050dc220e442083d9010211ec16c805a807703c4024881d0a6a274407780fb041e0154105804b007602ec1a88b5512ba0a5404081d9069219cc2bf8438807720e429a881d09a2082c0f185e50566019400e806d00ba00ec17b8311037613dc17c85810b1211045738081095d012e17e8a0b037607842c0858900960d8a02ac84103c6015441c837b0d9e0d44159862d0c6d015629a82fd077606ec0f0833700960c9c482872b0b060972024c0cd0a6a0322013c0030002005c3d48341004e2072021c6af06e60a7c0e480350a62160c2278054804f14d4024802708a603441fb83fd00860a8a013c535041e1ea4024820b0d5e) (ReplayFast.packedGroup 6 0x1cc052881c8003009c0008011003a009400d80030ffa212c15f82791702019e09380df007e04dc00783868007049c107810100060afc19882b701d5009e03e801100020074013806701be0094093803f0b3a08c4007c1a100da037400382df05c604bc0078b4d0495019e00080670296117407982d10cce293c17b812080cf0004013805e803f007c1a8405f8576049c1d583c9003e16d2026cc9d012e2b2a01fc29701b604da013c001020e0044000801d004e052c22e810101e6078c03882f705a2293a013c0ad017a03d408080f303c601c41c9824301ae0ea411f82df07d2009c1ba80e3028d009e07a81e301e60a540a6401d800203cc00e81571145007603e8001007e004402f814b0c76009c09388590036150c10085b501f6037c2ce8137052e1e7c6cc801d023a179c0fe8b83073603e441c804d01222b0a02fc7e7081207a40698134807f000407a803f1146212c1e68858807f000401f80f50afe2d1c0a5403f800200440a5863b01ea078c079810100e20e4c2bf80c301ae167c1d482890846116404a4025807e019c03c40018022000402f8013004a01dc04081df014e184c3f3402580ee019c0ef8025014f052c2dc8148804b019c0ef814b0fce366c0124081807e01e2033c175052601040e2405f80020202026c6c10dde07ec0ca804d077e09ec02f80a70b16019a040c08109fa0522040c039103901e603c80f302ea0a4c08d829880f3090c0798175052605e2000c013000201de309884a8003004c08080f30a6e19040008660804b26bc15080b9183e00940d8848a809f1d1c40e403996e204d2009c81d016a20ca008c0130022049401380f30256049c09e8117023e044c1c8878f0632094c2ce800b0151004e00980790022009c0ef8a2d009e1ff41aa8038802701e42de8011004e004c0408077002f005c01cc03903bd0206040814a80f3004408081e3020e052c0798055057d00460a5801301e6020c40e80790022034409582a3125e00860e182f700a10046041881d024a02c401081df10720eec3f380f3023e11041a48735095e0b1c0b180ff002102c60a580e902a22104095811f08f203b203cc083087e207202ac07100aa0bdc2bf8078810303a412180f3024e0424038857f05ee01e409f8081026e08fc05d893480f311445268ab68023151c008807901620d9419381a7092100d601a804a80230eec4e180ef0402004203cc0b1064e1cbc39586f3088a01e40c840b19446080410640ad848609c407b4013802602b40798155029d02b60098083103a2ccc0588840804300fc01080ac816305440a14013829603cc00980b102af212c0aa88588163004c0a5863b156e15fc0848013029618ec55b857f01ea30dc0798027024e216400d80b10b7a20e41dd8c8e8027052c009884b1c3a207207ac1e301e9055601f804282a700cc12a400d801600320a8c45701e603a429640a5859a02920a1c143029f0b4c09141438042050a01dc34301d200ea040c05b01022fea0a6c1c1030a09140a94037806e06d20a4c537014901de57284e915ca01da0a3c06d02ad00061b8800082871c8400041418cb6000209fc3b70001000e00181da81330264000409f8006027a09ec197000104ee0f9800081fb03f4000413983ce000209bc5a5000104b62d78000822f045c000412b8b820002093c1f10001049619e8000824716fc0004121883a000208fc483000104760c48000800b00140004015802a000208dc4e7000104660c9800082270e7c000411182de0002087c0030d4504362a78000821317a40004107831e0002082c1ed0001040e15280008203100400040f78e26000207ac493000103ce089800081db174400040eb83720002074c335000100fe01f800081cf2aac00040e182ca000206bc17f0001035634e800081a7060c000408b81160002067c727000103263828000818b1c7c00040bf8dbe0002059c6c9000102c650a8000815f294400040ad90ce0002050c6c50001025e60280008123000c26e40818b320002038c50d000101a62aa800080c70c4c000405d862a000202dc54b00010156284800080a3143c000404b8a220002023c4e300010116270800080871e4c0004041861a000201bc557000100d61878000805f156400040278bba000200bc1310fcd004619389050e56062c3a985aa800713ac000c14b002200bc229800302be00dc013801716662104000873703022cd441c820506f900060018011000200dc0138017005e114c384853d01d900be01b800302be00040088027002e14f4107802f166621043238d99040a08040288517027220e403882fd1341009e02080350006000400885350bca00dc0af884b05a62ccc0218cd1107209fc013404395f61a14023404180060004008853516ea145c01a8d0501d607f40088001074e23c42c1830a806b01040018001002214d401a845300c6057c28b8b6f16ea10ec1438b51074216241a940418022000429a803508a601a201ac00302be00d402087e7133e167a020c0350022000c5b78647006e057c5998d991ba207f42dd847f02720b14160823705b61c1c38e4035806a010415180358022000429a80030a2e191c06280d3006a2d5c52f838d0f11010600081d100222d544ae80970096300201ac29d018a000c00080110a6a145c01a80430b06134c32183f1083d)) (q (ReplayFast.packedGroup 5 0xe40ef800b0526007c01d8130803f03541c280e08037212c40e8a5d029500660ad8273003100260ef8041001200540ad801981061ba440e4009803200ec0048071042e016a004c009029500660ef8041006e04e414680d50036007c177838501c2183414980210046009c00c4023800200cc18c824f06de015a010c00506da0c6403080b6803f001409c80590455006e0a58083103a212c29b86b0802303ec002c0050146004406589150002004415f811f0882052c00280a300de032a008c0b5000b008400f834502961bb4010801f000a008c00d80111095001601080230002007c00d884b0f5200fc0a5802b009a1d3c002875900ea188c19080f108261c3a00dc9250035008e3d48021103a052c0668099141a212a010c001006214bc3d4801f029600840c080c7168a1154229873516aa01fc3b585048043052c3d480230b7a0084093802d023e0f2409e844114dd008640e80cd0256047c220834913b60ff40228020809b078c15980650c5a0412011c14b0f5204e4027881d005a01340958023017e04f4017822302a5013600087a90296013c40e803f005a04e442584510056013402a80050c4600bc07880750842103c387404f819a014c08f8441009e0d22029c84b0a6e01ea018c0310f52052c04f80868063007c01887a90296014c15f805f14ea2072029c7a90296212401b80d500860bdc40e80cd07fa266c22080c10a6d013e1fe82f701f9007e00f803503bd007e2f2814b013a007c1c486ed00a6017c0274053813a179400f83890b3e052c029845d018e279406a4053809e179401b8043805a010a00fc14b00a601ac03982bf002a167c027812701260f2422080bb07fa0bdc06280a1003e01a439b875880a701cc15f814b0b3e013c2f280af041e014c0164073813a052c027859f0cae01cc03585bd0e6e031c497875905ee01a405040738cae0ae402781e3022200042f280370082035414680e10c160e2c046808904560d341ea404f8b3e052c04e804f14ba085400a82730dd101c601d87e6809b0acc05d80db01c60504026406d915e056c456405b89d2056c3fe404b845a18c200cc0b30031011e3fe803b840a000201acb2f000100b601f862d008e023c17a4003824e0104034808b0096000c1774027827200bc02d8034804b0bdc06440118296049c06c400380c604ec025400180220004001801d81360432001c0110002000c00e814b021601cc08b801501e6049c09e81d50d06047c18c878f097e12f401681150791007609280008007004400080030136090c00a812b007619b4233812880070044001800080370054042400382b6049404c814b03be) (q (ReplayFast.packedGroup 4 0xb2454487b10012006c011800117020ba40fd826f0db6089c010801f070e1eac014804901cd001e004829b00950016011810301aa00941774003801200dc01e859d007e00b400185e5000a04b409e801300c60bba002c009006e049c00185e5007e167401e8007000a003c11840078006005400385e5001200f400b40078012049c026803b0021000e0048127006e0acc3178623005a00fc2ce81df0082000c0218051003200cc17b82ef04a6033c12a805d04c600c413786050482011400382f106f211040728475082600e40368d3d10810026006800b0106002401a801c800b019c002400f801e0012026c3970009012e4cf8004808b0374002403d8186001201cc9f5029500de06f800480630664002402f81560012015c3b3000900a6099814a804f38f40a5400184160002012c1190009004600885d680470514002402180222a2c0a5401f80b2001200dc2b70009006603a8000802b14bc0004013807a0002006c0130c26002e038801b103a002c04c81390256052c06880150ce611043af802507f9002e000814b041e207400580d108a624bc15189c700520824087400b829600242f2801b029e04e409580150ce611041a482d5008a032406b82f7005e0fd44fa831907b22104006804a8013002400a801903bd0026004801b0106) (ReplayFast.packedGroup 2 0x180050002048c0038035122a026a002c0030012077c003800104a20b2409a4001800200140234007800201c2002c07d0005000600180090046006c00281df000e00d4000810d075600ac04d8027005d00060018009000a077c003812700fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480236 : (runProg 6 (evenMask 217) (s2480236,get4 s2480236 0) p2480236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  intro h3 h22 h27 h28 h29 h31 h33 h44 h58 h60 h64 h93 h94 h96 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u27 Z1248 27) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have u19 := (R (R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59) u155 155)
  have u11 := (R (R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59) u155 155)
  have u75 := (R u11 Z493 11)
  have u83 := (R u19 Z917 19)
  have good : Claims4 f s2480236 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3999 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 (R u19 Z922 19) 27),(R u11 Z2183 11),Z2896⟩,⟨⟨(R u7 Z316 7),Z4118,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1205 u22 22),Z2386,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u11 Z551 11),Z1728,Z2573,Z3501⟩,⟨Z771,(R u37 Z1907 37),Z2754,Z3900⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4022,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1011,(R (R Z2275 u106 106) u124 124),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z342 7),(R Z4136 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2430,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u29 Z605 29),Z1773,(R Z2644 u83 83),Z3604⟩,⟨Z797,(R u37 (R u7 Z1962 7) 37),Z2790,Z3939⟩⟩,⟨⟨⟨Z141,(R Z4071 u96 96),Z141,Z141⟩,(R (R Z1075 u69 69) u93 93),Z2329,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨Z446,Z4156,Z446,Z446⟩,(R (R (R u29 (R Z1470 u25 25) 29) u31 31) u157 157),Z2480,Z3375⟩,⟨Z679,Z1847,(R u60 Z2664 60),Z3691⟩,⟨(R Z859 u83 83),Z2031,Z2813,Z3959⟩⟩,⟨⟨⟨Z187,Z4100,Z187,Z187⟩,(R u19 (R u7 Z1148 7) 19),Z2351,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z480,(R (R (R Z1602 u91 91) u93 93) u96 96),(R u121 Z2519 121),Z3441⟩,⟨(R u11 (R u7 Z716 7) 11),(R u37 Z1879 37),(R Z2699 u124 124),Z3774⟩,⟨Z899,(R u57 Z2076 57),Z2855,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4006 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 (R u19 Z932 19) 27),Z2217,Z2906⟩,⟨⟨(R u71 Z321 71),Z4122,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1215,Z2394,Z3259⟩,⟨Z587,(R Z1734 u33 33),(R Z2589 u122 122),Z3519⟩,⟨Z775,(R u37 Z1913 37),Z2765,Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1018 u83 83),(R u37 Z2285 37),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z368 71),Z4141,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1317,Z2439,Z3320⟩,⟨Z629,Z1799,Z2648,Z3644⟩,⟨(R Z808 u96 96),(R u101 (R u71 Z1988 71) 101),Z2794,(R Z3945 u96 96)⟩⟩,⟨⟨⟨Z158,(R Z4075 u96 96),Z158,Z158⟩,Z1121,Z2335,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨Z454,Z4161,Z454,Z454⟩,(R u29 Z1503 29),Z2485,Z3385⟩,⟨Z687,Z1853,Z2674,Z3742⟩,⟨Z873,Z2048,Z2824,(R Z3965 u96 96)⟩⟩,⟨⟨⟨Z287,(R Z4105 u106 106),Z287,Z287⟩,(R u71 Z1171 71),Z2359,Z3187⟩,⟨(R u11 Z494 11),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u121 Z2532 121),Z3449⟩,⟨(R u71 Z745 71),(R u101 Z1889 101),(R u37 Z2708 37),Z3816⟩,⟨Z904,(R u121 Z2109 121),Z2863,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4010 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u19 Z971 19),(R Z2221 u75 75),Z2910⟩,⟨⟨(R u71 Z330 71),Z4128,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1227,Z2408,Z3263⟩,⟨Z592,Z1751,(R Z2593 u122 122),Z3525⟩,⟨Z779,(R u101 Z1936 101),(R Z2777 u22 22),(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4030,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R u101 Z2304 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u1 Z392 1),Z4146,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1338 u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3324⟩,⟨Z652,Z1818,(R u60 Z2655 60),Z3661⟩,⟨(R u19 (R u1 Z814 1) 19),Z2011,Z2798,Z3950⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4083,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z1126 u94 94),Z2341,(R u121 Z3137 121)⟩,⟨Z459,(R u29 Z1510 29),(R u57 Z2490 57),Z3412⟩,⟨(R Z701 u94 94),Z1864,Z2680,Z3752⟩,⟨Z884,Z2055,Z2833,Z3970⟩⟩,⟨⟨⟨Z293,Z4109,Z293,Z293⟩,Z1187,Z2371,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u27 (R u11 Z503 11) 27),(R u101 (R u65 Z1698 65) 101),Z2551,Z3472⟩,⟨Z758,(R u101 Z1895 101),(R u37 Z2716 37),Z3823⟩,⟨Z908,Z2126,(R (R Z2880 u64 64) u184 184),(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4015 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u19 Z977 19),Z2258,(R u57 Z2926 57)⟩,⟨⟨Z334,(R Z4132 u106 106),Z334,Z334⟩,(R (R Z1282 u91 91) u93 93),Z2415,Z3304⟩,⟨(R Z596 u75 75),(R Z1760 u106 106),(R (R Z2615 u59 59) u179 179),Z3550⟩,⟨Z785,(R u101 Z1940 101),Z2783,Z3930⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4067 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1050,(R u101 Z2317 101),Z3105⟩,⟨⟨(R Z436 u75 75),Z4151,(R Z436 u75 75),(R Z436 u75 75)⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2470,Z3351⟩,⟨Z664,(R (R Z1840 u44 44) u164 164),Z2660,Z3668⟩,⟨(R u19 (R u1 Z827 1) 19),Z2026,Z2807,Z3954⟩⟩,⟨⟨⟨Z181,Z4090,Z181,Z181⟩,(R u7 Z1132 7),Z2346,Z3166⟩,⟨Z469,Z1519,(R u57 Z2503 57),Z3424⟩,⟨Z705,Z1869,Z2689,Z3756⟩,⟨Z891,Z2064,Z2839,Z3974⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4114 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1200,(R Z2380 u106 106),Z3225⟩,⟨(R u11 (R Z515 u3 3) 11),Z1723,(R (R Z2563 u58 58) u178 178),Z3493⟩,⟨Z765,(R u101 Z1901 101),(R u101 Z2736 101),Z3866⟩,⟨Z913,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2886,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4002 u22 22) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u19 Z924 19),(R u11 Z2188 11),Z2900⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4119,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1206 u22 22),Z2388,Z3245⟩,⟨Z557,Z1729,Z2579,Z3505⟩,⟨Z772,(R u37 Z1908 37),Z2755,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4023,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1014,Z2276,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z343 7),(R Z4138 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2432,Z3317⟩,⟨(R u29 Z609 29),(R (R Z1787 u3 3) u33 33),(R Z2645 u83 83),Z3613⟩,⟨Z799,(R u37 (R u7 Z1971 7) 37),Z2791,Z3940⟩⟩,⟨⟨⟨Z155,(R Z4072 u96 96),Z155,Z155⟩,Z1108,Z2330,(R u57 Z3116 57)⟩,⟨⟨Z447,Z4157,Z447,Z447⟩,(R (R u29 (R Z1472 u25 25) 29) u157 157),Z2482,Z3380⟩,⟨Z680,Z1848,(R u60 Z2665 60),Z3694⟩,⟨Z864,Z2033,Z2815,Z3960⟩⟩,⟨⟨⟨Z189,Z4102,Z189,Z189⟩,(R u71 Z1158 71),Z2353,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z483,Z1620,(R u121 Z2523 121),Z3443⟩,⟨(R u11 (R u7 Z723 7) 11),(R u37 Z1880 37),Z2700,Z3810⟩,⟨Z901,(R Z2086 u33 33),Z2858,(R Z3980 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4007 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 (R u19 Z935 19) 27),(R Z2218 u75 75),Z2907⟩,⟨⟨(R u71 Z322 71),Z4123,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1220,Z2401,Z3260⟩,⟨Z588,(R Z1735 u33 33),Z2590,Z3521⟩,⟨Z776,(R u101 Z1932 101),Z2767,Z3916⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4027,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1019 u83 83),(R u37 Z2287 37),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z369 71),Z4142,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1328,Z2444,Z3321⟩,⟨Z632,Z1813,(R u60 Z2649 60),Z3645⟩,⟨(R Z809 u96 96),(R u101 (R u71 Z1997 71) 101),Z2795,Z3947⟩⟩,⟨⟨⟨Z159,(R Z4077 u96 96),Z159,Z159⟩,(R Z1123 u94 94),Z2336,(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,(R u29 Z1504 29),Z2486,Z3386⟩,⟨Z689,Z1854,Z2676,Z3746⟩,⟨Z878,Z2049,Z2829,Z3967⟩⟩,⟨⟨⟨Z288,Z4106,Z288,Z288⟩,(R u71 Z1175 71),Z2365,Z3198⟩,⟨(R u27 (R u11 Z496 11) 27),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2541,Z3469⟩,⟨(R u71 Z746 71),(R u101 Z1890 101),(R u37 Z2710 37),Z3818⟩,⟨Z905,(R Z2112 u106 106),Z2866,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4011 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u19 Z973 19),(R Z2222 u75 75),Z2911⟩,⟨⟨(R u71 Z331 71),Z4129,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1233 u96 96),Z2409,Z3292⟩,⟨(R Z593 u75 75),Z1754,Z2594,Z3545⟩,⟨Z780,(R u101 Z1937 101),(R Z2778 u22 22),Z3924⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,(R u101 Z2307 101),(R u121 Z3036 121)⟩,⟨⟨(R u1 Z396 1),Z4147,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1339 u94 94) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3325⟩,⟨Z653,Z1819,(R u60 Z2656 60),Z3663⟩,⟨(R u1 Z817 1),Z2022,Z2799,(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4084,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z1127 u94 94),Z2342,(R u121 Z3142 121)⟩,⟨Z460,Z1512,(R u57 Z2493 57),Z3413⟩,⟨(R Z702 u94 94),Z1865,Z2683,Z3753⟩,⟨(R Z885 u22 22),Z2057,Z2834,(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4110,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1189,Z2375,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u27 (R u11 Z505 11) 27),(R u101 (R u65 Z1703 65) 101),Z2557,Z3475⟩,⟨Z761,(R u101 Z1896 101),(R u37 Z2719 37),Z3824⟩,⟨Z909,Z2135,(R (R Z2881 u64 64) u184 184),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4016 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,Z2267,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 Z339 7),(R Z4133 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1288,Z2418,(R (R Z3312 u96 96) u124 124)⟩,⟨(R Z597 u75 75),(R Z1762 u106 106),Z2641,Z3551⟩,⟨Z788,(R u101 Z1941 101),Z2784,Z3932⟩⟩,⟨⟨⟨Z87,(R Z4068 u96 96),Z87,Z87⟩,Z1053,(R u101 Z2320 101),(R u57 Z3106 57)⟩,⟨⟨Z440,Z4152,Z440,Z440⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2471,Z3352⟩,⟨Z665,(R (R Z1842 u44 44) u164 164),(R u60 Z2661 60),Z3670⟩,⟨(R u1 Z830 1),Z2028,Z2808,Z3955⟩⟩,⟨⟨⟨Z182,Z4092,Z182,Z182⟩,(R u19 (R u7 Z1135 7) 19),Z2347,Z3167⟩,⟨Z472,(R Z1526 u22 22),(R u57 Z2506 57),Z3425⟩,⟨(R u7 Z707 7),(R u37 Z1873 37),Z2692,Z3757⟩,⟨Z892,(R u57 Z2067 57),Z2841,Z3975⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4115 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1201,Z2382,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z546,Z1724,(R (R Z2565 u58 58) u178 178),Z3495⟩,⟨Z768,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101),Z3868⟩,⟨(R u19 Z918 19),(R (R Z2142 u58 58) u170 170),Z2887,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4004 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 (R u19 Z926 19) 27),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2903⟩,⟨⟨(R u71 Z319 71),Z4120,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1209,Z2389,Z3257⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1730,Z2580,Z3506⟩,⟨Z773,(R u37 Z1910 37),Z2758,Z3904⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,(R u37 Z2278 37),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z344 7),(R Z4139 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2435,Z3318⟩,⟨(R Z621 u5 5),(R (R Z1788 u3 3) u33 33),(R Z2646 u83 83),Z3632⟩,⟨Z802,(R u37 (R u7 Z1973 7) 37),Z2792,(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z156,(R Z4073 u96 96),Z156,Z156⟩,Z1112,Z2332,(R u57 Z3117 57)⟩,⟨⟨Z450,Z4158,Z450,Z450⟩,(R (R (R u29 (R Z1473 u25 25) 29) u31 31) u157 157),Z2483,Z3382⟩,⟨Z683,Z1851,Z2666,Z3696⟩,⟨Z866,Z2034,Z2817,(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z190,Z4103,Z190,Z190⟩,(R u71 Z1163 71),Z2354,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z488 u106 106),(R (R (R Z1627 u28 28) u31 31) u160 160),(R u121 Z2525 121),Z3445⟩,⟨(R u71 Z733 71),(R u37 Z1885 37),(R u37 Z2703 37),Z3811⟩,⟨Z902,(R u121 Z2102 121),Z2859,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4008 u22 22) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u19 (R Z940 u3 3) 19),(R Z2219 u75 75),Z2908⟩,⟨⟨(R u71 Z327 71),Z4124,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1221,Z2404,Z3261⟩,⟨Z589,(R Z1737 u33 33),(R Z2591 u122 122),Z3522⟩,⟨Z777,(R u101 Z1933 101),Z2770,Z3919⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1020 u83 83),(R u37 Z2291 37),(R u121 Z2943 121)⟩,⟨⟨Z387,Z4143,Z387,Z387⟩,(R (R Z1336 u94 94) u122 122),Z2450,Z3322⟩,⟨(R (R Z650 u69 69) u93 93),Z1814,Z2650,Z3647⟩,⟨(R Z810 u96 96),(R u101 (R u71 Z1999 71) 101),Z2796,Z3948⟩⟩,⟨⟨⟨Z160,(R Z4078 u96 96),Z160,Z160⟩,(R Z1124 u94 94),Z2339,(R u121 Z3132 121)⟩,⟨⟨Z456,Z4164,Z456,Z456⟩,(R u29 Z1506 29),Z2487,Z3388⟩,⟨Z696,Z1857,Z2677,Z3747⟩,⟨Z879,Z2051,Z2830,Z3968⟩⟩,⟨⟨⟨Z290,Z4107,Z290,Z290⟩,(R Z1177 u83 83),Z2369,(R Z3205 u122 122)⟩,⟨(R u11 Z497 11),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2547,Z3470⟩,⟨(R u71 Z751 71),(R u101 Z1891 101),(R u37 Z2712 37),Z3820⟩,⟨Z906,Z2122,Z2869,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4012 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u19 Z974 19),Z2254,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z332 71),Z4130,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1270 121),Z2411,Z3293⟩,⟨(R Z594 u75 75),Z1757,(R u19 Z2607 19),Z3547⟩,⟨Z781,(R u101 Z1938 101),Z2780,Z3926⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4033,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1041 29),(R u101 Z2310 101),(R u121 Z3037 121)⟩,⟨⟨(R u11 (R u1 Z398 1) 11),Z4148,(R u11 (R u1 Z398 1) 11),(R u11 (R u1 Z398 1) 11)⟩,(R (R Z1340 u94 94) u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3327⟩,⟨Z656,Z1831,(R u60 Z2658 60),Z3665⟩,⟨(R u1 Z821 1),Z2023,Z2800,Z3952⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4086 u106 106),(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z1128 u94 94),Z2344,(R u121 Z3143 121)⟩,⟨Z461,Z1513,(R u57 Z2497 57),Z3415⟩,⟨(R Z703 u94 94),Z1866,Z2685,Z3754⟩,⟨(R Z887 u22 22),Z2059,Z2836,Z3972⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4112,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1191,(R Z2376 u106 106),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u27 (R u11 Z509 11) 27),(R u101 (R u65 Z1704 65) 101),Z2560,Z3488⟩,⟨Z762,(R u101 Z1898 101),(R Z2722 u181 181),Z3825⟩,⟨Z910,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184),Z3992⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4019 u96 96),Z35,Z35⟩,Z989,(R (R Z2270 u106 106) u124 124),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z340 7),(R Z4134 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1305,Z2420,(R (R Z3313 u96 96) u124 124)⟩,⟨Z598,(R Z1763 u106 106),(R Z2642 u83 83),Z3598⟩,⟨Z791,Z1957,Z2786,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4069 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1056,(R u101 Z2322 101),(R u57 Z3110 57)⟩,⟨⟨Z443,Z4153,Z443,Z443⟩,(R (R (R u29 (R Z1468 u25 25) 29) u31 31) u157 157),Z2473,Z3353⟩,⟨Z668,(R (R Z1843 u44 44) u164 164),(R u60 Z2662 60),Z3689⟩,⟨(R u65 Z843 65),Z2029,Z2810,Z3956⟩⟩,⟨⟨⟨Z183,Z4094,Z183,Z183⟩,(R u7 Z1139 7),Z2348,Z3178⟩,⟨Z477,(R (R (R Z1600 u91 91) u93 93) u96 96),(R Z2511 u33 33),Z3427⟩,⟨(R u11 (R u7 Z710 7) 11),(R u37 Z1875 37),(R Z2694 u124 124),Z3767⟩,⟨Z895,(R u57 Z2070 57),Z2843,Z3976⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4116,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1202,Z2383,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u11 Z547 11),Z1726,(R (R Z2566 u58 58) u178 178),Z3496⟩,⟨Z769,Z1905,Z2748,Z3896⟩,⟨(R u27 (R u19 Z919 19) 27),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2888,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z4005 u22 22),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u27 (R u19 Z928 19) 27),Z2198,Z2905⟩,⟨⟨(R u71 Z320 71),Z4121,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1212,Z2392,Z3258⟩,⟨Z584,Z1732,(R Z2588 u122 122),Z3517⟩,⟨Z774,(R u37 Z1911 37),Z2764,(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4025 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1017 u83 83),(R u37 Z2281 37),(R u121 Z2940 121)⟩,⟨⟨(R Z360 u136 136),Z4140,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1316,Z2437,Z3319⟩,⟨Z626,(R (R Z1791 u3 3) u33 33),Z2647,Z3635⟩,⟨(R Z807 u96 96),(R u37 (R u7 Z1974 7) 37),Z2793,Z3942⟩⟩,⟨⟨⟨Z157,(R Z4074 u96 96),Z157,Z157⟩,Z1114,Z2333,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨Z453,Z4160,Z453,Z453⟩,(R u29 Z1501 29),Z2484,Z3384⟩,⟨Z685,Z1852,(R u60 Z2667 60),Z3706⟩,⟨Z868,Z2035,Z2821,Z3962⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z4104,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R u71 Z1169 71),Z2358,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z490 u106 106),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u121 Z2529 121),Z3446⟩,⟨(R u71 Z739 71),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2706 37),Z3813⟩,⟨Z903,(R u121 Z2106 121),Z2862,(R Z3984 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4009 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R Z2220 u75 75),Z2909⟩,⟨⟨(R u71 Z328 71),Z4125,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1224,Z2406,Z3262⟩,⟨Z591,Z1750,(R Z2592 u122 122),Z3524⟩,⟨Z778,(R u101 Z1934 101),(R Z2776 u22 22),Z3920⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4029,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1021 u83 83),(R Z2299 u173 173),(R u121 Z2944 121)⟩,⟨⟨(R u11 (R u1 Z389 1) 11),Z4145,(R u11 (R u1 Z389 1) 11),(R u11 (R u1 Z389 1) 11)⟩,(R (R Z1337 u94 94) u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3323⟩,⟨(R (R Z651 u69 69) u93 93),Z1817,(R u60 Z2652 60),Z3651⟩,⟨Z811,(R u101 (R u71 Z2000 71) 101),Z2797,Z3949⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,Z1125,Z2340,(R u121 Z3136 121)⟩,⟨⟨Z458,Z4167,Z458,Z458⟩,(R u29 Z1507 29),Z2488,Z3390⟩,⟨(R Z699 u94 94),Z1863,Z2679,Z3750⟩,⟨Z880,Z2054,Z2832,Z3969⟩⟩,⟨⟨⟨Z292,Z4108,Z292,Z292⟩,Z1182,Z2370,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u27 (R u11 Z499 11) 27),(R u101 (R u65 Z1692 65) 101),Z2548,Z3471⟩,⟨(R Z754 u75 75),(R u101 Z1892 101),(R u37 Z2714 37),Z3821⟩,⟨Z907,Z2124,Z2875,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4013 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u19 Z976 19),Z2256,(R u57 Z2924 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4131,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1271 121),Z2414,Z3298⟩,⟨(R Z595 u75 75),(R Z1759 u106 106),(R u19 Z2613 19),Z3548⟩,⟨Z782,(R u101 Z1939 101),Z2781,Z3928⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4066 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1046 u5 5) u22 22),(R u101 Z2311 101),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z422 65),Z4149,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1434,Z2463,Z3328⟩,⟨Z662,(R (R Z1839 u44 44) u164 164),Z2659,Z3666⟩,⟨(R u19 (R u1 Z823 1) 19),Z2025,Z2806,Z3953⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4088,(R Z165 u3 3),(R Z165 u3 3)⟩,Z1129,Z2345,Z3158⟩,⟨Z467,Z1516,(R u57 Z2499 57),Z3417⟩,⟨(R Z704 u94 94),Z1868,Z2686,Z3755⟩,⟨(R Z889 u22 22),Z2060,Z2837,Z3973⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4113,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1199,(R Z2377 u106 106),Z3211⟩,⟨(R u27 (R u11 Z512 11) 27),Z1712,(R (R Z2562 u58 58) u178 178),Z3491⟩,⟨Z764,(R u101 Z1899 101),(R u101 Z2729 101),Z3854⟩,⟨Z911,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4021,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z996 u28 28) u148 148),(R (R Z2273 u106 106) u124 124),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z341 7),(R Z4135 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2421,(R (R Z3315 u96 96) u124 124)⟩,⟨Z599,Z1765,(R Z2643 u83 83),Z3603⟩,⟨Z795,Z1958,Z2788,Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4070 u96 96) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1073 u69 69) u93 93),Z2325,(R u57 Z3111 57)⟩,⟨⟨Z444,Z4154,Z444,Z444⟩,(R (R (R u29 (R Z1469 u25 25) 29) u31 31) u157 157),Z2477,Z3359⟩,⟨Z671,(R (R Z1844 u44 44) u164 164),Z2663,Z3690⟩,⟨(R u65 Z856 65),Z2030,Z2811,Z3958⟩⟩,⟨⟨⟨Z185,Z4096,Z185,Z185⟩,(R u7 Z1145 7),Z2349,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z478,(R (R (R Z1601 u91 91) u93 93) u96 96),(R u121 Z2516 121),Z3430⟩,⟨(R u7 Z714 7),(R u37 Z1876 37),(R Z2698 u124 124),Z3769⟩,⟨Z897,(R u57 Z2074 57),Z2850,Z3978⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4117,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1203 u22 22),Z2385,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u11 Z548 11),Z1727,(R (R Z2567 u58 58) u178 178),Z3500⟩,⟨Z770,(R u37 Z1906 37),Z2753,Z3898⟩,⟨(R u19 Z921 19),Z2170,Z2889,Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480236 ok2480236)
