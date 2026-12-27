import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2482383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105563317338136) (lf 155653) (lf 155653)) (lf 8264866511433774596240) (lf 7969930299079227113608) (lf 7315742763)) (node (node (lf 385041) (lf 1695939) (lf 385041) (lf 385041)) (lf 1053944579064422562) (lf 12470404365078758055954) (lf 60480388137040)) (node (lf 117108525703317) (lf 12550824099) (lf 4501428942933745877018) (lf 69826371108926)) (node (lf 720662262378037388) (lf 140750441922736) (lf 7181475939) (lf 3195179))) (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (lf 55528357404677) (lf 1794243) (lf 7315742765)) (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (lf 1062946280693907620) (lf 50583239688212) (lf 2056419)) (node (lf 10256777031044749778962) (lf 1531963) (lf 68725718556749) (lf 141304291885248)) (node (lf 6375858207) (lf 55531042086981) (lf 486445941139210276) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 116559775957036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369281669) (lf 15906480325) (lf 130307900350637)) (node (node (lf 7674638256168252833928) (lf 123159530176596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 135804653084887) (lf 8523833451)) (node (lf 720660063086346376) (lf 69823350956091) (lf 105784551419033653416149022) (lf 3227913)) (node (lf 35736342749209) (lf 8412670172895966150788) (lf 495453140528414790) (lf 3277151))) (node (node (node (lf 10268844169) (lf 126456320278586) (lf 10268844169) (lf 10268844169)) (lf 127555161325704) (lf 6510223437) (lf 8523735087)) (node (node (lf 15944596496403) (lf 138553901154406) (lf 15944596496403) (lf 15944596496403)) (lf 11215908654132681342992) (lf 123709622493337) (lf 8389607532)) (node (lf 120409073885339) (lf 140200686117051) (lf 436900847076114464) (lf 3195163)) (node (lf 88521357631641) (lf 44535120437257) (lf 57731273498697) (lf 12483354682)))) (node (node (node (node (lf 1106053) (lf 13892780056) (lf 1106053) (lf 1106053)) (lf 2617548835) (lf 647245) (lf 4501501009324950700074)) (node (node (lf 647215) (lf 15302418532) (lf 647215) (lf 647215)) (lf 24741897609229) (lf 14698602707) (lf 59380607877168)) (node (lf 117108525670533) (lf 1458340) (lf 53332555817045) (lf 141304358756543)) (node (lf 86321998758028) (lf 140750441808032) (lf 13060772241828668530722) (lf 3326257))) (node (node (node (lf 2483134469) (lf 117658213859356) (lf 2483134469) (lf 2483134469)) (lf 15369281699) (lf 1679437) (lf 8389501029)) (node (node (lf 2214731785) (lf 14362992726) (lf 2214731785) (lf 2214731785)) (lf 1433647) (lf 118761551708308) (lf 1859763)) (node (lf 963857191810515078) (lf 549473243359428634) (lf 105180088500219139439820828) (lf 3187075)) (node (lf 12819112095) (lf 117111747322053) (lf 1062977070778040484) (lf 3293515))) (node (node (node (lf 1630343) (lf 126455380754476) (lf 1630343) (lf 1630343)) (lf 1324114368627269666) (lf 1695823) (lf 130307497500845)) (node (node (lf 3422724115) (lf 139652204838996) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 8191327264458147414166) (lf 8255135803)) (node (lf 972865490711134344) (lf 69823350956079) (lf 140202833862875) (lf 3162383)) (node (lf 35736342732825) (lf 1468229558850879559) (lf 128108608643271) (lf 3195235))) (node (node (node (lf 24740957888517) (lf 109964048269376) (lf 24740957888517) (lf 24740957888517)) (lf 10994520702001000833058) (lf 6510223377) (lf 110621361574202983892762670)) (node (lf 46731190542357) (lf 12953460909) (lf 1008925627905638552) (lf 140754468946156)) (node (lf 981886983952621714) (lf 140200551866527) (lf 141302345490649) (lf 3178785)) (node (lf 123705863954585) (lf 468418346611163144) (lf 860261) (lf 1105999)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 11476967587) (lf 876635) (lf 15906726059)) (node (node (lf 1433745) (lf 13422420040) (lf 1433745) (lf 1433745)) (lf 3984712917445207425036) (lf 51132995625029) (lf 811091)) (node (lf 1237015) (lf 1343636) (lf 51133398294557) (lf 9445881521099197104318)) (node (lf 2214846487) (lf 1859779) (lf 15772475619) (lf 3350935))) (node (node (node (lf 2508919334607006007301) (lf 138548935098396) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1417381) (lf 6241755205) (lf 8389500973)) (node (node (lf 5436088337) (lf 15302516836) (lf 5436088337) (lf 5436088337)) (lf 7449485359) (lf 1761367) (lf 17114783959)) (node (lf 17593863946260) (lf 1126004372998078634) (lf 53332690034775) (lf 3252619)) (node (lf 12819095703) (lf 117111478853765) (lf 1892455) (lf 3244369))) (node (node (node (lf 40133852209157) (lf 13087752250) (lf 40133852209157) (lf 40133852209157)) (lf 1035923583015338118) (lf 909391) (lf 1135037413930401964)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 9076798001593970114710) (lf 16980598971)) (node (lf 32437539397651) (lf 8523341883) (lf 8265145767599913156766) (lf 3293455)) (node (lf 53330676293661) (lf 8486430125394151096454) (lf 9076870068535266394278) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 117660629778496) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 941365585509941392) (lf 1144045712696787118)) (node (lf 10182981046450943836164) (lf 1466419) (lf 1794139) (lf 17181941996)) (node (lf 18143888187405) (lf 1581121) (lf 1153045214564909264) (lf 3178789)) (node (lf 106113677893777) (lf 128107668906183) (lf 128108608659657) (lf 15033491552)))) (node (node (node (node (lf 1597603) (lf 94568469331996) (lf 1597603) (lf 1597603)) (lf 15235113123) (lf 1794253) (lf 9224444023324234498218)) (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 97318390292645) (lf 50583239802948) (lf 2056439)) (node (lf 47830836387863) (lf 4161159206) (lf 53332555767837) (lf 141304359002305)) (node (lf 4228112411) (lf 42336097181701) (lf 59930162520133) (lf 3211591))) (node (node (node (lf 13221601413) (lf 13087637548) (lf 13221601413) (lf 13221601413)) (lf 1876133) (lf 3984911095072614285324) (lf 59930162339885)) (node (node (lf 14026940557) (lf 16913129596) (lf 14026940557) (lf 14026940557)) (lf 7449468967) (lf 51682885648454) (lf 8523849851)) (node (lf 88520954929301) (lf 9224227823600260169882) (lf 53332690001951) (lf 3326211)) (node (lf 1318945) (lf 125908377182341) (lf 61029808365639) (lf 3277149))) (node (node (node (lf 9731907717) (lf 116560715481146) (lf 9731907717) (lf 9731907717)) (lf 127555161342116) (lf 1958095) (lf 8523735147)) (node (node (lf 10403111059) (lf 139653010145376) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 123709622509769) (lf 16846250171)) (node (lf 10404369013426501148690) (lf 8523341855) (lf 53332690051105) (lf 3277077)) (node (lf 53330676293649) (lf 57729259987013) (lf 9076870067985174806694) (lf 3219847))) (node (node (node (lf 774704907479523460) (lf 138551351017536) (lf 774704907479523460) (lf 774704907479523460)) (lf 102816082649251) (lf 6107603027) (lf 7449944145)) (node (lf 117108525670547) (lf 3959840803) (lf 6376087635) (lf 69826438225983)) (node (lf 414348759850500116) (lf 35738289045536) (lf 9445746397715736690848) (lf 3211559)) (node (lf 123705863905425) (lf 128107668906181) (lf 128108541542600) (lf 17046757502))))) (node (node (node (node (node (lf 286725) (lf 13087473688) (lf 286725) (lf 286725)) (lf 8265006124671624773776) (lf 8560226109437932765320) (lf 7449960547)) (node (node (lf 647185) (lf 14228676692) (lf 647185) (lf 647185)) (lf 1417261) (lf 14430150867) (lf 60480388137008)) (node (lf 10268876933) (lf 12550824083) (lf 14967070875) (lf 141304358985951)) (node (lf 720662262378037388) (lf 140750441922720) (lf 6778806307) (lf 3260715))) (node (node (node (lf 2483101701) (lf 10469629980) (lf 2483101701) (lf 2483101701)) (lf 1315075282931302404) (lf 1925315) (lf 68726792478821)) (node (node (lf 1140957193) (lf 14227767375) (lf 1140957193) (lf 1140957193)) (lf 1062946280693907596) (lf 119311307530437) (lf 2056403)) (node (lf 118207768879251) (lf 279255615845777434) (lf 51132995575837) (lf 141304291655872)) (node (lf 3468267126628559306774) (lf 55531042021381) (lf 130307497681093) (lf 3195211))) (node (node (node (lf 1122439) (lf 117659287601196) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 13758931085) (lf 139104127639725)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 122610110881943) (lf 8523833435)) (node (lf 7969714099905612644488) (lf 4362592303) (lf 105785658228184424664121374) (lf 3178765)) (node (lf 53328528793625) (lf 1630279) (lf 495453140528414758) (lf 3293535))) (node (node (node (lf 13490069641) (lf 138550948364346) (lf 13490069641) (lf 13490069641)) (lf 1400875) (lf 6510223433) (lf 69826438324327)) (node (node (lf 46730922074131) (lf 139653412798566) (lf 46730922074131) (lf 46730922074131)) (lf 11879702701) (lf 119311307448473) (lf 8389607516)) (node (lf 120409073901723) (lf 140200686117039) (lf 53332622934048) (lf 3244315)) (node (lf 106113677910173) (lf 468418346611163204) (lf 860263) (lf 12886007872)))) (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (lf 2885984291) (lf 745549) (lf 16040960235)) (node (node (lf 1216014783430770704) (lf 15436636262) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 26941055082509) (lf 14430134419) (lf 1007715)) (node (lf 14295474325) (lf 1458324) (lf 68725987057755) (lf 9445881521099734106334)) (node (lf 87971467526284) (lf 1614019) (lf 15504023779) (lf 3244351))) (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (lf 11611185315) (lf 5436448837) (lf 7315693645)) (node (node (lf 3288473609) (lf 15033172047) (lf 3288473609) (lf 3288473609)) (lf 3288719403) (lf 972894631594852500) (lf 1728691)) (node (lf 1253401) (lf 4501284809600976371738) (lf 105181121531399715726917660) (lf 3195139)) (node (lf 10671579287) (lf 125907840344261) (lf 1044961022799544484) (lf 3342667))) (node (node (node (lf 1122313) (lf 138550008840236) (lf 1122313) (lf 1122313)) (lf 11745419427) (lf 663631) (lf 139104127393965)) (node (node (lf 5570207763) (lf 123159664394326) (lf 5570207763) (lf 5570207763)) (lf 12819226791) (lf 9076798002144061571222) (lf 17114833147)) (node (lf 972865490711117960) (lf 69823350956063) (lf 140202833862871) (lf 3211535)) (node (lf 53328528777241) (lf 1468229559387799623) (lf 127008828350631) (lf 3178861))) (node (node (node (lf 42334217805837) (lf 12885549120) (lf 42334217805837) (lf 42334217805837)) (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 140203773485287)) (node (lf 46730922074117) (lf 11879686289) (lf 977398781112287384) (lf 140754468946156)) (node (lf 1286173) (lf 864796144299262110) (lf 141302345490641) (lf 3244321)) (node (lf 123708011454623) (lf 468418346611146760) (lf 7047258185) (lf 1695879)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 12013838499) (lf 1486246157188972620) (lf 16040943843)) (node (node (lf 1695889) (lf 13893173320) (lf 1695889) (lf 1695889)) (lf 486415151055323148) (lf 51132995624981) (lf 811059)) (node (lf 1677910035) (lf 4228276263) (lf 68725718605853) (lf 9445881518900173848766)) (node (lf 4228128799) (lf 1613893) (lf 15504007331) (lf 3178821))) (node (node (node (lf 10000343173) (lf 139648446742556) (lf 10000343173) (lf 10000343173)) (lf 11611185285) (lf 7315497029) (lf 7315497005)) (node (node (lf 5436219409) (lf 15435874383) (lf 5436219409) (lf 5436219409)) (lf 3154468903) (lf 52232641470535) (lf 16577781975)) (node (lf 13745371906056) (lf 1126004372998078618) (lf 69825498701915) (lf 3260675)) (node (lf 14966579351) (lf 125907571875973) (lf 61029942616135) (lf 3342673))) (node (node (node (lf 40133852274697) (lf 109963645616186) (lf 40133852274697) (lf 40133852274697)) (lf 11879637157) (lf 1712335) (lf 1135037413527748780)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 35737416622125) (lf 123709622509781) (lf 17114816747)) (node (lf 50031738724379) (lf 69823216705583) (lf 9371954918371161129118) (lf 3326223)) (node (lf 35736342700049) (lf 8486466157489704943750) (lf 8781695141208057757862) (lf 3309935))) (node (node (node (lf 112710479126669) (lf 123158187999296) (lf 112710479126669) (lf 112710479126669)) (lf 102815948431523) (lf 1008921229322190992) (lf 7449976937)) (node (lf 10268876947) (lf 483379) (lf 6376104027) (lf 2089087)) (node (lf 51129505521677) (lf 35738356162593) (lf 1013431976446263456) (lf 3227941)) (node (lf 123705863938193) (lf 119310502125705) (lf 15638257893) (lf 15301927012)))) (node (node (node (node (lf 873787397950718084) (lf 102265050841116) (lf 873787397950718084) (lf 873787397950718084)) (lf 8338730055520019054755) (lf 1925325) (lf 1941613)) (node (node (lf 1695903) (lf 125357748158536) (lf 1695903) (lf 1695903)) (lf 95119232770189) (lf 50583239802900) (lf 2023651)) (node (lf 5838675991) (lf 4161159190) (lf 68725987057741) (lf 141304358772929)) (node (lf 6375596059) (lf 55531042054213) (lf 486445941139456068) (lf 3227975))) (node (node (node (lf 11074183301) (lf 109962706092076) (lf 11074183301) (lf 11074183301)) (lf 15369281669) (lf 14027432133) (lf 68726792233005)) (node (node (lf 10805715081) (lf 17046683727) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 51682885648406) (lf 8389615723)) (node (lf 119307817394327) (lf 1564735) (lf 69825498701855) (lf 3350935)) (node (lf 18144022470681) (lf 7822338331541218279556) (lf 61029808365607) (lf 3162463))) (node (node (node (lf 10268778629) (lf 117660227125306) (lf 10268778629) (lf 10268778629)) (lf 1044931881714614408) (lf 1712209) (lf 7449960495)) (node (node (lf 12013723795) (lf 126459138850916) (lf 12013723795) (lf 12013723795)) (lf 4362477613) (lf 123709622509721) (lf 16846119099)) (node (lf 102815008792731) (lf 96114251527134608856825886) (lf 53332689952801) (lf 3211543)) (node (lf 87045020344130017658339344) (lf 40136939708425) (lf 1908841) (lf 10201653272))) (node (node (node (lf 918820095555379332) (lf 139650862661696) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204361715875) (lf 5704933395) (lf 7449944113)) (node (lf 14295408787) (lf 1532083) (lf 8255168603) (lf 69827176546398)) (node (lf 414348759850500108) (lf 4362469408) (lf 1153045214162190496) (lf 3227943)) (node (lf 123708011454617) (lf 128107668971721) (lf 1925227) (lf 85772107743256))))) (node (node (node (node (node (lf 286739) (lf 109961363914776) (lf 286739) (lf 286739)) (lf 8265006124671624741008) (lf 8560262138234951729288) (lf 8255299691)) (node (node (lf 385055) (lf 14362894422) (lf 385055) (lf 385055)) (lf 26941055131685) (lf 14698586323) (lf 60480387940400)) (node (lf 14295441557) (lf 12013838485) (lf 16846119067) (lf 141304358953151)) (node (lf 87971467575444) (lf 1153027620231053472) (lf 7181492323) (lf 3309867))) (node (node (node (lf 4630585349) (lf 13892812828) (lf 4630585349) (lf 4630585349)) (lf 11611185315) (lf 1925339) (lf 59930565189677)) (node (node (lf 2214731789) (lf 14228774996) (lf 2214731789) (lf 2214731789)) (lf 1062944631225090188) (lf 119311307415701) (lf 2056371)) (node (lf 118208171548823) (lf 549473243359494186) (lf 68725718556701) (lf 141304157438144)) (node (lf 10805829787) (lf 11953868503918762827780) (lf 130307766132933) (lf 3244363))) (node (node (node (lf 1237127) (lf 123156845821996) (lf 1237127) (lf 1237127)) (lf 6912532515) (lf 15906480269) (lf 139104127590605)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 122609976533143) (lf 8523833403)) (node (lf 972865490711134356) (lf 4362592287) (lf 105785658223678075989245982) (lf 3195149)) (node (lf 53330676293663) (lf 56630687899719) (lf 468430992672604198) (lf 3318163))) (node (node (node (lf 13490135177) (lf 139650460008506) (lf 13490135177) (lf 13490135177)) (lf 32438613270563) (lf 53331750363153) (lf 69826438324271)) (node (node (lf 46731190509587) (lf 139654889193596) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783085) (lf 123709622395033) (lf 68727664902236)) (node (lf 120409073868947) (lf 140200686117023) (lf 53332622835744) (lf 3277083)) (node (lf 123705863954589) (lf 360328107062231048) (lf 7047274569) (lf 1597575)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 745551) (lf 15906726115)) (node (node (lf 1187975) (lf 16913031292) (lf 1187975) (lf 1187975)) (lf 216197523944275980) (lf 14698569875) (lf 1007699)) (node (lf 14295408773) (lf 11946721428) (lf 53332555816989) (lf 9445881521099734106302)) (node (lf 1302559) (lf 1630403) (lf 15772459235) (lf 3277119))) (node (node (node (lf 4630683653) (lf 125354795368476) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 6241787981) (lf 7315693613)) (node (node (lf 5435957257) (lf 15034081376) (lf 5435957257) (lf 5435957257)) (lf 3288719399) (lf 117112082825364) (lf 1126035161941164210)) (node (lf 18143619768341) (lf 105015911211163) (lf 105181121517887267174711324) (lf 3219847)) (node (lf 12819095707) (lf 112713432342661) (lf 1062975421309026468) (lf 3178833))) (node (node (node (lf 13745036271621) (lf 139649520484396) (lf 13745036271621) (lf 13745036271621)) (lf 15503515811) (lf 647239) (lf 1135037413930598572)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 9076770979996205891734) (lf 16980599019)) (node (lf 1269787) (lf 4228341807) (lf 140202833862815) (lf 3244303)) (node (lf 35736342732817) (lf 127008023060679) (lf 135805189808295) (lf 3162479))) (node (node (node (lf 9887797112474236461060) (lf 13893107776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736881380318601250) (lf 123709085556937) (lf 140203773485231)) (node (lf 46731190509573) (lf 106114751766673) (lf 1008925627905540248) (lf 17181942010)) (node (lf 18143888236565) (lf 1144019871287591070) (lf 141302345441489) (lf 3277089)) (node (lf 106113677893785) (lf 114912455614661) (lf 7047258185) (lf 14228185172)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 1695949) (lf 16040943787)) (node (node (lf 1302663) (lf 116561655005256) (lf 1302663) (lf 1302663)) (lf 486413501586505740) (lf 46734814781461) (lf 679987)) (node (lf 47830433718291) (lf 4228276247) (lf 53332555767885) (lf 9408965512754617893054)) (node (lf 6375612447) (lf 46734412161093) (lf 15772442787) (lf 3195205))) (node (node (node (lf 10000375941) (lf 102266124582956) (lf 10000375941) (lf 10000375941)) (lf 15369347237) (lf 7315628109) (lf 68726792429645)) (node (node (lf 9731940489) (lf 15436734566) (lf 9731940489) (lf 9731940489)) (lf 7449468971) (lf 47834326425623) (lf 139654554501334)) (node (lf 17593863946248) (lf 1126004372998013082) (lf 53332690034719) (lf 3285391)) (node (lf 14966841503) (lf 125908377247941) (lf 61029942616103) (lf 3277139))) (node (node (node (lf 1188963496839159812) (lf 12482895930) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 11208532105) (lf 1695943) (lf 1957999)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 3288719405) (lf 119311441764553) (lf 17114816731)) (node (lf 10404224882845128286226) (lf 69823216705567) (lf 1843297) (lf 3195157)) (node (lf 53328528744465) (lf 1646665) (lf 9076843046387410583718) (lf 3252619))) (node (node (node (lf 95118293049477) (lf 125357211287616) (lf 95118293049477) (lf 95118293049477)) (lf 129204227498147) (lf 1728595) (lf 7449976913)) (node (lf 117108257235091) (lf 417827) (lf 8255152219) (lf 69827243663455)) (node (lf 144131132739452940) (lf 4362584112) (lf 1153045214564909216) (lf 3309861)) (node (lf 123708011454621) (lf 128106595147913) (lf 15638257865) (lf 15436144742)))) (node (node (node (node (lf 1089541) (lf 105563585773596) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 1794255) (lf 7315742821)) (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (lf 130303739076749) (lf 46734747664404) (lf 2023635)) (node (lf 5838659603) (lf 3355754518) (lf 53332555702301) (lf 141304224555201)) (node (lf 4228112407) (lf 46734143692805) (lf 486445941139456036) (lf 3293511))) (node (node (node (lf 13221666949) (lf 11543371820) (lf 13221666949) (lf 13221666949)) (lf 11611185285) (lf 15906513101) (lf 110016824868412175078228012)) (node (node (lf 11879587985) (lf 17047347326) (lf 11879587985) (lf 11879587985)) (lf 11879702699) (lf 47834259308566) (lf 8389615707)) (node (lf 88520954912905) (lf 4362592315) (lf 69825364451415) (lf 3178761)) (node (lf 35736342749213) (lf 8412634141899923931268) (lf 56631493189671) (lf 3211615))) (node (node (node (lf 110511187370117) (lf 123157785346106) (lf 110511187370117) (lf 110511187370117)) (lf 127554490237064) (lf 53331750395977) (lf 8523735143)) (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288702993) (lf 119311441666201) (lf 2072701)) (node (lf 102814874558611) (lf 106115691405487) (lf 53332555735073) (lf 3227927)) (node (lf 87046200935750735069642768) (lf 57729796874311) (lf 7047274597) (lf 10470088732))) (node (node (node (lf 918828891648401540) (lf 13423370312) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167022243) (lf 6107619411) (lf 7449747505)) (node (lf 86321931657349) (lf 1466531) (lf 6376087579) (lf 69827176546366)) (node (lf 414348759850450956) (lf 141300197630113) (lf 1859683) (lf 3309863)) (node (lf 123708011454609) (lf 128107668906121) (lf 7449976939) (lf 94568200896536))))) (node (node (node (node (node (lf 141839281831940) (lf 10201194520) (lf 141839281831940) (lf 141839281831940)) (lf 1335331) (lf 8560262142083443769480) (lf 7449960491)) (node (node (lf 647199) (lf 15033983072) (lf 647199) (lf 647199)) (lf 59926672416811) (lf 14295916691) (lf 60480119504944)) (node (lf 10537312389) (lf 11946721428) (lf 1126021967331868826) (lf 141304358887647)) (node (lf 87971467575436) (lf 1153027620231053472) (lf 6913024035) (lf 3178801))) (node (node (node (lf 1409392645) (lf 116558702215196) (lf 1409392645) (lf 1409392645)) (lf 1351843) (lf 1053962173398220994) (lf 68726792478765)) (node (node (lf 5435957261) (lf 14362001487) (lf 5435957261) (lf 5435957261)) (lf 1062946280693858444) (lf 118761551708356) (lf 1859795)) (node (lf 711652314142883974) (lf 549473243359494170) (lf 68725718491165) (lf 3162371)) (node (lf 10805829783) (lf 11953940561512800755716) (lf 1062977070778040516) (lf 3260747))) (node (node (node (lf 1368199) (lf 125355869110316) (lf 1368199) (lf 1368199)) (lf 6912598055) (lf 1062963875027648652) (lf 139104127590573)) (node (node (lf 1812111379) (lf 138552693194836) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 9076798002144061571270) (lf 8255266875)) (node (lf 972861642219094152) (lf 8523358271) (lf 123710025195735) (lf 3244301)) (node (lf 18143888220177) (lf 1468220762757857351) (lf 495453140528185382) (lf 3342687))) (node (node (node (lf 7379382255801213173892) (lf 13087801408) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 58827831877675) (lf 5436416017) (lf 69826438291503)) (node (lf 15944596496389) (lf 12953460911) (lf 1008925627905638600) (lf 8389492828)) (node (lf 981871590655615122) (lf 140200551866543) (lf 53332488618016) (lf 3326235)) (node (lf 106113677910169) (lf 468414498119122952) (lf 7047274569) (lf 13422878792)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 6644097059) (lf 876623) (lf 16846266603)) (node (node (lf 1302673) (lf 17047249022) (lf 1302673) (lf 1302673)) (lf 486415151055323172) (lf 1744981) (lf 1007667)) (node (lf 7822122132367603810436) (lf 11946721428) (lf 68725718605909) (lf 9445881521099733975230)) (node (lf 2214846491) (lf 1728707) (lf 15369789603) (lf 3326271))) (node (node (node (lf 4630814725) (lf 126454307012636) (lf 4630814725) (lf 4630814725)) (lf 15369281699) (lf 7315529805) (lf 8389501005)) (node (node (lf 3288604689) (lf 15301640271) (lf 3288604689) (lf 3288604689)) (lf 4228259887) (lf 118761551593620) (lf 17114783975)) (node (lf 144128933447761928) (lf 855786745484361882) (lf 1826911) (lf 3227907)) (node (lf 14966579355) (lf 125908377215173) (lf 1062977070777794724) (lf 3211601))) (node (node (node (lf 40133315338245) (lf 105565599039546) (lf 40133315338245) (lf 40133315338245)) (lf 15503581351) (lf 778319) (lf 1067481769849749676)) (node (node (lf 3025491222364862709779) (lf 138552827412566) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040583343) (lf 9076798002144061472918) (lf 16980599003)) (node (lf 17044376608787) (lf 4228341791) (lf 140202699612375) (lf 3260687)) (node (lf 53328528777233) (lf 7896134315035445444742) (lf 9076870068535266394310) (lf 3211631))) (node (node (node (lf 9887797121270329483268) (lf 116561118134336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96218878664867) (lf 123709085524113) (lf 1076488969238724782)) (node (lf 10182728842672787832836) (lf 12953460881) (lf 1008925627771322520) (lf 16980590828)) (node (lf 51129505521691) (lf 1144019321196232862) (lf 141302345441441) (lf 3326241)) (node (lf 123705863938201) (lf 110514274869385) (lf 860233) (lf 14362402902)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 12013854883) (lf 1679555) (lf 15772442795)) (node (node (lf 1433735) (lf 117661166649416) (lf 1433735) (lf 1433735)) (lf 486415151055273996) (lf 51132995510293) (lf 67076786634802)) (node (lf 2080579607) (lf 4228177943) (lf 68725987057749) (lf 141304359002337)) (node (lf 2080595991) (lf 55530505183301) (lf 1876069) (lf 3227973))) (node (node (node (lf 11074117765) (lf 105564659515436) (lf 11074117765) (lf 11074117765)) (lf 1351813) (lf 6241755149) (lf 68726792429613)) (node (node (lf 10805715085) (lf 16912449615) (lf 10805715085) (lf 10805715085)) (lf 4228243495) (lf 52232641372183) (lf 2056315)) (node (lf 17593863929864) (lf 1126002723126591642) (lf 69825498701911) (lf 3293443)) (node (lf 8191210140627843104918) (lf 117111747289221) (lf 57731273252903) (lf 3178845))) (node (node (node (lf 1188989885118226436) (lf 13893058618) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 96768164659336) (lf 1827023) (lf 7449960551)) (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (lf 4362477615) (lf 119311441764505) (lf 17114816699)) (node (lf 10404368998033204142098) (lf 8523341871) (lf 53332690051153) (lf 3227925)) (node (lf 53330676293657) (lf 44535120453701) (lf 9076870068535266164902) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 126456722931776) (lf 112711552966797) (lf 112711552966797)) (lf 129205167038635) (lf 5839167571) (lf 7449976881)) (node (lf 10537312403) (lf 417811) (lf 6241869851) (lf 69827243663423)) (node (lf 3394345040695296950284) (lf 4362584096) (lf 1153045214564843680) (lf 3162407)) (node (lf 106113677861009) (lf 119311039013061) (lf 15638241481) (lf 16912539772)))) (node (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (lf 55528357404707) (lf 1925327) (lf 8389501035)) (node (node (lf 927837191354318982) (lf 138551887888456) (lf 927837191354318982) (lf 927837191354318982)) (lf 792728653582860428) (lf 414377900465750036) (lf 2023603)) (node (lf 5838725143) (lf 4161060886) (lf 68725987057693) (lf 141304291885280)) (node (lf 6375596055) (lf 55530236715013) (lf 468429893160960036) (lf 3342663))) (node (node (node (lf 13221798021) (lf 13892943916) (lf 13221798021) (lf 13221798021)) (lf 15369347237) (lf 14027432077) (lf 139104127639781)) (node (node (lf 14027071633) (lf 117661971955796) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 51682885550102) (lf 8389615675)) (node (lf 119307280490633) (lf 35738356244511) (lf 69825364418591) (lf 3211529)) (node (lf 53328528793629) (lf 8412670170696942895236) (lf 61029808136231) (lf 3244383))) (node (node (node (lf 13490004101) (lf 125356808634426) (lf 13490004101) (lf 13490004101)) (lf 127555161342088) (lf 5436448841) (lf 7449927727)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 4362477585) (lf 123709622493385) (lf 68727664902236)) (node (lf 120407060603027) (lf 106115691405471) (lf 53332622934096) (lf 3277079)) (node (lf 87046201075363972919820304) (lf 57729796874309) (lf 7047274597) (lf 11543830572))) (node (node (node (lf 253969) (lf 1597519) (lf 253969) (lf 253969)) (lf 1053937981860438178) (lf 5839151123) (lf 7315529777)) (node (lf 10537345173) (lf 1466515) (lf 6107586587) (lf 69827176415294)) (node (lf 88521223348365) (lf 106115624206496) (lf 6913040483) (lf 3326247)) (node (lf 7084274890716363292816) (lf 8560262142083443769540) (lf 8255283307) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p2482383 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166a517c559026128b61cd85eb0b4128ae0eb8130945315fc316859c931326242cf4a27867a0dda512c39b131d288e28c8a218736128250fc2db06f5287616d81b906f5286e32586f094330ed42d647a78f721cd620987350f4d285e03b82a6942b0b1410a828094270ecc2d54a118dca283e345859c854b09dc15249f58b1617cc4fa4a0d8b161acc1e685f10ba9282e318890494131674503c68b0dc128163a787d10f19280e31486e0940302f404f49ff890a12b24fec58b075e17c42d549fb84760ee42d549f9868e0dd24fbc485094d27d611485a893e701741d8840493e30e4c4c747a1817a0b0c04f47298e521e8420949ef8cba14dc38049ed8afe16724f5c2df13d311a434443d387a617d41e749e78d721b824f2c60b0ce20b3c164833093c702ac054837893c317f4301859a93bf06bc281855293a311dc25d49b387ce02b41f149a58afe170a4d0c6c50649266e34786fe93230d4418d490183f62682027c4e513a1013634786e280030134027801d003e0084054800102ea24043fd49638cba1a024afc3cd09a11e8e3d18412809f000408880a9009e02840108025003e012c00e89b312be03fc0a081ed10ce1f8c4c8495f92fe257c4cd87dd0fc61fb44bb89630fe1266e4af899b02ea209a4cdc95f133626944bb881f1321266e4cd899093bb0d9c1b4809e9337219c4b1899a93b71c5c4ecc54b0d621c3a4ebc273066d275608089d3890612a24e8c1ef02851cee39d87aa86bf0d741af49cf8a6e1bfa4e6c1a5138b0ccc19b81a91389251e171809e92870a3414b860104d90c1e35384a880030134183801d0fb6200c4a189470002202a480c8030fb6250c48089cb81ee0c2a480c7db1006250c48083089303145c250476186160c2407b8900860f013c00e830710fa1f9c4a1894700022252183c11100960c1c07f814103da02a4055800106f62602183c04b009e0444183882112be0004413472d8d9a1b3c2134001860e013403f8021004a00044c781210eb61cb43b0815709fe13dc24f49c986c60d9404f49c78a2e159a4e2c2c7013d270e115830e938308fc32385a8937f08ac18449bd8b1616aa4ddc0ab06f5269627284dd134a23024dcc0f3061926de1e686b3099926d635c86370dc10c1e18389b3815602a41bd49b18a4a26be35f86e2935b1a34371496f8d3616a24b4c69906650c1e00e804b003e008c026804f01560c1c40087db100620144a189690bee20444b7832d0ff925a64b48309047225bc40849a18e3a0e224b4c99f0ff90c1e088804f01420084012804b003a25a418389a110d1268e1d785aa93431f8c4368867130208c44bb887309ca05240a381e901e6027c00d82e311fb092c12b430792d205ac02780a1009600744d1887d0fce0ba44be823112862684183821511f9268e4b480a1009600744d149ab8afe177c2cf49a98036269e1c5838d080926964c788ca934705ac4cf897d008e25f4174823113420b1410a85f504a1268614f82a1088a01ea4cfc2e9046209821afc35f013d267616081a9013d266e1c5838d082e2204239840092d3013c00e896912ff21f43f3894310fa1f9c47349698222013c0108025009625a44bf883693330b9c04f497f92c621144bb897e92d3044405580230042009400f804b003a25a24c8c94311cd260e113830892d305344c8898312d1265e1b08332932317dc11c899107160e442d5499192ba17dc11c8047132216a430d8296932b0bf4184496992be25a44bb88c293270d84387443b890a12a2203c407080a10ec1e049918d4e1aa42c7801b01e603724c7c4770939263635884ca93171f643b049898d2212724c3c2ff130b03cc18549838c5a17a42d0497f92fe20ea4c0c95f10dd25fe4af884092fb0ba4118825692f7191c3754979846a17dc12d49778a3212823c0c7d90f0125d6118884692e70bec18448839106006a4b8c7ed114a027a4b7c62d052d214642887e1003525b638b887292d3234c4b484e5029125ae11c831092d321d40fd88d28f071d943e8878292cf1a944a34965820a12ba4b1c4e512c307ec0a4495f820a138c0a3495d8bee08e412e495b835e059a4acc69f0615255e1a886fe92ab197c32b89538116104c3a589518fb21e8a4a7c6a7094616aa4a6c4830999252e17f80fb0615252628c81d10ac5251e184830b01f624024a2c6d10d59250e17f82fd003525060d580d9024d24fe29786fa927b120c265493b8c361baa49cc483098d24de30d86e081eb03d424384a8926b1494371493388ee24c6292849a925f022c02b87490fae1cf2496c10b061d24ae2e18693063924a603882a6924f041418849258f3e1d4e045873b0ea5248e28f85629243090c12b491f842a094248ec24304b5246e0f581fd013d246619286e1050e0dd248bc393093924560eb837692270cf4488c1d106ed243e003808b0e561f643a5490d800e242e398872e921312242684907800e104c39787d50f491ce6003873b0e71241635f86e08f0f1d243eb8786865b08c418442a3865a0a8a481c1f303ca027a480c227046e006a211c423003523fe349831891fb03cc00d48fb823612f247cc2470cbe170a47bc11f0a720d1447ac4bb0d2a0c6a479c4610a3a159a478c50d0a62158a477c3af094d23b62f485e311b523ae19e88e985b60dd2473c309061603cc08182270035) (q (ReplayFast.packedGroup 6 0x1cd424087391117160c34b48898dce1b8428985270d761e92443c301066d22160a5814109ae04a2441c6ab0959174e2e9869b0bad22060b2842090ff005c3ee487d8d560c04433c38b095920e601c807a903f005c3eb4803812a269a00dc7f100351fb63fb88028fb31f6c3ec47d78fc61f5a3eec7ed11051f563f787d48fa31fd43e847cd8fba1f323e4c7f30f911f163fc87c48f871f7c3e147bb8fce1eea3f5c6cf15f10f4e22a83d2884f1fac21347918fd21e421c6c04907191f96023891e879f11541e743d188aa0f423dac7eb0f690f2e22683ca879311341e443c7889a0f1a213c7e5084d006600c8426801f003c2134017802e109a00dc8870035200e446801a8fb3200c00d47d790ce006a3eac88500351f46445801a8f9b207c00d47c99112006a3e2c88f00351f0e41c801a8f7721f400d47b59102006a3c8c87f00351086210801a871b0e3400d438f871e006a20bc41700350e2e1c5801a87230e4400d478f8f221e3a3c4c7910f111dfe3c8877e8edf1e443b747678f221d9a209c7c50825022e3e2808a800f1f1400347a98f8a1f0a3cec7c50f391cce3e887328ef71f543bd47738faa1dca3aec7d50eb91d5e3ea87568f371f543cd45898fb216223d1c7d90f451cae3ec872a8f2b1f643ca47558fb21d523a2c7d90e891d263eb87488eef1f5c3e647518fae1dda3a6c7d70f7516263e4858889031ed424044138f52104a045c75101151d263a4808a8e6f1d3404540078e6e001a399c733000d26660228998939b11644f249a781362732203c9a7080d2be6242850693e7138c4f942a58c860a924f6c5df13d90f4e1c683d293870bf44e1499185e626424aec06512b919a622886688a8b113c2a24541889e15022a1c44f0a8511ae225846a8f4311643d049bf85fa26fa1ddc38b0775019e021806688e3114c238447388a611ca094c0450251049e0228126923f0b1448f466f88b219ba128c04704a1154e22b8552877b0e2c1de43bf87160efa338c4590ce1154622b8550879f0e341e743d1871a0f4254ac2c91529277e22b89de928301144a049a58cba269257bca630dc52bd62a5857495e71acc1e685ce95e311dc08d84ba94cf0f345334335866a022a577c6550e292bb608d831c937b17cc4de4aeb8b1616a24a8c541082625443de472b8e56001a574c61b15c92b9e32e86fc95cb145c36f473b8492104c39d877e8e3f155438f499d817a2672571c5170dc5251e175894695c3163c10d4adf8d26167256ec5171566299256dc27306612b6636c833095af145c4d7490b85d6027a3b1c157000e242c3b14ad5883609fa3f0c8570fc12b4e35c86e481fb03f402d814095a326bc4274acf80c20502566c16706652b2e1b08710959314fc29e89528ed31da40454ac78abe0f5c25c4ac58fde14bc2644ac38b161acc2ec4ac18d3e134255fc08b03b61da63a487d70ed12af6335870c95770cec18d44cf88ae114c2bc44c989921a742674a058d660f34267474f86b6281404543358fa21d3a197c3350d4a0cba55cc53715152ade19d8a8b0ff20d7c43243c187160f021c2c33b07092ad61b0838495671a3436f44958d2212542cf4ab1846a26f2557c5f50b9d24fe32a893e955b01940a5499987060e240d8899895571a8c3854aa985de2662553c477078a12f2389c06101811c4638986990e212a96022804302812a8e3718aa18d1a126254fc47709792a762318688953718c43734a998d721b8a54bc11109951f863f0809e952b185413f4a93844a09cc14f4a9184e6086a547c15d03092a3623e853109712a2e35c86fe8e4f1f5c39380068f2f1f543cb4a89823604ca543c06504bd1d063ea8740950b133426784890aa52a0e1748380950312b4257848309d929fe35f8a7d8a3e1b8a3d5c7ab082529ee17d830e94ef0bcc53b4a798c361bba53bc33d14ad29d624184d5095129ce23283e894e31aac1874a6f8d4e1762536c30d0d5612aa535c6290dcd29a634f830894cf01942024a658a2e126a531c68d0935298608b8113121d28c61cd8a3094bf118c1f54a5d8726186c2d64a5b8222296629784d094af046c18d4a55878a1712529c2ed05ca027a3c3c2e10f0e022a528c1cb0acd259e365888f04a623243fc89668e971d2c0454a4f85b61d82526c3c5149715fc2e04a49820a0c2a523c10b0615290e0d781688f5b022c3d687d70e9128a60e48a1e91cf0bcc19e83188ec307441bd42538d96094c43d86d110ca1a94475832d10991cb619e837484a71b2c39688a10d4a28f418488df043a08c442682530bb617d451488e284a71b2c36886a5061228f446f888f0ff21d84419821d0616037c118884d1486094c45e86cd0d421a6447382e70ce217a431685d113da238a473c6cb0da21a941848a3d11be223c3fc87611066087418580df0462213447388171486094c12f8389009606e409b425384a6291a521c71d11b217a431685191486126a523c389070206a4165836e948b177c5144a438d221672520c43d0de128fe23b849a8e5b1b2c39688df147b1a9451dc239061128e611f830e8e5b17ac396472f88c6159a396c39b0d96223c45e872d08521fe445d86a50ec220cc3978731843a0c22397c9890b3e03b407286910b02160c00384990e5e144439887a58f4a104a51bc1c906ed28d63528308946711dc24c4a318afe) (ReplayFast.packedGroup 6 0x2cac36086fc930b20d411889bf130a0c4417f810310a1322e3a4874300d92616184823d137e26144284c8988c61592643c1050951321616f837a98f71b0463d4c8388ee12e2640c34905ae0de25bfc61d16fd31fe24184a698fb197457387010d822cd263dc6c312a531e61cb83e298ef03fc1854c758d221702639c5910d5931c636186fa965711a45954c6f8236295c34a84ba98db0f0c25f4c6b8c5a1a0a634c6cf0dd92c8e591883498cf1a346134c6581d2288a631c1f118c30bbc1c44c5f81f604344284c5d91f2298262dc237044e214262cc8570c7e1914590417b861a29b417f82fd02f5315e2c585d498ab04442978b0098a71aac2544c4d89aa12aa0bdc3b90715009e27e817b02f2009c03742c5858a3132628cc4f0fda2b6e1808ada989f0c0c0ae8332989b085413f4c4b8d8a218a624c23112e506660bc817d033201bc3a2874a988f0f1c3cd87a4988b090c4be4c43834e049a620c4a7187f12a401e83bc987b036c0944aaf8d3e1aa45574c3b8d1e1bf261cc47d08fe241a61bc27d043530d617a82f70e5530ce1d287950e7d30c60828a7a985f0ebc61585aa985b152c49c4c2b8d4e12aa614c66d0e19309e29b86fa984b12845b9839512a5308e2cd86910931180619380cd064a0c9c30081570ece1eaa610c23f048208bc60d4c1f86160c4417f82fd047e307612087c2983720644e587c2981b20bc0838c0c9833208408387ba982f03dc18749c788d207544e34bd18e362f424aac6890d0611a42308954982b0d445a94c138aee0fec2ba4c11891a0bfc3564c0f8a4a2a62606c82f01ee1f42605c38307120bb44e44c098322067c2b1418f867e063c1bb4c07820e03dc3ee488b85f2222a0c7c18f064d30162c0859a869f0bcc08b834e98071144226857d0b1617044594c0181ee041c3c84bff8f4a160c4864b8b8f462f045c5895297fb2e545fdc11702612efe184831105fe0bf45df4bf985fe1f625fbc3510df92fd61a8832a97e711e424c4bf18cca1bf25f7c1d306f52fb60e1811702691e9e32c86fc8a531e9c2944beb832e0c9a5f4c82b01ee041c00d4be7932221325f2c52117c718bc36f4be181621a225efc44b089e157a5eec44b08a21a025edc83d12a52f66457895297af014c09b495f8d66257a5eac6570b812f4e0e9873697a3152c2bb4bcf8b1e16b25e6c68d0d8e1b245d187aa979707041bb4bc9839604c21a7c34f06352e1e5ba8b870c561e8a3e7c7cf0cd11eb6341868905721eb42354bc79172006400780170fd92f1629786fe90ff229443f4b258d9e1b34404800f1649207e40f88369787075c1bd4bc186b20d5c3a54bbf820e21425dec19d02612c9640486cd0d9e2c925ddc1cf0acd2d0e3448b4308d21d2a5dccb99093614ae5d1852a976f03dc08387d8976b1cac486874b0cb61e9246cc7190e3a23624b6c96d10f52ece22584510d0d2ec6216842b09412ebe3e98668975b0e3c1c886ac97570be444583a69753112c2278564974f22ec38c886a974b118428a855e9747126c218849c8a571cd43dc852a8f6f2e643a483350f6e1f042a08477131e126c218852a97431cac3bc450188f2054c2888b990a012e7e5cc8540973b070419f83769737191c3774b9988f213cc24d4b9788f21424299850096db1b140cf8b6c972b064c0ca86fe97271da40ef4b9188a2113c37d4b8f8d8a14ec5b64b438d121a0c2308b42971b1b141a98b8b8cc21bf25c4c49d07461caa5c3cb750b420e843d14b858caa17425c1c23d06212e0611f85ae96ff18ac3d24b7d86822d3a5bdc28513412de62978b778cba1bea5bac61d0b0216725b9c4790a12126a5b8c6870ab61c025b7c6590c3a1a0a5b6c3550dfd169e1d585f10b4d2dae0a6852f0a0d2da6366863f0ddd21fe007887e96cf0d0451b4b6596be23325b1c819108a2d7c4214b618a22126a594c86d16512d7e23b8b5496bb0d241a5873696b71b141a089ce96b3182c3374b5783ae07244154b5581d2146424d4b538d8a273a5a8c015001a043a5a7c6c515cd2d3611f83089697173c2ea82cd0ce12d261cd859e968f0d041ba4b4588ca117459a4b438cb21e8a5a0c58b0d121a1c30d86550b4e173c1c98b3f87860f8a59ec73716771e6c1e44b398afe1712590c00f16412cde0d681b50a0d09ae04583350f0a1d94135815706552cd6299853b12a529be53784d0819f11ec08980ce964f003c5934b3388f6126a594c019002e003c3eb481f8dda1b3c378864b0c8621b45948019103d2c8e42b8b228f07055c3c1826a966318b45164b2d899213343838b2c965f0bf43f64b2396522c8a596c6a70b9d272e17f89ca965711844a94b298dda1bc436686cf0c96003a593c01700321f0a592c019002e1f62591c6ed0de21b34367864b1643006400b885090ff006443f4b1f8f82150258ec52f0e1d2c6e1ce84a0924b113449283ca96330b6c3444b178b5616a422083ba962b18b43444b138d5e19ac2e741ab835603640944b1180e20a7a587c6a30951243e455890e961b0b5c30f895296171d4c3e34b098f22243a583c2e906fd2c161398ad900312c0e36d85069603132426586b307a12bfe2c686ac95fb0c0c180842095f7110c2564af9888212b24f2c6db11020cca4d3c6d70661265e02c80c092d31b5c4cb491f8b021a5a447c69f12d1223629985370f56))) (q (q (ReplayFast.packedGroup 6 0x1c52565c45708b22b2a6cac2f702260c72537c6b314dd2dc638e8b1183ea15da549c7190e212a4616d89f8949b118c3404a1988ee23ea4ebcb7106f1251e3148ad2844b0934548400d84e6004c00689d7044a2934197807702b6004c4a38a9292171b44376429d845a192450c422580260a74112899d0582061c0d6890a910f19046ca429d84e6004c00689d7060201dc038801906be27742ca88870db206b41b682cb059e0a7430c422584e6004c00689d7060208945498b1100ee00642ca8887059606b404f4d97845624b26cac6490031364e31485a09b230ec408484aa9b1f06140c480b700f936361a883189b170bec18549d782c21b6c57e89d69667038c59946758cea19842b3855f03aa2cd26c4c6150ce1269e1b089a69b0f094c3764d8588ea126a137c26f053d360e1dc88829b0317b46bfc39b19f135f637f82bb0df5221e36c88869af709c414f4d798db635de0b0833295b3184456c4d7585fa0c2a6b9c10b09591da63b481dc95230c042c9822515212e161218b849ae305845814c8d88963232067c0e3019d05960088164980f16546034d138dae1b4c36a8b209967011c02485d2994f115422c85d28ca7145c54c464d8c9a106c329488d889e2232651c2df194d2e2e5c88b8a9767112c68947ad97661eb23dbc44f0f6d11ce359847292ab2ecc4aa4bb9889e2ee25dac45117692d162278b44988f11446514b2b88962caa564c44f19651b262278ac88a031b242804b35889e2cd221ec23b087930de2278c46965b1abc5964281801a0a02582c82312a529361808b049463177452640cf85ee033a43ec30310f9059636d81648bc317845184c07860230da5cbc6c3172d169e2c585a69007023c4014bb78216301a4b6c0ff176d236646c896c962716445894b27907e2c9a590c8571641341636c8d04999f0bec6674839888620e21e9c04907a50f4602483d09ac722f40078d6297ab11e423d87390f3e1eac1e38bd49adf040c11b830c9adb09dc19b4bc982362f226b5c46307c535a63188d3c9acf1a343704d65811e018409481489ac722f400c80170f89344e33f8d129ac3272c4c18d350f89357e2bf85e10b39348632186f0898b1314261840093cb0d7419b821104fd05960b28303002a002c21289e51a420cda2f2c5e5078a31d269dc0b1015e1a1263acc75097910f62fb83b31a7610f42d74d1585de34526aec61b192d356e53c8682899713441f884ca988f14dc2998c469ab318b416a868298af17cc62b4d578afa1a4448b85aa879f01241e74d558a6e32226a9c6ab098d35461c0838305ce338a684c5e50cba34226a7c00d0066328401e82610b560afc2c582509a9b164c12685d09673178459c4d4b8d721bf25a4c5e10afe2d22232c4650ac935260ae818894ab17842bf8a549a8f0e5c1cf89069a8b1ae437d4d43905a041c6984d418cae099c3044a71890e29c469fc227046e0e3a60bc2ff182d34f628f86e69a77017c1d98402927f18c44f34473879a2bcc49f84c6887b10f42394bf986220c2c113823717f134e611382370f8934de4e58d350036260e17e89829a6b041c6964d33903a0c2418889cb05fa041c3eb493181d224c2698c7c901ee20b2697c6d11a1534b611b83109a5721c416d88429a5321bc16d88409a4f0f342024d2586a22d3a691c4a9094e03ec1c54d21858e09fa68fcbc10e9614ec37f4d1d842e346e17f87d69a33319c25d4d178afe17742e14d1580c60982689cb2b0cfa1822688c5d107e21762687c5490daa1c3a686c6b914f9342e17d83329a130f1429b85c10d161bea683c3470dfd28060d28a008baf1acc2fa83cd0bad2f1623a868d178a141a682c6d10db62f1a165c2c70596086a555c45508ae11643588aab09a1340e1178994921310843ea838d008a1ac44844d01884e005c00c838f071a1f542a586b109a2131c26d8126891b1234069850699ff0ec45364cfd94c61b7a67dc6bb0c461b8267cc49d19ef1a442cd4cf58a1a14cc2b14cbd88c6157a5ffc58117fd144e2898cbc92030ba44804cf38c361bc2678c50d0a66157a393c72719df1e4c1d24ced839a3212675c14b034e051a674c77b0e6d339e1cd849c99cb01941304ce383e2078c04f4ce1815602b43444cb199621b8266fc0ad01521592559cab309313306168825e961b0d14586850b1981337635d86270dc12c3637186e70d7a2c321c3c1b9070d336e31489e6935b145c4d68a6499b30b7c586c62f1619335e1e284be99ab1ef42a14cd38366049a668c11b078a12f434a831c8363152c26384c90d46122c09381b10e1d333e17e82ff10a12cb61e68b2c999b145c2b14ccb8d2a12f2553c11b154d332608584a8998f04cc662c0e301d61caa661c46712a5330628d8ca6977f20d440d8231177d32fe2858cbd8d7a1b8a65dc51b197318bc3734cb7867606e41bf4cb5836604a2659c5390a62254a658c68b0b3532be08483bc995b1b942cd4cab86920d2c4a94ca9872612b2652c61f1949329e16b8b0d12a6329635d86e09947198432c8952994300cc01d825c993f118c2f28962850308cc03a82a7053e184414049238396248a64ec5e5078a0fa264dc5dd0cba292a4d2c5dd1349293632e8a4c8dcb1a2c3724c99820a29b264bc3930b35325628b86e69927133426381b3192303440934c8f95ce1a2c2e04c8d8cfa) (ReplayFast.packedGroup 6 0x21b604989c890af024c4cc483f81262ada412c09315091ed6049891a8c13024c4e2435f81260d7a04fc093013d133e049890288af0b5c1ba445380be0eb4693441f894e00f4254441589aa23ba1d9c4891ae108461d9838a813b158c216856481371b145fb409388a6115c04d886d0422215c19e82f30632090c475883f04621054168809d104a24441bb88ad037215cc0498310813b08c404e8c17050226fc3da4415813621b4108872d10ad084610888b9082a341437782fb083e105462483090472193a22cc6a5065911560eb8a1e887b0b7c5f7441d85be0de210bc6590c1108560ec8c848137084445c809b117a04fe365813b8e321bb206cc4691775026e06c86f3013503f601f83bc8127024c12b825900660ff409f80668137084404e809b083e10544c1836f1a0a0bec4b98c49061608dc4f280d30f69036606c869f0d32084445c86ef083e105451d832d0c9d036e28c872e81b3084422a809d083e115c20a8459042e2a4c42b8b211a0a22f406d80d901fa0ccc19786a90d560c042ec84d104fe22d421e88a881fb084420a8d05083a026c09d833106020c0c0b387b503da03f209dc2111172027420f813b1152133c65385f5042a224c13f8b07120206e46aa88ac899f027420f88b5099e10f632e821111722c1c48081b903da22b441289ef0a6e309c67a835906ae15943608b2a8277115420e809d0136107c22b84d10916059c4c181ed160e09fa06cc21111721054682841d013a026c20f845308ae04ec0d580d902ce2dc40f688ad160e0dfc168843d0662133e4c1827e887b115422b84590d521aac2ec84c7116a13742f1865d1126118c343413b842210546828455013a026c20f845706660cbc3558301187a131c13f813b160d036e1088a9310ae1054682809b087a250409380db066510f65498b21117a084445c8857082a341410b845508b210f445a8d991b8a329c2ec85f50d4e133c404c71d0dd9133e44988a91012105445684ed08c614dc2b28af10396229425484a7195e209221ec2171526215c59088bd1596178c32e892b048a10f445484cf115a14dc68c44cf9526084445c885708931c74485443d9012115404984570962133c26484d1029a1124245848307aa13644528983019e1ed400e843d0e7222c43cf83c719352b2e40484550126115c08d81131152133c26484d11b8a112424588b507aa136432e89830f6a007421e88b11936345c1e3824515571ce43cf4a93842e084445c845508ae11641798a931556202452b831b115204442688dc50d4622d438a8b4f117925be0f68b06842f090c10b896f10ad2aae4c189870f6a0b1611b8db6842f085c10884151a0a372210bc2430422107c20a880912de215c68282171152046c18e82f106620cb4162421788aa115c22c8217099e250422484d10bea1a9c579496f842222e41798a930631133e10884550136115c20a8d0506661aac181812709a1112610888b908aa107404d845308ae250426484d10916120c0b38b7109dd085e1218455013a026c22b845904a21f9400a8217024e134435187150662369445e421184222c4455588a48423133c4568b11114a25bc45e844910da209453f885716421a7c4b9894b0422269a555c10b1b4d133e58888a512de22f4224886d0e362aac40484e1099d2aae4b788bd089221b4565885705e6115c22c87110676295c18d88a902222aaa588c96f117a11244368de1089221b434c8b1110ae372c6e488089b9725bc45e86b1115211dc224886d1622215c565871b115a299406f83610d322d544128c4f1b9537865888b209b33115422c8d9896231afc4d888250dc625bc45e844910da114c22b8517115a1c6c5884ddd81be25aa6ccc58b0be6173a661c62915c92f8630f8b8a92df336c458823912e6215c35c835115ce25bc45a417b89ae05ea4b7c6b908aa11642c585f30b9e08e44b74775800e1dd41114449998622c431484490bd21b84347868b0d761af42cd8ddd0dce10c41a183451946254c5f0837a9987366434d86dd0892107c20a82391bc220fc328863105b616a42ed85f30bee1b8445a88930d161aec35e837506f61b9c34488f9032610b46614de19892378442b496f926e25ba6cccde110ae366416d8c49107d36664fc8d989bc3112435f82f3067a1b843178ddf864e0dd40c786e309ee328a6eec629089217a418d837506ee32c4373819105be0b5c21889529b3322f46cc83749bb702a41f54dd9878a12e26ebc6bf140537562858a989ba7041c03a81889ba318bc6e7c5270dcd2c8620f841d082a2c8422b84591a260d8438a4dcd805e24326e5c2fb0d320c3c10883309b4718c43704211813a107c1088da304fd372617d841d0136107c4c38c7712e6059c6d18dc793ca0cca6e2c45508ae11645374a9388ae116419d8351152622f210cc1cb0ac5085622a8459043208542ec4dc3998a1eda6e0c68d16ed36fe36886ee9b7b08bc1208dbb890e0e3a6dcc2fb148d36de08183109b6b0e6c24c4db381fe0c426d8c4f30dc5366622b841508b236626d7c23114f536b606f8dab843a0c426d4c233006a0a9a6d3c94b0622260c11b87b49b4b215c6c6c2f31b19171625a85c49b4708ac11e87b49b430e6c2d041b18d6206c2267c1fb099d367e10e89ec9b3b0b644a9417b820a05ea6cdc33b06e9366619d833d1a26)) (q (ReplayFast.packedGroup 6 0x2bca4ebce491a2e037c4b588110bd212545ba8499074238ac2998b35188e275a738c64b165139be32286ee9cb31bf472c86fe9cdb35e443f4d9d99ba3672735ccdf026939a6607882a9ccf012c12d46778dfa0dd433b89e693af0b5c4eb4e658f2e0e92731c47908f6055a730c6d1001a1fc45498d6d054a01d42114e5f8c8609dc1504e5d8742128272dc51508c2159a72cc53b188d395e32586ee9b7736ec32988149cab11dc34b4e538e561cfc02b4e3b9a3221726dec68d0d822ee26ddc347122935be36185330dfd07660ec8cc09aa3040c12083109983260c4c38d391b6e1f125adc3af14da36f4255458981e6040c3e241d983b221cc2c48b5b020a354442288eb10b9323e32e8c8e8b1307644608873068e2d6c42e85891ade01946c68375048633023adcde5062116265ad885d05e61b141a388ab0eb636344c88d070dfa12c423b811d048614f432a82b9079e1a5c2dd820f0c06235412485d30ef2176c3d1872b0b122e8c0158e069adf17d45be88d493730bfc4dc4b4785b62d1a565c58d15952d6e17d8983130e35bc00d475b91960d1c455812b0d8a0bcc6c689910dfa04445b682b90eb620ac1bb83271a4e054471d41d983b22d6c0828d8b109e0d4472a8dbb1ca5395626b8e5396a621c26edcddb0ac9394623a84a89c6717b44f04e31857231ea625c64304ee0a9415082eb00f52d6e0ec8b5b13a638c446785371c6607444188e1b1895393e188894b1c53260c11b87ec93a7041426b89d296b707640828d8b1ca236ec7278e2916b536ee08289d2828f36ec0a34e519c52076426b8e4f020a362c5ad4e4f8e461bb43528c769c9b30fc63f4e4b93060b14722c9870fd938a60e88dfd868e0dda646c0df06212c662f5862d08c62c62550c5eb0b3507666e581d91c8d292e2ef8a4a8eab082412441d9868e04ac550831b0eaa044428c81d9130e260c64687cd105208dc6fe4c8d8eb639123aac34703b21d52550c2f118ee2a823aace491a2e0c643aa81d119ea0de464685668eab0c643aa831a9a2f14ec68b4c8d855a32320ecc3471c7e14dc71988f703b238a2724c1d906f202cc2b34dcb9306261c3ee8dcb1b6d2cb6596849a9c8f260c4c382c50fad391607f89cb1c8737241884dfd86120c440818dfc95430bc46b7869513060c2c06f80f3093614643e6475b81fe31dc18882371bf91d5671f875509361a3471286fd0ebe0ae419a47559c7e0314090875b0ebe1d5419a80ef057200b45504e4181be0c2a71fc451089e1c0271ec23304b535ee1718d7a9aa3270c188894b1aa138ee3ae81209c7314dc65e4c5598aa1bfa711c3311c460cda71bcb2716d2211a71ac59306022512719c537068e341c34786c10d860c6447b87010aca0ae45954e318d72369e1a38a991b4e341a6fac65d1be938be2f5839b07c538b66238c7b0df938ae38086ff0d86311a714c7010dfe19845d28c7a9c4f31ec34b4e2588ee11ec0904e15937e38541844e23835a059a710c1031705387e09284c89adb0c0c0ae8d6d002d38763688b9a9c3703fc6c54e1998760c6270bc1d905b20de2203c407007e101254bc2f10d562a5c18d4c4b9896341a70ac23d0fa1384e11e830e9c2308bc12087d09c1f0ae418c4d538d3e354a706c0df1b15382e17d8b4c95432a8437e4e0980720ef2555caab0791338e1818ce29c0f0e8451984350b41381605887689c070bec4a24de7815e379a700c2b9049137fe32a82430ba537f617e82ff0d561a7c667838d0d8a13442978d069bf730d418c4c79924a31e26fcc6970dee170a06ec15d189e1a8c06e4ce38916338a1fac3f507a136ee02d8043020a0c341138dbb095137de4c187d081b7074406d4147820a051c1868d6f008a089c69f838b095537d62e1868b16ed37ce06f8a3e9be3010c0a34def88ea12e26f6c0b500f937ae131821a9bd311dc5638a329bcf02cc2b24de5844e08dc00d4de381e6040c00d4de1844e08dc3eb4dcb844e08dc3ee4dc9844e08dc3ea4dc19b8212ea433c38f10cd34663688d189b8b19743804da78ab20dda6d2c539097d366605487689aab0b641bd4d51847a006a232c1cf08c9349e0de81cd0e6d1e763ce877c967b113459e4b5b90522d6c40d4d198e461bb268bc1c50ac52fae57c864e8c032fac3004c738d9a31ca680c0fb021a2eb2671c15d01b9334e01e85aa995f01cc0c54bf7801e00645fb4ca78c8216b255ec6d31579321602d814a987b1b5c6274b2d81be05020f3c1f703ce027a108c5f309ba0f340328a0d165a101412681230421275626b89d498170eac2d54bf7802e1f6222bc34308ad2eee007801700321f2245ac00f1169001e33480070fa52dc636a8a8495df2bbc3424b2186761954297871087a717641e985d0962319ac2c885d8949b17bc5264aff8c9609fa565c63f0b592ade3698afe955317bc2f4889a9527005c007801900352a161dc83b514a7109c500c01700320e2a4f7c0170032003c3e849e58b1e1ab24eec92507cd27260228049099927164b386ec933b067409a499981be04c248dc7c70a89240e66984c69203159c2798544882b120c20a409381262aa2443c093110d0036049800c917b024c50048b98126354245ac0931a0122c60498ce2915b024c605400f8126003a00bc093002d22a60498a528033024c00c48a581262672449c09313b9) (ReplayFast.packedGroup 6 0x36d635186cd0d9e36d275bc2f314ad3ad626889410a0d3ace2698cc89d630bec49646278c76189c3d54eaf8a1e3ab623c849a9d5715fc64b4ea99c1212b2753c10d01f6006a752c6db15093a8e2c285c09997046c66540f981f212a262ac6c518aa2642750c94b021a1fb2665cccb14ad3a7620f8d2281f3129c20f80f907153a6e279847d09713a3e16b8bd29c4f0c4418482fd176d37fe08d890f1bfe0c7a703c00d176d37f601f838a9b6b2a142534d998db60062693c6ab0615323e08680fb0fb130ee4c38e288a5718d42cd425b839237f2002c00518760d1c12d80eb1c7e3a3a12dc005083a38fc12d855517f61b742954c8189b2281261dc005068e38fc6404b6d8e82015a487cc3b14ad17ae00780191759127e3148db50a4217aa090ce9d106900161a3812104b6155424f890f11d200144c2cc7701fe0bfc0c8cb7b062100165fd834711d21ff400285e30bd2204c74a8810800b04843ff82f317f60d1c12d8555093e23a43fe8d8d13222e345be824316da204c74a8811000a0b7c1bc81910c361bbc35086991309316e62d8310921f208c40d86c51d3504861a3812111d22e723afc9830f99048624f87fb1522243c3fe40058bd2201c0458753066a1df43e3875f191e389412480050412083c0908e071c4d26164038e051b321a1c32a85d10bb217d41e183e9100906460c88e050d1106460c88b950d1e0c6a24fc49f068e0dd41bb845705b626141a38e3f1a4e1dec5be8d76930b26143ff4e9f8206333a6bbc2f30d8a35dc6c641978336065c4cd831a989708243ba42a5854a00d4625449f868e0dd41bb82d105be0b5c16d81bd093e0b6c5ce4c8f8cba323a24fcbfb0da20d1c3fe82fb04620c3c72f80df17361bbc408861b0c9617a45fb84f1093e38b274ac5f31d293a762ed85e30bd2218474a885e9d372e3437f876986ee0dd4057876897ab11dc5ea403181ce00c26a0c6211a81299e2fa8a669c5b38fc71646758cb219d21f8c6b907e100c61cf80309c0b112c7024c4b8836312a6a0c6c71a81353e11d8d4e81bb0c0c06e4a6789ba299a229c5f508a53a663688332956317cc5584acf83ee2b3a14ec58f05392af63578abc96231abc5884d9785fa365a704c4431c113a5e68b8d8a9d2b162c4e0449f8a460e8424f4b9d973a25ca749ce371cde211a748c82d17362062744c1cd06f52fee7428e89116e0d1c6408bfb01d63a3e1bb84571b7604b4746cc350635320620e825b0aaa07240748e8b1902046c08b83350f822e7c37f8e2b0a46298a5fdc41d04b61554295c52b03822fea745c1c901d204c2646c23119193a267428e8899ef139467b4e89902a0d1c45b825b0aaa0dd41bb845705b60b7c42582311b6620c40de8d27066a1d743bd87c11d1219742f18c8f95ce1c04647868f0d860c6c25b85409d1320544708e8910c61b144c88d8d05e63894124820f0d2d3a264258231044a0c44743c10301e61fb2575c5f315d510760e9841c9d0b0d1c33bc6b90ced33de0328cf6921f08c448743f18d821b0c34683f08c8316a458b86490c82003a2f5c39b0bd633e42cd80e301d62ffa39dc59b180a160c39d88fe9b7707046dd4e838c8a2c9a740c23d14f51da60ca876897a707045e949d7906203dc4eb4d77864a35b610682489a0b0bec4168847001a350c53d823d1ada1f225e3cd051aee2f1a73fc7c70a8135b6008815d1a92061403b80710c121b6c034cd6d0db2005a018c069044201440184cf783de03fc0a5449f99ee127a635c2db18d539f611c89729cf708745228b7a9cf308c46d94e7388ee3762734c50f0dc538ee70189731b16035c01d838e959b109436c8acc9b3b08dc3e644ff89fe11ec0ac4d1986122e764c38b7b8462089c11b87c2952f1ffc62487fc87e70b4c6ce425b952e1bcc1b8825b068e346446b83f3173a21741798b7b0e592e7654b83710de634645ce4dbd96ae0dda68cca971a6e39a25cec8d707e6199610e897284b72a5c3798371091e07644078845046236f45ce88d707e6199468c885d0d8a0bcc4c88d8d069e1bf437f8a570222044c12182090572232c3ba825b005638c60e987b6973b2a5c3798371108a07644078dbd11561ae4718885d173a2a6437083750a1e3362718ca97108a303c7348231001a2fa453d4dbd8682312442e4dbb83a61d2a5c2cd8d170a1bf2698c16b001a2fa254bc347122a2a5c10e831106e21bcc0ec83471222345c3fd4bb99062305c188898313af275c4184a978de60dc454b4b67905a211c0068d30952f07641f98dba93af041c3f6490f862200344b643f39ce6275c1f981c916ce217417d8377067634bc6c5830901a63792332cb671c750fce73989d711561b741a38dfd03a607041f9852b8a561bf437f87b70572199418c8695177114ae347868d1b7a0c645d18e310e010fce07580e3025a0c6c18f868f05ea1bf415c890e87e314ac531425b8a5e0de4168825b061e037c09b89e30f6d096e34f86ab152e134427783f107e6096a73bc98306220c2c11b82311ceb0bfc3e143e587ca0fac2f383ca96471bb43688b229ce70d1c48a89d69cb30c4470bc227046e1f6268bc98312d9275e0ec880f0e460d1c4eb85150a121bb437886b7164a39643258e170ff9275e72489d716e6126c250868d08ee1bf45738e59101a195440983a1072a2044402858b0bea)))) (q (q (ReplayFast.packedGroup 6 0x3411889f4876700a41bb837505f21b9c37081c103a60b44290868f0d760b6c18c8243055a254c5ed87e917ba17bc2f48893112234140318978854700a44318855077d0336147802916c603343fb883111260dd41688928819b00a41d98dbd0052342c34287f111260ddc1ba81b903820b4406682a28d0b00a448a43b380521a14384836900520ddc1ba82f90382074c16882db08ae1d0c6528edb17b608c41d98a17054209dc45a4b6380520ddc1ba81c116c620c44118cb896c700a41ba82d116c61fdc449892985b6212c118892896c700a41ba82d106ee075c0e081b916c6342c3f880cd11260a8e422800d00e22fa4151818496c700a41ba82d106ee07040dc836916c6229c3f78893019a210c03882a3030d2d8e17c802906ea0b441bb81d303821ac42a5870b07660b6c3a18457194a2f6c1188a170542185445a428f851e00a4418868590460efe1bb837505ae39a2147c2fb189e35e41988029051e0efc56d8e1304ee1e443ea86b102b20fce214837706ea0be40e08ca2851f00a41bb837503820b6c425883d1971033603682f907e500a614780e9039200a4002868511ca22ec19d833d06860d141bd88651a5e0534066428f8052001434288e516c6094c419861b11760cec19e8343068a219417d8d7906622b641318d63085239bc32588df109a0b6c21e828f052608846454b638052001434288e5067a36fc4324a4d889a113c6414a2b867a21723dbc4690acd17ae23a8b54877f0bec1df419d8bd231aa014c029033a17aa2ffc717121506765d9871716c605ac21e819d08ee1a1400283430236342c578874b0ea61f1c3db81d71cb628ac09a8ac901d6083c49785ff0c0a29323dbc11b08ee1edc2a180eb09f6083a5b1c4b116ae0dec16d8b63067a046c74581311036037c6d74bb3800a361a164c615059219ba0acc42702b117ae2f5802893eb275c18649db878a227a2f5c685067a218c17d811b068a0d0c19d85eb0aaa27447458831187a38a418780df1c6204c22f5c685067a218c17d811b0676235c7458a2b1062037c76f43bf9c263142014c33d005109a638b8d8682b3005c2f540738a9e0eca014c6851dba0cec014886310b6276c42e81d710aa00141b8812b06860d1410a8455178620d4168823100e6037c074830f1036333c140807501220264102818a80e7022c3c283350f821cdc3a0813716e62ecc2a282691912000c02b402980e60bec3428edd067600a44658343068a0cc413181d7114e00141b8837b05be34ac118830f01be2eca014c07305f61a1476e833b0d620efc19881590392074c0eb837316ae22ac61e8d79068636ec3a28de50fe2098c17d830f1da234c413e8019108a29e4214802882b30efc19d86851dba34bc0a6807313ea03a477080e911560d0c1a2837b019b0b6c16f83350eca3a2c09b817502b2007c06649f586760bec1988263025634bc4a089f505f600141a183451a160dec16d82df1766037c187823116f6338c40c4bb3866a1f045b981370a8a1594644892f004a12743468691176527d617d882b06f630f46bc82db1bca211472b8e60877f01cc34288d71892115442540738d0a3b7403988cf0e2e1bb2039c68506763b744ec87170fee1ac42a5871505f60cc41998615059201cc06f80e91062056c6578bc680e70cec3428edd13b21c5c2a5812b05f60ccc4a086b10e2a0cc430a82c90cde320432a8685113e17bc76e833b05f60ccc3fb848f1dc607241b988310d061a1c61e815b178e186c22d8e29013e0c3c039844713ae041c4fa83be9dc70d141a18685116e0bec19d837b143e04dc09882df1096014419a8adb04621d9418789d702b20332770c51902f13b7e61e8e29061d3b7636586d710c53b5e2278ed6977b064c5de419d833a06844e84bef8d7a1aec5f7420f998a30d410786969db7229c4a94ed98c62325276bc44d1837320c4534685867a1a1442a8343068a1d0c17c8ca517df328c5f789528d0b306c19d86851a1722ac600c1d717511a1600288bb089a113c64188a70d621b5c207840d08120224043808308a2112c2a587150d0a2f6c6008d0b104605340e480e90a4a05e2600c7e905f60ccc198815b0592027c2678adb00e230040c5468585b618c4342495b8a06256a657c4cf195e027a76ac00d1c261f141188c169c27041c7094ed381be041c51f87d49da3041c5d64c1b98360d0c734c2f903a60704734406d8a423b42014c293051e00a403643df81020aec342868307be11aa768c63b0dcd083e107831c98370dec16d8c1b126324d434689308c6b18d43734e69994a1d0c4a94c1b9892260c60d8d35103132e617c874319452e4629083a115451d0e2908cb885f31af4734419997221ae445b41598a462e8c27f8178819b1d243a183350eca0664037851102ea03340ac426585f209944d04eb984620c3a10dc24b04353526113830e81bb1b6475c407781ee0372034cd4900ee01a20b7c16f02da126a767c0051d9b372c4054c5b930e260c7658e1b01fe316a765c81b1b3a25ca4bfc97f10a6040c6c54bf38a1e2fca764c01100121f62763c3190636091c1228a609d8b0ebc2fb82390b5630bc34d86a10b1e3402761c5bf063d3b0629b8c6e94a7107c25383a914a53afe35385931d393af60268a568ec71d8c486851d0f493aee69a89cb13061f7275cc611066d) (q (ReplayFast.packedGroup 6 0x33a46b64dcf821603fc6e74ddf82d6374e188830905fa30326e7c8c50052204a6e1c23d04561f425c1c9cb137e30345c187d0979f2da41dc89ff001d09b63188ca50dc21b9c34486bd0aba09b2443c887179d2d765ae83771d1e0dd2550c629154136f617e822712590a3e2ef857f13da166c017828f1d8d2c862f383c51641099e03285f504b9085e3628267042d290e2818a42878300e422183c08247122c09184cc9b630e241c081f706bd14ae23f847d1872351c2954d678e32242a651c11b02612f0e22b8dd118860d145e14c43994a144c6e8895319463a2209cc13901a2310a500c3b107522802614c6d31851341668288369ac723643764d55867a28da698c4270032003c00b838b071e129a62ac35118a9342e08e8a9e9a0b190c7384b1b81d62c6a65cc357125d2c8608d8ccb18ea2c8425f4caf81a60cca645c6d91d49188e35d86230dbd1ec63cb87b099032edc4134c518db21ab2627c6b309061ab417e8e9c987b14dc25f4c2d800a202a5fcc10b03150d561798319064a090c6f5419b86aa0c9c0cd86fe97df1a0c344865f1c092f4e201845b0d0d2f3675887fa97972fe44c18c8e978f195c7514bc38a260dd41bb81bd19452ece11782fd06192ea63228bf6971317a46c942819c2601d46e982fb0502062a13ec27d06610d4e6748248856b0d4c19282b50df92dc620c84250c9d2d8e07d8de0955711dc4e884b9023a2aaa59dc4bb0972047c59e4b1d8df61c041578c7a819703ec53d40c9826204d401080f10196032434b4b0d83ae158c0d08ba90ace1b9c371842f0d76254a582c1d70a3e2f0c15785130dce1b8c4918567175210bc35d81a10166254a57ac2fb0d6638d468084ad1bfa0c3a0f0c0451be100fe0858311156e00fc11c8e09077a106470d810b1296062c0c481e102d12bbe36586ee956f042c547c88306152676120899c942f137c25449db895a2adc5b886ac933b08bc1c7498d834a05a2494ccfb19ba211a313c7d10bbe1f22267c6e30d7e20d442f843d8c6e1b9a1d9c879106e213c43a83998c6e24121b9c6bf1bbd0b4e08284e1029508560c9899c83ff01441cc83ea8383120c75941a7834e0704421811b107a1bcc10a89190aaa10f422b8ca5066a1f0449486e10dc618bc4c68bda8383069c3c086f303820b4a0d3c781034e0dc40ff87250906134c48c845706e6332440c4373994a10f441e81c90a260dec50b8bda83ff1e040d383710e4a134c2a586b1143e06e431886e10d6e15cc22d88e906760dcc57741a7834e07fc425845511ad07fe0d386f303fe0856169883d042a2112169c919099e0b4c31383b292330d145e5462783ae2ea457a43b39196046c10542d383a635520ffc1a70f021ac40ff88e9067a287c16981d710b90b4e19d8a1f03ae2d5c7588c3d1bc907fe422883d122a2f0c19d833d161a20d46f386d71639069e0d3884b0f020dc409581ff119e046c45b8a1f0372072441883b306ea332c52b831f11ea0b4c17a852f17a615d43bd84df13b609221d9c33b067a218c7588c3d1c51082e313844d089e12fa0d3c781034e155437981c11086046c21e8a8f08ae20f41bd8377067a0d1441a83350f8224a450186e1108e336411c85131d6220620e0ca1f03a607040e485550de6246410584cf1b720eca105c85505b6082a547c1b9039220645478a7710692a3e0858eb1151e2dea48cc6bf05e60cf448c4627866a1d4c3e089290dc61b84313898d88fa13cc25d49298d1a1af42a184ba899f0d0c169837487673374267840b0c76359c1d944cf90522c1408d86bd08fa36c425d43b39052208c08d8335076612ea0d3c1a7099e0cec19e89d90dae20d2267c377037224a20d3c12b06e2134c2a584830d62272431886e10d6e24a40d389d90e160b3c26741ff89a6120c66481a789a6152c241898d125215c40d381fe9617282c42c47818052231c42088a306e234a4105ca0b143e070447483431b761e041054af583ae0dec16c8b0d1229285e66c8dce93eb147c397421583ae08541bb49798c52230a140c1a5040a024417582809253134c57a442d8a5e12fa149ca59191107fe05f81fe84db10b4294421597860854586420b99ba18c437386e117de10dc1498297041609b245ac4d318591fc63168d808567062405b8184851f0bdc3ba4073848a1dd2014c00500e622ec01482b3039220cc147837510ca0bec16d8ed510991e0e624884c8d0b2cec3d244f78d1e280a1f9c0e9126501ce1f980728997134426583d087e7072415943bf8a2a3972159c02906ed0336244854f1d6901ce01483bf1b7a0efc01489150052033400282530dba22ac159828f11962174039837505b6211472b82311cc10dae0d4836a877f001413480cc87671f042a142a3998a2e22066c0cd054622dc159c11b0052274452b831f06ee0dd417a82ad0382074c0eb8dc31b750a8e0668029000a0ddc1ba82f90382074c0eb811b19962bc418f844d0a860ab458542878dae0cc438787110d5e0b22066c0cd0546033435f802905e60c6c18c834f064e0c94147837505f21b8408982b3041a103c14342a3916e0a3e179802906360c641a7837706ea044c09682ad03a636ec3a9898b179a0c9c0ab8e6309ee126a143c2870f05033601480cd0dae3b74689885507e5033601482a305f60a3c066861b076620c41ba82db1096) (ReplayFast.packedGroup 6 0x443b835305f60b6c3188761105e373c5238311147637dc462821d11da145c508414781ea12a4355814686a73974462800110ee00a4409886111d633a442442c18d7a142c36f426f8d8a255a0ddc6b908d22f820dbc2fb134d033e0a880ce836b045c0988bbd032a23d20c7c117037604c209ec3610dae1c6c4ec40018002236c0db800111b6340c0c7813d06761fd451d823912d60bc435582ff0fa2353c01985f707a2295c18d8319119a044412184d104ae06d40494001831e04f419d826f11c200044248b8307c2231416088d50e3a286c37686cf0d9a27ba160c0e90396146409b849b00961a546228318800309bc470818f027a0cec160835300021c642f488e30b3214642494001831e0b041a981cb04de238409e833b1166242c37688610d4a1adc36786cd12ce0bcc184830b13de087406f84290bd204c41a7832704ca0ad437f813716ea33d42cc8113166a00043b1435384de23846e983530dda1a9471a830a86a709bc6e9821d105e272c0c782c111c204f419d88b30e3217a4471862d15be167418d83191be21a2c2c181170dfe14cc5a182dd06a516660e5856311e6159c67a853b08d238b4265cc471ab10b0613788e111aa1c74485826f11aa132c41788e10e3a063c09e833b11661fd443082f305821ed41b188e30d8a1bb435286cf0d9a0c244f7821d085217a41a78a57064e1bfc5ba815312a10b0613788d511c21c7409e87f507120b042cc83650125166646a836f036a1c7437685770d9e1b3452089ee8997238438e813d03ea242c1c486ed0de20b0436786cd0d960dbc4f781ad088a061a137c26f0927397446243e19296370c4df8e31062109be2cb88ed031e04f41f0826f09261244151c62919f109be287852104de0cec45982a30d2e0c6c2c185810226241c1d180eb09390a8e28b850f099609bc19d82f505ee0bcc15188610ef20d844718e010df9132e19d831f0632045c089811b05ea0bcc15188610f7a0d842a0899b11c50f860c783e1105e04f419d84cb01be0c4410e84950b320c7c18c811102360bcc56f88cd10c218dc6718b7a8b33126426580eb0b32251c471459987360e84137833b11661fd41b0886d10c20284179834f11161a5c18d8a611986166415687ac89970cec3fa8a3f0936128446684750d2a0e6c18d8319113a0444121894711c60d94358886d0126318c03187090996097a1f0c18f01d2149409e833b07c2126c250869507360c6444e824300c625f469a43e18fea0d7c4d8886084df1afc35c886106c2238a0c7c813130e260c16287d0827b04f446d826f1026261c0c7426f827a37dc72e88c5197206e4459826f11aa2d94258837d8a3203a409b813112ee2dcc53185630e060f840568117004a10ac1d387930e9a1d24394854506ae2fc2137c7f50f6a37ac1738380836f1a7c51d413d8fea32e4137837d117220bc72e88c5012607ac46a8519027a204c07482e9109218b40db8cfd0dda2382137c13d102639744628cb9037222cc3fa838104de22c43da882f11aa03a428c88fd109204dc0988c650942159c0568117074624bc16a8a9b126a238247eccb90fea09bc458882f1cba231409e881301d206e409b804b12fa260c128426f870204f472e88c51972024404c8e63062223f4424826f105e080438e871b11c2238c606c525128d09be0b5817f04de303247ece63027a32e46ef88fc9cc704f465c8231046e089c42487d1139623f604c809104021c7438d88e1136a238a09eccb90fea079c173813d046e089c4c387d0827b0c4408180f3027a23f43e84b83970620ba730c6b10e1932e665c8e5d9296260c3e88e15846e384608683109bef236c4178dd31396384265cc8c507060dfc168893511c232e429282e91a6b2a6c4244cb9905e272c69a8df6926b22cc38c871d11c6235449a8813130e063c46d88ed1be232e44178dd31c36370c430884906a21b145c7862d0dfe14cc5a14cb98a32397465c4df18cc22e346ac886110920bec70a4cb9997237c272ecb9719ea05b45b94df196de1a242af85670c56073c59a418f9c22340c0c74cb988c211a445985e916de254c59a8b15837e158a49ac8b3126a118c2348461162a146407481cb12ee298c5b981370262009408b8c4719721bf258ac8b3105e374c4e5821d1c22370c46d88ed109218b42ce86830d161a442c186611a3e0a8c5c38509166524d6381882f1ba6272c7088dc311b623b458a88488e07146452841b78fea1a9435b8309061600ec49a88611be20e0c1bf898301261f4406980d1036e14bc381895711c538d61138c0c9be337c449a88611c6a23844b383510d4a0b4435b88b30fea0cb451d80931092236c0c681eb0c5a23542f486ff0dfa14cc3308b429c6b1a94184830b0d6e00ec3fa8983012630343e881eb1296235471a88c49be31a94185893510c20c2401d83811be21a9418580151296303446281b905e61adc6f588d50a3238d4470825306a21bfc299853b056a0c9437e85670c0e2caa71ac5190dc537ae38e871b11c2303c47149358d4a0c2c35b86d111c237ac00a894b181a24d4462429985320af413f4deb8d4a0c246f5830a95ef149457b4e31821a1f426fec63719612c1658289109be3089c3e84deb807637da674c2311372260c0c7c31102061f42057c6bf067a0bcc396837706320c940c782ad015e))) (q (q (ReplayFast.packedGroup 6 0x4d401080ab015a159c1fc8001048a231431383af0959231634884750fd231d42568393075e1fcc4f0859b086a30e21fcc1430092011c35783f918ae19543f985e90d0d1ed615b87e90e921cf43c68131026a008402b478d8fd20adc19a878d0026002400887c503ae15643f1835b027e26bc3fb45b792fa1f0a10ac69514ae046c18e82b708fa11fc34880130012004400d820f0f8a0f5425f87b50b6e091445c821516122334099802b005a2312466c023004a23162cf896b0fe508565de82150042394a45cc1d51cd51f464f6802f0b351ed615b83d50092011c3f487f507921abc3cf879b0efe092462b82090fe617a45bf859c87f332cc1fc84ac841f046c29b8c3d09761a54346831d184e16fc32a87f50bea32ca100c11b008e1a8434c86b70fa208043fc8c270a6e30f432a84bb1a221a5400085bf0639080635186d5084e0ea4256414380260024008801b02863b2410087b5041e1adc45c89670dc61fda45cc0490d46011434c84cd0fde025c04a808d0a6e2bc458789708fa3004c00480110da61b643fc8c1510a11ed6100801302863b24004801100360254024804501be1ed43f784c90a5e158c0e587d10f9a1ac45db87f913be154c46a849a8fa3037c024801300120114008894d192636143ee47b581be004c0048011179228fc156cbb70f99083e10787ef00120044009801b02863b241008049008a1324297856303961f340dc82ad0d62349c26642ad93be0612107c2010026050c76480090022006c04b8095011a1fa408d820f12e21ed40eb88f7026204d42b18567004214c405687d1063e3a341bc82ad0e951f4604b8095011a002419d833d06861f846678b0d0fee10ec40988cc8f6b1ed43f1478b8fd21d3c1ad81d50f1604c409a802112191ed60468097012a083c4b8801302863b2408d80090022006c3da87f90a6e394425d47b58402002409d87f7061626bc667420f8026050c76482010012004400d80290fc628fc009800900222bc429b87c502761fdc298853901c603ac23b811b0fd2271c1078a570d1e0bd436f8be50f69083e01487e30026002400887c502761fdc3e880eb0fd20d3435f820f0e951f460048ccf0615080600981431d920024008801b0fa21fbc46280df11b62384100869d095222e2470c0130012004400d87ef01be046c04b8095011a295c6378ec105ea0bdc17985590f8a1f8409a80210e661d64470897101e210ec0b5851f02ce1fdc1bb8d2f06c21f8a470c0130012004400d80290a2e1f8c6b387f691b7004c0048011161e1f7428b8af10fee14dc129420180260024008801b02863b243e887ef118a037c100843b11731f74014851715e21f8c3fb8537060f1bb438c87c484030cec00980090022006c0a18ec90fa21fbc46280df023602540468551040222e418388cd03161bbc22284270c8601f2466c0950022059c697430780260024008801b02863b243e887ef0236231406f80950aa2080445c833b060e1fda45cc33b012a004c004801110a205a419e89910fc61f1438787190fee29fc0c287cc8403004c0a18ec90fa202542a8833b0012004400d87ef118a037c08d8097011a06e41028201026a233442889910f8a1c3c38c87f70a2e1afc4b88da3095e12a43e183930d5622e2466c0950aa20cec3f780130012004400d83070fee359c3fc8537187a0d641ab8cdf1b82322459e4307812e02540468049008e004c00480110a2e25c418384af09521aac23a83310976155c29b87c50e2a0b2432a86150baa2a142ed87f3104b18a434047d180920114264852f00260024008801b012e025404688cd0fba00a428b87e30fee20943e889c8919b012402284c90a5e025c04a808d129a1f4635887f913be09bc3f088cd0fa1235604a808d012e09bc3f08699178a233619d888e918b025c04a808d00260024008811b1792231409887cd12e2156425d8475176e12a2412c0950092011434e86a302762092462caf1023628ba0f0c117038604c20a1c0130022002445887dd0036010c0228143029207840dc81ed01be1f3428c8049008a28fc56285628287004c008800911621f7400d8049008601143eb88c50286037c07f87cd129214642978a3f09921fba462c095011a080c07f81e0917324b410e8a3917121fca459c5e90fe522c608281e0913b1fd42f98cb290ef2d3c000486184721fca424c01300120044417c0050fb9204e04b80130dde0cc46bc8ad915fe109a3e8c6b30d6200046e287f880b3016471e427d860209f23e7c8e906f61a0c344819305763812181c6d70e1a1c3c3e78a9506620cbc181895a8f9f0054180895b06651ed630f89068f5b145c535446588c633c471c85370a3a159423281bf188e2c7434347798c5234f23b1c2c1194a279c373851b0f461f3a3a6c519162917fe5d28493988e2c7434143e18a5e09ba1a9c35f013e056c74c4001800221dc1f088d51cba2314014881306a60bec2ff81d1092517fe72e88c5000221dc014881306a6287c5ce43e1800221dc72e88c5000a238c1a983e10bfe23822cccaf9090e34fa249cc77105d0f86249800110ee22cc5e1800110ee00a440983e111aa20bc6e78cf71cf20c446fb889d109208743188a2c87c3000443b83e1102600a424943e187c22124118835305f636cc6188a3b062220bc46288db01be147c3148cfc87c3) (ReplayFast.packedGroup 6 0x2400887d7012e025404680f103720ddc19e8d8b0fc103c6552801e8193002400880130f9a007c01fc1ed0086011407f81408043007c0a184e3012a02340218045020a00840a0803f0405008600480110026007c0828043008a05040f687cd0286135c3f7801b06161a946678a7f0fee3054183401f8286004c00480110036025c04a808d0092011476480c90fde007c178869505e61f8401087c50d621b5c07881bb12e2120c26a84d10fce1ab4297854f04021fdc49187cd1d62083c0db82ad0c2e06e40968426841f02540468097003e0bcc3f080130012004400d8ec90d2a008407881bb12e2012406487ef0f8a1ac4022848309a214bc0a184d50fce08043fb89230f9a3ac43eb81d70559080629780130012004409f87d703ae32220ddc02914ca1f8c27487f681e3007c00980090022008406487ef0d1e3b240a1801b01e213543ee80290fc613a457187f681e302540468097003e0bcc3f080130012004401087c50dae03243f786b105ee0bd434982f11d92050c00d8049008a1f9c277848f09061344356852f03761ccc3ac80f1039632220ddc01300120044073802b005a08543e687f51d62162c100859f0fe5008604a808d012e007c17987e105ee0bd434a868f01921fbc0098ec902860024008801b037635f437f8359062a22e4584820f01d60084073802d12e21f3426a8eb10fce08041fc89dc841f025c04a808d0266014401287e7093a13544b841bb812a023404b801f01921fbc0098ec902860024008801b00920114297853b037625c424184d509a21f9c359800104be083c17b82f50d1e004c0048011026204dc18a805100a61bf43338b0884bf03243f78143011a025c04a81bb12e21354024852f008a120c26886b30002007c17880df15020e4c1fc830e842b004c004801101ce00b43e683f91d6106ee06480130012004400d801f05ee0bc43f78ec90286123c2778e4100521f8c29d825e803f004c004801100360a4c3ee801f01921fbc0248045042a1fdc28b8ccd0ace14bc0dd87c50d62134435584751c82126a0ddc51715a614cc29d842f03750856009800900223b2414987dd00521f8c0a184ef01921fbc023821510a213a46c686c5013609bc32a852f0ab21a9c23a869d1a221a5c2dd80008ab301144af865d000113a6009800900221f14129813a842b004c004801100363b2414987dd00521f8c0a184ef003e03243f787e905f61b4425984e90a1236fc09d87f9139a08542ac856508d217fc08b835906351566023855712c6175c3fa44e980260024008801b1d920a4c3ee80290fc6050c277801f01921fbc2b1852f0ab213a43fc45598da21ac438c899289d32ccc01487e30a76383412f87ee8967186c6df44438d621342149c0c90fde050c26a87e7003e0ab4534848300260024008801b0092011414942ad80260024008801b01921fbc0a184d50fce120c0248045055a0a4a1fcc21d13562182156c21d00221a64359800104722dec3f989ed0c3618dc37787f6840317b4430401f803e06e40098ec90012004400d81cb0f9a050c27780c904021fba11fc23f0b1a329a096c10b17f2110c540401f80263b2400f812d02260024008801b03ae1f8c0e180c90fde050c26a87dd04bf011c0218011055a095c12f82390bea1fcc73d8000855b010c023897d0fbe2dcc3f482d1042a0ab412e821d04721fcc31689890b3a1a2421583a317fd0ab62fa85f700021fcc3168954842b011c2f485e30fe628343fa401f80263b24064814306360c7400f84ef0fde002400880130036083e0e587cd03720806009848f176e120c0248045002206146dc830b14862b0200fc0130012004400d8ec903aa070c15b833b03ae1f8c0dc80c90fde050c04b8095011a0f5426a87dd04021fdc10787e1003e3834099401f8fd2022c3c287490e7a011c021805712fa000c011801f0fbe0dfc1688942841f004c008800913221f1438c838284032b5c0e187e903aa0adc0eb86530e9d03260098ec902860024008801b096213a424780c901be2f2415640c980260024008801b1d92050c25884ed041e13a408d82150976032409a80090022004c3e281d70fc604fc3fb855903aa14e408d8ebd009a1e3418e40c980260024008801b1d92046c0a184b109da13a410a84bb0a6214e447d8201041e1f1424783d507f2295c18f868f0d260bd417b84b30c4e178c4668b090e6607544f180ad0eb2159c06487e30a3e04ec3fb462787921e7412444b387aa0ae412387f507921abc3cc879b0f2a12ca1fcc0130012004400d8ec90236050c25884ed09d2085425d85310a5e23ec100820f0f8a123c1ea833b07f21fd41e486af0f321e6c38a87950caa12ce1ea8049008e1fa42fa8c570baa1fcc2be85e916fe23342cd868108560e921fcc0130012004400d8ec90236050c25884ed09d2085425d853911f6083c3f485e307f21fcc2bf88cd09660c7449582f505ee0bcc61a82bb16121e2c6dd89ba89670f543f482b70b7e24bc05580ad0d0d0fe60098ec90236050c25884ed09d20024008801b041e085447d85e3097614e4297820107aa012402187e9075e0fe415b85bf0b7a23342fb892f01562f4a1fcc3af0676004c00480110f8a24ac32a87150d3a12b210ac0130012004400d820f0f8a0f5408d84750d2a295c18e82150a7212cc3da81d50262)) (q (ReplayFast.packedGroup 6 0x68415b854306b61e3c3e34047808a1fbc0098043003e023404b8095007e25c40ab8ec9023612ec34a88f5067611d4027871b0092011c0788cc903ea2edc5fc84df025a12b44ac87f51c12343c5888a8481e3013c0a180f082af07ec16941438d7e04f60238043002600240088da30b6d04b600f871b008a1fbc0468097012a00fc4b88043002604b416983831d920cec52b412d803e1c6c02287ef011a025c04a803f12e2004c0dc81fb1d92046c59081310fce037c50b40f1801200440098097012a023402380430fc2333c1b0812c809f023404b8095007e25c400f80470086004c00480110ff209bc35c87e1199e20fc37d8655009e04f419880f1012e0234009800903ea3ac45fc829b15aa01f209ec08d012e02544b8801300221a8c28286d902ce109c0fa8bb715f62fe2027c049008e223c19986a10bb22ddc0004045811a025c04a803f12e2007c02480450022070424184d31392132434c86b10a5e256c3fc804f0fc620243fb826f0fc220fc447404f803e023404b8095007e25c4269848313921ac43fc80110382012402284c912b614bc1b88d0706da1ae436287f71a5e1f8201fc01f00920114247803f0fde013c01487db09b613242a588490ff1013e00f803f0fde1f8c00980090022013c3e6814301be04f46c5801300120044428826f06a2026c297865510ee0124023804514dd04f60fa87ef012a004c00480110f8a152c09e890902d206120a1c7e300120044009804f0f9a007c0fa803f0fde02540468049008a050c3e2854b027a132448484d902d2061c0648bd082871f8c009804f003e00fc3f781431d92155404b8095011a1fa41f881570fc206c4224833b0fee2a2c5fe801f0fde0124022852f099213643f385550fd20fc437e8b9f0f7a1f043e3876f0376077c19a8137057201446fd41bb8f7e1e6c3de801f0fde0124022852f099213643f3865517321fa4029813701620f941ca839b0f461fcc331889c82af007c2aa87e907e21fbc024804505e60d3c4c88d8d04de0d4404d8b9f022614bc5cc82b90f7e1ef43e084c90f36262c19a84d902ae1f9c19580530c0e04dc3d180b1072a0f920d8c04f003e15543f483f10de6002401f87ef012e02540468049008e01143f08ccf08921fdc0dd84c909b21f9c0d881ef0fea1acc26886a70d4617646c4833083df2e6400f85550fd2179c573865d17ca06841ab8b9f0f7a1f043d183350c3e119c34041bb809e007c2aa87e907e2002400880130f9a07d401f87ef0a5e1bec0d887e7070613640248043008a15ac200865d07261fd424e8475136d06c6027801f0aaa1fa41f886fb0caa00fc3f78049008e19743fa8ac30fe618a46c0404f803e00fc3f78143009e0024667848f002205ac087830a8287010c02284db12c1013e01f87ef003e012402289b10fee13a4137852f009e136c264404f803e00fc4d887f709d21c743f78555008e010c009800900223b2402784d90fce16dc0748501069e0bcc3f483511322026c13789a104ca044c5cf86070f7e1ef448687a30a462c6a027c049008a06c426483e10ff100fe0098009002200fc3eb8005009e1fdc00980110012007c13487c4809f004c0088009007e1f5c01487db003e010c022804f0f9a25b40f78140819310fc238404f803e013c3f38009136214946678aa307360852027c0290fd2004c0048011009e2f0c3e6404f8fb6010c009804512da013a01fc4770962123c00f8013001200440a187cd03ea00fc764811b15e212f429781bb01921fdc10187c50e3615d42bb84eb07f60f5410782008407007c00480110026050c3e6803f1d92046c06487f715e211dc3f4853d1322333c101849f042b28ec3f94203803e0024008801302861f3401f8ec9023603243fb86b903762f94578853d08ee12f4100821504050326009800900221c740648d86841f2bc4279852f0fce046c23b80130012004429082030f8a1c6c2ba857708b60fdc10786810caa32cc388800106763b0a107c0130012004430d86310c521f0c5c087f28407046c04b8049008e1fa437986b90406243c10787f50792174c3cc86710bf61e8a10acaf109e614bc004801100261f340fa87e708ee046c25e8c130e3a1c6c3fb87f90a421ae4101890f041e17d43fa420f92560c4c2de869684071fa432c865d0d09080600f8013001200440a187cd007e3b24578852f03ea1f9c2588ed303160804609871d0e361fdc54c87f88403002451983930fce007c04680490086100c236899f00f906ee00980090022050c3e6803f1d9206ec06f896b116506ee23b811b097a007c1b88555036a12745d1813102660f64054802503be1dac3cb85e9074d050e0a187db003e07ec02180450282037c04b809512661fdc274871d0de6242c1b783828287007c00980090022046c1f987f70e3a13a4064c90b00432644428401f8376004c008800900421f7400d80c9003e1a7c3558ccf14fe1fdc10081430fdd0806009801100121f74024804509a214bc13784e882873054274401f80260024008801b003e00843ee80c90a32050c185830901be28fc3f784dd0fce288c43041bb8026004400480210fba006c064851902d6007c04a808d008601143eb81d9040625242978b2d0092011423a847708861fba096c1b701e325f4566827e8193002400880130f9a007c07f80c90026) (ReplayFast.packedGroup 6 0x1a1400d884517d219aa357c655012d1a1600a8de5132919be2f486e10d16166c2ce86e71ba2222401785251cc916662cc801b020a230407f882b0a4a2a6c4224599908a006c33788d30c6e1662337c845003608e4335c30d0ccf0bec505885c8ca717dc509459980361b8400d86bf1b162172156c35115cd0a3e0ab82ac80db1ae41798351181e26444f382f900da180203ecacf00f90a062c78390842f0ebc617894f0959048e01f86ac80670804091401b8036260c4c38de30eb5006e0198873101e00a44608599108a08c410b810b1b2e305c140801a842f00cc439880f1056085c5158a36842f00cc439821711a6235c2cc88450462203c01488c111561b4453d8ea7040e089456d833b0ca6107430d828e8b3300cc439880f0cd60a0c0198873101e00a446088d7021623ac42e8eb11b7e08dc6f2859902ba363a10bc03310e6203c01488c111ae08e410b84150cce2114335810b125a2a046de82ff0772006a335cb57143d199e32386f117361b2c391466385ae0d0c1bc4217847200cc439880f11ae22ac46582170bb6061c2fb889909da0f145e3866315960e4c1f383e300a2117c08d8cd1097a091461c46638052230446b8db50ca619142d289f71525194e37788d6842f203c01488c1042e235c2d589a3138216a41da84ed108a18fc54982db0876042c5ab837a842f1a6c35086a70d52163c2de85d1095a0ebc27640cf89aa083a019c9830ca6378c4c186271182194c5f4816b101e00cc4698a3b0d3e1aac17f810f1a9e061c2fb889909de007c21f8aa7119500ce4c1865317d205ac31380330c3618b442282e9065a36a417f810e8067235c4c1880f0bd2189c460865317d205ac06f8371115633e41d083a30cc625cc184885d0d4a0bfc280810f006600d40678bff0b3a085c10f884512fa0ba41538643142a0a7a10bc8c1101e033c46b88ab120e1dd410b8d628cc733e41d183a1115608746f28b750b3a030c348858316c2241a329c30b06220bfc6f246279296006c6f28e108c2f2e34304cd8d132209240898ba0867f0cfc0de83768bff090c04b45f98236264213cc05314e5086e1808279043517d617787128be70054139800d1c450d4e24181b10d59002600483528b3300242cc45f180122672213c009084d17660048a008baf002462a4401801210022eac0091b61174e0048ec481f3002407c43f780120fda2e8c0091d39173e0048e3a8b9b00245ad45cb801229c22e4c00910cd0846004821083cf00240f345bd801234020bdc00902f516ee00488bc8b6f002469f45b18012348a2d3c0091159167e0048bac8b270024440459180122bf22c5c00911511566004887c871700241c5439180120e42210c0090841141600489a888470024211438f80120e3a20bc009082d13ae0048b0089d30024452449f8012224a239c00910d911c600487a088a70024304435f80120d7a04fc009013d024e00480928893080c04a44438a762e542b1430589aa131a0ecc00906e2096c3ec86f303b2105c2108423089220ba12dc25b08861fb212dc25b005204ac2298bb70f9a0724582837700360cf41824453801200a443387dc8887096c00480290fba1f14095838f0722110c43383211c06037c1828bb70d62006c3e68bc90fa9096e00480290fba219c5db825b0f990c1600487d900521f7418280df0f8a105c68984530f9a072468086b119461f52229c7d90052042c3ee43058f8a0c143ec87d700521f74085838d0d3e1f6401487dd116a1f5406f87cd0392328a182cccf00121a941c8838b060a20243f686bf0dc2280c30d85ad0f9111262708d308887002442886cb02761f5c01487dd10ce2edc6aa87cc83ff117c0ff443f92061332164c5b1059100065758000884f313c000426784ce0002200caf500010fee2d88b5887f32e1400043f79d7e00021facdff00010f966a6800087c33a5400043d9937a00021e9c5b107e90f4663980008423084400043cd957a00021d3cab100010db6533800086b70f4c000432b88a60002183ca0500010b4e4af8000844b089400042ad88e6000214dc5d700010a4e579800084ff2d2c0004269955e000212fc5a7000109465898000849f2d04000424d93fa000210aca0d0001083e4db80008417093c0004203849a0002100c3cd000107be335800083bf164c00041c18b9a00020ddc6af000106c63598000830f17cc00041578bea00020a1c5f1000104f62d887e4825b16c433740f18b62094204bc5d9000102562e98000811b1744000404f8baa0002024c5cf0001011e2e48000808b172c00040438b22000201fc58b000100862d885f8803f16c41e840138b621ad2008c2fb12d100260468097012a00fc4b8801f00121f6c27088b08013007c0468097012a00fc01080450fde046c53b87e10012333c02187f70aaa004c00880470f9a07241bd8131026a0ddc48c82af01be02ac1a38eb904161f7a023c7f7011a025c04a897100262edc4968eb90fbe069c11c87f9136a1fca021c371012e0254009800900221b44485871706da204c56683310f9a09fc0e489991d71008602287ef011a025c04a803f12e2007c0218013001200443f181571d92046c02387f70e3a2024485802112cd011e3f18047008a1fbc0098043003e023404b8095007e25c40ab8ec9023615540a1813d0d1e1ae427d8a57063a))))) (q (q (q (ReplayFast.packedGroup 6 0x171e02e87288ae3017439a44c980ba1e8a227c05d0f55113602e8752866b017419a441580ba1d2a045c05d0115103e02e8748881b01743d2440980ba1cda135c05d04d50fee02e8cd887db0174530432b80ba24ba128c71d0de1085659480170032003c0ec421181fe08440cc80f7020e26fc3eb421181fe066407f8029020e03dc4df87d883331ff40148836827308e44ba40898cbe0b5434340878a8a020e02e87bf0f7a1e6c3d183c7178d0176399844d089e0fec4518c1b00ba1054041878b1121020e207840d0812022404380830e262f640cc886b042a0fec4518029100e019409c84d9042208e42fb895d04c20afc078858f0b560fb42b8419989b2084402e819904a211cc3134251842213643ac88bb0d621c3c36986d50f1a11b42b8419988de07f400d413989b204e402e819911761ac4263848b0b6d04e626c8d530992084409c8574842b085435a413982720c3210ac2150ede224210ac143081e10342048089010e020c2e38edb0362080410a82030e6613643ac88bb04a2152c263848909160e3c195878c8b8f0fec52688a288a308e44dc421180ba1ccc108871b0c4d0846435805d0f162244390840f010602240438409081a0fec4518a4d1db600a4403871317b2114422682110bc6171c121895c8f170fec451840f081a1024044808701061e745ec876f847217bc3da473380ba22dc1fd873311450fee1fd86b58e2622ba1fdc6b507f5112e2de830c87f7017445b83fb089e1134225855f0a3e208c08584ad08ea120c25c88a68d6b11342258393075e22441f183af0d691c4e02e88b708a2112c314878a8c4f066445d43fb8e26017445b83fb0ede22ba1fdc3fb0e261f6c448824d0fbe189c45347df80ba105645b854b08291f6e11c87b588a211342258c0307c6297434047b1890639321fdc05d116e0fec3d888a70e26114422586810c3618c441e86270eb51ec6457805d116e18a45ee87138e2617a445747138bc6093435ac5ef1121093611c824c87f7017445b83fb0d62105638988ba87f7134c207840d08120224043808312721ad41fd801f0f6210545ec47b180ba22dc3b7c451089620921fdc6b509a6120c1008891094e0e4c1fd475980ba0662182c20106091ad62f185ef0402224205fc575017e15c21fdc44d08960f8a02ec05d0eb21ad43b788bb0d961ac438b854b0e1e1c2c16783fb0dd51e4638e89c48eb31d643da88068eb3260c4c382c50f211ad602e88a70d6a189e227844d0c4d1ad62f1805d8d6a22ec365805d112229e43ac479d889a112c71746b58f3a1ad4184479d88a20bec04d88548d6b017444886b50bda11442258231107a1e3e31686808d6b103c20684090112021c0418bd90472113c22886fb0d8a25cc42a405d8d6a055c02e46b58f1e21ac0dd86b51175017602e87db114e1f843c7886b0f62228c3ce87de8fc31f6c453805d0f62228c3c7886b089e113408680fb020a076440382fd03be30042aa8def0d591f6e3c7886b00ba1ec4451879d0906274c35984a88f631e3c002886a80bb1e3c43587b1114600a4403805d09ba3b5a12fc1df04061daa02ec78f10d61ec44518029100e22ec207840d08120224043808304be1f6c17f82fd0f2201745268edb0402131c12884050a9e0eb43c647db91761ec4451825f0d961ab401f88af0f1e1f6c435425f8f1e21ac207840d0812022404380830d56293476d8201091209443c6825f115e1f6e2f4845118d60cb441e47b191761e3c435879d0fb6041421d87b10fc2229a3d8c201090609443d847e18f1e21ac3ce81050fbf113c2268e5109711f6e45d88070f6a1c5c3d047b58f1e300443547b18bb212aa3cec4e309be3004403478f8f3a1e3c37647a18aaa1bb23cec371174e1dbe3b7861b0f1e1bba3b7c40f081a102404480870106113c22886fb17ba1b142f488551cfa2f62249cbdd09250df60e5837c8cdf18a433743df86a235da157c2af07bd0ad636282b483371b140cd472589be294a019c4dd006517d60fb85f48aab137c3b744e78aaa139a277c55509dd08162aa820489db155427647238aaa1c8a2bcc5550e49154e2aa85528aa315542a8401b8af2006a2b9c573003515de2bb801a8aeb15d400d45718ae2006a2bdc57b003507e60fc801a83fb07f400d41e583ca006a0f4c1e9003507ae0f5801a8a8f151c00d41fb83f6006a269c4d3003515be2b7801a89b7136c00d44d989b2006a272c4e5003515b62b6801a88df11bc00d456b8ad6006a2a6c54d003515262a4801a8a97152c00d446d88da006a0f9c1f3003515a62b4801a89c3138400d47178e2e006a38dc71b003507d60fa801a8e3b1c7400d44df89be006a3c7c44f08a21adc36586fb1175097e322825e8f1b006400b800f0f211e2e2f486808edf1a8c36686cf14a51dae0d88201009d1d6e11a80008eb317bc5ee47338a2e2f7a389c44f08a23512313c4b90d22189a35ac3471c7d189e22684510b810fe61a883f886ab0d441aa4599821a3a02171c2eb05c6027a00dc01b1a6e20ac2cc885d0d7e280c46989b11182340c313459998921662359c1b10402324a159c2b308a60612335c42b074a1ec423545998b32087400d88450c6208e446986678bd228222ccc66b003621143188599101e199c460868581d2149467e46678cce1a14753830c8ccf006c33388448cd7) (q (ReplayFast.packedGroup 6 0xd5c1ac83470a6e0024613868d0d861b0425c812110c217bc1e487990992027421a8d3a82432cf43c583dd0edd002629b8003086e1c041ab8359068e17bc0048b3d014f2a343e540098a6e000c1a886730cf6029c00482970241002629b80030cf215940e780a7014219cc33d85e906760a44004423b8476194a148c2630da20bec19840098da2000c1a8833b0de60a447488b230e460bec36883311af200241388e9290c321842b1431784860c5c63680948b5300fc2d444658a6e119459e8b3b151a319c3e5c659188e2cac3b7c09d0abe14743b744658a6e11943b78c888a5b14dc001835706b21a343c58b3b086a38e223ec55f0aca073c29644378a6e046c25f83c300060c5418e82430e0212ec3468c270caa02542ed835706b222e4045877d167a11f41a382491ada082471c8c47086a10dc39082950ea50c5634a8315097517162e2831c8e7b14dc34885b9097117162e28df88b731a2c2dc8c268e03000c29b8dc10bc60c5c6fa463d98b61fec74b87fe8b930194271814a851b38a4052c97310c501fe40888c301fe252c6de8311046e1722001cec10a6e23d44e787011336047c34686c30d82195418c84b904860ae41e185bf012a2cac2ed855f00fe103c0458b3b0f161cf43be843107d60154001824880ff14dc4e786c30e021b0447a811f13360c6415c868d097216fc595855f0aca090c32a83c3012a176c08e8ab900fe217466f81cf014a0fac21885710b8e103434487b90f9614b41cd839d0c7a2434104820d0519029e05280a70ac92186058855e80ff01fc29b89cf10ba1a3436186c109722cac1e4855f0f32132421a868890bb14dc6f3485581f6043420b40a9826202a409948498d722a2c37e831b0cb2067c2b88b1e908b0bcc1a7835104de026c52b85410cb220fe2b887c0907b00fc046483987da331c20a48138d560bfc21f48098bee268a3e2c00b002a03ec2e887a9895a137c1de47838f0623244a589831a7238443e247839982205c3c188df047235844b9883310ca1ea4074802910f626c4472871d0fd32f241be47a99ac220cc46f87a90fd223923d4c78111bd1e0e3d4878311c91ea66c387a9073622841d083931982205c014887b0f06239438e8d610bd220cc0748bc90a32072c381818f16e6234409b856308b6021c100804b02ae100a3c1ccc1102e358441980e90a4a26c467e88650c6e1e0a3d4ccc1102e00a46b0883301d2128429285190f510a8e2f482a28f5323941298d628e7317b41cd859b1afe168460286910b0600ac07284990e721444291844e892b1264250847908f603b424a821f0f451b9631486e5154117062f383c50b8109b6136837482a7054c3d48781118d1ea60a98809108208e44b98b0a8f0328f437647378472204c184448186be0cc2197c0a10f39054e4618809108218b40a98859090223244f3890b118d0a6617d83810706024c40181a50db20cbc4b989830531120617d85e91012210431684810e6e21bc0088361050e0e040d780928e6f1b5c17d880910820b6c3b08d9b0d06209c14383330caa35e40d78e610aa1120636b85e910122104316848110de34a434486831b3619542f48809108218b4388870d00d214bc0dd88bf1b9615fc4f687d10cae202c2cd821f023610ac39b84ba89030d84412415389021e044128153056b0d94239809303fa0e220a9c82505e60cec46486c51b96202c52b834f056a2d3c37f82f30d8a0f7c193877d09fa1ea42a0415182a2054c3d1482587020e0c0f580928f0321bc6e5880b101221045a389c50f0112066e588c310122104405845510de282c4638825101221042f48b8d171e1b1431682f306a209bc60a899115ce0c6429981130e420b7419a808b09021df44458248904b04fc46448099012186c41286f1118d209611888251012186c4bc8e27104e1ed443782e9104e1ed443782a1054e04f441c80b512f920e641c882f8b5a1aa451d482598922164057886f1012186c412482b83d607f42c58473070120961188a8305d2208c1c44809989221644048905118d208e15382a1016e0ace0d482b290131bc440488c70c96190c634887e90271aa417f82fd0ca61f72407cdd710b12026624890510b1201e0f581fd013d1fe64b3897a8fef1c5c37642c78c6e27b2159c2c7013d01a6358854b0e1d003600682fb176e0acc0348e130fb91fd635c8ae685671b6c0b082b28fe7140c2a947ef890a23ba3f4c52513622a6c4328e0b10991f9e6c78afb03111f9617d86d101ba371c4b943058362120c18247e3874a1e5e3cb840c8fc330cc02b442787ee109a136c37b032618c4341826d05761e923efc3c508c6327425e84bf00a211fc29c8713921a1022337c655009102a6054871280bb0174337406d80ba01b23edc05d16b9119602e84648f6b01745e1476380ba1d8a1bec05d06f902be02e80ae84db0174136452b80ba14aa3d5c05d16fd1e9602e8c4286e701741b947a380ba241a3cec05d1d8d1e3602e8caa8e77017439d43f180ba0fc23b4c05d0ed11e2e02e8c7a8f0f01745ff476f80ba2afa3acc05d17a91d4e02e87868e9f01746a3474b80ba347a3a4c05d18f9180602e86008e6f017461c473580ba1d3a399c05d18491ca602e8c5c8e4301745a1471380ba2e4a35ac05d178114a602e85288cbf01745c3462780ba254a209c05d0825) (ReplayFast.packedGroup 6 0x213424283b9072601f43fe80cd034e212c51e86ad0b461bba0d3c07d0ffa0e4c1dc8485015e213406686b9034e20d464586ad007e163c2c98b791605069e03e87fd0d720f541798351132209bc52b81110a5e210c268801f01eb00fc0c383f8819b0bc43528591019a20d206ac2fd1ce903361a88a5710861b1418d8d8d0dfa1bfc088828d057214bc28384d1029a0f0c5fa89b307ce083402883ec815f12141dc839300fa1ff436a80af01be129406680f50d5a035417e87c281eb121403e87fd07aa00fc2c7801f0f86324c24688430a5e046c66b40cd83761ac42f3884302360f146688245048e06d425e8133136611fc0288712815f0ee403e87fd087602bc06681bb0ee61c6c41b8717034e212a066c07d0ffa10ec26988430daa12142a4850701ea164c41a82f3019903d603e87fd0b1e276c1788559106a033652b8a77067620dc38d870e815f1b541c9807d07aa13b435880cd078617bc6b5407d93a6210c2f786051096041429580f509c2000c231884d0cde0e4c1da83b909460f8c1e2803f0376276c2ac8835015e29fc41b88190fce07b40c581ab00f919be337852a81eb14ac0828c5301ea12a43b1c5f1061d14ae302884b020a211c29584e1095e0e4c339452b93a6210c2f786051096041429586290bde1b962318681153a0ac43b1411f823e3692295c57f14aa0f145508245178e0e4c1cf84af0a56138425e8a8d023a1d3a337c605109617bc652810513a6210c25784ad09c21a9c23a848708c608bc2d6861b0dce2a74340851b05621d8c6ec8c9d19c22b22302c605108e19bc08289ff095a17f43538487045e16b2337c605108e28f42f783d513a60f3c4218393076a38dc377866f0006118c42683e3078a06ec2d2466f89c2041421d45a58c3616942d1866f0d011816372884d0d9617bc4e9884302561bb437787170e32186c231883711ee27ac54e868105ae102420a808b0e821f4c082886707260e7c2568c3500aa11d464e86690c0a247a433c59b180a15fc33446e593a6210c004814789c204140a341398b2e0bec09c830c8a1717b437286291542118c2858c050afe0f8c206879b0795217659088428ee7134c270884316421ff2333c6bb0d7a1032267c66701be133c40c831113962dea267c66701be362c29284cf1bba199a39ec6830e7a1a02333caf710ba199c7578819062203dc08387c3040e340c42389290e861b842f482a3081a283c1d187730445199e10e866702712196482883490bb18a409c8973106a26c440c8c170622260c08387c2907b04e4000477f8df61bf41ac85408edf103c677408f811e019a39ec0b30ea50f5e2bf865d1936166c1eb86808e03134c63f46f792e620d2148c4df0ba20a44257467b925a2062117c22f1839097e0ab825e8cf3163c40446738c52281c550465380863142301c4870b6d17f631f8e8282330f1474d84bd1bb2132408c8cd48b8b17dc13045b989a6109a013c50d004e158a2dac77f089d16ce1de84410ddd14de5d18b990a5b132466a43298d261a2c193432386461a3c19444b5846226e2232c1fb00fd10be03284e50291085e2fb821683f310cc21783e283d307e40f4809e8793121c1c742538052123c7678252835311bc04f401b88de006a05fc6b10a9615d405f870b035219b404f4291890e0ec41c7428d8486176c32a85b5036220f20ffc0a70ff6046c4c8881b05f60a34148881903fe26d44184291814e1fec08d89911892206a146ca3b105907fe05387fb0236264440d80030da207fc40e871d0dd907fe05387fb02360d1c665890f063e23d41e185bf057214fc29e83f50bb6107420a8c47167a07fc74640a7930e260c3e68d9d1b6d01fe2728aac80ef11fc08e84ba800714dc03f8af100060d4405380090676320c4e882910222218c418881500ee38a46d9407f814e01fc004800306a20a3423283c902360a4461e446588ca206c21b882688cb386c42c8853148e138c3558d91199d0f2640587ff1b721fea18acbcd10150a4629b8d4500060c5435c807f0522218428d850b08ca12d434b85b90c060f2425cc79b0819119618e85bf07921e6426485fd0dc10a3643188311b72231a053c00900060d4414680a70a3e218c46382fb0616037c0828bc91029029e146800900060d4429b85630396029c6a28863102a231c21bc2fb1491029e00183590a6e0d5c4308563039601fc1a380a7052314dc18a835706b22cf439e85b30b7e1712146c53700060c541ab835908ee14646418291093221842af85b908561e2c34b407f80fe14dc14685191bd10a3600486f3051a1c7c0a9428d80fe0024001835112963434146407f80fe34242f78463184e1a1c340885d0a5901fe37980090e3e000c37b8e390cb214dc64481b900060d441a3833b00fe0e0c427407f80060d1c19d807f0532207203fc537191217bc0048003068e0cec03f829910f101fe001835706b2145c285851b02a62e2c758885d03aa1c8411c862900fd10d601f818713f6112421043dd821a2f3a148c86108ee12645638b3a8013002421b870100060d5c1ac8351068e0cec29b86f308ca217423485650d12073c30d83dd052236fc3ff43dd8e461bc2148c61b1b7e186c40d896f106a18b442f8a3d0ddd002621b800306a2002410e809c82430354657409d862225cc1848e9f0ffd002621b87010006))) (q (q (ReplayFast.packedGroup 6 0x29fc10b4079801620dc19d8361094900de0058837035a212c03c833b06c211cc41a82f30d7e024401b84d509c607144214037801620dc53e881903e200da048c00b106e01e41b184df035101e60d6884b00f21a8c36a86d30bb2024426f84a681231adc53e821680f301e435884d51cc2081438786130a9e176463f4079801620dc109822f012201e20f5c3b1021a12aa048c4df035230a4336869b0d3a186413d85d080f3137c005883700f215242ba871103d611c41c0407989be002c41b8b270bb211b40d484af088e0244085810d00f108be0d6884b001620dc10b8a7f106a0bec00882870a0606bc2a84217891e060c40c4213835a212c32682170ca208bc20c861b04261c3c34e86e715f2147c1e7422f875e137c25386ab0ba5085e0d6864d0c36212c212860b0e1a1c4434f821309be174a109c00b106e15440d7801110c9081635884830d5a03541d8810d1899071652b87fc8353201c2ba857b0a9a06a20d6c00b076906ae38e87a0804f18a42f48cb08017009c42584cf1082002c40c80270f6a212a005c00b1b7220d20d1c48309a612a20ccc4df0fdd065e2f1895482cb0d0c7074145838a0d141bc412f82ae0a4a08bc4770bd227ac1d083a3022e198c1a182d70d061a2415c855b06320bd4555411795922cea013c027001620d41b88b9d033103e65e387a281df23e4123834311fd037660483450635033608b81970a76068a013c841001620d436880270dde2da42fe8645019a05941ee883b045e19e43e14027908203e406e864f0882002c41a82fb004e206433d810b0c0612b2013c00b106a0bec42080f901ba033441d864f088210a430d88470bd21b440a28663173a1ff4013841d01de16742cd821d005e1f8418780df10aa04bc0d2c20707d903be2be86930afe295c1a98842804f211c331884101f20374327842901de033430d85e9068e0d14426871713d610543a2879502d230140138bda82d30e940168025026d05160e881c909be25943fe40dd81f203bc005883506e21834212841b05f62b6406e81ad028a251438287230f8a059c5bd8eb0828b121c2db892d02cd03e60058dbf106903be005890b1069002e005884b015f1afc19e82f30dc218bc1b9401580ca1712005c0f912262064077810b00162da4057883b0472085a005c0150ffa0c8400583e71085002e0858a75090620ec25680cd1c12106c212818b03120ef40d2800b02d10056085848f002903be07c891310320dc44208985033103160148e49181210243ab875d1c4a126424d802d018a03ba07cc0f90d46094c36686cf10820334392883a81f303f442686c5067a0dc4002884101f220ec57380051082137c362815707ee109c42183f907ce1a7464387fc81fb1b2c3fb40f981fa2da410240158c0a20ec2718015028a0c3a00ac84116f6005424380f883072104085831110822dec17f8a46806f042c01b892d028b29b417e82ff07621f0a01bc10b006d04064ea81ed0202084c0a2814b0356040403e84af030620ec1d883a91bd9084e271807d107500de4a58a470316084c01b87c2898306bc3f9413b90820e6c0958199069e130408d813b04de3634251809a8983264409dc84d12ce04ea25dc0cd109602bc423862901fa01f41ea84bb1aea172c37385d1095a146c27683930962142a25dc10b01f620645bd8a7f0ded03f6066884b015e211c31480fc894b3adc41a443580a2014c1f644018ef6102207ec0cd109601f43fe80af108e17b449489e70dc21a3c345868d0d7a166c1c983970e02132442187bd0236295c25d81a10a85033621a807d0ffa02bc41a8b230da21bbc1ea80cd1086046c07e884d027e1c5c41b864f09da075c2208999095d03f63fe811b00061c7441b864f068e107421488f5121e0c7c29e853f057238b2066c435106a0bec03e80af108e1b4437783d5090603f420080cd0e02110459340fd895a2be407e830e8803120c03e87fd0da21bbc30d85ed01be042c08680fb10321f0c20081cb040e15fc6af81310fa2044c3ba443580fa1ff40578847091e0f54179834f07ce210c2418435109a1b146c68991013609bc2eb811309a6128c1cf83970cb22232251c2b90bda38cc5a283eb07c6014c251420580fa1ff442383e71086120c1ea85d709a6363404d82b904de0d441a785ed106e28dc40c810b095a0e4c7048e33031606245a281a5040a0f8c05084a38b7e249221ac13f106e0cf451b881902162fac57743e7823629dc4c8884d076b04fc41b40af80fa1ff40578e7d106a0bcc1da884d06a2295c4218483095a043407d8d030f850f3e0858818876b39f441a82f3015e01f43fe83b5027e20dc19e8a57146e210c40c84831ae50ed673e8835015e212c35f83b5021612b435384870be224dc2d643b59cfa20d442586bf015e01f43fe881914fa1c0442186bf0b2e24dc53f8a77107a20dc38d8b20834f163c18086ac819b1214269854709d6250458140af80fa1ff454280af109a069c42586b9019a12141da83d50ca20f3c009865d16ee026c2978835160635c44a0881909d6134c0e589f4879f165c41e41a7819a1a6434f80af109a01f41ea81a7106a1bbc0b2861b139a0f9c0d883cf08690f9e24283d50026327c26985470fd60a364a084ea834f01f43fe82f306a2295c42186c5090a0f54193814d0fd613042eb40cd815e) (ReplayFast.packedGroup 6 0x168464784871951053600585e9185a123c1b886ef1cae186c321821509e208cc3ff86c506822e3437f86fd0cb2053426f8307100a14fc233868905be38b41cb83e3096e26420a6cc2d06e21bbc3218e57042a1b141a086ff0a5e1fac0a6832908c908ce616837100161bbc3218e57042a186c37684730466201426f8495087508ce61684850b2e0f541198c3f13ed08ce1ea84f1001617a4616848f0ad215bc183856d0fd6058c24c868b0b0208cc34186890cc2119a119cc2d090a165c168849513fe1ea470482331af6265c04f446788be119c364878d0dfd1266616800b0bd2166c1c989ff092b30b41128c8e88e730b424783710afe177c32e8c6b0016119426f830714622012238c9bf001508fe11f800a88cb1bbc72b861b0c8608542cd839313ed0fee23288150d72375454c89e7127e186c005875b0cba178c5738b770696155c1fd868688cb1bcc1b887230f010ac634482b10d0104ee09d851b153104ee1a882f30d7e241465f813a845b08b400544478032003c00b838c886f00a4408441d901a00a445f4235846a002a1fec6310d050fe62c28d4087cf146c5f143cf9d5e20fc5cf43cd85e60d444d043bd9afa218420a43b581d6038c3c343a981c614843c34279878a09e4668811b048a091c3ef43a590ce1a0a033c3fd00cd0d4e4c1835286e715fc1cd83a10eb10a6e14d88310d7e280c416429b853620b21a9c94b1b3a38443e6429b853604fc419429b86a61c740ff882906a20bcc5a7809b0caa0c64121829b104208bc4138cf306a908be241822e86ab36046d68a2c86a70d4c053c0a70ff50d4e0ff882906a21b141798ae7019a264418c826f0136044c12186550cb20a6c41084a307360e7c1cb888c864f1e6c3d540b180a60fa40588134864b134c49c43079016134c40642f590162adc3fd427d84fa159a15bc4fb09ea157a143c53318e109f6279856484f7113448d426b8a121262129c6390c4a17b41cd8494845f134c2eb42298d8a0c9c1328150842f11e42888498842728f45cd420f8d8a0d52106c2dd13d1082e1148678840b205c001880c838b182c04a41ad8cba0f1c3cf879b035a258c34180b308c211341ac8748835b18843198c3718e210320d4c6330d01035625680d5095d066e105825683072504268417d8d8a0fe2080c2790ea5035624184ec80fb1b6413e407985de0d7a039c6a10dd901be2978111060d00461058a8680170044420800b099e212a005c0111082002c41b807900e601f438c884d01aa17a403785150a1205f408080cd188e124c2ab8680819b070c1ac80cc8203075423481010ac905f6008807900e6210403785190a12145403e800b106e1c64426861b0dde36fc35b883505e60d4409dc6011321040623481d50102142428a8ce112c61a0409b86f9092e1cea037c0d50022210403c807300fa002c41b8719109a04ac599806f0202206441a82fb1b7e1f9430d814d128205742608b97027607543db413b827617a400188431b020efc250849b03c220ec1d184750d22311c16985c3048a1d62037c06900dd04ee06f8b7b061d040617983510d8a2e341a78d8d064e0c9404d826f09fa181c1068b2b0e06159c0ea826a81ab211c51e86ef002201e4039800b106e01f438c884d000621041be8819108e28f442185fd0912035441a81610fc9035617983510d8a0c9c5b5826e80fb004403e807880df14640e580e912ee0e841d1813702fa028c0378b6d0e8d01f600588370f02211c039813f0dda2c8c42686a30d321adc1a8813b00062b9c41d8843020209bc1008a5a80e7210400588370e3a01f442380d50c3601cc41d8a2d043a360406f830f02f31a943764101801620dc09f8be7164501ce00588370e3a01f442380d50c3601cc412833b020217a418d82f10e622b7a080c12b0222046c42184d9036208041078813091616dc1844073801620dc2ef857f104a0cec4f6859b043a00bc18482f106360c64089807281ab002c128883680fb002c41b871d0f0101e63fe898716f60c44184810301a901a60e5872e802301a4008883b00f2212c23185ef001620dc03e84bb16d204fc3fe86cd108e213437780030c3618344218483193e1a040d883531c060bc406a8835033604341378d8d095a0e4c251407980f21afc080883480f3004441d806908c601e43fe80bf1032042c5018847047224b46c180d48203004441d806908c601e43fe80bf1b72206205fc51f14a101e600588370202206453f8437106901a60058837002220ec25d8091109601f43fe818302f2213438d806900f2210c26980be80d3002c41b871b079a01a442e4179802220ec25d800b106e0244425807d0ffa2a644f38cdb0c5e211c0bc8e7d1069060e35b86d30db21b8c370884d106a18bc0bcc26f09e62112048c71d009b1b343764037820a1192008c011109a00dc26f84d50006210a01bc011006e21340018843090607ac4c1894b0f8500de0058837006e06ac4254037806e004442686b90dc218a42e98846802300443fe84e3149200de35581eb01a90046008809110690046026800b106e00dc38c884b0e360f546dc80111032053428f81cb00ba05e442380df0b9901360058837006e1c64425871b194a32fc24784d51086046c0c188190a3e072c491804d0ace14e452b831d056e2caa048c00b106e00dc38c884b0e36)) (q (ReplayFast.packedGroup 6 0x20ba04acd03130e35443e64067801220c403386311066025400488310a2e2b9435f8cfd1c1a206a033c0670ff620cc04a80091062145c373861b0c5220b422c8c210d52048a033c833012a00244188ed9001220c441980950256145c17482311cee265406f8a3f093633f441484750c361ac415082a7094604f43e6825704b203441e980b500ce1332004c0090f0208b440d87191a4a20ca116ce7d001320b411687191066177c38e89a504860dc400481ad07aa0e6c5a485e108c6008410e862d07d60ba4733422d905a0a6c40d86d1045a24ec4f6422d8cca206a0edc22d03b5162617f80fb094916160cf8544822b0454070813088f7205401488c6803320140148894801f006400742758b2a09d430c40e588f6039424d457b83221eea1c8cae90b5906460c8838b071a0f5406f810501fe1f743e6857b0faa13741c887c90b0a26b43f68b7b06da0c246a9852f12921f5c0d6813f0b1116162ef836c87230e2c1c882350bee16aa2bdc1050fba03fc3e685191be515be17483888ab710444c3850b0f9110de21b88c286e70e8c1b940eb874603ac4c44017821a08f467f400f802e003c2acc25b0fb1155e0828c8e8aa316f453d4437886e21d225ac23d0f91129e35380d719a60e3a108c9b104222072220c441094d002e25a800a8247048c005428385062dc2109c21300151526415800a8a7b36bc005400d801a002a29dce07001514ce3fc800a8a57208c005450b9c42002a281c599001513f62f9800a89f70a0c69442e385c6002a1d3c3a70015016602c800a844b0894005430385060c0a1d9c283076513d675c800a89d735ec00542a5854a002a267c64100150f861f0800a8983395c00544bb9cbe002a25bce0b001512b670e800a894b28e400544a39b52002a24ccd210015125656d800a88fb0a0c6e3429d853a002a239ca8300150cb6196800a88cf0a0c69544658b4e002a22ccb4d001510fe583800a8833162c00544119386002a205c97d001501c6038800a85cb0b94005427784ee002a13ac27500150f361418650877b190c005435d8506193a03ac075001509ce139800a85d30ba400543278c92002a18fc64b00150a86150800a854f0a9c005422b8456002a11ec23d00150bae175800a846308c400542ed85da002a170c6d106610a7e18784a915f208e411b87a880f3175403c829885130b3c096427f81d228fa138cc49001508a6138800a82db095c12c80650041055614f800a818f06c4019820100ca055c12f89f30a0900b623c85330d86102c37d8661172e110c1de8b7304d632f4430856308121e544c5802d02da031c4868bab02a9081636087a682930524068814a83b7221c005414392021592091c9871c4226fc1c585ac815711ac22687b2808702ac22c86ef0086204431f8ba8815711641b8813f008620440558e7d0ffd02ae0a68205102e1094362835101562b9c01f8143040209fa055c4890dde186c20c814d100a17bc2318963007e048c60882fd0fb20f7440584ef087e0f0c04d8b8d171e0f8c1f48659072a33840ed404388b204fc376881704521ffc02180aa84531c640978816812b1c6c114404387aa08cc40082890de6053410281b102ae116409787ff04662004379804305f60b82021c20103621bcc19d835d064e1a9c0218671012a090c18f8319022229644cd4327840206c402782930486195470c42e1840206c419983311282130416986a70526185413f42898bd205340048371035b15fc32e8c9b11f20a1c1e381ad0f3e1e6c3c487ab0d021a0c23482e08157053440280ab0966327a055c805029a118c2f4800906e21b74144835906ae02ac20584110a66076c6f384b30d1102ae23180ab0cb21be41e68ddb0f950a260a684630bd2002436e8d6f05121a2c36080ab0dea0f341f1859b064e0f2a1e6c39707360e7c26485710f321cfc3dc83cb08fa01541f440ab8d021a1c3d5879b0e820f2c1f183e9073e02ac02a4289829a35bc23185e900121bfc37e853b0cc20a241f183eb079624941938ce085130e6c5e5880a825f2f2c144800b06a21b140a686f3040a202c2f48ae704de2e345c786fd1ade14bc32a865916560f34232812f0d520cb2232c80b100a13bc1cd8b3f098d0f361a886c50dfa195457386f3040a1a9c23a812f100a32346734289829a2f2c40583510c5a17a423285150742118421c83cd0512168222cca3d1022116400586d10ffe1b2c40b8351164a10a40a684658c5a17a45c68b8f1ade38b416e872087f7363437e82430d5d0ad6119880083b7118c19a8b350c4e1db46448cf103b508a615a8824829b0fec4e2814d10020fec412833b13061e0440885e90dda242c37884650d4a2c943ff861b065a0c2c21482f30016323c68b880b0ff62dd42d083a30451119610e83fb146a1bb21fdc7170e3a205c0a68800865308e460542418482050c5094233985a053411987ff06820ca41fd87fb02162d4c1bb880d0372120c53a8ea903150fee11987ff068224440a6432987f60532119c233102a0534183c6f306e21c8c48542338d72369c0a6c14d102a1ae41838233068e1da437f4307869219da119c14d102a08cc1bb834b0f4908ce0a68815037a1e920a6c14d0da21ffc11988eb001508ce22c814d829a204437786471522002a0a6c14d168e1ffc31685e9185a25cc10e82271c2e) (ReplayFast.packedGroup 6 0xe9636a878286f31b4c3c143418d621e0a194c6d70f050c6626a893c860f1a443ac42e18afe1f4216bc5ef14bd09ae23c826a854b1aac3b14025804a1f8213bc69f102505561188154849f0c0427e4241807e090200ac239002908d6274852a81930f242d840b981720322002c005000108b6000886e841317dc19441d390aa2be2090c57f0c5a0b6c50f85e10b361a240de83a10155035e38b878280b31c74634402f8bd2081c112857f13da1f443ba400d893e1e0a000c001001a216419e8dcb122a202a006c00106e2054c2bc800d095a00bc3c182fb0dae000400682db0ec200247378b6900b221fa000c0d700020034017878302a61c5c46380f5096d035e017878302a61c5c06b40b388020922000c0010e6e0032000c895001a061c0178783037617bc0e988950bde00340c38209007e117c059823507c2000426788c70c3613c465287b50a521b9a059c02f0f0602cc0904209912a00bc3c181bb001a061c23185ef03a7093c16d8235074e08b400040d7918e02bc42c400d9186003406b85e90243020446340d781ae3aec00440fd881e022c3c987d302d20e9206bc00d005e1e0c50f81d101671c5c0a9400d801a202c023c00b0a16008e23887dc801b230c00688c7004600bc022c0fd0f05008e46380450bd200bc3c186cb05f6008c19d82e104ee011c00484c11cd9011e01787830d96011c19d849505f6075c0178663068a13d422680df02421f1c09b8bc90fba050c00e84630655008e01785e9008e075c1bc82d70a7a037c29d81e1026e04c4004840f089a046c47987930f8e050c231867f065605a401185a0808f12cc4f54045918e011430d802f15de1e0a022c5e9005e1e0c0a9871703ae21644f58a77067a0bcc331834f06f20c64207844d01161e4c3cf87c70efa050c33e846108c605a41e3859b1496160c124400d9186203c3da800d001100be01786dd082500be1a388e9118e011c02281d310b20c1c00480d7068e372c118853d046612b415281c9118621fc1bc85e909e202cc33e867f0dfa0814347868b06320c6c2ce859b02260824017874f0cd5035e0e9885901ae231a183c1d3001a216202ccd9b1af1011e46381d3060e2162022c37113f213ec1ef86f306e21c8c4fc83411d9e074c42c853d0a7600240e4812b16a2231c06f82d1046212ec46186d1098217a443f8dbf0c361a0432e8ca3117e06c42a384891c061234283810f128200d42688465008e011402c43df918e074c48588588683231c0e9885906e213ec25641d39d9e0d043628ae706ee074c5c687db0ef60f7a271c54b0f05031e27180c68ae30b142b88311044e261c3e44571858a03cc4c187c8805b1424016415585d205520c5c18b001106160c280088a93102c1748a1502a90fee34e86a70d8a0fea146c547051a141a23fc0fb021a1f5223dc47b10f10f9634b859d006211fc1f2452d8b0218942ce438785a20e1a282c4e11a6113ae028879c899b006443444c3883a21c223ec05b029605042618cb488cb08f42754413800a3a14463410b821600221f2c21f1219076e1d7819903b5094e129873887a7037c07f8a3f0a3200221a9c3a10f0d0c0e32a83e4857b0af404f406180c205246b242f9913e342446742e399c20caa099c32b02650a860ea8ce1026d0a6e18f8250806713740d8803283eb07d4004426d902a233c75b8862801300241a9882684b70b3412b422d87262cfc2d241ff85fa27920eec4e3193106de2ce859b0442087c3934163886214a209fc46303ae1e74644827d068a09ea091c44d0f8d03d62f1808080cf019c25e40cf8a7a0894053c10501f6043412d8c8e812b120c067408185b609b2004c0a70012020440d816310621ae45f281ff05e60d44424850f027e2b4a040c0a7001220c466d81dc801320cc0408095103a00a43fd8123103600242858231044a03d2091c081014e20c400486bf120a280c30d8122812b020404a881b02c61c6c232871b0a9104fe05388310102002409f4163814e20c435f808100122b9409fc61b0c52048e41e882c812b020400481bb014e20c417d81b70452025428b845914d620b204ac3610dae1c6c403870f02462ad2040c0a710620024505881b010200a440e809502c620cc0dd813e83bb39f44164163814e24fc418413f86c21c6c1814095814e20c4505881b05f618c428b8e4119f90206053883100121fec04a8833010204fc40e40818c620b6c17c8743194a0dd41bd8c950ae2104c0c9876d0fa6077404086691a7504fe00481bb014e20c4505881b0c620d841818c950e35025605388311416206c3188bfb0d7220745f28ae50dbe02540fd850f105a17a41aa88210cca16842ce83a30f0e030c03f800902061f340ff825f105104f606f8497062208746c9403382ae019412f80330a09048e2a6841881eb26e43e640d38206321205ac08b175d029e05a8321014e034a06bc6d1098101660b1859305c6016404f40d3816a002440e86d106420bec6c58973130609c4765812101ae034c1b0847d1066194c0ff81b110510346363891e816b206c05a881d027e20cc00481ff105206c436280f5053502d601487fb103623ac11889b90a161d7a053c0290c790026004881d0052029a033c19f0a59002605a80091062279c03340b58c36002441886310c5220b46818459183e0bfc3e6803b007a)))) (q (q (ReplayFast.packedGroup 6 0x8d401a844500f505ce1c0838305ca201a036c0d310ea209436e806c82cf252c1888309021a0bf43e4406d81a621d4092836306be01b40adc8c30253252c4c181291c221f22092c1fd18c103c607882ff05fa350c09240f186160c2407b812881a70dc4069843701e2217c4b98987025103c647580f081a703c4069815b020a034c2e584a909c2362c489885e82b728a44084129846e089c3e440d382520dc4069830a82530dc406982fd05fe049669687c88243282c42f410386760d1c126408b86520da404540f386520d9c0e040f186e203c40908437020603cc23887c8824303c423880a681e3156c408813f09e9034e07f810b086d022e0ad833280ef01dc43c80f31c52040c3f68207020a231c07f80df01a6022c4678477147e12742188511072600fc44f8a25073a237473e828110c62c5c0c383f9078a342c3d1403f919e07ec01f84e500ca10bc0888129153e06cc1e185730aea101422d841302ae19743c780f081a700fc103851912ee28fc4678b730936039406c80d3113e097c1b980f081a714643978463072a0e740df87a3176a1884340408b80ee21e40798e29020a040c3f6808b002b136c0fd8065085e097c0928015012605b4125809f08de17d41e084c50ae5022e08288c7113e136c03b887903f603cc71481030fda090406f87f111ba39f41408863041e104c271857480ef03fc08280f31c52231c08187ed01be0b6401f82db06f6073422b807711ba048431682031b02099c44f4077820a03fc0798e2905b2040c12080df00ee034c4ae40778502001416d872d10c60ca41ba833b0fda081c4638b17030e007c03b88cf0682136c04584e3098e12cc24482c902cd022e26d845f1c3d01de51f898f0a221cb41bd8375037a07340b98343066a022c20487c10f0a150c4a180771b990b6606f810501fe231c0e8851906ee289c1bd834506860b6419a8ee109361d9427f42bf81fe0c4212ec1c5049b0ca4267424185fe2cba035c45d00d50826271849e838b0cf4431413f84120dc4014822d02560bf417f8559014e1aac20f8d8305f604fc12083710af2134c1268dd70389093605788dc848308241b88029045a04ac17e82ff0ab2029c44183b707620e4c355841f1b060074352869f03b2035c2768aa908aa1bbc1de800f081e141c4a084d1078608a46b5889a84531a94377861b077a166c2d08c05001e160c11184f10ee21ddc2e384610562219c340413f82560dc4014822d05fa0bfc2ac80a711060ec4355841f045213b425881d705f6360c42f88530bda08241c9801d0d3e0bc427d866305ae118c644805307c614bc09f83c3124a13440c6812684530dc4014822d02560bf417f85590d56107c17d80a71b06217c441820907260bc4269885b14ae0d1c06b802710c5082617e8371005208b4053812b05fe15646c188830762382417d8179045208245138862841308240578371005208b409582fd05fe156417d80a71b06217c44183b110a638241148393003a198c5508b890afe160c3ba82231b2a1dc43a88248845306e40e4818a841305e417d8371005208b409582fd05fe156405388830726360c1048a0b004e217a104c8eb10c507a608483b1110507161368863067a21e20e0c229066103c646e8015802a257415f8d0301e1034e00a82bf08a213940f480d31a061fb201fc5e3049a071410188150bde227c2f488dd007e176c11c8209048216a43f68e7d05fe218c22c830d079a129c307860b0d5a0a4c0dd81c1119e0d441fa424d8bde227c2f488dd0bc625741018592838b178c2f488dd0bb617bc44f803f049a08e410485ab0b5211ec12c825d05d20fbc0e283cc8b27114412087ec8b230574199458b96be0df2008c01103cd154e4c18ea08a9f000c0d6444189a611022a5c42b0fc5133e2a5853c83b3076400240c789aa031c26741d99306252c0538d2d03b11536085830a8523137c1488c531a91152e24a80a6886b037c05381370262081c21a44ad8216362a0bec6a90d3e05f2119c233000300a4000443989c60d0425640678d1a1aec35e83c5072e019c6ec432589c60d04192436386ca0d8c04f400f801e2ca2036c8dd00da217a035c6390a3a01ac1cb843883db07b41c4454790ea0e6c33944f789ee295a0c4ce09031200f42d943398a5e0444169416782ce0ce219bc025026d09ce139824f02c20cda29dc2d11241110624184410f61133e2418095060a1acc0d9843b099d03061e589b280c7018c2378071018114ae23b8b3d097914a608380f70fad0a262568289093d13f61e18201143221c208cc3c5178e04620c0c52f09c639cc438416b81fe39da087c16b021d01ee0b5807a82cf05ac0b34009830200220c4c189001107960f2800883e707cc00441e383c60022038c071001101d603a8008821304240044107820e00220bfc17f001107c60f8800883db07b400440f781ee002207fc0ff001105860b0800882b7056c004415f82be00220aec15d001113ee379872289d31bcc38f436f8de60dba009c6f30025133e379855289771bcc33844b38e2a1e0a256c70b0f05127e387878288cb1c443c1445f8a9a1e0a209c71b0f0507be0f7878286cf0d9c3c1436986d21e0a1b2c3650f050d8e1b18782881f153c3c1436186c21e0a200c7050f050f86384878287bf1c1c3c143a78e321e0a0ddc1bb0f05) (q (ReplayFast.packedGroup 6 0xc5448287fe82e718a40b341698ef205aa0b3cc950459058e17d855082bb21e401a800d02ba06cc0068163045905966ba8d1b061d058e3d6803482bb21e4400815d045a08c40b58c310a3e2b420aec7ad10f102d60b280b482b7021c16940bd81ee02f209ec0a90b3904a616085670c46152c65640f3858228442d0859d0a3616043cb8168815315f42bf81bb0d5900662f48034801b003420980191049027e092836281030d041044019801a0d8c2098124801b01140068081013e28a404f8019001a020409f8035021618b42f48d75061e087411b85a1079232a204fc00d0102027c09f801900360724050c3770206071204fc00d010200640508a29003200d4085809f09be05dc257409f8032003401a80a1091e02a42f684ad013d02a631b86e10d7a10f466e81631bf902863da813f003502060508815006a0064247800d015217a404040a9801a028440a8035003208c43da848f062a04ea050c1470031018e0678103078a332a00dc10b09e90066022800d045a00d400c80630052006c06940638032018c116409f8732214a036c5e914121ed4033c21d057d018e01a800d00c601dc033889f143a01fa033c62d06a9018e0068035003718dc01482db0bd203c43e740198036003400c8034803700d4006822d003605ac1188063113e01944b9806680c70e6c39c82170c3a18ac2648ced08ae10540de834506ed006e00d822c803308b401480d30f6a00a406986291bae059c3ff801900da07cc175806280cf218c396853b11cd01761388862803703c40b5400d9c8e20040ad8035001a006c03380d700b9019e4e2801b001a391c400815b006a017643c86370bd201740138a0302520e4c34786bd0d76283c33387010992087c3bd88710f5e13dc0338aed055e092200dc09f01ae006a04fc9c5003700d40ad8879001a391c400810b0766068c19482fb10e213dc187833b0b223782006c22d001a035c079801a801b00d40ad8e47100208b443c86370d0a00d40ad86371c8e200411681cd10d2241442785e90dce2e44287813d02e61244006887102362bc40da8537014202a2006c2fb06520d0427184d9001a15cc0dc81e503e6114c09b809f02ba012c6f081c081e7035c01a8e47100203a40ad818f12ce073443481fd10e2046c23b8af1026214bc29b81b90bf61ba4079857683fb259c1a084e309b210e424f82cf12160dac2ba40a18cb63562006c4e306820ca422d846f0d02195400684b280e32e4431b8b331846284431186df0746087c35e87a28037271401a815b1c8e200411681cd10d221e431b801b10e218dc4828af1109e14bc17d807106ce0da404f81f308de15da00dc4e309b2006c0508905109d006e0f9801a839b07340efc04510f107361cd85ed0c6e2fcc5168d811846166c11083a883830ca41b384b30586096a050c4e306820ca421c80a1093d06fe2928a9a82b7056c0bfc87901ae207a0adc23102b600d40bf8801036718a41188905109e0ca428180cb0fae00bc24a82f702262aea0bfc03509c232640bbc393004d056e116815b006a151c02e41738bd218a415183b50b3501b617d806c82cf0e6c5f980a30a422aca0adc22d1cee053629482110116213a026c04d0a5214f209dcdd70ffd04a62938634824326bc293862681e711b41ae40f18a4a29aa069c14d102902f6083855881470e6c2f68d810b42166c602802b0b06171c3b8822281170ca4026406d80da022c04f40a1859e0da404f408f867610fa03dc60d0c160a4a026c30104e500d60698875006a237403d825101a621d401a88dd00f61c7402c808f009a2eea047c08f01e2034c43a803511ba01ec38e88251216217c09283630d8a0cec4c184290dda1a94351830b03a6037c4618ae71b1a09945c682050a0216d4124408f806a2374069887500f61c7402c849905362eea03dc0f100f604a44618571102203a451f837c80f714640ad4035806a15c4408407186521194198849f059206ea036c2fb01e500ee2f1865d07f900d601a822700da25cc42f4035806a00ec188816701be350c3f488c2807700d403880df1a8600ec5e487c906fa252c461407180da362c42f403580da217c6c580351306350a01ac0d310ea00d4209806d02b61ae429280e915a6187c317818f1d5e126c5c5844f038e1d9c09b84ff014605da036c03501a621d4036841300e2282c1188167181e230a038c0d310ea00d403686bf08260d445738321025607d46d180d310ea08c473b82e91a86041c1bf82fd0406077c165840b04b20dbc0ab808e80db00d453f80d310ea1afc36e84e9141608c473b82e900da230c572861b054e05fc038836306fd01b64a581670216104425a403581a621d401a807b0d7201b419d80bd10be0d7c05080cd1ade352c1f38c46817b01ec01a8d0d027501b6036812101a60a6443a407b80da00d4069887500f60e041c180bd1416217c17d832910060af4240407b81a621d419d836110be1afc1798a7f120a32fc18d863b0c0101b601a80d310ea01b403d836106c6217c1768a7f03e20e2203dc0d310ea0e041c182e5083216ec0f18a7f10be0bec194833280db00d4001806d10be0bec4b9823d04561f244a588c306fa2d9c185406d813608c4188816701be230c56e89810a2e10cc33a403581a621d403681730ade034c43a81f503fa0acc1188e7702aa) (ReplayFast.packedGroup 6 0x18b40568039113e00ac014803480730f5401a857f001a00e431685dd015a02d4522821d0056231c64b81dc816b1774316857f0a3227b410f8221184623e407283a101b21cac3cc84150e9a05a429a83c701f102b600d80a3874e2712030c1f700c101a65228034807318b4014cd9f057d006e0068035003600a401c80a310d202d405689671c8e2004632822d039606ec231862d0bda01a4286851d0aca083434082b10a5e1954259833b0e760e4c1cf8a8f01be03ec0868131034a1f5a05ac86908c600d431685ed0afe00844f6821d043e01ac2cd85e1041a1a0434482b1045a195c168828b016a20040e5827d0e9e189c070814f02e902d6082816d04c20c3402d8d1c814700e4014801b001a00d405180ad9ad221e2051c0a30bd218b41ea89671c8e20040e580ad045a02d443888f311e204545e481b701ce1e1a05ac4d5084d02b67238801014602a6074851903962d7c10c813110e214bc08885eb05a5010606f851902d2167402088f10f0d028e1ea8173011715fc2f4862d039627b410f859b11e6083404581b7004a038409b408b86e62d52024c73f0f7a015c2a280ad0ac101060dc81cf02e2050414b829502220aac29540398052006c527800c805718dc69e4029803600d40158967005218b42f48041045a042c3778283151e0e4c2d0821d061e059417f82fb03d200e40c4898d0315010601480411002006c0068035011606ec2f4862d041a012410e821f044202841cd87f104d6308c60280e30a2a1e8a050c62d0bd2083443484fd014201c61f680708143055c6ac8655089209a4294830e809f0cac41c40498bd218b456f8b310b3a03ac434857d0b06055c27e804f0092090c32a831d1ab20fb2045c5e90c5a20042bf859d0bc2087c110820d11f21ca4038c06d198a1cfc20a805717d901b60f081328053010401a801b001a0064014848f05b618b40a2872d163206744f5868908c201b4038880503ae198c07e4071821601c410e830f03d2333a038cadf16ea02d2036c57f05c203bc3b7859a80530b6c11680290e5a18f2020ce47003623ac62d402b806a006c006802b008201b422a881480db18b40b3810b1b16115409d4041805600d42f4800d003618b443c88010082042c1d9832905f60c3c6ba821d046e0f2409e4041806a17a4116802f8a2e01c2015c01b006a18b472382db01fe00ac6c5872d10c500ae036803480370104006801b03a202844b380350bd2198c48980a301a2123c26082310116003c2428c690dde186c4f5802b0ffe04fc18780a911e6037c21a83370b3500ae01a85e9001a27ac242823112ce033c081824d0a06032c53d82fb00560b8459b840107c2167c648802f06320bdc3ce831b023a2032045c23101ba022c3ff40dd884a140c065824f0845034611680290a3208c44a480d90ffe29ec06f8a3f1d5a126c34a80dd04f5028e48980a3018b08c449340a3845a036c118897f08e2142c4dc8190811704fc184402b801a007c0808341081e060c3f5401b808200ac014813f003608b2015c0a10082259c0068035005615fc2ee816b0116123c3778d5d05e9022e2ee80ef12ce08b411880870ffe0cf417988e70636091406285090a2a1bbc30d89ed01160b8411183070ee203442e3404d84c60c8a015c0a1001a259c01a802b091e13042f4816b00360bd417f82fd07260e2c00e8228805702840208967001a00d4116823102d6013404387ff0146201437782f3067a0c6c08888e7045a17a430d831f001e058c20e8477023a034408b8cf90b4200ac625416383761224207820109a1028e2f48a7901170e6c1358c230a2a028a043c08b017a29ea026c16b0462259c1de81ef04ea02f41884041806a00340b9804d0afe0284020822d0bd2259c377861b1a0a166c278839313fe037c15088f903c21d4c0cb404d801a05cc020822d014200d4043804d10e206ec2f489671792037c1188163061e213c35482f1069e3adc576834d048606cc1ad404d806a00340b9808710e204ac0508041045a259c26086ef1a0a12140808157103e17a4026884f05e60d3c75b8aed06760d340da852f07be0c5a080c4ed188101364b3804c810f00340b98041045a00d405085e90202072c24181bb0256259c1188163109e021c43484d503d61acc0b240878906322429786ef0c36341404387ea82c708c411281628203120c0dd89670dde186c682840f0fd60c140b08869109e021e231812b128213441e1834f0d120ac40804041806a17a400680a102e601040e5851918ca03a45e48b55031e396c10c8ead10d204c44388475010e14bc27e811106821342020c5e912ce013442782f3069e0104578811b14ae2bb42978a9f06760d340da85bf02ed06d64b381bb096606ce32a817794f21cf2020c5e912ce0134427834f025605dc2bf88f9036601042388528808321a42f48231061e059400e807500be01041c983ad045106ce1cd85e104d60b5c30e862b00a6189a0bbc871046205dc434825f0a520c420bbc5e90736118c13582d707c6014c1e589250f361eac15841739c8e20020b4cc090a7227420aec3a118450286006815d02d200a4116817303ae02820b9c15d001a05a4014822d027e2c1400d4169801a05a440a815d04620afc489805c82d3003401a816902e6123c11881768347123c18a80af815e1ffa0bbc6290ef2))) (q (q (ReplayFast.packedGroup 6 0x90c65040a199960f0c1fa408d8faa216c06182ff06160c2406f80f7043a33e4280859d01d60d4a02bc71d024a260c0fd8987058a215c21787ba8053001c0ec887910d2008c00c80350c5a00a40698057045a137c2aa807910e217e405a884f02ae0fdc6df829105062d8c08680c90406086c603872509761a7404640798e023aac2dc4057806a001c00c80290046034c0ec88690c5a013c0ab84fd00ae21c4578811b07ea01a629f86f9153e0d5c34182dd1679015e0ab8035003218b426c825f036209dc019821d061e037c6498cf909160e3c1c9805f080900ce0038019006a18b42d0859d141e0e4c2be80ce8053001c013c1d91c8d008e00381d9003200d431680030142008c44f84e9119e009c40a81ad019a06c4100820d00ae01040e5886319ea23cc14c8c4709260cec6ac82051669009e0038003119e13a40148079015a218a011c0330142001c00189830046009c05d88be804f001c00c803500d2087410f822106220c2406f869f0086009c042c6611ab101a601a862d13da260c0038019006a18b40d88043019a1674106857d0b06173c0348853018e2162034cd8d171a02ca011c0070006076400c8035010a06b4011821d112e25cc184815702fa216a011c0350c5a0064003820d004600cc050800303b202140d6802d043a087c11081b10622010c06f80cd0996009a019c9870256001c0018983058a1eec3ea803300d20874056809c8143001c00181d9003200d443488711c8e0ad40d680c7045a0214054821d043e088405040938e3a0f540038019006a18b41cd8cf90e72166c06f81f50d16062c0c280b90aee14bc0d786ff01260e12068cb351c5632dc2b24055800e006423180350c5a1a0432c820d1b4200b4011839b1b02087c110840d0f460fac3a080e300a902d60038035003218b432e857f13da1a0c05a8680819f055c26c820104be0a3c202848b00be0e3a027c007006a0064316865d0afe27b417088f90d061a042cd821f05ba10ac2358729009e1ebc1ac8e8c80530db426e8033007a00a2042c0350c5a0064003802d041a008c5078b750cbe2e2c042874a8177252c23f8e42816f260c4a58e150f7501264c18048815b001c1a880ac816b166c11082dd0cd5025600386ed059e1b3425d407b82ae1c74003807b012a1a8c37540ad969e001a04ac15709b20804359876b06220954203407b852601ec3b582cd097501264eb8048811700d4003848f000a178443440718aa6362a036c5d7109d01ae4c18bcb058a252c2ab83c907160c4400184ab09ae3722025c201008101266968241061501061a8826f13220fec19c40238a2a18e40ae400d800e26d401a400b89921ad2003c00b001a00d43bc800d0016001c01a8629192a00e473b80f7020e008a01cc10b1ced00ae28584711c89002e00380ad001a00d473b80df0aa6231c005881500560064632889f0a32072c0988b5f043204440cf88cf0a5e2d541df8b7308ea056a018c23105d211cc1c4836106c608d405b80bb02aa18442a4402b815a001c00dce7708e2275a005c00d000e02b400d8e770aa6231c06f823105d200d40b5850b001614643f682071446006444f802b12ee0e8c1d08307093500be021869f065900ae0ab8ce4804f009c0ea83ed00d9009e098811307da2434150846904fa1eaa010c33b065e0d8a008c2e903d9001e01a80ad0032009c010800d002200ac3168815039623cc106802f113e118c644827d05621a04003897310c60bcc1a783350812189c3e085810d8e0f942a2402f8c5a08340e588f307aa00c4463802f0222046c04a88ce8063072c28c80e904fe03940188b7303c204dc10f822100710046013801b004200d4056800d003235a4008402980ca055c014814a802318b40dd80411b960414008889f08c60ac434086890caa0b44003830d13721a94120805b0336079c442847d06ca12ca003c21d1c521684296859d01860e7c003401182ae17240f382e700210106316851904a6308c072889f07260e8c1d0836d119e0f4c51f889f00ca36ac0204027804200d405681bb001a0064316804900ae009c0254057902a015c463810b1c9d015e316805706aa227a02bc15707aa18b4018820d043a087c110831100e2275c1818d58809300d43168019057e087450482bf015a30ea017c131026a039c0708057036e1cfc2c1872a804f1b94017863705820124110802719f632ec3f14049805e18dc10682c1141e14b4079804907ce13240e182b108290126508855d01e500c6316820d15be28b42d0859d01d6160c0188d5905720aec47f403187da013c036831b0326125c0d08562800f160c003402999d6024c0084021806a02b4014800d004200ac31685df102a072c04589ed08c600c410e821f00d625cc644827d041a1a0434482b110c6195c14281510c4e06841914021801a00d401480ad0c5a177c02482c70732087410f8221041a0034010804b992a202c085894b1cb1012631689ed043a2ee2012c02505de024c1b181e3070500961c0838903e20d8a010c0350bbe15fc2cd800d00360dc447c87290f5a01240c681c317da024c012804b07aa0f6c010891d1671012639a8e8d0829009609481350a36009201cc72b009100a601a85df015a0034316802908c627b410e85e10d120b440b6824314aa0afc01588c713a6233a014c00d006a) (ReplayFast.packedGroup 6 0x10442528d830fd9005e58281cb0a3e1cbc4344015800a042c25281390b122ecc6c188508023001460f84b71a0629fc62f400d800a042c4b540078b2e001600281d9000d001600a8011000a003402340158022003406240118022005400b80051016072c003803511e6003473b832d04e2037c17882ff10b204c408786c506a209bc089801d040a2232008cbcb0046005400380cd002200a400a8017039600340038e7713060cb413880df05e2317c09b835100a613aa008c007002a000c00b81cb19ea0064479802b08c60042015c00d002a001c73b8983016e031c23f4029806a177c003854f002900460088681188e19640144011802a001c00180350c36187437780110d6e014c5c5402999c20042011c029004600340194029800a008c4634011802a118c01a83e905ae0f2c1cb84b8800b00440038015002e14640e580e901b2298c4798443002a001c01a85e9005a311c37e848f000a00345c583570ea62dba00bc007001a005c73b8983065a041c07b809b1b1a1aa434f838d0caa19742ff4017801a09c45df4011802e001c0068011102a00bc15a4011800e00d400a85e90022146406c848f000a00340168029171a2e3c3a9841516de1c8431584c880530034013c50b199e3462008c007002a000c00880350c7a1b141a88ae70052009c0974029801a05aa013c1b11019004600b8007091e001400a800d10f213a40088814802f001c35c8015198600d200ac007002e001400a8027001a006e1188d32802b001c00a800d00aa009c006801a804f001c0148017004e00544634027804e005c014871d02a500a601b8027001a01540068231004e00d401580d301d2014451080570bd212841d1802900950146013800d00aa00ac06980350bd2017c0748027001a08c40148cf90746012e00682e907aa001c00b8005031e0144025837f02ae345412c835f048636344314029801a08c401382e91cee186c251802880bf009c0068057006a0e6c29185110056034c07480070bd21ce45128ce70c3a1eac346879b09921ef40c7877f17161974060405780aa227a028c1b9100e04dc15482e28057009c01a80f1001a00ac0fd8050804f001c00b80051c8e009a01bc007181a00d2013c017045a001c15a80e9000a003401a802710f217a440f818f006e15b42b48057109e1b446df853d0c363414246873919f2012c08788690726055c27e805f0805015e00b822d01d2001c01a818f0bd21b145c685010bf20d446c6826f15ce15043df87bd0ef61d5432f4037802e08b40748007006a00140c7803710d21ce45128ce70c3621c423a8dbf00d900de0038017001a00141168035103e17a401b884f0da236fc29e861b1a0a33e41c9804b02ae089427e840507fe017c2b5848d0fad012e0068007006a15fc32e88f90e7900de36285f906a22644137887115ce01ba013c007002e303c11640178096005c0038037004d005e003803519b600d42f4800700ae0ad402584df001a076443c8555002e1bbc064861b1a0a27dc1c9859b00f215fc43882250bf2213a02bc02300ad012e0a3804a80a31c742b7404b800e076401180d3000e00d402b8879007e01446df857f0882012a02bc00d0066015638e81790659005635c80148047008c01a4051801a08c4003803f044a140c06587d6809721a443883c50b82046c025403f807e213a027c0a70fad012e25f86f9199500ce2a98e76805309041844015940600d2006c00d0029008e66d8006802b00541ea8007006a18b4014802300660d54463807110c60d44117826c8047008c019871d002a00d4316898306aa054c04886ed0de21a8c0e9835c8067008c00a8007009600cc035404b806a18b400a83551d9a00ce01a862d08c60064003868905a21a0432c804f041a00cc00180cd18f20342014c015003200d43168029009601440a388c680a3368439c80668097008c014898700b200544c182c5082e108c28280931b9500a601a862d000e00541aa812b00d6372a011c007006a006400a81d9004618b443c8e4701a6013c0198029045a0f5401f884f00821b4406f810d01f6042c03c818f0fae21c41038a8900a60144025404f800e0064042803480971054204872b0ef609246ca4041909e36fc17d830f053e121c6f0403f8bf208bc4384033800e006401a862d07ad00a60038035003200540ec80230c5a391c06983d51b42022c6c0821d043e088406f830f05f6185c4274023800e07647238007056a076443c84fb006a18b400a8c9f00e6006423186810cb20ac4344820d00aa08b400180cd08ce249424181b107c6380c1cb884f166a09ba00ac0290046001c02b889f002a231c03888630d8a0bcc1a8803701a6295c573804b119d005602b889f0052008c0038019006a18b400a80d3009e055c01988cf02362bc403480a08067001c1008033008208740524015891e18b40fd84e500ca01fc0a480df1d0e38a400a8cf9072600fa02bc02900461c7402b8153035602da02bc02900461c7402c8007003200d43168983024a20941af833b012a015c069804f00e601ec4298eb71b1a26445c688970486044c0d88097011a0e3400e82650c1102360d882ff09160c2c18483d101be03dc10e84470a02167407584290f0d01ee38e8073104a0cec0038035024a0d7c4c1848f003218b40ab807b0142216c0468d8d1a5a)) (q (ReplayFast.packedGroup 6 0xc005822d005e026c06f80bd006e02e402b8475122d004e00186310a2e282c67e884f01be29ea006c0030035002e0018801000e0034001800b1ad221e40428003012a21a4017809b0bc609e4377887100a60d0424180a10172013c0b2400b800608c405988790016005c53f80a5109e140c3eb400d8006042c017809500a20592005c00314fe032c427400780060ad400680151452000c04280070cba00542f1800b045a0ad400680e901c6007423d802f031e004c2668aa701ee03e434588f90f15004e042865d0bc6038c04d83d5005201bc47c80130f160b746ad4013810a19742f185c315ce03741898e54800f000c15a800b045a001c006400b8006021400a893f10f2178c15a809510d2002c04d803f01561bbc020805f00f2121405480c700250056001800d056a00540e48023010a02cc5be805c8047021435c87f506f60d241a586e105be187c31785130c4d0056001800d056a00541168931004302cc23d4015810a000c05988790fea0cec055884f0a7a01e4038849500fa3662006c003056a00bc0068001027e0322006c003010a00bc00a82b5001a08b400e847b013602b427d86ef0156017c427816105f634bc187833b01be0fc4573401d810a03ac01d8aa700a9005600180150466006a00ac0850166005400c83510fe9000e0018043003a000c0108027015a0214018802f057e01ec2f18047113e218c23182f3004a233c1e283f9023e008c6e584e70a3201842af83630a6203c406c80890c4d008e017810500460c32013c021003a000c1d38e4a804b0214231802f0bc612c40398dcb0a320fe407280d90abe159c04481950e66113420480ed0f8e24342a2858708f20adc34b4021803a00bc01382be803b000c0198791010a000c0128033007a034c0238413003e00bc03d886305e6012419284e30682016403280810512008401a841b0c1600741dd804a80cb02140018341008e007c35286a306f20c34268812d0132324202cc08500060d042718413008e007c21c84650d4a1a8c1b2830d19221342024c08500f6218c02388cf078a046c75b833b0092195407e4049882610b423240438826027c412403d808e1e4444f4033804a00cc02188148067000c05180850bc6009401e846304f2000c467807b10c60d3c01983f90092072c13e88f3107e050a019c085008e007c019806d065900f60238805020202dc0038894804b000c0088413007a0044012807b0ffd0096042841300b2178c023801f00f600940188a9b0c621b846e885250d1a054c08c80fa80b3019401eca0b006100460088463007a1afc53f80d0807b00f405f8d69152d00460808a7f00c9000e0018085005e04ac692809c8007004400180ab0182026c38e80590dd601ec0354065808e01ec42940038006023c0738064818301ec055886280cb02cc0428011008e007c01982f900da0192047c085008e007c44b8065016e01b62778276802301b400881fb0d7224fc079406d80da004435c8da3010a01ec35c8e7708e20ab462f80d480db00440fa808f141600f6034806d00c9004635c801101a2009e28f8a9b018a009c4d88dca80231ae4068851f15361ae436e80d104620cb473b84e90d520bfc008810f02a600f406040d181a2260c01783110612042c08386a919020e2c0604101808e01a44c180d1183103f6042889f0bca233a07dc32510b5023e047808481f3021432e86fb15ce2e7c1ab812281ef071c5eb408f8d72023a01dc0850c621ae401d8ae716ee2b4c16a82dd034213cc2268e7e81e70214047c08f15cd03c604284630bc607e447983870d1103ae35c863115c9039e04285e70017021432e828708c6327c34380890c66188416e800b0e91038e5d881a88087010c34f806481c300ac0858a8e80cf026c377806700a62fda06ec0850bc62b9c5bb8bbd1732020c5cf40d5810a1ae43fa8b77127e068406a852513622f94569861f152e03a41f983ce81ab02ac03d8858812b00bc05280950d361a84354844a812b00bc04a4055810a18c42f180548157349404240558d721fd432e803b17ca1a041ab835905ba02aa023c029005e011c03286a900ad00b6118802900aa00b2068c2ff01ee0c2a05ec0bd0a51033e17f80f709e9023629e87fe80db041c667404780ca01a44c182ff00da0e2a016c02d008d02160468065130601a401782ff00da0e2c04240cd81360334377405f80a6017c10a40cd80a6017c0ac405180a2042406a40c982160c3a063c48509a60a32061c3c9074a10ec21084ed02be103c28340a98db602a203cc10d009d003e03c800f00aa012a027c0fb009d001e003858a800b360c00240c18722001205dc1db000902e60ff8004816b08fc00240b384260012056c781000902a60d38004814f0a9400240a584160012050c3dd0009026e51e8004812f0664002409590120012049c5330009024611d8004811b061c002408b95c20012042c3d9000901fe2e9800480f739f40024079950a0012039c17b000901c614e800480df355c002406d9a9e0012035cc59000901a64b5800480cf2da400240659476001202fc63f0009015e2d5800480ab0c9c00240538c8a0012028c3b90009012e2d68004808f16bc00240378b1e001201ac58d000900be11c8004805b0eac002402b875e0012014c5f70009008e0028d830481006600285890216) (ReplayFast.packedGroup 5 0x60764003800b05b61d84022800b000e000c004802f0002362c002400b803601a2004c00b1535001e003801100060764004809308e2005c06b8015003100260038271000608c4002c00d0f6a218c676833f0022071417980130e5a239c18d837708120b44121875d04ae001400782410fda0024026808a800301dc000401b81fe000200cc57b0001005e2858000801305bc004401581b60022009c0ef010900464c38000800b001471280088007000c7238000801f016c000400d8bc60212005c52500130024001822c801300040828068800f05ac00040058256000604280030016001411680090002001c069847b0bc60b6c47587ff05f60514042800905b6026c017830f01be2dcc53c89548017000c0028021000f000c0038005045a06fc00380110012001400080850bc60b6c3188a1f06ea064c5f74007800a001c0018009000208b457b89b101be0232003c231001200040038087015d0016042800900160014069848f01ea0014005800d00121ed4069400b801600240e48a1f010a02cc002800f002a227c003801f064a233c00480630025005600487b50015004e43181c51d6d002e004813f0a9900160048005149e002c0598815000a00240038a7f12221ffc19d824c801700140048a4f001202cc0028b0503a2001c1bb833b04b90016003810b0026002c40a854d00ce00140708d750185002e042800d00160022009c00908aa00360858009046202cc27a8019027e068a005c48f01e900260018801000e002c004800d045a03a457b81de801b000c009800900162004003800d10f218c437086e70d1a1afc293884f05f6005404280030bc6007c4348325023221c200ac4df00fd004e001800b000e05fc0018801002608b44988008801f000c118802b012e137c05d80b500f230ac0074013810a000c05988790bc600240058801000e004c00f8869064a21c41e28bc7010a0f1408d8cd1199602c425e84bf048e13e40d081210e69004e001802d0056025c05a8b28801b001c00640098006002c003802f001a21e40048a0b12e6213a004c0850006001c0068879005e20040678039045a053400b84f502ca029c266801f0d3e01d40c08aa7098613444a0812703ca0022006c8d90159002e00180850bc62004003800b045a00340e580e916be23cc28c872f16e604c40418585043100360428003001608b440085e3000e0034017801310f20054266801f09de09e4261834104ee0c3c6498489019900560018007001608b40178029002e037c05e8015006e0d0402b89f10985005e001802f061e05943548090802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482383 : (runProg 6 (evenMask 217) (s2482383,get4 s2482383 0) p2482383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h3 h26 h27 h28 h30 h33 h44 h56 h58 h59 h60 h64 h84 h90 h92 h94 h110 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2482383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3945,(R u1 Z5 1),(R u1 Z5 1)⟩,Z806,Z1866,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z305 7),Z4084,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1075 u69 69),(R Z2086 u33 33),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z479,(R u121 Z1279 121),(R Z2299 u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z699 u94 94),(R (R Z1654 u92 92) u94 94),(R u57 Z2493 57),Z3519⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3968,(R u1 Z37 1),(R u1 Z37 1)⟩,Z883,(R u101 Z1898 101),(R u56 Z2757 56)⟩,⟨⟨Z334,Z4113,Z334,Z334⟩,(R Z1124 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨(R Z515 u3 3),Z1447,Z2346,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u7 Z725 7),Z1729,(R (R Z2567 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,(R u90 Z910 90),(R u101 Z1937 101),Z2786⟩,⟨⟨Z386,Z4133,Z386,Z386⟩,(R u71 Z1163 71),Z2202,(R u57 Z3116 57)⟩,⟨(R Z593 u92 92),Z1557,Z2404,Z3353⟩,⟨Z764,Z1763,(R (R Z2615 u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4060,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R u84 Z1022 84) u92 92),(R u56 Z2025 56),(R u56 Z2815 56)⟩,⟨⟨Z441,Z4160,Z441,Z441⟩,(R Z1203 u20 20),Z2262,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z635,Z1583,(R (R Z2457 u44 44) u176 176),Z3443⟩,⟨Z785,Z1831,Z2650,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z814 1),(R u37 Z1873 37),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z316 7),Z4092,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1082,(R u121 Z2102 121),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z484,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z2330,Z3247⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z1658 u92 92) u94 94),(R Z2511 u33 33),Z3551⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3972,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z894 84),Z1905,(R u56 Z2764 56)⟩,⟨⟨(R u7 Z339 7),Z4117,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1129,(R (R Z2166 u110 110) u122 122),(R u121 Z2943 121)⟩,⟨(R Z545 u91 91),(R (R Z1471 u30 30) u157 157),Z2351,Z3318⟩,⟨(R u71 Z739 71),Z1749,(R Z2589 u122 122),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4012,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z940 u3 3) u20 20),Z1958,Z2798⟩,⟨⟨(R u1 Z395 1),Z4139,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1171 71),Z2218,(R u57 Z3124 57)⟩,⟨(R Z597 u92 92),Z1562,Z2411,Z3382⟩,⟨Z770,(R (R Z1788 u3 3) u33 33),Z2623,Z3767⟩⟩,⟨⟨⟨Z264,Z4067,Z264,Z264⟩,(R Z1044 u5 5),(R u56 Z2031 56),Z2832⟩,⟨Z453,(R u84 Z1219 84),(R Z2272 u124 124),(R (R Z3205 u110 110) u122 122)⟩,⟨(R Z651 u69 69),Z1595,Z2467,Z3469⟩,⟨Z791,(R (R Z1843 u44 44) u164 164),(R u60 (R u56 Z2658 56) 60),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z843 65),(R u37 Z1885 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z321 71),Z4103,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1099 u150 150),Z2122,(R u57 Z2926 57)⟩,⟨Z493,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z2336,Z3261⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1704 65) 101),(R u121 Z2525 121),Z3613⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3978,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u90 (R u84 Z901 84) 90),(R u37 Z1910 37),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z343 7),Z4121,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1139 7),Z2170,(R u121 Z3037 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1495 u94 94),Z2383,Z3322⟩,⟨(R u71 Z748 71),Z1753,Z2594,Z3691⟩⟩,⟨⟨⟨Z156,Z4052,Z156,Z156⟩,(R Z969 u91 91),(R u37 (R u7 Z1974 7) 37),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z415 65),Z4146,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1182,Z2222,(R u121 Z3138 121)⟩,⟨Z605,(R u27 Z1566 27),Z2430,Z3388⟩,⟨Z774,Z1814,Z2642,Z3823⟩⟩,⟨⟨⟨Z287,Z4071,Z287,Z287⟩,Z1051,(R Z2060 u120 120),(R Z2856 u120 120)⟩,⟨(R Z465 u26 26),Z1235,Z2276,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z663,Z1606,(R Z2482 u110 110),Z3488⟩,⟨Z798,Z1852,Z2676,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3961,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z856 65),(R u101 Z1891 101),Z2748⟩,⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1103,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨Z500,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2342,Z3294⟩,⟨(R u7 Z719 7),Z1725,Z2547,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u90 (R u84 Z905 84) 90),(R Z1931 u166 166),Z2772⟩,⟨⟨(R u71 Z364 71),Z4129,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1148 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z573,Z1499,Z2389,Z3327⟩,⟨Z758,Z1758,Z2606,Z3746⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4056,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z2000 71) 101),(R u56 Z2808 56)⟩,⟨⟨(R u65 Z424 65),Z4152,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1196,Z2254,(R u121 Z3149 121)⟩,⟨(R Z625 u5 5),(R u27 Z1572 27),Z2439,Z3417⟩,⟨Z778,Z1821,Z2646,Z3868⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4077,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1060,(R u57 Z2070 57),(R u56 Z2865 56)⟩,⟨Z473,(R u57 Z1253 57),(R u37 Z2287 37),Z3231⟩,⟨(R (R Z675 u30 30) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2486,Z3500⟩,⟨Z802,Z1858,(R (R Z2694 u120 120) u124 124),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R u1 Z6 1),(R u1 Z6 1)⟩,Z808,Z1867,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z306 7),Z4086,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1076,(R u121 Z2093 121),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u90 Z480 90),(R u121 Z1280 121),(R u101 Z2317 101),Z3240⟩,⟨(R Z700 u110 110),(R (R Z1655 u92 92) u94 94),(R u57 Z2497 57),Z3522⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3969,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z885 u20 20) u26 26),(R u101 Z1899 101),Z2758⟩,⟨⟨(R u7 Z335 7),Z4114,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1126 u94 94),Z2145,(R u121 Z2940 121)⟩,⟨Z523,(R (R Z1468 u30 30) u157 157),Z2347,(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z728 u143 143),Z1732,Z2573,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4009,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,(R u101 Z1938 101),Z2788⟩,⟨⟨Z387,Z4134,Z387,Z387⟩,(R u71 Z1165 71),Z2203,(R u57 Z3117 57)⟩,⟨Z594,(R u27 Z1558 27),Z2406,Z3372⟩,⟨Z765,Z1765,(R (R Z2616 u59 59) u179 179),Z3755⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4063,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1023,(R u56 Z2028 56),Z2817⟩,⟨⟨Z444,Z4161,Z444,Z444⟩,(R u84 Z1209 84),Z2264,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z641,Z1588,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3445⟩,⟨Z787,(R (R Z1839 u44 44) u164 164),(R u60 (R u56 Z2652 56) 60),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z817 1),(R u37 Z1875 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4094,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1088,(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨(R u90 Z485 90),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z2332,Z3258⟩,⟨(R (R Z704 u94 94) u110 110),(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3609⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3973,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z895 90),(R u37 Z1906 37),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z340 7),Z4118,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1132 7),(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨Z546,(R Z1473 u157 157),Z2353,Z3319⟩,⟨(R u71 Z742 71),Z1750,(R Z2591 u122 122),Z3670⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,(R u84 Z944 84),(R u37 (R u7 Z1962 7) 37),Z2799⟩,⟨⟨(R u1 Z396 1),Z4140,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1172 71),Z2219,(R u121 Z3132 121)⟩,⟨(R Z598 u92 92),Z1563,Z2414,Z3384⟩,⟨Z771,(R (R Z1791 u3 3) u33 33),Z2636,Z3810⟩⟩,⟨⟨⟨Z267,Z4068,Z267,Z267⟩,(R Z1046 u5 5),Z2033,Z2843⟩,⟨Z455,(R u84 Z1220 84),(R Z2273 u124 124),(R (R Z3206 u94 94) u122 122)⟩,⟨Z652,(R Z1600 u91 91),Z2469,Z3471⟩,⟨Z794,(R (R Z1844 u44 44) u164 164),(R u56 Z2659 56),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z845 65),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z322 71),Z4104,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1100 u30 30) u150 150),Z2124,(R u57 Z2927 57)⟩,⟨(R u27 Z496 27),(R u27 Z1352 27),Z2339,Z3262⟩,⟨(R u7 Z713 7),Z1712,(R u121 Z2529 121),Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3979,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z902 84),(R u37 Z1911 37),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z344 7),Z4122,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1141 7),Z2181,(R u121 Z3039 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1496 u94 94),Z2385,Z3323⟩,⟨(R u71 Z749 71),Z1754,Z2600,Z3696⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,(R u84 Z997 84),(R u101 (R u71 Z1988 71) 101),(R Z2805 u120 120)⟩,⟨⟨(R u65 Z418 65),Z4147,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1184,Z2250,(R u121 Z3142 121)⟩,⟨Z609,Z1568,Z2432,Z3390⟩,⟨Z775,Z1817,Z2643,Z3824⟩⟩,⟨⟨⟨Z288,Z4072,Z288,Z288⟩,Z1054,(R Z2061 u120 120),(R u56 Z2860 56)⟩,⟨(R u90 Z469 90),(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),Z3211⟩,⟨Z667,Z1614,(R Z2483 u110 110),Z3491⟩,⟨Z799,Z1853,(R u84 Z2677 84),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3964,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z859,(R u101 Z1892 101),Z2753⟩,⟨⟨(R u71 Z331 71),Z4108,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1108,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨(R u27 Z503 27),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2343,Z3300⟩,⟨(R u7 Z720 7),Z1726,(R (R Z2562 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4005,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z906 84),(R u101 Z1932 101),Z2773⟩,⟨⟨(R u71 Z365 71),Z4130,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3110 57)⟩,⟨Z579,Z1553,Z2392,Z3328⟩,⟨Z759,Z1760,Z2607,Z3750⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4057,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1019 84),Z2011,(R u56 Z2810 56)⟩,⟨⟨(R u65 Z427 65),Z4153,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u56 Z1197 56),Z2256,(R u121 Z3150 121)⟩,⟨Z628,Z1577,Z2444,Z3424⟩,⟨Z779,Z1822,Z2647,Z3896⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4078,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1062,(R u57 Z2074 57),(R u56 Z2866 56)⟩,⟨(R u90 Z476 90),(R u121 (R u90 Z1268 90) 121),(R u37 Z2290 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z676 u30 30) u142 142),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2487 u110 110),Z3501⟩,⟨Z803,Z1861,Z2700,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3948,(R u1 Z15 1),(R u1 Z15 1)⟩,Z809,Z1868,(R u37 Z2714 37)⟩,⟨⟨(R u7 Z314 7),Z4088,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1077,(R u121 Z2096 121),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u90 Z482 90),(R u90 Z1322 90),(R u101 Z2322 101),Z3244⟩,⟨(R (R Z701 u94 94) u110 110),(R Z1656 u94 94),(R u57 Z2499 57),Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3970,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z891 84),(R u101 Z1901 101),Z2760⟩,⟨⟨(R u7 Z336 7),Z4115,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1127 u94 94),Z2158,(R u121 Z2941 121)⟩,⟨Z526,(R (R Z1469 u30 30) u157 157),Z2348,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u71 Z733 71),(R Z1734 u33 33),Z2579,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4010,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u27 Z932 27),(R u101 Z1941 101),Z2796⟩,⟨⟨(R u1 Z389 1),Z4135,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),Z2214,(R u57 Z3118 57)⟩,⟨(R Z595 u92 92),(R u27 Z1559 27),Z2408,Z3373⟩,⟨Z768,Z1773,(R (R Z2618 u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4064,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1028,Z2029,Z2821⟩,⟨⟨Z447,Z4167,Z447,Z447⟩,Z1210,Z2267,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z644,Z1589,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3446⟩,⟨Z788,(R (R Z1840 u44 44) u164 164),(R u56 Z2653 56),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),(R u37 Z1879 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z319 71),Z4100,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1097 u30 30) u150 150),(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨(R u90 Z486 90),(R (R (R u90 Z1338 90) u92 92) u122 122),Z2333,Z3259⟩,⟨Z705,(R u101 (R u65 Z1698 65) 101),(R u121 Z2519 121),Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,(R u37 Z1907 37),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z341 7),Z4119,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1135 7),(R (R Z2168 u110 110) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨Z547,Z1487,Z2354,Z3320⟩,⟨(R u71 Z745 71),Z1751,(R Z2592 u122 122),Z3689⟩⟩,⟨⟨⟨Z152,Z4016,Z152,Z152⟩,(R u84 Z947 84),(R u37 (R u7 Z1971 7) 37),(R Z2801 u120 120)⟩,⟨⟨(R u1 Z398 1),Z4142,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1174 71),Z2220,(R u121 Z3136 121)⟩,⟨Z599,(R u27 Z1564 27),Z2418,Z3385⟩,⟨Z772,Z1799,Z2640,Z3818⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4069,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1049 u5 5),Z2048,Z2847⟩,⟨Z458,Z1222,(R Z2274 u124 124),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨Z653,(R Z1604 u91 91),Z2478,Z3472⟩,⟨Z796,Z1845,(R u60 Z2661 60),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),(R u101 Z1889 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z327 71),Z4105,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1101 u30 30) u150 150),Z2126,(R u57 Z2928 57)⟩,⟨Z497,(R u27 Z1353 27),Z2340,Z3263⟩,⟨(R u7 Z714 7),Z1723,(R u121 Z2532 121),Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4001,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z903 84),(R u37 Z1913 37),Z2770⟩,⟨⟨(R u71 Z361 71),Z4123,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1145 7),Z2185,(R (R Z3050 u91 91) u124 124)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1497 u94 94),Z2386,Z3324⟩,⟨(R u71 Z751 71),Z1755,Z2601,Z3703⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4054,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z999 84),(R u101 (R u71 Z1997 71) 101),Z2806⟩,⟨⟨(R u65 Z421 65),Z4148,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u56 Z1186 56),Z2251,(R u121 Z3143 121)⟩,⟨(R Z620 u5 5),Z1569,Z2435,Z3413⟩,⟨Z776,Z1818,Z2644,Z3854⟩⟩,⟨⟨⟨Z290,Z4073,Z290,Z290⟩,Z1056,Z2064,(R u56 Z2862 56)⟩,⟨Z470,(R u57 (R u27 Z1250 27) 57),(R u37 Z2284 37),Z3225⟩,⟨(R (R Z673 u30 30) u142 142),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2484 u110 110),Z3495⟩,⟨Z800,Z1854,(R u84 Z2683 84),Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,Z3965,Z35,Z35⟩,Z864,(R u101 Z1895 101),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z332 71),Z4109,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1121,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨(R u27 Z509 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2344,Z3306⟩,⟨(R u7 Z722 7),Z1727,(R (R Z2563 u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u90 Z907 90),(R u101 Z1934 101),Z2778⟩,⟨⟨(R u71 Z368 71),Z4131,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1158 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨Z583,(R u27 Z1554 27),Z2394,Z3351⟩,⟨Z761,Z1761,Z2610,Z3752⟩⟩,⟨⟨⟨Z182,Z4058,Z182,Z182⟩,(R (R u84 Z1020 84) u92 92),Z2022,(R u56 Z2811 56)⟩,⟨⟨Z436,Z4156,Z436,Z436⟩,(R u56 Z1198 56),Z2258,Z3158⟩,⟨Z631,Z1581,Z2450,Z3425⟩,⟨Z780,Z1824,(R u56 Z2648 56),Z3898⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4080,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1067,(R u57 Z2076 57),(R u56 Z2869 56)⟩,⟨Z477,(R u121 (R u90 Z1270 90) 121),(R u37 Z2291 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z678 u30 30) u142 142),Z1652,Z2488,Z3505⟩,⟨Z804,Z1864,(R u37 Z2703 37),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3949,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z811,Z1869,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z315 7),Z4090,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1080,(R u121 Z2100 121),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u90 Z483 90),(R (R (R u90 Z1335 90) u92 92) u94 94),(R Z2325 u110 110),Z3245⟩,⟨(R (R Z702 u94 94) u110 110),(R Z1657 u92 92),(R u57 Z2503 57),Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3971,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u90 (R u84 Z892 84) 90),(R u101 (R Z1904 u69 69) 101),Z2762⟩,⟨⟨(R u7 Z338 7),Z4116,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1128 u94 94),(R (R Z2164 u110 110) u122 122),(R u121 Z2942 121)⟩,⟨(R Z540 u91 91),(R (R Z1470 u30 30) u157 157),Z2349,Z3317⟩,⟨(R u71 Z736 71),(R Z1735 u33 33),(R Z2588 u122 122),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4011,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u27 Z935 27),(R Z1957 u110 110),Z2797⟩,⟨⟨(R u1 Z392 1),Z4138,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1169 71),Z2217,(R u57 Z3123 57)⟩,⟨(R Z596 u92 92),(R u27 Z1560 27),Z2409,Z3375⟩,⟨Z769,(R (R Z1787 u3 3) u33 33),(R (R Z2619 u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨Z189,Z4066,Z189,Z189⟩,Z1032,(R u56 Z2030 56),Z2824⟩,⟨Z451,(R u84 Z1213 84),(R Z2270 u124 124),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z647 u69 69),Z1594,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3449⟩,⟨Z790,(R (R Z1842 u44 44) u164 164),(R u60 Z2655 60),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z827 1),(R u37 Z1880 37),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z320 71),Z4102,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1098 u30 30) u150 150),Z2117,(R u57 Z2925 57)⟩,⟨Z488,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2335,Z3260⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1703 65) 101),(R u121 Z2523 121),Z3612⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3975,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u90 Z899 90),(R u37 Z1908 37),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z342 7),Z4120,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1137 7),(R (R Z2169 u110 110) u122 122),(R u121 Z3036 121)⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1494 u94 94),Z2382,Z3321⟩,⟨(R u71 Z746 71),Z1752,(R Z2593 u122 122),Z3690⟩⟩,⟨⟨⟨Z154,Z4050,Z154,Z154⟩,(R u84 Z950 84),(R u37 (R u7 Z1973 7) 37),(R Z2802 u120 120)⟩,⟨⟨(R Z410 u137 137),Z4145,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1175 71),Z2221,(R u121 Z3137 121)⟩,⟨Z600,(R u27 Z1565 27),Z2420,Z3386⟩,⟨Z773,Z1813,Z2641,Z3820⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4070,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1050,Z2055,(R Z2855 u120 120)⟩,⟨(R Z461 u26 26),(R u84 Z1225 84),(R Z2275 u124 124),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z656,(R Z1605 u91 91),Z2480,Z3475⟩,⟨Z797,Z1848,(R u60 (R u56 Z2664 56) 60),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z851 65),(R u101 Z1890 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z328 71),Z4106,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1102 u30 30) u150 150),Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u27 Z499 27),(R u27 Z1358 27),Z2341,Z3293⟩,⟨(R u7 Z716 7),Z1724,Z2541,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u90 (R u84 Z904 84) 90),(R u37 Z1914 37),Z2771⟩,⟨⟨(R u71 Z362 71),Z4128,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1146 7),Z2188,Z3105⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1498 u94 94),Z2388,Z3325⟩,⟨Z754,Z1756,Z2604,Z3742⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4055,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1999 71) 101),(R u56 Z2807 56)⟩,⟨⟨(R u65 Z422 65),Z4151,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u56 Z1191 56),Z2253,(R u121 Z3144 121)⟩,⟨(R Z621 u5 5),(R u27 Z1571 27),Z2437,Z3415⟩,⟨Z777,Z1819,Z2645,Z3866⟩⟩,⟨⟨⟨Z293,Z4074,Z293,Z293⟩,Z1058,(R u57 Z2067 57),(R u56 Z2863 56)⟩,⟨(R u90 Z472 90),(R u57 (R u27 Z1251 27) 57),(R u37 Z2285 37),Z3226⟩,⟨(R Z674 u142 142),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2485 u110 110),Z3498⟩,⟨Z801,Z1855,(R u84 Z2689 84),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3967,(R u1 Z36 1),(R u1 Z36 1)⟩,Z871,(R u101 Z1896 101),(R u56 Z2755 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4112,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1123 u94 94),(R (R Z2142 u58 58) u170 170),(R u121 Z2938 121)⟩,⟨(R u27 Z512 27),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2345,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u7 Z723 7),Z1728,(R (R Z2565 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4007,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u90 Z908 90),(R u101 Z1935 101),Z2784⟩,⟨⟨(R u71 Z369 71),Z4132,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨Z587,Z1556,Z2401,Z3352⟩,⟨Z762,Z1762,Z2613,Z3753⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4059,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R u84 Z1021 84) u92 92),(R u56 Z2023 56),(R u56 Z2813 56)⟩,⟨⟨Z440,Z4157,Z440,Z440⟩,(R u56 Z1202 56),Z2260,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z632,Z1582,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3427⟩,⟨Z782,Z1830,(R u60 Z2649 60),Z3902⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4083,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1072 u69 69),(R u57 Z2080 57),(R u56 Z2875 56)⟩,⟨(R u90 Z478 90),(R u121 (R u90 Z1271 90) 121),(R u37 Z2294 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z689,(R (R Z1653 u92 92) u94 94),(R u57 Z2490 57),Z3506⟩,⟨Z805,Z1865,(R u37 Z2708 37),Z3944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482383 ok2482383)
