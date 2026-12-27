import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 16913031292) (lf 548899) (lf 548899)) (lf 129204227498147) (lf 122610110881943) (lf 2023651)) (node (lf 385055) (lf 12282388643) (lf 140202699579551) (lf 3350935)) (node (lf 18143619768341) (lf 6778560517) (lf 9076870067985174806694) (lf 3244399)) (node (lf 15235080355) (lf 15906513101) (lf 132507057823949) (lf 13892911144))) (node (node (node (lf 2483200005) (lf 15301640271) (lf 2483200005) (lf 2483200005)) (lf 1062946280693907620) (lf 1794139) (lf 17114783975)) (node (lf 3288604689) (lf 1107986675685179542) (lf 1013431976714764496) (lf 3195163)) (node (lf 972878684850651272) (lf 7896134315035445444742) (lf 57731139051561) (lf 1695879)) (node (lf 125905424130181) (lf 1958095) (lf 69826438291503) (lf 15033794656))) (node (node (node (lf 1630343) (lf 125359358771296) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 68725987057741) (lf 8389607516)) (node (lf 7748434236364146507923) (lf 11946770586) (lf 15504007331) (lf 3244351)) (node (lf 120956816408716) (lf 128107668906181) (lf 1080992019110461608) (lf 10201194520)) (node (lf 127005875314855) (lf 132505178579089) (lf 62129856946225) (lf 16107618416))) (node (node (lf 110511187435657) (lf 132504104607919) (lf 53332690034775) (lf 572024230268092478)) (node (lf 47830836371475) (lf 12953518256) (lf 9003056068993060733092) (lf 3342667)) (node (lf 53328528793625) (lf 1925325) (lf 68727060930667) (lf 1278031)) (node (lf 101716705222823) (lf 14698569875) (lf 1085497268139327664) (lf 13423370312)))) (node (node (node (node (lf 1335429) (lf 13893173320) (lf 1335429) (lf 1335429)) (lf 15771984035) (lf 8191327264458147414166) (lf 1859763)) (node (lf 1302673) (lf 3422855189) (lf 1843297) (lf 3293449)) (node (lf 84122774184073) (lf 125907571875973) (lf 57731273498697) (lf 3187075)) (node (lf 55528088969251) (lf 13758931085) (lf 132507057627309) (lf 126455112319016))) (node (node (node (lf 11074084997) (lf 16107044943) (lf 11074084997) (lf 11074084997)) (lf 1062946280693858444) (lf 14967087323) (lf 16577781943)) (node (lf 14026940557) (lf 101717107875993) (lf 123709958062288) (lf 3277089)) (node (lf 10671595675) (lf 44535120453701) (lf 7047028777) (lf 15436144742)) (node (lf 1026915284316102788) (lf 62128917192777) (lf 140203907735787) (lf 16912842876))) (node (node (node (lf 40134926016521) (lf 139653010145376) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446959) (lf 123709890977949) (lf 139104597410012)) (node (lf 172051) (lf 1432213954964602910) (lf 57731139018789) (lf 3227973)) (node (lf 2214846487) (lf 8560226109437932765320) (lf 7449976939) (lf 125354526933016)) (node (lf 6715398561535624495238) (lf 132506252353681) (lf 508967238281003056) (lf 13087801408))) (node (node (lf 86321394720901) (lf 106114751766673) (lf 69825498701855) (lf 17114775774)) (node (lf 87421443301523) (lf 680003) (lf 61029808136231) (lf 3342673)) (node (lf 53330676293657) (lf 1925315) (lf 68727060930637) (lf 15302099044)) (node (lf 128104447402121) (lf 6174687300) (lf 974899) (lf 1695939)))) (node (node (node (node (lf 1335443) (lf 126457259802696) (lf 1335443) (lf 1335443)) (lf 130304007577771) (lf 9076798001593970114710) (lf 16913440996)) (node (lf 1433759) (lf 3355738132) (lf 53332622934096) (lf 3244303)) (node (lf 119307280507017) (lf 1026930679425286276) (lf 62129454243881) (lf 11275395112)) (node (lf 55528088969221) (lf 1695823) (lf 139104127393965) (lf 1491116))) (node (node (node (lf 13221601413) (lf 17046683727) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 14698569883) (lf 8389615723)) (node (lf 1543675923) (lf 101717040758936) (lf 7181475939) (lf 3227943)) (node (lf 10671579283) (lf 44535120437257) (lf 132506789404873) (lf 10470227992)) (node (lf 56628003282983) (lf 101553310987325458780586000) (lf 140203773485231) (lf 1597622))) (node (node (node (lf 9740205152083120300036) (lf 139653278580836) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 62126769446929) (lf 139103322218653) (lf 139104597410012)) (node (lf 86321931657363) (lf 4362584096) (lf 468429893160960036) (lf 3260743)) (node (lf 6375596055) (lf 647245) (lf 16040960235) (lf 139648178307096)) (node (lf 26940786663461) (lf 8855446076609906966672) (lf 132507192107241) (lf 117660629778496))) (node (node (lf 112711552868493) (lf 132504104607913) (lf 105785658228184424664121374) (lf 3187075)) (node (lf 118208171548823) (lf 1728707) (lf 4353927054535982366758) (lf 3211615)) (node (lf 10625756967207516225552) (lf 5436448837) (lf 13429788191944845590604) (lf 17046929534)) (node (lf 8560118009301034123428) (lf 6174572564) (lf 811091) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 14362001487) (lf 1089541) (lf 1089541)) (lf 97318390243469) (lf 123709622395033) (lf 974935)) (node (lf 1187857) (lf 828762948696850582) (lf 53332488618016) (lf 3211543)) (node (lf 972861642219094152) (lf 12027664488512367419458) (lf 7584161893) (lf 1105987)) (node (lf 125905424130211) (lf 909391) (lf 69826572574823) (lf 13423181896))) (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702699) (lf 68725987057755) (lf 2072701)) (node (lf 10403094675) (lf 1458346) (lf 15504023779) (lf 3178801)) (node (lf 121506572230797) (lf 468418346611146760) (lf 132506789388457) (lf 105563317338136)) (node (lf 100616656707747) (lf 132505178579145) (lf 9372026984762097385646) (lf 14362787926))) (node (node (node (lf 92919001325701) (lf 138554572243056) (lf 92919001325701) (lf 92919001325701)) (lf 106114751783085) (lf 1135030266232520860) (lf 69826438225983)) (node (lf 85772108734596) (lf 12953518256) (lf 134705812644037) (lf 3195211)) (node (lf 14966579355) (lf 12175328519692063703106) (lf 15772442795) (lf 12886179904)) (node (lf 468396903785332744) (lf 679955) (lf 1085498367919587504) (lf 131954281152576))) (node (node (lf 918828891648401540) (lf 1466419) (lf 123710025162911) (lf 3260675)) (node (lf 118209782210711) (lf 6778593349) (lf 9076870068535266394278) (lf 3195245)) (node (lf 6644080675) (lf 7315497029) (lf 139104127639781) (lf 11274838056)) (node (lf 8560118009301034107016) (lf 531472590289027094) (lf 2023669) (lf 15436636262))))) (node (node (node (node (node (lf 1161964990027153412) (lf 17046683715) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 15772000427) (lf 122609976631447) (lf 2023635)) (node (lf 647199) (lf 12282388627) (lf 8265145767599913156766) (lf 3178761)) (node (lf 17593863946260) (lf 97926681079912863791333380) (lf 1908841) (lf 3285391)) (node (lf 8338730055520019054755) (lf 14027432077) (lf 132507057823917) (lf 117659019165736))) (node (node (node (lf 4630683653) (lf 15302516836) (lf 4630683653) (lf 4630683653)) (lf 8707655931444491223180) (lf 6376104027) (lf 17114783959)) (node (lf 5436088337) (lf 1107986125593821334) (lf 1013431976714764496) (lf 3178785)) (node (lf 1269787) (lf 8486430125394151096454) (lf 7584161865) (lf 14362402902)) (node (lf 125905692565637) (lf 1712209) (lf 110620845065368920025317422) (lf 15302230116))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 8389369933) (lf 68727664902236)) (node (lf 1220629) (lf 69823350956079) (lf 1876069) (lf 3277119)) (node (lf 990878240020267148) (lf 128107668971721) (lf 1049465172316979368) (lf 13892780056)) (node (lf 100617059360931) (lf 132506252353737) (lf 62129856716849) (lf 16912924796))) (node (node (lf 110512261177481) (lf 106114751766697) (lf 69825498701915) (lf 572022031244836926)) (node (lf 1252017190694215698) (lf 1597507) (lf 9003074083391570215076) (lf 3178833)) (node (lf 53330676293663) (lf 1794255) (lf 68726792478821) (lf 1695900)) (node (lf 128104984289447) (lf 981902380672499858) (lf 1007735) (lf 647235)))) (node (node (node (node (lf 1597573) (lf 117661166649416) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 9076798002144061571222) (lf 1728691)) (node (lf 1433745) (lf 3355738132) (lf 53332690051153) (lf 3326217)) (node (lf 101715094462613) (lf 125907840311429) (lf 57731273498665) (lf 3219847)) (node (lf 6778298403) (lf 15906611405) (lf 139104127590605) (lf 131952670539816))) (node (node (node (lf 13221568645) (lf 16107823216) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 14832853203) (lf 16577650871)) (node (lf 11879456905) (lf 106115288604825) (lf 123709823844560) (lf 3178789)) (node (lf 10537361555) (lf 40136939708425) (lf 132506789404901) (lf 16107233392)) (node (lf 1368103) (lf 53331750363153) (lf 140203907735783) (lf 17047060606))) (node (node (node (lf 40134926082057) (lf 126459138850916) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 139103053766813) (lf 16980541676)) (node (lf 1677893637) (lf 1581121) (lf 59930162274341) (lf 3342661)) (node (lf 4228128799) (lf 8560262138234951729288) (lf 7315742819) (lf 126454038577176)) (node (lf 8486285992611741450374) (lf 8855446076609906966728) (lf 508967238280806448) (lf 109964048269376))) (node (node (lf 95117487743109) (lf 132504104607917) (lf 69825364451415) (lf 17114710238)) (node (lf 100615582834835) (lf 811075) (lf 4353927054535982596166) (lf 3178845)) (node (lf 53330676293649) (lf 1925339) (lf 68726792429645) (lf 15436316774)) (node (lf 128105521225897) (lf 6174687252) (lf 1007715) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 131954818023496) (lf 1597587) (lf 1597587)) (lf 95119232770189) (lf 123709622509769) (lf 2023543)) (node (lf 1695903) (lf 294932) (lf 53332622934048) (lf 3260687)) (node (lf 119309428007061) (lf 1026932878448541828) (lf 7047274569) (lf 1409159)) (node (lf 6778298373) (lf 663631) (lf 1957999) (lf 12886310976))) (node (node (node (lf 11074183301) (lf 17047347326) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 999920078253867162) (lf 8389615707)) (node (lf 1812111379) (lf 105565532782744) (lf 6778806307) (lf 3260711)) (node (lf 14698111123) (lf 468418346611163204) (lf 132506789404841) (lf 92369177608216)) (node (lf 1324083581899038754) (lf 101553901283135817486237712) (lf 140203773452463) (lf 13423263816))) (node (node (node (lf 84122371432581) (lf 131956831289446) (lf 84122371432581) (lf 84122371432581)) (lf 11215908654132681310224) (lf 139103053652125) (lf 2089087)) (node (lf 86321931657349) (lf 35738289045536) (lf 486445941139210276) (lf 3293511)) (node (lf 6375858207) (lf 630851) (lf 15906726059) (lf 11275567144)) (node (lf 26940786663433) (lf 1728595) (lf 132507192107217) (lf 123158187999296))) (node (node (lf 95118293049477) (lf 132503030800529) (lf 123710025195735) (lf 3195139)) (node (lf 118209782161559) (lf 1859779) (lf 4353927053985891008550) (lf 3277151)) (node (lf 1335331) (lf 6241787981) (lf 132507057873125) (lf 11544100904)) (node (lf 8560081976655523119240) (lf 1761367) (lf 811059) (lf 15301640259)))) (node (node (node (node (lf 1409359877) (lf 14362992726) (lf 1409359877) (lf 1409359877)) (lf 130304007577741) (lf 123159866687688) (lf 8523800679)) (node (lf 2214731785) (lf 1107986675685277862) (lf 123710025212121) (lf 3227927)) (node (lf 972878684850667668) (lf 12027736546106405347394) (lf 62129454227497) (lf 1597575)) (node (lf 125905692565667) (lf 1712335) (lf 62129856897071) (lf 1409103))) (node (node (node (lf 1122439) (lf 131955757547606) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 8389369947) (lf 68727732019293)) (node (lf 12013707411) (lf 1458330) (lf 15772459235) (lf 3260721)) (node (lf 121506572181645) (lf 114912455614661) (lf 128108474212521) (lf 10201096216)) (node (lf 127004935774371) (lf 114912724066449) (lf 1974385) (lf 15033876576))) (node (node (node (lf 110511187370117) (lf 139654083887216) (lf 110511187370117) (lf 110511187370117)) (lf 132503030849709) (lf 1135028616763637916) (lf 572024230805094494)) (node (lf 1237015) (lf 1581240) (lf 9003074085041039229124) (lf 3244363)) (node (lf 14966579351) (lf 1695949) (lf 1071986469458690218) (lf 1278019)) (node (lf 468400752277372936) (lf 6107619411) (lf 8892402629997261095088) (lf 138551351017536))) (node (node (lf 253969) (lf 417827) (lf 140202833862815) (lf 3285391)) (node (lf 7895918115861830975622) (lf 4899512325) (lf 8781695141208057757862) (lf 3244397)) (node (lf 3615787041520735256611) (lf 7315628109) (lf 130307900350637) (lf 13087604776)) (node (lf 96218878664867) (lf 531476438915268630) (lf 2007267) (lf 16107044931))))) (node (node (node (node (node (lf 1106053) (lf 17047249022) (lf 1106053) (lf 1106053)) (lf 11745452195) (lf 122609976533143) (lf 2023603)) (node (lf 647215) (lf 1466531) (lf 9371954918371161129118) (lf 3211529)) (node (lf 13745371906056) (lf 125907840344261) (lf 62129454243941) (lf 3309935)) (node (lf 1351717) (lf 14832738501) (lf 139104396091597) (lf 123156577386536))) (node (node (node (lf 4630814725) (lf 15435874383) (lf 4630814725) (lf 4630814725)) (lf 1062946280693907596) (lf 8255152219) (lf 17114783927)) (node (lf 5436219409) (lf 106115288719529) (lf 123709958095064) (lf 3211553)) (node (lf 155033153003538) (lf 8486466157489704943750) (lf 7584161833) (lf 15033491552)) (node (lf 1026915284316102818) (lf 62127843418185) (lf 110621361578709332567638062) (lf 15436447846))) (node (node (node (lf 22541666164741) (lf 131956428636256) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622121) (lf 12839492374438441861196) (lf 8389492828)) (node (lf 1677893651) (lf 69823350956063) (lf 59930162520101) (lf 3350935)) (node (lf 120956816359564) (lf 8560262142083443769540) (lf 1080992019110232232) (lf 117657945423896)) (node (lf 127005875298467) (lf 123709085524113) (lf 62129722499121) (lf 17047142526))) (node (node (lf 110512261243017) (lf 97318390276241) (lf 69825498701911) (lf 140204243271902)) (node (lf 1252047977019793426) (lf 565315) (lf 9003074085041038983332) (lf 3211601)) (node (lf 35736342700049) (lf 1925327) (lf 68727060930661) (lf 14362574934)) (node (lf 101716168335497) (lf 5570600981) (lf 974947) (lf 1695811)))) (node (node (node (node (lf 1204359) (lf 123158724870216) (lf 1204359) (lf 1204359)) (lf 97318390292645) (lf 9076770979996205891734) (lf 1108019663920054450)) (node (lf 1695889) (lf 409636) (lf 53332690051105) (lf 3162383)) (node (lf 119307280507029) (lf 1026932878649893058) (lf 7584161895) (lf 10201653272)) (node (lf 2751766533) (lf 14832738445) (lf 139104127590573) (lf 138549740404776))) (node (node (node (lf 10000375941) (lf 16912449615) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 14832853147) (lf 1144050110474928310)) (node (lf 14027202705) (lf 105565532897448) (lf 1859683) (lf 3309861)) (node (lf 120407060603027) (lf 57729259986953) (lf 128108608659657) (lf 16912539772)) (node (lf 25841275035683) (lf 62127843385361) (lf 140203907735727) (lf 12886392896))) (node (node (node (lf 9740061028098951421956) (lf 131956697071716) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 62126769446953) (lf 139103322218701) (lf 16980541660)) (node (lf 204821) (lf 35738356162593) (lf 486445941139456068) (lf 3211591)) (node (lf 6375612447) (lf 8560262142083443769480) (lf 7315742763) (lf 131951596797976)) (node (lf 8486322024707295297670) (lf 8265082710607389065360) (lf 508967238012370992) (lf 12885549120))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 69825364418591) (lf 140204243271902)) (node (lf 118207768879251) (lf 1614019) (lf 4353927054535982596134) (lf 3244381)) (node (lf 10625612834976808763408) (lf 1053962173398220994) (lf 13429734148749317144652) (lf 16107405424)) (node (lf 128105521160329) (lf 5503483924) (lf 1007699) (lf 14362894422)))) (node (node (node (node (lf 1597603) (lf 138551887888456) (lf 1597603) (lf 1597603)) (lf 130303739125925) (lf 123709622509721) (lf 1040503)) (node (lf 1695919) (lf 100617327796375) (lf 436900847076114464) (lf 3293455)) (node (lf 119309428007049) (lf 1630279) (lf 7047274537) (lf 1491079)) (node (lf 10773348921001831055364) (lf 647239) (lf 62129856929895) (lf 1409091))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 1810525) (lf 8523833451)) (node (lf 3422740499) (lf 12013887643) (lf 7181492323) (lf 3309863)) (node (lf 981871590655615122) (lf 468414498119122952) (lf 128108608430249) (lf 11543969816)) (node (lf 1324114368627269666) (lf 101553901350691461298487312) (lf 8855513644349823500462) (lf 1491023))) (node (node (node (lf 92918464454789) (lf 138553901154406) (lf 92918464454789) (lf 92918464454789)) (lf 11216124826914795094032) (lf 1135030266232520908) (lf 69827243663455)) (node (lf 85772108734610) (lf 4362469408) (lf 128108474425541) (lf 3342663)) (node (lf 3468267126628559306774) (lf 745551) (lf 16040943843) (lf 1409180)) (node (lf 26940786647049) (lf 712787) (lf 132507192107185) (lf 125357211287616))) (node (node (lf 112710479093893) (lf 132504104607889) (lf 140202833862875) (lf 3227907)) (node (lf 100615985488019) (lf 1613893) (lf 131407143297191) (lf 3318163)) (node (lf 2617548835) (lf 7315529805) (lf 139104396091627) (lf 12215189544)) (node (lf 8560118005452542083208) (lf 531476438915366982) (lf 679987) (lf 15302418532)))) (node (node (node (node (lf 2483101701) (lf 15033172047) (lf 2483101701) (lf 2483101701)) (lf 130303739076749) (lf 119311374549144) (lf 8523800663)) (node (lf 3288473609) (lf 1107986675685277846) (lf 123710025179345) (lf 3277079)) (node (lf 7969822186296669536392) (lf 12027736550504854511682) (lf 7047258185) (lf 13422878792)) (node (lf 95119098552453) (lf 1695943) (lf 69826572574767) (lf 1695916))) (node (node (node (lf 1237127) (lf 138552827412566) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 6510321741) (lf 68727664902236)) (node (lf 10403111059) (lf 1392794) (lf 15369789603) (lf 3326257)) (node (lf 86321998758028) (lf 110514274869385) (lf 132506789159081) (lf 13087473688)) (node (lf 100617059377319) (lf 132506252353741) (lf 62129856946281) (lf 15302312036))) (node (node (node (lf 110512261111941) (lf 139654889193596) (lf 110512261111941) (lf 110512261111941)) (lf 106114751783081) (lf 1135030266232406172) (lf 572024230805094462)) (node (lf 17044108140563) (lf 1581232) (lf 9003074085041039229092) (lf 3260747)) (node (lf 122056462254230) (lf 1679555) (lf 1941613) (lf 1597596)) (node (lf 468400752277356552) (lf 14698602707) (lf 1085498367919390896) (lf 139650862661696))) (node (node (lf 385041) (lf 417811) (lf 140202699612375) (lf 3293443)) (node (lf 7896026205551422750854) (lf 55530236715013) (lf 9076843046387410583718) (lf 3309933)) (node (lf 11208532131) (lf 14027432133) (lf 139104127639725) (lf 109962437656616)) (node (lf 11745468587) (lf 119311441748167) (lf 2007251) (lf 16107724912))))) (node (node (node (node (node (lf 1204357) (lf 13422420040) (lf 1204357) (lf 1204357)) (lf 15772016811) (lf 9076798002144061571270) (lf 1859795)) (node (lf 1216014783430770704) (lf 1466515) (lf 9371950412022486253726) (lf 3227913)) (node (lf 17593863929864) (lf 112713432342661) (lf 7047274597) (lf 3252619)) (node (lf 2751766563) (lf 15906480325) (lf 139104396091565) (lf 125355600674856))) (node (node (node (lf 10000343173) (lf 15436734566) (lf 10000343173) (lf 10000343173)) (lf 1062944631225090188) (lf 4501428942933745877018) (lf 16577781975)) (node (lf 9731940489) (lf 106115288719513) (lf 123709958095056) (lf 3244321)) (node (lf 87421711769747) (lf 1646665) (lf 62129453998121) (lf 15301927012)) (node (lf 1026913085091496068) (lf 62128917192781) (lf 132507192090855) (lf 16107536496))) (node (node (node (lf 22541666230281) (lf 138553498501216) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688745) (lf 139103322218715) (lf 139104664527069)) (node (lf 1677893651) (lf 1432179870104141854) (lf 55531981545509) (lf 3178821)) (node (lf 1302559) (lf 7969930299079227113608) (lf 1925227) (lf 123155503644696)) (node (lf 127005875364007) (lf 132505178546321) (lf 508967238281003088) (lf 12885450816))) (node (node (lf 7379454317793297612932) (lf 132503030833321) (lf 53332690001951) (lf 17114775790)) (node (lf 1252047977422446610) (lf 581699) (lf 1892455) (lf 3244369)) (node (lf 53328528744465) (lf 1794243) (lf 62129722662989) (lf 15033663584)) (node (lf 128105521160359) (lf 6241689621) (lf 974931) (lf 1597519)))) (node (node (node (node (lf 1335431) (lf 125357748158536) (lf 1335431) (lf 1335431)) (lf 97318390292621) (lf 9076798002144061472918) (lf 16980549861)) (node (lf 1302663) (lf 409620) (lf 53332689952801) (lf 3211535)) (node (lf 101715094462601) (lf 918844288368394372) (lf 62129454243913) (lf 1278087)) (node (lf 6778331173) (lf 8707854109071898083468) (lf 130307497500845) (lf 139649252048936))) (node (node (node (lf 11074117765) (lf 16913129596) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 14967070875) (lf 8523849851)) (node (lf 936845489248239752) (lf 105565532897432) (lf 6913040483) (lf 3211559)) (node (lf 14698127515) (lf 57729796874309) (lf 128108608659625) (lf 17046757502)) (node (lf 56627600613411) (lf 62128917192721) (lf 140203773485287) (lf 1491011))) (node (node (node (lf 9740205143287027277828) (lf 138553766936676) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 62125695639569) (lf 123709890863261) (lf 16980476124)) (node (lf 172037) (lf 4362584112) (lf 486445941139456036) (lf 3227975)) (node (lf 4228112407) (lf 8560262142083443753096) (lf 7449960547) (lf 138548666662936)) (node (lf 1384489) (lf 8855378520966094717072) (lf 508966138500743216) (lf 13893107776))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 105784551419033653416149022) (lf 3162371)) (node (lf 100615985504407) (lf 1630403) (lf 4353900032388126785574) (lf 3277149)) (node (lf 10625756950164884619280) (lf 1679437) (lf 13429788193594314408012) (lf 16912711804)) (node (lf 6789194545579406164104) (lf 50583038361620) (lf 1007667) (lf 15033172035)))) (node (node (node (node (lf 873787397950718084) (lf 139651399532616) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739125901) (lf 119311441666201) (lf 974951)) (node (lf 927837191354318982) (lf 135801968320663) (lf 53332622835744) (lf 3326223)) (node (lf 828746454143238280) (lf 56630687899719) (lf 57731273269289) (lf 12886007872)) (node (lf 95119098552483) (lf 778319) (lf 69826572574827) (lf 1597612))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 6510321755) (lf 8523833435)) (node (lf 10134659219) (lf 11946770586) (lf 6913024035) (lf 3326247)) (node (lf 121506572230805) (lf 468418346611163144) (lf 132506789388489) (lf 12215058456)) (node (lf 96218610196643) (lf 123709085556937) (lf 9372026984762365821102) (lf 1695926))) (node (node (node (lf 110510650499205) (lf 139653412798566) (lf 110510650499205) (lf 110510650499205)) (lf 97318524526761) (lf 1008927827197264028) (lf 69827243532351)) (node (lf 83572884127876) (lf 12953518256) (lf 130307766132933) (lf 3162443)) (node (lf 10671579287) (lf 876623) (lf 16040943787) (lf 1491100)) (node (lf 468400752277372964) (lf 745555) (lf 1085498367919587536) (lf 126456722931776))) (node (node (lf 112711552966797) (lf 8855301943827497287824) (lf 140202833862871) (lf 3252619)) (node (lf 118209782145171) (lf 5167980613) (lf 9076870068535266394310) (lf 3342687)) (node (lf 3422855203) (lf 6241755205) (lf 132507057873069) (lf 105564391079976)) (node (lf 8560118009301034123400) (lf 531476438915366934) (lf 549504032302579762) (lf 15435874371)))) (node (node (node (node (lf 4630585349) (lf 15034081376) (lf 4630585349) (lf 4630585349)) (lf 792728653582860428) (lf 123159866572952) (lf 7986798679)) (node (lf 5435957257) (lf 9076626847213796245654) (lf 123709890961617) (lf 3326231)) (node (lf 972878684850667656) (lf 127008023060679) (lf 7047258153) (lf 1105999)) (node (lf 125905692598437) (lf 1827023) (lf 69826438324327) (lf 14362706006))) (node (node (node (lf 1368199) (lf 139652339056726) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 8389402717) (lf 8389607532)) (node (lf 14161240211) (lf 11946770586) (lf 15772475619) (lf 3211583)) (node (lf 120956816408724) (lf 128107132035269) (lf 1080992019110461640) (lf 109961363914776)) (node (lf 127005338443943) (lf 123709085556881) (lf 62129856946257) (lf 15436529766))) (node (node (lf 92919001391241) (lf 132503030849705) (lf 1826911) (lf 572024230804963390)) (node (lf 47830836387863) (lf 12953518256) (lf 8707908163813707907236) (lf 3293515)) (node (lf 35736342749209) (lf 1794253) (lf 62129722712165) (lf 13423050824)) (node (lf 128104447402149) (lf 14430134419) (lf 1085498367650955440) (lf 13422362691))) (node (node (lf 647185) (lf 1499315) (lf 140202699612319) (lf 3326211)) (node (lf 1253401) (lf 6778626117) (lf 9076870068535266164902) (lf 3211631)) (node (lf 11476983971) (lf 14832771277) (lf 139104396091621) (lf 11274936360)) (node (lf 11611234467) (lf 122610110881991) (lf 2007219) (lf 16912449603))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4a51ec26905b928ee03182b105b128c631c835f1462190e21a80c30276265c1f581850bda190c1144a398c2a1f1251bc18f0f4528d65108790946327641af88e1146228ce1c58454946328a44ec835f11c211541c6813d145f240c1124a2d87460c541a44a2b885a0aea514c35b06c61152513c6190f7122361e3888c93f301b409e49ef93de27e2512c0af071a01b422d4a23819a1cc2189c2ed0625288613582dc943f00f401d89090e19287629885ab0bbd286e0c78924943316a42bb85dc91ef0af412c826911ed285e04b825905b92856066898694270f541f44a1191be0ae2470c42d027a01cc4704a0f8aca1912506c073141706741134a0980e604e446f82be940f080c15c4a058bda18f21f2c5f107ca1342501c0ed081528062ae84350c89137e0cf84b909bd27fe21a89d493fb036c48a48e5853a0a6c07788e493f706f414d49f98bbe17841c5855106d927de2868523102125b630a896c93eb036c1fb489b8c4e0c7c25c84f7081e164c44d49f38dae0b724f8c77b112e1d4a44ac8950a52144c3c449ef85da0bbc1a24895912a1df24f6c7110a521c724f5c3a1073e19aa4f4c2a705b50976137825c93cf0aac16d49e580be02ba439c36110e5278e1d0839b0bbd278613882dc93bf19044eec5ed07d1139627285fb09bd276e1ea83f893b30d741b3845488bb0dac22a4459837e16cc27c435f88ba0d7c22c493980ba24e24ebc5e9051d2756317864093a712e44da49d1886a26524e7c435139b03344ca49cb920e0a3a4e4c5570415271e0ff8182938b04ac09f49c384e6018c0fb49c187b611841fa49bf8c5e197a4dec06d028926ee485814493731c2433780028d931c1c36449b785ea0fa2343c7070d0d26d631085ab09ed26ce09f813d08560e3422a49b18bf226be2c28648935b103420783dd090926ae13182d8932b265414746e18dc20d624d4c18f0a3607724d3c0cd020d269606980d1002d268e032834a934312d425b8878933f10fc1f5499d8bda0faa4cdc2f912fd26661d48338932f0a444cac5f507d5264e0d581da93230c5c277486b84d2096404b425384a621ac043468f8d1e021a145c18f0515263e18b898d895e13aa4c5c077044d26260e0829a930f0f541f549858a5613724c1c3a90931260607b829e8db71b6c1ac497f895e13324bec0f3081925ee0d581d692f305a4081497789a217c41f6497585f2229a4b9c2f907e125c6079829c92df012c083496d8c2e215a4b5c0f312d30aa414e496780ee05124b2c0cd07d9258e17c84cc92c30334148495f84860b5a4aec53d0bc11b760dc829a8cf70d6433d86dc92b701dc11449598096041243ec60f097621f43244957861213824aac203044d254e0d081f509ba13841c3802b061d254629383a9066d253e25c8627063e14b427e494d899e17ac31f494b819a0a4a0d4c27f057506960d28009035125261c5855306d9251e05c8945885a04d24a1c26f12830aac16f493f8c0a188415c82bb040605642da866a927b021c16486c38d261c0c361493b8aca18fa49cc1a103e924de0d1819b002d24d62ba85d6926711cc498c3dd080d24be077809684bf097c04b492d8c5e18f2495c119080a0d1a36bc27504c2025a338c6710dae0d62494c0f3063e1032493c59908ca1982492c4af099d248e385867292430c9429a8320923f18bc31f491d8aa216dc11f82b89237027404d82d2923315242a784cc922f05642178484922b0f541fb4913866a027c1994911819a243e14786638bea0fb2330c6630bc61982486c5e90bde197a485c5ff00da23e2484c4190231241e2f7864091f323e4482c1fd0571240e0fe88f692031b641ac48ff88f619a247ec12902b923ee23b86230cd123e615d88f78252025a47ac12f06d923ce13f889291e3119432f48ef8bf21932476c3b7095523ae22888e987861064255417d83ee05f40fc48e7887e1262472c1bd012d238e133819f03f1238615d88df850e0a1400b48dd833207d246dc58d09b923662ae88d7886a192246ac2670b0e1782469c387070a1922468c1c103e9233e2d58666919b0aec2ff864c8da31a7438186d091970c7c313840c919313d433648c783720a0414f48c58c4a199a461c01711830bb4177834a917f06f4150c2990c0a0a8245ec1b905020a6212ec25d012d22ee1a6834b06fa0c4a45cc3c30bc122de311840a916b0c7c27e46a18e161a82459c51909a122c6458826304ce1f62458c79304e21e9a457c60f0b1a192a456c19f0a7607ca455c3c3069922a6257850709a1229e1ea83ec914b1df4407853910251ace38186b29147056409a48a18b36165444fc08706b21a3c38586d8913b12e429784f89137117c32d48998aba192a44bc44f08920db244ac5151021224e09482ba912301b411446978daa1a0604386810d2d223e0c2828c911b01b4057488b82fe0732321c55d0c85222621f8640910f0bd41f6488584e6017c0fb48838c4a19a2440c18f051921fe0b482d08cef17e43344675800619dc33a487d888e11341b6487b85fe21e600183590cea1c1c36d4877822e21d6061828e90e70dac22d487184860b3a33fc0030d0219fa437c0a110db021c12a886b8d1a1c2435c48698a0e147c40881c10ef9219e29981c103ed21961b4801690c72184425850d1099218628c850710a5217e3de85190f81) (q (ReplayFast.packedGroup 6 0xed2187c2ed061d0f3e1cd83ce879b0e6c1e643d187360f421e5c39b079503ee01e80fa81fb00f407e488b847a222a0e5c03f039516d61d085b4839300fc0e441cd807e0732242c39f09090f8e17883e2861b0bb4186431185da0c422dbc3a10b6d16e61d085b8890f0e7c2434483873e120a192c2ef06490c86177832086470bbc19140678076019a4e4c23f1391251e09b8946922f0e7c48b48f58e421c6c51f88f494eb0f1404b4a73895e13b2538c477094929be313831f09ed268e18f89a28d271a4c04349238006248c34c4a6d8c4a19b2535c27d04f6063433a46c38cba1724123865b0b92054c12782c78d860b1a4ebc0cd13ad29a605185cc94cf18042fc84e28ce719cc0014a6580aa07ba531c5990cb903a616e80e894c3147c292884c94bf164c2764a3d88be19b2517c43f0c7928462ff82b893e30be4199490385f2134a1f0c43f132d03a63ac87c90f5a28fc3e781390e2e03a41f08141025e0db4095814504fe1bfc06b803511f202b41c7821105711bfe38b80e902721f241f08902856f17cc26740e981d21eb438b87cf0f9204e43ac827f147e1bfc4f8807704260db409782b693e305140a080330256035a337c003032a19bc38486aa9193232415140e98eb21c5c3e787c9027203a246fc4cf111b17cc14840e981d2223448146ff91be223437f81450282087c097812b0aa6035c1b68027134b0e0405748df844208a40ff8073002e237c49fc12b05750f8610783e09207240c0a24937887e275212dc26d04b6025a481c0d101a6005c46f889783fe0ae2074c0e9112e240c03982131421240e5178140912f01b44de822501a2034c49b488d80e6085c50846ff8282240c10f40e9845201b407443e180e62842074c2290442256c03981fd03fe080c46f8097002e0db409480d101d20f8406046d980c2223235dc3c509451aa61ac85a30db21c2c37f436f88320f0c25143698d761c0c354413986d204e41b7879290e70a9c16b436f886a27a451a873482730da409c836f112d116e31580f905390dbe31c835f147a0b7412c826913d209ac131827f1456116c1b7887314b224fc3b848738c7228f4439835f086a1d6c3b0876d13e21cc406689a5125923fe31288fe94bb10a4334438d87160e341124a59807a00fc3978625054528962d685dc912f1d6409cc3690272296421a82dd04d6098c44b83a113d223145124a4581e6102244bca450e36225a522c2dd05b60a9c5224a5b84fe00f401f8298944b0e443f2882b10661d0c3c080cd144a24b252cc36902721f3c3e48897947e225a52ac065024128fe13f8a06945316a4333413986d204e451f8435145200f401f827f05320a8c153862b0e1a28543914a2984d218e451488f984fe23e2524c733031e1d2251fc2dd027128ee066828e944b15a44d2c5611349285e066899693b3063c426494981a6016408b41398c720da438b8138926f07fc00b413984fe28a44ec82b9057623e451581ff129204dc09c812b08aa005c1c2837f126e08340558038926f24dc1144a098b06139249bc02914490da61b487908c87295416e4369886a292449b8a3f0c8610d41b488090e3a1f843af8a211026282412c82691475282640487e1112e1c741018a09086a296410f855d0af6061431e880f0bd614642674369926e28fc321843506d200f438d872100761c3c44b820313aa1cbc15e82b9026e181408c849b0cd10da6510863906d228f44ff877105ba0964134893e934b265c1f5818d030e0f641eb887892c711b4235889e86d3288416e825904d20da44f5893f927e285a1b4c2dd144210d4207826904b2098c21a8963012e04a44d282bd05da0da400a82ef0ffa2014106820f0b6e0724317813d0c7a030c2b289870fea1fb42728a4f0a89296644b8203141208924b1c4350aba18f42f6862f07d2201417c88970af6214249bca3f0c8610d43e487cf0e2e1f2c3ac88970406282449b82270aba15dc2bd863d0fb21f542f5852312c524de38b87c9030a265c061813d025624dc3ea851d05f2295e1f283e8947f28fc3c84951862a254252ac2610dae04a415e82bb0c0a0a144e48666949719b42c985c69483292c043432989220ca41fa4a3f8f5a28fc1318a4114a70ac416d4a418e2a2902528c6230cd9293e25c86270a01290631c826904b22902526c08702da292e34687090d45287e2c1819f09c9190e3d68643143e10d4524ca350e6d29161348259012e04a415e8203041e225c09e80130016035a51ac0cd1395287e3c88a1f086a28d420c82dd148e09a412c870f012e24fc4ea8770943f10645238a3505ba096413480ff086a287c04b8a45127f24fc47f4a1f8e36287a522c097148a2692523c39f073612a250fca1f112e04dc10182bc881f275441944098812180c2074a4593aa2012521c627063e103a51ec35b06c6116a321c7ad146a28f43218790946303341f546438c8610d431c835f145227641938a3104b21c5451dc09702520af415d820d0422083c30485ff11be04f400c80350186138c4cb83eb07e217b417483d70c7a132c1bc884d10420c0c2b086710d8d28c632187151461190e31c835f04d201b451d8643027a02bc216837f08a928f63c887ad147a28fc12c87150c72290651489d906be025c4d2c129057a07fc10789a5027928fe16e87ac8d871b0c04346938e06) (ReplayFast.packedGroup 6 0xf0c209894f063e071427b834d12660d142d3802b05da0c140094b6987b20fb25b3c14902a2124a5b2c959029225ba5b1c5f109dd2d8636d84b30ce92d7e3ad889e96bb09ac0744b5b848a0b0c1674b5980e605125abc6290982071427c4b55846e227a37ec301032225da2b6c1870ce50d662b683590df92d4e1eb83e896a3092c5a7c16505a92d362cb865c9697110c2b4863c96930e4c1cb8490968f0ba417283e8968b0e4c1cc85c6831312cc0c44b43897214b426e4b4195de227a59fc79b0f2a227a443c0c3110d2cf60b2867c967701cc01c4b3983ba05d40ed4b37836a076a59ac077071d2b5e5668ad70ace1a5206ec0c701ba040a599c5670abe132c370867f07b2031c1f64b318b26156a597c82f002a002c0098796965b183c2bf8648952f2ca454b4b2b8b0e16445934b298afe162c593c82b002a002c0098016952f21344118585002a002c54b4b018b0e2c02592c61912292c8e1e184a696431e9c2bf87a2963f090c16e4b1d81b60a7258dc24d0f252c660c788de962f07b436d41898312133a58ac14f02052c3e13d827d031a2c3a589c0cd1623063c1494b0f8cea2ae2586c1691617093416a4b09849a0b3a33dc6ef0cf500760eb801d03b52c1e02581d8960b10dc2494b0387260e642e64b018b1a213257fc2f105e6183257ec247046608dc0eb84cb0b912bee1c98397092d2be618188a695ef0e9c21e84908ddf0fac1bb83ec8cf719ec37784448dd72b8c34686930dd61bcc23783d5114e0fac1bb844495eb0094579c6730d5d2bc6571846e95df0ba417283ec95db1eac4288aeb8b1a2ba6307865095cf1bc42374ae582be05440814ae387ae108c1f54ae188ca039a213c3d7086e118c2134adf87aa0f6449180e695bb1a3434786c70ce60f641f583ed06ee0c0a56dc14b029a197a0b8ca4102e12b661cc83970cb52b5e56684d305fe1a5256ac2f500712b463c08ad095a7159c36d4ad18016005400987028dd31ba41d94acf8b32186c32d4acd8abe12c42674acb87ae10dc1f54ac98b9a123c3304ac7860a14b426d46e98d3e1ba2562c5790ca12b0e0d58ac181b60a8a549c7cf15252a360058a8c957f0ef42f04abd85ea0e8c1a44abb88d2039a55cc2c3058a19f255bc4af0a16133a338c3b30ce21b8a55ac0db02092ace2a885b4956305a43b34aaf8f6e005400580130ef52ab627b84fd048216da555c0c9019e21e2554c2f909a12a9e21b843d0dc12a962c985c891e318744784a638c36298a551c67d0d9e0c6a550c4af09dd2a7e29082f912ed2a762c3864e953715743274a998f3a1e9c2c28a8f80162a3a54bc0130e112a561ec83ea95270054009800b0eb92a46204840b00820f741ef801505e12a3e00980150df12a3600a80130e152a2e22f86688d2f0e5434b831c9513138426e8387061d2a1e31085af09ed2a16420851f0f092a0e0ab80bd01f92a06036821e94ff0f242554a7d8492158444f4a7b8792178237bc62f137e0b441678641029a108c23780a10d021bda53cc27f03fe065c0dc81830c020a6a53bc2a712820b5c12c886b01de0a624a0c26312810a6613f8299053a18a415c81ff039527be1438a07002504ce09984730865278e204840b0c4e0c8a490c4bb0c190b0613f82c092030a1c1428366911701841e380ae900b085c10a8038900304bc0d441ed84f609f433a41e983d207b414d47fd84fe0ae23fcc60505751fd63c385650f151fc604b812905791fb63a9818f0ed113ee27d860109fd1fa60fe81ff0dbe025a3f3c9b90cea1aac36d856b03291f86112821f0aee160c00a800b034d1f263e7820300161f3c0ff820300261d7200bc72b002d1ec639287e08f2f1cb43e4473d8e1a1cf23bdc7150f611d7638b87968e271c8c3bd470f8e521d72385c70f0e151c2639387088e0f1cbc38347038e221c0a37cc7130df11bd638e86f48e3f0e74490436d8e420db2362c71f0d890bbe02082ee85c71c64171471b807e222a192c39d06490c861ce832086470e7419146df8e421b7a18ec39506390c6e1ca831a86330e5418c431d85ce0c7218dc2e706350c66173831886db1c6c1b64015802a0db2005c00b06d9004e009836c802f1ff400b47e18fe2005a3e4c801002d1cf639e80168f631ec400b47978f92005a3bdc7ed002d1d763fc80168e171d7400b47098fea005a383c805002d1c0e3bd80168df31e5c00b46f58fc2005a36fc7e9002d1b163f3801686cf0d9c00b42ef85de005a171c2e3002d0bc6178801686bb0d7400b42ed85da005a179c2f3002d1af636286bc8d6f1b1435b469f8d8a1a7a345c6c50d150d6637a8358810f1bd404340038dea000a344c6f50d111b4e37a86d28cf31c0c33c46b18e0e1ac234dc7070d351b3e38386ce8d2b1c2c48046738e1619ca348c70b0df11a36384868c86b31b7c1ac40878d2a021a346c68d010d19f63488086800719f400146798cf2000a44dc52d113523861b388e08c87288432148e5855223924d0c9e313dd254e00589528d530e64354491d85d62682460c3a1123922ee46088ba90fb0bcc43e49c38a7a270a22cc62108b1137e29784de92ab15f44aa49258a0e2492490c2ef1241241613f890491c714e447148698a3a21a22d2c3990b490ece1c983b286070b9418145a38732168a237c39708dd11c61cb847087630e4c1d843b58726))) (q (ReplayFast.packedGroup 6 0x1ef42a3843504d616ec3d782e1132a033c066873705561dd40c78bf30a3e134426782ff181931ce325838b18e531fe165813898fb061463dc435142d31e60fe821e98ef04bc15d45538aa60ae2466c44b025e233263ac5ff057531ce2258575155d280e1ef8a0298e306340c386748393188427d84f70982231460181c898df16042b98b2e98db1a2c36a4c6b854e0a72634c477082a1292520ca4102dd319e14284c1032e271a5c9cb93054531962c48577165d318e10185770b4e156a630c12f08652db63038b6c98bf14642e64c438b0e1eaa5f3c26717cd2b7e1748ade925318ac4944bc1807e010427d46c395b21b0a5bbc25117812b765778adc82af055c5bb46eb872e1baa1d3cb03074d2bf628d8afc8c3b18746214bbd87322ef24b1c39712c529d65238a74988b187432d4ba18c3e2e82615c1a1185522d615288b496bf0a9416d4a1b8a22286a235c63708d529e63b08b5e92a70aa453c49399272254a494c417125130662978c18931f14144c74be98b122fa25bac52d16e9299631988e69337099453242958c0a0a52284c509133503ee29d80fa985f14ec6174be58c462f924bec62b12f9261625c8984884f18dc2134ac789722b1a099c3df02652a665948a98930318ac4c04bed8c5631125f5c53117d52cae2bf8bec958b183c5624b298afa2caa590c57916512c065808b20950f12fc5434a8f8f3a2a3a38fc0410e3d0c960208324864701041914c5d828a04fc039812b0e0d315e419800b18ad2e0620c8b8098b705fc0e54c59886a0fa2554c4af0a122aa215fc203057d0bf617e819309a1315e419801500261c1a106c06b00520834057450f8a1e0c5c5d0cba107f1315630085f909b930ae29d830901f630ac2724c53838218a45cb4c5184fe0a6a532c19d14c9313e31580bc916b18a40e08535189e22d249cc53b1271313e304860113112e5e2978b96989b15e43254c4b85ea0cca607c18b181d0a56305829508210c86020832093f709fc4fd4c4984fe06a405e829c988f114c3274c178a1e166460b4aa18a122a82622c3df01ee10421d5c3ab02d612624c8c509095e2642621c46511e217b41fa4c418c5e196a61fc0db13b530f61f1860c987703dc3cb4c39807a00fc14f4c3783e200a40fb4c3584ca0154619c19d03f11b7614086dc96c72d8c1fc40fb80ba0c241a440bd817a03ea618c61b0586168432e4c2f80ba30b60d081f898570e041e846bd8d7a1b82614c5ad0ccd309e2578505099d30961d0839f0cc9308e257850509d90fbe03281f882af0ba417283ee81f7055c07d4c2188ea19a260fc281038a0a7a60ec11b004e047a015c02b0625306e14082ee911b148444649818506260260cc4b90342066417784fc951b1d8c5464c17862e187423284eb0bd6196a27fc6270a6a0c7c27f4c15933a18f2609c6310ac618fa608c3ed0be21332607c4cb16660f5c1f64c0d8ade1bec605c1ed051930261d4849096c312c45b04c038c42300a603c4350c9d24be314892e980b2fcc2674c038b66199a468c2a911a1300604e893c97ff0aa4077811e97fb0aa44334bfb8d6219f25fcc2f9121d2fde118822d09d92fd60e0862905520a6a5f9c5f311012fc614685f309a12fbe0c5867497db14ac25c84db8c1e136a4d7c453135d2fae2d384bf14dd2fa6133895a96eb12e44a78b7514dd2f9e2c1819f09be08a4018c03107120c3a5ccc60f1731027e04e809f0b9d274e29589d297a32f4431f4be588ee19925f1c5ab0c42199a5f0c09f0136125a502ca0507d12f7e13385d897bb062c1464a7d84a215a453e4bdb8de211c25ecc37d061d2f5e1e983e897ab10e4319864097a7092c0b582d496f7117c5bd4bd18bd613325e7c68f0cfa19cc0f680c5051d2f3615b828c9437159450d4bad975a1332446c2f911192f2e0d584f29793063c2694bc78a36063c0eb4bc58d1e06340c3827d0ce511ae235861d0b32196a5e1c2c3058a227a5dfc561177d2f061248a7d113e2efe318863e977b16742cb889e97770a4c535828e97730f54066899e976f06ac27843ad80920eb45d94bb58b361732058c0b101c52ece2878317066d2ec6282861b0b3226324c7c61d0b32263a5d7c2d50b9e05941d84bad8bd618f25d5c2810c5207141514ba98752125a5d3c40d135a182c22d4b9d973a136a5d1c63517452b4e1ea83f48abf157c5694ba5816a038a5d1c637113d2e862f884ea973f12fc3064ab7831e2ada555c437087a2aaa5cec037061d2e6e18b84ea8a4f0c0c33f86ca81b30ea429385cc81ab035400380d8911b03344464b998afe192a5bdcb7b0cc92e5e25c84fc972b058c1684b938482199a5c8c3b9071d2e2611e8b88971f00944b24b8d83260a4244bc285112d2e2e143893e971305fc105425f84e6097a5c3c27f053922360c7888d17052e1636786da9707063c2684b8187860d3a53ac4a5095611ec53a492f854e0a6c14e81c7125d2dfe140828305d92df63128a288b6316c43334b7b8b2613aa5bcc61d08ca196a5bbc3f115960bdc44f4b75848207225b9c4cd0be20fa2473c43b0c81232e07b83df119522861d7816711cd0e9e2e785c9075e0e9c4504101887e0f5430e8465133e0fdc08084928687129c1a184a496e307b455c82ce96df10fc51a4b6d8bfa136a5b5c6130c2a18644b68a390e5e20cc40b883f0972) (q (ReplayFast.packedGroup 6 0xa3c149808d0f6e05dc13e802514da19d455c883280f31d8c06480cd073e0e8403c882a811b05ac12882d480f31d0c061840f06b607ac3e7882f012a02341b287b704fe0ae414a82d50c5a207c3f484510416051400480788c5b0b141c8846502d62c9455c869b01610a5620787b704fe0ae41628743105e1ba41c882510f3a2ae43f4869b103e038c66c41eb852a1ba44f588330bf2103c417864b0aba07ac31388270a1a166458f85c883d727ac049839d07420b6c16e82a503d6078427d862c989306ac611c0db0541291e1d485cc852b1edc3748ca71066024c1528cb3104e166428686dd073a0e6c1cf8cb90356308c27684f1104617ac2f88acf148e1d0c6248bed052a1b7c14e80fb01b62024066896506560412624c093054a3122523c093054a32cc4138ca7106632ec40d8465062e207c4048419148d32ee1ce839f01e60a546354cb981260a946284cb381260e741d081c1053618242804ca384c603a23c0c2a50541024e0498780938b0c5c1fa436381860d8c1b2835b086a27145464a6b8ad21912390c0730285024e04987b6849f061c43c40938352024c1b1835b06ca2a32049c12b073e0e8412780931055093e3ce812b049e1c8444b86de8e430b2c535807301a604e40a2409394d61ba40e785bb0e420254049808d04ee247c2ae856510461e746618cba849f29ac6518a6b1966093c4f5883299671ba43ce856510460d8c1b2835b19a6330a127c6530f3a093c44b81cf14d61ba466a8743197202540e5862f104e298c56781530b32185414787430dd214940e782790be613b43db8233189e0a8c15980db059604140238cb299ab03343a14cb994d61ba42b288230aba299c556c2f51221093e3a1824f0c521eda127ca6b0dd2159441184b909ce15842b48525106618bc30a85bb0fca0e741b283a10a022ab40d5852d1012012c0ed824f048e17042e2865d0cb60cdc0a989630d2d29ae53587b6993f0e741cf8cb894d729ac3ce4c4f8536313c1504a6b94d61f3c417827f193e17e43078823031e33544a5874299ab1ba429282a7053606ac4af81d6993f29ac3e7882f07420e7c33588330c2a09fc15d81cf06c60254049839b19aa04d464f881f19ae1d0c153829901b603cc40d8cd988ca245266bc9cf105e1ba4292865115d615744118c05831e301266ac27f05760d8c1b2835b19a704ac5464c95886a261a535c82f19aa1edc6698ca710661f941c88b51157228ec5358c948fd31c84049808d08a22e2c66687e899a70d941b1835b194e20cc66984890dd20934292839d07420b5466b809b01462a340ed85cd0b9e11440d585990aba209c32886290bf6140266bc2c505860e445204bfb97f606d266acb090dd1334e374824d059e329c41986e9103e09343f2839105aa05ac55c8c9519a3063463881ed199f03241474ccd80e6034c0a24ccb8bda2b3a664cc710db5331e06d83fa998b29ac4a54cbd831e077265ac0eb053d32a62f584ec994b06c40ed49718c5625c2374c40f105e1ba4652836306ca0d6c5468c7b88a2193a415c66b10651ba6415840f0f3a1edc4178ca5073a0e7c65e81850dd22fb43158cc3104632d4328843518f61d0c079841108120f4c20b8ca907d132d640f8cb501b603cc3a18979819a25e2661c1a303361b7a374ccbd103e329c419881b08ca330c24981690dd1330e13f872106c6024c046836506b610d454682b91716084c3f48cc18066051264ac7e50722325455c46e9903e206c2328185092605ac0b186e90bea0a32374c491030a30941fb8997142602c41b883290dd132f640f8ca71066329465e881b08ca192c327860f086a208c24984911426261c1ea8b25146205ac0b182f905fe1ba40584cbb844232ec1144cbd873e0e745f6827f194a1c841b18093011a0ae415d87e9026a01cc114824305aa192c0b48cb501e61d0a65dc0730fd1103e2078cbb197932fe0678292997710d465d4cbd903e10fc207c9eb081d32ee1cd839f094d1a060b58680997303cc2084c0d833a303265bc7210126023436f87e9032e088265ac39d073e17e42fe841099670e44163482b8f3a1f3c652882b07360e8413585dc83b308b40ec4cb18bf2192a657c2a7195b18ac0798b86984b184c30a8c25106532ae0c7894c99530be44044ca78c4a3092652c36306ca2a64417855d194727ac48f88329943114c2258014993f11442534c9d8c1e193264dc4351461326621f8644992f1d345b78844992b0a3414980cf03d9324e0c7884a987b1a9c0b74011802230f2648c629038a2eac085829a991f2d1c064867295932b241694923819e032449180b098cf06ec63349d993b21e2a646c785049a2112285c57b0a151f8611285890fc1142e2c780148a0b1414285884b0a222132285c50b0a36214a282c7870f1614143c44c8b8c960e2c3264c898bc618fa22ec36108b9321e2c68650981f03345c68c0f0521031e0638a94990b1abc0da47f1926e1f0a155c2ab05961fc41358a9d01d21f0a3f8c7f104eb09d416e49f38a3a0be460847f193e60aac38a87b70fe20b72641c43f1395320609781408fe31b5c13081290fe20504016807906c2082c14282ba93e71c543db89f3055631fe094813e98e715d43274c0d80e608a2382c65f046e196a043c0870e090b8610382b8855731fc3c887c318e6112c2298aaf0c1e) (ReplayFast.packedGroup 6 0x15fc1e64405839e275c2028b6b94923282202c9d7039e0acc202873894732c2c584856d02961b34352831d02de028c0248336880b275c39b86190e8a0024309845b0e9a16ac4e98405170d116e4eb87370c321d1430a8613049a1494398827f170e296414d845b01ee06ac0e381c503ae076c04b873d030a010c0348735147e0aec097800b0b1e0c2c4ad8039015a251c1c740098c2a275c3a88619107e28e4079861300120a9c5c349ad82722172004c6150c3220fc4eb87511472184c693885b11a61e3c0048417082a205c4248d2b1a5a25f625c852b0c1e337414081c50c1a0ff427e48d381e633e2004c615001226b442843a18db21e72004c6151a4e216c4eb87510c3220fc51c80f30c2612e42958cf90f1e34a44248b6b064e14a4004885d0c2a275c3a88619107e28e407985e30bd20a3c43e80c30bfa0464320897d00860f9c1d040099656183c66e88d300120c3a694c6150c3220fc51c86131a5615fc3078cdd130a066c3d54cdd89721cbc2bf8b2b0c1e261401b870716fe3372693c61513ae1d4430c883f147203cc67c878f1a52105c20a8817109234ac6938d2d8a422142695c6151a262172694c6150fba093469488510c2a275c3a88619107e28e4079828b0186046402189a89a53185441888030bc617a4693885d19420a3c0648c711a31349e30a88af0f5528761e38a1c9a4b31c417b86da81570b7c33480ab1a47120404b4d21861e01dc1c281449a3f0e1422a4d1d886a2d62290c18f0a412f7e2998bde879b12e42958b2b14de175c2ec88d3015a0f3268dc0d31675236e307819f11b53466320843b1a15345e009873c9a2b002c00980150e1131864708c6092d71d4c4b587729a27178c4444d1183820aa468280970c12343e2d984f88db309b436c49ef8b5614ac2bf89ef0bae02b42ec4baf93a615fc595832106762eba686c58d09c5342e2f18bbf16961b6a684c0d315fd341e0e284fc9a0b30e440448dd83722372681c1a100d200e22b6c5e9051e0a3401080c90ad934060698053024133fe030812099fb018404b4cf399e61e3267dc4830cd9036612680d887371ef43e1839b0f8133e615481c1054133de29789388a4317942904cf581a21d72679c5e5109e20540c7852185f214842684cf1937a1e72623c591188d33be23e866889f3140438f84f899db148c199488f911e07ba675c44b08a62aba674c03f18a1339e2bc84e299cb185c30c883890fb178c2f4828d10fa18fa202c40514d9338e0978cc299c309fc1514cdf8382306c5cb4cdd87be183260dc2831835336e18e833299af104c2544cd58c1e11346334cd38016004c00a87129987004c00580150f6132ee3f6828c997326b44254cb78c3232ce2f48a76994f16ac4624ca18bd20a3264fc013002a3226005870e98cf162c3244c258b5e23120e4c31f0b5614c40e44be58b562f925fdc3211072274c41d4bdd83b608cc5fd4baf8b5614c42eb49b58a6226d25d3c0150de92c7e13f860c952314a4292881294ef220441b4a51807a010420649ef8cd2199c24089eb8b5a025a4ddc88d109d26b62f4888092ff2124228877092d7112c2be8ad092771574448487d830a21f2497c1ab0541242e05e82ba91f316ac27c48f7946e1dca472c2870f6121f62ae84dc90d71574644407980f2328212ec07904b9142e03c850a8fc301e43f0483380f22e9a417c079125d097e03c825e801701e4005401380f2004a415c07913dd209e03c886a904701e4548481f80f223da00ac0790029206e03c8a768c8701e4321480980f2239212dc07904b51fa603c89ac8fcb01e44dd46d780f21b5a3e7c07912151ede03c887c8f3b01e447c409780f2025a3b1c91708151d0e03b821f071a3302374c58f0dd10d3e02b830707760d3a374c1a30616139236fc4bf18c50a2e2f4828a8c5b036c5c3440f8a36133a1d0c31506690e7e29883c306890e7658087a90b0621621cdc5e312750e4641b858d0f3d0dce2498373092d0d8e06d81eb84fe0a7a04ac2f912c901e661280788127016401c407983d61f3c0498079103602541b1883305860b143db82950e86033437487e507220d9651d894b0bea05dc1f68025179e09445a74363873e0e8452842958c5609fc4b5409580f2206c0f587cf0dd21e7416782d104a209243db862b052a208c28c8095019a0e6c3a18763193e0d8c5eb40958dd214641d0839f0f6e29b441981eb0f9e0b3c14780950bde17cc32e85c109990a561b2879c80f3103c0f587cf0dd220bc1ea8079052a1d8c1ce83e9086a1e7457588230a320d8e207882f086a2bac41180c301260b3c1218363028a01cc36f8cb718ce15744bf8826873b0a540f587cf0dd20b3c168825104921e741cd836510450e6e17a80cd0e86032406780930fca0e741c8839b05f2202403283470832207c0b1868f0cfa19cc0f68bdc86cb103c457882e86b70944169429587aa0fb404ac1eb0f9e1ba43f28391073e0e841478293059e0b443db85ef02ee09f40128251049229b433a867d15b620ca03cc3d5081e07ac3e7882f00f20fac1f68435012a1e7444b8aeb10460a5436f8b8b0ec50a561ea83ed05f21ba428c86ef103e20241cd839d05ea024c02e834708321d0c00c86e90fca0e441cf83a1051e0a4c3db81ed099629b43738833175e094455c40958dd21f941c8839f0742)))) (q (q (ReplayFast.packedGroup 6 0x3cc67c878b0c32185c4eb85e90c2612e4307834f0efa148c1d4828f019e0234146812d030a0bd41f384e30922157422f8a4a869f105c1a7456d879a148630c80ab0f06070415480090c2633e452d86dd01d603bc3898d1113361e7a1e6c0ab13ae1ccc1e6850b8e720a944d58734879b275c05587330e8e18643a2873b001218542f4861317c61d341e687490a320a3c06780c9011a0a340c2818b0e6a26e4341804d0a161cfc17c89988a17070418f84ff0a6a16cc27e86090982296415180f701f21cf404b805d04ca07ca1e6c4b90a5e236c39a412d86660ce418e8c6d009902ae28580ab025a00241e682cb13ae289c39b87c3082a04e4538450b825a00244eb8619079a27a447d874488b7111c55743cd81562f041e6812d0012184c153845b01e631ac150860b0356329c4948a910bd20a3c06181170086257c0ed445b8c3202ac41e8d1310690f364eb80ab067b1d3c68987468517183c1e640ab8bd20cf414580ab1a4e0ffe4578790815700240968c030bd2184c07982a714b602ac43b428b867a0024601861513ae184c39b8c250cd233bc240839d191617fc3078a590e92025c14580c30e62114c0378144873b002c00a8d16867b04b430c89d7144e27a43a2412d80120cf447d839d0fa604b468987da825b0e7419e812d13ae1ce420b87cb07fe14843ea43ff873a0cf409689d70e72105c3e585290fa61f1c30c86170bd212e4307828d0ada2f740c287930d9a0ea42c6831d1896138a1cec33d025a073c1ce83ff0d2e142c20b8d1319e50ffe1ce8bc1073a0cf409686190c2e178c2f4845b082e0ffc40e87ef108e2034294828f01920a342b6863f0c8231c436686e506f610ec1f38d0b063a0ccc48983b487ff04b41ce845b067a105c004886b1a2621642d589d307fe29b2435c615049a1494585816302d62c246898b03102a1a9606c82371279179e5858b09011a03645df816316a9116e25c833d025a073c00489d70566107c22d831f136a1d32202c08d113d0e7619e812d080a142c2f3841707391a5e4eb87471082105c290880c8bcf10140e786150bd20a3c061828d031e28dc65d827f147e225c15d8b8b14b23164384450b839e275c5b544058c1e12e426180090c720cf409685e70bd2184c202841713da0a340c289ef0bd20a340c3818d030a0a3c30786190c2e275c5858b090296032428587ef0f4220342b6858d0d9a1a94271831d02de0bd4489450b849a2c0c307808d0d2e0ea406c8a510a151a5e3ef89b90ce61a0c347804f0466076a285c4e3046e0bd434b8332880b183c09689d70bd20a340c287350b1a2d0c20f439d8f7a14843d9433d825a002430c861713ae1f443a287eb067a122420c880b0a52148441b8a3917f50cf630c85e91a5229da19dc453137904b600486190c2610141ce812d0fa20cec3d6412d873a10142f48cb3067a349c004812d039e03cc5f28ca1031e27643f98c84867b184c004840519660e7409681cf0c32185c2f185e9067a1ebc15687c319421e440c681870a161ecc294828f01860324090867f0c82010c36a83e7063a0cd2285c31f16ea21ac499850a90d711dc18f852d1266101c5438b6d060a2aba19ec613001204b419dc47701e622dc204860b119104b630c85e9107a29dc30c85e30bd21d943f588190012185c6508185031a061c3cf812d17f60a3c06486751a3104b65138619067a04b4224844f19a504b6513833d0a5a12e430c861310d62d0c27285fd060a0c24669847509460cec27e81c5086604b4389433d8a5a16bc543857b16ae1394184833d05de03ac068890899670e7420280090c2632cc23b86650b5e32dc0798c69088e11345574cb788ee22dc1ee8c69089a002c4114cb38c3232cc30c88af0f3d2f065e087ba873b32dc1ce84050bd234b46934d3185720aec0fe8129012d34b607981cf0c2a17a4146818f0fda1e8c13f889714b22e2c69687089a5f034c08c4d2791021ef265bc39d196d3166678812f12a3114c005439d8bc60e743e9895111121f6a4a8cd29073a1f4c00484050f5a0d3c3e587ad01e625445eecb990fb1254630785290bce0ea45288651086a0fac24880c308be0464204804312a129462ae858d1636173a1cec39d0f7629445e0cd130f85294625c85e70bd2183c14681850f22163457584e3136f10d44db439d9a5212e420280090bc617a430980f318b20d3c1ce880d0fde211c6428529108a0a3c2d5852b13a621f45e083150bfa190431f840b0f420f9c2ae848104b6349a1cec00918b203cc26186170bd2184c5ee8d2f0bfa29442058481051a344c0c2839d0f5221643b7825b11221e72697c4c30bd20a346898185073a261442c434f81e60c7c49488cb0a5a253c5218a8707ba00fc0e381c509020bc404b834f0015316607980090c1e31643f78c85108a16ac1e64c858c2e17a41268525051e030c08c8043161215b459c81db0466321262cc60f0c7203cc25c84c30c2e179c2f48bdd051a06144f7c39d130a138c3d382f518b22baa4f6c1cf152227b44f74bdd849a1494585828f02c605ac061811900862c245818b3917b934b63ce8d2b81a6014c08c4d298c321f4441a8d291a2620f2694c0090c3234a45d7883a9a53183c30c8819098618542f48b0b02c605ac584828d127a06141c88237168603644054d278bb633761d18332879b) (q (ReplayFast.packedGroup 6 0x1d6402487d30fba1f1c3e684e701fe03943e584170fa211944da8b2506361b3436a869f016a05240a789ab10f9039602487d30fba1ddc49b87db0f8e1f3419385290d2e106c3ea862901e609fc25c860f0c1a0f7c1fe80e5007e071417880d302a9039630784b9149e04b427e404981ca012219dc24b1571012642487670f0a2d6c40e862909ce03fc024841b106a0c9c19d82d505a2092c1628ab913661a6c05a89da86772d6c3f7881d09ce03fc2d18a4101320cea35ac0cf0ce90cee392879d0f41012639287850fde207407f83f301e6105c406804905aa1e8444b827f053a044c19d87e10ec6275468e87b086771c9419d879c809314a45ad85a31482092c02480a31672076c19b81b5063a1b4c35a45a396b60b140a68adb161219844868635051e0a342d180c918e21c0219dc27f057628fc14e812f02260cec661487d89260dcc21b869481cb039420b832709ce03fc43e87710da32764368876490fb039420b832709ce03fc43e89a3100620c43c7885d087e22244e589df120e1914318863313db03241bc8cc90519268e4ec89a2880b10e42208549080a1aa24d1c9370da220f243ec0e5082e268c397878f10fa2c2c42d83a10f5521f60b1816b0f561cbc418887d0f3a183c36c885114c2216c0c78bf309a22c2457e893c9347276420b832709ce03fc4d187830da311944da8b2506361b4405a49d9858a2e5205ac0b101c602d414749a396b6105c19384e713b20b54168824b058a26cc4d189b50f3d27665ad832702c605ac4d989b513af25f43cf49b588ca2b4a4d9c395154526ae31a88f0934709fc20b862912fa1194592849301b610d4151829d007e044c3f2887c92fb09fc15d812f147e311c66949738b22193a499c89710761b643ce800d000a1c4a2a7c2e70c3a1faa1b8c46511e2187450984910c6a18dc18d837117090b8e2498373086e1a5431a8b7911e2153c1628ba50bed039607282e311931dc42f3c9370edd0b8e072875f0ea61d6c3b085290d2e1da44578754834b08cc49e40e58836039440188310f1e205c294869710a2069442e8889087e277c32286310c660bdc2f38358834b18a4307897d10b6192c1d48a5081cb106c07981a501ca044c4af896c81cb069407285ff1192045449941a581ca18a420d80f30bfe17f444981a502260344069895f18720bbc1b38485082106960798bab01e6183c5c581a50e121bd438182e30d8a178e28f8696834b183c2ff80050bd201a42f18145034a24262258453147e002a072c41b01e6039408980d101a624224b6c93710d5257e3148c1e921318a413f81eb1872071457f40e5921204540728933883603cc5d58763083603cc13f89370ffe20b439687970bd2006404c8069028a04f42168455070a0dfc01c80af030a090c5b8828c9263114c03a814481cb106c07983f317162eac072412d8a5604b234bc18f05f2134425f8a9f096212cc55544bf85f2295c4b9415584fe00142f48069028a10d42258453001612fc34b8c4d034a318c101857d025a156a072c27f0c5203fc4988b5b126617bc13d827d15b2257c00280190bd202640348145027a10d40918b470ce607b434c868f15720394234816302a9257e57f803f054524ce13f828d030a063c49980050bd201a42f18145097210d434b49338df21c2469084b91a1924c613f86290efe1de43be8703000a00642f48069028a04f421a844b08a6048c56884270a8e12fc5cf869707a606141f4828d05ee2c5a464c41b01e62322484c41b01e609fc464c629053922de38286a90cb51f8644b886b048609343f0885890fb09fc31488970f3a21f40688d0890fb01b444b89bd027a112c229812b07c62bfc5cf800a90ef014c04b486b81a2034c3cb47e1912e1d8c3cb8073028a04f4097845514661f841bf8229041a1e7242fc0d101a61c4a3b1c27f01d604ac4d980c08d2f18a430685e907a6014c0348ad507d117a60e385e59126025a2f1c05300d2051401c84530619071e31481c70545116e1ef80f70182245c5f6439b85060f7c07b876301810df62608d06825b230432540098012185c096884312da23ec672412d8012339430b87bf13ae1d2c0798613025a0d3e1548b86825b002430b87891972002430b85e3025a222442a412d8012185c055c8af0f490026004812d069e289c5f287c1069e002451389d70e6e04b42dd80ab07361d5c2288c6881570d3c3098009144e275c39b80ab0eea0df43d98523025a105423b85e30bd212e4297845b0f860a3c43e85fd0c82101c21a83e7062a3374251445b88ee199466a8c690b5e116a1a7c613025a0d3c004852188ee19a219ec12b018104b619e812d17810cf6290834f11a604b44eb833c8a4304b405585e30f1a22243c243cd866a244c026434f93ae18642908744825b0d3c3098009144e275c39b80ab0eea1c5409687ad1806250c6918668825b0d3c3dd86130012289c4eb873701561dd41be87b30c32185c2f28be3079a1f043de885f02590df620b831f00ca14d44d18a87069a0df4557847d12610f3625c852f11b61e421a7c3cd13d20d3a2b6c5ff0c12070467b8cde869f0f342b680f30156002430c861713ae179467c8be30eee1e2c3c2834f0f0e146434b877d025b0ea417e808d05f204b234bc0f3175633e4055841711961c0c02d8d2f0ea50d3e055800917c6) (ReplayFast.packedGroup 6 0x6ac12f888e957b0a5455e8ac90ece1046069841095930aa445e4abd8552106c0328116955719645db82a092d319cc35781b2882303443d8413780d2012409b8aab08be11943e8862b01e6105c19184110c1625a2555c1371556036c0798b250fa12aae09b8aab0eb124be1fa85f1125e13ba555c13700d20aa4555841b00ca22f44a4875d01a2045a555c29500d12a8e2cf8b78880b18bc4ea8c41123e2764382840494c31d9451c83fa866b0c5c19a45a180be045a09bc1371556105c2f3893108ca13e42d04931926e20f22d0c06900ca0aa445e896d022d04de09b80db1556105c530806905522aac09b803d01d603bc024841701b61af41a785f90c0a04342d08465057604bc3258c8b0aa6334a2d0c5a1164a025c445c2bb057204bc102820719a624c438946bd8da620e21a7c6bd08ca0e5c0328327055209fc4fd809701320d3c41d85990a1a222c55c829b0d9e06ac18c84f09117166423282a914c62b2455e82430f3e06ac0f78953033a1c4a35ec2a90b4227ec04b45a1813224cc5928819069e20ec2cc8acf15ee198431a863717850d3e032853d04be222c0be81f9005e1c4a09bc34f00d22aac03284170552073c02480ff026e1d943b5846507aa168416286bd02d6045c3b080c315720a3c34d827d01c60fda35ecaa30ec916861ea84650d7a058c0b5875b0ec20fdc32f86610b4216e235ec465092e1af405282d2826f0d3c0348aab00ca0aa408b8605057604dc4774aa388ca124c21a88ee869f0d3c034492794b62a8a35ec4650eb61d84493865f0cc20b4c1b986350c6e168435e8254955709fc5554abd8bd619542764aab80d20aa44b8841a954722fc04b496981e618ac4b44a9f8896330a548c58304b608a253bc93710a9232613f82b905360a6611e8c5a83a309fc14c406980d207443ee87d3111324dc3ed445b937a025a0e8c0690092116c423876710921e1442180ff0f42225c4648835103a1e843178c310c7e27541bd87250fde0f5421d888908da27b432c81d114e302643ce41d1986227b428a8ab9113e290425a82d50bee13b40f681d1197d27b616782d104962902444c9d5087618bc4df865b122a0b1444448c984fe18ac079876288b701a4464806908b61e3c4c5c9370f19117634d80b488b701a4024845b08b924ce17382e90fd611941fa48898b3e1c0634a84858d3202d222ec45d100620c442e883f111210fc4e585ef0c6218cc50989ed0c89117607f893710aa20f439685a3136a19c43d48871112e10d44358cf088b7105c034845b100620c442e8817111210fc4e585ef0c6218cc4ef80c91a4a0a3222dc069126e012420b8895090a1ffc4168417102a1a5c427832301e618ac13f889710d6116c3cb80730346051409e845d025e002c1518a330e02262a242c9370f5101a6034875900d21ddc02487d70a2a03fc24287d112131f4c3ee8465164a036c0b684350f2623bc13f88970ec505b64c3849309222d9c05880a30d361a9c0b644858fa61ddc3e387cd082e1f2c34b87d5082e03cc13f8893193a2424225848492133274229860f064618ac20883dd189a2a4a034c069007a03ac08689330ece1e843ce8897137a24243d8493392661dc403480f31266036c530c6d30ec924ce034810d01d624cc3d5889718ba28fc383895188962542499c06901e6036c49986d30f0524ce034810d01e600f406d86d90092106c07f879d137a10d4499887112f924ce36989328db31b4c3cf4069809201a43b388490f0a210c28a872504fe224c52783250f4224143ce841b04161b644228c8d115e166442085410b9a063c55e88a894af0774528c09b1481293e13f862b053326ac3b1406980d21dc4034827f0f561cbc482879d057628fc14c806d025e044c0a28a4b88a6315a4f7c27f0c561f860bf876280d309fc034875300d21f8402480ff13dd28e63b589f9862e1d7a4f7c41b064e1aa63aa8765136a1b442328b250ce221c444b843511de1d8a338c39505ce0f54232892711e2198431a86370b4227bc1ca82d306e619c412283170d5127be0b1816b0b7101a603489ab82fe0ae42fc820900f219322dccba30d261bbc34e80b080d3224c3f0841b009201a43b9890505321dcc08989a30e0600140398097027a051436c812f08a625ac2dc8ad10c96080c2fd855a80d3012403489ab03960a824d5c2a1047a0ae2338c2d306e6125c1258670841700ec67e40698092044c034820b112624144d182bb147e04bc325855d0b22161c2c68b290016298412685c90b321c3a4d1c00d025627e404b49339072145441c8933049a1664564406980921f84034820b8bf21d8a034c1130092224c20d80ff05762e2c15c812f00d20ae415d812f1716268c103820a93471be44988a8e84170ae410585530ca210d43cf887196920b142328987164a124c058816b0d362ae2034c0690f3e1e9437c8207124e002c4d787a680d31e7c3d286f9124e00143d3809700d221c444547e184fe1f84315817f854605fc15c487d8eb61d843af86970ed11f86024862b0ec70a8c15c8701847a072a369c4651649168e66c883c86c71f4423281c10c5204b42f6836307ed13e606d8b2487fb0704314815585523142024c04901ca234c20d412d88ca0704314865b0b260a6c30484f881cb0aa40e0862900ca14d44688185051a09e414d40498092))) (q (q (ReplayFast.packedGroup 6 0xec1a744418c5602441548049007610c41a7879f007a225c42f84408213212c29d834b11ba0c24387403b80be00ec31586050552224c04b88bf01b603ac08486d311150d3e04882a90092047a194c09105520d3c19485e98eca11943168b2486530244154834f01e601240f581ab0652053c18a8297852e1daa1a7c0910bd201941548ce9009210c42dc834f08ca0aa403286a989f2047a1a7c2a900ca10c41a788388bd3024415480490646053c2f480910552012467482a904fe27ec449809700be10c409080d30dba2bfa194c091055233a402483290d520a54192876900ca0aa429d88dd06960c244618b7f01d60a72354c09105520124191814f0bd31d94154827f08ca2c74530432981220aa4674804906520194218859f109616e41a7c27f1126047c06d834e8b730aa4079810b029e231c06982ee8b3f0aa403284310a762374461848581a60482218c0eb01a20472194c09105520124191814f065220dc425880f08ca106e289831702d90ca64578328880b067c29c88e317d2282402c830e8653012404882a90646053c3cf83290c5a1af2194cc9d1916192c2258579164201e40058013182e1bd20e8ca39136905b6663892e829f03cc41940918122053c42387670f42225c208859e829f02443b387a1112e10440b640a7829e0fda048c405111210143ac827f080a1c5c04887d7009207443e88465164a036c2f48d2b014e0344648875c814f2c9406d811900c2029c3e58145086a0ca20e8c27f112618a407985b90fd2034c06881d105dd0f8e21883e2880b106c0488789080a1d4c06980d104fe3244381441b880a12142f38937083625b2242c485080a030c04880ff0d521dac3b2893315960f5445386ef05ea2c443b48b2b0eda1b444ec8bd30a4a2ef41268a468d53034c06886a910e2030c1ea83eb086a327406880d304fe030c5888c910e1121c613f8c9110bd1aa613f86bd0e1e036c4d54485880a030c57784850ec22d6c5e9828f13b22f14149448584fe03cc31584050092034c06888930fd226ac17744058d521de43bf809110e21e0c2328485080a1e32242c6a910e21e0c13f846501221e2402480ff0ea6245406d8893038e12143be820b0231121623289150ef21dfc1948435087a10dc64e878705f2147445380c9019e2d84268818b0ce62764242432987aa0ca450948718d52262c02485b90ea51aa6354846501fe26d448a839513b22d6c05a869d17a61a4a354c09100921aa43b587650eaa179c43880f304fe290c48b82ba90e31d7c29488af10f91aa602486a910e1110613f897108820482438c931009218ac079839b0db224dc438487797e61342438c27f038e1cb43d488970f2e01cc69580970fc304a409e46d981e627ba354c9d70b7309fc449862b01e60e6c52787e9038e010404b811900a62eac1774091812216e43b38411112e1e822dcc7670f42167c0b688468b3f1c944ea843519e105b6392879d137a112c2298a3f1985024604885b902d9042e31580f3106625c408e859f064502460858cad01221aa43a980d301a21c0c44b87728d5303fc058876510be225c3cf459f80b6306a220c79d112e014c38944398c5e11944ea8441087230c462089d90b3e227c0b582d5014a125a085c16d021616e63ac80d301a211763ae81d1912e1e4a085c16d021609fc0e889370f1a1d4c06980d113561c0a0e8c16d0216139c07f80b103a227bc3b241d181fe02c449b827f02da042c22e81d11356217a22ec86b0837225c3d441d18c56139c0e841f5886a32720b6c09102da036c07986d30fa105b604884e701fe1d640fa87d108ca2c94484816d087e1f6a0fac62b03a222220e1c27f0fc10246048846507aa27d404880ff03860fcc27385e7136a0c5c13f86a90ea5070e04881f50bf224dc07f80b10f1a23bc229896b0c9502c64da839508ca2c941f9893307aa19c416282c310e2070c21e843701622f842dc8aa3113d02c621b843d0a2a0c5c1ca846503ba076c0c7818d09d2196c31a8aa70db61a7c36480b115f107d6048893709ce07d407f89b5072a119459280490ce214540e1841b023106be34c81af0ce5106e02181db035633820e1c2c50496117455c4091812224c40e180db0eca25f436c41c392621d9413f88930092046401d8b8b1356222c43b871282ff118c582409181e618ac27381c304fe0244151817f0395070e27380f30c5601243f483230736070c08c4297895e141c27741c380b603cc31580490fd2082c60d82ef03860a8a0fac1d10f1901a60ba84ee8093012403482950552106c3b881f5021a034c06888bd0e0d07d6032872f0552223c07580ef15fa0a5c0fa87070f562cee0cb81ef15ab095c132809683eb2b540fa819d0f552bf6032888f01d60aa457e86dd0e0d2bf607780650e5e0aa456a87ab186a067404b81bd03e92b561a087ab157b067459d488f8552045a09bc1bd03dd012609b8049108601a41548abd01b603cc07580ef021a04441928835111e0f54592846d0ece0aa400c87250a06141c42088dd15fa1ec200cc7d3055203fc00c87b112a61e8200cc7250fde073c00c8ad50586196432b8afd108212bc2fb84ed04f609f44b44afd8612340c615825f185d2b5640e82d1059e090c0508c2f148221042578bf6911f20d4392880d0a260c5c1fc8ba10bea17c42cc84ef108a) (ReplayFast.packedGroup 6 0x80439987350e6e0ba42d1420193b22f4c5ad82010cf9007e2fa827b04fa259400f867313721a64363830306620cac24b89b5157516e62fa827b04fa02544b283010ce61a1434c805100f62b845f045a384fe28fc15d812f12e60e722cfc9a3028a01cc39e42e9912e114c22581d1073a1cf42be82031419012617482e512ca1cea00cc04900321f12024c01900921eea2a7c4bb19cd121610182248093012400c87f0821704bc225810a88c3141c4c6445b886a193221cc0cf171910c60648b688813225c42f43ff87320e5c3304049803201243ab8791112e2e2c3bd819d01a601cc4aa8ceb02890cf612b8c788093012419e43fd861213921cdc0c915290dc6078840885ef15d454c41d1850e04ac15f8012835f2bac225845300e6068c4aa800a83231c5415c82bb040607f40948ceb08b5012602481d0829f06440a7415781a61c0a085c0d30e41024602d8090809300643ab815707e6042c5c58048821703fc00c877505ee06bc085415780320e6c3ab404980321dd402482ad02ae1e4444b837087f7183c64e8c4d19d50e6e00c87b9003201241568791112e042c01d83718ef6016c242403b81a200ea085c10b0ee90d3e0b186808093012400c87568093012419ec0190f75012602480190ee90ce606980d10e05012602481d180321eb2058c0d319e900ee143803a8093012400c87b50f5e0b0c16280ff02ae0c9c20b87b908ca0f5405889b503a22c920abc9370f861ed43d782c3058a1ecc29486970f7a327421a8ceb0756151c55c815701920ca6067820198e2302a01dc0ed0075012600c87ad0092080420b81af864e139c00c81af0f710b8e3178b4b1779080600c810b8f5e1ed43d989370a520802024c01901fe0b8c1938049021606ba17bc7b901621efa171c0190f5e1ed43d98937112a08063e1869707fe1ef20fdc0a31481074618d89b30d9a1b540b5869f05c506be1f9854f136a23c41ca831b0c6a18dc1b886cd087a1a520a7c30109a1006e027801b0df904660398145027a00e42168d1e82171194478861d0bda19c41fb40498f66105c3dc403b87be0cf200cc03b0032212402486290382234c41f810b0086019440b8321172e214428e82f914260ce421a843f0752217442d8c43029e1922024c01910921dc401d82a90092215c0e8883f07aa042c0218065102e144c18b83f513b60cdc06d848b07d6030c08d410b8032012401d8771055210c409680d30e0e254c3d5403b803221243c780490ee2042c0d7803b0232018400c877107361eaa08cc83f102e0c8440188310a521a5c42883d50ee21eac17b81fb07d6030c1cd808b0112014c4d18706807720fc01d87710f56046428f818f04fe225c1008d2f127e1c1a100c32707aa139c39788311006036c59283f908c20c6c3668ad70742216a08cc3d510a20bdc2968a1307d60bd4061834b062a276c06d8118807720fc3b888311006205c19085290d2e21443d582f7130e284c06182f5007607ec38380eb023107ee25c8629050207140cd837d0306140429581fb040216da0d7c62906521eac0d784390e5e014c3ce41af81e61eac69784388217006442487710f1e1cbc02480ff10ae1eac085862b107e0d3c0d7881700c21e72085c0190f1e212442b87ab0ee2012407f83fd021620fc1a781af102e016c3d583fb112e03ac383410b82160ca40698439912e1c1a1fec0190f1e212442b804901fe1b6441f81af102e0d3c087805b07f71eac44b870705061d8a1cdc72f0f390d3e07f878f10ae20fc0d78817064a1eac3b8872f112e0d3c428818f11520bd41a583a10a810d3e3d580910e0e03ac068811885ef10d421f8aed10b906be1ea88310a2a200c18b89c107ea276c233834f05ee0bec0d7836384fa333a0d7c91d01c606bc277434f9426122c199432981a20e6a048c3090077068c68d40198122012401d801906521d9c31482a9025a1b742084329838218a41548059065203ac36e87b0865318a44af829f05061ec2096c2a90241006601d80190ecd047666583f68033012404881d1064a00ec41a88430e4a0f54096846d065200642cf88408033019408e80ef0e4a0aa42838019082206e459d87a08033019408e80ef055210c400c43298092024401d87d3025a11b41ea82a901fe2034289831707f2036c555811d00860cdc16880b501461a6c61e411d85520472096c2a90836245440680db00ca047608e8ac9082100ee01d812d1111074631581d0825b00ec048832911a60aa44988cf901b604b2194c03b0bce00ec1948091055201241a7806506c6036c08d88bd12d90d3e01d832912620d3c06d846514ee24cc1fd43639262119435e841b06c50fee2d183fb072a10e21b1c93710290ca604880490c5607442f3403b81220aa401d832911a60d8a194c09100921f5c14a87d108ca27f4154846508361f2c032811e825b11941fb85ed02590a5e0e086290a5e3064468403b81220ff401d414f855218a40e085ff053500ee01d860f0bf217fc04882a900920ca43b485e901e6053c14f831503560a5a194c03b0bf217fc048804903a20ca423285f9055217fc58e8b24888303443844329855230e44fd8893012e1e7c02f889710be04820e8c2a9021603442dc403b865218ac01d809105520744032876508ca012435441d183a21d9201dc329012211042328b2501b6)) (q (ReplayFast.packedGroup 6 0x32a0dac27f0c7212240da875308a20aec095812f0ee6225c51f870315a2001406987e5040106d61268b0305aa07ec52885cd0b9e2ce44d481db03ba16642cb81b5031a1abc339869106a615c2375c27d051d08f613f82cb0e821cc439982b30576296c6278129057208f404b809911551aee29281da86eb17242e6837507611a7e01e80f9012d11b603282a904fe241415d889d17fe02e409a8097128a10bc35d40b58ec6122405a87ff105a216419c80cd08da0d6c32bc67b0cbe2b94375446d905a1ffc16182c506cb03341b24339816a216419c87c3105a11b42f388550e9e1d8c24482a903820b3c16882510492195c41e8a41029a052448a4657882a03cc4c0895f183a1e5a2f3c7630912166433082cf05a205341288249148111b63a7882d0ffe073c3e1827f052a0aa441e87f110aa143408ec46d0b3217ac32b84ed18920472236c50d0b320f5416282c30ec612244f680cf0192259c1288ab903da19d425b85f6816b0ce40e780b50ff6247c23680cd051e17d413d827d0526259426580250cdd11b605a88290672073c1f680b50c5e1d8c3a689d50876110c21a891f0ff620a419c82c508da1f0441d827f05521fc4429846f0cb6117c2528419102616f64388c49106511be32c85490e022452236c2950f810fb6317865d0ec612241f682cf04621bda1f6c62f137e197416782d108da08c443740b5926218bc05a80ff019a0a3c51a85f508862b644a5804907da2efc01285e6816b0b14161862f067202d43da87af0e2a247c5a58bbf13aa275c2ae85650eae1e4421d87bf0f7a067c5e1852f0972026426e85ff1a6102d616182c513ae275421d891f177e18bc5a58763091209fc56c8a230dc21a54506869f0d9a1bc429185bd016a0c6c32d89db08dd288e39d8bf50fed2836317891f0aca0b0c16289d715b209fc4ea843b177e2d2c3708b7717861a7c16a80a3016a17342c98659122a025415482950fe220e204ac74b012a1d224fec735052a1e7a4ebc9d5087618bc5a585990a1a21f456c8b7713ad1f3e3e7822893db0f5414782930be609ec13e84ed03662bd41f6435b82ca0d6a4ecc629053524c6317865d126218fa2cfcc7f0b3d0ce619c89d910b119ee31a86370cf51bae32e865f0b3a1baa4ecc78d0ec6262c584467b8bda19ea4c5c82d0ffe234c484c7c304fe1dbc3a787a9112e28fc435890886730ce43c588290ff627b44c589d893df122445f49ed86721fec414878b11a6276619c874d0eda27543d384350e33225c49980d301a2005a19cc33916121de43bf862f13aa2d2c21d82cf05a22b6c5bb43398e321de43bf8339019a0a3c51a85f5088622f45c7894a86731c64399877504fe1dcc4ea8753086a225c51f8c7715a201dc19c814493af1d8c24485990a1a259e16a81fb0b991c6616282c30c5e1c64066891f15b215842b48a3516a210ec5a04719849a0b14161862f0ec61224292891f15b215842b482d513aa294421d81fb1482173404c8599127e1abc34a87190f5e1d6c3ce87949213242422789669267225c49948bf917e197a4e6c4430ad618f24dac44715a126ae009800b174d25ce226897293471644557499d888e2a324c6c4510c99262e1688b5b11e2258a4bec97d1031262602980ae92fb0e641cb8c4492f304ac0a0496d829a29024b1c15f167924fe59c8b36926704fc0a2812b00e6005a498c5c1059d24be17282eb0999234609588d1027d245e02581da921331dc59748f1998a28ea477c02503d9234e5a88a3b161e252a468c449089e074245fcb5b05a205344f648bd977e179a455c24d16b62c2416a82c5148110262048764824f0f9c14940f581ea049c06046b3864a223a1d2c3a512c51956257831707aa17dc4558aa1186209ec34e86b3036505b62f5865502d922ae1ea816d0bee276c2368ba4913b106408d812101de082a44ac55d1249195632a84ea911f14f4455488b882a291243ec2e705d613aa43dc3d5138921c620d8513062e19645d048338836144c18b865909e11fc631489888fd308c443647638ca60b2c00f40cb825e2b42022c0cb00891c860d18a908da30f7c07b840a8d7b114c633467b8cf62672354c5850c9d18b609789010575007e00f80190e721f4c3168b6f0fb51a5e11984ec8c5b007c31684350eb2193432785ff0576154c3c9812f0d031644549467192961ce2316c019139a1ce230ec18b10f517a63ce826d1121011602281068bcf272c147843b162d16e644b8725198607442dc819d10c916e644b8725198607444aa807310c9168e2be820304410cc62258c8086570bfc1f842e988a6112c1ce420188a6164432841af912e2bac0d784530896074439e401f8402006400f8747103a1fbc42380cd051e18bc51a85f504f609f421d84430526259448f8025099607b44dc86db0d5615240ca865d16a22ae200fc2e916de03343ff801f087a2652174c9370e9d025631481c1113901462fa827b04fa0254339868500a1080600c82010e8e20743f780cd051e0a4c4ca85f50f761bbc4b2802503da0ba455882d105aa041c04e8ab885d31bb4392881d0c721114211890d157229c43d04201803201241008019087a007c1748730803f05a44d38a3b129625e416a81d50b72007a174c43500321cd42d18736840300641008a231329080600c8049169226541cd80cd019e) (ReplayFast.packedGroup 6 0x121459747198a3e049c4ea433b82da0bf424487410e9e0c4631786150323052445f83ec82db064417e814902da1f043ab845118f6263463985850bfe31dc557416d85fa06440a4827f02da21343b4845118ee31ec6398a9682db09fc17e8191062205b449986590e3223ac3a9851f0c2a1224149828d17e2033c2f782e5056e2b642ae8c7b0ea61acc0f6833a926705242b8c76d08a215c238cc18f11ee161c51f8973136a193a2b8c76d0e321e9a220c8971266034c00b416d84fe052417e816d0ae231cc3278587153231dc3aa43a1831e2fcc43b84cf05f2157463d875e82db257c13f814912360be443b878b05520a543f8883b02da214a188c14903220bf43a6827f0e6231ec63b8585073a1144639419185fa064421a831113aa1f0a188c2fd032210d418889d5109d0c4630a833906220bf40c8827f074219644ff896687430c4417e8191086a275440a898b05f21e34509829510790c4617e81910e6e1cd4398844f0b2d0bf630a87628323185417e81910e921ef419c827f0ed21e8c44b8a3f18ee345403b8875028a0c1c220419185fa0c440c8861506720e8413f865912cf262c3c643a184fe19644b3851f0e221dcc1d0875292cf09fc32c862f0912185431f856b0ac62b644ea843b12ce28fc09387110ea6225c63b8ad100ee21d40a2830701a20d72093c18f024e21da4b3c2c3058a2cfc3b988f704961aca45bc27f0cb10c4630a83390e6e1cd43988597112e01dc43a830712f21cf217ec61505fa1d243de83390ed21e8c13f8a3f18ee345403b8875028a034c18842fd85fa1cdc0c8c79103221d5a17ec96712be09fc17e881513161e3415482950fe220f41fcc16d10a90bf630a895f02920b0c162862f1826247c4ea8ad9139a10ec1b182fd07aa22dc4b587df0d2a1b3434c831b01c60fe24b5c3d505f225d4067889d0bee0a2426848b78c2a0f541b18ad9095e173c2fb87df04f61b84237867f019e053c4f642fd8c2a18bc56c827f12be122417e88b705d6288c3bc82e5170522de56c869515ce22da43bc18f10ed0bf64af84e705fa202c31587e7852a03cc0e142fd895e2aa417e818f03161f9c3bc82950fd5259e30a83390e761d043a787350c5e18fc53287310ad6158c2cb8bc310ea026418880050f39257e13f85070a3e14744088bf50ef90ece24b837307652516221835892631e9444b81d10e1d246e0a488128dc7030c5dd43b58d1a1b8c1da490d896a13aa47ec009003d22ce2c485e087b7108c1ed83f490eb0ef42c48b34806f00dc17646b385860b1452b82d48cb310641548065052a1fc435946578a6e016c1848b808cab03bc47e45e7862e276c3f280db0cb22f2c15045cf862e1f9432c84ea8b3f161c63d416d862e00240b686548b2f09fc51f8c7707390d6e2898507101d052604a835b019a05221adc2c505860d6a1f1c62903820a8a1adc0950c2a03fc0248a3b06ca17bc56c425185ca0bac45987f282932bbc04a861506b60ffc3b18489029218e432b40bf817e0f8a0fdc00b002a2bfa0a6cb8b0e1d05262dd80b58c2a02d204ac615012904261058346812b1d8c2dd80b5012a0422065c52f0b9d02562dd80b5012a1d8c2cb80cb04fe0aa424482cf04920ffc0a681fb08a223cc0a4890504a218a40e08c5084a30ffc394859f012e243443a89bc82930b3c124825105a20aa43d286290382167c520829f029203cc592879e829b16ec04a83ff0bcd032e2dd80b50ec609fc065814c8b3f0b4416780a112d9165e2dd80b5012a165c2cf4903819e323a46dc51d1205230631288708def183c37b48ab86fe0e04327467b8c5e19ea44ec2eb16c1143e30f850e9127225c62e4721800a1c8243dc00f167521c61548d0490df0e2c4b5483380aa340a07ac28301e91f9630f887a8f0f187c4c8456d8c0a15b2380c625163d1bde2258c868da318ac368454f8c1e153a0e3c27f038d1af63128ce08d2318945c3437d8c520df22e0c58718c910e62bf8c6e829b02d404a876307fe122416782d1049a094412487790ea61dcc520845115d62b6c0a687870bde17ac31a86370cc20d8c14684390b82062c33a84cd05fe1b6a2cfc76309121d04398873308a209341698735120a225c0d7859f0e92292406189a90522246c2f7865d15b6167452045cf8972236a236c5250e6506d602f81ee812b02d43b18095021106465c58897023b33343bd41098eae2e2c39b845102120a143bd80d316b21e42084c75717161cdc3c888970322034c3bd4095836a02d43b1865304fe04742868519012a0aa414a87f1064a27dc3b5841900ca2e2c084409584fe1cc404a874908a2230457441fb84fe0aa43f88a5b052a15c43aa876b0eca08f45d88a39083211b208ec27f039e0b1416187630b2e0aa414a8a5b0fe207ec12185710b9e2e2c348879b02391a464a98aeb0f3a017c4de806d015e034c42f83c50e1e1c244c786f4823b1e7c3d287950239173e3ad87610ed604743b241fb84fe12242cb82a90fe2296c58182d5148207ec04c85cd0b9e20242cc855d0bf21dac22886508b2f09fc3988b8b18ee224c39a8905112e28fc39e839d000a06742c8809704ca256a2b8c451089a111c3aa8a3f15190d4e30786bc847b1da45758754836b1d8c05a827f01960b141618489047a0d8c0da40cb8a4a14643a9878708a20aec30786bd158a))))) (q (q (q (ReplayFast.packedGroup 6 0x25c06d8b9286d319a4333847b13d50cee5328bbf013a227c5bb8b4e836f097c0db43398c322b4a197c42f11450c2e2c98a6c858b14a448b42c38fd6227a12ac9c90ccd092e2ab8b88847b01f411b85cb0b920cbc1d842318aca253210cc56b0c8902762218a6a808b185410c81d30ec612240a48045059e0b44050815f04621ffc04e80cd048a19ec19c42318c2a0114168815f059e028410c81d30c5e275448f865d0876110c11885490479011616282c3008a027630a821903a61ffc066894b1476243c13d802503aa2f3c4b182d5013a269a11ec0cd1681011630a891f13aa110c21d862f05860b1410c81d30ec612240228165019a2bbc5a089630d26152c2a486f30cb62bc41ea88a70bee0756477894a808b185410c81d3019a01120e9cad90c5e20b20bdc89d09a101164ea84430c2a247c16a8107013a2bbc16182c50ec612240a4867b10da2ae4022896f03aa074c36488e71682304c2a5854d15ba0c0c331817a8433086411e86150ec6052412581490f4d086611e86390c2a1d8c244814901fe03340248219129628ec4ca890f004a07b41bb86ed088a1084594830a847b18543b18149047a1e9c12a823d16a22d6c19d83ff05a2057c3ca88f10cf90cee30a8763047a0cec4c687610eb6234a19dc60f11ee252a11ec6150ec6052419d80cd132a2c4421a8aeb047a167c42643398c2a197419c865e836f018c0574183836e060a19ccae50fd10c46039822686171db422886510bfe0aec44b81290256005c175c00515aa3032125c2190eaa114463d898d18e617fc63b8a988433161c133864f18fa19620e3c2190281071655f811d973a1372020c0e50082183c0a484c305fa04743b684511602194208ec04117320392020c04112120bf2020c31106d20c44175862f0082185419c816d01ca0bf44ea84350876110c48f824b038a1e443ab87b9112e00ec08e41c58c2a18bc0a4827f06de03cc31582a3038a14ac14c82b8838b09fc079862b054600fc20a855d09860e843688a4513c6071c19185fd07ba2db43aa86df038a2bfc1858a8c8743157456c845f08f2196c2c985490bb20d6412d8794838f09fc079862b054600fc20a8655148a128c19183c9038e025a1b7c79f0eca0dbc2048b588497092c3d983a10497185456c82c3058a052417e84890a52092c17382e50666244c1da424b8a5218541ea836315b2052407284c305fa12241ac854b0bee173c13d83f904962ae435a8bba87f30d8c16182c505aa1acc528818d15e624fa1d0c61515b21e643ef871d0ebe1e7404c89bd0dc62ae2188c0410c2a0ce40b680e505fa1c443a9877313aa10d43ba889704fe28fc63b8ad110ea0e2418582ed01a20512175c2fd0c2a05b419c82eb06210da631783a106d10fb644b879086d318bc30a89ef05f90c4630a89d5086a0c444df4307912e1c3a175c16d05fa039430a83390cae14dc317804113aa10d421d8443123e0da418384190c5e05241b782eb0f221d5c44b803b0ef50bae30a8ad9098609fc079862b11360a8c0d583ed06b20b9c17587f70a2a13ba1f6c55d0a8e152432d845f0816208c1828b6c86df1e7c3b28409112e23443894307860e1dd21b4c615067205b417e836905ce0c4456943698c2a2b64162816d05fa11bc32d831188be0dba183c53708321c443c183070db1010630a833902da039417e83110f5201043e182a9080a1dba020c0410f850c4618881cf05fa12241b44041855214e420c865700ca223c46e8041118603ac08f43a18c2a2b62188c2fd02da185419c83a10c5e039429c814906220fb43c88583033e099c50483f90eae2fa41148073061d0fe613385830a7210641e180650bb6223c456824109ea225c0e643ed916e09fc15487f1098618544ea843b0886247c2ae83f907da27f21fcc2a914b614e40cf88e318aa017c40443ed8f2a1e643d283590a96179a1d0c6150f8609fc1548295116e1fc441e88150b7a2152188c7b5052a25f2104c757052a1d920c8c209057105b617e81490e9a039439887370e6a1c3444b8597089e21d403b830b12f20d72072c16d05fa0524072884d0ed20644188884e86771e2c12ac7730b3e1d4a0c8c4890c5e18541ff819081cb05b4072833b0e6e052417e87c10eae0e8447582550f650e863e187b5029218541f6433b8e6e0bf419d81490f821d5c475839f0f650cee30a848506710bde21d8b5281cb052417e80e505ee21343b4831188a22a743d142f7862203940b682fd06760e8412a814905ee0fe212ac1490a3a0be421884890ae2167c3ad82548cb325cc2d1864f18f626722b8c79504a90fe63af859f0f310e8628f814905ee0e821cfc51f05f221da17bc3c308320b3c12188e90952111c22f86610b260bdc2ee437d94be176219dc2fd029203942b8831084ab0b3c1688bf10142062c0c989b90d461ae40b7808104a90c1e49485fd060d0c46072814905fa1d343988451153a1cd2072c16d05fa122407288210622213a183c62b17d624a4465831f0c160f741cf837d15fe0c1c00540e58676185419c816d05fa122424283690f1a0fe4283851d10aa039440a43f98f1a0aa413f861506720a5432c87f1107a0fe440a43698c2a0524317865d059e0b4411880a115b609541b4816e890b1c64396876f0f52225c43588d10f2e01cc09e8145025e04a422785c104b6) (q (ReplayFast.packedGroup 6 0x164c2fc85ff07ee2b0c2764445888a079447d836586ca2112264c0030fe6208419d884c8693000c41687ff069111160f284c9088a211c0668995086a2a743d044f59852025a264c0110bf2148222dc7c30c1e1ef2222c31311f60b12211c3c712b90ffe312836886cb000c3f7881d06750046066801108b62652073cb21152e15d442640118006039c3b7801110fe211a008c7c30ffe20b400180110693216419dc2cf04920b440af8364802303fc0088a3a83ab018c1a440118b7609e4008859e81cf0c4c1628313000603fc07380cd14760b3c2f7827b04fa0b444a5890f009218fc01281d5099626e43558195049a0914414896281cf039c0668a3b0bde252c487863f030a132c2ae89850ed21c9c2f487a281cf03fc0738327019a28ec4e585ef04f609f4221894b121e012419d43f9819a05941fc82e5114e1faa1fcc0cd064e28d42218a3b0bde09ec13e894b121e0cee31f80250996149a17dc003059e090c31287650e4628ec2f7879f129618fc1b48185127505961e1847719ad039e17d83b10012000c16882cf02be059419d80e707e628ec2f9827b122210144a58181004a214c5e7851317ed0cee00182d102be0b3c403881304920cea073c00305a2057c0668a3b17f209ec13e89111296009433c89b90d3a1aac073895903290bee07f82fb07e610743128a35086a12942558475077a28ec13c8b7d00dd0bee004800307f220e440c87eb101628ec16785130be609ec168891102be05945fb82fb179d0fe6312852087630b94488434b94ca17ac25784b50c82251431f431387620d2c1fc83128697000c168815f06950fe63ab800307860b3c12180cd146a243c21a82f50f222c8c43a8a1908ea2aba1a5c003059e1ebc3da87c104920d92189c8fb06420c4c4e987b30f7a0c660668bf8862703fc20e87b90f7e1ecc1ea83170672117c64d84a48497160429b85d6847b000c16841e5800621fa0c0c09d14ca2dda0b4c79f11f61e82001c169047a0114001818110ba07943e2824b07e617e42ff80ff0ee231dc15d82b90aa602f462b82a30b222e22125c181008a20fc0f28181008a000c42e860f10a217fc0b4823d0c8e1dc4022818102d221240668bf9102e104c4768553081505a60228181106205a211ec181008a21240c080450ee20114001818118f621720f2c181008a20c40f2816982d215c20f2c0450302212400181e190ba26343b84181808a1324066800900060b2c07f831907aa0fe40f08169030218941478279132a012448786ef03aa1b0437682c9088a08ac2118b2501b60a7415182b3038207920f3c50d09d907960b482cb01fe189433381a50b6a155c3fe418183c20b340b48165019a0c6400483d507f21324022828f0f6a1ebc3ab87bb127a31ec48786ef030215740ea86e7047907862e58318826b11ec3128c2107e609fc1ff86910d7a079c1928853056607940d581bd0b6a0d842aa85570aa20b0463d80bf026a1c04003860f062621341a58787102506de1ea8009008a1894334845f07ee036c16580ff034b1894334827f14b2069421782ba834b1a4415986bd03c2189413f81e70cce16a40d285bd036e22ac66141b794f60da20d2c58704961ff20c0c4c9019a1eec3e081810bf206dc27a84470c92161c3c8418189921f045f187bf0e2a1ed400483d507f201143338c2106d2164c0c080990c1e1ef428384af034a13b22e5c571093b0e541cb833883cf0a7415181e705650d2e1a4849d06950c6626480cd01fe0c6447d828f0f7209e43128c210cce0ae415d8557017a334c151897317110c6626480450b960b340b4816502be033400487ef103a0a3c4ca85f30bea09ec13e843512ca1bbc49e894b004a075411b82330cf219fc373869d0daa039c082831910862f8c422823d0aba132c57488408b97172c40c85708b97172c57d85708b9723ec40e85708b7b0a7415182b303ce07842f04571819a01142e544c98ae213242de45cf85660a72264c0cd000600241ea83f90ffe011416580ff051e26542f9827b04fa252c48786ef004a07544dc86c10dda1b1c1648237046608bc16a8169088a108c59280db07fe215427687e509920c0a2dec003105a033402285bd108e05a42e5c2d5045e0ed460089a68b7b000c2cfc8fb107915c600187c28a9b199c3268a5d1916192c2a8806e847f155c11f85b489eb1f045578575192a19220dbc44d136106063e085a90a9a2aba037c36d09e9004642c86250e5a0fcc1b4808b01120f2433486671842117c2d485ab165e113c0378a7f083a06dc59280db0546072c0c080108a9b1614226864887d70f5c1f544f5802607ea251c76f089e211a111c06b044512160b48afa865710f4195446f808a2dbc42480cd100620c44e58a3b086a10ec221827904f609f43b8894b121e009417a88bd10f2216c3d5854710ea102e63b8c5688130f0413688b2858b2dbc3f78725103a033407f828f139617bc22187671296243c31f8185004a157445e87a10bd2325a001c0cd008a03fc14789cb0bde09ec13e844312960ed4024890f0c7e00942658673000626e435f86ad0d8e0b241818233045e0b140ca4405872e0e821ffc27f07c60acc34843f982a6029a1dac14b16290cb65328878863313cc276832d06310ec65b787ba8587206416143a1872a2b4c40c436f8c4a19a422f847b164a) (ReplayFast.packedGroup 6 0x71206ac74b00060b6c3eb40ab83ea2652046c0d50289007e00f8853001207343c480ab0fae1dac12682d51612052c3d285710e96122400c8653011a04744258825029a024435288108157149c16580ab02722152055c11d0156212a08ec5710e961ca43df87a51036073400f80090f7e141442a85710e9612243eb811d0031073629381cd10aa1dac22584530f4a327c2be89310406111450541cd8f4a18e42b8874b0a4e12242cd83ab06be149c1c5801f09121ca444b8307088a060419e87e1039a025c09e826500be2794540830f03e60f2c19f8804829b225c0a643ab8b3e166c00485710e96122400c87d7003e214c31c8527086a20943fb85a50b7a140c29d88110752260c32083ab02c619145df86330ad229f444f85cd046e0b3a2dec52709123154272838514ba11522d2c01f10a6149c21a8a0f1095166e00f859b10a5167e2b889410e95166e0c2819f10961594430894c8b2b068c27145818ffa0ac22b8c9cf0a4d1416429856509861e242828c931299156621f8a0e8a4f1dac293844502891556067890f004a0a4a293c7a50ed61ca418384450e96000c3eb80d581aa0502264c0510db5088e5de82230b9111be11b85cc88b70a943df40d581aa04a441382dc860f03440698306803f007c3eb8a210f490efe02c8c2c826b06e409a401f8596122400483bf0ca6007a1dfc857077e000c3a543bf8f7e12243b5827f0c4a0aec3348c770fce0efa222c7a5083f1ca403980770c5a24c21f0c029015d0efe0ac8482871311342238c4d193d0d0e2ae892c823b18943c488530a4a09343b5811d03ae06ac13f88f305461ff463b80f3047e33ea08ec7890e520614649860f0f4a080408e86f715d6327c21a854f09760bd45bf8bd70c1904760c2878900e6324c30786f70b1a02441a982270a8a04742ac8c9e836b0aa414081b9036a2302188c2a901d60a0c2d088c0861f04bc49842778c1e31320e3c5730b02002a0c0c89704fe28fc5c58c77191104ce16781d703ba052c1198a5081631e4c3ed81330fa611bc3ea87cd0f8e04e421f88970736060422280c301620f845658c1507e2267c4c38739031a061c638855d05ea0de41e987d10cfe1b6c2728a670d96158418187d9064e2564295841f01b60c8c2064181912e068c5c5875c826711bc3ea87db039e04e409987930e2e225c0c081c70eba01cc0d18141025e04a41fb8a910622089c114838f03fa0efc13b41c7850e04ac0a08077058906062228897006a0c3c3ae838912f104ce22d80cd0fb611bc3ea81390f26225c0c082f5060a0c24453875d0fa204cc0e8418188b61f6c23787d50f26073c07f82b30992071c47d8180838f11bc3ea852d0fae1f6c0e381390fba18bc567845f0685132644b813909920fdc27281a30eba0744290c3b71669132609781a90f59060607f81810f59071e22d87db08de1f543ec8537155a071c5048792897f061c13d828c818b0314375445b88b61ce2196c363065911be0c7867108b71f6c37f8792888b225c0a2813f00e604ac3ae4311912e07443e483110eb9071e3ac87930272066c0d1875d0256071c07443fd8a760ff2076c3df01da10320a1c12f02860aec039890086df0dbc3c943ff8be60a3a1fcc59b036213c21fbc58f0af62a4a1b7c57d0d010da62fd81ab05322cc4276436597721f421a4c8fd0fb90cee05c82ba862709fc4ec42fb82962942162cc7710550b062ca890c855f080c40f82248537189414d423d8aca08f212ac62111f108f628c894c8447196c330822f174507ee0dc887a83cb0be428e89770192033c02284be837f06fc68741e18c320c5c28984ee805f00cc017813c810f0e6404385a4836f189412a82c0834b182c30389c6830309fc485869082f7067c2a7415f833a088a09ac19903e10156312827f06a62b1463b8b8b03f501460c98bee808b10f421b83e702f500e65948a990aea1e9a008c055033a00e2001c0450022200c418800300a204d43078851019a2c443c7815f0676216a0afc0450022014409a81e51092183c4288319102e0f0c29e88d50f5504d6008804508de2172028c0450022079442481e108de00460f281a506ca06dc0088445055e002402881a50302183c26485f90bfe011452c86690cce117c1b78099026a033400182cf047a2fe419c824902be26ca09ac45f07aa0b2c07f89f5026906de0088445055e002402881a50302183c26483d5036d0606004800301fe0d2451d82cf047a17bc121815f080a252c024863f03021e9c0c2855d0e561f3c3b641b78a0e12bc1fb41a58022069426181b70c2106960d281e500220b14420860f108d0b1616281b7855e01440f281b6858b004415781a50e5a0ffc1e4861100a20f5400485f90bfe0b2c07f8c210cd210e422f89f50b79069602880cd055e111400880ff0c720b144e583f90c2210d420e8321094a274c53f845f07fe0ce439483170e390146222800310321fac028833b10750146222801105f620f4307883703ca20d439182af07fe02643f580cd008a0b2c07f8a3b12962c440c98051156a069217dc1e5088a20d417d82af80061ebc3da82af06761f02157c445144e004429083130a4e1c5422d82cb01fe0abc06685f90cce2f8c1b485930f7e25d428384af0f6613b458881ab13861dd2293c4450f7114860f287ba87ef17e4334866708be))) (q (ReplayFast.packedGroup 6 0x6963d0889700e60b143d841198f4204f41578ce2822b099412b809681db108c44a85ae800f001c0a187a119461f4a003c0030e8e050c00388450f4220743f78363177e299404e86db01da21040cf87a1028618e43b3889708222e2c3d88059023103b62b2851900a22532003c7a10d82067c29c8a09000e03b43d0880d0a261512003c7a10d82067c29c8a09000e03b61848767112e1792003c0ed0f421b042c1819f00120b2c00187470032099c4068115000e06940f883ab044107c615486b8834b160c29c819f1412099c19b8bd90bb5045600487a10d82067c076853914120bd42c182cb00061d1c00c8267022a238c15481a507560cdc29a85db062a33720d2c2210f4104563d08059112e1ec2076c7a10d82067c29c858318aa282417a80090596000c3a3801904ce07c412a81f3008601640328115021e073419a840d01da06941784335901a144c19a88348d83000c3a388410d820aa43dd46c180120b2c001874700321e8413386c107de20343dd827f053625c433881ab0f0e20d2360c0090596000c3a380190f42065c0ce87b10f761ae6075869087df14f41f746b5850632d2359c2030af6089a352c53b12ad1a8e15486908b7309fc14d44bd897a0bca12ac191064a09522d2c3250c1905363138643041e05321b6c3370cc90d4e27d836c8287002442386a30fa6000c3b1874710920d4c3c281430b4a16e414787bb04f20aa4312829b13f6199c2f381c08b73161c3d045a58c9e10d44c388350fa6000c3a382950f75050e1a98785108e1d9c0a187a10c9e112c22985b882871d9c06187a1108e15f42c885a51986191c0a145a58afa16443524353908e1d9c2d2860f189a0d4a2d2c1cf10822a140c785a50aba2f322d2c64b0c9e17fc22584531986281c3d0428b866e0a2c2d246a38d46033414986b50f0a1acc42346b596be1eea359c18f108222bc3d043538c1e0d4c352ca9f0c991a8e16587470fa61a8c3dd43758dca0dd2351c6210f411a4e07782a08d0316642868317176e0c4a33ec28511c919c615485bc8cc72524330c0ef012d17965c587b0840b10c4067889c83070a141028182800b00142f242af800a0aba0a1c005028500de002803680ab001402a44f5800a13d22f4c0050bd1197e0028cf08cb30014630425d800a097232bc00514e914ce002853284bf001412f4655800a2402321c005104d0bb600282ec85e700141794367800a0d9a316c005118518a6002886485e300141784627800a207a1aec00506b91886002881a8c3b00143214613800a238212dc00504b5184600286d68c1700143ce4097800a025a303c23f0a010836002837f071601cc09488270e8608a40fe820d012d139e3d682ab8eae0aac3e043c788d22b6c24941d58a7a0f1c0ea43138b32308c287423f89ce08fa00fc313003d17ee467801e837f06fc00f436989ce0da212ac255003d179e2738ab28b972ff400f43e387c6007a2dec7f1003d16d6629801e8197032c00f45b389ce232214bc297003d070e27381c28adb15b400f428b8516007a2d7ca1d003d16ae5ef801e8b4f309400f45a5975e007a0e4c1c9003d167e67c801e8533139c14c459b9486007a2bfc8b5003d15c636f801e8aa724a400f44ff89fe007a2a2cbe7003d150e537801e8a832cac00f453f97c6007a29ac9d3003d14ce417801e8a632b1c00f452f9686007a296ca87003d116622c801e89bf137c00f452b929e007a0ddc1bb003d0c7e18f801e8a4f16cc00f45218b5e007a282c5a7003d1306260801e8383070400f45018c42007a27ec627003d13ee299801e89ef14bc00f44b98a6a007a243c4e70a85116e314801e888b14b400f441f8a62007a1d5c4e70e35072e27381ca8713139c2da43838a02007a1b6c4fb003d0d7e27e801e867f13dc00f43378b56007a192c4b9003d0c8e2738324861f139c2a0430789ce14fa0e6c4e706450716433801e832314ac00f410189ce1512047c5730bad010616e82db04c60ac201fc43b07d500f61c183ce801f11dc44540058e2a001401e803f19c100360018040800b003c002800d0e161c5408081c5059617e44c6872d0272023c2fc81010e2a07144c6872d0c5600f401f86bd1002121c0d48629003e296c15287110a2a1c8c0c8800f000a00340e6871d16461cac1838a1b0df21c9c18288f4860f1c5401e803f011e1af4397862f0c2618a400f862b0e4604040c881c514b60a9438885151002121c0e6871d03520b2c0078005001a166436186f90aba148447a41cd862e012c19b83a3094d07160c8800f001a0014001875c8323296c01e803f0d7a1cbc0078005001a1c3415380410eb9040638a8a5b0c2600f401f86bd02021c34153801882031c543158723007a00fc35e872f001e001400687b10322040439641918e2a17e413f864d0c96322c515855306d9060628f8127851a17bc093864081ab04cc16a401f803e1e92046c2850321007e3b5801f10860234183889711a21c3c0398145089e06043df408d8f4a1d2c00187d701aa21543b581390e52107c04640d5838a32740e281cd10961d2c00187d7019a0354431864f0aba237c0c7845b0f11073654e87a4838b007c421874b019a20943fb8435089a111c64f8547038a212c4cb83f107d60e6c0c9861c838b007c421860f071105360948140823b183c2bf87b71172) (q (ReplayFast.packedGroup 6 0xd44042808300fe1274161857f0f69047600c8143023a20c20a1c35700fe0214041835106aa1274161831f09fa073c2228019105a0e641c981c90a5a20a429281650b8e0f2419a855d080e2db41ee830504a903c6078849d103103c6222831f0a560c942a1824101e2069420b835f012e082c1db834c81e3105c18f8019105a0e5c1c9859b01e2025c105834d02860eda0d2c0190349087641483990726159410e4019801e006223dc3ab0bc1006600c84798042201a23bc39507260842127c3351489006600c8829049e2a743cd447587920462239c3c50825093e20f843516920b141d58405049e095200cc0190efe0d5c1aa8351010a020c03f8399072614942e3855d0c9e10d45a4828b14f1088e5a282228837186c20d44598c361a0222bc2cb16b9079601081e488ab0b2c65144518042178a1fcc61f13890ee628883f884970ee4125444f8a72287a226c48908ad1126244845487a312241e843cb89120f2a223c4890905001e25480068847129c0034419894a001a20ac4a1000d104e2558006882311cc003440d8892001a202c447000d0fd620a80068793104c00343c58832001a1e1c49f000d0ef61e48006876f0f1400343ab8786001a1afc479000d0d6623d8006869311d4003433588ee001a194c3bd000d0bf62278006858b113400342b1876e001a145c451000d09c624d8006849f141449a4019803232740078021100e0064138824f0c1e10d414582550af214bc0c28a1713ce1d02145c435088e2d2400342718c1e162c298424f8f9a093c0038271086a2d22138cc9d0031093e127800d1061093e00c800f049e0c9401088070972116432b84510ec1095600a801300161b12127c021100e0e5c1ca82548033093c00380090042201c00c828b0e82121413887cc8517105c20240198042201c004824f000e09c43e684850e820194007801910420e641c9828b0a7e20a428c85c70f36157425c83970ec2303445d831f07410a2e1cc83930486317c29f882884e320841cc839305ba090c1388c5f1051093e0108807072e0e54127825588260462127c8210042201c3b0839907261144255864f07861574414821d8a32171a10ac0ff01c9074e27e831f06bd046619c88188043046429180210efe003c5a2855d0f360e541c9833305ea0be426f88208233003c4148119024f14fc418411d8012074a08cc0210efe20a41cb8395001204643e687b515b217b41fa8819052a049a08cc009001e00843bf8119000e074c27d839507260854138811c823300843bf8009091204643298019043a2784414421d872e0e541c98523043a15740e98333092210d4328860f05f2208208cc3950726046417a824f19da20a2127c8310912003c12a851d049e208212ac11905ea0e541c98332849f0a2c0d2421d8a462d1208cc3950726046410ac821042314744f8411980421dfc00784f702ca20b419283990726150426d88290aba148c2e34021801e0e541c980090a520ccc17a82f9080a20840108007023206960b2882c823314a41cb83990726183c2a088290b8e23642484021801e0e641c980210c1e150441488990b8d008600481d311f620c2007c397072604642578821001e001c0b2882d092210d45968021105105961cb8393028710fc2484021801e001c08c84af10420e641c9850d1692171c21a843f0aba2ba4416400f823212bc41084b70be6050c3e6800f0fc60a341478021032a1aac06489b88287050c3a081190be628ea0a1c7b5028620c415382df11fe190c3cd4143801204642f58ad8823300240a188210a0e04620a1c009028620a428681188287050c3bf8399072a002408c84f30a2606ac40381651732074a0b2c009106206940b28404834b20c400381a50e8212143e688310c3a1d820d2c5390012069412f8761080a04a424080f102b9069603281f705521ed20a1c0090a2a0462007c51500120464007812780061d02007c12710521e6c00483990f6a17ac1cb865b106217c40a18007034a073440389c5001e20620d2c5830786106429b85e104b611ec2544143969210d421f8b2d1059049e28a8399072609342e64119872a0e642754019801200641a4811905fa1d4208cc0030691024626483588077159428d8caa805f0ca45dd4007805e1f4c00187470f42001c21a8767112e10445c58b590f61001e01787d30006001c3c2803b108a14946468143103a1fbc4e58363013a2efc53280d5019e093a017c7670f420b2c0a1802f0232024409c814c82331e8444b8b8b0f6201cc017810f03fa080c00381430c72084416b81271466200430984110561043e313821e805f1e8444b8b8b0f62043c3d0803300e60514017820d0231049e3d08073028a05040138129025e025c4d28cc2821f1e8444b81430c72085410e82bd025604bc3d88a33198102463d0822912b601cc33e81a480771d9c12a810f058a1f4c17e88490286001c3c28335007621040c7812680771e8444b84110a6a0244190803b0f6201cc3f0872081231e8444b8090866b1e8444b80070f0a2a14294880d012302442f242c58ece002430e82c4821f09543b387bb0c2e043a162c2550f42050c424801905fa2d72087c7a1021e188400c410f8f42225c208827f000e189432f860b038628fc2d98c7704da01b40878cc306fe02ba12ac74700061e843e98b5d0285) (ReplayFast.packedGroup 6 0x440f1412d832e06d2086c10d0f3d007e154801e821b085431282a9021a070435a812d0c120a040df87131336025c077859e825b07e410a410d8b7606dc0d0830700ca0854154812d021a17fc460808903f6093c0f8871300d60042127c85f0ec904b60d085bb036e0c1c032871f042a0f141a383b7118209e414780c3025904362dd81b703420c1c0328215049e1d94086831112a62af4389410d842a1894154885f021a231a127c5bb036e068418380650e3e20dc15483470eca156441e820107a2022467f81fb10bd06de10a8653055206dc460808900be1e7c0fd8c35049d06de154828305021c4c0db828305021c4c154879f093a095c0f18764849f030438941e38552198a0d0c1a10ec903ee61780ad01f5068610a81f10c4a0aa436e871310be09fc4608833053606840dbcc350f3d06860d0827f0c4a078c26a84d909ae183444880bf036d08565af87d1001a20fa098c3f5049d016602c805f09121c4a060c2a9050603ac1be88c1042a0a0c09880c10c060a721bec05f01d60aa40f88117042b03443b841318262249a0afc42b0552085440b815f0dea05f614081b90535057e3cc837d042a205c24d82a902be04de12b813682bf05f410a88170d460a5406d80ef10162c9404b811508be127c0af85e714d9127e11f8a6c86fb0df437a819d0f31126e02c805f0dea122614088c086fb065c3cc421596be1f2c48d817d96be1f2c07f817d0a7208541be86f5093e06d614081b504e623021bec21516be1f2c2dd81cf02fa229429c80ff093e0aa402c879904ce07bc30b8441052a202c0d584af09da164c31286a301b628f448a421582fa14e40c281df042a205c0fc8279051908565af82150f9507e6154829a82fb0aa422084890c2e017c13981f902fa07dc0c286f50356068440784af124a15741be448996be1f2c15480ff0912126c12f8097037a30dc37a82811182127e072881689372d7c3e582a901de126a24ec0591865126e348800d102d122615481350911110615485030a1a144c2838813101e04d422084898dea0efc12f80ef12921d7a220c51308570aa45af87cb001a1ae440b4135855206e409a869304bd0e6630b850d0b3232a45314381862e144c30b8b6286d710841ab4113887e11da00bc0030e9a1e9c3e081130eda0e0400b41138f821e9c1b580b510b62164001874d0ff611dc21a876d0702197c089869087031f043d3836b10b2000c3a687fb01d611dc3b684350881005e5c588970c1634ac00b436b8eda1e9c3e088cd0072193c2298a3f164d074e1db8096837713040dd81d286c30f1452a43438756175a19dc76d029a1e9a157c9e70f1902c60588758842710d41a1402d827e00b40a040bb81760cea101c1a10d49074624980a3092102460818091020904ee152801f8382007a019c26900d608a2013c897004e0d841b5820303a21c1c03982af021e15ec2be8577030a0674428885d10b61e3c0198435073100ce44b802706c20dac0e88707040601cc08780331125009e09d814d0426009c62b812f028201cc198c6550575009e44b8077028204ac094870700661d0c013822903fa0e0405780968427224c09dc2130716315c21584290cb2126c165813b0661084e24d82cb0426122415e820f0661084e24d82bd0426127224dc12f0936315a24ec2cb0661126e44b812b041a1c1a244c897045201cc5c587068817102c2ba864b0bfe281c3d54473875611ca205c4850c9a193c2ff8585081512162258a4a8907000c3a8433182820cc462b845313590cc619889ac88f718c431f854b0a921132199c5190aca3042043c317095e0be43f289db0f0e13ac28489130666054411a89190b7e021a07ac0eb01a2168407a8096804b0094011829288eb16ec401847510ba11dc21a847b0ee1120644987aa88f7000c3a887ab112e224c23cc0d301a21c1a23bc36314ca19044ef8645120e18c41bc800f051911d64bf8b2c852f167c0758296889b144c5cd436d86920db220dc4650835103e1ac866887bb19a415c86070cd50e8612d85dc8733159431e85eb081d0b862ba8c730c9611342ff82e100090d361d5834c872f14f423d41f38c460cd4334406380c607ca1cac405058a01fa047c505011d0db6280836c87271b2408c41718afa268a048c09b02e1003e0078090840b003c1024133801e04ca06ac00f01a90cb6007832c870f003c2af42fb801e0bea1a5c00f06950116007804486af003c43c4355801e19ea1a8c00f17450d3e007889c861b003c1a742c7801e0b1a161c00f14990a7e0078c0e84a7003c1294255801e2a9a10ec00f166505c600781708423003c55c41c9801e2b5a0d2c00f0d29059600786e08287003c3474127801e1a3208cc00f0db5041e0078a7c81e3003c48e4085801e24f2041c329082501fe0068a92808f0edc1a3402b808e041408380db0142264c14f40218e6a00660018792801f003c00c882d00fe208410e807f10420e541c980210422201a010c021003220b40b283aa804300ac04280210106201a015c1a50056107c23c402b80fe0e5c1ca80f1061a00ac23a8397072a0d3418f8118823b0f2420340f180fe208400c882d070a0e1c2eb8337106218bc4be8477100e0f2420940858c2a049a041c1a50756107c1cb83a1063e0f241a2407f88f204743bf80f10e82000c3e6835706aa)))) (q (q (ReplayFast.packedGroup 6 0x2fe342804f028607644d4408d88d22bdc0db407180aa1ce444180630e9a11b4004864f0c960ba42ff85a7095e0da415182dd02b6190a031c05517321d240318a490e66147c39d80710aba15d42c284d3099e062458c839d06020bfc25880c906d501c639c864f018e1cc41748453089609d417040638a160156031874d00aa006444b873111e62e2c2cb873d0b220bac3a4851902da1d44165873305662924126897b0b71015613f816d0ea20b2c307873111e62e2c15d80550ffa251c21a82e9040e02344908557012e1cf41e980bf14da0fa420182f50d2220cc159406382da1d4433385a900c61d2459682e90e61018e0b687510cce164c33485fb04fe0b2c00480710a0e12bc39f84ed03561af414d815b0566097c27a853d01da0614031429d82da1ce2063c0c7003216442be839d053a1cc21a3cb2501f62b02063c0c70e610d0654e801886630d0463983410b760d1c2fc83310c910d1e334834106921aa41ce434185161cc2198c74d03d3161c00c40718032002431283110a260c9c25784c304fe199c33485930b5a16a4276830b03560c5c151874501f21a7c23e825b073a0f042048071090e07a40574313862e0c2a188c6250bf502b62c1801880472994320864513be272c3188379004602b2185c61708c10c1e1d58006829b04e40a680e8859315442ab8a110c950a862068256853b1034097802d0661066e0cd8018852b0054005801305dd0a0e001874884e7000c3a2419f833e0062135c35d06ce112212bc257058a128a12bcb2f05162a32129c359000d093e30b8ca8847315b42de40a788ce029a11bc3ab082908d621a8bac842b1c140e881428423282400c41f98b2a00620f1c61f062e2dec3f241df88be0e8c21141d384d600620e2c00d010d05ae0b1816b028506e621b83e8836b0fa41ec83d706ad066611b869683070a2c575404d813e01320b4c0cd13e505662178159088d055620c841306b2074a096c5bb116214f42ec410d8aca14645e840d98a1a0e9a063c28b0c9d031600180e4815b0e4c18140858c6218cc08c40218b9200842e340198f22021400c82a70e6a03341528773015a28dc14940ad803202141538735019a06d464e87a90eaa00fc15287730f2a23cc05680c5142e031c1f88c7106f204642b087a70c220b72062c0ad010a00641538735019a1d54479803f0f2a110c16e828f06c61554308827b06ae15843d340ad810a006400482a70e6a03343aa88f3054a160401f81b50ee61e5460a843f08860b74121861104721e9c04b85250b92026405685930846231422f87ab137e0ed411140a58a522c1a030c3d5078a022c030812d110e0482042c2db003100860528252803b18bc00486c28033008421a80190e6a00743d3810d0f461e4c0048795165a1ea421f800d0f5618942398799118a17ec2c9834b089a05a2010c01d0f4e04343d1879300421ea43078b2d001a1eac31286670b521d544d7844b151d008600e879508ed007601087931636149400e81dd031a2c240ed823316722c24585814b0f2a00341b186730d7e0b2200ec793029200843c98b0b01362c240a58b1b0a4a1e540428233046e075c00e818701b20314586804b0ce60dd206cc79300422c6c2928b091616026c0a580850466075c0c3801d0f2a0364027868506c619ca06cc0210f262c6c2928b091616026c0a580850466075c11b80d9187a1e54668410d80421e4c3ca818f0a3e043458d8cbd178e21dc585828d161200940a5809b03da08cc1088084821b006401087930a3e063c261879501ca1d543d5862510ee2f34146829306020bfc2ae81ed07ce1bec23b856f0f52151c333864f0ffa01e44e440fb835629cc0e0409589d613bc11a81b28043008413f8773055207143d181550372060c04a80fb0f561ae446086f904e60efa07dc00d0f25025607f87930f4e03ec04a87aa81f71dcc0aa81b9035600441f981c50f46007c19182a904fe1ae446086910df2036c07d810c830705540d58773038a1e8c00f8011055214ec29c8799021a1e9c06d869108b21eaa0aac773038a1e8c00f8011055209fc14d87ab02aa14ec29c879906261e9a0aac1c50f461dcc15481550c0217e449c81df054203bc07580970df206640c141df8ee60aa413f829b0f5603fc3c98885012a1e9a0e2c77304fe19c426180ff0f26071407287aa838b1dcc00884af0a0e0aa413f800905361a440d580db164a117c18584ec837712e40dd41b5859604e43d484350eaa112c229828b151e06d44f48734837f183c325417f88c618dc0bf870503a20f1c16141b7981604620dac39b0a8e1e540668a1715960fc40c282f50a9e1e8c19581a180a204620cbc60f0b49003e2b1856b001d05f662787f8806b14f401a413786921014211412d812e082c023811f062a30fa070c46701c22c92086c0110702057a060c6b702c901663778ae3006f06945ed403580ca0f141a64011852a0854154817d042a0aa435c879f002208541548059006e0bb401a81ef0d26045201ac79f042a01640608011006a0aa409b81a103821d940f18121186a0d0418340c180220bd40d088370552099c0e283ef088212bc266855d0eca099c15481371122078a008c2150c4a0aa40db810d10761e7c096801103be067435a87128023085409682150ca60aa406080590e261d9409b885f00e6) (q (ReplayFast.packedGroup 6 0x4640b280eb161214941268b0b18e207840eb8233061903ae00e8753003e1d5a02cc76d003a01643ac800d0a7e1dc202cc4a1008f1d5c00e80470eb209fc22d89e90e6201640cb83d303ea28c202cc757003a011c3ac813b13d20ca439840478eae09fc00e845b00061cc400687710a7e1db402386710ed21d4c1268bc703560aec35e80eb065e19a2023c01d0eae00343b8845b04fe183c2a6403784ce0e5a00ec01d0eb200343b887570c4a00dc3b780030e621d6c1b180470aaa016419380f30ea600440a186790ce61a74098807b01c62a2c592414382e609ec1468185031607c43b4870b011a0ff2098c01d0eb2000c39887570eb60d8c023855500b20c9c079875300220fcc19183d500ca0aa430b86990262058c0b580e304562c94246848f132a284c06182f5022e03bc04b81d50eda14341248bb482630b54168822f014e050a079c0030a2a2f4c25f8675137219cc3738683009e03cc098816b02860b440a983b28263091465240f3849a2c2c35d81b102d501663ab801d0eb2000c39880590eca03cc09880110ea504c600e8759001a1dc431281cf038501663af8513008e00743ac800d0ee21d5c31280030c2e1d6c1ea89f907f2078c4ed846703e5011e00e8759001a1dc43ab862500061cc430b875b00b21d4c28a80470ebe0734098876507aa27e41fc81e313b605440f9c5f3096e248c1474047803a1d6401b800d0ee208240018731078a07cc3b2832307aa090404b820b076e011c4db8412848318942d886690692095c54682b108250826312840e80b300743ac800d0ee21d5c31280030e62185c154801100b20f1403289fb03332ffc030809680b300743ac80030e621d5c00883d50ee2189430b875b0ebe27e422083f903c6276c0a884b7096a248c02c4037803a1d6400187310c2e1d6c0cc800d19321dc41b186450c7e110c2f78085051a31c43a9875704fe0aa400888c1006e02240304037803a1d6400681990c2e1d6c3af89f90fca276c322863f14ca05442218631006d07861268c7101a9066600e875900061cc43ad819908ee272c1b186410aca15a42b080cf0bde17ac319828d004602141ab8c7102ea1d4c0f08208846f054401b41998eae00743ac800d0ee2189431d843b088610fc21a80030e621d6c2aa836301e208dc154875303321db4514866906220a620ccc5150876185c1b184430aaa03c421f800316121584585824d03320cb417d8b38846f00743ac86170aaa09fc00687710c4a000c398875b0b721a444b880db0eca2c944ed83d513f2117c2fb83c50cda09ec11b8241065a151c1c4429986922a3200ec01d0936087c3b7401d8eae0d3c24d876f053218bc3a9851505961d6c066803f09461db42cc801d0ac22d2c47881188947126c250c4030edd0a663b8849b0ede0a6407f80cd19061d5c31281f301790a663b887310eae1ff415382990b71126e038849a893f17c40cc449b89361da43f689250aba193c21a8997019a1cc44f48756893b1d4c24dcb5f0ead0d3e4f4873086531fb44a5417982f20d3c33743118652020c21183c507ea117c3af8765001a1f941888770892b000c3ee448980221ee21e0c3c1089111f6001874e88db145c5cd446380061cfa05ec27f057602f40e1446184be1e2a223c015088d115e04684e288ab1eb4227c0030e6d06d656684d312ee13442b38045096606d2223c01300160a0e001873c823f0a0c3ea4019823e00620a6c14d003110be24e80188307060c00c4027804e00620b8c17100310e861d08018806700cc00c442b8d660062087c10f0031045608a8018884f137c00c4415940e0062204c5710031100e22b801887ef16ac00c4041808200621f7c54500310836106801887b30fdc00c41fb83f6006219ec33d003105ee0bd801887a3113c00c42bf857e00621e7cc0d0031032e0658018878f17a400c4201840200621dfc5a30031042e0858018875f197c00c43a78e8600621d1c6e900310e4e2e080188723225c00c438d944200621c0c64300310df64a9801886ef0e3400c437591220062074c0e90031096e12d801886d728fc00c4369937a00621b3c95500310d3648280188697182c00c406d80da0062035c06b0031085e10b80188437086c00c420f841e0062136c26d0031096612c8018860315f400c42eb8af60062039c073003107fe0ff801884c7098c00c4227844e0062112c225003101de03b801885d3163c00c42e18b220062110c221003108a61148018859315dc00c429b8b1200620cec19d0031068e0d1801884cb099400c426784ce0062134c2690031097e00b825f04ea0a943e04275802e1f6212fc2db0fb1087e22a8018842b001c20c837f079d07f60fe8018840f087c00c41d98c5601520dfc7ad00221dda092c3af0b9a028424a40b388c618dc30a8427078e085456586a1016604920dbc635169906be609810d0c8a2534012837703160cb208fc64305b902de08f80b70241062641e8837072206fa0adc3ab0a6e1782091c13908e61f2a076c5ff0c9502362c6801880c7116c02ac0550e722d7c0318a4900e322bc00c406380c600640d7873080c71d240d480630ea2231444182c9085e0e7400c859100e21cc2031c0190e92018c3a6846d0e66023404cc0cf0df90236063846d0e661cec22881a90246109c0e48acd011a02fc04c860b0e61) (ReplayFast.packedGroup 6 0xc3a78113003a0b2c13a80b5004a00a41c88b8b023e07f4435879700e600b43f08145025e056404b84350892014c248837f070a0ea440a8417125505ae154801109f21a42089c01d0046000c22f81130e9e041c05a8025023f00a41ee410780061d3c00e839110d600a45c581fd0f2e01cc08381448227039400286251515042e5778b47018610d41d740058596001207ecc9d023e0e4401481fd02d5001600e87af08aa0fb4089802917161dec0fe80d300e6042c00287e102e202240298775055a114408b8d0101fa1eca0b5cc9d023e00a408f8b8b000a1c24069836882270fec3de408981120454035819d0451041e03987e1027a025c12d812f07822622011c43f168e19045ea8c9913be241c3188379020e069414684cb004610fc5a381130a46260c1d482cd08de05aa083c43f17aa32644ef82e505a20b3c0b18107022507f60fe82b884030cd401241f985960532059c437016505360a6801c83eb31dc00e41f3828a00720eac3c90822001a073c0e7087221620aac7d900fe07cc0a980ad003a0754549801d0fb202b4192812f18ee31d40aa865483e710243ec41f1867603a20eac30503a9078e400801c83c3112c00e41d580ee2e420cbc2a1003905a6097801c80d312dc0344155861207e209bc47d0fb5042615b89608117116c1f185ce80ff07a403f4083811603140b487ca80ff01fc202864e80ff01fc2ba864b0bfe105203fc083004a0e3403f83950d51022e06287d4810707a40cb8639010604240ea4083832e18e409b8257010605540458b2d084611cc1ac8611012e17742f083371286121a045c64f03c2020c09b808b032e0b144f08ad083c3065c0f041d5877a0752045c197011607861de81cd03ab19240f085f906b213d20e6c6390213101412b408b81160cc40cb813702120b144d5888d00e23452084c42308260cd420e408b875604dc04581e3032e18e412b84228117020c1d58155011604220aac26114490426129809681170eac0cb8639011607340aa408383aa04241628082821307cc0f481d5032e2a4c00a800b0026111c17682ef03e2117c19a835919a607d432485f9021226ac3f2853e82130eac614810883eb065c0f981f483e3065c0f9863904ae07c20fac63904ad07c60f481f083e707a41a4840503e319dc3244035802a002c009844715a20bbc01a41d583d207540f1c2710c9d07560ea83c303c319a433585f90ba619220eac1970c72108c0e6c13704ad066623187ca832f03cc639418384e61f42079c28b003901d60068025003a11cc07982a116fa1f0a00bc01700e9059e143814e82cb063c1184029850e0a14014814f84fe1dea0a1c2ed030a063c22b870881fb105c07e410f8cd20092076c2e706721faa072c00d004901d609c8858805b00b409e842900ea1122014c029029e0c04076402980e6034c3f0813d056a09fc0a1810f0052068c0a280e50032054e09c87da81cb025c03980d3027a054c30280ff0596039401282ad1a02045c54184010cd1050e08781a300e6034c0a2813d085a0ad43f081530c0a050c0a7800b074e083411d866701fe009407281328287034c039813d056a050c1808164828718240a1855a82cb034c03987e1028a043c0d1855d003218140b3410f80e6034c0a2813d085a0ad43028227021e15741c5800b06ce0bac0b28167886a03fc2d8802501ca24b43ed416580e6034c0a2813d085a0ad4113838b00160d9c08787e102a609fc04b8053055a045c0908a8308920fd20a9c115033a081a0a7c5ff02160804005414384760892099c0b10eed04c60ce833c82371eb40a487c0821b14fc01240f586da0092079c28b08e503ae326840506de192a060c815182e20f204fc167013e269a02ccc990aca044a012c8030f8a00943c780590182217421f8c9908ee15742b2801d10a20d2c0cf826506e90306012878f0f8a2d7c06084950ea10306012878f0f8a030400e85fd0bf20aa41c888f313f60d2c23c811501ea0da43838647079d03063b8864d0c960c0424240598182011c02c40c190a201643e2834d004a1e3c5af87dd0012000c3a882a9002203044ba8817078a01940cc40c1818600744bf848080b301643a88495004a1e3c5af87c480b300943c787c5055201641e28065003a0d845ff81fb08f1016602c87c5004a1e3c008885d0012200c40b828f139617bc2f9827b0c7e0dec00f8441062e11ec04a83db0181016642e8803018603ac40b805910a2007417c8481021a10d423b405980121f14012878f16be1f7442e801101d6205c401801f062e11ec3f2805913b60274532823681d7030c3e280250f1e0aa41b040278242046c02f8660804b009c241802701d62144012880300e200bc42e40eb804e009407f8803031e146c1268bf305aa04cc146836308a22f4c0b1814f04f619cc05f4025803a200c42d840b10ba03ac428818f17e6147c5f88c13051a133c012827b0ad60cb2075c0eb0039016602c885a81d7216c205885d00b3200c0898474804f007401387dc808f060c00ec0470ede01642dd801d0ee202d43ac821f008e1dbc02c875b005e1d4a00ec0470ede03ac3988b6f01d61cc4023876f00061d6400e85010cd20d641c080e881d703ac3ac849d008e1dbc02c875b005f0d8c532809d177e00bc08c40eb81fe011c3b780590eb60d8c532809d177e))) (q (q (ReplayFast.packedGroup 6 0x236c1e287ca806b00ec03581ff04820f1400382750fea08f2003c3ab000e104c0b18029037202fc01a8143074108f63bc823d0316064c322863f088618c4196424183fe1de4035877d0a3a0be408382f7040a158c08c877917e210c4028420585f2147410289f283ff01ac0c0c18f030102ae13881fd04c207ca01dc77700d600ec3ec80ab064e048a055c06b0eee1f2c0c78aa9015504362c982408177047c15282df04ba058c087406b821a001405d401d80da07cc00e8169025611241bb806b03fe09aa05dc0bb0219085e074820984120e0205dc0030e920e4405d8217035a06e468a836b0f7902ee05d80d30e11085e09f81f302560a52086c7d505ba09a412c810d051502c601480b083af0b840eb415782d2050410b82bc8207055c00c409181222b6c081429580e61c22145c2bb0252025a142c43503e509c609482ba84c301b404b425787ea058c1b842558402043a129c0030fa1092619f8241064101ae035838b06fe0f84114405780da09a416b82a70e9e0dac1c881a9025605a43cb8b2f00ae20544dd803383460ba4019405780ae0eec057424584fe14ca109c07301a607ca040c78d102a213c1098080846b17f41ef820305e10206040878c8457148c40a85250f1a1464427850d042602063a780030fb602043e1421380ca0a5c3e141bd80061f6a0bec27f037a05f44fd41d580e60e443cb81c7850e04ac15d416d82561e5a086c27f0f7902fe0d683930027084c009405381561dda00ac00302d9004e03f8053002610a405f8015140211f200ac053002610a405f807f0756075421a8139107a28543a74013802617542a885d100a60eac1c5807f165e26841e284470271004e0d682c9021a014c1c58d150026107c29e8ad10aba2ada009c0150026002c17682950756177c1a281d3078a08ea086c05307560e2c2b98537038e0a5400a801305da0d14138816a80a704342dd8a01035a014a086c38b021a08ac2a881ad1a2908ae086880f048220dc11587e508be05aa086c23506b6043211ac2c9046a0e2c0d689aa846b01fc21a855d048a0be42ae8234848b2054427851d05f22dca120c201024e009211fc11f02f108c607a812f046108ee2238a928473047c0124237823e043a118c295067d08ae0978178844f078432682258bfe07d210fc7d900fe1f6a10cc7d505f2159428e8333020e0bdc102c2050999083e09a8352841b01b40a0420b883e0d0a058c169086502ae055855d01621f5428f8c04816302ac04680b0815702ac39c8b130faa033405889950c1e235a104c1290282083c15e40ab815602c43ec820903c2069c2048a9284132cb43ea851f031e2a6c5e640ab8f8e02ac0618209005e1f6c079813f03e604ac1c880730eb9082605580c9019e14943e38209097e19fc36a820b030a063c3ea8c9d011a0c94307852f086a138c3e582f50752284c66d420b8f8e02ac06480cf0a4a12fc33f86d504121eb410587d5193a07840d3836b1525082e00487ad0192033c3e381e5036a2b343e5831b05fe048421089c10fa20dac2a98a930bfa322a104c7c7040d02ae14987c70156081e01787da8157063c05587d483cf08fc15c41dd82561d720e8c1a703a104c609582be82430a4c14680cf04f60d5a02dc05b01a6048202ec129025604541c8875d00ba01cc0988097076e02ba0ebc077045107460f08a92839b034c068875c839317e42ff8870838b17e4087415d8252057209ec593062604d200ec13d003905060a0801c827f04fc00e41b985fa00720d6c40d003901b6036801c80e701cc00e40d381a60072068c0d1003901de03b801c834f114c00e412982520072095c12b0039067632985b6804b199401241798cce00920b5c66b0049058e1ac802482b31484012415788fe00920a2c5270049050e2d48024826b0cdc012412f8a020092093c6230049047e31280248227187c0e240878c3e021a085c6150cb5041e221821881fb187c22640e78c2e079a072c61f08d903862918998804f0aa401340bf878a0c1a054c3d70371029e0e9833a811f18bc32e4081854a08e203dc539026901e60c8808e80a7130c073404f854e1a4a01ec0a9007900b6326864b06020732014c3490049006e00180c7000b006c00280228037008c0728113003a000c165862500aa006c016810b005210d4229844b03a212441cd8997019e05ac029804f04ea00e45be807112a201e40d383c6809f000c1d48525049a075c0ee804f0d0a1a0c33981ad024d014e1b58ad08053007407280030c4a0154085801b05960d0407e82750a320794029816b0051014e5668003049a075c65e8be10132013c05f86830d1607240938255159606b4481402d80460074089800301ca189402a82cb00a600b4089802300a600741b5844b08a62544009807915a20bcc0a1818f0c1e3452029c00301ca18940b580548037000c072862500aa002400e82cb0102058c2498373092e10d421b834104ea2ea400d810b01fa00b40c5818f032600441ea8ad301c2029c339896902f20b4c36685c303ce0c6a016c0fd031e00a200dc16300120b2c072801d092610d41a082751752327421b807b0006189402a825101fa14640e486cd0d0a00b40088029049a006c65e402d82c62ea424b83d515a6029c18d82d30b8a309a014c3911716055c1d740238052008c08340298046) (ReplayFast.packedGroup 6 0x1460288017000e03143ed80f30151014600b800700aa017200bc007018a014431c80b1071a005c0f840b180a2001c035805d0aca0246496851f17920f9c58c405180ba00ec0ff89e900a1017e30a835501210176003805d018a017c3bb80b1116203a2058c05d01d601aa02ec05f000e03143ed80f30162017c00380c50f5a087c3bb87c704fe02dc041805d057502de035829f0bea2594265894a816307fc054c391039a01d202fc05f0152100c23040a9800e017c062806b0aca24b421a821680bf02a43c680f300bd02a65af80518f8603cc02887c281171f1c1cd898707d60d5c3e88547033a13fa044c3b501ba06dc1ab40878f8e2ef436185c9048e0d42042c3ed0ef501fe09f81f3025601cc141407583e604fc03981dc80c324dc003404f800e031402780290eed013e00380c500c2013c03f800700d60c6414e404f80d60be4027855d00fe1f6c0df8c071425018600380c51162118403a806100ff2d7c273406191620184230407593ce001c03587db0f961eb40df81e900ca14f41548465025a172c0fb85930a0e06ac127810a809f01ac28e804e80c3001c3ed87cb053a07a44a5812d0c9e07440c28557044101560358b13053900b64a58cb100a9009e13f809704d203a2003c06b004e00b400382cb01d204e42ac80a680af09e402b8096804f00b4035802700861d3c589878d00b7098c16c82a50081010e4f487c2804f009c021806b1626016c39b40278086018401689e900d600b458880c300ea07840d38027155d01d632781f304360b72030c02d13d203fc03580430a3e0b2c00384af00ea1f040c78ab7162222a444c83e70bf205e408782dd0b26117c1c080e7024a124c0a381b10585010e016800700d601fc02180850eea08dc013806103c2069c56840618c9e040c030408596be014421a81e1034e2d1c39b8aaf019a0e6c50b854706562b2c0d0405180a2193c1708301044a2aba028c64b0c9a07840b84043800e01fc016806b095e141c00c87790e6603344a5819303162b2c1c68461061e08743ba8509099a08fc11b877d05ea01442c9845f134e125c1858043145901fe01689e700fe02140f081a7004e2b42042c9e700bf017c327822500c101fe01689e700be17e42ff807503ce05e203ac38d005901460b082dd0486036201bc287026100b60168036809f0be40548b73087a081201ec0db011500de01e8037009e1eb407f839104fe07d41b5809705760dbc03a823a809f013c01e404d92ea033c28c82f903ca10c405480e1031601444dc83870d06013202cc391045201b4039814f012d00f601e800700b201aa03ac12b01120d7202cc7db0f8e016201bc037005a1dda030c2e100e9017e325886f0c9900de01d803680b7047c02a4037805a00da01cc64b0c9a078401c4037806e013e39c87ad04fe0e441b581cd03a202aa01ec023000d00de099802d800a001a008c0230265001e008800705ba0e040b1810f0bf200b2008c011000e006613182dc802300640084029871a118200cc007003208dc07f80408033058c00c4011800e004401481ff0f8600d608f82a705be09a41c08259048a03bc02781cb050231aa008c7750e660a9c0084029800e01ac01482dd0a3e090c1c081d302c61d340b58565154900a6003806b0a3e0b2c16d82a702ca139a013c12f02b205e2008c2df0702058c11b400f81860a12003c035000e003c00180c700d6009c0088619055203cc01680f50392018402f806d041a07ec0f980b90186034c5fc86f4804f02c4035800f000e000c06387b9004e0f14079864f083200a40b8402780fe1ecc4ba80c301e607cc327803d024605c2009c5930049001e0358035001e02c4001800703fe09cc227801300061cec23b843b08860d8c2aa8c130242062c1ab40138c32047c28c827f047e043c2c9845f068d001e00980070022016c40a80270a3a00dc12f405b85520f14032805b17fe02dc0fd8796804f00441b185190ffe18641ea8321102a0be4089897514262fc40618289030a01440138387098a10942fb402783820aa408f84cd095a0e0c2c981450b92009c12181ef0222167a003c1cf01d6097c0038321010a141c434820e810b0044075825f010a1574083808702bd03d60b181c48027004c3e14007878a001a01bc13d02260fdc07a8392802703ac12f80370a0e1474083801305920a6c23980f5135500de0758036812f09c40fe8096806f097c042855d006e041c3dc80870f6502161b1892f179a191431f8051088602120d7c27103fa045404b806d076e2792075c5650a3224bc0d740b18402049c087400f801e02c43ed4061855201840e440b181e603ac32785fd01620dba083c13507ed003e01a806b020e1f6431c8153001e1ce418c87cb075600dc164829b1526048e0148422801f1f643e381230a3a0be421882f717e2003c17c82f7040a110c5024107806a01ac10c87cb0c721f1c0a9839100ba08f439c894b020e062c0c98c13065908f60e6813e80eb0c045684035806a01d406ac77700061cca03ac03500ea035403541ff818e1d3a0c0c003017d035600180c7030204da03ac0350e7200ee589806a806b00d401d878d01e6193c326830105c217f40588ad0807701ac01a803b0a3e03fc0c780bf04ea01fc1cf8075102902fe12680d480771f6c079864f0aba0dbc014818f0832)) (q (ReplayFast.packedGroup 6 0xcc06b400180e200b4000802b003e00c407f801100f209d4029800f04561ffc3c6824d017e0b540c6818716120d8c0a58c710ce61a9c357816f00fa026c49f400f803e2efc532809d007a00bc13f8097168e2bbc036800e807b1de408c855503da0a3c061827f06d607d404280aa805b0004015801f005a00c601589e9000100ae01881370056000401e805700f209d40248061005e0352030c137033201e413a80490a46073c073831500c202745df836314ca1554090811906ae05dc343828f079a0f9c17a80a90c89018600180ca80af00c409b800516de1ce201ec031026e00ac000803d00f209d402b80d500a6000c39d802e80bf02b400540578012116c07081c101ce01ac18a818313b6036c15185ff01de306a01ec031026e000400281330e72070406c8364806300c4000874f00c204ec3c680cd102a012c0828b650e9e033402b8291030a06340c380b115be326a018c001004f0b2c013402b81020054000845b014a1f6c0a9829d019a00ac3e580310eee0acc294804b12b203a406d8243132607aa015c001002a0a74066861504fe00fc31787c708b600f43bb82b3023614945a5802b00be0ed404380b591e2158408c405f8c2a00fc04789bf0b3a0b8c0a8805e807b000414e861504fe070407380d9062a094c01e89da814b020400080b708b609fc09d81e3016a02940ff40b7800202d4030c1e300c102d600a814c8103020409680b50002116c13f813b126e1d3c052c8150f1a0334294804b12b2036c15181ab014a076c0c28243013e075411440b58002020449b806181ba027c1b58b2f008a02b4062806118ea040c0b6408183c60002035c1bb010100060358047000102c60ea82090246027c114408583722b4203cc0e1026a034c04283ab016e01e411840a98aba0422049c055015100060358001012604f405887c3016a031a058c7c30162031e13a87750f5e00ba05ac0d3010902c609a80550415024e000813d0059022e1fa835f042901961ef839105e100b60068052800301ac01680b500ca000408e4085825e038409a824880031f0c0638275022203fc09780eb039e03843d98523002e0a3c14680c3019e02745328bbf000204643678687010a0c8419f8159011606b40dc8aae8117038410980ab0bfe02c2042c11101fe04bc0e783f307ea080418e8a03079a021417a807301250006173800105ca022c1e686890d59005e08882790bde09c404b863f022a01b400b411d80ca115205ac02d00ca031c05a87db0197054c018c0e9022a04a40a0803104360422032c06b005a0b2c1318125019603a404f402d80d600b407580e108aa01941e28391035e17fc14380ef0c59020609780e104020c7c040811c805b0c9c16581cf04c603a401640cb835a055a035c13f019601aa0a2c18505ea018a065c0050196014a035c13f000a03843ed813301d6044403585ff012e026613280e880d7026403582f50aba10fc4ee8a2e827f01c409ec2cb029a1f0a098c04500c10146165813900a103ee07d81d0825b008c44441258222098c0928108815302a4092c0310451027e041809f165d013e027825e824705a40a04007897a001a019c033000d020611a8006805b00b40404047808e001a08dc155000d045e0d18006822705ec0034111833e001a087c02d0311023604680068197032c0034109884e001a083c15b000d01c603880068207066c003407b80f6001a07dc277000d01e603c800681e710ac00340ef8406001a075c4f7000d039e2da800681c30c9400340dd888a001a06cc52b000d034e0c880068193327400340c787de001a062c531000d02e61ec8006816f092c00340b387a2001a058ca89000d02b61d180068153084400340a794ce001a04fc2eb000d02662708006812314dc003408b805a0652044c02d0605020e174800680d71374003406389c6001a030c4e5000d017625d800680ab02b4003404f8a72001a026c60f000d01161828006807714ec003402d8986001a00bc55d0451001e0268055002e013c01d8055000e031401687db009a09d40f487c70c2a01ac00b804f0a3e063c04c80a71622193c02283e503a205fc1f4854700c100b602e801700aa01340278083007601ac00b8055009a013c0c78063156e15744f4802c80c727a40314083802e0154026804f010600ec3a74083809a015442c81d310e601760268007018a139a026c06b000e185400b8519009a03fc048805d009202a40628777019a0cac05985bb016e027c08480831822062c0c984c701120d345de82230b8e008407d85c909162fdc04540a9815201ac28c805d0122013405b8109030a02c2044c06b000e185400b832b016601340b08088816309fc5af836b04e2078c1c081d715a102a602e809100aa2d7c3c6405d800e16ec08d805d0762013202ec09100d601343ba82630a32017405b8109030a075c1df8227155d0136054800700d6005c062809101621f1c3bb829d037e013436987cb01b60194154837d039a045a058c091015202c45af8732816327a4054c0070b76046c048877513ce1cda048c06b0a32063c04c8091014f09f406482908123005c003806b0a3209440598acd036a018617f812080bb1f0c02ac061002d014605380e8802f001c028806b00ba024402880070c5e01ac02e89cd018a005c3e38563031e32fc440827b0659) (ReplayFast.packedGroup 6 0xe2003c00180010f1a1de40058017086a284a000c00d000e0064004855506c600141268b0903022c2c25f814b00021ffc63886730d4e1a6400980a3013617340ed801f003a276a000c00d000e006400483f3029200bc00080ed0b261ebc22f82388017001c2aa800f0f1a1de404e8bbf065a05cc00d81c70e05000e003800d0032002400783630292001400881b9035a000c1268b0903022c2c0a580230ffe20f46388201024e1a9c01280130b2629a2001c3630f1a1de43c18ad1013a29945df80030402049c0908021030a0e440058628802300340028007003200240a480150046004441e4023805e000408687ea802b00340028007001e05243c1801180060804008400f8222073c0068005001e0e4400a8435037206b45098b470016005c0cb80370f2d005e00380190012155404e8a65177e046401386c9002e0222001c3f50005000643e80008043280c0014013802605ba00fc01301c500762748000803314340004017862e000200ac0030722084c00b80150f2d005e00182130722005c14780c302ce02aa007c0030912000c00680050222001c0a483f50402049c5018391002206e40d6800f001701cc079800a8023000c0938a030722084c007c06505de101a006c011008e003c00681328023003400c8010801b003400cc00f01f60322006c00f000e1f6c00680190002003c0098003039e1f1c286861706c62efc04e8a65004e04640d280e9062a1a6c3788115028e095c23887d101c62c9200cc00f001a001c3ed8153000218bc2cc850d01d2090c56781df0b99003600781530019005606882870155003600780210722030c03a4007838e005400380c3001e09d414981850019001e01c8015000e040c00c4007802a001c08b8019801e09d4006c05504fe01641368096800f003c00e8275002a00640088797001a001c0c2828d04f2241c21a80aa800f003c13a82ed000e015403180f504b6016200ec00f02a6117400dc21300050066001804f04ce02cc154807b085e0bb200ac0390722000c3bd87c30f5e11dc21a82128023003c008401381fe000e00780010032006c011800303fe1cec30b8015003a1434017836314ca2efc04e8121004e007c18b8555030603c41968127040205d400984ec804f000453281190d620d8c0908069065a033c013401f83fe006404e8a650e762efc08c86c90aaa0cb40f6808902e60a3c4ef80c3086a01fa00ec00f0032006c0118003002a09d400f802905660072014c2670075007e00a80550756007c04885d7035a06e40a1839c804f0ffc04a401d8062113a00cc00f004e1ddc00c801d0f8e011c1034027803200a404b827f004d00a6007804701321f6a013c00f0f5900660078739003204cc007804d019a0234064843503a2285c1f8805d028900660078739001e033401080c9086a00640e84021801e320c3ed401d801e00e400e8132803f01541d581070846058c12d401d801e1ce43ec8aad016500661f882f5022500560078001003201c409b8275053a18bc5a5850d0b3200543e3861b019a00fc00e80d5016a1b0a00ec001001e044414e801904ea166400a862f0272042c22f801d08aa09fc1b581f5017208ec01580770452106408a841d01f2057200ec001019a186c2cc808f076a1434450899f093e0b1a00cc00f002a0a74066801d003227441a0401d803a003c31c8132803b099c0744019837a003e00c800f004e04fa007c0410032003c05d811f04aa047c00f4019803207e403880428033000400c81cf001e00b40fc801d0b760404000802d03fe145430b8071102a0084000804b0b3221f418b8bb3007a0eb416083b9074900860e780710f86043c0f18391000218ac1b581c300be30ea00ec071071a216200cc019003a00a4000802d13ce1df43ba82a708b10076000802d0032185c165807100521664286887d003a1e343be8733011e0c5c235850f01fa0b0427880df096e08cc0d980210d5e15a40d2401d800200b400c80290c2e01c4286859903f2205418b850f09e2036c0d587810f8500660078029003200744f38782803b01c415785bb005a0b2c074826901160e0200cc0710596016c0a6878c801f04fc0078019006a0004016801d003216ec080813f001e16ec000811f005a09fc0f181c306d60e4400f8271012e017c07b838100da019c1ae83cb015d0076038801c804f000408f82a716be16ca00ec2ab071a009c42c400f801e011400e80ff0596032421a804913d200ca024c0010a1a16641d48c090b9a126423480a105860004116822f073100ce01687b2803b0004007804500a2012460b801d03b200ca028c00f003a1cda024c02d003a1cfa022c039001f0004022800f005a07e40608caf0f850116000800f005a01141538937102a106c657883c808b01443e1403d80020fe42f880e48077044412f804f012500b6038802c8073013401c40338e8a0076066804d011a032421a81e1034e285c1f8818505ea018c053801c806300c4000402d83f2010c0fc802d0066294c0f181d506d6027c0cb8b2f056201141c740338f860a9413f817d05ae09bc1454031823e16ca016c13d13d2003e09e81e306d6009c0078b2e8057044401d80830261007e05e8000803b182402e806e801f09fc1a681a904e20a2c0958381003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h3 h14 h22 h26 h27 h28 h30 h42 h44 h58 h60 h64 h80 h90 h93 h94 h95 h106 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u143 := (R Z3460 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4100,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1056,Z2203,(R u121 Z2936 121)⟩,⟨(R u7 Z314 7),(R u121 Z1276 121),Z2427,Z3328⟩,⟨Z547,(R u42 Z1732 42),Z2646,Z3821⟩,⟨(R u65 Z853 65),(R u101 Z1934 101),Z2791,Z3989⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4120,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1124 u94 94),Z2276,(R u121 Z3036 121)⟩,⟨(R u7 Z342 7),(R Z1392 u95 95),(R Z2482 u128 128),Z3443⟩,⟨(R Z598 u80 80),Z1813,Z2663,Z3920⟩,⟨Z906,(R u101 (R u71 Z2000 71) 101),Z2824,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4147,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1174 71),Z2343,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z436,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u121 Z2529 121),Z3609⟩,⟨(R (R Z702 u80 80) u94 94),Z1858,(R Z2695 u124 124),Z3949⟩,⟨Z952,Z2053,Z2863,(R Z4046 u27 27)⟩⟩,⟨⟨Z185,Z1217,Z2383,(R (R Z3235 u64 64) u191 191)⟩,⟨Z506,(R (R (R Z1658 u80 80) u94 94) u128 128),Z2591,Z3670⟩,⟨Z765,(R u101 Z1892 101),Z2755,(R Z3969 u14 14)⟩,⟨Z1001,(R u121 Z2109 121),(R Z2911 u128 128),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4104,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1067 93),Z2218,(R u121 Z2943 121)⟩,⟨(R u71 Z320 71),(R u26 Z1296 26),Z2435,Z3357⟩,⟨Z574,Z1754,Z2650,Z3866⟩,⟨Z868,(R u101 Z1938 101),Z2795,Z3994⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4124,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1128 u94 94),(R u101 Z2304 101),(R u121 Z3040 121)⟩,⟨(R u71 Z364 71),Z1428,(R (R Z2486 u80 80) u128 128),Z3472⟩,⟨(R u93 Z628 93),Z1819,(R u60 Z2667 60),Z3930⟩,⟨(R Z916 u90 90),Z2028,Z2834,(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z160,Z4152,Z160,Z160⟩,Z1191,Z2359,(R (R Z3205 u125 125) u128 128)⟩,⟨(R u42 (R u26 Z450 26) 42),(R (R Z1579 u27 27) u29 29),Z2557,Z3635⟩,⟨(R u7 Z710 7),Z1867,(R u37 Z2703 37),Z3954⟩,⟨Z964,Z2057,(R (R Z2881 u64 64) u184 184),Z4066⟩⟩,⟨⟨Z284,Z1222,Z2392,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨Z520,(R u37 (R u1 Z1677 1) 37),Z2613,Z3696⟩,⟨Z777,(R u101 Z1899 101),Z2767,(R Z3974 u14 14)⟩,⟨Z1006,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u57 Z2922 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4109,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1106,Z2222,(R (R (R Z2998 u90 90) u106 106) u124 124)⟩,⟨(R u71 Z330 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3385⟩,⟨Z581,(R Z1762 u106 106),Z2654,Z3900⟩,⟨Z880,Z1958,Z2799,(R (R Z4000 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4130,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1139 7),(R u101 Z2320 101),(R u57 Z3110 57)⟩,⟨(R u1 Z389 1),(R (R Z1444 u90 90) u124 124),(R u57 Z2493 57),Z3501⟩,⟨(R u93 Z637 93),Z1831,Z2679,(R Z3939 u14 14)⟩,⟨Z924,Z2033,Z2847,(R Z4037 u27 27)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4157,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1202,Z2371,(R (R Z3209 u94 94) u125 125)⟩,⟨Z467,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3647⟩,⟨(R u7 Z723 7),(R u37 Z1873 37),(R u101 Z2729 101),Z3959⟩,⟨Z971,Z2061,Z2886,Z4071⟩⟩,⟨⟨Z289,Z1226,Z2406,Z3318⟩,⟨Z526,(R u101 (R u65 Z1703 65) 101),(R Z2619 u179 179),Z3752⟩,⟨(R Z782 u14 14),(R u37 Z1906 37),(R Z2778 u22 22),(R Z3979 u14 14)⟩,⟨Z1018,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u57 Z2926 57),Z4090⟩⟩⟩,⟨⟨⟨⟨Z35,Z4116,Z35,Z35⟩,Z1114,Z2267,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z334,(R Z1388 u95 95),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3424⟩,⟨(R Z594 u80 80),(R Z1787 u3 3),(R u60 Z2658 60),Z3913⟩,⟨Z894,(R u37 (R u7 Z1974 7) 37),Z2811,(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z87,Z4142,Z87,Z87⟩,(R u71 Z1158 71),Z2332,Z3158⟩,⟨(R u65 Z418 65),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R u121 Z2516 121),Z3545⟩,⟨Z687,(R (R Z1844 u44 44) u164 164),Z2686,Z3945⟩,⟨Z945,Z2049,Z2857,(R Z4042 u27 27)⟩⟩,⟨⟨⟨Z181,Z4163,Z181,Z181⟩,Z1210,(R Z2378 u106 106),Z3231⟩,⟨(R (R Z492 u90 90) u106 106),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2581,Z3663⟩,⟨(R u71 Z746 71),(R u37 (R Z1888 u5 5) 37),(R u101 Z2745 101),(R Z3965 u14 14)⟩,⟨(R (R Z994 u28 28) u148 148),(R u57 (R u42 Z2074 42) 57),(R Z2907 u128 128),Z4075⟩⟩,⟨⟨(R Z296 u69 69),Z1235,Z2415,Z3323⟩,⟨Z538,(R u42 Z1726 42),Z2642,Z3811⟩,⟨(R u1 Z821 1),(R u37 Z1911 37),Z2784,Z3985⟩,⟨Z1022,(R (R Z2194 u44 44) u171 171),(R u121 Z2930 121),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4101,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u93 Z1058 93),Z2209,(R u121 Z2937 121)⟩,⟨(R u7 Z315 7),(R u121 Z1277 121),Z2430,Z3351⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1735,Z2647,Z3823⟩,⟨Z859,(R u101 Z1935 101),Z2792,Z3991⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4121,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1125,(R u37 Z2278 37),(R u121 Z3037 121)⟩,⟨(R u7 Z343 7),(R Z1393 u95 95),(R Z2483 u80 80),Z3469⟩,⟨Z599,Z1814,(R u60 Z2664 60),Z3924⟩,⟨Z909,Z2011,Z2829,(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z141,Z4148,Z141,Z141⟩,Z1182,(R u42 Z2346 42),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z440,Z1562,Z2541,Z3610⟩,⟨(R Z703 u94 94),Z1861,(R Z2697 u124 124),Z3950⟩,⟨Z954,Z2054,Z2869,(R Z4048 u27 27)⟩⟩,⟨⟨Z186,Z1219,Z2385,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z514 u3 3) u27 27),Z1659,Z2592,Z3689⟩,⟨Z768,(R u101 Z1895 101),Z2758,(R Z3970 u14 14)⟩,⟨Z1003,(R Z2112 u106 106),(R u57 Z2919 57),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4106,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),Z2219,(R u121 Z2944 121)⟩,⟨(R u71 Z321 71),(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2437,Z3359⟩,⟨Z575,Z1757,Z2651,Z3868⟩,⟨(R u26 Z873 26),(R u101 Z1939 101),Z2796,Z3995⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4125,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u101 Z2307 101),(R u121 Z3041 121)⟩,⟨(R u71 Z366 71),Z1437,(R (R Z2487 u80 80) u128 128),Z3488⟩,⟨(R u93 Z631 93),Z1822,Z2674,Z3932⟩,⟨Z917,Z2029,Z2837,(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z161,Z4153,Z161,Z161⟩,Z1199,Z2365,(R (R (R Z3206 u94 94) u125 125) u128 128)⟩,⟨(R u42 Z455 42),Z1606,Z2560,Z3641⟩,⟨(R u7 Z713 7),Z1868,(R u37 Z2706 37),Z3955⟩,⟨Z966,Z2058,(R (R Z2883 u64 64) u184 184),Z4067⟩⟩,⟨⟨Z285,Z1223,Z2394,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨Z522,(R u37 (R u1 Z1678 1) 37),(R Z2615 u179 179),Z3742⟩,⟨Z778,(R u101 Z1901 101),Z2770,(R Z3975 u14 14)⟩,⟨Z1014,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u57 Z2923 57),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4110,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1108,Z2254,Z2999⟩,⟨(R u71 Z331 71),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3386⟩,⟨Z588,(R Z1763 u106 106),(R u60 Z2655 60),(R Z3902 u22 22)⟩,⟨(R u26 Z884 26),(R u37 (R u7 Z1962 7) 37),Z2806,(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4131,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1146 7),(R Z2325 u125 125),(R u57 Z3111 57)⟩,⟨(R u1 Z392 1),(R (R Z1446 u90 90) u124 124),(R u57 Z2497 57),Z3503⟩,⟨(R u93 Z644 93),(R (R Z1839 u44 44) u164 164),Z2680,Z3940⟩,⟨(R (R Z938 u3 3) u27 27),Z2034,Z2850,(R Z4038 u27 27)⟩⟩,⟨⟨⟨Z178,Z4158,Z178,Z178⟩,(R Z1203 u22 22),Z2375,Z3211⟩,⟨Z477,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3649⟩,⟨(R u7 Z725 7),(R u37 Z1874 37),(R u101 Z2736 101),(R Z3960 u14 14)⟩,⟨Z976,Z2064,Z2888,Z4072⟩⟩,⟨⟨Z290,Z1227,Z2409,Z3319⟩,⟨Z529,(R u101 (R u65 Z1704 65) 101),(R Z2620 u179 179),Z3754⟩,⟨Z811,(R u37 Z1907 37),Z2780,(R Z3980 u22 22)⟩,⟨Z1019,Z2170,(R u57 Z2927 57),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4117,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1118,(R (R Z2270 u106 106) u124 124),(R u57 Z3010 57)⟩,⟨(R u7 Z339 7),(R Z1389 u95 95),Z2462,Z3425⟩,⟨(R Z595 u80 80),(R Z1788 u3 3),Z2660,Z3914⟩,⟨Z897,(R u101 (R u71 Z1988 71) 101),Z2813,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4143,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),(R u42 Z2335 42),Z3166⟩,⟨(R u65 Z421 65),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R u121 Z2519 121),Z3548⟩,⟨Z696,Z1845,Z2689,Z3946⟩,⟨Z947,Z2050,Z2859,(R Z4043 u27 27)⟩⟩,⟨⟨⟨Z182,Z4164,Z182,Z182⟩,Z1212,(R Z2380 u106 106),(R (R Z3232 u64 64) u191 191)⟩,⟨Z493,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z2588,Z3665⟩,⟨(R u71 Z749 71),(R u101 Z1889 101),(R Z2748 u125 125),(R Z3966 u14 14)⟩,⟨(R (R Z995 u28 28) u148 148),(R u57 Z2076 57),Z2908,Z4077⟩⟩,⟨⟨(R u7 Z304 7),(R u57 (R u26 Z1244 26) 57),Z2418,Z3324⟩,⟨Z541,(R u42 Z1727 42),Z2643,Z3813⟩,⟨(R Z833 u145 145),(R u37 Z1913 37),Z2786,Z3986⟩,⟨Z1050,(R (R Z2195 u44 44) u171 171),(R u121 Z2932 121),Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1060 93),Z2214,(R u121 Z2938 121)⟩,⟨(R u7 Z316 7),(R u121 (R u93 Z1279 93) 121),Z2432,Z3352⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1750,Z2648,Z3824⟩,⟨Z864,(R u101 Z1936 101),Z2793,Z3992⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1126 u94 94),(R u37 Z2284 37),(R u121 Z3038 121)⟩,⟨(R u7 Z344 7),Z1425,(R (R Z2484 u80 80) u128 128),Z3470⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z1817,(R u60 Z2665 60),Z3926⟩,⟨(R Z912 u90 90),Z2023,Z2830,(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z155,Z4149,Z155,Z155⟩,Z1187,(R Z2353 u14 14),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z443 26),Z1563,Z2548,Z3613⟩,⟨(R (R Z704 u80 80) u94 94),Z1865,(R Z2698 u124 124),Z3952⟩,⟨Z958,Z2055,Z2875,(R Z4049 u27 27)⟩⟩,⟨⟨Z187,Z1220,Z2388,(R (R Z3258 u125 125) u128 128)⟩,⟨(R (R Z517 u3 3) u27 27),(R u37 (R u1 Z1666 1) 37),Z2593,Z3690⟩,⟨Z775,(R u101 Z1896 101),Z2764,(R Z3972 u14 14)⟩,⟨Z1004,(R u42 Z2126 42),(R u57 Z2920 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1103,Z2220,(R (R u121 Z2945 121) u125 125)⟩,⟨(R u71 Z322 71),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2439,Z3382⟩,⟨Z576,(R Z1759 u106 106),(R u60 Z2652 60),Z3896⟩,⟨(R u26 Z878 26),(R u101 Z1940 101),Z2797,Z3997⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4128,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1135 7),(R u101 Z2311 101),(R Z3050 u124 124)⟩,⟨(R u71 Z370 71),(R (R Z1442 u90 90) u124 124),Z2488,Z3495⟩,⟨Z632,Z1828,Z2676,Z3936⟩,⟨Z918,Z2030,Z2841,(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4154,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1200,Z2369,(R (R (R Z3207 u94 94) u125 125) u128 128)⟩,⟨(R u42 (R u26 Z456 26) 42),Z1614,(R (R Z2562 u58 58) u178 178),Z3644⟩,⟨(R u7 Z714 7),Z1869,(R u37 Z2710 37),Z3956⟩,⟨Z969,Z2059,(R (R Z2884 u64 64) u184 184),Z4068⟩⟩,⟨⟨Z287,Z1224,Z2401,(R (R Z3263 u95 95) u125 125)⟩,⟨Z523,(R u101 (R u65 Z1692 65) 101),(R Z2616 u179 179),Z3745⟩,⟨(R Z779 u14 14),(R u101 (R Z1904 u69 69) 101),(R Z2776 u22 22),(R Z3976 u14 14)⟩,⟨Z1016,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z2924 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1109,Z2256,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z332 71),Z1381,(R (R Z2459 u64 64) u176 176),Z3388⟩,⟨Z592,Z1765,(R u60 Z2656 60),(R Z3906 u27 27)⟩,⟨(R Z887 u22 22),(R u37 (R u7 Z1971 7) 37),Z2807,(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4140,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1148 7),Z2329,(R u57 Z3116 57)⟩,⟨(R u1 Z401 1),(R u93 Z1490 93),(R u57 Z2499 57),Z3505⟩,⟨(R Z647 u69 69),(R (R Z1842 u44 44) u164 164),Z2683,(R Z3941 u22 22)⟩,⟨(R (R Z943 u3 3) u27 27),Z2035,Z2855,(R Z4039 u27 27)⟩⟩,⟨⟨⟨Z179,Z4160,Z179,Z179⟩,(R Z1205 u22 22),(R Z2376 u106 106),Z3225⟩,⟨(R (R Z489 u90 90) u106 106),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2570,Z3651⟩,⟨(R Z728 u143 143),(R u37 Z1879 37),(R u101 Z2738 101),(R (R Z3961 u14 14) u22 22)⟩,⟨Z982,(R u57 (R u42 Z2067 42) 57),Z2889,Z4073⟩⟩,⟨⟨Z291,Z1228,Z2411,Z3321⟩,⟨Z531,Z1712,Z2639,Z3756⟩,⟨(R u1 Z814 1),(R u37 Z1908 37),Z2781,(R Z3982 u27 27)⟩,⟨Z1020,(R (R Z2191 u44 44) u171 171),(R u57 Z2928 57),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4118,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1121,(R (R Z2273 u106 106) u124 124),(R u57 Z3011 57)⟩,⟨(R u7 Z340 7),(R Z1390 u95 95),Z2466,Z3427⟩,⟨Z596,(R Z1791 u3 3),(R u60 Z2661 60),Z3916⟩,⟨Z902,(R u101 (R u71 Z1997 71) 101),Z2815,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4145,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),(R u42 Z2340 42),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z424 65),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R u121 Z2523 121),Z3551⟩,⟨(R (R Z699 u80 80) u94 94),Z1848,Z2692,Z3947⟩,⟨Z948,Z2051,Z2860,(R Z4044 u27 27)⟩⟩,⟨⟨⟨Z183,Z4167,Z183,Z183⟩,Z1213,(R Z2381 u106 106),(R (R Z3233 u64 64) u191 191)⟩,⟨Z494,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z2589,Z3666⟩,⟨(R (R Z754 u80 80) u95 95),(R u101 Z1890 101),Z2753,(R Z3967 u14 14)⟩,⟨(R (R Z996 u28 28) u148 148),(R u121 Z2102 121),(R Z2909 u128 128),Z4078⟩⟩,⟨⟨(R u7 Z305 7),(R u57 (R u26 Z1245 26) 57),Z2420,Z3325⟩,⟨Z545,Z1728,Z2644,Z3816⟩,⟨(R u65 Z840 65),(R u101 Z1932 101),Z2788,Z3987⟩,⟨(R u93 Z1051 93),Z2198,(R u121 Z2933 121),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4103,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1064 93),Z2217,(R u121 Z2942 121)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u121 (R u93 Z1280 93) 121),Z2434,Z3353⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1751,(R u60 Z2649 60),Z3854⟩,⟨(R u26 Z866 26),(R u101 Z1937 101),Z2794,Z3993⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4123,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1127 u94 94),(R Z2299 u173 173),(R u121 Z3039 121)⟩,⟨(R u71 Z361 71),Z1426,(R (R Z2485 u80 80) u128 128),Z3471⟩,⟨Z626,Z1818,Z2666,Z3928⟩,⟨(R Z914 u90 90),Z2025,Z2833,(R Z4013 u22 22)⟩⟩,⟨⟨⟨Z158,Z4151,Z158,Z158⟩,Z1189,Z2358,Z3201⟩,⟨(R u42 Z444 42),(R (R Z1574 u27 27) u29 29),Z2551,Z3632⟩,⟨Z705,Z1866,Z2700,Z3953⟩,⟨Z961,Z2056,(R (R Z2880 u64 64) u184 184),Z4065⟩⟩,⟨⟨Z191,Z1221,Z2389,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨(R (R Z519 u3 3) u27 27),(R u37 (R u1 Z1672 1) 37),Z2594,Z3691⟩,⟨Z776,(R u101 Z1898 101),Z2765,(R Z3973 u14 14)⟩,⟨Z1005,(R u42 Z2135 42),(R u57 Z2921 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1105,Z2221,(R u121 Z2977 121)⟩,⟨(R u71 Z327 71),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2444,Z3384⟩,⟨Z580,(R Z1760 u106 106),Z2653,(R Z3898 u14 14)⟩,⟨(R u26 Z879 26),Z1957,Z2798,Z3998⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4129,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1137 7),(R u101 Z2317 101),(R u57 Z3106 57)⟩,⟨(R Z386 u80 80),(R (R Z1443 u90 90) u124 124),(R u57 Z2490 57),Z3500⟩,⟨(R u93 Z635 93),Z1830,Z2677,Z3938⟩,⟨Z921,Z2031,Z2843,(R Z4036 u27 27)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4156,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1201,Z2370,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨(R u42 (R u26 Z460 26) 42),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3645⟩,⟨(R u7 Z722 7),Z1870,(R u37 Z2712 37),Z3958⟩,⟨Z970,Z2060,(R (R Z2885 u64 64) u184 184),Z4069⟩⟩,⟨⟨Z288,Z1225,Z2404,Z3317⟩,⟨Z525,(R u101 (R u65 Z1698 65) 101),(R Z2618 u179 179),Z3746⟩,⟨(R Z780 u14 14),Z1905,(R Z2777 u22 22),(R Z3978 u14 14)⟩,⟨Z1017,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u57 Z2925 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4113,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1112,Z2258,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1387,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3390⟩,⟨(R Z593 u80 80),Z1773,Z2657,Z3910⟩,⟨Z891,(R u37 (R u7 Z1973 7) 37),Z2808,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4141,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1149 7),(R u42 Z2330 42),(R u57 Z3117 57)⟩,⟨(R u65 Z415 65),(R (R (R u93 Z1494 93) u94 94) u95 95),(R u57 Z2503 57),Z3506⟩,⟨Z685,(R (R Z1843 u44 44) u164 164),Z2685,(R Z3943 u27 27)⟩,⟨Z944,Z2048,Z2856,(R Z4040 u27 27)⟩⟩,⟨⟨⟨Z180,Z4161,Z180,Z180⟩,Z1209,(R Z2377 u106 106),Z3227⟩,⟨(R (R Z490 u90 90) u106 106),(R (R (R Z1653 u80 80) u94 94) u95 95),Z2579,Z3661⟩,⟨(R u71 Z742 71),(R u37 Z1880 37),(R u101 Z2742 101),(R (R Z3963 u14 14) u27 27)⟩,⟨(R (R Z992 u28 28) u148 148),(R u57 (R u42 Z2070 42) 57),(R Z2906 u128 128),Z4074⟩⟩,⟨⟨Z293,Z1233,Z2414,Z3322⟩,⟨Z535,(R u42 Z1723 42),Z2641,Z3757⟩,⟨(R u1 Z819 1),(R u37 Z1910 37),Z2783,Z3984⟩,⟨Z1021,(R (R Z2193 u44 44) u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1123 u94 94),(R (R Z2275 u106 106) u124 124),(R u57 Z3013 57)⟩,⟨(R u7 Z341 7),Z1391,Z2472,Z3430⟩,⟨(R Z597 u80 80),Z1799,(R u60 Z2662 60),Z3919⟩,⟨Z903,(R u101 (R u71 Z1999 71) 101),Z2817,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4146,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),(R u42 Z2341 42),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z431 65),(R (R (R u93 Z1498 93) u94 94) u125 125),(R u121 Z2525 121),Z3608⟩,⟨(R (R Z701 u80 80) u94 94),Z1856,(R Z2694 u124 124),Z3948⟩,⟨Z950,Z2052,Z2862,(R Z4045 u27 27)⟩⟩,⟨⟨Z184,Z1215,Z2382,(R (R Z3234 u64 64) u191 191)⟩,⟨Z500,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2590,Z3668⟩,⟨Z764,(R u101 Z1891 101),Z2754,(R Z3968 u14 14)⟩,⟨Z1000,(R u121 Z2106 121),(R Z2910 u128 128),Z4079⟩⟩,⟨⟨(R u7 Z306 7),(R u121 (R u93 Z1274 93) 121),Z2424,Z3327⟩,⟨Z546,(R u42 Z1729 42),Z2645,Z3820⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),Z2790,Z3988⟩,⟨(R u93 Z1054 93),Z2201,(R u121 Z2934 121),Z4099⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
