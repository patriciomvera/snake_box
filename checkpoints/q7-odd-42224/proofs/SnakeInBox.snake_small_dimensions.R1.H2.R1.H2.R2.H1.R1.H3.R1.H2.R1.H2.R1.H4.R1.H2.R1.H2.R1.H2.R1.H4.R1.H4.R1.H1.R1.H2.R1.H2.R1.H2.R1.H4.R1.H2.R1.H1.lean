import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2296096 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (lf 10805829789) (lf 4094074909) (lf 12986944728738600452128)) (node (node (lf 1433745) (lf 1277980) (lf 1433745) (lf 1433745)) (lf 100617059360931) (lf 112163609419908) (lf 130307833036972)) (node (lf 7822230218758660702340) (lf 130303739076749) (lf 62128917192721) (lf 2089201)) (node (lf 10404368998033204142098) (lf 33538661720085) (lf 123709622395033) (lf 3440941))) (node (node (node (lf 11074084997) (lf 3391845) (lf 11074084997) (lf 11074084997)) (lf 2886000675) (lf 69823216705591) (lf 195720049868836)) (node (node (lf 10805715081) (lf 126456051843126) (lf 10805715081) (lf 10805715081)) (lf 57728186064937) (lf 57730333745221) (lf 131407411994799)) (node (lf 100615985504407) (lf 11745452199) (lf 48933972369477) (lf 3482023)) (node (lf 33537319477269) (lf 93696104730989123407757334) (lf 1810525) (lf 3506487))) (node (node (node (lf 9740205152083120300036) (lf 3375473) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 29139809902597) (lf 17114325151) (lf 130857454854342)) (node (node (lf 29138736029715) (lf 2080894) (lf 29138736029715) (lf 29138736029715)) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 8892402629997261095088)) (node (lf 31338296188949) (lf 11216124826914795126824) (lf 52232641470535) (lf 3326223)) (node (lf 1302559) (lf 101717107974313) (lf 123709890977949) (lf 3211591))) (node (node (node (lf 24740152582149) (lf 3416479) (lf 24740152582149) (lf 24740152582149)) (lf 810742502000967812) (lf 1515697) (lf 132506789404873)) (node (lf 86321931657363) (lf 129205167055019) (lf 14027432133) (lf 3113052)) (node (lf 119307280507017) (lf 132503030800529) (lf 48934106603593) (lf 3522845)) (node (lf 12819095707) (lf 105015911211163) (lf 69825364418591) (lf 3244369)))) (node (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (lf 88521223381137) (lf 12685107373) (lf 15101321377)) (node (node (lf 3288473613) (lf 126455112319016) (lf 3288473613) (lf 3288473613)) (lf 819750800968704162) (lf 179226167279687) (lf 69826572574827)) (node (lf 30238247673875) (lf 8707709974640019669132) (lf 123709085524113) (lf 3162371)) (node (lf 102814874558611) (lf 11363464594523139899412) (lf 1794139) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3539301) (lf 13221601413) (lf 13221601413)) (lf 11476967587) (lf 69823216672799) (lf 1892455)) (node (node (lf 7674638256168252833928) (lf 1523770) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 89464347826474012186542088) (lf 99135754527527676485861384) (lf 1144046262788374702)) (node (lf 118208171532435) (lf 16040452263) (lf 51133264076869) (lf 3547567)) (node (lf 85837127663781805736230924) (lf 855785096552431766) (lf 6241869853) (lf 3440955))) (node (node (node (lf 110510650499205) (lf 3482023) (lf 110510650499205) (lf 110510650499205)) (lf 3020201989) (lf 140200551866543) (lf 1071984270166769830)) (node (lf 46732801122323) (lf 32438613270563) (lf 876635) (lf 811091)) (node (lf 48932092911641) (lf 132503030849709) (lf 103367511432038939215052822) (lf 3490067)) (node (lf 2080595991) (lf 101717107875993) (lf 123709890863261) (lf 3424585))) (node (node (node (lf 9887797112474236461060) (lf 3539325) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628003282983) (lf 1613893) (lf 131957033582792)) (node (lf 117108525670547) (lf 1417261) (lf 13758931085) (lf 25502122044)) (node (lf 7969714099905612644488) (lf 3959857203) (lf 53332287332425) (lf 3457315)) (node (lf 14966841503) (lf 855787295844155546) (lf 122610245099679) (lf 3227987)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 10805780625) (lf 103916399599773) (lf 843875)) (node (node (lf 3288604689) (lf 131952938975276) (lf 3288604689) (lf 3288604689)) (lf 1384489) (lf 14362935495) (lf 69826438324327)) (node (lf 30238650327059) (lf 4228259887) (lf 5839167571) (lf 3252619)) (node (lf 120409073901723) (lf 1499191) (lf 6376087635) (lf 3391797))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 24741763391523) (lf 12819325111) (lf 65427854647335)) (node (node (lf 1812127763) (lf 1736788) (lf 1812127763) (lf 1812127763)) (lf 92919941079177) (lf 128107668906183) (lf 1657386792662138960)) (node (lf 963857191877664914) (lf 26941189365801) (lf 12544200349672429731908) (lf 3178765)) (node (lf 86322065875085) (lf 855785096552431766) (lf 6510321741) (lf 3277119))) (node (node (node (lf 92919001391241) (lf 3424627) (lf 92919001391241) (lf 92919001391241)) (lf 99517145063587) (lf 9371806279240076607646) (lf 7047274569)) (node (lf 46730922074117) (lf 10994520702001000833058) (lf 1925339) (lf 1745077)) (node (lf 84628054252200188107210760) (lf 11879686313) (lf 122609976533143) (lf 3375385)) (node (lf 6375596055) (lf 12416524441) (lf 53332690034775) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (lf 56628540203047) (lf 4899512325) (lf 1630363545429098538)) (node (lf 99516071190661) (lf 11068262641749675245580) (lf 8707854109071898083468) (lf 1720444884563640382)) (node (lf 7969822190145161560200) (lf 3691405347) (lf 123709622509781) (lf 3408169)) (node (lf 53328528793625) (lf 33539064504365) (lf 1843297) (lf 3391829)))) (node (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (lf 8264866511433774596240) (lf 103915996946589) (lf 6913024035)) (node (node (lf 9731940489) (lf 131953475846196) (lf 9731940489) (lf 9731940489)) (lf 57727649128487) (lf 44535120453701) (lf 132507192090855)) (node (lf 10256777044239291965458) (lf 7449600047) (lf 5839151123) (lf 3326211)) (node (lf 1286173) (lf 93694038668630720082395158) (lf 14967087323) (lf 3522869))) (node (node (node (lf 22541666230281) (lf 3244399) (lf 22541666230281) (lf 22541666230281)) (lf 3557072931) (lf 12819292335) (lf 108203214755541699262988326)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 6789194545579406164104) (lf 8560262142083443769540) (lf 16175194349)) (node (lf 18143619768341) (lf 62125695672361) (lf 12544200349672429617172) (lf 3211535)) (node (lf 6936696433977169445004) (lf 31339772813337) (lf 51132995575837) (lf 3178821))) (node (node (node (lf 756688309946753156) (lf 3187075) (lf 756688309946753156) (lf 756688309946753156)) (lf 99517145063557) (lf 1564849) (lf 7584161865)) (node (lf 46732801187861) (lf 102815948431523) (lf 6241755205) (lf 8523800631)) (node (lf 101715094462613) (lf 16174686381) (lf 999917878962077846) (lf 3522841)) (node (lf 10805829783) (lf 11584834534455804051482) (lf 53332690001951) (lf 3293515))) (node (node (node (lf 918820095555379332) (lf 116558433779736) (lf 918820095555379332) (lf 918820095555379332)) (lf 127004935774371) (lf 11953868503918762827780) (lf 132507057873069)) (node (lf 117108525670533) (lf 97318390292621) (lf 53331750395921) (lf 17114718431)) (node (lf 50031738724379) (lf 92484965266054652776169490) (lf 123709622509721) (lf 3195179)) (node (lf 53328528744465) (lf 4094124077) (lf 53332555800657) (lf 3539285))))) (node (node (node (node (node (lf 141839281831940) (lf 3539287) (lf 141839281831940) (lf 141839281831940)) (lf 10805829785) (lf 4094009373) (lf 12986944728738332016672)) (node (node (lf 1433759) (lf 98967321215016) (lf 1433759) (lf 1433759)) (lf 127005338427555) (lf 116561924366468) (lf 131957301805228)) (node (lf 7822230220957683957892) (lf 6936768500368374268044) (lf 12396644407632368042000) (lf 2089185)) (node (lf 87421711769747) (lf 11363464596172608782372) (lf 1008925627905638600) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3424613) (lf 13221568645) (lf 13221568645)) (lf 6644097059) (lf 69823216705583) (lf 1603338648525766692)) (node (node (lf 11879456905) (lf 131953610063926) (lf 11879456905) (lf 11879456905)) (lf 57728185999369) (lf 99135164195684672269221896) (lf 140203773452463)) (node (lf 118208171548823) (lf 12819226795) (lf 51132995625029) (lf 3490053)) (node (lf 51131384602653) (lf 93696104730988573316399126) (lf 53332555817045) (lf 3522871))) (node (node (node (lf 9740205152083657170948) (lf 3408241) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 3557105701) (lf 105015911309487) (lf 130857454854310)) (node (lf 46730922074131) (lf 8560118009301034107016) (lf 8560262142083443753096) (lf 974947)) (node (lf 48929945329673) (lf 11216124826914795126800) (lf 103367511432038939215151174) (lf 3490065)) (node (lf 2214846487) (lf 101717107974297) (lf 121510733455517) (lf 3227975))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (lf 1368103) (lf 1515681) (lf 132506789404841)) (node (lf 99516071190675) (lf 129205167022243) (lf 14832771277) (lf 3113020)) (node (lf 88520954912905) (lf 16174686353) (lf 48934106603545) (lf 3522847)) (node (lf 14966579355) (lf 855787295844155546) (lf 12913153249393756520478) (lf 3293521)))) (node (node (node (node (lf 10872832132) (lf 3211615) (lf 10872832132) (lf 10872832132)) (lf 10805813401) (lf 12685107357) (lf 15101305049)) (node (node (lf 5435957261) (lf 131952670539816) (lf 5435957261) (lf 5435957261)) (lf 1035923583082487970) (lf 179227241021511) (lf 69826572574823)) (node (lf 47830433718291) (lf 8707709976289488437388) (lf 132505178546321) (lf 3187075)) (node (lf 120407060603027) (lf 11363464596172608667668) (lf 6376104027) (lf 3309873))) (node (node (node (lf 11074183301) (lf 3359079) (lf 11074183301) (lf 11074183301)) (lf 11476983971) (lf 11732412989545260630046) (lf 61029942616135)) (node (node (lf 1204243) (lf 126457259802696) (lf 1204243) (lf 1204243)) (lf 89464347826477860678582280) (lf 114912455614661) (lf 1974385)) (node (lf 118209782145171) (lf 16040583343) (lf 51133264076821) (lf 3211529)) (node (lf 88521223397525) (lf 104465954168998) (lf 53332555767885) (lf 3522875))) (node (node (node (lf 92919001325701) (lf 3539313) (lf 92919001325701) (lf 92919001325701)) (lf 3557072901) (lf 140200551866527) (lf 130857387475110)) (node (lf 29139004497941) (lf 58826892337187) (lf 181426532859980) (lf 811059)) (node (lf 84628054144109948558278664) (lf 11879702697) (lf 103367511432038389123694614) (lf 3178773)) (node (lf 4228112411) (lf 12416622761) (lf 121510330736797) (lf 3457353))) (node (node (node (lf 9887797121270329483268) (lf 3359103) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540153895) (lf 46734412161093) (lf 131957033337000)) (node (lf 86321931657349) (lf 26941055131685) (lf 15906611405) (lf 2089087)) (node (lf 7969822190145161576596) (lf 3557187619) (lf 53332287332377) (lf 3309861)) (node (lf 1318945) (lf 103366643761306) (lf 140202699579551) (lf 3277139)))) (node (node (node (node (lf 1409392645) (lf 3342687) (lf 1409392645) (lf 1409392645)) (lf 123705863905425) (lf 12685058221) (lf 876643)) (node (node (lf 5436088337) (lf 1409068) (lf 5436088337) (lf 5436088337)) (lf 26940786663461) (lf 15436677319) (lf 69826438291503)) (node (lf 47832446984211) (lf 7449485359) (lf 6107603027) (lf 3260675)) (node (lf 120409073868947) (lf 34638441930791) (lf 6376087579) (lf 3424565))) (node (node (node (lf 1122313) (lf 3506535) (lf 1122313) (lf 1122313)) (lf 2751766563) (lf 12819325103) (lf 108203214782563847118798918)) (node (node (lf 5570256915) (lf 1753174) (lf 5570256915) (lf 5570256915)) (lf 128104447402149) (lf 119310502125705) (lf 1657386792662138928)) (node (lf 963870386419859607) (lf 62125695688749) (lf 12544200349672429731860) (lf 3244301)) (node (lf 121506572230797) (lf 104465886920854) (lf 53332555702301) (lf 3326271))) (node (node (node (lf 110511187435657) (lf 3539315) (lf 110511187435657) (lf 110511187435657)) (lf 99517413499043) (lf 1564861) (lf 7047274537)) (node (lf 46732801155093) (lf 10994736874783114616866) (lf 15705260236) (lf 1736884)) (node (lf 84628054252200188107194376) (lf 97318390276241) (lf 122060287959238) (lf 3408153)) (node (lf 6375858207) (lf 833265998702641304) (lf 69825498701915) (lf 3195211))) (node (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (lf 10847144912193109418018) (lf 5704884293) (lf 15906726059)) (node (lf 117108257235077) (lf 11068316684945203691532) (lf 1712209) (lf 1720444884563509310)) (node (lf 1269787) (lf 3691405331) (lf 119311441764553) (lf 3457321)) (node (lf 18143888220177) (lf 33539064504349) (lf 53332690051161) (lf 3424597)))) (node (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (lf 1335331) (lf 1564735) (lf 7047241797)) (node (node (lf 10805715085) (lf 1474612) (lf 10805715085) (lf 10805715085)) (lf 57728185999399) (lf 44535120453641) (lf 140203907735783)) (node (lf 87421443301523) (lf 11879702699) (lf 12470404365078758055954) (lf 3350935)) (node (lf 18143888236565) (lf 93696104730989123407855654) (lf 14832853147) (lf 3359031))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (lf 29140078370853) (lf 12819292319) (lf 108203214782563847118569510)) (node (node (lf 10403111059) (lf 1884262) (lf 10403111059) (lf 10403111059)) (lf 8560118009301034123428) (lf 7969930299079227113608) (lf 16175194345)) (node (lf 13745439023113) (lf 62125695672337) (lf 14564368533) (lf 3244303)) (node (lf 8117414157133615939732) (lf 31339772715033) (lf 6241820701) (lf 3195205))) (node (node (node (lf 900803498022609028) (lf 3219847) (lf 900803498022609028) (lf 900803498022609028)) (lf 99517413499013) (lf 1564833) (lf 7584161833)) (node (lf 46732801122309) (lf 129204227498147) (lf 5167947789) (lf 7986798679)) (node (lf 119307280507029) (lf 132503030833297) (lf 122060220711062) (lf 3195163)) (node (lf 12819112095) (lf 11584834534455803985946) (lf 69825498701855) (lf 3342667))) (node (node (node (lf 253969) (lf 126454038577176) (lf 253969) (lf 253969)) (lf 100617059377319) (lf 117111747322053) (lf 132507057627309)) (node (lf 117110136348821) (lf 103915460059301) (lf 62128917192777) (lf 17114718399)) (node (lf 32437673615379) (lf 1482805) (lf 119311441666201) (lf 3244331)) (node (lf 10625473221738958618640) (lf 4094124061) (lf 53332555735073) (lf 3359063))))) (node (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (lf 123705863954585) (lf 11658617006051033448476) (lf 12986944727638820388896)) (node (node (lf 11678236816) (lf 100066832859176) (lf 11678236816) (lf 11678236816)) (lf 127005875298467) (lf 1630279) (lf 1957999)) (node (lf 7822230220957885309060) (lf 8707709976289488486564) (lf 12396716465226405969936) (lf 1974497)) (node (lf 102815008792731) (lf 11363464596172608782356) (lf 1008925627905638552) (lf 3522861))) (node (node (node (lf 10000375941) (lf 3457381) (lf 10000375941) (lf 10000375941)) (lf 87650737709102135901454371) (lf 69823216705567) (lf 195719646969892)) (node (node (lf 14026940553) (lf 1490998) (lf 14026940553) (lf 14026940553)) (lf 89464347826477860678582308) (lf 99135754527523827993837576) (lf 1144046262788374758)) (node (lf 118209782161559) (lf 16040452267) (lf 51132995624981) (lf 3514795)) (node (lf 85837127537679366701088780) (lf 101717107859607) (lf 6510321755) (lf 3359035))) (node (node (node (lf 84122371432581) (lf 3441009) (lf 84122371432581) (lf 84122371432581)) (lf 2751766533) (lf 105015911309471) (lf 1071984270166769830)) (node (lf 29139004465171) (lf 1400875) (lf 745549) (lf 974931)) (node (lf 48932092846101) (lf 97318524526761) (lf 103367511432038939215151126) (lf 3358995)) (node (lf 4228128799) (lf 12416639145) (lf 123709890928845) (lf 3342663))) (node (node (node (lf 24740957888517) (lf 3473789) (lf 24740957888517) (lf 24740957888517)) (lf 30239321546787) (lf 1450145) (lf 128108608430249)) (node (lf 117108257235091) (lf 1053937981860438178) (lf 15906513101) (lf 25502122044)) (node (lf 101715094446217) (lf 8855234388183685070992) (lf 53332287348809) (lf 3178785)) (node (lf 12819095703) (lf 104466222637226) (lf 12913288357382577635358) (lf 3342673)))) (node (node (node (node (lf 1089541) (lf 3244383) (lf 1089541) (lf 1089541)) (lf 10805813393) (lf 103916399665325) (lf 15101305041)) (node (node (lf 2214731785) (lf 1376296) (lf 2214731785) (lf 2214731785)) (lf 1035927981531660455) (lf 179227241136199) (lf 62129856897071)) (node (lf 30238650343447) (lf 1433647) (lf 1080987069898653896) (lf 3195139)) (node (lf 120409073885339) (lf 12148056213) (lf 6241869907) (lf 3277107))) (node (node (node (lf 13221666949) (lf 3408231) (lf 13221666949) (lf 13221666949)) (lf 93469629776035) (lf 11732696719070832476190) (lf 61029808365639)) (node (node (lf 1543675923) (lf 1638472) (lf 1543675923) (lf 1543675923)) (lf 89464347826477860678565896) (lf 119311039013063) (lf 62129856913489)) (node (lf 118209782210711) (lf 8781505959783715651750) (lf 48933972254741) (lf 3227913)) (node (lf 88521223397517) (lf 104465954168982) (lf 6510321749) (lf 3195197))) (node (node (node (lf 110511187370117) (lf 3359091) (lf 110511187370117) (lf 110511187370117)) (lf 88253503491431971867082756) (lf 140200551833775) (lf 1908841)) (node (lf 46731190542357) (lf 58827831877675) (lf 1794253) (lf 679987)) (node (lf 84628054252200188107210772) (lf 132503030849705) (lf 122610110881943) (lf 3211543)) (node (lf 6375596059) (lf 12416622745) (lf 1008927827197329612) (lf 3490121))) (node (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (lf 30239724199971) (lf 5167980613) (lf 1925227)) (node (lf 99516339658901) (lf 33538393350181) (lf 14832738445) (lf 69826438225983)) (node (lf 7969822186296669536392) (lf 3557187603) (lf 48933972287513) (lf 3211559)) (node (lf 18144022470681) (lf 104466155389082) (lf 1008928926708973726) (lf 3342675)))) (node (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (lf 15100813465) (lf 12685058205) (lf 811043)) (node (node (lf 5436219409) (lf 100067638165556) (lf 5436219409) (lf 5436219409)) (lf 57727112241189) (lf 15436792007) (lf 13503521126143666995246)) (node (lf 47832447049751) (lf 7449468971) (lf 5704933395) (lf 3285391)) (node (lf 981871590655615122) (lf 65425170178103) (lf 6107586587) (lf 3473717))) (node (node (node (lf 13745036271621) (lf 3359083) (lf 13745036271621) (lf 13745036271621)) (lf 29140078338083) (lf 12819325087) (lf 108203214782563847118798886)) (node (node (lf 82814444134824463330082835) (lf 126458870415456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101716168335497) (lf 114912455598217) (lf 13577312605488242360368)) (node (lf 963870386419851410) (lf 62125695688745) (lf 12544182333624451366932) (lf 3326221)) (node (lf 88521223348365) (lf 1515577) (lf 6510321693) (lf 3350935))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (lf 99517413531813) (lf 12819308705) (lf 62129454243913)) (node (lf 29139004465157) (lf 10994736881380318601250) (lf 5436448837) (lf 8523800679)) (node (lf 88520954929301) (lf 132503030833321) (lf 122060287959190) (lf 3424537)) (node (lf 86441664369572614550798358) (lf 1531963) (lf 53332690034719) (lf 3244363))) (node (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (lf 96218610196643) (lf 5167947781) (lf 16040943787)) (node (lf 117110136316053) (lf 11068316686594672459788) (lf 53331750395977) (lf 1720444884026638398)) (node (lf 32437673631771) (lf 3959840803) (lf 119311441764505) (lf 3522857)) (node (lf 53328528777241) (lf 4094124085) (lf 53332690051153) (lf 3473749)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3514795) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2617548835) (lf 34638576148527) (lf 6644342821)) (node (node (lf 11879456909) (lf 139650057355316) (lf 11879456909) (lf 11879456909)) (lf 57727112241161) (lf 57729796874309) (lf 132507192058031)) (node (lf 100615582834835) (lf 12819243183) (lf 1744981) (lf 3424517)) (node (lf 18143888236557) (lf 93696104730989123407855638) (lf 14967070875) (lf 3408183))) (node (node (node (lf 40134926082057) (lf 3309935) (lf 40134926082057) (lf 40134926082057)) (lf 24741763391493) (lf 17114325175) (lf 108203214782563297027211302)) (node (node (lf 84672462880915) (lf 139653412798566) (lf 84672462880915) (lf 84672462880915)) (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 16175194321)) (node (lf 31337759301653) (lf 62125695639569) (lf 990910679573102740) (lf 3260687)) (node (lf 8117414157133615939724) (lf 31339638497305) (lf 6241755165) (lf 3227973))) (node (node (node (lf 900812294115631236) (lf 3375485) (lf 900812294115631236) (lf 900812294115631236)) (lf 774711505958748292) (lf 1548473) (lf 7047028777)) (node (lf 83417800140907063963435012) (lf 129205167038635) (lf 6241755149) (lf 7986798647)) (node (lf 88520954929289) (lf 11879653521) (lf 1777753) (lf 3244315)) (node (lf 14966595743) (lf 11584825526706189451290) (lf 69825364451415) (lf 3457357))) (node (node (node (lf 148437157003280) (lf 1245208) (lf 148437157003280) (lf 148437157003280)) (lf 127005338443943) (lf 117111478853765) (lf 131957302051020)) (node (lf 7822122132367603810436) (lf 95119232770189) (lf 53331750363153) (lf 17114587327)) (node (lf 50029859659795) (lf 33538930286613) (lf 123709622493337) (lf 3309867)) (node (lf 10625756950164884652048) (lf 33538661785629) (lf 12986944728738600517712) (lf 3408215))))) (node (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (lf 15100813471) (lf 12685107381) (lf 15101321437)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (lf 127005875364007) (lf 56630687899719) (lf 62129856929895)) (node (lf 1237015) (lf 8707709976289488486540) (lf 132505178579145) (lf 17047617760)) (node (lf 120407194837147) (lf 11363446580124630417428) (lf 1008925627771322520) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3506533) (lf 11074117765) (lf 11074117765)) (lf 11208532131) (lf 69823216672815) (lf 195720049623076)) (node (node (lf 14027071633) (lf 139650191573046) (lf 14027071633) (lf 14027071633)) (lf 89464347790445215167578120) (lf 99135754527527676485877768) (lf 1080995317913796782)) (node (lf 100615985488019) (lf 12819226791) (lf 46734814781461) (lf 3522821)) (node (lf 85837127663781805736280084) (lf 105015642742935) (lf 6241869909) (lf 3391803))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (lf 3557138469) (lf 140200551866551) (lf 127558852591782)) (node (lf 46731190509587) (lf 32438747504683) (lf 876621) (lf 974899)) (node (lf 48930482233353) (lf 11879702701) (lf 103367511405016791359471638) (lf 3391763)) (node (lf 6375612447) (lf 12416639129) (lf 123709890928797) (lf 3408201))) (node (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (lf 30239724216359) (lf 855787295642878112) (lf 132506789159081)) (node (lf 99516339626131) (lf 1053944579064422562) (lf 14832738501) (lf 25502122044)) (node (lf 6789122479188201341064) (lf 3691421747) (lf 53332287348761) (lf 3359011)) (node (lf 14966579351) (lf 104466222637210) (lf 123710025162911) (lf 3195219)))) (node (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (lf 15100813469) (lf 103916399665309) (lf 8302034753247350751392)) (node (node (lf 5435957257) (lf 139649252048936) (lf 5435957257) (lf 5435957257)) (lf 1035927981531652258) (lf 127008023060679) (lf 69826572574767)) (node (lf 47832447000599) (lf 3288719399) (lf 1080987069898653840) (lf 3227907)) (node (lf 102815008776339) (lf 846777897163456660) (lf 6241869851) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3424615) (lf 13221798021) (lf 13221798021)) (lf 1351717) (lf 11732696719070564040734) (lf 65428391780423)) (node (node (lf 1812111379) (lf 126458065109076) (lf 1812111379) (lf 1812111379)) (lf 97318121824421) (lf 128107132035271) (lf 62129856716849)) (node (lf 819742003801809042) (lf 1450033) (lf 51132995510293) (lf 3326217)) (node (lf 121506840682651) (lf 101167352037526) (lf 53332555767837) (lf 3277117))) (node (node (node (lf 110512261111941) (lf 3391859) (lf 110512261111941) (lf 110512261111941)) (lf 95119098552483) (lf 140200551833759) (lf 7584161895)) (node (lf 29138736029701) (lf 58827831894059) (lf 1925325) (lf 1666396739890462770)) (node (lf 84628054252196339615170568) (lf 16174686383) (lf 119311441649815) (lf 3277079)) (node (lf 4228112407) (lf 101716973658265) (lf 1826911) (lf 3539273))) (node (node (node (lf 95117487743109) (lf 3408255) (lf 95117487743109) (lf 95117487743109)) (lf 56628540137507) (lf 5704851525) (lf 7449960491)) (node (lf 117108525703317) (lf 11068316686594672508964) (lf 15906480269) (lf 1720444884563640414)) (node (lf 7969822190145161576584) (lf 3959873587) (lf 53332287234073) (lf 3375401)) (node (lf 53328528793629) (lf 1548349) (lf 1144037465621479582) (lf 3375445)))) (node (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (lf 15100813457) (lf 12684992669) (lf 7181492323)) (node (node (lf 82209907429036952849055752) (lf 126455917625396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 31339370061863) (lf 1646665) (lf 13503584176538450182190)) (node (lf 10256777031044749778962) (lf 7449468967) (lf 6107619411) (lf 3293443)) (node (lf 981886983952621714) (lf 34638307581975) (lf 12765570287955625000986) (lf 3506485))) (node (node (node (lf 22541666164741) (lf 3211631) (lf 22541666164741) (lf 22541666164741)) (lf 3020202019) (lf 17114325179) (lf 108202919607636519910162470)) (node (node (lf 10134659219) (lf 1835104) (lf 10134659219) (lf 10134659219)) (lf 97318121808009) (lf 128107668906181) (lf 1657386792259289136)) (node (lf 1253401) (lf 26941055115281) (lf 12544200348022960848916) (lf 3162383)) (node (lf 121506572181645) (lf 31339772813353) (lf 6241820749) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (lf 95119098552453) (lf 1564857) (lf 62129454243881)) (node (lf 46731190509573) (lf 102816082665643) (lf 6241787981) (lf 8523800663)) (node (lf 84122774184073) (lf 11879686289) (lf 118761685827734) (lf 3490073)) (node (lf 10805829787) (lf 11584834534455804051498) (lf 69825498701911) (lf 3260747))) (node (node (node (lf 112711552966797) (lf 92369177608216) (lf 112711552966797) (lf 112711552966797)) (lf 100616656707747) (lf 5704818693) (lf 130857723322538)) (node (lf 99516339626117) (lf 97318390292645) (lf 62128917192781) (lf 14093884494345342271550)) (node (lf 32437539397651) (lf 3959840787) (lf 123709622509769) (lf 3162411)) (node (lf 53328528777233) (lf 33539064438813) (lf 53332690051105) (lf 3490133)))) (node (node (node (node (lf 10000343173) (lf 3375461) (lf 10000343173) (lf 10000343173)) (lf 2885984291) (lf 34638576148511) (lf 195720049868868)) (node (node (lf 14026940557) (lf 102266795671606) (lf 14026940557) (lf 14026940557)) (lf 31339370061833) (lf 44535120437257) (lf 140203773485287)) (node (lf 118207768879251) (lf 16040468655) (lf 51133264076883) (lf 3449251)) (node (lf 15944730714125) (lf 93696104703966975552176150) (lf 122060556427418) (lf 3424567))) (node (node (node (lf 9740205143287027277828) (lf 3342703) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 3020234789) (lf 17114325167) (lf 131407277777095)) (node (node (lf 1220629) (lf 1966192) (lf 1220629) (lf 1220629)) (lf 8560118005452542083208) (lf 8560262138234951729288) (lf 16175177961)) (node (lf 31338296188951) (lf 11215841098488869093392) (lf 1761367) (lf 3293455)) (node (lf 8117414157133615890572) (lf 12416639157) (lf 123709890978005) (lf 3342661))) (node (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (lf 810740302977712260) (lf 1548449) (lf 62129453998121)) (node (lf 83418980732527781374738436) (lf 102816082649251) (lf 12249052440094493409292) (lf 7986667575)) (node (lf 119307817394327) (lf 16174686377) (lf 53332287348821) (lf 3293467)) (node (lf 10671579287) (lf 11584834533905444192282) (lf 69825364451359) (lf 3178833))) (node (node (node (lf 1302673) (lf 139648178307096) (lf 1302673) (lf 1302673)) (lf 127005875314855) (lf 117111747289221) (lf 131957302050988)) (node (lf 7822230220957885309074) (lf 130303739125925) (lf 62127843385361) (lf 140203706269886)) (node (lf 50031738740763) (lf 31339638464533) (lf 119311307448473) (lf 3326251)) (node (lf 88521357631641) (lf 4094074925) (lf 12986944728738600517664) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p2296096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec403e473d90761cf235ac501067a1ad2532c359041a23e2531c3671381166e2cd83e691f3142c47c4a6180e206e252fc0e1023605aa52ec41b07c9296e36485270c45296608f855494af14442994a4194820f624b4c3ad075604844b44a55823a059a529c27b0755040e015810294a3106c527c6850de1139e27384e30971244e3428912949b10ec21c808494972854524c71f070523ee1b388fa928f0d744a3444f82420eb2226c44d089e0212523c12502dd291605f8384948701440544a4182e606e251fc40b07cd28f62888546947713ec35b4a398cea0b9251bc24f05b20c0a51ac24f04f228ce16c822c946306240dd4a2f84fa1a743214a2d86c228ae02a82c094530da41fa8388944f145c2e88542944b218c370470990b21c2400147bd90aa1ef2511c05705812886084814e8e5b21543964a1f8a621fde3fb881d1283219c37047ff8bfe25043ff4949878a25220b1c0a1003e058c02d4a1d8b6a1b924f1c3cb071d1f6e3ed84ca9213090c32d82ac8f2315ac06985ad02a624243c849bf8c22194c4df89e30c41286e1b3839e92970ebc1d68327129512ce2aa84b30ab51fce50787f30dc928661fa86e4942f10541c74a158d961b9c509c8250c41284602b84be941f16b42994a0d86ce26ea505c10d0212236a504c24313c30d9c1c348e987ea23a23f8c46f13c11e463c887f1140f0e1c502c6cd0a65280e3738a018fe614ca4ffc6e313fb247c35b49fb84ee248a4fcc10f0dbe0e721f1c18507c527de106894e93eb121c31c49f386ae0d1c0424787867e1e1c03e49f1904a187a4f3c1f50c092566370882592b220923acc56f13cd1d5642b87548e531ca43ac47398e7201f24f7c4870c2218ca4f6c8d707111dce0f181968e431c843b949eb84fe0eaa4e8c0cd13a127a6083841b0759279e27d860493cb04ac1d747d58faa132a4f1c8210ee12786308861e93bf04942ab49dd88de196431349db80660ab24e2c0bb1389276606c89d78b5e27562b4846f0a71274e09283ac93a307d401e8152939f082c0df49cd81a614d24e5c32f08cd05760ae82b88faf09dc1d5423d847a0ab238ac4cb0e2a1f5a4e4c0770615271e190822b05cd27160ef81968eaf20743ab49c38cbe13ec25349c18dba09ac1cd497588421b644ba86e2937f194c13582a48fa313dc28084cb00d21f4442c87308ff721b43fd49bd88620f9a4ddc3ff07051ec639e883b0f61037e00180df0e1221643a549b9824615524dbc6990c8126d60908084920f1b8c48387a4869b0d3404249b384fe191a4d8c04d08fa12fa1a7c363069e0212385c70b0fa2132a4d7c12512b526b630886209357140435b49a9892a199424849a787ce167437f49a586d20fd44d1c389134323ac371499f8a2215124cec6c70de5266e46b83829333090c44d49978b5a1c7c1c486cd0dca14dc3f9c8630f27215c3f9471f8f261c7c4cac8630dc9264e1a8897c93231b64210839c931f2604042898d830a11141f3498185ae26024c5c3270581255e1e5895693131a2c3584987891e156a4c2c7d30995260e20683e69303110c1f2497f849e08b24bec24f057125ee16c83ea929f10cc4a749618bae1bca0ebc1d703b70f9c1f581db12c10d161a2808492f3111c1d649778b26163c30049758de625ce435885c92e310fc220808492df0b0411382c292db16b4302496b88620eb24b4c27b0109259e482853492cb0b641824963920a0e224b0c3230109257e12a83550585257622783ac92b7123c2ab478385ea1e0c3714959909221924abc35104aa0b0a4aac277075d254e46b862292a30c0c18284ef00f1253e21a8084929b209442487f4929309ec4a4494b83b602124a4c43907511d8639487608f0721944248782928f0d2c042494590862086430882092870b0c160822704c1138621b83e68907130425f84e10905250638f8818927f10042da81a8927b1004481493b891e191a3a6c74d0eb7216c3ad493986a209541e582b891230d441af8890926f15fc072816c8ef3216c3bc4935879e226a499c57f1161208e42b882292630f3c446492f8af622ca496c86b102924ae0f181949253108437949278d1a1a1c492c07d09961ce442d87d292470eac1d781e50261206e40e881a924317fc42fc85f10c2205a48fc8e3108524764358840905f215c41747a38e521e8a48dc17307b121ae436886a923320bc42b8870922f077c05d812e922b175c2ff49138b9e1bba488c8710f3f215c3cf490f8a8a2436438890b90ae1ffa3ccc7290f3124264308752909b1b3c372884d120f21b442e49058e4a1e5a481c5bb0dc9240642686ce91ff01c418547418f8a1c6e03e871b0e8123f62da85fe91f708ec1c148f980e202a247bc3ff11eb091c1c148f384560a3a478c243070523be1b488ed8dce0e14475c8cd10c51c9639287f691d30da41c248e7806602a2472c30b060e08a417348e390c2217a470c81f105721b4415479b90da1e6a46fc0050012097246ec1a9034e01940bb817511b7000c03e870d10b61ce246cc1a9034e01ac0bb87330e23000c387c7110e1d235e3ca88d590922092469c3670709234643087f0919f000c265870f10aa1f52466c71f0f25232e43087908f0f1cdc42c8786919310441f08306918f198c13f82c0918b1b7c08785670a8d09c6138868d0c69230e27b85b30c09) (ReplayFast.packedGroup 6 0x208c313861f045e1b241c780bf0a692cee2b58a0e96730dbc21089c112222ad259bc41f083a1c8a59ac8630f2614e2599c8630f2614c247fc35711fd2cc63098ac6965f070c0e885fe965b1de4595c8370d292ca61878b16964f0c5c18982a492070fec4814b258c26187a57bc36f021a2bda591c6c90c712c863ea86150e212c7e3ee8aeb15c2249258ec073037d2c6e3308b03850a190a3c5cb0308cd0d0e39c807d0e1a1e2c1a18afa823304640a84b1988421bc258bc07d0f160d0a58ac3dd07ae072c0c04b138a2614c2588c1f1021a0542587c6890de12c362338a7713e52c2e21e83ac961316dc3704b07867a024c35b4ae98c2a2ba2582c6870c652c0e47f8a4c960308c4388823d806e08f2118c23104ca0a9257fc39b147e0e7257ec037048a0ab257dc2ad043a0aaa57cc27305552bde20f839c95eb0efc21e83aa95e7173c3794337866e0ab2578c03903e6054a577c06905e12bb608383ac95d710a4213873895d308cc3104ae783ee18122d1c5a30bfd135e26b84d50a7120463ed871906ea204226cc53309b214d20d1c1a30a651d960e3876502992b4e28985a30ba6165a3b2c1d115a5071e0e281c70de507f63b281fc95cb176c5694ae388462b8634786f095bf2b5c31384730fb92b760d4853900be11a40184adb84b60e3a56cc68b0daa1bba56bc6130c412b5634486b295a710943794ad18dae22ca567c91d0d6527363118829104e1e6439283870d9a2732566c7bd0e652af655e85569597121434286409593184432986208e17141438587de93a303342d789d10ea623444ea4ac7847e1882562c3ab075e0794561c0b702612b063fd8750957f20843104945928a1aca55ec12d0bde154a55dc56b019a16bc2994ab9864e0a2a55bc46f0c45258636b8960956b1b5434586f095671c8c3e1848a95631b741358653155f184431c4aad84860e1a555c999070d2aa62e985db12492a9e01c81f902a52a961dd8153029a00e45054619859218641124aa3806e0aa205ac515021202d2550c33700c60bd254fc5150a652a7636c82670d1e0e6c48886f0953703dc073800a9533034c1c24a9789ee2492543c65d150d1d36337811780061df416940b1816206043a68116952b21ac3784a8d88421b641b783bb132228fc1cd49c3807a270a51fc267147d2a1616388da947f099450549db8f421f642a3498f86721ada4c2c741091921b603f836490c31b641cd485b83be02ec09a444f886210241e38467089e27ca42cc35107a2119a42bc5090151215605c83e690a710241f08459060d214622383ec909f063451f484986d60db438847ed8fda0f9a222c185088a0fa2423c44707c920ee02380a8906b10241a3835707c520c63098900903b174c2eb87db0e2a1d1438c88118c2a2402404c11b031e02f21f1c94f07c60212403c17102ce15d409a480586ce0e72400c36707351fb60c9800a8fd70c1c3f4c67909a5166e208859a8fcf10444c747b58dbe2a1238cc7b50e311ece3da87b28eff1ed43bf47358f6a1cd2397c7b50e5d132e40884ca80fb204403e40039022000a3afc8110ebd1f8e40887e28e2720ec389451b90aa146a3e1c8550f851d0e42d87428fbb216c4c2470d90b61c323ddc85b0f751eb642d87ac8e4f2164393477790b21dda3dbc859101107563db81d4803b1edc00e47758f6e1dd23c2c7b70f091d9e42b87668e3b215c38e47c990ae1f223b1c8610ec51cde43087368e9320743a4473b903a1cea04bc81d012d1c5e40e87168fb3207440047cd903a1f3226fc84909bd1cfe424873e8f972124423478d909220c23b4c8490f9519c643686708b2f21b42cb422590da089205ac86d01691b3e42986ce8ecf21443674763909e1b3a338c8350ce1165e40285968e93201c2cb451b8fd2146a3a3c7ed0a351d163f5851a8e871f9c28d44df8fba137a265c7d909950de63c68378844b1d9c112473f8ed208920eac76303a902d63a280b48e771d2405a47378e8e02d204bc743012d01f639f807c8e4f1cdc03e47238e7601f200ec72700391c7638e801c8e2f1c8c00e40038e2e000a389c71300051c6638c800291bb0fdc46e44998aca12621bec37d13b525a61e4896893a315a44e84a858ac62a3252fc3d1150909c636e827083ff07fc52f4a3f886228fa516c667145926c62bf89b093230dbc4c84a2f8cc628ba549c4470dfd23ce19088f294730c9451c481385a6178c409877e95231a2c3088634951f123c3204a8d8a22043c2a24a11891e284239ec73d00f923b62dd88ec8f630094054442b8de21acc19a86ef0d66074c19e87b108552a2e13e832c8e1b1c340014a89808e0ae23d3c7a710c221ba543c46f09492a1602889928f5721a41ec87b70f551e9643687a495071b2c3104a8182560eb253fc6cb070d2406436890086930d6c1a4808494fb041c131839e94f70b641f248f980a623e253cc2db04591c3e0c080030e1e1d723e9c4cb0d2a1f4c42d883694ef04b41d64a05940a0e12276c4eb09da0c1a53ac2570571276e05f838113b605c2539c05702e129c62088a6f85ba0f92536c19507cd29ae2f085dd1249296e52d85308ecb1d9403e48138f6a204a24cc5fd0932150a0fdc07d03f61d9639b88590ec929a6040807f08a123b620080d911d91566247855894cf041c0198168885b0cd419e842d0f63)) (q (ReplayFast.packedGroup 6 0x64e0c98009000a13443f6832307d51e2e20b878a98eb0fd463a8c77886222a263ac3ef07fe119c639c351112531c61ae86ae98df01540238493189e002a636c6eb0be21aac3834c6b81f2002a634c247112530a621883aa9513095c54444b18ab612c42aa4a7586a22794614800b009e29d2614c7d71852264a633cc310576093c005493b84fe199449d4c65877a226a417c82f10e22ad2631c821181931865268a770109110e13d844307551da63b4853098bf2fec1d64297852e281262ec2471819316e1ae80470585316644d83b91149315e431882313b931564b98ab498a709e43214c51980621ba557c651155d27ee00489fa925b173c4964c4f8256156a4fac6510c2227d2626c46d08e2233a625c3af03ca0eaa624c5110281311e3ec8826988b091c4f68c0c988715bc27d885e98831b9c431879310462d4a61fc3ff048e0e2261ec65908de1e4c4118bd906fe277261dc5ad186e1fc261cc8e30dc930de41286e890bf07d42da860510be1ba261acbfb10a130ce36d86110c72300c4164c31857600841604c2f86a6011c591c2570585151e59185469833159c60c4c1b86d2306a616c4f3006612f2615c431075a26f45fdc0bb17f5306e06985ad183530a602a8a4c940b1b54345864f140a1acc20d8841075620ac1318bfc9227123c54789130aa5309e3768600944b16b45124c198dae175c09f4919884225820a0c0cd0b76280a09fc5111232050409f8c19141d24662b385ad0bfe205440b87fb11a2267c09e8b488deb144436d85d712321a2c13186f4984b2d946064c238b76301a610c40b1786119a60fca030d9a306a60ecb571451246636b891898371c7c1c44c1996fe267a60bcbb3102d3056233832d17850c8e19182e498271b6457587391823176c3794c0f8dc2218c41186250a4e2132606c6110c9e1882605cbb310dd302636a8a90980f1b84600c6d51801049e5268126980b10641c74127824e0212601c8e30dc53006345885d10562ff25ffc36f08420e8a48cc68b16c624645fec6110c9e18d2093c12707592a5e02b82c28d5f01541614671952e1abc3384bfb83be04c25fcc6430962192a167c7d5059e1c8a5fbc285075d2fd60b5801f02dd2fce1c48bf18d9a280a5f7c5bb16912e862b6865d17412fb6002800904bd2fae15d80a3057d2fa6466886314392f9e2da892097cb052c3a98be391c62872324c665091e19225f0caf30b3d2f7e191832704592f761fb83d897b7090c1b680c1070d2f6629a8bd78d92187a5eac26305712c863098b2087630f441ae834b149a021409083b097a7047449b4bd1824a15d42ab4a1394261b8a3dcc7090f7211e25e7c17103b205b25e6c2390e212f2e121862685cf0c2c181867905cd2f0e1068bc297931a645474bc786be0f2c15d4bc58d32190a5e1c20101092f064b986f0977f11cc5a54bb391c61b82502c64f1765099e2d6856b14090996133826511b52ef63aa8150825f079c0974bbb820e12142ab48f1877623c25dcc56b0b5a17fa496c6f3125a17fa567cacf0de12ede06180d10e192ed61b8839e97672ad43458ace975721ac5b14a27944e2eac3724bb188362ebe0f58466972b1a2c5ca4bad83ce04d25d5c8e30ff92ea62ec85d112491e363c687f4974f16d44fe4ba5867227f25d1c7390e461c3442480c10709242612189090ee2232c4108a8395060e0a4d6c243135927f64fe86e8940b034c372886910c61e643c98a04974311bc3a04b9f8cb6090c15242d185a219c25cec68f0d1224923f9c5110b5a1fca490c9210dc9008e011802f057d262627d865513112e6e33982e6973307d447e47698ed212a25cbc65913fd2e5655a89190c752e4e370885f0bf92a463278a9093df1b5c34589ee9723122c5134b8f897611a430f4b8d850a0eca5c5c5570aa6079c05b812e921f1e7c43889608deb0eac1d7841b020e243c37a4b898e4e1cc40344b878a22150a5c2c033094d2a5e2808a969707043c2b389f90d9a15125c0c6c90c492b261218ac891e31b343628afe820b0d9c47840ff81fe00140824b7f91a21ff23a0c0d30e812df61388a0a96f707d40a648338fb220ca5bcc3ed07ca102c0ca4b778ece218a500c0cd0b7628044814b758d8a144428a86390e1a1f042444b738a0e13c24a6c46f0cba27544a6862686c30c841b049cd84960e1a4b3c18907cd1e864fc87a10f690d8611582e4869b0d841a64741877a090c3a086cb0d92259c1c3474184862732134c6350c6609a43a0848896e30f1c5268b6f87560eb414389b496db0f0c1d74b6b8a2e14644674b6985c608b21b8c37106e61c323ddc4790f761caa3ffc56b0ffe1ed248ec6ef123a1ac248fc6e3123e1aca3aac75510312d9e5638b6591aa21943714b638dae175c3774b618dc6247c3584b5f84862d7637188eb07052b2e36b87fb10d6150c56586ee967f0eec59f4b5b8ad216b4372886310461e4c5aa4b59819a16ec59a890296af23ac50c432986520a225aac46f0cba2d4e30f86c90a612d4628985a716672ccc3724b4f867227fa3d0c7d90f412d36095895a969715ac2d68b350dc11da63b487f49693158c52b4b478ad614040fc896c968b05d40f681a6968715b427d8b4183ea25b2493c6b70d66140427b8926827316b428886d70bae283c2a281390bfd2cfe210836f12c224444fc4b3d8f26) (q (ReplayFast.packedGroup 6 0x225e1358a9083470f1c1058466834306840d1488f8486281a445c46f143d22260768a16910b08ac144488384760e2a43dc25513c521861b78860908f175c4b08bb10bfd20d608383988e930edc4df458b84860edc1544445815a0e7a1f1c3b711f50d261b98109073d0596088841105b2327c2c583e3088a0d240b246a5839e0532292c94518190d261a4867b060d059620882d907c6211c2c584cf0d4a10c40b243e38b16133c18e8411000e0b6464f8009106a326451b8307060613b433d84e5045e094c35281650836253c10680a9037e02fc080805307c61d2445143e38a4a30ec1f18899112e22743458c0d0dba2a5440f43e3876e28243c787950f3623545318627115e11bc455416585b2104464f88350606094c113858b060e1394276831d000e002460a832d07c62f0c05481bf02ca0402292cc3b111e221c44488851116220c36a86110d1630341b3881f1052208c415886b12021e6443186350de21b841c9852513c1162e20882d9193e162c42bc835060d162e2088c9f05b20fac0c289f714f6106c45c858b106a32640888303111e22241178c628b17327c16c84110b16094c42b458b993e0b6445c865b0b1610441178857906a0c0a2c5c8b912f6134c2088c9f05b229ec20d866d063a086c41a8c99022210c44a7858b0e920edc44d47499142318c453458b841a021c3a48c0d11ae189c4508897115e22f436586c308ee11cc23788ab194e1e743b8884310de2bfc2c586f310f6326c42b88b48e93207c4358749112e2ad444e474990521e6440f89c111421d2465149c190d61e6c5318ab5114d22e64bd84d30cf2104464f82d907d606144fb8a7b0836222c41a811108620c0c61d88b9114608bc1298611113218841db89c08743196c12284770c4d0e661d086c7073121fe43186e290af014c42b473b850a2e340ac83aa82231044088843114f5044651a888d195621fc16c8c9f08220c7441a830304a632a42f88ca5045e326444d821b195a22944f08367118222c43c787970f2a233432d86d910d61c8446a886316122b5c31386e10a4611dc2d085a7037a2b7c3ed817310161c6439d8113022229d42f1833d0de60e5c5cf4cad876e2292655c41112f60b6441a8c9f0fd622fa43fc2d9193e10444bd8a35106a0c0c12987eb194a326410d80bf037e13b42698a7b0cda253c043888d117e106c208889b114a1d263a48367076e196c05f81bf0b420c0c11786e1194e218c3ce886f1046189c46b80190d860e6c57f839d10fe02b437981d104c91d261b383b70cb602fc0dc8173037e1684181822f033204dc3708ca710c6219c3ce88230c4e235c00c86c30d920e6c1ce80ad01be1c64132847303a21d243ed4ca985b2104464f883512f632643f58706994b10445e1843314f5281e06985ad0ad61b8443488630f321e4c503439b8d961b0c1cd4c9d81921c32473c0d310f9162e181822f0d6e0ab427988e6863b0b6464f8411193a25ec368831d146a1fac652888d0836226c45f865b193210c44a788c1114a021c10686d9076e0d9c54e8ca70f3a21bc40088050de61bc40e886890e7a1c6c407858b0dc221a44318799104628245e58019015a09922c5c1d10b42162c0df87db01de16c443e810f0bc5329e46588e314121b8405f85a1037d32962088a7a99430d9c4524c9f8822327c53d49f7946e0d161a9834491af0c0c1178620863b104453d8c9f13ee0c74208897b05b21b4464e83030fd608bc2188c990e0e171c0df80bf111a226c45d88bf114a303446b8a08993b0b6441a431d993e104451b8353063a327465044f18b9613c2631cab518c621ba651c89714122282650c2d908220faa64fc071129d32760f080848fd70c1c33d87ea987730ec329865b117130ee445864f111127061b38c3b13812186210886092f710440c6897a953f030c54f4c9b867a0cd455442738e1a1db41394c99886e0f9264bc43307d125163458944991316b46444c9586d230fa649c23f0f05324637983190ddd323e0fc803902a112be2578552991b11bc6204c8b91a2281a644c3ff048e1c7c5144c87831a0f9a642c20d00da06fa641c3c7075930ee3d1882898670b7433c86990ced2c7e1e8805102cd29d636c8b1e9213193c61946f58abe1bd2341c3c514e9126632d8908820b0edc08240b5818602d2049c5ad0dca21744358b630abe1fec28886d70bae150c43187930a62219c40d849912c20c644cf81cf0bfe17f404987230f86122c26a87270fbe1a2c282467f8cfe133c3414b758d922dd2580c3bb16012bfe1dd8afe8273157c09c4be18d8a2f8209fc56b027d2e0e3288c3a935b1b7c5c147f38abe1fca32bc65713590f8e20583e2990315ec4d74bdb877a2f6a63fc3fb143927be32789ee94130edc504461986ea186205ac37301692a261a98a888fe319443f84bff8db22ffa47fc41711fd075e03f81d698cb31944464bc98cc22f22404c0e51011215e0388856960b144c28a8719160931f6115828a960b1f143ed848916091b3e4fc87a30d9d1e3616b83e48a6b1e3429a405d8142017263dc2dd07d504ce0f2813296f7043c2b38b7a98f301fc028813502dd0bfe238824b0c450bee30886510c410bde0378005005e008417d82f705fe0f9c05484f1035e06525bcc3ed03be2de23f6c5510a9a12ea191c55d0ade159443e89df1165) (ReplayFast.packedGroup 6 0xf241d7827f0792047448d805118d20d4e544835312fa002a1adc35b041223e24bfc2850c8d1136042844d14ed246e22689688f6f1edc39846838ad2246a31bc04502e118be2268b6e863b014c042417f82fe2304381831d116e25fc45d817f11820dec6328c59076a1b143618701117e22f43278c250dc60dfc42e886910c620ac3b0879310462cec30f8637115a15bc317463788d225fc531831d11620dec632817f1182316445e8701117e22ec612824711260dfc117864f076a10f43eb89a9001a125c027868304c609ec31b85eb010a021c037803101f222040fa893f09b601ac56684788c6f15cc21e86c30aa6121431b86850dfd26a6540800a92ff05fc18e88c106f6316421e8c65076a27aa18ec97f06391f2632589a90c85139e0748c6a863b0c7445880d309ce22da18eca3714c6278418e88b711761b7445283c5117a29c4456856f0e0218be45d88ad0ca222fc33484fb184a1b8c5cb8b61045e218c197862f05861f245c24a718dba229421e8701063a1b7445288bd078a1b1c45f8c250dc6091c43488930f321a0c1c2827b019622045e18417161922f61e2840118ea22f4440827b1785298e45986db117528de53189e1116e1c0418e8a1f146e229429f862905221b1c45f86e310d2218c3cc87c911a623dc1c180cf018208e438c870d0f8a1e242468a710ae6123c3328a8f0df2154a538c8ad0ade13ec32c8b97094e2d8401d8313067d287e1f7840107ea0ffc44088a9112610dc51a896706a2002c07c825700e60c0c16e82d71786287c0df4a37946e0c72531c9e1063a22cc36f88a5146f09fc21e89c3878a0eaa18ec88d063a25fe38189e0928b16c437047578a0a17f2390c6c30ead0c7645b831d01a6251218ec31d02fe18c64c088c0863b22dc4588721063a0dec456865f09f61aac2b7803d0d86266433586211052209c41187750f9a211415489c30d62098c24286310d0a191632288ba863b05fc46088b10ae626040bf88c106f61b0c4cc897b0cb625fc05f80cb0c420fbc1fa83ff1102208c454889310c610dc18e86e10b4214f44b3847d0015287e2e185cb09a51c860bf88c111661b7c452872113031c0445f472182fe230421e837b0d861b1c4cc8b5f12f6196c31083ef08020fd41ff80bf10462204454889310c60c744de896713021b840c2800b0b421c82491c285124527de23e853c93c305fc46049c18926154a15ac2b5098125fe3638b5e92771a6c321412f825e154a48dc6c5115f16b44454757848618821a1c077060613b401581be82ff0dec36186c70daa1b6436b8343111a22ec45988a504fe1d5c1d5817f1852293445488bd0da615c44d088af112630fc3718247017e032c43188811046171c31284690a7922be36a88bb0db2229413f86d7116627941d5841b0d8e1f9c162890707ad1f9e544897f001505fe36c88a50eae1b5445d8343111a09fc1d588b7149a021c61488a9117a106c36b88b3127622b437586c30d8e1b8c42e886910c61e943cc882307ae0f643f380cf018222bc449824705920b1c16686250e1a1ce40bf8c4c917b0fd461488a8915f09fc4f2835118ce198c38347e7945231b411788bf0cc60d7c15d47578db222941a183c51119139e36283a58b5a22f21a1c6d7115e22cc1a185710ae622dc27388ac86870d0c3f388bf0dae22cc36a88bb074a22b427387058e0a22da273c3430b421f9c1bd89990db2229445783bd0ade27844e080cb07ea0ffc44088a91126170c2e5843114e2134a1d2cbc90cc2123c2a984e70b32134a1a1c7e7117e0dec4cc86d7115e1b6445288b30daa22ec36183a5115a00f432e89f70aba15c429d88b713c2033c06580c111020d0c1ff8b6686870ef43638893082e0d0c1c183f5115210c40b289bd1302259c00581850e4332140424343877a1b1c3c787970f2a1e943ab8721055a0aa4131830f0686041c1d783b3083610c422a88a903760fd448d4343991e05440f8834293ef1f9c45f8705115e1b5445d86d711661b6445287e7117e0e94456865d007a0dec4cc83bd0dd61b0c36388b70ade278405f80cb0a7a220423486231052209c3cc87cd070612941fa84851152213c55e49e18cba00f41de86c30d8e0e1c3cb87950eae1c8446a8aa7029e054c15682a9158e070c59443a58ae619845a6848f151e191c1d2869d050a3184005850b08fa12e23f3c37b13321b6445283bd0d861b1c32d897b16be02fc065862107de0fd41ff8881104622a4449884f10c610c43708a710b42134c03b81bf041a1f9a4e0c6c7149126fe1fa8b5e874b155c1d2864692f71b0c36382430cb60e1c3ca88d50c4125163638aad01a61b143cb8725167522d636188b4915f22bc45848b98cb6188245ac65b158d22be06986d9114a0ef41bd86c50d8e22bc1f783f508020ffc4548881112610c44278a7109a622d445c88b716761fe43cc8aaa917301dc10785c9037a06144f948b58db2229445c80d30d8a22d445b88bd8fee2cea45ac43114e2213c269807702ca083c2e481bf037a02e4005802b003e22d245cc43114e2213c269807702ca16842d688b7041e06fc0de80b9030a002c015801f13e622d618584e501521f9a457c6c7077a268454c48ab8ada22b2453c50115cd228e38c87c49143082c42c489d8182033c38c476b8a22222a126c0030ed6093244cc265073d)))) (q (q (ReplayFast.packedGroup 6 0x1fc17b4c7d808a2132367c6df0d9d289e2d28a26894b19442524b958daa2e52292c6530a4929063628a40953b10045f345358ac214d236dc427153918ee36d863a92231084488495d8822257260dc3f518352ca61e18c8a91f31b5c47c4a118af628423a4c2430e91225e36a8896963f0f0c63e49f58db627d24b2c40d12c929d62088b28935f15cc4d74889878e29d2442c211163d2016022880490030114400487b882621ea274c3cd111100a6274802886430c844424cbb8d9214da65cc36d070932de096808496df0b5c196440f9102103c4498c6916dd32d60df8073001532ce2b6846f0cb22f6430f80c301a22c8254cc36715312bee1178ca2894b11bc24384a50f8e20843f84af995f62be2658c8eb071532be333834d0d5e09ec15d46af8cce0d34357808499571f5c4d44ca38cb2328a654cbd70a6d329e091816e994b01440b8425b84b6094c0054ca388de2d9431345b98b7211cc2984c9f8d16193c48f4a6d86420f92419c4d114d918ee2b08487147a20cc31d4525847e149264dc2591119322e63e838f01e20eac1f2822b00153216449825b04a6002c63ec11d075931d61b788a898d72a6c4404c69912631344404c63921a267260ac0d1182931360b28a9a970311bc560cb810dc11e4616282ee8eaf0c94472472f947a2b040a743df858a0f7a240c0d30ad616b4465881703f212043c8449f8e362aa43f28756811f15ac29c860502a6023c26b849f0a0a010439787e49877212428d8900982b00dc0a94c058a2a24025fac4730a712f862d584f70c092ec65f085329197232c6454b9f8ba61bca5c6c0ed18092e1e51e87c1091523de4d088f69703218c4118793170214c25c2c0bf071d2dbe12a838e920b036c23b8b6f120a14e25b7c0db13992db632d86e1104a2f2a0f0c3e503c20faa5afcb9d0de107860f0819495b703c456d491190c224443794b29831231ec2694b1d84d62182579c3130de12596129896495cf121431c4a5b890600bc25f4623848a188a240c08f0c0900a601484809147228c24543298c8e190411383288123024452d462388ee188a568c55f11612b3649b8abd81e6002a55cc50b09812ab61e1812515222fdc3414aab8c22194c5634a95812622ca548c12514c305b40b580a11295297e2eb854494b7025430145a38ba6168a52bc24f068a0ae229ac51108de14d44f74a4195e6156a50fc6911551272e55c8b6c92f70f941d58971864231f24aec18914c20212491c5af01b2295a47cc5d7170d1f4e11987108e4317bc2ad46c788de20844688a5b13a91a0e07180f1001518fe2dd888a8c5f32443e986ee88bb06240dc425984a209640054395804200bc25e437d8012248a120cad1118105fe20588a882bb04844ae411184fe0ec2022c17f10fa011453188bb0daa1b74460845d114901160bf887d04821c0c38088b7117e0444022851d0b5a1a0c37088ad10c6208c0ae888d00ae19941be88a50dbe22cc497848f12b628442418123005e251c161437d84fe0ec4160415d8cb61c820acc4011101011608882410e0222fc38188b702fe21f436188b1008a15d422e88a502b207ac108820b0406119444080850b6a100435186e110d2218c43387991046206c082888d04fa192445684fb0cb2180431085cf045e05742aa415982fe21f42ba845d114a1b1c0ac888d143e1b8c42e88690f4a1e641be80bf01e603941c28c3f00160e544498279146a264c1a88c6714be22a40ab897107ae155c2aa82c50c7e17ac545808486fb15d40b58a370d4610fc13e864b0aa21bfa0acc17f10fa1b1c656865b0e422d7c4bd882907de0fd43ba88a906fa10dc4e5404582fe21f445986df114a0114108862e808b22cc36f88a5116222fc0bf887d0d86011449988ad09f619640ac888d117a23e4509415982fe21f40ac87211126208c227886312b322a432fc3f50dc5011621e8c83023a0b3c0798171008a18ba22ec43d024a320a167c00b050a0eaa088c2410e0222fc38188b702fe21f41e8888d022216b432d8958822305fc43e83d1111a118c22b845d076a090438088bf0e0622dc3638111115a13ec32f815911262d7c4bd872107ea100405f882311522204431816512ce1b8400585a1163905661ff8b4e822305fc43e83c7114a1b7c45988b10aea0f4444683b5117e1b1c4ad811f02b22d7c32d872107ea0ffc20088231152224c440886302221b8400585a113ed09060bf887d0d8a1b1c46086d90dae229445983c7024a29d44548a410af20854641816b02de2fd420d8a4d017e0fd4043805300a20ebc456888d050a002c07280e11162220448185bb10ba21a443187a50f321e4c1eb8a290a6e087c120846b059d29060bf887d11821b6445283c70dae22cc53a88a9024a1b1436388b7152215742ba88b10b5a0fd43728a0310ba02fc06c87a51102082c0b38b711906026420d845314812a4645b817f10fa230436c88a5078e1b5c4598a75115204941bd86c50d8e155c24788ad1906293422d816b02de2fd405f8051111a0ebc142800b01ca038445888810ad216bc1f985330ff21e644cc838894f70844101808492b325643904a75824a25aa3f4c8930cf61fa2538c11f02d928de0b581710246014404240038d2e000c41e49e18412059c4bec0eb01c2002a167c6c707b20f5c0bb817902ea1c4416748f984fe) (q (ReplayFast.packedGroup 6 0x27ac0288a4c85db0bb4359498589fe261268fc3c913d533ae1f9838894a30a145818a5107552a1613e808494db100450e45478ff620ac2a342df88be29b453d427585be09d24ddc35d1485078600482d902ca0782464c5d719d5220e4dd880089e3253c04281d708cd0d0e1fb8a8485ef0ff444141af8822138c2758073030a06bc4f983430616232416b82f7010911fe23f84f09a3b176c0e385fe93bf15cc2a9472193be04942bc87208ec7199c285876299f3032c20088d2825f04bc2ab49f18b7603642008c1e915f16b432c846f115e1b244f849c1880e22a2314c6291381272e31489ca864b18a419248bb99f222ea49dc93b117526de4db88ba98a7314c45d497b8c5225ea194c329117526be4d788ba97ef2fdc45d4aad955a22ea088c11111750df61be88ba94c718a453149eb93d622ea167c2cf117525fe4bf88ba9423284445d47c98f9222ea39dc73b117525c631489708ab3156445d4c33986622ea4c3c987117528d651a88ba98df18a46374913922622ea640cc811175192632488ba97f32fe445d4a8f951e22ea5e4cbc911752f165e288ba95972b2c45d4b7196e222ea5a6cb4d11752c6e58d88ba96072c0c45d4a2f945e22ea545ca8b117526ce4d988ba92b7256c45d4283850622ea143c287117509f613e88ba84f309e445d4285850a22ea247c48f11751a7634e88ba8d471a8c45d469f8d3e22ea34cc69911751a8635088ba84ff09fc45d46638cc622ea332c6651175198633088ba91e718a4479428d8c520a32145c62905151a9e31486a6851f18a4147464b8c9622ea321c6431175191e32388ba8c83190445d469b8d3622ea24ac629092919a63148668892718a424948c7918e22ea457c569115d138620384e09a37169c35249cd819e273268cc1f90c09345e1ff86e2817302e43b94cb1848e32c268ac057024a291c4a48a7a934728544d1421f843e0e0a689c501067a1ada688c5ad0dc9343e10583d100ae15ec0b8415f94f6057c4a44d0d80ae0f441614a478af6291a5d2c3ff1749342e3cd83a29a1310c41f24d0786d20fd41c14c638802318a53aca750375341620584310345325e5e18c9705ae06b41834d0386d20f7261dc045187534062d286e0847b0ce411e4ae1884e2b82010c021015133361fc86e2816b05dc05a41ed821a07b40a641f383e606a240cc793103127061d68cb714ee251c23382170fae2a044de83e51066065449582e5099a2704666830a94ab038c52a49cb8786002408e89cb075933fe2b48c8c99fb208c4514907920e0f62596cb2d05a532160398c849147196430f410b8a8a150c08588a299f707e401c8605012a0ab265cc0c1197133e602b8665057d2b3602b8575079204944aa8acd02d933de0858b868ee716743b94cf5808a0da44804cf3823e155a674c5b519d130de61b8aaa950b0f641eb817502ee2a125f1cc5112c127d64b0840117c621ba17dc9f511c20bea678c013015a1c4210fc423002e0f5c1ec86f10cde087c0578116843b108c00b8421132221841eb86f1015a08743a64cef88f6134a665c26310012dee23c82d50efe1efa5aec2f509b6189a59dcb5d0d96284a4d6c33d055523de2dd86e110ce0334392853891230ffc47b47ed845e091c44882c28263079c3f6813091330dbc57b88989033206448a495392a60e223d1cccb16f5088e2d686d90bae14444d6810f0ffe1ed4214842703f2200c3fe87390f46234459d80d1044533b64128aaa99d707d454e47ad8f5a10124f8c9f10dc133a620186e899cf1ef43f04ce58bae15223c6c4330f19109621283d9039a1bca30bc6870c2d338e1b4824707e20e0a42bc2dd10ad325e2088bc305ae325a658c6e310d2218c3cc882319620e0a5bdc0cd16f5108e21183d7062a1bc2670c38910462ace36588b88d031334268868082370014004811b04c2038c0b341158a8a150c08a8ab299bf19745634cdd904a189a402c227075507460e8880499b70efc1d54cd980be06a266bca1911d623a266ac24705f5334e1238c24979b092c5e64cd188e62ea2667c8e500e20212666c6af0cf927062c389c099971d4c4688bef819a2fba5fac24713b916ae2d58bf4913f0d9c1b4889e8ec7015425e46758c221b3a192c675064a1a9a352c5130a65069e2d781a689cb139441d4371838a1a92111cbb706e2088c3b14cc9819a1fca661c34d198532d60958cb49257167449549a79526269c4954cc78cea0d82111c6c304460e7a662c37505920f5a661c055015109d613a822c96270f0465749bb862e1bc24afcb131642187a11ac711109208d44dd474b879e199c4af40dd8e960372589c5a71625257e02b895e99631b2c31249158ace24524d6c5d71359022604481a898c728740658cb0935b243c4fc8c6313593306016838e8ce719cc1f54cbf8b4e144c5014cbd848e284a319c2630731185e30b8632990b03e40df4abd805214f2072c0e5157927de07989f6805f00bc005463781e618da53ac5cb0b8629d2594c3c3112610346428b2887bf05cc1ef4cb587820eb2659c56d111616dc6594ca992fa32d2570c86b15c12676435879b039a07244ce839c993b11cc6544b058a222c1217bc4cd05ed322e06d8c9c894b1584252452586721492363c5690d8d244636c89109247157c49148f98abe23e2508c66514212c163628b0485ef) (ReplayFast.packedGroup 6 0x57c458857d0522326c44d8487064733943fe882119a9057e2438a3d188e18443288ab682b7057c191821102b50c8e01883c902e200ac29a8121128e047424b81110caa0c8c005866912dd0c8e1e481710e020444018802b0a6a04844a3811d020e125c249822f079222cc191800b1182121c4b78ce50c9a1ff43088abe8cab0f2429a8121128e18ec1d382c10e0a125c33481108c7700c41e48121128e08bc088870508ce14ee45f83ef184914d61e4894914f60ea40b788b30a7615f445883c9129229ec1d481671616230405f81110e0a14d445f453b8792252453d83a902ce125c29d8582875300c41e482b100a229341d444b7925e22b2161c0570b0205ba018c3c900620b0c13d827714f60ec405f84b7116618ec48d843d0e060d742338d6f07de1fca31dc8c100620b0c131827704f60ec4088863b0e0a35bc4be88bf1846220231dc031058609dc13d83b114f612dc459862d8d0635bc4be889b02b2024a25bc3c9024a2f4452943b194f60f2465289b502d50b0e1e483b10572057e028815b949a25a2036c705117d00c61e482c300ae00c41d882b880630b0c499892f0a22044468a8a630b02015c0af855d0792098c13d82770c5a041c08e812102b6002c357808518b622fc04384b7006201b40378881112616bc674885d10c61fec41587930a8a2ff429886870d1a3342316c2770a2204441e48b0b02ce2304341897d1136220449187ef0c5a33d42a3c96b11510b0e2ae81110792124c31d82c30836293421e843108b2014445482b904ee0e9c4f088851182220405f868301ca35bc2d7889b0b060fcc68f8a0310de2902161c15f02220f244e98bd504c61954083812102c222b42ae89470586193453188b3090e151c42e846707de1b8a32ac3c9075918ee08883c90af21c0c382857d115a22cc46088bf1162121c32a868b172a2f541318aed0c752f561e483b10752058415c4b9582220f2420d8a4d08b22e540288bd48b3316642f64d6f81ca22c268fc5bb1871311649987f31165228e1f88c4482230f2413f81111146347c15c48a39146347e0288b709147228c45a825891472dc4108822f1a3e10f4369811111462e3c1e485f10afa05c405f8d6d913626944544205842608140424d6b8f32341a6b4c2791a9905a6079804d02d129ce2c08a729acf09f415d4d3b87a234d61af84668c5b21ac3fd85d70d92150c3168b6294af015c2bf817082af104c43d8255079634ec13b895502ae048452b408d829a02340a74cbb817e30fa5c7c3c504fe30a204fc09f013212f20c7cd23031e021206bc0d708ee32ec3114b89877a223a133c3bd07fe099a551c2451545299e1238b3a9437011450d49ad807226b22c5c3670b16299c1cf4a53949a294c6304a4789e62e3a4a5ca47024a27dc4a548b581c6047469a46ed803600641c54343929e0f9200ac86b0f4a0fe411f83390cb62d3c5b38c93116a2cc45748b5d0c4e247c36586c901162b8c00a8425173a2e241a18d650b521bb42cb4b6b96d615126b2c17702f2233a6b1c4910c81273e07689ce8eaf1d5c18344cd899a134433e4d61840e085c04242bd80aa0af26afc4010b6a29226aec8390d29356e09283c7042a05bc6acc053149a274a3ddc59d0bdd01063dd8040811b02340fe48e791ce22c2145c227051521b628884d914d52036041886c9017142425d478b82ca1e2c233843b149a01c418182db0cfa133427581970379185e2f2880d10161f0c3ee84890c2d355e1e0825104ee1f5c6258a4d128e015415c4d55820e152a6a9c21502d535461df8b0a857f09e415f49df891e277a10ec6d90439353e1fb8d2491330eec44c41158dbe0452111cc1904450b7e22d82de99630ffc65849a7888e269a570c6d915c132f61ff8cbc933b1b644ce48a387a2228a672c6d719c9330e03f8cc29823199c6084ca587a23292679c57b19e526ee10889ba96331b6458c49298db224a268ac3c71a292a661dc8a9893ef020453d48b78afe27da383c6d5118117c62f887068b0717c42c145878be2161a2c2c5f10b0908662f882188b9b17c42e6450f8be2143a286c5f10a1917be2f885ee8bdb17c42f6460f8c1e22da109c213116d085e10b88b6840b081445b4207840e22da2e0c5c1116d16fe2df88b6842b085445b45718ae222da2bcc579116d15de2bb88b68b03160445b460d8c1a22da284c509116d179e2f388b68c13182445b46078c0e22da2e2c5c5116d17262e488b68b8f171c45b460b8c1622da2bec57d116d1c0e38188b6841f083c45b4d4d891e191a6a5c567021e15226a4c3ff134123d61fe88f498230d7c697447f88fe097a1b8c3711821351e32d8243167534861e68ada918f1afc3c548a39a42231a29bc46f0a6e1b244514d4584c6300660086e28f1b10243c64d43891e2e2a53ac18914e93506137870e9a7f23a469ec8cd10c6197a3d5c36907ea06fc0dc85a102e61eac50c4a978cce2a5a673c25104f2198c5e344d589aa11e467385029a77001c00489e30da203f269cc36f120132961088ca49a6f08445b84d358786221452683ac9a6709fc1e28a2d1a6329344f54d2f87a2288a696c36711212c761dd8b1c8fef16ec3fb8bee9a5716ec64649dd847e2772679c48f19e534a62ba8a909a4f15cc4ad4d25998a0d0a5e8c05102dd2b36566849317a1348e4a783e69a43))) (q (ReplayFast.packedGroup 6 0x239c4e1889b086222a41b483c507ea0d34456856d0c2219442378953045e154415d434d886222a444d83f5149a021c21e83c5069a015432682b9045e0f0237bc6511979154633485510b5a1c12315c417110115461fa88ad0c9a32320efc0a11136223409680a50c76077c4e1841b149a10f421888a907ea18ac2a886f58e0a22fc62883228aa3224c1e285510b6a220420b820d00e217c40df80e909ce319c12788c68aa3230445483f506d21544449462b886222a41fa8369087a23041e28893149a106c2d0862b0aa3286442e87a510d60f5c4b082c50aa222ca315c5a1086222a450c885d10d60c8c036455193ca1f9a2a7c5671191152662a8ccc8647106c21e8ab51181077e44d83ff0a3a01141e2887d0c22077c61488a906d20c8c40f882910461e94480879910c6325437380cb019e03042c68c3b0e8e1d7444e82c916290c8e44d82470c220ba41e28cd50c4222b432682bb18620d34402826083bf226c1ff81df0646270a1d7c61107fe01142eb8cbd0dc621743fd886b0a9218ac3774323883610f45f188c083bf226c12383ff02bf1c1419140a181420fc20abc5631891028631d887d111a0f140508c9b13ca22cc2b18255112608bc0528af50e0e30a466d83af1152293408383f902be22b45168322814322341e2812d0c7621f415d82b90c9a028436888b102ae0e3c50b83ef1102336c1a88a4d00aa22b20abc6d1078a2a6c00f80fd13ca2b12050c88d025a029431d8007078a0ae415d8d571852016c45480a10132055c44983f903bd0fc636888b086a707d45f243518ada34aa0efc8ad0da219a43828b831161055e00483c50826055c18586bf0f1504b6052863b111a21f41a988c1128e10ec1e287d706ba0d2c093800b001a0d44449835f065e2c2c45f864f0876041c09681e703be22cc53183b110a21c0c454856707f2333448f89ff184a217434686870a0213dc11b87fb17522daa1a9c35f117e0f141978a0484ff333445440a5911a09fc05288ac84ff0f1413f866513d60d361e2843b149a251c51540a5911a18ec1a683530da2029444983c510fa226c12389eb171e22a421e8a4d010e196444d83f10783226c4548369008a23041e086e31ada185442e80cf01821e9443587110846109439143538c7621f4458856d111a0d340528893171e22a41e2835311360fe42a780bf019a220457d8a168a9f2d94237865917b21e4c43f435391620da412383f111ce27b45fa40a5878a34c43558351078a09fc0408a89075e0eac21e86f513ca002c1a9824f14f2028404c80a50d52192c2a8854f0dee19f42f884eb0c1d1bde229830a8deb2e3c45483c504fe0eac21e88c108362b14120887b11361f243428bc10cbd0f0631088250cbd0d36446827f117e198c1a68355078a34cc63389e50ded0d3644688bf0cc609fc37a83c118960d3415d8c9b13ca198c69986f7892226ca37ac893111a22fc331827f0c76226c02283c5171e0d7c45482bb186227ac21e88c10dea0fc44f2800b0dc625cc52846f593f6098232ac92301b2258a016c02d02e118ee018888c8b1312443254547878615e4548453b87862982243c6850c8511ae0bc81751249110e36583d88793111c1f283e712560ec619286fe8753012c59142c3804e20ea0adc3691145044610a857d02e1040e1178c248063056c1e488ad0206082c01880ef14ad00c6081829100620b0c64d889b022218440ad88ad1a2a22cc4588511075225f4113824f1822224c45f8c5d103e0ec42188cf511510ec608188b1075225f41e487d68753040c105811100620b0c30882911936226c0ad88ad1a2a298c4598057045e0f2429d8a730242251c68288a906d20ec40d183a907de16b460743b1949a10f41d38a2d11821bd445f43a98206056c45680570a7604844a3820b079205c45398d1503460fbc6224103852200c41618c9b11360444308815b115a3454459822f1102040c45483a91162144406c816119ea1e3a1d4c29100620b0c64d889b06d2056c45681110a3a0ea405f8d6f044e093c6088893114622fa1d4c15b115a15fc1d88ca5087225a2081c2c302b622b401883c90752002c081802b0afe110c1d8410380620b0c1d4800b04ae224c21888810522326c44d815b115a34544598057022222c4081853b08d6121c49188c10fea1c0446a8c5d117d14ee1e489490a6b29ec0b3448782b622b468a88b31162144414880310586326c44d811114c6041c2358ad10bae248c5bf854488d7085431d43a9886200c40ad88ad045e0444114822707ca304429d4323984a22fa161c15b115a34544598057006208bc1e488b517a6047444d88b1129229ec1618167017e038444089230ff21e642a3816186d233aa0adc031045e04441e484970926056c5668125111225241d48955115229ec0b781670aba15e405f802b11621a0c4be800b1956226c4408b0b14a6313c20d843b008a0da41f985af1182021c39085cf071216243c787970f4a21ac39283d90dee14e40ba86910d2611ac492415b892e00c4117811107920a4429a8107023a04844a3815b0aba05844598a631936121c44d815f116215f432a800b049e25bc44986690e020c8c46046558a6a00c44598121128e125c11781110792195446087010cd230c413182fa8cab00c412b889302b604441178535020e157453188b3023a) (q (ReplayFast.packedGroup 6 0x223407f82551126028413d80471ac20f1409683ef07f20e9a07fc88d0142011c07f88c1012209dc13180a50c7621f409e88b304c222a41d8870502b504f636888b1027a0fbc20a8157110104f636888b113c61fdc635404781fe2304048888d014209dc1e280a50c76011c459813d0da222c404983ef076230ac454413d91661254131822f05620acc17d88ad0da2161452d404781fe230413088a9012222341e28a53010e029438380a104ee098c31d887d008e08bc12a8c9b112602ac65a83f90dc6184420d885d10c621ac30c882315ca1bcc37886250ba61a4c3488723124a11d43884047878a294c03f86d1076222c42d686e510ba21ac023800b1956106c19186f3117e173c5898493189d011e1d885ad0dca219c40d88630f262174435882b0f4a15ac043804718b604f432680bf18d6280c5cc8b410d9a1b2426b8423143e18d2130c091111a0f1452980a104f604b4052863b0862101c6108cb50da2119c64d809b0c5103fe048888d014209dc13d83c5025a029431d887d0dd610f438183af069a03fc29f8cb51956326c0238c5b0da2193445887010df222fc13088a9080e30844d384e084c309841d8c3ef07f631ac4f140ff875e0d3403f8091111a0f1458580a10e0618ec5fd85ed09c213444e380ff13010ebe048888d087a04b41e280a104f61c0c585863b10fa021422681d91166119c36883ef082a22c46648880869b1c0403f8091014a223421e83c501421c0c37582770c7621f445f83b101fe14fc65a8cab18de326c62d864d069a0fbc4f18c9918d60fec454434d8da222c445f83c504c3098468842c3880e0f92130c5ad0ad62174434886310ce20ac3b08793103604f405f8c6b141e1a940fa8b9916861b140d388c3039a185a09ec8630f2621a43b0856b142e220406681f515b903fe04880a5111a0f14585863b10fa22cc56183c910f622a444983f9078a1b8c6128863045e1e4c3688a1711622fbc4404091911a02841e2812d014a18ec43e889b01fe22c409e843d117a1c0445f826111660b0c3818567075e0ec41e488a901220f0461285d9069a119c117867f01360c0a1e4cc3512f10f06446863b014a04b4050813d0e020f1421e889b01fe22c443e826105861c0c1d783b11166159c45f88bd012207c42ec8b0b153a2fec4408851082e22a433f834c875f173c03f88b3117e22f421e887d0ace17b4268859d099a0d3445489bd07da10241b0434d8cbe3094433822f048e206c4498b9911fe2202161c88d01420f1413d813d010a0704052863b10fa04b407f88b10e02098445982c30e06159c04842c383ce2c2a048c88d0c76029409680a1027a1c0445f864f1136184443e80ff1162098445988bd087a011413183c507622c2c5fd890910a222a41b4865f184a21744328867048e20ac48087cb10362ff428b8541124e1a34048878684c309ec1308085196e17ac2ad85550ae6124a130c3c5087a2a0465588bf1136011413d8263008e098423381eb178635840538881079216d406588a914322174434886710561e6440d81610eb208bc4568c710ae611f432684bb0c222b9a130c3c5087a32ac45f8261082e1024617806f110222a4381845f18fe07d42da883b10ce13cc40d86050eb218042ae88ad0b9e12ba130c8bf113622f4669889282ff33a4431882318b904f6446863b014a04b405080ff10fa04f40bf4145898615cc24a413d9136098430888c104c604f44568705069a1bdc0ef413d8e0a114c24b88c1027a2204460854f1166199c1e283c118e2142c655845f058504f61f786110816105c454889306d21b8c123889110ba218c4d28619028a04f467a8823019e030444e83af0c4a1d1c26287b887830f142a78a531165098644d86ab118222c413b827b04c60f1438283c10cce098444080cb0802153c0fa8a1d116621a42b987990ec224fc02f849b08ce32ac027847d0fda130c51480a709e222a224dca4d08b6142c6614261878a2f0c233843b149a32bc02a850b0586299413043c18c2222c445686f711260d344408bc309ce119c20d8a4d086201c43d588a8869b22b42b78493008a032c200854f0b6a07d454e8a1d1166173c42e886910ce156c41587291036041c557814b093618120bfc88d014a04b4050827b04c622fc460889b078a05fc2188c2111021004600417f913622a41fa88c102b7300445f40ff913609ec131887d069a22fc07f88c10be235841e08c231102105c449817f01a6056a1e0c3c507821bd423343c187de0fd41d3cc7708cd03fe43e889b01a622f4381856b0b5a1c7c07f822f17e503fe43e827b1136034c1a68703087a0f141e0889b117a21f42b580d30b5a30e440b843d117e147413d83c5110203fc0fa8b43173222b42e783b1074e22a44b58851152602ec5bc84d10d4d0e9e2d68a190fe621a443188b30ec21e4c655804f15b90d36380887d1136034c1e288c10e0a15ac2d6834d083610ec1d3843111520fd460d8093140630e411788b310de32bc2498a40869b226c13d83c5069a0fbc2008467178622021a6c7050b5a21f42b588c11136034c13d83c501261b9460f88b310d2218c1178cab0ec21e4c1a6888107832f0c61084671152105c6448892869b16b42b580d30a3a0f140cc81f501fe2b740238a5283bf18ac44940a1825a029431d887d111a028444d81df1162) (ReplayFast.packedGroup 6 0xa4c60043038606224a0eac1d51125060e0c1889280eb01d444942e98e5e224a08dc2e902350ea61d488928eaf1d5c449480d85d2203247ccadb11252396690889283c307844494345868a224a470ca351125237e6198892835f06bc449485790ae224a3c6c78d11251a06174868091af0ba446f48c9999e224a463cc7b112522f61748cc68e971d2c44948b59952224a12dc25b1125228e5c6889291432574449435b86b6224a0b2c165112521ee43d88928fd71fac449488b91ae224a0c9c2e9032521fe4c1889285cf0b9c449436185d20d82436cb0d1125216642c889290a727cc449485190a6224a276c4ed1125113e227889290770ba451c459b8b36224a417ca6f112520164e488928ff3264c44947e792ae224a3ebc93911251f264a888928f770ba44a1407180e2224a037c06f11250bf617e889285f30be44494347868e224a16ec2dd11250b6e16d889286030c04449407380e6224a16cc2d911250976174825c86cb0ba41b242e585d20b923d5c8e511250c261848892860f0c1c449407780ee224a182c30511250c2e18588928cf319e4449467b8cf6224a206c40d1125095e12b8892849f093c449425384a6224a1aac3551125095612a889286af0d5c4494417882e224a208c4111125106620c88928827104c449433780720cda3d4c58f07311e2e0618a208ed725944494769966a1b9a3aec82f18110b5e16b88928cd308e4125811686070c0c1e888011436106c08388a110b208444a8804b004a05b218cc2b90576015c3344317862e0c6440041d183a607423acc30311250ade0b780b702e1003e00782b701bd1d5638d87e48e8f293c547470786721aca37ac48f0c9519163308a8e8c57100c60143138d6e0c4c358445d8a16014c2614409915a174c45941d58f1a2f0a0e3c86b0bb610a4597899d038e07521d3c10f176e2e1a1accbb70f810a7655c808485370d8c36042958a22043c4fc856313b5060e519800a81cf196c45f862b11821bd4449865d115a1b6414a829b0c9a09ac13182910e0a060c07388810d4e226c14e870506b2116c36888b111820e9c204887c853b0a6c14a862b1182196c45f87050522098c135864d0db2197445686f51126060c07388810d4e226c3aa8359053a1174050864488bb23041e6887d03ea35344598567021e2ef448a440984461c1a03ac9650812096c185830508ba002c16b838f00ea01bc22b84d3010a06444c1445d84b6259418580250015039e2048c3306b205943a3875901ce134c0c6845d001601cc185802b0371117620489671a4610d421988ff12ba31345f640e788120d6403b89c90eba2fb4073845c8ebb0d6420489c900ee0594005802f00562dcc0d781b88eb31d542048c330cf61914269841b190d1d1e20483590e8d1d56204870506b216842da85ad110222c43978747992e2f0c22d86b916dd1cbe0b284e7190a29d400543a788120f34233878d14f5060e31588c10cb622fc38286f51126197445686d9052a0a6c326826b04c622a421083a70d1a226c0c185a10c890e9e21086d918fe0fec42e87a510d60e9a0c1c41311521c141ac826b04c622046a688b3167e21f427480ed0416273c3218bc504b60c040dd869d0306333a37ac26304d6193431588c10cba22b437a889b0cb622fc3828d4d11661b4445885ad0dc204b442e472183ea175c2b38be68c8b1c14370885d10d6258437888b30d0a123c32247079a9a22ca37ac29b1a591a9e1b38d5e8d4b23e448689188d1b34f4683467f96ae341a315c26b04c6193432d893b117d18a62b1872e8c3309ac32d83bb154626b45748a0b066a1a34359428f92de0a3a0d0c1a111f9185e2af88468283100c0a045d98bb2071430145d3824a0f1c641894b00a629322cac36f08420f5a2c8c5090c1d163e36c842915d609945da44e181a213822c6c46f11161b843648cfd10c512a601e865d0ada11bc3b484a90f8e16264108bd68b0b16b4370455186b2224a25fc03d0cb215b454389850951120e2048892848b15843b540a78e720914386402d8982120c25f80a70059153e2f0856310da2edc39c45418e1a2baa278c5ad1765138606188ce89af157c29844d18ad216b411f8b80899318442378473160913162c8858d0bf912be2e986ee8937144c467449587ee2f746628d6480bb05ac02e816c89130a1458d858888eb0cec4d5445386f6319443e444d98b221f20e5c36909920b3468183d703961c3a222c047114910b612386268793173c0838558878b0c841f243c184fa34ba086c1f1085204321d8c581042a05c21d7c5b513cd078e2ce81e30bd907be0fb81ef0f0d04565d48114821b04344ce85db03a90e9e1b78b1908460f5c337822116590d3607a83cf14ad08760f187ba839f08746834017839e10b2007c00f002e0aa215bc3730889046e4a382b70235025635980950d610c8e2e7860e85f70dcc60242b389122ac20ecc1d90109056e2b9815a84f719ac6b14095812a1e1a13bc2850cc23532130c6651ad1056e247895b02b6154a0afc26b0cae2384604415b83ce17ba09ecaa70eaa2d1a096c5110abe175c565401587f21b8c42e886910c61e14411801481ff15f46a940a580ca018c1b78d248143106c21089c108cd024604883d90b1e165442640918f521e943b3885d0b1a1b9a023c0a5008e03fc117815f0122))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c44d82910cb622fc329815b1162260c24b88c10c9a22a40ed85ad065622941df8359110210541ad83630836293421d843908b2142c1d888b312c221bc43988d10fb2206c09c43b1882a0efc2478bc904ee2a6c50b8395151e097435c88c886c70efc66d8467075a0a1c1b18551196e0fe454a435b9786083421c81d886b315ac63f8a0116b207d41fd80cd10ba21a436686c508e624843d2886b0ec2217c2ed87548657056c45881db0b5a22a446080e7077621845d9879c863f122c30a835885bf196c45f870502b62e2445842cf807a21f214ec6850db20cac18f846701420fbc62886f08537120c1f24289878e0ec211dc4b701c6047c52c821d0179056609b859b02b1056e329815a828b051425e415b82b6076e382899282b70a2414d86d111360ffc37188690f32041445283c7053623044c1828903b6056c45986d1113608ec1ff85d7048215fc4c986ab092e1b8c5f1885d10d2106c3fd886b0f321e146488b63020a229414e88a919c628a4150878305de004c16682c90d2a20e43e1871119e2122c28c854a853b25ac614811d05be18dc167429b85d2264c4c181db0fd223040ad88b30bae0a24326829d1102056414d8a6c853b04dc4c188c10346105c4528cad035e039c48841db8512264c46089830c9a0a7445985d708f6076c368889b13320d6c1da83c7114a039c48886a702ca22a21adc98313260a2432688c1053a11ec0ed86d11332226c003800911660d6c1f784170906220445485b513ea0da4524841b059e32b21adc98313260a2432688c1053a11ec3688999113622cc2eb813706b62dc44528cad01ce244435381af11010d6e2a888c106b627dc4408467083627d20edc6d10c9a260c4c98289053a22cc460862d08f6175c2bf889b1332117400581db06b627dc029888102e20ed41e386a71149076e4608b71114a32b407389110d4e22a4440848303b511762bf847d116e11742e18b711102229465686a688f70a7445986810da2226c1ff86e305372174434886b0f322d8c0828685114a0a6c5b841879102170c0c3859e853b15fc24789df151e17a434e831d05390a264c989830c9a0a4423d847f091e15cc4ef8a8f1a9a17a434e80850a16130402484ab00122d3414444ab891e04bc13b800a88ff11ec43e890d132d11ee4ce887d1326260c460864d0522056c12088b3121a154423d8815102e21ac471855116c61a14360850709a619b42eb86ab08fe145c4a2862e88f7159c2eb8b99110211ec269869911be26dc36088a9095a12ac2798b3f0bfa22942d08b0309ce14f223dc47b130111fe2a885d90ace175c2a28543021e121445289b712fe134c371850707de1b043428bab102a2e6444086d100ee11fc40245d98ace175c3fd890b102a21c43798c9116c61a1436084f30a0e180c2fe85d909a607e42d285b10cda2492486c8b3118209041488983092e1b442b385d71219267614888c11306264c43e8497133a056c12088b30bae159c3f486d1121b226c632889107fe32c448686cd06d61b8c08588690f321bb24cec87d0d02265e368884f8522226c632899918c622042e181d5109e1a3445449938cb622fa174c6d11135075644088a511362664656868d05d2075445442e98d4e2204346841705d222a24c2c3f91151260e32e88ac80bb047c02e41a3882e15440d1835b14990a6e285829a878b1d1c6a6841b078926062e5807716e5255e2e188808c6f0f1c31b8b7087c70ffc1f141cf86ce0fd40e788e8916b104410588b487170f5c1ec82d302f2255a11ac3ff19720e2c067823492f30ef44bc41d987560eb414381d8840b08142bc8a3692fb179c4dc481188e611dc4084979808e3162235c3d717ba0b1c23549738b821724269454d82e2059c2a68bac912b011436c889492d3233451240fb81f622024b3c94f07d1221e368888692cb02fc07689d71101186e6488d5c8a4322fc4b2888107fa036412380450e0a24f44f88c89132e1fcc4a4885d11521484459861b111232844804965917e091c460870507fe1614049886911661e6416088ad0812229465083e30712223405f8d0e858316b4160495d896e21ac489495789961df24a5cd59129519c6105888085d70bac2ed867092ab014415b8c7892a7216c1f541d383a60252077c0ef11011ad641c87230d2e1ad20b2c1651101171e2e3888092a321b462f4949880216ec06c89a2862f208446885ad16a5083e107888083b706244b381db07d602f416b81e511410c4618b86b3061e0c4440048338c42187c12482370f7104862038431185225ac5b88b1f050e0a1409083e5042220cc172844e928702fc297838f045e189a49fc26119e6002a078c0f1009605c249dc69d05ae2a2a49cc215089d24ae1e18a5490af10c44bd459b87fe0fd41f781af90fa22a41058165116a25f42cd800b00e606e40c681af09a619e442b459b8312231c0dc807100ee253c2cd84d2916b05944be8a311169246e371882511711eb669b844e8e7f1eb4575426d84da1cfa48ac20f082e06fa3adc1810eb61ce2486c7fd11c6345a243c263090d0d4620183508e43100c39047558352022c28284230ea924262018156858315a45c0428f851e0b02063c515018e14ca40cc8191691132623b84c891ff07e457543098ed6027418446198c320e7a449c485150d12fe23784be8e5f) (ReplayFast.packedGroup 6 0x23ea0aac4230eb60f62091c25f0eb22e6c18541219136229462c88d2823b0dbc05281f31a9d045e2098c730eb100b6666865f000e226a011c8b304c2123c332868300ae0f3c4978a11179e00b449f8a850045044e11f861505920dd4574822505320bba07ac5ad07f222b44c18cfe800f0f3400340e3990e220206ec265054901762d085bb116a2202024c48f0975006e16c83ea800f104c36888b1000e012445f811d114a006c071838f045e0954606888d103e208c135882b10c6302446085850e05006e47c86d11162047445280070dba012445f825b0016228c1c7821b110202fc2dd864f0c220374374885d10c620ac3c98823193a303429b861f00362c1469c805c81bb0fec02ec8a90426078463984cd0ed5001e0038683009222fc08e88a506f603d41f7838f11f2095412d888d0da2044c45483fb1102037408b866b065212442bc805c822f1c0c460820b071e33cc0d1858102d607fc42d8085037606e414e897305fa0c0433b40dd9162196c0558137115e16b42c288ad1282218c6798725104622cc1d08ae90a222b4438480dd0a65044e1f7838f04b61b44458822f009222fc3c6818f14f601fc1ab8467114210dc44085f10b76068c3708c57115903d60038683009222fc08e88a5082621ec472838f111a002c11786d1116203d4454878d031e29ec1ab8467086e17c40d18ca3115903d6055865b12361b8c65186c30d921854309885d10c622b43d287fb104633cc1d0862711661c6440887c5091603d40b985931aaa02f207ac36f08860f7420e8116800f104c129838f017e044c4518881009203d445483fb0da222c42dd86e710c61e4c45f88230a6e22b442e87a5000e047445281210fe622cc25b848f12b6154c0aa812308ce2f7c37e84508243228c10a870308ce23045348595058a1f22089c2531146220402480f511520fec36888b10b761b9c4318793117e208c29b88ad10ca1f2c42e87a50f36086c1978121045a098c13c888d0cb60e840ae8581123e0cbc08e88a510a61c0c4be88c111662ffc2ca8ad50d1e044c08b415d915a0fec3f988b3096e214c091895a8243094c4518881009203d445483fb0da222c42dd86e710ca1f2c431882310ba1e9408e88a506de086c45f82c505b6271c2ca83d707ba22ec4608177111a196c1d087030e2226ac59b40f584a6001c004840d05b2060c14181e107d6064426683090109012608e88a50242094c451888102ba02fc07a88b10e0a1c042a888c10db20124673888d03b622a43b586bf0d7219042c2885d10c604b43c988b312ca123c45641db87f631fc0498b5b10ba22cc25b88ad10d6198448940498e022304382811d114a1b642dd8253043618440ed88ad0e962234024826b042622a41b783fb18fe213442e88631056208c3118b7484270b643c6828d0459076e2dd89d50fea23543f8415d8242094c209838e8243048424b84130e0a1c042a888e51182002c36888b10b5a05744598c171816185a0dfc7fb12162054438861682bb14fc11d41218d0622b42098705071e08bc36882c1116104760ed88a9023a03b43418121110203d445885bb017e0f0c31d81bf02ba1c144608049117e1b8c42e886310d61e4c4118537193a22b42c08d5b1166090457182110e762dc420d80870de62c3c53542118dc6218c4118a050e5e30320dfc11d01da04840df80f511620f0c0ae88c10126252c459415d88260f0c0ae8d51087a214c0aa846683b710c45944121910218ec14883c307de0fec4548857024106fe08e80f5116222b44b2879310c603b450e8880834716040d141af837e220208ec6d1116206bc1e1863b16e2104c1ab8211071e119c117825b087a047405e892b009214ec01980530132157445681db1166151c2d686c7043a1f1c449855a83b722b42ae88b10a7e14442c1860b122a18fc44041af8c760a441e18413071e272c12d41a380a6084c0b841a18dbe0dbc3b3415b80921c044c940498c9a23040ad89831162196c32988bf009221f40d18881035e226c1e687050b5e076c454812105be100c1a788b30a22175c568812d0fde20540d0434f91be154467986450d7201d216fc8a50db2125c372809310ba257445941db8cb622fc38281af1136068c440804910fa194c0ad88b11306125c46083fb18fe024c42e88b3096e1e6c4358aad114a039c49483c917fd06be0d18881009221f432d88bf0ca6056c4588983092e011406c81af114a32b4073836714121e3c3cb879b0e4a0e7c0838705124622cc25b895a835f220446085d3116610040498704834706bc454804910fa0a4432d88bf0ca6056c45889831182193438281db03460b7c44d8999195a1a3216fc8a509d2096c1948cf3090a1a9445941db892e230429083f91136024c27488b3096e123c5568328835f012443e82910cb622fc329815b1162260c460864d07aa102c0d781db0a42226a0edc4e90e0a16b4370885d025a22cc2478c810651012646082910cb622fc16f864d02b6260c32981db0092229436c889b080e22c41a788b30e0a16b4370885d10d60f121a7c8a51182088c382432b83ea15ac06688f7176611a43a9881702a630b41d740499136101c45883bf0e0a10c44b58c290b5a0a1c142832b110207d406688191166123c65b89a90a1601241ca8cc109790cae21883bf080e30844c6834e83b7)) (q (ReplayFast.packedGroup 6 0xfe4666836f188221746128901105608dc26443d791360dd61fe824717d20c6e44d8445008e11345064257882a17ba081c43d0206095c1aa88bf115a22bc1f84257820610f444d82570c62317419c8823108a0c6212bc89b087a18c462e882310c633a462e8823108a218c081843d0ce222341e888ad04ae197c19788a9075e14ea18cc2571159040e318864f02fe0f34081843d111a08fc19c8c0d1046218c4228ce91a0233340208671082a03b449388a90d0a0e3c0e083af0586235c233897b087e0c6c18e854c82ff18c41ba889a82070d5445f864f087a040c1e880310c22229436e817f113633a442e88631056208c606861f045e08dc36888b1099234e445483af0586101c19288f307ce0c6421f89470786078a0bfc17f02050e760778a5682070a443388355117e0dd444d8415069a03ac2f7898502050dd612383ff18490b9608385ae8413132455d41fb8d5601bc45684fb174d064e4c5828e81d70a4449880ed071e0964128819303120f9c1f58411082e0b9404284cf0412173426f40e181d6038400541c980e6002a0e2c1c901de0d120e1c367062207ec0e281c307390d662bd8aac81c70d64071434589ea082420c42c9810a0c7405442c78d0a0dd402088be833b085c2be85f8817301c425680b9035d051e06685bb0ada11bc3b440b586de03342dd83450dce1e4c42e886910ce1e9405a876107ae0f645a282c9059a0b1c46e834f0e720674239870d0a7209240a387168bf30f444aa453388360ebc63a89f88a3322c4456851916a9137645f84998486196c4a442d187fe091c32d83390a4214cc24c8781007200f401b82f509ba01a439987bd109211e416845f1800e21f22abc685087d137e203838f0376062412c44198392155a1e7c255079e106426f45ef81da24c41c745eb852219c4076893114e517a63308642873708fc152876f0ee21e6c410839b158d176620c85578a92155c04244f58aae152427a81ae8ba70d641d545cb830a251a2e4c359105d170e28081f907bb0f744bb870e89db08341008549010904f62b5813c804301c40d781b9031a06242e684ed00420b6400544b58b8e15f4077826f005205c40b581bb096a02ec3b9860e85f3061417c40298b8e15f4077802882771704155826502761ea2155c26505b60aaa2e0caa7141e2a3439f88f085b70b6c58b45b388a201dc0d745af8066052a2cfc20d08cd166e33083c48b07348c0c280848aff13bc03c457190b606e22abc4110aad152620b85488aaf07240c283e689eb01c404244df81da0e3a185c4f509bd01be45f86591159008603784eb09c60084185454b88260d5c233844b074d152616b83e48a8f06241f343c1878229ea2a2c5c70ae2083c2a1cabd035d14ee2058466805309bc01481ae8a6723344118a828a43091c5254519915621f2283c40d07920212274c8ad11361b9c4128cd483cf349c0f389de89bf16cc033846d09bd139e21087a510d6108c2ca8cc516320b3426bc70d1655130612380d913ae0ff44b144ad80e206f219fc5cf020e261a17cc1bd05f20fa2168c24313362f2a137c0ef0b8e14f2008c6e30dc22514680865f0c9e094c30886b10a0217e42fd826f0ea2207c606861f070200440a9426f8c9e1acc30880450f3620ac1888bfd067e09bc3c4877905a21f720e9c68b10ba2194415886b0f9609c456c81d3156912ae1ac843e888f155c0f3c1e7088d11fe0c488c688fb144426b404d809a03ac0b844298ac62e8406982430cb601143c787970f2a1fec39288d51a362b2445c8adf19ee2c82101c85d10d21e64101408d884e10a4394808c88f714440d086150611086621085488333066410c40fd833203f203cc19900f106560cc8194837306e444041bd837a22020ddc1bb1101106620c888088d71724440445d8b822202100c201110101c60388880836f06dc440407380e62202075c0eb110103e607c888081ef03dc44041ab835622020dac1b511010836106888084130824440440b8816220220ac41511010386070888081d303a444040ed81da220203bc077110111462e58880831b063444041b1836222020d9c1b3110106160c28880835b06b4440418b831622020c4c1891101112e37585f088931bac22844478dd617ba220c6eb0d5110fe37f88c0887b1c0c46044378d3e230220bc4491181104622588c0881b110446043c9887e23021e1c5eb11810ec635188c0875f10dc46043a7887a23021bac69b11810d8e37d88c086b71be44604359888e23021aac70111810d3e1fb846a868b0fe44ca43098dbe0e9a17ec6c91609071e36c81c685ef1ab452340a587ee029216fc2470cd1046e08d8c7285b7109c579429d880634aa14ac6df05290a6630886f6851b0da44df4283877233e20ffc5af03fd095e32c8a3a8083196c383401180220102129c3ff14cd09062b58b4081970ef4065411784aa045a078c3cf01e105a62bf816884770dec4bc4225926a1994511421f862a1d3210ec3f51162239c2d688ee84270f4453d857501ca28da105c88d1936278a101c86b0f4a0da41fa8045043e23a20ffc0cd03ea06a20aec3b5078e0f341e888a51136057444641f38a7e125c02b84b707a234344a38203194d076e03f834500de095c18541c9882222020c8c3550cc60ea2058c1c90161060e5bb86e28197032c17b415d87fe) (q (ReplayFast.packedGroup 6 0x217441580d9134a08e4125822f115e0da42da8c73115a34343268c9d007e184417e8c7c822b000421e8115023504c60ef83af08ce04a60ef84ec8237077c04f8355111a21f44588c730ce203bc1ce84670b66143428380711485045628e86d2813f040c43e402186ae0834010403f8cca3432009c6110f3a208445c4001813e18c419c865b047e000421e8013080616d4674862b142a27f44a0885d10d2218c3b8884309f6140427b87250f4a1e14411804105de0bd445c8ad70c4e2ba418a80650d921a5c41c8837107e1ef439687790fba1ecc23c82d502f22aec1ec8597007e175415682a7072610ba009c0130da2004c20a8631087a027c19c865b047e0a4400088b10b5a22bc5d98941115a1dc44218725131e010416384f3022a21f42b58a9f023622941d383bf19b60a141d6826318d60a9c1c7803311ae00bc098843e823716b45d98771047e0eec5808b2710721a5c2c2882516610456318843d013e004c00088b10b5a2ecc42182c7115e22b420a86ab05220f3433880ed071e235c08a8129074e046a094c467087e20340f185990375046e20683c9063a04d40b34115891e15ec325804d044e002a089c0570cca0bc40b840db8cca295c53d834b0781027e0098001087a0d5445f809f01b6223443e840319d2310c434886310ce22b43948793103619941f880eb988622b40fa85b5019a15ac4b68bef177214e427988b30b9e11a4247898705ca12f206dc09f06aa22fc009888d088a0fc421e8ce910c61e4c01880130796000428e88af01b622b445486650046015c1d7840707ce06ac29f851110b6078c507843f017e0ec429a40db887a33a4433881b10c61e4c42e87fb0f4a0dbc2da80130002147445788ad0cca008c0d586df0a22229c2dc8831022a10741a7409f86aa22fc009888d000210f422286d1116222bc456866501b621f404f80eb151e190445984850dbe144409f88c50b9e1ff421f88e3075e09fa075c88d0da222c42b588bf115e22b43328445076210dc1b1835b023622a44c28ccd10ba218c3fd8113111a199420a83cb04c2123c6358128813f223445f8445082a1b4445885ad115e22b42b5809f0cca0f2c0758c53087e31ac2e789e3151e190c45982af175e1ffa075c88d117e111420a86d1116216b445788ad0ad6027c33283cb076210dc1ad811b01d61b1436f83a5116602fc24781298416278c2ad864702520abc2cf8084823710541e582c30a8e0d842c1825917d503ae36888b10ad622bc456844511522614666836f10ba218c3cd87fb01d6044e459847b0fe503ae4468665088a123c2ad8a7d0c8d027e33284150796106c1d7850708b60d8c454898518e2314c666836f120e08bc6358ac110ba05cc234879b0372027c299848f1165036e009888d06aa22fc21e84150da222c445788ad088a0f2c1bd80010ce2008c07685ef01d6015c36f820b02ce22a408d8107199a0dbc112846710ba098c20d8d0a8027004c0bf82911136036c229889b02fe004c06d8cad087a16d41fe824700020d5445f84dd0672196c67488b113462174434886303f62e944d780d5018a1e14411849709ee22cc4198b2105ea1744364819f0b2d036e21e85b507fa148432d8630802705fc44d843d00260a4443e845306aa22fc5c482d0802719c40bf8291113610f41ff823d002622a41d7840b06aa119c45f880d1a8e32b407185d3111234242f688bd0955004e44d83ff026e05fc1238001087a0f5406d8355117e0ce432d828d005a35b45b3878313fe32b442e86c90c26185400984fb0fa2102406f85a50ba203d6057859681b70ffc022851d0b5a25a464480f50dce0f8c06480db092e21744348863114a1e943fd87850f26208c204811315a2144423e8c8b039620443e08b90847b0ffc1da820986aa351c45f417f911a226c11e820902fe0dd421e417f87fa091c000843d088a0d9c0bf88b106aa22fc674886910c621943cc88230f960e2405f80d5018a0eac456806f03f613ec56b862106661ac4001c61500050eae02b86651266295c178cbcf128e0f0211ec88d0412226c12383ff047a268418d423d87fe1114000843d0ce208f445880ef073a0d54456806f117e13ec17888a9075e102c233832f128e27f40c285a103750bc61b383ff048e26841c48137005a2e5c5b0885d10c60ccc19d87a5104610b456b862108e21a5c30a883f01be1c6c0bd841f088508f633883ff048e10f42d6823d11520ebc20584670dd20cbc4a38869030a1e143c883e8847b10f42d6844506ce0ffc12380450002322437380bf0192036c42e88630f260d5445f88af181e22b436486130c2a015c33281ab0a621c640b888110f8a24bc2458a268413226c12383d11a920c6a079c00501e6201a0bfc3fd048e000421e851d0982195445688b3096e015c332817e8357015c2ae843d0a3a157c459817f891e296c0f9410387a22232000c17f020610f41aa81ab052208fc329887d117e2aac10483391052208c3c2877510c621146668d01008211d435b88a90d0e13dc1d782c30fb61f5416289710e6a0bc40348001047a2c041da83ab114908266768ce88357184445f864f035621f4674885d10c620ac3c98823181a187c11b820907e106ae44683cb082a21f422286d1116215ac2d683f911520ebc1f381850312251c10581ab08cd0fe636e864f0c22) (ReplayFast.packedGroup 6 0x4ac3928bef1165038e1d383bf075a041c32d80bf0da222c42b584f10ea6205c421814b029a2ee414f85cf0aae1aca02cc43d012a00843188001000601ec1f883bb03ea1aac066856b115e1e8c09e84f1115a22cc3a98817029a23f446181070b9e038c45483af058610fc1928986804318c4355807b012a00040018413087a03ec02c88b1004222941d383bf19b60a1c1428c6b071e096c093820d0a95016636880028043104c28e8059115231a401040598cb616b45d98817168e1e7445788ad0ad60eec07d86ab052204dc209836f0b0a218c3c98823153e0e845748711166e2bfc4fc88f10d8622cc1d285311172123c05f8469045e0e3c230846301f201c403b807300b2143c25e84bb0236021418683b1141618cc5fc411b83820f0c1328835096103ee20980fb114a0efc1f8865b0b5a15ac2c28bb310c620b44118b3d15d23034264822f170a0e9207dc3f104d60eec308865b082614742d68bb30f3a20b43b88aa3135a046c07d88a9004300842ec40fb87760dbc07d8584823709ac1dd86dd069231ac634821b11522df444c40fb84d61b7442e886910c621943cd877510461f2c30c40f986de196c2d6858517662174431879d0f4a208c1d088f115fe0e9436180bf11160f7c0dc40c98796223203dc0950002000c209843d111a1b441e58c7310f622c405f83550b5a15ac45f8bb3102e2d1c06481f517c2038c45483af058621fc42a807b05ba01d40eb84cd0329038e2d6856b1766205c5cc83fb18fe2d6465f815710d211dc3b08b4503fe17943db806a819322bc45685ad017e22341bd8c6b04361b845a583a510c611dc2888515104622cc1268c0d04c1025600085f1000502262378316807700ec43b887901f621ea01dc3cf110d000e001889a801f054c0a6803b021e042439e87448007000c21e800f080202241de8208811310042da86e910d21e641418444802f06b41f4400f8002077c001843d001e0ef400b8b89051a22c4454813102ca11941ab8347022a063c00cc0f90015005e001800f077a0a4409b8001087a2e2414688a902ca077c1e988b1137a172407184190312134c106800b01f216ca007c00103be000c21e800f002e22a41d7812900f5005e1aa88bf03be0fd41b4865f10ba21a443288670f361e943cc87cb1036005c03d81eb040208344298085008e2234222830d06d201140908c5915ee03040678383045e08e45d18501003219343278d6680f7119c639888c802f077c20d83a70a0e241c038820d02e606e405f8120801f00040018631001e005c4548129111a00040b281df18e60f9c20c83e50312063403882dd0016134c27281da802f118c00b4019812a087c1ee4017911a0ed41fa843d0cbe21a43cc8cb906d20e0c11c89cd10ba1c341c280bf10ce206c43287cb0f4a1e6c00081df008a04dc222821d15ee16cc00b8311012a1ce410f85c2802f04dc21e83b5043a000463983f50cbe21a43cc8cb906d20e0c11c89cd10ba1c343e08bcd045e1fec3cd800f0d560114326864f0cb201bc2458017010e0af459b8cca802f143c00b843f0b9e352c45986490ae6123c15a401786b60ec421b8085030e134a007c3b503be106c1d783a70a0e1154454889f00e20fd432f890710d205cc3cc8a450371000e044800f10fa226c00b86310cb6090c21e85b508021ba4431882315d2189c32b89a3018a035461c88431a8e12640008cad0e321eb43df88a90032125c23c84f716c20c4c00140198cb6090c21e85b508021ba443188230cae22b40fd84fb066a000c5b040178002077c3388355117e005c45483af02ca119c0708114802f090c14683f5195a30941d3846706ae2dc2007c87d076a226c044843d078e229400780138b6a100438f8104801f00040ef828d11520594070800f0b420d12007c8a50002077c3388631087a0a3400988a9075e196c35580450522250440d8017115a19ac45784fb00322ba4370885d10d221943cd87990eea1f2c50486b1090e003a00cc8ad09f6196c022881f10461e6c42283190d620cf434281c3027d005e121894110362294146801311520594070865b008a1b845b6885d10d2218c432879b0f321dd441187cb14122b5c5748019002e22c400780df0b66071413180ab12ae002c269816905ba10dc37a8952802f00641888045019214b438886b500f607440e185fe8027090c13587490026200400b8a1a822b077c1ab8853068e06140c781c90371022608a889b10fa046c04f8631111a000404488a9075e120c42c854914f50226000843d080216d43748867103621943e5885d0f4a0da44588135011222b418c84fb06261ac40bf868503de04fe30085cf087d000e60e80c5183a2b5c31080d500050226458844506d231cc20085b50dd2218c41188690ec221743cd804500ae24cc04481eb08be04fc0188c730802303411782b904c623cc181875906fe3362044c057088a31cc2da86e910c6208c434876110ba20ac3cd8a5702de02fc0728107049e1fe401f82630c2218e431a83a304e2121417b841f13fe1e1c0fb808882ff106c28383d9010e05d43c3413f8cca0f0209ac00118e61aac327806f007e036c12780e4823721f406c8401087a16d4000811b11520ebc241888d10b21ba40f58a7b10d20b5c3b083e902e6069a08dc43d000222341aa88bf0802344443188230f26)))) (q (q (ReplayFast.packedGroup 6 0x36c45480df01c6082c0c480bd02660f9a071cc6b071a09e4629827516d2110206fc6650aee123c6a18d4d071e0ac452d40db80021b64666842110ba1e6c43586f10d0a190c54782631166043c5ff40cb80020f2c20a8003043222a4065886b156a106c05085cb07cd032e001864f00021a2c40f884110ba032a034c0010192083c001889b048e0ffc371886910c621943cc878510461f2c06d83390cb60e845748b31131e010400a878305de2d74347808b00d20b543bb873081b7226c123888d088a0c6c1b383d1197629ca065cc0d05da1b8a02cc52505d20a441ff8d4708a6016465640c98006031e35580af88960002056c0010db221943e5886310462174435882b00061a2c308864f181a2b6413886b30d6212bc175407b891e226c123888d0636199403d4095911a027c43e80918ce20e7203dc53f125e07cc02b8a5a8007000c45f40678b7a11b466e86e68007000c38240638d0615e40b580f1023e002a029c3f706de10842ca805316310186435879b12520cfc4c8401d8722166a001c8bf00ce21f4001801d00c20fc42da8001080630dc37188671036218c41187930e4222cc0fa851d0ad603340a08bb90a321b242e78661091e2b1c4c3832b0546041c1a94061800611141f880010db2007420186e310ce206c431879310d21d8442e886b10ca16d4033887d03ea15ac0668141028e07fc12085a3153e34745f885ab0d92019403185050e161f843ef87110e4e08dc165826c803b000c1f8801d0522000c000841500ce21f42c284d110ba218c43388ad0ff61e4c411881b155604e433088b3091e018445283bf12fe31ac1c7864704ba0a1c1ca850b18c10186000801d09a222b42c2886310462aac3c9806710fa21743fd8867103604e445986610ad6000c2d68a9f10d608fc5608477052210541c886d9078a1b64454898506de139a00ec00300021054033887d111a111406486d10db222c42d6856b0b0a088c42e886910c6219c45987a510d61e4c411881b1a3a2a7c00e8ce70cc631ac1c7822f15820b045178469115a2a3c24786850ec62c642c188a8803b105436888b106be011c22286110fe222b4333801d00c2326c0c483e71a4601540c940618cce10541c78bc718e231ac1158342803b000436c88a9130a0dbc2108907012233140aa870f049211dc068803500c20072033c8bf0006019c201807b088a22941f8800109a202b203dc067000601ec1f88403000216d437288631046056c11f862708d230dc2688093115a12dc4598661151e123c35e84b880f7000c1f880030002223403384030b6a1b9442e807b19ce1a0c36c88630f260f3428e8093004622b42b482c108de2ccc063822f04921b341c784e7138101ee1af83cd07e200040498b83116612dc456866700ae2a5c4b78c9b0d0629c2033c00100060f3420a867101da0e3c1178067111a1b44458858509a2217443188ad10462aac330812d11660d64247832880cf00041e6829100620d7c3688d3b088a0284458858505822174456886b0cce015c4b081930045014e3378494800722fc44d800300f61c1404a88bf07fa091c53685b510d2218c3cc882301960f8c43e88a5015e019c3658a1516e21894326898300a6142c23489330985019e04a8a6d10d21e641f188a5015e22c4065887d02ba218c411878510ba16d41fe8247008a23d461f80bf01aa03140338d291165019e43580010bae2d8c648806705422ba459884d680cf21ac17782f50cde019c0cf862f0a2e165a057c00114da21a43cc80cb10fa16d41fe824701b22534056c0930811025645f83fd186e16d4382407b91361114023836700f61134448407b80f6226c001844506ce22fc446870500020f4401088b107fa091c0228a6d0b6a2174434886310ca219c43587991046206c61f80bf01aa031406d88ad0616020c50981830c4a12742508b931a3a131430285d703d607dc459851b0e4615d41868a36810721ac00086130c2a2c8440e87110c3612ba03dc003088a011c44688bf00f60f5c382407b8e0a0f44308889b00020d9c01088b106be0ff4123804514da16d4509885d10d2218c43384e90c9a1e6c41587991046206c499805718220a3c61f86250f76098c04180bf08d226c4079816d028a12140f5810709e618f461383a28043036449e88eb187d000e010889b000622fc38283ff0522091c37188690f321e1403d887d08a62f6c11a88911962094c671877b06d61bb432e87b9098e136c17a82f306620b5203dc3ff00021b8c434879907c6229443188231556217443587fb116222fc0228137078e19c40778059115a260c66f8bcb0d922ba43658471187e037c05580ad00f618dc0b5800b024a294435d848880f715742ba8a5f1165016645880ef0ce20f1c499817100a3014c5b840219136000c45f8021114a1c141ff80010126099c268840910f900861db8d2c800722fc382889b07fe00042228367117e22341af8047048e011444886e3076a113442e886910c619c43d2886b0f32208c61f800311620e744568cd50cc60084454840b1a6a10d44a7805101e61eea010c4210b2a109458c842307b22e7c1668695015e06043af883c800702fc00085ad0582303c04988ad0c2212dc089400180f602540008003082610f431880210b6a07d402c88a5074e0efc1d680e30da20e3c458825b1282) (q (ReplayFast.packedGroup 6 0x239c11d804b0d261a445a585ad0ad60d9c48280010db211cc02982390b0a217448082fb0935014e2b585ad0902232c3a9881710de0dc424f404b80020d9c2d6856b120a184436c8a07047216145d9885d10c61d4c40b886f05f61e4c04786f10e1a23fa00ac88d0002000c003889b008a040c45884450b5a0d9c02580150ad222bc23788bf02b2064433180930dca30e45a88b331166217443187c7102e21bc28a87a50f2634744ec89d503be19c405f885908361bcc37885cf0d0a314c005811f02ce22142ad8033129e121445484a309fa055200ac00118da0052025c003000e226c222804b117e00540ac8b828097184400080030c9e074c2c24015915a015c0018007113611141b385ad18e6000408188bf182205643338a97044e024c37283a90fda002c25b8869056e1e6400a8670806f19c40b880e1005f09e43fc4027921e0e8a011c3d10121008610a834c802b03641c4400380460ba40018001004e005445483390a4a0a4401086ab00de0ffc6a3891f195a114c342888904f5009e01186d1004e2234222802f008e000c0008023004222b4355806f113600dc12383ff05320d9c10a857d13421b8c61f885d10c602fc3d2886b1046044407f8ca50c4e012c234846d08e209bc29e80530b7e171445484d3129e010451b808510b620241f682e3001501061a5827d05c200d6350832c804f11140018023004222b4355806f05d2000c27d8001048e0ffc65e83670dc626845cb86c90c26185442e8863187e0ccc19d886b1046304c313846d08e22aa43ee870d0b4a03d2011c021115a000c355806f000222c445780231136009c1488525047e0ce44ee80150cd6328c40f8827104622a41f7840310d61f344318845041e2c24370898f00822b542d085a709e613fc3428b9d0faa1f740e087c3006a016445283bf185210c4581828708ce31ac042809d035d016636c8aeb0de500d600085cf0bc2183c459848d0aba15e41678a86804f000c01088ad11620004011889b115e1aac037888d088a00bc013829d080616ec1a885610dc6328c02c887d11662174431822f042a018c3d28793104609e429b822d017e0b141c785951381009e4468445005e000c01088ad1162008c44d88af08de1aac037820f082a032c013887d0ada163459e85a110c61b8c4c284df071a31ac13c8275045a160c1ae846705720f8404c81bc804f22bc107888d0046226c0768257045e09446518063130a22cc26f85a10489008e12383ff1945008601384970006000420186e310d2218c432878510461f2c010851d004608fc19c865b002a2ba40208c9305de2cc43138b5d0d1e01945bd4023804214740138403092e00d4011800100061b8c43188230d1618443278c25193e2d8430f82490676135201ac4450042009c20186e3015a008e368888d088a00bc02380210a3a009c20186e310d21e6444d803706ce32ec1d540218002000c01384030dc621943e58863104621a43c2885d092e22c4010823f0672196c00a8b4f15420e84574804105de2d7456b868f05aa1dec3be87110fc601f4265817d15a6140a010c0271162000420186e310ba21ac4468445008e1b6401780230042226c02c866500d221f448488b30aee098424780351152101c3a3841b00f6251c2f38559151e245c41d83e880f702843048552806b03342dd800108061b8c434876110ba1e944318421023a02d4052824908ee00d438e40698cca08542c0805701e20adc0058259057d016600086d900061b8c42e886b0c22309464f8ab505f608dc124833b0a8100861b380208047111444688b10002000c01384030dc6219c40d88630f2621a43948799012602b4459866501d601ec011887c809b233467040498ac6144400089f90f420a54367879d0bba122c30988d10f8213643ee40278002000c013851d00b2009c2228047012a04dc368803791361134696402f876a0f2c696889a804f0004064820f00061aac4588069082a036c1488525002a22a407c804d004e2294614843112d60a14143846718d60d9404e80a3071e14240d781b911ae00bc305804917f5009e00080c9116201a406d82910006005445480f9009a21f432d8339047e149420a820f092e038c45983bb011a1a3c3448037071e009c42e886910c61fec3ba87930f6a0cdc118854e806f043c1dd86d9017e31ac10d803710ba21a443187fb0eea1e4c3da83370a9d01362c0804c81c70e4407c88b100d2000c00080db002a22a432d83390a4a0a4420a80c90aee013443e83bb01c603ca026c415041e03b402681a3071e0974114834281f322c403480030002036c00a88a90cb60ce411f8525082a032424b83b5079a0efc43e88a50db2038c07988b30ac6043c04686850d1e1a243258485147a200c3fe87751042238c5d982310c4e14bc01b408d8006196c19c8041011a212c3ba823081e715dc247812f0c9600240c4883b07d5009e08780010db2000c00a823f0a4a0a4458486e10b42169c0d7802704ba086c046868f0d12138401b408d821e158c0018041011a21043fd8308806f158c19c8b090dc2169c3ee87db0f821cd43bf848b05aa28f43148803007200dc3c28aee811b000436c80030cb60ce40208acf011a212a071c29104c60c8452e839a81b700044588069082a032410780030d56223422280470bd60f2c43e80cb0cca) (ReplayFast.packedGroup 6 0x1564548049114a111443e804f00aa02662d0887d041e000c0ef8705077e22fc32d80990fde207c420894301460274456846f0ada2f62051c65b00021a2c60686b3065e0a4c233841b0eb902660018705117e168443e886b01460274456856d0131028e435882b00022ad4604841b04c6336a04ec3bf041e077c051837d0139028e1df820f03be014c2bb8a4d0172164204cc00100061c1445f83bf0b4e1684148887d041e077c456866b007a02643e38a87090a028c2528ab51166106c43640a3877e077c4bf809d98d606bc0dd8071149a2542024c0210006013c02486d300c3083c0ef8c69004611ac22e84d305ba11fc14d825b08ae0e3a024c87d1152012402ac89b01a634fa024c8a906de0004036887d00c2196c59c809d115a012445980550ea21fbc40f884110ba2ba41d086e11612169c05185290a3e14ac5928715119e203c08489910f3a1e7c39b887102f6178c49440a3800201b41d0865b15d20dbc36d887d009e028c061852f12bd028e36c8aa5160e2a340fe879f10e21d9204ec00106de1b6c59c84210db215b42c685a701321e743e38af713f212fa04cc46f0cb60262030c8a906de0004210806d072221f4027820f0006077c4468c7310f60f2c12a80f718d6119c5ef807b08921f5c15d807f03ca07a402d84b10cca0184459404986de0004210851100920a5418f86ce813323444108589196501862888674809f01840278445114a023c048c001086221f42dd800309060efc0368c290fee098c4598c0700a50186030808f00c2013c048870510fa033400086d90b76000c24188bf0fee1b84459885d10c621ac3c988230a6e22b42bb809d0ce621fc33e843309d6358404c4091809e018443e80cd00021b642dd800300da1fdc37088b310ba21a4431882b10d61d843c98823112e14dc04888ad0aee123c04e887f0132181c2a9409d800220ac44b8391122e256a04cc41b129e1bcc28483228123000c24181eb040e3584429843305ae21fc183817300be0692030c04f00830e442dd80010042000c241888d10fa31cc066804111360f2c3c687051ac222fc3fb86e1014222cc42e886310d61e4c4118ab50a6e037c4564041808221f2027c8a9009e0184047c89b093201b2030c8a907f616ec02780010042000c2f8841302ae1b9c0a388b310ba22b42bb8055114a1c141df88bf04222d34029825b08b61164526838f0a1203f400f87b080ab1e6c00185f100022c74030404f8b76013c44d80d919ad013e1fd85bb0002000c2f8888d04aa104c2228c730dce051c42e88ad0f361e94430859504c60b143eb8117060a013c02a857e811b0a1c34e85e880fb0ed40008297181101ee00082630eba09e2037c07b0002000c1ab846708362c3c379808715c60fec037838b0bbe0ddc0538a1480f70fec2de85a900df00045718003010e0d5c233841b161e2d7c3ed81750efe0b4c1ed405390da085c0ec404d8e1a1c4c3e082b306f10086010800300a60854368804d0b8e077c0778023096a0ed444d828d115101360298215004201b400080030da2226c200804513323094371891b1a8e217443186cb0c2a32b43d2886b009a113c06a80c511522dc43888ae3084a021c391406388020412029c705117e01bc368889b041e000c0ef85c700a60fd4031406f80da0ba4200805280b31a2c40f882310d62114215405380420a442298d46805f0e7c1cc83730b1d00a60b0817705bd008e0b2805280432234036802900b2015c0018001042a0f44011802114e6226c0728401005e35143fc40598006000443e8445008e1b4444d8c590082171c107805900d322a4032c65f0842080a02cc48300b1010620089a1050500a603686ab008201bc000803100521b4444a8445115a226c1b384010dc6217443187a510d6208c03288a9084216545718907161e05dc0bc82df1ada019c31080d5164101960008003042a00c42418859083610cc4a78ab5033a23841094041808e1b442268003113601041f7840107ea171c1078063915201660b2801900a706ec0d781890391006607480188083226c001806d00021b8c42e886910561e640298483088a21f445688d3050602fc2e3820f035e16cc2a281bb00e222cc0c68185129e02144f7804109a5014e44d879b10d61e9400080031152073c22240298006077c33880288097111c2a94015802a2232007c56f09f619641b380450002000c308868b1312074c48e8b611082212c42186e11a02176c41589010e5220842fb8271181a0e040074015800231b400088b1002a21f42228223116615ac36c85ad000631cc45f804b0cc6014c44d841310f609541e58ce7178e1f9c635827d003e07d407e80b700b2161c0b18555014224b202cc6af096607740f4846680a7005443e84451162239c11d805900a622c202cc5ad0ad60d9c48280010db2281c11c861d0b0a2ecc42e886910c61e743a9881710de0bec0868793011e2f3438681f90e462bac441404b800222c400a887d088a088c45980470006012c24b84930b0e016444d8b8b10f50166458846f00a7005443e88e71695012e45f88b1002a21f42b585ad008e1114000800318e622b4333804b1136104c43d825507962f1c3f380bf18e223cc0278117060a1fa433d8585176601e4431886f036a06c40db879301422ec2025c6111162005443e8001088a))) (q (ReplayFast.packedGroup 6 0x196c57083a11a262ba41328a0b005d0096006800710fa15ac01082910b5a000428e844b004a00ac01983b518323194459803f017e31ac020804f010e13c45a5882d102e11bc4378048809f2934630828119b500fe001855103be00341c7825b13ca2a0409583270862293422d80bd00e206bc0c585cd0fd2133c3d5402b800e008400689830ca6013c44d83bf00a631ac015803e80a709dc1be403f809e226c1df80210ca6260c00181df071e00fc12d87e9060202340c58127041a06e2027c021000e21f45c4800c806700342d68c0b001a13c4019403f877e000c2a881df001a001c43e856b00420a442d68001071e096c01f88b30dae175c0df896113d2267a01fc55103be27945408327051610c45268645179201c43ab4033801a0004225803f11360efc001855103be001c43e856b004216b428e882d0ea61dc43e388170c2e22cc01980bf18d62a9c0208049092e00f454385871776053a024c8b30d56003400088ad04ee184436a8d1d04d21a44349849e80832efc0064033877e000c0ef800d071e08bc12d89e5150204ac1318a4d08b602f41548071031600cc0d780a909c6173201fc00d000e21f44478020804b0034000844b0d56001c43e856b004216b400188a50db20eec012865d011200f425484fd0ea61dc44378b110f160b6c57e82aa804b009401bc00d005713c443740258042001c43e800d0002112c35588a5004a00ac32980e7115a088c45983bb052200d4278879c806b000436c800303be218400ec01d115100b63b883bb00021b64006800319f60b6c06e402b80420eec00086d9001a15ac2d6800309e216143ce87530ee2205c43788631a3a1e4c54f802d01a200ac09d84f91a3100b600680010b0a218c3c98021077615ac0018b4b08ee1702015c021001a00042c2886310462ba42b585ad0f262a7c278886f0db2205c68e885d0ee21d4c3ce83bb000603444af813b0e26149c67d87af0c3a34e420240258042001c43e88a50776223c0064007800e008628e80150019001e00680010006001c44d802102b2112a010c003000e226c4cc800d0b5a00040498b5b0dca22cc25b88690f32041445283c7111204944548a29017e0364338816a801b0084458802b001a0ed40008003005a1114446804718e61134209887b04aa02fc01a80410b7622a41fd86e710ba21a43d287610b2a0b1408b830500be13bc01281a900f207ac040807f0892119a01ac02d111a000c015800d008e113412a800110f6104c6398445076a083c20780f718d6028423388a900da01ec5ef87d70576112403f81e503d2016c25986651166184455a8511034221c2016c02b10fa00341da800305220eec63288a508261c1445f865b005a16ec06680910fee1b8445488b310ba21a443183fb0f4a20ac43587610f26208c03e80d715d232740298a4d08b6021c03788d90d8a0524500402d801a00ac43e83bb114a0a44632800300c2026404e402b8006001c0158445005a00d400088a90842226c20080d906ce000c4818d6d10ba241c11c824b0f4a21ac0bb8595043e2c6201ac003000e226c01684010b760364000802b111a31cc2228367042a120c42c806d08361b8c42e886910c621ac3cc879310462ad41c48537045e00fc456402d8006001c44d802b088a0d9c4468001008a085400683b503be2164036841b006a22a41fa8907005a25d442e88630b2607343d2886b0b2a108c55a8b0f006e22b461e8ca30ac208e4409403780ae160401b4035842a22340ef8859008e0594219894f01c208140388571110900ae0018007113608540068cad089e22a41fa899900da35b46128ca3017e22b40288288801b000c00680071136011400082150056120c49c88a500922664027805d00da2db432d815f003e11bc5d980bf115a1e743b880230b0211ac22e860d0b16134c13182dd03c2045402a83e9030a06cc01a82c880ab253c22b81a2809f000c0068007011e0126001800d000e226c0158939114a0d9c2418215111a21644a788ed00e205944dd80e10c1a008a015c003001a001c454802b13321a3444d402b80060034003889b00020194222400d809e000c43e8049088a0154006806111362664069806d003f1b8443488630f32208c5598386801b00040108049114a01541ea844510fa013c107800303be16842d385b7004602fc634889b133201145d088ad003e01b42ae85630a52147c32d88b31796207c414882310d61e64422838708561b2c345802b169a0034080401f809211140018055009e077c10785a1004631a44cc889b0b6e169c1ea887d0e0a22fc32d874108ee148c0158611003d00ae32d80010c42208c422881f008a21ac480836b06da233c344842a803f000c02a804f0042077c10785a1004631a444d887d009211144cc80bf114a1c1445f865b0e8211dc234843101462e8445685b70b4e1b2c5908387015610a408088b300e600ac00f8577091e1d6440582d70b05028e0ef82f910a5015602488a5088a21f402788a900aa027444d80d319ad027643e820f0006077c38283bf117e1b845d988630ffa210c3c9882301460294456809d08d61174305860709a619b405385631166123c2a940a78f26208c05288ad0cb62ba41d0800300022a7c59e871908e61f6c68d8513017e0e3c117825b11722d3436188b30bba042a052c56d16a9) (q (ReplayFast.packedGroup 6 0x25a005c0570002000c639800d0906112c3338c110752064c4b788f300160fa405d89368013229400086d1112a226c1b38001000a003400185b5080229b442e886910ce1e6c3d2886b0f32206c0318283013e21f4446800911521084211859512322c6449483d90cde22cc2e78177005215d42aa80d5020e087c11083a2801300040018c73000e003424188e1089603941d588ad0012003e4598565108d00265178212800b008400780110ca6000436a800907220014368889b077a005432b828d00b1005600780090da2226c1218005077a00443298b3b07ea0052008c00711620044007800d000200241c880050da2226c02283bd048619fc00a865b1282007c3708bb31036030406788630ee2210c437882308562ba4347870d04e6007415481431a39005645480030da2003400a88bf109e1fa200ac00303be10c4417801503be22fc012855100320b641f481b1060d0046007800d000a008436880110ade159c0068003000222b442781e71165004600b800f00060024368889b048600141de8023001a16c42d2839116760fd44548431004e184c310881f105221ac3948775002222b401e82ad05520c3c13183b3020e323c0a881f1162d0046368889b008a000400886ef0d0a000c0ef8431105e1b4400688bf109e2c6c3f484d3003200542d9402784860ef402280010e2a1f6c3ea874f0f86009c317887510de1e644108ae90c42227453f4027877a003400085d70bb617d42fb8011091a22b401e84a70f9e1e643948bdb0231008e00685b10b4a16840078001000a001c00189830cb622c4368889b008a0ef41218011117e008c33688df0c5e22a46b588748047001c32d88b11306003400188bf109e1fa42698cef00ee2dca008c0071162003400085cf0bae277c459400f808e002645280010006001401080090da2226c1dc8027001e22fc03481df02ca00640088201041a0054042894f0fd20b5c0c683e8802315440ef8023004a19e416e830700e206cc4b3400f80021a2c3278611077200340038003001e074c37186e1002221044258843105621ac394882118122ad456c8c0d072e17cc2fb83810299009e002800300420024368889b0772000400b88bf111a01a42a881df11be238400c8027004b008c2d9895709a5005e063800c8013008400482e9114a090c00283bd06f600040af868d11520a4400181df001a075445f845112ae1544015400980420024174401583be08041068853129e021416b8017060d00261218005077a0dec012400590fa005400181df001a000433883c70062113c01080ef08961b442a884670872293421d8071035e06e44ab8197000a0024091401590fa005401080ef0ce2000c0ef800d000217c4452889b06ce00b404a888d115a2164225841b005e22a41fa80330b4206ec2a181730aea22cc1ec87a7123100ce1fa865106ce003400086d50c222864426885d10c61e6c3d2886b10460f645728919173e0bfc05880b31a820e8a017c0ef0ce2077c011894f12ae01c43f48851037100b600680011136000c33881df01de16cc14883b702be26640ea88bf0d1a255c2a888a90057134c3f482dd03c20c143f5807304bd005600a802110fa000c0ef800d000219c41e3803101de1eb4368844b0aa2119c21c8a4d087601c40d781b912ae27140cb8bf717da0b9a013c201041a02144a7893a802b00040018007005600ec44a88a510fa000c003803b1136027c0068015000219c40778095111a112c01388b30aea28bc51b4027800603bc0ef867110b2106c1b3800d000214fc4b0849110de238c0168263004e041c442894f12b100b633186468057000c45285f111360edc12180258d1a22a40008003001a0084012845112ae134c46f844a804b003400181d50043001c458401d8eda1ce401c833d15f1001e0038021001a16b4001887d0ad600740668041005a1aac0128b5b0dca347c4348863102e1d843c9824103fe14e404585050fca1cd423b806a804b000c0168551004a001c43e800d0002007406685ad03ea2064459802105220fbc20083fb113622a41df84311852119c53b8a81105e066412d807501361ae43ac8b4b12e211bc32288ac804b001c43e800d0002007406685ad03ea20644598021114a0eec4e888ad004a1aac01b802b004200342d6864d0ca6123c195402b801a13c4010800d0776274400086d9019a01040fa856b00061d4c3b8881715e207b40a68c1504820b6c0848a3f0a0a0a943e987e0804b00340178584803b0034003887d0ad6008414885ad00021474012809316b61b94459885d10ce20ac435881b003a00b40158033076a319401f80bf18d601040278087009100ce00e802d005600ca016c0af0019007600685ad00020094372885d10d61e6c0108b5b115a024c459800303be001c43e8291114a0eec017801d01ce194c01a401d8d5600342d680010dca21a442e856b10ce206c01083bb038e1b644318793153e1ca4435879b11c600745018aa70a721b3423b8aff005a109c2c7823314150076355800d0b5a000437288690f322a6442e856b10ce206c01083bb038e1b644318793153e208c435882b11c62d6c049829101a200b46208ae90c3a149c0c18d39009a0072017c00d10d22174003887d0ad60004433881b00420eec2d681c70db2218c3c98a9f10ca1f2c411879b117e) (ReplayFast.packedGroup 4 0xe22c400080090da2226c0238005001a29b4431882315910006001800100121b4444d8005001621f43d688a906d20fcc0238243008a0034536885d10d221943d2886b0f321f2c2118ae507120354062800f0cb6246c30a8d1311b5003e00180090da2226c00280470486002c43e87ad11520fcc1b4800d14da21a43cc8389018a0354431882310ba011400388bf001e22b44c1806701061882007c0030da2226c0238243000a1eb445483f306d2003453688690f320e2405f83c7000e24cc0288171011a29ea005c0090da2226c0238243000a00341de8c628013001c45888a50da2226c002800d00262234368889b06ce00243088001112a0014003800d080229b442e886910c6219c3d2886b0f32208c40d8283013e21f400588ad0926194417f800f115210842118595163224a41ec869102ee0b7c033881c801f22b4002800d0b6a00040018c730906003c0008003090600342ba878d0aa6012c109859d0035002e368889b000a00340008a6d10d21e64141887d013e217443587a510ce0d9c2da889500121844200884d111a001c0018497001622a421084230b2a258458c8ab507b22e7c34881770e861d14014872b0f12304c38a80d50336067c021834109f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296096 : (runProg 6 (evenMask 217) (s2296096,get4 s2296096 0) p2296096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h50 h54 h60 h61 h62 h96 h122 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2296096 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u96 Z787 96),(R u62 Z1519 62),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z3977 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,Z954,(R (R Z1761 u97 97) u114 114),(R (R Z2804 u114 114) u126 126)⟩,⟨Z490,Z1121,Z2031,(R u128 (R u96 Z3299 96) 128)⟩,⟨(R Z621 u5 5),Z1305,Z2267,Z3530⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z823 1),Z1566,(R (R (R u50 Z2563 50) u54 54) u58 58)⟩,⟨⟨(R u71 Z365 71),Z4045,(R u71 Z365 71),(R u71 Z365 71)⟩,Z988,Z1832,Z2845⟩,⟨Z525,(R u71 Z1167 71),Z2119,Z3335⟩,⟨Z664,Z1366,Z2329,Z3578⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3826,(R Z164 u3 3),(R Z164 u3 3)⟩,Z878,(R u96 Z1589 96),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z443,(R (R Z4166 u60 60) u124 124),Z443,Z443⟩,Z1021,Z1869,Z2908⟩,⟨Z558,(R Z1204 u32 32),Z2181,Z3390⟩,⟨Z705,Z1422,Z2359,Z3644⟩⟩,⟨⟨⟨Z259,Z3875,Z259,Z259⟩,(R Z915 u114 114),(R u128 (R u96 Z1650 96) 128),Z2679⟩,⟨Z467,Z1064,(R u101 Z1932 101),(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨Z581,Z1227,Z2225,Z3458⟩,⟨(R u71 Z745 71),Z1487,Z2401,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,Z795,(R u96 Z1528 96),(R u128 Z2471 128)⟩,⟨⟨(R u7 Z337 7),Z3994,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z964 u67 67),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2808⟩,⟨Z496,Z1127,Z2055,Z3317⟩,⟨Z631,(R Z1313 u58 58),Z2276,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z843 65),Z1572,Z2594⟩,⟨⟨Z386,(R (R Z4062 u60 60) u124 124),Z386,Z386⟩,Z994,Z1844,(R Z2856 u103 103)⟩,⟨Z532,(R u71 Z1174 71),Z2128,Z3339⟩,⟨Z678,(R Z1388 u89 89),(R u62 Z2339 62),Z3593⟩⟩,⟨⟨⟨Z180,Z3830,Z180,Z180⟩,(R u50 Z883 50),Z1594,(R Z2645 u123 123)⟩,⟨Z450,Z1028,(R u37 Z1885 37),(R u57 Z2926 57)⟩,⟨Z565,Z1212,Z2195,Z3408⟩,⟨(R u7 Z716 7),Z1428,Z2370,Z3654⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3879,(R Z269 u5 5),(R Z269 u5 5)⟩,Z924,Z1712,(R (R Z2694 u114 114) u124 124)⟩,⟨Z473,Z1076,(R u101 Z1938 101),(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64)⟩,⟨Z594,(R u57 Z1242 57),Z2234,Z3483⟩,⟨(R u71 Z751 71),(R Z1497 u125 125),Z2421,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z801 96),Z1534,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 Z342 7),Z4013,(R u7 Z342 7),(R u7 Z342 7)⟩,Z970,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2817⟩,⟨Z505,(R u7 Z1137 7),(R u57 Z2067 57),Z3322⟩,⟨Z641,Z1341,(R u37 Z2287 37),Z3564⟩⟩,⟨⟨⟨Z87,Z3789,Z87,Z87⟩,Z865,(R u96 Z1580 96),Z2614⟩,⟨⟨(R u1 Z398 1),(R (R Z4137 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z999,Z1852,(R (R Z2880 u54 54) u64 64)⟩,⟨(R Z541 u67 67),Z1183,(R Z2138 u58 58),Z3372⟩,⟨Z683,(R Z1392 u123 123),(R u62 Z2343 62),Z3610⟩⟩,⟨⟨⟨Z184,Z3837,Z184,Z184⟩,Z892,Z1605,(R u50 Z2650 50)⟩,⟨Z455,(R Z1044 u5 5),(R u101 Z1901 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z571,(R u96 Z1219 96),Z2214,Z3432⟩,⟨(R u7 Z723 7),(R u96 Z1437 96),Z2383,Z3661⟩⟩,⟨⟨⟨Z287,Z3883,Z287,Z287⟩,Z935,(R u50 Z1728 50),(R (R Z2722 u54 54) u61 61)⟩,⟨Z480,(R Z1099 u54 54),Z1957,(R (R Z3233 u61 61) u64 64)⟩,⟨Z598,(R u57 Z1250 57),Z2250,Z3509⟩,⟨Z765,Z1505,Z2435,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,Z806,Z1543,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z361 71),Z4030,(R u71 Z361 71),(R u71 Z361 71)⟩,Z977,Z1819,Z2833⟩,⟨(R Z519 u3 3),(R u7 Z1149 7),(R u57 Z2080 57),Z3327⟩,⟨Z652,Z1362,(R u101 Z2304 101),Z3570⟩⟩,⟨⟨⟨Z158,Z3821,Z158,Z158⟩,(R u50 Z873 50),(R u96 Z1584 96),Z2618⟩,⟨⟨(R u65 Z418 65),Z4158,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1017,Z1865,(R u128 Z2887 128)⟩,⟨Z547,Z1195,(R Z2143 u58 58),Z3384⟩,⟨Z699,Z1397,Z2347,Z3632⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3866,(R Z188 u67 67),(R Z188 u67 67)⟩,Z904,(R u128 (R u96 Z1641 96) 128),(R u50 Z2659 50)⟩,⟨Z459,Z1054,(R u37 Z1910 37),(R u57 Z3012 57)⟩,⟨Z575,(R u96 Z1223 96),(R Z2221 u123 123),Z3439⟩,⟨(R u71 Z736 71),(R Z1470 u61 61),Z2389,Z3668⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3951,(R Z295 u69 69),(R Z295 u69 69)⟩,Z947,(R Z1734 u33 33),Z2783⟩,⟨Z484,Z1105,Z2026,(R u128 Z3245 128)⟩,⟨Z609,Z1256,Z2256,Z3519⟩,⟨Z776,(R u62 Z1509 62),Z2446,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3724,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u96 Z790 96),(R u62 Z1520 62),(R Z2460 u64 64)⟩,⟨⟨(R u71 Z330 71),Z3981,(R u71 Z330 71),(R u71 Z330 71)⟩,Z956,(R (R Z1763 u97 97) u114 114),(R (R Z2805 u114 114) u126 126)⟩,⟨Z491,Z1123,(R Z2033 u39 39),(R u128 (R u96 Z3300 96) 128)⟩,⟨Z626,(R Z1310 u58 58),(R Z2270 u124 124),Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z827 1),Z1568,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u71 Z366 71),Z4046,(R u71 Z366 71),(R u71 Z366 71)⟩,Z990,Z1840,Z2850⟩,⟨Z526,(R u71 Z1169 71),Z2122,Z3336⟩,⟨Z668,Z1367,Z2330,Z3579⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3827,(R Z165 u3 3),(R Z165 u3 3)⟩,(R u50 Z879 50),Z1590,(R (R Z2642 u113 113) u123 123)⟩,⟨Z444,Z1022,Z1870,(R u57 Z2920 57)⟩,⟨Z561,(R Z1206 u32 32),Z2191,Z3397⟩,⟨(R u7 Z710 7),Z1423,Z2362,Z3645⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,Z917,(R u128 (R u96 Z1651 96) 128),Z2680⟩,⟨Z469,Z1067,(R u101 Z1933 101),(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨Z583,(R u96 Z1228 96),Z2227,Z3467⟩,⟨(R u71 Z746 71),(R Z1494 u89 89),(R Z2404 u39 39),Z3694⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3752,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u96 Z796 96),(R u96 Z1529 96),(R u128 Z2473 128)⟩,⟨⟨(R u7 Z338 7),Z3995,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z966 u67 67),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2811⟩,⟨Z497,Z1128,Z2056,Z3318⟩,⟨Z632,(R Z1314 u58 58),(R u37 Z2278 37),Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z849 65),(R Z1574 u32 32),Z2600⟩,⟨⟨Z387,Z4109,Z387,Z387⟩,Z995,Z1845,Z2859⟩,⟨Z535,(R u71 Z1175 71),Z2130,Z3352⟩,⟨Z679,(R (R Z1389 u89 89) u123 123),Z2340,Z3596⟩⟩,⟨⟨⟨Z181,Z3832,Z181,Z181⟩,(R u50 Z884 50),Z1595,(R (R Z2646 u113 113) u123 123)⟩,⟨Z452,Z1030,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2927 57)⟩,⟨Z568,(R u96 Z1213 96),Z2196,Z3412⟩,⟨(R u7 Z719 7),(R u96 Z1431 96),Z2373,Z3656⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3880,(R Z270 u5 5),(R Z270 u5 5)⟩,Z926,Z1723,(R (R Z2699 u114 114) u124 124)⟩,⟨Z477,Z1077,(R u101 Z1939 101),Z3211⟩,⟨Z595,(R u57 Z1244 57),Z2236,Z3495⟩,⟨Z758,(R (R Z1498 u89 89) u125 125),Z2427,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3757,(R u1 Z40 1),(R u1 Z40 1)⟩,Z802,(R u96 Z1537 96),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u7 Z343 7),(R (R Z4014 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,Z971,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2824⟩,⟨Z509,(R u7 Z1139 7),(R u57 Z2070 57),Z3323⟩,⟨Z644,Z1346,(R u37 Z2291 37),Z3566⟩⟩,⟨⟨⟨Z141,Z3791,Z141,Z141⟩,(R u50 Z868 50),(R u96 Z1581 96),Z2615⟩,⟨⟨(R u1 Z405 1),(R (R Z4144 u60 60) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1000,Z1853,(R (R Z2881 u54 54) u64 64)⟩,⟨(R Z544 u67 67),Z1186,(R Z2140 u58 58),Z3375⟩,⟨Z687,(R (R Z1393 u89 89) u123 123),Z2344,Z3612⟩⟩,⟨⟨⟨Z185,Z3841,Z185,Z185⟩,Z895,(R u128 (R u96 Z1636 96) 128),(R u50 Z2651 50)⟩,⟨Z456,(R Z1046 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R u122 (R Z2998 u114 114) 122) u124 124) u126 126)⟩,⟨Z572,Z1220,(R (R Z2217 u105 105) u123 123),Z3433⟩,⟨(R u7 Z725 7),(R Z1444 u124 124),Z2385,Z3663⟩⟩,⟨⟨⟨Z290,Z3885,Z290,Z290⟩,(R Z943 u3 3),(R u50 Z1729 50),(R u101 Z2736 101)⟩,⟨Z481,(R Z1101 u54 54),Z2011,(R (R Z3234 u61 61) u64 64)⟩,⟨Z599,(R u57 Z1251 57),Z2251,Z3512⟩,⟨Z769,Z1506,Z2436,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,Z811,Z1553,(R u50 Z2544 50)⟩,⟨⟨(R u71 Z362 71),(R (R Z4031 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,Z979,Z1825,Z2837⟩,⟨Z520,(R u71 Z1158 71),(R Z2086 u33 33),Z3328⟩,⟨Z653,Z1363,(R u101 Z2311 101),Z3572⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,Z875,(R u96 Z1585 96),Z2619⟩,⟨⟨(R u65 Z424 65),(R (R Z4159 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1018,Z1866,(R u128 Z2890 128)⟩,⟨Z548,Z1198,(R u122 Z2159 122),Z3385⟩,⟨Z701,Z1402,(R u62 Z2348 62),Z3633⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3868,(R Z189 u67 67),(R Z189 u67 67)⟩,Z907,(R u128 (R u96 Z1642 96) 128),(R u50 Z2660 50)⟩,⟨Z460,Z1056,(R u37 Z1912 37),(R u57 Z3013 57)⟩,⟨Z576,Z1224,(R (R Z2222 u105 105) u123 123),Z3443⟩,⟨(R u71 Z739 71),(R Z1471 u61 61),Z2392,Z3670⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3955,(R u7 Z304 7),(R u7 Z304 7)⟩,Z948,Z1749,Z2795⟩,⟨Z485,Z1107,Z2028,(R u128 Z3246 128)⟩,⟨Z611,Z1288,Z2258,Z3521⟩,⟨(R Z779 u32 32),(R u62 Z1510 62),Z2450,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,Z791,(R Z1521 u32 32),(R Z2461 u64 64)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3982,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z958,Z1765,Z2806⟩,⟨Z492,Z1124,(R Z2034 u39 39),(R u128 (R u96 Z3310 96) 128)⟩,⟨Z628,(R Z1311 u58 58),(R Z2272 u124 124),Z3534⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R u65 Z66 65),(R u65 Z66 65)⟩,Z833,Z1569,(R (R (R u50 Z2566 50) u54 54) u58 58)⟩,⟨⟨(R u71 Z367 71),(R (R Z4047 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,Z992,Z1842,(R Z2853 u103 103)⟩,⟨Z529,(R u71 Z1171 71),Z2124,Z3337⟩,⟨Z674,Z1375,(R u62 Z2332 62),Z3589⟩⟩,⟨⟨⟨Z178,Z3828,Z178,Z178⟩,(R u50 Z880 50),Z1591,(R Z2643 u113 113)⟩,⟨Z446,Z1023,(R u37 Z1875 37),(R u57 Z2921 57)⟩,⟨Z562,Z1209,Z2193,Z3401⟩,⟨(R u7 Z713 7),(R u96 Z1425 96),Z2366,Z3651⟩⟩,⟨⟨⟨Z264,Z3877,Z264,Z264⟩,Z919,(R u128 (R u96 Z1652 96) 128),Z2683⟩,⟨Z470,(R Z1072 u69 69),(R u101 Z1934 101),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨Z586,Z1231,Z2228,Z3469⟩,⟨(R u71 Z748 71),(R (R Z1495 u89 89) u125 125),(R Z2408 u39 39),Z3696⟩⟩⟩,⟨⟨⟨⟨Z35,Z3753,Z35,Z35⟩,(R u96 Z798 96),Z1531,(R u128 Z2475 128)⟩,⟨⟨(R u7 Z339 7),(R (R Z3996 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z968 u67 67),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2813⟩,⟨Z499,Z1129,(R Z2058 u103 103),Z3319⟩,⟨Z635,(R u122 Z1334 122),(R u37 Z2281 37),Z3559⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z859 u89 89) u113 113),(R Z1577 u32 32),Z2606⟩,⟨⟨(R u1 Z389 1),(R (R Z4111 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z996,Z1849,Z2865⟩,⟨Z538,Z1177,Z2132,Z3353⟩,⟨Z680,(R (R Z1390 u89 89) u123 123),(R u62 Z2341 62),Z3599⟩⟩,⟨⟨⟨Z182,Z3833,Z182,Z182⟩,Z885,Z1597,Z2647⟩,⟨Z453,Z1032,(R u101 Z1891 101),(R u57 Z2928 57)⟩,⟨Z569,Z1215,Z2203,Z3424⟩,⟨(R u7 Z720 7),(R u96 Z1432 96),(R Z2376 u126 126),Z3658⟩⟩,⟨⟨⟨Z284,Z3881,Z284,Z284⟩,Z928,(R u50 Z1724 50),Z2700⟩,⟨Z478,Z1087,(R u101 Z1940 101),Z3231⟩,⟨Z596,(R u57 Z1245 57),Z2238,Z3500⟩,⟨Z759,(R (R Z1499 u89 89) u125 125),(R Z2430 u103 103),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z803 96),(R u96 Z1538 96),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 Z344 7),Z4017,(R u7 Z344 7),(R u7 Z344 7)⟩,Z974,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2829 u39 39)⟩,⟨Z512,(R u7 Z1145 7),(R u57 Z2074 57),Z3324⟩,⟨(R Z647 u69 69),Z1348,(R u37 Z2294 37),Z3568⟩⟩,⟨⟨⟨Z152,Z3801,Z152,Z152⟩,Z869,(R u96 Z1582 96),Z2616⟩,⟨⟨Z410,Z4148,Z410,Z410⟩,Z1004,Z1857,(R Z2884 u64 64)⟩,⟨(R Z545 u67 67),Z1189,(R Z2141 u58 58),Z3380⟩,⟨Z689,Z1394,(R u62 Z2345 62),Z3613⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,Z901,(R u96 Z1638 96),Z2653⟩,⟨Z457,(R Z1049 u5 5),(R u37 Z1906 37),(R u57 Z3010 57)⟩,⟨Z573,Z1221,(R (R Z2219 u105 105) u123 123),Z3434⟩,⟨Z728,Z1447,Z2386,Z3665⟩⟩,⟨⟨⟨Z292,Z3886,Z292,Z292⟩,Z944,(R u50 Z1731 50),(R u101 Z2742 101)⟩,⟨Z482,(R Z1102 u54 54),Z2022,(R (R Z3235 u61 61) u64 64)⟩,⟨Z602,(R u57 Z1253 57),Z2253,Z3515⟩,⟨Z771,(R u62 Z1507 62),Z2437,Z3712⟩⟩⟩,⟨⟨⟨⟨Z61,Z3763,Z61,Z61⟩,(R u1 Z814 1),Z1564,(R u50 Z2551 50)⟩,⟨⟨(R u71 Z363 71),Z4033,(R u71 Z363 71),(R u71 Z363 71)⟩,Z980,Z1830,Z2839⟩,⟨Z522,(R u71 Z1163 71),Z2117,Z3332⟩,⟨Z654,Z1364,(R u101 Z2317 101),Z3574⟩⟩,⟨⟨⟨Z161,Z3824,Z161,Z161⟩,Z876,(R u96 Z1586 96),Z2620⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4161,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1019,Z1867,(R u128 Z2893 128)⟩,⟨Z549,Z1201,(R Z2165 u105 105),Z3386⟩,⟨Z702,Z1408,(R u62 Z2349 62),Z3635⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3873,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z913 u114 114),(R u128 (R u96 Z1645 96) 128),(R u50 Z2663 50)⟩,⟨Z461,Z1058,(R u37 Z1914 37),(R u57 Z3014 57)⟩,⟨Z577,(R u96 Z1225 96),Z2223,Z3445⟩,⟨(R u71 Z740 71),(R Z1472 u61 61),Z2394,Z3675⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z3957 u60 60) u124 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z950,Z1753,(R (R Z2800 u114 114) u126 126)⟩,⟨Z488,Z1108,Z2029,(R u128 Z3247 128)⟩,⟨Z612,Z1300,Z2262,Z3524⟩,⟨(R Z782 u32 32),Z1517,(R Z2456 u64 64),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z794 96),(R u96 Z1527 96),(R u128 Z2464 128)⟩,⟨⟨Z334,Z3990,Z334,Z334⟩,Z961,Z1773,Z2807⟩,⟨Z493,Z1126,Z2049,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨Z629,(R Z1312 u58 58),(R Z2275 u124 124),Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z840 65),Z1571,(R (R (R u50 Z2567 50) u54 54) u58 58)⟩,⟨⟨(R u71 Z369 71),Z4049,(R u71 Z369 71),(R u71 Z369 71)⟩,Z993,Z1843,(R Z2855 u103 103)⟩,⟨Z531,(R u71 Z1172 71),Z2126,Z3338⟩,⟨Z675,Z1384,(R u62 Z2335 62),Z3591⟩⟩,⟨⟨⟨Z179,Z3829,Z179,Z179⟩,(R u50 Z882 50),Z1592,(R (R Z2644 u113 113) u123 123)⟩,⟨Z447,Z1025,(R u37 Z1876 37),(R u57 Z2922 57)⟩,⟨Z564,(R u96 Z1210 96),Z2194,Z3403⟩,⟨(R u7 Z714 7),(R u96 Z1426 96),Z2368,Z3653⟩⟩,⟨⟨⟨Z267,Z3878,Z267,Z267⟩,Z922,(R u96 Z1653 96),Z2692⟩,⟨Z472,(R Z1075 u69 69),(R u101 Z1936 101),(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62)⟩,⟨Z593,(R u57 Z1239 57),Z2230,Z3477⟩,⟨(R u71 Z749 71),(R (R Z1496 u89 89) u125 125),Z2415,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z800 96),Z1532,Z2483⟩,⟨⟨(R u7 Z341 7),Z3998,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z969 u67 67),Z1799,Z2815⟩,⟨Z503,(R u7 Z1135 7),(R Z2061 u103 103),Z3321⟩,⟨Z637,(R Z1335 u89 89),(R u37 Z2285 37),Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R u65 Z71 65),(R u65 Z71 65)⟩,Z864,(R Z1578 u32 32),Z2611⟩,⟨⟨(R u1 Z392 1),Z4135,(R u1 Z392 1),(R u1 Z392 1)⟩,Z997,Z1850,Z2869⟩,⟨(R Z540 u67 67),Z1182,Z2135,Z3359⟩,⟨Z682,(R (R Z1391 u89 89) u123 123),Z2342,Z3602⟩⟩,⟨⟨⟨Z183,Z3835,Z183,Z183⟩,Z891,Z1598,(R u50 Z2648 50)⟩,⟨Z454,Z1038,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨Z570,(R u96 Z1217 96),Z2205,Z3427⟩,⟨(R u7 Z722 7),Z1434,Z2382,Z3660⟩⟩,⟨⟨⟨Z285,Z3882,Z285,Z285⟩,Z932,(R u50 Z1726 50),(R u37 Z2716 37)⟩,⟨Z479,(R Z1098 u54 54),(R u101 Z1941 101),(R (R Z3232 u61 61) u64 64)⟩,⟨Z597,(R u57 Z1248 57),Z2241,Z3508⟩,⟨Z762,Z1500,(R Z2432 u103 103),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z804 96),(R u96 Z1540 96),(R u57 Z2499 57)⟩,⟨⟨Z360,Z4029,Z360,Z360⟩,Z975,Z1818,(R Z2832 u39 39)⟩,⟨(R Z515 u3 3),(R u7 Z1148 7),(R u57 Z2076 57),Z3325⟩,⟨(R Z651 u69 69),Z1358,(R Z2299 u61 61),Z3569⟩⟩,⟨⟨⟨Z155,Z3820,Z155,Z155⟩,(R u50 Z871 50),(R u96 Z1583 96),Z2617⟩,⟨⟨(R u65 Z415 65),(R (R Z4150 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1008,Z1858,(R (R Z2885 u54 54) u64 64)⟩,⟨Z546,Z1194,(R Z2142 u58 58),Z3382⟩,⟨Z696,Z1396,(R u62 Z2346 62),Z3620⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,Z902,(R u128 (R u96 Z1639 96) 128),Z2654⟩,⟨Z458,Z1051,(R u37 Z1907 37),(R u57 Z3011 57)⟩,⟨Z574,(R u96 Z1222 96),(R (R Z2220 u105 105) u123 123),Z3437⟩,⟨(R u71 Z733 71),(R Z1469 u61 61),Z2388,Z3666⟩⟩,⟨⟨⟨Z293,Z3940,Z293,Z293⟩,Z945,(R u50 Z1732 50),(R (R Z2748 u113 113) u125 125)⟩,⟨Z483,Z1103,Z2025,(R Z3237 u61 61)⟩,⟨Z605,(R u57 Z1254 57),Z2254,Z3517⟩,⟨Z773,Z1508,Z2439,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3775,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z817 1),Z1565,(R (R (R u50 Z2562 50) u54 54) u58 58)⟩,⟨⟨(R u71 Z364 71),Z4034,(R u71 Z364 71),(R u71 Z364 71)⟩,Z987,Z1831,Z2843⟩,⟨Z523,(R u71 Z1165 71),Z2118,Z3333⟩,⟨Z657,Z1365,(R (R Z2325 u105 105) u125 125),Z3575⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3825,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u50 Z877 50),(R u96 Z1588 96),Z2626⟩,⟨⟨Z440,(R (R Z4162 u60 60) u124 124),Z440,Z440⟩,Z1020,Z1868,(R u128 Z2896 128)⟩,⟨Z552,(R Z1203 u32 32),Z2170,Z3388⟩,⟨Z704,(R u96 Z1421 96),Z2356,Z3641⟩⟩,⟨⟨⟨Z247,Z3874,Z247,Z247⟩,(R Z914 u114 114),(R u128 (R u96 Z1648 96) 128),Z2666⟩,⟨Z462,Z1060,(R Z1931 u54 54),(R u57 Z3015 57)⟩,⟨Z579,(R u96 Z1226 96),Z2224,Z3447⟩,⟨(R u71 Z742 71),(R Z1473 u61 61),Z2398,Z3689⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3959,(R u71 Z320 71),(R u71 Z320 71)⟩,Z952,Z1756,(R (R Z2801 u114 114) u126 126)⟩,⟨Z489,Z1109,Z2030,(R (R Z3263 u123 123) u125 125)⟩,⟨Z615,Z1302,Z2264,Z3525⟩,⟨Z785,(R u62 Z1518 62),(R Z2458 u64 64),Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296096 ok2296096)
