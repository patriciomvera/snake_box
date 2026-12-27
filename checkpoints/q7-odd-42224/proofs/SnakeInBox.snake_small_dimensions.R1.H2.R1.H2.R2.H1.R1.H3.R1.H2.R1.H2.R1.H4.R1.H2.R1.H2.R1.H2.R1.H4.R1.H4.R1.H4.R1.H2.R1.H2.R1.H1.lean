import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s2470875 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 11068262641749675245580) (lf 14564384969) (lf 3260687)) (node (lf 11879587985) (lf 100617327796375) (lf 15504007331) (lf 3318163)) (node (lf 50031738724379) (lf 140200551866527) (lf 15906726061) (lf 1753174)) (node (lf 24741763391493) (lf 15906513101) (lf 2089211) (lf 24741763391493))) (node (node (lf 7231862348606289805445) (lf 11745452199) (lf 14698569883) (lf 3457321)) (node (lf 10537312403) (lf 3825541145) (lf 1612345848116068390) (lf 3285391)) (node (lf 6375596059) (lf 9445602264933327044768) (lf 69826438291503) (lf 117661166649416)) (node (lf 10847144912193109418018) (lf 132505178579145) (lf 1720445434923434046) (lf 10847144912193109418018))) (node (node (lf 110512261243017) (lf 35737416605713) (lf 1826911) (lf 3522875)) (node (lf 118207768879251) (lf 1532077) (lf 7584161833) (lf 3416479)) (node (lf 53330676293663) (lf 127008023060679) (lf 62129722499121) (lf 53330676293663)) (node (lf 89464347826477860678582308) (lf 14832787605) (lf 8657969249) (lf 89464347826477860678582308))) (node (node (lf 1433759) (lf 132503030800529) (lf 1144037465621479582) (lf 3162443)) (node (lf 119307280507029) (lf 34638576148527) (lf 7315742763) (lf 100066027552796)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 2056419) (lf 123708011454617)) (node (lf 8560118009301034123400) (lf 9076798002144061571222) (lf 3252619) (lf 8560118009301034123400)))) (node (node (node (lf 10872832132) (lf 3288719403) (lf 15101272217) (lf 3195157)) (node (lf 1204243) (lf 9076653869361651925142) (lf 15906709669) (lf 3473761)) (node (lf 837756402579759250) (lf 9371810785588751483038) (lf 16175177933) (lf 2080894)) (node (lf 95119098552453) (lf 8707854109071898083468) (lf 17114816747) (lf 95119098552453))) (node (node (lf 40134926082057) (lf 16040452263) (lf 53332555816989) (lf 3522861)) (node (lf 10537312389) (lf 106115288604825) (lf 8781695141208057757862) (lf 3441009)) (node (lf 12819112095) (lf 13758963909) (lf 140203907735787) (lf 139651399532616)) (node (lf 100617059377319) (lf 1008921229187940496) (lf 9445881521099734106302) (lf 100617059377319))) (node (node (lf 15944059559941) (lf 62126769446953) (lf 53332690001951) (lf 3522881)) (node (lf 100615985488019) (lf 1417373) (lf 16175145191) (lf 3441023)) (node (lf 53328528777233) (lf 1646665) (lf 111225898279994892218925104) (lf 53328528777233)) (node (lf 92919941079177) (lf 120960776290500) (lf 17249067249) (lf 92919941079177))) (node (node (lf 5435957261) (lf 12282388643) (lf 106390194929471084095537232) (lf 3244369)) (node (lf 119307280507017) (lf 69823216705567) (lf 15906726059) (lf 100066832859176)) (node (lf 1306066984232058915) (lf 181426532859980) (lf 1859763) (lf 1306066984232058915)) (node (lf 32438613270563) (lf 1777753) (lf 3457285) (lf 32438613270563)))) (node (node (node (lf 4630585349) (lf 3154468903) (lf 6376104027) (lf 3522841)) (node (lf 10403111059) (lf 1515577) (lf 127558517031076) (lf 3424615)) (node (lf 18143888236557) (lf 11806492703664705503264) (lf 15906480301) (lf 109963645616186)) (node (lf 774711505958748292) (lf 62128917192781) (lf 2105595) (lf 774711505958748292))) (node (node (lf 84122371432581) (lf 35737416622125) (lf 1810651) (lf 3408183)) (node (lf 30238650343447) (lf 1414164371814563866) (lf 1908841) (lf 3375481)) (node (lf 14966579355) (lf 13490495621) (lf 140203773485231) (lf 139653010145376)) (node (lf 819750800968704162) (lf 1794259) (lf 9408965512754617893054) (lf 819750800968704162))) (node (node (lf 86321394720901) (lf 97318524526761) (lf 12913288357382577635358) (lf 3162439)) (node (lf 963857191877664914) (lf 35738356244527) (lf 128108608430249) (lf 92369177608216)) (node (lf 53330676293649) (lf 99135754527527676485877828) (lf 9445818464107210014896) (lf 53330676293649)) (node (lf 128104447402121) (lf 120960776175764) (lf 141304358772929) (lf 128104447402121))) (node (node (lf 5436088337) (lf 837769598262853778) (lf 9445746397716005191888) (lf 3473751)) (node (lf 7969714099905612644488) (lf 106115691372703) (lf 62129722712109) (lf 126455112319016)) (node (lf 15235063971) (lf 15705260236) (lf 17114783959) (lf 15235063971)) (node (lf 129204227498147) (lf 5973401673) (lf 3178761) (lf 129204227498147)))) (node (node (node (lf 13221568645) (lf 11879702699) (lf 14832853147) (lf 3359011)) (node (lf 1220629) (lf 3825655833) (lf 61029942616103) (lf 3178857)) (node (lf 8117288054694580748428) (lf 17248559295) (lf 69826572574823) (lf 117660629778496)) (node (lf 56628003282983) (lf 62127843385361) (lf 1941725) (lf 56628003282983))) (node (node (lf 110512261111941) (lf 62126769446959) (lf 15101305037) (lf 3522871)) (node (lf 10256632915856673923090) (lf 12819325107) (lf 7047274569) (lf 3506553)) (node (lf 1318945) (lf 56630687899719) (lf 1144046262788341934) (lf 1318945)) (node (lf 57727112241189) (lf 14698569875) (lf 8658083905) (lf 57727112241189))) (node (node (lf 918828892453707908) (lf 97318390276241) (lf 140202699612375) (lf 3375433)) (node (lf 84628054252196339615170568) (lf 35738356211743) (lf 132506789159081) (lf 117657945423896)) (node (lf 88521223381137) (lf 110514274869385) (lf 2056439) (lf 88521223381137)) (node (lf 6789194545579406164104) (lf 1540279456911376406) (lf 1157564758318907584) (lf 6789194545579406164104))) (node (node (lf 11879456909) (lf 1396149973103861798) (lf 1892579) (lf 3178845)) (node (lf 7969822190145161560200) (lf 105015911309487) (lf 16175177963) (lf 1490998)) (node (lf 12013887651) (lf 6241755205) (lf 16577650871) (lf 12013887651)) (node (lf 1053937981860438178) (lf 53332287234073) (lf 3195149) (lf 1053937981860438178))))) (node (node (node (node (lf 1204357) (lf 11068532859376786292748) (lf 14564384921) (lf 3293455)) (node (lf 14027071633) (lf 105015642742935) (lf 15772442787) (lf 3342687)) (node (lf 87421711769747) (lf 140200551833775) (lf 1974509) (lf 1835104)) (node (lf 95119098552483) (lf 14832738501) (lf 2056427) (lf 95119098552483))) (node (node (lf 1122313) (lf 12819226795) (lf 16846119067) (lf 3522857)) (node (lf 86321931657349) (lf 106115288719529) (lf 13208364209916567142438) (lf 3309935)) (node (lf 86441664369572614550798358) (lf 1613893) (lf 13503584177088541573166) (lf 123158724870216)) (node (lf 96218610196643) (lf 132506252353741) (lf 1720445434923302974) (lf 96218610196643))) (node (node (lf 756688309946753156) (lf 62126769446957) (lf 53332690034775) (lf 3350935)) (node (lf 100615985504407) (lf 1532061) (lf 62129453998121) (lf 3359103)) (node (lf 35736342732825) (lf 14362935495) (lf 111225898279995991999184976) (lf 35736342732825)) (node (lf 89464347826474012186542088) (lf 14161584277) (lf 8657969217) (lf 89464347826474012186542088))) (node (node (lf 11678236816) (lf 132504104607889) (lf 1144037465621446814) (lf 3195211)) (node (lf 88520954929289) (lf 34638576148511) (lf 7449960491) (lf 109961632350236)) (node (lf 8264866511433774596240) (lf 8560262142083443769480) (lf 2056403) (lf 8264866511433774596240)) (node (lf 8560118009301034107016) (lf 9076770979996205891734) (lf 3350935) (lf 8560118009301034107016)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 14564270233) (lf 3227927)) (node (lf 10134659219) (lf 9076626847213796245654) (lf 15906414757) (lf 3490145)) (node (lf 981871590655615122) (lf 1581121) (lf 1941709) (lf 102266795671606)) (node (lf 11611218085) (lf 1712209) (lf 17114816731) (lf 11611218085))) (node (node (lf 9740061028098951421956) (lf 16040583343) (lf 53332555702301) (lf 3440943)) (node (lf 702645114753925252) (lf 105565532897448) (lf 9076843046387410583718) (lf 3457393)) (node (lf 14966595743) (lf 13758963909) (lf 140203907735783) (lf 123159664394326)) (node (lf 127005875314855) (lf 1080978823225868432) (lf 9445881521099733975230) (lf 127005875314855))) (node (node (lf 42332338626565) (lf 62125695639569) (lf 69825498701855) (lf 3547567)) (node (lf 118209782145171) (lf 105565599924380) (lf 15638257865) (lf 3473791)) (node (lf 53330676293661) (lf 57729796874311) (lf 132507192107241) (lf 53330676293661)) (node (lf 128104447402149) (lf 120960776290452) (lf 17249067233) (lf 128104447402149))) (node (node (lf 2214731785) (lf 12282388627) (lf 106390194929471084095537184) (lf 3342673)) (node (lf 101715094446217) (lf 69823216672815) (lf 16040943787) (lf 105564391079976)) (node (lf 11208532131) (lf 1794253) (lf 1728691) (lf 11208532131)) (node (lf 58827831877675) (lf 53332287348809) (lf 3482023) (lf 58827831877675)))) (node (node (node (lf 78582687194285503361908741) (lf 7449468971) (lf 1558297154291458074) (lf 3522845)) (node (lf 12013723795) (lf 35737953558569) (lf 129757540286628) (lf 3457383)) (node (lf 51129237069845) (lf 96718788228421268019740704) (lf 1957999) (lf 117660227125306)) (node (lf 1368103) (lf 53331750395921) (lf 2056429) (lf 1368103))) (node (node (lf 92918464454789) (lf 62125695688749) (lf 14832853149) (lf 3424567)) (node (lf 47832447000599) (lf 172627486793770) (lf 7584161895) (lf 3424633)) (node (lf 12819095703) (lf 1679557) (lf 140203773452463) (lf 139654083887216)) (node (lf 1035923583082487970) (lf 1728659) (lf 2105473) (lf 1035923583082487970))) (node (node (lf 774704907479523460) (lf 106114751783081) (lf 123710025195735) (lf 3211591)) (node (lf 963870386419851410) (lf 35738356244511) (lf 16175145161) (lf 1245208)) (node (lf 88521357631641) (lf 99135754527523827993837576) (lf 8892402629997261095088) (lf 88521357631641)) (node (lf 128104984289445) (lf 1761367) (lf 17248952545) (lf 128104984289445))) (node (node (lf 82209907429036952849055752) (lf 1499191) (lf 8302034753247350751392) (lf 3490135)) (node (lf 7969822190145161576596) (lf 140200686117047) (lf 62129722466349) (lf 131952670539816)) (node (lf 11476983971) (lf 1679437) (lf 17114783927) (lf 11476983971)) (node (lf 129204361715875) (lf 48934106505241) (lf 3227913) (lf 129204361715875)))) (node (node (node (lf 11074183301) (lf 11879702695) (lf 14967070931) (lf 3227943)) (node (lf 1243008891927830546) (lf 35737953443865) (lf 57731273252903) (lf 3441003)) (node (lf 1302559) (lf 141300197744817) (lf 62129856897071) (lf 123158187999296)) (node (lf 56628540153895) (lf 62128917192721) (lf 140754267504860) (lf 56628540153895))) (node (node (lf 92919001391241) (lf 35737416605737) (lf 1810637) (lf 3359035)) (node (lf 10256777044239291965458) (lf 12819325099) (lf 7047274537) (lf 3539321)) (node (lf 35736342749213) (lf 179226167279687) (lf 1974385) (lf 35736342749213)) (node (lf 31339370061863) (lf 14832836819) (lf 70927023743073) (lf 31339370061863))) (node (node (lf 148437157003280) (lf 132503030833321) (lf 140202699612319) (lf 3424585)) (node (lf 84628054252200188107210760) (lf 69823350956087) (lf 1080992019110232232) (lf 139648178307096)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 2023651) (lf 123705863938201)) (node (lf 8560118009301034123428) (lf 12617996333166656798742) (lf 3187075) (lf 8560118009301034123428))) (node (node (lf 10805715081) (lf 1396149973103861782) (lf 1925347) (lf 3195229)) (node (lf 1269787) (lf 105015911309471) (lf 16175177963) (lf 1523770)) (node (lf 8338730055520019054755) (lf 7315497029) (lf 1056857) (lf 8338730055520019054755)) (node (lf 1053944579064430763) (lf 6510288921) (lf 3162383) (lf 1053944579064430763))))) (node (node (node (node (lf 1335429) (lf 11068532857727317475340) (lf 123709622509721) (lf 3326223)) (node (lf 14027202705) (lf 7010591510958326464662) (lf 15906660549) (lf 3375457)) (node (lf 102815008776339) (lf 140200551833759) (lf 16175177933) (lf 1884262)) (node (lf 11342749859) (lf 15906480325) (lf 2056411) (lf 11342749859))) (node (node (lf 40133852274697) (lf 16040452267) (lf 9224371956933029675162) (lf 3195179)) (node (lf 10537345173) (lf 106115288719513) (lf 9076870068535266394310) (lf 3342703)) (node (lf 10805829787) (lf 178125984563269) (lf 13503584176538450182190) (lf 126457259802696)) (node (lf 100616656707747) (lf 132505178546321) (lf 141304358887647) (lf 100616656707747))) (node (node (lf 900803498022609028) (lf 62125695672337) (lf 69825498701915) (lf 3375425)) (node (lf 118208171548823) (lf 1581229) (lf 7047028777) (lf 3383707)) (node (lf 53328528777241) (lf 15436677319) (lf 111225898279995991999184944) (lf 53328528777241)) (node (lf 89464347826477860678582280) (lf 14832836805) (lf 8657838145) (lf 89464347826477860678582280))) (node (node (lf 1187857) (lf 8855234388183685070992) (lf 1144036915530088606) (lf 3244363)) (node (lf 101715631349911) (lf 69823216705591) (lf 1630363545496281130) (lf 117658213859356)) (node (lf 8265006124671624773776) (lf 745549) (lf 2056371) (lf 8265006124671624773776)) (node (lf 1400875) (lf 9076798002144061472918) (lf 3375365) (lf 1400875)))) (node (node (node (lf 872488965) (lf 4228259887) (lf 1008925627905540248) (lf 3277079)) (node (lf 10403094675) (lf 9076653869361651826838) (lf 129757943185604) (lf 3514795)) (node (lf 981886983952629915) (lf 11806492703664705568816) (lf 1941677) (lf 105565330604086)) (node (lf 11342749829) (lf 53331750395977) (lf 16846250171) (lf 11342749829))) (node (node (lf 9740205143287027277828) (lf 1450033) (lf 1567303803656044572) (lf 3309873)) (node (lf 1237015) (lf 105565532897432) (lf 9076870068535266164902) (lf 3482023)) (node (lf 10671579287) (lf 1646789) (lf 140203907735727) (lf 131955757547606)) (node (lf 127005875298467) (lf 1080987069898653840) (lf 9445881521099197104318) (lf 127005875298467))) (node (node (lf 24740957921293) (lf 62126769446929) (lf 69825364451415) (lf 3195205)) (node (lf 118209782210711) (lf 1564735) (lf 15638257833) (lf 3506559)) (node (lf 53328528744465) (lf 44535120453641) (lf 132507192074417) (lf 53328528744465)) (node (lf 97318121824393) (lf 118761350267028) (lf 17249067201) (lf 97318121824393))) (node (node (lf 5435957257) (lf 12550824099) (lf 106390194929471083827036192) (lf 3359063)) (node (lf 119309428007061) (lf 69823216672799) (lf 9224444023324234498218) (lf 109962437656616)) (node (lf 11476967587) (lf 1925325) (lf 1126035161941164210) (lf 11476967587)) (node (lf 10994520702001000833058) (lf 6510288983) (lf 3547567) (lf 10994520702001000833058)))) (node (node (node (lf 10000343173) (lf 7449600047) (lf 14967087323) (lf 3440927)) (node (lf 12013756563) (lf 4362543159) (lf 129757942939812) (lf 3506535)) (node (lf 10478164982626875817996) (lf 11806492703664302850080) (lf 62129856929895) (lf 126456320278586)) (node (lf 30239321546787) (lf 62128917192777) (lf 2105581) (lf 30239321546787))) (node (node (lf 92919001325701) (lf 35737416622121) (lf 1843421) (lf 3473719)) (node (lf 47832446984211) (lf 172627486793754) (lf 62129454243913) (lf 3449251)) (node (lf 14966579351) (lf 1613957) (lf 1080995317913796782) (lf 14966579351)) (node (lf 1035927981531652258) (lf 14698602707) (lf 8658083953) (lf 1035927981531652258))) (node (node (lf 918828891648401540) (lf 132503030849705) (lf 140202833862875) (lf 3227975)) (node (lf 1253401) (lf 69823350956091) (lf 16175145129) (lf 105563317338136)) (node (lf 106113677910169) (lf 99135754527527676485877768) (lf 9445818464107209818288) (lf 106113677910169)) (node (lf 128105521160357) (lf 1540282755513507910) (lf 17248952513) (lf 128105521160357))) (node (node (lf 9731940489) (lf 34638441930791) (lf 9445746397716005191840) (lf 3539287)) (node (lf 7969822186296669536392) (lf 140200686117039) (lf 1639371844329750572) (lf 1409068)) (node (lf 12013854883) (lf 6241787981) (lf 16577781975) (lf 12013854883)) (node (lf 129205167022243) (lf 5973401625) (lf 3260681) (lf 129205167022243)))) (node (node (node (lf 13221666949) (lf 12819243183) (lf 16846151899) (lf 3375401)) (node (lf 86321931657363) (lf 4362543145) (lf 1612349146718330950) (lf 3457387)) (node (lf 2214846491) (lf 12953526449) (lf 69826572574767) (lf 131954281152576)) (node (lf 56628540203047) (lf 12396644407632368042000) (lf 2089087) (lf 56628540203047))) (node (node (lf 110511187435657) (lf 26941055115281) (lf 14832738461) (lf 3391803)) (node (lf 87421443301523) (lf 9224227823600260169882) (lf 57731273269289) (lf 3187075)) (node (lf 53328528793629) (lf 179227241021511) (lf 62129856716849) (lf 53328528793629)) (node (lf 57727649128487) (lf 14564352197) (lf 70927023743041) (lf 57727649128487))) (node (node (lf 1302673) (lf 106114751733905) (lf 140202699579551) (lf 3457353)) (node (lf 84628054252200188107194376) (lf 69823350956079) (lf 1925227) (lf 92369446043676)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 2023635) (lf 106113677861009)) (node (lf 8560081976655523119240) (lf 9076798002144061571270) (lf 3195139) (lf 8560081976655523119240))) (node (node (lf 11879456905) (lf 1396146674501730326) (lf 1859747) (lf 3244383)) (node (lf 32437673631771) (lf 140200551866551) (lf 1941739) (lf 1572928)) (node (lf 1351717) (lf 14027432133) (lf 860217) (lf 1351717)) (node (lf 1417261) (lf 5973286937) (lf 3211535) (lf 1417261))))) (node (node (node (node (lf 1335443) (lf 11068532859376786243596) (lf 15101272265) (lf 3440913)) (node (lf 7674638256168252833928) (lf 9076653869361651925158) (lf 15906709701) (lf 3440993)) (node (lf 120409073868947) (lf 7084410014100092207262) (lf 16175177901) (lf 1966192)) (node (lf 11611185315) (lf 15906611405) (lf 2056379) (lf 11611185315))) (node (node (lf 40134926016521) (lf 12819226791) (lf 1810525) (lf 3375405)) (node (lf 10268876933) (lf 101717107875993) (lf 9076870068535266394278) (lf 3375473)) (node (lf 10805829783) (lf 178125984538628) (lf 132507192090855) (lf 131954818023496)) (node (lf 127004935774371) (lf 1080987069898653896) (lf 9445881521099734106334) (lf 127004935774371))) (node (node (lf 900812294115631236) (lf 35737416572945) (lf 69825498701911) (lf 3440961)) (node (lf 118209782161559) (lf 1581213) (lf 13282160193960348811304) (lf 3408255)) (node (lf 35736342732817) (lf 15436792007) (lf 111225898279995991730552880) (lf 35736342732817)) (node (lf 89464347826477860678565896) (lf 14564237461) (lf 70926084087873) (lf 89464347826477860678565896))) (node (node (lf 2214731789) (lf 12550856883) (lf 1843297) (lf 3178833)) (node (lf 119307817394327) (lf 69823216705583) (lf 16040960235) (lf 1376296)) (node (lf 2886000675) (lf 876621) (lf 1859795) (lf 2886000675)) (node (lf 32438747504683) (lf 9076798001593970114710) (lf 3449251) (lf 32438747504683)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 1794139) (lf 3490073)) (node (lf 12013707411) (lf 9076653868811560468630) (lf 129757943185572) (lf 3359079)) (node (lf 1286173) (lf 11806492703664705568800) (lf 15906480301) (lf 105565599039546)) (node (lf 11611185285) (lf 62127843418185) (lf 16846119099) (lf 11611185285))) (node (node (lf 9740205152083120300036) (lf 26941189365801) (lf 15101305051) (lf 3359031)) (node (lf 30238247673875) (lf 1531963) (lf 9076870067985174806694) (lf 3252619)) (node (lf 12819095707) (lf 13490495621) (lf 140203773485287) (lf 139652339056726)) (node (lf 127005875364007) (lf 1761491) (lf 9445881518900173848766) (lf 127005875364007))) (node (node (lf 9887797121270329483268) (lf 91882494649641645491191824) (lf 69825364418591) (lf 3227973)) (node (lf 819742003801809042) (lf 35738356244535) (lf 132506789404841) (lf 3539327)) (node (lf 53330676293657) (lf 48933703852041) (lf 9445818464107210014928) (lf 53330676293657)) (node (lf 128104984289447) (lf 120960373522580) (lf 141304358904001) (lf 128104984289447))) (node (node (lf 3288604689) (lf 12550824083) (lf 106390194929469984315408416) (lf 3424599)) (node (lf 6789122479188201341064) (lf 106115691372719) (lf 1941613) (lf 117659019165736)) (node (lf 12013838499) (lf 1925339) (lf 17114783975) (lf 12013838499)) (node (lf 10994736881380318601250) (lf 53332287348761) (lf 3383707) (lf 10994736881380318601250)))) (node (node (node (lf 11074084997) (lf 91277957943850287122169894) (lf 14832853203) (lf 3522847)) (node (lf 7748434236364146507923) (lf 3825655849) (lf 1892455) (lf 3539303)) (node (lf 10537312397) (lf 12953575601) (lf 69826572574827) (lf 109964048269376)) (node (lf 30239724216359) (lf 53331750363153) (lf 2105565) (lf 30239724216359))) (node (node (lf 110511187370117) (lf 62125695688745) (lf 15101304989) (lf 3506487)) (node (lf 47832447049751) (lf 172627285327898) (lf 62129454243881) (lf 3473785)) (node (lf 14966841503) (lf 1630279) (lf 1144046262788374702) (lf 14966841503)) (node (lf 1384489) (lf 14430134419) (lf 8658083937) (lf 1384489))) (node (node (lf 918828892453732493) (lf 132504104607919) (lf 140202833862871) (lf 3342663)) (node (lf 84628054252200188107210772) (lf 35738356211759) (lf 15638012073) (lf 109961363914776)) (node (lf 123705863954585) (lf 99135754527527676485861384) (lf 9445818463007429755056) (lf 123705863954585)) (node (lf 128104447385737) (lf 1540282755513507862) (lf 17248821441) (lf 128104447385737))) (node (node (lf 10805715085) (lf 31339772698647) (lf 9445746396616225063072) (lf 3391835)) (node (lf 7969822190145161576584) (lf 140200686117023) (lf 1639371844329504812) (lf 131952938975276)) (node (lf 15235080355) (lf 7315529805) (lf 16577781943) (lf 15235080355)) (node (lf 837765199746654370) (lf 6510288969) (lf 3326217) (lf 837765199746654370)))) (node (node (node (lf 13221798021) (lf 16040468655) (lf 14967070875) (lf 3424553)) (node (lf 10268876947) (lf 4362543129) (lf 1612349146718330918) (lf 3195245)) (node (lf 2080595991) (lf 17248559281) (lf 69826438324327) (lf 139650862661696)) (node (lf 10847144907794660253730) (lf 12396716465226405969936) (lf 1720445434923434078) (lf 10847144907794660253730))) (node (node (lf 110512261177481) (lf 62125695672361) (lf 1810589) (lf 3440955)) (node (lf 100615582834835) (lf 1581243) (lf 7584161865) (lf 3219847)) (node (lf 53328528793625) (lf 179227241136199) (lf 62129722695761) (lf 53328528793625)) (node (lf 57727112241161) (lf 14832787653) (lf 70927023611969) (lf 57727112241161))) (node (node (lf 1433745) (lf 132504104607913) (lf 1008928926708973726) (lf 3490121)) (node (lf 101715094462613) (lf 69823350956063) (lf 7449976939) (lf 1277980)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 2023603) (lf 123705863905425)) (node (lf 8560118005452542083208) (lf 8191327264458147414166) (lf 3227907) (lf 8560118005452542083208))) (node (node (lf 14026940553) (lf 105015642841255) (lf 15772475619) (lf 3277151)) (node (lf 32437539397651) (lf 140200551866543) (lf 15906726061) (lf 1638472)) (node (lf 24741763391523) (lf 14832771277) (lf 1693423835615526968) (lf 24741763391523)) (node (lf 59926672416811) (lf 15101272279) (lf 3244303) (lf 59926672416811))))))
set_option maxRecDepth 524288 in
private def p2470875 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x197a36bc4790c0e185c2a4854709de144c24684a506461b1619b83508d8314642d046bf8bd2195419e46bd888a112c3be41e98052130c0e3416983d205a235ac3910ef91abe27785488d5b08ec18646ab80520fe43f346a18c560f6234fc19502fe070a34ec605067d1a6e02e826483bb077407581da817b027c05f80bd01de0804349c03b00c51a3636d83fd0e511a06340874f0dad1a061f883fd0db119ee1fd83f70dad19de1ef83e10aea0d12339c47b0ad9198e137826d001102f613783b3017a041404b464381f203bc20180d2895b15ac1e744a98952156c2564107820e00222f0c3f70bc113ae2c284ea8bef190c2fb405b8d02016a2fac6a10be9186e357861a8c171abc30546558d5e195232fc6bf0cc5000635f80008cbb1afc34f46518d7e19ea326c6bf0c99182635f86088bf31afc2fc45fb8d7a17ea325c6bd0ca1048e32581228c47192c31146298c9618a232dc6b50cb5104e36084128c7b1b0431e462b8d1a19ca30cc68d0cbd180e356860280271ab400946178d5a1aaa30ac6ad0d25181e356865c82d31b140b444e58d361392301c69d09c9104e33b8412842f18ac10b41698c3205a2091c617024517fe30a812280e7181c039405b8c06016a2fdc5fb00b517a62ff805a802717a400945e58bca004a401c2a71025178625f85e089d70ec4401420184ce0802112c22509d51806300805a8bbb156c24940018bba0002416c03303b120ae0cd81c28c83192c320463b8d8a18ea3cdc0810f3520a623e817a904f032c14442078882081a412c1f102f5208e3b886b0904315e40668288903f15942d5481d818e0f7a40dc5670ac613b240cc5070929113e0bb817582ea15b2226c44f089a1df240bc44108d10f96283818b09290f7e1ef855d07c918063508600902b03041f0481385120a1c06187b490230bbc143472583520a1a20bc417082a0f72177c2f105de018a378c725098a12e437847258dda12ec392479584ba1e522d7c303060a018a043c03b010d16b62d785590b59203e1ca8548901b02b41f0480b815a11041f044eb89d607e2404c18d091d1ace22183d48c9f1abc32740d981660362337c6b30d6a1aa22f9c6af0be5179e23585e70cdd1426284859a8f430a8c3d043b587c60f941da8460900f15741e44805887e0f2a401c431084920061cb83548f330a2c14482270f311ffe11d876c8f2315ac1e645e18b820e542bf87910d6502be05880af0bc11846059827a8bdb17b430847fb84860a7c3fd45fd8bfa016a3fec3fb053e090c3fc46218b021c22076c563079203b41e745eb8bd61882333c39f00b6199c35e85fa8ff7170c3b647f98b8a052c3b6461f8d6a187a3fbc4c9091d1996065828a86d319941b447f582860c3a3f9c4cd091d038e07181d88fe3069414347ef8666124a3f6c19705c209e2307c68d0c1d1fae19884908f9311e426687c88fd30fdc2bf47e789860e541aa47e5818e0a2a3f1c3fd0afd1f8623c85750682132c25547df833609e23eec4cd03b51f6e16d85bd06191f4e21887d28cdb1b1433647d9831a077a3ebc12b0102018a3eac33307911f4e1d883ce8fa311e419684cb09211f3e0c6833509211f3606180628f970ec41e447c9830a123a12ac25500c51f1e27c87c588f61232330c0a70799098e131825700c5176e2ed866106d1107e1a384d1068504c6098841f08c11f0e172827a8f830cb424647bf8a32150a331c66306d10c062b9828885ff0bfc18080628f7b140c38e46c3814a10fc1d783ca8bdf111c2d144e185fa0a22103c5ef0d86168a100c1a905f20a120f7c201040e13840f747bb8ace0f2a3dcc5830b0a0dc23dbc1e102d6078a3dac1a900c51ece0c281de8f6311e424647af8a1a123a1c2c503091d0e0e1c283830b351eb60d581de8f5716042cd45eb8bd61ada3d4c3410aea0f8a3d3c32d09211e960d2826905151e8e0d281d88f4306a43cbc79705de1e7e2af828c8f3b069413482848f3708743ccc12900c51e5e17782848c2717b4309479584a6018a3c9c3b107951e4623785e78bce1a1a3c7c56708fa1e241e647458e8a0c4a3c6c40b01ed1e2e205809f01e9189635f86248f13027c00447878766025a38dc5cb0e351e1626987068eb71d6c18647838ee21a123c0c2e50b451dfe28d85150efb016c1b485fd0d7e198a3bdc567077a1242345c68d0d151de61d783e28eef1dc435347758d8617bc3b9c645061d1d6e2d087518ea21b0a324c6490eb6168a348c6b50d2118e62f686388ee31b14361476f8b0e15b23b6c76906291dae18687698e8a15fa317c6b50d65126632286470bde179c31786c30d6609e42d084990afd1d9e0cd85190afe1d9624f868f0d611d8e0968091019d1d862f7866d07ad1d7e223846a8ebb050c18a475b8bda1b3a3acc3af07c11d5e36486338d6a18ca3aac6c90ea71ad433747518d8a19123a7c3f50e411d361d783dc8caf027c1d983ca805f016c01785fb0d7a17c2302c6570bc7016c2f186048e970ee42b6468f8d8a1a3a3a4c6c50c5d1d1e18787458d661ad432345e18002016c2ee86bf0bf9177e00085e10bbd1d0e2f686488e8310c439fc43b06e11cf60cd849e833b067428d849e8e770e44215846e8e5710a4221846a8e471c8c1f683f70e411c8e39583f10e451ce61f683fb0db11cde1f483ed07ee1c8439ac32d0791) (q (ReplayFast.packedGroup 6 0x23c615282889097064c42548ef8ace1232436c86d091923b63e0832d081621b2475c62111d310c42cd48e7855200ec07747458b861d1240fc573103d21d624188748db316ec36c40bd854e02f201cc18d00711d1614e8744903f0c1440f40cd84b20332467c4d7119d235e2b988d68fef11e43fb487584da21d2195c479065520de2df8836908f16f442346658af21992472c2a10dcd22be28188ae8e371c7c38d46f78a1a1bda470c1730365236e25b82490381223e09380d2910f01ec0234867865a0f32416c0b307de223a408c395096a0d423bbc05d0076034c07b43ad8dfe2384380429b8536219a1bec37d07550e0619c866d07b103462ad848e8073135c198803907021252066c1891059024615086e711c60a4414f86fd019a1bfc06a80d110760ec4218873508020cb43e985850a16135c27784670a7616742ca87770f4e1f3c0c2800904d60ee4048856d08c615dc02e82f102560d1c1d68321050a07341af47778e02111c26b85bb0ab615a423c8705068e12cc28c886b0eee1b2c1c5861506be127c01f81931021034626b832d0f8a1f042ad85610e82034418c859a8fe3135c24647c5865a135c3e240a18152028400440cd853e1bf415086e711c60a4406687dd828a1efe16386de819b0fec06687050aee06ac1a480d506e6133423c87cf0f7e19941a147bf91821f7400443738e0a15dc0d58820819b12fc1ca8349092e23841a287010a3216ec15f82c7058a1bec36f86f5019a1b34365868b0c2a185c236873b093e1efc2a3820b09e2091435e40cd875e15e428c85bb0d82167c4268843059a110422287f111b60f9c00480cd031a0cd408484eb1076124c2b4847b050e0dc40c981a906e6127c0ef868f00ca1a9c3be84f10f7d2086266888683bf0bbc4108062808b01f402281de91c70a6437c48e1896a146444948df8902069c253409181220324231842491bb19b41ea48db876e032c1f348d9872e054423748d3872e11b2272c0ad0f0d10f61cb835682670a2c099828683d714540f584e488671f3c19a88d308f610f4219837091af06a418182869117222c1ec48d583b6005c0f047f184d21fc2469c7cf015205c62b383ce81a3123424a85670ad205c40c68009079e022c144403980720cc41af409181220342468c2dd0a421682467c039119b06340f1438187020eb2465c4270f05232617286c0825b16fc2f740d1825a0342463c0a508160f42462c269035a0a2a461c0f3002a03da03ec1db00fa077a332c26b0cc923060c6879f830a0022142c79f0509224e19c83eb088e224a3f3c5bd0fcd0ee61dc808d08491f7626687d1034e1f740ef825d008922fe214844508d522f61ca8468851b0aa412e825305de018c061828c917702fc3c548b9818e15e445bc4030ef122d6214844508d121e62bb88788f5b0a9c3d648b3854e030c07b412781f2049c07a461b8c3617a2458c20f0416127a457c4c90f6121de1a08876915b14ac2b785a7026e16a2035c06d00d611b2455c13906411e0e2d1878308d5037604c80dc908321042d048a9814a0f42453c24702a20c52221c44908861df240fc1270256207a28ec2dd05be1df228bc51d0a2e1df2452c0150036077a451c395096a1efa450c1930945183e21380990c1d0d5625a833906a9089e1f0828b044e04dc184481f903e0a2244fc2690aee06b4147489d872a11b21f1c0990799033e1f183dd026a022c06743b587be0f8c1da856b026e208244dc3af079111fe23f856c9133029c1e6801901e9225e21883ca912b0cbc33046b587361ad2261c3950986151a449c49d0d2a18ac1ea47bf8b761efa448c33500361252447c14501ad22363b885ee911718ac34a4889830e063c004488788f212aa442c0ad088219da441c56b07952206310885690ff1aec3a187da90fb0fdc3fc487b865a10041e6438589aa0e121d0c40b07990b6616c838982820c3a130c3a1071109561308254901716fc42c4605893e12740cc86048c1f183c34580d7101611aa302c605067521e615282ef050e0a240d787cc90ef15e4063877890eb07d40bd487384d209ac00448718c6e18ac1eb486f865a1244436c56707991dde2cf87770a8521ae223859e90d308a40d8486784921d723bfc5490a8a0e6c1c8877e90cb0b94431c7df0eae1b02170c2e305c217a208ec2d3061e047415a4861846a0b74186485f8aee12040d684a68c5b0b942d0424f8c5a093a42ec13f0162036a180c2f306011fee0a187fa90b711f42494859829e0c3a42bc5030b352156285837090a7140c38346f78a061bda36cc5490db20e6c2fe473182960c3a007c1c1001e0712356c2d50d591a9601481c28a4b1a94292471f8b9a175c398471b8e361c7a428c6a30a491d1626082490e8a15fa3f0c2cd0d811cce2ba84cb0fc11c76399871f0b921c72399c5cd0baa1cca427c7090b9a1bf2421c44b10851b662a4854507221b62426c2e70a3a1682425c513094d212616a85a2908f0b5436048458a32167a421c2e90b450cae19584cb091921063bb8544907f0b543fa483d85ba0b7c2f4483b8a1620e627e8370906f0b542f7483589ce14d2419c08b01a120c625284ab045214da3f0c34108f21f8425282290a6e06c4273816b091d20be2cf87558eaa0f52409c21f0a691f9e16a874f861a1d4436046db872e0e3435e46d98a2e) (ReplayFast.packedGroup 6 0xa7416e85bf0c9203ac05286fb0dbe1de416a875081d7192416e85bf01d6099c38a87e9014a029c04f86df02961c1400487010dfe227c1f6832d115e0b343a287068e2b0a7416e80eb0d761d0c05280a7013e1c1413385bf0dbe00240a5894f113d192614e82dd0b7e03ac0288579018e0294053809f075e21cc00483e10882218438a86df0c921cc238ac2cd05aa227c38a48618ede204624087048ea31d4439842dd8dce0b7407585bf0fd21c1437f832d08f2132c3e986679076123216ec6bb0e860b7414e85bf12ba1ac43b882dd0dbe199c3bcc6fb106e1c02333c0510d850b7614e85bf01d6014411382dd0e0a1fa437f88770e020fb42bf84b10982214c47642dd829616fc35d87430ccd089e16186de81d71c0c07586fc81e30dd4395877c80f708f44b740378af2031c1da807b01ea00dc1a240eb85ba03ac02880f1014e256c3bc8579018e0ebc4398227051103c616e849700a203c44ad87798e021bec37384bb06b10b7637385bf05ba0294053809f01d605dc38083ed12b612ec2bf88110d75199e4b182c185821bd20bbc2670af2031c1d78921001205dc3b742dd8dce03ac133805100f60b741f6870085bb12ec075826712b6014403d85bf0afe1aec35c82c30e861a2c380844710c2257c36f82dd0296199c3fc476186b21bea01bc03710e501ee2bc80c701ea03cc03d879881d703ac37e42dd87d60b72103c4d311d903ae2df829100a203ac3b080df0dce1bec25d80a505aa0d6436f87010e6215e41d78645040e0f823b0c0eb0522125c02886e70df612ec1ac870101e3031c07843598b7e0fb441b8131904615fa078c5790ef20ebc1a283e107960f3420a835908c204ac07840eb85220144373813101d60294053809f0dbe00240a584bb0b7e125c3b083470e02111c1f6857f0d721a2c236838b05ba24c437f878506c51d862c382670af20ebc49a41318dce12ec2df8291026202b40638701088e0fb42bf87610d6104c637384bb04ce16fc148849700a2161c098870107da15fc35d82c310230b043a186df0dea052c4b141318af204c43bc83af0ada0d141f083cb079a105421d832f0012120c1b84259871611ba128c3231021014602887088307060c0ec825104b2018a3aac3ad0e0d05960948165061101463aa870280730cc4028803904aa233a3b4c68b0d711d563b486fc82a700d4051815901de054c03142dd888e0ce43aa844706720f540a584470b7e19d433687430d0a0c3c4af88bf11a60dd416e877d0a3e21aa4bac3390ea91da62058769088e25ce20187008ed316fc3b483e90e0a1bfc25c84030e0225c419c889305861d541ea851f0a421b7c2d1866d02960b7c3428375117e234c3be49718dfe1bec38083390eaa20da0acc03b02b203ba3dac7b5050925ae25d896a91c30884470496f80d6071a4b6c6b10ee204b24b5c23b0ff125a628184d3091d259e286885a92bb257439849658456107a4b1c29d04760c523b4c769035615dc201840b12c30d0c41047698ed21bf2469c14911a51da6381840b0ed1199e498837508da091c333495f85be0e223b4c7690b8a256c1f487090dce1bfc36f84c5029615fc43e86bb04761d0c37a830f0582257616a86fa907b17a441e847f846a0c4a1ddc43108760eec23f83708ed317144ad83e905920b0c38486e70dfe1bec37a84c50ed21ab24adc29d0dcd23162bb88c4917b16ec45e49598c8a1cc2098c26b076e032c098809688ff160c23f494b8902252a44cc0c7080622640044957854a25440d78796914b0a9c0d588a512ad1fa626287e892af21cc1454955854e06ac1424661866a1982146c1ab0519254e19a818f831e124a4a8c15d02aa018a060c0c101e9253e166830e8f5f062c3d7469388061b0a062c0f301f20314349423985ae08e418648a9887e22a24a6c54f010b02142a8494b835a12aa4a4c5af10051ece0d287b280a30634028802082cb017c0b246738ce624e2018c03101f100f601e8062928f056407c49458492130a452c035054e06ac142828b128222943cd80ee918700d446180f50f36006c0ec441f895e107c253494389fa124a4a0c1ab11aa21ca49fc5890ce524f626684790f9e21cc2b6493b892224e61998370926f10ec28587aa926b11f42b644e184ce1382498c249126124ce26284c10e4d24c6260876c925f0b34142492d86460d5a0d8c16b036124ae121814f0b8e0c52494c567077e124a228c46f08221142493c3af09ed249623c85070f8104c609883e0808b13340224923879200741e5404588f223043e7804483c301fc04281e0883b10742b644f788021cd227ac32d07a10dd6235837508d90d9e27a836709ed2486133828a90e3111c438491f8b86090c48ec295059e0c3248dc14b0bc1246619c881080db01b42a3491782a2093418a491585321842489c193015a0a12488c0b304f9243e19c83d4921b111c1eb41a18c360682485c3b3001105ce0b981b0921302fc1454907859e1cc2482c1510bc5240e1ca854292031464384489f8aee06b444f80df050d23fe37e82930df123f614e86fc91f71c1c12486e68fdf061c28787ee91f31c1c36087049003009c40045eb85ca09e20f4c4c10fc617ac0f448f7904617ba47ac335095923ce2e785290b591a8e02d86a289f313e42474815876e205205dc6010c1a02ea3f4c29d0fd1))) (q (q (ReplayFast.packedGroup 6 0xaec11181f684270b9c15982130b411afe1eb83d5016e1afa0c1c1a503051bce44780f48dd70b3c3ef46d584761bca368c6d10dd60a8436a46d1853e0a7436846a382d605bc143403782be254401b44a1867212e425045238d46148a3f8c3b106e114162b285b0811b09bc046435f84d6209a0edc9390a0906260c281da80670c8c0198189004100fe01f835e8fdf0bf4143476b849213043b543838706142c3d847e98966127a3f3c39b08dd152e2a5859a8edf05f40f4475f8e0a0d0438043ef87de1d7a1adc0b307de1dba194c3c906520dc2021c32d06c20d6c03f8043002e005443746f384861bca3b7c8710c2105960b2876e8627110418947af8ac6160c2c287ae8edf1dbc13780088a0b141424647e58b1e15b23e1c58f127105de3b8874902ee1f0a27cc47b09f1139619684d70f4e139443747d7866a029c1e844b58a3212d424e470b88f213243fb848d0e161ece00f80088f5f24e41e44031814e00c21aec7490c2100f601e835c823f1d2408f827a8ddf1bbc37a46e9899a1ba2377c4b109661bba3d6c3f112e91de614e8778886715dc21941eb89e207aa3ccc57312911e2e0c389668dbb0b9436e47798b8624c23bac57712791d861d788988867133445241e9854207a2149c293086516fe2df895e851b15dc14647578b8e25123a8c5c7122d032613580c8824f11e4093474f881622523a5c5c50fd11d1e20088768e8b1324492473382ba239a391c47d0fdd032e2bc80ca89c315cc270470b8aee252a0b9c22102e51bbe38286e988f21eba372c03b03b11b0e26081c4849b15142a383770739051e1268147062918ce2bc87e48a1f143c27f8370833f16f4319416782ce067a226c0290389040e124874e819303240818096871f0e3c22646c191fe1b9a335c03b01f101ce32d8072811b023415e43b78e921dc42f5884b0b41032e1db80cb07c1071e01484c5038d096612c85548bef140c26a855289ef17dc3354037806e1c22272c0a70f1d10ce0cd88da806f00dc38143598ee21b02164c47b128500de01b86fc825b0ec444b4127899a124201bc037024e10cc2df86f9052a0b6c16486df029604b418787010c8a191c1d787490ee218bc1ac86ff112a0cb427b878f0fe210c441d4359875e0b6c2df83f70afe12fc25c87070e0a168c4578479066615d422087b9062615b2164c0370df20a540938433014a1b0c45482c90e021bd416183ed0df61de43678743123e1c1c1968358886700dc20186f90e0210cc0a5812d852a04b2219c6df006e1be414a80a5024e100c205803707d21be438086ff06b21c1c25f82c30ec10d6622382db068616fc29d82c30df61de44b883590dba1b3c36687050962064c320862b10a620841eb82b508661f242af80fb09ca0022096c2db0b7e04b2370c18b01a1049e09387028c670a4c16d886289030fac4874247888e0fac45e4127824e1bf20bbc8850b450596240826d0edd049e3738165024e00dc47f82db0b7e1c041f685ef0d9e1b2431c862f0fbe1fa42bf87050dfe12c4260832d10a61ec20b2c0370df1049e37381770d860f4c01b88ff0df20b6c09386e10b7e1b943f48164824f0b6c2df819b0976049c3ef87e90dbe18d43a486330296185432286c90942091c2d1833b0896195441e41658e0a059437f46e5829616fc3a346e3886224e2370c6c30dbd1b762f587570b45181e137874a883f0b2437a43b5833612ec24f4385833617aa189c55f0ad6203413d402d801e00b20b2c3410aea132c23c873302ca25a20bbc7030dfa16dc205840302ee00dc189814b070a1ba437782db052a04b21c2c0370806102c0bb85b706261be416d88ff02960e140968720870b0b6c0a585b70e8e1fa2096c77502590c4e37086dd0dca1b8c16d896d0fd1091e123814706250d8e0a0890482ef1c0c37e80370dce23fc20582c312e61bfc37d84c506b1059625584a502d621a2093c2db024d04ce16d82d50e15049e35887490fbd03ae358857e806f00dc38440a38c0e1ada01bc0370e0502763c58039814e002201bc6fd013a00e401b4051899a028a01cc05101d600e42df8701088e0fb436f814b024e15ac135826904ce002437d892305aa232a093c1ab0aee0a9c1458133050e02fc093803500760024031848112c9049e153857703560a2c05f896109a2028e46087ac813b01440758037007206ac2bb82a7014a10fc04e87bb0ad6107c09982870456018c01d8946807306ac2bb82a7018e19944aa87a51186002201bc0a3006e15e41a380eb00a200e4078c041065a135c1b040398af200e2051c051006e157404ec0a5100900de0758051006e0274051834700820a9c26b87b306c60d84198800910e602fc07b80830f31028e02882a70082031c07b80a302ca1e6c467878b02ed028e1538041018e03dc14482850ad621cc0d483e10fae233a04ec0eb054e01441a283b500731c0422385bf0e0a1bfc36f872309720ce44ba814b1126237428f85210d0a168c46982df01e100de0758051070a0a9c020809d09ae1ecc004803701460d1c0938038813b02fc04e80f4806f00dc051809d00110e1602880eb054e0d141da87510e8a029421f843307961eec1d9879f07091d4602880eb054e0d141da84d50e8b1d54382471588f613b2324c2490fcd0ed606383b481d71c0c07586fc85bb07940bd40eb8dce) (ReplayFast.packedGroup 6 0x158e0028856845f10b42ed8678815f066c01484bd089a1a7c0c0822f047a02ba2b0c05f0751156627c893a89b30ec42178734891315d41d784d886d3193c1b444238b8e203a20ec937086a1eac238845506e10e8e49b8435070b1eac1b842e786721a82145c5130949085e0b581b2800f000c003819083d30dcc0d586650685079e25f86ec83ab16d414b8864839708fc0f44199852e0e12098c0610d3503b60f3822f03320b9c2908216800b16142c18561127207540e586e70f7210ec3d783e90846122425886210b0e164400286fd11fa16e42bf86b10d761dc43a186fb05aa1ab43b5830f0b420c3420f87070a2608b436f855502960e8a002c5830b0a24e42b187b908760f3c3d783e90b26108c25881cb0c42161c2ac8565058e0b1420e86fb032216dc0b5800501da100c07087010516111c37c8781052e04c20f4c5b503d1164e2c285830ac6006c1b8843b079d072e0e5842309ae1bfa211c5830b0a24e42b086668397160c2c289390ac2072c33340ab821e02aa0e5c5830b0a24e42b081cb03ab164c24941cb89aa13340c68185039607543168823084518b6316882388761ee2316c4b10b06161449c86210b0e15642b18565079e1bec38380090da614642da808b05161be4471862d10461f8a211c5830b0a24e42b18789079d107621a841d08121eba20ec5830b0a24e42b18561086a0f3c1b880050a16124c00d82c50321106e20d841c88431084211856c918f146c119854690571da4235481d880a2072381c2a1118d0f2620a841b079119ae26584790f8113661a084d8810711d404184708b7b19b448744e58b8609240f443db827a0f6a081c5bd020512f625e882a83b70dac0ed40e38552038a1fcc40b09c900961fc802488cf0aa4335408782ba021a194c407065100de02f803687cb13541f2416388ce058a206c4670819176623385d88753119c1d443a788ce0e9a230c46708c1117e233845e88c7119c231447388e61c0a23ac4750e0511c6238870288ef11dc381415f82be1c0a0abc1570e05114e2298702885f10bc381416182c21c0a1ffc3ff0e051016202870288ab1154381445788ae1c0a1d1c3a30e0510e621c8702886f10dc381415b82b61c0a204c4090e0510d621a87028ba7174c38145cb8b961c0a2e8c5d10e05175e2eb8702880f101c38144d189fa1f02195c50b06550bfe26882fe8653158c2c18585065120c60c5863689cf134c46e87c0876f0fc44874361894a20c427387b080870b941db401589a60cb430d8361008621b400a88dd865a102c3c74005800e001405548db866e12aa071c9510352038c3d048cf8aea0d0406748cd84d624223f5c4d70fd519ae0ae866a8437086c0d844e5865a13940788185031a0d1c00483af079b027c1e6486f88fa00223bdc32d10de1dec1e748cb88f215b2463c4c50fc5231628187f68f5310043d443298e820ca245ec32d10e122be27e87c4899f133c2ea825f09f6149c2a848ad807603da454c597064117fe20585fe8a1317542844705902215dc134856c860f02741a288b885ff102c382413b85a604ec187421d8b52169c2a8894d026e0bfc10e85af060d229617783208f5713f43d5431b85520c6c3ca88a181860a123f7c68f0a3212cc19c88a10fdd021e12e8086913f0ebc2ba856c9027069c25444d988020f7201fc4d9074a00fa3f7c381015a16d44978358892f125c40947058fde1c1231bc6370e0920d624b883487070e0c382416582ca1c121dbc3b70e091c2e38587049133237c38246e98dd21c12093c1270e090eee1dd870480a3014438247478e8e1c1244bc8c50e090a361468704912b2504382488f92aa1c12442c9570e091dd63ba8704886710cc3824879892e23823a2c7450e090116022870490ef125c47c482190421c12418c8310e091ec63d887048fef1fdc3824871915e1c12431c8ad0e09218643c870486570cac382485f90be1c1236bc6d70e091bc624b86f08f931f2438247d18fa21c123d4c7a90e0906be0d78704834f069c38241ad835a1c121a0c3410e0914ce29987048a5f14bc38245278a4e1c120d5c1ab0e0915be2b787048aeb15d438244cf899e1c12266c4cd0e09134626887048aef15dc38244cb89961c120d9c497036514d624b8534836b125c0da44af895e1c12254c4a90e09129e2538704895712ac38244a5894a1c12295c52b0e0914e624b853888f311e43824347892e0d1a1a2c49706891326264870489b7125c26d484b84be13542ab482b805220aa41ec3ed1219145e34e86aa88570e5445a8247088e10ac23688d3027a145c2cf47a3830a1e8a413c95101ce1e82078c40b01e1203601a88cc831306940c447f3875e100c1e546e58b921eaa30dc4d30f810f7e3b183de82cf15c42d4411d854e09a40d286e50f3101be16782950e8618e4320891d061e09e4159811d041601bc0de861b02cd1f0e196843f118d1e7e1e4885b05920ec442a463788f21fca04ec04108060a9c2bc80c70f4a027407a44818c6e18ac24045ff89ca135c3e7879e82ef090c2e1857f0cde152206dc2e502ed0096012814d01b50f6e22480fd07b61d4c2ff444d897a11322c6c58d0f851fbe23c87d10e6a1f3c0c2890a85d315cc3f742dd8c8218e413c82b303260b72090c2e9056a04842d148058a2a127215dc14b062905c60b884928447)) (q (ReplayFast.packedGroup 6 0x18c00483b30191010608080fd0ef900ce1538041034a012c2d78105029600ec03284e10df606ac0c982cd02b2035413981b7017a002400580a701de03d403b83e908161bfc19c85c501d2078c0e68647062203ec07e80ff0172183430584a10bea065434a802b0dea1864019835281f7073431f82b4817b0a9c020804b0b5e04140a5810f0076019427086fb060a05640d5827f03260b3406a82730112027c3c388bb01ea03ec08686ff07d210642e281e3017a112405c860d0c0204a40e6c691094104a6323863f0622082415840bd91761bfc19c809f0b3a02f42e48880817b1c1c44e86870cb609443e9404b808209fc0d48039017a01040d581a503520a9c0048129006a029c17d841701dd01060ac83d3054e03540db81cd03a20be418186fb0e1220dc22380410012225c1a3804a8083056415388cd0aee1eb437f8041117507460e68039054e0744004826b119a15cc05ec09f0f0e04bc0318309006e02f20e8c2cd02b20a9c3d288970ae61c242e2844702520bec031803b006e03dc20586ff0f5a17ba094c1590e12111c01c82a70df60c2441b81290f5a1bfc020878c839b0a9c01a80a701de1e6c0c681d882b31c0420182a70e0207340ac8632839b073438080c7054e09fc4618872839f00ec0af80f6839b1c040638307111d072609c889c82b30c1c0d541058dbe02940ac409784d608040828063012e0bec2ae8288820b0414100806283130f0c1de80f881d312e437f40e1854e09a40d281851052062410c825504b6030c14282fb09f207ea01cc039030a00e407480e1017e005c004417185e22282088c46508e503a608880e90012061401c4111831a00e2074c0bf013e0a9c3d0895101dd038601c82a7039200ec177828480a31354383403980a200e415380e104060c840d282ef05061ccc071c0a70f11038602881d7054e1e5412e83170186200c142855b039e073445980ef078e1242028c11101c500e60eb80e102e206a44a8805101d200e42e6872e80a30a9c06388ad03bd00e607480e102e206a40e88951034a075c0288039054e0c042ed80f680a303a402881710326075c15381e3015a0c0438441e386720fc444584a081d305c40d480e901c2078a074c1710352254415380e101ee010412383d301d20142123c0e102e206a44a881d7054e091c07b803b03be1c02123c0e102e206a40f1c1d1034a00e605f803883a3254415384670f9a03ca0b8c1d700a20a9c18d863303b2010401d87990e1203a62ea87550bad038618c831f03ae0a9c07081e30076200c2ca80d081c3075c1538319104e16540708289050a17740e883c701dd03862ca82a706320c7c41380bf01d203843d188a902e1084620a845e82e305c400441d7854e15a40eb821103b2038c140827f064203bc00e85950925007600e887284231e540aa81d7054e030c07780a710e5075e1358269006a0022028c2a703560a3402881d9006a00ec439886080a30a3415380510076075c44a886084070a9c0ec80e3007622920f7c3ff075e15c41ee41ed89ae1dea0b8c18d066a05c20dfc37b06ee0d42078c15f02ae018a04ec041013a03c41a38050837b07f416541b9881201c41d58470832b090411885e88227102421a86568223094c4a8409b88f213343e78813001101c6205873480df06343f5400180020b94033c2db00271bec15f86fc8003111c2db83d300020a5c14c8013068e17bc025c7ad00931b4c37380f10dfd004e0008295052e0a6400940238082102c07c40138522111c1f685b70afa17bc36686cb0c3218ac345861707ae0f5405683370da61b9c37e8479099a03c43e786ff002600241d9809f0dfe133423c873300461c1c42984cf03b6175412f83a90aad008e223889d048e0e5409c842701de0f3c011892c802713343e4881309de214c28989028003111c1f685b700261a14358857f0bde1b3c36686390c5609e41ea80010936012c033814911a611b419e839b0c960122025c5b700261ac41f685ef0d9e18e413c857f088e1b3431583d5093601bc025842900cd012e03783650b6e004c35883ed0bde1b3c31c82790afe111c366862b07aa126c32086c70d0a189c3c1846908260d2c35f833d0422082c32a8669073e14fc02582b30dbe1bec0888203058101be2db83ed00261ac42f786cf0c7209e40c9857f0962111c366862b07aa126c19b84a90a260004365868500de11a41a586bf067a0844329864b0d32131c29f83910c06197a037c5b706b6004c35883ed0bde1b3c31c82790afe000422386cd0c560f5424d8645084e16dc02586df0da61b9c17f86ff097e1cc438386fd00d317542b140678dbe012e16382c30df601bc37e40498d32131a009c5b7111900060ca81970336064c2db829706b6111c1f684b1098213140de81b9037e17bc36786cd0d961dc432086290c561a2c1eb80b50d7e0f5419b833d0952194c289864d0c120004025832500e20124214809b0026019c034846c80931944312865d0092197a038c78300e211a2024c42d0092179408982b503de07b41b3860280970e4c1ba804b08d205241bc809b0bc9176e02087288b27135c3d341df8af20bbc39281de882f00dc03142d7886a166a11ac2d9114e17a411a82d70619014621980bf00a10e2621c859a85a70b4c1c443dd88ae0f721a0c5750682105a2c8c82b0afd) (ReplayFast.packedGroup 6 0xa5c2bf873d0b6617142e085b70d2e1a5431c862b0fbe0b34037c0050e121c1c03788530dfa11ec29488f30c36059c22086ff076e1c02029c19b09760a5c369819f01720fec10c82610afe1cf42d985c50b8216dc34b86950c7218643ef827d00a61c2438386ff00de214c0c440538162066c22684bd041a05f405780290dee033c21e8323092611ec0298708833f066c25d829704b2127a067c05b049d02e6369828307fa033c21a819f0d020a5407d872f0b9602e41c2419f886a249c1a281ef0d1a067c0ea8717057e1c42141c0cf0da6086421a8283051203ec49382950e5e172c1d14295833e075438c82bf0e250a2625d8297068a1c840f787290b6a1d9a141c19b052e1134138c23f0492034637a82c50df9033e3698297036e09cc10c8271069212f41a2817d086a001408b872d09b60ebc1ff80fd019e034441d845307be13aa10cc4bb04321872138c435000a045c39689270e4d09860cd84bb0ec9096634b86391221087634783b4831708fc37a418988f6186a0a9c2450239028635d86b90e861a2c18a822d014104de3a5866f0ead045e2e9885680970ebc1d9890b0686230402540a1884e165c12c408d8a0e1bd2029c59d00a501be2ce885300a724dc4758370807f0a540c484b10e1200fc38384c1097e12cc37386ff08f219ac195821d00de134441d815301f6000437c403f800a140c01f85d305ad00fe28180050e1216e4258828d061600fc37f84b9098a11e446286e710120614004890b0eea1be400082db0e0215d4141889f04de1bec0218772807f140c00284b10cd60cb430d84bb0f8e23bc24a847d0dce062c0c68009007e0dc421887d3124e02841dc84630596018409b81f9011900fe19685030cd610ec1308927079e045c1a3803f00a506262ce8189096612ec25c870710a61b9c37f85c911d61f141448370831312c40c48479098212fc37386ff00de19ac19687d110761f4c0c283b10012023c1384295851a15fc2d985c50b8610d42b18706851b0a7c369829512b60a2e01086f8851310ec37241898b021c1c42985c903110a0e0a7814b0da60a0634986de84ff135437042718ade1604465425b8a3216ec34787710b3e12dc28c83950736111c225860484ab023c13842538ac61b8c438425187621cd20c3c1870de9091e43384f507620e1c1b841e183161bd203fc3a903c2017c03f87b7036908e62e086b50a85087619687010ebe15d410e422587f60fd41fe87010dfe10d449341e98af215d437c82db06b106ae40c86f4831f063c37a404583d206ac022421d88f20d82041c581126e10d420e82010756115404142198d1e1cf2104c0b305cd080e19c88051162110c487420190760b5a0fdc43b0a1103a611c80e90c89078e11281f70442129a0efc2c50de9060e1d7818283af0da419341d18f720b5a0e7c3ff0e9906a60d4846e839b11142cf41a9882211b20cec5c5052a0b620cac3390d650626431856f0a561544131821c83070ffc06d4085810a0ea207ac0f3110e03d20a9c0050aee21cc3f888ca82a30614025413f91c61b4a094c2cd1151049637c80010e01048e47286d2821b0f3c08683d0823f15e403b411d87321522086c3af0819032609f82ed0191041614c81450bc1034e1d983af01a503fe3a4827c81fb0ebc1ff83ca81f7101c26c40e98d1e0672070c1510fcd00b601686c2819b147c3be40c98162047c2258122817b109c40b40b98b9624da04ec47d04da15b204bc7630ced02062778487090a0a2c2a1407d898a0a843524079800a232a03bc2691269015e1ff889a809711f42c9404991ee15fa01bc4310f9500d6210842480670d0c2574023853a170c3b5402180460a9c0198035031a102405386610fae03e401083b1125210e421b815f06e213fc02b4033806e02fc06180330e0e01440254033806e02b4019815907a602741a186ff06e60fc419c888b096900de01985b9004605641e982a701aa06dc2198347006e012419c84b502261a4400486c90fc21e7201bc03700460a9c383805101c200241358409013e0ecc3c380f30796025c0ad8157085e043201bc023054e00da019c023054e1c2401981a5001209ac05f8799006f10240e7403380460a9c3848573119a002413487a5030a11f446b879905d220a401d815f006607ec2748409127e01e4249402382b20f4c1538023015a02fc061809d06861bfc1b981e3032601dc26a87550e1215cc01b800904d2061423e88d70f320ba408e8829007600cc04081fb09d224fc0c4849280f30f0c07c403782b20f4c1538035014e0cd40c6802103b201e40318799043e00dc256407782b20f4c1a18373054e012c3aa870900ee002401a87d880ef0a9c134818500fa1e62025c2a704aa03844068008806f08442b985af0a0a1e62019c0c3017e0a9c01d80cd03060022011c2a700661e7414281a900960564019888f054e1e7403b800904d6027c3c382890ae61c2422380370f6a025c09286fb004620dc3d686fe806f00ec01b80ee80ef052c0ac8033111e0a9c14281a9032600d405380ef01ea0fa420586ff097217140e68687017215cc14485690aca02f43da807700430cd40c68020817b15cc153812b103e16c419a818d0b9220d424940b982b21cac44782a70e1200dc22388930f6a0dd446985210a3e046c3be404b854e1b7c08281530142)))) (q (q (q (ReplayFast.packedGroup 6 0x29c3fd86d2819b12e420785b9020e13ac113844107261c1c037887d07ee16fc0a5837504620904066859e872716e4422421d844a1fec11341a582a21bfc112803f030a069443a847d0922123c49c858d0762047c3808339043a214a17dc3af07fe0c0410d82fb0ced0e4605287f2870f10bc3c942fd85fa0d4206cc3f301b10e161d782050912233c09a837b825a0d821bcc51308820d621b9c13506c10db6289834e86d311041ab41bd8b7610aa087c10f0379058e087816280b3043c02c410b821e042a084c10f0211046608c86de815302a436f4367887e1b7a1b2c59d0bb10d862ce846086bf167429c435b8b3a14da1acc5a70e110d5e2d5870886a316a4384434f8b5a1c221a6c52f0e110d2e22d8708867b14c438442f785ee1c2217ac2f50e110cee22c8708866f117438443318a661c22179c2f30e110ca62968708864f14a438443258a561c2218fc5a50e110bf617e87088637173c38443118b921c22184c5cd0e110c1e2b78708860b162c38443038b121c22180c5710e110bfe2b9870885f710043ac40a1814201ba11ec23d00dd0be62da83588223044423b420f87e21fba05fc003017d01ae107806a808b0564022429d853a1daa153c5b90eb508060028200844712fc11140f1854e03c2070c5c701c1071e15081c685df16e441f42e9851a1bf2173c58f0c0d0b8e2dc884885c311ec26842cb8b060b2a0fcc08d03f105c6152817085b315e41af4299853e0a6438640ff816603fa165c4fd0e29093e067824e82b305641b983d3068502fe04f80be858f242c1e642c588aa1c22161c5cb0e11076e1b681da856b132423d8527094d0a2607d8407065a134c3e3837103b6159c144421b88ae1c22088c5cb02210216042854e83fb0ec4204842f079506c610d81fd036105ce0b984ec81f3099c3f2403180de1c1a00cc01902ba21842b586608033029c152803101f2218400c8790812f114c04b84248563114c1dc429581b61ac2144c4390fa9063e198818e85070a7c1fd814f061e191c317803e822f114c08b427f85ca245213ec32905ad09c611688aa84cb15942cd4261848a1df205fc0bf01e909661d7887a84a3179c1ea415b82b61b7a036c03b00da1dda052c0a50dbd093e19685ff013e0ecc1d0404b86e6133423c87750f9e012a078c0f101f203cc01d87cc83ab0fac48c40d3883e1b7a023c04700ba034a040c3230d6e185c35c86190d8a02020bcc17903a909362eb82d6847b171414f83fb029e028211ac77111a21af2111c39507ee0d5a10ec6b10d1e12d210cc08d0fed08362e28858840b0ebc3d4405b80b621420fec5610aa506ae04681ab091a21b400d878e833f120c0cf84ec8313062437a41f984fe1bd20f1c1fd03c507de28786f483e7254c37a413183fa04c2003c1fd000d07c641886f483df1d1437a41d583fa088a07bc0f70de907161f286f483871ba437a41c18f161bd20d1c7230de901660fe8058833f07c437a41998a021bd20c8c1fd032101560fe8054831707f4132418183fa07e20bdc1fd03ed05a628886f482cf143437a4117880a11d207bc4831049031617083db0bd102d624181a303e605ea057c2a900c20554062408388060ebc32b89230011003e28c802c801b003421a800f052e06dc37e86eb000a045c3a488fb0c8a2472006c083001e0a5c25d800d0afe0fdc37e86ff0dd60b3c3e1874912b21b7a041c4bb052e003403d857e801f0a5c25d800d0afe003c03dc2250da5003e1f4802d001e058401685d7000a10d42cd820108ea214c22a8900801f0fa428983f707da1bfc3808005124e0cb406783af087610c42cc88670cc20dc4249809f09da05b4004400d801a0b1435882970e921bac37e400d8d620a5c3a486eb0dea1bf405785810976066c3588083052e1d243ef82e3059a09f42f587ed0d721a2c35d86230c5200b428985cd0b5a059c220870107da02d400781c1038605a403d806b05c2138c26f85df001a0812007c2e3030205fc2ef800f047a0b82057c2970d621d240cd85eb0e11020e14b86b10e92066c2f580830e1101ae11f806a81070a5c35887490fbe0b3401685130dd6066c2f5871b0b5a115437e85d1074501ae11e852280a70afc37d402d805a16cc05785b50c4214ec0358053086a0b5c384883b04a2020a029c06b0812014a036c0f7011603e2016c0af033612ec14b8219005a09c40e2402d843202bc035805301aa066c25d82970332062c35886b70d1e185c251806d0a8e0d3401684f70499062e10c806b00a603540cd84bb052e15fc39e868f0d4e01b42a2854706ee0d3c0c54199815e092437e80af047e077a0c5c39d09ee00b2036c24b00d9062619680fb0a1e124a067c5670e9e2372057c70700d601be2e984350ac501ae057857b043a062416680cf00d602bc1f683f707d2014c0cd84bb052e1874353873d0d2a18ac03787010e0e1bfc1d7866101620cb443388dd0926027c0be888903160702037c53b033e1bec0cc871d00dd067e29d82bf0e2e1c643de83af0cc2139a0c4c0cf052e1f7a035c297019e1f7c0cd84bb052e0b3c03584a30d2e1d0c37d818904760b020c4c5c505860aec36f40cf897618d430a873c80d702bc1fb83ed06760a5c32a85c5076a1a5c3a18234801f003c0e285df00d617a205cc45108d902c6277850d03161512057c2610976) (ReplayFast.packedGroup 6 0x4ee05688b6826b1f4c1b84129872a22741bc854281c311a4070844282371884383808d062200f42cd80d30876009e01383708067159c1d78032822b0c1421783b1070e0ee4084842480db0aa40364103860e0c0c1a6835082030c1c129818a80e7188416182d702d206641608371058a13ac21a8409022601ca073c34d09d902862c3828280e711d40ab810880e30ebc201829480d7039c4424049885e058408b403d8b0a23a2017c2c50441005601e801500f60fc401786fe807b00f403787070b6a14642d086c90c5e1b2c30a84b3007e001437e849d049a0ce441d80fb0dfd00f600a83ed0b6e111c2f787ad0d9a1b2437f868b0c5e00bc01f86d30dfa01c4213846b028a0d9a00ac4bb00d6005436982a100e616dc024401581aa01ac25d81b707a60d1c03980010b6e111c37c85ef0f5a1b3436586c90dfe18ac30a86170c5e15fc14888fd07ae0054205832d015a1c1c28c87e9032606ec0b887970a8e0e2c01e4073800a12ec03787070a3216d42d086cb0d92185c31780b10afe093447e406b87d201ec1f683f10dfe0a24383806b0dfa23f4081406b85121c1c2da8519097601ac11f884109de175c13e406b865a033c07d8189030e07dc0f9804d858e0022017c3f90dcd00b64498700804f009c2db802e804f028427d85830baa0c9c013802d06a2156c30d402d84a60c5c1d28554804f028406685830baa0c9c07686f9033600b415f86fb036e07a425d81df0a76137437f83f70596079401382cd04f218c431e82b2804f0d441a7830108820844380848102360ce43f6806b0a46009c1cb88010292013403940ed85e603b2017c4fb08f6186c05085d5057e1bec06681df0b06137400686f9005e0bcc19380ed85fe0d42017c0cd001a1be41a286ff0baa109c0768139028a1b4c15288b90e02111c01787ad0252168a076c00d0df21bfc1fb834501da1c0c36988b90e020ce4223825081db1ae4317868b08de11ac07686da814313ec21384dd0dfa23f42e2814b08f6186c37f83f70e961aec35c87430d162364237846b071a028418888bf0db6147423f40a1884e1ae4345846b0d6213ec26e8085014208d419340dd877e0cd44398672815317040a28590809f17f427984f10cbd005628186d30dfe102c00a402f8a06158c25d81b704c6095c18e8317005e21e410b81b308fa216c247854d08620b2c49c402f82e20a1409a82210da616dc1f682a1028a06042bf400b8152002c2b2802f02ce166a017c00b047a1c1c2e181b50df6089401f86b90d161aec3a1828d0aca157c213843506ce053c3fa82ef08d60b341b4400b841a08f438385c3015206d437d8225007e1adc30b86b90d161aec3098743051a09940a187f505de0a6c0a3813b04460b4416183150dce17f437c873b0dde17e413580090016013c0178427087610c4237811506e2150429e810109ba08e2017c20d036a0a3411e87070b861bec112803f0d761d0c13287f504461be4135800900160b440a3813b0bc61a0c17782c30536050c35c868b0bda15ac06a892305fa0d24197802f01ba12b217ec6ff081a0e541e980b884cb02a4069420d836a09a437c8223041908f605481b50df6089401f86bb0e860a3411e831105de034a11ec0a9011a06d437d8225007e1aec3a1828d04ca034c11e843b08620bbc17dc32706e102a60da8225007e1aec3a1828d061602a4383806f029e171418782230df209ac1348009021e0bea054c1b50df6089401f86bb0e860a342e1891f048624ac37c82ad086a09ac1348009015223d20dac663058206d438385c304860ab417dc0a906ce23d2156c225007e1aec3a1828d0eb906d6160830b01aa099c15686f90cc609b4112803f0d721a2c35d8743051a15942af806f029e171410682cd05b60c44113835706a2258c15d844106520c94373822d08d606d4213854b11a9083614f8225007e1ac435d87490ee21d0c3088701041a09ec05682fb07fe16e418985a284470b3c37d40a38052170411180a30e0505ce183834d060605cc257418b85fa0d44190833103150bf6192831b06a10bd6146836707221b4c40582d5044e1bea14bc731061a01bc121870684370b6c2dc8498820f0d0408341cf84360c040e7428385fe0bf2129c2f705ea018a110c2ff05e60d5a102c09f0fa507a637382970df106962008384819b22f406641818ed20fba0bac81102e9041e1028373091103362ea8084811706bc0bd408580de0014129850309920e0c293808480e316dc0348707096602442bf401f8dfe01c423c8587019a1c1c03788c510e2007c1d886630116227c09240cd80e211e42c3828d076210c404586f9020e033401f410788f20fa403d83f10fae1c04331889e819b090c43f408b8aee03e2038c40f051a16e403886ff068a12e40458519048603342a3854507320ddc278851d054d03362dc86a70d521dc4317803f07ee0fc44228701088207a40e7408b80e21bfc25c828d0b721c1c03783f7007e1ac435d86b9044e1dc43a1868b0e62052c4b182db0dce1be402880210da60694066818d06e901c61b785870b720e4c38388530f0a01bc1d8843100e20cb43e089270da61f4c2ad856908fa1c0444880010506002408386f9059a022c15e828f044206021c9c4b3076210c403880fb0da61ff4113437588620ec419a8923092a1f4c1f488530152)) (q (ReplayFast.packedGroup 6 0x1b4184830700ae001406480970b821bfc1fb8395097e02040f486e70afe08fc35c86b70d16185c2a484c309de144c2cd80bd06b1020618480cd000a13343df838300b20e9c043825302e2040c1b8406d819a0c2c0028029010210d4204807d0bae09340b0820108ea11dc08b84fd006e11041be8343090e017c036835b03d212a40c980130df21c1c2da86dc810304940148403020e020406681bb057e00a420183af03d216dc37c86fb0dfe036c1fb80ea8103133401480cd024a100c2ba808109fa20ec218812d006e020c2458899034e02361ad821f03b902062ba80290806133423c86370f9212343d980e3102a02bc1bd40718052100c1d786610101015e02b80d302ce19ac01481df00e2021416080730386059c33587070dfa1be437386ff0df60b3c1fb802280e3070c0ef86c102ce19ac00282c100e201bc16b87070b661bf409986f90dce1bfc37d88fb053a1f6c1f8864503061c02038c1df0582070c0b3866b005216dc36086fd0df21b9c37f86fb00021d2c0388700810311e42ba8164808700d4183802908f20c94264885f094a010c1a187d1010206d2021c0290806010a040c01b0321019e1d882e7013a1984004404b858a10bc23a404588f212ac43484a48087132423c81db006a15dc01480c7075e0f843308873083615641b88191035a0ad201ac029049e0562003c7f7000e1c2a014c04300521b4c02285770069011602180290da615dc022804b0a1613f4040404b808600a43698045000a012c23c866b010a1bfc05186e70dfa1c1c191806709c901161fd8057000a012c18480c90dce239407685c1047e1304289857f0d6e185c26180b10cd61bfa014c0430aee1b4c02b8045011a142c27e802901030dc41d8807900161bf2014c081054213bc0378005009601f40dd82730616004c42986ff0b6a08fc014870303961ac435d86b702fe18ec3b886230c2e084c09086c3023a0682046c06f000a012c03e81bb044a015c12682d70dce1bf438385b30ff60a74113818a808b010c2bb86d300ae11e41fd804501020a8427785b710a620ec11f84c1081e03e42bf86fb0d621adc3b88617109a210c36c4081800a012c373404580861b4c1fd85b700ae0014025866b0102011437386ff0dfa13140a787fe81031b4c23c80cd0dce1bfc05187070646072c033c17d0925015e0028057034609a40d6818701ee1fc4382405788f2059c0f985771216002413580788087010c02b86d3060e00d623c800505860b5c41d82c5006a0d5c275800b057204bc04a86fd02121efa02bc6d3060e025c06c85c10a76019c0f78479027e1bfc1ca84bf0afe1adc30b80570dce023411f876e80af1adc002830708f213343e78057030a1b5c4858009048601e44278663011e0e0c0f180e701021f4c41d40e7800a11e447580e706e1036618380970e0e02161888084819303343834097865a19ac3e8883b07621f4c03c801b02de198c12a406782ce19ac0e181b1037611e409f81ef0e0e17042bf86b90d16186435d86230bda07cc37c86ff0dce028c1ca80290d560c8c42e8197029a07041e980d9121610341f14057899a11e40f24043808601f402b86d3027e1be403e806f00ce1c1a03ec66b01f60cac41c40578da610d40028479113e015c03e800b127213f412686fc80cf16d411286ff097e15fc35887490e020d7413f806680fb0ec41ff80968087010c09380c900fa1be43698001000a11e40c4889f0e010626003816f03221ecc00d8871095a109c1b38707020a1bfa093c0430fa223140dd81ef0b6e01f423c813f0afe1adc30b808d8376028c37f87070dce0c8c11f83950d5e124a021c1ef011a04fc06486d30df216dc000818508f213343e780050dfe00243808575113e09bc00586fb0dfa010c06686b10e0e12fc2bf40c9834a0492046c127099a11e424788c50e0e1f440f785b7027e1be437f8001097e0e54380857f0aea020203ec13f02ce19ac0e1800500fa1b4c03782d7049a0b0411281bb0b661c1c2bf86b10d7606243a186f911f61f6a03ec1f1027e05f436981670cd6070c2db86f90dce1bfc00087030e021ac435d86b90aea03243118619011a01f40e387070416092c28b41f188f2059c09f848f096219ac00281f10da6034c16b824d058208942d9857f0d621aec0c4874302661fd20f8c47902ce124c46281c302ce19ac19180a38dce1b4c37f80a30e0d07be1f487390cf60ebc467825883cf0e5425f8080820f041c49341bb83761c1a0f2c6370102124204ec58f013906ee49981e6808b0a4402286d0836b1324196866b081606ce3e38246811b02340d9402f8e3e0c1401740f9876203e2046c6b90c321aec31184c900f61b4c23c81ef011a086437f87b102fa00a4262832300fa0d4c0c988da83630c1c23c84c9011a0c9410c81db0362129a01ac305058a10bc1d88034829b0cfc34e8655029a19f405c4197832e08dc36141b3811a07c437340bf80720a942018747018e02fc44b87608183100c07180c100110476125811c803b220c00e889a83330a2c38082db0029062638681890e1d062e37d82d50df906263a4827f03061c620c0c77d116a1efa098c131064103ce1f483ed01e6031c380417186020c1419d83568007000c053864282d307ac34888048293154401e82fa82870c04310830904ba1e54129833706ad) (ReplayFast.packedGroup 6 0xf1400b40238066008c002805700720a9402d853b00ba0c240ef82f30442018c196840b0792011422f406382aa04c2022c2a5000a0ebc022811f0ec1017602d802300ae006c00385190b8212cc1528701088e211400a86cd0d960b343158615107a244c24f405b80b61c1a02cc0070a32017202bc023000e016c38385c107f2003615f800c8047008c019c5d7003a001407d88390499008e369800700b21efc02d8707065a0c24002805707a6008c17980ed044211040198291024622bc24b85350642017c03081628067001c28983fb0b8212cc002857f01521adc21386170b36142c27e80b1106a04d403088330f421b9a011c00700ae0fec3df805b0e0e1704259813f0afe1ac435d85ed07a60cb437c8033105a22bc04c87d30e7e008a02bc00700b21efc02d87070b8212cc184800500c608842208701000e0fec259892700ae109c09180a880c70fec0a2813f0afe1ae438083af124e096418084010c1d017612d823f0a8d016602c805b00ba006c00387070b7612cc39c81230afe1ac435c868b000e16ec36987010dce096c22387dd08d9006e1968005075e249c12c8579086210ec01483710ada0b2400d887280bb016c02c8707001f003c003405b865a134c02a4059865a135c02a870700ae016404886d280b3001c39c84b30b7614642bf86b10ee221ac3804057915e1d044934055800a175428181fb091a00f4014400f8dce003c37c404b88160cb426981aa808b0b6406582f105e60f241b040439192001a01ac4d3065a102c05281b3040d003600386f90dce003437d4033800e1be436986e70e02066c07f402988f60dc2011c151065a07b41e7818d12150076002850b0711005e37c80db0df5001e02b80050052008c2bb8035009600740318007086a1024089806f04021f5c2d985d70e0e1bf436a800904d206b438280330a2601bc0dd87010dfe1b9c1f8829d0ef200fc16681390d6e0a3c30b80c30a8e0e2c0884007800a008c00e804b0aee015c23c8063000e005c1a1843b008609a4133837109fa0d34276808b095d010e21d8005009615dc02b847900f220ec1b88929069a13b4257816d035e05ec2cb80a0803b00a423c8403075e227c3308872802f008c02b80070086005c3838063006a06ec002801d0b821bf438086ff0dce00644ad83ed072a0a743bc821502ee0d8c2788524802f012c01a8057000a00a415280bf0612088422f812b00ba0402003c0630046012c2bb8005000e109c1b380dd10e2005c38386fd05d2246c37f40198dfa1bfc09b86e6802f018c0118005009615dc00380dd10e20d9c21d8029054a02fc00c856b04d209ac3838009014e19841b883e900d60b2400b80ef015a015200cc0630052008c05f82a5006a00140258577000e0374438836710c20eec03c815d00320f0407a80ad0e0e03cc02a4007804600a400382690089001e01480230aee012c02b803500c6001400e8343000e1efc06682a500f220ec2cd8319050e23c40d680ad121600641f4870700ab1c0437f883d0cda1d4c34286c90379001e002883b0b36001c1b2401d805211e4201801d113d012e2bb800500520ec4218870500f20116135807d0011008e014847900460c1c02284090586080402582c500ce055c08a815a808b01b40118063068601c402a804508760dc423c84fd02e501160318023010a01c40dd80590d8201b402b86fd0daa01143fc887d07da1c82022c02300c6021402b807100b2011437e86d5076606ec15586c10e0e17040368029014a011c1f4857f0d761adc3a186170ea21db418681410dfe0e54211854709e2085402d404580aa018c011807100b201b41a1830700ae00140148079008a01f43318075079e043c052407588f224e4243817280ab008c02c830700ae00a41d8843100f201f4331810f00a9011623c804480ab00a4052843100460c1c1d8807900fa018c04280710376016436087070b8201b439b857f0d6e185c1b582ab0686015c00284790dfa1b543b6813900aa00240ba84af0a26151c1ca86fe80ab0254049811901de01d402a407d814e23d2038c02300c601b41a1830708f21334252834d00e224e442a87b080e3008c1838479099a1f3c0368063068620840d3890b00f2129402c80850e0e00a421880090e6e081404a84eb063e023c37e85c10dfe079c01f406d80520a0423c8403075e1984002889f00b2015c331810e804701b403e806f00b201c41a180830e0e008c37e40478fae0f2c379804701e9008e38086f90dfe1b9c1f882db0045004e157801f0025020e014843508121f5c037811308f21334041883b0c6e1f243d9848c81071334014840906de0e1c004809b034e06140464071805210d402b800508f2227c1c8808304da043a036c12500e200a42018107075e016417485b70dfa1be437d86ff01b60fdc358803e80b300a4036830900b210240b0808180960802022c4ab02ea0112031c029065a102c265832b05c200dc1b8405980da020402c81e906120c1c0668057000a11e40648701012e1bfc37385c107da06ec1a18395047e15fc35b86170a9213bc2cd88eb02e61cfa02cc309060e033402b8005005211e412784cd0f9e1efc1a183830956016425283a70452021c1a6825300c60dc41a58356811f015c00284790b3623ac21d8371069a040c0bc84ec810300a420183af0cc2))) (q (q (ReplayFast.packedGroup 6 0x1ac4336828d0966171407486ff0e0200541fb819480031c1c005800d05020d9c00d86e70e0200041454015800e090c25985c5033a1d44027877e802325ac003400b801a0a34003801f001600340088005058601ec01f803105ae1aec35b84b30486170c277883b0e86185c1868545058a005200fc00b001a171400f86d3001a0044156822d0476090c373870710a60144011c311003610ec0a4401f801a002c008836700361c1c36983fb007e1aec3a1892a80370c442b1400b8022002c161801d02ce0742005c0d3001a17140b386d300f600fc35d87430016007c37f801b05361b9a00dc1e10035007e003800d0b8a01ec0a5803f0d721a2c39d84b30d761d0c358868f0cda00441ca82c10df6051c187831505a60b44300867f040602e200dc32d0035002e00680050da6002c0b380110e0e046c18886e70ac623ac0f081c503f224a4339401b89ae1252008c6d30022006c00f87070b6a003412182ac803f0044383800701a201ec01f86b10ee2211c16086fa8037001c0088707096616d406986d3001a0a7c03d857f0d621dc4423821d0df50046369806f0b6e0fec006814f007e1aec3a180110dce258c03783fb007e1aec3a1802280231b4c03783fb001a00fc35c868b0d761d0c3588771053e053c2db8503002214ec028801b0e02111c236838b062a08b42cf85130bed006e36983fb007e1aec3a180230bda0a7c005814f0b6e001413983d3003615e41d782f500ee15b417782ad052e1bec118824105be007c3398029092a10ec0c6810d0012026404480bb01ad008e14f80d305820bbc37d401180de001c00186d3001a1be416d829907f6086c405400d8dfa000e001800d0022058438f801788120202008c00d0022000c017800510760932008c0070df2000c00280230dfe005c259813f0da60034008871f068a073c126870110760ce405982c507b219d433886390c2a184424e8015859a0db2008c007068a073c340400d800600340088007006216d428c84bb036e008c1a286ff001e001415280150d4e02c41264015800e16d43b8820f108a1c04220881c8023001c00684bb036e000c09186d3044a005c28c85b50afe1adc30b81df047e151427780050499003600680110dce00e400386f9057e1bec17280148023003400181df002e001c2da84b30a32008c1e986810dfe004419c8005057e1a9c37d8169049a20bc27785450a86054c119838e802f000c0184011800e008c1e986810dfe1b9c369838101661be4151820e801b000c38087bf001a175c0248200801b1c04001800507fe10d412683af12460f2c41d82b10155000e01280170046000c17982ff000a0c240ef835701da1104289800d0072001c25985c1068a1bfc37383f7072a08fc2a386a7008622e4380400d8006005c01280230cf61efc3698145000a0c24076851305fe0bcc1ab844103be008c15f80070966170437f86fb072a227434286890c76185c46385430a8e13cc278824503fe010415b4003804a17040068007036e005c0ef8309004a12cc2e080230dfe1be43df83f7072a00b406a82a9057e1bec01e804505ee094c3ca80650076057400180550e020ce402986590d4e07541aa88c7002200ac2f885f30bf602dc0624055800a0c041d780c1030a113c0ec4045800e0c2415f86fb0552008c37f839507ee1efc0ef84b30b820114380833902d2014c32c86850d4e07541aa83230022015419081390e7606a40eb4055800a08b42a385490a2613bc1a8855b0bba074c2464053800e0ce4336868f07b209dc250404585520c240028301028605c41a88321107625442cd833d0e7d00f600386f9002e0c2401280230dfe1efc01682bf0df60aa41fb81df096617042bf86b10c5e1d240f5803d059a0bdc129827904f61e5401d8193015a0764399818501c500f600386b90d161864358866d00461bfc1ca83f706121efc2e0803d0e0207541aa833900221acc0eb80070d6e185c35c868b0c320e541fb84b30b8206fc39d82710a9100f618480050602050c1ab832108820722016c00707ee1be400284b30b8204fc36987e3020a051435c86b7084e1a2c10486170b361c042778301025100963838025005a1b9a012c069002e0c24281805104be212c1bf8148802f005c01e8024808716f4003403d800e008c1a288b90072001c01186e7075a00b2012c0070b6e008c33d8017004a1bc4091857f0d6e185c35886e7005a01640ef402d800a214c38387bf0baa01a40fd803d004d009600382bf0b6e008c1a286ff0da61bec25c802d072a0eb404883af0af215fc35886bb0d7218bc3b885ed0d162134421884508820f9c3df80ad028a009439d81df03d60602016c00700461bfc002870700a2214c2ea806904be01542a8803d01ba144c2bc802c806711f40c3848e802f005c00380230df21bfc09280330b6e0fdc25c82810552010c28c839503be011402986850d4e22d44518547118e13cc27882450d7a1df409e889c80a7001c28c853b097216dc347877110ee09d424f4045800e0e5428c84b907ee16dc2bf86b10d6e1dc417c8617039a0bb417588a30a8e13cc27882608087001c002802310a61c1c02885d504be07ec03f884a802f005c019c5b70019005e09f800700461be437f807b024a16dc25c857f0d621dc400b804300a5005e1d780230e0e014415f806900aa) (ReplayFast.packedGroup 4 0x220c41d81130fae0024002800d051a061405a80f106be206c0cf81f5048604cc153401180160004204865701fa011a000c0030016001c00088fd002a170400c8023047e003400882bb000a0fa41f683f70c8e187c37f8701065a0ebc12c803701c620ec42d811f02fa0a4c37c4023800e000c00c8015000223f425d800d049221f437f801b8016059c196840b019e063c0e0804c8033002c0018007001a029400a85c1000223f425d81b701a60a041b38701003e0fb437f8019007e0e5419c851b0a2a1ac435c81770cda1a2c27986b3045e038200ac003000223f4383800d0046006c00883ed07ee1c0437f8015124d006e0058707006a003400086ff05020d9c3a5870100361ac422382270ee20b8c37d40238016000c00687070096034c0a585c5000223f437f811b0e961aec3a182c103160c3a00ac001087610c40134001800e002c0008015096600341468023048621f437f824f0dcd008e00580070002003414680150b821b9c01283f90dfe0fdc01f86bb05821d0c48386fa802b002c00387070a060004006828d0b8a1b9c01283f900a21bfc25c83f710fa15fc11686bb0e861cc416d80228003002c052800d0002034c1408367003e0054012c00b05161b9a00ac6ff002a0fdc01f401f8016102c27a4015800e1adc30b86bb0e86)) (q (ReplayFast.packedGroup 3 0x6c26d8032802f000401840118016001c006800100de1c1c2e184350006027c053886f014a0a3420486e7004a00240c2879f06660f0c00a82db05f2191414b8010802b002c000843500de0b0c1008017058a057c0dc4011800e002c1fc8345030a0084000806f058201cc09986fb033221dc367863905ba09ec2af813a8007001c0058001081207f400a81b7000a01bc08984350402007c3eb80fd07a20f2c44187bb00060b0c26d8009066624e42ae883b091e05b40b584ed06be08ac02f80610d460a3c1d580e50221000e00182ab0021005637380070016000421a81fd08120f4449c806f0e0e080416185190796) (ReplayFast.packedGroup 2 0x80030586080400e83b10029000e0058007000602940068011036e005c29d809f014e002400c8005049221bc1468519001e192415382690df60b3400d832d0666004c1b8883b03ea13b415e835f00c2042a00dc00b04d2000421a8409100e1e7c0b586a301be0a3a00cc00702ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470875 : (runProg 6 (evenMask 217) (s2470875,get4 s2470875 0) p2470875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h58 h60 h90 h94
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u106 := (R (R (R Z4025 u26 26) u42 42) u90 90)
  have u114 := (R (R (R Z4028 u26 26) u50 50) u90 90)
  have u126 := (R (R (R Z4032 u26 26) u62 62) u90 90)
  have good : Claims4 f s2470875 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1097 u30 30),(R u106 Z2251 106),Z3386⟩,⟨(R u71 Z368 71),Z1381,(R u121 Z2529 121),Z3756⟩,⟨Z609,Z1595,(R u126 Z2788 126),(R (R Z4026 u26 26) u90 90)⟩,⟨Z876,(R u101 Z1934 101),(R u126 (R u121 Z3132 121) 126),Z876⟩⟩,⟨⟨Z87,(R u71 Z1167 71),(R u101 Z2320 101),Z3512⟩,⟨(R u106 Z473 106),(R u60 Z1414 60),(R (R Z2618 u49 49) u59 59),Z3823⟩,⟨(R u7 Z720 7),Z1657,Z2824,Z4106⟩,⟨(R Z943 u3 3),Z2049,(R (R Z3233 u59 59) u61 61),(R Z943 u3 3)⟩⟩,⟨⟨Z187,Z1196,Z2382,Z3596⟩,⟨Z523,(R u126 (R u94 Z1535 94) 126),(R u60 Z2665 60),Z3875⟩,⟨Z768,Z1799,Z2875,Z768⟩,⟨Z992,(R u106 Z2150 106),(R u60 Z3281 60),Z992⟩⟩,⟨⟨(R u71 Z330 71),Z1227,(R Z2432 u103 103),Z3661⟩,⟨Z576,Z1564,(R u37 Z2710 37),Z3963⟩,⟨Z803,Z1868,(R u121 Z2939 121),Z803⟩,⟨Z1021,Z2219,Z3322,Z1021⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1132 7),(R u106 Z2262 106),Z3413⟩,⟨Z387,Z1390,(R u114 Z2580 114),Z3761⟩,⟨(R Z646 u69 69),Z1603,(R u126 Z2793 126),(R (R Z4033 u26 26) u90 90)⟩,⟨Z902,Z1957,(R u121 Z3142 121),Z902⟩⟩,⟨⟨Z161,(R u71 Z1174 71),Z2333,Z3534⟩,⟨(R u106 Z484 106),Z1437,Z2643,Z3828⟩,⟨(R u71 Z739 71),(R u106 Z1749 106),Z2834,Z4113⟩,⟨Z948,(R Z2059 u103 103),Z3259,Z948⟩⟩,⟨⟨Z258,Z1200,Z2389,Z3619⟩,⟨Z531,(R u126 (R u94 Z1546 94) 126),(R u114 Z2674 114),Z3883⟩,⟨Z773,Z1818,Z2885,Z773⟩,⟨Z999,(R (R u106 Z2164 106) u122 122),(R u126 Z3292 126),Z999⟩⟩,⟨⟨(R u7 Z338 7),(R u121 Z1276 121),Z2456,Z3691⟩,⟨Z581,Z1569,(R u101 Z2736 101),Z3982⟩,⟨(R (R Z833 u25 25) u49 49),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2943 121),(R (R Z833 u25 25) u49 49)⟩,⟨Z1028,Z2223,Z3334,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1141 7),(R u37 Z2278 37),Z3439⟩,⟨(R u65 Z424 65),Z1394,(R (R u114 Z2591 114) u122 122),Z3787⟩,⟨Z654,(R Z1630 u30 30),(R u126 Z2799 126),Z4053⟩,⟨(R Z911 u90 90),Z2025,(R u126 (R u94 Z3188 94) 126),(R Z911 u90 90)⟩⟩,⟨⟨Z178,Z1184,(R u126 (R u106 Z2361 106) 126),Z3574⟩,⟨Z499,(R (R Z1468 u25 25) u30 30),Z2647,Z3858⟩,⟨(R u71 Z746 71),(R u114 Z1754 114),Z2847,Z4152⟩,⟨(R Z964 u67 67),(R u121 (R u106 Z2096 106) 121),Z3263,(R Z964 u67 67)⟩⟩,⟨⟨Z284,Z1209,(R Z2408 u39 39),Z3642⟩,⟨(R Z541 u67 67),Z1555,Z2683,Z3940⟩,⟨Z778,Z1839,Z2907,Z778⟩,⟨Z1006,(R (R u106 Z2169 106) u122 122),Z3300,Z1006⟩⟩,⟨⟨(R u7 Z343 7),(R Z1282 u90 90),Z2482,Z3721⟩,⟨Z594,Z1585,Z2757,Z3994⟩,⟨(R u65 Z847 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3037 121),(R u65 Z847 65)⟩,⟨Z1056,(R u60 Z2231 60),Z3351,Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1158 71),(R u101 Z2311 101),Z3477⟩,⟨Z440,(R u60 Z1404 60),Z2601,Z3793⟩,⟨Z700,(R u94 Z1636 94),Z2811,Z4071⟩,⟨Z924,Z2030,(R u126 (R u94 Z3204 94) 126),Z924⟩⟩,⟨⟨Z183,Z1191,(R u126 Z2369 126),Z3579⟩,⟨(R Z514 u3 3),(R u94 Z1474 94),(R u60 Z2655 60),Z3863⟩,⟨Z758,Z1773,(R Z2857 u103 103),Z758⟩,⟨Z974,(R u121 Z2109 121),(R u60 Z3271 60),Z974⟩⟩,⟨⟨(R Z298 u69 69),Z1220,Z2420,Z3652⟩,⟨Z570,Z1559,Z2692,Z3952⟩,⟨Z795,Z1848,(R u121 Z2935 121),Z795⟩,⟨Z1017,(R (R Z2194 u41 41) u59 59),(R Z3315 u124 124),Z1017⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1363 u25 25) u59 59),(R u121 (R u114 Z2516 114) 121),Z3742⟩,⟨Z598,Z1590,(R u114 Z2780 114),(R (R Z4017 u26 26) u90 90)⟩,⟨(R u65 Z854 65),(R u37 Z1910 37),(R u121 Z3041 121),(R u65 Z854 65)⟩,⟨(R Z1072 u69 69),Z2241,Z3373,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1100 u30 30),(R u106 Z2253 106),Z3388⟩,⟨(R u71 Z369 71),Z1384,(R u121 Z2532 121),Z3757⟩,⟨Z626,Z1597,(R u126 (R u114 Z2790 114) 126),(R (R Z4027 u26 26) u90 90)⟩,⟨Z891,(R u101 Z1936 101),(R u126 (R u121 Z3136 121) 126),Z891⟩⟩,⟨⟨Z141,(R u71 Z1169 71),(R u101 Z2322 101),Z3515⟩,⟨Z477,Z1425,(R Z2619 u59 59),Z3824⟩,⟨Z728,Z1712,(R Z2830 u39 39),Z4107⟩,⟨Z944,Z2051,(R (R Z3234 u59 59) u61 61),Z944⟩⟩,⟨⟨(R Z188 u67 67),Z1197,Z2383,Z3613⟩,⟨Z525,(R u126 (R u94 Z1536 94) 126),Z2666,Z3880⟩,⟨Z770,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2880,Z770⟩,⟨Z994,(R u106 Z2152 106),(R u60 Z3282 60),Z994⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1228,(R Z2433 u103 103),Z3663⟩,⟨Z577,Z1565,(R u37 Z2716 37),Z3968⟩,⟨Z806,Z1869,(R u121 Z2940 121),Z806⟩,⟨Z1022,Z2220,Z3328,Z1022⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1135 7),(R u106 Z2264 106),Z3425⟩,⟨(R u65 Z415 65),Z1391,(R u114 Z2586 114),Z3762⟩,⟨(R Z647 u69 69),Z1606,(R u126 (R u114 Z2796 114) 126),Z4034⟩,⟨(R u114 Z903 114),Z2011,(R u121 Z3143 121),(R u114 Z903 114)⟩⟩,⟨⟨(R Z162 u3 3),(R u71 Z1175 71),Z2344,Z3539⟩,⟨(R Z487 u90 90),(R (R Z1442 u90 90) u124 124),Z2644,Z3829⟩,⟨(R u71 Z740 71),(R u114 Z1750 114),Z2837,Z4140⟩,⟨Z952,(R Z2060 u103 103),Z3260,Z952⟩⟩,⟨⟨Z260,Z1201,Z2392,Z3620⟩,⟨Z535,(R u94 (R Z1547 u90 90) 94),(R u114 Z2676 114),Z3884⟩,⟨Z774,Z1824,Z2886,Z774⟩,⟨Z1000,(R (R u106 Z2166 106) u122 122),(R u126 Z3293 126),Z1000⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1277 121),Z2458,Z3696⟩,⟨Z586,Z1571,(R u101 Z2742 101),Z3984⟩,⟨(R u65 Z840 65),(R u101 Z1891 101),(R u121 Z2944 121),(R u65 Z840 65)⟩,⟨Z1032,Z2228,Z3335,Z1032⟩⟩⟩,⟨⟨⟨Z61,(R u7 Z1145 7),(R (R Z2299 u41 41) u61 61),Z3458⟩,⟨(R u65 Z427 65),Z1399,(R (R u114 Z2592 114) u122 122),Z3789⟩,⟨Z659,Z1631,Z2806,Z4057⟩,⟨Z917,Z2026,(R u126 (R u94 Z3193 94) 126),Z917⟩⟩,⟨⟨Z179,Z1186,(R u106 Z2362 106),Z3575⟩,⟨Z503,(R (R (R Z1469 u25 25) u30 30) u61 61),(R u60 Z2652 60),Z3860⟩,⟨(R u71 Z748 71),(R u114 (R u106 Z1755 106) 114),Z2850,Z4164⟩,⟨(R Z966 u67 67),(R u121 (R u106 Z2100 106) 121),Z3264,(R Z966 u67 67)⟩⟩,⟨⟨(R Z294 u69 69),Z1213,Z2409,Z3644⟩,⟨(R Z545 u67 67),Z1556,(R u114 Z2685 114),(R (R Z3942 u26 26) u90 90)⟩,⟨Z785,Z1842,Z2908,Z785⟩,⟨Z1009,Z2170,(R u126 Z3304 126),Z1009⟩⟩,⟨⟨Z360,Z1341,Z2483,Z3722⟩,⟨Z595,Z1586,Z2769,Z3995⟩,⟨(R u65 Z849 65),Z1905,(R u121 Z3038 121),(R u65 Z849 65)⟩,⟨Z1062,Z2232,Z3353,Z1062⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1161 71),(R u101 Z2313 101),Z3501⟩,⟨(R (R Z463 u26 26) u42 42),Z1411,Z2604,Z3805⟩,⟨Z705,Z1641,Z2813,Z4072⟩,⟨Z926,Z2031,(R u126 (R Z3205 u122 122) 126),Z926⟩⟩,⟨⟨Z184,Z1193,(R u126 (R u106 Z2372 106) 126),Z3589⟩,⟨(R Z519 u3 3),(R u94 Z1475 94),(R u60 Z2656 60),Z3864⟩,⟨Z761,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2859,Z761⟩,⟨Z975,(R u106 Z2144 106),Z3272,Z975⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1221,Z2424,Z3654⟩,⟨Z571,Z1560,(R Z2698 u124 124),Z3959⟩,⟨Z797,Z1865,(R u121 Z2936 121),Z797⟩,⟨Z1018,(R Z2195 u59 59),Z3318,Z1018⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1364 u25 25) u59 59),(R u121 (R u114 Z2519 114) 121),Z3743⟩,⟨Z599,Z1591,(R u126 Z2781 126),(R (R Z4018 u26 26) u90 90)⟩,⟨Z859,(R u37 Z1911 37),(R u60 (R u58 Z3064 58) 60),Z859⟩,⟨(R Z1073 u69 69),(R u60 Z2242 60),Z3382,(R Z1073 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1101 u30 30),Z2256,Z3390⟩,⟨(R u71 Z370 71),Z1388,(R u114 Z2573 114),Z3758⟩,⟨Z637,Z1598,(R u114 Z2791 114),(R (R Z4029 u26 26) u90 90)⟩,⟨(R u114 Z894 114),(R u101 Z1937 101),(R u126 (R u121 Z3137 121) 126),(R u114 Z894 114)⟩⟩,⟨⟨Z159,(R u71 Z1171 71),Z2325,Z3519⟩,⟨(R u106 Z479 106),Z1426,Z2641,Z3825⟩,⟨(R u71 Z733 71),(R (R (R Z1733 u33 33) u42 42) u50 50),(R Z2832 u39 39),Z4109⟩,⟨Z945,Z2056,Z3245,Z945⟩⟩,⟨⟨(R Z189 u67 67),Z1198,Z2385,Z3614⟩,⟨Z526,(R u126 (R u94 Z1541 94) 126),(R u60 Z2667 60),Z3881⟩,⟨Z771,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2881,Z771⟩,⟨Z995,(R u106 Z2154 106),(R u60 Z3283 60),Z995⟩⟩,⟨⟨Z334,Z1231,(R Z2434 u103 103),Z3665⟩,⟨Z578,Z1566,(R (R Z2722 u49 49) u61 61),Z3972⟩,⟨Z808,(R u37 Z1875 37),(R u121 Z2941 121),Z808⟩,⟨Z1023,Z2221,Z3329,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1137 7),(R Z2274 u124 124),Z3427⟩,⟨(R u65 Z418 65),Z1392,(R (R u114 Z2588 114) u122 122),Z3763⟩,⟨(R Z649 u69 69),(R Z1628 u30 30),(R u126 (R u114 Z2797 114) 126),Z4035⟩,⟨(R u114 Z906 114),Z2022,(R u121 Z3149 121),(R u114 Z906 114)⟩⟩,⟨⟨(R Z163 u3 3),Z1182,(R (R Z2354 u42 42) u62 62),Z3550⟩,⟨Z493,(R (R Z1443 u90 90) u124 124),Z2645,Z3830⟩,⟨(R u71 Z742 71),(R u114 (R u106 Z1752 106) 114),Z2841,Z4143⟩,⟨Z958,(R Z2061 u103 103),Z3261,Z958⟩⟩,⟨⟨Z261,Z1202,Z2394,Z3633⟩,⟨Z538,Z1553,(R u114 Z2677 114),Z3885⟩,⟨Z776,Z1825,Z2892,Z776⟩,⟨Z1002,(R (R u106 Z2167 106) u122 122),(R u126 Z3294 126),Z1002⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z1279 121),Z2460,Z3716⟩,⟨Z588,Z1572,Z2748,Z3987⟩,⟨(R u65 Z843 65),(R u101 Z1892 101),(R (R u121 Z2945 121) u122 122),(R u65 Z843 65)⟩,⟨(R Z1044 u5 5),(R u60 Z2229 60),Z3339,(R Z1044 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1149 7),(R u101 Z2304 101),Z3463⟩,⟨(R u65 Z430 65),(R u60 Z1401 60),(R (R u114 Z2593 114) u122 122),Z3791⟩,⟨(R Z676 u30 30),(R Z1632 u30 30),Z2807,Z4060⟩,⟨Z919,Z2028,(R u126 (R u94 Z3199 94) 126),Z919⟩⟩,⟨⟨Z181,Z1187,(R u126 (R u106 Z2367 106) 126),Z3577⟩,⟨Z509,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2653,Z3861⟩,⟨(R u71 Z749 71),(R u114 (R u106 Z1758 106) 114),(R Z2855 u103 103),(R u71 Z749 71)⟩,⟨(R Z969 u67 67),(R u121 Z2102 121),(R u60 Z3269 60),(R Z969 u67 67)⟩⟩,⟨⟨(R Z296 u69 69),Z1215,Z2411,Z3645⟩,⟨Z546,Z1557,(R u114 Z2686 114),Z3945⟩,⟨Z790,Z1843,Z2909,Z790⟩,⟨Z1011,(R (R Z2191 u41 41) u59 59),(R u126 Z3305 126),Z1011⟩⟩,⟨⟨(R u71 Z361 71),Z1346,Z2484,Z3724⟩,⟨Z596,Z1588,(R (R Z2775 u50 50) u62 62),(R (R Z3999 u26 26) u90 90)⟩,⟨(R u65 Z851 65),(R u37 Z1907 37),(R u121 Z3039 121),(R u65 Z851 65)⟩,⟨Z1067,(R u60 Z2233 60),Z3355,Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z1163 71),(R u101 Z2316 101),Z3508⟩,⟨Z467,(R u60 Z1412 60),(R (R Z2615 u49 49) u59 59),Z3806⟩,⟨(R u7 Z707 7),(R u94 Z1643 94),Z2815,Z4075⟩,⟨Z935,(R Z2033 u39 39),Z3211,Z935⟩⟩,⟨⟨Z185,Z1194,(R u106 Z2373 106),Z3591⟩,⟨Z520,Z1499,Z2657,Z3866⟩,⟨Z762,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2869,Z762⟩,⟨Z977,(R u106 Z2145 106),Z3273,Z977⟩⟩,⟨⟨(R u71 Z320 71),Z1225,Z2427,Z3656⟩,⟨Z572,Z1562,Z2700,Z3960⟩,⟨Z801,Z1866,(R u121 Z2937 121),Z801⟩,⟨Z1019,Z2217,Z3319,Z1019⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1365 u25 25) u59 59),(R u121 (R u114 Z2523 114) 121),Z3753⟩,⟨Z602,Z1592,(R u126 (R u114 Z2784 114) 126),(R (R Z4019 u26 26) u90 90)⟩,⟨Z864,(R u101 Z1932 101),(R u60 (R u58 Z3067 58) 60),Z864⟩,⟨Z1076,(R u60 Z2243 60),Z3384,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1102 u30 30),(R u106 Z2260 106),Z3394⟩,⟨Z386,Z1389,(R u114 Z2579 114),Z3760⟩,⟨Z644,Z1600,(R u114 Z2792 114),(R (R Z4030 u26 26) u90 90)⟩,⟨(R u114 Z897 114),(R u101 Z1939 101),(R u126 (R u121 Z3138 121) 126),(R u114 Z897 114)⟩⟩,⟨⟨Z160,(R u71 Z1172 71),Z2329,Z3527⟩,⟨(R u106 Z481 106),Z1428,Z2642,Z3826⟩,⟨(R u71 Z736 71),(R (R (R Z1737 u33 33) u42 42) u50 50),Z2833,Z4110⟩,⟨Z947,(R Z2058 u103 103),Z3258,Z947⟩⟩,⟨⟨(R Z190 u67 67),Z1199,Z2388,Z3616⟩,⟨Z529,(R u126 (R u94 Z1542 94) 126),(R Z2670 u50 50),Z3882⟩,⟨Z772,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2884,Z772⟩,⟨Z996,(R u106 Z2158 106),Z3284,Z996⟩⟩,⟨⟨(R u7 Z336 7),(R u121 Z1274 121),Z2435,Z3689⟩,⟨Z579,Z1568,(R u101 Z2729 101),(R (R Z3981 u26 26) u90 90)⟩,⟨(R u1 Z823 1),(R u37 Z1876 37),(R u121 Z2942 121),(R u1 Z823 1)⟩,⟨Z1025,Z2222,Z3333,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1139 7),Z2276,Z3437⟩,⟨(R u65 Z421 65),Z1393,(R (R u114 Z2589 114) u122 122),Z3784⟩,⟨Z652,(R Z1629 u30 30),(R u114 Z2798 114),Z4050⟩,⟨(R u114 Z909 114),Z2023,(R u121 Z3150 121),(R u114 Z909 114)⟩⟩,⟨⟨(R Z164 u3 3),Z1183,(R u106 Z2356 106),Z3572⟩,⟨Z496,Z1447,Z2646,Z3854⟩,⟨(R u71 Z745 71),(R u106 Z1753 106),Z2843,Z4146⟩,⟨Z961,(R u121 (R u106 Z2093 106) 121),Z3262,Z961⟩⟩,⟨⟨(R Z270 u5 5),Z1206,Z2401,Z3635⟩,⟨(R Z540 u67 67),Z1554,Z2680,Z3886⟩,⟨Z777,Z1836,Z2906,Z777⟩,⟨Z1003,(R (R u106 Z2168 106) u122 122),Z3299,Z1003⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1280 121),Z2461,Z3719⟩,⟨Z593,Z1584,Z2753,Z3991⟩,⟨(R u65 Z845 65),(R u101 Z1901 101),(R u121 Z3036 121),(R u65 Z845 65)⟩,⟨(R Z1049 u5 5),Z2230,Z3341,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1151,(R u101 Z2307 101),Z3467⟩,⟨Z436,(R u60 Z1403 60),Z2594,Z3792⟩,⟨(R u94 Z695 94),(R u94 Z1634 94),Z2808,Z4067⟩,⟨Z922,Z2029,(R u126 (R u94 Z3200 94) 126),Z922⟩⟩,⟨⟨Z182,Z1189,(R u106 Z2368 106),Z3578⟩,⟨Z512,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2654,Z3862⟩,⟨(R u71 Z751 71),Z1765,(R Z2856 u103 103),(R u71 Z751 71)⟩,⟨Z970,(R u121 Z2106 121),(R u60 Z3270 60),Z970⟩⟩,⟨⟨(R Z297 u69 69),Z1217,Z2414,Z3651⟩,⟨Z569,Z1558,(R u114 Z2689 114),Z3948⟩,⟨Z791,Z1844,Z2911,Z791⟩,⟨Z1012,(R (R Z2193 u41 41) u59 59),(R u126 Z3306 126),Z1012⟩⟩,⟨⟨(R u71 Z362 71),Z1349,Z2487,Z3735⟩,⟨Z597,Z1589,(R (R Z2779 u50 50) u62 62),Z4013⟩,⟨(R u65 Z853 65),(R u37 Z1908 37),(R u121 Z3040 121),(R u65 Z853 65)⟩,⟨(R Z1070 u69 69),(R u60 Z2240 60),Z3359,(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u71 Z1165 71),(R u101 Z2317 101),Z3510⟩,⟨(R u106 Z470 106),(R u60 Z1413 60),(R (R Z2616 u49 49) u59 59),Z3811⟩,⟨(R u7 Z716 7),(R u94 Z1647 94),Z2817,Z4078⟩,⟨(R Z940 u3 3),(R Z2034 u39 39),(R (R Z3232 u59 59) u61 61),(R Z940 u3 3)⟩⟩,⟨⟨Z186,Z1195,(R u126 (R u106 Z2374 106) 126),Z3593⟩,⟨Z522,(R u126 (R u94 Z1530 94) 126),(R u60 Z2664 60),Z3868⟩,⟨Z765,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2871,Z765⟩,⟨Z980,(R u106 Z2148 106),Z3274,Z980⟩⟩,⟨⟨(R u71 Z321 71),Z1226,(R Z2430 u103 103),Z3658⟩,⟨Z575,Z1563,(R u37 Z2703 37),(R (R Z3962 u26 26) u90 90)⟩,⟨Z802,Z1867,(R u121 Z2938 121),Z802⟩,⟨Z1020,Z2218,Z3321,Z1020⟩⟩,⟨⟨(R u71 Z367 71),Z1378,(R u121 Z2525 121),Z3754⟩,⟨Z605,Z1594,(R u114 Z2786 114),(R (R Z4022 u26 26) u90 90)⟩,⟨Z865,(R u101 Z1933 101),(R u60 (R Z3077 u59 59) 60),Z865⟩,⟨Z1080,(R u106 Z2250 106),Z3385,Z1080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470875 ok2470875)
