import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2262228 : Store4 := (node (node (node (node (node (lf 286725) (lf 127004935774371) (lf 1925339) (lf 3408153)) (node (lf 1187857) (lf 8707709976289488437388) (lf 6241869907) (lf 3178833)) (node (lf 84628054252200188107210772) (lf 104465886920854) (lf 108203214782563847118569510) (lf 1523770)) (node (lf 12819095703) (lf 105015911309471) (lf 1085497268139327664) (lf 12819095703))) (node (node (lf 10000375941) (lf 57727112241161) (lf 132505178579145) (lf 3375401)) (node (lf 1543675923) (lf 35737416605737) (lf 123709890863261) (lf 3514795)) (node (lf 7969822186296669536392) (lf 864792845495894168) (lf 132506789159081) (lf 7969822186296669536392)) (node (lf 106113677910169) (lf 106115691389105) (lf 7986667575) (lf 106113677910169))) (node (node (lf 92919001325701) (lf 1400875) (lf 1531272257321074708) (lf 3359031)) (node (lf 86321931657349) (lf 132503030833297) (lf 140202699579551) (lf 3342703)) (node (lf 981886983952621714) (lf 35738221912093) (lf 893005) (lf 981886983952621714)) (node (lf 6644129827) (lf 5167947781) (lf 140203706269886) (lf 6644129827))) (node (node (lf 86321394720901) (lf 59926672416811) (lf 5973401625) (lf 3547567)) (node (lf 118208171548823) (lf 1548453) (lf 1013430876934635680) (lf 3506557)) (node (lf 8117414157133615939724) (lf 35738356244511) (lf 140203907735783) (lf 8117414157133615939724)) (node (lf 11611185315) (lf 99135754527527676485877828) (lf 3482023) (lf 11611185315)))) (node (node (node (lf 1335429) (lf 100617059360931) (lf 7315496973) (lf 3522841)) (node (lf 5436088337) (lf 11879702699) (lf 14967087323) (lf 3473749)) (node (lf 88520954929301) (lf 31339772715033) (lf 1071984270166769830) (lf 1753174)) (node (lf 18144022470681) (lf 140200551833775) (lf 1007715) (lf 18144022470681))) (node (node (lf 13221666949) (lf 89464347826477860678582308) (lf 123709085524113) (lf 3506473)) (node (lf 10403111059) (lf 91882494649641645491191824) (lf 123160135041180) (lf 3457381)) (node (lf 32437673631771) (lf 94905178124558541550600218) (lf 7181459499) (lf 32437673631771)) (node (lf 106113677893785) (lf 7121298999747529801888) (lf 1007675) (lf 106113677893785))) (node (node (lf 110511187435657) (lf 58827831894059) (lf 103367511432038939215151174) (lf 3506487)) (node (lf 702645114753925252) (lf 132504104607889) (lf 106389051217826615441096736) (lf 3424627)) (node (lf 85837127663781805736280084) (lf 12953559227) (lf 132507057873069) (lf 85837127663781805736280084)) (node (lf 11476983971) (lf 1630279) (lf 1040449) (lf 11476983971))) (node (node (lf 112711552868493) (lf 90673421238059478307602444) (lf 6510288969) (lf 3342663)) (node (lf 819742003801809042) (lf 93696104730989123407855654) (lf 7181492323) (lf 3441023)) (node (lf 2214846487) (lf 69823216672815) (lf 1144045712696983726) (lf 2214846487)) (node (lf 11611185285) (lf 119311039013063) (lf 3383707) (lf 11611185285)))) (node (node (node (lf 872488965) (lf 819750800968704162) (lf 15906480325) (lf 3490077)) (node (lf 14026940557) (lf 12819226795) (lf 761947) (lf 3408215)) (node (lf 119307817394327) (lf 12416639129) (lf 7047274569) (lf 2080894)) (node (lf 53328528777241) (lf 9371810785588483047582) (lf 811059) (lf 53328528777241))) (node (node (lf 22541666164741) (lf 92919941079177) (lf 745555) (lf 3375405)) (node (lf 1677893651) (lf 106114751783081) (lf 12913153249393756520478) (lf 3408231)) (node (lf 102815008792731) (lf 855787295844155546) (lf 16040943787) (lf 102815008792731)) (node (lf 123708011454621) (lf 869299194036617376) (lf 892989) (lf 123708011454621))) (node (node (lf 900803498022609028) (lf 102815948431523) (lf 103367511432038939215052822) (lf 3440955)) (node (lf 30238650343447) (lf 3691405347) (lf 123710025179345) (lf 3449251)) (node (lf 88521223397517) (lf 12685107357) (lf 130307833036972) (lf 88521223397517)) (node (lf 2751766563) (lf 179227241136199) (lf 7584096321) (lf 2751766563))) (node (node (lf 918820095555379332) (lf 130303739125925) (lf 123709622509721) (lf 3490121)) (node (lf 1253401) (lf 105015777091751) (lf 1603340847951921188) (lf 94568469331996)) (node (lf 4228112407) (lf 106115691405471) (lf 132507192107185) (lf 4228112407)) (node (lf 56627600613411) (lf 7969930299079227113608) (lf 3162383) (lf 56627600613411)))) (node (node (node (lf 9463472261) (lf 1384489) (lf 15906480269) (lf 3359011)) (node (lf 11879587985) (lf 16040583343) (lf 6510321693) (lf 3211615)) (node (lf 119309428007049) (lf 12953526441) (lf 7584161833) (lf 119309428007049)) (node (lf 87046201075363972919787536) (lf 4362592313) (lf 8523800663) (lf 87046201075363972919787536))) (node (node (lf 40134926016521) (lf 6789194545579406164104) (lf 5570600981) (lf 3522861)) (node (lf 1946329093) (lf 97318390276241) (lf 140202833862871) (lf 3539303)) (node (lf 120409073901723) (lf 4362575931) (lf 7315742765) (lf 120409073901723)) (node (lf 123708011454609) (lf 5167980613) (lf 140203773386943) (lf 123708011454609))) (node (node (lf 24740957921293) (lf 129205167022243) (lf 118761685827734) (lf 3375425)) (node (lf 87421443301523) (lf 1548473) (lf 1013431976714764496) (lf 3391869)) (node (lf 121506572181645) (lf 12684992669) (lf 13503584177088541540398) (lf 121506572181645)) (node (lf 2751766533) (lf 15436792007) (lf 3252619) (lf 2751766533))) (node (node (lf 1302673) (lf 8707709976289488486564) (lf 119311374549144) (lf 3244363)) (node (lf 18143619751945) (lf 104465954168998) (lf 1892455) (lf 139649252048936)) (node (lf 14966595743) (lf 140200686117047) (lf 1085498367919587536) (lf 14966595743)) (node (lf 56628540137507) (lf 8560262142083443753096) (lf 3293455) (lf 56628540137507))))) (node (node (node (node (lf 286739) (lf 100617059377319) (lf 15705260236) (lf 3424537)) (node (lf 3288473613) (lf 1433647) (lf 6241869851) (lf 3375445)) (node (lf 84628054252196339615170568) (lf 1515577) (lf 108203214782563297027211302) (lf 1572928)) (node (lf 14966579351) (lf 140200551866551) (lf 974947) (lf 14966579351))) (node (node (lf 11074117765) (lf 57728186064937) (lf 132506252353741) (lf 3408169)) (node (lf 1812127763) (lf 26941055115281) (lf 123160135155916) (lf 3375461)) (node (lf 7969822190145161576584) (lf 1531963) (lf 128108541313192) (lf 7969822190145161576584)) (node (lf 123705863954585) (lf 106115691389089) (lf 1040507) (lf 123705863954585))) (node (node (lf 110511187370117) (lf 32438747504683) (lf 1531274456344330260) (lf 3408183)) (node (lf 10537345173) (lf 106114751733905) (lf 1008928926708973726) (lf 3482023)) (node (lf 1286173) (lf 4362575917) (lf 892973) (lf 1286173)) (node (lf 87650737709102135901454371) (lf 565253) (lf 140203706269886) (lf 87650737709102135901454371))) (node (node (lf 95117487743109) (lf 59926403964965) (lf 53332287348809) (lf 3162439)) (node (lf 118209782161559) (lf 103366442385556) (lf 843875) (lf 3539325)) (node (lf 8117414155484147122316) (lf 34638576148527) (lf 132507192058031) (lf 8117414155484147122316)) (node (lf 11611218085) (lf 99135754527523827993837576) (lf 3490053) (lf 11611218085)))) (node (node (node (lf 1335443) (lf 127005338427555) (lf 14832771277) (lf 3244315)) (node (lf 9731940489) (lf 11879702695) (lf 14832853147) (lf 3490133)) (node (lf 84122774184073) (lf 35737953443865) (lf 127558852591782) (lf 1835104)) (node (lf 35736342749209) (lf 140200551833759) (lf 1007699) (lf 35736342749209))) (node (node (lf 13221798021) (lf 89464347826474012186542088) (lf 132505178546321) (lf 3522857)) (node (lf 84672462880915) (lf 97318524526761) (lf 1826911) (lf 3506533)) (node (lf 32437539397651) (lf 105015911211163) (lf 109412288176133265261609002) (lf 32437539397651)) (node (lf 123705863938201) (lf 869299194305118384) (lf 8523833403) (lf 123705863938201))) (node (node (lf 110512261177481) (lf 10994736874783114616866) (lf 103366625961301253300994070) (lf 3522871)) (node (lf 1237015) (lf 7084346957107568115856) (lf 123710025212121) (lf 3506547)) (node (lf 85837127663780156267462668) (lf 106115557187757) (lf 132507057627309) (lf 85837127663780156267462668)) (node (lf 93469629776035) (lf 56630687899719) (lf 925793) (lf 93469629776035))) (node (node (lf 95118293049477) (lf 97318390292645) (lf 6510288921) (lf 3375433)) (node (lf 963857191877664914) (lf 93696104730989123407855638) (lf 6913024035) (lf 102264782405656)) (node (lf 4228128799) (lf 69823216672799) (lf 1974385) (lf 4228128799)) (node (lf 774711505958748292) (lf 128107132035269) (lf 3178765) (lf 774711505958748292)))) (node (node (node (lf 1409392645) (lf 1035923583082487970) (lf 13758931085) (lf 3522845)) (node (lf 10805715081) (lf 16040452267) (lf 6510321741) (lf 3490135)) (node (lf 119309428007063) (lf 106115288719529) (lf 7047274537) (lf 119309428007063)) (node (lf 35736342700049) (lf 9371806279240076607646) (lf 679987) (lf 35736342700049))) (node (node (lf 40133852209157) (lf 128104447402149) (lf 679955) (lf 3391789)) (node (lf 1946329107) (lf 132503030849705) (lf 12913288357932669026334) (lf 3424615)) (node (lf 102814874558611) (lf 103366643761306) (lf 130857723322538) (lf 102814874558611)) (node (lf 106113677861009) (lf 869298094524989600) (lf 1711434935858593852) (lf 106113677861009))) (node (node (lf 900812294115631236) (lf 129205167038635) (lf 122060287959238) (lf 3506491)) (node (lf 47830836387863) (lf 3691405331) (lf 123709890961617) (lf 3187075)) (node (lf 121506840682651) (lf 103916399599773) (lf 131957301805228) (lf 121506840682651)) (node (lf 3020202019) (lf 127008023060679) (lf 3187075) (lf 3020202019))) (node (node (lf 918828891648401540) (lf 130303739125901) (lf 119311441666201) (lf 3539273)) (node (lf 18143619768341) (lf 105015777091735) (lf 1603338648525766692) (lf 1277980)) (node (lf 10805829787) (lf 140200686117051) (lf 132507057856721) (lf 10805829787)) (node (lf 30239724216359) (lf 8560226109437932765320) (lf 3211535) (lf 30239724216359)))) (node (node (node (lf 10000343173) (lf 57727112241189) (lf 8707854109071898083468) (lf 3457315)) (node (lf 14027071633) (lf 1450033) (lf 761933) (lf 3277151)) (node (lf 6789122479188201341064) (lf 12953526425) (lf 7047028777) (lf 6789122479188201341064)) (node (lf 88521357631641) (lf 4362592289) (lf 8523800631) (lf 88521357631641))) (node (node (lf 40134926082057) (lf 8560118009301034123428) (lf 6241689621) (lf 3178801)) (node (lf 86321931657363) (lf 132503030833321) (lf 123710025162911) (lf 3359083)) (node (lf 120409073868947) (lf 33539064438813) (lf 7315742765) (lf 120409073868947)) (node (lf 8264866511433774596240) (lf 598085) (lf 17114710238) (lf 8264866511433774596240))) (node (node (lf 24740957888517) (lf 1053937981860438178) (lf 122060220711062) (lf 3408193)) (node (lf 100615582834835) (lf 12416491669) (lf 1013431976714764448) (lf 3416479)) (node (lf 6936696433977169445004) (lf 1564735) (lf 132507192090855) (lf 6936696433977169445004)) (node (lf 3020201989) (lf 1646665) (lf 3285391) (lf 3020201989))) (node (node (lf 1433745) (lf 8707655931444491223180) (lf 123159866572952) (lf 3260747)) (node (lf 31337759285257) (lf 104465954168982) (lf 108203214782563847118798918) (lf 1409068)) (node (lf 10671579287) (lf 140200686117039) (lf 1085498367919587504) (lf 10671579287)) (node (lf 56628540203047) (lf 181426532859980) (lf 3326223) (lf 56628540203047))))) (node (node (node (node (lf 141839281831940) (lf 127005338443943) (lf 1679437) (lf 3473689)) (node (lf 5435957261) (lf 3154468903) (lf 6376087579) (lf 3391829)) (node (lf 84628054252200188107210760) (lf 35737953558569) (lf 130857454854342) (lf 139650862661696)) (node (lf 14966841503) (lf 140200551866543) (lf 974931) (lf 14966841503))) (node (node (lf 13221601413) (lf 57727649128457) (lf 132505178579089) (lf 3424553)) (node (lf 82814444134824463330082835) (lf 62125695672361) (lf 123160135155868) (lf 3391845)) (node (lf 7969822190145161560200) (lf 94905178124558541550665770) (lf 1925227) (lf 7969822190145161560200)) (node (lf 123708011454623) (lf 106115557171377) (lf 1007723) (lf 123708011454623))) (node (node (lf 110512261111941) (lf 32438613270563) (lf 1531274456746983444) (lf 3424567)) (node (lf 10268876933) (lf 132504104607913) (lf 1144036915530088606) (lf 3359091)) (node (lf 18143888236557) (lf 4362575901) (lf 7315497005) (lf 18143888236557)) (node (lf 11208532131) (lf 13691846853) (lf 1040497) (lf 11208532131))) (node (node (lf 95118293082253) (lf 90673421238059478307651620) (lf 53332287348761) (lf 3211591)) (node (lf 118209782145171) (lf 1499191) (lf 876643) (lf 3359103)) (node (lf 8117414157133615890572) (lf 34638576148511) (lf 140203907735727) (lf 8117414157133615890572)) (node (lf 95119098552453) (lf 99135754527527676485861384) (lf 3514795) (lf 95119098552453)))) (node (node (node (lf 10872832132) (lf 127005875298467) (lf 15906513101) (lf 3375389)) (node (lf 10805715085) (lf 12819243183) (lf 14967070875) (lf 3539285)) (node (lf 119307280507029) (lf 12953526455) (lf 130857387475110) (lf 1884262)) (node (lf 18143888220177) (lf 7084410014100092207262) (lf 1007667) (lf 18143888220177))) (node (node (lf 7231862348606289805445) (lf 89464347826477860678582280) (lf 132506252353681) (lf 3244331)) (node (lf 1220629) (lf 106114751783085) (lf 53332690034775) (lf 3539301)) (node (lf 50031738724379) (lf 104466222637226) (lf 16040960235) (lf 50031738724379)) (node (lf 106113677893777) (lf 869299194305118368) (lf 8255266875) (lf 106113677893777))) (node (node (lf 110512261243017) (lf 96218878664867) (lf 103367511432038939215151126) (lf 3359035)) (node (lf 30238247673875) (lf 8855301943827497287824) (lf 123710025212113) (lf 3539315)) (node (lf 85837127663781805736230924) (lf 106115557187741) (lf 131957302051020) (lf 85837127663781805736230924)) (node (lf 1351717) (lf 179226167279687) (lf 925761) (lf 1351717))) (node (node (lf 112711552835717) (lf 97318390292621) (lf 5973286937) (lf 3408201)) (node (lf 963870386419859607) (lf 93696104703966975552176150) (lf 7047241797) (lf 105563317338136)) (node (lf 6375612447) (lf 106115691405495) (lf 132507192107241) (lf 6375612447)) (node (lf 1368103) (lf 128107668906121) (lf 3195149) (lf 1368103)))) (node (node (node (lf 2483200005) (lf 1035927981531660455) (lf 15906611405) (lf 3178785)) (node (lf 11879456905) (lf 12819226791) (lf 794717) (lf 3539287)) (node (lf 88520954912905) (lf 106115288719513) (lf 57731273269289) (lf 88520954912905)) (node (lf 87046200935750735069642768) (lf 1581121) (lf 13651140118577370775602) (lf 87046200935750735069642768))) (node (node (lf 22541666230281) (lf 97318121824393) (lf 6107619411) (lf 3440941)) (node (lf 1946361877) (lf 132504104607919) (lf 123710025195735) (lf 3457383)) (node (lf 120409073885339) (lf 104466155389082) (lf 1941613) (lf 120409073885339)) (node (lf 123705863905425) (lf 1613893) (lf 2089087) (lf 123705863905425))) (node (node (lf 900812294652502148) (lf 102816082649251) (lf 999917878962077846) (lf 3522875)) (node (lf 47832447000599) (lf 3959840803) (lf 123709890961569) (lf 3219847)) (node (lf 121506572230805) (lf 12953559213) (lf 1957999) (lf 121506572230805)) (node (lf 24741763391493) (lf 14362935495) (lf 3195139) (lf 24741763391493))) (node (node (lf 918828892453707908) (lf 130303739076749) (lf 123709622395033) (lf 3162443)) (node (lf 13745439023113) (lf 105015642742935) (lf 1603340847549022244) (lf 131952670539816)) (node (lf 10805829783) (lf 106115691372719) (lf 132507057856689) (lf 10805829783)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 3244303) (lf 56628003282983)))) (node (node (node (lf 11074084997) (lf 57727649128487) (lf 1712209) (lf 3522851)) (node (lf 14027202705) (lf 26941189365801) (lf 761885) (lf 3318163)) (node (lf 7969714099905612644488) (lf 12416524441) (lf 132506789404873) (lf 7969714099905612644488)) (node (lf 106113677910173) (lf 96716463925156082222497824) (lf 7986798679) (lf 106113677910173))) (node (node (lf 92918464454789) (lf 8560118009301034123400) (lf 1531274456747098180) (lf 3211569)) (node (lf 10268876947) (lf 106114751766673) (lf 140202833862815) (lf 3391851)) (node (lf 981871590655615122) (lf 4094124077) (lf 925805) (lf 981871590655615122)) (node (lf 1335331) (lf 4899512325) (lf 17114710206) (lf 1335331))) (node (node (lf 9887797112474236461060) (lf 1053944579064422562) (lf 1777753) (lf 3440961)) (node (lf 118207768879251) (lf 1515685) (lf 1013431976714698912) (lf 3441021)) (node (lf 8117288054694580748428) (lf 35738356244535) (lf 140203907735787) (lf 8117288054694580748428)) (node (lf 95119098552483) (lf 44535120453641) (lf 3326211) (lf 95119098552483))) (node (node (lf 1433759) (lf 8707709976289488486540) (lf 1794139) (lf 3293515)) (node (lf 48930482233353) (lf 101167352037526) (lf 108203214782563847118798886) (lf 1490998)) (node (lf 12819095707) (lf 140200686117023) (lf 1085498367919390896) (lf 12819095707)) (node (lf 10847144912193109418018) (lf 1794253) (lf 3358995) (lf 10847144912193109418018))))) (node (node (node (node (lf 1204357) (lf 127005875314855) (lf 6241755205) (lf 3490073)) (node (lf 2214731785) (lf 7449468971) (lf 6107586587) (lf 3424597)) (node (lf 84628054252200188107194376) (lf 35737953558553) (lf 130857454854310) (lf 1638472)) (node (lf 1318945) (lf 140200551866527) (lf 974899) (lf 1318945))) (node (node (lf 11074183301) (lf 89462576903014139050622984) (lf 132506252353737) (lf 3457321)) (node (lf 10134659219) (lf 91882494582086001678942224) (lf 121510666272924) (lf 3424613)) (node (lf 1269787) (lf 94905178124558541550665754) (lf 7449960491) (lf 1269787)) (node (lf 88521223381137) (lf 106115557171361) (lf 1007707) (lf 88521223381137))) (node (node (lf 92919001391241) (lf 58827831877675) (lf 1761367) (lf 3473719)) (node (lf 10537312389) (lf 132503030800529) (lf 1843297) (lf 3391859)) (node (lf 18143888187405) (lf 4094009373) (lf 7315497005) (lf 18143888187405)) (node (lf 11476967587) (lf 13691822212) (lf 1040481) (lf 11476967587))) (node (node (lf 112710479126669) (lf 90673421238059478307651596) (lf 48934106505241) (lf 3227975)) (node (lf 118209782210711) (lf 93694038668630720082395158) (lf 811043) (lf 3383707)) (node (lf 1302559) (lf 69823216705591) (lf 140203773485287) (lf 1302559)) (node (lf 11342749829) (lf 114912455614661) (lf 3547567) (lf 11342749829)))) (node (node (node (lf 1089541) (lf 127005875364007) (lf 14832738501) (lf 3440925)) (node (lf 11879456909) (lf 11745452199) (lf 1810525) (lf 3359063)) (node (lf 88520954929289) (lf 12416639145) (lf 1908841) (lf 1966192)) (node (lf 35736342732825) (lf 9371810785588751483038) (lf 811091) (lf 35736342732825))) (node (node (lf 1122313) (lf 89464347826477860678565896) (lf 712787) (lf 3309867)) (node (lf 15944596496403) (lf 132503030849709) (lf 69825498701911) (lf 3359079)) (node (lf 10404368998033204142098) (lf 104466222637210) (lf 15906726059) (lf 10404368998033204142098)) (node (lf 123705863938193) (lf 869299194305052832) (lf 893021) (lf 123705863938193))) (node (node (lf 756688309946753156) (lf 102816082665643) (lf 103367511405016791359471638) (lf 3391803)) (node (lf 47830433718291) (lf 3959873587) (lf 123710025212065) (lf 3252619)) (node (lf 88521223397525) (lf 12685107373) (lf 131957302050988) (lf 88521223397525)) (node (lf 24741763391523) (lf 179227241021511) (lf 794689) (lf 24741763391523))) (node (node (lf 112711552966797) (lf 103915460059301) (lf 123709622509769) (lf 3457353)) (node (lf 963870386419851410) (lf 93696104730989123407757334) (lf 1603340847951921220) (lf 1245208)) (node (lf 6375596059) (lf 106115691405487) (lf 132507192107217) (lf 6375596059)) (node (lf 30239321546787) (lf 8560262142083443769540) (lf 3244301) (lf 30239321546787)))) (node (node (node (lf 78582687194285503361908741) (lf 1035927981531652258) (lf 14832738445) (lf 3277089)) (node (lf 14026940553) (lf 16040452263) (lf 6510321693) (lf 3162463)) (node (lf 119309428072601) (lf 101717107875993) (lf 7584161865) (lf 119309428072601)) (node (lf 87046201075363972919820304) (lf 4362592317) (lf 8523800679) (lf 87046201075363972919820304))) (node (node (lf 40133852274697) (lf 97318121808009) (lf 5839151123) (lf 3457325)) (node (lf 1677893637) (lf 106114751766697) (lf 140202833862875) (lf 3506535)) (node (lf 102815008776339) (lf 1548349) (lf 893035) (lf 102815008776339)) (node (lf 123708011454617) (lf 5167980613) (lf 115457101795695841518534718) (lf 123708011454617))) (node (node (lf 1155085) (lf 129205167055019) (lf 122060287959190) (lf 3350935)) (node (lf 47832446984211) (lf 3959840787) (lf 123709890896033) (lf 3375485)) (node (lf 121506572230797) (lf 12953559197) (lf 69826438291503) (lf 121506572230797)) (node (lf 3020234789) (lf 15436677319) (lf 3227907) (lf 3020234789))) (node (node (lf 148437157003280) (lf 6936768500368374268044) (lf 123159866687688) (lf 3195211)) (node (lf 18143619768329) (lf 855785096552431766) (lf 1603340847951675428) (lf 1376296)) (node (lf 12819112095) (lf 106115691372703) (lf 132507057660081) (lf 12819112095)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 3260687) (lf 56628540153895)))) (node (node (node (lf 13221568645) (lf 57728185999399) (lf 12396716473473078755344) (lf 3227943)) (node (lf 7674638256168252833928) (lf 35737416622121) (lf 123709890977949) (lf 3490145)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 132506789404841) (lf 7969822190145161576596)) (node (lf 123705863954589) (lf 106115691421873) (lf 7986798647) (lf 123705863954589))) (node (node (lf 110510650499205) (lf 8560118009301034107016) (lf 1531274456747098132) (lf 3309873)) (node (lf 10537312403) (lf 132504104607917) (lf 140202699612375) (lf 3285391)) (node (lf 981886983952629915) (lf 4094124061) (lf 7584194605) (lf 981886983952629915)) (node (lf 2617548835) (lf 630853) (lf 17114579134) (lf 2617548835))) (node (node (lf 9887797121270329483268) (lf 1417261) (lf 5973401673) (lf 3522881)) (node (lf 100615985504407) (lf 1515669) (lf 1013431976446263456) (lf 3473789)) (node (lf 8117414157133615939732) (lf 35738356244527) (lf 132507192090799) (lf 8117414157133615939732)) (node (lf 11342749859) (lf 57729259986953) (lf 3350935) (lf 11342749859))) (node (node (lf 11678236816) (lf 8707709974640019669132) (lf 6376104027) (lf 3342667)) (node (lf 84628054144109948558278664) (lf 855785096552431766) (lf 108203214755541699262988326) (lf 117660227125306)) (node (lf 14966579355) (lf 105015911309487) (lf 1085498367650955440) (lf 14966579355)) (node (lf 100616656707747) (lf 1925325) (lf 3375385) (lf 100616656707747))))))
set_option maxRecDepth 524288 in
private def p2262228 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xba236ac5670a091b4e0bd80a901dd1b461a9806504ed1b3e21684e08d9b10b42c0466986a619a2365c36d06960c541d4863b01be0bea364c7fb08051b1e024842b013d1b0e139827100591af634b832e870304c41c083308d770e0c196469d86960ab415e869c8d6b139430546a189ce182a34ec75700fe04c4198469782760032349c3530fe50dfe1a9837e8caf168440640058cae00121fdc69d07f501de34e80768c3f1b3c30f46678d9e199a33bc6d50ced175636a85d48bdb1b542f646638da61a5a330c6d30cc5070e33081c28c57198431546398cc218e230cc6d10c3117f636d85fc8bf31b6c2fc464f8db6193a00bc6a1002d19f635086928ce31a8433845e38d86178a337c6c30d691876361866e8a571b9c29545f58dce17d2052c6e70149165636585948c371b342ca46198d9216522fec6c70b2914ae35d852a8bf31af429543fb8cfa0fea0e1c61d038517d630c81c28bc7186c0e140a58bfa029203bc5f900ed17762fa8076802f178c00b40058bba0012391c33b0e451d8e18b87628f5311a43d447298a261ca2406c46110191f4629087d08efb0b3c3be4531852614c2407c4e309f9203621780d5089917de2fb80768dff035437f45d58baa0012405c03d047120261dd83e2900f07dc11546558cc21952326c6e70c991d4e04c87528e6b039417d460b8dce1cd2157c2c1055e01fa2ebc251065904be09780050bae182a402c0470fae049420b802100e9200e07382fa9003105420b827c8fff038c22a47fd809a04923fdc25306591fe62ae85bc8fef102c20a857c8feb04f41974439887210f22f8c0770be21b4c30a46bf80f601e41c945f78d7e17da398c2bf035a1cc23f9c48b065d1cc621587308fe3152c2be47ef8a3a15842bf47ed8286129a3f5c31f076510e62c7843909e51fa6217843e8fcf10bc39e476385f60be406f87628fcb036c08d47e38afe160420a852d08051f860c0807e8fbf103c20583ee8fbb0ddc1ba807e8fb70d6c3cc474f85861d3a1c5c389071601fa3ecc0e302451f5e023809e895310bc22744a589520ff425245318a62096a3eac1dd04a209da3e9c25103951f46163804b047912b62b0851d0a0d10d621a84ad08911f3e06a81028f9b032c22747cb819a040a3e4c5610a090bde18982f6822b024c00d811500a11f1e18c82e28cff19fc1fd47c589c6144c3cb87b509e11d4617e82fb052a1d423e1c20305f11f061ab82e28f7f16342c885b30c1213c2274c4e909d61c6a3dec495087d1eee2c5843e8f73034406685ee8eff07b417e474987761d2239ec5b30efe10fa38bc1ff0e791b7e06a85a105d51aa61e584fe8c770af4156807e8c4f18ec03b46098dbe1aa2301c6d10c05179e2f386088be717cc03b45e98bd2168406a87168bc3178431347b7840e0be2312c6d10c491ea605a87a88e6f039417e46798cf20fea342c7370d091ed635286228e93138c27746c589c610bc2ce84410e921a0c37386c48f6713cc2c784408f5f11a43d744c9895613223d8c3bb0e991ebe1dd84448f5b038c17d47a983221ea23d5c46d0f5300ec08347a781c60c5c17d410f821e08e23d2c5210b0119ee0ff82f88bb70fec2ed867a8f4701bc14047a183e60d8c174479f851e072412e46078d42181a3cec5b30b1213c23cdc0e305f91e662cf81f705d11e5e28981f704511e560fb851504551a3e373868e8f270db4197479183660b0c18f83b08f1f026403f478d8ab614123c5c0df00fd1e2639286d685670acc03f478787a614123c2c2c9056a01fa33ac42b00fd174e2e9867507f51e0e217844c8f0316ac192477f8dba1a1e36886868efb166c1b382ea86ff0dfc03f813107020cba1bfc24f06fd1dee14a823c8cef19dc1fd4779859e0d741934611869e0cba1bfc37f065917962f286108eef0e141c3807e8eeb12e42df477383ba08e23b8c25106651d5e1b787568edf05cc3b6c32f06661d7e0bb875e8ed70aac03f476987060bea3b3c37b06fa01fa0e2c23d038a08fa3b2c36d05f51d8e101807e8ec3094413c475f852201fa3aec1e3057608fa3adc38b05f51c9e39384fe8c1f1a1c368860e8dbf1b0c36f475983fe0bf23abc37100fd1d5635486c30d110bde10182f68ea70a343a8c17700fd0bde1ba82f68c27179c30946378dbe1b0c31b474f856201fa352c6db0d491d1e2a182690e8e13da3a6c42f088118ce36d86328e970adc0f1831904711d2621785948e8f18d4353c6d10d4d1d1618e86f68e870b142bf474182fe04f2320c6410dce17fa39fc07707f617cc36a86768e7b0be417e818101d51a7e350869e8d671b44359464b8bce192a372c6e70dc91cee37486458da2191239cc2070a151cde36d86008e6b1b142ca473382620cba334c065050117ee33485df80ee177c2fd473180ca027a397c2c7008e08f2345c5e50d15071e140827d038e097236cc6db0db11cb621684dc8e570c641d547298b3e138c0eb81f709e213f4393c6a30d5f1b9c35747258dce19020f5c007001607aa391c14d0292016c09581290bdf001403b85d50daa17ca02fc14d0292017c09585ef0bb300142ebc5d90bad1c8636186a88e3f0e7432fc5e70cbd1c7636d86848e3700141fd85d70d9e19e238cc42d058e15fa38bc64105d518ee2f886d30c751c561a9832b04f9067e0d7819f00fd1c4e226859305d5) (q (ReplayFast.packedGroup 6 0xe461c885d6925718ac116492984a208340f081ca8e0b17342e28704924f10540b049258b22160c174492383c209fa490c35304a209d434e81e104ed09d61a982750bad1f4e10087d2923f1f543b5c2b90ed5247613e82770a6a073427846f98a7a1c3a37ac6f50b8a1be21bfc3d50a1909d6128877106a601bc03284030eae1ddc199817d06fe0e44469829904ea14ca36dc3670db51dc61a981350ee1246e05b863e8af70dbc198440d8afe10342bd49198a961524201491784860ca248ac4950889095e1b782570659244e1d983ad05921d9a488c543121f0eec438490d826a0cba3f0c52f065917c61d983ad051a02543f041958be20652320c64105d51f4e0ee87d28dcf146c373490b84a615242ad853291c70c7c023811a913b0c4c4714553816a2272052c0b10149153e2a783ff0aa5224e2c7889290230c2440846bd8b3a1af2389c5a10e2523162cf88c48e2f002c38b44eb85aa13aa052c2d30149202e15c880a8e9314443a4476f80f21dba3c3c51d0f0d24260e48212920f1b7c482c64b0c35227624e889c9137122426244ff89c610bc1e5845f077613fc45a84408d7b117c1e5842f09c614441dd84f30d461aac34786710d16113c1f18441019600bc05681208c1318ac114446584a60cca20dc0d508ca226a148c6090b6509c603c804701de048a137c4e30a2213c2135c063000e00ac00e826f04d609c4197809f0836054c09e413b8276002c00384010d7a0a44199490387761102480c36d05f1202e0f2880a91ff1f74401807e8c3b187421e42c3858600f411f48fd8402141a40fc511103d23ee36c85b291f30d4c09981628d53144427186a891ef0bf40c082f88b2b19f42ca48f5885e127405a873c91e719f435548718b661b7434386a710e123c6101838905f123be11d801d047923b615c803d01d7079411f40a9815203aa475c1df03ce0032474c411078d239e1a688cb07510a46148825a91cb0db41d548e386f20be41d88203119523861bd88be91bf0d6417148dd809a08fa0bdc04b047d03ae0bd80ea8cf319e412485dc91b712dc2df48d98ab6143246bc20d05f9007e00f83c691ab12743f4417382e61e3a469c291052a072a468c33b064d233e0f6823890b3139442c42ff81be0bfa465c1ad11951e1e2ad8786919b0b1418c823a8d03156c28346618cc21a02465c19d00fd105e0af815b082e01ca33ac7ef118e19d2464c4b90b75231e2b085bb030a16f2462c79903ee164427e48c381be1d6a460c5890b6522fe2b285bc917b1b6438e843d0b17162c2d948bb830e041a45cc699096522de29b81d10e3520be05880b70ba90f86277882f07c122d6337868890fb12ac43e48b382ea0bea458c5370e7d187630e83e488a3226422848af881e0f1a456c125014e03ba455c895071922a60d688a785860eca452c2ed0c82040a451c71d0d21228615087f0913f13bc3aa843c913b063c21f86850201209e226882702011c5e18787169137064408048998cfa1ada43ec87d0b75225e30c86dc912b0a5414b85bc91271614217843309fe175433283cc9123108420d488d851e2232447c133065d21be36f886f0cad22360e4825a85670b1c159488b876a0fc2444c42707f1221e3378646910b0cdc1d74883862a1f743c5c2f905f6083c3c548658a722192440c31105f917be06980cf0bdd14fe0eb82a50a7e1f1243fc2d105a617523f8c1d70f89109616084250fe11fe61c187f88f2b0c243ca487d8aaa13ea3cac03b0a2a167c0fb87950ff60bb411681d510f70a8c3dc4879857e0d541d948778a8620b243ac685020521ce1dd851b10e313bc2c7843c90c30d54430486f8cfa19223a6c4610e99187630e86888fd311843f4486d825206240a4486b86ca0d8c2ee48698dba1a1c22248678dba1a1c21e486589ca20b2431c06502c9157e2af857c86430c841714861875a0ecc15e87668bfb0b5427385fc85af0b5c21985fc90bf05a4081485d89ca13ba3d0c2cf0f41216e2ae85ba90b319e427385d890af032c1e4845a90ab14743d9c20d0a0d18fe352871d078607643d942a98c7e0aa2429c431087921461ab83550de120e62738838909f0c343d7c3b30f5e0eb2408c2e910220baa426c1930bb9212e25c872d07161702424c03103b208ba0dfc22f037e08b2133c52704950176132826703aa0172423c30d06f20be2422c30d10870de417d4841854608ba41fc035031a041a41ec42709b920ee14d83ae9073074427846a18cfe001416a86a0906f19dc203c43f080e110241ac43108fe10fa0cbc5f1032d20ce22083c30ba920c60f482e28f5f0ddc3c245998b321c222f5c07d00f20b322e9c26904ca017412385d30bd51ea605a84970f5e1ea2417c6a50cd91ebe300871d0f5d20b60eb84f090570be417e81811053029c07548278d1e17fa412c71d0889208e14a82128cc70eec279461581aa10bc23083090c86192438e86070cfa10fc08181010cae11fc01a816d032e12cc33186148ccf177433383ce9043167c0fb8513103f138c27f44eb848a13ac2fa481d806208aa40dc5550e51029621980cd01492066151805904d1205e06380bf0019202628d8808902b05940b080bf028120460f988109027090c2f7481183de1ee21dec3bd08892036324867d089d1fee0f781cf045517ee2fd83d08dcf075c11746db8b36) (ReplayFast.packedGroup 6 0x19c0ae425586b2050c37b825503c60c3c05f82e2829f1c3c2df85bd11b612f40a743358566260212ac6f713061c5c187897905c505560728996829f15942ae819f00fe100c25080671029031e2e4871107360e5c1cc85cd0b9e0d6c0638155069e053a0e4c48d0e81053e379870b0e1e053c4b48127085e118419a85530196035437e893b0ff222320aac32f024e053e379870b016a12744b481490c1e1fa2063c35b0286031c12f86c2818f031c1a8832f02620cb448681430e1614c412a82590806067c03f84a1129d031e1a8832f02620cb444780ad018e05540a780f10e160034387877512d2072412a807f0e5a02a42178461095624ec3e686fc83d30cb412985d7065e04c4447890d001a100c0f489ab8b961c3a0f4c54b03d12636371863903ae0992183c3070df925a63ba87088a63267c19685310b79253625586568f9b03542d088268cd325dc33446c392d21c2a334c6f1129a1f3437d86f30572223c16e8275121a0cb4006866904a600f436184110805253637886fb129a1bca4c4c2d5048a1e024c0c04b013d254e1878988916f214c42c84f3116e13ba47cc0bf11f226344c041e980d607a44a949a5863a14844d248538922214a4d4c5210afd269e20a84a6934b01343ae47ad86221eb20fcc2e905d607ec0fc87b89347049c0a449a188ba11bc32080d50e11267e1a886f28107020c0a646f186a20d3c37845478a5e0cca29dc5470a7619fa4b4c6fb0de625dc4b4402b80560032482c4e3120a1e624cec49f080525fe2a084ee92fb0c4437d834f12fe25f24cdc50f09c613ea4ccc30f0f6d265e18782fa8c830c1c3208984932311bc1eb426b87fa09aa2f5c59d0bd5203e2cf880e84d701e4135496986a625a2483c5a1120d22662ce889888a3167422840538302014a2f5c5110bd526061a9899092fb0c444c0480f8a26203a4b0c5a112c113fe2ce84fe92cb0d4c4b248e3862225f23e9c59d0fa51aa62ce86a882430c440904761869e1d823b8c1b311c51b6e1aa86da851f0a3c3b8498b8b1e110a073c0e700fd26160c780b5020125a613a890d065a223c1278253001a067c201806b13151f3637983510df625dc4b447b1863a26123bfc42f0f621a0c316c3cb0d1e1f343bf41938316064a143c45f0f61099e2ec812f0c5a0ca41438266932b032c37a49938c02040a426c18b10992646099896502bd263e01d822c931b01943b64965893e12844b2472783ea1c9a4c5c4a102c9262629082b302f6080c11d417b8a420acc0bd807e928319ec4a0481f860a1bda3bfc6af0efe207a4acc9590e19261e0f481e1001926160f188de8fa710bc22f87d289ff144427f47f588021fd244cc45f079612a444c8500930723ac37b498192fa0b8c06282f9065a0724006497f8df607a40f0800d12fb036c17d4193832617ca412c8250c0125ee18586ee92f3205c37949778df625cc3794031816e00c24bac0e508ad25ce13a8816844f03dc113497191ee0acc11c496f85421b9a018c031020d189e31382a692db0efc22248df8186237a4b5c4a90cca0f3a4b4c1e305c520c619688310665259e341843c906305f409e4455818a20c2070c0e108a9259609984650805203e0fb880e92c707dc35d476183c21d824aec1d912b925860fb86a8860b1c0c18286fc92bf145438349238d121624491495d878613ca4adc66d07c5118e2888706824302f406d812088a31aa423183cb08a1256618880e3089e235c4a8495789c6144c43b444f81c610de090811f01261d42050c4370142113a0eec1dd0ed608e24aac2030471202e1f981e711d1066e0cd880a9047208c4404953855e0a02484c32d05f20a3c4844195810e065208bc11706020724196411786020cb414782128223044408b405380f205dc08d801d803a014a4a8c0bd018a00320d3c13302b5045e08b81a70ea116662cc8710929f019c0b2494d865a0cbc127813100fd252e24885d2881b103420149498592160200cc0190235251e0d981a100fd246648c86fa928b047c09280e1008e01fa405c1a700fd02ee0d3811b018202ec00647558b0a160c277875508851dce40582b90ee600323b1c38b0ec51e2e1c5878a9287012403f49418e6a003249fc51f0ac2142249ec7090b3a1c3249dc383060124e623784de926f158446449358ac214742bc49338a3a1f22498c38b0b7e16f4260892f8aca01fa0b8c3d708a504160b8810492531584283492780de09dc400802702c9248e39084ee813b025c04e823c92431464278491f88da1c1a3e9c3cb08911dc60e482108e4f20bc2f9470581b60bf237ac1f705cd1b6e0f187c68d770b3c36d469d84be15422f5c4e307961c9c3a440cd85a6033417643818c9e190a13ac35304a209d434e8381065a0e1c382870f12420e462e6870287030e0449489210fa61a741a9825104ea078413b827f0396152c14585eb07210e061a9825104ea1a7437a83810d761c16157854b04f91aee1a982510dea1aec49087050e1d1bd634e835304a209d4491892f0dea1d4c3b881dd123e09fc09889268deb09443ea827d0a961bd2497c3530bad248e10c877186a6094413a81e104ee072c14582148d3b0d4c1288275124609d4128835303c209dc34e87030ee2100c2a4892d8b9a1c3a37ac1e104a2072c46982150d761bd2177c68b0c510b9e177858705cd))) (q (q (ReplayFast.packedGroup 6 0x17f4393822c81a7196432e868f0c4a113407a81be819f06bc03d82550dee1bec19a85310a86123c48787068153143c28987190ded004601b80b50de606bc056807900f61c24230842f0b7a157420180a900ce128417d82d902c9001638684e3006624f40c986fd006e01ec040870908c210bc002885b0b7e03a41c186f30e02063c24e861f0b521cf4341868d0a86150430585e70c260b5408380110299001638684e3006624f40c986fd006e01e403d870908c210bc2b584b7000a15542ae85b9080602a417d830105b20c3c0f681170dee053c28986f309fa22d430f400580661c2438684ab07361c1c25b84e3127a064c37e8037085a0204230842f018e16f41c187010b5214c437b851306be033c2a98783104e1a54348818b0caa1c7435285fd05ae246c3f4840712ae00142ec84910b5e099c33f86790bf1033e28980c704260e740c780f7019e1a343158849037d033e06980cf0a2616a4230842f0fd21d342038491078606fc31086230c9a1a842fe812f0bde092419441bf837e08b40fa85ee8427034c06785130b52138c230842f0cb2196c32686af0e3a1a942fe891b0c3e1fa44ab85ef092207d413384fc832700cc3848461098e031c2e4860902de03543798701042612ac32b86950c960b9c0f6819303f71c342b084ad06fd064e0198709018e118430486f30b92131c0b78701042612ac43782d1085e195c348871d05a6112c31e80d50d2a192c17386d90cbe12f402f81af00f602042c6856b01e2064c05b85d90dea07ec37b884d066a0e7424782a7044b150c2d9421390b616ec2df856501d21dda0c9c5a101aa118421780c70cae21bc41386950d220b4c168864b0e3a112c17381fb0325017e03f8777117d00ce496848d00661dd41c188c90aca155425c885b126e031c38687011262138c040842d01d21bcc0c780b504261174236897508a6115c26f84d90e0e0f2417982f50ea6024c04687d10dee144c112805f0542183c4ab405f8b0e127438085a90df6261c02f85350a82097202fc49d0b5216cc3aa86e30dba0efc1e186130d4e20e402f42258a26127405a818f0b52138c063839709f6100c35c86b108fa197c30986d9073a053443685b3053e102445842138972216c4648565126203a4379849d126e1c3427185550eea084c237845308ae0f2406582f305ea26142a987d10bfe161437b86af0a2613ea109c0b507ae1c1c22d83bb0196101422240e9833e0d444ce872c806724b42e7870b006624dc46482130aaa12e4063849d0dfa1c3437b880f044a1ae422e864b132a115a019c5cf0e1623242b280f1126e084c3ba84b90ad6111c019845d08da115c3838181084e1484159807f01d21604025800711d22222019c6fd073200ca109c8c90eea15942758213033e1bca275c56509720f5c22d818100fe13ac37946318c02189e38e861f816a2352307c71f0d5902762b0851f056602742bf45e588561e92202c6851309097613d824104ba0c940de86510ca61a9c2f2895d00bd0e5e2d4849d016a063c06383fd081e1f8c1f8852107921bdc4cd86b90d62197c30986d9073a21b420285b3053e04b429b83968a07140c22d40118022017a281c99108ad089638680b5031e031c281843f0d061a3439286af0cbe179c462839d044a041a019c7090dfa1c04167849d0e1e02d40c780c7072a25a446489370aca1c34281838d0b3e10fc0bb86830d1a084c39285e70e0e00cc083439987321c24304c42f01aa154a1ccc219093a1c3c05a818f018e111c3ba88c9126e1ddc2aa870d0102167c2818553087e0344341868d0e4a1abc32f85e70c260e74083814d0c12189c00881fb03f224941cc887f0cc9182624e80b5087e1a0c392859f0102150c39e858d00b607e2281c70d0b3e12e406385930a0619041eb80cb1342115a281c0c70b26116c0658640866b140c25b84bd00fe0acc21686cf08f214c429083350aba1b34301c4190805124e249896c8bc712ac437452782ee0e32274c4e909fa149c2f145ed80960fca2acc84b08f21b3c01b4213884e12e449c40378716084a019c037006607e2294c13312ca23e20b7c5a102dd12ce3cc8887104105be2d48461085e035416782eb10de241c321864f0e3a0c940b78326889720bc41941fd88c2150c0eb8031031610bc15086dd0db2263435382450486255c42686670c3e07f41134031854216a4063839d0cb61b642d9849b006101760c58543054216a40c985df0e7e17b436084e5048e017431886350a561a9c4ab855880630a842d480c7073a196c32e86330db2180c018894b0b65089e3488623044e112a1afc29b06be0a842be8485880607062a486fa82df12140b78529038212cc34c882f106d14c629087188a0720f423c84da89d7067c396849f06a21574201448d8b9e1c2a202c18f016a05221efc431087d07c60e781f109d50e6e14388a30fa50e6628184fd07be0f321cbc403080a1cfa1b0c51312ae075c30486ac86bf0a6c150857d0a961bea1a8c19f09421cb2109c5bf0b7a12f449740c78b921c44063870106ba0d841af835b0b9e17341cc839b0dfa1c2c387877511b625a42df85bd085e118425584bd0ac215942ae870d127a01fc20180810be602a418082fb061e1bdc10981bd105e209c2f780310a2618fc30040a980fe03c406580a91052154c379819f0942) (ReplayFast.packedGroup 6 0x1c2a0dcc1b90e15068e0d1870a834b069438544b5896a1c2a24fc49f0e15135626a870a836f06dc385447188e21c2a237c46f0e1511d623a870a89a3134438544d789ae1c2a269c4d30e1510b6216870a885310a43854427884e1c2a267c4cf0e151336266870a897712ec38544bd897a1c2a25bc4b70e1512e625c870a8847108c38544a189421c2a0d5c1ab0e15132e265870a836306c438545ed86a20a7a0fec34b03f916be210841a8ab70c6c22a42f7857e0c6c2ad410f928e080c08782f68b1b0eec221858f037d162e15b83550e55161e18c83b2805b00b43b6815e8af7036c3b44569808e1d8a2b3c52111b909ee3cf827a8387138c2a1833d0b5212742b3887112221cf42d984f90d620f0c3718893048a074c0e145678db21c741a3849d0a0508060ef8201060223322b1c201006d1586004800b01921f1a2adc913075606cc3b343df91c20ef43c283de8ab30c443b887dd05f5123610383130fa21f74246455384ce16f22a8c3bb0a3613dc35586a70d161b742c584428a9f0c244b14531893a24421bac375034306843c2419386a2064a294c2670b75148e3ab832e86eb14741d58375128d147e3ee83b08a3b0c543d745178796167425488f30e9114361d6828b02ea1e3a285c461095107f60fe818f034218ea284c00b04a209d4418440b84be153a1a9c28b0421062e19d818a84d70d4c205841500d604c40a9863b124e0a0438a824f04d601fa283c521085617b2282c4ab0b6d140e3dd85b289f316342c9873c806313e401841e989f207a2069c0d30e1900de01b870c89fb24a4386405d80ba1c3227dc78d0e1913ae47e870c895b2664386448d8f6e1c3223dc4f91211116646b870c889b1e2c386444b89f224f220dc9350e19104e499870c8813242c386440591b21c321efc6750e190f663e4870c87af1e1c38643d38d021c321dec8c70e190e6e441870c8733215438643978daa1c321bfc7ef0e190d7e39c870c8417082c386420f841e1c32102c2050e190806100870c841b0834386435187a61c3219ac5630e190ca62b3870c8643156c3864207840e1c32180c51f0e190bce27c852285df1474386421589f2085210bc4f9042d0b5e286870c85a7142438642a78a0e1c3214fc50b0e190a46282870c84cf1584386425d89f20f6212cc4f90ad1095627c83d68493248c21e422d89220f7a113c03b100d084e23987d883fb0ecc1d682bd0ead04f61a68189035a232c3ab813c83130eb41d9815185921d5a07dc8cb01f6093c0a8827c814b04ac05240d181a2062408041c988be244209ec2b50755039e27381ef048a17d2019c3b3075a0ddc3a7403185f6039c401874f075206e433d87350f260cb43fa813d0392096c1fe803100660a020fac0bd0fc907a6188800b01b6208c17d41cf88d224420dfc53d0a2e13ba0d7c6a50db21e720cfc1cf03aa1c6a012c02508260f1a0c9c0dd08b1058e0b18956831f0ecc1d581b30ead062e2d583270f0204a4095881282ff0f2c259417183660eca072c0e502c7150c148415d91f6190a08bc4e303ee045a0a7c0b7077904be28a898e822f186c32582ec80bf1ddc02f85bf02fe0cba07bc63101ed041e44b85b2820b10ac2bf40ff8eae1f8207dc3531196093c2bd40f985f21f441c540f7816a106a07ac259065903ce1fe84010aa103a605e811a81cb146c43b40d38a3e1f22067c51b0542075c2a186e7018f1ed427b40a986b2218a04ec30d05f102660b5810480bb081c49f40058b920014388403d84060e2418040378ac2147c283403382f61532016c163011a057a002c395000a0cdc1a283430de61bec19c8701006625cc078802d0642261c294848c80670e0c0f486c2805b00141a286f306721c041a186fb12e60cdc0f18669070a1ddc03282b90da20cac0ad819f0919004601e81e5005900162e48711125a0014008848c806311ec0b84011860e0c0c18586f711e200dc03c842d002200c43868207013900c6230842f088e0c0c27c859d07b200c438383cb0a220eec3bf862d01f619ac1f14031858e01e40bd804b0bca148440540118dee00dc16388f112d21c2425c89370a06216c07480cb01ca0bd437989830fa2063c05a849d04721c1c017846d0776209407f4005925a123401980f10e1210bc23081930dfa00dc21680050ac216ec2de84b707061c042d48011016a1bcc0d780310a1e147406783d50e0e15641af850d077600ec24781ed045a0bbc21e4031802202dc05a81930dfa00142b085bd07061c042d485bb095600dc2168079010200cc3848461085e1f2428385790afe1c641e483d503da14d414d82af0dee0f6c37d81fd03ae16cc01884910936089c31985d2802300142b085bb096e064c37e8037085a00cc38480110a1e147c28e86f707aa1c1c1af850d050e00ec0f6892b0d1900460c986fd000a15842de83830e0216a42dd84ab006e10b403c808100661c24230842f0ad6031c2e487c90a0e1ecc2bc857f0e320f240f6853505360264157808f0dee1cf437d848f0922127424d81d70de625e4018815d044e0174093864f122d00160c986fd006e01ec00280b50de6004442d80e88023001405a86f3016e1c34019893d03261bf401b842d01021c24230842f018e03c425584b7002216e41c187010b5202a4067835f01a60e740c580f901e61e0c34a86910c56)) (q (ReplayFast.packedGroup 6 0x1f7406582ff0e0e1f4407c401b8142211c38886f7062600f400586ef047608e428785a300a2006c36d82e30f821bec19b86f3013a05ec3ee804b0e0d006e18988170036032439b882a824312ac26f405181421bdc01e800b00120c4c11c823b108e1bbc0ef890100a21c0409086fb067a05641ab86f30df61c1c38885a30a1e05ee236853082b30c4c454856082430c4c1aa88a903b900f600586ef007a1bdc09087110e9e0c4c4218377030616fa090c2c501f3171438740a18016017601e86ee802b002c3778015007b001438140158dee005425683790e55005637b870f0602081c18788f7056608ec4c18737002a1c0c2e4871100ba03e41ea4015860212341af400b8dee00f4387800b040e0c04090400b8dee00f4387800b0e0e14840908203078a111c12e810f0e06172438883171186254c159807f03ce10ac28388e90b01002e37b800b007a005438783c5088e112c37d810f0e061724388831707b611a41e5815903da080c35486b10d6e1a9433e843511860acc03f804708ee12a42f582b101421a620acc6f7062e043c38185c90e221c1401e870f0ec6011c4c18970802b1c3c1e2844704ba112c08787030b921c4418b80e90e0e00543b182fd008e0b1c21680cb12e205640e6845d05fd048608787030b921c4418b872f0ec503a629083f6802b07b41e2844708961bec08787030b921c4418b83cb0d521ac435b871d0d4a19f43b182c7085a056422e842f0bd60eec14382b10fa6151429c843d014200540e9847f0e3500f607486f6802324b4381400b8dee0c5c005803d001a0794008812101d21c3a090c2bb0acd03a6087839080231c1c0f2804100220c5c155819b0de60f14217845f077603a411c81ed040e1aa4358871d093a10f2074c10f0e06172438883170a3d00f637b803d078a111c08787030b921c440088763036a011c23b8120807b1bdc0f186f7021e1c0c2e487110ec6004406d803d036a0c5c3ad817b0ba21c3a008c00b021e1c0c2e48711062e004406d8763008e03a2005c10f0e06172438883170ad2002a008c00d07d600340f28041021e1c0c2e48711062e1d8c3b982b908aa00441a7827a87d7043c38185c90e221d8c18b82b900c623b43eb83eb0021002e00581ff0ee61d8a393c3d505ad113e1888471089d198e17a829500fe250c3314437862210da35ec311118613fe2e4871089531af427f81cd119d05660da8047013e0494254815909c1101e20388350cee22e21fbc04d08ea0fda2f7c12d02521cfa1e2c3c50b9e17ba1e2c3c50e12038c18b84710f36080c10387270ea201fc1cf818504aa1ffa393c0470cc706d409143c58f4e1c2213dc27b078917be087870284f70ffc208806904f50046062806300210d7e1ea835e8ab311c42f742ab8556255228fc8c30ed503ae02080ea89532014270410f8432043c2ac898285ff0f2c25488f30563138c2888662821f0c5c08782ff03fe0ac428f89510235062e4c4818a8a3f0bfc0878317008e08d428f439f809a11d409142b185fe080c15842ff821e00cc18b87270e9e0e7c17f42b181be0bd43c8807e821f0ac4087472b8b8a1c42393c3170472043c023851e8e3f06d40d1807e8e3316ec2df838b0eee0a642934429836a10a426f4579827a0d3427d83d5084e15e42bf83a10fc11c5e26e84db084e11e238ac31b01860eb41d9815f0e1b05f43c2470b884e13821fec3fd084613740c284c48dff04ac26e46eb88ea1ff236ac4270af10ac615889468d33005434c466786260b1433383aa83bb0d5436d81e3063215840ff87590216037c0ee40878202021c08146d18612075c4ab87b5044d01d604f8581083201d2367c523026e01fa05cc0b90786262c4ae46cd80ca148a361c1d910391b06214888a8d43148421383f88d33151429c81d30e35156605e80db0ab11a062de842d071519fe2ae885b097a19020bbc30d0692213c47281770f0919ee25b85288cf314a41de84c28ceb069425d84de8cd702040fc466986320eac1d6876f0e9d199e3ee81b9006519761ea8290894f103c253438f866a099c1c74659834a06e431d8767075519561408279011a1d7a2a6c3fd08021532329c46f09b107f618d81fc8c830abc2be463f834a06e403f43f7884e0fda31ec42d09bd18d60fb803b044e04bc3fd81d5053a21ea319c34d03620eba2fac5210be91456159857e815306b4054402d826a00b21f7c5a902c505261ab81b1109d007e21382ef08de0d4409583ef09c20fdc3ef801e825706e40d28514815f04ac0578148832f06e416483ae810f021c0cb443f885e117c21f463188461382316c1b90fb9147635d82ed0dfe1baa18ac3150a39189621483f08c370eb41d983770c75183e25c85288c1700143774453897211c4229460991fe1f74101809c8bfb10a40dc84de83bf0c3c0ef81ff0cf623dc3ee874f009608e21f7c35108de0fba2fcc4db013613622fac4270b0117be25c87fe8a2b01fc3c283350afd13a623a81b709c1000e00184e883f3167c0fc41178b3e045a1bac59f1209089e28a822681cf074c073410f863e043a18ac31506e905de0bb88b2832711cc0c94033862600ca263c5970e2111de26384768377131c0dd44a3898e128a261c4c70985129626384a489bf137c38544dd89ba1c2a26dc4db0e15136626c870a89c3138438541b5836a) (ReplayFast.packedGroup 6 0x19603286fa80c7018c37d427384e61bea136c26d0df50b0616086fa855b0ab437d425384a61bea035c06b0df5094612886fa856f0adc37d407384be01ca165c25f0595096e12f825a838f071c37d427f84fe1bea13ec27d0df501be03786fa80db01b437d406980d21bea13cc2790df50a0614086fa869f0d3c37d41e183c21bea15dc2bb0df5078e0f186fa857b0af437d434b86b21bea113c36d12021d941a4807483ab125438e86a50872245201ac035108104be1b6847a813307dc01d82270c6a04bc3fd81d50dea0a8c14e85d901321772058c0b10f950c863b086fa862f0d6c335875684ef21a42d9424f849e1bea131c2770df5098619e85a9059e07dc3cc86430c8e193c36c85e1064a16cc13182610451029e09180a702490c3e18d886085870c6c1d942bf86aa1bea15cc1b706360aa643c86fa80ef01dc15442ab8b921bb214fc59508910a3621382ef025509ae21286fa849b10ac02483f88443109c14641998bee185c0cc421f81aa20bc4b5421b905e19920e2c2bf06960eba0a9c68502a5069e21384750256087424484de82a703542308102809f0d9c2db402d8a321c3c0e287110b921c0c01686fb0a361c1c110821f0a1e07dc0f6821902a6069c10d86ef009e0c5a10dc31b10f2251c19a82a6809f001c38887010b560d9c16785c90e060d5415f859b05ca03c436f86450dd2086c16985550b6e12ac257842702560ebc26e86bf115e013c1f9421b8b360f240fe41a7838a07dc287821f04421464387851b0e0e00b40a986fb03da261c388870106ce0b3c2e487030b36069c00681cb0bda0934384829f079207f4377831b128e21e20fec42f01aa1b7c230880c834f1c0416783550ab61bbc18b80d50dbe192433e829f0792142a0a9c6fb0e22172438181fd0dde102415f8155084e16042a5840305721bcc00f849d016a0b0c384402b869601bc01580bf034d00ae15f834b0f4601bc13a800d0056009c448826b02b500b60f681f70a1e087c0e2851b0e0e146438781530e2200b437985c90e06086c37785c7043b109c274421b862e0d1c2d18050805b1c442e4870306ae086c2f6802c843706a438a402d8e12097c2e487030dde0354016821b0e021df42e3864903621c5c33e894c84370d5c2918333059210ac0d6858102c203cc2978602805b17243818357024e086c38081310f0a04d401688cb066a095c206402d82621e1409e835702860ebc016832b12f20b6c0e5402d82621e141ab8165005a0c8412b857f012201fa10dc5a3059e0d9c19e877d07020c9a016c357005a04c42018785084210642c041538a361c1c28c870f038a087410d821f0a1e07dc15586f30e220c3c1ad836702a61c0218bc5ed0e11054e2e4870306ae0cbc0a9813101910c3e24783170e020cf4187863704490c5e2e487030b8e127c250801f08060c842bc430f8a86168c2e4870306ae0b3c19e822504d21b5c02b87250c9a1df419381270b8e06c400f815b0e12030c06a86ee85fb0c8420142ab891e0714388821d04360bf438083670676150c15582258b46089217ec1c50e22146c38385190e1e088410f850f03ee07b42e487030692050c24785ed0e121294213812b03120c6c37780b50587035423088750fd10ae61a581b1093e04d4366816085571b5c371864d0c7200cc13441c583ee143c0f6851909fa1c3a0b6c1c5042d05a60b681690e250a3638f84de84f70b3c1b38780847316ac1b389630e7616da118c51b08da0eec38e86a5123608c2119c03b0a3611b41dd861d07ca19b438e86a51236041a118c107087906fe2ce83cb0d1e1abc43e87d2816f0eec217871d0d4a0a1c21e8853037e02dc058849b10b1084e15f86fa840715743408202840f0d2c37d42038a9219fa0ffc38b05f1079e2b2857f03cb0a342de41df875a0ecc35f8181051a01fa0c5c55d0316216a0eec20d07321c9a0d2c0150df9066e23a81b70249062e2de8185098505ee0d982c9013d056613385c2820f163c219897f116d03263c283ae8143250c109405b875a016c1d540758a1a0eaa02dc1a50f0900f623a86628067016c02c8031859e062a00dc01b064e120c24381068037194432686190dae12042d940158dee00f4050801b0406032438881590c7e00540f182310466079c18985c5076200cc38787dd06ae10b403a401581421bdc00d815901921c440ff801500161bbc0cd870900621c040bd866701f105ee0bd831303361c2430483570de60d5437d80790e22168c2e2870f12a61c1c23685110a61066e38885a303360cdc1aa83570df6070e02886f28337199c0bac72b0e1d056606481558b8e1c42018c6f701420c4c304801b040600f400a800b06da0d2447381550752260c046803081931bdc00d820303da0284189803d002a002c377837902ea05640aa894113060b0c28780c882f70cdc19f89790f8d03261bc8313019211ac2c583ab113a1bec1a486f30e0202d40e1415982ea05ec255807901421bdc1898843019600f400d820306f2032400a81ed00161c2441484c30db6056438780f308a21794383417581421bdc1bc803d0626006c101884300fe05d41d8417b81420de42df415981421bdc1bc803d0626006c10185cb019318fc1d8405188c2150c47a401b80161bbc37b80a10626006c4c187370e1211840e68015108e131c388809d05fa)))) (q (q (ReplayFast.packedGroup 6 0x8641888019057e0b8c0f4844a8033002c289821906221294381871103d2112c22482e30de60cdc1a7849d0e0216a403080190dba16cc2e785350df202ec3838033084e02a40f2848c8177117c0df40618e12173c22740198d0e0c44005821903d2112c22486f3093a10bc00c87070776117c21e40198622002c10c84a50e2207a422582e3069e1c0c35e84e300320184054807f112a07fa054c049036a0492030c3110d4e018200cc7010b521a9c343845d08ea10bc05487bd0dfa02b4188801900c3018417182bf0085018600582190622078422582e101b607a438280ab11c6083c0be807f128607d405d8173011a1bcc09f802b08021e7c21a40198d4e150c239800b03ae255c416892100321c3c13381dd00561bcc1888111089a012421581f5001a01840bd80330e0502a62d082cf0c3100ce2e78474805700642b08413005611d400c85610a1e0fa4133857f00660b24021c5cf0e0500ce1de81e700fd00ae01585610032143c054803306a2064c1fa8043001900ce2b0850f04320064054824d01f614a401983950cf20dfc21384bd055e079c16540fb80320f7c09e40a987be02a407d813d8e06173c33d40fb84ce050c253840307ae0e5c1f3818b0aa615fc3a984e0815310442d7402b80321584015803387be1c0a015c0190a1e158427e820b0286173c33d842708ea1c7c20d89a709c1006627f870300561bbc18d80190de6146438785130a961c44287849d00de1c0419f803306a2171c1468427055211d410e81a709be075c2a1822503b21f8c371816703060a6c3098639023e099440c80ad048609140cc8722806713fc38185190e1e00ac377806f0e02144c2a5850f00661bf41cd842b0366012416486c7004a0fca037c31b02a100ce01680190de61c4427f87030a321c3c01586ef093a0c6c19f836700de0aa40eb8543044a1b5c37187250c9a18e435d8033044609a2037c7110a9613fc38185130a321c3c2e3828c803313fc381835700de00ac37784ff0e0606a428c870f062a12a4054801906360ecc38683ac8153084c161401983520c6c06181df02b6006420b406f80561bbc27f87030a321c3c18d813c80571464387851309fe1c0c2a581490692070c0fe825f005604d403785228057084c48c840301f600aa037c14312ee09d41a481ad01520d7c037803f001907f638884ff0e06146438781c30a1e152c289814904360d2438884470b8e0a34213818903fa1d5c1d085690afe14b434e858f07f907f61a487330959070e38884ff0a96144c28c870f0292070c37e8309005a1c0c37981fd0b460f3c38480f7051a01440e243cf8a321c3c28984ff0e06152c0aa801e83fb1bcc1ad81fd04371c242e3801e83fb035417386270c85070e38183490b8e15e20a4c1550e221c042d585190e1e144c27f87030a960f6c146801f0b321c2421781490dfa00b41678367061207f448381c3079e139c10d41c388c210bc078851d120e190c38e83fa82930c34427814905520cdc0e1458f893e128420144b588de12d426f458b8b661e244b14579861a213c316805a8ad310ac4a445618a321c3a2afc3490fc1156e19e87008a97146c3834549869206221ecc3d90e2115161aa82b70f3e098a138c31b06920eb2125c325064e092c09682708a771294388835b0aa50cd62c0857d05e60cd229cc4b50ca50f86384870707960f8228fc245048e1c6a286c71f08e22512285c63f09ae157a284c1b70fd51396272853909e1141e19288d1048617ba0f2c56503ca15f21f0c4e30a220eec1f044a58b921c0a094c5a90ca21b7419283270b66090c09681290949082603f820903fd13b62a9871086ff109c1bf44418cf61c421fdc58f09da1102138c3fb0c5d06ae0d586f2814f011c053827089eb1b4c19941d989c2226c26f41d58bd21b5a083c6a50e3a12540ea843d03b2041a0cdc475033617c408f41b183621bca274c63f0389131e29081048313062402d438b885a120206fc34906da24043b2839b11c6083c10680df065a06cc3fa825b07150c3e0db830e818b0314020812486ef16b435a41f5862207d2058c3110d7a1eb401e879a813300ec18480b1013101be099846502b60194037875706ee100a261c1d70a860d1c0d744af8d4a1c7448d80b1116d107e27084dd096a11e2044c089083d12b63c2863289530b240d686bf075d12962ef853a83131d5c0dc818880a30d1c02841a1852a0ec20a8c34902a1063e2a083bf0936230427a4151834205440c741a1875a06840c7448d80fe12f411ec71909bd05b60b6823c831710040c54029805222ba0dfc42f09c60eec0df8966890f0eec01d846d0c4618a438e86a50462246c30388531072217424d80b10e350c3e18786fa838b071437d402b80561bea101c2030df503ae07586fa8907196437d44818c821bea054c0a90df511fe32a86fa88f7142437d44698c361bea17bc2f70df510262c586fa81f703ec37d425f88121bea079c25f01e507ae12f81ea882f097c20b446588ca1bea22ac7b10df511464d286fa8897261c37d444991be1bea13ac2750df510e636d86fa886b247437d44338bae1bea09dc25f0275109630886fa8843218437d43f78d921bea1f5c63b0df50e6640086fa87171b2c37d43818faa1bea1bbc6930df50abe15786fa86bf1cc437d43598eba1bea1aac74b0df5) (q (ReplayFast.packedGroup 6 0x128c034848f0e0e1c0438485a903910416177810482c301940b041ff80ca04f20fec2ef0da907ee0b88139042107d609c817e83d3119c3e741e788da00ec42f87aa83cb04cc23241e182e6064c16b806907a9077e16e828083bb0acc4d441bb829e05fa0a1c143037501c60a1807082b7056c379416182c21bca0afc15f0de5076625086f2839f127c379419d833a1bca032c0650de501ae03586f28183030437941ad835a1bca0d4c1a90de5070e1a686f2837f0d5c37940bf817e1bca061c0c30de5019e03386f2826b04d4379415782ae1bca098c1310de504ce09986f2837b16d41c941b38b6a09620d3c5b50989064e2dd8710831716fc388417f8b7a1c420bdc5c10e2105d625e871082e70ca43884171870a1c420b5c3870e2105a61be871082cf0dec388416587121c420acc4bf0e2105561b9871082a30de4388414f8aca1c420a5c55d0e2105261338710827f16e4388413987061c4204cc46d013104de19d850682530cf4094412f8612121a093c5a1043d00c619d80308233001430a40b788be02da00dc5a70035044e1a385308223165c11c410d82d605a2085c46111e901b624b806c821311d411040a18b3a028201ec2f1007903ee22f851681cf0b54073403383c600ca075c2c7098d031618e80c481c70c3411340df858a17d206dc3490cd1034e23a8428818f1d4c23f40bb88da053a054c3070e05028622f82fe812312dc3884075861a027403a82fa811f1c1c2a583bb018e08a2036c0b503220532034c4b90e21017e1628508808f0ffc20084a280670afc15b8262804b12542d4833d0e0e152c0e7400b806600dc18d84a50e22002c380834f004a1c3c48c804700be12dc16081b5085a137c26e81190916027c139833280931c44387867b1231011e01b831b0085002e01b831b094a1c4438187450606002c37e83230b9a0284024870e806700dc18d84a50e221c0c3a2830300161bf4019834f0b9e1c042e680a1008e1c3a019c03705ba00ca015c5130056152a031c70f00f21c4421684810b020bcc1334033806e0c6c25287110e060c74019808f049e018c1408069058224b2034c05f0599018e01b831b094a1c440478253049e02a44a88091084a018c03f813702720034036840280c7018c034869707ed02462528711011e09b412987030eee11fc1958063012201a400684030156044c38885cf096e137a047c32d04fe023c13c40a984a210cc190827f011f023c3bb4033806e0c6c25287110e061d14181800b0dfa1c0401980a186ba0b3c2d485cf014100ce01b831b0e06002c024803280c31c3c4968703057e172c3958483084100de00c80338e1e00962e585cd0e060c3c3954019815200dc0f084490de600cc24e80ad00161bf42e483450e22006437b84510576158c383825500c21c0416785a90b9e00941dd845f0d8901861a7825106420e04199853500ae049c3a4814b0c261ab200cc5c90e2200dc0f0800b043200641a78251065a234c0e5821500c100661ca83050b921c4437e8701059e0d742d485cf0032028605d8374806700dc0f084490de6002c37e82e3057e0d3c25287030e021c44167835d00661bdc40f80490b9e028405dc4b3085e0f24012403388a200cc2b140a18e0216a438186fd06ba0b3c1828375009100de0058951006e114437b80a1094a1c0c40f87110176022c069870901be1bf4170805f01b6011a06fc00b12a200dc06987090142114440f87030dee1bf4171834f0092036e38082cf06ba16a4217837481a700dc05d842712a2022c23a80a1094a1c4425c823c817702840214037806e02a638180a1857e0ae417b8154806f1c1c4a8800b0dfa0e542e48711006e1bdc40f80a104aa02a4380834f05c6073415886a30d5e258438485cf08a502a62e487110dfa0b3c1ae85cf02fe0092050c00b0b921c44024834f00c3173c12f826700be19ec13584028093173c023c5c90e220e5400c40378b921c444a8845505761bcc019803701a60c0410283d506b203ac023800d00fe037426080ab02fa0562019c49d0b921c4438382550a22173c22980bb0e11009622987088033154c30783bd115607ea005c01901be002c06d82b902e9002e06f80a90e0216a400c80c312a20184379849d0016086418884a50e061c4435e820900f606d401980e30b6624b429a842d055e1604179847500920284363825d004a1892071c00b0a260c444a88209036a01ec06186f3037a02b436b86dd0d5e1a1c35380b901c607b407d83db08ea0124050889304ba1b0422140fb8e0e095421f85590e11038e05683110f362204384825d02160434217828708861b043834033806624b206fc0190086055406dc2bf0622230c422837907d604241d440a992fa0e0c1b684a50e210186379800b04320c4419b8345067e1c0c380812f01bd00ce22c820d01c607ea00cc01900160c4407d84a50e061c4435e844d00660cdc1a5834f0de61c0424e85a900c2010c045854b0e0e0eec22f88710a6a1be4133838a811711d4054403381f61c0c18882e30896036c21b808b00661c1a045c0fb0e061294388831105c6112c2bd87010b520ce403084470032036c21b845d089a01ec00583db0776146c23b81b503ea022c04a811110e2123c24e813d82ca1bca088c7110a6a1be410181c681f70064188839b057e0af40b840198016) (ReplayFast.packedGroup 6 0x1c180850f0912073c01f80bd07921bbc37b870708b602d4118803b0196264a06bc91f0ddd02f637786f70e0e08c41dd803b12b500fe20a869d057202f401f81d4817b105412b807300b60c042ba8019082a10040f087ed02fe0724178802680e7006420a842705de15fc109801f01e61fb40df80730405016e00c80d700b60c3405e841504120a9a06bc05b00320e840bf80bd0426016c18683a5082a03cc3f6869d074215dc3c28019091e01cc33a82a708ba035c07a811a80b702f400c8415091e1524081857f0256084c164878501e61fb40df805b01b2061426f845d0237168c37b87070ab6152c4884103882a15dc26b802704420aa205ec019082a0c6416280270afe1fb426b84010179035e1a98208803314b420a84030032035c18d83190ade15b4003848f0912073c37786f7016a046c0a4812b0156137c25a845d0e0e00ec2a582310776180433683e310ae040a08dc01901ae0c6437b830d0dfa073c24584890ade001c29a848f0236117426f83a7074618fc0a782930b460cc4091c701067e162a08dc1cf0032035c18d86ef016a0c6437b830d0dfa122c244856f0ae214b40038535091e046c05581b305060a641498123074e0cc4380833f12c604543214123896a0ebc3838337057e045427c86430c461e5208dc1f70b3e1bbc05a814f0c7e137c08d84b50e12035430f86830e4a1bd4176835b110a13e208dc1f70b3e1c1c12a84790076062c22d815501961c0416788a481af006402e83110ade14b42aa8007082a14d424787450806002c25287030dfa0a8423e8489039e0d1c0a781490b3e1c7c08481f709be1c1c4af845d08e21c2444c83cb01ae140435c86b10c561b6445e82290b660edc2d2819e822b1c7436c8502803314b420a869d00310306005805c81530afc2bc4019803202a412d805c81530a640a784a5057e016a003c007060615b42b8821b082a14b4060823b052e094434e83030016096c05440c18d3a078a003c0c1000e105434e800a81df12240c940c1800e094410d8303082a02a416280bd0c7e135c2bf81150d3a0a5420440bd8d3a0aa2003c25104360c0c20a8401000e02a4014c2c50fda009e0d881bf0765001e20a840104461054181821b080209440148027000e15cc06080ef09be105429a84a50e0e01a405e8709023e032c07d40d982d2059c03f40078436100420a80070183089c02f4007800e133406040bd8fda030a003c21b01b2001c297857f056602f4077c4cb018312940c940bd8606137c0c1811f024602f411a823703960032014c3030a42010405480d90051010629084270e8500a623a804d0dd600a43504007800e1004128821b060610540d080a90082081410b84cb08e212943f6817b0182046c0c080ee842f03140544205844602a20d0c1a10aea100420a82050fda06c2102c30304720eca0d1c125023611c407741a18012009c128821b0606068c162857f11de135c0d0821683471004128821b0606105405480410346135426984cb094a15fc0bd87ed056603040c0811a815302a437741a3818a03660d184d70a29009e12c840104360c041288303082a097c130857709ae10b42698427004e089c1d9402789d60c0c05482ab01b200340208125004e08fa06cc303017a047c06c80dd00fe0f5410282d284c30c042bf82c50949097e180819302fe13340c2851484b3105412b821b082a1a7415d83010606096411d8205094a096e31f82a884b3078c10d42578882100a128c21b0432005211ec14f02f508e620a8401044f1fb40df42238fda06aa110c0f30fd9086e10d8303082a123c37b82210e06129440f86bd00160d0c0798403044614b40d580c302fe064c09c816509961c0403f811f0b52022c17a816303c1088e20a87ec8443086c181821f843e03fe0db81bf00b60ecc15a80ff0f09087e20a87ed01e6002a10dc21b0dde1bdc18583090e061bf42bc80f3057d086e20a87ed0dde084637b830b06121c0c37e817d837e15e20a9c42705de0fe208ac5210d3a10e408a835480e702ac02d85790a9203b420a8535091e06c41d982a9058a0ad43c2817d01fe01cc0c480ad0e12156c2d187e680e70b8c0ad802300e503fe0c281090186014c17140ab82a60d2401f840104ae1f8407f863f06e210b40d380ab09bd054e18d830d0606054c0eac5350e020cfc1054153882a073c0a9848483131c2423086ee82a7123c37e87010e12156c377822506ce0b3c0ea413b8e02098437b40ed80f601e40de819681570c6c23c84d309aa10541a4803f080214b43f080ff0a8e1fb41d081570afe0fb404f403f882a0d240c4830300de05dc20184890916073c3f983330a460dbc1d083a306e210b426f80ed08f202ac1088009007e096c139809e815704ec0558273015a027c01787090dfa1bbc0a9861e8423003434e825084171c2437785a3021508262bf81c904121224105842709ae10b42698211075e0b641d842118eae0a540de818108ae1972105c5c7039108262bf820904220a543f684a3037e135c1d742098afe082c14882090946109c26b842d09a60f5403f87ed037e0ebc0c08456842b1c1c37b82330ddd07260a481c904061fdc2bf81930912082625184cc8407052410141c9829207243fb82038f0a05a40bf41c985de143c0a4828f02fe064c0aa8489080614cc0e0855b0912))) (q (q (ReplayFast.packedGroup 6 0x4c07481dd04ba052200dc70907b6006c05883d50a1e14440ba8091029213ec159840c806f1c2421785430356030c375870707aa117c01b80950162123c26e841d07c2028a058c01b0a22028a04ac5a1095605d426884cb0566025438082cf0b5202c427183cb053d02c60a483010afd02ae43385b2806f047c06580fb006d02860268475115a0e7a04ac99f05c6057c09988ea811f09540554085836a18f201ec427039217d2017c02f007301a4004816b031500de18083d8805f01a4004818b0532149c1c68181073d001600286f680230b9c2c8802d10ed001638180050dde1c0c008802f06060c1401b86bd06820e44387802b007201a423880b10ffe09544ac4039893a0c0c01b83050e12006c3838475084e00f404880390296053c0a484030e3e250c12e8631081e0fc201cc427060a0c0c01b81f50e0216a40b182ef03fa15fc153821b05161c7c01c407d883a137a017c703002212741a2800b03ae0a842e6870f0056130c04286230e1208a4117847103da00bc0478707016201f40fb86fc811f127400584c30c46196c2e6870f0a860a840eb8345077615443a380ad028e113c1ce86fd0f2e14ea042c00b03ae12742618623045208bc0f6802f00361c1c23a807d02c607dc2d486fd0e020c440e9407d82920bbc0a983d303fa104434e401b885e117c00d405d8a961c1c1dd898b09e500f6084814f011d006e2a183bb04922442009c07d0381004637b870300ba25ec05087030686017415083030356030c40f86bd089e1c24008801b002600e623a870a802710bc2a181d70a961c1c1dd845f09ee1d1c35686ab00ae18e4338868b027a240c21e8853133e004c24d87010ba600e404283e4803706ac0e781d90806052c0bf81930036132c266807f024a025401e40a180ba1c0c005897a811f05940bd405d80ba002c38186f7011e24b415081d70686150c0d58475084e138424781cf03b2001c201814b03fa058c3e285a90dfa07d4380408f80161c0c37b892d0542075c1a1854301861c1c047854b077607b406784f70d461ab4392868f0cbe18e41328285021a1bf418886bd1102113c17c80cb0e120f5409c80a1071e0b5a086c70301e21f1429d8149073a065408680090e11043622f810c83a704e417c416b853205ac03f417182e206ea082c10501c1072e0a883130f8618fa0e4c00709b107060ba8108835306c40aa81c3075906860aa81c30659067e056815e833711bc0d3418382aa05fa0aec0d9075d03d6234862d01e9007604a801c827f06dc0cd403d807a138209dc31b037e06a41d683b302d21e12095c4dd000e15f2064c1310362032208ec1b1032e0ebc15a811c824705d40c540e5837e00fc07283eb00fe06b41d7411d8a4604c403f407582a201d208dc1ad00fd040e20c807081eb0eac1d682ad0c7d03be0dc88a681cb05ac072403f82e200fa072c6f102620cba011c27d04f2008c03840e181b213b2055c47102ea0382051c1490325016e003840a807f093c196403d800e137c2be8489034e04fa018c36700620f0409b402982f605d43c2401b82ca05fa00cc5830b0a0eec44f400980d2064a003c007082a14d400c8919080614b4297805b0052006c0fa80090e0e064c26784cb00d21c243818343091e1fb41dd805d08be267c06188bd09ea188c08f811d0e8a00bc4b74009884e105400c84030a5a016c00d81f50dfa00a43818919000e14d40c9817503ba1bdc450842705de15fc0c9817f054e0a2c26581fb0596002404a83c702a5006e00c891900521c0c1a1805b082a100c296848f0e0216a400d8427007e058c177857f032605fc153828b02ea0e3401e805c807f006c21380190052016c20a84030a5a1bdc0ee807d02ea042402e401b8a6a123c00c891900521c0c1a185a90b661b7435386e30c561b5c326872500b61054201852d0a4a001c383803f0dee005412f86fd0a22138c137859f059e0d743bc84ef03a6076c00d82eb01460ee438d403f8686058c2a581d7054208a40f681e08053016c00c8415080624642478073007e1c1c27180ab0e02156c2d480e5005102ae0aa855e8053006420a86f7063200a200cc01900b71294039805a8033122400c819280e7001c20a8019007e01cc02086f701561bf40fb80ef12321fb41b081b1037e20ea077c535091e122424581cf01e605ec21285a3024502ee267823d0c7d01ce00c8041007e02ac03985130ded02ae20a80a90af203cc1134073891e14d400c804101561bdc2a4835b007e01cc15c821304b6009c0b385a30dde1bf4380854f067e0572039c5490032010401f800700e502ae1ad83a3015605540558019061a010401f8007082a01cc0e080ef080501ce247807281570c6c18680190082109c01f80070a6a165c05586f7096a1bf4377891903ee1ca43f889570aae0a8c35186ad0e4a18ac17482e70d860b443dc407382761bf202dc05b0636087c15c831b082a0b14110802680b700fc23180d7007e001c29a848f0dde1c1c2d184e30e920eec44f86a30d5621c42c987250d160cdc05d84450af202d437e81cf12321b442ad86f7062e036a01fc007082a14d4247807300b6143c2ba8301007e10040e087ed037e009c2bc831b0dfa035c37786f70e0e075c0978231007608ac33681ed10120f24202403f882a100c039805b082a1a7415c80d7091e) (ReplayFast.packedGroup 6 0xafc20483b302aa0364063808d012600cc2978544804b05241098104802f00dc387802f002e0074002814903061c040128203020900be00289ab003a1bdc18c801702920c04162857f01c2026c04b83b305c208fa00bc005135600bc00e80050dde150c00b89570d461ab43158039007e1c040aa81770dfa206c0bf40398e4a144c0eb81bf00ea1bf42cf830903ee1f1401a80cd0d860a6c01c870103e217640264017803a1bdc00b870102aa036a00bc005003a1bdc18c82c5009200bc37781a509c60d1c24c81910a8616a42d986e30c2602bc370869f0dba1a1c36b846b016a003c116891500da124c436870707860164028851f002e155429583630e7d0146162852101d615fc06c841d099205ea026c2cf10d607e2024c1bf00870eac1d981ad01b100e60aa81c302e20ebc0c58179023500be002801d005e26ac09d806f0e0e0d1c24c87010a8616a42d986dd0d4e1d22017c037005e00e400e80050dee1c3c0378701007f0cec24c83ee8073007409d870e805f00bc38780378b960012017c01d009a0c7c08782c50a4200bc00e82c5063e0eac1708566805f1dec0b6402980d6003200ec043000900662f18708801f02d424e846d077609da002c0050032062a002c00f000a0d6c0aa816901b21d3c00e80810e0208640d2831901de0cdc01382bf002f150c16785a9016a127409485b30d0e1b5c37186e10c9a02943098325064e21b4122824704861c8c09b85f3028a0efc2ea844503b603f400b401d800a055438085a901b2003c0b4874f0432006400a86ef063e142406983370e0e00743848029085e0eec017849d0156150c15f402f800a05a43a78026803b0014007801901b2034c38381690e9e142419b831f02aa1c042d4816708e2143404285f9015a1c3c37c848f0b661b7434386a70b19006600e801900d2003c0028709005e00dc2d48051000a003c0ba874f036206fc1d7403781b61c02017c005001e102400ec01902ea01a400780050e9e055438085a9005e0074181870900a2009a017c00501b2003c00e8303057e03ba00ec00502aa1c041ad801900d212ac00782190e120694167886e803305d40078005003a00640db86ee803b0014007806902ea007406c802902aa1c042d48009067a1bbc0dc85430e9e0c7c28480a10e121c1c21783bb015612740df402983721174377831f014d00760a881cb00331d3c1d8831f0ddd004e15f8074801f003c00286f7093a004c05a801d03ae150c1a385510e0e006437e830d02a2038c04e87010b5201440b18709041e01a423785fd11fd00661a3854303ae02d4078849d06120064380834902aa00a40cb80390e120624028861f01aa168408a84f90b121a24321872105da00b427840298e1e062c28c84ab00d206bc38486910cad007600786f7002603c424e8005057e01d437e8309003a1c0416780190a6a14f437c82130052109c2c0857d05de15540a7880f0c7e1ae41d7864b0fb500a60028213042a018c20e80d9066a18fc1d740198b520cfc05a80f1093a042c2d987090dba01a434386a700321c3c014846f084e17f426f84d901b202ea014c70701ae21ca00cc70900d2163400c8706803b0afc0aa803f0c7e00da009c49d000a0e5400486ef03ae150c1a381b7063600ac3df80130e0216a42d981630dae1b8c36e864d0c2618e434386a7103202e427284f7077e0eec09b870706b6007437e809d073608344a8808a803b039c1b2886b06c606642ec80b30e45004e0aa8270801f001400781bf0025003e007800503620b940df86f7003a1bbc184804907b600bc38480d5085e014c38780550e02156c16785a902de045c1ad814900520eba02ac1bf02aa0472029c70908c210bc06a83090a86075c1ca85190a7e014c380855b0b5205bc1b1836500aa139427b8839077e019c39e80870922181439f85e10069019e230843b024e06bc3484055859e118421785a10d461aac34780e706ee1a2c09384070cad014e0df81b102aa06a40c581a103060ebc0ba8091051205cc201807f03b2019c16f813c80930c242a181d7000a1c1c2a5803b07761b44236812f09ee08bc355829b054a19c41d7870f07ca0d6c0aa8149083a1c042ad812b02de01a4384401d837e06c4061831b05c6009c09f83ad03d6014c00e81a2801f0014428800f002701d437e400f8012001442881b100361c0416785a9002601a4017800f0e1e084c1d780d9085a018c00384dc805f01a400cc46f0bfa03640c5400f8dee0024002801b0e020b3c2d4801300d206c4383802f031615ac002801b10a206c41ad816901b20fac0328027001e04f40b080bf05b605042a68280801f020423685190a7a03c424784d3003208c404f864300aa003c408402f89be136c20e848f0465004e37b8309000a21440d8870901aa10bc08b802f00261c3c024821300c60572017c85103620f6c017835b006f0ebc09183ea805f0c2421780d5022e118436f89070c920464273867d024d006e0aa80e480271464384846101e21c1c23c803b077602dc348866d0cae0f94255807c8013002c37740058e06182c060801308e201a40028447078a1c0c18e80090e0e17343878085005d002622383c508e201a41ed85cd0e1e0214004818b0072053c0a4808f0719004e0028219002a1c0c002834307221c3c37e831d006e127400d8707084e)) (q (ReplayFast.packedGroup 6 0x9ec120803304f2015c20c8021029a01c40c3807b00f206f41d4400b80121bdc00180070002172438182b70606009a004c00100221bbc00383030b921c0c00183090dfa02a403040078006002c00386fd00021724381800301520c3403040078002172438180090362000c428800712ee00340ec81cf0806094c23d81e508ca00a4225815704c5003609e815f00d604cc09a847b0019001e37780010b921c0c00481b100061c041b382cf003e006c00389190026109c26e84b50031004e00f80030036246400380130002172438180090362035c20f841d0045006e380801300021724381800304260074213801b0b021ae4177864b12c5007600085c90e0600240d8800310a2084c1d7801304320b9406b8023083a15f42c0801d05e607640e782fc803b000420f84dd003a06140d340238dde1c1c01d83bb0a96086410a83e5093619cc33685e7095d007600085c90e06000c10984dd066a12ec0de40138002172438180090362000c42886f7056e161a004c01300121bf400085c901c61c0a009c6ef016a000c00e801f000e246400984270a720624384861f01aa1a0c346868f0bce195c08084ab030e1372009c01d0006004c377801f1232001c05a8219093a085406b854b0e0e02f420e83dd0462107c30088ba803b002400986ef003a00042e487030006081c00f82130046109c00d857d0b021ac428782ef0d4a138c27881cd04f2093c12981b2804700042e487030006084c37780b50026086424e8009042a035c2a58707017a10741ee83bb0462160419a84450c86180417984e90d1220fc06881e906b61c842fd84ef03e6249200fc0f90001007605a80010b3612742d185c90e06000c29a86f90426152400e8707084e006c2be86b90d621acc2aa86130e3a1ba430f870908de007c01181c509be0d6c28240238426081c31f83a30a16093c3f983990805007e00085c90e06000c10384e1030e18fc1d1824f066216c44d1401d8002172438180030df2084c29e85410a6a08641ed846d007608cc118841d0c0219b42c087ab03d2202417980890cc20f42009c009001f00042e4870300061bdc18c854900c10026380833f093a007400085ab0b921c0c0018009057e004c08585b3001e1c2436b8707003e1bf418680f4803f1c94001800900021724381854f003e03e2009c003001202d400085c90e060afc380833f093a007429a853d0a6e150437c82130af203b437e859b004a17fc30686210046194432286b30f421df435d801b002600b40f780d7109220fc3dc40238006002419f80010b921c0c15f85790dfa0094341861f0e12127405a860d10da1a8c1678367042616ac13d8327048204b413c80230bb60734211869b00ba15f4258801f0aaa0442012c2cf00020d9c2cd85ab00061c9432687a10d7607bc125401d867e127400085ab0b921c0c00180090dee078c15f81a5056e005c2d9800f0dae1c1c392864d0d7609ec0f6824106aa00cc13c80450096040a00bc0010b921c0c0018535002d006e213857d0b02155440782ee802f078c15b8319057e102406383b2802721b403b818d0105004600580038006171400040038e1e004438380030002168c2a18013068e003a009c0050002168c001801700221c1c07880d700360eec2a1817d0362004c10886fd0dee075c2a5803b09ee04bc37387fb0d461ab43558035053a1a3c2f3867107ca202420e801d088e195c23c8120803b0f442fd8665105e079a00dc5430a221d2408986a30d5a05f400987250bce18ac37e80990ded00460028427002e000c07880010b46150c0088347093a082c2d9801f08de19d436b859702c61e1437286f7034a00f418c8041095615242aa804f0e0100460028427002e000c078800102fa06c40df86fd0b36004c37b821100360bbc00f87090312035400e86ff0956195c34a86910bce192c352877d0e02009400882ea804b06c41ca835b06d20dac064819f010d0076002805b03b2073c17e81fc8037075c0028427002e150c00087290f8a155414d857d075e04ac00380f3030a066c270401386320b140134003802e1bbc002831b002603fc37b802b03ae01bc2ad87010002168c2a1849d044a058c3df86d70dc61b7432686390d4e206443284f7076a0eec00187070dfa11d4177824d0735004e002801b0e0e017c0df806f0ab60c6c0db80010b46150c1dd849d044a1b74353874904020074384845f002500764a88471023e031406e800c8037087403980de802f12940004013885e02aa002c5c70001000e0188001800a172c00d802f0086007400b870f00261bf41848037042603c415f80050f5203dc3838709004a00041d583af0006246401c8143011a077a01cc1790315000e0ac818a800307dc2cf830901ee1ea4235835b02aa1c0419f85a9059e1e641ba84b3007e190c3238431079a00040e886a50db219bc332818f000619da00dc0170e1e007410982bf000a006c1d7819d035a06ec03f401b803600e410982bf01b20e8c032804d008e01240ad848b1231013616f8038807f0c240fb879906ea190c323803f123619bc449404981b20e8c0ff404781b2059c1d18065038e011c09e402f803a005c01786f68087005c004403f8776041a01cc8510426010a01bc017003a152c28980248053214415e83eb055a04c4367802902b500be0f182b70632) (ReplayFast.packedGroup 1 0x1400383030002172438180030b4600240d286f7002a0adc15f80170872078c056800b001e1274380833f0b661b5c371864d0c26)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2262228 : (runProg 6 (evenMask 217) (s2262228,get4 s2262228 0) p2262228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h60 h64 h90 h122
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2262228 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z947,(R u101 Z1901 101),Z3433⟩,⟨Z334,Z1128,(R u37 Z2281 37),Z3689⟩,⟨Z569,(R (R Z1393 u89 89) u123 123),Z2619,(R (R Z4062 u60 60) u124 124)⟩,⟨(R u71 Z748 71),Z1591,(R Z2911 u128 128),(R u71 Z748 71)⟩⟩,⟨⟨(R u65 Z66 65),Z980,Z2049,Z3508⟩,⟨(R u1 Z389 1),Z1193,Z2370,Z3763⟩,⟨Z596,(R Z1445 u124 124),Z2692,Z596⟩,⟨Z790,Z1637,(R u57 Z3015 57),Z790⟩⟩,⟨⟨Z181,Z1023,(R (R u42 Z2141 42) u58 58),Z3572⟩,⟨Z477,Z1224,Z2427,Z3825⟩,⟨(R Z651 u69 69),Z1514,(R u62 (R u50 Z2770 50) 62),(R Z651 u69 69)⟩,⟨(R u1 Z830 1),(R u50 Z1731 50),(R (R Z3262 u123 123) u128 128),(R u1 Z830 1)⟩⟩,⟨⟨Z284,Z1080,(R u42 Z2227 42),Z3620⟩,⟨Z526,(R u122 (R u90 Z1332 90) 122),(R Z2487 u128 128),Z3878⟩,⟨Z702,Z1556,Z2837,Z702⟩,⟨(R u90 Z895 90),Z1839,Z3335,(R u90 Z895 90)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z954,(R u37 Z1915 37),Z3439⟩,⟨(R u7 Z343 7),(R u71 Z1158 71),(R u101 Z2304 101),Z3712⟩,⟨Z573,Z1402,(R Z2643 u113 113),(R (R Z4144 u60 60) u124 124)⟩,⟨Z759,Z1597,(R u57 Z2923 57),Z759⟩⟩,⟨⟨(R u65 Z70 65),Z992,Z2055,Z3514⟩,⟨(R u65 Z424 65),Z1206,(R (R Z2381 u106 106) u126 126),Z3780⟩,⟨Z602,Z1471,(R u37 Z2719 37),Z602⟩,⟨Z796,Z1653,(R u62 (R u57 Z3112 57) 62),Z796⟩⟩,⟨⟨Z185,Z1038,Z2191,Z3578⟩,⟨(R Z488 u106 106),Z1228,Z2457,Z3837⟩,⟨Z675,(R u90 Z1527 90),Z2783,Z675⟩,⟨(R u65 Z849 65),Z1765,(R u64 (R u62 Z3268 62) 64),(R u65 Z849 65)⟩⟩,⟨⟨Z289,Z1102,(R u42 Z2234 42),Z3651⟩,⟨(R Z540 u67 67),Z1363,(R u57 Z2499 57),Z3883⟩,⟨(R u7 Z710 7),Z1571,(R Z2858 u103 103),(R u7 Z710 7)⟩,⟨(R u90 Z907 90),Z1849,Z3341,(R u90 Z907 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z964 u67 67),(R u101 Z1937 101),Z3456⟩,⟨(R u71 Z364 71),(R u71 Z1169 71),(R u62 (R u42 Z2335 42) 62),Z3718⟩,⟨Z579,(R u90 Z1423 90),(R u50 Z2650 50),(R (R Z4166 u60 60) u124 124)⟩,⟨Z771,Z1604,(R u57 Z2927 57),Z771⟩⟩,⟨⟨Z155,Z999,(R u57 (R u42 Z2070 42) 57),Z3527⟩,⟨(R u42 Z444 42),Z1213,(R Z2404 u39 39),Z3786⟩,⟨Z628,(R Z1497 u125 125),(R u101 Z2742 101),Z628⟩,⟨Z800,(R Z1657 u128 128),(R u64 (R u62 Z3173 62) 64),Z800⟩⟩,⟨⟨(R Z189 u67 67),Z1054,Z2195,Z3593⟩,⟨Z499,(R u57 Z1250 57),Z2466,Z3861⟩,⟨Z680,(R u90 Z1532 90),(R (R Z2804 u114 114) u126 126),Z680⟩,⟨(R u50 Z868 50),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u64 Z3284 64),(R u50 Z868 50)⟩⟩,⟨⟨(R Z295 u69 69),Z1109,Z2256,Z3658⟩,⟨Z546,Z1372,(R (R u50 Z2563 50) u58 58),Z3961⟩,⟨(R u7 Z722 7),Z1582,Z2889,(R u7 Z722 7)⟩,⟨Z921,Z1866,Z3382,Z921⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z970,(R u101 Z1941 101),Z3477⟩,⟨(R u71 Z368 71),(R u71 Z1175 71),(R u62 Z2345 62),Z3752⟩,⟨Z592,(R u90 Z1431 90),(R u50 Z2660 50),Z592⟩,⟨Z783,(R u64 Z1613 64),(R u57 Z3011 57),Z783⟩⟩,⟨⟨Z160,Z1017,(R u42 Z2126 42),Z3534⟩,⟨(R u42 Z458 42),Z1220,Z2414,Z3792⟩,⟨Z641,(R u62 Z1504 62),(R u50 Z2760 50),Z641⟩,⟨Z804,(R u50 Z1724 50),Z3257,Z804⟩⟩,⟨⟨Z261,Z1067,(R (R Z2220 u105 105) u123 123),Z3614⟩,⟨Z520,(R u122 (R u90 Z1327 90) 122),(R Z2482 u128 128),Z3874⟩,⟨Z696,(R u90 Z1543 90),(R Z2831 u39 39),Z696⟩,⟨(R u50 Z880 50),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3322,(R u50 Z880 50)⟩⟩,⟨⟨(R u71 Z320 71),Z1124,(R (R Z2273 u106 106) u124 124),Z3665⟩,⟨Z557,(R (R Z1389 u89 89) u123 123),Z2594,Z3998⟩,⟨(R u71 Z740 71),Z1586,(R Z2906 u128 128),(R u71 Z740 71)⟩,⟨Z932,Z1870,Z3388,Z932⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z948,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3434⟩,⟨(R u7 Z337 7),Z1129,(R u37 Z2285 37),Z3707⟩,⟨Z570,Z1394,Z2620,(R (R Z4076 u60 60) u124 124)⟩,⟨(R u71 Z749 71),Z1592,(R u57 Z2920 57),(R u71 Z749 71)⟩⟩,⟨⟨(R u65 Z67 65),Z988,Z2051,Z3509⟩,⟨(R u1 Z398 1),Z1194,(R (R Z2376 u106 106) u126 126),Z3775⟩,⟨Z597,Z1447,(R (R Z2697 u114 114) u124 124),Z597⟩,⟨Z791,Z1638,(R u62 (R u57 Z3106 57) 62),Z791⟩⟩,⟨⟨Z182,Z1025,(R (R u42 Z2142 42) u58 58),Z3574⟩,⟨(R u90 Z478 90),Z1225,(R Z2430 u103 103),Z3830⟩,⟨Z652,(R u62 Z1515 62),(R u62 (R u50 Z2771 50) 62),Z652⟩,⟨Z833,(R u50 (R u42 Z1732 42) 50),(R (R Z3263 u123 123) u125 125),Z833⟩⟩,⟨⟨Z285,Z1083,Z2228,Z3642⟩,⟨Z529,(R u90 (R Z1335 u89 89) 90),(R u57 (R u50 Z2490 50) 57),Z3879⟩,⟨Z703,Z1564,Z2839,Z703⟩,⟨(R u90 Z901 90),Z1842,Z3336,(R u90 Z901 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z956,(R u101 Z1933 101),Z3445⟩,⟨(R u71 Z361 71),(R u71 Z1161 71),(R u101 Z2311 101),Z3713⟩,⟨Z574,Z1411,(R (R Z2644 u113 113) u123 123),(R (R Z4150 u60 60) u124 124)⟩,⟨Z764,Z1598,(R u57 Z2924 57),Z764⟩⟩,⟨⟨(R u65 Z71 65),Z994,Z2056,Z3515⟩,⟨(R (R Z436 u89 89) u105 105),Z1209,Z2382,Z3782⟩,⟨Z605,Z1487,Z2722,Z605⟩,⟨Z797,(R Z1654 u128 128),(R u57 Z3118 57),Z797⟩⟩,⟨⟨Z186,(R Z1046 u5 5),Z2192,Z3579⟩,⟨Z493,Z1229,Z2462,Z3840⟩,⟨Z677,Z1528,Z2795,Z677⟩,⟨(R (R Z859 u89 89) u113 113),Z1773,(R u64 (R u62 Z3278 62) 64),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z290,Z1103,(R u42 Z2236 42),Z3652⟩,⟨(R Z541 u67 67),Z1364,(R u57 Z2503 57),Z3944⟩,⟨(R u7 Z713 7),Z1572,Z2859,(R u7 Z713 7)⟩,⟨(R Z913 u114 114),Z1856,Z3372,(R Z913 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z966 u67 67),(R u101 Z1938 101),Z3458⟩,⟨(R u71 Z365 71),(R u71 Z1171 71),(R u42 Z2340 42),Z3722⟩,⟨Z582,Z1425,(R u50 Z2651 50),Z582⟩,⟨Z775,Z1605,(R u57 Z2928 57),Z775⟩⟩,⟨⟨Z156,Z1000,(R u57 (R u42 Z2074 42) 57),Z3528⟩,⟨(R u42 Z447 42),Z1215,(R Z2406 u39 39),Z3787⟩,⟨Z631,(R (R Z1498 u89 89) u125 125),(R (R Z2748 u113 113) u125 125),Z631⟩,⟨Z801,(R Z1658 u128 128),(R u62 (R Z3183 u58 58) 62),Z801⟩⟩,⟨⟨(R Z190 u67 67),Z1058,(R (R Z2217 u105 105) u123 123),Z3595⟩,⟨Z500,(R u57 Z1251 57),Z2472,Z3866⟩,⟨Z682,Z1534,(R (R Z2805 u114 114) u126 126),Z682⟩,⟨(R u50 Z871 50),Z1799,Z3318,(R u50 Z871 50)⟩⟩,⟨⟨(R Z296 u69 69),Z1112,Z2258,Z3660⟩,⟨Z547,Z1373,(R (R u50 Z2565 50) u58 58),(R (R Z3977 u60 60) u124 124)⟩,⟨(R u71 Z733 71),Z1583,Z2897,(R u71 Z733 71)⟩,⟨Z922,Z1867,Z3384,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z974,Z1957,Z3483⟩,⟨(R u71 Z369 71),Z1182,(R u62 (R u42 Z2346 42) 62),Z3754⟩,⟨Z593,(R u90 Z1432 90),(R u50 Z2663 50),Z593⟩,⟨Z785,(R u64 Z1616 64),(R u57 Z3012 57),Z785⟩⟩,⟨⟨Z161,Z1018,(R u42 Z2135 42),Z3545⟩,⟨Z467,Z1221,Z2415,Z3801⟩,⟨Z644,Z1508,(R u62 Z2762 62),Z644⟩,⟨Z806,(R u50 (R u42 Z1726 42) 50),(R (R (R Z3258 u123 123) u125 125) u128 128),Z806⟩⟩,⟨⟨Z264,(R Z1072 u69 69),(R (R Z2222 u105 105) u123 123),Z3615⟩,⟨Z522,(R u90 Z1328 90),(R Z2484 u128 128),Z3875⟩,⟨Z699,Z1553,Z2833,Z699⟩,⟨(R u50 Z883 50),Z1818,Z3324,(R u50 Z883 50)⟩⟩,⟨⟨(R u71 Z321 71),Z1125,(R (R Z2275 u106 106) u124 124),Z3666⟩,⟨Z560,(R (R Z1390 u89 89) u123 123),Z2615,(R (R Z4014 u60 60) u124 124)⟩,⟨(R u71 Z742 71),Z1588,(R Z2907 u128 128),(R u71 Z742 71)⟩,⟨Z935,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3390,Z935⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z950,Z1905,Z3436⟩,⟨(R u7 Z338 7),(R u7 Z1141 7),(R u37 Z2291 37),Z3708⟩,⟨Z571,Z1399,(R (R Z2641 u113 113) u123 123),Z4078⟩,⟨(R u71 Z751 71),Z1594,(R u57 Z2921 57),(R u71 Z751 71)⟩⟩,⟨⟨(R u65 Z68 65),Z989,Z2053,Z3510⟩,⟨Z410,Z1195,(R (R Z2378 u106 106) u126 126),Z3776⟩,⟨Z598,Z1469,Z2700,Z598⟩,⟨Z794,Z1643,(R u62 (R u57 Z3110 57) 62),Z794⟩⟩,⟨⟨Z183,Z1028,(R (R u42 Z2143 42) u58 58),Z3575⟩,⟨(R u90 Z480 90),Z1226,(R Z2434 u103 103),Z3833⟩,⟨Z654,(R u62 Z1516 62),(R u50 Z2772 50),Z654⟩,⟨(R u65 Z840 65),(R (R (R Z1759 u97 97) u106 106) u114 114),(R u64 (R u62 Z3266 62) 64),(R u65 Z840 65)⟩⟩,⟨⟨Z287,Z1098,Z2230,Z3644⟩,⟨Z535,Z1341,(R u57 (R u50 Z2493 50) 57),Z3880⟩,⟨Z704,Z1565,Z2841,Z704⟩,⟨Z902,Z1844,Z3337,Z902⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z958,(R u101 Z1934 101),Z3451⟩,⟨(R u71 Z362 71),(R u71 Z1163 71),(R u101 Z2317 101),Z3715⟩,⟨Z576,(R u90 Z1421 90),(R (R Z2646 u113 113) u123 123),(R (R Z4159 u60 60) u124 124)⟩,⟨Z769,Z1600,(R u57 Z2925 57),Z769⟩⟩,⟨⟨Z87,Z995,Z2057,Z3521⟩,⟨Z440,Z1210,Z2383,Z3783⟩,⟨Z609,(R (R Z1495 u89 89) u125 125),(R u101 Z2729 101),Z609⟩,⟨Z798,(R Z1655 u128 128),(R u57 Z3123 57),Z798⟩⟩,⟨⟨Z187,Z1050,Z2193,Z3589⟩,⟨Z496,Z1233,Z2463,Z3841⟩,⟨Z678,Z1529,(R (R Z2800 u114 114) u126 126),Z678⟩,⟨Z864,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u64 (R u62 Z3279 62) 64),Z864⟩⟩,⟨⟨Z292,Z1105,(R u42 Z2238 42),Z3653⟩,⟨(R Z544 u67 67),Z1365,(R u50 Z2544 50),Z3945⟩,⟨(R u7 Z714 7),Z1580,Z2886,(R u7 Z714 7)⟩,⟨Z917,Z1864,Z3373,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z968 u67 67),(R u101 Z1939 101),Z3469⟩,⟨(R u71 Z366 71),(R u71 Z1172 71),(R u62 (R u42 Z2341 42) 62),Z3724⟩,⟨Z583,Z1426,Z2657,Z583⟩,⟨Z780,Z1606,(R (R u57 Z2929 57) u58 58),Z780⟩⟩,⟨⟨Z158,Z1002,(R u57 Z2076 57),Z3530⟩,⟨(R u42 Z453 42),Z1217,Z2409,Z3789⟩,⟨Z635,(R (R Z1499 u89 89) u125 125),Z2753,Z635⟩,⟨Z802,Z1712,Z3211,Z802⟩⟩,⟨⟨(R Z191 u67 67),Z1060,(R Z2218 u105 105),Z3596⟩,⟨Z503,(R u57 Z1253 57),Z2474,Z3868⟩,⟨Z685,(R u90 Z1537 90),Z2806,Z685⟩,⟨Z876,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3319,Z876⟩⟩,⟨⟨(R Z298 u69 69),Z1121,Z2267,Z3661⟩,⟨Z548,Z1384,(R (R u50 Z2566 50) u58 58),Z3995⟩,⟨(R u71 Z736 71),Z1584,Z2898,(R u71 Z736 71)⟩,⟨Z924,Z1868,Z3385,Z924⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z977,Z2011,Z3486⟩,⟨(R u71 Z370 71),Z1183,(R u62 (R u42 Z2348 42) 62),Z3756⟩,⟨Z594,(R u90 Z1434 90),Z2679,Z594⟩,⟨Z787,Z1627,(R u57 Z3013 57),Z787⟩⟩,⟨⟨Z179,Z1021,(R (R u42 Z2138 42) u58 58),Z3546⟩,⟨(R u90 Z469 90),Z1222,Z2418,Z3803⟩,⟨(R Z647 u69 69),(R u62 Z1509 62),(R u62 (R u50 Z2764 50) 62),(R Z647 u69 69)⟩,⟨Z811,(R u42 Z1727 42),(R (R (R Z3259 u123 123) u125 125) u128 128),Z811⟩⟩,⟨⟨(R Z269 u5 5),(R Z1075 u69 69),Z2223,Z3616⟩,⟨Z523,(R u122 (R u90 Z1329 90) 122),(R Z2485 u128 128),Z3876⟩,⟨Z700,Z1554,Z2834,Z700⟩,⟨Z891,Z1825,Z3327,Z891⟩⟩,⟨⟨(R u71 Z330 71),Z1126,Z2276,Z3668⟩,⟨Z564,(R (R Z1391 u89 89) u123 123),Z2616,(R (R Z4047 u60 60) u124 124)⟩,⟨(R u71 Z745 71),Z1589,(R Z2909 u128 128),(R u71 Z745 71)⟩,⟨(R Z943 u3 3),(R u101 Z1891 101),Z3401,(R Z943 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z952,(R u37 Z1910 37),Z3437⟩,⟨(R u7 Z339 7),(R u7 Z1145 7),(R u37 Z2294 37),Z3710⟩,⟨Z572,Z1400,(R (R Z2642 u113 113) u123 123),(R (R Z4111 u60 60) u124 124)⟩,⟨Z758,Z1595,(R u57 Z2922 57),Z758⟩⟩,⟨⟨(R u65 Z69 65),Z991,Z2054,Z3512⟩,⟨(R u65 Z415 65),Z1205,(R (R Z2380 u106 106) u126 126),Z3778⟩,⟨Z599,Z1470,(R u37 Z2716 37),Z599⟩,⟨Z795,Z1644,(R u62 (R u57 Z3111 57) 62),Z795⟩⟩,⟨⟨Z184,Z1032,Z2170,Z3577⟩,⟨(R u90 Z483 90),Z1227,Z2435,Z3835⟩,⟨Z663,(R u62 Z1520 62),(R u62 Z2773 62),Z663⟩,⟨(R u65 Z843 65),(R (R (R Z1763 u97 97) u106 106) u114 114),(R u64 (R u62 Z3267 62) 64),(R u65 Z843 65)⟩⟩,⟨⟨Z288,Z1100,Z2232,Z3645⟩,⟨Z538,Z1362,(R u57 (R u50 Z2497 50) 57),Z3881⟩,⟨Z705,Z1566,Z2843,Z705⟩,⟨(R u90 Z904 90),Z1845,Z3339,(R u90 Z904 90)⟩⟩⟩,⟨⟨⟨Z35,Z961,(R u101 Z1936 101),Z3454⟩,⟨(R u71 Z363 71),(R u71 Z1167 71),Z2329,Z3716⟩,⟨Z577,(R u90 Z1422 90),Z2647,(R (R Z4162 u60 60) u124 124)⟩,⟨Z770,Z1603,(R u57 Z2926 57),Z770⟩⟩,⟨⟨Z141,Z996,(R u57 (R u42 Z2067 42) 57),Z3524⟩,⟨Z441,Z1212,Z2388,Z3784⟩,⟨(R Z621 u5 5),(R (R Z1496 u89 89) u125 125),(R u101 Z2736 101),(R Z621 u5 5)⟩,⟨Z799,(R Z1656 u128 128),(R u64 (R u62 Z3172 62) 64),Z799⟩⟩,⟨⟨(R Z188 u67 67),Z1051,Z2194,Z3591⟩,⟨Z497,(R u57 Z1248 57),Z2465,Z3854⟩,⟨Z679,(R u90 Z1531 90),(R (R Z2801 u114 114) u126 126),Z679⟩,⟨Z865,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u64 (R u62 Z3280 62) 64),Z865⟩⟩,⟨⟨Z293,Z1107,Z2254,Z3656⟩,⟨(R Z545 u67 67),Z1366,(R (R u50 Z2562 50) u58 58),(R (R Z3957 u60 60) u124 124)⟩,⟨(R u7 Z720 7),Z1581,Z2888,(R u7 Z720 7)⟩,⟨Z919,Z1865,Z3375,Z919⟩⟩⟩,⟨⟨⟨Z61,(R Z969 u67 67),(R u101 Z1940 101),Z3472⟩,⟨(R u71 Z367 71),(R u71 Z1174 71),(R u42 Z2342 42),Z3750⟩,⟨Z591,Z1428,(R u50 Z2659 50),Z591⟩,⟨Z782,(R u64 Z1610 64),(R u57 Z3010 57),Z782⟩⟩,⟨⟨Z159,Z1008,(R u57 Z2080 57),Z3531⟩,⟨(R u42 Z455 42),Z1219,Z2411,Z3791⟩,⟨Z637,Z1500,(R u62 (R u50 Z2758 50) 62),Z637⟩,⟨Z803,(R u42 Z1723 42),Z3237,Z803⟩⟩,⟨⟨Z247,Z1064,(R (R Z2219 u105 105) u123 123),Z3613⟩,⟨Z509,(R u57 Z1254 57),Z2476,Z3873⟩,⟨Z687,(R u90 Z1538 90),Z2824,Z687⟩,⟨(R u50 Z877 50),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3321,(R u50 Z877 50)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1123,(R (R Z2270 u106 106) u124 124),Z3663⟩,⟨Z551,(R Z1388 u89 89),(R (R u50 Z2567 50) u58 58),(R (R Z3996 u60 60) u124 124)⟩,⟨(R u71 Z739 71),Z1585,Z2901,(R u71 Z739 71)⟩,⟨Z926,Z1869,Z3386,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z979,(R Z2035 u39 39),Z3501⟩,⟨Z386,Z1187,Z2359,Z3762⟩,⟨Z595,Z1437,Z2680,Z595⟩,⟨Z788,Z1634,(R u57 Z3014 57),Z788⟩⟩,⟨⟨Z180,Z1022,(R (R u42 Z2140 42) u58 58),Z3550⟩,⟨(R u90 Z472 90),Z1223,Z2420,Z3823⟩,⟨(R Z649 u69 69),(R u62 Z1510 62),(R u50 Z2766 50),(R Z649 u69 69)⟩,⟨(R u1 Z814 1),(R u50 (R u42 Z1729 42) 50),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u1 Z814 1)⟩⟩,⟨⟨(R Z270 u5 5),Z1076,(R u42 Z2225 42),Z3619⟩,⟨Z525,(R u122 (R u90 Z1330 90) 122),(R Z2486 u128 128),Z3877⟩,⟨Z701,Z1555,Z2836,Z701⟩,⟨(R u90 Z892 90),Z1828,Z3328,(R u90 Z892 90)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1127,(R u37 Z2278 37),Z3670⟩,⟨Z568,(R Z1392 u123 123),Z2618,Z4057⟩,⟨(R u71 Z746 71),Z1590,(R Z2910 u128 128),(R u71 Z746 71)⟩,⟨Z945,(R u101 Z1892 101),Z3432,Z945⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2262228 ok2262228)
