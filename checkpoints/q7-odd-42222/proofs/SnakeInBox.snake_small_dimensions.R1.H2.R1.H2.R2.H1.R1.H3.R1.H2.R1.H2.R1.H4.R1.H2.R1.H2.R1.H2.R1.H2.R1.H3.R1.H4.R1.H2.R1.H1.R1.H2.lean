import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2488221 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (lf 12013838499) (lf 1925325) (lf 7449976939)) (node (node (lf 1433759) (lf 3473791) (lf 1433759) (lf 1433759)) (lf 7181131819) (lf 1540282755513507862) (lf 132507192074417)) (node (lf 2080579607) (lf 103915996995733) (lf 53332555767837) (lf 9445881521099734106334)) (node (lf 121506572230805) (lf 8523341883) (lf 141302345474209) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3227993) (lf 4630814725) (lf 4630814725)) (lf 125906229436579) (lf 15906611405) (lf 7315693645)) (node (node (lf 7674638256168252833928) (lf 109962437656616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1351139265060569100) (lf 1777753) (lf 2023603)) (node (lf 84626873552489231146975240) (lf 170428060712982) (lf 123709890928797) (lf 141304359002353)) (node (lf 6375596055) (lf 1441222253261226016) (lf 13134568226422339960868) (lf 3211559))) (node (node (node (lf 40133852209157) (lf 3539301) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774371) (lf 132505178579145) (lf 69826572574827)) (node (node (lf 15944596496403) (lf 1523770) (lf 15944596496403) (lf 15944596496403)) (lf 16040452263) (lf 123709622509721) (lf 16577781975)) (node (lf 7969822190145161560200) (lf 12416614552) (lf 69825498701855) (lf 3326211)) (node (lf 2214846493) (lf 117111747289221) (lf 13208364209916567142438) (lf 3457325))) (node (node (node (lf 900803498022609028) (lf 3482023) (lf 900803498022609028) (lf 900803498022609028)) (lf 97318121824421) (lf 51132995510293) (lf 140203773485231)) (node (node (lf 117108525670547) (lf 1966192) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849705) (lf 16846135515) (lf 141304224522429)) (node (lf 837756402579759250) (lf 139100906021045) (lf 53332690051161) (lf 3211535)) (node (lf 88521223381137) (lf 119310502125765) (lf 62129454227497) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 5436448837) (lf 15906726115)) (node (node (lf 5435957261) (lf 92369177608216) (lf 5435957261) (lf 5435957261)) (lf 129204361715875) (lf 119311441748167) (lf 141303419347121)) (node (lf 5838659603) (lf 101716973625493) (lf 51132995575837) (lf 9445881518900173848766)) (node (lf 121508719730829) (lf 140200551866543) (lf 8302034753247350751392) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3277151) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 1712209) (lf 139104396091627)) (node (node (lf 1812127763) (lf 131952670539816) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 53332287348809) (lf 1859795)) (node (lf 84628054252200188107194376) (lf 466997) (lf 139103053717709) (lf 141304291885296)) (node (lf 10805829783) (lf 46734143692805) (lf 130307497435301) (lf 3326247))) (node (node (node (lf 40134926016521) (lf 3506535) (lf 40134926016521) (lf 40134926016521)) (lf 126455515504802) (lf 132505178546321) (lf 69826572574767)) (node (node (lf 46731190509587) (lf 1638472) (lf 46731190509587) (lf 46731190509587)) (lf 3288719401) (lf 119311307448473) (lf 16980598971)) (node (lf 50031738724379) (lf 1414164371814563866) (lf 12913288357382577635358) (lf 3424517)) (node (lf 2214830105) (lf 1630279) (lf 8781695141208057757862) (lf 3391797))) (node (node (node (lf 1946263557) (lf 3449251) (lf 1946263557) (lf 1946263557)) (lf 101716168319113) (lf 121510599237829) (lf 1144045712696983726)) (node (node (lf 117108525703317) (lf 139654889193596) (lf 117108525703317) (lf 117108525703317)) (lf 131953275027600) (lf 14967070875) (lf 1153060609606779068)) (node (lf 18143888236557) (lf 138551150198940) (lf 53332555800657) (lf 3326223)) (node (lf 725166411895472272) (lf 128107668906183) (lf 128108608659657) (lf 3440961)))) (node (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (lf 3557105701) (lf 5167947789) (lf 1941613)) (node (node (lf 5436219409) (lf 117657945423896) (lf 5436219409) (lf 5436219409)) (lf 128654538793122) (lf 122609976533143) (lf 9445818464107210014896)) (node (lf 118207768879251) (lf 828761849185206420) (lf 123709890978005) (lf 8658083965)) (node (lf 8117414157133615939724) (lf 139650796044446) (lf 9445746396616225063072) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (lf 2751782947) (lf 53331750395921) (lf 139104396091597)) (node (node (lf 12013707411) (lf 117659824472116) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 53332287332377) (lf 1024101)) (node (lf 88520954912905) (lf 466969) (lf 8265136760400524181660) (lf 3187075)) (node (lf 12819095707) (lf 11953940561512800755716) (lf 1062975421309026468) (lf 3457321))) (node (node (node (lf 92919001325701) (lf 3260783) (lf 92919001325701) (lf 92919001325701)) (lf 57727649128487) (lf 14430150867) (lf 13503521126143666995246)) (node (node (lf 29138736029701) (lf 1736788) (lf 29138736029701) (lf 29138736029701)) (lf 401449) (lf 1008925627905540248) (lf 16846250171)) (node (lf 120407194837147) (lf 105016045559979) (lf 140202833862871) (lf 3383707)) (node (lf 6509830173) (lf 15436677319) (lf 1908841) (lf 3408183))) (node (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (lf 8560081976655523119240) (lf 990910679573217476) (lf 111225344864161882050265136)) (node (lf 99516339626117) (lf 12148170899) (lf 1810525) (lf 1720445434923434046)) (node (lf 10477894764999764770828) (lf 4228341791) (lf 106390194929471083827036192) (lf 3358995)) (node (lf 1008894837687255184) (lf 8560226109437932765320) (lf 128108608430249) (lf 3547567)))) (node (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (lf 3557072901) (lf 15906513101) (lf 68727060930637)) (node (node (lf 14026940553) (lf 123155772080156) (lf 14026940553) (lf 14026940553)) (lf 1351106279309082636) (lf 9076798002144061571222) (lf 9445818463007429755056)) (node (lf 117658348609682) (lf 3825524759) (lf 121510733455517) (lf 8658067569)) (node (lf 2214846487) (lf 1441222253663944752) (lf 15772475619) (lf 3359007))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 13745036271621) (lf 13745036271621)) (lf 6912532515) (lf 62127843385361) (lf 1135039063399416012)) (node (node (lf 12013756563) (lf 1474612) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 123709622509781) (lf 827445)) (node (lf 7969714099905612644488) (lf 31339638497305) (lf 53332690034775) (lf 3252619)) (node (lf 14966841503) (lf 125908377215173) (lf 61029808136231) (lf 3195179))) (node (node (node (lf 110511187435657) (lf 3375473) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826477860678582308) (lf 14430134419) (lf 132507192090799)) (node (node (lf 86321931657363) (lf 138552827412566) (lf 86321931657363) (lf 86321931657363)) (lf 925745) (lf 6241869851) (lf 139105067180221)) (node (lf 102815008776339) (lf 9224227824150620029082) (lf 1008928926708973726) (lf 3326217)) (node (lf 6509830161) (lf 99135754527527676485877828) (lf 62129454243913) (lf 3522871))) (node (node (node (lf 385041) (lf 3539325) (lf 385041) (lf 385041)) (lf 1400875) (lf 990910679573102740) (lf 132507192107241)) (node (lf 6641530511650192507012) (lf 1482805) (lf 51133398294557) (lf 141304358953151)) (node (lf 10478164982626875768844) (lf 1040447) (lf 123710025212065) (lf 3277079)) (node (lf 2886000675) (lf 876621) (lf 132506789159081) (lf 3424585))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (lf 11476983971) (lf 1925339) (lf 7315742763)) (node (node (lf 11678236816) (lf 3506559) (lf 11678236816) (lf 11678236816)) (lf 58827026554915) (lf 1540279456911376406) (lf 141303419347177)) (node (lf 47830836387863) (lf 99517816152213) (lf 68725987057741) (lf 9445881521099734106302)) (node (lf 103914654638229) (lf 69823216705583) (lf 123709622460577) (lf 3473689))) (node (node (node (lf 78582687194285503361908741) (lf 3178845) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517145063557) (lf 14832738445) (lf 8389501005)) (node (node (lf 1204243) (lf 116559507521576) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 53332287348821) (lf 2056419)) (node (lf 84628054252200188107210772) (lf 1396149973103722518) (lf 139103322218701) (lf 141304359002337)) (node (lf 6375858207) (lf 1613893) (lf 130307497681093) (lf 3227943))) (node (node (node (lf 40134925950981) (lf 3359079) (lf 40134925950981) (lf 40134925950981)) (lf 127005338443943) (lf 132506252353741) (lf 62129856929839)) (node (node (lf 29138736029715) (lf 138550948364346) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 119311441666201) (lf 17114833147)) (node (lf 1269787) (lf 12416516248) (lf 69825364451415) (lf 3350935)) (node (lf 2214846489) (lf 125908377182341) (lf 128108608413863) (lf 3522861))) (node (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (lf 97318121824393) (lf 12544200349672429617172) (lf 140203773452463)) (node (node (lf 117110136283283) (lf 138554572243056) (lf 117110136283283) (lf 117110136283283)) (lf 132503030800529) (lf 14832853147) (lf 139104127525053)) (node (lf 981871590655615122) (lf 139100906021021) (lf 53332690051153) (lf 3244303)) (node (lf 123705863938201) (lf 110514274869385) (lf 57731139051561) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (lf 2751766563) (lf 6241787981) (lf 15906726059)) (node (node (lf 2214731785) (lf 98966247473176) (lf 2214731785) (lf 2214731785)) (lf 129205167055019) (lf 122610110881943) (lf 132507057660081)) (node (lf 5838725143) (lf 103915996881045) (lf 68725718556701) (lf 9408965512754617893054)) (node (lf 6936696433977169445004) (lf 140200551866527) (lf 9445746397716005191840) (lf 3244315))) (node (node (node (lf 11074117765) (lf 3293535) (lf 11074117765) (lf 11074117765)) (lf 810740302977712260) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 1234000593027235859) (lf 1376296) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 7449468971) (lf 53332287348761) (lf 1859763)) (node (lf 88520954929301) (lf 3825639465) (lf 121510330736797) (lf 141304291786976)) (node (lf 12819112095) (lf 55530236715013) (lf 1062977070778040516) (lf 3375401))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 132506252353681) (lf 69826438324327)) (node (node (lf 15944596496389) (lf 117661971955796) (lf 15944596496389) (lf 15944596496389)) (lf 401455) (lf 123709622395033) (lf 17114816747)) (node (lf 10404368998033204142098) (lf 172627486793770) (lf 123710025195735) (lf 3449251)) (node (lf 53328528777241) (lf 56630687899719) (lf 9076843046387410583718) (lf 3424565))) (node (node (node (lf 5167620109) (lf 3187075) (lf 5167620109) (lf 5167620109)) (lf 128105521160357) (lf 121510599237781) (lf 1974385)) (node (lf 99516071190661) (lf 131953274978448) (lf 14698569883) (lf 1139548160517701820)) (node (lf 51129505521691) (lf 1564735) (lf 106389051217826615441096736) (lf 3408145)) (node (lf 1008894837821505688) (lf 119310502125705) (lf 128108608659625) (lf 3473729)))) (node (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (lf 2751766533) (lf 7315628109) (lf 7584194667)) (node (node (lf 82209907429036952849055752) (lf 123155503644696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288686605) (lf 135804116066455) (lf 8892402629997261095088)) (node (lf 118208171548823) (lf 846776247694688404) (lf 139103322218715) (lf 8658083953)) (node (lf 8117414155484147122316) (lf 139650795946142) (lf 15504023779) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (lf 3154452519) (lf 62127843418129) (lf 139104127590605)) (node (node (lf 10403111059) (lf 123157382692916) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 48933972287513) (lf 1024085)) (node (lf 119309428007061) (lf 3825541145) (lf 9298167940976811278492) (lf 3195139)) (node (lf 14966579355) (lf 11953940565911115702276) (lf 1062977070777794724) (lf 3506473))) (node (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (lf 57728185999399) (lf 14698586323) (lf 13503584176538450182190)) (node (node (lf 46730922074117) (lf 123159664394326) (lf 46730922074117) (lf 46730922074117)) (lf 3288670225) (lf 1008925627771322520) (lf 16846119099)) (node (lf 102814874558611) (lf 105016045559963) (lf 140202833862815) (lf 3178761)) (node (lf 2214797329) (lf 15436792007) (lf 62129454243941) (lf 3424567))) (node (node (node (lf 112159850864772) (lf 3416479) (lf 112159850864772) (lf 112159850864772)) (lf 8560118005452542083208) (lf 990910679573217428) (lf 111225898279995991998988336)) (node (lf 117108525670533) (lf 12550824099) (lf 53332555817045) (lf 1720445434923302974)) (node (lf 10478164982626875818004) (lf 8523341883) (lf 106390194929469984315408416) (lf 3424531)) (node (lf 1335331) (lf 8560262138234951729288) (lf 132506789388489) (lf 3178821)))) (node (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (lf 6778429477) (lf 14832738501) (lf 8389533805)) (node (node (lf 11879587985) (lf 131951865233436) (lf 11879587985) (lf 11879587985)) (lf 1351139265060618276) (lf 9076770979996205891734) (lf 2056439)) (node (lf 1253401) (lf 4228177943) (lf 139103053766813) (lf 8658067553)) (node (lf 6375612447) (lf 1441222253663944736) (lf 15504007331) (lf 3490079))) (node (node (node (lf 22541129293829) (lf 3391845) (lf 22541129293829) (lf 22541129293829)) (lf 6912598055) (lf 62128917192721) (lf 1135039063399366860)) (node (node (lf 14161240211) (lf 138550545711156) (lf 14161240211) (lf 14161240211)) (lf 12819226795) (lf 119311441764553) (lf 696373)) (node (lf 7969822190145161576596) (lf 3825541145) (lf 69825498701915) (lf 3260675)) (node (lf 8191210140627843104918) (lf 117111478853765) (lf 1612349146718330950) (lf 3309867))) (node (node (node (lf 110512261177481) (lf 3408241) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826474012186542088) (lf 14698569875) (lf 140203907735783)) (node (node (lf 99516071190675) (lf 1835104) (lf 99516071190675) (lf 99516071190675)) (lf 3288670225) (lf 6376087579) (lf 139105067049149)) (node (lf 120407194820755) (lf 9224218816401005428890) (lf 1144037465621479582) (lf 3178765)) (node (lf 87046200935750735069642768) (lf 99135754527527676485877768) (lf 62129454243881) (lf 3359035))) (node (node (node (lf 148437157003280) (lf 3359103) (lf 148437157003280) (lf 148437157003280)) (lf 3959808043) (lf 1761367) (lf 141303419363565)) (node (lf 1237015) (lf 1387139475112755220) (lf 68725718605853) (lf 141304358887647)) (node (lf 88521223397525) (lf 8523341871) (lf 123709890961617) (lf 3293463)) (node (lf 1306066984232058915) (lf 876635) (lf 1080992019110232232) (lf 3457353))))) (node (node (node (node (node (lf 141839281831940) (lf 3260747) (lf 141839281831940) (lf 141839281831940)) (lf 12013854883) (lf 15705260236) (lf 7449960491)) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (lf 10994736881380318601250) (lf 12617996333166656798742) (lf 132507057856721)) (node (lf 5838675991) (lf 103916265447589) (lf 53332555702301) (lf 9445881521099733975230)) (node (lf 121508719763613) (lf 69823216705567) (lf 141302345375905) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3211615) (lf 10000343173) (lf 10000343173)) (lf 125906229469349) (lf 15906480269) (lf 110016824881924623630630988)) (node (node (lf 1543675923) (lf 123156577386536) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 48934106603593) (lf 2056403)) (node (lf 84628054252196339615170568) (lf 170428463366166) (lf 123709890863261) (lf 141304358904033)) (node (lf 86441664369572614550798358) (lf 55530505183301) (lf 130307766132933) (lf 3260711))) (node (node (node (lf 22541666230281) (lf 3424615) (lf 22541666230281) (lf 22541666230281)) (lf 95668787273890) (lf 132506252353737) (lf 69826572574823)) (node (node (lf 46730922074131) (lf 125357748158536) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 123709622493385) (lf 16980599019)) (node (lf 32437673631771) (lf 1531963) (lf 69825364418591) (lf 3391749)) (node (lf 6509830175) (lf 954875284611965060) (lf 9076870068535266394310) (lf 3457327))) (node (node (node (lf 1140957189) (lf 3539313) (lf 1140957189) (lf 1140957189)) (lf 101716705222821) (lf 119311307530437) (lf 1080995317913796782)) (node (node (lf 86321931657349) (lf 2064508) (lf 86321931657349) (lf 86321931657349)) (lf 97318457376912) (lf 14967070931) (lf 1153060609606910172)) (node (lf 1286173) (lf 139100905971869) (lf 53332690018385) (lf 3260687)) (node (lf 123705863938193) (lf 119311039013063) (lf 62129453998121) (lf 3375425)))) (node (node (node (node (lf 10872832132) (lf 3211601) (lf 10872832132) (lf 10872832132)) (lf 55528088969251) (lf 7315529805) (lf 16040943787)) (node (node (lf 3288473609) (lf 109961363914776) (lf 3288473609) (lf 3288473609)) (lf 129205167022243) (lf 122609976631495) (lf 141303419117745)) (node (lf 10256777031044749778962) (lf 846777897163571364) (lf 68725718491165) (lf 2105473)) (node (lf 8117288054694580748428) (lf 105015844126878) (lf 9445746397716005126304) (lf 3277083))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (lf 1026919682161262724) (lf 62127843418185) (lf 139104396091621)) (node (node (lf 10134659219) (lf 109963242962996) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 48934106505241) (lf 1728691)) (node (lf 88520954929289) (lf 3825639449) (lf 139103053717661) (lf 141304157569248)) (node (lf 14966595743) (lf 46734412128261) (lf 1062977070778040484) (lf 3408169))) (node (node (node (lf 9740205143287027277828) (lf 3211631) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 22542605918217) (lf 1008921229187940496) (lf 69826438324271)) (node (node (lf 29139004497941) (lf 123159530176596) (lf 29139004497941) (lf 29139004497941)) (lf 3288719401) (lf 1008925627905638600) (lf 17114816731)) (node (lf 10404369013426501148690) (lf 172627486793754) (lf 140202833862875) (lf 3482023)) (node (lf 2214830097) (lf 127008023060679) (lf 9076870068535266164902) (lf 3473717))) (node (node (node (lf 9887797112474236461060) (lf 3219847) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6789194545579406164104) (lf 119311307415701) (lf 62129856946257)) (node (lf 117108257235077) (lf 12550840499) (lf 16846119067) (lf 1153060608667254972)) (node (lf 15944730714125) (lf 516155) (lf 106390194929471084095537184) (lf 3457297)) (node (lf 1008894837821505680) (lf 8560262142083443769540) (lf 132506789404873) (lf 3506497)))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (lf 6778331173) (lf 14027432133) (lf 8389501035)) (node (node (lf 10805715085) (lf 125354526933016) (lf 10805715085) (lf 10805715085)) (lf 7315267627) (lf 9076798002144061571270) (lf 9445818464107209818288)) (node (lf 86871620378770) (lf 846777897163456660) (lf 123709890977949) (lf 8658083937)) (node (lf 8117414157133615890572) (lf 8657559585) (lf 15772459235) (lf 3473693))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6912548903) (lf 62128917192777) (lf 1135039063399416036)) (node (node (lf 12013723795) (lf 125356405981236) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 53332287234073) (lf 1024053)) (node (lf 119309428072601) (lf 3825639465) (lf 9298154428528259072156) (lf 3219847)) (node (lf 12819095703) (lf 117111747322053) (lf 1892455) (lf 3522857))) (node (node (node (lf 110512261111941) (lf 3309935) (lf 110512261111941) (lf 110512261111941)) (lf 57727112241161) (lf 14295916691) (lf 132507192090855)) (node (node (lf 46731190509573) (lf 131955757547606) (lf 46731190509573) (lf 46731190509573)) (lf 7583703081) (lf 1794139) (lf 2072701)) (node (lf 120407060603027) (lf 103916399583387) (lf 140202699612375) (lf 3211529)) (node (lf 53328528744465) (lf 1646665) (lf 57731273498697) (lf 3473719))) (node (node (node (lf 112160656171140) (lf 3473789) (lf 112160656171140) (lf 112160656171140)) (lf 8560118009301034123400) (lf 972894631594852500) (lf 111225898279995991730552880)) (node (lf 117110136348821) (lf 12550824083) (lf 68725987057755) (lf 14093889002892771967038)) (node (lf 10478164982626875817996) (lf 516143) (lf 123710025212121) (lf 3277077)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 132506789388457) (lf 3227973)))) (node (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (lf 99517145063587) (lf 15906480325) (lf 7584194637)) (node (node (lf 14027071633) (lf 1277980) (lf 14027071633) (lf 14027071633)) (lf 1351139265060618252) (lf 9076798002144061472918) (lf 2023651)) (node (lf 13745439023113) (lf 170428463513638) (lf 123709890928845) (lf 8657969249)) (node (lf 2080595991) (lf 1441222253663879200) (lf 15772442787) (lf 3178785))) (node (node (node (lf 40133315338245) (lf 3424613) (lf 40133315338245) (lf 40133315338245)) (lf 10847144907794660253730) (lf 12396644407632368042000) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 109963645616186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452267) (lf 119311441764505) (lf 17114783975)) (node (lf 7969822186296669536392) (lf 101716973658265) (lf 69825498701911) (lf 3285391)) (node (lf 1318945) (lf 125907571875973) (lf 1612349146718330918) (lf 3391789))) (node (node (node (lf 110512261243017) (lf 3441009) (lf 110512261243017) (lf 110512261243017)) (lf 89464347826477860678582280) (lf 981902380739747986) (lf 140203907735727)) (node (node (lf 117108257235091) (lf 1867876) (lf 117108257235091) (lf 117108257235091)) (lf 7583703081) (lf 14967087323) (lf 141304224653533)) (node (lf 120409073901723) (lf 9224227823600260169882) (lf 1144036915530088606) (lf 3195149)) (node (lf 123705863954589) (lf 99135754527527676485861384) (lf 57731273269289) (lf 3391803))) (node (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (lf 3959775267) (lf 52232775720983) (lf 132507192107217)) (node (lf 1677910035) (lf 103916265447603) (lf 53332555767885) (lf 141304358887615)) (node (lf 103914654638235) (lf 4228341807) (lf 141302345474265) (lf 3375385)) (node (lf 11208532131) (lf 181426532859980) (lf 1080992018976014504) (lf 3490121))))) (node (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (lf 8338730055520019054755) (lf 1679437) (lf 16040960235)) (node (node (lf 1140957193) (lf 3244417) (lf 1140957193) (lf 1140957193)) (lf 102816082649251) (lf 1540282755446259734) (lf 141303419347153)) (node (lf 2080563219) (lf 103916265447573) (lf 68725987057693) (lf 9445881521099197104318)) (node (lf 103914386137229) (lf 8523341871) (lf 9445746397716005191888) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3244383) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 8707854109071898083468) (lf 132507057873125)) (node (node (lf 1812111379) (lf 125355600674856) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 48934106603545) (lf 2056371)) (node (lf 84628054252200188107210760) (lf 1515577) (lf 139103322218653) (lf 141304224686305)) (node (lf 10805829787) (lf 55531042054213) (lf 128108474179749) (lf 3309863))) (node (node (node (lf 40133852274697) (lf 3457383) (lf 40133852274697) (lf 40133852274697)) (lf 126455515512999) (lf 123709085524113) (lf 62129856897071)) (node (node (lf 29139004465171) (lf 131954818023496) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 123709622493337) (lf 16980599003)) (node (lf 32437539397651) (lf 34638576050203) (lf 12913153249393756520478) (lf 3416479)) (node (lf 18143888220177) (lf 1026932878649892996) (lf 9076870068535266394278) (lf 3375413))) (node (node (node (lf 1946296333) (lf 3252619) (lf 1946296333) (lf 1946296333)) (lf 97318121808009) (lf 121510330785989) (lf 1144046262788374702)) (node (node (lf 99516339658901) (lf 2080894) (lf 99516339658901) (lf 99516339658901)) (lf 131953275027624) (lf 16846151899) (lf 1153060609606910140)) (node (lf 18143888236565) (lf 103916332548252) (lf 53332689952801) (lf 3293455)) (node (lf 123705863905425) (lf 128107132035271) (lf 132506789404901) (lf 3408193)))) (node (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (lf 6778298403) (lf 5436448781) (lf 9224444023324234498218)) (node (node (lf 5435957257) (lf 116558433779736) (lf 5435957257) (lf 5435957257)) (lf 102266259726498) (lf 118211661586583) (lf 9445818464107210014928)) (node (lf 87421443301523) (lf 846777897163571348) (lf 105181121531399715726983244) (lf 70927023841377)) (node (lf 8117414157133615939732) (lf 139650796044462) (lf 9445746397715736690848) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3342687) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 62128917192781) (lf 132507057823949)) (node (node (lf 10403094675) (lf 116560312827956) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122169894) (lf 53332287332425) (lf 1126035161941164210)) (node (lf 119309428007063) (lf 466985) (lf 139103053652125) (lf 3162371)) (node (lf 10671579287) (lf 11953868503918762827780) (lf 1044961022799544484) (lf 3424553))) (node (node (node (lf 9740205152083120300036) (lf 3244399) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 57727112241189) (lf 1080978823225868432) (lf 69826438291503)) (node (node (lf 46731190542357) (lf 125358553464916) (lf 46731190542357) (lf 46731190542357)) (lf 7583703087) (lf 977398781112287384) (lf 17114816699)) (node (lf 102815008792731) (lf 1414164371814563866) (lf 123710025195679) (lf 3547567)) (node (lf 53328528777233) (lf 14362935495) (lf 9076870067985174806694) (lf 3359031))) (node (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123428) (lf 121510330671253) (lf 111225898279995991999184944)) (node (lf 117110136316053) (lf 12148170915) (lf 9224371956933029675162) (lf 2089087)) (node (lf 51129237020685) (lf 4228341807) (lf 106390194929471084095471648) (lf 3490065)) (node (lf 1008894837821472912) (lf 7969930299079227113608) (lf 132506789404841) (lf 3522881)))) (node (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (lf 55528088969221) (lf 14832771277) (lf 7584194661)) (node (node (lf 10805715081) (lf 1245208) (lf 10805715081) (lf 10805715081)) (lf 7315169293) (lf 8191327264458147414166) (lf 9445818464106941382832)) (node (lf 117658348617879) (lf 4228325399) (lf 139103053766869) (lf 70926889525345)) (node (lf 1302559) (lf 1441185969377509408) (lf 15369789603) (lf 3522845))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 3154436131) (lf 53331750363153) (lf 1080994218402152652)) (node (node (lf 14161207443) (lf 131953475846196) (lf 14161207443) (lf 14161207443)) (lf 16040468655) (lf 12691792317210438467608) (lf 827477)) (node (lf 6789122479188201341064) (lf 3825639449) (lf 1826911) (lf 3227907)) (node (lf 14966579351) (lf 125907840344261) (lf 61029942616103) (lf 3162411))) (node (node (node (lf 92919001391241) (lf 3342703) (lf 92919001391241) (lf 92919001391241)) (lf 89462576903014139050622984) (lf 14698602707) (lf 140203907735787)) (node (node (lf 83418980840616371454885892) (lf 1753174) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 401425) (lf 6376104027) (lf 1711438235534458972)) (node (lf 120409073885339) (lf 9224227824150620029098) (lf 140202699579551) (lf 3227913)) (node (lf 6509830169) (lf 44535120437257) (lf 57731273498665) (lf 3506487))) (node (node (node (lf 253969) (lf 3506557) (lf 253969) (lf 253969)) (lf 8560118009301034107016) (lf 990909030104334484) (lf 111225898279994892218925104)) (node (lf 117110136283269) (lf 837768498751226002) (lf 53332555816989) (lf 141304358985967)) (node (lf 10478164980977407000588) (lf 516127) (lf 123710025212113) (lf 3211543)) (node (lf 2885984291) (lf 8560262142083443753096) (lf 128108474212521) (lf 3375433)))) (node (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (lf 125905424130211) (lf 13758931085) (lf 8389501029)) (node (node (lf 14027202705) (lf 98967321215016) (lf 14027202705) (lf 14027202705)) (lf 1351139264657915916) (lf 9076798001593970114710) (lf 2023635)) (node (lf 48929945346069) (lf 170428463513622) (lf 139103322218709) (lf 14167680482238421401696)) (node (lf 6375596059) (lf 11806492702015035408416) (lf 1876069) (lf 3359011))) (node (node (node (lf 22541666164741) (lf 3457381) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196643) (lf 12396716465226405969936) (lf 62129856929895)) (node (node (lf 1220629) (lf 117660227125306) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 123709622509769) (lf 17114783959)) (node (lf 7969822190145161576584) (lf 12416614568) (lf 53332690001951) (lf 3318163)) (node (lf 18144022470681) (lf 125908377247941) (lf 1612345848116068390) (lf 3440941))) (node (node (node (lf 756688309946753156) (lf 3457393) (lf 756688309946753156) (lf 756688309946753156)) (lf 89464347826477860678565896) (lf 1744981) (lf 140203773485287)) (node (node (lf 99516339626131) (lf 1884262) (lf 99516339626131) (lf 99516339626131)) (lf 7583703057) (lf 14832853203) (lf 141304224653501)) (node (lf 120409073868947) (lf 103916399665309) (lf 1843297) (lf 3162383)) (node (lf 123705863954585) (lf 114912455614661) (lf 62129454227529) (lf 3440955))) (node (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (lf 7181000739) (lf 1540282755513507910) (lf 132507192107185)) (node (lf 47830433718291) (lf 103915996995749) (lf 68725987057749) (lf 140203773386943)) (node (lf 103914386186389) (lf 4228341791) (lf 123709890961569) (lf 3408153)) (node (lf 11476967587) (lf 1794253) (lf 1925227) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32475c3291171 0x36c07588ed843a 0x23c6186830f11df 0xdb4479c2d90731) (w 0x11c247ac8c111c2 0x14e42b648f78772 0x14142b948f989ee 0x14fc24048fb885e)) (q (w 0x191c2de48fd8216 0x14bc20245bd8476 0x36c00648ff8a36 0x240e111800c9203) (w 0x7740414905843a 0x21cc3e4490783ca 0x242e28984049213 0x243622582e30d2d))) (q (q (w 0x1b92487c74b0f95 0x219c40149118a3e 0x244e00283fd0e6e 0x245603e807f0719) (w 0x245e28985230809 0xc7a409c8731025 0x14a4202491981f6 0x1fba48ec5171237)) (q (w 0x115c24f491f8e9e 0x20fe430883e9243 0x1439bc7390e6d 0x1ccc43687608e73) (w 0x514491c00500f6 0x5e40b98069028e 0x249e43487e8924b 0x1f94494c87d0f9d)))) (q (q (q (w 0xe5c496c31d1257 0x24be19782d1046a 0x1aba498c87d1085 0x21cc438493388b6) (w 0x1f9a49bc7e7126b 0x80c124493990e6 0x1ec3a187689277 0x1da607a83128e87)) (q (w 0x13c3af886b0ea5 0x79c041493d80f6 0x37422a8472927f 0x1f24439877e9283) (w 0x251622884949287 0x1f4a4a3c87d0fc9 0x252643f87d390d2 0xde408286f3063e))) (q (q (w 0x114424c494b8662 0x253e3a78884929b 0x254611082290019 0x19ba4a9c1c90741) (w 0x1fa41d049558c8a 0x6bc059811492af 0x2566177800c8167 0x17ac2e3495b85e2)) (q (w 0x1154357495d8b26 0x258636486ae92bf 0x2116422886910fd 0x21ea4b1c33b073d) (w 0x50c1a6496590fa 0x14040e8856c92cf 0x1f663a787d892d3 0x1fbe3f7894f0de5))))) (q (q (q (q (w 0x1bc443dc94710f5 0xbc4071830e928f 0x25ae4b28858929f 0x126a42dc93510b5) (w 0x21cc419496d88a2 0x20dc41a487190e2 0xe624b7c7ed106b 0x11ca496c379125a)) (q (w 0x14b437449718a3e 0x25d6290847292e7 0x119635484650b5d 0xff43b0886d1001) (w 0x191c31f897780f6 0x1f3c43e877c92f3 0x21624bec12312f7 0x24a43d5485990fa))) (q (q (w 0x26064b2883092ff 0xe624c1c36d125d 0x214c3d24947928e 0x136430183fc8f4b) (w 0x1efc0bc82a10826 0xbec3e5874b0f26 0x53414083fc930b 0x20043c480770002)) (q (w 0xfec0a48284930f 0xcf4112827287f7 0x130c46b49898bee 0x263619e88aa9317) (w 0x263e4c680ef0279 0x26463a387e7072d 0x4420982a10f7a 0xc6c046808b002a)))) (q (q (q (w 0x132409e49938632 0x2624451499581de 0x231a467c995119e 0x231e45088c50bea) (w 0x265e45a85f3116d 0x1e424ccc98911b9 0x444c981791322 0xc6c046808b0026)) (q (w 0x1ee41fd89870632 0x1e400187770e6a 0x5e420982a09327 0x444c887910f7a) (w 0x23404580150026 0x1efc434883c8827 0x185c2e982a10b42 0x264622a80bc907b))) (q (q (w 0x23424cdc0dd0019 0xf4c1fa499d8992 0x11142c8499f888a 0xba404081ec9343) (w 0x23724d1c275027e 0x268e4ce89a30bee 0x1bb2477c8ef1169 0x22ec1e983f50b0a)) (q (w 0x7b4477898906ce 0x4fc09e82e90102 0x23122c2c27504e6 0x236a462c8ad044a) (w 0x23142c288ef8996 0xcf445c458584e6 0x26642fb88b4934b 0x22ac4d285851192)))))) (q (q (q (q (q (w 0x1404312866b112e 0x13c423d81650a16 0x26944d145858c22 0x228c4c7889e916b) (w 0x23244ce88b5113f 0x1894287866b0abe 0x228e22283f48c4b 0x22cc45b8997133d)) (q (w 0x9ca45ac99d119e 0x22d645a88c7118a 0x265c1e9899d1145 0x22b645688b3116e) (w 0x22b6456833d1169 0xf4c4ce85f31145 0x228445288a71152 0x1894283861b115a))) (q (q (w 0x18962da847b02ca 0xee42fb82250b65 0x223c44a88891116 0x18442c28625111a) (w 0x87448045858b6a 0x1bb434683f48c4b 0x18941b388bb07a6 0x9d413982e9027a)) (q (w 0x1a3609f81ed0102 0x1a34445c5f911c1 0x267444f899d134a 0x143c2af88971192) (w 0x161441e861f0d6e 0x1e342da814d068a 0x1cf411e88231096 0x1ffc40287a10e62)))) (q (q (q (w 0x180c4c383fd0e6a 0xbec27884d90c22 0x1ef43e481790542 0xe5c3f387470f22) (w 0x4401b800f0006 0x21400a8013002e 0x594046808b007a 0x264c086841308f6)) (q (w 0xec18d83190002 0x8bc03b80790072 0x266445c441381f6 0x22e44ca88d08a1f) (w 0x180e49c87908b0b 0x13ba346c6a70dd5 0x21b43dc454f8a9e 0x3406e813c8e6b))) (q (q (w 0x24243f347b98992 0x24e441d47c985f6 0x1efe43487be9047 0x212e17880db061d) (w 0x1f2a446c0e31321 0x1efe17d82990f7e 0x1f9c3dec8730f79 0x22561cb82990f97)) (q (w 0x12623c4c86d0f11 0x22862a8889f8d7e 0x22c00a80111129 0x104c18c831b011a) (w 0x165c4cd84748633 0x1b1448e44138d52 0x3406d80bc912b 0x229635486ab0b2e))))) (q (q (q (q (w 0x11ca3bdc73f0ef5 0xbbc18648a788a6 0x238441e88de915b 0x22d610e830c907b) (w 0xd6a45bc33d11e1 0xd1c0a648bb84f2 0x1e343dd83fb063a 0x1d4439e873f0f9e)) (q (w 0x26143e38805100e 0xc00087bf05f6 0x1dc00a80130022 0xc64046808b00f2) (w 0xe10f800c8003 0x16ba03bc8731075 0x1e5a03cc3b90826 0x1d343e6414d8e9e))) (q (q (w 0xad40d580828633 0xfee1dc85ae868f 0x267445786250279 0x89445c4625934a) (w 0x237239ec9a504ee 0x189439e873f8d6e 0x9dc13a81fd0f72 0x5e2312c8c9134a)) (q (w 0x1f04285874d0f2a 0x184431682a111ca 0x22e42c288a50b5a 0x1adc2c2450b91ba) (w 0xacc174850b0e7b 0x2694046801504e6 0x22c07d81430c4a 0x440098085007a)))) (q (q (q (w 0x143a285c00f006e 0x2694285873d04c2 0xdc01e80fb0c4a 0x98601e88c9001e) (w 0x17c42fb883d11b9 0x4413088c90bf2 0x23401e8015002e 0x37422a847484c3)) (q (w 0xee403c821f001a 0x1b0424d40798992 0xdb41cb450b879a 0x98419480008c4b) (w 0x98630183a08003 0x1b92301c65b0e05 0x106c372473d8d86 0x6b40f44751883a))) (q (q (w 0x16b23cac5870b22 0x444b47978c5a 0x21cc3c840018072 0xec00088aa8f73) (w 0x1efe2c985aa8003 0x23423e0c2bb0105 0x1f3e45c87c78d76 0x201617a82f30019)) (q (w 0x4f4403c0e91139 0x1ae446e483b8992 0x20ec4d28079114b 0x3ec01b800f0f9e) (w 0x1ae445c483b8002 0x17dc462c8dd115f 0x232401c88971076 0x2164421483b807a))))))) (q (q (q (q (q (q (w 0x9d40fe82769087 0x1e62fb807890b3 0x1b14463c6c70809 0x22dc1b288e4919f) (w 0x23244ce895b0d66 0xcf444e80e7027a 0xf401b800f116f 0x641d800101f6)) (q (w 0x225a41dc6a908e5 0xec45580390002 0x98613081708003 0x1d1c3f383170739) (w 0x9860b882610f22 0x1ae43e7807911b9 0x239203cc00f1172 0xd8c37443178e36))) (q (q (w 0xf403c88c88e8f 0x118c28088da80f3 0x20f23c8c4a10996 0x143c13985f90be2) (w 0xbe419e8083047e 0x235a11fc905001a 0x1b0c38284a30d7e 0x140447288e708c6)) (q (w 0x6ac46d871b0e2a 0x1c3411f81df035a 0x4fc09e80db04c2 0x1e4c3a588150f22) (w 0xcf417c858502e2 0x8fe46480fb113a 0x1e411f8165116d 0x5c0088037001e)))) (q (q (q (w 0xf404280150026 0x407d808d0116 0xd6c0d587c08003 0x14f4379401386b2) (w 0x1b2436788e8807b 0x14b4228847280f3 0xd6211fc0e90117 0x1e61b5837900f2)) (q (w 0x9862a886bf0e09 0xe2c041450f8e46 0x1f241d045858712 0x1e461b6834c8e97) (w 0x16b23e0c80107f9 0x444b483d8b2e 0x1a8c37540018072 0x22de1dc85aa8073))) (q (q (w 0x601d80011155 0x205201dc381063d 0x13a42ad481590d2 0x1f40f841b38366) (w 0x18c446341eb83d6 0x7c637686e90c52 0x199c16182bd06ad 0x6c40b048c78c0e)) (q (w 0xb7c21d867691d3 0x1cc43ff83fc91e3 0x1ffe1da84708e63 0x11d2301c6c30c05) (w 0x16542d5490181da 0x20a4c2c6271273 0x87c2d6498785c2 0x264e2298470931f))))) (q (q (q (q (w 0x12524cbc3790731 0x17124ccc54b08ae 0x1a3a4cdc6550b32 0x161a4cfc6570c52) (w 0xf0c2d749a38a96 0xefc20249a7844e 0x26ae36286c71353 0x17a42d749ad88e2)) (q (w 0x11da4d7c5930772 0xefc23849b188a6 0x26b635289ac9367 0x26d60d6809b0105) (w 0x58a4dbc22704e5 0x20624dcc0af09c6 0x145c4d8481990fa 0xde438983989363))) (q (q (w 0x1b9c20d88ce9377 0x8d412c49bd83e2 0x8d418e45d78bae 0xf342f485ca937f) (w 0xf6a4e0c5930d82 0x24fa4e1c5e5086a 0xa41e2493f83be 0x9cc2d685af083a)) (q (w 0x271e4d38227138b 0x263e2c985eb131d 0xf6431e83c90b9d 0x249c3c049c98cea) (w 0x27361de85ae9397 0x1a8c2ca89170dc9 0x1e1641b8784922f 0x1a624e7c21304bd)))) (q (q (q (w 0x17ac2d649d18bf2 0x2756025812893a7 0xe8c23149d78966 0x27560e589d493b3) (w 0x118a4edc2d90741 0x48a1d3c4af074e 0x239a4eec4b103ae 0x21843c149df8d86)) (q (w 0x7241cd49e18f62 0x200e40183fc93c7 0x1fe24f2c4350ae5 0x249c3d749e7924e) (w 0x27a612f839f124f 0x8d44df897f04b9 0x25bc2b949eb86da 0x275606789d493db))) (q (q (w 0x1eba4f7c5e70b59 0x249c12f47af90d2 0x27c613e8912924f 0x26fa3a6c74d0f61) (w 0xd9a4f9c7e90fa6 0xf2c2dd49f581d2 0x250e4a1812893ef 0x1e1a3b0c76100f5)) (q (w 0x21a43c0474f8e9e 0x1e1e0e585728f03 0x1ec24fcc105063d 0x3f449143198632) (w 0x24ac4fc47b18202 0xcc41b6839713f7 0xc44356847493fb 0x2806306869293ff)))))) (q (q (q (q (q (w 0x11ca501c51709dd 0x272c1d04a058a5a 0x24ac1cd4a07824e 0xff2505c9f91413) (w 0x114426848099012 0x182506c47708f2 0x18604b80250262 0x25c012813100bd)) (q (w 0x1a6c31886e48263 0x1af432d85c4941f 0x1d5e43387569423 0x1fd2509c05d04e9) (w 0x1cbc00247f590ce 0x1c3c379472f90d6 0x285629c847e8e1f 0x16b250bc153031d))) (q (q (w 0x18341484a19844e 0x3ec29b84989437 0x28462c98a10943b 0x26da50fc0fb0931) (w 0x17cc2d5405580aa 0x90c33185c6936f 0x288e21a86769443 0x1a6e384869b0e0d)) (q (w 0x1c1e20d841707d9 0xd2a384c6070809 0x44424c4a258502 0x28a632d8696944f) (w 0x28ae27084e306b1 0x12723b2c8530ec9 0xc72516c6c1079a 0x1a7c24e4a2f845e)))) (q (q (q (w 0x1b044ae4497892e 0x1d7c435879c893b 0x257631e85ce8f3b 0x28c62c986c10b9d) (w 0x25da3cec79d00f5 0x1aba519c5450a86 0x108434a4a35840a 0x14dc24a4a37882e)) (q (w 0x2004436884c9473 0xe3a1fec3fd0ca2 0x1e2a1c7c3910102 0xe460a580050e6e) (w 0x161a39bc6d106ad 0x1e2e2a88445097e 0xd1a400c597040d 0x21f43ed43478136))) (q (q (w 0x1f863f887e08fb7 0x96a426c5370e15 0x1ccc0024a3b846a 0x1d963b2807a8e67) (w 0x28f636083cd0b89 0x286a0c0c1811371 0xae449d42bd857a 0x262602e89889277)) (q (w 0x280a4cfc721133d 0x1af451049b988a6 0x23c638e88f09407 0x27524f5c32f13d5) (w 0x1d0400249d5895e 0x1639d80048e83 0x8a39dc7450045 0x1d8c03d40238e92))))) (q (q (q (q (w 0x1d263af807a8e8b 0x24a03dc76700f5 0x1db4049475f8ede 0x24e3b580928ec7) (w 0x2aa3b3c7730155 0x1e6c0d240ab8ee2 0x6963cc81a48ed7 0xaba0fdc79f03f5)) (q (w 0x21f405542af8f8a 0x69643e81a48157 0x1fea0fdc87d03f5 0x2184423476d90c2) (w 0x1dc6430885e8edf 0xaba3b1c8610ec5 0x20dc3fe42af90c2 0x1e6641b881c8ee7))) (q (q (w 0x1daa3afc8370ebd 0x21cc3ee476b906e 0x1cee439873a8f37 0x8a3cfc8690ff1) (w 0x21a43b3402390d2 0x1f0e3f887c28ecf 0x1eda3dac7f10f69 0x21ac3a447b790d6)) (q (w 0x1d76436875c8e93 0x1f02399c86d0e65 0x219c3d147c190da 0x1f1643388208f47) (w 0x123eec85310a1 0x20b4415400590a6 0x1ee416807a8fe3 0x1ea23acc7e30eb1)))) (q (q (q (w 0x1f8c3a047a98fc6 0x1f8e36389b88e83 0x323fcc3291259 0x1a742e647fb82be) (w 0x1ab423b45c98b92 0x574288854e8ffb 0xd620aec4530da6 0x11da2a7c6d30ff6)) (q (w 0x1aba40ec421083a 0x1b041e848218b2a 0x13ba415c4970932 0x20b6369815f0a96) (w 0x153441bc6d309dd 0x1664307484788a6 0x1d0c41748518cbe 0x112c3928698905f))) (q (q (w 0x217e352847290a7 0x218628381d102e5 0x219e35e865f0b89 0x97a434c2330639) (w 0x10dc3af486b842a 0x8c418e486d80ce 0x114439c8690f62 0x1e040918129007e)) (q (w 0x21f63f287e91252 0x272c094492d8736 0xb4402583a11373 0x22f6496836d117a) (w 0x16bc2d6841d0789 0xcbc1988888925b 0x154437988e69113 0xec4734a1b8a6e)))))))) (q (q (q (q (q (q (q (w 0x162c24b872301f6 0x236c46f83cd1436 0x260c46488e511ae 0x12c425384b306da) (w 0xe843f289651252 0x19da510c2d10392 0x82c12d4a3f85b2 0x1ebc42e425b8462)) (q (w 0x290616a867690bb 0x21ca521c2310f61 0x2916022803f1252 0xe62523c1d713f9) (w 0xdb406781c910fa 0x128416888c1113a 0xdf4434487d8666 0x290e1198a429493))) (q (q (w 0xea402182130e75 0x270a1d4c0d500d2 0xea4e1c04b096a 0x21ce1c0833310e6) (w 0x26fa525c2d10731 0x1e6c3f34a4d9252 0x293e1688399069a 0x74c3b1843b0a8d)) (q (w 0x1d944128651008a 0x18c3c687890fba 0x136c14081910296 0xb44527834b0286) (w 0x11842b9478982ca 0x179421a89d707ba 0x1252230c4b10096 0x4043c447dd8d52)))) (q (q (q (w 0xec37886f301fa 0xdb443489bf13f2 0x11860eb84608f13 0x1fac374878913bd) (w 0x1f944b287db1252 0x25da527c36d1496 0x37c1874a51885e 0x1db43c14a5385e2)) (q (w 0x3c406f800c8edb 0x2774522812881bf 0x3c625881d706da 0x2e4177802b0019) (w 0xc3c18a818f032a 0x1c8c46d80f1017e 0xd94527878911ce 0x25943ed89290fd6))) (q (q (w 0x292c3f487810fca 0x286c24b40b986da 0x3c41e680fb11b6 0x33c51088bd0246) (w 0x2e443e889d0392 0x27e44df88d711be 0x1fa449489650f02 0x222445c8a4b0fca)) (q (w 0xd0c44b88d111ca 0x234435d88c106da 0xc744a486f08173 0x244a078c2330c92) (w 0x19c15047838c82 0x3f4055478985a6 0x17141e688c88157 0x21f636085d10bca))))) (q (q (q (q (w 0x222602585e504bd 0x22f602281d50251 0x277629d854112ed 0x21f646e859310f9) (w 0x277250dc6450de1 0x286a510c4370856 0xdcc1cc8a4590f6 0x181c0fe85ac949f)) (q (w 0x17141608667048a 0x29561e685931382 0x1e7c3c0833b08c1 0x11863f688350fd2) (w 0x118a431c83510c5 0x20643be4a579026 0x75c0e4889894b3 0x296e1b9803c9133))) (q (q (w 0x2976319862b0809 0xe9e3bf8813074d 0x275252fc28112ed 0xe9e0678501074e) (w 0x1cc621f87311015 0x1ba24eac2110e95 0xdcc4f14a6186ca 0x299613c829c94c7)) (q (w 0x299e362862b0dd5 0x16aa4b5c96b0cdd 0x26da534c3b70bd2 0xe1437949b7876e) (w 0x75c23083a0870b 0x286a230c2dd0676 0x1e943c64a6b86e6 0x7e426d814b047a)))) (q (q (q (w 0x1bc407e8101055a 0xd2c1a68a6b0de6 0x1f6c4b2803b063a 0xdb41cd87e51252) (w 0x1e36117895c8297 0x16c205cc0b91155 0x192437840398072 0x15041c243838706)) (q (w 0xe160d083848f4b 0x25760e181a10245 0x29b6166836f0731 0x295636085e914a9) (w 0x118a537c7330f41 0xc52538c40b0812 0x13cc2b64a738686 0x29de1b98a4a94eb))) (q (q (w 0x1ce43b086431005 0x5412e4a798e66 0x7441cd4a7b84b2 0x29fe221858c94fb) (w 0x1b92540c2d304bd 0x75c1cd4a838c5a 0x2a1e29b86f2950b 0xc7a544c0c51225)) (q (w 0x85c12f437f86fe 0x17cc1e24217807e 0x2a362cb800c9517 0xc7a547c1d30e89) (w 0x962521c31d1486 0x273a548c20b0462 0x11c09449cf807e 0x2a5622b86ae9527)))))) (q (q (q (q (q (w 0x16b254bc4bf0b15 0x1bc254cc5930bd2 0xdec1cc4a9b8c9a 0x154454b42cd859a) (w 0x195c3658700952f 0xdfe080837e953b 0x6660cc81a10ad9 0x2a7e22d82f10d5d)) (q (w 0x19bc21d842f12f1 0x6fc0b949798cee 0xb744a941bf828a 0x33c0e489d692a7) (w 0xb041224aa18676 0xb4e16987b09547 0x2512552c6a908e9 0x2a942d74aa78aa2))) (q (q (w 0x29343d54aa98772 0x81a555c2150bae 0x32c0944aad851a 0x2d408c4aaf807e) (w 0x14742218590816b 0x2ace01883c69563 0x1f5255ac47108e6 0x8d44df85c10ede)) (q (w 0x148407484728b83 0x4523b7c4c70d5a 0x28742b64ab78352 0x2ae63c288350246) (w 0x248a55dc379063d 0x1c545424abd8082 0x261e1718986950b 0x2afe17a815306b1)))) (q (q (q (w 0x1d2c1d080151371 0xb0438149b981a2 0x1dc43f54ac1857e 0x2b161ce86771587) (w 0xddc563c1c50735 0x2b2e1e1800c9593 0x1e5a566c4c908e9 0x16a43754acf8bea)) (q (w 0xf0c4d84ad188ee 0x2b56356847295a7 0x20aa493c9270741 0x172a56bc0fb0a6e) (w 0xbbc5654ad98b26 0x27fe18889ff05e2 0x19da565c3771245 0x49a431c57310c6))) (q (q (w 0xe5a4f0c25f13c2 0x1e644244adb8fd2 0x2b76495839e9093 0x1a8c2d54adf937e) (w 0x26f631686e7137a 0x120a570c1cb0245 0x16f43d84ae394b2 0x120452c812295cb)) (q (w 0x1c740e8886294b3 0x218e2808435095e 0xb741bc89f31375 0x15760d6855c95cf) (w 0x2aaa18cc3191111 0x1b143734aab85a2 0x258e0eb896295d3 0x19d2575c6170cdd))))) (q (q (q (q (w 0x1202576c4350bca 0x2bbe54287e51032 0xadc3344af18956 0x2942579c6990d1e) (w 0xeec4804a518876 0x2bde28b847295eb 0x11c257cc5990d5d 0x3bc2394afb88a2)) (q (w 0x1d243ad806c95fb 0x2bfe4b785708eb7 0x2c063eb87990901 0x2c0e41c891f0741) (w 0x12540db80ad0229 0x25f418f449b8936 0x2c1621a857092fb 0x16bc2d686330789))) (q (q (w 0x1a8c2d64b078b2e 0x21242424b098dd6 0x1ba434186ea9093 0x27de32289f68d07) (w 0x2ae627880bf1571 0x2c2e014803304e5 0x25da387c9650e1d 0x16ca324c6490c82)) (q (w 0x40c2404b0d8772 0x14fc29c89768903 0x206e49a881a961f 0x2b9a588c1b70231) (w 0x7641d04ae7865e 0x7644bb4b1385b6 0xe641d08ac906ea 0x164c2cb8248962b)))) (q (q (q (w 0x2c660748478962f 0x2c6e50d864512d5 0x1bc258ec0c10e71 0x3d44ba496b92d6) (w 0x2c8607d882a963f 0x260637989810ad9 0x1c12591c2bf0489 0x1a9422c8115036a)) (q (w 0x2c962a88495092e 0x2c9e40f87d90641 0x2cae1e58b298906 0x1212596c105095a) (w 0x8c44914b2f9032 0x21ec5424b318466 0x265e38889969667 0x2cd60eb871b0741))) (q (q (w 0x1af438081b90e05 0x1c943804b378cb6 0x179c5084b398aa2 0xece00b83b29423) (w 0x164c4e08aa31479 0x19542cc85c69677 0x19542cc8a3c967b 0x14bc31886ea967f)) (q (w 0x2d062f387be8a5f 0x180e39086bd0c05 0x2d0e0a081a90279 0x1cbe39787f3075d) (w 0x2d1627b853b0ad9 0x13ba4d0c4c51341 0x22b25a3c45b015e 0x1afc54a48ad8442))))))) (q (q (q (q (q (q (w 0xafc1034a958d9a 0x12d40944b498576 0xf342e64b4b8096 0x10122e6c6c10be2) (w 0x2d3e3188b4d8c52 0x293a5a8c3311375 0x147c55a4a4f8e26 0xe6255ac4510972)) (q (w 0xa5a9c2dd066a 0xcdc1cd4003844e 0x2d5e2e183d096ab 0x2d662a686cd0e09) (w 0x4a24b8c4b912e1 0x2d2a5adc0d10082 0x23025aec1d70676 0xf25afc36106e6))) (q (q (w 0x128c4484b618e2a 0x234a447c88f1126 0x232a448c4b1094e 0x223c44888cd0956) (w 0xc961c08324911f 0xa42448c60b0521 0x38c00642918576 0x8943cb489388e6)) (q (w 0xbb41b083588f2f 0xbbc45a48cb8d92 0x23361138276916b 0xdee1bd864f0de1) (w 0x11da327c8430cdd 0x210e4d380f30d52 0x234e137802704e9 0x21c62b988710dad)))) (q (q (q (w 0x11d4239841b078d 0x2d9628c840496c7 0x210c2ca8b678a56 0x21c2421c9a70786) (w 0xc42438c50703a2 0x2da622a89050d5a 0x16ea28ac51509dd 0x21261e581051092)) (q (w 0x1c740eb84351589 0x2dae16c8617158b 0x127a5b6c02904d9 0xc41e241b38366) (w 0xe941d5891296df 0x2dc621b85708757 0x2dce21b81d90ae5 0x11da5bac3a30b5d))) (q (q (w 0x9042e34b77878e 0x1ab424a4b798b36 0xc4056800c96f7 0x1b9a5bec47108e6) (w 0x17ac56c4b7f8c56 0xee42fb893895b3 0x2e062fb85aa9273 0x126202ac5f700a9)) (q (w 0x321f4c49f07d2 0x1a742d64b8381e6 0x2e1e40c8482970b 0x100c2a7829106b5) (w 0x57c17a800b000e 0x234422888d68523 0x254e19d89528a9f 0x48a5c4c7e9073d))))) (q (q (q (q (w 0x2b8e1e584ad15c6 0x2e2e288851d0809 0x1f402b8119027d 0x2e3e11a8b2c971b) (w 0xc725c8c9cb0245 0x17641ec4a099412 0x12ac5704b93886a 0x1c5c36b4ae1820a)) (q (w 0x2e5e1dc8474972b 0x49a5cccb430231 0x10dc0ea83db0eda 0x3ac11183108edb) (w 0x9dc15982489737 0xdc05f813c973b 0xb7412c4b9f81f6 0x16644334ba18bb6))) (q (q (w 0x2146365885090cf 0x2cfa5a0c62d1681 0x11644164b3f8bda 0x211e2888846905b) (w 0x296a535c71314d5 0x18bc4db4a5b8e2a 0x29a62c98a68936f 0x27ba556c2f31559)) (q (w 0x1afc59c49ef8b26 0xa4636982909673 0x2cea5c7c333171d 0x174c4fb4b3b8bd2) (w 0x15602a89c693ef 0x2e2436c1cf10d9 0x1c7423040b98496 0x271e0048b0688c3)))) (q (q (q (w 0x2b7a583c6a916f9 0xcdc4dc4adf865e 0xcb6196897c9373 0x1db2424c4ad1091) (w 0x14f4578476d896a 0xcce1998a4292fb 0xbaa0a5c7130295 0x18ea173c2e700fe)) (q (w 0x2ab2175c6350802 0x11444b846358b3a 0x2ae06280aa8c77 0x1db2438c71b10e1) (w 0xcc40a5476d808e 0x25c628b86e48297 0x13245524a4393be 0x16aa556c8b70772))) (q (q (w 0x55c41b4af18d52 0x1b44305835c906f 0x2e8e1ac88c096fb 0x2302435c5e310d5) (w 0xdac1b687050d9e 0x2b6e3d78ada974b 0x76a4bdc97b063d 0x189c20241db8f3a)) (q (w 0x1c3c3f2479d8c5e 0x78c50b470f950a 0x289a5d3c0db06be 0x18a43734a2788b2) (w 0x1cde30587369753 0x2eae369815706b1 0x2a2a5d6c6270b59 0x2a2e2d885ad0836)))))) (q (q (q (q (q (w 0x6425d7c2210625 0x179c514419182ae 0x189c32b86949453 0x1a5c20c86909763) (w 0x2ed61e187fc9767 0x2ede29389df0dd1 0x23825dcc3810639 0x2eee47388db0e4a)) (q (w 0x1ba2346c68d0625 0x251a5dec6e70842 0x7243a54bbf86f2 0x1b244b94bc1819a) (w 0x2f1625081409787 0x259455d8a1d0de5 0xca45df4bc79252 0x2f263cd87d0977f))) (q (q (w 0x1d825e5c1c913f9 0x2f363e082cb05ae 0x2f3e19483790639 0x2c925e8c0a50641) (w 0x12f44a24b258d7e 0x2f560ec874297a7 0x173a59ac2d11669 0xb442eb47dd8fba)) (q (w 0x2f661b0830e97af 0xbea5edc69d040d 0x8945674bdd8422 0x80e101824497bf) (w 0x324aac5d112a9 0x8841148be188aa 0x143ba80d697c7 0x186428686d6800b)))) (q (q (q (w 0x143616e839881af 0xf1a30cc1f50641 0xb7c1d047758066 0xf2c5c94be583b2) (w 0x5e00b893c9727 0x15c2580c53d1601 0x2392205c56d0816 0x2f9e468889d0a5a)) (q (w 0x23725f4c3b908f1 0x237c46b88c91382 0x2fae22b88369383 0x1aba5f6c4bb11ed) (w 0x137420244e789ce 0x17b41e689450e0e 0x1d445594707967e 0x11ca559c47108e6))) (q (q (w 0x2f0a018c4710062 0x115c52e4b3f86c6 0x1b4436984049787 0x2fbe2c983bf0d5e) (w 0x16c25f6c45117d9 0xe6a5f8c6a908ce 0x25da57fc1d715fe 0x196c2e34bf38292)) (q (w 0x75c38e83a097eb 0x9125fcc2d917ef 0x1c744f24bfb83fa 0x1ccc412854893cb) (w 0x2ffe32e808297fb 0x2974229851711ed 0x30062f48593116e 0x2a0a601c4530809))))) (q (q (q (q (w 0x17b43474c058e42 0x1c944714c078cb6 0x60c07c48e38e46 0xc4374858b015a) (w 0x12e428f863b113e 0x1c8c361855108a2 0x302632d8b388307 0x1ba45de85170809)) (q (w 0x30364db84049817 0x1aba607c51714b9 0x18cc39e4c118b2e 0x12fc2c74c138a52) (w 0x12e44d48afa982b 0x306622c86ae982f 0x64c0d4809503dd 0x246c23941ef831e))) (q (q (w 0x125424d88670aaa 0x219e4d485ae8937 0x1c84374491b8d9a 0x11cc1f084769837) (w 0x307e3658820983b 0x16c2610c62f0809 0x3845c14c238c56 0x309638c88e09707)) (q (w 0x309e36187230e01 0x152614c7510809 0xb7457640558bd6 0x1640f0814095db) (w 0x30ae41089a883c3 0x1a42600c4c91801 0x30be3478c2d813e 0x248a58cc52d1631)))) (q (q (q (w 0x364006492384fa 0x116400640e581ca 0xdd416783989863 0x227425e823e859f) (w 0x30d61b688c09867 0x227261bc1110279 0x27c2264c3991fe 0x1a3c3488751013f)) (q (w 0x164c2f38b41147a 0x1b342aa87009877 0xf7621483dc987b 0x1c2a61fc6cf157d) (w 0x32620c6cd0aaa 0xf0c4804c43805e 0x30ee3168c3a9203 0x2f2037c06f0329))) (q (q (w 0x3dc0064c4582a6 0x3d40454c4781c6 0x9c01983f08117 0x2be63628af89893) (w 0x22d41878c430619 0x313631689ee9897 0x1a9422b8b4f0dd5 0x275616889d4989f)) (q (w 0x296a628c453106d 0xe72629ca7d10f6 0x31564f28839123e 0x239c38a88e105ba) (w 0x315e46d850103a2 0x316606d80eb0019 0x18b41e2803313dd 0x7142b64c5b9682))))))))) (q (q (q (q (q (q (q (q (w 0x1c6038819498bb 0x11fa62fc41b18b5 0x7343a24c618a7a 0x73c5b84c638382) (w 0x2dc616883a0839f 0x16b2632c51b031d 0x1caa633c62d0be6 0x31a637586e90c5a)) (q (w 0xe641cd82db03b5 0x206e40d848283b7 0x1bc41bd864b13b9 0x117c3e74c6b8e2a) (w 0x31be62c831098db 0x2ab253ac53b14e9 0xd841864aad8be6 0xee42f983ec98e3))) (q (q (w 0x102c47c897698e7 0x8443e48a4a8817 0x13ac22e4c75866a 0x31de251896888bb) (w 0x3263cc5950c1d 0x3a45024c7b81da 0x1b9c39b88fe940b 0xfca39bc3630dd2)) (q (w 0x31f602e83b90bee 0x17d418880eb1259 0x128c4684c7f844a 0xc445cd88ec9903) (w 0x2f845b148ed81de 0x3bc188821d044a 0x3112641c05d00a2 0x6cc05e4c4588b2)))) (q (q (q (w 0x1cfc46841b388b2 0x321e35988e4990b 0x1f945254c8986ca 0xde4526ca4d1917) (w 0x237c4558715064e 0x23043ed8966991b 0x116462287e5017a 0x884168800d0732)) (q (w 0x322464283130452 0x4cc19388d111ae 0x4be38a833f025e 0x63c59884f116e5) (w 0xd343d281430152 0x259441a831d063e 0x1f943f689290fb6 0x232400787151496))) (q (q (w 0xbb44c5895b1182 0xc9c250812f05fa 0xde419f81350266 0x18f411785c8825f) (w 0x1bd41e4831d0267 0x24a440c896518c2 0x17a416883990fca 0x1ca17ec53d0e2a)) (q (w 0x10960ca86eb084a 0x321243dc87b1495 0x323419384a105fa 0xde4097847b099a) (w 0xbb44b0412f9156 0x17140fe8aa285fb 0x55c63241fd8b96 0x4be09788da92c3))))) (q (q (q (q (w 0x3212630c5dd1191 0x3112632c95b0452 0x31941874c8d8222 0x39c4688c89062a) (w 0x2f62097c12f0f9e 0xbd46464bd985da 0x323619788aa98cb 0x1012647c02d078d)) (q (w 0x26a423b4c919362 0x299c3528c938d8e 0x12f446b4c9598d2 0x21ee43d803c992f) (w 0xcbc38a8379192e 0x4be46d812f1156 0x3540648b310639 0x325e168839e8193))) (q (q (w 0x179c2c98a2f0b8d 0x237c31e89290d82 0xe7c56f89470fca 0x315c642837905a2) (w 0x1c5425084c31192 0x7444688379065e 0x26024a3c12f113a 0x251c517c8d70a7a)) (q (w 0x234444e850103a2 0x1c5409784a106f2 0x326664388d0928f 0x22aa5eac1c517a9) (w 0xe6a4a3c8db128e 0x235c5b08885123e 0x326e1bc81d10e2a 0x32763f2896516c1)))) (q (q (q (w 0x235c38a837910f5 0x22741978c9a90f7 0x22ac4a384bd025e 0x364632412f91b6) (w 0x251e3508b7a81b3 0x164c52a81fd18cd 0x29561e686c10bd2 0xc725bdc08f0ae5)) (q (w 0x14dc35486f50f1a 0x31964a883128f1b 0x36607380d905da 0xc7a516c9191459) (w 0x28b250fc6ad143e 0x1fbc5254a2d9252 0x1fbe1bc8715065e 0x237a633c9291915))) (q (q (w 0x30c2526c379149a 0xc4c24c82210452 0x24a401d8a1f01f6 0x29343608a4b0fca) (w 0x1fbc29b80d91182 0x32240738715025e 0x3214197837911a2 0x1a8450f40d98f9e)) (q (w 0x76416b839e8fdf 0x36606c88aa949b 0x247c19787151495 0x2d861bc8b61110a) (w 0x1bac618cb4f0e55 0x2d865b088d69913 0x36644e88ab01b2 0x171a64dc53d18ed)))))) (q (q (q (q (q (w 0x164c2578c570bce 0x8bc46f89c10d82 0x1bc418e89bf0c7a 0x259441a8c9b11ae) (w 0x292c3f287ed1252 0xcbc1bc88d10b3e 0x22ac642871501b2 0x1b9c28d8b4c81b3)) (q (w 0xbd44994c57977a 0x2ee44a486f29267 0x327e08984969937 0x6c40b14ca187a2) (w 0x329625789e49947 0x29f2653c6490de1 0xc7a654c715148a 0xef42d94b019602))) (q (q (w 0x1bcc3608a1c877b 0x24a44b288df1576 0xe6c50487e5046a 0x114438a889d03a2) (w 0x364097823f06f2 0x239250ec8ab0652 0x287650e8cab8d6a 0x22ac50e832910f5)) (q (w 0x287628b89a890f7 0xe4a656c2d115bd 0x1c54656439380fe 0x32b644e81d106f2) (w 0x24a44b28a87143d 0x1b0457c8a7d0fca 0x11cc48e8cad11be 0x22e444e837901de)))) (q (q (q (w 0xcbc11f84510e2a 0x22ac06c812f10f6 0x27e04f8690943f 0x1bca57cc9190a15) (w 0x259418f8ad795ae 0xee46458cad9252 0x1ac407788dd08ea 0xcbc1bc88e51172)) (q (w 0x114443d8715025e 0x3664558a1f01b2 0x4be1b2852d1929 0x1a942298c8914c1) (w 0x21ee1b28a050a5a 0x1ba437584531861 0x1c546294a0588e6 0x22ac06c8b60943f))) (q (q (w 0xd5c651835a81b3 0x1ce20f807296c3 0x236a618c3cf0b91 0x1b041e740d981b2) (w 0x1744154c538b92 0x36c22c8111027a 0x17e45ab4459867a 0x2e6c13b826d128e)) (q (w 0x25825abc33d00a2 0x241418a496186c6 0x32261b280e714a6 0x2b3c4e386ab18dd) (w 0x238464282250bea 0x1fb441a8ca518df 0x22740e8850114fa 0x23244d288b91912))))) (q (q (q (q (w 0x1f1c38a80d90986 0x25bc63b4c8b86f2 0x14f4644889d14fa 0x13344c589a51172) (w 0x1f1c38a80d91916 0xb6462a44cd86f2 0xc3c17889049317 0x315645a8c59062a)) (q (w 0x31ba63bc95b0621 0x128426188c91316 0x227428081d106f2 0x7442808a2f1912) (w 0xc9c4758c89113a 0x128438a80d9099a 0xcf462a44c386f2 0x130e26188d0899b))) (q (q (w 0x1bd2517c54118b9 0x17ac39f46f58c8a 0x31be1e8849698bb 0x17404185ef1941) (w 0x9bc16288e100ae 0x322e16382d904da 0x238402e85f904e5 0x15cc5108a511192)) (q (w 0x322c1ce87ed106a 0x235c2a0853b0a6e 0x295c0494c8b8a7a 0x35400082d70862) (w 0x1ccc3b2806b075a 0x4343bb87790f82 0x18f4645822f064a 0x9e413d827d0502)))) (q (q (q (w 0xd341a586f1028e 0x14ec08d87db12ca 0x7444c0853d0a82 0x2492049c50106f2) (w 0x3418881f3017e 0xb644708b5712b6 0xe7416382d70596 0x241419e878f0fca)) (q (w 0x1e3c49480928f1f 0x14f446b8459120a 0xcf41bc89810a6e 0x2382049c50103a2) (w 0x9cc46f85f91436 0x1fb41ce45cd8b9a 0x1a400082d70ebe 0x1ddc3bc87330eca))) (q (q (w 0x17341178325021a 0x159431e8459120a 0x51c13d827d0a6e 0xd2c3d286f30de2) (w 0x46c3ed8965069a 0x235c0e8833d06f2 0xc2c61b400180ba 0x9da2b2c33d120a)) (q (w 0x173616382d91116 0xe743f289290001 0x232402e85650b9a 0x24c25184af11ae) (w 0xd840e8838f1182 0xcf46448c55113a 0x1c5406c837918da 0x164c3cb40018986))))))) (q (q (q (q (q (q (w 0x600088d08127 0x177c30b8435147d 0x159664e8a7c8987 0x173645c89a518a9) (w 0x321a3afc0bf0629 0x17bc46f40018002 0x20a34bc6970eef 0x78607381e11686)) (q (w 0x5045a1809b03d9 0x600088d08ef3 0x1c5419483790ac9 0x1e9c13e823c8f1f) (w 0xa9403d83cb0696 0x29345e7847f1182 0x1f843cc83630732 0x220c64a891f0fb2))) (q (q (w 0x1ae401e88dd110a 0x1e3c44e8be701d2 0x232429e8b010216 0x128425e84c911ae) (w 0x422f80d90496 0xca41bc86d50e2a 0x23dc6078b80854b 0x14dc34e882b0772)) (q (w 0x1ae43798bc711ba 0x24a44b28abb01f6 0x8fc44e8a7d0fca 0xde438a879788a2) (w 0x15c039488b8652 0x50c09c818d00a2 0x1f841cd834d037a 0x230452d8885123e)))) (q (q (q (w 0x2c6442f8a0506c6 0x117c44e8be701d2 0x3ec2b286d50e2a 0x36444588d71602) (w 0xca41bc87150002 0x1e5c06c4073854a 0xca41bc80010e2a 0xee4452418d854a)) (q (w 0x159444e8b190f2f 0x63446b84a91192 0xde419482a500e6 0x24a039c7150002) (w 0x14bc1e340938bde 0x63611186a70ffa 0x1b14152c81d0809 0x25cc37686a50d8e))) (q (q (w 0x22e22b2c52d01d2 0x634395488b80e6 0xd942b28315061e 0x14b4074833d025e) (w 0x36400084c91116 0x51452f40e9913a 0xd341a581cf0596 0x247c3f08835073a)) (q (w 0x2214441850509ee 0xd844608a5b1302 0x22e419e88c918aa 0x235c29e80e903a2) (w 0x128425e84c906f2 0x1cc000871501b2 0x320c088895880e7 0x3bc0a0813b00a2))))) (q (q (q (q (w 0x6b42ad40e9867a 0x4be19e88ec8223 0x9b41e885c304ed 0x4b41118af50ef2) (w 0xbbc4a38499001a 0x44422c812f0d42 0x8fc239851701d2 0x44619e80ef08a2)) (q (w 0x3ec13a822f0649 0x232402e89950bf2 0x514470840b0952 0xb5c16c82cb0502) (w 0xe741a5834d058e 0x247c3ec87e1106a 0x74452d88851106 0x235c44e88c10a7a))) (q (q (w 0xde40888bd910f6 0x1cc44580ef067a 0x1ce000871501b2 0x32aa088ccab1171) (w 0x240a096c8b900e6 0x4ee18a894f116a 0x116409782ed06d1 0x4ec0c2853309ba)) (q (w 0x11d423980e90836 0xcf407784bd08a2 0x4be2f588de81d3 0x256c23f89a70796) (w 0x220c18887990d56 0x237429e803d044a 0x239435888d71192 0xcf438a84a10992)))) (q (q (q (w 0x27fa01ec37901de 0x1ac446e813b844a 0xcf401e88e5030b 0x1cc09680e901de) (w 0x16ba000c00101b2 0x114c57b403d8bd6 0x600088da80e7 0xc42074c5951845)) (q (w 0x286a096c2f101b6 0x1aac188418d92ca 0x11442858cac839f 0x600088e6847f) (w 0x2e82024c0491661 0x3b42094325846a 0x14fc59787e48817 0x11d220dcac90216))) (q (q (w 0x11661dc89af17c6 0x156e5648bcd1629 0xc74378864b0479 0x9c22b2c92912ca) (w 0x150432447798492 0x220e38a8ca690f7 0x10be27e842f0ae5 0x642445ca2b0a61)) (q (w 0x2ef444541918a36 0x2a0c62f8b4091db 0x8bc01b82709207 0x24a43c0831d0252) (w 0x1bca492c7e50fd2 0x1d1a43dc6f110f6 0x1d6440847478d92 0x204600088968eb3)))))) (q (q (q (q (q (w 0x18b411285f51611 0x25ce05981ee928f 0x28024cac51b17d5 0x17b451e4a018c52) (w 0x1c5419d8c968bdb 0x21aa502c81103ae 0x14bc62d88dd05a2 0x125c41583d10d4a)) (q (w 0xf5429b853d11ae 0x15c421b8332892f 0x49c06980fb092e 0xf540258b5d09a6) (w 0x1c54258833b0002 0x165447f433383ae 0x1f0454d8748886f 0x10fe21f880d1016))) (q (q (w 0x125e207840d0541 0x95c11789bf1381 0x167c24b843f008a 0x1f9c3de8a750cd6) (w 0x25943c087af0666 0x15cc51787e51252 0x1c540eb856d0a7a 0xcec50287e90962)) (q (w 0x95e1688c851022 0x299c35186c71819 0x17b446f449798d2 0x1a8c3788c6b0c7a) (w 0x14be29e88d70e2a 0x1bc414082ab13b9 0x13bc4608143069e 0x14bc3758b4f132a)))) (q (q (q (w 0x14dc29e88d7189e 0xd3e46487150de6 0x95c27884971909 0x1e043d783331192) (w 0x28143f287e91252 0x247c64b42579022 0x1c5419d82571072 0x95e455881103ae)) (q (w 0x237c049c0931909 0x15cc5b9842b18d6 0x95c25887cf0ada 0xcce38a881103ae) (w 0x10ae41c891f1509 0xc4a199c8110666 0x125e1768c45120a 0xa8414c860113e1))) (q (q (w 0x3ec24b88c10de2 0x49c05f80d3018a 0x23c04880890252 0x1c540eb84b1087e) (w 0x2804059835a8113 0x125c189840504ca 0x1b24176899517b2 0xa7c1538922811f)) (q (w 0x23c46086f10542 0x29c405f80d3018a 0x101c218840f081a 0x232446b85f90112) (w 0x1fa43de88130f02 0x14f42148a850fce 0x28bc2b685730a6e 0x19ac258800114ea))))) (q (q (q (q (w 0xccc215871503ae 0x2ccc40882570f9e 0x2a2409440899022 0x194043828104fa) (w 0x3212047c2a10536 0x95c04484f1128e 0x22640883310f9e 0x28bc2b9843b194d)) (q (w 0x10bc53a87e512ca 0x12c40eb87ed106a 0x23c43d40918e2a 0x1d1c37688c10c22) (w 0x29d4217809109e2 0x25943de8781106a 0x1f943f387e90fda 0x75c2588715073e))) (q (q (w 0x1cac470833105b2 0x10fa044c8110112 0x19c047c3d710f6 0x29d451785730822) (w 0x20d40bc84630252 0x25943dc88130f02 0x1f943f387e90fda 0x75c258871514fa)) (q (w 0x2044062c0cf0123 0xcc4044889d0a02 0x443ad40899022 0x2261bc808881a7) (w 0x4a42318a71011d 0x259440987810962 0x29d43f287e70fd2 0x2602047c4b10ae6)))) (q (q (q (w 0xe7a12bc7150a82 0xa7e16f843b13da 0x1e0441a8b7b0251 0x2e22153c7e90fda) (w 0x75c45e82db0f02 0x1c5412b808e85b7 0x1fb441a81d70962 0x31212bc2a7011f)) (q (w 0x22745af80c58a02 0x224408833106ca 0xdcc04840898f9e 0x236a048c501019e) (w 0x2e441cf40898112 0x151c3f887a685bf 0x2260448c868667 0x1dfa206c5ef0cd1))) (q (q (w 0x25243d2442b8f72 0x117c044443186fe 0x1bbc40840898dde 0x14be06f889c887f) (w 0x31c22a3c33b112d 0x23c54245ed85da 0x23e38a84b105b6 0x1e045a5834f1139)) (q (w 0x1f943f487db12ca 0x1b24374872b150a 0x1c5425882db03ae 0x23c27e850109e2) (w 0x23941258a73017e 0x42a382090d66 0x2241bc843f0dde 0xd3c43d88e08c03)))))))) (q (q (q (q (q (q (q (w 0x1f6c4b287811696 0x7ac54287e50fd2 0x13cc27e86010172 0x2fc16d808f09e2) (w 0x92c258820914e6 0x151c472871503ae 0x1acc1bc843f0002 0x23e377845f0112)) (q (w 0xb6e1b280c51139 0x42a388e5011e 0x10fc1bc86b30dde 0xde419880c4811f) (w 0x1c5412b40c5887e 0x159212bc4b103ae 0x1e8440186f10c9a 0x3f400a87330e72))) (q (q (w 0x13cc27e81230252 0x1fa412b89650f02 0x37c0f98a850fca 0x1c540eb84b1113a) (w 0xde421f808f0662 0x5606280bf0112 0x29d40fa80fd0721 0x20d418f831d069a)) (q (w 0x1f943f689290fb6 0x3c0488431150a 0x75c258895b1182 0xcc418982ed0e2a) (w 0x82400a8379087e 0xcc447282db0112 0x22e43598379087e 0x20f200ac45f0f8e)))) (q (q (q (w 0x5446d40898442 0x24648288aa811f 0x1d7a062c1590105 0x245c56741598412) (w 0x177445541f58c5a 0xb6e2a188d684af 0x238462c859718fd 0x228a1a7c2250622)) (q (w 0xb5c1ce44318bf2 0x1b9c2898b4e887f 0x73421f44f383e2 0x17b44258950887f) (w 0x196417244fd86c2 0xfd434c868f00b2 0x18b422285f315e6 0xd6a02cc4cb0e4e))) (q (q (w 0x1b2417e8b6109d6 0x18b448b85aa8acb 0x2bca300c7270bea 0x28641e284010886) (w 0x1c9c3168601122e 0x17542ec88dd11c2 0x193646f83d50ba2 0x2c6a334c2d915d5)) (q (w 0x23743a3c2d90c2e 0x9ec5f9475b8bb2 0xd34309861d0382 0x19bc1ce843f0696) (w 0xb6448f87e10ee2 0x227450d88851102 0x239427e8c891182 0xc9c2ec875b0d66))))) (q (q (q (q (w 0x174c3a3443f8c8a 0x138429a474791ba 0x124435785890db2 0x111c1fa8493091e) (w 0x16bc20e82e9171a 0xbbc45685970112 0x9240f0813f0016 0x17dc13b82b3127e)) (q (w 0x1743a38989044a 0x19ac21f88c90996 0x786193808f08be 0x4fa1fac6b111b9) (w 0xacc4c3893f0226 0x174265827304ee 0x2e74585443f8bf2 0x256c2d78051091f))) (q (q (w 0x8941a786ab05de 0x7d639381f4869f 0xc9c22f83d5069d 0x10c21a7c8e10bea) (w 0x132c02e843f07a6 0x1cfc112834f1192 0xc9c04781e111c2 0x323444b88df11d6)) (q (w 0x50c27741e186f2 0x10b4324434f869a 0x19dc0a4819f0872 0x25943b8834d0de6) (w 0x25ac3f287eb0fb6 0x24fc62c8140833f 0x17426582430482 0x171433f82e8885b)))) (q (q (q (w 0x130405a83cf00fa 0x1a8449f8141026e 0x1545cd82770486 0x16b449680eb00a2) (w 0x2d611285eb0b26 0x1cfc05a842d1311 0x3234193808f08be 0x2d60f0889711d6)) (q (w 0x144c2028b4f15d1 0x1b920f0c1f10a46 0x2d3c202842d8a46 0x10e611281f48863) (w 0x117c475843f990a 0x2384047871111ca 0x2d664680b50e26 0x2d2248cabf0121))) (q (q (w 0x11c50340b58662 0x66c0ed449383a6 0x9720cdc2cd0736 0x7e411e41db8096) (w 0x8c439c42cd8696 0x13860e18a8e8997 0x66a29ac92913f1 0x1874489419b8fca)) (q (w 0x1f9c2f2819f0752 0x1f944b286f10c82 0x2a844e58a628c83 0x19fe2898b4c8c93) (w 0x103c02687590879 0xa8412f867700d2 0x1ef43d787710f12 0x292c3f387e90fd6)))))) (q (q (q (q (q (w 0xdcc38985e10c2e 0x27da207c21505a2 0xb7a36cca1b108a 0x27e216fc1c9019e) (w 0x1d6644287478fb2 0x48a3adc71311e5 0x10123afc1c9019e 0xa2c072800d00e2)) (q (w 0x1ac0bb4071850e 0x152c2c440e58a12 0x80e15c820282ef 0x30f220fc41f191d) (w 0x1afc62047c78d7e 0x1f861948aba8fb3 0x2e6a3f8c6c31835 0x132457a480b867a))) (q (q (w 0xf62c9803c901b 0x2f920c8c3630321 0x164c02a48118e3a 0x20f638e8aec80ab) (w 0x2dc2422c3351495 0xdcc50f487b866a 0xc9619783249147 0x78245ec71b14f9)) (q (w 0x21c06941e18e4e 0xe061c08c9a81a7 0x2efa078c38701e1 0x1b0438343878e26) (w 0x1cde36487368e0f 0xa7a0eac1d5054d 0xbb42b2429f8e3a 0x159638e898a854f)))) (q (q (q (w 0x2752491c3371781 0xca45044947866a 0x1c1e25d87068653 0xa9a14fc1d9053d) (w 0x173444b42a786c2 0x1d6a4a4c8ab0b9b 0x329a4b5c379016a 0xa724c0c4f90a12)) (q (w 0xfe430e806b050a 0xa3462c831287f3 0x289c2028951054e 0x1bac26086c10a46) (w 0x321452e88d70b26 0x329c29b84d50a86 0x1ec3dd83f90de6 0x1b241a2816508be))) (q (q (w 0x1f944b287e70f7a 0x237c1b082ed112e 0xa9e3f487af1522 0x16bc52e829112a1) (w 0xd162c983610f7e 0x118c379847d063d 0x295446b83450746 0x17942f088c911ba)) (q (w 0x24a437782a70ba2 0x225c26687e71026 0x25944c088df06c2 0x1f9449480c90fca) (w 0xd6c3088a648193 0x5c427881430dd6 0x5d2153c6c902f2 0x1bac1ad84f10286))))) (q (q (q (q (w 0x1e2414c861104f2 0xa9c05f83130412 0xbb436481cd00ce 0x67418f434586c2) (w 0x41c3b3419d9252 0x2a443c1866e820f 0x151408581a487f3 0xfe42f0887c834b)) (q (w 0x13e43758611118e 0x5cc072806909e2 0x19ac37782a7020e 0x2542072c7af0d92) (w 0x1cfc36085931832 0x39405f8313020f 0x7040ce81a511ae 0x1b2404783450192))) (q (q (w 0x1fa43f387bd0f72 0xbb438987eb0ee2 0x21a457388df05ba 0x321c45c83611292) (w 0xde44b587e51252 0x118a064c6bb016a 0x2cc45198981075a 0x24fc0dd8083010a)) (q (w 0xb9c4e082c508fa 0x204c125866b0c82 0x3ec118822f0fce 0x18f43798537070a) (w 0x1adc3f289650de2 0x225c377838f011e 0x2a45dc80f115ce 0x181413c89290076)))) (q (q (q (w 0xd340a481430696 0x1f944b286f10fb6 0x1c4c05a82dd0732 0x39606488c106f2) (w 0x1d8c30e824d0f11 0x2cc43a088090866 0x39406a816d02ce 0xe1405486050292)) (q (w 0xd2c1a686f10462 0x25943de8bb90076 0x1f9c3f589290fb6 0x1c4c16e83990fca) (w 0x3244608379016a 0x2d438988f481cb 0x5e2078c0c90cd6 0x318c034850901aa))) (q (q (w 0x1e843d187330f82 0x2a43028149047a 0xe0c53586f103f2 0x2ee401d834b069a) (w 0x24a43ed89650f72 0x39407887e50fce 0xde405a87131182 0xb345dc40c98192)) (q (w 0xd34054810c81cb 0x3941c287a70ef6 0x1092078c03b0706 0x63c015814f0726) (w 0xbb407381950626 0x2242086c3630d92 0x2584189807103fe 0x39c08683570dd6))))))) (q (q (q (q (q (q (w 0x78c36482ed174e 0x22743e783630a4e 0x321c377845f112e 0x23d2038c0c9011e) (w 0x63a086c7130cd6 0x31b41b280e712ce 0x149c08687e50fb6 0x230444b889d03c6)) (q (w 0xde4643808f016a 0x1baa038c0710192 0x25bc65240c98c22 0x43628081d1073a) (w 0x1f7205dc0bb08b9 0x32120b6c3cd097e 0x294c22f85ed12a2 0xd9408d824b0686))) (q (q (w 0x129c08282df113a 0x1c416e833b06f2 0x2b720cecc870e26 0x230405c803b037a) (w 0xb7c44e8527033a 0x1c4c22f84a7020a 0xb7464386d50236 0x6761bc80710676)) (q (w 0x12fc516878d15f1 0x1e0455088c9079a 0x1f943f4892912ca 0xb7438981c9073e) (w 0x1b041bc80710676 0x17b20d2cae711be 0x41e17686c9020e 0x23244eb81591111)))) (q (q (q (w 0x8bc29b863d02da 0x1ebc5dc86f30de2 0x1fa449489650f02 0x2e40de839f0fca) (w 0xd9429381071182 0x235c36081a5113a 0xde457388df033a 0x46c389845f0686)) (q (w 0xb741258c870daa 0x2e604780710676 0x294c06f80910629 0x286a083c8ab116a) (w 0x1c4c1bc88df0eb2 0x56646b80710662 0xcc43af85350ef9 0x1c408284a706f2))) (q (q (w 0xf3c62e85c882db 0x120c3a3881e833b 0x6742f885c90792 0x41425380df0482) (w 0x22420cec89d11ae 0x54c55f835b0576 0x6741898905043a 0xbb436486eb118e)) (q (w 0x22741b2866b0dde 0x24a43f288f4833b 0x674460803b034b 0x5640b6889d0a4e) (w 0x1c4c33588d7020a 0xcc405c88ab190e 0x566047837900e2 0xcc43898a45073d))))) (q (q (q (q (w 0x5b603881c906f2 0x676198897b0ebd 0x5b646f82d902d9 0x237425f817714b9) (w 0x19342e984291192 0xe7c3378673037a 0x2214440891f0ee2 0x1bac30882d91436)) (q (w 0x1c4c377845f0d92 0x1c419880b91156 0x237c322815906f2 0x5b444e852706ca) (w 0x23d20b6cc87011e 0x29ac0bbc885123e 0x1c4c335816d1182 0x5b646f80710662))) (q (q (w 0x89417e8bc30b59 0x6ee36085930bd6 0x2e44558c870e7e 0x39211ec16d02b2) (w 0xe0c37981490666 0x1f6c4b2837f069a 0x23044f187e51252 0xcc405c8713047a)) (q (w 0x23c2af837900e2 0x5b42da815908f6 0x18dc20c8588847b 0x173c31a848d0912) (w 0x37c2cd824105fa 0x6ec17686c10626 0x149c1b286c90dd6 0x24141848a1681bf)))) (q (q (q (w 0x37e293836501be 0x4c059817b092d 0x1bac46380df03ca 0x149c1b282ed0d92) (w 0x1e8c0724013913a 0x1f9427089290fb6 0x1c4c33588f50296 0xe0c46083790662)) (q (w 0x4c46085b50e26 0x8f444e8365020e 0x22ac047815902da 0x1c408d8c870172) (w 0x1c4c0bb86ef0cd6 0xd9408380130662 0x5640b6823d113a 0x321c05c88ab011e))) (q (q (w 0x1bbc33580710236 0x1c60e489da8027 0x2e645c89471155 0x66a009c01318d9) (w 0x8d44df83811252 0x41e4f98a7681bf 0x41c0a5c43f1155 0xd8446080b508be)) (q (w 0x23c00988e103c2 0x3540e68178820f 0x142403587390e86 0x19441fe884f10ae) (w 0x8c430281470292 0xd3437886f30342 0xec5dc8a490696 0x24a43ed89650f72)))))) (q (q (q (q (q (w 0x4c53b87e50fce 0x1ea442b416d816a 0xab430280e50ca2 0x25945dc834b0de2) (w 0x22aa0bbc9290fb6 0x237c0b680938126 0x23041b2889d08be 0x4c47081e106c2)) (q (w 0x1acc4728107011e 0xf4a083c8b906f2 0x12dc46e805908f6 0xea423185d71192) (w 0x1f1439c83ad0426 0x59c0b58c6312ee 0x9f414081470292 0x1d341a5834d04f6))) (q (q (w 0x7040e6879b1026 0x26fc4c187d10faa 0x157c377824b05a2 0x16d41b2889d112e) (w 0x23840f083611182 0x2d422f814b0026 0x2394047801311c2 0x1a401140598e22)) (q (w 0x4dc598803701aa 0x3ec0de81c1039a 0x1f9401d8bb9072e 0xb443ef87db0fa6) (w 0x116c59e8c288047 0x8bc05e869f0d4a 0x52601d8bb901f6 0x1cec23180371789)))) (q (q (q (w 0x59c0b581690e72 0x1f941cb81bd18c6 0x5243e889291026 0xd3413d827d0286) (w 0xbfc05180230696 0xe8c62c820912a2 0x18b45a080890b5a 0xb4439f85e70b26)) (q (w 0xd9444e8897016a 0x23840f083611182 0x24c46f808f0026 0x4c470870d08be) (w 0x16446f871111ca 0xc14626873e8047 0x78402c88df0046 0x22e4083871111ca))) (q (q (w 0xde4009808f11c2 0x1c9c5a786e48047 0x131c06c405991c2 0x1ab418740938dde) (w 0x3d4296836508e6 0x97c1eb8676816b 0x1dc3d787710b42 0x8543f387e90fd6)) (q (w 0x1445b140d98c2e 0x8bc618410780ba 0x26fc18e8cad11be 0x24a44b286f10c7a) (w 0x11d43f283b90b4e 0x27fc4a884551496 0xde419786b111ba 0x1c443778001098e))))) (q (q (w 0xbe401188d101de 0x6144554149912e 0x426380ef0292 0xbe401188d10dde) (w 0x3642074149912e 0xb4438985e11376 0x32344a888dd00b2 0x1ab45b483111156)) (q (w 0x2504239885f1182 0x147c5ec8073113a 0x131c0a488e5016a 0x234407780010abe) (w 0xbe401186ef112e 0xb3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17047486617),(1,125905424130194),(2,25389360826428660365017092),(9,8523751509),(10,123153825931349),(11,21763210610933072167829513),(17,69824693043224),(24,990910679573217413),(28,76473265985273360310304932),(29,1396185707433099286),(30,1040457421158686884),(36,22064409016637905971519492),(42,8523427187534893203589),(44,101167217500184),(48,109961968525449),(55,66498484090639526938181777),(56,11806492730052581761049),(57,1139531116745236628),(59,3416421),(60,6936818042711980343359),(61,222654191878160),(68,1062977070777671843),(69,9335025397028340801693),(71,15033426005),(72,99516876472360),(73,977398228403298431),(79,5192893617573557357054497390166216),(85,1860033377093230611),(89,10403119255),(92,810740300493619220),(93,117661972979867),(98,842268798232977552),(100,1139548159443697773),(105,2804112281281264459785),(107,14020102025498623320093),(108,6510970429578235045221745908121641),(111,21270224053622982328725850301887905816),(114,52178487109482210287297263533881147432),(116,1139539913710534820),(120,34896853230242881685988274780843196208165257805848),(131,564565947767651419570452988041),(134,316946805790512660052676313117),(136,2064564),(150,828761848245592211),(151,128108473950310),(152,92369782481033),(153,1044962120431427623),(157,69218973125745250625986708),(166,3547421),(172,963869834583351381),(174,1013430326977323167),(187,8376952117345724245278827005542440),(192,121506639339669),(193,77078356066362034874646680),(198,15237587135462965567550),(200,9335038892430503157900),(204,106390194929469984315006999),(206,3247009797028014399510),(207,436943829350563372498414477797963906547741),(210,1400751437990854712),(217,5152341173534631584959373908279443),(223,85837127659277656353087508),(231,1022418282630906004),(234,6510970424742088986349317094801425),(237,732891938021731965830582026265),(240,139104395993276),(245,123156108116120),(247,554663635456612089288302190740),(248,1153060609002799292),(250,9335137994716411666596),(253,1860009738398629923),(254,74357498236005667501834405),(257,11476992167),(267,732891939054749633958316810245),(287,68626081053869810067604122098224054328),(299,92366024007753),(301,10920940896786378416136),(304,9445881521098324631742),(328,120409141239955),(335,34155733486843122229379089),(338,8744810653112195498132),(343,128452426897000134244384806),(350,16040419490),(359,1441222257086496815),(361,14811038575400266766671876),(365,117656267776091),(371,16107577512),(373,138554573168868),(395,16912490593),(396,765081099126245985893602328601),(402,1333127619021185060),(404,576494840720965664),(406,26598655666495355942518804),(419,12819243169),(423,777501910726290008015748186171),(445,1720445434923376687),(447,1396148323836223513),(449,14093889002892973006895),(451,572019282465431600),(456,27202085455049552476389380),(467,250093207523047756379608817689),(469,32040260867454665727688722),(473,11953940565911115702281),(478,8707908163812029923461),(494,99139628415845147576139784),(500,74357535088955371766227094),(506,1867901),(509,8560320698775009566884),(510,33854018603831622046941230),(517,69219378967641615043338389),(518,76775681952661450037510313),(521,69219378967641615043338372),(525,38689205292383033906102303),(527,125357748953229),(533,2335001),(534,9445872513899808170189),(535,871548477452536439869004161056),(536,77380587633869977913401562),(539,1139536615041638557),(540,9335137994716411764905),(556,69823915664425224804671636),(560,4169401056556357066777),(562,8560320693827207323812),(576,12617996333166656479257),(583,4706088540011644592320335716614277),(584,619027450555939876697346908200),(585,316939249118565734946703589393),(587,532371043306132933797030838420),(589,347130056084771167197098067792971284660376),(590,8781690636508180324518),(609,13577380161131719172169),(613,1787951594671849476),(614,103366241099929),(627,9076816020391130185906),(633,9445872513900143714492),(638,9335083928428387672217),(645,8523368657784919367830),(646,11806492730052984635433),(647,9408979025751650787518),(650,75566165760667020611002522),(663,99516675170332),(666,1860034479021031449),(675,10201014313),(679,14160674900),(685,96718788413088096477347896),(686,1144036915530088609),(690,34155733486843122967625760),(706,140200551866512),(734,1612350795985772591),(736,33249297426078882578497577),(740,1071984270166769830),(742,103365434834968),(747,89464311135656095007449124),(758,1139513522411446436),(768,9335137994716411887785),(769,1148557009375518910),(780,1396146673293746198),(786,1441184320110067744),(794,1058448727910678691),(797,1139534415213011092),(804,2596462891729759458043871191343129),(807,108505815185863076356096048),(820,13577380161132323209317),(831,9335137999114458603724),(833,9335178533710665056444),(838,76473265944723370471096468),(843,77380144857950867521085542),(845,1153061708313116862),(876,316951037621258201801626820670),(890,115457138711699237825658942),(899,8892371096552391483593),(900,131407546106060),(903,38388006895683748747477017),(919,25390246441303525124358148),(920,33853834064321745101848592),(921,216056316706820),(922,3219755),(923,9445872480911170617501),(924,218255339962372),(926,1153061709319864540),(927,1867861),(928,224852409729028),(930,217706389553168),(932,213858098855952),(933,38687692501721560006262804),(934,3481897),(935,3547417),(936,1153060609606656197),(939,3252489),(941,1441221707330732088),(942,3219725),(943,84628054382817771708948502),(944,215507366297616),(945,128451320029296518781566984),(946,220455168622608),(948,7859159751647963676829),(949,129660762420795607546544150),(950,257520847316024669460018413585),(951,1013427026160492697),(952,3481969),(953,3514697),(954,1026932878649893029),(955,132506788896870),(956,574473697957081921931403608200),(960,3449113),(962,3514649),(963,871548476862218111511825719321),(964,11068532855527891509265),(965,77380661380305079072645321),(967,572010484828905501),(968,21072666650),(970,633893310309008307950823080080),(971,117111478853685),(972,3514711),(973,3416379),(974,132507057823962),(975,3449161),(978,14093889002891899265055),(983,3449129),(984,1697253590914048327684),(986,3547433),(987,3186987),(988,3416349),(990,3416365),(991,1062977070912282820),(992,216061149134924),(993,3547437),(995,1153061708313092311),(996,1445686270268571668),(997,2629933),(999,1736884),(1001,3449143),(1004,1148548761561784510),(1005,3383611),(1008,170432825565206),(1009,1139532766214004890),(1015,93699942347398217105653816),(1016,1148557009375428796),(1018,3252549),(1020,576530574848950310),(1021,986391133604241540),(1022,990909029164671124),(1023,8117540287063797637321),(1024,8449410519962276364451),(1025,217710416576588),(1026,12550824068),(1027,117108257234972),(1028,224307486343244),(1029,815249400431583365),(1030,959382182840967301),(1032,1441214009675546641),(1033,3416405),(1034,3449173),(1036,3383639),(1037,1715919842378825750),(1038,1067470223769706644),(1040,9224480051571094864050),(1041,2924865),(1045,8191327264458147430550),(1046,8302025745498272915603),(1047,192967377928208),(1050,3514721),(1051,8191345281055680061597),(1053,1022438076189417620),(1054,13577312605487772540969),(1055,3481957),(1057,8560320691625230835845),(1058,1441222253663920169),(1059,9408852907918848647322),(1060,33249297426092078395891737),(1061,846777897163366547),(1062,9408965512754617630815),(1064,1148547663124029610),(1065,77077913394053208400593041),(1068,8560118009301034098824),(1069,3121521),(1070,3023145),(1071,1130524467246309524),(1072,10478313637148706947092),(1073,279807093712985200344504336413),(1075,70730720768154582065520804),(1076,1396149973103796265),(1077,89464237222579010602868744),(1078,129660873150808441663660040),(1080,4612172460519364100125),(1081,93696436758863402946920452),(1085,1441222253059842080),(1089,7748194939520650066367000273469456),(1092,732894658104826098746225098777),(1093,4543806984795933879990405301682332),(1094,7859128224799693914259),(1095,1008923978503487577),(1097,66498890031626628634001540),(1098,139105067049173),(1100,123155771564057),(1103,9408839395470833500310),(1104,9408852906269715611798),(1105,4685909891718796738589),(1106,1867829),(1107,990912329042010260),(1110,1031427681110368419),(1111,1474661),(1115,8707908163813708046537),(1117,9224218816401005297707),(1118,11806479210458009501725),(1122,1867956),(1123,628949106676212739968446455986),(1125,1139515171880214682),(1126,70126146975193350909526149),(1127,16980598988),(1129,8560118009301034123397),(1137,1157565307067269232),(1140,860289793879400594),(1141,1474617),(1142,348491185633564749402467446241190240207004),(1143,119310501748832),(1144,13577312604388730871825),(1145,1441222257086545976),(1146,1441283834637189176),(1147,8449599696438547857609),(1148,871548476862213607912668135453),(1149,871548477452536439868466921501),(1150,1540284404780949535),(1151,139103926198429),(1152,8449581680390569140357),(1153,633901773896662857417586540744),(1154,99517145063570),(1155,123706736386205),(1156,3416373),(1157,1139539363686490316),(1158,77380144857964064948953233),(1159,3449141),(1160,9445872513899808170197),(1161,3911115109376611991556),(1162,12819316881),(1163,9445872506202757030113),(1164,170434436251704),(1165,631425288764845945698136006820),(1166,139103926198485),(1167,3547457),(1168,9076798003793328914582),(1169,4722605200040591073305),(1170,436961110308485313192465169905505058103316),(1171,316944084194618862312706277384),(1172,3383607),(1173,2629943),(1174,70126147164364328548991108),(1175,56629009915936),(1176,3383655),(1177,9224480046622621261971),(1178,3416445),(1179,3121473),(1180,8707921674611717644457),(1181,15436439719),(1182,21762362033678585266511876),(1184,990910679572750483),(1185,93392766444406249623814152),(1186,9076798002144061595846),(1187,576489892113285140),(1188,103357582999576),(1189,576530577600733209),(1190,9076798002144061595798),(1191,959370087072440467),(1192,125906229436562),(1193,11806492730051575128089),(1194,911194293565970936627158900784),(1195,1891582215998275616),(1196,99517815996548),(1197,12148170884),(1198,84628312650745602659000340),(1199,9224480046622218535059),(1201,96718788372536455558668313),(1202,3383679),(1204,106390194929471083827077149),(1206,9076770979996407218326),(1208,9445872513899808121045),(1209,67707963312574717796475028),(1210,8302007727800892760212),(1211,3911115109377417396240),(1212,61147084234342491280401618561539637278),(1214,38386973832962032149930006),(1215,2548009),(1217,56628808589344),(1218,1085496718383685828),(1219,132503030800542),(1220,8449514108801221181593),(1222,101716973527080),(1223,1062976521021759651),(1224,7859114700806403817619),(1225,990912329042010308),(1226,9335052420825262547101),(1227,1441221708135989296),(1228,9076811514592278274246),(1229,9076883580983483097286),(1230,119310501748820),(1231,9408979020804519690448),(1232,77380144799410671918325920),(1233,77379554481081765521449168),(1234,101716168220724),(1235,8560320698775009304709),(1236,1053968221517553861),(1237,1139548709803696325),(1238,9335183030712350212309),(1239,1040457422299799716),(1240,1139531116543770772),(1241,8449599696438547857613),(1242,122607426191521),(1243,1085493419445952713),(1244,38688873093342277149073413),(1245,1441221707330682928),(1246,9445872508951737442492),(1247,1396172513494892585),(1248,747653619948109896),(1249,99136086609449551411879961),(1250,4706086072897311371056559204647076),(1251,76473118411316372855619747),(1252,275400256026210805626448328394161006509926980851892272),(1254,8560320698774203957381),(1255,89464347826477860678475781),(1256,77380144848943669944123561),(1257,8707903660214080315556),(1260,12544673229832528240660),(1263,16980598910),(1264,17281748935912820717339926705188552712),(1265,11806492702015035252761),(1266,106389641527147773028802592),(1267,2695489),(1268,2596405939536001628920759378509832),(1269,3837386670532020477960),(1271,1085497268072390820),(1273,1445712109395968041),(1274,7859164257996504244373),(1275,108203546837467422882717769),(1276,1396163717401870361),(1277,1445703313302945817),(1278,391845606395740185),(1280,76473450479742293045018795),(1281,9408884439714182324393),(1283,316939248491340398847466848264),(1285,4722758330125845266457),(1286,67707963425188350933532820),(1287,9445872512250876231885),(1288,1148550411634647238),(1289,70125113957525223174881433),(1290,12618009845614873600070),(1293,14093889002892973367358),(1294,9335106469518751998149),(1296,38387305919409498815537198),(1297,911162558709718157058575507504),(1298,172630506717243),(1300,77380661380308378211451056),(1301,8154447273364238590130),(1302,1022608296107134116359058210872),(1304,8781690636508180562086),(1306,9224480046622017118371),(1307,9445818464106203160752),(1308,9076770979996205891679),(1309,89464348038151441211490312),(1312,111225898279994892218925097),(1313,9445872506202085826686),(1315,436896996570562585),(1316,1396148323836354601),(1317,1441222253663944745),(1319,4685981958108927688752),(1320,34156065550755547924774942),(1324,232759326963668701521337565204),(1325,1720444883154165819),(1326,139104127590618),(1328,9445872513898734067869),(1329,96718788507642795649114137),(1331,1139539913710731452),(1332,1062976521022054601),(1334,11806492700365767958569),(1335,162180246945796),(1337,6936791015617329299604),(1339,11806492737749364703273),(1340,2292187135104995111894308496736260),(1341,89464347826477860678582277),(1342,11806492721256891613213),(1343,77380144799411771899748512),(1344,89464347826474012052168712),(1345,9445872513900143747292),(1346,11806488217657264242713),(1347,1720497661793001534),(1349,596758434008537276407709204612),(1350,125909316288644),(1352,10920940896786848227363),(1353,693273021061321329719944314897),(1354,1148542164492017842),(1355,77380661308244735919988896),(1356,1062976521022021796),(1358,9445881518900375281886),(1359,9224480046622621212819),(1360,10330559527380601511961),(1361,131402915176610),(1362,1022435876964696212),(1363,77078097811945552831226054),(1364,70126147119328882098208916),(1365,463926291117572137),(1366,72846488526425624830746772),(1367,693273020434064477219677478917),(1368,77380144799408472895103136),(1369,5192923331760982463072209833967816),(1370,76472970819351034809909448),(1371,88520887820434),(1372,39189255943439759636216547539563014862769781735449),(1374,180753149637104807116955320329),(1376,9445881521099733590183),(1377,3023169),(1378,279807093712985193746696372249),(1379,11806492721256891613215),(1380,1441222256012754975),(1381,2324496937563168309252),(1382,7859258841836089974932),(1383,9335137994716478775460),(1384,5132068668962636007108238560764052),(1385,9335083946022519603333),(1386,990910679572963476),(1387,7748415323679420723814185306669079),(1388,9076838541686392299686),(1389,1337603177947988000),(1391,4722830387719346397216),(1392,84628386433218297735618580),(1393,255041944922841808748360679444),(1394,7261382443992048000110918642040836),(1395,69826572509225),(1397,111225898279995991730724912),(1399,2576106208444387287362646030098454),(1400,1062977070777917636),(1404,767592647792980344496917561400),(1405,990910679707459780),(1406,8117540287063797440665),(1407,316941969976567251740893052953),(1409,1589841040964452384),(1410,871548477452536443167740338208),(1411,8375812720143709257879),(1414,8707908163812835532964),(1415,32040113316027771239383056),(1416,122609909031058),(1417,11806492721256488837137),(1419,125909316518055),(1422,14646867932857311076356),(1423,8302007727800892956829),(1424,8191327264458147430423),(1425,105014636109986),(1426,77380661308242536896708760),(1427,188570002571286),(1428,3247018808627127697430),(1429,31133086873886977643823126),(1430,3800421132487681687577),(1432,1512808670923533189124),(1433,14130777970944667746329),(1434,11806479210457606725657),(1435,9445881521099398504607),(1436,9408965510005838848215),(1437,8523427204579470934178),(1438,9076883580983483097254),(1439,1153060607123480733),(1440,1139543212379906244),(1441,7969822189595405746312),(1442,871548477969045275582340005917),(1443,9224371956933029175443),(1444,8338788606713825362083),(1447,139104396091610),(1448,1441221707330617369),(1449,11806492730052984610857),(1450,11806492702014833950745),(1452,9445881518899301408958),(1453,693273021061321341265286209541),(1454,10330613570576129925140),(1455,1139514621721305151),(1457,68916741670855888258367620),(1458,1053963823135424669),(1459,128657693253789),(1460,7859263336088862007444),(1461,34155991781797499350007833),(1462,59546385810566066260443269),(1463,954875284611965077),(1466,1044961022799282245),(1467,564567156693471053444235296900),(1468,9076870068535265927331),(1470,8744815141316914987162),(1471,9445872513899741094076),(1472,8707894651363880632489),(1473,117108861280405),(1474,1112518865903722660),(1475,1860035030454681622),(1477,128657961754837),(1478,534854781291796676850608128145),(1479,463918595274252313),(1481,812122821726079750340384202820),(1482,14020088508102336061532),(1483,8449581680390569533588),(1484,534854781291724614308432330888),(1487,7969822186288145670153),(1488,89464680079544767983435812),(1489,9224227824150015852602),(1490,1153061708849987647),(1492,9445872513900143796412),(1493,8080529691580627828893),(1494,8892389116999154548900),(1495,8449455562006669320340),(1496,77380661380310577234706608),(1497,9445818464106941358256),(1498,8449599694786998206597),(1499,9445872500152691040382),(1500,1396185707433099302),(1501,141295700803680),(1502,1153060609606656188),(1508,2580791),(1509,391845606395715609),(1512,1396146673360740371),(1513,9076798001594171441305),(1514,224856637816865),(1515,10920936417926769352740),(1516,1139513522411446420),(1517,9113493306615820222627),(1518,1387139475112796180),(1519,9335137994716478873769),(1520,117112149655684),(1521,1031441426817654949),(1523,121504357056540),(1524,8449599696438547783828),(1526,1031445275377049801),(1527,609136323244058008026755850418),(1528,8707894648615906992292),(1530,77078097884011944036024486),(1531,11806425167262078337049),(1532,1441214009675546649),(1533,95668787273893),(1534,311989605208932938246862815236),(1535,1148550412170936464),(1536,9335092958719332917401),(1537,128657156366540),(1538,9408979025752724644060),(1539,77380661380311127124738249),(1540,9408965510005369086167),(1541,9445872513899673854140),(1544,9224480048271284650147),(1545,9445881522747860492493),(1546,77379554490086765215948960),(1547,70730610069672442763862229),(1548,9224480046622352752787),(1550,8117526774615044055188),(1551,9408947492308190380210),(1552,1085497818029531354),(1554,16107184253),(1555,9408979023553500029150),(1557,619044377030187124733630783666),(1558,77380144857966264442298513),(1559,9445818464107210014865),(1561,1139528917520162844),(1562,1523775),(1564,139103926198300),(1565,5192923331761462159491166986043607),(1567,9408695264887715373203),(1569,90720582148242),(1571,117110136389781),(1572,8560226109437932511365),(1573,6936804533563976654994),(1576,8191345281055881388189),(1577,9113763556682685284518),(1579,77380587633869977040683165),(1580,99516675203221),(1584,109958210052137),(1585,217706389577757),(1586,8449455562006669197458),(1587,1400689857017610281),(1588,76776124724056065585152188),(1590,1474645),(1591,8486502191785355837590),(1593,72846230213461798211363014),(1594,576494840720990228),(1595,828761848245551236),(1596,9224444023324234522794),(1597,959355791340642450),(1598,69218973125754597615673497),(1600,116554742833239),(1602,1867988),(1603,2064469),(1606,1376313),(1608,9335106460721517985940),(1609,626473528607690908850982633620),(1610,628950012964681517980135686292),(1612,2064596),(1615,8191327264457341788313),(1618,106389641527147772827476000),(1620,38387564200849226749902877),(1621,2064437),(1622,8377170021392622506956550096535608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2488221,get4 s2488221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2488221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292c05ac8230b41 0xe8c2f082150c2e 0x1ac4472851f08f2 0x1bbc000837901de) (w 0x10a42c341498e26 0x186c36b867709e2 0x24d43b886f30a6e 0x1f943f387eb12ca)) (q (w 0xb7438983791376 0x19ac37786d50e52 0x23242f286ef0002 0x2b9c46f80ef08b2) (w 0x8bc23e89c88297 0xc7c37886f30cda 0x1e7c3b8819f063a 0x1fa43f5892912ca))) (q (q (w 0x26ec460889d0fca 0x1a7c1d1836106ca 0x217c23c88d70dd6 0x147c31d8a5d08e6) (w 0x17940a588e500e6 0x23742c984591192 0xb7457388df0292 0x41bc80ef0e26)) (q (w 0x217c48841498dde 0x1cc28f8727169e 0x183c16082468297 0xda40b3c28d0c6a) (w 0xc4c006862713de 0x1ab422983c31352 0x217c23c883b12a2 0x2344077894108e6)))) (q (q (q (w 0xff411f82da82d3 0x26fc11980fb11be 0x1b5c311831d063e 0x259449a86f30de2) (w 0x292c3f287e71252 0x10142ff871106f2 0x5a427885110a3a 0x23840a588e502ca)) (q (w 0x24c37780010292 0x237a0b4c8d101de 0xd7c4f788c101be 0x25444d487690c4e) (w 0x1dbc4a0847908a6 0x5a444e852112ea 0x239438886b111ba 0x157c0a488e10296))) (q (q (w 0x263404983790002 0x234444b80ef067a 0xbe40118059064e 0x10c02440238dde) (w 0x12605f80728087 0x1b4436989a908e1 0x8c3e740598d4a 0x37e10888b88127)) (q (w 0xf420a4c0330019 0x3b423c416997de 0x5b6011811082d7 0x24440bdc453169d) (w 0x61628f87271566 0x2a0a0b5c3c302d5 0x27d40f0419b8e4e 0x21620cfc4c70296))))) (q (q (q (q (w 0x22ba0ddc5f9130e 0x8f646e82318046 0x1f8417d8b9f04bd 0x1fa449489090f5e) (w 0x17945a987e50fce 0x8fe1bc871305ba 0x67e0cd86c9033d 0x232411e823f11c2)) (q (w 0x40b6851f098e 0x24c45c86ef112e 0x8c19f88ab11d6 0x2b9c0cd88e0847f) (w 0x300447b88df0d4a 0x22ac11f823111ba 0x40b6851f098e 0x8c604986ef112e))) (q (q (w 0x2fc4c7807314b9 0x242432282fb11be 0x23cc16c87e7070e 0x238438988eb06f2) (w 0x5ac006821f03ea 0x24c28f84c71282 0x22e437788970002 0x2294118816d0046)) (q (w 0x29ba0fac0231172 0x2372072c0e50212 0x8fe45c82318436 0x32126c21103e9) (w 0x22e20b5c16b1282 0x632126c023049a 0x6364dd87e50e26 0x237c2f58c5316f1)))) (q (q (q (w 0x81c1438667031a 0x23ac3fc822f0c6a 0x82417982d906f2 0x165c389866b03ea) (w 0x131c0b6851f02d6 0x8c45c86ef0002 0x22ac11e88970126 0xe0c072418d849a)) (q (w 0x1f6c4b280f10076 0xb643f28a4f1252 0x19ac0fa88f50432 0x23041b981f30e26) (w 0x147c0b5818d11d6 0x225c3778001098e 0x22e411e816d049a 0x2aa2072c0230126))) (q (q (w 0x17dc078c3fb0816 0x22ac118818d8772 0x24c26380e501be 0x8c45c86ef0002) (w 0x37e0fa8209112e 0x4e2072c0dd18f5 0x16545d641198232 0x86635a88b88273)) (q (w 0x5b411f851f033d 0x24c0fa80df11c2 0x1bbc01188970002 0x8e082897c8003) (w 0x279c4b1409386f2 0x224a06fc2dd1386 0xb44493416d8062 0x24a456b803a833f)))))) (q (q (q (q (q (w 0x1f241cd41f592ca 0x8c619b81c9019a 0x11444cc8821182d 0x8fe31785aa847b) (w 0x1da202cc0590479 0x8540cf423d86be 0xa9e1fa88e4849b 0x312a162c6b111c9)) (q (w 0xcc400042cd929e 0x2bec0b4805885b7 0x208202cc4b908a2 0x114402c8b8b0da2) (w 0x1c444fd8a4a82d3 0x239445583790662 0xbb411e42df8002 0x23045128650847b))) (q (q (w 0x227403d823d10aa 0x7240e982d90596 0xe6c1cc86f10796 0x1e643f2887f0906) (w 0x1f5c49487d30f36 0x252c4fc85450fa2 0x22e411284ad0e22 0xde419881050d6a)) (q (w 0xb7c64388d10002 0x239415388c911ae 0x179c06f88e080f7 0x28c42e388db0792) (w 0x8bc25c85930d82 0x26fc18e8cad11be 0x419882a71192 0x1bc431e892900f6)))) (q (q (q (w 0xde4472871112ca 0x1f9464388d10a9e 0xcc447287111496 0x22ac03d847b06f2) (w 0x12e458f40df8002 0x18bc2d942df913a 0x236c0e482de85fb 0xb7e0008a850736)) (q (w 0xc2624f80b309dd 0xf6434e85f516e9 0x16dc24f8a2111c2 0xf443258a1b0b72) (w 0xab446d849d11be 0x3ec25084b9045e 0x18f418f8cad063a 0x1e7c37986f10a6e))) (q (q (w 0x1f943f4892912ca 0x2394388822505be 0x153c1bc80010662 0x11ec06f8c8711a2) (w 0x86415388c900f6 0x250c17d407b91ca 0xb6410d892281bf 0xcce06680de8437)) (q (w 0xcfe1688adb10d5 0x1bb21a2cb3314b5 0x147c2388307083a 0xe06228863b156a) (w 0xf621c1c7130db1 0x2bfa1c2ca210756 0x19143274387886a 0xde429a438f93ee))))) (q (q (q (q (w 0x1724117825d0f56 0x184416e838f11be 0x231c47085fd0e1a 0xbb40f086e90dd6) (w 0xcec1e788d706c2 0x22ac2f180010096 0x321428f88dd1192 0x22bc03d86c90dde)) (q (w 0x4cc12e438f91ba 0x1fa44b287af0de2 0xe0c46f8a4b0fca 0x23842fe871305ba) (w 0x12c19d83cf11ae 0x232445585e30002 0xe3c460837311ba 0x22740e4833e8267))) (q (q (w 0x22bc025833b06ca 0x23041b9813303c2 0x445588dd071e 0x27a2099c07b1192) (w 0xcec1bc82d1042a 0x1c5446e85e30096 0x236c00081d71192 0xc4a099c8ab0266)) (q (w 0x27ec1cf425d84d6 0x235c0008379064e 0x63c0a989048707 0x22741c7c0f5047a) (w 0xb641c181bd0392 0x1c4c468851f059a 0xd840f088e102b2 0x1ec099800105da)))) (q (q (q (w 0xcc40d289f88267 0x235c00088e10e26 0x69609988c106e6 0x9f40a280a71579) (w 0xd2c1a681270246 0x1f4c3eb87df0f0a 0x27f44fc82cb05ae 0x22740e48331020a)) (q (w 0xdcc0d281e106ca 0x235c25681331182 0x29e03d88c90002 0xcc41bc810515dd) (w 0x29c46d853d0002 0x232400088d7095a 0xcdc1c340a7918a 0x7241c1413391b6))) (q (q (w 0x25442f6823d113a 0x1bac52e82d90522 0x56438988d10a3e 0x41b081e111c2) (w 0x56603d86c9014e 0x72446b89fb16a9 0x1f3a0d2c8b90002 0x1c4c470862d1222)) (q (w 0x22741bc81a50e1a 0x1ec36480a706c6 0x2a1a16bc15905b6 0x22743f2883712ca) (w 0x114c1bc81a50eb6 0x234428f86eb14ba 0x78447080130e26 0x1b24053815905ae))))))) (q (q (q (q (q (q (w 0x22720acc2db00f6 0xd841b188b90f1e 0x56446d88d700f6 0x247c1bc8a7c834b) (w 0x13c45f3856d1072 0x1c5429e81a518d2 0x56446d801503ae 0x1ec36a86c905b6)) (q (w 0x446b84ad0dde 0x324a0acc0a71192 0x235a0d2c6a50d8a 0x56446083731416) (w 0xd9444e81c905b6 0x244216bc00100f6 0x234405f851f034a 0x1fa43c08aa10252))) (q (q (w 0x22ac02582d1072e 0x1c4c470862d0872 0x22740e482d70e1a 0x446b84ad06ca) (w 0xdcc03d80a71192 0xb5e16d81591182 0xb641c1c9fb0731 0x23041b988d70002)) (q (w 0xe4e38982db02b2 0xb5c1cfc1e111c2 0x3d464a42d780f6 0x22745f383650753) (w 0x236c00a88a311a2 0x235c03d86d505ae 0x56446080a70dde 0x27ec53b401585b6)))) (q (q (q (w 0xdcc46b80011156 0xb5e0ac88c105b6 0x18021d5c0150f9d 0xe4c470819b1356) (w 0x29c03d82d70756 0x109c0c3847685af 0x15742c841879352 0x110c0c384cf0b0e)) (q (w 0x1a9436286c7080a 0x1c4c470862d0336 0xd9c29382d70e1a 0x29c000811b0dde) (w 0x5600a815900f6 0xe7a053c3730689 0xb6c05388db002a 0x446b81591182))) (q (q (w 0x1f940fa801580f6 0x23045af800113c6 0x1ec1b2889d06c2 0xb6c64284510972) (w 0x10e445540a7802a 0x4009864911c2 0x22741b088c11192 0x29c16d807b06ca)) (q (w 0x153c25c81f4814f 0x278c3f280a711a2 0x5423d800105b6 0x22741b088c116be) (w 0xcfa053c07b06ca 0x103434a41598096 0x1e5403f82e304ee 0x1004221841d00c2))))) (q (q (q (q (w 0x11c455883810616 0x114425c863b156a 0x5644558c850a3e 0x46c37788dd05b6) (w 0x7245af80151192 0x403d8365113a 0x29c38988e10e1a 0x12e44d6891080c3)) (q (w 0x1e0455088d10a3e 0x22ac16883970fd2 0x18416d862d0872 0x29c386871311c2) (w 0x2d7c1b2889d0392 0x1ec00a88c90002 0x29e0fa87e480c3 0x1c4c000833113c6))) (q (q (w 0x1bac36488c106e6 0x147c2388ab5083a 0x234425c8b1f113a 0x78447080130a9e) (w 0x5423d807b00c2 0x1f8c059882a830f 0x61c53389a90a96 0x153c28f84b908e2)) (q (w 0x784470801311a2 0x11ec000811b00c2 0xe12030c07b002a 0x16e4325823901fa) (w 0x2ee401d85d506f6 0x1bcc49484b502ee 0x5de4b287150de2 0x1dc441a8b450986)))) (q (q (q (w 0x1fa43f587ed0f3e 0xb6c53e81590fca 0x12d438a81d711ba 0x4464806111b6) (w 0x22741b088c116be 0x23420c3c07b06ca 0x21ca16bc061011e 0x12c1688aaf10da)) (q (w 0x24a43f684b503ae 0x29f43f287e90f02 0x1a745ef433f8e2a 0xf44654849f11c2) (w 0x14dc31e849d11be 0x1bcc378822f01f6 0xcfc4558bb90076 0x29f43f2892912ca))) (q (q (w 0x61c16b84510662 0x2d7c1b288c1113a 0x1c5403d801506c2 0x4464806111b6) (w 0x23742f1824c830f 0x18446d871503ae 0x4455804b05b6 0x254418643459192)) (q (w 0xdee1768343129e 0x1b5444e8be70751 0xdcc19f838188be 0xb5c1a2837b1182) (w 0x1ec08d86ef1156 0x18446d80011192 0x249219fc18705b6 0xa440488313017e)))))) (q (q (q (q (q (w 0x1bac3418b4f0d12 0x236c25a81d703e2 0xb6c00088c900c2 0xcfc0c383790496) (w 0xd16176807b0d92 0x2fc2358b210245 0x3141ad437b88a2 0x9a403a8a010142)) (q (w 0x88c482826b04ca 0x2884151837b0626 0x15cc2ff85370852 0x13c4294891d0ada) (w 0x20d426188e1068a 0x1fac3f687810ee2 0x59453e81eb0fd2 0x1c540eb80150236))) (q (q (w 0x232403088db096a 0x1b241bc82db0002 0xb5c17682cd00f6 0x125a062c33f030e) (w 0x22745f380f512e6 0x408d80c508be 0x18403d80150daa 0x31616b833f030e)) (q (w 0x1bcc261853b02ed 0x1fac4b2879f0ee2 0x416f87e50fd2 0x18446d87151192) (w 0x54228824b05b6 0x230419f82d706f2 0x11bc07440c5818a 0xbb46348313123a)))) (q (q (q (w 0x11b401c41778d92 0x15cc52e84f10d1a 0x14dc3028a210fc6 0x1bcc37882a90286) (w 0x20d45dc834b069a 0x24a43ed896503ea 0x230453187e50fda 0x23741c0822502ee)) (q (w 0xb5c2288379018a 0x12d40c382db067e 0x18446d81d70e2a 0x232403d80010dde) (w 0x1863e78039802a 0x128428f819b0309 0x1c4c06f88db11c2 0x2e402582110e2a))) (q (q (w 0x18419b88c91156 0x227406681c90d92 0x22e4000807b06c6 0xe446240c58072) (w 0x25941bc86f481bf 0xe8436087e511be 0x1c4c16c81690a6e 0x2b447082f51056)) (q (w 0x18ec0cd803101f2 0xcdc08d851f0972 0x18422880391172 0x22740e486c9002a) (w 0x37c000807b06c6 0x23ec2a0888282d3 0x2d143f289650266 0x11c38a87ed106a))))) (q (q (q (q (w 0x2a143f487810252 0x5a446d84b506f2 0xe445c80cd066e 0x1ec1b1889d0392) (w 0x6ca099c8c90002 0xf44006896d08da 0x27bc35585970786 0x18b45678b850b66)) (q (w 0x3ec09988e10bea 0x1fa410487810246 0x12d41bc8a850462 0x37c0b488db0e2a) (w 0x22740e480cd018a 0x5446486ef06c6 0x401c88b9066e 0x1d6a062c07b00c2))) (q (q (w 0x22e4053c337014e 0xdcc22880010072 0x238438980c51182 0x5425c89ad0336) (w 0x1ec06f80610a3e 0x30c05481228267 0xd9c0b2839082d3 0x2d6c29d816904fa)) (q (w 0xd341a587a50de6 0x1fa43ed89650f02 0x1c5425a8a850fca 0xdcc09988db03ae) (w 0xcdc46480c51182 0x31600080391172 0x3e2099c1e111c1 0x29742a5882d132a)))) (q (q (q (w 0x11c4018841d156a 0x147c25c863b0dd6 0x8c20bbc6c908a2 0x1cac567820906f2) (w 0x165406686e70172 0x145c48e8be714ba 0x1b5437780df18d2 0x75c364845f1172)) (q (w 0x1840bb88db0e2a 0x1ec00a8039018a 0x205cc0010236 0x23041b98451014e) (w 0x12e401c88b90172 0x7844708713002a 0x5603d8061018a 0xe4439c85051005))) (q (q (w 0x2fc64a88dc814f 0x29c0fb82fb0d72 0x14ec510857309e2 0x2d6c0b486050556) (w 0xd2c3d286f10de6 0x24243c08835069a 0x1fa43f687db12ca 0x12d454287e50fce)) (q (w 0x5446d81d70e2a 0x18405c88c106e6 0xe445c8337018a 0x4377807b1192) (w 0xe616c88a8802b 0x5b2030c6450cd1 0x2aa203dc6a90b36 0x26402f8027004a)))))))) (q (q (q (q (q (q (q (w 0x961dc83f307da 0xa6a04cc3b50809 0x2462053cbf70f96 0x14dc3f284991252) (w 0x2e61bc870f150a 0x2244a883bd0019 0x37e35988d0818b 0x16bc5548597188d)) (q (w 0x5a61dc85f7044a 0x26bc1fd895511bd 0x23dc354845512a2 0x5de30d86d709e2) (w 0x11540c2c951135d 0x61e5f688f707a6 0x1aa42ca8b8b11ed 0x189c5c541b3898a))) (q (q (w 0x17cc63988b7030e 0x61e0d984c5088a 0x1fac49a877102ed 0x1c4416c89970fce) (w 0x61c47088e5098a 0xcc400a8c99054e 0x5de0008cab1172 0x22aa0fac70711bd)) (q (w 0x18444df81f79702 0x237c05c86d70d3a 0x24a449a8a2d09e2 0x1f9c29b84bb17da) (w 0x1c3c46b854f0fca 0xcc41bc8093150a 0x5dc46d82a70772 0x23943888c9908be)))) (q (q (q (w 0x22aa05cc0150002 0xb1c16886990bf2 0x2d3c37189a282ef 0x233c0cd42318e4e) (w 0x1c9c48b8527136e 0x24bc4e042658c5a 0x10e4455824513f2 0x24a435d88b90112)) (q (w 0xadc0e483970fca 0x1a64347889d058e 0x23c393844504ca 0x18b42f9833106f2) (w 0x4c4708c850b3e 0x541ea800111a2 0xd8437540138172 0x1ffc467408f8d92))) (q (q (w 0x916262851f0d4a 0x247202dc05b1155 0xc2c5ed426581d2 0x18ec0b687ef0932) (w 0x235c2a782790a6e 0xd2c37980fb045e 0x259401d8bb913f2 0x298c3f289290fb6)) (q (w 0xde4000833108be 0xd844608365113a 0x5400984c50172 0x27f416888aa84d3) (w 0x25c00688d70376 0x161c1188795035a 0x268407180f7060e 0x1b94470814b088a))))) (q (q (q (q (w 0x914134870d0e26 0x4c00a811b098a 0x22740e483611182 0x52e00080b906ca) (w 0x81c0d6c69d0931 0x3ec11782790a6e 0xec5dc834b0de6 0x1f6c4b2830b0602)) (q (w 0x12ec239816d1252 0x2a1446b854f0fca 0x52c46d87150126 0xcc4009845f002a) (w 0xd8446083790002 0x6b4307414b8172 0x3ec13c863d0a6e 0xec1a586f10de6))) (q (q (w 0x12ec49487db12ca 0x2a1446b854f0fca 0x1b8c46d87150126 0x52c48e851f0db6) (w 0x2e400a83611182 0x4198801308be 0x24e457803b86f2 0x2be2030c5d300c1)) (q (w 0x14d40a5c8d70a9e 0x24a43b8806111be 0xb645a887e50fd6 0xde4000833108be) (w 0x1c340f088e1098a 0x4c00a82450dd2 0x5ca030c0b90126 0x14dc2b087e30286)))) (q (q (q (w 0x1f944b286f3124a 0x22ac04887e70f72 0x24a40a588df1556 0x38c44e8a7d0fca) (w 0x11cc05f81d70116 0x1a0c5a7845f0a9e 0x1ba4377872b0d12 0x2bec1da88cf0dd6)) (q (w 0x1c5401188d70976 0xcc41bc806111b6 0x4c04980150002 0x2f5a030c8af0172) (w 0x8e43d84091842a 0x6b618e831f0476 0x237c03381bb80d2 0x29f43f289290296))) (q (q (w 0x235c25d86d517ce 0x147c46d87150046 0x419883790172 0x81e00a801308be) (w 0xc4c48289190179 0x33445c423192b6 0x50c23a83bb0462 0x81c0bc8175017e)) (q (w 0x52c46f80911156 0x1fa449487b90f5e 0x24c53e87e50fce 0x226436a8be709e2) (w 0x12ec22f854f0a5a 0x236c38a802311ae 0xde405c80610a3e 0x4c00a80010662)))))) (q (q (q (q (q (w 0x1bac2298a5c80c3 0x246262824511ee 0xde400083310045 0x1c4c63a81f68047) (w 0x2fc47088b914ba 0x11e40cd803b08a6 0x6cc122809111ee 0x235c01188db098a)) (q (w 0xee41bc80b917da 0x4c00a806111ba 0xee3d783248047 0x17a43f488e111be) (w 0x22ac38a839b0be6 0x236c44c88b70412 0x29742ca80e91272 0x145c48e851f0a5a))) (q (q (w 0x419880b90046 0x18446e83b906f2 0xbf2000c013002a 0x1b242794013876e) (w 0x14bc18940158e4e 0x18636788e68047 0x2272048c35f1139 0x18401180938922)) (q (w 0x1b2011c2ed0122 0x6e14e829b0036 0x1ba036c2290625 0x101448380830a4a) (w 0xc3a037c287051a 0x8c12580b98686 0x2eac0b288db00de 0xd7c1ac814f06ae)))) (q (q (q (w 0x16c050402385da 0x2cd202dc2c705a2 0x154c5ff406f8676 0x52e39287050e06) (w 0x5d6202840712ed 0x66e36186cf1185 0x2ef4373867f0fe1 0x22c446a88bf06c2)) (q (w 0x66c471826111b2 0x1c841b08bbc8367 0x1cdc44541f791ca 0x2394390836103e2) (w 0xdac22f82ed03ee 0x66c46088b90d66 0x23841b586b30366 0x7de28081728367))) (q (q (w 0xdac130872311c9 0x242a103c6b30336 0x1b9c37483570c16 0x23643918361177a) (w 0xdac103823185da 0x4a2103c6b30336 0x1e04203829d01a6 0xa3420280c90f7a)) (q (w 0x14bc0c087e70fd2 0x53c5fc82d9017e 0x232c44e8bab092e 0xbb41b0835704f2) (w 0x20446528016829f 0x1f9c419812908c6 0x1e4c3dc8781102a 0x53c067850103ee))))) (q (q (q (q (w 0x50c46d837506ee 0x46c1b588cb0166 0x1acc0cd82070496 0x310a00bc1b3190e) (w 0x2f642f680af03fe 0x232c08d80170686 0x66c176836106ae 0x5e643836b0d66)) (q (w 0x81c00b81d711b5 0x265200bc8c111ae 0x5c45c40af8aaa 0x53e28788da802f) (w 0x23940a78231111d 0x22c428788b2829f 0x12c446088e5029e 0x117c08d819b002e))) (q (q (w 0x96200bc6b306d6 0x5a0a7c5e1042a 0xd945db401786da 0x23041b080148303) (w 0x296200ac89b06da 0x14dc00a81c9019e 0x129c39187050302 0x561b5800113be)) (q (w 0xd943908c570fe1 0x6ce4ef88e10337 0x14dc52c80cf1139 0x129c1b587210e0a) (w 0x2264470800113be 0x5600080150366 0x1cdc0f088ed0fe1 0xdb439088c106c2)))) (q (q (q (w 0x41400a86a111c2 0x44ef836b08be 0x2ef43068404802b 0x232c274836106ae) (w 0xdac1b688c105da 0x277c1b587050e06 0x182c20241b38002 0x2ef437486e71456)) (q (w 0xdb4460836106ae 0x277c1b581b30d42 0x10ac0fb41b38002 0x7860eb80cf0ebe) (w 0x281c3de80d30539 0x18445fc82d90fce 0x23fc202808f080e 0xd0a047c89d03ae))) (q (q (w 0x14bc5ec8313120a 0x30fc5d5808f051a 0x50c13c81e1113a 0xbb4465836106ae) (w 0xdb41ba83771182 0x6cc386872311b6 0x129c1b5811b020a 0x5600a800113be)) (q (w 0x2984373860711fd 0x1c24373408f86ca 0x5445c40d3977a 0x152200ac017190e) (w 0x18f44264017905e 0x25e20d9c6750ae2 0x4cc46d41e18ba6 0x5619880148267))))))) (q (q (q (q (q (q (w 0x5e5828047002d 0x1efa00ac6bb0029 0x24f2103c7510c66 0x239a046c08d05a2) (w 0x5600a82318002 0x235c130831711b5 0x98613088da848b 0x236a134c52514fd)) (q (w 0x2484202426b8962 0xaa4191428787a2 0x101422b8514851b 0xe3448381b104d2) (w 0x154459c86570586 0x227446b88e104d3 0x17cc347429d8e32 0x1c6428642a38c5e))) (q (q (w 0xb3600a89be8553 0xb5e02380410359 0x1c9422285511829 0xb7e392878a85b7) (w 0x321c39181811139 0x14e40f041818002 0x1af446b88df11fa 0x15b429b87010d7e)) (q (w 0x1fb440c8771106a 0xe6c16c87e50fd6 0x29740eb871d11ba 0x9ac46d808f11c2) (w 0x146c27880150336 0xd94373861114c2 0xe1a047c00113be 0x23c64341e18e3a)))) (q (q (q (w 0xbf60d5838c811f 0x280c01682ed032a 0xf4189870b125a 0x237c29786bd0b26) (w 0x17442ec863d138e 0x184416c8ac50ce6 0x2c1427885370dd6 0x117c1ea89e5086a)) (q (w 0xd9400089df002a 0x16b2180c22503ae 0x235a183c6eb086e 0x2a32187c55513f2) (w 0xf8448985af001e 0x127c44f828104fa 0x2cc0aa80ab0692 0x2bc27788c10286))) (q (q (w 0x13543ed811b08ae 0xc3c4fc88d70d7e 0x17dc18386dd14ba 0xd9411283011192) (w 0x1fac3b887e51252 0xe6c3f68835085e 0x66c470870d03ae 0x54643800113be)) (q (w 0x236c135845f190a 0x2cea055c181011e 0x237c46b8c85115a 0x118416688c913f2) (w 0x24a405588ab0686 0x23840eb839b0fca 0x66c047870d11b6 0x277c00a845f0236))))) (q (q (q (q (w 0x321c1b281810002 0x1064227408f913a 0x23e04788b88157 0x2be22b85550611) (w 0x2aa059c44d0d29 0x2454613858d0cfa 0x1afc2878551152e 0x309c161838c8157)) (q (w 0x143c2a880ab0356 0x1aec04740ab8d7e 0xd84636408f8662 0x66e1e880ae8303) (w 0x2a74218851305be 0xb3635f85511812 0x235c25381050339 0x321c4ef82cd033b))) (q (q (w 0x54000811b11c2 0x18c421642cd811e 0x13bc1a986e885bf 0x1014180c51308ae) (w 0x1afc2a88a9d0a1e 0x6d4143430785be 0xc1c17e838d05b6 0xb0c54e8c0905be)) (q (w 0x143c2a886bf184e 0x2ae055873c850f 0x277c180818101a5 0xb5c49e40d38002) (w 0x4a411d8087003a 0x1e0418e817908c6 0x1fa449487b91026 0xb641cb87e50fce)))) (q (q (q (w 0x33c0e480151306 0x2bc464242d791be 0x227c46483e707be 0x12842598b250b1e) (w 0x154422f811b05ae 0x6d420286070cbe 0x13c42918513032e 0x230405582fd071a)) (q (w 0x154461382c301a6 0x321c4ef850f0d7e 0x34e000808f059a 0x34c0cec0150339) (w 0xfa41e840d3811e 0x56c1c642cd893e 0x13bc382835311d2 0x1f1c22b85550cba))) (q (q (w 0x1afc374873d169e 0x118c00e81ac82b7 0x24a43dc881302f2 0xdc094877d0efe) (w 0x541cb82c70142 0x7ac13580cf0392 0x236c28081650236 0x440d642d7810a)) (q (w 0x1ee43c081790252 0x1f943f387e91252 0x1974041808505ae 0x33c0e480150e06) (w 0x277c46d850104d6 0xb5e35f8001190e 0x1a5415a81810719 0x105c21182d70dfe)))))) (q (q (q (q (q (w 0x155c5a785310dce 0x6740ad845f0aaa 0x34c643800113be 0x31ba16bc08f02ca) (w 0xe340da817709a6 0x1c1408d845f0302 0x321c4ef87010cba 0x6b20bbc6bf0002)) (q (w 0x5e40948011010e 0x1fa449487b90f02 0x21e1cb87e50fce 0x2ef4318841702ee) (w 0x9ac06781c9002a 0x6740ad88db0a02 0x34c643800113be 0x237c16b808f02ca))) (q (q (w 0x277c0c086e682ef 0x1de20c0cc870002 0x16c03a80090056 0x127c24c83d107d6) (w 0xa4416881151156 0x604371867d0cf2 0x46c0f585850716 0x1974382816502b6)) (q (w 0x115c00089df0e02 0xb5c54e8177080a 0x321c0ce86bf11be 0xae163808f01a6) (w 0xf9434c862d0e7d 0x127c166849907a2 0xb1c015838d036a 0x277c380865d0e0a)))) (q (q (q (w 0x5dc20284570002 0x1afc46f82d7153a 0x21c0478c87033a 0x33c0e4801511be) (w 0x34c46d850104d6 0xe9c455402b811e 0x28dc60389871192 0x23745a78531082e)) (q (w 0x196c59b8c3b0f8e 0x59422f815b0056 0x67400089df11b6 0xae04780d3190e) (w 0xa0c11b820d03f5 0x1f043b283b1009e 0x20a43fa87570e72 0x1524027c827104a))) (q (q (w 0x23ec00880fd09b6 0x4a44f2856d0332 0x7dc0bc84630ebe 0x1ee44098781106a) (w 0x1f943f387e90fda 0x238438e829f0736 0x40ce847b0056 0x9ac06781c9002a)) (q (w 0x23c06988db0a02 0xae22489d08023 0x321a008c3310021 0x74027405b8e42) (w 0x279423184db0a92 0x7dc05481a102f2 0x23ec2808ae103aa 0x236c3af812912d2))))) (q (q (q (q (w 0x2384643872304d6 0x204c3c0883500b6 0x1f9c3f487ed0f72 0x4198839b0fca) (w 0x1c3406781c9002a 0x1b5a008c011011e 0x444734015926e 0x41419640118002)) (q (w 0x64c04a818e809f 0x8c482858502a6 0x1b3c1af80f5047a 0x44437788db0a42) (w 0x8e00888d10236 0x235c2a784b91141 0x16e46880fb020a 0xe6c03ac92b063d))) (q (q (w 0xa6c0a988ba810f 0xbb411e8209120a 0x8c455408f86be 0x14dc31e8848812b) (w 0x33e1b58ba50e06 0x236c1b6805b010d 0x21e04a88c10022 0x195c1718c2110a5)) (q (w 0x2563818b590296 0x120a069c5f507e9 0x1f5c46f87990796 0xf3c4fc84ad1422) (w 0x59404a8269053a 0xdb402d8c250e1a 0x45646480111182 0x1a9436682a50b59)))) (q (q (q (w 0x1e6c1a7414b8d46 0xc7c4d487d10a9a 0x45434e869f0b5e 0x8940c381390296) (w 0xdb4290805b184a 0x4446880f51182 0x1c3414e8244822b 0x34c08a82a682ef)) (q (w 0x8644728c2511b6 0x21c45588e50046 0x21e1af838e8047 0x2a9a069c07511e5) (w 0x20144af41158972 0x21c0884181801a 0x22ac0118087837a 0x4446d88d10a42))) (q (q (w 0x114c2a684ee8327 0x17d409c814b02ea 0x22e407a8175844a 0x136435888dd0d6a) (w 0x9ec14a81430dae 0xd341cc88f50502 0x1e6c49a87e50696 0xdb418f87d11252)) (q (w 0x74c0e181931182 0x234429088ab0046 0x4446d805b11ca 0x234429080868327) (w 0x136c0ba40878022 0xa0413d8143090a 0x237c1a5834d0796 0x1f5c508879b0f32))))))))) (q (q (q (q (q (q (q (q (w 0x27e425683cf0fa2 0x4e40a5817708f6 0x74c0e185f5044a 0x2684464839500b6) (w 0x230438681bd184a 0xfd400888d111ca 0x2344290816501ea 0x44447280870022)) (q (w 0x8c45588db0326 0x5627880148047 0xdac0f7861f0736 0x24c0a9899111ba) (w 0xbb411e8905044a 0x22ac0b286cf06be 0x24644c8408781ea 0x256c3578597001a))) (q (q (w 0x17d409c88430296 0x1d8a049c22501ea 0x232439c804700ca 0x2944401897701fa) (w 0x13d41bf831f17da 0xb645ca84f10a06 0x234404988e10c36 0x153c3f389350fd6)) (q (w 0x9ec13e82810022 0x1f6c1a681430696 0x24a44fc88d70d7e 0x1c6c0eb839b0fca) (w 0x21c46083f506da 0x22ac0eb855f0236 0x44438d801111a2 0x1f8a011c02311ca)))) (q (q (q (w 0x23740a18a5d0a9a 0x1f443cd86b9069a 0x22e446b836d13f2 0x244453080ab1182) (w 0x2f9c3618723167e 0x4446881650daa 0x168c4ad8a9480cb 0x174446e884314ba)) (q (w 0x12ec4648ac50986 0x235c2a7808b08ee 0x23c4608c3513fa 0x1f9c3f587bd0ee2) (w 0x23843088bf905b2 0xd9438687210dd6 0x2f9c3618a6101ea 0x4446881650daa))) (q (q (w 0x21e03288db03ae 0xbcc4028b8315a5 0xd8c3758a5d1756 0x22e1b5836d1182) (w 0x2ff2047c6c31809 0x15940f089b909ae 0x11ec5f688c9096a 0x1c740eb801111a2)) (q (w 0x604460409385b2 0x237c1a5859300aa 0x24c0f9823903f2 0x8bc3ed88d70d7e) (w 0x1f9407e81050202 0x1c745fc80d30652 0x2374045808f11c2 0x21c45c83410d72))))) (q (q (q (q (w 0x2f9c36186ef0236 0x4446881650daa 0x22ac03288db03ae 0x134455940238046) (w 0x18bc60186ae80ab 0x19617780890b2e 0xb1c1388ac10491 0x1f940938397006e)) (q (w 0x235c25685350efa 0x23442da83d1022a 0x21e464801100b6 0x22e5088c09079d) (w 0x254032836b010d 0x237c11285f50272 0x4446881870116 0x24e1178b28810f))) (q (q (w 0x20c2c6809704e2 0x2564c3865d0cfa 0x25448685850d35 0x27e204ac54d02ba) (w 0x23041b6834d1792 0x15342778143012a 0x235c4d484ad0796 0x1a7c35f8b850b5e)) (q (w 0x22c46f80870d3a 0x17d409c8b8b00b6 0x23440c388c9044a 0x1a8c48d40878022) (w 0x236c5dd80868117 0x17d409c808b0dde 0x44468822511c2 0x12d40b488c8810f)))) (q (q (q (w 0xf2c5c340958942 0xfec46b88c9020a 0x2e9446f869d0d7e 0x10a400888d11452) (w 0xf0c3fd89a881a7 0xaf433d835d0b66 0x4e404580650e16 0x2cb4046406585da)) (q (w 0x32c01b8271045e 0x237c0828ae1024e 0x19435f86bd11ae 0x21c42b6853701a6) (w 0xdb416388c1012a 0xe84564836b06ea 0x247c3a78835117a 0x1b5c437887910ee))) (q (q (w 0x17d4043871b0a0e 0x72400888d111c2 0x13140b44065844a 0x1ccc30c82a08117) (w 0x104060816f0ec2 0x24a450381230926 0x1e043f387bd0fca 0x34e0e483a10fd2)) (q (w 0x12b446b86bf00b1 0xbb404588c901a6 0xdd41bb836d1182 0x141c46d805b063e) (w 0x24a449a86d709e2 0xb641d087e50fce 0x4446880650e32 0x8e439c40598392)))))) (q (q (q (q (q (w 0x3ec09183210196 0x24a43c087fb1322 0xc4c3f287e906d2 0x38c04a88030ab6) (w 0x3435584d50146 0x16b446f83c31352 0x27bc38d85b30112 0x238404385f50272)) (q (w 0x184430d86150c46 0x724472822500b2 0x44400888d1113a 0x99c63b40598046) (w 0x239402c83f480cb 0x2fe449b8b9480b3 0x108431c40878c36 0x221c0658b1c8117))) (q (q (w 0x9f4149871f02e2 0x1e6c3f283490736 0xc7c3e889290f72 0x2560e48bcb06da) (w 0x2b8c2c384c51191 0x1a6c06688df0cfa 0xd841a988b90c06 0x13bc0a180951182)) (q (w 0x2d3c46b84530a9a 0x16c488851f050e 0x1b5437788db0266 0x72400888d10d86) (w 0x2ca04ac8e10e42 0x155c1b08915130e 0x195c54e86e70e06 0x14a428b891d169e)))) (q (q (q (w 0x1c8436186bf02b6 0x24742ac8a9c8167 0x2d3c3a2873d032e 0x32c06080730e72) (w 0x14d43be8ae1017e 0x4446886c3019e 0x8e411d855f0e42 0x4141e5876d165a)) (q (w 0xe9458740cf91ae 0x20c4214856b07b2 0xb1c29a86950fee 0xd844608bcb06da) (w 0x2d3c2ff86570dce 0x1542788517123a 0x8ec3b680cf0d3e 0x13440828b2d0796))) (q (q (w 0x232425a80b311ae 0x17bc2fc88dd11be 0x1b0c08d85d10bea 0x22740e4801111a2) (w 0x261a059c55f0e42 0x195c54e86910aae 0x56c28b891d169e 0x33e39086c30d7e)) (q (w 0x89404781391239 0x1b940bd805481a7 0x267c32b809e80ab 0x14a428b891d169e) (w 0x15639086c300aa 0x23429f81450ed5 0x1e1457081270196 0xdb4165831f0fae))))) (q (q (q (q (w 0x12ac08281c91796 0x27e5d48c0a811b 0x235c02a83d50119 0xd8406780d31182) (w 0x2542af811b0166 0x2384390809f113a 0x156361801111a2 0x2c32046c5f51149)) (q (w 0x237410488c90c5a 0x237c35c82fb15c6 0xdac3bf86031212 0x414255804f15c2) (w 0x33404680cf11ae 0x238404a80551172 0x22740e4801111a2 0x1565e588d6809f))) (q (q (w 0x1c8c36188c10156 0x23600888d10a3e 0x17ac4648ae311bd 0x9ba04ac8a50bee) (w 0xb0415b800d043e 0x1a7435e8665134e 0xd4c0af8b590d36 0x2974315854d108e)) (q (w 0x1b0c28f86e91222 0x235c04a88a50e46 0x22e41a08183019a 0x147c374808d06c2) (w 0x1b0c08d872300b6 0x19ac0e4801111a2 0x246424f405b85b2 0x2c140d9853706d6)))) (q (q (q (w 0x23241e884b5086a 0x1c7436185f70bd6 0x4446884510ba2 0x6ec0bc408d8d7e) (w 0x16fc08f80958636 0x14dc1e484f70ada 0x404166896d12f2 0x2ae22885d101f6)) (q (w 0x24f4059c377063d 0x48c2b4817900d2 0xc7a067c1c90242 0x168410780d39596) (w 0x32c06084750746 0x191c05580cf017e 0x23242f884bb11be 0x130c334867711e2))) (q (q (w 0x1afc04688dd0c2e 0x72400888d108a2 0x24c4494871d05b2 0x1f9c03b87b90fca) (w 0x1fac3b887e90f02 0x17445fc87ed106a 0xbb412e8bd8811b 0x27f405f88c106c2)) (q (w 0x72404688d715c2 0x2fe43f4878105b2 0x9fc32182ae811b 0x209439c87c1046e) (w 0x3f42a48375104e 0x48c4ae80170082 0x12d458282d90252 0x66c20240178e3a))))))) (q (q (q (q (q (q (w 0x256c35788210b26 0x2fc50683bf0786 0x23ec27884f7002e 0x46c46484b513ca) (w 0x1fac38e81c90dde 0x1fb441a87e90f02 0x114423d88db17f2 0x2ae35f801111a2)) (q (w 0x3f65f683b904c9 0x234436182250156 0x13dc04a40ab8022 0x174c4bc85bf11e2) (w 0x25b428583c911be 0xb640e480fb0202 0x1ee43f289311252 0x12ec30b84510fce))) (q (q (w 0x1dc438e84c31192 0x444688bf90fd6 0x16f447880ce812b 0x24a416c85d30cee) (w 0x1f9c3dc87e51262 0x130c30b87e90f02 0x2fe43f587710e3a 0x11441e6849a819f)) (q (w 0x33a080c4bb0d7e 0x2b940694095812a 0x11d41d185a1041e 0x25405f80cb0182) (w 0x237c2e985bd11e2 0x130c46484bb0202 0x1afc05588dd0c2e 0x44468811b08a2)))) (q (q (q (w 0x1f9449889290e3a 0x1fac3b887e700ee 0x16c46d808d17f2 0x24f41b5828c811b) (w 0xa8413c806706ae 0x237430b84c3014e 0xbb41898209044a 0x2fc06588c106c2)) (q (w 0x2b844fe88fd140e 0x23446b81050956 0x1c7416c81c90d86 0x1ef43f288191252) (w 0x1dc43f487810fce 0x16c46d8bf90fd6 0x23ec27b801680cf 0x1c740e484b513ca))) (q (q (w 0x2b843f688350fd6 0x5e5fc87e90f02 0x235c00b80fd1191 0x86c570820911ba) (w 0x19c45c80cd1246 0x1c745fc87e90f02 0x13c16c805b11b6 0x1bbc00888d1113a)) (q (w 0x5e45580590046 0xc7a011c9a9047d 0x1b34277404f8342 0xe6168803880b3) (w 0x4f202dc36d137d 0xa424740679732 0x25616a814e811b 0x43c11680db026d))))) (q (q (q (q (w 0x1ba2053c0070016 0x100c31b40ab8d92 0x1af45fa40cb87fe 0xd4415d828e819f) (w 0x36e0e883a081a7 0x5b207ec63f0b75 0x1b0422886af05de 0x4563fa880e8203)) (q (w 0x19a08fc61b0dad 0x17740ed41338052 0x53e2f989bc8297 0x183a0adc63d0ce1) (w 0x84412c415d8576 0x5c600b88e682df 0x188415084110b41 0x4ac0568ab682eb))) (q (q (w 0x241108a8a8257 0x11d4003813282ef 0x225404f413396c6 0x73c2d8409f83e2) (w 0x47a0bdc3c30452 0x244a0c0c5070e2e 0x274a0c1c20b0426 0x5141a641878b26)) (q (w 0x64e16a89ce828b 0x22320cbc61b1481 0x17cc45b419985e2 0x676390873c8337) (w 0x68625a804b0665 0x3c61dc84c901e1 0x6b622884bd08e5 0x36a0d9c0511199)))) (q (q (q (w 0x132463e41bb85ba 0x1c7458189e48387 0x11a42378140839f 0x75649b811e83a7) (w 0x28ea057c6bf015d 0x189c34741db8096 0x7ae2da85fa83c3 0xf420f7c5e711bd)) (q (w 0x16d41e941f18b6a 0x7ee2c988de83ef 0x237a106c59911bd 0x171446f420f8cb6) (w 0x8b62e588de8437 0x237a11bc5c711bd 0x173c46f423b8b92 0x8fe2da8248847b))) (q (q (w 0x91a122c5b50cc9 0x16d449d42478b6a 0x9762f488de8493 0x237a132c5f111bd) (w 0x1af446f42698d82 0x9be2cd88de84d7 0x237a138c65511bd 0x198c46f427d8cbe)) (q (w 0xa0e1e688de84ff 0x237a120c24111bd 0x90c46f42878b86 0xa3628588de8487) (w 0x237a148c9c911bd 0x263c46f4293935e 0xa7642888de852b 0x237a14fca9911bd)))))) (q (q (q (q (q (w 0x284446f42a594d2 0xade5a088de855f 0x237a160cb3d11bd 0x2b6446f42c78f7e) (w 0x7f60fe88de8597 0x237a166c90311bd 0x116446f403d807a 0x59e2da816685af)) (q (w 0x237a16dc99b11bd 0x81c46f407b80f6 0x2362da808c840f 0x237a067c0cf11bd) (w 0x40446f4185830a 0x61e0c388de8203 0x1aba055c3610155 0x6b2134c45104d2))) (q (q (w 0xbc07c42df81de 0x26fc4bf8ba085fb 0xb540b74301846a 0x834138860e82df) (w 0x12ec14643078d8a 0xc261078700851b 0xb5a036c0eb00d9 0x1192187c18501c6)) (q (w 0x49a18bc45512a2 0x1ed419243238efa 0xcb619782a88653 0x1c0a199c1fb0d5d) (w 0x11da19fc26b041e 0xd161dc8aa908ca 0xd2e0f781fb019d 0x3422880dd08e9)))) (q (q (q (w 0x70c10f822703ee 0x2fea06ec3b9031a 0x132416b418d8566 0xebc08a843c8387) (w 0x17cc1fd41158812 0xee4264841285af 0x67e108819e869b 0x22da152c6330549)) (q (w 0x1c84118434f8c56 0xdce26288da86bf 0x236a1bcc72311b5 0x147c46d437b8e4e) (w 0xe0626388da86ff 0x236a1c2c57d11b5 0x149c46d43878aea 0x7960f288da8717))) (q (q (w 0x236a0f1c1e311b5 0x1c9446d438f8a42 0xe4e29188da8723 0x236a1cac51d11b5) (w 0x154446d439b8886 0xe962a688da873f 0x236a1d3c55311b5 0x15e446d43a98aee)) (q (w 0xeb622288da8757 0x236a1d8c44711b5 0x160c46d43b58896 0xef62bd88da876f) (w 0x236a1e6c4c111b5 0x15fc46d43d18972 0xf5e28888da87a7 0x236a1efc58111b5))))) (q (q (q (q (w 0x77c46d43e58a26 0x7760ee88da83bf 0x236a0f3c1e711b5 0x161c46d43e78b22) (w 0xfae2c588da87d3 0x236a1f6c58d11b5 0x163c46d43f38b12 0xff62af855887f3)) (q (w 0x1cb2203c55f0899 0x157c26844098abe 0x10362af85308817 0x7b2207c55f0a65) (w 0x146462841ed8abe 0xa8e22082a28823 0x372209c71d0985 0xffc01140dd8992))) (q (q (w 0x6ee19a81ba8047 0xc020edc5dd03b5 0x1c740864301865e 0x3662ef80d8821b) (w 0x6820acc33b02b1 0xdfc37441a18672 0x2acc34f870087ff 0xfa41d6862d0cfa)) (q (w 0xe7c54e441786fe 0x2741f4441d8d7e 0x7ec45b409d87d6 0xdcc187442384ba) (w 0xe6c1ca83e8884b 0x10ae112812c884f 0x10b627584ed0d5d 0x2f72217c4e509cd)))) (q (q (q (w 0xce416a82110632 0xce600089de8633 0xf9a148c22f0521 0x1c7451144318736) (w 0x6b44a080668867 0x1ee03d8100886f 0x4061d787f51005 0x10e61dc834f1921)) (q (w 0x782184c26b0611 0x33418c41e184e2 0x114c1eb88f68633 0x10fe09c8866887b) (w 0x101a0a4c1ff0291 0xb24169407f80fe 0x76c0a5825b0426 0x27120edc2350096))) (q (q (w 0x7ec112812f1312 0x96e19c8a8283ff 0xdb419789f30551 0xb4e1b88ac68593) (w 0x110e2098ac30739 0x1012222c3930dc9 0xc22223c3e50726 0xd843734449874a)) (q (w 0x1136316844b8672 0x10562d584150d1d 0xcbc1b68c6700b5 0x116e28d8a6088b3) (w 0x19da0f2c1e50105 0x1dc441f85a1022a 0x11761bf86e4822b 0xbea215c33d0855)))))))) (q (q (q (q (q (w 0x8fa00fc021003e 0x1440d9827305c2 0x86112833d0012 0x282a09cc2250271) (w 0xdcc1e341b386da 0x2c071816d08ee 0x17dc1fd40e3800e 0x118625e890082db)) (q (w 0x288a232c2f11831 0x9ec4bb44698e2e 0x13240a0446b8502 0x132447b446f80ba) (w 0xe041bf894088f7 0xfac1d684ce88fb 0xeec006448587da 0x113c1f4448988aa))) (q (q (w 0xf9a1f4c38108f6 0xec41fc448d8762 0x77c04143b183ce 0x17dc1a243f983ce) (w 0x123e07288d0868b 0xd2248c5070dad 0x8f201ac3c3044e 0xf941f64227879e)) (q (w 0xcc5b64493874a 0x1ee1e8807a892f 0x27a0d7c1af09dd 0x12ec0fb449b86be) (w 0x17dc13b449d87ee 0x127e5ea81ce84ef 0x3292253c5171325 0x1c740dd44b183a2)))) (q (q (q (w 0x11540a483568377 0x526239885f08f2 0x5b2130c39104c1 0x122423c44b38b2e) (w 0x12de2dc883c8913 0x1c2a199c3390665 0xd7c12d44b9841e 0xfcc37d83e6897f)) (q (w 0xa76101829c87cf 0xbce2cb82f30d5d 0xc4a1f9c3791825 0x130623b881d0eea) (w 0x9de19e805d04ed 0x11be077833d08dd 0x16f2261c0ef08f1 0xdcc21e44c59262))) (q (q (w 0x10761c8841c887b 0x131e22883d108e5 0x133e1dd80f708e9 0x1e1a238c39508e1) (w 0x114420544d18a0e 0x225a269c47708f2 0x1b145bf44d7896a 0x12ce10f84b289b3)) (q (w 0x79226dcc2d080d 0x7643b041dd83ba 0xf444a241d9838a 0x13861b083fe83cb) (w 0x139639c810b0e89 0x8da273c3770e89 0xae615e828f0572 0x13a640481f30e81))))) (q (q (q (q (w 0xcb215ac2b50e05 0x1f92196cb95126e 0xb32167c2cf098a 0x216c36b42cd8672) (w 0x8fa262c61b032e 0x1d445e44eb90b2 0x12e44c8836b01f6 0x146426e84e3113a)) (q (w 0x3404c88e507ae 0x30744068aa5123a 0x1cfc468848f133a 0x1a8c13582c104a6) (w 0x33c13786ab0d52 0x1784470820f0476 0x178c464822f0ba2 0x281a03ac23511ba))) (q (q (w 0x1c345dd84ab03ae 0xc8a25cc8970dde 0x41425581d70a6a 0x26423884048647) (w 0x234419183a506e6 0x1c0c380836b0022 0x1d444b81050972 0x1aa411d828311ae)) (q (w 0x33c10782c10d46 0x17842f188e11192 0x94c2e8822f11ba 0x8d4135825504a2) (w 0x307440e8b6480eb 0x4940e580bf113a 0x2a7c0624125824e 0x8ee4a88314824f)))) (q (q (q (w 0xcb436b831b1035 0x2302160c4a309fe 0x6f444e80630322 0xe8406d82a106da) (w 0x64648f87c30732 0xa6c21682811745 0x1f9c00787bd12b6 0x10ec52883991662)) (q (w 0x120c339831b0212 0x106c0c8881f10ca 0x94412782530466 0x270431e822d0792) (w 0x135437e871d0b3e 0x1bdc09386df0c22 0x8dc13e82a5080a 0x10242e8826b03f6))) (q (w 0xd2c47085e51192 0x3e117823500ea 0x167c4e0830f1902 0xd2c47085e51192) (w 0x49e11a822f00ea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127),(1,125905424130194),(2,25389360826428660365017092),(7,636378255891880179883988820007),(8,696345),(9,8892375604549394178212),(10,1445776985011757164),(11,140191490965529),(13,742845025585981364978221023248),(15,1387146622139801605),(16,596757225082514971204040826983),(17,72846414752968926645887181),(18,574473397201542202150809305240),(21,77380144848939819975647377),(24,990910679573217413),(26,69218862247102630803341445),(28,16107503665),(29,1896077572442497060),(30,1031432078150107238),(33,2693409303788806881289),(36,1139531116745236501),(39,1396168115448381471),(42,963802759071768601),(44,9408839397670125191322),(45,1396172513293565993),(48,16845856894),(50,55617266220857677604528260),(51,65289890294399977131229320),(54,8449455562006669238405),(55,1441220606745190425),(56,11806492730052581761049),(57,1139531116745236628),(58,1148543256351809575),(59,3416421),(60,6936818042711980343359),(61,75565981261697785642401888),(63,941364485729673313),(67,4612194978517769191449),(68,1062977070777671843),(69,1135039063399416029),(70,574463724614195485673014730855),(71,1148557009375502556),(72,103916399665180),(73,6161608885219652730902),(74,10920981453923043057702),(76,1053962173867958469),(78,9445732885817342435424),(79,1153060609002741948),(83,564556274589981885982011711624),(85,1153060607593242805),(87,77078245363381793638105240),(89,170428060655638),(90,11843296141262671347748),(92,6936791021115155873940),(93,117661972979867),(98,8707908163812030062738),(100,1139548159443697773),(101,131957302001883),(103,9408924972660584398950),(105,105016045428898),(107,14020102025498623320093),(108,794796195016860868975484338217),(109,11806492721256488894493),(110,8449568162991865798759),(111,1736829),(113,564567156693471053442960220256),(114,117108861247637),(116,1139539913710534820),(120,8560320691627378376857),(126,13208377722364784074822),(128,32039855012065095822385156),(131,564565947767651419570452988041),(134,34155733455309678500511773),(136,2064564),(138,38822564643120391260494410189753660106311127400452),(140,534854780406303417868022333576),(143,1711438235534499932),(146,25578921610136517340596660552267060519020813008904),(147,636378257183494543013988081703),(149,10805764245),(150,828761848245592211),(151,128108473950310),(152,92369782481033),(153,4624924244414942749162676090511508),(156,8892389116999154180265),(157,69218973125745250625986708),(162,1414164371814473757),(164,4462664967282649281553711116886164),(165,732891635790277062173288349721),(166,3547421),(167,9445872508951535886524),(172,3726571099749739659289),(173,111229993457179255739383856),(174,75566645439072129009574063),(179,5071186779644190978422846241661031),(180,8449581680389965389993),(181,8449599696438547464345),(182,8449626716386238996644),(183,89464680084048368416137254),(184,69272990973977),(186,107605466460576114031329316),(187,596758434008537276407709343907),(189,71335072925416768129892485),(192,1711436585461620765),(193,3911115109377081909266),(194,8449568162992671047782),(195,1062975417483559014),(198,97318054715557),(200,8782909822234463172814165552529444),(201,89464680084048367610699781),(203,111225898334040836526440489),(204,959366236768223379),(205,8892393618949313044681),(206,1148557009375559900),(207,38689463402666184119943176),(208,240182432473111279504160170009),(210,9335183030712350187668),(214,990910129816936596),(215,75566055071195379098968215),(217,4722758328476577824793),(221,11806425167261876953117),(223,85837127659277656353087508),(225,69218862391235961693569126),(231,279803768724218863350387703840),(233,66801010733993954571919496),(234,1445725857519640668),(236,215510788980769),(237,732891939128613175844866826263),(238,95668317429856),(239,88521357598816),(240,77380144844453266335596646),(241,88521223381088),(242,9076798001594171441248),(243,88520954880096),(245,1080992017096704103),(246,725166411895406689),(247,132506789388390),(248,13423403111),(250,8892326057257448579174),(251,14362927207),(253,15369789542),(254,74357498213472274188902502),(255,567040617850360804827601248358),(257,11476992167),(259,77380587633865029775368294),(262,15772442726),(263,140203907735654),(267,732891939054749633958316810245),(268,1474685),(269,9076870068534930620518),(275,74357719574409956944035942),(278,9076843043636752203878),(280,254),(283,9076870068534930358374),(285,8449455563656137965714),(286,9076870065234516426854),(287,95668720124007),(288,92919941062758),(289,96218610196582),(290,1080995317913337959),(291,95668787273831),(292,11476983911),(294,38689463605329816619057160),(299,92366024007753),(301,1153060609002873052),(302,128108474212454),(304,9408965510004295057504),(306,128106594902118),(308,9224389968582357172326),(309,17114783846),(311,15235047526),(312,132507192090726),(315,69218419579303452411723929),(318,140203773485158),(319,140203772993638),(321,118210990497894),(323,128106460668006),(326,7933059333877948137574),(328,275400256026203983694991934126231735379636222995857447),(329,1031441426146426982),(330,1062975417483550822),(334,9408902456307822682214),(335,1062975419631042662),(337,9445818464106740031689),(338,1139536613565079654),(339,2064612),(340,11806479219254102523945),(343,1148550411500175462),(346,77380661420849021798719663),(347,1139543212245418086),(348,74357498213465677320437862),(350,16040419490),(352,21270183513566203879949653686991790119),(354,2064485),(355,1062977070777794662),(356,563012082740977705),(357,9076829517442761146470),(358,77380587593330982720700518),(359,4722875446809055395887),(361,11806492721256690286623),(363,8892362092101781495972),(365,9076883580983482826854),(367,990910129817165977),(371,16107577512),(373,138554573168868),(377,9224480048271284723875),(382,6641571046246063448210),(384,508963386902781988),(387,9335137998565373460582),(388,9445881521099398430822),(391,8449581680389965389926),(395,8560320693827207323829),(396,4169292952570966548505),(402,1333127619021185060),(404,1950120767970943012),(409,9335160512713541959782),(412,2072827),(415,9445881521099398168678),(418,69219120699707185345888404),(419,12819243169),(421,1148550411499913318),(422,8449631219985866236036),(423,76473229105300961589108937),(431,17249050865),(441,119311307448416),(444,141304359002208),(445,141304224686176),(447,139103053717600),(448,119311307055200),(449,4722758330125845397529),(450,141302077005920),(451,122610379333728),(453,139103053258848),(455,121510330343520),(456,141304358903904),(457,139103053652064),(458,121510330736736),(461,132505178579040),(463,140202699579488),(466,140202699612256),(467,140202699120736),(468,122610379268192),(469,122610378874976),(470,132505178546272),(472,77379443782593024921575520),(473,11953940565911115702281),(474,132505178087520),(475,119311038685280),(478,121510599204960),(486,119311441272928),(488,119311441764448),(489,121510598811744),(491,121510733455456),(494,99139628415845147576139784),(495,141302076547168),(498,139103053766752),(499,77077839535010522290454624),(500,348489025212136045175137285796001895022688),(501,9445732885817342558304),(502,9445732885816805687392),(505,9408979014205973307488),(506,1867901),(508,95668317397088),(509,8560320698775009566884),(510,1004422578033639521),(511,9445872513898264363104),(515,941364485729419361),(516,141304157569121),(517,977398780306587745),(518,8154442781860312612961),(519,9298154428527721807969),(520,999919528095211677),(521,1657386792058101833),(522,633898146676459638312652259533),(523,42540468506039465743406384600403583072),(525,38689205292383033906102303),(526,1148550411902967904),(527,125357748953229),(529,1062975420436652134),(530,8449568162992670687328),(531,77380144785897674012991584),(533,1031423831812808851),(535,1108009768114151602),(536,77380144776890474221011040),(537,111225344855152483302449200),(539,66498890031612333103677576),(540,626467786025566783977530400916),(542,1031444725486919776),(543,72846340952480183121256612),(545,316946805938140655837881172000),(546,9445872513899808006240),(547,139103926198368),(548,77380661420846271743967328),(549,1153060608666984629),(550,9445872508951535771829),(556,70375656874025),(557,9445872513898666959005),(558,9445872513899808071776),(560,8449577176790941769861),(562,9224480046622352777363),(564,911161652015353446086694477872),(565,3320756239277878394896),(567,7859218298442515480729),(573,8449599694789079015577),(574,1139527813981954144),(576,12617996333166656479257),(578,5192893612737263701714228334493792),(580,66498890031627179731992724),(582,77379369995616730553131104),(583,89070710726740),(584,14020102025498287939613),(585,77380661434344975260450912),(587,7268845924141365510277),(589,139104395894972),(590,574468561203061794159583101031),(591,8295785331662257422257776163684398),(595,1139531116745236676),(600,106389641527147772827475997),(601,1031441426146468003),(603,911158024868910164084902928423),(607,139104396026076),(608,39383004309275765649627078342993133716),(609,8117540287062857916569),(610,38690238422650499650682921),(611,990910129816895584),(613,1787951594671849476),(614,103366241099929),(615,7969952822025367494789),(616,871548477895258297637697462297),(617,66498779292607692693209185),(619,83569393999945),(620,1153060608600219836),(621,5192893617573557357046250717380705),(624,77380587633854581596135520),(626,26295833830207998751014916),(627,217707530534928),(628,6014115999072938770436),(629,574459795310156353696095600743),(638,9335083928428387672217),(675,10201014313),(679,14160674900),(690,34155733486843122967625760),(706,140200551866512),(736,33249297426078882578497577),(742,103365434834968),(747,89464311135656095007449124),(786,1441184320110067744),(794,1058448727910678691),(843,77380144857950867521085542),(845,1153061708313116862),(919,25390246441303525124358148),(920,33853834064321745101848592),(921,216056316706820),(922,3219755),(924,218255339962372),(926,1153061709319864540),(927,1867861),(932,213858098855952),(933,38687692501721560006262804),(934,3481897),(936,1153060609606656197),(942,3219725),(944,215507366297616),(952,3481969),(953,3514697),(955,132506788896870),(960,3449113),(964,11068532855527891509265),(968,21072666650),(971,117111478853685),(973,3416379),(974,132507057823962),(975,3449161),(983,3449129),(986,3547433),(987,3186987),(988,3416349),(990,3416365),(993,3547437),(999,1736884),(1004,1148548761561784510),(1005,3383611),(1009,1139532766214004890),(1016,1148557009375428796),(1018,3252549),(1022,990909029164671124),(1024,8449410519962276364451),(1025,217710416576588),(1026,12550824068),(1027,117108257234972),(1029,815249400431583365),(1030,959382182840967301),(1032,1441214009675546641),(1033,3416405),(1036,3383639),(1038,1067470223769706644),(1040,9224480051571094864050),(1045,8191327264458147430550),(1050,3514721),(1054,13577312605487772540969),(1058,1441222253663920169),(1061,846777897163366547),(1070,3023145),(1071,1130524467246309524),(1072,10478313637148706947092),(1073,279807093712985200344504336413),(1076,1396149973103796265),(1085,1441222253059842080),(1092,732894658104826098746225098777),(1097,66498890031626628634001540),(1106,1867829),(1107,990912329042010260),(1110,1031427681110368419),(1122,1867956),(1129,8560118009301034123397),(1141,1474617),(1143,119310501748832),(1145,1441222257086545976),(1147,8449599696438547857609),(1148,871548476862213607912668135453),(1149,871548477452536439868466921501),(1151,139103926198429),(1152,8449581680390569140357),(1154,99517145063570),(1156,3416373),(1159,3449141),(1161,3911115109376611991556),(1162,12819316881),(1166,139103926198485),(1167,3547457),(1171,316944084194618862312706277384),(1172,3383607),(1173,2629943),(1175,56629009915936),(1176,3383655),(1177,9224480046622621261971),(1178,3416445),(1184,990910679572750483),(1187,576489892113285140),(1188,103357582999576),(1190,9076798002144061595798),(1192,125906229436562),(1193,11806492730051575128089),(1195,1891582215998275616),(1196,99517815996548),(1197,12148170884),(1208,9445872513899808121045),(1211,3911115109377417396240),(1212,61147084234342491280401618561539637278),(1217,56628808589344),(1218,1085496718383685828),(1219,132503030800542),(1220,8449514108801221181593),(1222,101716973527080),(1230,119310501748820),(1234,101716168220724),(1235,8560320698775009304709),(1236,1053968221517553861),(1240,1139531116543770772),(1241,8449599696438547857613),(1242,122607426191521),(1247,1396172513494892585),(1248,747653619948109896),(1249,99136086609449551411879961),(1254,8560320698774203957381),(1260,12544673229832528240660),(1263,16980598910),(1264,17281748935912820717339926705188552712),(1266,106389641527147773028802592),(1269,3837386670532020477960),(1273,1445712109395968041),(1283,316939248491340398847466848264),(1287,9445872512250876231885),(1289,70125113957525223174881433),(1290,12618009845614873600070),(1294,9335106469518751998149),(1306,9224480046622017118371),(1308,9076770979996205891679),(1313,9445872506202085826686),(1315,436896996570562585),(1316,1396148323836354601),(1317,1441222253663944745),(1326,139104127590618),(1328,9445872513898734067869),(1331,1139539913710731452),(1334,11806492700365767958569),(1337,6936791015617329299604),(1340,2292187135104995111894308496736260),(1341,89464347826477860678582277),(1344,89464347826474012052168712),(1345,9445872513900143747292),(1350,125909316288644),(1352,10920940896786848227363),(1353,693273021061321329719944314897),(1354,1148542164492017842),(1359,9224480046622621212819),(1361,131402915176610),(1366,72846488526425624830746772),(1367,693273020434064477219677478917),(1372,39189255943439759636216547539563014862769781735449),(1377,3023169),(1382,7859258841836089974932),(1384,5132068668962636007108238560764052),(1386,990910679572963476),(1391,4722830387719346397216),(1397,111225898279995991730724912),(1406,8117540287063797440665),(1411,8375812720143709257879),(1416,122609909031058),(1417,11806492721256488837137),(1419,125909316518055),(1425,105014636109986),(1427,188570002571286),(1429,31133086873886977643823126),(1430,3800421132487681687577),(1432,1512808670923533189124),(1441,7969822189595405746312),(1443,9224371956933029175443),(1444,8338788606713825362083),(1447,139104396091610),(1454,10330613570576129925140),(1459,128657693253789),(1460,7859263336088862007444),(1461,34155991781797499350007833),(1463,954875284611965077),(1467,564567156693471053444235296900),(1470,8744815141316914987162),(1473,117108861280405),(1478,534854781291796676850608128145),(1479,463918595274252313),(1481,812122821726079750340384202820),(1483,8449581680390569533588),(1488,89464680079544767983435812),(1495,8449455562006669320340),(1496,77380661380310577234706608),(1497,9445818464106941358256),(1498,8449599694786998206597),(1501,141295700803680),(1509,391845606395715609),(1512,1396146673360740371),(1513,9076798001594171441305),(1516,1139513522411446420),(1518,1387139475112796180),(1519,9335137994716478873769),(1520,117112149655684),(1521,1031441426817654949),(1523,121504357056540),(1524,8449599696438547783828),(1526,1031445275377049801),(1528,8707894648615906992292),(1532,1441214009675546649),(1533,95668787273893),(1541,9445872513899673854140),(1544,9224480048271284650147),(1550,8117526774615044055188),(1551,9408947492308190380210),(1554,16107184253),(1557,619044377030187124733630783666),(1559,9445818464107210014865),(1561,1139528917520162844),(1564,139103926198300),(1571,117110136389781),(1572,8560226109437932511365),(1580,99516675203221),(1584,109958210052137),(1585,217706389577757),(1586,8449455562006669197458),(1590,1474645),(1596,9224444023324234522794),(1600,116554742833239),(1602,1867988),(1603,2064469),(1606,1376313),(1608,9335106460721517985940),(1612,2064596),(1615,8191327264457341788313),(1621,2064437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2488221 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74446880490e95 0x114c47b40498d76 0x12444e88ff0f9e 0x93c12981271172) (w 0xa94202871d04a2 0x23842f288c90812 0x7ec11b827d0696 0x1744135822f00ea)) (q (w 0x3c6364049846a 0x2302007c0490942 0x26742088897148e 0x2704128800f11a2) (w 0xa9420286fb0b3e 0x2324024823704fa 0x9ac0fd88e10bca 0x8d41a584090ba2))) (q (q (w 0x492093c075045e 0x26742298897020a 0x1fa4007878111a2 0xb1c093889d01b6) (w 0x101402484a107c2 0x9441298409054a 0x8dc13e822d04aa 0x27042e8826b03f6)) (q (w 0x1c742f288c90b3e 0x8d403a834b11c2 0x2c407c400f845e 0x26c423d82ff005e) (w 0x114c1dc891d1816 0x12424888e48093 0x7441d087e7126a 0x2e0c60e4049913a)))) (q (q (q (w 0x1abc10080490a32 0x281a024c6cd08a6 0x3e60eb81050956 0x225c264830f0431) (w 0x12452e88e501f2 0x108c30881fb04d6 0x256a024c1fb07f6 0x1abc35d88b90452)) (q (w 0x64231412589be 0x1f9c3de82a1003a 0x42421d83a11662 0x120c33985630ace) (w 0x205c40f886508fe 0x49437286110322 0x93c3618207080a 0x320420d88d10c7a))) (q (q (w 0x9f4464800f0092 0x94c1288255046e 0xf242cf85e51382 0x9ac2e881fb045a) (w 0x1d41a588e10e3a 0xb0200cc22f046a 0x12446883c90c36 0x95411688c90e3a)) (q (w 0x17944e0825304a2 0x3c2cf834b11c2 0x8bc0fd823704fa 0x8d42e8807504d6) (w 0x31b422d889c803b 0x10ec2318b3101aa 0x120c33985630212 0x205c40f886508fe))))) (q (q (q (q (w 0x16bc30883a30322 0x81c00c8405053e 0x106c00e88e50d86 0x3c02488d11902) (w 0x94412782530e3a 0x18f411683c904aa 0x9ac0fd823704fa 0x17944e088c90ba2)) (q (w 0x167c11a834b11c2 0xfaa007c22f00ea 0x4444b83f911de 0x10f41d283e511a2) (w 0x1b0c1bc8207080a 0x1794464800f190e 0x9f413f834b11c2 0x8bc03a81fb046e))) (q (q (w 0x662e8823504d6 0xfdc5f4813107cd 0xee420284190842 0x23441b9843d0846) (w 0x1794464800f0032 0xd2c11b827d11c2 0x92c135807503f6 0x3e2e88235045e)) (q (w 0x12ec14681f5160d 0x8c200cc26f0d52 0x2874166400f801e 0xbda00ec2b704b6) (w 0xecc1ec40498162 0x14a40ce407587b6 0xdcc1bf8b7681ab 0x8a412e89cc824b)))) (q (q (q (w 0x4c63178414824f 0x2eba0c8c2d515d5 0xb5433741f585de 0xea45d842338c22) (w 0xa3c06982b10d36 0x195c307844d02ee 0x5de2ca837b13be 0x93e354880d0699)) (q (w 0x2b609f80ad0281 0x4fe6318a7b0e71 0x32027c1a3009d 0x12f422889410062) (w 0x89417683108347 0x916161824484a3 0x1892129c0451501 0x12242394255865e))) (q (q (w 0x9d62758274851b 0x1bbc52180d50809 0x2ce08580b281ab 0x42e10881cb0341) (w 0x68607f80c10245 0x1a4a0e5c3a307b9 0x24046407f80fe 0xade1bc845c811b)) (q (w 0x11a2160c2ef1821 0x6fc14242c38bca 0x1edc3a480c109ee 0x18143f9872f0202) (w 0x1e241d782ad03f2 0x168404a81910536 0x185c209821702ea 0x1ee400882150bc2)))))) (q (q (q (q (q (w 0x1ebc3f380770f7a 0x36c3f587710fd2 0x1de16a833b0e3a 0x251a060cac308d1) (w 0x12a45c9410183a2 0xb5430d82c282eb 0x85e1c7889c837f 0x5bc2b7804f0085)) (q (w 0x31c49487af106a 0x1f943f487ed124e 0x227406d81d10202 0x84421a84f10a5a) (w 0x15c0568b8c809f 0x2b60f1889c80af 0xc420f1c44911cd 0x12ec5cb42ad92a2))) (q (q (w 0xb0400642c388a2 0xb3622886bf1202 0x3bc5cb8be301e1 0x3d607a889c81e3) (w 0x50409b848b1621 0xbde00888d08283 0x5dc642430f912e 0x1cf437786bb1172)) (q (w 0x18a415b86e711a2 0x1cfa0bbc6c306f6 0xc6e361837b1506 0x1012191c177088e) (w 0x6ac0f4817d0fc6 0xadc1c083ed0c62 0xc8c46883ff06fe 0xc8e0bb86c306f6)))) (q (q (q (w 0x23441ff83530fc5 0x5dc3188405122a 0xcb619186c306f6 0xdec19680d511a1) (w 0x111c1f640d582ee 0x4444b81e7065b 0xc8c1bd817701aa 0xd84071816081ab)) (q (w 0x235c5c788c881c7 0xd0413a83239156 0x164468837301c6 0x225c20286790022) (w 0x2a0c507873d0fe2 0x7741fc809b012e 0x1a7c184817707a6 0xdec382869b0cba))) (q (q (w 0x1f436180d504c2 0x1661bd8177065a 0x25e1bd81770659 0x69c50784ef0809) (w 0x164041809707a6 0x1c1434d869f0cba 0x5dc361837b01aa 0xffc53080e280b3)) (q (w 0x4944698322812f 0x25c1b3834102fe 0x16140d88083057e 0x19f434586850d36) (w 0xffc15b87e308a6 0xed41db8309090a 0x1b0c1de8a83075a 0xe6c0bb840506f6))))) (q (q (q (q (w 0x1014057889700b2 0x7c41de839b02ee 0xdec1848059075a 0xc6c46840978d86) (w 0xef404b8381015f 0xe1c0ce405980b2 0x1641d28b4f00b2 0xf9420b80ae80b3)) (q (w 0x1b0c1bd8b4f074a 0xf940ce409780b2 0xad434a40af812e 0x5dc20240d58cba) (w 0xfe418740af815e 0xe6c507843101aa 0x25c15b80af0726 0x166361837b00b2))) (q (q (w 0x45a04bc65902b9 0x2be0d4812b098e 0x2eea02cc0590461 0x229a06ac66b0002) (w 0xe544d940e387ae 0x4ae52e845c824b 0x22720aec5191139 0x1ac23541778a36)) (q (w 0x183a035c2a10536 0x1fc5fd419d8406 0x1794470407f831a 0x64134418d9192) (w 0x2c418182fc8033 0x12fa058c2011706 0x8841fd41a98a2e 0x2d9c44e41b18b2e)))) (q (q (q (w 0x98624e83f083bb 0x256c4a888010019 0x6560ca889c84eb 0x11ca15acb490719) (w 0xbf6229838107ae 0xb4438e80d901b5 0xc0e26d868e81b3 0x239a184c0cd17b9)) (q (w 0x1aa4092431b873e 0x17cc4c284050046 0xc8e21e83730772 0x6a196c39111cd) (w 0x7644bb875d0502 0xe840e28b1314da 0x204416989770c26 0xb641cc836f01b6))) (q (q (w 0x7161b6831c8037 0x7660fd824f18c1 0xb32011c4010045 0xabc54f83cf097a) (w 0x1b340ec8c6104d6 0x2674078424f8462 0x1e7414e40f188be 0x8c12780cf080a)) (q (w 0x31840ec82310496 0x3c40c685d101e2 0x307c31c41d98ba2 0x311c4ad881d0872) (w 0x9ac093842317c2 0x6342ed81b103f6 0x93e11885d111c2 0x98433e86870d35))))))) (q (q (q (q (q (q (w 0x45c03e81b500be 0x8a454f819904d6 0xb0c0cd82d712a2 0x11dc27184dd0d9a) (w 0x6c462383b908a6 0x1cc4042805e822f 0x14e42d98c4907e2 0x184430a86230852)) (q (w 0x20d436b85730ada 0x1c6c3f387ed126a 0x239412581d700de 0x11dc25084f1123a) (w 0xee45cb88d703ee 0x95c63082c30646 0x7ec2cb8595188e 0x225c2e8824b0d52))) (q (q (w 0x1e7202fc24f0cd6 0x2542042c19b022e 0x101421f86cb08ca 0xb0459141178046) (w 0x114408b86cd0fb2 0x9ac10782af079e 0x17c0428c61019e 0x8c42e8824b049e)) (q (w 0x1f641028b2280bf 0x1fc20e4085952a 0x214202879d087e 0x83c1578023079e) (w 0x92c63081fb019e 0x17a03fc2310ba2 0x18b4655405f83b2 0x1fc02f88b90336)))) (q (q (q (w 0x22e40d48caa810b 0x9c11540cf80be 0x1014220801304c2 0x2140fd8597019e) (w 0x92c03f83b9130a 0x32aa009c05f0ba2 0x23842ed842314ba 0x17c45c8013031a)) (q (w 0x117c24780b0804f 0x26c4045405f8402 0x1b34357805f08ee 0xa4c013840308a6) (w 0xee40fd826b0846 0x4c470818d0bb6 0xdd443440138462 0x114273831e804f))) (q (q (w 0x9e1978027023a 0x47401384cb0641 0xde44734027865e 0x21625489e480ff) (w 0x512058c3a511cd 0x175c46e40cf86e2 0x84436188e1067e 0xc243e6874d05a2)) (q (w 0x44738cab002e 0x247208bc36b066e 0x238412d85f3130a 0xe5c4648797022e) (w 0x1c3438e890f0fd2 0x334080810b0612 0xb4400888d1113a 0x447380171956))))) (q (q (q (q (w 0x2382066c1d7066e 0x239c38e88a5011e 0x32ac066852d0002 0x67a047c01111a2) (w 0x444688013004e 0x8443a580c301a2 0x21ec3f2892905a2 0x239c19b8017011e)) (q (w 0x9e45281d70002 0x72a047c05911c1 0xfac24984770942 0x1ecc0be817f0ee6) (w 0x12c18c8889113a 0x84447080131192 0xde436183ff06fe 0xe943f1843d08a6))) (q (q (w 0x22941f9862b080a 0xb440138059056e 0x239c00b8cab0d86 0x4419b88d10002) (w 0x9e49588f2802f 0x284a061c69f15f9 0x130a066c9a504ca 0x18ac63c40d18702)) (q (w 0x7ec21282268217 0x476623881c822f 0xc1a0a2c4f10dad 0x1b14085417f8c52) (w 0x6365f088928217 0x5ea015c2e30055 0x16541a7417b81ee 0x16e197805a8397)))) (q (q (q (w 0x78209cc5f50271 0x23bc1d841d983de 0x81636484e083c3 0x49a113c22504ed) (w 0x1b4c499412783f6 0x5c600081708457 0x7fa118c71912a5 0x17d401041ff867a)) (q (w 0x93e3568c648043 0x642130c5010961 0xce409541918bc2 0x6960d28ad08257) (w 0x59a0d9c3310365 0x2b540a441678b3a 0x3e619880f88293 0x76a0cfc335033d))) (q (q (w 0x12ec4a641db8bba 0x9de35f88e684cb 0x239a140c6cb11cd 0x9ac473429d8d9a) (w 0xabe39088e684d7 0x239a15bc6fd11cd 0x195c473420f841e 0xb4e37c88e6859b)) (q (w 0x239a13fc27f11cd 0xe2447342e38aaa 0xc2633088e6860f 0x239a13ec27d11cd) (w 0x1a6c4734319874e 0xc8638188e6863b 0x239a19ac70511cd 0x1c2c47343378e02)))))) (q (q (q (q (q (w 0x54e0a9889c8677 0x22720aac1551139 0x5f444e415182a2 0x55e0ab889c82fb) (w 0x227219fc52b1139 0x38444e40e781ce 0xd061b2889c81c3 0x22721a5c3631139)) (q (w 0x3cc44e434d8a5a 0x6260c4889c81e7 0x22721a7c38b1139 0x62c44e418f831e) (w 0x5860b281608317 0x7a20b1c16502c5 0x59420741e982ca 0xd8e0b2840c86a7))) (q (q (w 0xda20f6c16503d9 0x5941b3436582ca 0xd9e166869482cb 0x91619b82450669) (w 0x18f404a885d0321 0x646116821b045e 0xcdc11e831b079d 0xd621b4c20d04fa)) (q (w 0x11e205dc6af0176 0xd721b7c807042e 0x574453437182c6 0xde6058824486eb) (w 0xb921bdc8070359 0x85c23942b18562 0x20aa1c4c381100e 0xf4413b831b04ca)))) (q (q (q (w 0x9c4181426588a2 0x7431681ef040e 0x28d200ec0590672 0x6dc0d7420784de) (w 0xa741408404835f 0x6dc0f18404836f 0xcc444b41e3865a 0x9c61eb840484df)) (q (w 0x16447283d701bd 0xe2e18c838c81bf 0x239406f879d07e9 0x9dc0f240df80b2) (w 0x9dc19b41e58636 0x244189438f8636 0x87610e83128723 0x3bc02e847d00cd))) (q (q (w 0x8721c9c373067a 0x4d418a421d85de 0x107c1e381950066 0x3d423b8473103a) (w 0x86c1c783ce8067 0xa040ce823c826b 0xc820cac26b04fa 0x5c45c4315841e)) (q (w 0x164171840a8737 0xc843038637080a 0xe7e35386a1066a 0x30616c80c117f1) (w 0x238446e85df1191 0x311c5da83f4874b 0xe6c17782f1001a 0x1621d3c01111a2))))) (q (q (q (q (w 0xda21d7c8e50816 0xff40b8892f057e 0x72419b81b9071a 0x32c31b83410c0e) (w 0x239437286e9073e 0xbb435386a1075e 0x2ed435680310662 0x311c3fe83c10776)) (q (w 0xe6c17782f1001a 0x400888d10236 0x5621cfc36d074e 0x5c446e88c903ae) (w 0xcc41b6839f07a2 0xeec5da86ad0062 0xbc40068c470ffa 0x44468839b05de))) (q (q (w 0xc61cd82ed1182 0xe94470836d16d5 0x1fc15788dd1192 0xc400088c1054e) (w 0xbb43fe8bb50776 0x3400888d1188e 0xc61cd82ef05e2 0x23841b684d70ac9)) (q (w 0x4157839f9192 0xc84069860e874f 0x1aac5a7809f059a 0xe7c1d7c6a70d42) (w 0x75c00084f1074e 0xbbc28b840506fe 0x234401885290236 0xe6c17688c10022)))) (q (q (q (w 0x1c741d788e0873f 0x12ec46b81b30e1a 0x4356839f099e 0x145c202837f03ae) (w 0x14a417782f1001a 0x230400888d10062 0x22a1cfc39b05da 0xd4c53984030bea)) (q (w 0x8a42d885af023a 0xbbc35686ab0786 0x238208ec2ed06ca 0x1e745f383a7810e) (w 0x8a408e85b102ba 0x234462386ab0786 0xbbc178800d0022 0xc427883310236))) (q (q (w 0x239208ec39f0736 0x47415343a7874e 0x25c147411d873e 0x35416683210c1e) (w 0x1a9c35086ab01be 0xaf415d8320812f 0xbb435386a1051e 0x92c0b840d585de)) (q (w 0xb401480a105ce 0xc641c3808308ea 0x311c35683a90756 0xf5c20280970662) (w 0x23441ca82f1001a 0xc4000811d0022 0xa61cd82ed05de 0xdac0e4892f02e1)))))))) (q (q (q (q (q (q (q (w 0x9f41848029066a 0x1a8435580d50c1e 0x101410b83310d4e 0x44468839507ae) (w 0xe6c0188001023a 0x23941e183f48053 0xb6356838508ea 0xf0c19b838708e9)) (q (w 0xb401482eb0c0e 0xf5c1ca8405012e 0x1ab435386a1023a 0x3400888d1188e) (w 0x401882ef05e2 0xa61cf839b05da 0xcd2016c2cd0c1d 0xc6464f40318636))) (q (q (w 0x2da40994097879a 0x37e36389708143 0xda208ec27f07f1 0x1ba2099c26b0502) (w 0xaf61a7828f8682 0x22e447289df00fe 0x225a173c3f5114a 0xa3c1cd42eb802e)) (q (w 0x277c03f834f112e 0xda61b58a4a869f 0xe1614082cd071d 0x6bc1f5809d03d1) (w 0xe14202829d07ae 0x99422883d1084e 0x111c24641af8636 0x9fc13e83f90106)))) (q (q (q (w 0xe54138438591de 0xe5c0de811884e3 0x97c18c836b006e 0x247c3da83370642) (w 0x168420288410c0e 0x34406183a30ea2 0xdfc23e845d05be 0x85430b89df00fe)) (q (w 0x231407788e505fa 0xe0446e85e105ba 0x2392061cc8507ea 0xcbc1fa80c3011e) (w 0x30e17588b8811f 0x12c01f81150fd5 0x85412683a1008a 0xfe30b85e105a2))) (q (q (w 0x2f2c4c1807b11ad 0x277c1bf82051182 0x225c16881c911ca 0x23c17380c307ea) (w 0xfc5dd4045990a 0x237422f80450e1a 0x225c0e48c850a8e 0xfe45582e7011e)) (q (w 0xeac18383090639 0x1ee1078696808b 0x23e08482391225 0xcd419083190709) (w 0x456135807f13be 0x1e00380eb00cd 0xd941fc83df0089 0xe24083827103a6))))) (q (q (q (q (w 0x13345b4847308ea 0x1ae445c89a501de 0x321401f88dd0702 0x225c1378170808b) (w 0xfc075c24b00cf 0xe4c0504045808a 0x231419e80ef05be 0x1141bf803f0702)) (q (w 0xfc1258067190a 0x99405783ea807f 0x9f41c740458636 0xe541eb84050502) (w 0x235a022c3d1008a 0x19e07d810504ca 0xe04140827110bd 0x9f419040a181de))) (q (q (w 0x13ba057c26b0502 0x114c0718b4702c2 0xc2082c29d07ae 0xabc470403184ee) (w 0x3e00781c4820f 0x8f208cc26b0629 0x9ac15b830717f6 0x2194194819082e3)) (q (w 0xf3c20986a90d3e 0x85446485fd0066 0xb7c38e866b11ba 0xdb40a488c08067) (w 0x210448f839906d6 0x11e418983a30b42 0x225c01984c915aa 0x32141a680f50dd6)))) (q (q (q (w 0xfc38e85e10c2e 0x237410a82d113be 0xce15388c50682 0x1b9c0bb8b4f11c1) (w 0xd044ef8107051e 0x52464680328293 0xa12019c2a7118a 0x1d4c39a8749019e)) (q (w 0x1a40fc804d0eaa 0x25433782ab0c0a 0x1dc43c4829b0542 0x1fac3ed87bd0f5e) (w 0x249c3f287e70fd2 0x85416883a101b2 0x185c2f0871d03a2 0xfc46e8033191a))) (q (q (w 0x1354059806a80d3 0x18445a788d70f12 0x5fc48e86e505be 0xe3449487bd0576) (w 0x1f943f383370372 0x954135820f0232 0x230416889df1306 0x3214470809f06c2)) (q (w 0x74446288dd042a 0x41c44b803f0066 0xce64682a700d2 0x46c1a080f50171) (w 0x234400b88b90052 0xa9c46e80770022 0x2322034c033007e 0x260c46b81590032)))))) (q (q (q (q (q (w 0xb440148bcb06da 0x27c1b088c111c2 0x1a4083814911c2 0x440eb88b911a2) (w 0x277c01f88dd002e 0x5e4558033054e 0xff200cc71b0921 0xce190831d04ee)) (q (w 0x12842a78a3911ad 0x10d44f280850ade 0x1a638e81f11192 0x1a4042827711ad) (w 0xbe42e640699192 0x6cc460406b8682 0x182435782d306ae 0x12ec04c88d70c16))) (q (q (w 0x2f840c684770982 0x87418980cb0446 0xd3407a828f0dd6 0x4401481d711a2) (w 0x524335871d00d6 0x5c01f88c50682 0xc82035c2a713be 0x4dc13683470d02)) (q (w 0x1a844ad805104e6 0x238419e89df0622 0x3342034077820e 0x20c03d8bb30486) (w 0xcdc48a81b9130e 0x9ac3bb820f0232 0x2474203836680f7 0x20e4ef86e50a52)))) (q (q (q (w 0x1f448a82cd0065 0x1b9406f8083123a 0xafc190403393be 0x125c3508679047e) (w 0x24111880b011a 0x18c45a789b1078e 0xd8403d833d0066 0x277c4708107099a)) (q (w 0x3bc01f801705f2 0x2d3c01581ec8013 0x3bc23780731686 0x17439f88d1133a) (w 0x231419e806b007e 0xae083801711c2 0xce0da81ab026d 0xcc131826700ed))) (q (q (w 0x23844c3833d036a 0x43c0d380bc80e7 0xcf448282ff014e 0xcd44da814080ef) (w 0x1dc09683110d42 0x5c266833d13be 0x1dc028806480ef 0x24170898700e6)) (q (w 0x1cfc46880ef16d2 0xcf447081070056 0x2d2004c8c5002e 0x824057839d0ba6) (w 0xe8c188891506da 0x24744ad81ed1182 0x2d0c5ec8acd0dc2 0x2da42378437099e))))) (q (q (q (q (w 0x23444ce80ef099a 0x1ac0e8805d0e7e 0x185c4628017067a 0xb6401f871d11ba) (w 0x218c464402b8012 0x1ac01f866b074a 0x2416c88dd0c2e 0xdb4221405d8056)) (q (w 0x3bc5ec88c91182 0xb64015805d11a2 0x237419e80090e3a 0x1ac01f81d1002e) (w 0xb1400b80eb118a 0x354307400991ba 0xcfc23b40178d56 0x83413e82368057))) (q (q (w 0x3cc006403f84d6 0x1abc13b840a80bb 0x26000800880cb 0x139202ec0e100b9) (w 0x3dc146406b8212 0x113c1f64073831a 0x16052800480ef 0x9a203dc59f0011)) (q (w 0x240fd82ed00c2 0xc4c5f186ae810b 0x23600482ed00c2 0xefc107827d0c71) (w 0x8940c385af0436 0x2413581fb025e 0x8c16d81e2812b 0x2413581fb03de)))) (q (q (q (w 0xefc0db82688133 0x2542d78293079e 0x240fd812f044a 0x6dc4d4802a812b) (w 0x1154357829d0502 0x2407a831112a2 0x184421183ce8057 0x6dc10d801904d2)) (q (w 0x7bc10789350046 0x141c03783a70fce 0x24014826b03f6 0x26411888e0813f) (w 0x2143c083cf0fd2 0xc3405f83650242 0x232402581c90622 0x9ac015809f084a))) (q (q (w 0xa404a88ab03f6 0x235a04cc0090002 0x249c256870d008a 0x12c04c820913c2) (w 0x27c21280671192 0x4c168802b0392 0xa404a88ab0686 0xcc400088b904d6)) (q (w 0xae004811b03f6 0x1abc1e784550309 0x8c0db821b04d2 0x9ac0fd81ef041e) (w 0xac47240238012 0x24425823a8057 0x10ac4ac8310808b 0x4bc4d3833d044a))))))) (q (q (q (q (q (q (w 0x25600480ef03f6 0xbbc1e784610019 0x3c410d86ad05e2 0x7ec0f7820f0046) (w 0x70a011c00904d6 0x23204cc00901de 0x1f0c00d88c10122 0x141c28184f5123e)) (q (w 0x10d40df84c510ca 0x6542d2821a8037 0x26a41e7808d84fa 0x7ec10b836f05be) (w 0xe0404c826b012a 0x27e00480ef05fa 0x45c18c820306e1 0x19bc1b5863d0676))) (q (q (w 0x21d448f87711496 0x21430d82d110f2 0x9ac17686af08aa 0x26a2052c00903f6) (w 0x2940a280d1011a 0x2540fd8085079e 0x28430d809904d6 0x2404f80ef05fa)) (q (w 0xaa400a816a810b 0x23041b2836d03ea 0x6c1c0809f010a 0x4c4708c250c36) (w 0x26464688c91156 0x254000826b0046 0x7ec45c889701de 0x26a200ac0090056)))) (q (q (q (w 0x240fd85b1032a 0x5600a88e48037 0x22011c5f70011 0x894004402b8772) (w 0x2363168008810b 0x2204fc5f50011 0x165c00440a58b2a 0x2be2d98008814f)) (q (w 0x2205ac5b10011 0xf0c00440b98b5a 0x32e2d38008817b 0x22066c5a90011) (w 0x168c00440cf877e 0x356319800881a3 0x2206cc5f30011 0x8a400440df8442))) (q (q (w 0x3c610f800881c3 0x22079c5a50011 0x18ac00440f78b5e 0x43e4c480088213) (w 0x2208bc9a70011 0x2084004411991ee 0x4de52e8008825b 0x220a0c25b0011)) (q (w 0x694004415994ce 0x5fe5ef800882ef 0x220c6c8ad0011 0x26a4004419197da) (w 0x6ae5f88008834b 0x220d9c9010011 0x2ab400440e981d2 0x2260448008836b))))) (q (q (q (q (w 0x220dcc9510011 0x5ac00441bf89fa 0x316062800882d7 0x22012c0250011) (w 0xa8c004416982d2 0x74e61580088387 0x220c2c1850011 0xf4004417b82f6)) (q (w 0x7b60f78008807b 0x220f7cbe90011 0x97400441f98526 0x8561658008841b) (w 0x2210ec29f0011 0xb1c004421f852a 0x7ee0fd80088443 0x220c3c1870011))) (q (q (w 0xa94004412f825e 0x53e0a780088447 0x22112c2d70011 0x1b4004419b8336) (w 0x8a64c2800880db 0x2206ec0dd0011 0xc5c00441cb8396 0x7fe0ff80088463)) (q (w 0x2211bc42b0011 0xd14004423b87d2 0x4e609c80088487 0x220ecc1d90011) (w 0x10f4004416d82da 0x860108008849b 0x2212dc44d0011 0xd400441318262)))) (q (q (q (w 0x97626c8008806b 0x22131c4230011 0x89c00442658666 0x99e2598008844f) (w 0x22127c24f0011 0xc004426d85e6 0x49e09380088007 0x1d2128c2510011)) (q (w 0x1e74004407580f6 0x4ee09d800880f7 0x22139c2c10011 0xab400442818586) (w 0x7d60fa8008850b 0x220d8c1b10011 0x9d400440138026 0xa365da800884eb))) (q (q (w 0x22085c10b0011 0x6a4004428f8646 0x4ae09580088353 0x22092c1250011) (w 0x740044293951a 0x2658b8008803b 0x38605e80e101ed 0x9b214ac2730019)) (q (w 0xb8c277429b8da6 0xdd4006840b02aa 0xa7e5f0829d02ba 0x67613e819d007d) (w 0x2382150c2eb0029 0x1b5415042a3813e 0xa96157801c8543 0xbc10088050091)))))) (q (q (q (q (q (w 0x4dc22989b104ca 0xbe0fc82630056 0x2f8413282f10309 0x83401781270362) (w 0x114c54f8294805f 0x61c01e8109034a 0x7ec0978117010a 0x1c7407c403d8672)) (q (w 0x4dc03f845c8093 0x99446b84530092 0x238416a802904d2 0x232415288ab0096) (w 0x7ec45c802f007a 0xce444b800104d6 0x87a017c2a111ca 0x45c2298be1026e))) (q (q (w 0xba01ec1fb025e 0x2a8c10d402f85d6 0xfaa024c1fb045a 0x3207cc0b107ae) (w 0x114c115829b0366 0x6160678352822f 0x5647286b50029 0x4ce099820d007d)) (q (w 0x101200ec35f0039 0x83411181cb094e 0x54017802b0992 0x8b410380488397) (w 0x7e607c812a8093 0x1f8c24c811302c1 0xb8c08b837b1282 0x44e22884bd0a2e)))) (q (q (q (w 0x7ec097821f0571 0x3b6076828c8403 0x1012024c1fb0091 0xce4375815901aa) (w 0x7ec084819482b3 0x86e146800c832b 0x145c54f826504e6 0x3bc19c81fb08a6)) (q (w 0x35400d421f805e 0x11dc64884550372 0x9ac10f81a501de 0x6e0178095032a) (w 0x45c0ef81050159 0x1fc09580f90162 0xdb401381c4820b 0x85411788eb0e3a))) (q (q (w 0x44c1e7801d11c2 0x201446081cb03f6 0x994017851701da 0x4135801508a6) (w 0x8f43b8815a804f 0x39417d82070f9a 0x184407989b1017e 0x5419c802f03f6)) (q (w 0xa440e240e588a6 0x1fac494879f0ee2 0x21141d187e50fd2 0x594403836d1362) (w 0x39452186eb0e1a 0x4c108832b05aa 0x230401388ab0092 0xf3c07684a9100a))))) (q (q (q (q (w 0x145c089826511ae 0xce401781fb08a6 0x22e400e88e1086a 0x9ac0e588c9002a) (w 0x80430740278002 0xc0d282f504fa 0xf40c3822104ca 0x9ac19c81fb025e)) (q (w 0x6b201ec015026e 0x1c74080804f017e 0x4c464802f1866 0xf445582d50656) (w 0x744708001004e 0x13e00a81cb1172 0x1ebc059804302dd 0x1fa4063819f1252))) (q (q (w 0x36c08081d10fca 0x10a063c2d50656 0x2cc18f825f0152 0x1f6c3d78791038a) (w 0x21143f287e91252 0x31c1a588c106da 0x247437286eb0e1a 0x13c46b83cf032a)) (q (w 0x4c108832b05aa 0x9c09b803d1156 0x232400e88e10002 0x5419c81cb1172) (w 0x9a40d9895a803b 0xbc0fd84bd08a2 0x2472013c0150672 0x9c1e7801b032a)))) (q (q (q (w 0xbc04c80950002 0x9ac082401b802a 0x6c00e83810002 0x5600a802f03f6) (w 0xa9200dc085030d 0x1b9a00ec2af029e 0xf3c05d813702e2 0xc4c0068465153e)) (q (w 0x540fd82ed00da 0x9e0fa833904d6 0x30e2017c0151931 0xce40fd86eb033a) (w 0x1f3a01ec001005e 0x115c0244043802a 0x2522024c20d0506 0xbe400a824b05ee))) (q (q (w 0x2a7c09b404f8086 0x834093803d001a 0x13c135833903f6 0x4444b80e703ea) (w 0xd0400a88d10002 0x215a01ec043005e 0x32432984f1093e 0x292441e84330c26)) (q (w 0x1f943f589290ee2 0x1794460836d0732 0xf44648027095e 0xb7438e889701ce) (w 0x13c4558c8d0022 0x23441a0801d11c2 0x40178339002a 0x49c00640278086))))))))) (q (q (q (q (q (q (q (q (w 0x7fc08682411192 0x2a7c460889706da 0x4dc1b0801105b2 0x5fc00d804f11c2) (w 0xce400a88d103f6 0x10c000826b005e 0x137c1b1403d804e 0x2fc25189d8809f)) (q (w 0x6e412788d701ee 0x204c0ac8a9f0092 0x238438e80db0fce 0x140419c81fb003a) (w 0x22ac1688c8d11a2 0x994027820d007a 0x9ac021812712b6 0x9c01782230002))) (q (q (w 0xf8409e401d802a 0x7f418280b707c6 0x87411080c50616 0xf4008889703f6) (w 0x994106801511a2 0xbc021812712b6 0x12600e800104d6 0x1c7431e800f0465)) (q (w 0x1b7c21788e1066e 0x1dc40248137011a 0x9543f287eb1252 0x256c00e83611182) (w 0x9ac19c81fb024e 0x22ac16881d1191a 0x10c0178001004e 0x73c470400f807a)))) (q (q (q (w 0x3c46482a5095e 0x22ac64681d105a2 0x40138501007a 0x3e00a88d1005e) (w 0x7ec107832d0269 0x4c40db401d84d6 0x740fd820f065a 0x70c0ec81e2803b)) (q (w 0x7b4196801d075a 0x354222401d841e 0xf9409b40278672 0xce415e403d8156) (w 0xf601e844a8093 0x9f401f82030215 0xfac08e8336807f 0x9ac19c83e50162))) (q (q (w 0xa1c01f404f80fe 0x25603f81950266 0xfc07880d30215 0x1014373821d04fa) (w 0x23bc08a804f026e 0x1fc0138339041a 0xfe007802f0002 0x9fc22783f907d9)) (q (w 0x2c419a8337122a 0xce400e826b07ca 0x25200ec07f004e 0x7409b84050036) (w 0xf40088897007e 0xbc03f80270086 0x5400788d10002 0x11dc22a8002801f))))) (q (q (q (q (w 0x1740ee802b0486 0x294202400384ce 0x5622a824e8023 0xdcc10b80f503dd) (w 0x76042816c8037 0xa0413b84bb1571 0x4b2017c4510322 0x9dc48e80e900be)) (q (w 0xce422881910502 0xf2c03a403f8056 0x1ec0d280ae8087 0x11d426e8184809f) (w 0x17613b81ad17a6 0x3c1be86470b81 0x1d60e38a9280bf 0xc204ac38103f1))) (q (q (w 0x9dc1e684950d4a 0x316402240318636 0x100c1bc4045831a 0xf5c2774099801e) (w 0x2ae07a83908153 0x1bac00a80cd08ed 0xce407a834d0626 0xa7c0d240b38682)) (q (w 0x404480af017a 0xbb4055408981ea 0x2bc10482528157 0xf5406c802b0e62) (w 0x2ee1b98168816f 0x26409b80110171 0x11da008c0270672 0x8c05740c783ba)))) (q (q (q (w 0xabc0a040af8056 0x114c03283748193 0x4e4044840501a2 0x30c07a80850546) (w 0x19600080cf036e 0x49420281b70259 0x226000827708a2 0xc0128231018d)) (q (w 0xa0406c822903ee 0x3c06180f50056 0x13c0ae84d2818f 0x21409c809f00ca) (w 0x31c33580c301ea 0x84c0028b5c80cb 0x249c50387810416 0x151c037804b0fd2))) (q (q (w 0x194455825705a2 0x117c17c80c71192 0x2cc472871b03ae 0x1600780290186) (w 0x30c00180a50039 0x25e42b184808007 0x13d440c8771032e 0x1bc04387e50fd6)) (q (w 0xc45580130a8e 0x1c6c07a828111ae 0x14470861b05b2 0xa406180b311ca) (w 0x17640604003801e 0x239447088c90c36 0x30c05980050006 0xe007826f0052)))))) (q (q (q (q (q (w 0x184430a8623016d 0x20d400c84d111f2 0x1fa43f689350f5e 0x239438d806f0fce) (w 0x4c1188477123a 0x235c07588ab004a 0x8a4623828103ee 0x30c33580d90362)) (q (w 0xac001826f03ae 0x311c4d84005801e 0x2140578267026e 0x230200ec02b0186) (w 0x22ac1a1845917b2 0x25e2012c00f0186 0x7cc08189130c26 0x9405f8c470246))) (q (q (w 0x744558013155e 0x235c47281a111f2 0x20d4017818111f6 0x1fb449a87810ee2) (w 0x2fe43f387e90fd6 0x1447082d90e3a 0x9bc0eb80c30002 0x76a001c00f0006)) (q (w 0x1bc50387e90f5e 0x12c16881d70e36 0x260c4604005801e 0x4157808d0896) (w 0x7600781d70186 0x1dc40a584b71385 0x1fa43f587af0f3e 0x239400e88e117f2)))) (q (q (q (w 0x3ac45582d1000a 0x3c13780031192 0x37c11283a68007 0x64462384f1014e) (w 0x232446b803f0502 0x12d4061800104de 0xc3c44b80030956 0x1cc27d84e88007)) (q (w 0x35c36b8aaf0c7e 0x1dc40d0866f028a 0x235c00989350f02 0x186c3f387e90fd6) (w 0x1c404488ab0072 0x2ec4708c250392 0xa3c00d824d06e6 0x9bc01480030186))) (q (q (w 0x19f418e4005801e 0x341f680b9056a 0x5540a8817d0526 0x2c40548bbb0156) (w 0x2f41898001053a 0x114c00183d708ee 0xa8c4708139009e 0x7606188ab010a)) (q (w 0x57c1aa809304e9 0x11dc05e801d06ca 0x2c405483d70626 0x114c0018001053a) (w 0xa8c4708139009e 0x7606188ab010a 0x3e404e81a703d1 0x3d405380f708da))))) (q (q (q (q (w 0xf5c054801d188e 0x13c14e84530162 0x214151813900ce 0x9bc01480c31156) (w 0xc0008bbb11c2 0x235c1e586d5171e 0x400181f103ca 0x7600780051192)) (q (w 0x1d843c081a10e65 0xe8402380410fd2 0x230404881c9140e 0x8e41c1837706da) (w 0x19c59682cf0626 0xa406188ab010a 0x7c40f288d704de 0x1c6416c80010006))) (q (q (w 0x14464801d0bb2 0x79446b8b8f001e 0x2324000800303e2 0x29e2012c00f000a) (w 0x19bc27d81030082 0x48c0d080750252 0x1e043b880d7023e 0x1f9c3f487eb126a)) (q (w 0x3d40f981c90742 0x176401280bf188e 0x7416c87190c36 0x7c446481e511ae) (w 0x30c000826f000a 0x11d2002c00f0006 0x1444b401d83a6 0x1c427881d4800b)))) (q (q (q (w 0x6c0f788e1184a 0x235c25688c9051e 0x30c071808904de 0xc01480050942) (w 0x9625688d68037 0x2eec14781af1192 0xa6001800111c2 0x244c01b80ff0241)) (q (w 0x19bc214863f07de 0x17440fb8193032e 0x6c40c888ab0a9e 0x117c01580bb0232) (w 0x311c0f980bf0942 0x1dc43f487af0f02 0x186c0a280d70fd6 0x24d408f84fb0006))) (q (q (w 0x72413783a10fce 0x14014871905b2 0x3c061801b01ea 0x23240f280248037) (w 0xc000801b03e2 0x1644b800f000a 0xb6404c827700a9 0x117447088c1026e)) (q (w 0x1fc02c8205069e 0x30c00088e50672 0xc3c0018005112e 0x172002c11b0007) (w 0x117c46b854f097a 0x10a00dc0030002 0xa12012c00f086a 0x8dc010833d12b2))))))) (q (q (q (q (q (q (w 0xa6007800311c2 0x14414681890069 0x944188836512b6 0x22ac4c684cd010a) (w 0xda2015c00301de 0x54c3d783590fd2 0x18410481b904b2 0x230417680910156)) (q (w 0x4c000823508b2 0x3c36a802b05a2 0x60c25488f8805f 0x7c44648bd10036) (w 0x188c14b81b502f2 0x96447086110c2a 0x1ebc41a81810032 0x1fb449487b9126a))) (q (q (w 0x7443f287e70fd2 0x8d401780db0a0e 0xac00982d1065e 0x1b5410c80ef0e36) (w 0x7ba00cc003001e 0x20a00dc0030992 0x9dc1fe807d05ca 0xd441458321063a)) (q (w 0x183c18182a302ca 0x14a405282cd0336 0x2340d48be7123a 0x2384083849b0192) (w 0x239419c800108be 0x55c09b40358032 0x23041a586eb031e 0x23cc1d0836d037a)))) (q (q (q (w 0xc40382d90672 0x7c30e808e806f 0x5d421985bf0906 0x1e7c3b88a1501fa) (w 0x1fac40c89311212 0xdc3f287e70fd2 0xb6438e88b911d6 0x30cc46b83cb0952)) (q (w 0x6c46485d911ca 0x6422f8be7100e 0x6e001800f006a 0x153c0d1827704d9) (w 0xc000845f11ae 0x7c2548024803f 0x1bac40181650fea 0x184430e84f109ee))) (q (q (w 0x19d421980690c7e 0x1fb43cf8771106a 0x176421a87e90fd6 0x37447588c901b6) (w 0xce4000845f1156 0xb6438e801911ca 0x3c00d81d1006a 0xec3f4401f8006)) (q (w 0x6c00f81bb0422 0x6e00788b9006a 0xd3417782f10435 0xc00d80ef0166) (w 0x239200fc01911ca 0xcf409d40198032 0x5ec371828c804b 0x252411b828512b6))))) (q (q (q (q (w 0x3bc17c88ab131a 0x1400180190036 0x1ebc3868956806b 0x82448e825904ba) (w 0xd84189801502ee 0x8d44c188c105da 0xd400982d1065e 0x3bc00f801903a2)) (q (w 0x56001800f0036 0x25405881e70475 0xdfc02c807f0256 0x9c2298003002a) (w 0x9200cc07f0256 0xc07780150702 0x2040b18b7c8037 0x7e31a8247057e))) (q (q (w 0xe040d2808b08f1 0x96001801505fa 0x6600080150031 0x340b383650625) (w 0x4940d9840512b6 0x405083810712 0x3bc00d801505fa 0x3c00c81110372)) (q (w 0xa241c540358006 0xb40b38321066e 0x2d40b581a5059a 0xd4354869f0356) (w 0x6c05083810372 0x238403d80011776 0x6408880ef05fa 0xde001800f002a)))) (q (q (q (w 0x14dc07d8b27090d 0x34c1aa831d0332 0x6c11a8c8d06ca 0x235c1e58bbb0056) (w 0xa3c46481f103ca 0xb416683890016 0x7434e894104e2 0xe0401b845505e2)) (q (w 0x3bc17e807b0142 0x238400a80190222 0x2e001800f0002 0x32c3488c2f0561) (w 0xb34016800b0626 0x7423a82710d3a 0xdc17884551282 0xe045dd88e100f6))) (q (q (w 0xbf400080a10036 0x5400c811101de 0x7c006400b8006 0x4940d980350c72) (w 0x19ac00a82fd0702 0xbb46468719005e 0xac00582c91182 0x6e4077801b11ca)) (q (w 0xc00780190222 0x10a402983ee803b 0x119c07084c503d6 0xe040b58be109e2) (w 0xac009801b002a 0x2c38c866b0222 0x7dc354801911ca 0xb6007800308a2)))))) (q (q (q (q (q (w 0x28405a81670349 0x230400a82fd0002 0x2394015800b0592 0x4440dc80ef0036) (w 0x7401686a90032 0x9201ac003001e 0x740168035003e 0x19ac00a82fd0372)) (q (w 0xbb46468719005e 0xac00582c91182 0x444077801b11ca 0x76001800f0032) (w 0x1ed41d08a91027d 0x25040a28879123e 0xb3c017801d0146 0x8d400587190c36))) (q (q (w 0xac646801305a2 0x6447281110036 0x3c00180150702 0x1acc009c8d10017) (w 0x660f5800e802b 0x3a00dc3cb001d 0x7c4007401d846a 0x962ed800e803f)) (q (w 0x132015c4630025 0x12940094005800a 0xbe00583c4805b 0x4a01ac0510005) (w 0x260c00740378a02 0xee4c680028073 0x1f3a01fc10f0005 0x27ac00740418016)))) (q (q (q (w 0x11e56f800e8087 0x3a025c9bf001d 0xc94007404d9742 0x1462668002809f) (w 0x4a029c1bf0005 0x2cac0074055821a 0x196124800e80bb 0xa033c23f001d)) (q (w 0x77c001406980da 0x1be180800e80db 0x3a038c459001d 0x8dc001405b80b6) (w 0x1d60f0800280e7 0x860018021001d 0xa03dc2c9001d 0x9840094081844e))) (q (q (w 0x20e4f9800e8027 0x3a043c0ad0005 0x39c001400f848a 0x1e00380028113) (w 0xa02bc0570005 0xcc001408b812e 0x2e0058b6e8067 0xa018c0310005)) (q (w 0xa4c0bf4003808a 0x3a010c0730042 0x9dc0db840505c6 0x20c525400f8002) (w 0x6e40a9835906d6 0x14418988ab191a 0x22417680610122 0x22aa022c0010082))))) (q (q (q (q (w 0x230403880410052 0x524472871b008a 0xa600080410112 0xd64494836b0095) (w 0x6e402781530f56 0xc4c45583270412 0x18404880510006 0x4014808905da)) (q (w 0x5447240038082 0x22ac0288341008b 0x2304038804b8082 0xe014871d0006) (w 0x54472810704b5 0xa6000804111c2 0x22ac010836500a1 0x74401488c10072))) (q (q (w 0x8602088e10006 0x23241ae8065007d 0x2184009836b0286 0x247c0a68835073a) (w 0x2fc0c0887910ee 0xec029825111ca 0x1c7400181d11156 0x184176802105b2)) (q (w 0x11a009c0010082 0x2fc0b9814300f2 0x1ebc02682090626 0x1f9c3f483610f72) (w 0x7400a80db11ca 0x7441768013065e 0xb6438e8003006e 0xaa009c0410042)))) (q (q (q (w 0xa141d184a1017e 0xbbc07b809b00ae 0x19c00482e9001e 0xacc08480d50dbe) (w 0x2044098365018a 0x2140288023007e 0xec46487e700e6 0xe402a839d1156)) (q (w 0x74400988c106da 0x1c743358003006e 0xe020802105b2 0x9e403187bd0531) (w 0x9641ad818b0f5a 0xc4c006820902a6 0x184048806903ea 0xb44043808905da))) (q (q (w 0x2600180010082 0xc47080590089 0x23943868048801b 0x24460807b00e2) (w 0x12c012832f003a 0x260208003001a 0x10401d80530089 0x4dc05880748027)) (q (w 0x20406282b305d2 0x1fc0398023007e 0x8602080010006 0xc400783090719) (w 0x9c19c838f0116 0xd94010801f00fe 0x22ac02880090026 0xc000800d0cd6)))))))) (q (q (q (q (w 0xcc1c6400f8082 0x5c1c383350612 0xa1401a80070d42 0x111c074800b005e) (w 0x214039803b0dca 0x8403f80270672 0x144004801306ca 0x3c006866b1156)) (q (w 0x1e02080030002 0x58403e806d00ed 0x264058869f09de 0x8400381370dc6) (w 0xd9419c807f004e 0x22ac03980510026 0xc004800d0cd6 0xf2003c0410002))) (q (q (w 0x4020800300fe 0x51c13d83488017 0x1d543a987330e92 0x2401c81cd0382) (w 0x84c02d87d10f36 0x341b6806f0416 0x54472800b1182 0x9dc008400f800e)) (q (w 0xf5400c820900fe 0xb64021800f000a 0xdb40378213004a 0x2c4608039039a) (w 0x92c004801511ca 0x4006866b000e 0x17c03540018006 0x235c016801b00ba)))) (q (w 0x82c00780050002 0x10c0e6806f0426 0x2c460803906da 0xcbc00e801511ca) (w 0xb640048007004a 0x1a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h30 h32 h33 h58 h60 h91 h124
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u96 := (R u32 Z1606 32)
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
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488221 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z845 65),(R u101 Z1892 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z330 71),Z3884,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u22 Z1032 22),(R (R Z2193 u41 41) u59 59),Z2892⟩,⟨(R u27 Z499 27),Z1320,Z2342,Z3258⟩,⟨Z685,(R u27 Z1566 27),Z2477,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3727,(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,(R u101 Z1939 101),(R u22 Z2772 22)⟩,⟨⟨Z386,Z3987,Z386,Z386⟩,(R (R u22 Z1102 22) u30 30),Z2223,(R u121 Z2938 121)⟩,⟨Z567,(R (R u27 (R Z1365 u25 25) 27) u59 59),Z2368,Z3292⟩,⟨(R u7 Z723 7),(R u32 (R Z1632 u30 30) 32),(R Z2564 u49 49),Z3500⟩⟩,⟨⟨⟨Z156,Z3783,Z156,Z156⟩,Z947,Z2049,Z2808⟩,⟨⟨Z441,(R (R Z4062 u60 60) u124 124),Z441,Z441⟩,(R u71 Z1174 71),Z2256,(R u121 Z3039 121)⟩,⟨Z598,(R (R (R Z1443 u91 91) u96 96) u124 124),Z2392,Z3327⟩,⟨(R u32 Z761 32),Z1756,(R Z2619 u59 59),Z3531⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3830,(R Z189 u67 67),(R Z189 u67 67)⟩,Z997,Z2135,Z2847⟩,⟨⟨Z473,(R (R Z4162 u60 60) u124 124),Z473,Z473⟩,Z1215,(R u101 Z2310 101),Z3200⟩,⟨(R Z646 u69 69),Z1533,Z2436,Z3384⟩,⟨Z795,Z1846,Z2660,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,Z864,(R u37 Z1906 37),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z338 7),Z3940,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1062,Z2198,Z2900⟩,⟨(R u27 Z509 27),Z1328,Z2347,Z3262⟩,⟨Z698,Z1594,Z2483,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,(R u65 Z65 65),(R u65 Z65 65)⟩,Z910,Z2011,Z2781⟩,⟨⟨(R u1 Z398 1),Z3995,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1141 7),Z2228,(R u121 Z2942 121)⟩,⟨Z572,(R u32 (R u27 Z1395 27) 32),Z2372,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u71 Z736 71),Z1727,Z2586,Z3506⟩⟩,⟨⟨⟨Z160,Z3791,Z160,Z160⟩,(R (R Z969 u67 67) u91 91),Z2056,Z2815⟩,⟨⟨Z447,(R (R Z4111 u60 60) u124 124),Z447,Z447⟩,(R u22 Z1183 22),Z2264,(R u121 Z3138 121)⟩,⟨Z609,(R (R Z1468 u25 25) u30 30),(R Z2408 u39 39),Z3332⟩,⟨(R u32 Z770 32),Z1765,Z2643,Z3564⟩⟩,⟨⟨⟨(R u22 Z264 22),Z3861,(R u22 Z264 22),(R u22 Z264 22)⟩,Z1010,Z2154,(R Z2858 u103 103)⟩,⟨⟨Z479,Z4167,Z479,Z479⟩,(R (R Z1232 u86 86) u96 96),(R u101 Z2317 101),(R Z3207 u122 122)⟩,⟨Z654,(R (R Z1550 u86 86) u96 96),Z2446,Z3390⟩,⟨(R Z805 u96 96),Z1852,Z2676,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u22 Z875 22),(R u37 Z1912 37),Z2753⟩,⟨⟨(R u7 Z344 7),Z3952,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1072 u69 69) u86 86),Z2214,Z2907⟩,⟨Z523,(R Z1338 u122 122),Z2356,(R u32 Z3268 32)⟩,⟨Z702,(R (R Z1602 u91 91) u96 96),Z2487,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z919 27),Z2026,Z2793⟩,⟨⟨(R u65 Z421 65),Z4026,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1158 71),Z2236,(R u58 (R u57 Z2951 57) 58)⟩,⟨Z583,(R u32 (R u27 Z1400 27) 32),Z2377,Z3318⟩,⟨(R u71 Z745 71),(R Z1735 u33 33),(R Z2592 u122 122),Z3512⟩⟩,⟨⟨⟨Z181,Z3822,Z181,Z181⟩,Z977,(R u121 Z2093 121),(R Z2829 u39 39)⟩,⟨⟨Z454,(R (R Z4137 u60 60) u124 124),Z454,Z454⟩,(R u32 (R u22 Z1193 22) 32),(R Z2274 u124 124),(R u121 Z3149 121)⟩,⟨Z629,Z1475,Z2414,Z3341⟩,⟨(R u32 Z774 32),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2647,Z3574⟩⟩,⟨⟨⟨Z291,Z3874,Z291,Z291⟩,Z1019,(R Z2164 u122 122),Z2882⟩,⟨Z483,(R u121 Z1271 121),Z2329,(R (R Z3233 u59 59) u61 61)⟩,⟨(R Z673 u30 30),(R u32 Z1556 32),Z2460,Z3401⟩,⟨(R Z810 u96 96),Z1867,Z2683,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u22 Z881 22),(R u101 Z1934 101),Z2767⟩,⟨⟨(R u71 Z367 71),Z3973,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u22 Z1097 22) u30 30),Z2219,Z2911⟩,⟨(R (R Z545 u67 67) u91 91),(R u27 Z1349 27),Z2362,(R u32 Z3279 32)⟩,⟨(R u7 Z710 7),(R u32 (R Z1628 u30 30) 32),(R u121 Z2525 121),Z3460⟩⟩,⟨⟨⟨Z152,Z3764,Z152,Z152⟩,(R u27 Z932 27),Z2030,(R Z2803 u86 86)⟩,⟨⟨(R u65 Z430 65),(R (R Z4031 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1167 71),Z2250,(R u58 (R u57 Z2955 57) 58)⟩,⟨Z594,Z1408,Z2383,Z3322⟩,⟨(R u71 Z751 71),Z1752,Z2613,Z3519⟩⟩,⟨⟨⟨Z185,Z3826,Z185,Z185⟩,Z992,(R u121 Z2106 121),Z2836⟩,⟨⟨Z467,Z4145,Z467,Z467⟩,(R u32 (R u22 Z1197 22) 32),(R u37 Z2285 37),Z3193⟩,⟨Z637,Z1496,(R Z2430 u103 103),Z3359⟩,⟨(R u32 Z778 32),Z1839,Z2653,Z3579⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3879,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1023,(R Z2169 u122 122),Z2886⟩,⟨Z487,Z1288,Z2336,Z3244⟩,⟨(R Z678 u30 30),(R u32 (R u27 Z1560 27) 32),Z2465,Z3427⟩,⟨(R u1 Z823 1),(R u37 Z1876 37),Z2692,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z849 65),(R u101 Z1901 101),(R u37 Z2710 37)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3885,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1036,(R (R Z2194 u41 41) u59 59),Z2896⟩,⟨Z500,Z1322,Z2343,Z3259⟩,⟨Z690,Z1568,Z2479,Z3436⟩⟩,⟨⟨⟨Z61,Z3742,Z61,Z61⟩,Z904,(R u101 Z1940 101),(R u22 Z2773 22)⟩,⟨⟨Z387,Z3990,Z387,Z387⟩,Z1129,Z2224,(R u121 Z2939 121)⟩,⟨Z569,(R (R u27 Z1366 27) u59 59),Z2369,Z3293⟩,⟨(R u7 Z725 7),Z1712,Z2573,Z3501⟩⟩,⟨⟨⟨Z157,Z3784,Z157,Z157⟩,Z950,Z2051,Z2810⟩,⟨⟨Z443,Z4063,Z443,Z443⟩,(R u71 Z1175 71),Z2258,(R u121 Z3132 121)⟩,⟨Z599,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2394,Z3328⟩,⟨(R u32 Z764 32),Z1758,Z2630,Z3534⟩⟩,⟨⟨⟨Z247,Z3831,Z247,Z247⟩,Z1002,(R Z2139 u41 41),Z2850⟩,⟨⟨Z476,Z4163,Z476,Z476⟩,Z1227,(R u101 Z2311 101),Z3204⟩,⟨(R Z647 u69 69),Z1536,Z2437,Z3385⟩,⟨Z797,Z1848,Z2663,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z865 22),(R u37 Z1907 37),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z339 7),Z3942,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1064,Z2203,Z2901⟩,⟨(R u27 Z512 27),Z1331,Z2348,Z3263⟩,⟨Z699,Z1595,Z2484,Z3445⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3755,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z911 u86 86),Z2022,Z2784⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R (R Z3996 u60 60) u124 124),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u7 Z1145 7),Z2230,(R u121 Z2943 121)⟩,⟨Z573,(R u27 Z1396 27),Z2373,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u71 Z739 71),Z1728,(R Z2588 u122 122),Z3508⟩⟩,⟨⟨⟨Z161,Z3810,Z161,Z161⟩,Z970,Z2057,Z2817⟩,⟨⟨Z451,Z4132,Z451,Z451⟩,(R u32 (R u22 Z1184 22) 32),Z2267,(R u121 Z3142 121)⟩,⟨(R Z621 u5 5),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2409,Z3333⟩,⟨Z771,Z1773,Z2644,Z3566⟩⟩,⟨⟨⟨(R u22 Z267 22),Z3866,(R u22 Z267 22),(R u22 Z267 22)⟩,Z1011,Z2156,Z2859⟩,⟨Z480,(R (R Z1234 u86 86) u96 96),(R u101 Z2320 101),(R Z3209 u122 122)⟩,⟨Z656,Z1553,Z2457,Z3393⟩,⟨(R Z807 u96 96),Z1853,Z2677,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u22 Z876 22),(R u37 Z1913 37),(R u22 Z2757 22)⟩,⟨⟨Z360,Z3953,Z360,Z360⟩,(R u22 Z1079 22),Z2216,Z2908⟩,⟨Z526,(R Z1339 u122 122),Z2358,(R u32 Z3273 32)⟩,⟨Z703,(R (R Z1604 u91 91) u96 96),(R u121 Z2516 121),Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z922 27),Z2027,Z2796⟩,⟨⟨(R u65 Z424 65),Z4027,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1161 71),Z2238,(R u58 (R u57 Z2952 57) 58)⟩,⟨Z588,(R u27 Z1402 27),Z2379,Z3319⟩,⟨(R u71 Z746 71),(R Z1737 u33 33),(R Z2593 u122 122),Z3514⟩⟩,⟨⟨⟨Z182,Z3823,Z182,Z182⟩,Z979,(R u121 Z2096 121),(R Z2832 u39 39)⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,(R u22 Z1194 22),(R Z2275 u124 124),(R u121 Z3150 121)⟩,⟨Z631,Z1476,Z2418,Z3351⟩,⟨(R u32 Z775 32),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2648,Z3575⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z3875,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,Z1020,(R Z2166 u122 122),Z2883⟩,⟨Z484,(R u121 Z1279 121),Z2330,(R (R Z3234 u59 59) u61 61)⟩,⟨(R Z675 u30 30),(R u32 Z1557 32),Z2461,Z3405⟩,⟨Z811,Z1868,Z2685,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u22 Z882 22),(R u101 Z1936 101),(R u22 Z2768 22)⟩,⟨⟨(R u71 Z368 71),Z3976,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u22 Z1098 22) u30 30),Z2220,(R u121 Z2935 121)⟩,⟨Z546,(R u27 Z1358 27),Z2365,(R u32 Z3280 32)⟩,⟨(R u7 Z714 7),(R u32 (R Z1629 u30 30) 32),(R u121 Z2529 121),Z3465⟩⟩,⟨⟨⟨Z153,Z3776,Z153,Z153⟩,(R u27 Z935 27),Z2031,(R Z2805 u86 86)⟩,⟨⟨(R u65 Z431 65),Z4032,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1169 71),Z2251,(R u58 (R u57 Z2956 57) 58)⟩,⟨Z595,(R u32 Z1411 32),Z2385,Z3323⟩,⟨Z754,Z1753,(R (R Z2615 u49 49) u59 59),Z3524⟩⟩,⟨⟨⟨Z186,Z3827,Z186,Z186⟩,Z994,(R u121 Z2109 121),Z2837⟩,⟨⟨Z469,(R (R Z4150 u60 60) u124 124),Z469,Z469⟩,(R u32 Z1199 32),(R u37 Z2291 37),Z3194⟩,⟨Z638,Z1498,(R Z2432 u103 103),Z3372⟩,⟨Z780,Z1843,Z2654,Z3589⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3880,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u22 Z1025 22),Z2170,Z2887⟩,⟨Z493,(R (R Z1309 u25 25) u30 30),Z2339,Z3245⟩,⟨Z679,(R u32 Z1562 32),Z2472,Z3428⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 Z1885 37),(R Z2698 u124 124),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3666,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z851 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2716 37)⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,(R Z1049 u5 5),(R Z2195 u59 59),Z2897⟩,⟨(R u27 Z503 27),Z1325,Z2344,Z3260⟩,⟨Z694,Z1569,Z2481,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,(R u65 Z63 65),(R u65 Z63 65)⟩,Z905,(R u101 Z1941 101),Z2774⟩,⟨⟨(R u1 Z389 1),Z3992,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),Z2225,(R u121 Z2940 121)⟩,⟨Z570,(R (R u27 (R Z1367 u25 25) 27) u59 59),Z2370,Z3298⟩,⟨Z728,Z1724,Z2579,Z3503⟩⟩,⟨⟨⟨Z158,Z3787,Z158,Z158⟩,(R (R Z964 u67 67) u91 91),Z2054,Z2811⟩,⟨⟨Z444,Z4108,Z444,Z444⟩,Z1177,Z2260,(R u121 Z3136 121)⟩,⟨Z602,Z1447,Z2401,Z3330⟩,⟨(R u32 Z768 32),(R Z1760 u97 97),Z2641,Z3540⟩⟩,⟨⟨⟨(R u22 Z259 22),Z3832,(R u22 Z259 22),(R u22 Z259 22)⟩,Z1007,Z2145,(R Z2855 u103 103)⟩,⟨⟨Z477,(R (R Z4165 u60 60) u124 124),Z477,Z477⟩,(R (R Z1229 u86 86) u96 96),(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨Z652,Z1545,Z2440,Z3386⟩,⟨Z799,Z1849,Z2666,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3690,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z868,(R u37 Z1908 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z340 7),Z3948,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1067,Z2207,Z2905⟩,⟨(R Z515 u3 3),(R Z1336 u122 122),Z2349,Z3264⟩,⟨Z700,(R (R Z1600 u91 91) u96 96),Z2485,Z3446⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z915 u86 86),Z2023,Z2790⟩,⟨⟨(R u65 Z415 65),Z4022,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),Z2232,(R u121 Z2944 121)⟩,⟨Z577,(R u27 Z1397 27),Z2374,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u71 Z740 71),Z1730,(R Z2589 u122 122),Z3509⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3820,(R Z163 u3 3),(R Z163 u3 3)⟩,Z973,(R Z2059 u103 103),Z2821⟩,⟨⟨Z452,Z4133,Z452,Z452⟩,(R u32 Z1187 32),(R Z2270 u124 124),(R u121 Z3143 121)⟩,⟨(R Z625 u5 5),(R (R (R Z1470 u25 25) u30 30) u61 61),Z2411,Z3335⟩,⟨(R u32 Z772 32),Z1799,Z2645,Z3568⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3868,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1017,Z2158,Z2862⟩,⟨Z481,(R u121 Z1268 121),(R u101 Z2322 101),(R Z3210 u122 122)⟩,⟨Z657,(R u32 (R u27 Z1554 27) 32),Z2458,Z3395⟩,⟨(R Z808 u96 96),Z1865,Z2679,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z877 22),(R u101 Z1932 101),(R u22 Z2762 22)⟩,⟨⟨(R u71 Z362 71),Z3954,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u22 Z1080 22),Z2217,Z2909⟩,⟨(R (R Z540 u67 67) u91 91),(R Z1340 u122 122),Z2359,(R u32 Z3274 32)⟩,⟨Z704,(R u32 Z1616 32),(R u121 Z2519 121),Z3455⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,(R u27 Z926 27),Z2028,(R Z2801 u86 86)⟩,⟨⟨(R u65 Z427 65),Z4028,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1163 71),Z2241,(R u58 (R u57 Z2953 57) 58)⟩,⟨Z591,(R u32 Z1405 32),Z2380,Z3320⟩,⟨(R u71 Z748 71),Z1749,Z2594,Z3515⟩⟩,⟨⟨⟨Z183,Z3824,Z183,Z183⟩,Z980,(R u121 Z2100 121),Z2833⟩,⟨⟨Z458,Z4143,Z458,Z458⟩,(R u22 Z1195 22),Z2276,Z3158⟩,⟨Z632,Z1481,Z2420,Z3352⟩,⟨Z776,Z1818,Z2650,Z3577⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z3877,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,Z1021,(R Z2167 u122 122),Z2884⟩,⟨Z485,(R u121 Z1280 121),Z2332,(R Z3236 u59 59)⟩,⟨(R Z676 u30 30),(R u32 (R u27 Z1558 27) 32),Z2462,Z3417⟩,⟨(R u1 Z814 1),Z1869,Z2686,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,Z892,(R u101 Z1937 101),(R u22 Z2769 22)⟩,⟨⟨(R u71 Z369 71),(R (R Z3977 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u22 Z1100 22) u30 30),Z2221,(R u121 Z2936 121)⟩,⟨Z548,(R (R u27 (R Z1363 u25 25) 27) u59 59),Z2366,(R u32 Z3284 32)⟩,⟨(R u7 Z716 7),(R u32 (R Z1630 u30 30) 32),(R u121 Z2532 121),Z3469⟩⟩,⟨⟨⟨Z154,Z3778,Z154,Z154⟩,(R Z940 u3 3),(R Z2033 u39 39),Z2806⟩,⟨⟨Z436,Z4053,Z436,Z436⟩,(R u71 Z1171 71),Z2253,(R u121 Z3036 121)⟩,⟨Z596,Z1434,Z2388,Z3324⟩,⟨Z758,Z1754,(R (R Z2616 u49 49) u59 59),Z3528⟩⟩,⟨⟨⟨Z187,Z3828,Z187,Z187⟩,Z995,(R Z2112 u97 97),Z2841⟩,⟨⟨Z470,(R (R Z4155 u60 60) u124 124),Z470,Z470⟩,(R u32 Z1200 32),(R u101 Z2304 101),Z3198⟩,⟨Z641,Z1499,(R Z2434 u103 103),Z3373⟩,⟨Z788,Z1844,Z2657,Z3591⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u22 Z1028 22),Z2177,Z2888⟩,⟨(R u27 Z496 27),Z1315,Z2340,Z3246⟩,⟨Z681,(R u27 Z1564 27),Z2473,Z3432⟩,⟨(R u65 Z840 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2699 u124 124),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,Z859,Z1905,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z335 7),Z3889,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1060,(R (R Z2196 u41 41) u59 59),Z2899⟩,⟨(R u27 Z505 27),Z1326,Z2345,Z3261⟩,⟨Z695,(R u27 Z1571 27),Z2482,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3753,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,Z1957,Z2780⟩,⟨⟨(R u1 Z392 1),Z3993,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1139 7),Z2227,(R u121 Z2941 121)⟩,⟨Z571,Z1394,Z2371,Z3304⟩,⟨(R u71 Z733 71),Z1726,Z2583,Z3505⟩⟩,⟨⟨⟨Z159,Z3789,Z159,Z159⟩,(R (R Z968 u67 67) u91 91),Z2055,Z2813⟩,⟨⟨Z446,Z4110,Z446,Z446⟩,Z1182,Z2262,(R u121 Z3137 121)⟩,⟨Z605,Z1461,(R Z2404 u39 39),Z3331⟩,⟨Z769,(R Z1761 u97 97),Z2642,Z3563⟩⟩,⟨⟨⟨(R u22 Z261 22),Z3854,(R u22 Z261 22),(R u22 Z261 22)⟩,Z1008,Z2148,(R Z2856 u103 103)⟩,⟨⟨Z478,(R (R Z4166 u60 60) u124 124),Z478,Z478⟩,(R (R Z1230 u86 86) u96 96),(R u101 Z2316 101),(R Z3206 u122 122)⟩,⟨Z653,(R (R Z1547 u86 86) u96 96),Z2444,Z3388⟩,⟨Z802,Z1850,Z2674,Z3615⟩⟩⟩,⟨⟨⟨⟨Z35,Z3691,Z35,Z35⟩,(R u22 Z871 22),(R u37 Z1909 37),Z2748⟩,⟨⟨(R u7 Z341 7),Z3951,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1070 u69 69) u86 86),Z2211,Z2906⟩,⟨Z520,(R Z1337 u122 122),Z2350,Z3267⟩,⟨Z701,(R (R Z1601 u91 91) u96 96),Z2486,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,Z2025,Z2791⟩,⟨⟨(R u65 Z418 65),Z4025,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1151,Z2234,(R (R u121 Z2945 121) u122 122)⟩,⟨Z582,(R u32 (R u27 Z1399 27) 32),Z2375,Z3317⟩,⟨(R u71 Z742 71),(R Z1734 u33 33),(R Z2591 u122 122),Z3510⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3821,(R Z164 u3 3),(R Z164 u3 3)⟩,Z974,(R Z2060 u103 103),Z2824⟩,⟨⟨Z453,Z4134,Z453,Z453⟩,(R u32 Z1191 32),(R Z2273 u124 124),(R u121 Z3144 121)⟩,⟨Z628,(R (R Z1471 u30 30) u61 61),Z2412,Z3339⟩,⟨Z773,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2646,Z3572⟩⟩,⟨⟨⟨Z288,Z3873,Z288,Z288⟩,Z1018,Z2161,Z2881⟩,⟨Z482,(R u121 Z1270 121),Z2325,Z3211⟩,⟨Z670,(R u32 Z1555 32),Z2459,Z3397⟩,⟨(R Z809 u96 96),Z1866,Z2680,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,Z880,(R u101 Z1933 101),(R u22 Z2766 22)⟩,⟨⟨(R u71 Z365 71),(R (R Z3957 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u22 Z1095 22),Z2218,Z2910⟩,⟨(R (R Z544 u67 67) u91 91),(R u27 Z1347 27),Z2361,Z3278⟩,⟨Z705,(R u32 (R Z1627 u30 30) 32),(R u121 Z2523 121),Z3458⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,(R u27 Z928 27),Z2029,(R Z2802 u86 86)⟩,⟨⟨(R u65 Z428 65),Z4030,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1165 71),(R Z2248 u60 60),(R u58 (R u57 Z2954 57) 58)⟩,⟨Z593,(R u32 Z1406 32),Z2382,Z3321⟩,⟨(R u71 Z749 71),Z1750,Z2601,Z3517⟩⟩,⟨⟨⟨Z184,Z3825,Z184,Z184⟩,Z991,(R u121 Z2102 121),Z2834⟩,⟨⟨Z465,(R (R Z4144 u60 60) u124 124),Z465,Z465⟩,(R u32 (R u22 Z1196 22) 32),(R u37 Z2278 37),(R (R Z3182 u30 30) u61 61)⟩,⟨Z635,Z1495,Z2427,Z3353⟩,⟨(R u32 Z777 32),Z1831,Z2651,Z3578⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3878,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1022,(R Z2168 u122 122),Z2885⟩,⟨Z486,(R Z1282 u91 91),Z2333,Z3239⟩,⟨(R Z677 u30 30),(R u32 (R u27 Z1559 27) 32),Z2463,Z3424⟩,⟨(R u1 Z817 1),Z1870,Z2689,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,Z894,(R u101 Z1938 101),(R u22 Z2771 22)⟩,⟨⟨(R u71 Z370 71),Z3981,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R u22 Z1101 22) u30 30),Z2222,(R u121 Z2937 121)⟩,⟨Z550,(R (R u27 (R Z1364 u25 25) 27) u59 59),Z2367,(R Z3285 u60 60)⟩,⟨(R u7 Z720 7),(R u32 Z1631 32),Z2541,Z3477⟩⟩,⟨⟨⟨Z155,Z3780,Z155,Z155⟩,Z944,(R Z2034 u39 39),Z2807⟩,⟨⟨Z440,Z4057,Z440,Z440⟩,(R u71 Z1172 71),Z2254,(R u121 Z3037 121)⟩,⟨Z597,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2389,Z3326⟩,⟨Z759,Z1755,(R (R Z2618 u49 49) u59 59),Z3530⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3829,(R Z188 u67 67),(R Z188 u67 67)⟩,Z996,Z2117,Z2843⟩,⟨⟨Z472,(R (R Z4159 u60 60) u124 124),Z472,Z472⟩,(R u32 Z1202 32),(R u101 Z2307 101),Z3199⟩,⟨Z644,Z1532,Z2435,Z3382⟩,⟨Z791,Z1845,Z2659,Z3593⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3883,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u22 Z1030 22),(R (R Z2191 u41 41) u59 59),Z2889⟩,⟨Z497,Z1319,Z2341,Z3257⟩,⟨Z684,(R u27 Z1565 27),Z2474,Z3433⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),Z2700,Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
