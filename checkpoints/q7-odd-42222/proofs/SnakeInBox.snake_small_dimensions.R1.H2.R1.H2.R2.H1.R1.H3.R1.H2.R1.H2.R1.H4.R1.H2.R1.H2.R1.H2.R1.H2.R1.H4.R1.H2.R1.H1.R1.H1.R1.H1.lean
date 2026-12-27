import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2366294 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 140200686117039) (lf 3277151) (lf 9518817198302440767492)) (node (lf 10268876947) (lf 1695943) (lf 1491011) (lf 10268876947)) (node (lf 123705863954589) (lf 123709890928797) (lf 123705863954589) (lf 123705863954589)) (node (lf 1499315) (lf 1859763) (lf 1499315) (lf 1499315))) (node (node (lf 13221666949) (lf 565315) (lf 10201653272) (lf 13221666949)) (node (lf 118207768879251) (lf 186922681532436) (lf 138550948364346) (lf 118207768879251)) (node (lf 15235113123) (lf 1843297) (lf 15235113123) (lf 15235113123)) (node (lf 103366442385556) (lf 141304224653533) (lf 103366442385556) (lf 103366442385556))) (node (node (lf 6198790635083801870468) (lf 127008023060679) (lf 2080903) (lf 6198790635083801870468)) (node (lf 7969822190145161576584) (lf 119311441764505) (lf 1867976) (lf 7969822190145161576584)) (node (lf 127005875364007) (lf 129757741859012) (lf 127005875364007) (lf 127005875364007)) (node (lf 864792845495894168) (lf 141304224555201) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 11879456905) (lf 1794243) (lf 12483625018) (lf 11879456905)) (node (lf 103914386186381) (lf 14698569883) (lf 17047486560) (lf 103914386186381)) (node (lf 11068532865974057385996) (lf 9224444023324234498218) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 12953559227) (lf 3522845) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 1335431) (lf 140200551866551) (lf 3285391) (lf 1335431)) (node (lf 10537345173) (lf 123709085524113) (lf 1695926) (lf 10537345173)) (node (lf 123705863938193) (lf 139103053717709) (lf 123705863938193) (lf 123705863938193)) (node (lf 12550856883) (lf 16980599019) (lf 12550856883) (lf 12550856883))) (node (node (lf 188423) (lf 1859779) (lf 1491079) (lf 188423)) (node (lf 100615985488019) (lf 121510599237829) (lf 15436611648) (lf 100615985488019)) (node (lf 15369281699) (lf 8302034753247350751392) (lf 15369281699) (lf 15369281699)) (node (lf 855785096552530086) (lf 1153060609606779068) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 86321394720901) (lf 114912455614661) (lf 15302066200) (lf 86321394720901)) (node (lf 102815008792731) (lf 123709622493385) (lf 1884367) (lf 102815008792731)) (node (lf 92919941079177) (lf 131407143526599) (lf 92919941079177) (lf 92919941079177)) (node (lf 9224227824150620029098) (lf 3514795) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 7674638256168252833928) (lf 6241755205) (lf 1638568) (lf 7674638256168252833928)) (node (lf 8117414157133615890572) (lf 68725718605909) (lf 16913318012) (lf 8117414157133615890572)) (node (lf 12819243183) (lf 139104127590605) (lf 12819243183) (lf 12819243183)) (node (lf 16980123837) (lf 3350935) (lf 16980123837) (lf 16980123837)))) (node (node (node (lf 873787397950718084) (lf 9371810785588751483038) (lf 3219847) (lf 873787397950718084)) (node (lf 10537312389) (lf 14295916691) (lf 1867958) (lf 10537312389)) (node (lf 8265006124671624741008) (lf 8265136760400524181660) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12416606373) (lf 17114816731) (lf 12416606373) (lf 12416606373))) (node (node (lf 1630343) (lf 125907840344261) (lf 1695879) (lf 1630343)) (node (lf 1253401) (lf 990909030104334484) (lf 1753283) (lf 1253401)) (node (lf 15369281669) (lf 15504023779) (lf 15369281669) (lf 15369281669)) (node (lf 855784546461073558) (lf 1153061709118554334) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 1302673) (lf 119311039013061) (lf 12215091228) (lf 1302673)) (node (lf 981871590655615122) (lf 1008925627905540248) (lf 17047388244) (lf 981871590655615122)) (node (lf 828759099802173576) (lf 130857387475110) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 4362575931) (lf 3211535) (lf 4362575931) (lf 4362575931))) (node (node (lf 14161191059) (lf 15906480325) (lf 1753256) (lf 14161191059)) (node (lf 12819095703) (lf 68725718556701) (lf 12819095703) (lf 12819095703)) (node (lf 16040452267) (lf 140203773452463) (lf 16040452267) (lf 16040452267)) (node (lf 1564735) (lf 3522881) (lf 1564735) (lf 1564735)))) (node (node (node (lf 11074084997) (lf 1441187619047702560) (lf 3441021) (lf 11074084997)) (node (lf 7822122132367603810436) (lf 8043744303020015894674) (lf 13423296570) (lf 7822122132367603810436)) (node (lf 12013838499) (lf 140202833862871) (lf 12013838499) (lf 12013838499)) (node (lf 103366442500260) (lf 208915598770268) (lf 103366442500260) (lf 103366442500260))) (node (node (lf 92919001391241) (lf 125908377247941) (lf 1867911) (lf 92919001391241)) (node (lf 119307280507029) (lf 999917878962077846) (lf 16913031292) (lf 119307280507029)) (node (lf 100617059377319) (lf 15504007331) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115288719529) (lf 1148555359906676926) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 927837191354318982) (lf 972891882211819656) (lf 15436316700) (lf 927837191354318982)) (node (lf 85837127663781805736280084) (lf 14832853203) (lf 16913186940) (lf 85837127663781805736280084)) (node (lf 128654538793122) (lf 16040943843) (lf 128654538793122) (lf 128654538793122)) (node (lf 4362575901) (lf 3424537) (lf 4362575901) (lf 4362575901))) (node (node (lf 1220629) (lf 663631) (lf 16912810108) (lf 1220629)) (node (lf 53330676293661) (lf 121510733455517) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362477585) (lf 2056419) (lf 4362477585) (lf 4362477585)) (node (lf 106115691405495) (lf 3195211) (lf 106115691405495) (lf 106115691405495))))) (node (node (node (node (lf 1204357) (lf 140200686117023) (lf 3408225) (lf 1204357)) (node (lf 117108257235091) (lf 1827023) (lf 1597622) (lf 117108257235091)) (node (lf 106113677910169) (lf 139103322218701) (lf 106113677910169) (lf 106113677910169)) (node (lf 1532083) (lf 1728691) (lf 1532083) (lf 1532083))) (node (node (lf 13221798021) (lf 1614019) (lf 1376263) (lf 13221798021)) (node (lf 100615985504407) (lf 1531274456545656852) (lf 13087801408) (lf 100615985504407)) (node (lf 8338730055520019054755) (lf 1585320401457348640) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015777091751) (lf 141304224522429) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 7379382255801213173892) (lf 7896134315035445444742) (lf 11275534360) (lf 7379382255801213173892)) (node (lf 7969822190145161560200) (lf 123709622509769) (lf 1884360) (lf 7969822190145161560200)) (node (lf 6715398561535624495238) (lf 129757741858980) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1531963) (lf 141304157438144) (lf 1531963) (lf 1531963))) (node (node (lf 14026940553) (lf 1925315) (lf 12886278208) (lf 14026940553)) (node (lf 121508719730843) (lf 16846119067) (lf 1884388) (lf 121508719730843)) (node (lf 1433647) (lf 1941613) (lf 1433647) (lf 1433647)) (node (lf 12685107357) (lf 3522861) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 1335443) (lf 140200551833775) (lf 3408241) (lf 1335443)) (node (lf 10268876933) (lf 941365585509941392) (lf 14228570196) (lf 10268876933)) (node (lf 106113677861009) (lf 121510330736797) (lf 106113677861009) (lf 106113677861009)) (node (lf 12282388643) (lf 16980599003) (lf 12282388643) (lf 12282388643))) (node (node (lf 1122439) (lf 1613893) (lf 12886007872) (lf 1122439)) (node (lf 118209782145171) (lf 990910679573217476) (lf 17047224384) (lf 118209782145171)) (node (lf 11342749829) (lf 9445746397716005191840) (lf 11342749829) (lf 11342749829)) (node (lf 855785096552530070) (lf 1139548160517701820) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 112160656171140) (lf 119310502125765) (lf 15436283928) (lf 112160656171140)) (node (lf 102814874558611) (lf 123709622493337) (lf 2080975) (lf 102814874558611)) (node (lf 828759099802173604) (lf 130857387704518) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 9224227824150620029082) (lf 3547567) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 1812127763) (lf 5167947789) (lf 1376335) (lf 1812127763)) (node (lf 6375858207) (lf 53332555767837) (lf 2080998) (lf 6375858207)) (node (lf 16040468655) (lf 130307833233612) (lf 16040468655) (lf 16040468655)) (node (lf 139101174472861) (lf 3408193) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 4630585349) (lf 1581121) (lf 3375485) (lf 4630585349)) (node (lf 117108525670533) (lf 14698602707) (lf 1884342) (lf 117108525670533)) (node (lf 8265006124671490523280) (lf 1826911) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12685090981) (lf 17114816699) (lf 12685090981) (lf 12685090981))) (node (node (lf 1188959098322862084) (lf 125908377215173) (lf 14228185172) (lf 1188959098322862084)) (node (lf 1261025489527685140) (lf 999917878962176198) (lf 1867971) (lf 1261025489527685140)) (node (lf 1026913085091496068) (lf 15772459235) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953526455) (lf 1153061709118554302) (lf 12953526455) (lf 12953526455))) (node (node (lf 1433745) (lf 119310502109321) (lf 13423050780) (lf 1433745)) (node (lf 981886983952621714) (lf 1008925627771322520) (lf 15034138720) (lf 981886983952621714)) (node (lf 828759099802157192) (lf 1071983720075411622) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 35738222026781) (lf 3260687) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10403111059) (lf 13758931085) (lf 15033761888) (lf 10403111059)) (node (lf 1318945) (lf 123709890978005) (lf 1318945) (lf 1318945)) (node (lf 12819226791) (lf 1076488969238724782) (lf 12819226791) (lf 12819226791)) (node (lf 35738356244527) (lf 3547567) (lf 35738356244527) (lf 35738356244527)))) (node (node (node (lf 13221568645) (lf 1441187618913386528) (lf 3506557) (lf 13221568645)) (node (lf 1237015) (lf 1744981) (lf 14362820666) (lf 1237015)) (node (lf 15235063971) (lf 140202833862815) (lf 15235063971) (lf 15235063971)) (node (lf 103366442500244) (lf 208915598770236) (lf 103366442500244) (lf 103366442500244))) (node (node (lf 110511187435657) (lf 125908377182341) (lf 1884167) (lf 110511187435657)) (node (lf 6789122479188201341064) (lf 999917328870719638) (lf 2080963) (lf 6789122479188201341064)) (node (lf 127005338443943) (lf 15772442787) (lf 127005338443943) (lf 127005338443943)) (node (lf 101717107875993) (lf 141304359002337) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1140957193) (lf 12175328519692063703106) (lf 138548935098396) (lf 1140957193)) (node (lf 85837127663781805736280076) (lf 16846135515) (lf 15302656096) (lf 85837127663781805736280076)) (node (lf 128655344124075) (lf 16846282987) (lf 128655344124075) (lf 128655344124075)) (node (lf 8389140541) (lf 3522841) (lf 8389140541) (lf 8389140541))) (node (node (lf 46730922074131) (lf 778319) (lf 2080936) (lf 46730922074131)) (node (lf 35736342700049) (lf 139103053766813) (lf 35736342700049) (lf 35736342700049)) (node (lf 532529) (lf 2056403) (lf 532529) (lf 532529)) (node (lf 106115691372719) (lf 3391829) (lf 106115691372719) (lf 106115691372719))))) (node (node (node (node (lf 1335429) (lf 105015911309487) (lf 3490145) (lf 1335429)) (node (lf 10537312403) (lf 1958095) (lf 1638582) (lf 10537312403)) (node (lf 123705863954585) (lf 123709890863261) (lf 123705863954585) (lf 123705863954585)) (node (lf 1466531) (lf 137454121795762) (lf 1466531) (lf 1466531))) (node (node (lf 7231862348606289805445) (lf 1630403) (lf 1376391) (lf 7231862348606289805445)) (node (lf 118208171548823) (lf 119311307530437) (lf 13893107776) (lf 118208171548823)) (node (lf 11342749859) (lf 1585320401323032608) (lf 11342749859) (lf 11342749859)) (node (lf 105015777091735) (lf 1153060609606910172) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 7379454317793767399558) (lf 8486430125394151096454) (lf 12215058456) (lf 7379454317793767399558)) (node (lf 1269787) (lf 123709622509721) (lf 16913072252) (lf 1269787)) (node (lf 8486322024707295297670) (lf 125909249589412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1414163272302936090) (lf 3195139) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 11879587985) (lf 1925339) (lf 1376323) (lf 11879587985)) (node (lf 121508719763613) (lf 9224371956933029675162) (lf 16913301628) (lf 121508719763613)) (node (lf 4228259887) (lf 1024109) (lf 4228259887) (lf 4228259887)) (node (lf 16980091067) (lf 3359035) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 1597587) (lf 140200551833759) (lf 3449251) (lf 1597587)) (node (lf 117108257235077) (lf 14430150867) (lf 1753270) (lf 117108257235077)) (node (lf 123705863905425) (lf 139103053717661) (lf 123705863905425) (lf 123705863905425)) (node (lf 12282388627) (lf 16980598971) (lf 12282388627) (lf 12282388627))) (node (node (lf 1237127) (lf 1459208065340948484) (lf 1597575) (lf 1237127)) (node (lf 6715326495144419672198) (lf 990910679573217428) (lf 1638595) (lf 6715326495144419672198)) (node (lf 15369314469) (lf 9445746397716005126304) (lf 15369314469) (lf 15369314469)) (node (lf 828762948696850582) (lf 1153060608667254972) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 253969) (lf 110514274869385) (lf 17046896664) (lf 253969)) (node (lf 120407060603027) (lf 119311307448473) (lf 15302557780) (lf 120407060603027)) (node (lf 792726454291169416) (lf 130857387704486) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9224227823600260169882) (lf 3326217) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 10134659219) (lf 14027432133) (lf 1695912) (lf 10134659219)) (node (lf 12819112095) (lf 68725987057693) (lf 17047715964) (lf 12819112095)) (node (lf 11745452199) (lf 138554371817676) (lf 11745452199) (lf 11745452199)) (node (lf 16980091037) (lf 3440961) (lf 16980091037) (lf 16980091037)))) (node (node (node (lf 2483134469) (lf 11806208975238779502624) (lf 3391869) (lf 2483134469)) (node (lf 14295474325) (lf 14430134419) (lf 16912924796) (lf 14295474325)) (node (lf 11208532131) (lf 1576312102422429726) (lf 11208532131) (lf 11208532131)) (node (lf 12685090965) (lf 16846250171) (lf 12685090965) (lf 12685090965))) (node (node (lf 92919001325701) (lf 117111478853765) (lf 1753095) (lf 92919001325701)) (node (lf 1261025489527685128) (lf 999917878962176150) (lf 1884227) (lf 1261025489527685128)) (node (lf 100616656707747) (lf 15369789603) (lf 100616656707747) (lf 100616656707747)) (node (lf 12416639145) (lf 1153061709118423230) (lf 12416639145) (lf 12416639145))) (node (node (lf 1302663) (lf 972891882211819716) (lf 14362574876) (lf 1302663)) (node (lf 1286173) (lf 6376087579) (lf 1867990) (lf 1286173)) (node (lf 3959775267) (lf 16040960235) (lf 3959775267) (lf 3959775267)) (node (lf 68723839311931) (lf 3162391) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 14161240211) (lf 15906611405) (lf 1867944) (lf 14161240211)) (node (lf 35736342749209) (lf 139103322218715) (lf 35736342749209) (lf 35736342749209)) (node (lf 16040452263) (lf 663601) (lf 16040452263) (lf 16040452263)) (node (lf 35738356244511) (lf 3178821) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 13221601413) (lf 106115691421873) (lf 3539325) (lf 13221601413)) (node (lf 1252017190627065862) (lf 186923151433796) (lf 15302344762) (lf 1252017190627065862)) (node (lf 11476983971) (lf 140202699612375) (lf 11476983971) (lf 11476983971)) (node (lf 101167016476820) (lf 208915598639164) (lf 101167016476820) (lf 101167016476820))) (node (node (lf 110512261177481) (lf 7822338331541218279556) (lf 1884295) (lf 110512261177481)) (node (lf 7969822190145161576596) (lf 123709622509781) (lf 14228717652) (lf 7969822190145161576596)) (node (lf 127005875314855) (lf 8634112179769926238370) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953526441) (lf 141304359002305) (lf 12953526441) (lf 12953526441))) (node (node (lf 11879456909) (lf 1679555) (lf 17046929436) (lf 11879456909)) (node (lf 103914654638235) (lf 14832853147) (lf 15436873824) (lf 103914654638235)) (node (lf 3288686605) (lf 16040943787) (lf 3288686605) (lf 3288686605)) (node (lf 68723839311901) (lf 3391773) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 46731190542357) (lf 909391) (lf 12483739706) (lf 46731190542357)) (node (lf 53330676293657) (lf 123709890928845) (lf 53330676293657) (lf 53330676293657)) (node (lf 106114751783081) (lf 2056371) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115691372703) (lf 3424597) (lf 106115691372703) (lf 106115691372703))))) (node (node (node (node (lf 1597573) (lf 105015911309471) (lf 3514795) (lf 1597573)) (node (lf 14295408787) (lf 123709085556881) (lf 1491023) (lf 14295408787)) (node (lf 88521223381137) (lf 139103322218653) (lf 88521223381137) (lf 88521223381137)) (node (lf 1466515) (lf 17114833147) (lf 1466515) (lf 1466515))) (node (node (lf 73735) (lf 1728707) (lf 1490951) (lf 73735)) (node (lf 118209782161559) (lf 121510330785989) (lf 15302393920) (lf 118209782161559)) (node (lf 125905424130211) (lf 141302345490653) (lf 125905424130211) (lf 125905424130211)) (node (lf 105015642742935) (lf 1153060609606910140) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 9887797112474236461060) (lf 8486466157489704943750) (lf 13087473688) (lf 9887797112474236461060)) (node (lf 87421711769747) (lf 119311441666201) (lf 1884239) (lf 87421711769747)) (node (lf 97318121824421) (lf 1062975421309026468) (lf 97318121824421) (lf 97318121824421)) (node (lf 105016045559979) (lf 3416479) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 14027071633) (lf 1053962173398220994) (lf 1597608) (lf 14027071633)) (node (lf 8117288054694580748428) (lf 1810525) (lf 2080996) (lf 8117288054694580748428)) (node (lf 11879702695) (lf 139104127639781) (lf 11879702695) (lf 11879702695)) (node (lf 12953559197) (lf 3277119) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 1597603) (lf 7084410014100092207262) (lf 3187075) (lf 1597603)) (node (lf 14295441557) (lf 14698586323) (lf 15033876576) (lf 14295441557)) (node (lf 8265006124671624773784) (lf 139103053652125) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12550824083) (lf 17114816747) (lf 12550824083) (lf 12550824083))) (node (node (lf 1368199) (lf 117111747322053) (lf 1638535) (lf 1368199)) (node (lf 7895918115861830975622) (lf 972894631594852500) (lf 14228676692) (lf 7895918115861830975622)) (node (lf 125905424130181) (lf 9445746397715736690848) (lf 125905424130181) (lf 125905424130181)) (node (lf 855785096552431766) (lf 141304358887615) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 9961593105864873607174) (lf 119310502125705) (lf 11275567132) (lf 9961593105864873607174)) (node (lf 120409073885339) (lf 1008925627905638600) (lf 15436775508) (lf 120409073885339)) (node (lf 828755251310133384) (lf 127008761233574) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1548349) (lf 3195149) (lf 1548349) (lf 1548349))) (node (node (lf 10403094675) (lf 14832738501) (lf 14228455508) (lf 10403094675)) (node (lf 10671579287) (lf 68725718556749) (lf 10671579287) (lf 10671579287)) (node (lf 12819226795) (lf 140203773485287) (lf 12819226795) (lf 12819226795)) (node (lf 1135012671898730652) (lf 3506497) (lf 1135012671898730652) (lf 1135012671898730652)))) (node (node (node (lf 10000343173) (lf 1441187619047702576) (lf 3416479) (lf 10000343173)) (node (lf 14295408773) (lf 14698569875) (lf 2080950) (lf 14295408773)) (node (lf 11476967587) (lf 140202833862875) (lf 11476967587) (lf 11476967587)) (node (lf 12684927125) (lf 16846119099) (lf 12684927125) (lf 12684927125))) (node (node (lf 110512261111941) (lf 125907571875973) (lf 1753223) (lf 110512261111941)) (node (lf 1261025489527668744) (lf 972895731106496662) (lf 1884355) (lf 1261025489527668744)) (node (lf 127004935774371) (lf 15772475619) (lf 127004935774371) (lf 127004935774371)) (node (lf 12416639129) (lf 1153061708313116862) (lf 12416639129) (lf 12416639129))) (node (node (lf 1433759) (lf 972888033719779464) (lf 15302098972) (lf 1433759)) (node (lf 85835946946058649289785356) (lf 14967087323) (lf 1884374) (lf 85835946946058649289785356)) (node (lf 7181131819) (lf 15906726059) (lf 7181131819) (lf 7181131819)) (node (lf 68723570860061) (lf 3408153) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 7748434236364146507923) (lf 15906480269) (lf 1884328) (lf 7748434236364146507923)) (node (lf 35736342732825) (lf 139103053766869) (lf 35736342732825) (lf 35736342732825)) (node (lf 16040583343) (lf 1657385143260282928) (lf 16040583343) (lf 16040583343)) (node (lf 1432179320012783646) (lf 3342661) (lf 1432179320012783646) (lf 1432179320012783646)))) (node (node (node (lf 11074183301) (lf 106115691421857) (lf 3383707) (lf 11074183301)) (node (lf 100615582834835) (lf 186923151433748) (lf 15436562490) (lf 100615582834835)) (node (lf 15235080355) (lf 8265145767599913156766) (lf 15235080355) (lf 15235080355)) (node (lf 103366039732372) (lf 1711436585126035516) (lf 103366039732372) (lf 103366039732372))) (node (node (lf 110512261243017) (lf 8412634141899923931268) (lf 16912539772) (lf 110512261243017)) (node (lf 7969822186296669536392) (lf 119311441764553) (lf 15034024032) (lf 7969822186296669536392)) (node (lf 127005875298467) (lf 125909316706469) (lf 127005875298467) (lf 127005875298467)) (node (lf 12416524441) (lf 141304358772929) (lf 12416524441) (lf 12416524441))) (node (node (lf 10805715081) (lf 1794253) (lf 1491112) (lf 10805715081)) (node (lf 121506572230805) (lf 16846151899) (lf 138553498501216) (lf 121506572230805)) (node (lf 11068532865974057386020) (lf 15772442795) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 8389107741) (lf 3440925) (lf 8389107741) (lf 8389107741))) (node (node (lf 46730922074117) (lf 1712335) (lf 12886392896) (lf 46730922074117)) (node (lf 88521357631641) (lf 139103322218709) (lf 88521357631641) (lf 88521357631641)) (node (lf 106114751733905) (lf 1859795) (lf 106114751733905) (lf 106114751733905)) (node (lf 140200686117047) (lf 3490133) (lf 140200686117047) (lf 140200686117047))))))
set_option maxRecDepth 65536 in
private def p2366294 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162131c2630021 0x83a080c1090202 0xfea029c05100a6 0xf2c1f84109882e) (w 0x13be20683ec87e3 0xfac278c4170829 0x13d620b83ea89e7 0x67a1e4c3c907fd)) (q (w 0x43402c43ff812a 0x13e6178839c89ef 0x2b2159c28d0565 0xd32056c0ef00e6) (w 0xe341c244fb8662 0xbac07c832289fb 0x61c043819a89ff 0x140e14682b68a03))) (q (q (w 0xc8c20a84170805 0xfbc2038404882b 0x3c405743238646 0xfe21f7c1a9035a) (w 0x13c12d83d10822 0xfe619d838484b7 0x53a1eac40f07a9 0x1da202c1bf025a)) (q (w 0x20c00844078522 0x103e25780108107 0xf72257c1830331 0x2040cd44f589ea) (w 0x20c1574505830e 0x662041c37f066a 0x4940cc4507830a 0x5f60be80588a13)))) (q (q (q (w 0x1621f0c3cb07c1 0x5a60b4850b81da 0x44111822504ad 0x4d40c581ac8a1b) (w 0x144611983448a1f 0x732289c241056d 0xe1c1d245158726 0x146609e814e8a2f)) (q (w 0x11c21eec41707b9 0xd0220bc4770482 0x49c0a7451b8662 0x147e09c80588a3b) (w 0x14861c4838b04cd 0x6aa291c0850335 0xc641da45258412 0xa82294c3bb0a4f))) (q (q (w 0x86c1f583c707f6 0xfee096819c878f 0xd02295c1d10941 0x81c0e5452d8466) (w 0x10341fe42078192 0x44a297c41907fb 0xea2087c10f00a2 0x4f41a7411383d2)) (q (w 0xcc422a84510482 0x115c227845908a6 0x4bc11d834488a7 0x14c6198851088af) (w 0x53a299c28f0561 0x10241f34535825e 0x7de02781f707a6 0x3421f3c1e1095d))))) (q (q (q (q (w 0x14ca16ec06f05ba 0x13cc10b44af85ee 0x9041a742178736 0x29c0d644f38662) (w 0x13de08284f68a67 0xd14138801b0479 0x115c097814f0686 0x85427783d88037)) (q (w 0x6a404d81f10166 0x8dc1a24215835a 0x14de07780d289df 0xd0a29cc1350351) (w 0x29c0d5453b86f2 0x14fe0bd821a8a7b 0x6b229bc0730a6d 0x9cc1a345418156))) (q (q (w 0x4b40de81988a87 0x151e09e81a88a8b 0x139c1b4812d0a75 0xe1c25d84cb0a42) (w 0x13a265c38708f6 0xf2c1ed43d187a2 0xf6620683d88797 0xa7a1edc13507dd)) (q (w 0xfc12b440d8a5e 0x6ac0b9850a8a43 0xafc1564173835a 0x5640e6450b851a) (w 0x14ee0ec845c8a5f 0xe722a4c1bd0341 0xce41c2454b85da 0x153e1ae81588a9b)))) (q (q (q (w 0x14d22a8c13d09e5 0xa241974037806e 0x82c10680588513 0x6a409e8372865f) (w 0xed4142837d06b6 0x5fc0be435b876e 0x7f40fd805882fb 0x6a4051851e83f7)) (q (w 0x28415a40a38356 0xdf620483d283fb 0x6c21dbc40d0739 0xed21e9c02d005e) (w 0x6aa16bc2db05ae 0x1940b442db8156 0xf9620f83e482d3 0xee2000c3c50001))) (q (q (w 0xdf402743c58726 0xdf61208520809f 0x2b2204c2410695 0x37c16e40ad805a) (w 0xb760b8854e81bf 0x90a122c2250489 0x8941234243844a 0xa0e141831e848f)) (q (w 0x8fa18fc2290679 0x89c14c423f8446 0x51601781448533 0xdca0a1c02f0285) (w 0xb4057433d850a 0x9fe13f828a815f 0x10a022c02b0089 0xac02040438056)))))) (q (q (q (q (q (w 0x106111823c8057 0x27211ec2090789 0x9c019409d8052 0xa2e13d83148067) (w 0x1012110c2210459 0x8a4041422d807e 0x6e003801a8107 0xf8a051c1bb0145)) (q (w 0x10441e7431587e6 0x6208800086e7 0x421e2c3e90799 0x88c00842298452) (w 0x97612e80108447 0x42113c2270021 0x9840084225844a 0xf36256801084c3))) (q (q (w 0x421e7c4670021 0x12cc00843e38976 0xfce25b801087d3 0x42202c4b10021) (w 0x120c00844118946 0x111e2238010883f 0x99a008c4b90021 0x1c133400d801a)) (q (w 0x3e0078266800f 0x912133c42d04cd 0xa0412142458502 0x91e14082468487) (w 0x99a112c0310449 0x10bc1e642678862 0xf3e21283ce879b 0xfa21f1c44107c5)))) (q (q (q (w 0x10f41f943e98872 0x101621b840487e7 0x1042207c433081d 0x10a420f44118856) (w 0x10862108446883f 0xac2008c43f0021 0x9c4158442b8446 0x82428a442d84ea)) (q (w 0xccc1c2442f8312 0x10ce1cb82e48863 0x10221bc36f0695 0x1061a2834304e2) (w 0x104221cc1870a45 0x10fe007800d000e 0xa7a220c11b0709 0x424223c07d05d6))) (q (q (w 0x1c006841e88cf 0x2ba241c489001e 0x6b407884a380da 0x129421f44ad8352) (w 0x12960f683a8887f 0x12c61c483670755 0xf3a118c2310681 0x11b4003800f001a)) (q (w 0xa7c13482a08683 0x89c114838484d3 0xef41e084e08967 0x6840c081c08783) (w 0x6cc0cd44b7833e 0x9c05a44b98302 0x3e410c40278052 0x6cc0cc402983a6))))) (q (q (q (q (w 0x119c1f540b58302 0xea2233c0f70436 0x7fc0d444bb8996 0xe12270c1810366) (w 0x60423885158526 0xeac1b4834108be 0x5ec233451f8962 0x147c0e781ed089e)) (q (w 0x11ec26583bb08e6 0x11e423a84770662 0x118c1de847a8a3f 0xcaa28fc4790a3e) (w 0x11cc18b84710586 0xda4227834108ce 0xea41d281ed06ce 0x5ec0e8847b0996))) (q (q (w 0xe2c1b483408657 0x7a408983ad0962 0x11a423a832b08c6 0x11bc22184790a3e) (w 0xd941cd432b88c2 0x119e1988342875b 0x13e228fc187083d 0x13cc24c41d783ae)) (q (w 0x2141f94499893a 0x61c1c2449d88b2 0xa542894297852e 0x24420f44f98156) (w 0x24424e451388a2 0x5d40a1449d88b2 0x14861bf82ae82eb 0xd12159c3190565)))) (q (q (q (w 0x88a290c2330a42 0x562291c18b031a 0x32c0e54535823a 0x5b429a40cb831e) (w 0xbc420681d6831f 0x4b42a441d780fa 0x14d6198834e881b 0x15260c281b507b5)) (q (w 0xcf22a7c1e90a89 0xcdc1c2455382ee 0x155e14682aa8aab 0x15660c5813f0361) (w 0x156e00b801f029d 0x21cec4150739 0x86a000c07b00fe 0x5d4204407b81fa))) (q (q (w 0x68203fc33109e6 0x4f42304415837e 0x126c23e84998932 0x6ec28c455d893e) (w 0x141e09485068a33 0x14522a1c2770a85 0x8240f745158722 0x49c112834e8abf)) (q (w 0x15022b0c331025e 0xbb41ce4541831a 0x52c030814e873b 0x158e0c5822480c3) (w 0x159618b83910769 0x54a077c0ef015d 0x21c111403d807a 0x12a22b3c2ad0556))))))) (q (q (q (q (q (q (w 0x79c25c456982f6 0x60c0f281ca8ad7 0x614284456d871a 0x49409583e28a13) (w 0x15c609781528adf 0x6b2077c07301dd 0x62c29c4573827a 0xf6e0c583da8a73)) (q (w 0x15d60a5801902a1 0x4e609c820b0351 0x82e016802f0359 0x15de092812b044d) (w 0xa442bb83830339 0x6b407881a88af3 0xf6e00583da81e3 0xd140b383310289))) (q (q (w 0x5c2ad802102a6 0xd541b64145800a 0x184021814e82a7 0x18601882428087) (w 0xe9a0b3c20b07dd 0x5fc01e424386ce 0x5fe09e8534807b 0xaa1f7c233055d)) (q (w 0x4ac0ce457b80c6 0x9122bfc08b0afb 0xc412342458062 0x10de19b8436848f) (w 0xf6a118c3310461 0xdc00d43db8012 0xde10581728037 0xd420b9c00b0a91)))) (q (q (q (w 0x5ca140c281050a 0x33c21941738012 0xe541ab81cc850b 0x48c0b7821086a3) (w 0x7f20b7c0f10352 0x33c0e541fd852a 0x61428f40cf872e 0x10ce094819e8423)) (q (w 0x6840cc81850a25 0xc1e18384ba8a3f 0x12c41d583690905 0x9d41d444bb871a) (w 0x24c1574275874e 0x6f42844093846a 0x15ae04a856a8a93 0x66a2c0c1e50335))) (q (q (w 0x50a2c1c181036e 0xa441134143823a 0x160a2c2c1290262 0x13c41d64587811e) (w 0x4f414043ad87d6 0xa0624484c908da 0x10a142c2930509 0x10e19885610036)) (q (w 0x11b615580210559 0x162080c2810201 0xa0427b40598502 0xde14080368913) (w 0xcba051c2810145 0xa040b4432f8502 0x7ee14081fa82d3 0x32007c281001d))))) (q (q (q (q (w 0xa04003400d8502 0x5f6140817c800f 0x72a140c241086d 0xbc0d744c981de) (w 0x6241c2402d805a 0x4fc0b3402f8726 0x13de0c4852482cf 0x145a292c3350709)) (q (w 0x1c1f9451786d2 0x88a2c4c00d001e 0x162e133800d001e 0x101211cc23b0472) (w 0x1636003800d001e 0x146a28bc3030a2d 0x6342b1451b8456 0x163e14a83848ac7))) (q (q (w 0x158a2c8c38f0861 0xe0409e834f0aea 0xbec18784828aeb 0xdbc19b83528b27) (w 0xe1c1dd83b08b2b 0x156c0b480ba8b2f 0x4f40d781ad0aea 0xee20b4c0350376)) (q (w 0x41c061455b8506 0x4d428e403b8076 0x82c19780a28a3b 0x15d61c882388147) (w 0xfa2144c4890511 0x1226003800d001e 0x1622ccc10700b1 0x2f406180a50072)))) (q (q (q (w 0x17602e80e68b37 0x40e085810300b1 0xee2085c3930195 0x6b22cec391063a) (w 0x4f40b485350ac6 0xe4400741698376 0xa241974535871e 0xeec2cb852702ee)) (q (w 0xad41bd82b90062 0xc618c80a7058a 0x5de04380970965 0x6c20b3c00b02cd) (w 0xe72102c141040a 0x722144c0f903ba 0x166208ec1b1023a 0x41c05d40ff81fe))) (q (q (w 0x89c21540398072 0x2f402f8036820f 0x66205ec0a7017e 0xb8414c40bf83ca) (w 0xa6619983608363 0x27c0608067006d 0x95c11b850d0a46 0xfc0dd851d04b2)) (q (w 0x4f42b08518806f 0x5bc0e3812280cf 0x30609a8539066a 0x5be0988129079d) (w 0x5d20e3c18309f9 0x9661a7834b022a 0x8fa199c1830b01 0x8e4158401d803a)))))) (q (q (q (q (q (w 0x4a409883f286c3 0x3e40ee8218873b 0x7b421c851e8857 0x4ac20f44fd88a2) (w 0x7b421c8519824a 0x66227ec45109fa 0x67228ec1bf025a 0x20a28fc1870102)) (q (w 0x16141574083811a 0xd82046c2330a62 0xd861bd8397072a 0xa121cac3690755) (w 0x13d406c428585f6 0x66a1cbc1d90436 0xe5227ac181036a 0x60c05f4395861e))) (q (q (w 0x12540da8478817f 0x1f417583968a47 0x3ec1e8439781fa 0x5be096816e87a3) (w 0xf3c1c681170391 0x494008456188f2 0x46e08d82288023 0x1de05480c700ed)) (q (w 0x1012054c0790179 0x3d41e840c78122 0x13942a884c48453 0x3dc03e80b287a3) (w 0x126624c849e898b 0x50a108c1810421 0x9cc00e414382da 0x5b60f48548803b)))) (q (q (q (w 0x812139c3bb0a2d 0x7742a542058312 0x15260df857e8a2f 0xd12103c189040d) (w 0x63403b454b8662 0xdf6163837c80ef 0x28a0b3c18b02cd 0x4bc0a240a38376)) (q (w 0x4760c5811c825f 0x306093818b0181 0x49e003800f0965 0x6ba03ac0750361) (w 0x6aa0a2c1b5031e 0x1bc131418b836a 0x66c284802d003e 0x15b40da81450332))) (q (q (w 0xe340f281830392 0xd7c090831e828b 0x2ac00f84b2831f 0x6640cd8509005a) (w 0x15ca016c1b50316 0x6d42a341af836a 0x4609580108363 0xd7e04b80870841)) (q (w 0x14822a3c0230445 0xfca041c5110106 0x159a2a8c097010e 0xc2c1a0456388da) (w 0x15ce0f183fe8acf 0x15ca174c2e9076d 0x5c29043b78306 0x954031802b0032))))) (q (q (q (q (w 0x162a00bc23304ae 0x6623682ab045e 0x14841bc833502ed 0xae119812d068a) (w 0x18e0c081b70a79 0xaae24f81b108c1 0x96a1bcc1db0a55 0x86a12dc2e904d2)) (q (w 0x11a174c17b075a 0x560b0815f002a 0x11e177826b0539 0xca416180410981) (w 0x3c02c8305050e 0x1400481170242 0xee40b8835d05ba 0x33c0e4829b0632))) (q (q (w 0x260c181cb0192 0x45e26e81b108e5 0x60c0f88009091e 0x12419380e88013) (w 0x16411e83b30122 0x4740b182dd080a 0x134c07783d303ee 0x324004848d086a)) (q (w 0x72c0e180b10196 0x114c0c181f10392 0x3ec07a80f701e6 0x11ea004c2e901fa) (w 0x67a079c4eb0362 0x125a07ac0910262 0x7c4004811d81e6 0x78c22940098306)))) (q (q (q (w 0xba407b800902bf 0x241c9811c8013 0x12ca004c18303e2 0x76c00440918122) (w 0x102c278839a8013 0x76c0bd836506ee 0x26004827d04f2 0x55c0aa800104b5)) (q (w 0x58402380148003 0x3ec11483730002 0x10641fe841d062a 0x11f2000c1d50736) (w 0x3dc00040158012 0xe6c20e83f10436 0x60ea817b06ca 0x7d42438481084e))) (q (q (w 0xaaa00ac01503e6 0x2400a81f10302 0x11e24c849a8013 0x60426b81b108e1) (w 0x131c21d800081f7 0x4760c081b1096a 0x11ac23284230001 0x240f981f5023a)) (q (w 0x3ca000c1f1002a 0xe4c25040098302 0xbd42c64015870e 0x36617580d881e7) (w 0x7c429383bb0929 0x3ca08ec001002a 0xe9c1d481c906ae 0x13641dd81e504ea)))))))) (q (q (q (q (q (q (q (w 0x6c423c40f38306 0x5561ae8171067a 0x55e23c81b109d1 0x3cc293811d0776) (w 0x60c000801503e2 0x5860008494823b 0x67c06f84bb0921 0x33c06fc0c90a32)) (q (w 0x7942b684510216 0x111a0b1c1f10306 0x36606c83df07fa 0x4740b1807d091e) (w 0x5840f8856d018a 0x1bc00f856082c7 0x58c0e08333017e 0x7942b682130162))) (q (q (w 0x5840f880010306 0x1bc07e848e80df 0x5541d9406f823a 0x72405fc2130786) (w 0x2fc21741558306 0x5ec22d8397018a 0x7c426f815503c6 0xd0205fc1830002)) (q (w 0x11d41208395086e 0x113c067847708d2 0x3620aac1e50306 0x314239815500fa) (w 0x7940c1802d0ada 0x400a80bf03e2 0x31407e8472818b 0x7c405f81e5005a)))) (q (q (q (w 0x4740c18001002a 0x3bc0a28470802b 0x1bc00a84d90ada 0x157400081f10162) (w 0x1be18e8284802b 0x7c424a818102ad 0x111c08b40bf8002 0x31608484530302)) (q (w 0x67403c80b307ae 0x2ac25981ed0256 0x6d429c802d0136 0xf4c26585290316) (w 0x3409340d98302 0x3160628402823b 0x12420a2c3950921 0x5ac0a641558962))) (q (q (w 0x93c289833d023e 0xaec0cf82d30692 0x3340568519056a 0x1674149851505ca) (w 0x5140aa8483063a 0x354294845f0162 0xa04249411f83da 0x55e2c98485029b)) (q (w 0xd141b5411f823e 0xad415d82d30496 0x120c18e82e5015a 0x2c41d5814502aa) (w 0xe041c1819102ae 0x3540f684fd023e 0x152a056c52908be 0x124c248822b025a))))) (q (q (q (q (w 0x1f422f817b078e 0x123c07e80ad08a2 0x47e26585290536 0xd9c19885150239) (w 0x51623b8475072a 0x5560f684cb0756 0x11a420b843708ed 0x55418782fb023a)) (q (w 0x146c1e341558996 0xdd423b84750742 0xbac1898325076a 0x113c19584ff00fa) (w 0x11cc0aa810f018a 0xa6c10980b101b2 0xf4c26585290002 0x3160f8811f0302))) (q (q (w 0x60406280fd022d 0x132c29481c3023e 0x5605f801503e2 0x7c400a80fb0919) (w 0x2fe0f68306802b 0x562062c2670239 0xd740b881c70242 0x60c2b681c900ea)) (q (w 0xd54062407583da 0xea416b8275074e 0xb423c40d98766 0x13640e781610302) (w 0x3ee00a81f10002 0x116a087c31f0709 0xe4c1bc411783b2 0x126a07dc01501f6)))) (q (q (q (w 0x2fc079845503a6 0x2fe26583bb0a52 0x60c06780df08bd 0x73c08581f10ada) (w 0x11f40f8801501f6 0x11d40b7846681bf 0xf4c079c477028a 0x132c0c0802d0216)) (q (w 0x73c06f80fb03e2 0x1d42ad410b802a 0x33c103810b00eb 0x2fc26581cf0536) (w 0x7c4000801501f6 0x37c02380df0302 0x114a000c01503a2 0x54000804783b2))) (q (q (w 0x32406780748003 0x424b40158ada 0x600081f10012 0x6d4042856f0331) (w 0x260f6818109ea 0x1d604d83d90989 0x40bd8365042d 0x31a05fc495010b)) (q (w 0x6d427a81730872 0x82c0da8424818f 0x31e06384708193 0x662064c1810191) (w 0x148c23c84390022 0x13641e884e88023 0x2fe05f808508f2 0x164a067c0ed041d)))))) (q (q (q (q (q (w 0x12941d3849106ce 0x102206fc1ed0996 0x2b41988485075e 0x37c24684930922) (w 0x2b605f84cb0536 0x13d421c85090121 0x163a048c181036a 0x11d423b80f30662)) (q (w 0x60406480c70122 0x132c05881ed015a 0xa0a048c453017e 0x1ac06b40ad841a) (w 0xcc026805b013a 0xfd41fb83d5078a 0x131405b80130442 0x4241ec82a104d2))) (q (q (w 0x8641f583ed07ba 0x24403e80f70002 0xce19182188027 0x6ba026c013092d) (w 0x86427583ed00ea 0x604004845d01ee 0x2142768001009a 0x6009847b0026)) (q (w 0x52009c1290965 0x4200ac1810412 0x40c181cf03b6 0x2008c00106f2) (w 0x4408b804d83b6 0x53424140118002 0x12440378395090a 0x40e784cb091a)))) (q (q (q (w 0x11c000405b8022 0xb4079405b80b6 0x3641dd80cb002a 0xa6c02382090312) (w 0x16c104818907a6 0x40e780110996 0x440e8855c8023 0x5624b80118002)) (q (w 0x13b400a800908f5 0x429d8011009a 0xaf415940018022 0xac1c085108013) (w 0x560c682da8023 0xaf400480110489 0x6cc0d44009825a 0x4640d440118302))) (q (q (w 0xa3c069402b822a 0x6dc168402d8522 0xe12023c181033a 0x97c1c8823f067e) (w 0x51c0a48068809b 0x82c19781150266 0x14dc0c981ab035a 0x16e0c080e701d2)) (q (w 0xa0c16f8265021d 0x1be1e1835a80d7 0x1ba03ac39105c9 0x5440d3813d00d6) (w 0x2ac088806500be 0x494083840700ee 0x3fc08085790256 0x6740f680dd01ca))))) (q (q (q (q (w 0x6d427a81390192 0x19604a856b0302 0xe3c1c283590771 0x604203800d034a) (w 0x2461c78554810b 0x88a04ec2f90acd 0x89202ac05500ee 0x2de29881290262)) (q (w 0x2fe1da830d0785 0xafc14183c30761 0xc0418682af0ad6 0x6041c7838506b2) (w 0xac418582f9001a 0xb42063c0950522 0x2540718407013e 0xb42069c1810602))) (q (q (w 0xc0404a80d30b06 0xffc27a813281a7 0x34c055840701c6 0xa4415882af018e) (w 0x60404a80030016 0x14d42204003841a 0x2fe18080be818f 0x34e1e183590761)) (q (w 0x35e04a84f508e9 0x10c406cc29102dd 0xffc18580c501ae 0x27206bc2f90302) (w 0x35c04a84f5071e 0x2ac03580be81af 0x25403b84070006 0x38c180856b0302)))) (q (q (q (w 0x1ac069400381ae 0x101c1c780ab070a 0x82c02a8223001a 0x6040c980c70046) (w 0xbe4180830d0ad6 0xabc06b80e30616 0x2ac1414055812a 0x25403b8407010a)) (q (w 0xc2c17c83010302 0x1222042c0d701c6 0xe3c24440918122 0x6040da857c817f) (w 0x24c15f84d681a7 0x24e04a80d308d2 0x2fc1f983f90189 0xaa402a40bf8122))) (q (q (w 0x2141c7819d0006 0x24c05f800b001a 0x60417c830b0122 0x5fc04e4003812a) (w 0x1c007822507e6 0x6040018591001a 0x4a001c30b05f2 0x67410584d50262)) (q (w 0xdec148828d012a 0xec2009c1810006 0xd541e183b3015a 0x4c0c984d5068e) (w 0xdec14682a7018a 0xc2c06b800306fe 0x604186830105f2 0x8c08d40038ad6))))))) (q (q (q (q (q (q (w 0xedc01780cb07a6 0x6040f182090726 0x4e00180950562 0x89a02ac1b508e9) (w 0x3d41e980858252 0xe4c1db80cb0026 0x4e0c081e30412 0x24e11d81310689)) (q (w 0xdfc1bd82910966 0xc5c023409d8302 0x33420380750156 0x8ec1118239009a) (w 0xac415685910466 0xc0c08095013a 0xe12023c0550192 0x13615885910aea))) (q (q (w 0x16541a9817102b5 0x14c409f80610246 0x13414684d7066a 0x4c02383350252) (w 0xc0c0809500aa 0x16c03284748027 0x7411f825f04da 0x8c0cd81e30006)) (q (w 0x2540c08013033a 0xa9401d80ae803b 0x83419781ad051a 0x2c0158115018e) (w 0x4c1058095033a 0x17201dc22f0302 0x11e0d6815101de 0x38420381a700dd)))) (q (q (q (w 0x4f40a3806b00d2 0x94c1648251008e 0xab402c82bf059a 0x4e4032857900ee) (w 0x7401d81330a8e 0x7b410580030ad6 0x4c0ce80230336 0x13200ec0950302)) (q (w 0x4a419f85470522 0x2540ce8003003a 0x760c080130416 0x135201dc1310109) (w 0xac4148803b051a 0x6741058003003a 0xe04a81810026 0x4e1f584f10a2d))) (q (q (w 0xb540e2815d01b5 0x13c0fb84010516 0xf941e583e1004e 0x104c20e827b01d6) (w 0x3f40bc85170512 0x4c03d816505da 0xe341d4401d83ba 0x6040da83fa804f)) (q (w 0x13618b8596808f 0x13602685530ac9 0x13e1b281df073d 0x106c03e83c90545) (w 0x6202ac2f10732 0x18a00cc37f0676 0x28415b405b83fe 0xfc0a7405d852a))))) (q (q (q (q (w 0x63401c80a280cb 0xfca01cc1bb013e 0x141423b8549024a 0x1ae0db81810332) (w 0xe4092812b07e5 0x1ac22540398112 0x4b4271406b8002 0x130c01b84e280df)) (q (w 0x143c05c80a7048e 0x1bc0ce851f07e6 0x112c0db84770a92 0x12a40c0843d0002) (w 0x112c09a8214806f 0x10f403c808f02ee 0x138a037c1b50302 0x7642b4806f008e))) (q (q (w 0xc22c80f9070e 0x1be2548037099e 0xbc039818f085d 0x140414881ef09ee) (w 0x4b4092812b07e6 0x10aa017c1b50006 0x112c00ec01d0026 0x13a4017819d011e)) (q (w 0x12a40c081b500de 0xdc267800308b2 0x157c29c402f88ee 0x14742a4851f07e6) (w 0xca01bc181036e 0x13aa019c31303e2 0xf6c2a8402f805e 0x11c0968009006e)))) (q (q (q (w 0x137421e8477036a 0x262758003005e 0xe941b3804d0b11 0xbfc1dd838704e6) (w 0x13ac01784dd0012 0x1ac267400989c6 0xde0f784a90012 0x135a026c419009d)) (q (w 0x13ac01b820900c6 0x2426780010896 0xe423b40378952 0x60401b8089033a) (w 0x422581b709d6 0xde2548009099e 0xc6415c80310489 0xdc26b80a7058a))) (q (q (w 0x112c275802f09ba 0x12a400484cf0002 0x2402d84ea8013 0x9241268068805f) (w 0x7ec10e821f048a 0x138a018c1ab0a06 0x12c01880ab073a 0xabc156802304de)) (q (w 0x60421e84b9033a 0xa34004856b0366 0x7fc29c84768047 0x21c1f980090366) (w 0x8e01184eb012e 0x130a018c50908ed 0xc2011c023057e 0x2c002809903ce)))))) (q (q (q (q (q (w 0xbc01180090366 0x2e0ff84ea800b 0x6cc00f83f3002a 0x13a2018c0050012) (w 0xc405a81e903ae 0x133c0048005093a 0x16017844b0046 0x5400f802b07e5)) (q (w 0x1424f81f907ce 0x11da002c0090366 0x5401583f30256 0x140c081b3033a) (w 0x135c004800b0012 0x25c0d040058926 0x8cc16680828013 0xa3416082ac8017))) (q (q (w 0x7e01a8570802b 0x52011c0c90851 0xcc40024015811e 0xbe19b80048057) (w 0x12018c34b0009 0xd340024037869e 0x12e1a980048073 0x12027c13d0009)) (q (w 0xdbc00240698672 0x1be1b8800480d7 0x12039c2410009 0x4dc0024075827e) (w 0x1ee09d800480ef 0x1203ec1410009 0x14c4002408389e6 0x2762a68004810b)))) (q (q (q (w 0x12050c4670009 0x13e400240a38462 0x1fe03f80048157 0x12056c5590009) (w 0x10c00240b98812 0x2fe0b480048087 0x12063c37d0009 0x59c00240c989f6)) (q (w 0x33610280048197 0x12069c2590009 0x152c002406780ce 0x236046800481af) (w 0x1206dc17f0009 0x6bc00240dd8362 0x2de05b800481bf 0x49a002c0910009))) (q (q (w 0x97413082630422 0x9a048c023070e 0xafc00b402783ca 0x84400280db080a) (w 0x9741308225083e 0x420780b1044e 0x161f183cd0046 0x97200bc02300b1)) (q (w 0x8c11340598046 0x38e011850c81c3 0x88a072c02304c1 0x8c2bb40e98046) (w 0x3b6011817c81d7 0x2fa079c02302ed 0x8c2cd40bf8046 0x3ee011810281eb))))) (q (q (q (q (w 0x158a046c0230119 0x8c2a340fd8046 0xee011803a81ff 0xe12005c0230015) (w 0x6042474023851a 0x176039805c8203 0x2de05b80870119 0x134a031c1f100c5)) (q (w 0x13c2394103814e 0x41c08181ac820f 0x40e2478181036e 0x11c07880830945) (w 0x136c0da804f01be 0x40c2478473097e 0x1d427040f18202 0x6040da819c8203))) (q (q (w 0x41e03980368207 0x14b2051c3690145 0xb24078410986ce 0x43e1df80f08217) (w 0x3c2088c3bb01e1 0xb2c078411585fe 0x46618080f0822f 0x3c208dc30301e1)) (q (w 0xc64078411d85fa 0x48618b80f0823f 0x3c2093c31b01e1 0xaf40784133858a) (w 0x4de17980f0826b 0x3c209cc2f501e1 0x4340784105820a 0x3c619680f0821b)))) (q (q (q (w 0xb3a09dc3210621 0xb1c02e413d8642 0x4fe015852c80bb 0x4b4098808f0af5) (w 0x214046825704aa 0x23608580b70466 0x52a05bc12d0a3d 0x151406e804f043a)) (q (w 0xe120a0c181025a 0x3220a2c2e105c6 0x15040304147809e 0x320a4c0db009e) (w 0x4261198109095e 0x1020a5c1810709 0xac096822d0036 0x614277840e8037))) (q (q (w 0xc2020c381030e 0x46c1d2414d80c2 0x147c03b840e8237 0x4b40df84ef00ca) (w 0x6d424540658056 0x1c40a5848a829f 0x13bc26581ed0132 0x6640ce80650056)) (q (w 0x122a020c12d0082 0x1041b68355028e 0xd1413884bd029e 0x1334015812d0142) (w 0x27c033404188de 0x6fc05b4065817e 0x61422b83e280cf 0x6fc047819d0702))))))))) (q (q (q (q (q (q (q (w 0x125a038c067025a 0x6fc038801b009e 0x241f1407189ce 0x2628085090ade) (w 0x125c0da814109cd 0x30427340998956 0x40c04b8087000a 0x426880090426)) (q (w 0x6d4038844d0132 0x4b42734009892e 0x25c02c40098012 0x1dc0834059810e) (w 0xa44070406980d2 0x434082801680e3 0x27e03080da8133 0x135404f803f00c9))) (q (q (w 0x29c0c080de80cb 0x184025406580ca 0xda41b3800c813f 0x2de0a282e4814f) (w 0x67404783db01e5 0xa440c081b501d6 0x15c29740bf851a 0x155a02bc0af01de)) (q (w 0xdb41a340af826a 0x4b404240c18056 0xa3409a82ac81b7 0x8d404b82ae81bf) (w 0x3ae1c4824281c3 0xdfc148803b0685 0x524027804281df 0x3ce00084488087)))) (q (q (q (w 0x3c003800d0449 0x41e09884ee820b 0x532086c1850865 0x3cc253414582a6) (w 0x51e002842081e7 0x1332006c00d000e 0x422240f381e6 0x320a4c47f0916)) (q (w 0xd4061400d801e 0x17407140c38116 0xd7a01fc03f00d2 0x23c0438097000a) (w 0xafc00c80fc800b 0x1760c285248033 0x114a004c00908f5 0xb1c01f40698232))) (q (q (w 0x31e11b80c6807f 0x38e23882c708d1 0x24238805b08bd 0x11840eb844308c6) (w 0x79c0f0847908a6 0x2a202dc46303d2 0xa7c0c081b701c6 0xff4000844308be)) (q (w 0x16c23c82f1009a 0x204048404d88e2 0x14cc05e80750116 0x117c0c081b701c6) (w 0x11c400084430012 0x2f2026c05b009a 0x117c0c081b701c6 0x11c402684530112))))) (q (q (q (q (w 0x13602d80010886 0x11bc229800308bd 0x5ba02dc009009a 0x28c01581970212) (w 0x1342378469010a 0x18c238408188ea 0x74014844308be 0x16c04084790026)) (q (w 0xa606a81ee8027 0x11a4031c08d08e9 0x4e009804d08de 0x110c00e806308dd) (w 0x79423c805b009a 0x18e234801308c2 0x11d41f780d90015 0x11bc031808f08d2))) (q (q (w 0x74221400b809a 0x2c234810b059a 0x4c23081e508f2 0x2e02d804d08de) (w 0x11bc23882bf08d1 0xa342384013809a 0xf3c080800880b7 0x16c07084710156)) (q (w 0x4c026846f08be 0x2e234800b08c6 0x704237800308a5 0x110c1098001003a) (w 0x118c0d9845e8007 0xe00484790006 0x11ba009c09508a5 0x3d2026c4630002)))) (q (q (q (w 0x48a02dc0990266 0xe2c0a5406380ee 0xbec2294081851e 0xcd40948510810b) (w 0x25608f80088123 0x44a04cc27106d9 0x22054c3c10716 0x48400440ab8222)) (q (w 0x3661b38298817b 0x236015808d013d 0x37202cc0590859 0xdec05f409f8302) (w 0x2a609c80a8817f 0x50206cc38901b1 0xac08340dd8372 0x30e0df80c281c3))) (q (q (w 0x10a00dc1bf0035 0xe4c004404380ca 0x3d61c7800881c7 0x2207ec3910011) (w 0x8240044101877a 0x4260ff8008820f 0x22037c06f0011 0x804004410b863a)) (q (w 0x46610180088223 0x22035c06b0011 0x49c004410f821e 0x4861d98008823f) (w 0x22093c3b50011 0xee400441338762 0x22604484528013 0x114a0a0c1e708a5)))))) (q (q (q (q (q (w 0x124229414d83d6 0x39e07384528093 0x4ea068c0d501a1 0x41c00440d581aa) (w 0xac0a5413b81c6 0x3f407a8488829f 0x36006843e82a3 0x44608c8111002d)) (q (w 0xfa08cc0950265 0x144068403f818e 0x46403040c7839a 0xdb403580f50062) (w 0x24a08cc02b0142 0x51c00080410702 0x60588185030e 0xce09080330265))) (q (q (w 0x60c080010921 0x3ca00cc28d0031 0xfa2020c0890026 0x1352044c12b024a) (w 0x2240da804f0a82 0x84c02084910206 0x194248404188ea 0xe8c019408988ea)) (q (w 0xcec1ac800509ea 0x132c17380bf070a 0xbdc18484890922 0x1124000801d09ca) (w 0x76407c84750112 0xbc1c240338082 0x54426a8089851a 0x47424484490002)))) (q (q (q (w 0x1052049c033026e 0x60c23a80ff0052 0x7f41578089030a 0x84c26a828d012a) (w 0x4dc24481150082 0x5440498117011e 0x1352019c033023a 0x14fa00ac033002a)) (q (w 0x26c05983d907da 0xa3407b81d9056a 0x1394265809c8113 0x140448135003a) (w 0x54224800100f2 0x130203cc28d0082 0x1e601980790a16 0x132c1c280190981))) (q (q (w 0x254085801d09ca 0xcc020828d00f2 0x135400a84490002 0x3cc03284748003) (w 0x624882130002 0x1244084809f08e9 0x482000c001094e 0x39a00ac0f500d6)) (q (w 0xe200cc2b1005a 0x117a00ec02f00d6 0x11bc221800b0b0e 0x160028410805b) (w 0x1212017c27f01e1 0xce000845f01b6 0xac0c180e30045 0xa3c05b40398002))))) (q (q (q (q (w 0x10607e80bd026e 0x4005850102dd 0x6cc00580b500f3 0x23e09680008113) (w 0x2049c23b0001 0x4a4000409586d2 0x27609880008137 0x204fc3450001)) (q (w 0x151400040b386ce 0x2fe2a78000816f 0x206dc40d0001 0x141c00040e7825e) (w 0x3ce2a1800081e3 0x207bc2390001 0x11c00040f982de 0xee01d8000808f))) (q (q (w 0x207fc3610001 0x20c00040d781ae 0x1fe03f80008107 0x2050c0a10001) (w 0x324000402b8056 0x37606e80008193 0x2051c0a30001 0x6c000401f803e)) (q (w 0x19e03380008037 0x2077c0ef0001 0x4fc00040eb81d6 0x30606080008207) (w 0x2053c0a70001 0x10c00040e181c2 0x17602e80008087 0x2085c10d0001)))) (q (q (q (w 0x23400040918122 0x36606c8000811b 0x2086c1190001 0xfc0004115829e) (w 0x16407a836c8003 0xfe0708071022a 0x16601980dd0111 0x662001c1b50005)) (q (w 0xc02180790016 0x24401f40038302 0x21c002403f8206 0x12dc148803a800b) (w 0x1a407f815f0296 0xa03cc02b0026 0x3d407b4003807e 0x62043c1150562))) (q (q (w 0x94022805f00a2 0x47c00440198126 0x12c03e81a3002e 0x3cc02480c100d6) (w 0x184023819d0032 0x21c1bd803f01be 0x604020801300d2 0x1c401d80930056)) (q (w 0x11c03c80870522 0x604020801300d2 0x31c02240098056 0x9dc066802502b2) (w 0x342009c00d00ae 0x1ac1a8813b023e 0x3bc03880930026 0xe4083814b0522))))))) (q (q (q (q (q (w 0x11c0cf802901c6 0xac0c08041007e 0x25c00240098012 0x3d408e800c800b) (w 0x2740388115010e 0xac00180410012 0x52a002c0050302 0x2601580fd051e)) (q (w 0x3608580470015 0x2b2009c1b50085 0x56c07181070992 0x32c046819500de) (w 0x3c07b811d015e 0xac04d81230012 0x232004c18100ea 0x2407a806b0046))) (q (q (w 0x60403a8003001a 0xb2001c0050056 0xfc00980030162 0xe01980590536) (w 0xcc26580ef0229 0x60404080c4800b 0xac00280950166 0xe01980030996)) (q (w 0x1604a80b30189 0xac01b81750061 0x3603d80c88013 0x282002c4cb0009) (w 0x5e015807301a6 0x2ea00cc08f0141 0xd409e80ed014a 0x30c070808b003e)))) (q (q (q (w 0x1dc04f80fb01d2 0x6c033808f00f6 0x35a00fc0030056 0x23c0c380e701d2) (w 0x6f405f816d01b6 0x1bc006402383d2 0x4140078008801b 0x53407583a9010a)) (q (w 0x3a2004c0a30996 0x36c078818701ce 0x1112007c1bd016e 0x504245849500aa) (w 0x27c1b1822b001e 0x6f40478019003e 0x3e22f80030056 0x11a2004c00908d1))) (q (q (w 0xb6402e80e501c2 0x9d400480d5052e 0x4040f480230226 0xc015800f0996) (w 0x123400084848013 0x2422f80030292 0x1ac04c809e8003 0x1fc05c80170136)) (q (w 0x44400a40098056 0x6f4086803d06da 0x23c04f8271021e 0x40a480190056) (w 0x16c0a2400f8006 0x1dc07480e10042 0x3c0df801b00ce 0x64006809f04e2))))) (q (q (q (w 0x4001802b011e 0x11a4004848c801f 0x25408d4009801e 0x3ac1a0400f8996) (w 0x7a401180a9001e 0x4e400240158782 0x18a002c183004e 0x5e047802b030a)) (q (w 0x6e2658297014d 0x49c02980cf005d 0x3840038139017a 0x56c00b801b01d2) (w 0x2cc055800d000a 0x23c00c80d7012a 0x2400a84cb0056 0x50c06c40058002))) (q (q (w 0xea2003c06b003a 0x2ac26581390016 0x2ac00780070682 0x60008009000a) (w 0x12b2002c04d0885 0x4c02381b50106 0x12e2003c181009e 0x2600583cf00da)) (q (w 0x2c004809d0169 0x42400881ab00ea 0x2600381810366 0x2400180070009) (w 0x3e40cc40038002 0x1940db800b0a0a 0x80030302 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2366294 : (runProg 5 (evenMask 217) (s2366294,get4 s2366294 0) p2366294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h22 h28 h44 h56 h58 h60 h64 h90 h122 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u52 := (R (R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have good : Claims4 f s2366294 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1588,Z3754,(R (R u1 Z18 1) u5 5)⟩,⟨(R u90 Z469 90),(R u101 (R u71 Z1997 71) 101),(R Z4036 u27 27),(R u90 Z469 90)⟩,⟨Z788,Z2368,Z788,Z788⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u121 Z2943 121),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u65 Z70 65),(R u37 (R u1 Z1666 1) 37),Z3896,(R u65 Z70 65)⟩,⟨Z523,(R (R (R Z2141 u41 41) u44 44) u58 58),Z4063,Z523⟩,⟨(R u65 Z856 65),Z2435,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u90 Z1340 90) u122 122),Z3198,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩⟩,⟨⟨Z188,Z1799,(R Z3938 u63 63),Z188⟩,⟨Z597,Z2253,(R (R Z4108 u36 36) u50 50),Z597⟩,⟨Z961,(R (R Z2588 u116 116) u122 122),Z961,Z961⟩,⟨(R Z1445 u124 124),Z3306,(R Z1445 u124 124),(R Z1445 u124 124)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1898 101),(R Z3983 u20 20),(R u71 Z366 71)⟩,⟨Z686,(R u101 Z2320 101),(R Z4152 u63 63),Z686⟩,⟨(R u22 Z1100 22),Z2748,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u90 Z1527 90),Z3458,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1592,Z3823,(R u65 Z26 65)⟩,⟨(R u90 Z478 90),Z2055,(R Z4040 u27 27),(R u90 Z478 90)⟩,⟨Z799,Z2372,Z799,Z799⟩,⟨(R u121 Z1274 121),(R u121 Z3136 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 (R u65 Z1704 65) 101),(R Z3906 u27 27),(R u7 (R u1 Z99 1) 7)⟩,⟨Z531,Z2154,(R Z4074 u51 51),Z531⟩,⟨(R u90 Z899 90),Z2483,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1389 u123 123),(R Z3207 u122 122),(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨Z284,Z1845,(R Z3954 u50 50),Z284⟩,⟨Z628,Z2260,(R Z4123 u51 51),Z628⟩,⟨Z999,Z2632,Z999,Z999⟩,⟨Z1495,Z3337,Z1495,Z1495⟩⟩,⟨⟨Z386,(R u37 Z1910 37),(R (R Z3987 u20 20) u36 36),Z386⟩,⟨Z704,Z2335,(R Z4160 u51 51),Z704⟩,⟨(R u71 Z1163 71),Z2796,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u90 Z1539 90),Z3613,(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1603,Z3868,(R (R u65 Z34 65) u69 69)⟩,⟨(R u90 Z483 90),(R u121 Z2100 121),(R (R Z4044 u27 27) u50 50),(R u90 Z483 90)⟩,⟨Z809,Z2377,Z809,Z809⟩,⟨(R u90 Z1316 90),(R u121 Z3143 121),(R u90 Z1316 90),(R u90 Z1316 90)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1750,Z3920,(R u71 (R u65 Z127 65) 71)⟩,⟨Z546,(R Z2168 u122 122),(R Z4088 u43 43),Z546⟩,⟨(R u90 Z910 90),(R u121 Z2516 121),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1393 u123 123),(R Z3258 u123 123),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z1855,(R Z3963 u27 27),(R u71 Z320 71)⟩,⟨(R Z647 u69 69),(R Z2274 u124 124),(R Z4139 u63 63),(R Z647 u69 69)⟩,⟨(R Z1021 u116 116),(R (R Z2645 u116 116) u123 123),(R Z1021 u116 116),(R Z1021 u116 116)⟩,⟨(R u22 Z1502 22),Z3384,(R u22 Z1502 22),(R u22 Z1502 22)⟩⟩,⟨⟨(R u65 Z422 65),(R u101 Z1937 101),(R (R Z3991 u20 20) u43 43),(R u65 Z422 65)⟩,⟨(R u71 Z748 71),Z2348,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z1171 71),Z2850,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1553,Z3619,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1629 u28 28) u64 64),Z3876,(R u65 Z64 65)⟩,⟨Z488,Z2112,(R Z4053 u36 36),Z488⟩,⟨(R u65 Z845 65),Z2414,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩⟩,⟨⟨Z184,Z1755,(R Z3928 u50 50),Z184⟩,⟨Z576,(R Z2221 u123 123),Z4100,Z576⟩,⟨Z948,(R u121 Z2529 121),Z948,Z948⟩,⟨Z1425,(R Z3263 u123 123),Z1425,Z1425⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1869 u116 116),(R Z3975 u51 51),(R u71 (R Z333 u69 69) 71)⟩,⟨Z675,(R u101 Z2307 101),(R Z4145 u43 43),Z675⟩,⟨(R (R Z1072 u69 69) u86 86),(R u101 Z2738 101),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R u22 Z1514 22),Z3434,(R u22 Z1514 22),(R u22 Z1514 22)⟩⟩,⟨⟨Z440,(R u37 (R u7 Z1962 7) 37),(R Z3997 u20 20),Z440⟩,⟨Z774,Z2362,Z774,Z774⟩,⟨(R u22 Z1196 22),(R u121 Z2939 121),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z1580,Z3663,Z1580,Z1580⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1589,Z3759,(R u65 Z21 65)⟩,⟨Z470,(R u101 (R u71 Z1999 71) 101),(R Z4037 u27 27),Z470⟩,⟨Z790,Z2369,Z790,Z790⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u121 Z2944 121),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 (R u65 Z1692 65) 101),(R Z3899 u20 20),(R u65 Z71 65)⟩,⟨Z525,(R (R Z2143 u44 44) u58 58),Z4066,Z525⟩,⟨Z859,(R (R Z2458 u44 44) u64 64),Z859,Z859⟩,⟨Z1372,Z3200,Z1372,Z1372⟩⟩,⟨⟨Z189,Z1813,(R Z3940 u20 20),Z189⟩,⟨Z598,Z2254,(R (R Z4109 u36 36) u51 51),Z598⟩,⟨Z964,(R (R Z2589 u116 116) u122 122),Z964,Z964⟩,⟨Z1447,(R (R Z3316 u120 120) u124 124),Z1447,Z1447⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1899 101),(R Z3984 u20 20),(R u71 Z367 71)⟩,⟨Z688,(R u101 Z2322 101),(R (R Z4153 u50 50) u51 51),Z688⟩,⟨Z1129,Z2753,Z1129,Z1129⟩,⟨(R u90 Z1532 90),Z3534,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1597,Z3827,(R u65 Z31 65)⟩,⟨(R u90 Z480 90),(R Z2060 u120 120),(R Z4041 u27 27),(R u90 Z480 90)⟩,⟨Z801,Z2373,Z801,Z801⟩,⟨(R u121 Z1276 121),(R u121 Z3137 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1712,Z3910,(R u71 (R u65 Z115 65) 71)⟩,⟨Z535,(R Z2164 u122 122),(R Z4078 u63 63),Z535⟩,⟨(R u90 Z904 90),Z2484,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1390 u123 123),(R Z3209 u122 122),(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z1846,(R Z3955 u51 51),(R (R Z298 u69 69) u86 86)⟩,⟨Z631,Z2262,(R Z4131 u63 63),Z631⟩,⟨(R Z1018 u116 116),(R (R Z2641 u116 116) u123 123),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1496,Z3339,Z1496,Z1496⟩⟩,⟨⟨(R u1 Z398 1),(R u37 Z1912 37),(R Z3988 u20 20),(R u1 Z398 1)⟩,⟨(R u7 Z725 7),Z2342,(R (R Z4161 u51 51) u63 63),(R u7 Z725 7)⟩,⟨(R u71 Z1165 71),(R (R Z2802 u86 86) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1542,Z3615,Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1606,Z3873,(R u1 Z39 1)⟩,⟨Z484,(R u121 Z2102 121),(R (R Z4045 u27 27) u51 51),Z484⟩,⟨Z810,Z2382,Z810,Z810⟩,⟨(R u90 Z1325 90),(R u121 Z3144 121),(R u90 Z1325 90),(R u90 Z1325 90)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1752,Z3922,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z569 u28 28) u44 44),(R Z2217 u123 123),(R Z4092 u50 50),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z913 u86 86),(R u121 Z2519 121),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u90 Z1421 90),(R Z3259 u123 123),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨(R u71 Z321 71),Z1859,(R Z3968 u36 36),(R u71 Z321 71)⟩,⟨(R Z651 u69 69),(R Z2275 u124 124),(R Z4140 u43 43),(R Z651 u69 69)⟩,⟨(R Z1022 u116 116),(R Z2646 u123 123),(R Z1022 u116 116),(R Z1022 u116 116)⟩,⟨Z1503,Z3386,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1938 101),(R Z3992 u20 20),(R u65 Z424 65)⟩,⟨Z758,Z2356,Z758,Z758⟩,⟨(R u71 Z1172 71),(R Z2855 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1555,Z3620,Z1555,Z1555⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1632 u28 28) u64 64),Z3878,(R u65 Z65 65)⟩,⟨Z493,Z2117,(R Z4057 u43 43),Z493⟩,⟨(R u65 Z847 65),Z2418,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩⟩,⟨⟨Z185,Z1758,(R Z3929 u51 51),Z185⟩,⟨Z593,(R Z2222 u123 123),(R Z4102 u63 63),Z593⟩,⟨Z950,(R u121 Z2532 121),Z950,Z950⟩,⟨Z1428,Z3293,Z1428,Z1428⟩⟩,⟨⟨(R u7 Z335 7),(R u37 (R Z1888 u5 5) 37),Z3978,(R u7 Z335 7)⟩,⟨Z676,(R u101 Z2310 101),(R Z4147 u50 50),Z676⟩,⟨(R (R Z1073 u69 69) u86 86),(R u101 Z2740 101),(R (R Z1073 u69 69) u86 86),(R (R Z1073 u69 69) u86 86)⟩,⟨(R u22 Z1515 22),Z3439,(R u22 Z1515 22),(R u22 Z1515 22)⟩⟩,⟨⟨Z444,(R u37 (R u7 Z1973 7) 37),(R (R Z3998 u20 20) u63 63),Z444⟩,⟨Z775,Z2365,Z775,Z775⟩,⟨(R u56 (R u22 Z1197 22) 56),(R u121 Z2940 121),(R u56 (R u22 Z1197 22) 56),(R u56 (R u22 Z1197 22) 56)⟩,⟨Z1584,Z3708,Z1584,Z1584⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1590,Z3762,(R u65 Z22 65)⟩,⟨(R u90 Z472 90),(R u101 (R u71 Z2000 71) 101),(R (R Z4038 u27 27) u36 36),(R u90 Z472 90)⟩,⟨Z791,Z2370,Z791,Z791⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨Z87,(R u101 (R u65 Z1698 65) 101),(R Z3900 u20 20),Z87⟩,⟨Z526,Z2145,Z4069,Z526⟩,⟨(R u90 Z892 90),(R (R Z2461 u44 44) u64 64),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1373,(R Z3205 u122 122),Z1373,Z1373⟩⟩,⟨⟨Z192,Z1814,(R Z3943 u27 27),Z192⟩,⟨Z599,Z2256,(R Z4112 u36 36),Z599⟩,⟨Z969,(R (R Z2591 u116 116) u122 122),Z969,Z969⟩,⟨(R (R Z1472 u25 25) u61 61),Z3319,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1901 101),(R Z3985 u20 20),(R u71 Z368 71)⟩,⟨Z694,Z2325,(R Z4156 u50 50),Z694⟩,⟨(R u7 Z1137 7),(R u56 (R u22 Z2768 22) 56),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u90 Z1533 90),Z3589,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1598,Z3861,(R u65 Z32 65)⟩,⟨Z481,(R u121 Z2093 121),(R (R Z4042 u27 27) u43 43),Z481⟩,⟨Z802,Z2374,Z802,Z802⟩,⟨(R u121 Z1277 121),(R u121 Z3138 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1735 u36 36) u50 50),Z3914,(R u71 (R u65 Z125 65) 71)⟩,⟨Z540,(R Z2166 u122 122),(R Z4080 u36 36),Z540⟩,⟨(R u90 Z905 90),Z2485,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1391 u123 123),(R Z3210 u122 122),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u7 Z304 7),Z1848,(R Z3959 u63 63),(R u7 Z304 7)⟩,⟨Z632,Z2264,(R Z4134 u50 50),Z632⟩,⟨(R Z1019 u116 116),(R (R Z2642 u116 116) u123 123),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1499,Z3359,Z1499,Z1499⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1932 101),(R Z3989 u20 20),(R u65 Z415 65)⟩,⟨(R u71 Z739 71),Z2345,(R Z4167 u63 63),(R u71 Z739 71)⟩,⟨(R u71 Z1167 71),(R (R Z2803 u86 86) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u90 Z1545 90),Z3616,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1627 u28 28),Z3874,(R u1 Z41 1)⟩,⟨(R u90 Z485 90),(R u121 Z2106 121),(R Z4048 u27 27),(R u90 Z485 90)⟩,⟨(R u65 Z840 65),(R (R Z2408 u43 43) u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u90 Z1326 90),(R u121 Z3149 121),(R u90 Z1326 90),(R u90 Z1326 90)⟩⟩,⟨⟨Z181,Z1753,(R Z3923 u43 43),Z181⟩,⟨(R (R Z571 u28 28) u44 44),(R Z2219 u123 123),(R Z4093 u51 51),(R (R Z571 u28 28) u44 44)⟩,⟨Z945,(R u121 Z2523 121),Z945,Z945⟩,⟨(R u90 Z1422 90),(R Z3260 u123 123),(R u90 Z1422 90),(R u90 Z1422 90)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1865 u116 116),(R Z3972 u43 43),(R u71 Z327 71)⟩,⟨Z652,(R u37 Z2291 37),(R (R Z4141 u43 43) u50 50),Z652⟩,⟨(R u22 Z1028 22),(R u101 Z2729 101),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨Z1504,Z3422,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z431 65),(R u101 Z1939 101),(R (R Z3993 u20 20) u50 50),(R u65 Z431 65)⟩,⟨Z764,Z2358,Z764,Z764⟩,⟨(R u71 Z1174 71),(R u56 (R u52 Z2878 52) 56),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1556,Z3632,Z1556,Z1556⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1634,Z3879,(R u65 Z68 65)⟩,⟨(R (R Z519 u27 27) u43 43),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z4059 u50 50),(R (R Z519 u27 27) u43 43)⟩,⟨(R u65 Z849 65),Z2420,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩⟩,⟨⟨Z186,Z1760,(R Z3930 u51 51),Z186⟩,⟨Z595,Z2250,(R Z4105 u36 36),Z595⟩,⟨Z952,Z2537,Z952,Z952⟩,⟨(R u90 Z1431 90),Z3294,(R u90 Z1431 90),(R u90 Z1431 90)⟩⟩,⟨⟨(R u71 Z363 71),(R u101 Z1890 101),(R Z3979 u63 63),(R u71 Z363 71)⟩,⟨Z681,(R u101 Z2311 101),(R Z4148 u51 51),Z681⟩,⟨(R u22 Z1079 22),(R u101 Z2742 101),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1516,Z3452,Z1516,Z1516⟩⟩,⟨⟨Z453,(R u37 (R u7 Z1974 7) 37),(R Z4034 u27 27),Z453⟩,⟨Z777,Z2366,Z777,Z777⟩,⟨Z1213,(R u121 Z2941 121),Z1213,Z1213⟩,⟨Z1585,Z3710,Z1585,Z1585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1591,Z3763,(R u65 Z23 65)⟩,⟨(R u90 Z476 90),Z2052,(R Z4039 u27 27),(R u90 Z476 90)⟩,⟨Z795,Z2371,Z795,Z795⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u121 Z3132 121),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u101 (R u65 Z1703 65) 101),(R Z3905 u27 27),(R u7 (R u1 Z89 1) 7)⟩,⟨Z529,Z2148,(R Z4073 u50 50),Z529⟩,⟨Z894,Z2464,Z894,Z894⟩,⟨Z1384,(R Z3206 u122 122),Z1384,Z1384⟩⟩,⟨⟨(R Z269 u5 5),Z1817,Z3947,(R Z269 u5 5)⟩,⟨Z626,Z2258,(R Z4122 u51 51),Z626⟩,⟨Z997,(R Z2592 u122 122),Z997,Z997⟩,⟨Z1475,Z3331,Z1475,Z1475⟩⟩,⟨⟨(R u71 Z369 71),(R u101 (R Z1904 u69 69) 101),(R Z3986 u20 20),(R u71 Z369 71)⟩,⟨Z700,Z2329,(R (R Z4157 u50 50) u63 63),Z700⟩,⟨(R u71 Z1161 71),Z2784,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u90 Z1538 90),Z3610,(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1600,Z3866,(R u65 Z33 65)⟩,⟨(R u90 Z482 90),(R u121 Z2096 121),(R Z4043 u27 27),(R u90 Z482 90)⟩,⟨Z807,Z2375,Z807,Z807⟩,⟨(R u121 Z1280 121),(R u121 Z3142 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1749,(R Z3916 u36 36),(R u71 (R u65 Z126 65) 71)⟩,⟨Z541,(R Z2167 u122 122),Z4086,Z541⟩,⟨Z906,Z2486,Z906,Z906⟩,⟨(R Z1392 u123 123),Z3246,(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1853,(R Z3960 u20 20),(R u7 (R Z317 u5 5) 7)⟩,⟨Z635,(R Z2270 u124 124),(R Z4135 u51 51),Z635⟩,⟨(R Z1020 u116 116),(R (R Z2644 u116 116) u123 123),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1500,Z3373,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z418 65),(R u101 Z1936 101),(R Z3990 u20 20),(R u65 Z418 65)⟩,⟨(R u71 Z742 71),Z2346,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z1169 71),Z2843,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1550 u86 86),Z3618,(R Z1550 u86 86),(R Z1550 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1628 u28 28) u64 64),Z3875,(R u65 Z63 65)⟩,⟨(R u90 Z486 90),(R u121 Z2109 121),(R (R Z4049 u27 27) u63 63),(R u90 Z486 90)⟩,⟨(R u65 Z843 65),Z2411,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u90 Z1331 90),(R u121 Z3150 121),(R u90 Z1331 90),(R u90 Z1331 90)⟩⟩,⟨⟨Z183,Z1754,(R Z3924 u43 43),Z183⟩,⟨(R (R Z572 u28 28) u44 44),(R Z2220 u123 123),(R Z4094 u51 51),(R (R Z572 u28 28) u44 44)⟩,⟨Z947,(R u121 Z2525 121),Z947,Z947⟩,⟨(R u90 Z1423 90),(R Z3262 u123 123),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1868 u116 116),(R Z3974 u50 50),(R u71 Z330 71)⟩,⟨Z673,(R u101 Z2304 101),(R (R Z4142 u43 43) u51 51),Z673⟩,⟨(R u22 Z1032 22),(R u101 Z2736 101),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1510,Z3433,Z1510,Z1510⟩⟩,⟨⟨Z436,(R u101 Z1941 101),(R (R Z3994 u20 20) u51 51),Z436⟩,⟨Z770,Z2361,Z770,Z770⟩,⟨(R u71 Z1175 71),(R (R u56 Z2883 56) u64 64),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1579 u27 27) u63 63),Z3641,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1635,Z3881,(R u65 Z69 65)⟩,⟨Z522,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z4060 u51 51),Z522⟩,⟨(R u65 Z853 65),Z2430,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z3184 u58 58) u64 64),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩⟩,⟨⟨Z187,Z1761,Z3936,Z187⟩,⟨Z596,Z2251,(R Z4107 u36 36),Z596⟩,⟨Z958,Z2577,Z958,Z958⟩,⟨(R u90 Z1434 90),Z3300,(R u90 Z1434 90),(R u90 Z1434 90)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1891 101),(R (R Z3982 u20 20) u27 27),(R u71 Z365 71)⟩,⟨Z685,(R u101 Z2316 101),Z4151,Z685⟩,⟨(R u22 Z1098 22),(R u101 Z2745 101),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u22 Z1520 22),Z3454,(R u22 Z1520 22),(R u22 Z1520 22)⟩⟩,⟨⟨Z455,(R u101 (R u71 Z1988 71) 101),(R Z4035 u27 27),Z455⟩,⟨Z785,Z2367,Z785,Z785⟩,⟨Z1225,(R u121 Z2942 121),Z1225,Z1225⟩,⟨Z1586,Z3713,Z1586,Z1586⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2366294 ok2366294)
