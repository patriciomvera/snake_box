import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940888539839889416) (lf 123709085556937) (lf 130307900350637)) (node (node (lf 1302673) (lf 16107044888) (lf 1302673) (lf 1302673)) (lf 62125695688745) (lf 66526963769369) (lf 1024101)) (node (node (lf 10330573015638421454856) (lf 131953878499386) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1135011022429847708) (lf 105785658223678075989245982) (lf 3285391)) (node (node (lf 14966841503) (lf 125358553464916) (lf 14966841503) (lf 14966841503)) (lf 128106595147973) (lf 131407143526567) (lf 3440961))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (lf 129205167038635) (lf 1744981) (lf 62129856929839)) (node (node (lf 5436219409) (lf 125354795368476) (lf 5436219409) (lf 5436219409)) (lf 131953275027600) (lf 14832853147) (lf 17114816699)) (node (node (lf 120409073868947) (lf 16912449600) (lf 120409073868947) (lf 120409073868947)) (lf 1144019321196232862) (lf 12986944728738332016672) (lf 3260687)) (node (node (lf 53330676293649) (lf 15033368672) (lf 53330676293649) (lf 53330676293649)) (lf 12175328519692063703106) (lf 66527500754985) (lf 3195211))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 90673421184014633310388236) (lf 990909030104334484) (lf 8855513644349823500462)) (node (node (lf 10403094675) (lf 15033172008) (lf 10403094675) (lf 10403094675)) (lf 34638576050203) (lf 53332555702301) (lf 1153060609606779068)) (node (node (lf 88521223397525) (lf 16913031292) (lf 88521223397525) (lf 88521223397525)) (lf 55531042054213) (lf 15772459235) (lf 3490073)) (node (node (lf 15235080355) (lf 17046683768) (lf 15235080355) (lf 15235080355)) (lf 5167947789) (lf 131957033582820) (lf 3211615))) (node (node (node (lf 24740957921293) (lf 17046757502) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 53332287348821) (lf 9445818464107210014928)) (node (node (lf 14295474325) (lf 123156845821996) (lf 14295474325) (lf 14295474325)) (lf 68723570860061) (lf 139103053717709) (lf 9445881521099197104318)) (node (node (lf 2214846487) (lf 14362992726) (lf 2214846487) (lf 2214846487)) (lf 56630687899719) (lf 128108474179749) (lf 3506473)) (node (lf 1026915284114751620) (lf 1712335) (lf 1941613) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 25841543503907) (lf 132506252353737) (lf 132507057823917)) (node (node (lf 1433735) (lf 10469310492) (lf 1433735) (lf 1433735)) (lf 62125695672361) (lf 123709622509769) (lf 17114783959)) (node (node (lf 32437539397651) (lf 548928) (lf 32437539397651) (lf 32437539397651)) (lf 69823350956091) (lf 140202833862815) (lf 3449251)) (node (node (lf 35736342749209) (lf 138552693194836) (lf 35736342749209) (lf 35736342749209)) (lf 128107668906121) (lf 8781695141208057757862) (lf 3547567))) (node (node (node (lf 11074117765) (lf 1105944) (lf 11074117765) (lf 11074117765)) (lf 837765199746654370) (lf 119311307530437) (lf 69826438324327)) (node (node (lf 10805715081) (lf 138548935098396) (lf 10805715081) (lf 10805715081)) (lf 1351829) (lf 14698569883) (lf 1711436585126035516)) (node (node (lf 981886983952621714) (lf 1695939) (lf 981886983952621714) (lf 981886983952621714)) (lf 1441187619047702576) (lf 141302345490653) (lf 3391763)) (node (node (lf 123156108132508) (lf 131956697071716) (lf 123156108132508) (lf 123156108132508)) (lf 1925325) (lf 62129454227497) (lf 3178833))) (node (node (node (lf 22541666164741) (lf 14227767303) (lf 22541666164741) (lf 22541666164741)) (lf 103915460059301) (lf 1540282755513507862) (lf 62129856946257)) (node (node (lf 945840594210685075) (lf 983080) (lf 945840594210685075) (lf 945840594210685075)) (lf 105016045559979) (lf 105181121517887267174711324) (lf 69826438225983)) (node (node (lf 103914386186381) (lf 116561655005256) (lf 103914386186381) (lf 103914386186381)) (lf 117111747322053) (lf 15772442787) (lf 3277083)) (node (lf 24741763391523) (lf 14832738501) (lf 1925227) (lf 3375457))) (node (node (node (lf 9887797121270329483268) (lf 12482723864) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702695) (lf 53332287348761) (lf 9445818464106941382832)) (node (node (lf 17044108140563) (lf 11543707692) (lf 17044108140563) (lf 17044108140563)) (lf 68723570745373) (lf 8265136760400524181660) (lf 141304359002337)) (node (node (lf 6375596059) (lf 15302516836) (lf 6375596059) (lf 6375596059)) (lf 7896134315035445444742) (lf 1044961022799544484) (lf 3391789)) (node (lf 56628003282983) (lf 1712209) (lf 62129722662957) (lf 3441003)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 32438747488291) (lf 8265082710607389065360) (lf 139104127590573)) (node (node (lf 927837191354318982) (lf 10469531676) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 123159866687688) (lf 2023639)) (node (node (lf 87421711769747) (lf 1695808) (lf 87421711769747) (lf 87421711769747)) (lf 69823216705567) (lf 8265145767599913156766) (lf 3178761)) (node (node (lf 35736342732825) (lf 126458199326806) (lf 35736342732825) (lf 35736342732825)) (lf 8560262138234951729288) (lf 1908841) (lf 3342663))) (node (node (node (lf 13221798021) (lf 1105960) (lf 13221798021) (lf 13221798021)) (lf 1053944579064422562) (lf 117112149942421) (lf 132507192090855)) (node (node (lf 14027202705) (lf 524328) (lf 14027202705) (lf 14027202705)) (lf 1564823) (lf 53332555817045) (lf 139105067180221)) (node (node (lf 33537319477269) (lf 15033983072) (lf 33537319477269) (lf 33537319477269)) (lf 1441187618913386528) (lf 141302345474265) (lf 3211543)) (node (node (lf 2617548835) (lf 131956831289446) (lf 2617548835) (lf 2617548835)) (lf 1925315) (lf 66528037642313) (lf 3391829))) (node (node (node (lf 40133852274697) (lf 15301640199) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486564) (lf 122609976631447) (lf 13577312604388730732592)) (node (node (lf 15944596496389) (lf 11543248940) (lf 15944596496389) (lf 15944596496389)) (lf 1126003273486385306) (lf 121510733455517) (lf 1720444884026638398)) (node (node (lf 121506572181645) (lf 126457259802696) (lf 121506572181645) (lf 121506572181645)) (lf 125907571875973) (lf 13134568226422339960868) (lf 3522845)) (node (lf 10773348923200854310916) (lf 14832738445) (lf 16040960235) (lf 3490145))) (node (node (node (lf 112711552966797) (lf 13422362648) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 53332287332425) (lf 2023635)) (node (node (lf 10671546515) (lf 13087752250) (lf 10671546515) (lf 10671546515)) (lf 16980091067) (lf 69825498701915) (lf 141304291786976)) (node (node (lf 10805829787) (lf 983119) (lf 10805829787) (lf 10805829787)) (lf 40136939708425) (lf 61029808136231) (lf 3178801)) (node (lf 15503581351) (lf 62128917192781) (lf 68726792429613) (lf 3162479)))) (node (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (lf 96218878664867) (lf 14698602707) (lf 9298240007368015970476)) (node (node (lf 2214731785) (lf 13892812828) (lf 2214731785) (lf 2214731785)) (lf 132503030849709) (lf 6376087579) (lf 16980599003)) (node (node (lf 120407060603027) (lf 15301640256) (lf 120407060603027) (lf 120407060603027)) (lf 17114325179) (lf 1843297) (lf 3244301)) (node (node (lf 53330676293661) (lf 139652339056726) (lf 53330676293661) (lf 53330676293661)) (lf 745549) (lf 66528037642343) (lf 3457353))) (node (node (node (lf 188423) (lf 524295) (lf 188423) (lf 188423)) (lf 59926672416781) (lf 121510330671253) (lf 140203907735727)) (node (node (lf 1812111379) (lf 647208) (lf 1812111379) (lf 1812111379)) (lf 2023575) (lf 68725718605853) (lf 141304224522429)) (node (node (lf 85837127537679366701088780) (lf 16107724912) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1630403) (lf 9445746397716005191840) (lf 3375385)) (node (node (lf 11208532131) (lf 16107110512) (lf 11208532131) (lf 11208532131)) (lf 5436448837) (lf 132506789404901) (lf 3490135))) (node (node (node (lf 79174032212100) (lf 983047) (lf 79174032212100) (lf 79174032212100)) (lf 4228259887) (lf 9076770979996205891734) (lf 141303419363561)) (node (node (lf 10537312403) (lf 11543371820) (lf 10537312403) (lf 10537312403)) (lf 35738222026781) (lf 123709890928797) (lf 140203773386943)) (node (node (lf 8117414157133615939724) (lf 139651399532616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 125908377182341) (lf 130307497681093) (lf 3309863)) (node (lf 11611185285) (lf 663631) (lf 16040943843) (lf 3424613))) (node (node (node (lf 647199) (lf 14362001432) (lf 647199) (lf 647199)) (lf 16040583343) (lf 48933972287513) (lf 137455464104146)) (node (node (lf 18143619768341) (lf 117660227125306) (lf 18143619768341) (lf 18143619768341)) (lf 12684992669) (lf 69825364451415) (lf 3195139)) (node (node (lf 10671579287) (lf 17046683727) (lf 10671579287) (lf 10671579287)) (lf 99135754527527676485877768) (lf 13208364209916567142438) (lf 3277119)) (node (lf 57727112224777) (lf 62128917192721) (lf 132507057873125) (lf 3441009))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (lf 10920940892388331929608) (lf 132505178579145) (lf 139104127639725)) (node (node (lf 1433745) (lf 983064) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 66526426767385) (lf 1024085)) (node (node (lf 10330573015638421438472) (lf 12483231802) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1564735) (lf 123710025195735) (lf 3293443)) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (lf 119311039013063) (lf 131407143297191) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (lf 102816082649251) (lf 51132995510293) (lf 69826572574823)) (node (node (lf 82209907429036952849055752) (lf 126454307012636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 131953275011216) (lf 14967070931) (lf 16846250171)) (node (node (lf 837756402579759250) (lf 17046683712) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356260913) (lf 12986944727638820388896) (lf 3293455)) (node (node (lf 123705863954589) (lf 138553498501216) (lf 123705863954589) (lf 123705863954589)) (lf 1695949) (lf 57731273269289) (lf 3244363))) (node (node (node (lf 1368199) (lf 1695751) (lf 1368199) (lf 1368199)) (lf 90673421238059478307651596) (lf 990910679573102740) (lf 9372026984762365821102)) (node (node (lf 14161191059) (lf 15301640232) (lf 14161191059) (lf 14161191059)) (lf 1414164371881812010) (lf 68725987057693) (lf 1139548160517701820)) (node (node (lf 103914654638235) (lf 17047249022) (lf 103914654638235) (lf 103914654638235)) (lf 55531042086981) (lf 15369789603) (lf 3522841)) (node (node (lf 15235113123) (lf 139654889193596) (lf 15235113123) (lf 15235113123)) (lf 6241755149) (lf 128108541542600) (lf 3277151))) (node (node (node (lf 24740957888517) (lf 10469212184) (lf 24740957888517) (lf 24740957888517)) (lf 7449600047) (lf 48934106603545) (lf 9445818464107210014896)) (node (node (lf 14295408773) (lf 125355869110316) (lf 14295408773) (lf 14295408773)) (lf 35738221912093) (lf 121510330736797) (lf 9445881518900173848766)) (node (node (lf 4228128799) (lf 15033172047) (lf 4228128799) (lf 4228128799)) (lf 98530627489893313900199942) (lf 130307497435301) (lf 3522857)) (node (lf 1368103) (lf 1695943) (lf 62129722712165) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 123709085524113) (lf 139104396091597)) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (lf 35737416605713) (lf 123709622493385) (lf 2089207)) (node (node (lf 50031738724379) (lf 1597504) (lf 50031738724379) (lf 50031738724379)) (lf 69823350956079) (lf 140202699612375) (lf 3482023)) (node (node (lf 53328528793625) (lf 139652204838996) (lf 53328528793625) (lf 53328528793625)) (lf 8560262142083443769540) (lf 9076843046387410583718) (lf 3178821))) (node (node (node (lf 13221601413) (lf 10469212167) (lf 13221601413) (lf 13221601413)) (lf 1053937981860438178) (lf 119311307530389) (lf 69826438324271)) (node (node (lf 14026940553) (lf 139648446742556) (lf 14026940553) (lf 14026940553)) (lf 12684927125) (lf 16846119067) (lf 141304224768237)) (node (node (lf 1286173) (lf 14227767363) (lf 1286173) (lf 1286173)) (lf 1441187619047702560) (lf 141302345490649) (lf 3522835)) (node (node (lf 123156108132496) (lf 15301804132) (lf 123156108132496) (lf 123156108132496)) (lf 1794255) (lf 66527500738633) (lf 3211601))) (node (node (node (lf 40133852209157) (lf 14228185172) (lf 40133852209157) (lf 40133852209157)) (lf 130303739125925) (lf 1540279456911376406) (lf 13577312605488510992432)) (node (node (lf 1220629) (lf 16912449576) (lf 1220629) (lf 1220629)) (lf 105016045559963) (lf 123709890978005) (lf 210015244632158)) (node (node (lf 88521223348365) (lf 117661166649416) (lf 88521223348365) (lf 88521223348365)) (lf 125907840344261) (lf 8634112179769926238370) (lf 3326235)) (node (lf 24741763391493) (lf 15906480325) (lf 7449976939) (lf 3408225))) (node (node (node (lf 86321394720901) (lf 524312) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 66526426882121) (lf 9445818463007429755056)) (node (node (lf 47830433718291) (lf 138550008840236) (lf 47830433718291) (lf 47830433718291)) (lf 11658900734477227884572) (lf 9298167940976811278492) (lf 141304358904033)) (node (node (lf 4228112407) (lf 15436734566) (lf 4228112407) (lf 4228112407)) (lf 8486430125394151096454) (lf 1062975421309026468) (lf 3522861)) (node (lf 56628003266595) (lf 53331750395977) (lf 68727060930637) (lf 3506539)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 58827831861283) (lf 14430150867) (lf 130307497500845)) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 123159866671304) (lf 206716307046488)) (node (node (lf 102815008792731) (lf 14227767360) (lf 102815008792731) (lf 102815008792731)) (lf 11732696719070832476190) (lf 9371954918371161129118) (lf 3326217)) (node (node (lf 53328528777241) (lf 131955757547606) (lf 53328528777241) (lf 53328528777241)) (lf 8560262142083443769480) (lf 62129454243941) (lf 3375433))) (node (node (node (lf 7231862348606289805445) (lf 11543085063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 121510599237829) (lf 140203907735787)) (node (node (lf 7674638256168252833928) (lf 548904) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2023615) (lf 68725987057755) (lf 139105067049149)) (node (node (lf 51129237020685) (lf 15301640259) (lf 51129237020685) (lf 51129237020685)) (lf 565315) (lf 141302345441441) (lf 3227927)) (node (node (lf 2885984291) (lf 15436021862) (lf 2885984291) (lf 2885984291)) (lf 1925339) (lf 66528037642281) (lf 3539285))) (node (node (node (lf 40134926016521) (lf 15301927012) (lf 40134926016521) (lf 40134926016521)) (lf 8707709976289488486540) (lf 9076798002144061571270) (lf 132507192107241)) (node (node (lf 46731190542357) (lf 11543273516) (lf 46731190542357) (lf 46731190542357)) (lf 1126004372998013082) (lf 139103053766813) (lf 141304358887647)) (node (node (lf 6936696433977169445004) (lf 131954818023496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 125908377247941) (lf 130307766132963) (lf 3359011)) (node (lf 11611185315) (lf 15906480269) (lf 15906726115) (lf 3514795))) (node (node (node (lf 918820095555379332) (lf 647192) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 66526963769429) (lf 2056419)) (node (node (lf 14429642899) (lf 109963645616186) (lf 14429642899) (lf 14429642899)) (lf 103916399599773) (lf 69825498701911) (lf 141304157569248)) (node (node (lf 10805829783) (lf 1695864) (lf 10805829783) (lf 10805829783)) (lf 44535120437257) (lf 1612349146718330950) (lf 3359035)) (node (lf 1035923583015338118) (lf 62128917192777) (lf 59930162339885) (lf 3285391)))) (node (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (lf 102816082665643) (lf 14430134419) (lf 1957999)) (node (node (lf 3288473609) (lf 116558702215196) (lf 3288473609) (lf 3288473609)) (lf 132503030833297) (lf 14967087323) (lf 16980598971)) (node (node (lf 120409073885339) (lf 15435874368) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866543) (lf 53332690051153) (lf 3162383)) (node (node (lf 35736342700049) (lf 125359358771296) (lf 35736342700049) (lf 35736342700049)) (lf 745551) (lf 62129454243913) (lf 3490121))) (node (node (node (lf 319495) (lf 1105984) (lf 319495) (lf 319495)) (lf 59927477723173) (lf 990910679573217476) (lf 140203773485287)) (node (node (lf 1812127763) (lf 1695784) (lf 1812127763) (lf 1812127763)) (lf 12819161239) (lf 53332555767885) (lf 139104127525053)) (node (node (lf 85837127663781805736280084) (lf 983107) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1728707) (lf 9445746397716005126304) (lf 3408153)) (node (node (lf 11476967587) (lf 138554572243056) (lf 11476967587) (lf 11476967587)) (lf 6241787981) (lf 128108608659657) (lf 3539287))) (node (node (node (lf 109960827576454) (lf 1106040) (lf 109960827576454) (lf 109960827576454)) (lf 7449485359) (lf 9076798002144061472918) (lf 141303419363537)) (node (node (lf 14295408787) (lf 13892943916) (lf 14295408787) (lf 14295408787)) (lf 68723839311931) (lf 139103322218701) (lf 9445881521099734106334)) (node (node (lf 8117414155484147122316) (lf 14227767375) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7822338331541218279556) (lf 130307497681061) (lf 3408169)) (node (lf 15369347237) (lf 647239) (lf 16040943787) (lf 3457381))) (node (node (node (lf 647215) (lf 15033171992) (lf 647215) (lf 647215)) (lf 1450033) (lf 66526426865689) (lf 1024121)) (node (node (lf 10330320810210796666888) (lf 123157785346106) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16980091053) (lf 69825364418591) (lf 3227907)) (node (node (lf 12819095707) (lf 17047347326) (lf 12819095707) (lf 12819095707)) (lf 99135754527527676485861384) (lf 131407277777123) (lf 3350935)) (node (lf 57727649128457) (lf 101553310987325458780586000) (lf 139104396091627) (lf 3457393))))) (node (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (lf 10920940892388331913224) (lf 132506252353741) (lf 139104396091621)) (node (node (lf 1695889) (lf 16912449560) (lf 1695889) (lf 1695889)) (lf 35737416605737) (lf 123709622509781) (lf 827477)) (node (node (lf 1269787) (lf 138550948364346) (lf 1269787) (lf 1269787)) (lf 35738356244527) (lf 140202833862875) (lf 3326211)) (node (node (lf 18144022470681) (lf 131955623329876) (lf 18144022470681) (lf 18144022470681)) (lf 128107668906183) (lf 9076870068535266394310) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (lf 129205167055019) (lf 12544200349672429617172) (lf 62129856897071)) (node (node (lf 10805715085) (lf 131951865233436) (lf 10805715085) (lf 10805715085)) (lf 1548453) (lf 16846151899) (lf 16846119099)) (node (node (lf 981871590655615122) (lf 13423370312) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356260897) (lf 123710025212121) (lf 3326223)) (node (node (lf 123705863938193) (lf 139653010145376) (lf 123705863938193) (lf 123705863938193)) (lf 1679555) (lf 66528037642341) (lf 3260747))) (node (node (node (lf 1630343) (lf 1105999) (lf 1630343) (lf 1630343)) (lf 90673421238059478307602444) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 15435874344) (lf 10403111059) (lf 10403111059)) (lf 1414164371881811994) (lf 51132995575837) (lf 1153060608667254972)) (node (node (lf 121506840682651) (lf 13422420040) (lf 121506840682651) (lf 121506840682651)) (lf 97926090784102505085681668) (lf 15772475619) (lf 3195163)) (node (lf 1017906985415508131) (lf 14027432133) (lf 131957033582792) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 327704) (lf 42334217805837) (lf 42334217805837)) (lf 91277957943850287122169894) (lf 53332287348809) (lf 8892402629997261095088)) (node (node (lf 954848892909928580) (lf 126455380754476) (lf 954848892909928580) (lf 954848892909928580)) (lf 68723839311917) (lf 139103053717661) (lf 9408965512754617893054)) (node (node (lf 2080595991) (lf 15034081376) (lf 2080595991) (lf 2080595991)) (lf 98531217785703672605851654) (lf 1062977070778040516) (lf 3162411)) (node (lf 25841275035683) (lf 1827023) (lf 62129722712109) (lf 3506535)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 132505178546321) (lf 139104396091565)) (node (node (lf 1695903) (lf 102265050841116) (lf 1695903) (lf 1695903)) (lf 62126769446957) (lf 123159866687700) (lf 16577781975)) (node (node (lf 10404368998033204142098) (lf 13422362688) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823350956063) (lf 140202699612319) (lf 3547567)) (node (node (lf 53330676293663) (lf 123159664394326) (lf 53330676293663) (lf 53330676293663)) (lf 7969930299079227113608) (lf 9076870068535266164902) (lf 3227973))) (node (node (node (lf 11074183301) (lf 10470088732) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430763) (lf 121510330785989) (lf 69826438291503)) (node (node (lf 11879587985) (lf 11543085096) (lf 11879587985) (lf 11879587985)) (lf 12617810068) (lf 9224371956933029675162) (lf 141304224768221)) (node (node (lf 15944730714125) (lf 14228676692) (lf 15944730714125) (lf 15944730714125)) (lf 11806208975238779502624) (lf 123710025179297) (lf 3178773)) (node (node (lf 123156108116112) (lf 138553766936676) (lf 123156108116112) (lf 123156108116112)) (lf 1925327) (lf 66527500738601) (lf 3244369))) (node (node (node (lf 40134925950981) (lf 14362402902) (lf 40134925950981) (lf 40134925950981)) (lf 130303739076749) (lf 12617996333166656798742) (lf 13577312605488510795824)) (node (node (lf 15944596496403) (lf 17046683688) (lf 15944596496403) (lf 15944596496403)) (lf 1126004373065261226) (lf 139103322218715) (lf 210015244632126)) (node (node (lf 121506840682637) (lf 123158724870216) (lf 121506840682637) (lf 121506840682637)) (lf 125908377215173) (lf 1876069) (lf 3391773)) (node (lf 55528357437477) (lf 13758931085) (lf 7449960491) (lf 3440993))) (node (node (node (lf 95117487743109) (lf 548888) (lf 95117487743109) (lf 95117487743109)) (lf 16040468655) (lf 48934106505241) (lf 2056439)) (node (node (lf 47830836387863) (lf 139649520484396) (lf 47830836387863) (lf 47830836387863)) (lf 12685107373) (lf 1826911) (lf 141304224686305)) (node (node (lf 6375596055) (lf 16107044943) (lf 6375596055) (lf 6375596055)) (lf 8486466157489704943750) (lf 1062977070777794724) (lf 3359023)) (node (lf 10847144907794593103878) (lf 62127843418185) (lf 68727060930605) (lf 3539307)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 14698586323) (lf 139104127393965)) (node (node (lf 1140957193) (lf 109961632350236) (lf 1140957193) (lf 1140957193)) (lf 62126769446929) (lf 1794139) (lf 17114833147)) (node (node (lf 120407194837147) (lf 14362001472) (lf 120407194837147) (lf 120407194837147)) (lf 12819325103) (lf 9371954918370892693662) (lf 3178765)) (node (node (lf 35736342732817) (lf 14362280022) (lf 35736342732817) (lf 35736342732817)) (lf 8560262142083443753096) (lf 66527500755045) (lf 3408201))) (node (node (node (lf 1105927) (lf 11543830572) (lf 1105927) (lf 1105927)) (lf 26941055131661) (lf 121510599237781) (lf 140203907735783)) (node (node (lf 1204243) (lf 1597480) (lf 1204243) (lf 1204243)) (lf 1368215) (lf 53332555816989) (lf 141304224653533)) (node (node (lf 51131384569877) (lf 15302418532) (lf 51131384569877) (lf 51131384569877)) (lf 581699) (lf 9445746397716005191888) (lf 3277079)) (node (node (lf 2886000675) (lf 138553901154406) (lf 2886000675) (lf 2886000675)) (lf 1053962173398220994) (lf 62129453998121) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 15436144742) (lf 40134926082057) (lf 40134926082057)) (lf 8707709974640019669132) (lf 8191327264458147414166) (lf 141303419363565)) (node (node (lf 46730922074117) (lf 13087637548) (lf 46730922074117) (lf 46730922074117)) (lf 1548349) (lf 123709890928845) (lf 141304358887615)) (node (node (lf 8117288054694580748428) (lf 13422755912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 117111747289221) (lf 128108474425541) (lf 3178789)) (node (lf 125905692565667) (lf 8707854109071898083468) (lf 16846266603) (lf 3539297))) (node (node (node (lf 918828891648401540) (lf 1695768) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 53332287332377) (lf 2056403)) (node (node (lf 14429708439) (lf 13893058618) (lf 14429708439) (lf 14429708439)) (lf 139100906021037) (lf 53332690001951) (lf 3162371)) (node (node (lf 12819112095) (lf 16912449615) (lf 12819112095) (lf 12819112095)) (lf 99135754527527676485877828) (lf 1612349146718330918) (lf 3195197)) (node (lf 22542605918217) (lf 53331750363153) (lf 68726792233005) (lf 3375473)))) (node (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (lf 102815948431523) (lf 14698569875) (lf 62129856929895)) (node (node (lf 5435957257) (lf 117658213859356) (lf 5435957257) (lf 5435957257)) (lf 97318457409680) (lf 14832853203) (lf 17114816747)) (node (node (lf 102815008776339) (lf 16107044928) (lf 102815008776339) (lf 102815008776339)) (lf 17114325167) (lf 12986944728738600517712) (lf 3211535)) (node (node (lf 53328528744465) (lf 126458870415456) (lf 53328528744465) (lf 53328528744465)) (lf 876623) (lf 62129454243881) (lf 3539273))) (node (node (node (lf 581639) (lf 1597447) (lf 581639) (lf 581639)) (lf 90671650296583557193433100) (lf 990910679573217428) (lf 140203773485231)) (node (node (lf 1234000593027235859) (lf 14227767336) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 135252682260630) (lf 53332555767837) (lf 1153060609606910172)) (node (node (lf 85837127663781805736280076) (lf 1597560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1859779) (lf 9445746396616225063072) (lf 3424537)) (node (node (lf 15235063971) (lf 139654083887216) (lf 15235063971) (lf 15235063971)) (lf 7315529805) (lf 132506789404873) (lf 3178845))) (node (node (node (lf 1155085) (lf 16912449543) (lf 1155085) (lf 1155085)) (lf 7449468971) (lf 9076798001593970114710) (lf 141303419314385)) (node (node (lf 10537312389) (lf 116559775957036) (lf 10537312389) (lf 10537312389)) (lf 33539064438813) (lf 123709890863261) (lf 9445881521099734106302)) (node (node (lf 8117414157133615890572) (lf 14228774996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8412634141899923931268) (lf 125909316706469) (lf 3424553)) (node (lf 125905692565637) (lf 778319) (lf 15772442795) (lf 3506533))) (node (node (node (lf 9961593105864873607174) (lf 15301640216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622125) (lf 66526963769417) (lf 991333)) (node (node (lf 10330573015638421454868) (lf 125356808634426) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 16980091037) (lf 105784551419033653416149022) (lf 3252619)) (node (node (lf 14966579355) (lf 117661971955796) (lf 14966579355) (lf 14966579355)) (lf 114912455614661) (lf 131407277777063) (lf 3375425)) (node (lf 10920688686960707141640) (lf 101553901283135817486237712) (lf 132507057873069) (lf 3482023))))) (node (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 132505178579089) (lf 132507057823949)) (node (node (lf 1302663) (lf 17046683672) (lf 1302663) (lf 1302663)) (lf 26941055115281) (lf 119311441764553) (lf 17114783975)) (node (node (lf 32437673631771) (lf 139650460008506) (lf 32437673631771) (lf 32437673631771)) (lf 35738356244511) (lf 140202833862871) (lf 3350935)) (node (node (lf 35736342749213) (lf 14228062292) (lf 35736342749213) (lf 35736342749213)) (lf 128107668906181) (lf 9076870068535266394278) (lf 3522881))) (node (node (node (lf 10000375941) (lf 196615) (lf 10000375941) (lf 10000375941)) (lf 129205167022243) (lf 121510599237843) (lf 69826572574767)) (node (node (lf 14026940557) (lf 10469965852) (lf 14026940557) (lf 14026940557)) (lf 1548437) (lf 14967070875) (lf 2072701)) (node (node (lf 981886983952629915) (lf 1597519) (lf 981886983952629915) (lf 981886983952629915)) (lf 11806208975238779502624) (lf 123710025212113) (lf 3490065)) (node (node (lf 88521290514576) (lf 126459138850916) (lf 88521290514576) (lf 88521290514576)) (lf 1794253) (lf 62129454227529) (lf 3342667))) (node (node (node (lf 1122313) (lf 1695879) (lf 1122313) (lf 1122313)) (lf 97318390292645) (lf 1540282755513507910) (lf 1974385)) (node (node (lf 14161240211) (lf 16107044904) (lf 14161240211) (lf 14161240211)) (lf 11584834534455803985946) (lf 68725718491165) (lf 2089087)) (node (node (lf 121506572230805) (lf 13893173320) (lf 121506572230805) (lf 121506572230805)) (lf 97926681115943859833552900) (lf 15504007331) (lf 3244315)) (node (lf 1351717) (lf 14832771277) (lf 131957033566408) (lf 3342687))) (node (node (node (lf 9887797112474236461060) (lf 11543085080) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879702699) (lf 66526963769431) (lf 9445818464107209818288)) (node (node (lf 1237015) (lf 131952938975276) (lf 1237015) (lf 1237015)) (lf 68723839311901) (lf 139103053652125) (lf 141304359002353)) (node (node (lf 4228112411) (lf 15301640271) (lf 4228112411) (lf 4228112411)) (lf 127008023060679) (lf 1062977070778040484) (lf 3309867)) (node (lf 56627600613411) (lf 1958095) (lf 68726792478765) (lf 3539303)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 132506252353681) (lf 139104127590605)) (node (node (lf 1695919) (lf 10469507100) (lf 1695919) (lf 1695919)) (lf 35737416572945) (lf 119311374647496) (lf 2023655)) (node (node (lf 10404369013426501148690) (lf 647232) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823216705583) (lf 140202699579551) (lf 3383707)) (node (node (lf 18143888220177) (lf 125358687682646) (lf 18143888220177) (lf 18143888220177)) (lf 8560226109437932765320) (lf 9076870067985174806694) (lf 3227975))) (node (node (node (lf 13221666949) (lf 327687) (lf 13221666949) (lf 13221666949)) (lf 1053944578930204834) (lf 121510330785941) (lf 110621361574202983892762670)) (node (node (lf 14027071633) (lf 12482723880) (lf 14027071633) (lf 14027071633)) (lf 1564839) (lf 1810525) (lf 141304224768189)) (node (node (lf 51129237069845) (lf 14362894422) (lf 51129237069845) (lf 51129237069845)) (lf 1441187619047604256) (lf 141302345490593) (lf 3277077)) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (lf 1794243) (lf 57731139051561) (lf 3342673))) (node (node (node (lf 22541666230281) (lf 15033491552) (lf 22541666230281) (lf 22541666230281)) (lf 6936768500368374268044) (lf 119311441748119) (lf 13577312605488242360368)) (node (node (lf 46730922074131) (lf 102266124582956) (lf 46730922074131) (lf 46730922074131)) (lf 1126004373065261210) (lf 139103053766869) (lf 210015244501054)) (node (node (lf 121508719763613) (lf 125357748158536) (lf 121508719763613) (lf 121508719763613)) (lf 117111478853765) (lf 59930162274341) (lf 3440925)) (node (lf 55528088969221) (lf 15906611405) (lf 1630363545496281130) (lf 3473761))) (node (node (node (lf 95118293082253) (lf 1597464) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 66526426882073) (lf 2023651)) (node (node (lf 10256777031044682629126) (lf 12482773050) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12685107357) (lf 53332690034775) (lf 141304291885280)) (node (node (lf 6375858207) (lf 16107823216) (lf 6375858207) (lf 6375858207)) (lf 1646665) (lf 1892455) (lf 3457327)) (node (lf 15503515811) (lf 44535388905489) (lf 62129722466349) (lf 3309933)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (lf 10994736881380318601250) (lf 14295916691) (lf 8855504637150434525356)) (node (node (lf 5435957261) (lf 10469629980) (lf 5435957261) (lf 5435957261)) (lf 91882494582086001678942224) (lf 6376104027) (lf 16980599019)) (node (node (lf 102814874558611) (lf 15033172032) (lf 102814874558611) (lf 102814874558611)) (lf 12819325087) (lf 9371950412022486253726) (lf 3195149)) (node (node (lf 53328528777233) (lf 138552827412566) (lf 53328528777233) (lf 53328528777233)) (lf 647245) (lf 57731273498665) (lf 3424585))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 33538393350181) (lf 119311307415701) (lf 132507192058031)) (node (node (lf 1543675923) (lf 13422362664) (lf 1543675923) (lf 1543675923)) (lf 2023591) (lf 51133398294557) (lf 141304224653501)) (node (node (lf 85835946946058649289785356) (lf 15436636262) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1614019) (lf 8302034753247350751392) (lf 3326231)) (node (node (lf 1306066984232058915) (lf 139653412798566) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1679437) (lf 66527500509225) (lf 3424599))) (node (node (node (lf 79791760605864921497911300) (lf 16107233392) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488437388) (lf 9076798002144061571222) (lf 132507192107217)) (node (node (lf 10182981046450943836164) (lf 109962706092076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 35738222026797) (lf 139103322218709) (lf 140204578693311)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125907840311429) (lf 128108474425509) (lf 3227943)) (node (lf 15369281699) (lf 1695823) (lf 15906726059) (lf 3391845))) (node (node (node (lf 647185) (lf 14227767320) (lf 647185) (lf 647185)) (lf 16040452263) (lf 66526426865737) (lf 1859795)) (node (node (lf 963857191810515078) (lf 116560715481146) (lf 963857191810515078) (lf 963857191810515078)) (lf 139100906021021) (lf 69825498701855) (lf 3187075)) (node (node (lf 14966595743) (lf 16913129596) (lf 14966595743) (lf 14966595743)) (lf 99135754527523827993837576) (lf 1612345848116068390) (lf 3277117)) (node (lf 26940786647049) (lf 62127843385361) (lf 110016382146554406048989228) (lf 3408241)))) (node (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (lf 129204227498147) (lf 8043744303020015894674) (lf 69826572574827)) (node (node (lf 3288604689) (lf 123155772080156) (lf 3288604689) (lf 3288604689)) (lf 131953275027628) (lf 16846135515) (lf 17114816731)) (node (node (lf 120409073901723) (lf 983104) (lf 120409073901723) (lf 120409073901723)) (lf 17114325151) (lf 12986944728738600517664) (lf 3244303)) (node (node (lf 53330676293657) (lf 131956428636256) (lf 53330676293657) (lf 53330676293657)) (lf 876635) (lf 66527500755017) (lf 3162443))) (node (node (node (lf 1122439) (lf 1597575) (lf 1122439) (lf 1122439)) (lf 90673421238059478307651620) (lf 972894631594852500) (lf 140203773452463)) (node (node (lf 10134659219) (lf 14362001448) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 68725987057741) (lf 1153060609606910140)) (node (node (lf 85837127663781805736230924) (lf 16912449603) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1613893) (lf 15504023779) (lf 3473689)) (node (node (lf 11476983971) (lf 16912449656) (lf 11476983971) (lf 11476983971)) (lf 5436448781) (lf 132506789388489) (lf 3195229))) (node (node (node (lf 24740152582149) (lf 16912539772) (lf 24740152582149) (lf 24740152582149)) (lf 4228243495) (lf 1777753) (lf 141303419314353)) (node (node (lf 117108525670533) (lf 117659287601196) (lf 117108525670533) (lf 117108525670533)) (lf 68723570860077) (lf 139103322218653) (lf 9445881521099733975230)) (node (node (lf 1302559) (lf 14362001487) (lf 1302559) (lf 1302559)) (lf 1630279) (lf 130307766132933) (lf 3457321)) (node (lf 15369281669) (lf 909391) (lf 9224444023324234498218) (lf 3539301))) (node (node (node (lf 1187975) (lf 15435874328) (lf 1187975) (lf 1187975)) (lf 35737416622121) (lf 53332287234073) (lf 991317)) (node (node (lf 10330573011789929414664) (lf 126456320278586) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 139100905906333) (lf 105785658228184424664121374) (lf 3260675)) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (lf 119310502125765) (lf 131407143526599) (lf 3408193)) (node (lf 10920940892388331929636) (lf 101553901350691461298487312) (lf 139104127639781) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p2462740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204438a4ad9899e2b623dac81d0f692b5e1e785d707692b16060877989420492189c07d06261c843f98778941b0d4c21d4a09912620b433d867d0cfe22a4450889b158a228c5048a111112105c06d85a1141a135c44f869308be11f456b843e941b19fc44d882d0cfa22844498a091422036c20b8a0d088128265048a0d8cfe226c33e88a1158a228c1a688950b3e1a4c2418862941319fc44d867d114219ec4548899112620b456e856b0cde19cc33b8543141a28242204add958a228c33f889b0cfa228433d88a91132224c30285ff0c1e22941da89d70b32105421d845f0d252b6620a8440958b19f4450853f0cfe226c33d88a91132224c4168ac51422105c06d8ad9087e110422f89d70bfe15942c8869295b319fc44d882d0cfa22844498a1101b6105c444867b11520d3444a85b70d26117c23e843d09ae227a562c67d114214fc56c8ac50d252b6e29f834d0b7615a2562c67d114214fc33f889b0cf622a444c8893158a135c4eb889f0bfe11f456b856a95b319fc44d867d114219ec45485910ad2159c1a68605112a16c44524ad7869a2252562c8930cfe226c33e88a10cf622a444c845f158a14fc34684130cf210ec34b869906a60ed256ac63315a717ec3304ad18c6215142c24acf8a0610642294acd882a10ea565c5f90a821592564c6730db92b1e4eb8ac294ef1a5453b4ac5913a11bc4314ac3869210ea206c40d01211bde37b879f07412b0640986f8957f0a541fc8650957b0b3c25386e4957705ec09147f58ba2190c13c8273059906b636286c10bf6182c3fa41a9835202040d64ab987c20f9c3324ab7813602641974ab582fa129c2894ab3930a1bb44bf4ab18dda29aa557ca9d01222ab60898317059d2a7610d8a9c95570d342b24aa98ce61b0a553c36708b92a9608b8a4e9547150c2b347a18f420e82550c67d10f92a7e17682ce953b0c541664a9b85ae241254cc9190c0a247254bc6e9152b141c34486de952708741684a9189ca104c21e4a8f89e61b3a543c2cf05a205d4543481b85ee1b02387c70f10361b3a546c67708792a2e34b87f58d320ed23f0c7f50fc12a2610e8250950f09c40484a858a7e1592541c2fb1503074c1564a7f83b618442b3474d902e1d3253ec5350a7a05dc0d34a7b87960f2435e4a798d2a1af253bc6350db929d6385880a94e70d9c346845894e3278419845838b061b92537c34d0ad129b6135817501211d4638687508faf205c3eb4a6b8c1a1afa534c4150879299e2918a658e121f32531c6bf0d8a1a5c4eb4a618d12115a52fc9e1065d2976398874590261d1252dc77f0ed3205c3b44a5981b6293a4f6c9ed0fad295e30886be94ab27b43a6492d925a0052529c84b12ba0242528c4090a79293e20b80c88fb320243ec48f191e220dc00a4a4d8dd2245a525c6e910f528965128328949327ec1964a4794421f22522c5490cf1290e0be81248feb20743fa4a418c4a187451fc07d07421c7440987a0947b0cfc21f4a3b8cee10a42b44a3989b210f251bc4e50d8128d634a86be9467039c0644a3189ae10f24ffc9ff12ae19ec4aa4a2f8a3e28b63c287d18fa61f42515c41308b11fde40a87f69453192c3658a2794421fd2512c6cd13f727ec40d47e390121f8a511c4bd0332147a510c81d1035287e3f188091041287634d867893ff27fc4a7867d12a9283e4048806941b275c500c541141e15aa4ffc947124a2554438890d116e19fc4a48a0113fe1a2c347869112b225444a585a108de1a4c40387090ff228342f0860512a6286e1488a198c46192a506c871121a255433f8949124a251c50089ff0d162564348894b08de22dc34789510b421a4c40387090f9a286433886c3141a0a9c2e2843d0dda124250cc4af09ae25340cf8a1789e6147a500c6730cea1a5c34c86ab0d5a0ed41a9856b055211024ffca010b22255433f8949116e24344388947124a27fc50b86770a8215544eb8441054e1b0a50bc67f1292210449286790826105c4a5846f0d26201c3848781142215ac21686c305aa0bec17e88d7112a28561428a1383220cc2508c1d703be0052500c9550cfe25244a38925140227fc50689d70a821594507c42d0cf128364aa867f129222dc48688710d860b5417d82fd054e0a9446b88950ace0a140c886770a7e0cc421e89510f02117c2d08a0b8e12201c34949ff8cfe252442089250bfe27fc35b85430ab60ab4504c0db01c60052500c6730d2e1a645004a078826115a502c4e50d8528063558a010769280e40487b694030d4c2b249ff928e249433d89570c1e0ed420a867893fb178435f49fb903a1df24fcc46f129527de20984528e2301f402b871b10221c424fac0e105591c963c8870780fa1c1c39249f38986147a4f8c60903b6159a4f7c25704a606ec11849ed902e1dfa4f5c77f102b205c40a49e9903a1f824f3c005001e07824f2c1bd0a95278e19589e1900e277e404878093bb04fc09d80630212041c4edc00100fa1be4409871c93b304fc09d806902121c6437ec0010df71bf437d47db8ffa1f6a3c3c70d0f0d275e26784e107691ec640b87b093ab133426d83b493a7032c15649d180020e8437d88010f45273e26b86bc8ee31c6c4088770939b06940d18090939706ec11583b187620052260c3f10982148a4e4c4b509de147a4e3c467090221e24e2c34d0875) (ReplayFast.packedGroup 6 0x204e13c8b8686db0f8c1b6436987c60da21b5c3e306d51ee642387b886cb0f6c1b2436387b60d8a1b2c33506c90d8e19a8362876b20fc1da401380260ed2004c0090769004600883b4802b24e400a481192620052404c9410029200643780148ffb24f400a47fb921600523f9c92f00291fc649b80148fdb224c00a47eb926a00523f4c94300291f4e45a80148f8b235400a47bf924a00523dcc92900291e8649380148ef720f400a43af875e005219cc33900290cee19d8014874b0e9400a4337866e005219ec33d00291c163bd87048e971dec3a547378ef61cda389c77b0e2501f63e2807c80031f1400046ff8fe61bfa3abc8010ead1cce40087328f1f20043c7479b90261e8237cc8130df11e6640987be8eeb204c3ba471790261c5a38dc8110e351e2640887f08ecb20443b240bd8f1202f23b1c7890ec51dae3c4876a8f2f20243cb471f902e1c7a051c7d301451dbe3e987b88edb1f4c3cd47238ffa1c8a3a9c7fd0ff51cae3fe879884cb207413241b7903a06da2e7c7e90b9d1ca63f585ce8e4f1fb42e742658eda0992391c76f04c906de3a981b6817b1cac05e471f8e5202f2051c727014501f6391807c8e371c6c03e47038e3e01f2000c70300011bfe37f80008e0b1c140004b878daa174432a864293bb0b744ee4b0b8b6a2c2a3cfc3d90f3d2c4e2388b1294cf16c45334b2f85c62cba0d6c33703591fd61f387f4957b1a9455e4711806e1c424eac33d13a92cde20a8b3695ab1b9c56a41ed807607b21fec3d907f918be1ef862e8a030f7428044fd87ba13f227fc3dd09fd0d1e1998346868b0ccc1a24057806e015a1b2c03d06c90d8e01e836287f70f641fd43ff87b20ffa077c03901dd0d6e18c8b8680b30cdc1ad403f807e016202dc03f00b510461f0841081ef010407b41f3808607ca320c3e70c81144e1f28512883f0cec20f435d866e0d72321c3e70c85279619e89e48a970cf42a5451787ca145a288c3e50a2114561f2851486db0ce41b6436986720da2322c3e70c890dae19c836a969709cc5a547098d2a1c22562c14715892ad61f28ab497131a341b385848e431c8403e4ac180022b043984b878d161a843724b858cde15aa37cc6f900012e0e2d685b313512e0627686e496ff16e42c24773903a1dca536c0ad14d92df62a181c48b07160c15e4b7b89da1c3a14dc5070812122429a429985360a640484b79843a0b323a3c21f03891bee08680010df61d1a5bbc49f09361b7a5bac0410086218434582bc906f23d441b4b7385e62dc6351822105992dbe31986dc96db18242b64b6b8d46175c1664b6989f613e451f445b8c761b7222ac4550ce2116a5b3c68d06ce116a390c7f30e412b2631a8ac9168d11ce239847b10f52d9624f84a1059d2d8e47d890709e623e2334c5bd0c6a19a21c9c04707252d861b3845296bf186c3664b5d87920f1c1c54b5b96b616dc2cf88c496b722dc2d0895096b320c42db884096af0c7418f80908dc71ed440146e18dc619b43704b5587e619425a9c5bf0ac92d4629f8b46906f20dc0484b4f81ce13b422b4b4d8d2219e25a5c5db04552d2627784468deb204437a80008f1b20043c64807900e20243fc4b478d0e18d42c24a658a8e19e23dbc51f14ca1eda56bc67506761b0435f849d15ad2d1627287a78882110c209849087431e9c1d04b4385da0ab25a0c10115ce0cc259fc22b05a52cf62f086c29677121c5484b398826121c21e4b37899e12b259ac4d90916110a599c28514e1299e1f9869314ce201a580c7cd0a452b1e276845c8ee31dc403e4a8b8326148a508c47f16011c2638489c08e7b202439e4709963a262c44380e11156298c35786ab0196284415488cd0e1206444914a118d2a2c74563898a93af298c355869512f61a5c4a18b1d1316275c54588610cea19cc1a9856b0882036c50847438cfa2702386c70d0e852cc61468a70958f117c2418ac712b1298e34a8a6313811c7638e807c965f12041468b2294c71a545318b2d8cfa26ba531c69512f61a5c4a18b1d1316275c54586750ce6183c1a98a6308820aac2b54b2b86c215ca594c07104a929d6038815b13de094c577826f04e20af23afca750ebd2c9e2398b228e171c2c3af4b2580fa1ea4408871a96470664538ca710d252c8610689d0963f020c4f74b1d8d2a2bc258dc9df04091d76404875c9633076c1564b17879a15aa58ac5b90acd2c4e0698b009623081419789df93be1d72587c3f30a452c3616c8b0c8f471e8c1d04b0d83220caa585c29100aa08140818b098ebe1ff439f4b078fae1d6a582c475033e03f2577c0c515dd2c0e238834108492c060c98afa95ff0cfc2124afd88f22bee02a810295f301c40ae4af787a60572563c695128625ec54586970cea2b1a57ac3530ad52bce0e5820495e319fc4e047a585ae0ca2380c3a10e021e92575c07104ad1c263398af115da039c491869b120e1a5c3398af10d26201c38487810cda0b64575832b04f60a1418188ed057a094413781bf04612bc62c885ad0ace26ba577c17902512bb634980fd101a1d063e9874093ab19cc2a089d50d792bae34988070e121e041988191110d2ba61a8856895cf277c39e4ae588fa1a4a571c5b507e60de2570c4830d252b7e29f868d06ce16ec2c54add82f204920d6c1ad0d7e0f24545479f87e20fe41d080670f3e)) (q (ReplayFast.packedGroup 6 0x165c36686cf040a18a4316804f179912360f7848d0b2216f4102805512a9300e5dc82ad02ba2ff601481e096271a4442d8b130b7216fc1b5849317c92c4e2b3856503ae0f345dc815c960b157c3614aef85ae11d40cf80d3097a2c4c5828bcb027604fc2918107021201941fe80ef0e6e1eba2afc6050aa5156e23a819f120625cc17d860d0d861a5c34c8b9d0ab6229c16c80d3097a2c343bf87850e9a1ec43e8813f084a148c02e833f07d20f522adc2fb0d861a5c4b98699173a19b4038815d02b20aa45dc80d915de04a4594817b037e0af2061c9870186154e34289aa891b2d7c2c342658116020415041f5944e192a061c2910c8e220c481897110b2261c49d8bfd11d20b5c5ff877d0efe1e043a6873d0ab6071c0e480c3091a0bf4453819101a62bf44aa85bb13662f744e086e9134211d45e584bd020627740fa820b060a1894132448d8b22220c1488c050f021e5c3ae873d0c8e25cc4c382ad01962f8c24686c30ce61a5434c8b1d0ad62e745ee833f069626cc4aa805508f20ddc10180ff06be078c07382bd0b1e09e4321448d8b221e0c3a987810e7a0a44441885b12e6261c2f086ab0c1e154c2af86510cf22e741f48419094626542318c030b7626cc1b68bdd13821ba44d0848d033e0e3402381029807220c4c38955091e108c29b89a097c71a5c2ff86c28187261c441855b038e0a445ff877f0f620b5c06186b705fa159c2b688a70a7e0cfc06989b317ba270437489a108ea2f8a061c9871106156c0e581c9038e0a4416b8c0517fe1e0c3a987810e7a1dfc3b4897312e2216449d82ad0196030c4d9859d17ba270458e86e90d8626842f0860f0bfe2afc58286510c962e741f886250c3a12541d0870701d21c12061c2ad10b625cc29f85690ace0f2c01785e10d5617fc33c8b9d018612a419b80e502b207bc02e81c51803081c121455b85220b5c6028bff0f021d745e48955180216ec4d98bdd18062c7445382fd0ab61b0a602c68b0d1e27045ee89b29803300435b82fd114e300c4d9853f1809300e069819105222ffc3c0875d0efe1d3416b897110b224ec2ce8bdd040a07fc4e0804f03d2079c3748c02980b0a942b34c0185222ffc3c0875d179225544b9855b0d8619cc34b86990aca0d2c5ce455b85222ffc3c0875d0e7a1dfc3b4874d05ae25cc4b8885912761784355860f0bfe091411f8b9d041a082c1078c010cf214fc2a1855b13660ab42ce8bdd01962ee410289c1114e013c37481911807268425e89dc9803125402e897110b224ec20c84a9132a056423188a70322034c5e1806501fa0e84076870697ff0b5c3d283310612067c4e086e913412ff64b982fb03b6184415686c30ce61a5c34c856b173a00bc1e6825504ae099c11882a1001e0204094815901c92116004884497f70c245864bf985fa1b025fbc1e301ce0af238cc78d0e312ef64888bbc974300245d04be597ca11625fac30b061a1c0a37bc3fd0dee1ea2581c0d3097a2c4c39d87b116052fce1848a8e97e317443204bef833e064444f4bed8522067c211832e97d71f4428f4be988922f9e3da873897cb03d4289845288471e143e887810f2e1cf42114be3897a10925f0c75317bf186c3254bdd86122f6e1948bd993f62f525ebc3f507d62f325eac6230d991e3e381878f06c92f4e3cb87f897a306f433c4ba380122e8a5e7c60d0d892e760048b9c975325cc5d98ba8979b13c427b8a3e9797013c0ce8102979301542da8204978f08340db4bc5897a147a5e1c28700c209125e0c8db11ce182c5d8c00917612efe00887ea977b004c00880090ff52eee10287630f392ee606e80d90ff92e9647a8ba4976f1cac39f4ba597662e925dac3ed06f51d9e1f88a3e842b00043b3821497671b0436286970d3218540044423833e108a5d8c01100261f125d7c3670b0a2eb633b8452884711d402a85b507e62bf41bd84230a452eae0e389d28f4b0a143d24b99832612f423a8b9916252ea636086c50d2e1a6430a8b9c974f004c0088800974b1b0436286970d3218545d1c013002223c25d0c01300221fb2571c05508fe2b8a422c01310892e7e3e184fc973b004c00887fc9737082c4ed4b9987e62c0639e8b00972f0a243284b958ca21d743fc4b93851a19425c8cb8f11160b5c4464b8f85b20b8c4674b8d95ce040a5c5c06107ea028a5c3c1cd04092cde343863b0b092abe4cd85ad1181299e33a843c93f3103c375853c8f8f1c1c3e349438c7615142ef49418d22049407a817d08ad24f64b2848110e924e65b284e3022e004435182ce926f200423787f2926b204424088009263271c4c6846f10f524be35284ac925b221c2418958925324a44fc8870925311ac2418878924f249c43d84831299249e240847d10e1249622a84570d1a0daa485c5410cf123561e783cb088122d60e2866f0579224e352884b059d21be18c86a10599163625086a505a116262c4866f0b19212e09083ae908b004440b483f866e110241ec21b043a1ee4048482d85e62aba40ec47d14cd005642b80149023213c408480990be2022400c82910011ff642d87fc8ff720ec3fd4817909624b23f9c84d0fe51fc642a87f08fdb20b43f647eb90a61faa3f4c8610fd11f4e41887d28f8b20d43e247bf90821efa3d0c699166d0ed642383b48ef721143d04035806a1dea19cc0450671) (ReplayFast.packedGroup 6 0x3641564a138522284a0c2c107030a04ea520c6510c960fe41f88a409927107433c4c9186fa1982647c53f13e132360658b1882c305840b6851e9917037406c881683a31bd40e84c898c661a7436d4c879056224451f4c85850a320e0cf8330990309fc185832898ff16f463ec68f0a8e07bc2c3462b8c561b3263dc28f03360cc263cc67b018531de241894898eb14643794c7395fe15aa638c53f18df16ec2b34c6392ce24cc4288a3e8187030c3cc8c6298db27841944c6b851a22b2634c4190cf1319e34586de98cb06445984c638cfe22f2579c05102052a9e3468aa68eab012457941d18eaa0742630c19b0e05315e62b810098bf150c2b54c5d8b7e01620e7c049039e081262dc2050362080a62cc1ed0405315e5fb820298ab033c4e8479981861e64612c67f13112c9659283fa94a325dc00980090022202250ac68b0dc91e660618c2511ee21dc3cc8a150b5a16dc2d085b3130225244c18985189a181429f86970d32156c4224a1590ee315462b898514a2203c3c382d505f60bf448988dd142a226a528c69315c2117c240894914a225fa62bcc5705f60bf448988dd11360c246108b2f0322297c3be897f08be288429c84ed0d9d315e4c582d505f60bf448988dd11362cbc0c8897f1662117c23785390a0e25f262ac6c50d821a5c34c88450c1e314633e89808f3323dc3cc85910b5a16dc2d085b3130225244c189851566181429f855b0dce244c4c58309033e314416a832b0efa28845f986cd12fa186c5c44c5197c61b0c34c88448f3323dc3cc82d518aa262c6288ab30902244c3498309033e278a628c64705aa31544c582fb05fa244c61988dd11360c245ee8c2118a206444c1877d0bd2297c5108981090611bc366853f129225f430d85bb1711315637486e7122625fc4c28481186d314e0cf832a8f3323dc3cc898b18a61b0c34b8699108a3154559848112261a4c184819f101e1e1c6108bfb065e237444d827b00e22bac154815c98ab1b0c34b8699108a19cc4c588f718aa237448982890c8e262c61082d718a21e045ee85e9141e260c4c08ae118ad315636186970d3219cc4898647108a23dc184829118aa226c16c819117ba297c33e89830906260462bc55b12913156422895d00e205740ac80d901ba04a440b808b01020a846144c538f32262c2f0867d1302184430288dd130a244c628c28906123084378877d0f021e0c5108a0f0ea61b3c349865109da117c1f48536984f3084489484592ba21123ccc95b12ba212434a86e90dce244c4bf89850522120461b819f184e1a4c16b82d914be203440588dd06060c143e887530d861a2c2f086150c062afc328864b0e3a0fc430d87990dca13b428f84c9092a21125d3c6990d2e21d40048ba6989f2c743604c4d8c0a1af2625c2d505f60bf447788cf111a31261428c47832229c25dfcc3d177d3116143820498872ef4305891c9883013c0c78102987f183430a8c3a987b18143078c3b92de004c004801100292efe4d489690c16004c0048bbe982318346084c3991ce18144714c378b660a4461ac19f14e130ce144829111a130c6027819b02052e9e43a86970d322e9a617c1970a4530b6347887e98570b640cc832a9853074c57580128c431be437e871d0c421e8a613c307031a297a612c67f0185308e47081db1335308618487a4983f01541004c1d8962147a60dc039006e0402526ca4d1245306660c89bd0dda269260cc6e90dce267a60bc3d907be193a60ac3bb07721092609c2fb05fa222a608c6111351297e2d9829114be1a4a2a7c33b067a19e2140c28104be098c0ff854f0c95303e1ec83dd0a4130363638c0b8a321bc2604c189060e0caa4b1c9630dda25b2603c27f060a0ca2602c9230dce2472601c6110d852ffe147819b065d2b0656080ee978b0f7c1ee86ca83f313dc0fc430f861e189c3664aa9955215aa061c0c311912c4e45d8b1296a70c243674b138012004c00887d2960b0c245ea40c3818626fa211c291033e108c19846b18eae07b22f1c6230d95157e30f85e30c9507e618886ce818725cc4418987018607e44dc8a2905aa0bec17e891f11d2229c142819101a60cc43c0873d15fa25542af86730d2e1a643588b9d0aa62bbe1a58b528abf157c35e40e981d203f2514c9730d8a1b042fd860b0d322e720fcc0c3120625cc441898703f219cc34b869914c62e7451482d505fa1ac448f88a705220c245ee819101a62c344d987810e7a2bf44aa855b0aa528a64c388831206030c0fc869712e61a645ce86c50c1e154a0fcc6c105f60bf44538553123e0a4436082d503220cc43c287d10f061d4c60280d30d7a17844b9860f0bfe2e740fc89b30b3a2f7432589c10c361b6c276850b0a0a26544d08463178907e648f829106621e0439e8afd12aa1e0c3a9877f0ed21df45108c0511d2191c42d89730a7e16ec33c8419094626542318103008e28a44e086df0db60c745ab861b053e192c32681f907d2091402e80b294530c245f986cd1342186c29c853b07061612061c0c3123d156e1a585bb0ac912362ce86231451030e481897312e2216444189871276030c4dc86ed0dce26844e083090ab623a41428bff0efa1dfc3c0878514421d3439e875d0fa22fcc4ca869115de229c17e8b050ce619d434b86990d562e741db8b1313560734601848d1366))) (q (q (ReplayFast.packedGroup 6 0x35c657380fc9a870784156489392f6004c00887e887ab1e041974249930e104c4ca424780da001401880250492091c12582cf01660f540a281248243048400780050766224c6a182d09adf19bc2b3438588ba0e1422b4d6d8bfe1afa1b4c04506d135ae21d843d005e02fc19e4d69902a1aa26b3c35d088135963da84469ac7106c079845c9ac30fd40d085229abf0bcc08b815a9abb1a8418c86dc8b9f187410785ce9ab7107c33c4d598dba1b6c0c085109aaf138c26880089aab10fc21e83c906b90b86170888e9aa719dc2204d51882e02fc22047e18fc2192a69cc0c51a71353e185862d0d9935365a586e49a971a6c17882ce9a9312bc3604d4792260a3446e4d45887a10ec06d83369a8709c41154d4187ce0f9436d4d3f9a7e26344bf846912f9263623a8463131934fe43b887b08c221e269ec2f112060c2448f41ad8c0a06b435f86730ad534ee0cf8d329a7305e407b4ba18b0e0e142c74a31890a28c244cc5050d3e1b7a3f2c899174111961b0846509e61f92659c413090a135c6594d3792e617fc3078b9c9a6b25cc30585fb173934ce02a847f020534c634d86a514a131a634f868918d12c5e1e98b169a5f0b741624d2d883a03042564d2b85f227d2694c4b509e2147a693c6f50f160d12692c7570e0529de373868714ed348e2dc8a84991f16e46474d2189ce182c3614d1b8c6215145c44669890e27da206c6691a36103268fc019068d2d462dc8b509a3b141c37586da9a3718d434386db03021b7204cc09d0132148263cc48b18f1045608a84ac9a3318a451f4be993f6314a0c5c18b09ea2fa408044ff8f8213fa68bc1c70ad134563678a470a3d28e60708a3883eb07d43664d13819e035437c4bd38ca22f4c1bd4d11819603ea687cbd50c4607d2686c28f03420cc2685c4f509de28fa683c7870ec6341a684c2770dc1341e1018c7b06620ca412f81890625341607684489a070d342b64d018c4e187c51f4cff86562b9c0804cfd832627ca67dc41313892d3e25780cb169d33e60e38c4699ef188c5954cf581c210f2679c2e5065133c634781ef057933be1f9852099cb33942b24ced8e361c54033428386160a0c1974ceb882610ea674c5450cf1339e267843c8ecf0fe43b346458cd61984136864499cb00c402c4ce3945a0cba670c3f30b6a193a66ec5e90c9533660bb851099ab1a6426786c0974b2e944674cc3833e0cba3f2c5730edf1f943b7844698971a5c35f4c3784f219025b1c903186e2d8c33f88f701b6038c4784c37915e2d8c66c8591120619ec33e867f120a23f447b88690a86075c66a8c37120216fc30288f30ad6120c21c8c4b0d8530de61b89030cfe23dc5b180e1111a21a433e88fd03ae150c33d890519b2164466e88f3069a15ac2ff86111986233c4e2845f19c1337632389030cfa23f42a1867b120a19fc47b81d719aa30dc33c8cd906de1a3c2e24c37920619f447e81d70a8619fc47b867b120a2d8c20a8431186e15aa66cc869115e2d8c66c89030cf619f433f8cdd120a23f447b88f30a86075c53f80e10b6e159c467888d0c0a2404670c8ef18cb2e446324cbb80aa32ea66fc19f052201541f985b502061cfc39e87530f021f34327832f0d9214825f3c44917ce03f266cccd911e6240c66ec67d0cfe23f447b8cdb8a86075c5374cd98906240a66bc4130cf1335647a86990d2e30dc57a8ba2998723d42678cc296c72d8c47b8cd38cfe240a668c6050d7e06b43398564999f0f242b64ccd8f020c9a5b1cb6312052c262d78055040a2c240804cc58e561f3a623c291179130de47a85ff0c1e2e8a58dcb1b06612d8e47a867b0cfa241447e8b6309ca0bf45f182ad03be075c478841719892d8e5b1867d11fa19ec48288f5111a23bc61b82d505f6233c6668ad9115e311c0ef81d711e2105c22086b309c2242c5d14c47850a2b6416a8ccf0882110c33b845f0ad221a42c88c46999f23d435d84e10ad615045d14ccd915e0d3447982850b6e21a40c8848314e1332e5318c4c999311f45914c37915e21a4477888d11ea2c6415688cf1722077c0eb828511e2105c61b88fb09ae2f8c662ccc708821a641a98ba2986f12045918c370b2216dc2d0890111e623fc302834d1509330e2708ba296c723bc661866d0cf6241433e88fd11ea19c41568cc709c2133c5d185ff0d7e135c47d84e5111a12bc0ed88cf115e0a145c88cc50332240419886e70f0a1f44348893116c6147a663c4410ac61b0a662c67d11fa330c15688af0b66076c46786710cf6241466288689987330c4574cc583222cbc59888fb08be28c2661c8ef0cf6241417d88cf050a0bf444682d50ce21a4434788f911fe168466188fb08ce2c8a661c4d7087a117c6258868998306341954cbf8ea61e0a13ac27504ee1b7265ec40307a932ee39e8102996f09bc65b4cb9822e0b3a65bc1bf0455059e09d813f02ce01a438b871c8e4b15d42b981e90e492d3e3a087d101fa2d3c28f47258e4a0d8a65ac2770c8132ce21d8cb1887a32be017835c995b1354202853c99570124068810293b703b407589da99530d346528568994f141c4fb4b6f8d461bac18c868b16dd329633b843e994718f436e4ca18ea6194264fc5a306c20de41f486610c3615ca64ec4f30d952db60ed8b6c9937034c0c88afc9933077c3e24c9781e6106c5394c9585f2) (ReplayFast.packedGroup 6 0x126c64346ff85ea1b0a2f5c0190e210f9e0cf8b30852b068414a833087cb0fe461743e180620d721ebc9fd0c950eb63828790810b021445d43ab86c2111a1d1c291065104d62f584c70d5104c637f872f01ad02164b9867b0109023e1738a12810b0214488408d826a04c428f408592ee0f5c04289730b660a440468303075a0eac1d1893d12f60c245d183e110ea36e4349880b0ea6210c34d82cd059e24f44bd8085011e0eb426b8db70d8634e42f0864b0c4625ac678822b049636ca1f0c3ad07560e8c18482f117450f5e4b98085052216cc1eb82d506521e0450788f50d250f5e4bb808d12e6021414883ab075a0f841f283a307ce236c34d835b12f621d46dc8a5f030606240cd81910fca137c29b83d7108725844ae43d792e602142d98db90d26202c3a9880f0ec6210c1eb848b0d86251c2f080550c96080c62d86230c4e07b669281ec92c319fc4b948db92e6236c47acdb910e9236e47a8977011a25cc04282910b660eac1d683e107ca0e8c3498a5f101e060c3c3876306521e9416c88db0fca137c29b8c79128e21d43cc8c47038e34aa49ec3e507ce2582046c973010a16cc49e8693101e1e1c4b2829107ca0f9c43a8cc3060602344b0c695142902364b98085052224f42d9896510ea067c53882d50d26203c3c38cc30606191c1d583ad074625ec378830917461a6c16782cd0d36023436086bf1b922b141258b42908f29245ea483d83ae077c3dcc417067515862c88a1887c7071c58d408592e619ec4bb8db512de023c04283e107ce0f8c17d8561053a199a2b0c97312de19ec4bb86ed12ca36d44b9867d12d225bc1f18561162a25ac33d897705f6236c1d183ab075a0bf43f282d51222023c04288bb053a0a142d08847157115864b9867b12ee0bec33e89690cfe25746da896f011e02141f083a307ce0aac0eb81df053a1ee455c8667082e1ae42b043e3922225cc33e89690cf625dc33f895d1b6a25bc1d5808f010a0eb41d183e30d7e1b0c37684e512ca1f9445d883d03b6236c14e828505c62ae42c888478b7e33244a3483d855a038c06d843918be1ee21f1c67312e619f44b4867b12ee36d44b7808f010a0f841f388bb07c6199453f829c87c725cc33e89690cf625dc4eb89110d3623d44b785910b7e251c41e86ed12ca2b94401880f101a28843c387d118420f8c46d483d92e619f44b4896f0b7e251c2c889110cf625dc33f895d1b6a0eac1d683e107460f9c33386c504f6135c27289650fca0b6466443e392de25dc423897b12ca20f41f188f50612370a423c68b1a810f8e4bb82fb12ca36d41f183ab011e023404283ad07ca0e8c41e88f517e60b6418489610fca348c6df82ad1a5621d40d58cc3018609ec0a889ee907b0bec4b28db512de211c1f1808d010a0f9434d86bf0d86197c2578dc1127a147c27989611a4636fc5a1825104ae009c41e4dc9811e02341d682cd059e08ac56281bb055936de1f183e5090a36da6e3c1db16852eb65d6858e9b8b045c65c82b10191370e1958dc1833e21d22b0c441087a1584018838706b936fe0e981d90f7136e61f183e508be11bc23d8db89b6b36d44b942bb8576163a6dec2af0dc936ee0f982bc9b7325844ae8db78d2227da6dac3ab075a19ec33e8bbf12ed350634a86e71a8136ce15680db01c61ee26d2c4e709a6004a6d0c8c7170626e2549c2f3152608746d08da51b3a36bc6d44db182d603f26d7c6830d0226026d6c24f038a09a41504dab801e03dc6784643917a26042d6898684db09b43214bf58702163a358c6b117e936a60e98d9d05e62a4c10e8da11b4a09546cf89890d0a26b26d3c69b146d36960ea8d9b04a92bd60ea861315e9368e4608291133d366e3008d9a9b430034549807100de004c351882c9b3f185430180129b3b074c6954d9b8c26004a6ccc6bf079e1b026cbc9c113421bac4dc4d9582ae056c05280749b270bfc30886990d852a4e179811b0d4a2a4a3afc5b315c21d7c5e44c4f89be313a6b5c4410f4e16fc6b54d9183b634aa6c3c2271b0d363e08d81589b1b075c1564d8b833a013c0804c5d8ad6159c1e48c5c9b1317e42b54d878d460b426c2c5f90acd360e3528aeb82360b3a39ac5fb0d7d1c3e390873501dd101e629870f0ef9091e5758407048d360630385f914a133363ae8ccc9aaf10f46ab8d54970f16bc5c34d7f8236056a2fec2210bfa18c42ef4d7d8d46175c169492f823624ba6b5c6770ac9358e65285649a4f298c685c4cf0d7931961198c6499bf11fc66f412180160482518c41314610a8e350869d0d3e2e8a14fc29f01060a8a520cc17148118861ef862098cb04ac63242818b520a025ebc3dd17ad34061ef8d008ecf0f643b34cf787ba342a4edc03913b52da61ee8b6898530be46144bcd87ba2f32643c6771ad52f961998d26912f225c6434b8b8d222f920cbc1971715164e2c98cf695931a1c56441218d4a048268ec6891a392c5629f8b148ab714fc2ad4aef8c0e2bba5e0cc3d1781348e3488d629a3716f468d4c8b8c0a348a61fc0e1191530f63018c3e987317fc61e4c11982230e24a1c69d12852cde2a28b369763236c5d84ba391ea2e8a5cec973173934c63518d3086db01141b6436b808a0daa449c97b0012224a6bdc59d052207fa6bccbb7020128f60658a3c9aef08841684d75869a10fa6b9c6030d7d)) (q (ReplayFast.packedGroup 6 0x3b7e16d82e5120623a45a18a931dbd3b865418edf83b21ff276ec1d703be1ff276dc1d703be1fc276cc09d0a4538362678e0c99c70a446718cee9daf0a3c0ca832e94ff16ec29f8a7e9dab0a141718328882315941e284109da73a445f186751da31a641d6cdf1088100ae015835c86cb0eb41b24ecf96b626cc2d1895499e70a146794e8182363a02752c6111c6d027e04f8ea49d9b186c765c1e30b113b2608b8cb90cea0322763c1df03ae1f4a762c2fb16313b0e2a989869cb3106c72c4ec1850a2c644744ebf9aaa00c421f472b8e56202a75ec67f18a111862338461130d3aee4f485749d730bdc36086bf16d6385a75bc5410bbd3ad62308a229d670a445ee4db3899e36ca04cc09904053ac6254841e9d5f186c3684ead85da23aa755c3bb139228fa754c34d0b7e0e2a753c2e31cf93a9605085209d4721d444d4ea187d2148a60ec4f118393a7e3068256836306c42bb4e9d8fa2203274dc67b0cfa26b274cc36106ed20fe19d883e9d2f1b346a7862917993a56304829904ad38de34d8e369d270c9428f4e918d861b0430286f09d1f139c4494e8d9d0609ba745c2e3050a2c8a226c039007a1132744c66d1cdd3a1e30285bf0acd3a163088c5e9d070af40df82cc9d03134c0ab426f857a0b3413781f29cff07644084e7d850a0cc2612c67b184939ee17a8c029cf3147c1dd84b10f350a0614083129cef0c34660478f87b61e3a73ac3c91cd539ce26784e1084e397c33c83b50012004c008833c9cdf39bc3604e7193c21a4a737c6c30c1a1bc2736c18d0a3d39ae645860500b200c458a4a4985aa34f417d82f111d2240c1428a4917e539a661589fb93f62fca733c68f03e20c5415e4e658cea1064731cd350d85398620d80f301922ad46914caf883603cc65780c89cbf1a5c6744e23998e2f8c7114e2d8a8e38b272ec02500620e3a548c0e11521396e06d80e30a9d396608b80c89caf138471ec009002638f272ac69d0d3e004a729c63f063a1b92728c02f0ad5393e2a3858e9c9b12bc28f41ed807607b21bec6e706f902c630280b09c9718042b54ae58b6e2b9222dc69d08b5392634f850b0dc9391e3508cb89c8b0d640ee856a846308c41294b21841e2c82721c6070bf22e72058c53f0b72322c5c486610cc629ec05884109c83184c3008b9c9c7f34dc6384e3d8022200271dc63b001138e6004801100261faa71bc2f50d7d38d647086031be938ce1a7843e948b29145ce4e318cc202c43314ddb89aa2e721becb510c0a322c1b4837d1bb538be34f8df09c5b07bc2c54e2b921637c2714c5c919ed389e51683309c4b14443724ce185223382711c6991be11c6638c83449c4322645ce4e1f8d2a1ba436d4c7788f631da70ec63b1739386e31d85450b1d38663018b9c92df05944b74e1789a6139c5ce4e158bfe15aa709c69d1215384621e837f0881383e37386c09c1b13846fa4e099c1226a42d589529c170c6415e4e098b6216944a74e07884221d445d4e059be215a2701c2f7059d380669c82bc9bff138426788929bfb106c33c4dfb890a37c46754df9883212b26f3c4db1bcd37de004801100261fca6fac0110012004c4084df38b6e16b44a74df186b20d4c6f7c3b51bdb004400983369bd7004400980090fe137a62708de78c1e29e250ac34d0a7e16ec6458aab132630e420984cf142937962a186789bc72bbc5ce40df89c6037a6f0c6c11b32133c5ce4d1d8c6a347267dc48909ae33ea6efc6e90dd626ea6eec4db099a2e726edc6350b7a19820fdc1fb0661373e1488dce968f16f45a34dd9869e110a6ebc6a10cf1375617f8c02988724742fd8c429ba716dc2d989529ba31b9c6264dcf8b6629c2287cb570dbe1b742878dcd8c7202426e5c36b08a537265318a369b8725fc26f889a9b831b0430184d3108936fe0b5810097030c0c5c04db9851a320a6dbc6350b0d36d615884549b6713845de4da9886615b42b281bd0a8200441da80090a9d2b265648635055e16226d3c677085a15aa6d2cb1d0e121ab4533898a9b3f104c50a4085810a3692549c0851525355e0428d569b3702146cf4d41810a366a692c0851b5106b604281ac881b02142064cd1810a3342614c085185100260428008802302140084bb3810a2eca49cc0851271004e042801294db02145364b57810a2d5a14cc08505312b5e0428ad693ab02144ea4a87810a2a1a416c085105902460428090939b02144e643578c260d5a68dc15302ba12840944caf956a115a06fc0df06aa110a1abc3570ad931e60428b65002200241da854e985f14fc1a986790d461a945ce497792ee23a25c5c2f71b4d2d7621d802f08792ae626784e11739297621d843d14f632ba50ccd1b0b7a0d9c4fb8b5d09362e722fec5450d4617f250ac487138927f634b8699173925ee20c892e92ef2ea426d84cd173a25ce34b8d7292df02ec0868a5d01dd25ae56f82b516cd25a61d984cf11751c464d989950492261c4aa83670e2227dc5c58965894a19e24b0cc1111d618244dd495d8de21b124a3c6a307662ad42898181059d24f64d9899512aa2b7c4d54911869a110a47ac8dd1806260246dc987114e13944df43bb8a3e0eec29048bb931222a427184d114a121d627284cf09c21f92421c9bf11d226e434d860d0d851cbe20d8dc48e23151c33b8367090e29cc4fb8b8b0082) (ReplayFast.packedGroup 6 0x3c0400c830b061a0c2418184750cfe25c448188e916e21a6c6a58e6f020a128470b84e9114e0edc6cc80d30de2191c464805f012f0284620873b0e7a1d343e6809681431c1c38d87af0e2a0ff4050882c80bf034c4b8819f08ea34ec02f8323190102863868751195601a409c405f86de034c02a8d3b16061cfc4d5870b191e3b3c102401980be19fc45384bd1dfe034c42c893b12e2067c23a801905c63bd43be877f0f021e14510874d0f621cf43e8813f084a040c60e8e6d0a460f04030809d86e63bf4315401980be19fc45384bd1dfe034c4b8819f08ea00644dc809d104a207c41187870e1a1ec43e8832f0506040c2128e6d014211c414885ea813b19fc00c89b900be229c25e8eff01a6216449d819f08ea043c3c087850e7a1f440818c1d1cda148c1f886cd013a3402087c19f065e015e14888c88033017c33f88a7097a3bfc069885912e2067c23a8647021e209440f88230f0e1c343d887d1065e040c2128e6d0a46028400c8c1506e60ff402b87a904fe1c6a087c64700be19fc45384bd1dfe034c42c893b12e2067c23a810f0efe1e043c287b10e7a1f442128103183a39b4291809d182a057a087c6470cfe23a402f88a7097a3bfc069885912e2067c23a832f17f6240c34d8e6f021e1f543e5870d0f62040c2128ab7067e345436684f704b60a5c02a83bf12aa0d0c4d585bf16d90efe42c893b1d2e26cc6478ec2821f229c5fd819f097a034c42c897108ea30745118eb51cda148c05084ed132a1cbc1db83eb077e305427489550f661274386875101fa04e407380bb021e2a9c3a489b31a9e1c82397c475033e12f429183e9014239b45118c1d065e23a4306864710b224ec4b8862b119209ec5818f031355057e1b9862a80bf3bfc0af86f10cfe25c449d885913721974474828d033e11d4197877d0efe1e043c28a210ed21cf43e88c1d07e21cbc257881b0d8a240c2f08efd05ae017a397c475033e1e143e883f1183a1df45108e6d0a460fe4775465d975225cc70b405f848a08fc02f8095041e083462a810288231a6c4bd8e6282bf057c175c67f1191057e77f819f02be1f243ea8a210f0e0cbc33f828505d61b3c27684f308210bae77f819f02be1f543c3832f0cfe1c3469d80cb1d823b0a0afceff02be1df43c08a210e7a1d7433f82eb12aa1974257872f1d850b1e4aa893b0d9e13b427989951cca1dd43618e6f1a6a23a44bd84ad1206041416b82c70d9a083c12e8bcc8eeb13cc4ca893b0ce61b3474b861b0eea26ca397ce9117c619cc34c8de28cbb3bfc0af877d14421e0439e875d0cfe0bac0cf84750a3e13b4279865d050a10462088ec28cbb19fc7618eff02be1e0433f8475033e147c279899509da148c736877d14421cf43ae82eb12761dfc3d88769183a303c78086470a9a104432e862b1796013c6c580d5019e07f40f1893d03ce2b0232ec3bf077a305412280cb05ae0ab448181d703be1a6c39787fc8c570ff43d587a90f3618ac38d441192aa16fc474865d13e2150470b42eb833e11d41b780551a76124c08080cb01ce0ab4367836f10b613b4279899508aa24941b58675083634847708e6b11d226ac1428b8682bf3bfc0cf8475181e3c0409586a718a60cbc13d828504fe0a3c78284af097610440af84f70e421ddc17582bf0cfe24ec4748bcd0c1a39bc74485c90d3230a45ce8bb914e91dd62de8b888cbb3a445f186730cea19b434c865d0b7e2bbc4f88bb08cbb124c46b894b191e372a0afcc0f0c8e1a9c29083fd0f561ea43ba871b05d6057c15f87990356020c052867f127623a473c860d0b9227ba208ceff1e0a12ec2578f0f06de01540cf832f0d4e18147488f070d8a19cc34d86cf1e161e6432e80af08213c160cf832f051e09fc23a8c0f1e02191c736851f0a461c6c1f487a91e220ff41dc8f0f04f6181478985bf0cca186c366881f0f623c142124f138cfe2552788c3e900aa0fac7858f0f8cfe3b0a786c67f11d13c2e0cf832f051e09ec3028f071e053c2633f89949e0f067c23a88250e1a040c782c67f01963b02781cf010d9a186c33285b90cfe24ec74b89b29e0319fc42c497b89a625ea640c0d30e761cf43a687b10f0204fc21283310656320463d801f07820a140b346ad8d5a1e62657c691195d3bfe33f88828e27183c361405788ea10942918103013a30541b983fd00ae1c4c3d7481b8d36206a77ec6cd1dfa1b3a773c049020539d634d82f71dcd363e6268e7519150946301822104a11dc62698d8e852f1dc414b43f189760fc42914efd89ee340277dc4e709a638f2701c5410acd3496273895d8c2a1b0a416c7d50a45091e42d869b105a0bdc55686a71a4a32e45b98e03059a1ff408d80090c2a257414c824689e313c43674e9389e23a4c3674473890211cc43b43ad8cea1a9435183ac907b0d3441e8ada9df30d34156883d907a10fa70ac5411c293bde17a8e6e99cf10546734cb1996233aa5c9c5a70bd20fcc5c94e6d89ee39b2050c1a1065e028429146d187be0f743684e8185ee3a0277ac19905c60caa779ca671cdd39fe73f82ac9dd30b3477482d09de3151c50e4eef91d60b6c4674eed86a215b275dc6231d753bae68086cc88e311c45874ee982f60492773c6c11b321afc26985fb1089025e291809702712a260e98a889d6b13cc75a4ee59a6a1bc2771c08100e9)))) (q (q (q (ReplayFast.packedGroup 6 0x17c14887c70d4e10844d98bd912062c145ee882505b21e1c453832f09be060c3cc4e519a6e140c4bd4e499c2a334e01782ac97b31f1c178869b1366167412d805f05222f6445384df0d8617846874bd99dfe0a440c88bd9065d096e1848b6304b60c0c02f87c719a619fc7054e2d98ae29d43ab8aa29c170bc434d868f0842154c29f8e2d1c162874156841b0832039469b8e5099a719fc12d868f0f8e1a6c21083031a96031c33c853f0aa5031e0638eb084b70c2412d8cd29c370024009854e84b70c0c3e382f11a96041402f8e1b0cfe1f1c34d8eff052226cc311859d1c5a229c0c88e4901a61b0c25784db099a096c5ce8b7111d1392614885e10c22192c47487ff05c61e1c5094e2d8d36137c6c1870b17c62e7270dc67f0aa5383e33f89b29c1b03cc72c4e0b8d1a14fc600cdfd1db90656178869b032a018460080cb055a071c5e1823d0bc2081c36182d1095e041409e4c018d3604fc09b84af020a1b0c16885e11801131629f82f1150a15a469b81211db912de25b84c51dd5211e1ec884686af0bc41ab4de78d22335a0c5c4870315057e234815e812b00dc04a45cf8bca173a6ebc1d51d09318634a8c609b97303c755441185ee1042423c037108d091e0ce824694331a6c75c45838d16160a0c5c68d1431057e076818a812b02540af450f8d16143a368c6ed0da1054617f81508cbb0bfc32e41dd800607726d2cb8b1ce934961848e688ee30bfc69242f585ee1dc2128c2f504a11e3e01e878e95130bb45444d938d2a383a6c3c68b1ca536063458dd69ae3134c6c94af58a862bd2643c041190d20b6348882c88e714642394d4389ae3832676c6e91bcd32063448e4898c336945314c598d16382a22dc68708b531563438e1a98531a3c71649618a9a25824b4c42112d130963028d8080570f340154c1d8b760da260ac8830b6621925fbc68f13652f6e2d9820295f3065419849f18322034c07e429791520bbc5498b71052e27c426e8af897972fdc0804bc585ce2ebe4748903127a371a137c26f1a722a7a5d2c19101a617aa0fbc5d30a9506260c481f6943f2f5450f8592964b0b447748005001e03046a14aeb8c1e2ec2562cc9b15ce2fea55bc1d916852a8e0c48c6094eb316c62c42979152036414b4a55816a1bf2513c055040527c66988aeb14a1211e02780551649066e5e28a27182d01460cd80511681208e1488bda82230c2416c884681e303c408880c8903734d45ce877589b61af2368ca2909b613345ce8d35189518ae3468bae89770a3466e44b1837a0cf21abc69b143a3ba425482d0868707640e987fc868319bc2ef43358b3e168c46442c7866a15ca141c283120a0bec467428385e23ab20fbc19b0e3902760a38d86812f075c551405f88e2006633f88c91dfe025c341877500320bec17e867f11d20d0c1df40198d8e108400c8683012e3bfc3ba819f1e0211d40e382ad01960a0c02f84af096212ec04e87990352052c0fb877d0f021dcc510873d1a6619fc49d82c71dfa26e20fbc1c718a6330c13d8237052219fc4748e9f1371027600c80971dfe1b1c0e386830eea0ab4065805f097612f425784750506067c780869b0d821bc404e877d0f021dcc510873d1a6619fc16388a6813b032c02f84bd18a6330c11b867f1279017e23a8283033e3c040fb809d00be040c6298cc30e721cec39e8237052228843d887cd0da23a4c21285230a3e19fc1998c150c5623a44dc8e97068226cc64789aa82a3054426980851b36087c12a4297903622a204bc30919a60bac36380190d060c0c185830d1dfe3c040e3877505e21a6c156867f012e12bc25e8e91127a07344d54097838e0bc415680cb1a96041434d819f012e23a414281cd04b626ac45381471d21025e17882ad1a960304082869b084208cc7378b7910462d943fe84e9004e0edc1e78d99052e095c323865f06ae032c23a8971127a26ac581809692e72ee4453493d91d2208c45341f788ea0a0c0fb805f19850066363842100311c3e01c870e81ab035477341dd83ba3a52416c41b01e6115a411ca931771207e3a6873a90370374404474980aa16dc102401980321d223e3c6830ee91ece45487778cf6229a3bac67f137d1d2661287128e5f3a843334715919619ec46447138d0626fa385c4e70e2517ae6b8832e80330064238c67f13410f563e384fc8033006477f82fd05e20efc17d8f0d06860c245b14343897a034c0cf847506850efe33f88a686873bd4123805f8f0a1f440cf8475013a017a14bcb65158a13a413283cf04ad0a0e0cf8bcb051e1cf41ea42478f021e1439e87d11db2040a04ec4f71a29017e23a8523183a1df43bf878114421ec439e847518361b440818425182a0ccc04e401980320c24181805f095e12f433f8903114e1a6c6a58eb90d86046c772415f802e33b202fc05f1dfe067c780801906160c3418483030cfe240c6a5810511920a140af8093048e229c069825a848f1a6c166885b1d722ab408d86f1012234841128b9c82bf1a6c1668d4b020a067c123825b114e3ae465c811b0de2348469a8b9d0d86089c0a387fd02be0ab212dc2e30662295409d424792e21c7434d893b0196034c68982ad114e06bc65c87fd02bf077c761410f8d360b3202fc01906120c0c02f84af097a19fc48188e9048e229a050c6c10d362e9202fceff033e) (ReplayFast.packedGroup 6 0x13f407387c10f8603ec3cd8721025a0fbc14780a280a3064467f81030e1e03bc097812d051e028c39886a9077a1e6a010ce7b0036104c22289bf05e6240c16d830912aa220c464805512e221641428c210efa1dcc5108021114e1b3c16282c3093225bc0b4820b00a2117c23f8a391341014667f8051033e0f52010c883137e0bcc48188c918421e0439e877d144208cc73d801b08260b6c184895500aa137442d812b03221cdc180845f0d9e13b441689251dba039c68882ac803739ec4df82f31206255444188c900aa13744b88859127626541b4846d003623a401080b99b22229a010c8e9110611b416d830900aa216449d8191161a33fc3be878101ce03ac3b98a210e7a1d743668cab0206032c16282c3020a09742e68a4f042a06bc0d981b50ffa311c1008359137216445b6401b85b60c241428c210efa1dfc3c0877314421da440a873d0eba1b3c36684fb09f2186c0fe84c7058a0b0c105801b03121d1408680eb017203fa00dccff020603ac08686fb0e96008400d86c904890bce46482f31cf60afc44184dd137e255455287b70d222eb44d08b7f18a623a43c08dc70e7a032c69d4b7f9106255426e89bf057e2a943db8691175a268423f8cf30f021cf469d87370196229c70682ef1dba27d239bc883032226fc67987850fa21e0439e877f102a1df45108413088a255402a885b12e224ec67f810301ce02dc36784ed02da249407784850e6e26842618d290d921aa2552c2e517891ede4aa8883132a11b415f805509ba1edc4748baf1b8e06440658b8d06551ede4aa8883132a11b41b4805509ba26fc4b8885912760a14679877d0efe1e045108769102a1cf43ae8a8f0d9e1b344d084f90c3607f426388a701c20bbc68b89f505622a9476e44c7850a06446558b41020603ac38286c90d52131c09983a10b9a090a364c5f50bce0e820fec1c918b607f42c88ecb1d9d0bce4648e7b09ba0c2c186830312aa220c02a89bf12e22d9c474828505e60b944d0819f08fe320c5a0877d0f021e14510873d0eba1f4469d80cb016e1b24222869108261c3c62b8d611d9e12bc61787a68d9325544b88859127626541b484f30f6e327467789b317ee186c4dc853f16fd0bce26e830316ce23a44df82f31a2e229c3648691175b104c5d68ddb1c171a8c4854bad890a104c6758e0b17592d9e6e382ed01c6036c5b887fd15ea2d9c5bc4d1789b2038417789f51b063b747648d5119721a8c6f846c9850a2554441899508da0da426e830b060601544b8885903222d0419880e70efa1e043da89e90e7a1d74364856f0a7e1a3c71682bd0b2216d40f18585137207f43188d171be2105461746c992aa26cc76783610d9139ee38989869bf7060c0c888a705f234ac26c80e10686057420b87a89a8b07346a24d5f85de27d2179c2d505ca0b9c47488a7127a2dc417944dd89ba26aa3d4c02b08810ffe38d87a907fd137634089be85e70bcc6c18b9d168613740388d5f06852eb65d68dfa9cf3181c2b24e7581c6036c4084e698d4a19e268cc6a51be11ede27983610b461edc731846507d60fd468c4a4789e632745238cfc9bf7104c567890b1bf539965498c3f1b8d1b263648446947b11fc02a873d0f2e34ec51e83769a8b0a1458d4b4996ba35123dbcb4909661eda731c521198a0de272cc0e301b60052728c497088d36162a08d849bb7132c6ed46ff8d361bfa727c69b1cf538fe3768c4c95f30a3c57c4e0b985e0daa680c53f0b722c542b28c2918d700c419b46c98d9215ca60ecc290ff92f6613d82850cd6183447446b186161ac25d6c6750d461a945d5cdf108752d9e352801295fb15042fc8aaa93db339c26b86ed1a6a299c4e7468585f60d0c15645eb8b5207342f48ed513da15422eecd9b0d850dce2f481cd0efe1e043c187d70eba1d4c2a8820506e619422bbc2fb156100f607180db100100ee01e803b0aed154e0b280bb0e1d13160c88a1318d60cc225bc67f04b512262ee81c30a95096e12d88c885773b7471f425b8cfe096c02f8eff05221f1c353842110b62f6434782bb096e131445382fd09be1e640c189cd065e07c43be878114421cf43ae86cf0d9a13b430d848912aa2bf45d58bc889130d9c2448bac898b096c5ec82bb096e240c347805f1dfe2c34562877d12aa28841b384890d9e1b34276861b16ce114c33b82b50b1d12de481868f1276216c42c805f05221f1c3538421132a12dc45384df0f32060c4e6832f03e21df451086cd0c36154c29f858f183a161a25bceff08c60a440c88b0d05b2034c2f5877d0efe1e040768a210e9a1ec439e86cf0d9a310427c84b71a0210941e0813e85772f6412d805f05221f1c77f86470d8e1a6c17884c51c160aec45384df0d861a1472889aa85770c5434d868f0256064419787810e7a326c4aa83670912325c5678ee91c9e1afc36184db0a522e745b385450bb60aea727c69b0fea175c5ce8615196e393c11544c58f8e0bc434d8bd90d1e216c12d805f0c8e1b1c21089951cb20c5c18a80910126131445384df139a1b0c3fa85530a7e34dc50e8e8105ea128c5dc80a70a6e07bc5d0848e898b3bfc23187c712762164148819101a60cbc2f5877d0efe1e040768a210f621cf464d89550aa629fc2dd84c5067e12dc2124e598f8e1a6c5ec868f0842352c06386791ca714fc7614bd984b6)) (q (ReplayFast.packedGroup 6 0x3aa455584650bf2376a27cc48b0cee15046ed89c4898f0c244818303137e137401080011cf6122c44183911a2e23a4453819111920a14198877f0f0620543a98411137210242df8ea908ca2bf46ed44659b3e27141b684171dba2b6a208c5ed0d5212bc4e28677082e3b7456d8a6f0ac226ca1eac24916c10e46000848b06060c2448182ed16e2376c1c88b790cea1a9421d834917390e4642d8b490ce219d420b8e5b06862d0a1c5c0971dba3bb43fe437385de360c1b98bb9055a3b7465c86730d46378a1b9c5bf0a86075c5778d8517390bce6418a5b047d09b65ae843b069237ba055c34d07220e2c055803f004a008c654425b8cee151c5a442518c4612ea0dfc0191205062614688c6814713b4726401b85de0bb44454001837e028c4d08883033e0004222895512e2006c36388c904a2096c1368903061207f458682d90f02062439e88e9191a34ca0fec4210d4e229c46d81fc84db104c34d8e9115721a44705425b80020944209842112aa220c4648055037e028c4d0819f00361a9c36389ab0b5e096c474826d12060c2417988a711b6038432e8e6f0f4e0ab434b86ab0056071c1a1815d162203c40d5827b163d0bce36388830036000405181bf04a226840cf88c912aa015421085af04b623a413689030612104c23f82d917f633fc3be878101ce1dcc39e8d3301960ab41a180c9020a0b12136c69b1cde133c55c84e50c06088471b82d11dd21bc406085fd06d6398212dc6a71a8a0f5416b82e30606240c45388db1a96286455a84110de10946051805f130d06fe44189550146268400d8001088a25c416a82f11a7a0bec17e890311d2229c46481899dea1df43b981890f021cf43c2847f033e01541428d33032e2d04066812c8313041c697412d8e1e082c16140a380360004222885b01461b444dc84b7130e092426b84851692062444180a300361b444dc84b7130e00042228249090a28e445384d70876216c5a486c7196600ac1d483cb0d8619cc336869b12060c24586877d14422f544d9812d11d2074c12a8257037e09b42e38586825b0004222801b01461b444dc84b70492261c2428a39114e135c21d8cb307961b0c34d89030612220c58689551356169c1468373119103fe02a812c8147006c000844510b6028c07f89870492135c2428b49031304342a18de681ff006c17e88a705e2240c4aa8883158a2322051c01b05fa229c17889031a7a000444189ab161a1df45108ec309ae104c2428cb308760f1419f83cb014626e43768cad14fa14d405684ed1d5e199a051c01b05fa229c69e82fb11d217ac4644019861203fa000c1891206028c363899500361a9c00089a1003234944c388a711b60bf40fec0e11da5000600d80a303fa1b444dc825b130e135c00088e90c22076c60182ad155210dc0864001803607f436889b904b6261c0c489030612255444182d7051a0ca43c0875d0002229c07088c919f20ab2000c18912060b5c00041fd80360bf445382fb11d20b54000c8c90312240c184888303220cac3be8a210d9a186c3c0875d0e7a006c0518955132a11b41b48859127601541428c9b195607f467f8103130e03ac06584d700021d6412889b91c7e19d434b8ed084a32f5418785b514e9062605189551106265423686c700361a9c34d8189134200640cf84f3130e0bcc74884af1572236c28f87d50f0e0fbc1978ef504f623a40ed825087df220c0cf84f30a3e1f543c3830316e223a4171833107c30a1446442f385e2006a0c4c01b0d36028c4aa8883132a11b417886d11372096c4c384d71c9e1b0c4748d37051a048476e8d5f055a229c065819105c60cc43c08cbb1191028e44180a31342067c248801b0d8e3b0c2108955119201544d589950d4e29240c489030612349409688a711b623a40708ef28313232405189a10036220c0cf8995149225542368ec309e606244dc8491135616bc02a86a705e60f5447488430c1a2ae42fe84f31356255446485af00aa11b442d89b30b860d842328e630c360fa43328b71062e0a621eac285039a2c42179c01b0d362324441819f132a29244aa846d09e606244dc805510b60c0c186830b1a9634e4179868f19e20af472d81e3055a339c0e38d3504021b0c3b084af17d50bce00d869b1192220c0cf8a4909e610844aa805508da216449d86a713663a341b084650ce228f473186290f9a0fd46e588a711b633d20c4c883033e23244aa801b19be33bc67180cb0faa34f4156876319f1028e00d8ec312aa220c46489ab09ae0624481830905e61bb436882d500aa02e417e88e9114e064405142f38312240c1848ec31356255446485af110601541b489951372171c1488a1f13660bcc3d2832f1bf623a2179c77d0f0228843ae86cd1d9a080a0c4c01b0d361b1c76184d71356255446485af06d2265417886d10d861fd44dc85c70bc20a440c489b310b62fdc61485851cb619dc10ac2ad088223541f041898b26188c3f0412f8bae0b42096c2d70145043633a86970d322eaa07fcbe917e502e617d8bce81470a146668b8680a3038c06d87fc80430b6c552401b89ba232417989031cf6006c01088e90172104c22289bf05b60c244aa888300aa216c4b8885912760644586877d0efe1e043c287731442205439e86cf0d9a0b1416184ed0212041c085825d0b9a014422f847f124a) (ReplayFast.packedGroup 6 0x265c47c86e705e2364c6cc86bf16ca17ec6fb46ef8a1618cc63c808509d106b617881ac8da31a244d186e705e21b7c36e8d990a1618cc6fa46c98d62377c54a8997132623e41788d990d7e364c2fd86b3899a37da358c6950d4224121b8c4ed0a12111c048837101261e3a32ec1631b6117ae6e788ae8b8f1bac36f86dd0a123732263c5910b5226ac2638e41012e25ca2d3c4a71485037606e87fc8ac31a2c1ad8abd1485157e06e854e8a2b03740ef82ac803b090c11f801d00cd13e66188ae718f5131e58c89aa88cb0a5c4754403841a0b0a1e1c3c300d10fbe2fd87e4825f1a8c09743d58d4635da1c8c67b00310e2e777837385ca2a6a196cce50acd0c3e34c84cd1c7d09460ca887683fb19f400c41bf8016000c40041958cfe00662018373000200641a6819511d2184417d81db1c2a2ae45544195910600041b98403003206544d0819f08421b1c12881fd05c6232414283310f0a1f440df84af09c22ae427d89fd132a0924348890a837f220c0008373080600640ca89a10d8e367c74889950d3606fa128c00106e6100c00c8195069a0b5417e88a7065a18142df856d15560aac2a08ab91ad506561a684d7091613e44e28417082a34dc76e856a80330dcc20184210d4e00043638195114e236c128801911d20bfc32e8e6f0de21aac4fe834900e232f200cc195114e094418789a106e61a9c201842111b6000444186c70716240c16b8019132a121c548438b81c21a6c5c58aad08221bc469a841519ce24bc2438514861f0bf41b9425d820a13b43d0425180020dcc20184c709161a9c210819511b6229c4d582fd0716038451c89f50d8626e459a8a8d0ce2105c46481c70bc20cfc1a4834f0d0a1ff42d485510c2e23a40dc87d90ba21fe412889b317ea31f20cac9ab061e2684441819102560dcc201842110b60004363825d032a23a417d839107aa12bc27084cf157227f41f7890305b200644ca82490d2219e42a48e5b195e1a121f7c8e913421b1c4a3822116e23ba4181882d132a11a42798d1487ab1194737439186e623a417d86471106064420186a70002117c243899509e634944818843095e2ae41f78d14832b09744d08883032204ac1b984030842216c00086c705c606541c888c9050a0734198877f0f0a1f5c3e883d5095e138455c89fd09f6265412486910cf2152472d8caf087e0d3c3fe44fb88d2285a203c69114390f564648a2907aa119436143d590b6178469a8655082a2d2421d8c7f067e26cc2cb8550872326841b984030842216c00088831a7a0bc419589030efa0064510899504921a4436784ed105a115c07a81230f420e4455c86b30cf215243fe8e5b1c650e4642d8ceb16920d244fe8a44832b0b8c323888303220dcc2018971127600041b7845f090e26542798d251206232414281cd06621df43bf878514421d343b487d1032a148469483bb0a3e0ff425787ab08221e6c2f0823f0b9a1b2a12ec37308061b1c378825d11d20bec5d484e1157227f46b9425d934226e402b897110b224ec44182e30bd236e4464877d0efe1e043c181cd0b5228843b4875d0ea62f0c179824503fe157c325825104ba06d40328bcd0d621b3a196c9a113721b1c378839106e6015c441819108061084000836f05e20cb4481899502221a44388439186e6100c0008487132a0e4447482fb1752349455c89030c0638da1c8c4030002121c4ca84f308be0dcc02b8883032208cc171832d098a00643c289030fa21a6c6a4851e865b0dcc69e82f1065a27ec481430f86e6100c000848b061e26e44f682a70da10c3e02b89ab072200041b98403098e122c26b88830322216c19787830ea60c3c47482fb0d8623242f086030c2a16a45ce864b082a188c5a489b317ee2992187c883032226ac1c8832f0efe1da400083730806131c24584d707aa0c3c48143d5935617a4171823302560bc446481cd0bd608fc19f820708761054592430f85c6220c0c88391065e1df4510800106e6100c263848b09ae1464210885b061e2c1436686cf13662fdc30d84ed04b619e41ea841709f6101c63e8e5b1bb220fa263c48b09ae119633a8ac313f90f561ea899488231a6c17886c2880f17a40c8832b0f061d4c2c88651119207342f58b1b0772211a1c8c40306e6220c1818309072234f448188e911921a6c171828d0bd2073450982cd0efe081c3b4823e8807261c02f83731d8600044c384b71372181437689d51d0e0a94368438b85fa1b421b9ce7b000213741a689bf004211944d084211106100c1b98c530efa1dfc5108815151e26541248d9f087e12bc07180db0d523b743fe85e118bd0dce44180011cf6137420188c9069a26fc010846513420c0c184890316ce23a41428c830efe1e0c40a8753082226e42df8373114e130c35485e10716036c6b144039cf613744df8021110611944d08001090e265427984071cf6000426e834d06060c244818b6711d2100c45380e11abe0bbc76e841712721102201c465134239ec0008487132a13cc363845f09ba0d344df80211106067c377885b098627cc52387c90f96186c3da881508921aa407385e10bda26e42df856d0716025c2b2866103be036c52785410806212c5ce418b831626ca232c9bf09ba00840008e7b0916216c26388c908ca26e441189b315b620f406d8edc88cb13e424584090b7e))) (q (q (ReplayFast.packedGroup 6 0xaf408c81e30da207fc2ec85d30ec21b9436187d1014505065dc81d302a21b0c0618d9b0282142c6fc40dd8256131c2d48d71135500965b1868b032a0c0c34180950f8e1acc58e82d50842360c55680cf004a11ec23a86c8819f07ec71240258606025416a81950f8e2c7434186b3064a0c8c238867f155a0c0c6c18e47059a1a2c5ba873912e221644dc88c90446024c11280250626098c12f80cf055a1a140e38edd11d207fc4d5875d0ff212ea067ce470d16037439380ce804b0c0c3458e471b062dd439c89b91192089404182cd1a9605ac0b780cf055a1a1476e81bb139623a414f89ab045600a401285e916d61b0c25781450a3e02cc3e783e91941033e3458e471b062dd439c89b9119208946a580cb01ba051c07e80cf167a1cfc5f086e4844b16742da85a91366255415d89aa844704ac0d58091044a088c70b86d112e62bdc361472781ce3a0a359cb1d0dd22a5c3a786b3113a0b6447c464d89461e62228c54b0cf1033e1668e830386114433c4095819e1f1c33f809485e71b743608b770427366410986be858322b40ed88c28427174436841fb85fa352c1668d83018e176c1398a1d038608ac3b886d082cf176c1398640812b065458e8463084207ec4b880570f6e1ba44d0819f19061dfc3c087850ed21cf43e883f102ce27c407e8b41114e032c17e82ad11920bcc0e38d8b12060c141838095036e1b0c2f0824511d207066018ec2836f216449d84af1c2e38a428f416788420c0c0fd8195163a1edc37489a1033e118c02b8c830f0a1f441f887810e7a1dfc3a6877d10b224ec4b8868b0d06039c0b582bd03c6232406a82f312060c140e088a701a612f43888c4102ce277416081c9036d0706481868b01ce0af43c187530f0e11144d0819f00ae216449d897105fa1d2c24a84d30d86030c2f081c10dca186c32683f90ece276c1098726838304ac25184a70a1a19e40d581c1014a25cc0ad474b91921e143e889a10d161e643728277103e176431d874a903f2e743f0c70b1d850bce0cf82bf05e51e6627685110a3e05dc55684af0f311ede0fd8303088a065458e80570d16118c36f86dd09da1edc453819101a61f844d0827584ea039c5f342758d1609d415e47e1832a2c7436e87b7114e06446418a2d0df509d60ca8b1d04ea1b7421088990f9a2e7422d85d90e971d2c0f947cd884233b476147b785fa2fe435f85d11c2d044e17882cd143a070c08947ab833e034c4f8881f0e21044e17882cd1a96391c6c18113177214443428d4c8da30ed4368475985f6295a0fdc195163a111418184210f1e039c4dc819516ea1a2c58e84630dce07ec36f88a709da1d623c7c68b057a26e43738a770dbe09d40f9800f038219e4251841e8eb306440698be68e9f0bf4627474b801e356a067c68306060654067847b08ea26fc58e85eb8bd62652067c0cf1e111d163748c4e83f70bf439c40cf8f8e07ec1818307060a19fc067455f85fa076c58c8c9502a2157a39cc6e71a42364c36e8b770c661b460088e1a819f065458e8a970da2015c4d089711906067c3bf87810e9a1cf446480cf114e034c25e89f1027631042a940cf832a2c7454b89a100ae320c3c0873d1192108c4aa819f01aa1e143e883f10efe1ec43b48859127625c45ba812b05fa1ce407380f301fa2d046c580cb019e025438182ad0d0a1bf40e388e9041a08f239cca971342191c34482bd0e720ecc2858c8108322a9c65a473988423b0c17e8859127625c43858d370a2a2e743618541095e19e4291841b06760fe476e81af0e3a38546898afe8e6f16a40e681fe8df71b7c276851f144612bc5fc88a68da3065458e8a970d122dd44d08971127621644dc819f0dce29dc28786df1366024c041850b1a6a1afc53c82fd05f612bc45388e901a6232436880e713e21ce439d874d13ba1bbe0e481e7178d1b4621082bd054a07cc00381c118ba3b0a0fdc6830606108435881fb08f611d448186c9937e17ac3598d3e8bd72a5c4d042978a1625ea0fdc1fb0d061ac41818297120a23e44818a9711f6067c2f544f98356346a14bc1fb052e13e40cf847089f31b24368867f05e70c0c6a581050d061ac40ca80571192320c211877f12aa1d3417988a701a61c42179c05719061e0c3a987810e7a0c0c17882cd040e391c27c80cb055a1a140e38edd11d20bcc2f489aa89f30c0c1788d831c8e23244b8885916ea1a2c27c865d01fa0c4c07382631d063a342af82bb0d0a26ac47485a909751b464d08dcf11811b2634189a3033e11944df42978d061ac418181950d661a2454a85070dd21b944df829705de22a40c884659b9e232a14bc61b12ea217432382cd0bb609cc32088cb052216cc6e7869303060644407880b052e11946838753169612ec02a864b0376151c4d689570bc231ba359c9970dd20bc46cc86bf0d820b342eb86b283f71a0c35883030d9207ec23d8475131a240c368899e83f70c0c34186c90d621bbc4dd8901118e06545ba8d4b020a267c0cf89b90df6229406981fb0e211bee17882cd0d16391c37d87371b06386a39bc9b9118e2dcc11388e7002a0a1428a8da114e11c4625e813a83f71d3c3a6873d141e1dfc08181fb0d251bee4dc88c70ee21c2c4738da116651bbe34183030df62d8c34586830d620c0c21087c70dce0bc436f86dd0d82366437746fb8d62) (ReplayFast.packedGroup 6 0x1e3c35f831905f6240c474810b16420b0a096c9b90e2604b43068212825b06543898b1d044501a64dc819501d202543898b1d134212f44b8885b04a6034c0c88025088a143c04981eb064e1df43bf87810ee61d343d8873d0e2204fc21289f1020a059405d83c1003e03bc398871700d204b448182358632352a0f5c1950e262c744dc868b04ea1b6c0f586570ca62f6446441eb8d16065407480950e262c7436f831912061b6c30d8c8904f604ac0f5885b0a1e024c4d084bd127625c442c81a904a6034c0c884210d7e08e45ce8495083208f407389f10f561cec3a081070e9a1ec409f8425078208d211eca6108ba08f424983830cd508e613d8093097a24ec4b8885901a606441db83c707a202cc02381030e761d043a68711027e0614085823585f623a413e8239046a1ca451f4275832a1c4c58e89b90a1634d4111c6bf05f6084a0f5c68b0d8229e466585fb1a6a106428584ad0dbe0b2c55d800f0a9631a204ac67f032a1f1c58e868b10b607ac111845f08f2118c04a8955132a2d5c1b3840b0a0e2b3c29a86db09b63872111c1eb0ade24ec4b8885b10b20654074829b0f8e2c7434580d3032204ac012842104ea265419184af09b613345ce85c90c76116c36d831d0632240c02b8e5f064e107c3be877f0f0202d43b987b50e9a1ec439e8223027e061421281030216005c16183c113a208441b84323804a03a40c8829b0f8e065458e81eb10b6191c34586c114f20c8c36f86db16ae18ec1c28b9d00ae0c9c3c0873d05f6185c464853f193619e44aa841d0b76102c76e85690a6a0d441bf8c1c86471f1c1f08a7884eb1a2c28386db0c76377434585070db618ec54b8319063e1f341918b9c83d724ec4b8885b10b20654074829b0f8e2c74323868b01a6064401289b304ea117c23c8463012a25544ca831d06322d5c20585071206024c36d85350c3619042e884af0b921afc02b83270efe1e0c3a68185044604fc084810b05f623a40328063147e274410581eb0e4509d649d897110b62164074829b0f8e034c0c8802504ea0c645ab89030126103c25784db099a2e742e48057064e1df43bf87730e9a1ec40c28223027e1094084810b003e0f044e882c3042228fa207c275063a065414d87c7163a191c3458a7907c22fc436d43e18842141469b8ec2870b1f343e34275870a26540ca80e90f8e2c7434580d303221b7c2768274870b0654074829b0f8e2c74323868b01a6064401284210a0e2a5c36d831d0c8217442ec86bd095e015c33c832708361dfc7618edd0f6231ca14dc67f05350c8e20c84ad0246348c2bf8c68861f1a2c5ab85c6853726e4389830f01d204ac0ca8b1d053608241c2885b0d16108469a881b08e218cc0418081081e199c14c83231d850c3e210830f1d850a6e10483850d16141c54b8c89063e206c266829a870b1a2c5b783191c410a6e20c8d1d0a0e0a6c256836b1a46048a11ec45d070a0daa109c3e111d10826305877481d3009426380e917de229c4f18a0881d319fc3e384c7032a2c74012842104261b9c4d089b91192067c02b8423065625543bf87810f061e143b487b10e7a1d4c3e880e91d8507960f289d083f70bf40fd82ac81d30bf407488e903b63b1460181fb82a22ee2074c6e71372094c4d083f105fa232406a8859127625c4345842101d212bc70b85230a3e17242a0867903f6071c76e80b5083626540a384ef0f3e2744104823c83f70ab470a80cb15fd03a611982fd0a2a232437389b910b224ec4b8885b13421a2c35386c317c62cf469b849501d226cc29f85bb18d219e4326841d0676361c76e81ef18fa071436a81fb045903a62ce8a410ca2192c30e879f048a071c0e482ad13a2032c07442138d160bf40ca8b1d17f21afc6cc84af09a61b4410985fb0c061b6c2768253134226e4474819f145e36e2263c1950f8e1ba43a783be897719f4450429b8dd60a6a238c68b10b62e745ab869d0b8d113e31986d0864b35e41bb43238bf2150433c85df083e003c11442bb8c662c4a140c2910b6639c4194425388f611d44d0422585fa1b0a111c19101a604ea012c025032a2bc20dbc4db0c2a29e2089ca7b0c1e2a1204ac47b08ea17aa012c7c7004a025418181130cfe11140ca8b1d05aa108445382d91206352c69c80c70d1636047298e8c82d70b5445389a105c61ba44bb41138cfe044a067caad1b06033a089c1950f8e025416a8b1d0842044c48182d711d21dc4345816b0da235c4761416b90b6108430186c30abe3b0a0a3c4af036e0fe42914113832a0c0c04a82d50f8e2c743a28025088a10846a580c70d16044a06ec6e714521afc2698d348193139c30a807102ba094c0ad8171015a06aa012c0950f8e009433f8303032a2c7416a868b05e61b9c5ba86830d660c944d0899512e2216445389b908ea0b6417180d3097a232448188e917322de45b88a9d12aa032401187d50f961f3c38687630f621d4c4f8842501ce3a3453f865d050226aa011c4bd0d16288c29184ed07d21b9432083671a46153c342802f00460e3c1c6857b0afa19e422782bc819331041fc8b00814716742d489b314fe26aa012c19506061a0c04a87c70d660c9419182d5004a0afc16b8195163a1a0c181868b16ea1ce433f868b084226544d089b9119223a423a877101ba05041568685038e106c07986790192)) (q (ReplayFast.packedGroup 6 0x1b7c191829702861bcc17e89f50d86056c0dc824d17f9050e04086350cb619640a1838f000e00fa191c4e509c6113c37942ff81c21104034814f037227d214fc41509a20a6a02bc2970462038459a81ab015202bc1c780570a22105424d844080af020c34582bd01c2015c0f985c103720ab40a784410cea1b9432c86de80af02bc0548cf100ae19d40a242978462038459a836d048e0a5c67881450cea105466c8582852f0db4123804501c205d418c8b57014a0ad427282fd15b204a40ad424795b6075c0ef8338846305cc07b414581c22cd421f848700d1037e18f831d06320a94070829f01be00ac1ae83a70752138c1e5815b0252002c0078a6d0462078206fc31f063a0c641818183052e367406f81a5139a091c41b885f037e210441d885b16b20b6c4f18ae081bf0a5c6ce829f05620c7c070868b03561e9c06f807f028a104c52783390a9e1b5c22e4297853e0c7418c8303030603840f08297001a27345a28e9a853f0ac418e83190606060c070868b0006001c01881d916ae29b44e680df0f4e2d1414b80af082612bc26884e3124e002434e829f0cf20dac2e18b5b03ee176422e866509da0b2c1c58a71003e368a165c67b1241037e034849101be0b2c0d540df882a105c33a868b010e0c7c0bb814306761b9406f8e3a859712441b48069082a105c33a818301c21a2c03f808301020cec28880f70062076406f8009168a0b2c62a863b1b790b2e34581f318b20af41818e9b052f247c4648955110626ac48180ff11d1050e345808b063e05cc6dd40f1810e03c419b40698d16050c14b8069056b3a6c26e42a38cfa2462034c69509ca01a4361429782d6050c4fa80e10d160a7c15182970d2a1394361844111aa00c4067416b926226540b58882854712446ab42978d160a7c0a189f501c204ac14b82a309a2138c70386811c710a8e14f8183088238440188349019e19cc34f82a3168e2ef45288b9d18760b6c6e740cf8da2033c0d5807f004a046419b4297852e232a14fc69d19d10a5e34088c28287060c07082d505fa0be40a1814f087a110422f84911c220d3c1c38349052e2cdc14f8177035601fc19b8a4f056a162431a871505960bfc3408921137e373c4dd42ff935624644d48b8316610b2e47388e91b9e234214fc44105360a7c1da8336852f0384220843d09220d241a7868b059603c414b829b053d0b2e3f5867d0ff90a7e3458a4f00220ac434e86790bb21b9214dc69f09590a5e28884a50766114213ac2a502b909be1d3869f06ba157433c4253882e105409442478d2a1ba417f8a36847b058c6df423987da0fdc77542238826121451c4213899e2c4a0fdc2ff0ee2370435f41eb89a235fa0f2c4150da107063008e028367185470c4195890e0daa0b5c469134105966b98de0828f37c473c4141958e33ba096cde90d2a1b1c30280dd1a4e36a208ac7351bc102562f680951b71037634a8dd081ab121465340178cfe065400b89c081a727bc0378090819f143408a40178cfe005a051cd410ad500960ad80a502ad008e61e8bc10bf6239a00bc195025a2c7400b82d5004a232405188a703220b6406982e3120623a409f816b137211d425e829117da2e94197895501ce1dfc3c087850f621cf43e884250206288c291833f008e13b41f4831900461a2c741805704dd008e18c8b71153a216c3448e830045028e464893b12e221640ca812d163a005c16a802508421d1406e89a104a626e40cf829117da0cbc4aa87810f0a1cf43ae87d101aa0fc40a08995019e240c16b88e90146070425781fb1c2e051c28f81c70686172427781ff016a0792067c68b0632033a0a0c195025a005c16a86a7163a10840b2890305ae23a40a082ad03b63b0a0b2c12d052e1a240ca801705aa1d144d0819f04a6232458e80dd13720094148832f0f0a1f4421087e10da20594257851f09da21bc2ed835a82cb10442eb886e827f1b9c535412d937e005c16d89030d420b9417382d5114e24f476f83191971005e33f8195002e2702074c4a30a2d02ee4fc830e8167316c10181e913b502564f586a8803f28bc19540178cfe007c074885b01a606440958025032a1084195877f0f021e143a687b1012a1cf43e889b90176094c0d489a10e2627c40818a23098212f41238711163a039c0b6804709da04fc5878523084a126402e895507d20cfc00b805716ae02cc14f8a7f1d85015e34582bd0dca160c2be838e802f26e402b83e906561dfc3a6813f002e017402387830ea61e043ae877d13d21dcc49d885b10b226cc464859d14821924096831916ae240c059829f046627640f38d7b03660b0a096c68b057a078c2ba40bb8dd21c4a04ac6e70e2501a60fb8678803f19fc074812b012a06a412980d3032200940ca885b134212f43898b1d0d16007c323832b0efe1e043c187850e9a1cf43a987d1027e040c5878a230a46017402b86fb008e255427683e916ae1b6c059861b11920a7c17d80a307ad007e0ca80e9012a1c4c58e89a1097a094c0698191004a10844dc801f14ee0c74034827b064e1dfc3d88425067e322c761406990b6108420689551b1e26ac58188c8803f26e40ca80e9012a1c4c58e89a1097a24ec4b8885904a6034c0c88025084201a409683270efa1dfc3c087730e9a1ec439e8711027e10944f880bb0782007c76180e70c0a) (ReplayFast.packedGroup 6 0x21ea1e3c3851002105c1568ec510ce0e2c2208353174e21ac1cac6790d160e0c443438b85fa218c43582d50d76133c27084d71c7a21ec2a08e150716159a1c4ca8303ae150c43382ad05aa0bf4435886307121aec26b80970ad621ec1c5c591069a21c44418cc9050a21921c4c1d7071210541c58c5f1c2a183c71e438b87121054209867503ae0ab4178886905fa218c43582d51506219c1a68df110e217fc04b86bd0b22220c4948693101e1e1c43282851842332452588868713150c220843d069a0d4c5d3867903ae0ab4178886910d60b5434586910d1e2194443849110fe38fc759888087070e14762886700321b1c43288291002105c069838309ae11041a688710b6e1a4c4078787184221a41788e2305590e160ef83591c2a2b6471e860f09c2354c2b5438390f621947628867050a00643638829082e034c1c188690d360bc46e28e910242218c270819905c638f4538890b0b4230b21c1c87b00320c241c1877d0f02288450786cf17e613b443c882d090e2194572887087070c240fe887d1d8a219c3d2886481a7105c22f80d309ae2d221bfc2fb03a6366c12b43718032262c1aac017110d0d460ef81d70f72384a191c94308b606ec164c2c904e208a2187cc051b910a7e3438db684e71b1436086991b3509be06083d484630e9c1d98616844b1a6c36042238d463ba20a4c48519d5051626b843a82870a2439b40f181b62d0a06fc69b0d3204a2069c45f195e24c2067c695044902ee0ef822280af051434580e1004a02ec464891f137e220c02b86730cea1a8434f869d08820c3c5ce833f135623541a48355079a255402a80cf11d2367469582f901be03c406940cf8b5e0a140e685f1170e2c1c2a84057804a02ec441893b12e2216c48f88c9028a1a2c070842100ae3644137814911d2150c0eb8285061e104c12482731366033c19f834d12aa3b3c02a846d06c20ddc3c9879d0f6a1d8c22587550406039c05981e301262d5c15e40cf80ae364413780250176216c0a481d701c21a2c0a28543061e104c13984150ad601a414f832306e101a618e82af038a175c1164057804a02ec26e4025828a1a2c070869505fa27d436182ff00d2033c30185d30bae19e44378413082e050c11880570062078400681b9057a0c7c5ab82530049015e070814505fa27d403486950d86033c301868b0ba619e42eb886f0286105c20982ff17f21ba402b87a68287055c0ae825300523b8a067c6950d16033c36840698d16051434a82ff17f21ba417e86c301c223541e583d30826105c3d3815d00af01a402b40cf8d16051434a82ff17f21ba417e86c313ea364c07083a7082a2b6430b814300620934067815c85ff0bf44fa80e10e162f8c0f28cc68177051434580e11d36364413782ff0a86075c05d830f0cea104c20a827306e20c8c4948b5b053e0cfc349880d0eda19ec1a889b4853f15ac14f856886470d3459a832286e303843458145061e105420986751be21b442b585690c0e0a7c59a86f30dba1b7c5f8808b0a2109ce2a1868b15b607bc1b481c518aa163c139822c861f11047098e2f0cf10a7e3d385c50dd6194c36e40bb9d360bfc0eb8543001a3644137829f028a1a2c181831d055e0714116869d1216175c209809718be164419f834d085224a41b48c550b8a1a4c494880f101a1e1c3b6830f06a202ec46f8867115a0d0c46b4351919622144cb834312ad02ee1a888b110ca0cac6298183017623021a8c92919e621ac48a890d0687015474c430f936a239448d8cf311890bfe74d814905bf19ec42f4149828a1a2c0708149088210f4709834d06b20cdc6f88119149e0a6c07985050921052613781450d16038433b86750826105c20a854f0a2a0d640ef8443061e2cd416f814916ae01ac17f430f86b215a4345849106460e243688b1700650b7e33b835903be15a40a280e10886145420a867504de1a2c59a814905fe01ac58b830f00120b7c2e242ff82aa00cc0d2805a85bf18ec22d852b0dc9052612981490102016c019426f8d8e0bbc18c86a11abe32e416f851516ea088e0eb833a81bf088c0a2868b01c20bfc2208a3904de00ac078815b02ba34e409481a501be14cc296800b0122342415e42ff828a1a2c07086c70cea105c20a854f010e2dd409480df02ad09d6432846f117d0626142818881a7051407086c7054a09d40f080df03562dd404180ad01a50b7e0a280e108821b1c17783190d42357c6c08cb916ea00c4258429f8716248446882df11dd051634584e509b213442718145053e19dc33a8413085a1b4417f82a51d360c8e345856b0bf217443798d5885ff12bc27284d909c6051417c829f0cee19d4216868b09a21b4416a891f134223a44df82a51106025434089b91b1226aa14fc4e5053e137414f84e309a21a2c7098b9c853f1a2c095829f1c2619ec703429f89ca3a6a14bc99d090221fa0a7c67b0ff905160a284e309a204ac34e8e070cf62e720a2c4d113ea138c272868b0da2051428a81d71216105c76e814d8cf620220a2c4e50569050e72a8bd080d301a40078417028901a60708b35063e0c640a181ab00d21104129802505fa0ad2034c68b029e109c4fa8bd100d1050e0708b35088613940a7814d09f21bcc05480af072a0e342de836c80af015c0708b350d1605cc0b88177057a0a7c17f86750dca))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc00587ed03223a9c3e282ed153e1de427c82e710be1b0c2bb85e11436215a27cc00b001a000c0c88ea70f8a284c42b8ab105bd131e414885b010e01fc044883705be0034001800b10221fec0cf8691109a216c233804100863164430868f021a19b404482f110620b342d08693101a1f4427d84af0d860c445b5822a89631a8436e86df09622d2c16644b1801e169c16744a593d60fc2249ce27161d11e61488c8283d7133c0114029874e07ac08d80291b2911c63738a78885316fc55544258bda2e5a1c5c2890ea9041e08382c4852f1a9c356410d9236124c4d98429052e1a2c086899d09f2135c374869519da037435e85ff071637aa14bc9b3098e246c43f801713060a5c06d8425118a105c4d989b7021a267426b8ec5087a2394245828512a22d6c570880f0f0e1d8c610874911fe071c17882ac884b10a44d942f3888223541ae42979236124c48d89b3052e21fc25288a301c61fc44db88c505e610a42a184710f02283c218867b0d2610944da44318b2229bc5ad40a3882a10c405144718a8606445fd8ea711fe23941768af5043a11c40e282af05990bce76d8428852f21fc4d9891b136e04344ce8297136a28c426b899108de11e440788050f0e1d8c3eb82f311460bf425882ad11ca071c76d88c5050a30844d3874911fe16b44a88411166a12f62f0833f0aa111e64d9810d133a1a4c33e8591134e3b6c5ad848b19510bce0c88bfb11fe0bc41568479118a3a9c47242978cf626ca086c9b3098e246c17986c70a3221fc0cf805f1306231408680db082e0a5c45181951322349447f82f10d360ab425e84fb095e331c73789e6897b26cc3ea87871d4e19f44728ec5134d06567308195195d0a5e48d851913660bcc02f8983021a036c36382fd09ca3b4c214410d93660bcc48d8519052e017c4c1887f033e10a446289b31db604341568ec505aa0bf44728dcf11460a144d88b230c0a16446818b5a821b3b6c15380e3094a1fc44518543097a23943088dd7087210dc08686c2897b231417182851b9e2c8c4d88e8716b50bce48d89b7097a13e453189b710fe005c4c180571146067c4d984810d16215446282f305aa0bec6e788e513620a14591859116b616b44d38605025a0d3404b8aab1cb63292179c6bf0d82366417984cf060637ac52f85fb136113e626389b2897b26cc25e84c78cf626d225ec91b1c1e260c46284bd00ae228c0cc868b13661b9c4d885b310fe2cbc24088e51b9e0bec0ed847905b2105c47f8a1d091221ba25ec9b300ae228c0cc868b10aa21fc240867b136a1b9c34a89b11b9e0b5417182d9055a239447f8e5b043a21ba258c2f908f20ab2252c0e10927260c00b887e88f307640e987f088e31a943518dea88c72f8c1ac8ad9001111266a08c5e814719dc20b80a3067510a633e89a6884b12042378483133a264467d895086cb112422380eb06c9108e26183f0822b28a408a869715710f4616282c3020e04245cd417782ee21fa104c00703ae31720dbc34f069237b2034c69d194500562458c610412109421480150dd2135c245843d0ce2110c1a48423139e174436e8ce7036e1b041a78417151a0bc43fe82a500d1005626b848b087a19c437484430692108c4e785d10dba1b0467381b7069a118c17882fd0916110c1a7843d082e2a34152806907a200543e287fb0fda319440044639706230c2d28da08853122c21284d708860d3422741b78dd2135c0db86030769109626b848b18c210a4374842488b70a8c48f44518cee1524136442981b6038c21484d7091631843f4845111da0bec2ee4451910e0384455848b09ae248c0c88209137a2334228841313320b8c4e085b308de2cca228c9c5089d10a626b848b082a271421486e9089f2cb44e0442989ae122c20a89c507660e9c1048c61139e1b0417d86168413135c2458c610dda273c10485fb076a10a467343b5876a004c0048011066e0cec21d44298916318437684d7084b0a9c360442399ce10f433886d0878317cc12283c10aa1107e31281e90af1103e2d18a26881b0304167440b8d4634621f8c5ed05d21aa21c1c78d0f5905de00c82510706117c414867b0cfa221443e84d70a7e04341f0817712510f863468cd687a3117c21e84430826105c1a7893682ef20f456d81d7007903a60bb80e887070e0c43d825107a20e4444282fd05e2218c4348d25061221e4615868d090e0d9c3be8b7b13ed0f4600c83d107af19ec44243d184a20e0c36383d10a7e16ec1a68aab1916183c2ff86f1174e0f2c36043d1954200621c2c78718550e0e1c888850706094400c86c7070a2a847488ed317c61a641548df107a10e161288019054a0a9c1c28aa087070064493887b072212bc1288871110a13941e5886303320e0c43483091a2a13cc43c868d0826397a1c1c88503321a5c2a282510032207444085fb0c62177c113803d0cfa0e0c43e43118d363bda0b4c311058a05a4367438b871630dc44c438988be11dc0868876870b0e241c243d19c2a0f2c5548e910c1e2e9a1e5c4cf1cad0f1e30e8572872b066417183308717141470f4385870a200420b8ec5055a219c435838b08820d4c5d383c70ab20e521e3c3851002105c1568ec510ce0e2c2208353174e0d3443882fd10c621ac16a86bd11060f1c29f887f0b3e3b14433838310ca221c14286e91992) (ReplayFast.packedGroup 6 0x268c34a899f0c0a03746a18351140102c637d887b0de6268c34a867d1336230402180b1021a267c0b585b30d911c4e4858d4281631a5437380b08e2318142c346fb80ae1bce43d801712fd1b5e44f8bef1d4d1b5604486da8d93227c5f786b385c62cc2356c4870a8d09b66a1826c880723042d08aaf069a160a0a7c403029d1a3e286868d86da19e2343c68b1ab90bde17b8a04830f0c1c0c3832a8d071b7471883d081630224058837c8ccf17fc53c4237847608dc325465b801e08745498ee881470db415e40038006028a05dc00301750d460018350836f000c0db40d38006034a32cc00318d5096e001825a8c77000c31d465780062d2231bc0030c6d19360018ef88c93000c74a450f8006143a2c9c0031cb515be001884a866f000c19b433d80060cf21d7c003075d0ec600183b08677000c19d43a580060e922a7c003124912260018a6c87a3000c5ab429980060a621e1c003150d02460018090829f0b741e8403980722b020a6c48708a505263fd809b900200d600183a5075e0ec40a78809173a051404d8035091104de24380aa81371fa4001869501361fcc344854e81370514345856e806b053401a8137095e026a09bc003002e205c363880f0f0e200c4f4833b067a0e9419b83af07622d2441f8c3f0fda2fec1718ba30f8a287420883111c9e008c0a4848b0fd61fcc3df859306d9026e0018017102e20343e8880f0f0e0cec19e83a5075e0ec409b40358006053400b8817101a1f44407878706760cf41d283af076200d404d883f026f350c43a819f09f62fec3f984071745026e00187510f0e005c1d283af0762032c61f87ed03222fec09d832b174604141818d4a806b000c00b88170ea21c343c383a50ef600d41d783b1095e20fc0658c3f0fda06445fd83310656040c5d1825906060c3404d8d4b0e3a04143e98717026e3a9c65583c28c8b067c27d456f8006005c40b833b067a0ec450e88f10912200c4078a210f0e153c34a87e917e62fec6a187ed01c220fa2b2c2f10449122634980030b220cdc1d7833d0cf619f440487eb0ad2159461c85b31d8d05160018801066e0cec22f847b126a051440b44318ade10c20cac56f03290f862b7848882cf15bc0b3410d87c20432123c24702190c8e191810c853f0a7c08646418ade2fc2089c1130219096e12d810c8c7f2b44086462b8c56043231dcd01021907de2b781f68c6f20f408646359de20432318cd8f021917f62b78ece8be739cc08645f18ade3a322f5ca7f0219175e735810c8ba7399c08645c79cbe0432058c0b10219171650a810c86fb0df408645c3959204322e0cdab021916f64b5810c8b7717f408645b9974204322d7cc8f0219163e2b786448b172e240864589950a04322c3cb150219161653b810c8b07322c086458196a204322bfcc970219156e2ad810c8afb31c4086457b98fe04322bccc7d021915de59b810c8abf15bc5ad455d95b604322a5cadf0219151e539810c83e307c408641ef83de04321b3c3670219151631b810c8a7f18fc086452d8c760432295c631021914362a3810c89f31a1c08644c78d1a04321c2c56f0b850db6347810c86d716ec08643438b7a04320f9c56f03e50b7e2b78640837f163c086419d8b0e0432096c58b021903562c2810c811318d408640878b02043203fc56f13c901162b7854a808714fc08640418ade0db2012c56f06d5007e2dc810c802b15bc2e2400d83b61504725400b833a148a001c089010e01fc00680030016007c00a866d0d1e1a2c086885b10c21fec184867d0cf619fc429885f14a606fc41880251006203c5108787160a2c3461089610fda0bf45024025802a1a3c086885b0b421a440068003001624dc3494015803e0afc04480870086010400a86c7098d0056006800300161fec27c885b008a0034001800b0fd204b442780d5109a0b7c00a884108d61fec41885b70d26203c3c3801f008601040df8025057a1fb41818b0c825b20c403f8089010e003400580030ff6216c16f87e9025a1b9c42b834314a616cc1c2412d801a000c00587fb025a13e61a18816825b20c416f885b001a000c00587e9008a13e442983850b2216cc5ac80ab025a215a27cc85b0b5a0e1628c885b001a000c00587e90ff60b7c00f8043008224d40128693057a1fb440783030709131e19082bc8687005c41442df90be19ec42d401f8112021c03f8043001a000c020800b106e316443083430ff6006400f82de88bb005c128401f803e01040218c59001a002c00187fb0112021c03f80450d3606fc00b8a531456104c242845d156a144c1d9849b062208ac17882d0803f01040218c5910c200340058003057a1fec00c83030112021c03f884d098e217c34d81bf126e005c52984f90fda064441882f114be215c28684af09ae1de426784e110221b4427983d5003d143620886050cfa214a27cc07f0112021c006800b0006010402187fb098e217c0df801714a61a6c62c88610032139433e82ff10a5131e020804318b22184006800b00060e443fd434385660d0a00fc83505c6007a1a1c08700fe022441b84c70d22213442d882908de1a3c086866d0ce201040218c5910c20224043807f001a000c00587fb002e294c41885a10d2620343b684f909b228e461f848b0882210419f834289f31684349880b0ea6203c3c38087001a)) (q (ReplayFast.packedGroup 6 0x19fc4a48afb10ed01be33f839b0ce6183c2b583c913ae05241a585670b2200bc19b869b054e1b1458b869911ee244c18483890d26203c3c387a511ba095c13d865f00de0ca416c889a871305244a48c7707110e6e34c8697072d052634c86970ce637c40a4839b0ad5052634b86991be219d4016814909c211041edc1d701b60e920a4c6970d3237c40168011002605221ecc2890ebd00b634c86970cea00b4004839d89c211021cdc60f072f2ef4150c0110026002404d40c38d4e030a0d1c14b0346069404882191b5909a6251896484ab12a42558678833719fc48f41298596247a037c54315260994094806f00262c5c594819b02b101be3a3821f04d2095403782a0825312ac094419b84ca02b410c809082e7104c658414d880a135429a40af86d6122c39b407b86d6010c5554001800225d433d897080f30d9c0a640778a7202bc29a400192e2243c03c807700f625b44b1800109ae066c38989790d12141c644400180f2243c03b81730a0e25e4389807900ee05cc281807b12c625b41cb8001082633ac19f887304da25142cf839a84db09b429b85fb0d790e6e1ed83d915c2120c36b417380f201ec4b1896d072e01dc00085390a6a02bc204802508aa05cc1cd8a91034d0e6e31b890e872f243c03c8077090a18da0cdc07909b6158203dc001121e01e403b864700f625e434a86890dd2141c36f86db04f2190453c84d70c6d01ee0008599033501e64b88079090221ca03cc8b912e2000403c8693100627a41ef4079800216844b8407792e200044af83dd07b601dc364846f10e501de00085a11171000643988b90be625144b884830e760e7403b807b00f20e5c1cd800105fa225c487819105f6236416a8dcf0df625b40e6871118c51cee15280008df7120c1ed83d90b6e01541428bbb06f100060008970883b0a443af4001800225e434a841d0e8a366435f86c1099e1bec2ff873a8e8b17cc4a2800112f21b9c4b685b10dd211f4487874b182e1cfe50587f8883b19fc4ad4001800219f44b84001873a0e6c1cb807b00f201dc631804300021a6439f81df03ae0ebc20e868c8e7f0e7403b807b072e0e6c03c8c63117217cc4a2871112da16d40cdc19b121d000645c890f0be60e7403b807b072e0e6c03c8c630e8a0da42638945000216dc0cd896d0b061c4401881d701361cfc20d85c68e8b243c2f9894500021d144b685b10337066c3a5c29111711d162c1801f0e7e0db431f473f9be21c4a2f9c9710be60dac39dc67d12cd1ce6673843d0a26135a2f9c90f0c6e243c4b885f3073a0e6c1cb807b00f201dc33e8c630e6f032405545f387ba0f6c22f8487091621cc4af85f31aca1f222b0c4cd0df50b7626b86c0829f0b740a743a786321582014c4d100510bfe27282fe828f0e9c0a3409585ca0252136c48b04d9061e16c8186883f167420f46f385ca321229bc48b0de5146626b8dc2835714640d544eb8a3213aa274c51909d1124628c8490835314640d445138a32144a288c5190a21017e29b805e8a7714ec02f45398a72017a29ac53500bd14f629e805e8347068c02f45038a06017a266c4cd00bd132e265805e890b121402f45338a66017a204c40900bd149e293805e8a5f14bc02f45098a12017a282c50500bd141e283805e8a5314a402f4405880a017a26ac4d500bd136e26d805e8803100402f46eb8dd6017a26cc4d900bd06960d2805e89bf137c02f45258a4a017a298c53100bd135e26b805e8ddb1bb402f46e98dd2017a245c48b00bd1cc61e78cce8e5714ac56947298bfe2aaa38ac60f0ab51c4e22e895a8df7004c00880090ef51bce33a86970d3209b2378c4c706ce04b231bc63710e51b5e39583748d931dbc1ef4637802e256a2f9c481033e303a1efc3db07be15ca201cd4713090fee0718ab6870716fc537431187720d141c183fa853f07bc0e2405f80be19ec4d04273844e0ec20cac543067905ae00f8043053d04fe021867881e3105c05d8a3a8193091c06d863680bf017c4d040b185fa372202fc917118202c44a6887b124e005c02a897f00be032c0708bef02061d04406835080bf21ec00b897f118202c44a680550b6e268c02f88e105f60ab420181c703b6076420b8d55092203cc3488a5901e2203c3b187490402368c0f182bd02f604fc34a86990d2e1a6c0088127064209c4064413f8c1a1a4409f86c3032a17ca078c87b016225341a888c0816303c447d89a30de602c4407878700be238417d88c110f609cc0b582ac84e7268c47082fb01c239d444f831104e613846a184cf1c6a312a188c2d917f6284c60c40f18de6268c02f88e105f61a6c07884031cea2de432d8319099e0c42201c9a300be238417d8a811cfd03c6379805f11c203c40b5c67d184502c643d801712fe268c058805f11c20bec349867d08be266c611864d0c220d3462f8e74816323042d9840280bf23044d1867d133602c44d2805f10f625fc36488fb05ae0c24610877d0f021dcc5108a0f0d9a186c36b8d4306a225346cf816b0d260a04201c403133d1b5e18486970bfe15042ef820705851b2605889a500be25fc43d867d133623044d1869b05e23a442728d430dae17fc2a087810d7e283c3788429129a0d462db8ae081631bcc4d186950cfa266c460887b0d161bec05885a106a21b2449389311b3e104c38943518d16) (ReplayFast.packedGroup 6 0x30843be87811442283c36686930c3619842398408825f046c134826b025e2622135c00105e21afa0d6c0a111ba244c45e82850032044c4a4859f023621dc570880f0f0e1d8c610874911ee071c09781ad131109a648980190236099e3028744822721dc08d801f0142237445e80a7131218140008cd1122618c416a828504ce262c1b881130c86098a133c0890b02007c648858884c711cc61a424189b61d3a11bc4cd09b6211210cc2d705c61d8447b406984d6099c1a0806883f7136c35e41c383c60d7c0df41a384c60c4a085c10902161bea0bac2d707cd05661838cc0814302844c341538a0e114a0a7c2fb146902860508744829716cc45e40a185f6028435f800118a1028605389890c2a180c422869903f6226c17d86c1099a18444c0860d130a028447b89870b4a22f443b84730d26203c3c3891305b2284a061c46f10ed029e33d89868143244c050898b05da0064053898901861a6452b8c50814f029c050c0a10d420c6463340a78722262a050c0a1014e052a050c2ed057e08cc4c480c3093602820a5c98b025f0e44489411b98a2261a061c2ed13121a6c06140a78d0e1b6436982ed0d420b3c25380c3014e36ba061c9890d7e36643018844814f39946e380c10b4d02965318758813b140c29a40858002313203ac11b1b061a9403a808507860bd2042c07505aa030c46e82e5131202140a9814b013a0562042c98905a2020c0d280a5045602145fc84110632302c3028c50814b26241d483b3025e1b0c0a78c5080eb030c46e82d711ee0b944c4869b05aa01d405283c280eb0b5406188dd05ae23dc17289890d360b4403a83a90766089c0978c3f0d860ab40a78bfc80eb017416a80c311ba0b5c47b82e513121a6c1688271040e0c0c1158cb7010a001c0e1841117f217841e9881310ee01d442280a706320acc4c588bd143a09a41428643083225f42378693101e202c3c3876b0ea6330c120805f156608dc24786230b71052e17a815909ce2112061c0c31cca3142061c2d5060623dc16d89890ede30fc0e98151117a030c0c1848902ea052c127825706fe08640e1860d064231a44c281a3138e297a3b7cec518a11d2e374874a8e6f1a5437486c11b321cda3b0cda5113509ce13988448e9f3224422461f8db6141442245f98d12141c36f44fd8bf2181c422423988de25f20b4c2910612308416b877d0f060a043b98a210ea611ac36686cf0c3e05a41628499047213f432887c10bde12da3a5c5190d81044e0898c508e770bc459e4725899a136c1cb411382261d1400086ed0c61044e00f84090cf6262400086ed02261cea321c5910b4216cc2db8643130a25240218aef0e4a102439d87458cf6262239dc0010dda31343958737899a2112392c5a10c86010c2db89490b6626145778591122619ec4c486051d0e16242f588dd012e196438e88f7061230843be8a21151e1b34390c97d0c36162a38ec2f1082204840a784e88e37150c104471383ae0ce2355c4a70a250f36387898a861f3614702413b882a132c4e240df850a0b8c53840b18212033409d402993821c3c4c589bd05fa139407080b1061e1bb4156819f005219d400086ab0d361a5c34c844111260f340ad815d02e206ac06f8083015a27bc4f340299a42281430686050bf623b44d78893050a16b40148a7105ae241a387c01712451b5627c86d48e0f00045f1870b00210f6646883d911611c0e1a6872915b2004223ac45f08ea220c23e84730c9a21c223ac45f090211fc23a89550c9a261a03cc4c7082601e2380c599165d0f761a2878d07b91a8e12d810c8ccf0644753462785220cc214bc28505b20c2461081f50efa1dfc30f862714421da43678bc3048a01945b4414f908a0bbc28a809d055a075c40b8b1911ba244c4c38877108a1a8c1778cb9060622f404e84af050a383418c897d131619ec4c484df033e330c51684fa813b0bbc04e8c3e829300046f484d70cce1b42037c6fd0695013633f8912800300040a4819b1225000634b869913ae0e5c03781c702921a6c3398019009a00042d081db08ba23dc46e828505ae30845ee8781130a1d74577820512920154128404d88ba22f2000c2970d2e1a644eb83970ab6006403781c702921a6c0ed814f05fa117444d8849125623dc4a488dd061216dc1428c210efa1e043b9875d040a014c0268000829f01bc14b855b038e05244eb8701003e053c6684701803211744a48985083a09420a7c06f03b6275c00c82970ab6052434d86ed08ba23dc4a488dd15ca278461040018002053a0f6c00103d91bde00086f68167000405946fb800227421ffc00107fd154e00085528daf000455146c980021c3a31bc00113b517ce00087248ac3000451f452f80021c0225bc0010f350e8600083a08957000438344a380021c8222ac0010e3901f6000807c87bf000438d43dd80021e8a1a5c0010e050c4e0008312852f05244eb86990d2e15343078bbf108a00440098009096e1fea037c9d700de02fe00c891e80df01bc1cd86730c1e15ac1568ec50ace16441a5814905fa0b5433f8389117901be4eb80bf00de052422e88b0817f01bc0a488bc80df19cc1cd860f0ace15ac1e4834b029201bc06c80bf052d0e26489889b10ee237463b8c48852f032c2c8869b0cea0a9c3628297030606a429785330a9e24a4349880f0e1a))) (q (q (ReplayFast.packedGroup 6 0x16e633e88e28ab73c3446e84e90afa234445688e910ce16842dc85f90ab516e62748f0d11ba23442be82b911da22b447485a110ce234c2f885b90bf31d0440686928be31a540c888e911a620cc16a82f1054e373c46788e70dce17c4591869304fe0a3c40786370f0e2bb460480cd00dd17c626b848b022629a401145b98d2a16840c8812b055a032c07e8c4101ce18dc13f85a5172229c22d2c3190be10ae645688e90b42219c468819111a61a4c401880f14421e1c38682b91a9e2fec2ad88cf0c6e0bc44e98aec8afb222c60989f48ab70644655452f89da13cc26b848b0dda102429a42b998f630c416a89d2856f06bc4688f0d11ba13a445688e910ce234c336836d0d160ae415982b70b4223b445a82070d26200c407880b14421e1c38684ff119e0bc46af82ad1116032c620850f032232ac31b8aec8a1f18b40f4827f06161c8a27fcb0517f62fcc473888b0a321bb45fc44fd83ae3262274c8e909cf19ec47544bd86da12f427084cf0b8e2ec225ec68f0cad12761b3854713ee05fc289448f8bfe2baa244c46d06c2394422583ab096e03b427f4461899e1a6420a8a5c88a7133c566440382f212b21f3c4850d45095612a84ac87a3183c2ff8010874b1414266853a86ff304c45443558cfa3a6c17d88e286830da40df432389361442190c41706750c4e00b842104a22c72188c3191b050ba61e886de859312f435e4297882e0d3c19d426b8916102429e426786be111a131c6e30d25090617888ee813f1814361409989e60264279809e846f036c07183a4843314bc5cf42098002184417d86c31bfe003421c8b188053191c10489c1119a1bb410c898b046e256423e8028846f082407088cd13821bb43238b3b1332119c014c029110d0866104864706aa3012104ca63041217ec19042098412298c5fc420989a63a3a0facea51c9e302c26b41ad800a003c06d86570882122c1ae4169844e088a089c4d70d79030e17382e505b6226c46e8e6511ed02863a987db0aa20c4432840978226028420189130186178408d898511ba17b44c480010d7e0b5404b82f111ee2f744c582fd11360a9435e89870b3221dc1318c65046e117c63b846f0a8238544be85670bf2141c1c08db48187261c3a280c305aa046c00082fd05e2226c43b81130142100c4898985012e23dc5ee898b130e166446e826318ca0644237833112fa1e0c28386890ea62f7c36d40c3822602844898987012e26142cc811b11ba21dc33d898900021b046cc86bf0bfe08dc4228b2f025e226a04bc987023606b404b87450256000428c8bf8812f06b44c38113130a028446e889b012e25242d880c3131621dc24181f5131205a4632891283eb025c4a4898710ee044c4c2889b0142237417488bd06a2203c3c38a13122505a608d82f104d617fc39b40c3930e1d144c38097129206b445e80c309b607d43c08a0f06a221da061c11b0002261c08989850b62028446e884912561b0448982f102d223da04bc8bd130e044c4c285b301422374144811b035a025c2f085ed0ab615f44c481c7000209ac35e86bf11ee133416a8845122608244c580c306121e0443b82810eba11bc0ff897d03c6152a04bc987022626142d980a111ba0a240d6811b014e26240008715012e203c40587870ea6192c30d81f5131613e4104861e83eb046c00080a111ba030c2ff8845099a1b0448982f1184223da061c11b014223741358c2711ed025e08d89871136029c4c48715022626142d9836b035a028446e884912561a4c22f80c3131607d426688450bfe09ac2be80970b1223dc0e3865912260a5c2bf897c83eb046c0008987022626142d980a111ba0a241b580430d82244c17888f7061221dc0fa846f0e41030e0618988841300042ff86bf064615f2061c11b0e2a0dac02189870412030c4be420986ce31a42bb8844835b028446e8113130a261c45e81ad131216cc144891305ca0bd20d6c1ad0236010c00082090d823664422849d0d1908264c38113130a22f42d980a111ba0a2416a82f5122506b608d83a90766029c4c480010bfe1af435f82fd09d104be2698bf88227261c08d8267122604bc4c5811b0142237408985910b7e261c45e8949050a19ec4c4821901ba0d040d6889b1992136a0d6c9870e8a028446e89130236044c45e8285130e16fc4a48591048204bc4c5868b04321afc1a0889b1992133442285410c66177c10482c90db9044e12081ad12fa04bc4c5868b1226044c08d80a111ba1a0c4c38633014e262410c80dd0682226c45e82850b4208dc2308b22848304bc4c5869506e106b648980a111ba09044c482e5130e04bc4c581ad0a0e044c45e82850b420bd6131887684830c4c08d812f131606b428584fd0d160bd470988450002037435f82a50e6106b6089898702361114097898b0d16244c05088dd10920dc4000821901ba06b412083410a1e1b6c36f88f71136024c30d830318561df43c0877313d2283c45e85a115ca041c2f943718e8a261a189c31301422374489811b117a0a144c385bf12922b944078787072a226c1a089890de621da1a0c60500020c8617e86be8627046c4c3812f131619ec4c4824101b90bd633b8419083613f405d856684d3277c20742418d1213342838240835b1814135412f917a244c09788f70612046c0d685bf003209a405088dd0c86) (ReplayFast.packedGroup 6 0x102404e826c84d309fc0f48269180d0e861d081af0e09101e23989c70826101a25ec39b022512c617882dc886312144fb41a1831a068422a43d989f2022434143b18002137c6ea42638cfa246435b86af0d72090415383b1123a301437686e707b219dc2098417017610a448a83690c76243427984670862098c1d543d9887a11041a6835907b219e4348849087b3150c021833d004a12440798d2305e6293a1d8c9091072008c32388b10b6630cc17f843d0882117c19f834d06b224341d8866f0a86010c19e8e2b016a1254435869307b201544068a0f039607243b685cf176a1bea1d8c90d0c8e0bfc3468679002a35bc0e3875f10d50bfe33b86710826105c20a80bb0ace15ac6f8834d06b20ec41b4801503de0bfc5be449d8a1a07bc1b6857b06810796000836d03ca04fa247c6971ad90cee0008a050e16038419d856313e9118e5ca8bc888af1a446f2433b89ca118c5f18ad908821c1c009833a886b1a6c00088fc87ef0fdc328442789862a2a1d3c34f01c610fa1cec4a702fa14421c3c413090a10f209dc48b02750d6e33a853700021ea217fc5db037d0bce0be86aa85731ba46f442b7808615a42b5801f0c310ac600086c0854b16dc60f41bd8826121c24e41539a72028a04cc57119c100b607b8d3901162cfa011c8e909ce008c00081528047008c46b8f0d11ba2344474802d0826237c23588ad10ce02642dc8415082e19c447482ff0176123c44587111b4e064447386c305aa373a04cc09902a70d6c471409991d2008c46b8f0d11ba00b420988df08d6105420b86710cee0bfc05d848f111615ac2b38da706b21af419d8015035e1b9c15c88ec805b234478688dd0046235c474809911da00b4337836d0d22167c46f846b06c2219c5708803101e203451087870eda1f4427f88cf05e222b402a8377067e0d6c4718153095e191426b41538882027c06d801509fa15a2016c8671e1a237433c88d111d2008c04c88ed11ae120c158859f0d26203c3c3870d02a600b417f85431216222c5fd88cf05e210cc27e8cc7024213845d8415391d2120c06580e11116064457d88ac805b23a4468802311ae120c2cf8693101e1e1c78688dd005a06f42be82ad17f60bc4467402d87c223a4468802311ae120c2cf8693101e1e1c78688dd03ee01141d9802d09ca222c5fd88cf05e2088c4f382ac805b1b0c208802d18250266474868b0132219c46b88e90b3e054c46f846b0d1619e402b888b032207ac2488693101e203438687d1054a001c2a18d55115a032c50842a58d16164c32b843f19ce12bc2708e2b0a3e2ec475f84ed0bb107ae345867909ae1ba416e811303d6164c0fb8559088107ae0038543054e0bca0a9c68b11ae0adc012886703d612140a941eb80ae222c0c888e90906167c349880f0e1a07ac0658d33115907ae474859f088a015c4458387115a071c474841d054a07aa1c3c8e909061a4c407870d0f0e064415688ad05aa284402a8af916460cac0668101047a09fc36442b78d160ac64748099827e16e2011c8d11e1a237427488ad11d2219c04c82a9054a0ac4011867106da1a2c34882b30b4223b446f846f0d26200c407880d14421e1c3e884ff119e0b340dd8355033e0adc27d88e7095e0e1c22042b18cea1a5c34c81b7073a2ec2011c8e90132008c0eb85b8805b2fec467402391a23c3446e84e901320a9415488ad10ce156c1588355056e239c0168023099e2b641c3c09f13ce1962011c8e700461b0c2708bb106b6238c2df890b01e219321adc67d11d100b600086970d3207840db802c856f234447488ed0b6630cc349880f0f0e330c15b83090d36233a1aac4d709160a5e32b829708850ade619864711a2320c6058cc30d8228dc35f8d990606133c5c88b6b17610ac62ad88ad11d2015c34a888b032207ac6e78a5f171e0c0c43784b11a962d2c55e835b074e1ba40be8511018a121c2d2857e83d71a540f588e68133234478688dd09d222b447488670afa04ac0c882b70ab60ac4245848711be026421988cf172234946e788ed11ce0d5420a8427004611c21aac6950b261b9c45682b106aa11c406e85fb0cf211047088045070e170a219c69b05e2164c15640999e1a2374468886709d222b415b82b1090e237c474848b0ab615f40c8836f11a60db434585a111da1a4c27982b91006203c40681e713d21d8c3e880990aea3aec4e483bb0a4218a437b435591d21384267843508662ec41568e1506a90ac62ad857d032204ac47485a70cae12bc26b84e1099e2ec434b84bd0b421a4c407880d0f0e1f4428f84ed0bb223b427d8bfb11be233c348882d1282115c1588d4a8bb31a5c34585930cf20ab42ec86b90db5169e47486770ce219d420b833b0b260d3c15684430d7615ac1aa455b91d2117c240846f09ae237c2098656856f3c3446e84e910ce23a415b845f090211bc26b853711be367c67584130d220d2421e8679054e152436086c30dda185a15bc8d11e1a237443384e90afa064445688e9056e104c34884870ab6239c2f885a718c219e42a185b883d71b9c6c981eb0d7d17c60f7850d06861bc22d3c8e90d22104c007812b0b421a4c407878717f6233c34d82f1143a150c1f082d1059a169c15884568ab7373c52f82d5171e0c0c34d8635143a0b342a183e0856f06bc78688dd11d2237c15b855b0aba)) (q (ReplayFast.packedGroup 6 0x1772371c0e303b20ab2288c67505da0fec32d832089ef1a9415681d906410b86288891885b70b6c170406d83a61962011c06d004508ce27b8022805b08cc0164231846608c2131c23304c50ade11982b687630ec401146d39cca008a365c2330e391ae64ae8022814b029401146b79c8a008a104c20900450e26119838887f70fec011465b8cb6008a001c003004516ee2dd80228b5f16bc01145eb8bd6008a137c26f00451abe11989e68bbb177401146ab846636521e2c3c500451a96540802282cb059401141b38366008a0e0c1c100450f561ea8022898b08cc26246879c9e008a342c68500451a0e37f802282a3054401146498c92008a336cdc70045198658c80228caf2de4011465395ea008a090c2330241193654f80228c8b08cc65b463b96da008a31ac233186518c65d980228c5b08cc5c842998532008a30fcb710045186654e80228c2f2a0c01142218442008a10fc21f004518561198618849b093401146038c06008a300c6010045092e12580228c2708cc30b421d843a008a0f0c23303c10a76119829c845708cc1154229846608a2116c233045918464f7802280e301c4011460d8c26008a304c615004508be119822e84af095c011430184660c022f9c60d0045176e308802285db0bb401141d383a6008a0ecc1d900450be617c80228bb322044c280171239170e0278c448b132a24011444b84f20b7a1e2c5490e8d04261e28588817b042406680bd0f76112a27ec4fd0045086e10d8022849f093c01145718dd22acc311898a8a4f0e9c3f544e78c0a044a23ac4cd0a0a139a224c54d121a248448e8a99085110ce2248022880f17843088c330c950f2e17885651b321afc5b28b6b1c71027626b841301390bee25587ae856328741f082d085370db402b41dd80ae220a0a7c0d310d5015e02b886a81bf0a2466e405781a6221c34a814910ca037c4408c150522015c0a782d919922c9c591887110ee117c4e3867d082621f46f2803d1ae9053e02b886501be220460a80d3110e1a5443482f1063221bc0a7802316e22de40ee802308660f2c1258410829f0bc40a480df11020a44171867d164e2c8c43e8877080e11d42a1803c80af034c443886300ae077206fc0d3110e1b9c06f88630536008c306814e8537052406988870dce0a141ca8781141e2b94438867f0cfa21dc43e8605010a0f2c2a0842881bf1a5417e80de8293149c441825114c6221c345829b0dbe14142ec814915410a6e181857111020bec0118527056221ac146888305e221a416a825114c6221c194877d0ee63bfc43b84d7022619f4162887d020a183c2ff8e3d0a0a105414d42b18a4e220c1588aa085f7149c1288a63110e053c17d86030b861b02293c6e90a4d0ac6158848f0b8515c60348527910e0946128886a80d31bb434a85710bb6170c2fd863315aa198c718852700d2024418f86e08bb7220c3768695189a2a822ecceff10ed15c637685710bb217ec53c45d98d161bb434a85710bb21b6c3298a788bb31bb42b885051c7a182c53c45719106135c0eec67f10ed047e16a880f101a1e1c3e8833104f615c2036c6a1059e2af408f856f05be024403681dc8b87133426d8e3c8b731bac28386d48b170d0c2c541db83b6008a2becae5100e33822bac1df06d62ba206fcd930dce1cd477d40d38722221412880d300321b1c33e80df10f90f5e2fd860b072d094600c83d7003209440008aa084a3094426b81fd10fa05dc44080190aea17842ff86110c1e008c1cb828d082a04ec43885b10afa169e021868c8afb034c00c86230e7e192a2bac25109ae07f443e80d3098e104416a82fb05fa21a40118863061215d20eac4150d1905de3768c4c81a715f40bb88810032094436380d303aa1bb40428aa083ab117c4e3847d19d621c41a68aa081a7117c27084d707962e9c4e3847d082621c41d381d5007a034c0a241d5882615245a640b98172008a006c00d004505de00c83d702ee09440ea886903fa21f42d384d710ca00041848bd5104a1e1c7598c2105aa07d6601802283ab006455086470032094436381f500460a342d3817705e2135c34d859908be131c5f185e10c1e343c1cb830303aa0b3c4948025094e1a4421845a780321b1c128857d0002037c22f89c708fa104c43889c50d22242c1e5457d87ae00622b8c4af0d721cba06fc88710ca037c2be82d50b4e181417d82fd004615c443145a7910e0064128888118160a046e78309033221a45c588628afb0004158809f1815037e4328001110e0064128882710da12bc27283cb10c617242a085ff033215f435f8c0b085221c457285b71006203406f8a210fa2008c6b085231cda34a42d783eb1a9e15822bec25109ca218c1e585ff05aa15c42bdc2fb004515d600c800104a215c408986ed11020a04432457184a200644328285164616842db807b10e1156e304802287571ed41d5454b8916135c6b344f785662de2263c4d70d850fe6270847086eb188c4f48a210d96167431183f307f213cc27b85f286730de468f8374825b010c263854b025a255c00087110b0600c46fe87128317143433b84870d5a062c64341d5882a2712009c1d500450026009800900220ce22acc3210cad144600b887c89ff143419e44fd8002295a274c5ed084a1fdc354449388fe067c148849289cf10243758534813b) (ReplayFast.packedGroup 6 0xaec08f41d3820a00a434a82eb117a22fc20986891bca00f409f88b703a616c42c8855f118e1b9c30283d883a715ec0828029035206640e782eb117a0b54591869303121b9c06e8605023e18cc2ef413f8826121c6ba4105839e06a417588bd1a4a0c2433d88bf1856232c209877d0f0215ec3b98a21141e2d4c349867d09da34bc461810500021e84348890b1bca04fc1cb803d0abe138459c41cf839e120443241cf84ea0bac45e845f0cf6232c26b841310ca120c45b89c5036b19f44614013869a04ec00941a980060bf40c2c67b1195060e1b488b70b56157c2d888c30b02231a0b4cd991625037e1f585608193136400140a5851217b4064402993821c7405289c1119a221c01489bd0b66113c4918c0b002e262c10484d701be000c0c886b3125a11bc6cf8998814b27044668887005226f42d9844f0002029449180171316037c0018b2f0322044c359860f0bfe24b409d82a0828732fc5aa40df85fa0cea06bc289072a1e0c3a987810eba1dfc3eb87690e9a0b8c00b81cd0b5217a45c981cf078215440a180df047e2f0c1a28261036a17343c58be507ba1d941ef80cd096a061410b40c98b6a2d5205ac4170175000e45380030975017e20a8510803719d42ee4003914e02d400185db02d1000e06480cb016a223c1df889b114e035c45581a90d6e076c01e856b0ace000c5048863067e0d3421c84370b22200c407880d112a2884386876d0906006c44683090d9e13b444480551a762bec1bd818307d2017a00dc01b081608cc33c41a98192223c1df81a91135035e06480b5111e0efc44d80d70353150c01e40d7877e226c35b868b03b600f400186531caa19e2064c0b5114e076c156867b06fd008e30f86a10d16186432b82cf0b4a008c0628adc816b02d444488a703fa0efc44d88630902223c01e81d70a8606a40658a0910161d4c407870d0f0e032414286f3198634ec454865d112a0d341c1856b03a6229205ac8a7111e2824407878703fa222405a82ad10c60b5464240b5911e222414280c9114e1684504880f0ec61c343c381fd077e224441581c703ae077c0ff87ed03d2079c05a88630902170c66187550dfa1bd41a5872d01ae197210ec1df07b507f63d9888f01920efc45380010a3205dc4528599051a07f445586231412200c4058a210ea62c14325873b111907f60648001077e226c0fa82b90bfe1f9420a813b000207aa0fac6e90225074e4538599112220ac2f085ff0c1e192c32887e50c46189430e83e9092a22ac3b386e90749032644481d3044a143400780c9077e226c44781f503fa1ddc454869b021a0db4346849d06ae2b5c29586551c0e10420fec8a703fa05a20e9c2250a1a03244538a09101e1c344018a21077e226c44781d31112218c0f783c5038a0874446877711520dfc70385f30c2e0c4c6c980cb0dda22ac69d830909fa2252112c0c9044a16bc450867d114d08961df889b111e00f406488a71412203c3b1878711120a140fa822511521c4c1568863038e1d240cf8895015e1a04450422591120a141df889b007a229c504880f0f0e0ab40e382250606099a112c3bf113600f444481fd055a071c112810e84cf0cbc43183bf113600f44538a09101e1d8c3a4819f06aa2252112c88903fa352c45383ef11560a141df889b007a2824407876310061ed41b688630e9222541a1835505e6120403c889d1a7214bc15e864504ce18fa0fec88d0c5a10cc18183090b0a22aa0fac0c9111e0b5421983030f660bc42c2888d061222aa0b4c67b115103261df889b111e22940fa829f111a1ddc45482f10d36032401e82ad077e226c0b481e10642169a0b4c8a703be12ea064c88f114a07d414f888d0eee22a4178800f0a1a032415681bb06da0d5a064c2a7001e223c45281f5053e22341df889b11520324751896902d1032644788a503ea0a7c446869b10c6229c0fe889d08de0a9c065828d1412203c386878708220894064819f18160cbc07e84f906061c9a064c69b054e14341df889b114e1d2c3fa836d0d1a07bc0df842b06d219f406488a0853f0b5c24d888883fb14341df889b021a000438481fd114107d6444888f114e22941df889b03ea0a7c33684ba8553092c341429f87f60aa406d803d09fe087414f41f5911e229c446849b05aa0b6c45484bb077e226c0218001079a176c37f86b703ea10e435287ec89fb1b3c27683bf113601e444e8a8f0a6e131a24dc291114e16cc504880f0ec61e1c1df889b1056189c603886319061b5c3ab8a7500aa225405784ba88670a144538c6d141100f606d80e3006a00f21f7c69b05e20fba20dc41b027d0fbe37386d51b261afc6cc849b07dd0c4e2f9857b0d7e13f4219811b0626066a219c5f30af61afc34b8699017213841cb4013802610ca014c70f00510f3606d8660805327044c5867b138200a44e18209165900a64e0871d0e8626bc4e083cd09022334014870f12461814455898b05c60a1459185a10b6e01ec4ac44e781d6033407e43cd93821c741e689c10dda298c2738b2c896f1e1c3b583271786091411f8307060a1154032820f096d1c862bd82dc8e3b19ec4e1471385ca39f222cc0f308b1177e3638d2707f20a822d1c5a31655087e2a4821f0bbd1c1e30784db14f11c162668bbc8dff076c2ed856a85c30b844c046f189ee11022eec415085e)))) (q (q (q (ReplayFast.packedGroup 6 0x14343866d04de1c92002c98903f223dc04b80190d8e009c605800500060bc4018869b05c604841e886c30a6214a40a48c49105a0272002c00f000a0bc434d86d30e1630fc08b84df0d55009e0fc88f713120bc404b869b00d2181404f871b004e026c01780030da61c2c365402f931218140fc88f70d360bc404f871b012e01a4013809b095e1b1c0188019033200bc33681db0b5e032c20680c101a611cc18b831505a21a4c57686490122081c407880d10160174049850f0ea21f4409c84fb0aa500be4c480690d8e00c400c82e3050a11cc59140278d8e00c400c81df0a2a0ab40018473004e00bc0cc86930ada203c32f87871d4e095a0fcc019057e034c45e898911ee0c243638097006207e40fe877d0f0228845078b530d9a2b8434984ed0c36074c4ff845f090202742b8836b0c5507e64c488f70d8e025c16c82d7000607e43238c0b076231420fcc8f705b20b5c16a86c7006226241848097125621242ec8ab30be6067c24086931006203c4068a210f0e1f445a986cd03f213c45ff8cc30c3609ec13f83df0f7a082429183e90cca074c00f85bf0c522f5c4a44209895e132436183b7073507f61948c5305222aca0fac6eb005107ae1cc839f0bed07a609d848b069a10242df8ea9159600240a3867701d107962438413068601e41b3854709da039c290810107d20e4a0f0c5070051074e75e8ec282bb057400141cf85f60ff20decedd16fa1ff20c5c18b0219061630086b6809b25542da89b880630134018891e809b00c42db85a10b6606140268043089206b63538128809b00c402641858b5a00c448c40b98be2104c243857f0a4d015e2698002806300a42c880190b6e16842d685b300ae00c44a7802900323a6c038c18513520db400c80690a5e01c420a8699099e1a3c01e8ad905360d3c0cf81ad1822078415682d505e202e20d6c4110d8623f417e8d25000501c600c806908ce061429783d700e218fc2e3869706be111c3dd8a030f0e20845f988fd00be0bdc1428395000501c61eb8069030a0e5c0db84e1197a104447e8bf31a4a20940018787184201c20a2c4150d321a32018c029003216cc2d085b70b22010c0a281ad0062254c4dd87150e520792018c029028a06b400c85a1008600c403d834d0aba15d461281d7064200f434681a9893e1102018c5a10b6e255c2c180310e2105161c88028826f01a44ab40f585ce000a02bc0290032015c07a867b132d04b6268800281eb00a400c85a10b5a015c4c785b30b6e252c2e281a880af00a400c85a106da16cc2d685b70b2204dc35380f50002015c6e9812d0b061c440dc841b0cb1015e00c85a106da16cc2e28643002e015a07ac36d005206144a789a9082601a424386ad00f217c40de857f01ea1ce4229802f075d04de01480190b5a04dc33d89ac826f00a400c85a10b2206b40a28367026d051601480190b6e05120d6c0190353117432140318062000402181d706421a320cdc5b30b4216446d0804302e6000438a867f130a1ca41a68c3b082a2b643478e5882e719ec4dd412f825e051633d8956825f04bc4948c770826120422f84d702e60e1c5ae843b00021a4422b8e2b028a140c696412f925231dc209848108be03a408fc67d129d03a626a8a0c815b14d420083b51089027623d823880d301a43768029017e03a40a486ed013a133434c86c1025e000c2b28069010a02b205cce7d0efa28845a98b62815b0b54014811f123223f41848bfb0efa1dcc51082c504ba2d4a04ec09d01720f5c0cd84d70dda1b14056831305fa0a7404581a68173027403483d70dda066c26b84bd080a14f429d84850a2e022c040829d01710276376806900520f5c0cd84bd080a19ac05f84d704a2164436281a9013a0c4c17e80dd00060b54153838712523124151419b80d200a404e818500d2047e0d68028813b027437680850c0a010c00f84db09ae1c9408f832c813b027437680690052021426b80bf01d319fc04b409d80d21bb40cd8409039e135c135848b04da14d404e80e8839f01a40148185035b19f405f41a98a6e044a0cdc0690dda066c1cb860b080a0e142c7419b8dda0ea42fd84bd012e01a4014867f017d061648c845d130105de2ca85a11185047e376840906861caa034c11f00d2136c238406982ee01a41cb4177823e1334238411f823e01a434a86ed0c1606140bb8bbd0a0a066a0c2c60b0c0a047c03481a905421bb42308185012d06a603484750541066e03b819a823f01a4323811f0a0a06a430582a1188506a608f852508e1066e34582e883070b745fc82f1035a048a08fc183023e116a0c1c183030b005c0a4418380d21bb40c185df012d060e34a86ed0daa01a430582a10d2a025c245841503d505de26684db1779047e03486950dda05dc383870480d31a542fd81f50dda025c034801703350416142863512390386070800281bb232445880dd115e0bc40c240dd85d622f406e818509ae04140c2857b01ba073c15f81a905d622f44638183116e047c33e8599015e230a08fc1a9057e073c0c2857b023e231a0c1c8c70b62047e6328864820b1bb404281b481bb06140da857b020a00a40e781a905d622f40e98445023e16440c1834d01ba231c2cc855d0e2a010c15587031d8d037606e860507f22b2c109411f83320b5459186930312037430283f9099e) (ReplayFast.packedGroup 6 0x46c00c8481151e1a4c4c7817700f106e633e88fc833b0d5429b84c7055a17440dc81bf0702067217ac657007900be0cf848114e20b5401742f39d3600620a8c0cb01c206440a842ef818e0ab20abc11702ad001600b800485d7073c11c826085d307840f6826a85b701a446542d183c207b421842a3839e0a8a167cc7708ee21c2162c883002e247a0fac1f505890b260fe81f91c710b160e7826a850f082433981fd03f2002406a417f82fe100a0cbce9d09f5014e0298287032d0afe26782c915b10aee00b8005161a314c07082d505ae1a9215cc413090a07b40f0818d0a9d0ace1b0846d06ed0ac62658a688557029c14d42a380ba09820b3c05d053e059c166429f83420174014429b84d6112c133429586c21ed44f483c7091104ae0958300834f04ac27541558256069a039c12b00e504960958124824f04ac09341238256048a001c1550005056e0ad800282af055c001427585f2000a0d2c1a5000509ce26f800280d701ac001427189ca000a06cc0d9000509be2718002823304640014117822e000a136c6c70a2500a6372802884d71b6c01442678dbe00a2130c6dd0051097e370802884bb142401442578a5a00a2128c63d005108ee18d802884730c740144235863e00a2119c50b0051089e29f8028844b18e401442238c6600a2044c0890051085e36c802884271b9c014420989f200a20fec69f005107e634e802883db1a2401441cf8d1600a20d0c6a1005106362438a06830b1a54014402788fe009a0bac44d06c905be34d82b082d70b8c26240bd81d602f20b1c48102e905660c886b281870b64061415189062bea0a5c0430ae9051e34d84b081cb1a5c07241398a820612097c483025d046e22e80048213001448940f5895e136407a86a8820f08dc46a40af808602bc1a040e58bfe3ada067c64f0c960fcc2f6895681870c1c08340c187720ffa053c505005102766f3898e80b3183430082a0809b138435c403f8dd200a2018c0310b22013401f80590bfa13e42c083690826027434f868c813b025c5ce830f0d3a300202cc429013a390a01fc04d00b2191c4418591127619bc33986770086150c2a08593066a17f409f81e9069a35d44ca80410882117c2578ab9137e247c0cf86f305ca1dfc3c288150fa21aa4291851f0bc2179c2fa83e909de15b472e838f0dee024c01f409d8d3e0e0c76e868b192501360188591137201342ce855d19b6010c27c857500f63b740ed832100a223543818e130c29025e1d4814680b316442d7863b069a17f200ec28d06520c141ca829502b215842f2801c804718743128766800b016408d80050052029c01189870e8a025c47b80a70236153400280290d2a1b9c04e82d505b223d400181db0cc2054461f409d917a261c2ec829100b2168417a809c814f261c02c88bd0b42027414282f50236001401482d505ae030c17188f713121ac4001831910de0c44723870b0a2a09ca011c6d305da0c64011409d800a00a404b86e906e10166060811b000a00a44c38059013a029c3a240c785de000a053c04309f219e438a80cf018e08d204ec09700b203044c3811b000a00a447b809d0bb2029c4c485eb0e2a1ba4067897d08ce03943c08a0f02961a4a072c2d7000a00a404b86e91b7221da067c0430aea0dac27c83671bfa15dc40b88450832379204ec0590236010c4c38005005202242c5837d0e890166002802900b2033c04e8988819f252402c80050052046c06080cf0bb222f443b89870b62039440787870236030c31383a302c61d8c148805518f62f6c62d825f03d903964c38ae110ed033e2c085b906d1016645e8949130e046c08480e500b2175c3a24059929204244c38ae510161d4c40687d1101e1d8c3c385b708fa0304002802909f217641f9829116aa178404b8c7500b20e542f78003027207fc067823b095e0ca45c0851c80b32524084809718ea039408d804303b61bfc2bd8cd300b104264c380050052186c044857d0bb103961db898715ca203c3b185b708fa042409c80e5012d04e64c38ae510161d4c406876d0b6e11f408d8043000a00a427c854d03c605ac0df85d906be0fcc2be8b55067209842e5878b0f1218ba084c11b04f60a4414285d90ab6007c084866481cb030408d8043130e07fc0e380e518ea183c2b583c90d860b54591812185fa000a072c6070b0d03064c3811b00021d1200ec331031a343460381a10ac21c5c107801c813b1ba404b407582de023432e405d863200a2002c391117a00140e9402f890200bc0e382ad019634ec61881ce805f1d24102804f039d009e02a8d33020202dc3644005931200640fc88f70d8e025c17880270bb2302c002805d08222f8c3078845005e145403a8d8301360c0c2a181490502027415984191cd100be4c481f911ee0bc404b86c7004e302c002805d17c610443078845005e1764018869b0006030408782d1060612a476a87830ea6101c2b885a6818326240fc88f705e2001406080e51b1a026a072c00501ca03064c481f911ee025c00c86c7004e302c002802f00060b8c178805d17c6104430788450bb200c4003822b02920e241388c491426352c22f809d0f06129c2de87530ae2101a02ec2f10e4a133426f8223044e205c0ef8e48805f0bc434386d30e4a13341108222800b025c3638027181626240fc88f705e2)) (q (ReplayFast.packedGroup 6 0x66e0fe81f90541065e02a846d1796103a0bfc61b02dd05e603489b882ab19ec0a4414d844a05e203bc1e10572104c242814d032e0e5c0fe84cb02fe14e403b8154832f07e411182e88307017432b417b84a20baa0bac0110cfa05d426e4149829222120bcc23904bd05de340801082eb061401f827302e30484360416f83420a8a0b6c05d0c3d059e1ce816682bb1a6468540118022246204dc48b046e110a00dc3f308c500464d582e102ba21f40c880110136006c17188c3050a39f40e78781141e0d444a7816d131e104c59c8487087600f41a482c90d462d340bb84511d3629c411987a1090206340bc803f030505b643e88c302ba064400d82e31cfa1e0450783510e7a1df43da87730022073c04d893308de1a4c6558e9b02ee2e0c0c28089042609842b2826b060623f427682c3041a05d204dc09b09ae3a6a04dc8c302ba12bc00d887d03323a9c3c287d10cf612044d680111d16147c0c281cf170605dc2768213013505764d5867b1186006c4d5828505c221f40b689ad002206140908271039e0ab436186c1038e00fc1098481033e26a45c18a5f0ebe058c181894f11fa0b345b58d4b00e21914700410f9812009a00dc01b0cf626aa017c1a1047600ba00dc2e1021e05744d68011028626a42bd803d0036230c43e8191030a01344d581cf0cf2152471c8cd5007e12046e78a5f05b20c0c32b88fc821f05744d68011028626a42bd81851356185c43e82e10322013415681cf038e0b0420e894f06aa12046e78a5f05b20c0c47e861f021e31e4154415d935a00442bd818502da0574361827105c105b607082e082bb26b430486031c7200440c2857b02ba1ad41708ad9055a01b4126815b8232056a0aec6bf0d82366430180571c71050e1098312823f139c37d411d885a38aa08dc4670326065c34940ef81de1bf41b081e703620802069c5bf069a18ea05cc5f91955026e044826a811b26fc04a89b881070a340a18db880f30224130402f84360b32015c2d30102049200cc5b3119500461798019005e01e400880b9023603840908271003200ac2088215055a105402f81c707ae06247048693101e1d8c069867d129e1d24461402b823600640158083023d00ae070812104e201a47048693101e1e1c04d811d05ba00ac27b818906520b5c0dc402b888210f4015808c823b19d410a409b84e2131c3628a6706b60236299815c81072d8c0468083029d023600c8781141e2b940da4083833e046c070812104e2314c19782d704f61bc427b802b02ba056c0b881ab0106023446a85f306ba3034318408d8d861a5c308401180f200bc17980190022026c6f9811d0d26203c40687870e1a1f4476b816f02f60664195832f04fe053c0cc80551a660404046816d09e6009a0bdc01900d2034c0c88bfb14be24020b7c8f318560b64034828112a5047600c80b9825e053a008c011013706d400c401180f200bc179811b003237cc0088ed50f021cf4507867d0d26253c23e846b013a135c1c3898e802300640178df305e60bc434d80790236004430b865b01a6133c09781910d861a4c52f85f3101e254c386809c80230bcc08d83fb0d360bc402680b9005e0d7402f80191be601e401e809b1aaa2b64378845f0a960044257869303320f543018803101a05ec35f8a210fa2303429185bb05320fa41c28b5f0cc902e6178869b1a960b3432b82210ade0e5a03cc02f05e601e4181811b003202e434d82f101a604bc0c8811d007a195c17181b51be62cca08ec079060602e406982f10d360b346a5811b055a06ec08e86af0cb22b64092808b04562dac35f89ff003205bc407867d06a2230a0b7c19100321e1c75381b4823b0bc434d82cd0376352c0ec861f009a026c2b7801081730c240dc8018813b00640a880d280f30c24181811b003206e409080e1055a09c434d8d4b059a104408b824b03762dac10a86450ce2104c01682bc80e309c40708b38805f0bcc00c867d00f2034c08d88c30172203c40687870e1a1f440cd8071005e263c2438413074e047421a809c823b0c245fd82bb04e2156204ec11b131e104c46180d3003212040cf819d11fa0274661827b050a30443488b4d0d0616240b783e1067a163408e826d1059027647e811b06060b341f0809c805f230c05c880314420064069880f0e1a20343e8819b00e205dc6a78481033e06744d487630f0e214403c811b0a5e2fcc27d8521077610d425786c30be60a14661830d005d01c600c8481033e06744d4811b06860794038419d8032191c52f8c0d06060c2421a83cb11f9066e05c880b0ea6230c03c80d302360064245806909ae14dc2638b8313521784148864b0c461a8c12d898f08de0db43468145033600f407081590035066e26b848b04b6110c0ce81b68173230c03c80d3023600640cd87f90172122c03484d70a6e131c5c189a90bc21a4c148864b08de188c17b40b99186034c00c80b90235066e46180d30032046c3f182f90173120434985910b6605dc0cd80b900e301c44c742f9918601e406980190236122c03484d70a6e131c5c189a90bc21a4c148846f131e1a8c311848d0ae613b4348835f0cd101e6069801902360b54178857b024203740c882851d4e1df43c08a21141e19f447e830900f2122c03484d70a6e2e0c4d48a71104611bc17bc6a3131d01e65a984ed0612) (ReplayFast.packedGroup 6 0x4e609c800683cb07a4003405980b2001a036c06d03d503960728006837b06f400340318062001a057c0af000d078666d800683bf363400341dd879a001a09fc13f000d004e009800683b71bfc00341d99c86001a0ebc407000d074e2ed800683a3076c00341cd8d6e001a006c00d000d070e03681d08297052c00341c19bca001a0dcc2b7000d01ee03d8006836f123c00341b585fe001a000c001000d027e04f8006827704ec00341b3861e001a078c0f1000d06ae5658006834710a4003419d8706001a0c6c711000d062e10e80068087010c00341858b5e001a0c1c36b000d06062ae800682ff2444003401f803e001a0bec3ad000d02ee05d800682f338ac003417798be001a0bac1c1000d05c67058006815702ac00340218042001a0b6cedd000d059e70a800682cb37c4003415b9b3e001a0a9c66d000d05266128006828f194c0034141962e001a09ecd37000d02160428006826f2e1400341319216001a096c9c5000d049e2ff8006824715a4003411f83be001a08bc1d7000d04562df8006821f01b41a3410d8c1a001a085c60f000d03fe2aa800681f30d4c00340f78ac6001a079c359000d035e2b3800681ab15ac00340cf8ada001a05ac557000d02c62a18006815b150400340a58ab6001a050c605000d024e1a6800680e71054734401d87e6029427487ff098612fc25987870ed6007448180c700e5022600382090086007c0448097050e0354086867906d2105c123408b83fa029c265841504a9021e003801f1b0901fe00382890086255c067805515c6186c0e1820280f319840034075800e076c0708275055901ce00381a1055a02d433c4071800e010c0d0810c80db15340034067816e04c2032c3c3022e00d2031c55901c60a5a030c29307ed015e09b8952809b00f43fd4007811602fc003404583fa0282011c0e701f2050200dc0610279005e0bf812a8023130c17386a8801f09bc0968396800f024c008867d01ee0ad40c280870022247c00b819f0212001c49d885900ce015c4dc811505e2073c011804508262d3400d86bd1a6a07dc119800f04ce12b411a8122803706142098b4d039e019c4dc811505e2240c00d8ab90d76088c0bd854904c209ac01e8303030203fc04889551c62121c21f83a70702116401a40458022165c08a82f11206061400d82e3039a0a1404380370d7a178469a8495054e043c15f4037839e061455c8147044608d41304023830a247c0cf80170212015c033801b13720454178890305c607341428859127601e418180ff064e25543bf87810216062c3b4873d0bc234d44ca8245047e1254234806300ca083c106811e803715ec0b2400781ee247c043819f056a00442d48291000e07342f4801b05c60e546a2877f006e1f5c06b83330aa1006e48f85e90b520a440e6801b0c8e005c0848185024209c43618955039e01c402282d712060174011804982ce352a022c5e90b520a440e6801b033e005c0244023824201745b580ad1a9619140a94007923e0a4400885a90c8e03dc00b8109056a0614043857b00da01340118249132a2d3402283e100ea1b0c30181b303ee01fc119800f000e060c256812301020994039824e80eb073c2bd84af099e2ae40b68549120600f416c8685092603cc4aa8a4f031a05f40934045923e005c08481cf029201d422f825a804703dc48f88591276005c08482b5039e0614036857b052200442d48087033e11a403a80230d86178430181b3092a105433c80450c2e032c0c1890305b2284c3c087830e7a1d4c07e80ed1481008e2348859127615ec148819f095e2ae42e4816d12060b64509877f0f021e0c3c2874d0e7a1f440588cab139213041f2851f0a461bec27a8cf703ce008c18282110e4501d648f8859002e04240e7857b033e06140a486c30bc206cc20a868f007a1bc4156833f038e15443ef87dd0fb21e1c38687d10ff20cc4197864b157e0b6403a81a2829315ec55c85c7085e13da0a3c18515720c8c111826a821f12dc3ef40578242061403381710d7e015c1388d350bb101e61048078821702241a182eb1c620a74331406d8af6013413880e10de21b0c1568603049a01b40ad82a081ef0ad4068c1cf03b9019e10989b8809f01545e582a4809311e458d877f009e01243b487d7048a15441e0871900cd03160cf87870e1a043a001c44104a6000a056c1a1018e0b32051c4d509962e72050c1f91739026e0638904810f021c049c8c9011719f40084087802219f40ba845b02ee05240c881d30022108405182e3010e028c0a489bf02f2051c48181850226135c0e784210022191c04d80930ba2190414d8613011609dc13c81e114f60af46a880f68127216449d82e90126265204dc647030a044c11881471206135c42c893b084200441f38995012617443098a7b0142255424580ad0136097410b85c0814317a41718285039a064462380ff08da02843ad830516161da40688bc3047e083431b40938bd216a41718285039a073c0c882eb04c20c0c11a832701fe02443bf878101261da43eb875d047e0f042a8838b041a082c1078be5021618dc066871e814726fc0c2803f0e41021e0438d96814311b458440878bd216a414281cd1a8a0cc40278055009202843c1402f839e068402e816f05da0fec02f864d0c3e00bc32b80350cf2031416f80870145))) (q (q (ReplayFast.packedGroup 6 0x6c02681931162015c0e78049082601fc012890d1422015401181008093000c0e7891f090216643498805102a108c4908001032602e440687d10982203c38686471072242448a89c909ce016c477824100ba012202dc003141e200c2e786ef0df5015e032891e809b0274094401d8006006c14d86730039001e48f800700b100a611181f903e9001e014891f0036001c16540178006006c0bb802b0b46005c1564007923a000460280a1010a05746d981cf000e088c0bd816702de03940dd822880770dbc08a80930dee033c0e385c28053247400d81ad0286248200dc003017e053c02b805b009a00a40c882e3011e188c2cc828d16622cbc198848308de28943be877f0f060c2c18689e914421d343a982c7007615cc2f1864f0c960d8c1de85e50f22086425584970932006a047c003000a231c08285a114e219ec240812f08de26ec26b815b017500a6026805b00ae053c05f891d116205240828921011e016400180bf0b32188c02f81d700521fe409d8a0f06a2243202fc0010226098c263404d8006016c02b80bf029e027c00281910032031c0a488cb009a0a440498111011e0034482813b0916017c0748a50818f00640b980be813f02fc02c80bf00cb0064165405b829e02fc032809f000a027406381490212232c038805a818f053c02b80bf013e001404e8172813f02fc0a4892100b20276090800101c209c415686c3010e03dc2204065817e01d402c4057817e01640018647029e02fc04f806903ca04bc06f855f0d26203c3c3870d0ec6052402b80af00aa02740328c21050a241410281c70cce038a032c14f00ea01e45fd828280670384071817d018e00cc08b811f034a0192071c0e105dd037e05f809f00d20b2a04fc003029e02fc240814901ce041c084800101c6037c04f80dd0217168474540df8006041c0738149029e042407182e3014202fc0cf8481095e13842678397015a17240d1855f0d263a2c591880f101a20bc45988b704fa0a2c3c387d11cee34a406f85228213000c05f814f033e120442e893f1196168474582850d2603845388803101e0b5451087870ec60ab40ef8d4f19861d540e3811f061a07fc2e180350696079c52a4107829e052407380bf03a201d4069801912ae232c1a8880f0f0e1c345fd809d05060ab2073c149029e02fc49080011162006407180e7013e098c04240e7800602fc2d08001095e36cc08d80ad1bce2452071c001024209c404f40198af6006206dc4cb0959036600183b3055500ce06480e10066077c04382ad0cb2110205dc99700d2264a057c2db118d026e001802512520b4404d40a9831e2bca04dc12f059e21da04bc00119aa06dc0b4409183b20594067400b87ea002a047c0030b32188c0c984810d26200c407880b0e1a1d4c60d83750c9d006600c81dd0dc60652044c0010826056c0f6808182622ae203fc41302b604fc0f68487169d01ee078844080e7024c209815b027e121c1d380db032a2d3424f81a7046e0f3c0c5817680e3122c06480e102fd01ae2208671088219dc33a84150642073409c810d0da1000e001806b058a261a035c00300b319fc08440438002042c0fd403381b2055a014c10b003f049c1cb401d83fa052a001c01d000624ec33d893e8007000c00ec36d0002010c00e810b024e0514368401d800207a420b81b50176063200cc1d3039a076c0e980010af6077436183370872185a001c01d00860db4490801f011200a403d80331376232c14889bf12ae0064442812f0ebe01541a88159038e203c406880b0ec61db43a9820300fe078c0018059038900ce0e88032803f24844df801f137601ec465804d029e016e1488957003204bc3af835102b2071c40780e10f0e0ab4610809a809b07444658957124226fc4428075025e0d440c8880f1b9e1c3416a809d0559007e1b68043003e061404b811d00e6048c4ab8321119607a4698890518421e045078351110900760a48029011201ec1b68043003a045c0f781c5040e013433d891f1192220c01889b912aa008414885ed00aa020c02c8191011e1dfc3c087830ed2205439e875304861aa432581330c3603ec05780e70571016607080c903be0e1c06380af044e095c116404d878a052a014c04303fa075200ec149011201ec1b68043005619ec42c891f1192220c01889b912aa00841488055009a0074001802903220f8a026c08906da010c0e88075005a022c019c0590302052a016c4c3092500ae071804c8053000c021836d0116022403d82ad02560684038805d0d1a105c0da832101e600a412b8d7d053e09740924029872e00b41e985d3006608ac015805a8007010c1b6808b01c203240838183082e0c8405d80f300860db404580e10192060c33a808900f60e1c1b48003028201ac0dc8257037e07c4157809104ba00a2001c0f30066016c05480810005060e0f4844103f205920c0c1f9036a04c20a5c165072e043406a410780860384064817d018e1a34043c2ad082e02ea026c0db009901ee03d8181030607840a581d1064207a408385d50c2901ce0c2801f06da010c08b81ef0af2071404381b30a8a01cc11641498cf602fa091c0f3023e048a08ec01f0086024c03d81e102960524404832101b606a46494007823a001a0cac195000d034e069800683d3169c0034097812e001a074c0e9000d) (ReplayFast.packedGroup 6 0x324019801303b2006433b841702da035419f816506ee00a43c984ed0755006600f801b088203e402281788027000c00680c90036073c005801f076607f420a80a70382110406d814d045e03cc08c81f30379004600f88c8801f000c00f893b10b2001c00582e5001a0794038813b091626e40c8816b001223240c485ed0efe1e043c189950062205439e875309ce192c07a81350d5232ac30e806309720e82006c01f000e0034002c0051105003600f8883001a11a423f800b003e001c00d8955132a022409f815b00a212bc0588117033a0232006c0030016007c003893b001a0b8c007895511920cd41428011137e004c4dc8db90f021e0c3ae87970ea6103c04c8ae28027000400f801b0426008c55c80ad039e335c01b401180060154003800b050a0b8c0cf84c30de62d0458d87810f0a07240e5873d0eba1f440298a1102c202cc05b8038801f000c003800b001a0b8c00f893b10b2067c00d8093001e26e41468db90efe1e043c18785102a1cf43a987d100fe108c2608995137e139c4e488c9006232ac00880cb00a203f40d780ed0df6179452040118002007c00d8ad9027a073c0da80810881003e0018093001a007c49d8007033e002c323811503c206ac01e813f0082265446480ab006203c42208ab9137e1bcc3bf87810f0a20543ae87d10022109c4e485e10bce17d401d400d8006001c005801f013a003400789bf1372255401085ed0b36020a007c003003e001c04e89bf001600344dc85ed051a038449d8859027e265446480310de602543be878309661ed43a984251482146c682400d8006001c00f809d137e008449d8859033e1084005800d12aa232419a82850de601543c08b1b16821cf40e481cb00ce34ea006c00301c2024c09f81150356010405580f1001d002e001801f000e006c44188591276001400c89bf004201d446481910062002c009802512aa0b4402a899506c211b40268903017a00344dc8a1305221df43c08b1b13d21cf40d88cab0385003600d801f1106001c002800b039e0744052800d0162051c04580450296088c10f400d8016001c00f8883000a00f400e800d014601aa00ec0030036007c4418007000a002c0098955119200941688995039e0154018833f01f203cc159804506421e4c0bc89e9014e168c30d81f48017001c00f8883000a01d400c800b08fe11a44aa80731329002e001801f000e220c002804d120600644df8075098623240188191004224ec42c81d1003a2554016805513720294134800b06c2057c05e802702ee00d419f8455056633146b040278006007400584450922007c4aa83611192001c441800500ea00644df8021005a26e4052803d004e00ac0174035800601540d781770df20cfc6558bb7056500be00d81cf000e007c441800500ea006419080350ab210fc07c80ff008a324c0d3402b81e632940e64027814a007c44188c900aa001c002803100ea06440e8817501ae033c0488677151a0cfc07984a1064a28cc0ca400b8006001c00f8883000a00644df802100ea23240268903003a255413484c3032200ac3be87810f0a1dcc39e87d10186002c013402b8006007c0038883000a00644df88c9003a2554010804d120609a403a802d0986216400d8af9030e0314251807d0faa20643e187ef19fa1aa40368500803b007c0038883000a00644df80750986232401081d101a6024c63a89b9001a284c3bf8785102a1f443548cfd0bc213b409b801c803f016400f802b02a9007e015801b0cf600bc22f812f08de04ec0048997000200fc021801f02250026003801b03da104c16880e90012066c098402f800619ec003802f009e0b8c0c8802b00ae02bc2d08b3280af000c2cc8158809f000c003802b005e064400d80130136006433d895710ba009416889971196013448282d90006373c02a83610b3e2b845388269101e203414787870eda302415980c106f1013600d805d000e006c0d082ed05ea054a017c0070056108400d80e1019201d40388033013a0e1c04d83730cf6255c4828997005e232a024c0030f0e1c343b183270606065a017c00300aa001c14283610b3e21740248ae104d2203c40686d70ec61db43c6875505660de41dc810e8057006c015867b01a22212015c02b000e120433d802f009a013c463801b119603741098096809f1c04001404d8216000a017c003000e19ec00c802f12ae167c570880f0e1a013416a807902a2232a026c019005619ec01789570006001c2cf8ae1101e1e1c0cc832b199209643b1870d100627a433d893f10ba120446580551a7631ec05c823d020203341a5873301dd00be00c802b000e19ec24081990036034c63a89bb009a0b640178904809b1194003402b805619ec04e88848057000c03a80e1000e108400d8481033e027433d804912ae024c01589bb0b32058c598890505aa021c22088bb039e05c2024c003000e006c2cf8ae1101e1e1c386876300920b541b982ad038e232c0e7805d009d01260038e7d119500ae0708093022a06ac0f08e0700f60a5a011c2130109003e0078440800f247c02c802b0046247c00382ca8057247c02b805880270744049813b0916004c006802b194a052a003c01b149a010c00080070c8e247c02f8127039e03641cb4023923e0164001886b123e120400385990d2620343e8880f0e1a)) (q (ReplayFast.packedGroup 4 0xfa430e838d0df6011c07580fa8027003400f801b1372365c0f2807712aa0046236899480130034003800f08be0ac4004800b003e2654236895503ca01c40bf89b902d612bc252400f803e220c001800b000e0b94006801f0036216449d800f004a2554168899500260a342f6859b0022032c02880e1035e0644198877f0f021e0c40a873d0ea604d41f880fd09ce02a4081864b097203b402586208023000c00f800f12aa004c2cd800b0bda001c146801b001a0094168899506c224ec42c82e5002201540e78015032201245a08b1b0fce1ffc07680eb0392072c20f806100dd0056001801b003e003c4aa800d004a0b444ca8011039e004c323801500aa166c00585ed000e0a341b0893b05ca032400b801901e2110c19f837717a61e4c3ca83ed052a35a200bc00d003607f420a80a70116007406d80f302320652009c003003e003c4aa801b001a00941688995000e002c17286a71372365c0088031050a01540e7801300a2038405881170322022c02481d90f3a1f9c00b833f0565004e001801b003e003c4aa800d004a0b444ca86a70022073c02a800700160a140188d9713720b94009819100921e743f382b3067e00740ec8c9f002e05b405a84170cf2110426a819a803b003420a84cb0881004e001801b039e0d84003800d003e) (q (ReplayFast.packedGroup 2 0x401f8069022604f40e780d88007007c4418003001e003400f801b001200944aa82d100210026001800901c2003c009800b000e0b94146819106621dfc40a83f1097200342f680f5026a1e0c3a987810eba1cf400f893b10b200f40d780cb08be1084049812d03c2056c46482490b2201041c584250c96) (ReplayFast.packedGroup 0 0x1c00f8005001a000c00f801b137e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462740 : (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) p2462740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h90 h91 h92
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z994 u28 28),Z2048,Z2786⟩,⟨⟨(R u71 Z320 71),(R Z3956 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1189,Z2242,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z571 u28 28),Z4061,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1550 u96 96),Z2408,Z3324⟩,⟨⟨(R u71 Z751 71),Z4134,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1847,Z2633,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1058,Z2117,Z2810⟩,⟨⟨(R u7 Z344 7),Z3974,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1233 u84 84) u96 96),(R u101 Z2311 101),(R u121 Z3144 121)⟩,⟨⟨Z644,(R Z4077 u96 96),Z644,Z644⟩,(R Z1603 u96 96),(R Z2460 u64 64),Z3386⟩,⟨⟨Z778,(R Z4150 u124 124),Z778,Z778⟩,(R u37 (R Z1888 u5 5) 37),Z2656,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1099,(R Z2168 u122 122),Z2855⟩,⟨⟨(R u65 Z418 65),(R Z3992 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1461,Z2344,(R Z3207 u122 122)⟩,⟨⟨Z679,Z4100,Z679,Z679⟩,Z1726,(R u121 Z2519 121),Z3437⟩,⟨⟨(R u65 Z853 65),(R Z4166 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u37 Z1912 37),(R (R Z2695 u84 84) u124 124),Z3752⟩⟩,⟨⟨⟨Z261,Z3938,Z261,Z261⟩,(R u7 Z1148 7),Z2224,Z2906⟩,⟨⟨(R u90 Z485 90),Z4010,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1510,Z2372,Z3261⟩,⟨⟨(R u7 Z710 7),Z4117,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1773,Z2583,Z3514⟩,⟨(R Z913 u84 84),(R u101 (R u71 Z1988 71) 101),Z2753,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1024,Z2054,Z2792⟩,⟨⟨(R u71 Z328 71),(R Z3960 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1195,Z2254,(R u121 Z3037 121)⟩,⟨⟨Z605,(R Z4065 u96 96),Z605,Z605⟩,Z1557,Z2418,Z3333⟩,⟨⟨Z764,Z4138,Z764,Z764⟩,Z1864,Z2643,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3896 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1070 u69 69),Z2145,Z2817⟩,⟨⟨(R u71 Z365 71),Z3978,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 (R u90 Z1328 90) 92),(R u101 Z2320 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4084,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1628 u28 28) u64 64),Z2464,Z3403⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4154,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,(R u101 Z1892 101),Z2660,Z3689⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,Z1107,(R (R Z2193 u41 41) u59 59),Z2862⟩,⟨⟨(R Z436 u89 89),(R (R Z3996 u84 84) u124 124),(R Z436 u89 89),(R Z436 u89 89)⟩,Z1475,Z2354,Z3231⟩,⟨⟨Z686,Z4105,Z686,Z686⟩,Z1749,(R u121 Z2532 121),Z3446⟩,⟨Z865,(R u101 Z1936 101),Z2700,Z3758⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3944 u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1161 71),Z2230,Z2910⟩,⟨⟨Z494,(R Z4014 u124 124),Z494,Z494⟩,Z1520,Z2377,Z3293⟩,⟨⟨(R u7 Z720 7),Z4121,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1813,(R Z2591 u122 122),Z3528⟩,⟨Z924,Z2011,Z2766,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,Z2059,Z2797⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3966,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1200,(R (R Z2274 u76 76) u124 124),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z626,(R Z4069 u96 96),Z626,Z626⟩,Z1569,Z2430,Z3351⟩,⟨⟨Z770,Z4142,Z770,Z770⟩,Z1868,Z2647,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3900 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1075 u69 69),Z2152,Z2833⟩,⟨⟨(R u71 Z370 71),(R (R Z3984 u84 84) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 (R u91 Z1373 91) 92),Z2330,Z3193⟩,⟨⟨Z664,Z4090,Z664,Z664⟩,(R (R Z1632 u28 28) u64 64),Z2473,Z3424⟩,⟨⟨(R u1 Z814 1),Z4158,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 Z1899 101),Z2664,Z3708⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,Z1124,Z2209,(R Z2885 u64 64)⟩,⟨⟨Z451,(R Z4002 u96 96),Z451,Z451⟩,(R Z1498 u89 89),Z2362,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z696,Z4109,Z696,Z696⟩,Z1754,(R Z2564 u49 49),Z3458⟩,⟨(R Z889 u26 26),(R u101 Z1940 101),(R u101 Z2729 101),Z3762⟩⟩,⟨⟨⟨Z293,(R Z3948 u76 76),Z293,Z293⟩,(R u71 Z1169 71),Z2234,(R u121 Z2937 121)⟩,⟨⟨(R u91 Z531 91),Z4052,(R u91 Z531 91),(R u91 Z531 91)⟩,(R u90 Z1533 90),Z2385,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u71 Z733 71),(R Z4126 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1822,Z2613,Z3545⟩,⟨(R u91 Z961 91),Z2025,Z2771,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1050,(R u121 Z2102 121),Z2803⟩,⟨⟨(R u7 Z339 7),Z3970,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1212,(R u37 Z2291 37),(R u121 Z3137 121)⟩,⟨⟨Z632,(R Z4073 u96 96),Z632,Z632⟩,(R u91 Z1592 91),Z2435,Z3375⟩,⟨⟨Z774,Z4146,Z774,Z774⟩,(R u37 Z1875 37),Z2652,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3909 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1092,Z2161,Z2841⟩,⟨⟨(R u1 Z392 1),(R Z3988 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 (R u91 Z1377 91) 92),Z2339,Z3200⟩,⟨⟨Z674,Z4096,Z674,Z674⟩,(R u101 (R u65 Z1698 65) 101),Z2484,Z3432⟩,⟨⟨(R u65 Z840 65),(R Z4162 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 Z1906 37),Z2674,Z3722⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3933 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u7 Z1137 7),Z2220,Z2890⟩,⟨⟨(R u90 Z472 90),Z4006,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1503,Z2368,Z3257⟩,⟨⟨Z702,Z4113,Z702,Z702⟩,Z1758,Z2573,Z3505⟩,⟨(R u90 Z907 90),(R u37 (R u7 Z1962 7) 37),(R u101 Z2738 101),Z3778⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3952 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),Z2238,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z547,Z4057,Z547,Z547⟩,(R u90 Z1543 90),Z2394,Z3319⟩,⟨⟨(R u71 Z742 71),Z4130,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1843,(R Z2619 u59 59),Z3610⟩,⟨Z986,Z2031,Z2780,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z995 u28 28),Z2049,Z2788⟩,⟨⟨(R u71 Z321 71),(R (R Z3957 u76 76) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1191,Z2243,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R Z572 u28 28),(R Z4062 u124 124),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1553,Z2409,Z3325⟩,⟨⟨Z758,Z4135,Z758,Z758⟩,Z1849,Z2639,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1060,Z2135,Z2811⟩,⟨⟨Z360,Z3975,Z360,Z360⟩,(R (R Z1234 u84 84) u96 96),(R u101 Z2313 101),(R u121 Z3149 121)⟩,⟨⟨(R Z646 u69 69),(R Z4078 u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1608,(R Z2461 u64 64),Z3388⟩,⟨⟨Z788,Z4151,Z788,Z788⟩,(R u101 Z1889 101),Z2657,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3918,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1100,(R Z2169 u122 122),Z2856⟩,⟨⟨(R u65 Z422 65),(R Z3993 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1469 u25 25) u61 61),Z2345,(R Z3209 u122 122)⟩,⟨⟨Z681,Z4102,Z681,Z681⟩,Z1729,(R u121 Z2523 121),Z3439⟩,⟨⟨(R u65 Z856 65),Z4167,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 Z1914 37),(R (R Z2697 u84 84) u124 124),Z3754⟩⟩,⟨⟨⟨Z264,(R Z3939 u76 76),Z264,Z264⟩,(R u7 Z1149 7),Z2227,Z2907⟩,⟨⟨(R u90 Z486 90),Z4011,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1514,Z2373,Z3262⟩,⟨⟨(R u7 Z713 7),Z4118,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1787,Z2586,Z3515⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),Z2754,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,Z2055,Z2793⟩,⟨⟨(R u71 Z330 71),Z3961,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1196,Z2260,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z609,(R Z4066 u96 96),Z609,Z609⟩,Z1562,Z2420,Z3335⟩,⟨⟨Z765,Z4139,Z765,Z765⟩,Z1865,Z2644,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3897,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1072 u69 69),Z2147,Z2821⟩,⟨⟨(R u71 Z367 71),Z3979,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1331 90),(R u101 Z2322 101),Z3186⟩,⟨⟨Z652,Z4085,Z652,Z652⟩,(R (R Z1629 u28 28) u64 64),Z2467,Z3410⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4155 u124 124),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R u101 Z1895 101),Z2661,Z3690⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,Z1109,(R (R Z2194 u41 41) u59 59),(R Z2881 u64 64)⟩,⟨⟨Z440,(R Z3997 u84 84),Z440,Z440⟩,Z1476,Z2356,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z689,Z4106,Z689,Z689⟩,Z1750,Z2537,Z3449⟩,⟨Z876,(R u101 Z1937 101),(R u37 Z2703 37),Z3759⟩⟩,⟨⟨⟨Z284,(R (R Z3945 u76 76) u96 96),Z284,Z284⟩,(R u71 Z1163 71),Z2231,Z2911⟩,⟨⟨Z497,Z4015,Z497,Z497⟩,(R Z1525 u26 26),Z2379,Z3298⟩,⟨⟨(R u7 Z722 7),Z4123,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1814,(R Z2592 u122 122),Z3534⟩,⟨Z930,Z2022,Z2767,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,(R u121 Z2093 121),Z2798⟩,⟨⟨Z334,Z3967,Z334,Z334⟩,Z1201,(R (R Z2275 u76 76) u124 124),(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨Z628,(R Z4070 u96 96),Z628,Z628⟩,(R Z1579 u27 27),Z2432,Z3359⟩,⟨⟨Z771,Z4143,Z771,Z771⟩,Z1869,Z2648,Z3652⟩⟩,⟨⟨⟨Z87,Z3901,Z87,Z87⟩,Z1076,Z2154,Z2834⟩,⟨⟨Z386,(R Z3985 u84 84),Z386,Z386⟩,(R u92 (R u91 Z1374 91) 92),Z2332,Z3194⟩,⟨⟨Z670,Z4091,Z670,Z670⟩,(R u37 (R u1 Z1666 1) 37),Z2480,Z3425⟩,⟨⟨(R u1 Z817 1),(R Z4159 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 Z1901 101),Z2665,Z3715⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,Z1126,Z2217,Z2886⟩,⟨⟨Z453,Z4003,Z453,Z453⟩,(R Z1499 u89 89),Z2365,Z3245⟩,⟨⟨Z699,Z4110,Z699,Z699⟩,Z1755,Z2568,Z3477⟩,⟨(R u90 Z895 90),(R u101 Z1941 101),(R u101 Z2732 101),Z3763⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3949 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),Z2235,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z535 91),Z4053,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1534,Z2388,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u71 Z736 71),(R Z4127 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1831,(R (R Z2615 u49 49) u59 59),Z3589⟩,⟨(R Z966 u84 84),Z2028,Z2772,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1051,(R u121 Z2106 121),Z2806⟩,⟨⟨(R u7 Z340 7),Z3971,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1224,(R u101 Z2304 101),(R u121 Z3138 121)⟩,⟨⟨Z635,(R Z4074 u96 96),Z635,Z635⟩,Z1594,Z2437,Z3382⟩,⟨⟨Z775,Z4147,Z775,Z775⟩,(R u37 Z1879 37),Z2653,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3910 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1094,(R Z2164 u122 122),Z2843⟩,⟨⟨(R u1 Z398 1),(R Z3989 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u91 Z1384 91),Z2340,Z3204⟩,⟨⟨Z675,(R Z4097 u124 124),Z675,Z675⟩,(R u101 (R u65 Z1703 65) 101),Z2485,Z3433⟩,⟨⟨(R u65 Z843 65),Z4163,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 Z1907 37),Z2676,Z3724⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z3934 u124 124),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u7 Z1139 7),Z2221,Z2893⟩,⟨⟨(R u90 Z476 90),Z4007,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1504,Z2369,Z3258⟩,⟨⟨Z703,Z4114,Z703,Z703⟩,Z1760,Z2574,Z3509⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1971 7) 37),(R u101 Z2742 101),Z3780⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3953 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,Z2239,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z567 u28 28),Z4058,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u90 Z1544 90),Z2401,Z3321⟩,⟨⟨(R u71 Z745 71),Z4131,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1844,Z2621,Z3613⟩,⟨Z989,Z2033,Z2781,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z996 u28 28),Z2051,Z2790⟩,⟨⟨(R u71 Z322 71),(R Z3958 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1193,Z2250,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z599,Z4063,Z599,Z599⟩,Z1555,Z2411,Z3327⟩,⟨⟨Z759,Z4136,Z759,Z759⟩,Z1852,Z2641,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1064,(R Z2139 u41 41),Z2813⟩,⟨⟨(R u71 Z362 71),Z3976,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u92 (R u90 Z1325 90) 92),(R u101 Z2316 101),(R u121 Z3150 121)⟩,⟨⟨(R Z647 u69 69),Z4080,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1609,Z2462,Z3390⟩,⟨⟨Z799,Z4152,Z799,Z799⟩,(R u101 Z1890 101),Z2658,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3919,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1102,Z2170,Z2858⟩,⟨⟨(R u65 Z424 65),(R Z3994 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1470 u25 25) u61 61),Z2347,(R Z3210 u122 122)⟩,⟨⟨Z682,Z4103,Z682,Z682⟩,Z1734,(R u121 Z2525 121),Z3443⟩,⟨(R Z859 u89 89),(R u101 Z1932 101),(R (R Z2698 u84 84) u124 124),Z3756⟩⟩,⟨⟨⟨Z267,(R (R Z3940 u76 76) u84 84),Z267,Z267⟩,Z1151,Z2228,Z2908⟩,⟨⟨(R Z488 u76 76),Z4012,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1515,Z2374,Z3263⟩,⟨⟨(R u7 Z716 7),Z4119,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1788,(R Z2588 u122 122),Z3517⟩,⟨Z918,(R u101 (R u71 Z1999 71) 101),Z2757,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,Z2056,Z2794⟩,⟨⟨(R u71 Z331 71),Z3964,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1197,(R (R Z2272 u76 76) u124 124),(R u121 Z3039 121)⟩,⟨⟨(R Z621 u5 5),(R Z4067 u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1563,Z2424,Z3339⟩,⟨⟨Z768,Z4140,Z768,Z768⟩,Z1866,Z2645,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3898,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1073 u69 69),Z2148,Z2824⟩,⟨⟨(R u71 Z368 71),(R Z3980 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2325,Z3187⟩,⟨⟨Z657,Z4086,Z657,Z657⟩,(R Z1630 u64 64),Z2468,Z3412⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4156,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R u101 Z1896 101),Z2662,Z3691⟩⟩,⟨⟨⟨Z157,Z3924,Z157,Z157⟩,Z1121,(R Z2195 u59 59),(R Z2883 u64 64)⟩,⟨⟨Z441,(R Z3998 u84 84),Z441,Z441⟩,(R Z1495 u89 89),Z2358,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z693,Z4107,Z693,Z693⟩,Z1752,Z2541,Z3452⟩,⟨Z877,(R u101 Z1938 101),(R u37 Z2716 37),Z3760⟩⟩,⟨⟨⟨Z285,(R Z3946 u76 76),Z285,Z285⟩,(R u71 Z1165 71),Z2232,(R u121 Z2935 121)⟩,⟨⟨Z500,Z4016,Z500,Z500⟩,(R u90 Z1531 90),Z2382,Z3304⟩,⟨⟨(R u7 Z723 7),Z4124,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1817,(R Z2593 u122 122),Z3536⟩,⟨(R Z943 u27 27),Z2023,Z2768,Z3809⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),(R u121 Z2096 121),Z2799⟩,⟨⟨(R u7 Z335 7),Z3968,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1202,Z2276,(R u121 Z3132 121)⟩,⟨⟨Z629,(R Z4071 u96 96),Z629,Z629⟩,(R u91 Z1590 91),Z2433,Z3372⟩,⟨⟨Z772,(R Z4144 u124 124),Z772,Z772⟩,Z1870,Z2649,Z3653⟩⟩,⟨⟨⟨Z88,Z3902,Z88,Z88⟩,Z1079,Z2156,Z2837⟩,⟨⟨Z387,(R Z3986 u84 84),Z387,Z387⟩,(R u92 (R u91 Z1375 91) 92),Z2333,Z3198⟩,⟨⟨Z671,Z4092,Z671,Z671⟩,(R u37 (R u1 Z1672 1) 37),Z2482,Z3427⟩,⟨⟨(R u1 Z823 1),Z4160,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R Z1904 u69 69) 101),Z2666,Z3716⟩⟩,⟨⟨⟨Z161,Z3930,Z161,Z161⟩,Z1127,Z2218,Z2887⟩,⟨⟨Z455,Z4004,Z455,Z455⟩,Z1500,Z2366,Z3246⟩,⟨⟨Z700,(R Z4111 u124 124),Z700,Z700⟩,Z1756,Z2570,Z3488⟩,⟨Z897,Z1957,(R u101 Z2734 101),Z3764⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3950 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1172 71),Z2236,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z538 91),Z4055,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1535,Z2389,Z3317⟩,⟨⟨(R u71 Z739 71),Z4128,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1839,(R (R Z2616 u49 49) u59 59),Z3599⟩,⟨Z973,Z2029,Z2773,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1054,(R u121 Z2109 121),Z2807⟩,⟨⟨(R u7 Z341 7),Z3972,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1229 u84 84) u96 96),(R u101 Z2307 101),(R u121 Z3142 121)⟩,⟨⟨Z637,(R Z4075 u96 96),Z637,Z637⟩,(R u91 Z1597 91),(R Z2456 u64 64),Z3384⟩,⟨⟨Z776,Z4148,Z776,Z776⟩,(R u37 Z1880 37),Z2654,Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3912,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1097,(R Z2166 u122 122),Z2847⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R Z3990 u84 84),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u91 (R Z1393 u89 89) 91),Z2342,(R Z3205 u122 122)⟩,⟨⟨Z676,(R Z4098 u124 124),Z676,Z676⟩,(R u101 (R u65 Z1704 65) 101),Z2487,Z3434⟩,⟨⟨(R u65 Z847 65),Z4164,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u37 Z1908 37),Z2679,Z3742⟩⟩,⟨⟨⟨Z247,Z3935,Z247,Z247⟩,(R u7 Z1145 7),Z2222,Z2902⟩,⟨⟨(R u90 Z483 90),Z4008,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1508,Z2370,Z3259⟩,⟨⟨Z704,Z4115,Z704,Z704⟩,Z1761,Z2577,Z3510⟩,⟨Z909,(R u37 (R u7 Z1973 7) 37),(R u101 Z2745 101),Z3782⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3954 u76 76),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1184,Z2240,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R Z569 u28 28),Z4059,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u90 Z1545 90),Z2404,Z3322⟩,⟨⟨(R u71 Z746 71),Z4132,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1845,Z2627,Z3614⟩,⟨(R Z991 u28 28),Z2034,Z2783,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,Z2053,Z2791⟩,⟨⟨(R u71 Z327 71),(R Z3959 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1194,Z2251,(R u121 Z3036 121)⟩,⟨⟨Z602,Z4064,Z602,Z602⟩,Z1556,Z2414,Z3328⟩,⟨⟨Z761,(R Z4137 u124 124),Z761,Z761⟩,Z1858,Z2642,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1067,Z2144,Z2815⟩,⟨⟨(R u71 Z364 71),(R Z3977 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 (R u90 Z1326 90) 92),(R u101 Z2317 101),Z3158⟩,⟨⟨(R Z649 u69 69),Z4083,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1627 u28 28),Z2463,Z3397⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4153,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R u101 Z1891 101),Z2659,Z3670⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,Z1103,(R (R Z2191 u41 41) u59 59),Z2859⟩,⟨⟨(R u65 Z431 65),(R Z3995 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1471 u61 61),Z2349,Z3211⟩,⟨⟨Z685,Z4104,Z685,Z685⟩,Z1737,(R u121 Z2529 121),Z3445⟩,⟨Z864,(R u101 Z1933 101),(R (R Z2699 u84 84) u124 124),Z3757⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3941 u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1158 71),Z2229,Z2909⟩,⟨⟨Z493,Z4013,Z493,Z493⟩,Z1516,Z2375,Z3292⟩,⟨⟨(R u7 Z719 7),Z4120,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1799,(R Z2589 u122 122),Z3524⟩,⟨Z921,(R u101 (R u71 Z2000 71) 101),Z2762,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,Z2057,Z2796⟩,⟨⟨(R u71 Z332 71),(R Z3965 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1199,(R (R Z2273 u76 76) u124 124),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z625 u5 5),(R Z4068 u96 96),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1568,Z2427,Z3341⟩,⟨⟨Z769,Z4141,Z769,Z769⟩,Z1867,Z2646,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3899 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1074 u69 69),Z2150,Z2832⟩,⟨⟨(R u71 Z369 71),(R Z3983 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 (R u91 Z1372 91) 92),Z2329,Z3188⟩,⟨⟨Z659,Z4088,Z659,Z659⟩,(R (R Z1631 u28 28) u64 64),Z2471,Z3417⟩,⟨⟨Z811,Z4157,Z811,Z811⟩,(R u101 Z1898 101),Z2663,Z3696⟩⟩,⟨⟨⟨Z158,Z3926,Z158,Z158⟩,Z1123,Z2200,(R Z2884 u64 64)⟩,⟨⟨Z444,Z4001,Z444,Z444⟩,(R Z1496 u89 89),Z2361,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z694,Z4108,Z694,Z694⟩,Z1753,Z2560,Z3454⟩,⟨Z880,(R u101 Z1939 101),(R (R Z2722 u49 49) u61 61),Z3761⟩⟩,⟨⟨⟨Z287,(R Z3947 u76 76),Z287,Z287⟩,(R u71 Z1167 71),Z2233,(R u121 Z2936 121)⟩,⟨⟨(R Z519 u27 27),(R Z4050 u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,(R u90 Z1532 90),Z2383,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u7 Z725 7),Z4125,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1818,Z2594,Z3540⟩,⟨(R u91 Z958 91),Z2024,Z2769,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1049 u5 5),(R u121 Z2100 121),Z2802⟩,⟨⟨(R u7 Z338 7),Z3969,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1205,(R u37 Z2278 37),(R u121 Z3136 121)⟩,⟨⟨Z631,(R Z4072 u96 96),Z631,Z631⟩,(R u91 Z1591 91),Z2434,Z3373⟩,⟨⟨Z773,Z4145,Z773,Z773⟩,(R u37 Z1873 37),Z2651,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1087,Z2158,Z2839⟩,⟨⟨(R u1 Z389 1),(R Z3987 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 (R u91 Z1376 91) 92),Z2336,Z3199⟩,⟨⟨Z673,Z4094,Z673,Z673⟩,(R u101 (R u65 Z1692 65) 101),Z2483,Z3430⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4161,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1905,Z2667,Z3719⟩⟩,⟨⟨⟨Z164,Z3932,Z164,Z164⟩,Z1128,Z2219,Z2888⟩,⟨⟨(R Z465 u26 26),Z4005,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1502,Z2367,Z3253⟩,⟨⟨Z701,Z4112,Z701,Z701⟩,Z1757,Z2571,Z3501⟩,⟨(R u90 Z899 90),Z1958,(R u101 Z2736 101),Z3776⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3951 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1174 71),Z2237,(R u121 Z2942 121)⟩,⟨⟨(R Z541 u76 76),Z4056,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1536,Z2392,Z3318⟩,⟨⟨(R u71 Z740 71),Z4129,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1842,(R (R Z2618 u49 49) u59 59),Z3602⟩,⟨Z982,Z2030,Z2776,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1056,Z2112,Z2808⟩,⟨⟨(R u7 Z342 7),Z3973,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1230 u84 84) u96 96),(R u101 Z2310 101),(R u121 Z3143 121)⟩,⟨⟨Z641,(R (R Z4076 u96 96) u124 124),Z641,Z641⟩,(R u91 Z1598 91),(R Z2458 u64 64),Z3385⟩,⟨⟨Z777,Z4149,Z777,Z777⟩,(R u37 Z1885 37),Z2655,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1098,(R Z2167 u122 122),Z2850⟩,⟨⟨(R u65 Z415 65),(R Z3991 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1447,Z2343,(R Z3206 u122 122)⟩,⟨⟨Z678,Z4099,Z678,Z678⟩,Z1712,(R u121 Z2516 121),Z3436⟩,⟨⟨(R u65 Z849 65),(R Z4165 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 Z1909 37),Z2685,Z3743⟩⟩,⟨⟨⟨Z259,Z3936,Z259,Z259⟩,(R u7 Z1146 7),Z2223,Z2903⟩,⟨⟨Z484,Z4009,Z484,Z484⟩,Z1509,Z2371,Z3260⟩,⟨⟨Z705,Z4116,Z705,Z705⟩,Z1765,Z2579,Z3512⟩,⟨(R u90 Z910 90),(R u37 (R u7 Z1974 7) 37),Z2748,Z3783⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3955 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1187,Z2241,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R Z570 u28 28),Z4060,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1546,Z2406,Z3323⟩,⟨⟨(R u71 Z749 71),Z4133,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1846,Z2632,Z3615⟩,⟨(R Z992 u28 28),Z2035,Z2784,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462740 ok2462740)
