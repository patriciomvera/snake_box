import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2368967 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 846777897163456660) (lf 893009) (lf 2064614)) (node (lf 11879587985) (lf 140200551866527) (lf 3522841) (lf 11879587985)) (node (lf 103914386186381) (lf 778319) (lf 1884167) (lf 103914386186381)) (node (lf 97318121824421) (lf 139103053717709) (lf 13423263798) (lf 97318121824421))) (node (node (lf 11074117765) (lf 101717107875993) (lf 16577781975) (lf 11074117765)) (node (lf 117110136283283) (lf 581699) (lf 3547567) (lf 117110136283283)) (node (lf 14966579351) (lf 119311307530437) (lf 13423050780) (lf 14966579351)) (node (lf 129204227498147) (lf 1585320401457250336) (lf 14228652096) (lf 129204227498147))) (node (node (lf 110512261243017) (lf 35738222026781) (lf 141304224653501) (lf 110512261243017)) (node (lf 118209782161559) (lf 127008023060679) (lf 3457387) (lf 118209782161559)) (node (lf 11476967587) (lf 9076798001593970114710) (lf 1867944) (lf 11476967587)) (node (lf 3154468903) (lf 129757741613220) (lf 1638479) (lf 3154468903))) (node (node (lf 1433745) (lf 139100905971869) (lf 9445881518900173848766) (lf 1433745)) (node (lf 32437539397651) (lf 1925315) (lf 11543830572) (lf 32437539397651)) (node (lf 125905424130181) (lf 16846151899) (lf 139649520484396) (lf 125905424130181)) (node (lf 12148170899) (lf 139104127639781) (lf 2064463) (lf 12148170899)))) (node (node (node (lf 1597573) (lf 170427993604118) (lf 2023635) (lf 1597573)) (node (lf 12013707411) (lf 9371810785588751548590) (lf 3375405) (lf 12013707411)) (node (lf 8117288054694580748428) (lf 1958095) (lf 12080840728) (lf 8117288054694580748428)) (node (lf 6789194545579406164104) (lf 8265136760400524181660) (lf 105565599039546) (lf 6789194545579406164104))) (node (node (lf 13221798021) (lf 864792845495894168) (lf 16980599019) (lf 13221798021)) (node (lf 117110136316053) (lf 1859779) (lf 3195211) (lf 117110136316053)) (node (lf 53330676293661) (lf 990910679573217428) (lf 11544100908) (lf 53330676293661)) (node (lf 837765199746654370) (lf 15772459235) (lf 1638595) (lf 837765199746654370))) (node (node (lf 95118293082253) (lf 139101174472891) (lf 1153060609606910140) (lf 95118293082253)) (node (lf 7895918115861830975622) (lf 119311039013061) (lf 3449251) (lf 7895918115861830975622)) (node (lf 15235113123) (lf 119311441666201) (lf 12081004588) (lf 15235113123)) (node (lf 12819226795) (lf 1108012517094375590) (lf 15034024032) (lf 12819226795))) (node (node (lf 927837191354318982) (lf 35738356244511) (lf 141304224555201) (lf 927837191354318982)) (node (lf 120407194837147) (lf 6241787981) (lf 12483354682) (lf 120407194837147)) (node (lf 6641602578041397330052) (lf 1810525) (lf 1597620) (lf 6641602578041397330052)) (node (lf 12550824099) (lf 139104127590573) (lf 1867988) (lf 12550824099)))) (node (node (node (lf 1597587) (lf 7010591510958326464662) (lf 2056371) (lf 1597587)) (node (lf 14161207443) (lf 1581121) (lf 3522871) (lf 14161207443)) (node (lf 8117414157133615890572) (lf 1008921229322190992) (lf 14228324376) (lf 8117414157133615890572)) (node (lf 828759099802173576) (lf 140202833862875) (lf 14228602938) (lf 828759099802173576))) (node (node (lf 1122439) (lf 105016045559979) (lf 17114816731) (lf 1122439)) (node (lf 117110136283269) (lf 117111478853765) (lf 3490135) (lf 117110136283269)) (node (lf 88521357631641) (lf 1761367) (lf 12886278208) (lf 88521357631641)) (node (lf 90673421238059478307651596) (lf 15772442787) (lf 14362894422) (lf 90673421238059478307651596))) (node (node (lf 918828891648401540) (lf 103916399599773) (lf 210015244632158) (lf 918828891648401540)) (node (lf 1261025489527685128) (lf 972888033719779464) (lf 3383707) (lf 1261025489527685128)) (node (lf 125905424130211) (lf 1008925627905638600) (lf 13087637548) (lf 125905424130211)) (node (lf 16040583343) (lf 15906726115) (lf 17047289982) (lf 16040583343))) (node (node (lf 5436088337) (lf 69823216672815) (lf 3449251) (lf 5436088337)) (node (lf 120409073901723) (lf 15906513101) (lf 1105999) (lf 120409073901723)) (node (lf 100616656707747) (lf 139103322218715) (lf 1736884) (lf 100616656707747)) (node (lf 101716973740181) (lf 1135037413930401964) (lf 15302574166) (lf 101716973740181)))) (node (node (node (lf 1409359877) (lf 9076653869361651826838) (lf 1126035161941164210) (lf 1409359877)) (node (lf 99516071190675) (lf 1441187619047604256) (lf 3375425) (lf 99516071190675)) (node (lf 10671579287) (lf 14698602707) (lf 11275567132) (lf 10671579287)) (node (lf 32438613270563) (lf 9371954918371161129118) (lf 13087801408) (lf 32438613270563))) (node (node (lf 92919001325701) (lf 9224227824150619963546) (lf 141304224768237) (lf 92919001325701)) (node (lf 47832447049751) (lf 7822338331541218279556) (lf 3375457) (lf 47832447049751)) (node (lf 8265006124671624741008) (lf 8191327264458147414166) (lf 1695912) (lf 8265006124671624741008)) (node (lf 8707709976289488486540) (lf 129757741859012) (lf 1884227) (lf 8707709976289488486540))) (node (node (lf 647215) (lf 139101174472885) (lf 9445881521099734106334) (lf 647215)) (node (lf 7969822186296669536392) (lf 12175328519692063703106) (lf 3506559) (lf 7969822186296669536392)) (node (lf 99517413531813) (lf 1558297154291458074) (lf 117659287601196) (lf 99517413531813)) (node (lf 864788446912544912) (lf 16040943787) (lf 1867855) (lf 864788446912544912))) (node (node (lf 11879456909) (lf 105015911309487) (lf 3244303) (lf 11879456909)) (node (lf 1286173) (lf 15906611405) (lf 14362402902) (lf 1286173)) (node (lf 127005875314855) (lf 139103322218709) (lf 1884340) (lf 127005875314855)) (node (lf 846777897163571364) (lf 140203773452463) (lf 16913268832) (lf 846777897163571364))))) (node (node (node (node (lf 1106053) (lf 1499191) (lf 1657385143260282928) (lf 17047535742)) (node (lf 7674638256168252833928) (lf 140200551833775) (lf 3326241) (lf 7674638256168252833928)) (node (lf 121508719763613) (lf 1712335) (lf 1884295) (lf 121508719763613)) (node (lf 101716168335525) (lf 121510330736797) (lf 14228570166) (lf 101716168335525))) (node (node (lf 13221601413) (lf 106115288703145) (lf 16577781943) (lf 13221601413)) (node (lf 99516339658901) (lf 1614019) (lf 3211591) (lf 99516339658901)) (node (lf 35736342732825) (lf 121510330785989) (lf 14228357148) (lf 35736342732825)) (node (lf 129205167038635) (lf 1585320401323032608) (lf 15302393920) (lf 129205167038635))) (node (node (lf 6198790635083801870468) (lf 33539064438813) (lf 141304224522429) (lf 6198790635083801870468)) (node (lf 100615985488019) (lf 7896134315035445444742) (lf 3375473) (lf 100615985488019)) (node (lf 12013838499) (lf 123709622509781) (lf 1884328) (lf 12013838499)) (node (lf 11879702695) (lf 1108016365720846534) (lf 1695944) (lf 11879702695))) (node (node (lf 1302663) (lf 139100905906333) (lf 9408965512754617893054) (lf 1302663)) (node (lf 50031738724379) (lf 1925339) (lf 1474567) (lf 50031738724379)) (node (lf 99517413499013) (lf 14967070875) (lf 12215287862) (lf 99517413499013)) (node (lf 12550856883) (lf 130307900350637) (lf 17047347326) (lf 12550856883)))) (node (node (node (lf 1204359) (lf 1396149973036613654) (lf 2023603) (lf 1204359)) (node (lf 14161191059) (lf 9371810785588751548574) (lf 3359031) (lf 14161191059)) (node (lf 8117414157133615939732) (lf 6510223437) (lf 13087473688) (lf 8117414157133615939732)) (node (lf 828759099802173604) (lf 1826911) (lf 13087752250) (lf 828759099802173604))) (node (node (lf 188423) (lf 1531963) (lf 16980599003) (lf 188423)) (node (lf 99516339626117) (lf 117111747322053) (lf 3244363) (lf 99516339626117)) (node (lf 53328528744465) (lf 972894631594852500) (lf 1474728) (lf 53328528744465)) (node (lf 1053937981860438178) (lf 15369789603) (lf 1597519) (lf 1053937981860438178))) (node (node (lf 95118293049477) (lf 103916399665325) (lf 1153060609606779068) (lf 95118293049477)) (node (lf 7896026205551422750854) (lf 119310502109321) (lf 3219847) (lf 7896026205551422750854)) (node (lf 8338730055520019054755) (lf 123709622493385) (lf 100067101294636) (lf 8338730055520019054755)) (node (lf 16040452267) (lf 1108016365720617126) (lf 1867976) (lf 16040452267))) (node (node (lf 2214731785) (lf 69823350956091) (lf 141304291655872) (lf 2214731785)) (node (lf 102814874558611) (lf 7315628109) (lf 12886007872) (lf 102814874558611)) (node (lf 8412490009117514285188) (lf 53332555816989) (lf 1638580) (lf 8412490009117514285188)) (node (lf 12550824083) (lf 130307497500845) (lf 1884372) (lf 12550824083)))) (node (node (node (lf 1597603) (lf 9076653869361651925158) (lf 1859795) (lf 1597603)) (node (lf 14161240211) (lf 11806208975238779502624) (lf 3359035) (lf 14161240211)) (node (lf 2214846491) (lf 14430150867) (lf 15302066200) (lf 2214846491)) (node (lf 828759099802157192) (lf 140202699612375) (lf 15302344762) (lf 828759099802157192))) (node (node (lf 1237127) (lf 7010609527555859234970) (lf 17114816699) (lf 1237127)) (node (lf 7822122132367603810436) (lf 125907571875973) (lf 3539287) (lf 7822122132367603810436)) (node (lf 123705863954589) (lf 188022797295686) (lf 1597608) (lf 123705863954589)) (node (lf 130303739076749) (lf 8634112179769926238370) (lf 15033983072) (lf 130303739076749))) (node (node (lf 918828892453707908) (lf 139100906021037) (lf 210015244632126) (lf 918828892453707908)) (node (lf 119309428072601) (lf 647245) (lf 3408255) (lf 119309428072601)) (node (lf 99517413499043) (lf 1008925627905638552) (lf 13423181868) (lf 99517413499043)) (node (lf 4362477613) (lf 15906726059) (lf 1736783) (lf 4362477613))) (node (node (lf 5436219409) (lf 69823216672799) (lf 3547567) (lf 5436219409)) (node (lf 120409073868947) (lf 14832738501) (lf 1695879) (lf 120409073868947)) (node (lf 127004935774371) (lf 139103053766869) (lf 14362771542) (lf 127004935774371)) (node (lf 103916265447589) (lf 1957999) (lf 15436791894) (lf 103916265447589)))) (node (node (node (lf 10000343173) (lf 106115288719541) (lf 17114783975) (lf 10000343173)) (node (lf 117108257235091) (lf 1441187618913386528) (lf 3440961) (lf 117108257235091)) (node (lf 12819095707) (lf 14430134419) (lf 94568469331996) (lf 12819095707)) (node (lf 58827831877675) (lf 1843297) (lf 13423345728) (lf 58827831877675))) (node (node (lf 110511187370117) (lf 9224218816401005428890) (lf 139105067180253) (lf 110511187370117)) (node (lf 100615582834835) (lf 8412634141899923931268) (lf 3490145) (lf 100615582834835)) (node (lf 1335331) (lf 9076798002144061571222) (lf 1736872) (lf 1335331)) (node (lf 8707709974640019669132) (lf 129757741858980) (lf 1884355) (lf 8707709974640019669132))) (node (node (lf 9961593105864873607174) (lf 139101174472861) (lf 9445881521099734106302) (lf 9961593105864873607174)) (node (lf 7969822190145161576584) (lf 1794253) (lf 3539327) (lf 7969822190145161576584)) (node (lf 125905692598437) (lf 14832853203) (lf 15302230060) (lf 125905692598437)) (node (lf 12282405043) (lf 15772442795) (lf 1867983) (lf 12282405043))) (node (node (lf 10805715081) (lf 105015911309471) (lf 3293455) (lf 10805715081)) (node (lf 18143888236557) (lf 15906480269) (lf 15033491552) (lf 18143888236557)) (node (lf 6715398561535624495238) (lf 123709890928797) (lf 2064564) (lf 6715398561535624495238)) (node (lf 846777897163571348) (lf 1076488969238724782) (lf 1884388) (lf 846777897163571348))))) (node (node (node (node (lf 1204357) (lf 170428463505446) (lf 2056439) (lf 17047715966)) (node (lf 10134659219) (lf 140200551833759) (lf 3227943) (lf 10134659219)) (node (lf 121506572181645) (lf 1695943) (lf 2064519) (lf 121506572181645)) (node (lf 92919941079177) (lf 139103053717661) (lf 15302311990) (lf 92919941079177))) (node (node (lf 11074183301) (lf 106115288703129) (lf 16577650871) (lf 11074183301)) (node (lf 99516071190661) (lf 1630403) (lf 3227975) (lf 99516071190661)) (node (lf 53328528777241) (lf 121510330785941) (lf 15302098972) (lf 53328528777241)) (node (lf 102816082649251) (lf 141302345441441) (lf 15436611648) (lf 102816082649251))) (node (node (lf 7379382255801213173892) (lf 35738221912093) (lf 139104127525053) (lf 7379382255801213173892)) (node (lf 118209782145171) (lf 8486430125394151096454) (lf 3482023) (lf 118209782145171)) (node (lf 15235063971) (lf 119311441764553) (lf 2064552) (lf 15235063971)) (node (lf 12819243183) (lf 1108016365720846502) (lf 1736904) (lf 12819243183))) (node (node (lf 1433735) (lf 1564735) (lf 141304359002337) (lf 1433735)) (node (lf 87421711769747) (lf 1053962173398220994) (lf 1474695) (lf 87421711769747)) (node (lf 125906229502117) (lf 14698569883) (lf 12483723322) (lf 125906229502117)) (node (lf 12282388643) (lf 139104127639725) (lf 14363033686) (lf 12282388643)))) (node (node (node (lf 1335431) (lf 105015642841255) (lf 2056419) (lf 1335431)) (node (lf 10403111059) (lf 9371810785588751483038) (lf 3424567) (lf 10403111059)) (node (lf 8117414157133615939724) (lf 6510223377) (lf 13423018008) (lf 8117414157133615939724)) (node (lf 792726454291169416) (lf 69825498701911) (lf 13423296570) (lf 792726454291169416))) (node (node (lf 319495) (lf 1414164371881812010) (lf 16980598971) (lf 319495)) (node (lf 117108525670533) (lf 125907840344261) (lf 3359063) (lf 117108525670533)) (node (lf 53330676293657) (lf 990909030104334484) (lf 12215189558) (lf 53330676293657)) (node (lf 1053944579064430763) (lf 15772475619) (lf 1736899) (lf 1053944579064430763))) (node (node (lf 112711552966797) (lf 103916399665309) (lf 1139548160517701820) (lf 112711552966797)) (node (lf 1253401) (lf 972891882211819716) (lf 3416479) (lf 1253401)) (node (lf 95119098552483) (lf 123709622493337) (lf 102266124582956) (lf 95119098552483)) (node (lf 12819226791) (lf 1630363545496281130) (lf 1884360) (lf 12819226791))) (node (node (lf 5435957257) (lf 69823350956087) (lf 141304157438144) (lf 5435957257)) (node (lf 120407060603027) (lf 14027432133) (lf 1597575) (lf 120407060603027)) (node (lf 1368103) (lf 53332555702301) (lf 1474639) (lf 1368103)) (node (lf 6863008549520194945170) (lf 139104127393965) (lf 2064596) (lf 6863008549520194945170)))) (node (node (node (lf 873787397950718084) (lf 9076653869361651925142) (lf 1859763) (lf 873787397950718084)) (node (lf 7748434236364146507923) (lf 1441187619047702576) (lf 3522875) (lf 7748434236364146507923)) (node (lf 10805829783) (lf 14698586323) (lf 15436283928) (lf 10805829783)) (node (lf 1400875) (lf 140202699612319) (lf 15436562490) (lf 1400875))) (node (node (lf 1368199) (lf 9224227824150620029098) (lf 16846250171) (lf 1368199)) (node (lf 1237015) (lf 125908377247941) (lf 3391835) (lf 1237015)) (node (lf 88521223381137) (lf 188022797295638) (lf 1638568) (lf 88521223381137)) (node (lf 6936768500368374268044) (lf 125909316706469) (lf 1867843) (lf 6936768500368374268044))) (node (node (lf 647185) (lf 139100906021021) (lf 210015244501054) (lf 647185)) (node (lf 6789122479188201341064) (lf 745551) (lf 3441023) (lf 6789122479188201341064)) (node (lf 125905692565667) (lf 1008925627905540248) (lf 13892943916) (lf 125905692565667)) (node (lf 97318524526761) (lf 16040943843) (lf 1736911) (lf 97318524526761))) (node (node (lf 9731940489) (lf 106115691405487) (lf 3383707) (lf 9731940489)) (node (lf 981871590655615122) (lf 15906480325) (lf 1736839) (lf 981871590655615122)) (node (lf 100617059377319) (lf 121510733455517) (lf 15033860192) (lf 100617059377319)) (node (lf 101716973625493) (lf 8523735147) (lf 15302656096) (lf 101716973625493)))) (node (node (node (lf 11074084997) (lf 101717107974313) (lf 17114783959) (lf 11074084997)) (node (lf 99516339626131) (lf 141300197695665) (lf 3506497) (lf 99516339626131)) (node (lf 14966579355) (lf 14698569875) (lf 12080873500) (lf 14966579355)) (node (lf 102816082665643) (lf 1585320401457348688) (lf 12885549120) (lf 102816082665643))) (node (node (lf 110512261111941) (lf 1548349) (lf 139105067180221) (lf 110512261111941)) (node (lf 118207768879251) (lf 1630279) (lf 3514795) (lf 118207768879251)) (node (lf 2886000675) (lf 9076770979996205891734) (lf 14362673238) (lf 2886000675)) (node (lf 1433647) (lf 125909249589412) (lf 2064579) (lf 1433647))) (node (node (lf 1187975) (lf 103915996946589) (lf 9445881521099733975230) (lf 1187975)) (node (lf 7969822190145161560200) (lf 1925325) (lf 10201653272) (lf 7969822190145161560200)) (node (lf 99517145063557) (lf 16846135515) (lf 15436447788) (lf 99517145063557)) (node (lf 12550840499) (lf 9224444023324234498218) (lf 1884239) (lf 12550840499))) (node (node (lf 11879456905) (lf 140200551866551) (lf 3375385) (lf 11879456905)) (node (lf 103914654638235) (lf 663631) (lf 1867783) (lf 103914654638235)) (node (lf 8486285992611741450374) (lf 139103322218701) (lf 17047126142) (lf 8486285992611741450374)) (node (lf 828761849185206420) (lf 1144045712696787118) (lf 2064612) (lf 828761849185206420))))) (node (node (node (node (lf 1335429) (lf 170428463505430) (lf 2023651) (lf 1335429)) (node (lf 10403094675) (lf 7084410014100092207262) (lf 3309863) (lf 10403094675)) (node (lf 6936696433977169445004) (lf 1827023) (lf 11275534360) (lf 6936696433977169445004)) (node (lf 101716705222823) (lf 139103053652125) (lf 15436529718) (lf 101716705222823))) (node (node (lf 13221666949) (lf 101716973658265) (lf 17114833147) (lf 13221666949)) (node (lf 117108257235077) (lf 1728707) (lf 3342663) (lf 117108257235077)) (node (lf 53328528777233) (lf 990910679573217476) (lf 15436316700) (lf 53328528777233)) (node (lf 129205167022243) (lf 15504023779) (lf 16913006656) (lf 129205167022243))) (node (node (lf 7379454317793297612932) (lf 106115557187765) (lf 1153060609606910172) (lf 7379454317793297612932)) (node (lf 6715326495144419672198) (lf 119310502125765) (lf 3252619) (lf 6715326495144419672198)) (node (lf 11476983971) (lf 119311441764505) (lf 17047027838) (lf 11476983971)) (node (lf 11745452199) (lf 1071983720075411622) (lf 14362935382) (lf 11745452199))) (node (node (lf 1433759) (lf 35738356244535) (lf 141304359002305) (lf 1433759)) (node (lf 102815008792731) (lf 1679437) (lf 12214919222) (lf 102815008792731)) (node (lf 125906229436549) (lf 9224371956933029675162) (lf 12886376512) (lf 125906229436549)) (node (lf 12282388627) (lf 139104127590605) (lf 15034122336) (lf 12282388627)))) (node (node (node (lf 1335443) (lf 105015642742935) (lf 2056403) (lf 1335443)) (node (lf 12013723795) (lf 9371810785588483047582) (lf 3506487) (lf 12013723795)) (node (lf 8117414155484147122316) (lf 1008921229322191048) (lf 10201194520) (lf 8117414155484147122316)) (node (lf 828755251310133384) (lf 123710025195735) (lf 13893058618) (lf 828755251310133384))) (node (node (lf 581639) (lf 1414164371881811994) (lf 17114816747) (lf 581639)) (node (lf 117110136348821) (lf 125908377215173) (lf 3424599) (lf 117110136348821)) (node (lf 87045020344130017658339344) (lf 990910679573102740) (lf 12483625018) (lf 87045020344130017658339344)) (node (lf 1417261) (lf 15504007331) (lf 14362001475) (lf 1417261))) (node (node (lf 918820095555379332) (lf 139100906021045) (lf 2089087) (lf 918820095555379332)) (node (lf 1261025489527685140) (lf 936859236700815496) (lf 3359103) (lf 1261025489527685140)) (node (lf 99517145063587) (lf 119311307448473) (lf 105564659515436) (lf 99517145063587)) (node (lf 16040452263) (lf 16040960235) (lf 2064584) (lf 16040452263))) (node (node (lf 3288604689) (lf 69823216705591) (lf 3227907) (lf 3288604689)) (node (lf 120409073885339) (lf 14832771277) (lf 1638535) (lf 120409073885339)) (node (lf 1324083581831888902) (lf 123709890978005) (lf 1695924) (lf 1324083581831888902)) (node (lf 101716973740197) (lf 1067481769849749676) (lf 17047388286) (lf 101716973740197)))) (node (node (node (lf 1089541) (lf 9076626847213796245654) (lf 1728691) (lf 1089541)) (node (lf 1220629) (lf 1441187619047702560) (lf 3350935) (lf 1220629)) (node (lf 12819112095) (lf 14295916691) (lf 16912678936) (lf 12819112095)) (node (lf 32438747504683) (lf 8265145767599913156766) (lf 16912957498) (lf 32438747504683))) (node (node (lf 1630343) (lf 9224227824150620029082) (lf 16846119099) (lf 1630343)) (node (lf 47832447000599) (lf 125908377182341) (lf 3318163) (lf 47832447000599)) (node (lf 123705863938193) (lf 9076798002144061571270) (lf 1376335) (lf 123705863938193)) (node (lf 8707709976289488486564) (lf 130307497435301) (lf 1867971) (lf 8707709976289488486564))) (node (node (lf 647199) (lf 106115557138589) (lf 141304358887615) (lf 647199)) (node (lf 7969822190145161576596) (lf 876623) (lf 3473791) (lf 7969822190145161576596)) (node (lf 125906229436579) (lf 1008925627771322520) (lf 14228488236) (lf 125906229436579)) (node (lf 97318390276241) (lf 16846282987) (lf 14362001487) (lf 97318390276241))) (node (node (lf 10805715085) (lf 106115691405471) (lf 3211535) (lf 10805715085)) (node (lf 981886983952621714) (lf 13758931085) (lf 14362001415) (lf 981886983952621714)) (node (lf 127005338443943) (lf 139103053766813) (lf 1867956) (lf 127005338443943)) (node (lf 103915996881045) (lf 140203773485287) (lf 15436873824) (lf 103915996881045)))) (node (node (node (lf 13221568645) (lf 101717107974297) (lf 17114783927) (lf 13221568645)) (node (lf 117108525670547) (lf 141300197695649) (lf 3522881) (lf 117108525670547)) (node (lf 12819095703) (lf 8043744303020015894674) (lf 102265050841116) (lf 12819095703)) (node (lf 102815948431523) (lf 1585320401457348640) (lf 13893107776) (lf 102815948431523))) (node (node (lf 110511187435657) (lf 35738222026797) (lf 141304224653533) (lf 110511187435657)) (node (lf 100615985504407) (lf 1468216364241534982) (lf 3539297) (lf 100615985504407)) (node (lf 11208532131) (lf 9076798002144061472918) (lf 15033761888) (lf 11208532131)) (node (lf 3288719399) (lf 1062975421309026468) (lf 17047249022) (lf 3288719399))) (node (node (lf 1302673) (lf 139100905971885) (lf 9445881521099197104318) (lf 1302673)) (node (lf 1269787) (lf 1794243) (lf 1376391) (lf 1269787)) (node (lf 125906229469349) (lf 14832853147) (lf 16912842796) (lf 125906229469349)) (node (lf 12148170915) (lf 1941613) (lf 1884367) (lf 12148170915))) (node (node (lf 14026940553) (lf 140200551866543) (lf 3424537) (lf 14026940553)) (node (lf 121506572230805) (lf 647239) (lf 1867911) (lf 121506572230805)) (node (lf 8486322024707295297670) (lf 139103322218653) (lf 13087719478) (lf 8486322024707295297670)) (node (lf 846776247694688404) (lf 909393) (lf 17047519358) (lf 846776247694688404))))))
set_option maxRecDepth 524288 in
private def p2368967 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12c2276c42b0c3d0b9627982e4892f13c424b42a5806e0a92161c30505850b1618282c4857f0bfc15082be85cb13b4172401380260b92004c00905c9004600882e4802b16cc00a450b8b7a0052266c50b0029132e2bf8014898f166400a44c58ad20052260c5b1002912f62dd8014896f16dc00a44b58a660052258c5510029125e2d5801485bf0b7c00a42a5854a0052153c2a700290a8e151801485530aa400a4483892e120a02dc4b700b512162638484894b131c25242d989960b621acc4cd06b111ee25e84b0879b131426083cc86b312d41ac405b88f6016a23cc47900b5007e004801e833b078c0ce464d86121992312c2a90c4909ee210827a87f3106c1fc461f862a1a3a01dc34f00751346020861e82df00b40b742bf805e0afa11cc30304710e660ef864c808700c4021404580620112188c30306210c3e181830e819300cc06440cb8066032a063c033018d05f601a817c82f700d40bd417f806a05fa183c30707310c7e153831e85770a8c15d43fd86120ff21d9c2a907650e5e183839685870a9416142c5854a0b12023c031008d072e0e58696891b00cc24644a188420b041e1449589421252249c4d10925071604081c488bf0eac0a543fb886a08d2145c1a102950a26145806705110cfe210843886730fdc22d42ef8672102419f423985de0c42119c239082208ca1aec35d06be08da1ebc41f08be1174184841107ae084c0bc83fa88c30a0c142806888bf1184202845e8a4301040c743f982ee0fe41e2403d807a148234bc3d9035506d60a6819f03691a560cf814a8d27088c100460b8902182c14b424b83ba092c0ff469186260d14194468f86e60d9a346c37b06960cba31cc217042a073431c468b8656105c0ff429384ce0a4c3058480899305c430e4481816e081a23fc4c908fd11ce23984808d13096405481fa8d0f02bc0fd4685823a03da341c17904251a060af822303f119fe0b281fe8cfb031410b467b8482048c14b467581820cf232dc08d0ce9178e15683b88b7f109c2df85e30cb619ec1f385fe8cf7109c2ff84270b7e178c32d867b055a174233dc40d077119e61f383ba8cef05c41094675823203da159c2b30779127e10b8213016a099406782930573127c23f401f8cde05840c783bb077a0bd400f82b88ce7030410b465f874e197a28ec3730a3912b626884ac8a4305840c745198a32149a28ec31506591466290851d0a4a057c28c45218a4a0e9c29044a984b212a2338c259089514862918525077a0abc290466f82c219b615b83bc8cd70c54193466987520ee2333c0a7065500ee01d82b105a119961e783fd03a2072c11a427b8582190420983c884f309bc103419d833a01a4073827b046d06760ce82788cc70abc1dc460f884a0852254c4670c1d0b6625482d88cc3099c117465f858210841e4427984f208d2140c15f03f909fe13f828100d118160cf823a84ef09941368237085a10cc302427584ea09da32ec38d08a9195e11b823b022e195a0eac1d500d1196e214842b05c919661c2825b0895195e0e480688cab0e9c1dc465382a607fa328c1650c9f0fa41dd464d82a61912325c2af0c930e9c1de464782f2063a322c25f03f1190e21384468c830b04210833c8c7f0abc1de463d82e2079410b463b802a0a8c15282d084ef09dc0344219881608620e2c1c50c73045c0344637829e07e231ac1df03f1189620983ab0c4a0caa319c0a10c4518c60f0809903f518be20983bc8c5b05642ad462b855e0b422d6c5ad002918a62b5815f0b95189e27a85d500d1189604d80148c470c5c04a458b8b1613a400a462181520d3c06c461f844e057c0c7448b8c2e12e223ec0cf0916134423e447780b60b6423b84cb095118761098217023e032230dc40b03f9184e20983210779183e213844883e307c42e745a9873e127425dc4bd09750f060f080a103f507c62b585cb03e213bc2d485c50c36183c1e08415088207e21e0c60f078210541d582b703fa028400a44cf8c26133a30dc56b0c33172c0af8534892311cc248461789a2133a23ac42d083107c60f885ca88e3057c1dd41f18ad607c4113853483e315ac0f8861908e208a40af83bb074e1732238c61b0ad510e61d383c483e317142e185a907ce0f841728441087e15ac277831503e210e4050832d076e07fa21cc5a909de15ac21f85c307ce0f84172831503e210e41f485530882186430b81ff015211c423a861b844614d20f8c1f103c2077c19682b7002911d628683150b0213bc2e185a90452057c23a85d1083a0e4c1b3848d06820b141d383bd08320adc0f081df0029123608c808d018d11d62cd81d3062a13bc2e185a9089e11d405a846b06860e3c19d833908420b12238c50d0b02171c05b83150ad614d4111859b03a611d42e884650b920d540968329012e02bc067852108fe0914238849b053511d613682070916123423a84710932135414c829508aa048c11f838b0a42163407783668c3315ac10e85348c2f055c0b380148c2b0e14226460f877a0eec22081f9040207840ef860e895f1324257461389a21262308c09b062e0ca2307c0270029183605781fe8c171264255c4d10915127e264849a88df11cc24f400180020b6423784c7095504ce09b813300d10e8e0a081ab05c30b8400a436d86160db41d14609855e0c9a303c1d30529) (q (ReplayFast.packedGroup 6 0xdfc291448b83a6122a1f5c3810b3d039e18983ea80db01b4073400d80da003227dc06d0db900260368008802301b4008401380da004a0e2c06d038911860368460807b01b401e44f380da195a034c06d00d104ce036813286bf041c088835f01ed011619380270651007e1d38219003e0112247c3a70c3e16ca1f5c3450c110cee2ab86970bd10c261c6848e860b074c11f830284ff098413f430384ce0a52149c029057501b62ef85db0b86175429c8309060a0c0c157806d0c950a3e055804b021d09fe051823284eb055c0b38251862e0a9a0bdc0a50401051e0a3817a8467076c10f81fa83a3099c34e41cd849e07ea0dac16504950676057869a82ab048c14940e7870e0ddc009404d844618da024c151029a0fba006c19d04a2003400384fb033e01240aa81d1036a071413a814d039a06ec073804c836b06d42a041d184a2003400384fb033e01240aa81d104650676006800709f6004c1288049033e13cc07381cd033909d6128800d000e13ec0cf80490339013617c810c8093003400384fb04a20134024833a83ab05cc33e41d181ce15040e6c00d036a075c0ea419d8a8205560aa81bb07c60faa024c19f001a001c27d825103d20134024801304ea09fc1d884f3086a046c0ce828f039a07440d983dc8dbb0fb41f2801287d70fac00946db88920be422546d78216043c03b80508c0b09bc10244fb84a203bc21b84fb0c091b2615b83ca8d53069c27946a781de043234ac1df0d4d13ce21a84f28d1f10dc077823687f70f4c1fd428d8dae084c0a581c9051919f60f483af029a1a5233ac16d0d1d18e6077810e800b002c0024309860a0c241e3433b83d20cea01ec2830c71007e01e801e899300342644005886e00120bac41f02e919a621286748bc70e9c2f1461d884a19f22bfc0af0d5114ce21785328aa30eb42a845558aaa15fa027c2f7009d0b1601b82c48b2f029427ac15d03f90b0e24280ca85730abc19540f3816e165a067c2b9019d001607981eb001e001417184f50d9208ea0e1c179084615a2056c2af0cd1027e056809f0989064e1f08448831f0a0c30e407d806e0b0a022c07d008a063a0bfc00700361afc0138193077a070c1d3817e8993003c26446d9895a0cca36bc217023e084a36ac3170da6105c0fe46d3829e057415342f386560ca417982ba850700cc01a821682eb05d414182128317062c00e819089930794264467783ca19da188c317010a0cb208cc179042d0236046811885e30bc4188463783be18da368c42d03ba093c11b46cf8b42074c2ab469b84ae1a6a366c5a503a61572365c329064e028415146c9839206aa363c3d303551b1612e82008233046406440db81ae006c06d46c383ca0a9203ec18b00fa063a33ec1e70cf908661d3816102a20a941e44211843208420e6c1c9039a052a34fc431083a1a7a31ac1570c691b06121822e8c8f0884323448581ba045406c4479890a11e2036c185059d01ae036806b074103a60748366891704b414d445588aa122c1cf46bf803600940c746bd889a10341dd46b9867a0cdc0908085018d123e247847b066919160ac86448ccf0c4c193458d875a10622c5c3730651159615886668a5f10ac1b9844a89d314bc27485930b2215940af80a10162162c1d5858d077918be12c86808b2f049406744e989d216422c7c6170cb915a61d383c889d315942c9859709d21634297851d02be15a4317832c8ad3163c2228381077e0ea42b4458d855e163235ac417065113a635c858f09d207fc35a81e103be0f841f3858b0ad20adc28e469382be1a4a35dc32d076e113235cc15f0a5d1ade1a7832a8d6b07fc20a81e103be0efc15b82a28d67071c35940eb83d603ac11b46b3828e06aa047c08f01951ac615783bd08260caa228c38d08a11abe0e7817a8d5b07ec10081e103be0594355c1670961027629380ab013909a618e81e108310276293809d0979044e1348113052d1aa6055809d09c1044e089822e87eb0fd422946a783c2132a352c3a707751a8e2ec85b509fa11da350c3e70cc91a7e18c841889d71754275469d848204a414b469b83b6086c0fd4699854e0aa420c42fd85fa0c041d0469787d21132332c5390cc91a3e1f983c48cf7058c10046658012004c00884b48c3f10a41f0844c89d7002427545bd84d619ea2d6c2610895167e2cf85ac8adf0f9c1f0856e8b6309ac32e456f8ade16c22ddc213042e047c04280c88123024420c45b782ce0aca2d9c3c30792073c1fe44a588f2129415f4145828a10622b4c0090ad115fe004857e8b63004c0088009098916b600980110012131a2d5c1df02a607e21ccc2630ae20e64270859983c202740fd457f8022004c2584569802600442c544eb802613aa28fc5690a3608fc28f4569848209142a6455188360fdc1e1453387ee0eb41ee417d83c6084410a8405084608d40cf817c8677067c1fd801285df0bbc19d84210589142e1d4841889f707ac0f482de89f30be417a832c89eb10dc27882368867078c13e8433046913ce0f4823a8797105c19643c7878e101c1e544f181e60b7a275c01109c1139e151832c809f008c027419d84a2067200ac4fb00291376282850a899b137426644cb89ce132a263c4eb098d131627284c489c313d42d644c189f2130225ec503097912de27f84b6896b137c25a44b189c2) (ReplayFast.packedGroup 6 0x1b8c0768623076603141c8863886eb107c0ed8413081e0c5c34c832382ce19b20f3c157054d04e608181108213040c08440fd883e06740ed838506f60dd41c1813901fa104c20783130646052c0f381f30bfa0efe20f83bf079e11b422d85c308b1079e0ed80fd062e0e1405781e681fb0e0c1ba841f03b610bc37280110012004c15284bd038603f2217c3850bf90f5e0ed821d09e904e609c80af0dfe10bc07e413986ea076c3068383083e052c09c850b062e0bca09cc0af02710516376814482731bfc2a041338c96055c0b382a4820702042a040e9829603a409c805d0cee03b415140fd86ea1a9a040c0af033a107c0ed821d0dfe05d42d781fd04c203f4081813102661b540ae814f026a188c04a80c50272020403d8191041e05e40c28360876710c41b3436188da0f5a0c2c39706c20b8c1d94109883e076c08481110cb609740f98215042e0a0c230813f02d606040c280828dc70b6c21882bb076a106231cc1db03fa087c1aa40f7862e0c5407b4213827e050c109439584ce120211bc3750c71045618a814a818f12340638115020d08460ad86e683c70d2c02240e9872a03a2043c1e3046e084404680868cfb057c2fa4677821e01dc0854047808e020a2d4c5a9052d170e14283968b5f076c141821d09bd11ae1cd846a89ef053c0ae84b689e306cc076810e80ff07fc03f81fa87670ecc20c44a58ade15da0a5c2e50022052a184c5d7061110d60558676861316bc27b847683330664116427f886a1b8a0bec579058215ca05fc21f0b8609fc12781cd0da205f42528637014a13c404380bf01e90b36216824f089901fe0ac8228808b0abc0af83bd0d62101c20683ab0ddd010e05b8308803b011419382ab0cf9006e15782d1059a01fc021801d00361ac237bc413075e1a52184c30909011b8e1e9823a8d97098434346c583ba0934306400d801a15fc0da46a78706199234ac0450d95029e157863f014e1ac22d8c42d0b61183e01482a289f713ec22644cd81620284266431f814a059c0fe42e1843a1a0a08cc21d08460462108c21d063e10940fc81fb0c6e170c06280250d31021e216824f03ba08d4368821d042207e40fd86370b86009404382e0863f087430742118c8a087435982108497056412541e589561202049c093063d052e00480130d31036e0a880da81ab108c06a40db83ca052a001c00301b5098e21186e282ff05840bf410584c6041226ec2270d89079e26e857a82ab09040aa409583ce02522cbc2630ded159612a86a684a7094c37d44a5843e18c2017c02f09490ce61a78564851f0974147420b86f2082a17bc41b0671013612c804c838f0bdc2cb4147838e051a327c1db0d290fae1d3864e8747093c1f5417d84fe078c216824f0da2087c11982350c62170c06b80a502820b7c07a8067017e05f41d1462d82be18b2339c4250ce503961f38554818704f40b740958186039404a470381be0d9a362c5250ab6056436246a982be150a179c15f05e51a0e211868281ff03fc35446758956185c33a8604820b04141bb806d09f606840dd40d783ba035a380c21d0a811bf61c386fc819f033c14c46ff83b608740fd464583b6087432246fd87ce1132035c06b01a11bee1f281a3036d1a9e1bb86a68df30ea41dd46f7870e1bd61f6844c8d8b028c3624275855e09d4325468b855e1a2c13ac2750655029e05386248ceb19d4229409983c202640fe46e787521b9a2c5c3150b151bce1b9856e8d370eac31f44e787520f841dd417b844e18dc31884e109ce05ea08dc2350476046c07a4697814a19ea33fc26104c6152202fc05f00a119de0b181fe8ca3055c0b384bc84170dcc34d402d874e1942015c02b005a082a146c1570519165e01182ba839b07740e644b587920f0c09f86ae88eb077423a418987d20622039c06f00e50bce0b3815709690a360b384ca8073097c33f403383b6088401c8697006500e60208039006202a40fe814f02be09441794033815203640fe85970066053c36982a30655052e0b8867707560a34118814a8d2f026405d80d88c8f05e421182190c8d18ae020862a87d7094c2a4436586e60faa18fc365063d035e12781f8807b036406b807b007901ce03983a08cd3105c3618668898f053c0ae84c689cf053c0ae84e0826b0a9c2734131826204d20c4c42d03110a8615085af071a0cca1afc35f0236041a26ec1fd0bfa055c0b384dc8b63094c34b44a585fe1292267c26b0d3a133c2d846f180da042a2c6c4290b191bbe05080b10d311afe1c086be804f009c1de46bf8012004c35f46ed885e10c400940d5844205e406a85690d86085a375c22102f2084219cc42f06711ba603c81088c9f056c32746bf8022133209ac13500d1062e0048011002612da0c4c2530891037621882b4807f00fc09a80dc81ab00e411081790422085c0c586bf038a035206dc03901b603640e2802503111b9e1f083be831710540bc83c903161b0a372c42f0a150b1e19482c706591b8e1d3866f0dc6106234dc3810d351b8e0bc86c30ad11b761d382af0cc614741f083e70db91b8615a83bc8dbf0c6c20c46c383ce1b0a36ec0090022004c260469b80220024009801482d300240b442b5856e0ad433ec2e50caf004400982a28bbf004400980090979176e1d584188bab098c34b45c3806600d410845398bce))) (q (ReplayFast.packedGroup 6 0x3a0eac683001d071e1f5800e838709d400741b58c92003a0cfc647001d067625a800e805b00b400741958b1a003a0c8c439001d0616375800e8303098c00740d581aa003a0bcc6dd001d05de247800e803f007c007417583aa003a0b9c569001d05c610c800e82d7128400741678b66003a0a8c655001d052e2f1800e82931a94007413f8a66003a09ec551001d04ae1fc800e8227192c007411182ee003a080c173001d036e160800e81a70fdc00740cd875e003a063c179001d030e1e3800e813b0f0c007407f875a003a035c3a7001d01961e4800e80c7197c007405d825601aa022c3c5001d00de20d800e806b119c33840318c82003a013c27b001d002e013805d00ca018c313850509fe139401b8031001613bc15782cf05a20d2c11c82f105e61af2013c50509ca096402e806504be076426f84ff09ca00d4018815f0319008e0e1800e8043108c00740178842003e2bc85eb0c02003c02285f6801f005c300824f004e16940ee800f025204b42938515018e1a1a007c0170c02008c166800f07ce17ea007c601002e008c166809d004e003c2ef8021062a0b34127842d03ba07fc35d807f07dd0086300801700460b3404e824f004210b40078587004e16940ee80b1014212f4061823504ca0a5c24c84ab0a8608142fd814f02da117a061c0b1014212f400b819f02920504300801700460b341f7863f0b99008e00b8601085a093c0ee837307020e142ef80230162028408d81a70979027630083e10bf5008e00b81dd0c02093c06181fe8043005c300842d049e009c2d281dd0bd600841b98381070a177c29382450aba068c08d80a1036a17ea010c5eb002e180412781dd004e003c2c38503059a036c293809d00461a1c01082fb05ea13e4088832f062e1b4c06982288043005c300824f0bd6036c29382cd085a0334013809d001e161c01180210bbe187c2fd402185b608dc07780210dad036e3008017004e1694122855d0b6217ea03fc1ff00fe040428e8163069e0aea00bc0170bee17ac30080458bf601141a585cc808b0de428185cd0a86182420b8044802f009c2d2800f0b0e165430082670bba16e428080db04821a7424c85eb0956124c1038205016a05b4116822f0bf6065409e80df01c2038c0a281130ca2097c0a5855d0336117c25e8017056e02c400086e70a3a0b9c2ef4113828a044c09f814b03fe02c422f84bc829710540ef83bd056e12f20a2c1e10c6504fe0fa865103de188a06dc027001e161c29380c3004503363008527070a003c2c380270046098406d83e50b2e07bc06685de804f009c1118542819b02bc30684f10199009e0a285fb0d5217ec31a820103f210540f080270979044e31a83c10ca2044c10040db827e149a007c00f0436180412c81db03f217ac1e080da8187030c2a1414584b21802089c0b10979036e32885fa801f17ac00785f703b6140c2a185cd03c617ea007c6010a861694007844f0bd6076c10e86cb0a4e044c05880a1097a053c31b80d70b2a133c2f9842501b617ea007c00f0c05042e1c582650b51003e2a186010b4a17ac00785270252107c32284270aba0914366810b022703142fd410b843a076c281809701521bbc28a8171093d030e0af85fa80df099c2378491092a0c0c14b8205045a044c0df806f08f2030a066c25d028a07fa04ec0af0bd5008e07c860104c2008c10081f903be0272011c20300461454063c2270a85008e30082610a06033411485eb0c1a1b140578117070a102c208841703c21a542d683cb097a0ac401182c5021e031c088810b074a0d041aa414582c6054c25e413f8b3216ac04e867b097904e630f82b70a3a002208bc1df029e1832085c3630d0902f618d80bd0679042615882ab0cad029e053862b0cde0544152410385ca004c004801105460a9c19341018b160ca4204814a81fb077c32940f7822e0d7a074c421062610640ef869481bb0e9c32586090cde054412840d986e61afa064c129048a0a6a062c1db043a0a0204ac53305ee0504041c231039206a202fc56700be14c2040c42d0895017e05084c6805f0cd419980b9005d00fe16180d8801f02bc0ed805f03fa107c14180fd001e0cb418b80290daa1502014c16703cd003e20f81db00be0a0c05781fd01fa003c0ab83b50c1e0c5c06e400f815e076c02f81fd005207ec12e8261083e0a0c07e819d018a003c0b5860f02ea020436a8095065201a41a2834f05960d2c164803f02f206040c280830202188c1078360807f085c0c8808d0dd1003e155841f03b6017c14180af03fa003c109813f028a0a14230821706260c8401f80c8818b02bc0ed805f03fa00a40fd824d01fa071c15d82db05da042202fc0c5015e03f413081db0c1a04e4213844d043e03a41f2841f07a210641e9843300be0dd4081405f8216044407b802100bd03a6213841f03b603a40a5413983b6107c07e842706ea098422680af05f604e2074c1db083e03f421383750b5a1194130844d0c1a067405782db062a14741f78145005206cc074811086eb098430680af0dfa187c08a86ba818b087407e841f033a076c0578701018a0eac0ab80dd081e0c4c18a83750a6a0abc34683be86eb02bc0ed841f01fa037418a86e081bb0cb437280dd08310316380841f0b5e03f420f81db015e0dd419683290dca0abc15b82a3056a) (q (ReplayFast.packedGroup 6 0x57c273406d844e02fa030c2e7088d00e601385708063035405d819e804f17a401380310bda03e40bb833d0b5900c62e28523004e17a403580390aae14ec0af8051001a052428880310bde17b40bb862f07c2168436782cb048a048c225829b049e12642c8861704d6114c1f9819102d6160c0aa85e4806317a429d815f029201ac1de82f5056600340138039025617b401b815f029201ac0bb83e108320934275824f063a06b406e810108bd009e29d80610bd200e42ab85c5004e17b40af800d03f208f40fe80510a2201ac15981770c5e035c13085a10b2202cc245808b010a126408d80310956160c1ca85e4804f17a401c80610b8a0144288815f001a052403583bd05ea155c10e82230b06168436785ed02ee0f84275806d0a46032424c849b095611fc037844b049e16441338395040a081c2f2816d016a009a037c5830a2211141ad81ff0376025c07985e480db0ddc2d640618bd2018403680db0b8901b603e832100a214ea030c5e90a7601841908051066d01862f4853b02be052403583bd05ea008c01c801702e6027408883cf02ce0fc4275817706320e4c34f847506821174006811f050e0b44193405180d6057c11382b30a42026408084e080970bcc223400181c2038c0004039807214ec2f48159029100e62f683e90bd1003620a81e103be0acc270400781de1a3c21b8007001a086c2b2400d800e08f400685ed0ae2012c083803901fe0432025c5710bda08ec0308291038a04c409b807b00a206ac359806d028216b40fc804b04fa11aa028c0510bd9001e0068557047e16442b881dd0bda10b411e800700ee086a003c23d001a155c11f85910bda10b42b881dd000e014616e82e304fe113403785e8800f08f40068557047e16442f6842d0ae2077411d81c903561acc036800702821bc416681f901460bec028807900ea03dc025c291031a08a201cc565021a0e1c275400d807215c400685e8807308f42b885ed007202ac2bf839902a6041402580f7843a14ea025c1af05220a24213833a80730a4407e803909c20a3c025843506ee0e1c07b810703b613ac14381c507ca07240dc403983c200e42f4424d884e0b9422586db04990b462f6825902f50646010819085970c0c1798216849b0c0c27541b7862a0bf4304411b83b6008420c40f5855e0b6c28e801080cf03d408d80670d8d015600b831300a900d62138034834306841f281b681d3078c074406f8ae213ac12681dd01fe01bc0ff40ff849a03fc2bf406f82be14ea00dc01b00dd000600d8000856f006c23b42ad80360b6202dc01b00b5070e01180c70c3a01f20c8c0c7032105de0e18571056e055c0af8177085610a420683b9050a0044156853482ef109c2158429080a0f9c21e843b0022004c00482a502ed0ade2068679085610a420680110026002412e83bc8387070c214842b056a103435083b8842f0044009800901b9070e214842b056a10341dc83bd02be15ba0b4c01302d102fe0af809880b301ac238401b8036178202bc06b0cc5015606d8216803717042b685d3017e167419f801b0152070c2ec401b817e167419f82d705aa0b4c02c805700aa143c16582e70d46002c15b801a859702fc2ce82cb097212b416b82d505a6016402b805506020bfc19986a3061201ac0a580e705b60b4219fc30105fe0d3c1a282df0a1e175c16586d9097102fe2b6825905ae0b54169805900ae015429b86a30d02057c026806b03c20acc24b4087817e021a05ec3490179007616f801c867b0b9c29c433787360d42193c39b06ad0c861cd8352863f0e6c1c4430f87360c3a183c39b060d0c6e1cd8396802b0e3c00a430386e2005217ec36f00290bde1a1801485e70df400a42f186f6005209bc13700290bbe1bf801485db0d3400a42e786f20052172c46500290b86234801485bf0d2c00a42db87c2198a168c37305a1052e1f3814a85a3004c0088009092d0076207842908560072167c01701b60192165c12d05f90b2604e8167079e05420f3c26f03cd0866157834f043106ee00b80db0d71068e0d183e303750b160ed821d03f9095e11182570d0d0b0e1a781c285830abc358861306590aee0358418856f04cc05081c2802b005429f40bd81b602f2105c21f03b60c7a00ac5750cfa082c2ba8227002a07f405485e6802b15d410582270132105c0ef80150bce0ce42e4420b8bea179c2fc82b70576082c07385c8857715d40af84e70bf10ade2ba815f0bce0adc31f85c8856f17e42ba8407081a104c20a83a9075609d41058283065a0abc1aa42ab868a00c200ec20b00390aa61f080ac814f0d3c05342a784aa1852151c34f001508961128688801f0c4c00b84188017002c0074029801600a2074c00b01d1042600581088263002c09842858016183a053c00b014d078e00581e28507002c34a41c38016070a140c00b0d1509ee00586d4826b002c09a40d58016035213ac00b0ddd098e00586d284bb002c151425180160b7a11cc00b0c7508de00582a68463002c17741c58016071210dc00b09e50866005862480d3002c0344217868a0cda109c00b0996193c20f8698841f093c04041f5816e11f410340dd80160a8c15484b7098a0bcc1de400f81ba003a074c0e9001d04ce099800e812b025400741ef867e003a0f3c675001d078e37b800e8233046400741d985c2) (ReplayFast.packedGroup 6 0x20428882e70a260f841f3821701721432040c51105be1432024c0490a0d0166189831700b601f40b8869a80931424288815f02261432021c0590a0d00ae024857d0af615dc2b8852b0ad601ac02b814b015a010c16d856f0102002c0158562809315ec2b8857700d614ac2b5804300ae0abc089814b05b615bc28e8049062a13140448037084e0aea05dc08903d902e618a86088023004c0048011054902ce0ad8004815b0abc2b9817d002e02b200fc1c3018e007a056c06b0591000612186c103320002055c17705de175202fc59b00ae11141f083e70b3e0c5402f81130b35017e02f83b70659029622080a50b3500a6209831700520eea052c0570b4502060bb802100d6059c3618115057501ee1e780c280e710a40c9405d8ac6006c2b940058aae154c002855f00ba1582002c549000a157a038c2b101620caa01ac363023a0c6a002c0050a9e12a401a8373014901762ad805d0a960abc0a8807100160dcc00d80e70ab1002e16f81b6800b157c2ab800b0a9a10b42ad854907460204226807107ce001403d855300e61a6c258408181020dcc1c0843f0aaa02b42a940818ab6002c2a6842d0102111c2a98373070202b42aa408181020296038855a8103002c2a6842d06e60e8c225400b8456002c28f80810abd002e02e854b0016156c13384990956081c05a8493045e15242ab80df028a01cc08985528017157c02e854b0016074428d80818aae0e1402e82910a9219fc05780810ab61ab4114855302be0b02040c67f0101002e00582e70aad002e2ab85290ab6154c16f800a8103154c1a785570a9202bc040409f865a13e414981fe81331234118409582ee0aea045c1db03b1021617b866680bb01742a9408386260c5c20481db043a098c0fe80a9099209d202ec5490aae0174294405385ce0b7c1418053065d01ce0ab86aa80bb017431682c480bb028405880dd00e607dc34d805c80e7087431b80730dfd0206140855a80e70f0405884b080e30f84072406786e619aa01ec427083e08cc12f81db043e07f4101820b02ae084c05d806b042a00f408d807901060c5c18e806700e204fc172801102960cda038c0670c860254008814b066e0bca033c3e707c2004202ec5fd04be156a01ec21f03b600f2001c05d00e20174060842500060d1c110863d09c20174001834700ce15c2001c05d04420204039805d0182088410680030cd10206063867280e70174060818480e30884063861c80d3076c08c405d8be201742e34067814a0f5a02ec0410061016e18b823680a70c5c1588236808f033408082ce805f0bb41738610803700ac00d826f04da00bc27485fd0b4e077412386810a8900be2bd802b803609c4139826f04da09941c6844f09d210b40158249005e138c2bb857100d6011c05b8335096612b42578473092212e426a805d0412114402d816d07e60ffc24380450ad60e741d0816f0812044c1b4812502761aec04f8518808f00bc038856a805f006c13784e9089e0994136802b049210b41c681dd046a014c1128047054e0b341b4806701b2069c266802f0d26144a017c38d003609bc274842d04ca09b4227802b03ba014c02382a7059a0da40178067816e0cd425684b9073e049428c40538bd218bc29d4047803609bc274844f04ca09b4015824900e602040ee838d044a011c28980b7066a12b425784b909aa11441ff85410742095c0928524808f0774112824907f610b411a86d10c5e0fa41f3807b008e03ac36280af00521aea023c1dd00ce0014078825100a618d40ab81a5053a0a7c0898069061e011a03dc0b10271019e008801300cd01ce12481dd07f61b44216835d087e0be400884eb0026062c32c818900cd00ae21685a10ace11ac01581dd010211241fd836480e315dc035857101321bcc331404382c20aca017c5070a760894298402b849e09642c4401b871a010c2c784b90986197426d84d9092211ec0158205066605b415e808b003601c4039836900f61464042802f013101ee093830d074100be04580c307e601ec0bb844d07be0c34201401b8086197426d8491040a05b41c684d908f60ccc15e808b018600ac227801b005e0da41b58519010a0264055807b8a82144c2f4822701460f0408b80b3040100be00d80430b1e197426d8491040a05b41c684d908f60ccc15e808b0186081c05c802b092a134c25c8489089e11541ce8359005e0afc0de81c1037e129c241840107fa10a41e7807f07b20194205807b047a0214116851909d203ec0d883a280f7037c224823b08d613a414880e3025d006e2c7865d09b61244102816d071a136423d8333057a030c1f983310542135c25c801b073a00bc15f81c10946100418583cd0559006e021858f0cba136c248820502da0e3426c847b06660af404580c3040e02e419882a10986113c1b4807b0036026405585410a2617a411380a90782080431b80b382ba04d2055c61f07fa06f4017401b892200ac00d80998aee15c4284852b054615aa00dc23d092a097c12c824f09d2006c116854f0336065c15b408b8a8a145c2f685fd0af605cc11380a9011501ee19982eb05d201ea045c15f0c35021611e825b04aa0984274801b0acd01ee0b682bd01860fcc01781bf080501c622a8071073901ce1c6807280f3078436f407784ce182a03ac5ef0bfe17440af811280df)))) (q (q (ReplayFast.packedGroup 6 0x14c02a802703fd01562f4804700a600240ae814f00b601540f981830bfa00bc2df80bd089a0cb417a809f01c60b1c03d4055808e014c01381fa808f150402980010a26089c0ef81e1096e05741008027816617f2004c5e900aa00242fe802f011216fc0548027025e144c0ef8111020e048c2a080f1008e16140c5852f06e6003403885930482074403b84990be2124c33080830e0501c6086854080ab17f404480550a26000404081fe80ab17f404480fd044e1502004c5fd005e02242df80530012113405e85e880a702bc2f440098bfa037c072818b005e16fc0448009087e014c28985e9000214740ff80ab01ce029c061405389ba1502004c44908961b6c07281410315000605f85fd017e01c40298055052200e401581df03c203741b481dd0822102c20a82e707020dcc05e800100120914048808707ba03840e4807507160e7c25f846f091502461b48411081610fc1e7808f811e042c04840bf8056077c0f080dd052200e420a832280e30a4401c802b03be078406e8415017e19b401581df03c20374029805503b60a4401c81dd082e10442fe838106e602f4044800901ca11242c9858504820a4401c807703e201c41a285f080ab0a4401c812d01ad014e01582910072077c0f080dd025e0f2c15886c90b9501260f581e9098900fe2e785450bfa17b4089815f0af500be2bb80018002172a00ec2450c0d00062fe8541003a17a40008585003617c41a2803b00a900660ef80ec800308740ed81d504ca01a405a85e90066012400e85b509fa04b410e80f103a60a6406784990936127404b84930c2e11fc25d86ff039a0fd406880b30b2600641b68000803b17a416f82e7003a078c017803d023500be2f482df003a0b9c07485f101de1614136802f0092048c0fa809700a608f412780770b2500be16f822701520104017803e80a70b9c16f805281df0b9c16f80b3015e014e02986b501db053c0ff40d7824604d206ac06b0235034e1a28054813701a42c24035862600d202ac313023201540dd81210b16026a065c38b0121032607c831e8187043c28c40bd870a1462059c2610a3102b612d8518814f03b428c40a3889e11aa04dc44f060d024e22783fc80eb118c03a409188b201d2047c45b00e9021e069807481070e4c03a407d84fa01d203cc46700e900de01b807480df107403a4051883e01d2023c0d5008d007e001801e809f029c0bc404580d616da003c303000d00f62078082807300142d0402d8196023c0484023815a026a001c00300460cc403e40278702049a006c2e500e9001e170842b0ce1001600280750bd2001c2e28571007200342f6806b006e077420c802d0296093c01380930da208ec22b827d008a03bc0378146801b00e42b885c5000e17a40028075052216442f6802d0296045c01385e5007a1264255853b02be01440a4800d0a2211041ca80ff03f100f611f800500ea00e417285710bd2122c06483050a2214642c180a30079009e03585b7006e036c03c813d09c213ac18c811e800f17a40bb85ec800b15c42f681010a7600142c8842d089e093c0ee808702f601242f4815f004e035c166821d0c9a160c00384990956120410285e502da07ba003c5ed000a164412785e9052214ec08080270c3e0b341f3821702f6012404381dd009e045c14c80070255013e06180050b2217b41d181010a7610b414885e9067602cc07b82cb017a0414027811c800f00142c885ed000e1a3c13282948203113c148846b0071021e2f680050b22093c29d842d04ca09b4043858281ff08742c140f7889e03fc08080b301ee11ac165402782be009c165843f0df10016002823f04821464061c291007217b42f4844f026100161488039089e11ac2f680050a7617a413580c309b611bc14a81d301f5030e29d85e9008609ac22983f301f601ac0c881d30b060a5424c84ab03ce181400b816d018601f42688570800b17b429d85e904d604ec26d846f0b7a0a5428c81d3000904ee135845307e603ec035819103a6160c14a84990956079c13c8017027500ee1a7803a828b0eac0ab863e82830ddc28c4099862a10ac08d4015802a02641b3413f814202c4260413b8bca02dc2c14139818e00840c741378a7a006c29640af815e1462053c313068a0ae204dc2af014e026c18b86b680b3008c063806b00420604337805880eb01d42be413585e21462098c46b000901d603a85468257048c28c406185c2018208fc1df0bb500ce1a78032808f047c0c38046820f103c083410d82560434097c0a10162037208cc313055503f607e8631023212da040c0810c5a1502083c315064a041a060c58100ee171a055c0c10509001605580048257092c00241278dea001208fc1a1000904760d1800482331a5c0024117835e1b3a08ac1af02d104462d58004821b05d4002402d805a0012083c4fb0009011e023800481fb03f4002410584220012080c5b1000903fe0c4800481f7071c00240f784a60012078c645000903be0d786b281d706bc0e540e783660012072c3e50009038e0d783ee81c306bc0d440df87da001206cc3e9000903560a680048183054c00240bf82c6001205ec1d7000902e62168234808f0ec4145403b8082036c00b8047017a00ec11c40ad88260ce410c408984be0012040c1650009012602485128087145c28485130086) (q (ReplayFast.packedGroup 5 0x32007c56b00170b9c02b800b05be01f401d81028003010c173808300d6003c0428015000201a401d8047088e01840524015862a0bdc00a401b807e00bc02f853500d601f4069805d006a013c00d806d01420202027c13f009d0176069805c80bf00bc03b8534805f00fc017862901a600b402e402f80ee143401f80770ad601d4035802f007601a41b98077007a020c04580a308960034107823d024a017c0358001001e0304274408b84b2088c02683c104b902260458057011214d2048c08d04b9007e010821d003d001606a80048007000c002408f828a001202cc0590009008e0118004811b047c002408b81b20012044c0fb0009007e00f8004808b01140024087812a001202bc057000901ce0398004805300a4002405f80be0012041c1770009002e0058004810303d400240318062001203fc2a9000901f60a5800480d701ac002407b8292001203bc1130009018e031800480eb06d40024071818a0012037c133000901b6146800480d30ad4002404f809e001202ac17f0009014e349800480a318bc00240478c3e001201ec66f000900ee1f08004806b055c002403387ce0012017c3bb000900b60af8004804f0abc0024019804e006429a4027800a02a41614019800a02a4035866f044e057c03683bd003207f2004c16b00120b3c0e780928033077c12e400d8166112a002c0050aed00261e883cf02d5001600285a3001a17a400285a30bfa0964004400d84461502004c3c1001213dc2a04009878208040fc80b103be12da002c0050012009c122802d005e00cc28980010246150401a85f10076172c01b85fd001a164c03b8585043a00f40348139032a023418884ed021100360048027048a00cc289812303a60a6c24d847f093212ac01a85f10bfa00bc01b803b0a820004016820f001a00642c2807d0115006612785bf090203cc132809700ea02e400c80ea80770e2c01a85f10a82009c01985130246002412281d3053612642568335016a02dc04d4035805a00d434885ca806b00bc03783130066144c000812f0bfa16fc06684188067150401680a9044e09ec194834f0b9500b601682e70bf900b60048027048a04a42a0802d0a2600042fe802f06e60e040c580330b0a00ec01b802f0bfa16fc000804704ca099c2c980b904ee0f641ed8075006a1062023c001052e126425584810be20c4c0ca403b804e00bc2fe85bf02520da400482450886093c2c9808700ee099c2f885a900de032a019c5bf06d200f4028841907620f5409786ff0886023a016c5fd06e60e040c5802f0b7e150411380a90b9600cc020834f006e00ec03f8621090a00b2013c541008e) (ReplayFast.packedGroup 3 0x22005c01700d6036c0ce807a8003000400c856b0002008c005803f0002009c1a7807700fa01fc03381148017022401f400580d60194357809c8003000401f8005007600cc041805900d614ac04c8664800b000404180590a56020c01480048003000401f80370016003429a808300d600f4016807b00ea00ec034831504d20242006c0370ad6002e035807700160114047802d00b6067404381e100dd002e03b8057004e129418a851d010e00940a180490175000601f801b0016003c30c803f0036002c2c0803f0036003c044800b0002010c29a800b05ce01ac03a803d0116020c2e3859b04da079424c801d03e2))) (q (ReplayFast.packedGroup 2 0x4035802b007e020c03c8259001a19c436d8005019209a41ad808d04a2011429a40058a6a01f404180ad00e6112c0a0801100260012004c009000200e2004c03f0056003409b800d0016002429a400b801a002a007c0010a75003612c822300a20134029802d03c2015412e80748017002c29a400980d6) (q (ReplayFast.packedGroup 1 0x31c00f8071043a018c2dd4003800601040184001807e00ac000800500720b8412c800d000e002403986648013020c019804a800b000401c8009006e) (ReplayFast.packedGroup 0 0x2b0002003c00181db0042)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368967 : (runProg 5 (evenMask 217) (s2368967,get4 s2368967 0) p2368967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h56 h58 h60 h64
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u44 := (R u60 (R u58 (R u52 Z3066 52) 58) 60)
  have u28 := (R u60 (R u58 (R u52 Z3067 52) 58) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2368967 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1340 u122 122),(R u56 (R u52 Z2871 52) 56),(R (R Z4160 u51 51) u62 62)⟩,⟨(R u71 Z368 71),Z1595,Z3439,(R u71 Z368 71)⟩,⟨Z686,(R u37 (R u7 Z1973 7) 37),(R Z3929 u51 51),Z686⟩,⟨Z997,Z2372,(R Z4038 u36 36),Z997⟩⟩,⟨⟨(R u65 Z67 65),Z1428,(R u121 Z3039 121),(R u65 Z67 65)⟩,⟨Z476,(R u37 (R u1 Z1672 1) 37),Z3620,Z476⟩,⟨(R u71 Z749 71),Z2145,(R Z3968 u36 36),(R u71 Z749 71)⟩,⟨Z1056,(R (R Z2460 u44 44) u64 64),(R Z4070 u42 42),Z1056⟩⟩,⟨⟨Z187,Z1503,Z3199,Z187⟩,⟨Z529,Z1799,Z3806,Z529⟩,⟨(R u65 Z843 65),Z2222,(R (R Z3993 u20 20) u50 50),(R u65 Z843 65)⟩,⟨(R u7 Z1141 7),(R (R Z2593 u116 116) u122 122),(R Z4103 u36 36),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1545,Z3262,(R u71 Z321 71)⟩,⟨Z605,(R u101 Z1899 101),Z3902,Z605⟩,⟨Z906,(R u101 Z2316 101),Z4016,Z906⟩,⟨(R u121 Z1271 121),Z2784,(R Z4128 u62 62),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u121 Z2937 121),(R u65 Z23 65)⟩,⟨(R u65 Z421 65),Z1601,Z3527,(R u65 Z421 65)⟩,⟨Z700,(R u101 (R u71 Z2000 71) 101),(R Z3942 u26 26),Z700⟩,⟨Z1017,Z2377,Z4050,Z1017⟩⟩,⟨⟨(R u65 Z71 65),(R Z1445 u124 124),(R u121 Z3136 121),(R u65 Z71 65)⟩,⟨Z482,(R u101 (R u65 Z1704 65) 101),Z3663,Z482⟩,⟨Z774,(R Z2166 u122 122),(R Z3980 u20 20),Z774⟩,⟨(R Z1070 u69 69),(R u121 Z2519 121),(R Z4080 u36 36),(R Z1070 u69 69)⟩⟩,⟨⟨Z287,Z1530,(R Z3206 u122 122),Z287⟩,⟨Z541,Z1855,Z3861,Z541⟩,⟨(R u65 Z856 65),Z2258,(R Z3999 u26 26),(R u65 Z856 65)⟩,⟨(R u71 Z1169 71),(R Z2644 u116 116),(R Z4107 u36 36),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1556,Z3306,(R u71 (R Z333 u69 69) 71)⟩,⟨Z629,(R u37 Z1907 37),Z3908,Z629⟩,⟨Z911,Z2329,(R Z4021 u26 26),Z911⟩,⟨(R u121 Z1279 121),Z2797,(R (R Z4134 u42 42) u50 50),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1388,(R u121 Z2941 121),(R u65 Z32 65)⟩,⟨(R u65 Z428 65),Z1606,Z3579,(R u65 Z428 65)⟩,⟨Z704,(R Z2061 u120 120),(R Z3951 u42 42),Z704⟩,⟨(R Z1021 u116 116),Z2411,(R Z4056 u42 42),(R Z1021 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1475,(R u121 Z3143 121),(R u71 (R u65 Z115 65) 71)⟩,⟨Z486,Z1753,Z3722,Z486⟩,⟨Z785,Z2170,(R Z3984 u20 20),Z785⟩,⟨Z1100,(R u121 Z2532 121),Z4088,Z1100⟩⟩,⟨⟨(R Z296 u69 69),Z1534,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z296 u69 69)⟩,⟨(R (R Z571 u28 28) u44 44),(R Z1868 u116 116),Z3881,(R (R Z571 u28 28) u44 44)⟩,⟨Z894,(R Z2270 u124 124),Z4004,Z894⟩,⟨(R u71 Z1175 71),(R u101 Z2732 101),(R Z4113 u36 36),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1571,Z3333,(R u7 Z343 7)⟩,⟨Z641,(R u101 Z1934 101),Z3919,Z641⟩,⟨Z945,Z2358,(R (R Z4025 u26 26) u42 42),Z945⟩,⟨Z1317,(R Z2803 u120 120),(R Z4141 u50 50),Z1317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1392,(R (R u121 Z2945 121) u122 122),(R u1 Z37 1)⟩,⟨Z469,(R (R Z1631 u28 28) u64 64),Z3614,Z469⟩,⟨(R u71 Z742 71),(R u121 Z2102 121),(R Z3960 u20 20),(R u71 Z742 71)⟩,⟨Z1028,Z2432,Z4066,Z1028⟩⟩,⟨⟨Z181,Z1497,Z3186,Z181⟩,⟨Z512,Z1760,Z3758,Z512⟩,⟨Z809,Z2218,(R Z3989 u20 20),Z809⟩,⟨Z1126,(R (R Z2588 u116 116) u122 122),(R Z4093 u51 51),Z1126⟩⟩,⟨⟨(R u7 Z316 7),Z1539,Z3258,(R u7 Z316 7)⟩,⟨Z596,(R u37 (R Z1888 u5 5) 37),Z3885,Z596⟩,⟨Z901,(R (R Z2299 u41 41) u61 61),Z4009,Z901⟩,⟨(R Z1232 u120 120),(R u101 Z2742 101),(R Z4120 u50 50),(R Z1232 u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z1590,Z3385,(R u71 Z363 71)⟩,⟨Z652,(R u101 Z1939 101),Z3924,Z652⟩,⟨Z952,Z2367,(R (R Z4029 u26 26) u51 51),Z952⟩,⟨(R Z1336 u122 122),Z2850,(R Z4151 u62 62),(R Z1336 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1341,(R (R u56 Z2883 56) u64 64),(R Z4161 u51 51)⟩,⟨Z386,Z1597,Z3475,Z386⟩,⟨Z694,(R u101 (R u71 Z1988 71) 101),(R Z3930 u51 51),Z694⟩,⟨Z998,Z2373,(R Z4041 u42 42),Z998⟩⟩,⟨⟨(R u65 Z68 65),Z1431,(R u121 Z3040 121),(R u65 Z68 65)⟩,⟨Z478,(R u101 (R u65 Z1692 65) 101),Z3644,Z478⟩,⟨Z770,Z2148,(R Z3971 u42 42),Z770⟩,⟨Z1058,(R (R Z2461 u44 44) u64 64),(R Z4073 u50 50),Z1058⟩⟩,⟨⟨Z188,Z1508,Z3200,Z188⟩,⟨Z531,Z1813,Z3826,Z531⟩,⟨(R u65 Z845 65),Z2250,(R (R Z3994 u20 20) u51 51),(R u65 Z845 65)⟩,⟨(R u71 Z1161 71),(R Z2641 u116 116),(R Z4104 u36 36),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1546,Z3263,(R u71 Z327 71)⟩,⟨Z609,(R u101 Z1901 101),(R Z3903 u26 26),Z609⟩,⟨Z907,(R u101 Z2317 101),(R Z4017 u26 26),Z907⟩,⟨(R u121 Z1274 121),Z2786,Z4131,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1366 u28 28) u59 59),(R u121 Z2938 121),(R u65 Z25 65)⟩,⟨(R u65 Z422 65),Z1602,Z3572,(R u65 Z422 65)⟩,⟨Z701,(R u56 Z2025 56),Z3947,Z701⟩,⟨(R Z1018 u116 116),Z2382,Z4052,(R Z1018 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1447,(R u121 Z3137 121),(R u7 (R u1 Z99 1) 7)⟩,⟨Z483,Z1749,Z3665,Z483⟩,⟨Z776,(R Z2167 u122 122),(R (R Z3981 u20 20) u26 26),Z776⟩,⟨(R Z1072 u69 69),(R u121 Z2523 121),Z4083,(R Z1072 u69 69)⟩⟩,⟨⟨Z290,Z1531,(R Z3207 u122 122),Z290⟩,⟨Z545,Z1859,Z3868,Z545⟩,⟨Z859,Z2260,Z4000,Z859⟩,⟨(R u71 Z1171 71),(R Z2645 u116 116),(R (R Z4108 u36 36) u50 50),(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1557,(R (R Z3315 u120 120) u124 124),(R u7 Z339 7)⟩,⟨Z631,(R u37 Z1913 37),Z3910,Z631⟩,⟨Z913,Z2333,(R (R Z4022 u26 26) u36 36),Z913⟩,⟨(R u121 Z1280 121),Z2798,(R (R Z4135 u42 42) u51 51),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1389,(R u121 Z2942 121),(R u65 Z33 65)⟩,⟨(R u65 Z431 65),(R Z1627 u28 28),Z3589,(R u65 Z431 65)⟩,⟨(R u7 Z707 7),(R u121 Z2093 121),(R Z3954 u50 50),(R u7 Z707 7)⟩,⟨(R Z1022 u116 116),Z2420,(R Z4059 u50 50),(R Z1022 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1494,(R u121 Z3144 121),(R u71 (R u65 Z125 65) 71)⟩,⟨Z488,Z1754,Z3724,Z488⟩,⟨Z788,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3986 u20 20),Z788⟩,⟨Z1121,Z2537,Z4090,Z1121⟩⟩,⟨⟨(R Z298 u69 69),Z1535,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z298 u69 69)⟩,⟨Z591,(R u37 Z1873 37),Z3882,Z591⟩,⟨Z895,(R Z2272 u124 124),(R Z4005 u36 36),Z895⟩,⟨(R u56 Z1197 56),(R u101 Z2736 101),(R Z4114 u42 42),(R u56 Z1197 56)⟩⟩,⟨⟨(R u7 Z344 7),Z1572,Z3339,(R u7 Z344 7)⟩,⟨Z644,(R u101 Z1936 101),Z3920,Z644⟩,⟨Z947,Z2361,(R Z4026 u26 26),Z947⟩,⟨Z1325,Z2806,(R Z4142 u51 51),Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1421,(R u121 Z3036 121),(R u65 Z63 65)⟩,⟨Z470,(R (R Z1632 u28 28) u64 64),Z3616,Z470⟩,⟨(R u71 Z745 71),(R u121 Z2106 121),Z3961,(R u71 Z745 71)⟩,⟨Z1032,Z2435,(R Z4067 u36 36),Z1032⟩⟩,⟨⟨Z182,Z1498,Z3192,Z182⟩,⟨Z522,Z1761,Z3762,Z522⟩,⟨Z811,Z2219,(R (R Z3990 u20 20) u42 42),Z811⟩,⟨Z1127,(R (R Z2589 u116 116) u122 122),(R Z4094 u51 51),Z1127⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1542,Z3259,(R u7 (R Z317 u5 5) 7)⟩,⟨Z597,(R u101 Z1891 101),Z3886,Z597⟩,⟨Z903,(R u101 Z2307 101),(R Z4011 u50 50),Z903⟩,⟨(R u121 Z1265 121),(R u101 Z2745 101),(R Z4121 u50 50),(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z365 71),Z1591,Z3388,(R u71 Z365 71)⟩,⟨Z654,(R u101 Z1941 101),Z3926,Z654⟩,⟨Z964,Z2368,(R (R Z4032 u26 26) u62 62),Z964⟩,⟨(R Z1337 u122 122),(R Z2855 u120 120),(R (R Z4153 u50 50) u51 51),(R Z1337 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u121 Z2935 121),(R Z4167 u62 62)⟩,⟨(R u65 Z415 65),Z1598,Z3501,(R u65 Z415 65)⟩,⟨Z696,(R u101 (R u71 Z1997 71) 101),(R Z3936 u62 62),Z696⟩,⟨Z999,Z2374,(R Z4044 u50 50),Z999⟩⟩,⟨⟨(R u65 Z69 65),Z1432,(R u121 Z3041 121),(R u65 Z69 65)⟩,⟨Z480,(R u101 (R u65 Z1698 65) 101),Z3645,Z480⟩,⟨Z771,Z2150,(R Z3974 u50 50),Z771⟩,⟨Z1060,Z2480,(R Z4074 u51 51),Z1060⟩⟩,⟨⟨Z189,Z1514,Z3204,Z189⟩,⟨Z535,Z1814,Z3830,Z535⟩,⟨(R u65 Z847 65),Z2251,(R (R Z3997 u20 20) u62 62),(R u65 Z847 65)⟩,⟨(R u71 Z1163 71),(R Z2642 u116 116),(R (R Z4105 u36 36) u42 42),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1553,Z3293,(R u71 Z328 71)⟩,⟨Z626,(R u101 (R Z1904 u69 69) 101),(R Z3904 u26 26),Z626⟩,⟨Z908,(R u101 Z2320 101),(R Z4018 u26 26),Z908⟩,⟨(R u121 Z1276 121),Z2788,(R Z4132 u42 42),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1378,(R u121 Z2939 121),(R u65 Z26 65)⟩,⟨(R u65 Z424 65),Z1603,Z3575,(R u65 Z424 65)⟩,⟨Z702,(R u56 Z2031 56),(R Z3948 u36 36),Z702⟩,⟨(R Z1019 u116 116),Z2388,(R Z4053 u36 36),(R Z1019 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1469 u25 25) u61 61),(R u121 Z3138 121),(R u7 (R u1 Z100 1) 7)⟩,⟨Z484,Z1750,Z3716,Z484⟩,⟨Z777,(R Z2168 u122 122),(R Z3982 u20 20),Z777⟩,⟨(R Z1073 u69 69),(R u121 Z2525 121),(R Z4086 u42 42),(R Z1073 u69 69)⟩⟩,⟨⟨Z293,Z1532,(R Z3209 u122 122),Z293⟩,⟨Z546,(R Z1865 u116 116),Z3875,Z546⟩,⟨Z891,Z2262,Z4001,Z891⟩,⟨(R u71 Z1172 71),(R (R Z2722 u49 49) u61 61),(R (R Z4109 u36 36) u51 51),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1560,(R (R Z3316 u120 120) u124 124),(R u7 Z341 7)⟩,⟨Z632,(R u101 Z1932 101),Z3914,Z632⟩,⟨Z917,Z2344,(R Z4023 u26 26),Z917⟩,⟨Z1282,Z2799,(R (R Z4138 u42 42) u62 62),Z1282⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1390,(R u121 Z2943 121),(R (R u65 Z34 65) u69 69)⟩,⟨Z436,(R (R Z1628 u28 28) u64 64),Z3596,Z436⟩,⟨(R u71 Z736 71),(R u121 Z2096 121),(R Z3955 u51 51),(R u71 Z736 71)⟩,⟨Z1023,Z2424,(R Z4060 u51 51),Z1023⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1495,(R u121 Z3149 121),(R u71 (R u65 Z126 65) 71)⟩,⟨Z493,Z1755,Z3735,Z493⟩,⟨Z795,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3987 u20 20) u36 36),Z795⟩,⟨Z1123,Z2577,(R Z4091 u50 50),Z1123⟩⟩,⟨⟨(R u7 Z306 7),Z1536,(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 Z306 7)⟩,⟨Z593,(R u37 Z1879 37),Z3883,Z593⟩,⟨Z897,(R Z2274 u124 124),Z4007,Z897⟩,⟨Z1209,(R u101 Z2738 101),(R Z4115 u42 42),Z1209⟩⟩,⟨⟨(R u71 Z361 71),Z1581,Z3341,(R u71 Z361 71)⟩,⟨(R Z647 u69 69),(R u101 Z1937 101),(R Z3922 u42 42),(R Z647 u69 69)⟩,⟨Z948,Z2362,(R Z4027 u26 26),Z948⟩,⟨Z1328,(R u56 Z2808 56),(R Z4147 u50 50),Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1422,(R u121 Z3037 121),(R u65 Z64 65)⟩,⟨Z472,Z1650,Z3618,Z472⟩,⟨(R u71 Z746 71),(R u121 Z2109 121),(R Z3962 u26 26),(R u71 Z746 71)⟩,⟨Z1051,(R (R Z2456 u44 44) u64 64),Z4068,Z1051⟩⟩,⟨⟨Z183,Z1500,Z3193,Z183⟩,⟨Z523,Z1765,Z3763,Z523⟩,⟨(R u1 Z823 1),Z2220,(R Z3991 u20 20),(R u1 Z823 1)⟩,⟨Z1129,(R (R Z2591 u116 116) u122 122),(R Z4100 u62 62),Z1129⟩⟩,⟨⟨(R u71 Z319 71),Z1543,Z3260,(R u71 Z319 71)⟩,⟨Z598,(R u101 Z1892 101),Z3896,Z598⟩,⟨Z904,(R u101 Z2310 101),(R Z4012 u51 51),Z904⟩,⟨(R u121 Z1268 121),Z2748,(R Z4122 u51 51),(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z366 71),Z1592,Z3432,(R u71 Z366 71)⟩,⟨Z681,(R u37 (R u7 Z1962 7) 37),(R Z3927 u50 50),Z681⟩,⟨Z966,Z2369,(R Z4033 u26 26),Z966⟩,⟨(R Z1338 u122 122),(R Z2856 u120 120),(R (R Z4156 u50 50) u62 62),(R Z1338 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u121 Z2936 121),(R u65 Z22 65)⟩,⟨(R u65 Z418 65),Z1600,Z3505,(R u65 Z418 65)⟩,⟨Z699,(R u101 (R u71 Z1999 71) 101),(R Z3940 u20 20),Z699⟩,⟨Z1001,Z2375,(R Z4045 u51 51),Z1001⟩⟩,⟨⟨(R u65 Z70 65),Z1434,(R u121 Z3132 121),(R u65 Z70 65)⟩,⟨Z481,(R u101 (R u65 Z1703 65) 101),Z3651,Z481⟩,⟨Z773,(R Z2164 u122 122),(R Z3975 u51 51),Z773⟩,⟨Z1067,(R u121 Z2516 121),(R Z4077 u62 62),Z1067⟩⟩,⟨⟨Z191,Z1527,(R Z3205 u122 122),Z191⟩,⟨Z540,Z1846,Z3854,Z540⟩,⟨(R u65 Z849 65),Z2253,(R Z3998 u20 20),(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),(R Z2643 u116 116),(R Z4106 u36 36),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1554,Z3294,(R u71 Z330 71)⟩,⟨Z628,Z1905,Z3906,Z628⟩,⟨Z910,Z2325,(R Z4019 u26 26),Z910⟩,⟨(R u121 Z1277 121),Z2796,(R Z4133 u42 42),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1384,(R u121 Z2940 121),(R u65 Z31 65)⟩,⟨(R u65 Z427 65),Z1604,Z3578,(R u65 Z427 65)⟩,⟨Z703,(R Z2058 u120 120),Z3949,Z703⟩,⟨(R Z1020 u116 116),Z2409,Z4055,(R Z1020 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1470 u25 25) u61 61),(R u121 Z3142 121),(R u7 (R u1 Z101 1) 7)⟩,⟨Z485,Z1752,Z3719,Z485⟩,⟨Z779,(R Z2169 u122 122),(R Z3983 u20 20),Z779⟩,⟨Z1076,(R u121 Z2529 121),Z4087,Z1076⟩⟩,⟨⟨(R Z295 u69 69),Z1533,Z3211,(R Z295 u69 69)⟩,⟨(R (R Z569 u28 28) u44 44),(R Z1867 u116 116),Z3880,(R (R Z569 u28 28) u44 44)⟩,⟨Z892,Z2264,Z4002,Z892⟩,⟨(R u71 Z1174 71),(R u101 Z2729 101),(R (R Z4112 u36 36) u62 62),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1566,Z3321,(R u7 Z342 7)⟩,⟨Z635,(R u101 Z1933 101),(R Z3916 u36 36),Z635⟩,⟨(R (R Z940 u20 20) u51 51),Z2356,(R Z4024 u26 26),(R (R Z940 u20 20) u51 51)⟩,⟨Z1316,(R Z2802 u120 120),(R Z4139 u42 42),Z1316⟩⟩⟩,⟨⟨⟨Z35,Z1391,(R u121 Z2944 121),Z35⟩,⟨Z440,(R (R Z1629 u28 28) u64 64),Z3613,Z440⟩,⟨(R u71 Z739 71),(R u121 Z2100 121),(R Z3958 u62 62),(R u71 Z739 71)⟩,⟨Z1025,Z2430,(R Z4063 u62 62),Z1025⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1496,(R u121 Z3150 121),(R u71 (R u65 Z127 65) 71)⟩,⟨Z503,Z1758,Z3756,Z503⟩,⟨Z799,Z2217,(R Z3988 u20 20),Z799⟩,⟨Z1124,Z2586,(R Z4092 u50 50),Z1124⟩⟩,⟨⟨(R u7 Z315 7),Z1538,Z3246,(R u7 Z315 7)⟩,⟨Z595,(R u37 Z1880 37),Z3884,Z595⟩,⟨Z899,(R Z2275 u124 124),(R Z4008 u42 42),Z899⟩,⟨Z1220,(R u101 Z2740 101),Z4116,Z1220⟩⟩,⟨⟨(R u71 Z362 71),Z1582,Z3384,(R u71 Z362 71)⟩,⟨(R Z651 u69 69),(R u101 Z1938 101),Z3923,(R Z651 u69 69)⟩,⟨Z950,Z2365,(R (R Z4028 u26 26) u50 50),Z950⟩,⟨Z1331,Z2843,(R Z4148 u51 51),Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1423,(R u121 Z3038 121),(R u65 Z65 65)⟩,⟨Z473,Z1651,Z3619,Z473⟩,⟨(R u71 Z748 71),Z2112,Z3964,(R u71 Z748 71)⟩,⟨Z1054,(R (R Z2458 u44 44) u64 64),Z4069,Z1054⟩⟩,⟨⟨Z185,Z1502,Z3198,Z185⟩,⟨Z525,(R (R Z1788 u36 36) u51 51),Z3764,Z525⟩,⟨(R u65 Z840 65),Z2221,(R Z3992 u20 20),(R u65 Z840 65)⟩,⟨(R u7 Z1135 7),(R Z2592 u122 122),Z4102,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1544,Z3261,(R u71 Z320 71)⟩,⟨Z599,(R u101 Z1898 101),(R Z3900 u20 20),Z599⟩,⟨Z905,(R u101 Z2311 101),(R Z4015 u62 62),Z905⟩,⟨(R u121 Z1270 121),Z2753,(R Z4123 u51 51),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z367 71),Z1594,Z3434,(R u71 Z367 71)⟩,⟨Z685,(R u37 (R u7 Z1971 7) 37),(R Z3928 u50 50),Z685⟩,⟨Z969,Z2371,Z4037,Z969⟩,⟨(R Z1339 u122 122),(R u56 (R u52 Z2865 52) 56),(R Z4157 u50 50),(R Z1339 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2368967 ok2368967)
