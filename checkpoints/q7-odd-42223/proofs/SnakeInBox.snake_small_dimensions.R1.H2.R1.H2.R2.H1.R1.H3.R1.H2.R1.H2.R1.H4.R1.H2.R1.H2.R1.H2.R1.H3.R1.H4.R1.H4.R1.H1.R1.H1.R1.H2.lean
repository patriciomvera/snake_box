import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s1798905 : Store4 := (node (node (node (node (node (lf 286725) (lf 16711622825) (lf 66528037642313) (lf 3473785)) (node (lf 46732801155093) (lf 8560262142083443769540) (lf 16108085478) (lf 46732801155093)) (node (lf 2214846487) (lf 53332287348821) (lf 8658067577) (lf 2214846487)) (node (lf 89464347826477860678582308) (lf 139103053717661) (lf 3440961) (lf 89464347826477860678582308))) (node (node (lf 13221798021) (lf 12684992669) (lf 136905372803273) (lf 116558433779736)) (node (lf 117110136316053) (lf 7315497029) (lf 1007715) (lf 117110136316053)) (node (lf 2617548835) (lf 119311441764553) (lf 3195139) (lf 2617548835)) (node (lf 6936768500368374268044) (lf 106390194929471084095537184) (lf 3293515) (lf 6936768500368374268044))) (node (node (lf 10537246853) (lf 55530236715013) (lf 68726792478821) (lf 1376296)) (node (lf 18143619768329) (lf 16174948553) (lf 1745077) (lf 18143619768329)) (node (lf 55528894341157) (lf 9150593986187843240136) (lf 3244303) (lf 55528894341157)) (node (lf 11879686313) (lf 59930162274341) (lf 3277151) (lf 11879686313))) (node (node (lf 3422724115) (lf 179227241021511) (lf 139104127639725) (lf 138553498501216)) (node (lf 7969822190145161560200) (lf 12544200349672429617172) (lf 16711884985) (lf 7969822190145161560200)) (node (lf 8412526037914533249156) (lf 68725987057741) (lf 3326247) (lf 8412526037914533249156)) (node (lf 1368215) (lf 62129454243941) (lf 3309933) (lf 1368215)))) (node (node (node (lf 1335443) (lf 1116994424494424216) (lf 132506789404901) (lf 3219847)) (node (lf 46732801122309) (lf 8560262142083443769480) (lf 62129722499121) (lf 46732801122309)) (node (lf 2214846493) (lf 66526963769431) (lf 8658034801) (lf 2214846493)) (node (lf 8560118009301034123428) (lf 53332690034775) (lf 3227973) (lf 8560118009301034123428))) (node (node (lf 40134926082057) (lf 139100905906333) (lf 9150666052579048063176) (lf 1245208)) (node (lf 7822230220957683957892) (lf 15906480325) (lf 811059) (lf 7822230220957683957892)) (node (lf 93469629776035) (lf 123709622509721) (lf 3326211) (lf 93469629776035)) (node (lf 3288719399) (lf 9445746397716005191888) (lf 3244369) (lf 3288719399))) (node (node (lf 112711552966797) (lf 11953940561512800755716) (lf 62129722662989) (lf 109963242962996)) (node (lf 84628054252196339615170568) (lf 6107619411) (lf 7986798679) (lf 84628054252196339615170568)) (node (lf 99517145063587) (lf 14832853147) (lf 3162391) (lf 99517145063587)) (node (lf 3557187619) (lf 13134568224772871192612) (lf 3514795) (lf 3557187619))) (node (node (lf 10403094675) (lf 15436677319) (lf 139104396091565) (lf 136354743648356)) (node (lf 14698111123) (lf 990910679573102740) (lf 2072701) (lf 14698111123)) (node (lf 56627600613411) (lf 68725718491165) (lf 3522857) (lf 56627600613411)) (node (lf 3825639449) (lf 66528037642343) (lf 3285391) (lf 3825639449)))) (node (node (node (lf 4630585349) (lf 4094074925) (lf 132506789404873) (lf 3441021)) (node (lf 117108257235091) (lf 181426532859980) (lf 141303419363505) (lf 117108257235091)) (node (lf 53328528777241) (lf 66526963769429) (lf 141304224751841) (lf 53328528777241)) (node (lf 8560118009301034107016) (lf 1576312102422495262) (lf 3375433) (lf 8560118009301034107016))) (node (node (lf 11342520453) (lf 1441222253529727008) (lf 7315742819) (lf 1277980)) (node (lf 1252017190694215698) (lf 62128917192781) (lf 2040037) (lf 1252017190694215698)) (node (lf 29140078338083) (lf 123709622493385) (lf 3514795) (lf 29140078338083)) (node (lf 3288719405) (lf 6913040483) (lf 3473749) (lf 3288719405))) (node (node (lf 1450121) (lf 125908377215173) (lf 68726792429645) (lf 136351522422836)) (node (lf 119307280507017) (lf 51133264076869) (lf 13872528070710259417144) (lf 119307280507017)) (node (lf 99517413531813) (lf 68725987057755) (lf 3408153) (lf 99517413531813)) (node (lf 11363464596172608782356) (lf 108203214782563847118798918) (lf 3457381) (lf 11363464596172608782356))) (node (node (lf 29138736029715) (lf 48933166948361) (lf 139104127393965) (lf 138553901154406)) (node (lf 51131384602653) (lf 103367511405016791359471638) (lf 14020102025499227422780) (lf 51131384602653)) (node (lf 11342766243) (lf 121510733455517) (lf 3391797) (lf 11342766243)) (node (lf 66524279119897) (lf 66527500754985) (lf 3457393) (lf 66524279119897)))) (node (node (node (lf 10000343173) (lf 8389107741) (lf 128108608430249) (lf 3383707)) (node (lf 99516339658901) (lf 15705260236) (lf 1007735) (lf 99516339658901)) (node (lf 123705863938201) (lf 66526426865689) (lf 141304157569248) (lf 123705863938201)) (node (lf 15772000427) (lf 1843297) (lf 3162443) (lf 15772000427))) (node (node (lf 11342651529) (lf 46734412161093) (lf 130857723322538) (lf 126455112319016)) (node (lf 14429659287) (lf 1513271053890756684) (lf 2072789) (lf 14429659287)) (node (lf 29139809902597) (lf 136904298930377) (lf 3227913) (lf 29139809902597)) (node (lf 62125695672361) (lf 6913024035) (lf 3408215) (lf 62125695672361))) (node (node (lf 1712305) (lf 1026937276964839556) (lf 110016824881924623630434348) (lf 1638472)) (node (lf 7969714099905612644488) (lf 12544200349672429731908) (lf 17249018089) (lf 7969714099905612644488)) (node (lf 125906229469349) (lf 68725718605853) (lf 3522845) (lf 125906229469349)) (node (lf 12148056213) (lf 130857454854310) (lf 3457383) (lf 12148056213))) (node (node (lf 46732801122323) (lf 99135754527527676485877768) (lf 1648379043718709294) (lf 1966192)) (node (lf 8117414157133615939732) (lf 122060287959190) (lf 1153060608667254972) (lf 8117414157133615939732)) (node (lf 126455112851618) (lf 139103322218701) (lf 3522869) (lf 126455112851618)) (node (lf 66524279021593) (lf 62129454227497) (lf 3375481) (lf 66524279021593))))) (node (node (node (node (lf 141839281831940) (lf 16711622809) (lf 66528037642281) (lf 3506553)) (node (lf 29139004465157) (lf 7969930299079227113608) (lf 16040935654) (lf 29139004465157)) (node (lf 6375612447) (lf 48934106603593) (lf 70926889525345) (lf 6375612447)) (node (lf 89464347826474012186542088) (lf 139103053652125) (lf 3522881) (lf 89464347826474012186542088))) (node (node (lf 7231862348606289805445) (lf 16980091053) (lf 136905372803241) (lf 123155503644696)) (node (lf 99516339626117) (lf 7315628109) (lf 1007699) (lf 99516339626117)) (node (lf 11208532131) (lf 119311441764505) (lf 3227907) (lf 11208532131)) (node (lf 8707709976289488486540) (lf 106390194929471083827036192) (lf 3342667) (lf 8707709976289488486540))) (node (node (lf 11611119757) (lf 55531042086981) (lf 59930565189677) (lf 125355869110316)) (node (lf 48930482233365) (lf 5839167571) (lf 1135043460841767092) (lf 48930482233365)) (node (lf 55528894275589) (lf 9150593986187708924056) (lf 3260687) (lf 55528894275589)) (node (lf 132503030833321) (lf 13134568226422340206660) (lf 3318163) (lf 132503030833321))) (node (node (lf 1812127763) (lf 179227241136199) (lf 139104396091621) (lf 1835104)) (node (lf 1270064574955216914) (lf 121510599237829) (lf 1153058409375531192) (lf 1270064574955216914)) (node (lf 8412526040113556504708) (lf 68725987057693) (lf 3408169) (lf 8412526040113556504708)) (node (lf 12349390998) (lf 66527500755045) (lf 3162479) (lf 12349390998)))) (node (node (node (lf 10872832132) (lf 1400987) (lf 128108608659657) (lf 3375485)) (node (lf 83418980732527781374738436) (lf 8560262142083443753096) (lf 111225898279995991999184944) (lf 83418980732527781374738436)) (node (lf 2214846489) (lf 66526426882121) (lf 8658034785) (lf 2214846489)) (node (lf 8560081976655523119240) (lf 53332690034719) (lf 3211591) (lf 8560081976655523119240))) (node (node (lf 1188989885655097348) (lf 1135011022027194524) (lf 9150666052579048063144) (lf 94568469331996)) (node (lf 1237015) (lf 15906611405) (lf 679987) (lf 1237015)) (node (lf 1351717) (lf 136903762043081) (lf 3416479) (lf 1351717)) (node (lf 7449485359) (lf 9445746397716005126304) (lf 3375445) (lf 7449485359))) (node (node (lf 18119770142) (lf 11953940565911115702276) (lf 62129722662957) (lf 125356405981236)) (node (lf 84628054252200188107210760) (lf 5839151123) (lf 2039929) (lf 84628054252200188107210760)) (node (lf 125905424130211) (lf 14967070875) (lf 3211543) (lf 125905424130211)) (node (lf 3557187603) (lf 13134568226422339960868) (lf 3375461) (lf 3557187603))) (node (node (lf 10403111059) (lf 15436792007) (lf 132507057627309) (lf 138553766936676)) (node (lf 119857237680274) (lf 1761367) (lf 68726792364093) (lf 119857237680274)) (node (lf 56628003282983) (lf 105181121531399715726917660) (lf 3309867) (lf 56628003282983)) (node (lf 8120639541) (lf 62129454243913) (lf 3309935) (lf 8120639541)))) (node (node (node (lf 2483200005) (lf 4094074909) (lf 132506789404841) (lf 3473789)) (node (lf 99516339626131) (lf 1794253) (lf 8892402629997261095088) (lf 99516339626131)) (node (lf 6509830173) (lf 53332287332377) (lf 141304224686305) (lf 6509830173)) (node (lf 1342097980676988962) (lf 123710025195735) (lf 3408201) (lf 1342097980676988962))) (node (node (lf 13490004101) (lf 1441222253261226016) (lf 109412288176133265261609002) (lf 98967321215016)) (node (lf 1252047977422446610) (lf 62128917192777) (lf 2040021) (lf 1252047977422446610)) (node (lf 55528894275619) (lf 123709622493337) (lf 3547567) (lf 55528894275619)) (node (lf 3288719401) (lf 7181475939) (lf 3490133) (lf 3288719401))) (node (node (lf 1712265) (lf 117111478853765) (lf 68726792429613) (lf 1474612)) (node (lf 88520954912905) (lf 51133264076821) (lf 13872528070710259286072) (lf 88520954912905)) (node (lf 95119098552453) (lf 53332555816989) (lf 3490073) (lf 95119098552453)) (node (lf 11363446580124630417428) (lf 108203214782563847118798886) (lf 3506533) (lf 11363446580124630417428))) (node (node (lf 46730922074131) (lf 57729259970569) (lf 1957999) (lf 1884262)) (node (lf 85837127663781805736280084) (lf 103367511432038939215052822) (lf 14020088513050138345532) (lf 85837127663781805736280084)) (node (lf 127004935774371) (lf 139103053766813) (lf 3424565) (lf 127004935774371)) (node (lf 3825541145) (lf 57731273269289) (lf 3482023) (lf 3825541145)))) (node (node (node (lf 11074084997) (lf 68723570810925) (lf 132506789388457) (lf 92369177608216)) (node (lf 117108525703317) (lf 5436448837) (lf 974947) (lf 117108525703317)) (node (lf 15100813469) (lf 66526963769417) (lf 141303889133792) (lf 15100813469)) (node (lf 128654404575394) (lf 53332690051153) (lf 3195211) (lf 128654404575394))) (node (node (lf 13490135177) (lf 55530505183301) (lf 1941613) (lf 131952670539816)) (node (lf 14429642899) (lf 15101206733) (lf 2072757) (lf 14429642899)) (node (lf 55528894308389) (lf 123709622395033) (lf 3326217) (lf 55528894308389)) (node (lf 7583703085) (lf 1876069) (lf 3473751) (lf 7583703085))) (node (node (lf 936845490254872712) (lf 1630279) (lf 139104396091627) (lf 1736788)) (node (lf 7969822190145161576596) (lf 12544200349672429731860) (lf 17249018073) (lf 7969822190145161576596)) (node (lf 125905424130181) (lf 53332555767885) (lf 3178789) (lf 125905424130181)) (node (lf 846777897163456660) (lf 127558852591782) (lf 3359083) (lf 846777897163456660))) (node (node (lf 29139004497941) (lf 128107668906183) (lf 1648378493627318318) (lf 138555109113976)) (node (lf 8117414157133615939724) (lf 118761685827734) (lf 2105473) (lf 8117414157133615939724)) (node (lf 1384489) (lf 123709890863261) (lf 3350935) (lf 1384489)) (node (lf 12416622761) (lf 66527500738633) (lf 3408249) (lf 12416622761))))) (node (node (node (node (lf 1204357) (lf 101716973658265) (lf 62129453998121) (lf 3539321)) (node (lf 46731190509573) (lf 8560226109437932765320) (lf 1974385) (lf 46731190509573)) (node (lf 6375596055) (lf 66526426882133) (lf 8658067569) (lf 6375596055)) (node (lf 89464347826477860678565896) (lf 9298167940976811344076) (lf 3547567) (lf 89464347826477860678565896))) (node (node (lf 1122313) (lf 16980091037) (lf 132506789159081) (lf 125354526933016)) (node (lf 117108525670533) (lf 14027432133) (lf 1007667) (lf 117108525670533)) (node (lf 11476967587) (lf 123709622509769) (lf 3252619) (lf 11476967587)) (node (lf 8707709974640019669132) (lf 106390194929469984315408416) (lf 3178833) (lf 8707709974640019669132))) (node (node (lf 13758603405) (lf 55531042021381) (lf 68726792478765) (lf 131952938975276)) (node (lf 84626873552489231146975240) (lf 6107603027) (lf 8121147495) (lf 84626873552489231146975240)) (node (lf 88255274378863047984037892) (lf 6376104027) (lf 3293455) (lf 88255274378863047984037892)) (node (lf 16174686381) (lf 13134568226422340206628) (lf 3408225) (lf 16174686381))) (node (node (lf 3422740499) (lf 127008023060679) (lf 132507057823917) (lf 126459138850916)) (node (lf 10537361555) (lf 14832836821) (lf 8389615723) (lf 10537361555)) (node (lf 1368103) (lf 68725718556749) (lf 3424553) (lf 1368103)) (node (lf 1515577) (lf 57731273498697) (lf 3211631) (lf 1515577)))) (node (node (node (lf 1089541) (lf 12617859226) (lf 128108608659625) (lf 3391869)) (node (lf 86321931657363) (lf 745549) (lf 111225898279995991730552880) (lf 86321931657363)) (node (lf 6509830175) (lf 66526426882073) (lf 8657969249) (lf 6509830175)) (node (lf 8560118005452542083208) (lf 53332690001951) (lf 3227975) (lf 8560118005452542083208))) (node (node (lf 1188989886728839172) (lf 1441184869865881632) (lf 1925227) (lf 98966515908636)) (node (lf 17044108140563) (lf 8707854109071898083468) (lf 13651140118577370775602) (lf 17044108140563)) (node (lf 29139809902627) (lf 119311441666201) (lf 3449251) (lf 29139809902627)) (node (lf 7449468967) (lf 9445746397715736690848) (lf 3391829) (lf 7449468967))) (node (node (lf 1319053) (lf 117111747322053) (lf 68727060930637) (lf 126455917625396)) (node (lf 84628054252200188107194376) (lf 1744981) (lf 70926621024345) (lf 84628054252200188107194376)) (node (lf 99517413499043) (lf 1810525) (lf 3227927) (lf 99517413499043)) (node (lf 1482805) (lf 1062977070777794724) (lf 3391845) (lf 1482805))) (node (node (lf 84672462880915) (lf 1646665) (lf 139104127590573) (lf 1867876)) (node (lf 1286173) (lf 103367511432038939215151174) (lf 14020102025499227553884) (lf 1286173)) (node (lf 1324083581899038754) (lf 139103322218715) (lf 3244337) (lf 1324083581899038754)) (node (lf 31339638497305) (lf 62129454243881) (lf 3342703) (lf 31339638497305)))) (node (node (node (lf 4630683653) (lf 8389107765) (lf 136904835915977) (lf 3506557)) (node (lf 117108525670547) (lf 1925325) (lf 9445818464106941382832) (lf 117108525670547)) (node (lf 6509830169) (lf 66526426865737) (lf 141303956250849) (lf 6509830169)) (node (lf 11611234467) (lf 15034212570) (lf 3457353) (lf 11611234467))) (node (node (lf 92919001325701) (lf 11806492700915523780640) (lf 16040960235) (lf 109962437656616)) (node (lf 10268893331) (lf 1513262256791060552) (lf 2039989) (lf 10268893331)) (node (lf 29140078370853) (lf 119311307448473) (lf 3178761) (lf 29140078370853)) (node (lf 7583703087) (lf 6778806307) (lf 3539285) (lf 7583703087))) (node (node (lf 1450145) (lf 125907571875973) (lf 68726792233005) (lf 123158724870216)) (node (lf 101715094446217) (lf 48933972254741) (lf 13872496543862660726840) (lf 101715094446217)) (node (lf 125905692598437) (lf 68725718605909) (lf 3522841) (lf 125905692598437)) (node (lf 11363464594523139899412) (lf 108203214755541699262988326) (lf 3539301) (lf 11363464594523139899412))) (node (node (lf 29139004465171) (lf 99135754527527676485877828) (lf 62129856929895) (lf 136355548954736)) (node (lf 121506572230805) (lf 119311441649815) (lf 14020102025498287898684) (lf 121506572230805)) (node (lf 15503532199) (lf 139103322218709) (lf 3473717) (lf 15503532199)) (node (lf 8120639529) (lf 66528037642341) (lf 3359091) (lf 8120639529)))) (node (node (node (lf 11074183301) (lf 68723570810909) (lf 136904835899561) (lf 98966247473176)) (node (lf 99516071190661) (lf 7315529805) (lf 974931) (lf 99516071190661)) (node (lf 15100813465) (lf 66526963769369) (lf 3162371) (lf 15100813465)) (node (lf 1417261) (lf 53332689952801) (lf 3244363) (lf 1417261))) (node (node (lf 13490266249) (lf 55531042054213) (lf 62129722712165) (lf 136350717116456)) (node (lf 117657945956498) (lf 132506252353737) (lf 1876181) (lf 117657945956498)) (node (lf 55528088969221) (lf 136904298930329) (lf 3162383) (lf 55528088969221)) (node (lf 7583703081) (lf 59930430971973) (lf 3277149) (lf 7583703081))) (node (node (lf 1204243) (lf 56630687899719) (lf 132507057873069) (lf 1753174)) (node (lf 7969822186296669536392) (lf 12544182333624451366932) (lf 17249018041) (lf 7969822186296669536392)) (node (lf 99517413499013) (lf 68725987057749) (lf 3211559) (lf 99517413499013)) (node (lf 1515687) (lf 130857387475110) (lf 3178861) (lf 1515687))) (node (node (lf 29138736029701) (lf 119310502125705) (lf 132507192090855) (lf 2031736)) (node (lf 8117414155484147122316) (lf 122060220711062) (lf 70926889590897) (lf 8117414155484147122316)) (node (lf 22542605918217) (lf 139103322218653) (lf 3375425) (lf 22542605918217)) (node (lf 12416622745) (lf 66527500738601) (lf 3424633) (lf 12416622745))))) (node (node (node (node (lf 1335429) (lf 136901614182553) (lf 66527500509225) (lf 3187075)) (node (lf 46732801187861) (lf 8560262138234951729288) (lf 62129856716849) (lf 46732801187861)) (node (lf 1318945) (lf 48934106603545) (lf 8658067553) (lf 1318945)) (node (lf 6789194545579406164104) (lf 1826911) (lf 3178821) (lf 6789194545579406164104))) (node (node (lf 40134925950981) (lf 103915996946589) (lf 136904835670185) (lf 138548666662936)) (node (lf 7822230218758660702340) (lf 15906513101) (lf 811091) (lf 7822230218758660702340)) (node (lf 11476983971) (lf 136904298930391) (lf 3285391) (lf 11476983971)) (node (lf 8707709976289488437388) (lf 141302345490641) (lf 3211601) (lf 8707709976289488437388))) (node (node (lf 95118293049477) (lf 11953868503918762827780) (lf 68727060930661) (lf 1409068)) (node (lf 84628054252200188107210772) (lf 5704933395) (lf 8121147479) (lf 84628054252200188107210772)) (node (lf 95119098552483) (lf 14967087323) (lf 3178773) (lf 95119098552483)) (node (lf 16174686377) (lf 13134550210374361710628) (lf 3490145) (lf 16174686377))) (node (node (lf 10134659219) (lf 14362935495) (lf 139104396091597) (lf 131956697071716)) (node (lf 14698127515) (lf 14564368533) (lf 8389615707) (lf 14698127515)) (node (lf 25841275035683) (lf 68725718556701) (lf 3457321) (lf 25841275035683)) (node (lf 3825639465) (lf 57731273498665) (lf 3244399) (lf 3825639465)))) (node (node (node (lf 2483101701) (lf 1548349) (lf 136905372803303) (lf 3416479)) (node (lf 99516071190675) (lf 876635) (lf 111225898279994892218925104) (lf 99516071190675)) (node (lf 2214830105) (lf 53332287332425) (lf 141304224751857) (lf 2214830105)) (node (lf 8560118009301034123400) (lf 1576312652513886238) (lf 3342663) (lf 8560118009301034123400))) (node (node (lf 10268778629) (lf 1441222253529727024) (lf 7449976939) (lf 138548935098396)) (node (lf 47830836387863) (lf 1712209) (lf 2072825) (lf 47830836387863)) (node (lf 55528088969251) (lf 136903762043033) (lf 3482023) (lf 55528088969251)) (node (lf 1450033) (lf 9445746396616225063072) (lf 3424597) (lf 1450033))) (node (node (lf 1319049) (lf 125907840344261) (lf 68727060930605) (lf 131953475846196)) (node (lf 119307280507029) (lf 46734814781461) (lf 13872528070710259417176) (lf 119307280507029)) (node (lf 125905692565667) (lf 53332555817045) (lf 3277079) (lf 125905692565667)) (node (lf 11363464596172608782372) (lf 1892455) (lf 3424613) (lf 11363464596172608782372))) (node (node (lf 1220629) (lf 44535120453701) (lf 130307497500845) (lf 131956831289446)) (node (lf 33537319477269) (lf 103367511432038939215151126) (lf 14020102025499227553852) (lf 33537319477269)) (node (lf 1324114368627269666) (lf 123709890977949) (lf 3375413) (lf 1324114368627269666)) (node (lf 66524279119913) (lf 66527500755017) (lf 3441009) (lf 66524279119913)))) (node (node (node (lf 4630814725) (lf 8389107757) (lf 136904835915945) (lf 3539325)) (node (lf 86321931657349) (lf 1925339) (lf 9445818463007429755056) (lf 86321931657349)) (node (lf 10805813401) (lf 48933972287513) (lf 141304157634800) (lf 10805813401)) (node (lf 129204227498147) (lf 14967062742) (lf 3490121) (lf 129204227498147))) (node (node (lf 110511187370117) (lf 1613893) (lf 16040943787) (lf 125355600674856)) (node (lf 118207768879251) (lf 1513271052884082760) (lf 2072805) (lf 118207768879251)) (node (lf 55528357437477) (lf 136903762026649) (lf 3211529) (lf 55528357437477)) (node (lf 3288703017) (lf 7181492323) (lf 3359063) (lf 3288703017))) (node (node (lf 1712289) (lf 1026937276696404100) (lf 110016382146554406048989228) (lf 126457259802696)) (node (lf 6789122479188201341064) (lf 51132995510293) (lf 13872528070709319761976) (lf 6789122479188201341064)) (node (lf 99517145063557) (lf 51133398294557) (lf 3195163) (lf 99517145063557)) (node (lf 11363464596172608667668) (lf 130857454854342) (lf 3359079) (lf 11363464596172608667668))) (node (node (lf 46731190509587) (lf 99135754527523827993837576) (lf 62129856897071) (lf 138554572243056)) (node (lf 6936696433977169445004) (lf 122060287959238) (lf 16980484317) (lf 6936696433977169445004)) (node (lf 15503515811) (lf 123709890928797) (lf 3506485) (lf 15503515811)) (node (lf 8120639513) (lf 62129454227529) (lf 3252619) (lf 8120639513)))) (node (node (node (lf 13221666949) (lf 12685058205) (lf 128108474212521) (lf 109961363914776)) (node (lf 117108257235077) (lf 6241755205) (lf 974899) (lf 117108257235077)) (node (lf 1335331) (lf 66526426767385) (lf 3187075) (lf 1335331)) (node (lf 130304007577765) (lf 106390194929471084095537232) (lf 3260747) (lf 130304007577765))) (node (node (lf 110512261243017) (lf 46734143692805) (lf 68727060930667) (lf 138549740404776)) (node (lf 1253401) (lf 15101206729) (lf 1876149) (lf 1253401)) (node (lf 29140078338053) (lf 136903761928345) (lf 3211535) (lf 29140078338053)) (node (lf 11216124826914795126824) (lf 59930430971941) (lf 3211615) (lf 11216124826914795126824))) (node (node (lf 1543675923) (lf 179226167279687) (lf 130307900350637) (lf 131956428636256)) (node (lf 7969822190145161576584) (lf 12544200348022960848916) (lf 16712016057) (lf 7969822190145161576584)) (node (lf 125905692565637) (lf 53332555767837) (lf 3227943) (lf 125905692565637)) (node (lf 12416508055) (lf 1908841) (lf 3244397) (lf 12416508055))) (node (node (lf 46730922074117) (lf 128107668906181) (lf 16108085482) (lf 2064508)) (node (lf 8117414157133615890572) (lf 1777753) (lf 70926889590881) (lf 8117414157133615890572)) (node (lf 26940786647049) (lf 121510330736797) (lf 3408193) (lf 26940786647049)) (node (lf 12416524441) (lf 57731139051561) (lf 3449251) (lf 12416524441))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe820ddc1bb045d 0x2a1a9c3530712 0x5d40c74125824a 0x55c00546818826) (w 0x82c0d141498292 0x183c2b841578442 0x17ea341c5fb0417 0x1a1e30686858c1e)) (q (w 0x15ca344c4ef09a2 0x17dc2ce468b8a5a 0x1a3600182910a46 0x1a3e1b683790531) (w 0x160a348c60f0b59 0x17cc2e846938a66 0xf1434bc5750d2b 0xc29285228d33))) (q (q (w 0x17f42ff85808a47 0x135434dc2310a4b 0x1a7e188850b0d3b 0x18322ebc6190bad) (w 0x1a8e2bf86a18c1e 0x1a9608a823109e2 0x1842353c5310b65 0xe40c746a98d16)) (q (w 0x6bc24b46ab838e 0x1abe11b82dc8d5b 0x1354358c5330c09 0x5040e746b38af2) (w 0x16a35bc21b0d6b 0x4d40e746b98086 0x1af61b183a08d77 0x14d235fc043034d)))) (q (q (q (w 0x12c016853d0c0e 0x12b62fa84ac8d83 0x15da2fac36709e1 0x183c2a846c38d4e) (w 0x14cc2bc45518ae2 0x1b1627f84d28af3 0x8ca363c5ff0bf9 0x44c1d041f383e6)) (q (w 0x17242e346c986be 0x1b2e05e81e28b8f 0xa4429f86090b35 0x11dc23a86cd8096) (w 0x152630385488d9f 0x13422e7c5ff0b9d 0xc1426943e987d2 0x17ea369c5090da3))) (q (q (w 0x24406e46d58d22 0x82c2bf46d7866a 0x155e30485568db3 0x134236dc26507b5) (w 0x8ca2c1c5830d62 0x142426886b18a4a 0xb0c16e46dd87ea 0x962370c3050dbf)) (q (w 0xa961448287054a 0x1732371c60f0b99 0x14cc2ac46e58d0a 0x1b9e29785748ab3) (w 0x1ba62e885f30b61 0x1bae1d883e3078d 0x78a376c171030d 0x17cc30946ef82e2))))) (q (q (q (q (w 0xb7c25184f08de3 0x1bd629282348de7 0x180237bc26505f5 0x174426886f98a5e) (w 0x1bf60ba818c8df7 0x54437fc1c30321 0x70c23484968e03 0x1c1634184d08e07)) (q (w 0x138a383c14b0319 0x5540c84709867e 0x1b0c16e470b8386 0x63c09181908e1b) (w 0x142432f470f884a 0x1bec375465f8a16 0x1c4e18484d28e23 0x1c5610384270e11))) (q (q (w 0x83238bc50b09a5 0xc442694719832a 0x1c761ef84ce8e37 0xa4238fc6f509a5) (w 0x394036459b8b36 0x1c8e25284f08e43 0x14c430885b30de5 0x14b62b985770a5a)) (q (w 0x1844298c5ff0b5d 0x12ac27882df0b5f 0xd7429681d5094a 0x194409d86688b67) (w 0x1c9620384d68de7 0x1a5e1e38697039d 0x19b2393c4a1094a 0xb72394c4d707f6)))) (q (q (q (w 0x20418b81d10956 0xbbe16182ee8e57 0x5b2396c34b0729 0x11fa0bec17d0242) (w 0x17fc308472f886a 0x9ac20c82668e63 0x1cd630485208e67 0x1bda39bc3b10789)) (q (w 0x166414847398172 0x181c2c3451f8a3e 0xf6a124c2490b32 0xe4c17b459982ea) (w 0x147430385468e77 0x632045c0030116 0x13ba2a3c41d02b6 0xd24075473d8d0e))) (q (q (w 0x86c0e7406980d2 0x16de30c85b68693 0x73a39fc08103ad 0x128427747418d06) (w 0x1a0c0e84743878a 0x99420583da8e8b 0x1d2618f84d68e8f 0x135a3a5c0b903c5)) (q (w 0x6640d2474d8636 0x17242a9474f8446 0x135c06386030aa7 0x12602481a68ea3) (w 0x149e14885270b3d 0x19ca2cfc74509ad 0x125a3a9c4c50e72 0x1d142694755884a)))))) (q (q (q (q (q (w 0x1d5e1f784d48e8b 0xb723acc4c5062a 0x1314339475b8102 0x1d7e11e82e08ebb) (w 0x1d7a3b0c23d0dbd 0x129c16e475f861e 0xd7c3af4763878e 0x4540634765810e)) (q (w 0x940c247678626 0x1dae05c82fa8ed3 0xb623b6c3b10785 0x17343b1476f8586) (w 0x142433c45cd8b5a 0x16762ce82908ee3 0xb723b9c0bb03c5 0x126c24e83c70dd2))) (q (q (w 0x173429585fb09aa 0x173615983a48a57 0x1592288c5110cc5 0x1b5416d45658bfe) (w 0x1dd626382c309aa 0x44c37ac6f509ad 0x14bc2b347778a16 0x1de605c80dc8a5f)) (q (w 0x135237cc6f90acd 0x1544066477b8e82 0x14fe29f804a8efb 0x135a299c5330aa9) (w 0x13ba2aac1d30d06 0x1bc42e8477f888e 0xf52378c3c30ba3 0x5c4365478184ba)))) (q (q (q (w 0x1e1609d866c8f07 0xb6a2b3c6e70acd 0x1e1e0e986e78956 0x1db23c4c5710b5a) (w 0x7a40eb476d847a 0x1e360b281e28f17 0x138a3c7c4a305b5 0xb6a3c8c4210672)) (q (w 0xee4346479386ba 0xfc14343b7876e 0x1e5619f84270773 0x8f416e86e90785) (w 0xf123cbc2c30606 0x20406647998ba2 0x16bc278479b83e2 0x1a6c269479d8f26))) (q (q (w 0x111c39e84d68f3f 0x1a14269473d87ea 0x15440e8460d8c1a 0xfe40c24685819a) (w 0x154406247a18276 0x15462d18290818b 0x1d122d1c36309e1 0x183c2d680870dce)) (q (w 0x14623d1c4d30bf6 0xb6a3d2c4e3095e 0x1e9e0e886c38d86 0xb623d4c23d0b65) (w 0xfc14547ab8daa 0x14e23d6c33f084e 0x2ac17845398bee 0x131c1fa84ce8f5f))))) (q (q (q (q (w 0x16262fb85888f63 0x1ece303851d0005 0x1ed6021811701fd 0x1ede26384ff099d) (w 0x1ee6164838905d9 0x63a3ddc7230e89 0x4a23dec1c7007a 0x51c0b987bf832a)) (q (w 0x51c0ca81a08f83 0x1c8c34386c48f87 0x13c23e2c4ff093e 0x74424c85730e62) (w 0x1f1e30684f08e63 0x1eee26986870f75 0x1cc63dd849f0e61 0x1eee24f849d0f4d))) (q (q (w 0x13f43e4c40309a1 0x1b1424c84f08f97 0x183c2ff85fb0c22 0x1f1435d85710ae6) (w 0x15c627f821b03de 0xbc21c2c2970709 0x128c16c45738586 0x18442d687c589e2)) (q (w 0x17f42fd85ff0c1e 0x17f630684f48b5b 0x37a2ffc5b70bf1 0xfc432b460d8172) (w 0xfbc31c46358c6a 0x37a31ac635080e 0x740544657807e 0xaac21a82988f9b)))) (q (q (q (w 0xb6a3e7c495092e 0x5541e647d18586 0x129c16783c68fa7 0xc143d584d2859f) (w 0x99417b47ab8586 0x1f5e02180f68fab 0x188a35cc2c10d71 0x150a3ecc3110632)) (q (w 0x9406c45438bd2 0x1f6e28f85868bd3 0xb62124c2490521 0x11941e647dd859e) (w 0x74a3f0c2370fbf 0x134c24f849d0d86 0x183e3c4860f0bf6 0x183a3c4c13b0ccd))) (q (q (w 0x1a1c276460f8102 0x1f8e01f80e08d0f 0x19e23f2c5fb0e39 0xc6430747e789fa) (w 0x1b9e37381d08c1f 0x12b235cc03b0d71 0x101c26a44ad8c32 0x1fae2d684ce8fd3)) (q (w 0x51428e86070ab5 0x12a41e2451d8006 0x180434a83ca8fdb 0xff420186668fdf) (w 0x1fce01881868fe3 0x152a290c5210005 0x12a39ac0030e6a 0x9941dc45438a86))))))) (q (q (q (q (q (q (w 0x1fd613283d68773 0x1a23fbc78f09e1 0x14543c8406981ea 0x106e20d870a8f23) (w 0x1d3a385c3e30e6d 0x10343e9474f88c2 0x1ef621287bc8fa7 0x1e6a369c4c70da5)) (q (w 0xc243db479b8632 0x1cf627e873c8f6f 0xa3bac3050ee9 0x150402540038a52) (w 0x14f629e804a8a53 0xa42025c5450095 0x176c21942918b42 0x17cc2ca44338c32))) (q (q (w 0x15162f985d88a83 0x165a2cac5f30be1 0x16142b445978b92 0x161630385e28ad3) (w 0x148229ec6070a79 0x18242cd45218c12 0x16362fb858c8b37 0x157a2a6c5f70a99)) (q (w 0x170c025455f8bee 0xa462e182908097 0x158229dc57b0a75 0x15ec00145618af6) (w 0x15ee19687528007 0x16860d1845d0531 0x156c2ce84510289 0x16720a2c7b30a46)))) (q (q (q (w 0x13bc1ac836909ca 0xc402d455b89ea 0x1d740bb800a80b7 0x7240e585228b87) (w 0xc7418d861e8b93 0x188c18f86548bb3 0xc7c32c45d98bb2 0xc2432e45db8c52)) (q (w 0xc7433145e38cc6 0xe406b45f18c52 0x17de04880b50be7 0xe4303c1c1030d) (w 0x1afa304c14702e2 0x10fc36646198442 0x3540c44655836a 0xe1c17c40d58316))) (q (q (w 0x1d4e13282828d7f 0x7423fcc2b10d99 0x82c35d47fb8102 0xb1c16d47fd8afe) (w 0xa420281848fff 0x200e21d84f89003 0x1d8a402c46909f1 0xf52403c3ff047a)) (q (w 0xd6c2a848098762 0x8f41e3480b869e 0x1e4044868c901b 0x204623f83d6901f) (w 0x2f2409c39505ed 0xf12033c1e300ce 0x1b8c2c940bd826e 0xec41f383c4902b))))) (q (q (q (q (w 0xf442a28574902f 0x16342e4825f03a6 0x206e17a81e29033 0x1a9c0e984ab0eb5) (w 0xf1c2ea85d30af2 0x207e36c81ce903b 0x2086162834f05b5 0x208e21e83b30789)) (q (w 0x8a2afc55f02dd 0x90c2cd4825846e 0x12b2413c8230796 0x12b609783b5059e) (w 0x20a6162834505b5 0x20ae0858105018d 0xb6a416c4b70cd9 0xa7c16e40f181e2))) (q (q (w 0x1ac426b482f85b6 0x199a358c403037a 0x144c331483188da 0x28c00548338cf2) (w 0x44c11848358126 0x4be09783c4906f 0x190a41cc5c90b39 0xbba321c64508c6)) (q (w 0x11a441842ef898e 0x11c623882988c8b 0x166a418c0ab0f19 0x209e41188270892) (w 0x8a41dc16b07a5 0x11d41e8483d808e 0x2106292822e907f 0x4ba357c06f0d5d)))) (q (q (q (w 0x89c318412f876a 0xa442f048438c8e 0x4f43b1429188ae 0x115e3718691048a) (w 0x17862ce83b50a45 0x1d8e0d681ab0301 0x211608081050741 0x8ba423c3b30179)) (q (w 0xa6c15b4849837a 0x4541ae83a505b2 0xaf419283ae8537 0x212e33186590cba) (w 0xb62426c35d0f8d 0x212a427c6110a62 0xc444264851898e 0x11f41278298909b))) (q (q (w 0x9941eb873b0502 0x196432e82bd064a 0x1a92127c4c70eba 0xac436743d786ba) (w 0x1f42158c48f0916 0xc1c36f448f860e 0x1b3e05d86f68d4b 0xb141aa884f09e1)) (q (w 0xaf419c83ae8dbf 0x129c16c47d18a2a 0x213e11e83ff0786 0x1544256813d0005) (w 0x12ac24e82c7059e 0x1b7c16c84510882 0x8f41ff875f109e 0x18442e785310c16)))))) (q (q (q (q (q (w 0x12b6187835d09e2 0x13bc305c6a9039d 0x13ba429c4470276 0x2122309c6950c26) (w 0x215639f820b0afe 0x211a42bc1fd03c5 0x1c140e844438886 0x216615e828a908f)) (q (w 0x74a40ec13b1039 0x207425484a70e1a 0xa0a0f6c1ed0276 0x1a44395470d846e) (w 0x49c0cd472b8416 0x216e0a181d2903b 0x1b32054c1170151 0x2040f6485d853a))) (q (q (w 0x1ba637482d883db 0xb6a0f9c11503e5 0x1014246485f8d22 0xd6c40744058566) (w 0x4ec40b434f869e 0x203e2eb83d086b7 0x164240bc4a707a1 0x218613a83d10bae)) (q (w 0x612431c2c305d9 0xacc1d14865826a 0x21a610b822e90cf 0x22a435c2370785) (w 0x1a1c267486d802a 0x21be24d84a10d0f 0x21c61f5825d04f1 0x1712439c05f0161)))) (q (q (q (w 0x1a4c11845c590be 0xb0c040879290bf 0xb0c1ae879c90eb 0x21de27284ee8f3b) (w 0x19560da86550d9a 0x75a21fc43f10ed 0x4ec0c0487780de 0x8f40f6487987f2)) (q (w 0x21f6220859c90f7 0x13c43fd84a30d85 0x1b9a361c0810e46 0x185c30885790a62) (w 0x1f82361c0810d86 0x105c2cc47e18256 0x111c09d873690ff 0x2206349822e8e6f))) (q (q (w 0x14842e4807103a1 0x1722441c53f0a52 0x1df43c5488580fa 0x221e3b184788efb) (w 0x3160f480c50f15 0x1b32444c4a10785 0x12b2445c38d0712 0xffc09d823d0e4e)) (q (w 0xa8c1a8859c895b 0x13c2446c4f109de 0x205413a488f89ce 0x26c17448158786) (w 0x1cc03f85209123 0xeb41a387ce9127 0xa2402780510fa2 0xd1e19c8515057a))))) (q (q (q (q (w 0x454189835d0741 0x22562df838e875b 0x1116272844509dd 0x225e26283f109a1) (w 0x92a44cc88909dd 0x70c024424b8022 0x226e23e83d88093 0x6fa23ec47d0fe9)) (q (w 0x4cc29141bf8282 0x6fe09d81be8feb 0x22760e784a9078d 0x1c0a44fc07503a1) (w 0x1d0426847038a26 0x126c25483fd0276 0x6ac0d483d28e83 0xf4e0e3818e8357))) (q (q (w 0x1a02450c1ff02ea 0x142c38948a383fe 0x74424f84d2914b 0x15fc2c0820b0d8e) (w 0x1bf60ff86fc914f 0x142c188835f0f45 0xf123d1c21303d6 0x161c12348a98dca)) (q (w 0x1be426a45878f66 0x129427746f98302 0x22ae0a084530692 0x13bc1ac836910f9) (w 0x12940e487230a46 0x75c0e780750106 0xd64447487d843a 0x8f41b387ea911f)))) (q (q (q (w 0xc7439847eb862a 0x13fc10e81f100f6 0xc8c17d48ad86c6 0xecc2f048af8172) (w 0x12a445484d48bc3 0x129c1e148b1893e 0x1a0c1a448b385ba 0x114c0a088b109ae)) (q (w 0x139422084ee8d07 0x1e3e3c784ec916b 0x22de0de81e7045d 0x129427948b9842a) (w 0x13ce10586a1039e 0x194a13ec27d04cd 0x19b432c865b0eca 0x56c0a5800a8ecb))) (q (q (w 0x22ee0f482308297 0x63c45ec1c102c5 0x21c03d8620917f 0x1400488bc9183) (w 0x9f4365818d031e 0x3aa13ec1e305ea 0xa5c21b820d00d6 0x188c08780c480d7)) (q (w 0x18943d4862681d7 0x31217ac6210c3e 0x230407582f50222 0x9431886530426) (w 0x145424887bd031e 0x2ac115806b08fe 0x2ec133406b89f6 0x63c00d803d0016)))))))) (q (q (q (q (q (q (q (w 0x1ac0e087c10312 0x9f427184b3095e 0x12c42cc83d903c6 0x1ae20b8175096a) (w 0x3160c480510319 0xcfc02a87cd01c1 0x2e401c8267031e 0x314095806b016a)) (q (w 0x12cc25a859903c6 0x21ea035c41702ea 0x1fda075c31707fe 0x15dc34586a70c22) (w 0xa0401982588223 0x20441d382950512 0x186a019c26505ee 0x13c20c4c1e703d2))) (q (q (w 0x6406f422b86ba 0x5dc0f1401981b6 0x26c19a82e884fb 0xf6413d83dc85eb) (w 0x1fe4243843284f7 0x10ce01f8190874f 0x10d42414487884e 0x124611381da886b)) (q (w 0xe8230dc1e90ca5 0xf841e245c58b8a 0x1886223861f8762 0x1712311c2a904b1) (w 0x78a2e2c11306be 0x54c0c8462582ea 0x1882313c1c10062 0x1f12309c4470c26)))) (q (q (q (w 0xbf2310c6910d42 0x99a3e2c20d0e5a 0x1f3643f81751036 0x1fde11d82410d19) (w 0x1e023fcc8b51119 0x3f23c0c3e50762 0xbf2408c22101ca 0x1a8427a481b8176)) (q (w 0x1e0e004878290f7 0x187a404c3e51011 0xf6a446c1410896 0x54c3f948bd881a) (w 0x230611e82dc8fe7 0x16dc2eb881705e1 0xa5c0cd820c902f 0x13e2074c0e90012))) (q (q (w 0x19fa0cdc22908c2 0x85436148c3842a 0x12bc33f48c586ba 0xc4c28388c4918f) (w 0xe9e24483a6918b 0x9061208143078d 0x138a244c6a909e9 0x9d2464c4230a2a)) (q (w 0x8321f5c2b307d6 0x1bc06e48cb8332 0x9dc16e80ab004a 0x16dc2cb86a705e2) (w 0x8f41e385cb0ba6 0x97416183b107ca 0x84432348cd8606 0x159e2b381ce919f))))) (q (q (q (q (w 0x163c2a8825f107d 0x49e0938178907f 0xb141638003107d 0x20fe416867e8007) (w 0x39400548d1842a 0x88407f80f9008e 0x190e322864291a7 0x11f2322c46108e1)) (q (w 0xc14177447d8822 0x121e103848685df 0x1db2035c20100d5 0x7043f9476d87ca) (w 0x1b7e27386de8fe7 0x21d21a3c421068d 0x131c45248758626 0x1262358048914b))) (q (q (w 0x1ce21d6c5070759 0x7fc30448d5865a 0x213627f884c8c13 0x1cda358c1f50d61) (w 0xc043ce473787da 0x205e26488168f3b 0xf5a2fbc1ff0bed 0x132446643d78a0e)) (q (w 0x228620988a0919b 0xa6a019c3250065 0x131c3d5429b8a0e 0x1ac628486b08f57) (w 0x195214dc3130535 0x81c46443138a0a 0xc043d34207867a 0x19561af80870586)))) (q (q (q (w 0x125c14581af0ed1 0xd6c1e3843b046e 0xec409d852f0d2a 0x51c3df435b87ce) (w 0x5340ae800a8ed3 0x4e409685228f4f 0x1d360fa874c8f7f 0x1fe246bc50109a1)) (q (w 0x1a843c581cf110a 0x2ca442c2150416 0x51246cc5430a9e 0x1a443c341458276) (w 0x1a44350878e91b7 0x17ae02585ea8f1f 0x13e246ec047034d 0x39c07d48df88b6))) (q (q (w 0x8f418a88b291c3 0xd74188868691c7 0x23961f184ce8d0f 0x1b1c1e2849b0f95) (w 0x1ffa473c4030b9e 0x1fc22b48e980e6 0x23ae45881d288af 0x1c6611080e70e31)) (q (w 0x742041c0830b91 0x23b610586a10e46 0x3f21c2c2950709 0x13ba026c0f9009a) (w 0xcfc13340f98932 0x8540eb48ef865e 0x18ec1f0863891e3 0xfe433748f38c6e)))))) (q (q (q (q (q (w 0xfb433348f587ce 0xfb647988f50cca 0x1682237c46f0531 0x11ba2d0c1a308d6) (w 0x884106445f88be 0x2004319446f832a 0x187630e864f0c92 0x10c38c81c50b41)) (q (w 0x15fa324c1950442 0x13ce10a822f09e6 0x15fc37187370cd9 0x117c0d247379172) (w 0x7043e1445f829e 0x13ce27986528f87 0x1602400c7370ca5 0x19340f388b911ce))) (q (q (w 0x1c2a45cc8010cca 0x19bc0f388d70dca 0x1f9c45c864f0cce 0x190433e867f0eba) (w 0x22e625c866787da 0x19a433a84470cf5 0xa641bf82ac8cf7 0xf1c11b84810872)) (q (w 0x225c1d885fb0dc6 0x18fc33881f50a12 0x68c02c83ed088e 0x117c324867b0876) (w 0x88438c81950086 0x149445b437f8966 0x85427e88970ce3 0x18dc33281e711cf)))) (q (q (q (w 0x19ec1bf864b0cd6 0x10c22f84c10c92 0x12cc1108719032a 0x1404420889686ff) (w 0x193c33781e7042a 0x19ec1bf863b0cee 0x22e421d81a3035e 0x1c640ca845f0966)) (q (w 0x10c11084b90c92 0x1e24327437f8982 0x239c33246378c76 0x194c0f7813b0cd6) (w 0x8bc29288d68c77 0x13f410a84c503d6 0x18ec319863f0c72 0x18e4379863c8c73))) (q (q (w 0x4ac0d081af0c6e 0x117c25983ed06fe 0x12e43248719032a 0x1f0c26080430442) (w 0x1baa1bfc0430442 0x5dc1bf46398dca 0x18fe25c867e8c7b 0x15e42b488f10c39)) (q (w 0x9942ec84d70c0a 0x1b2c17383af1026 0x7d4104806f0a2e 0x4ac004809b00d2) (w 0x111c27942098252 0x3fc1a686790cda 0x7d4094812b0412 0x1d0a104c7f10a02))))) (q (q (q (q (w 0x22dc2bf86e30d42 0xb9e10a83f90a0a 0x19a432886750cf6 0x71402c863f0412) (w 0x117c0d7805508de 0x12cc26082210e32 0x1f0402186410972 0xdfc31e81290256)) (q (w 0xb9c3364209832a 0x4ac10481a30876 0x1c6422f863d0252 0x10c3208221032a) (w 0x1304329837f0f82 0x10c10485a10cf2 0x19fc1108719032a 0x191433f42098972))) (q (q (w 0x65402181a506ff 0x1902237c2210e32 0x19ca279c46f028e 0x15ec46a84d10c72) (w 0x95c29583050cba 0xab403780a7046e 0x1c004838301fe 0x14842d382b4814f)) (q (w 0x72c1e38245047a 0x1bc1cc81d30952 0x95e0cd80ff0a36 0x196417788d50cb9) (w 0x198c3148405073a 0x95c1a6837d0c1e 0x8cc245848d0892 0x1a4c2bc86e30b2a)))) (q (q (q (w 0x132c30285fb0c02 0xab60fa8403090a 0xbfc18a87530cb1 0x100c36984d70cba) (w 0x1cd4439440583ea 0x1e1c04480790b43 0xd341be86630622 0x404060844904ae)) (q (w 0x8cc0c2848b091a 0x1a443718595055a 0x16dc34985790ad2 0x17e430285fb0c02) (w 0x10e42398481080a 0x16405382590532 0x19fc329805500a2 0x4ac24284cb023e))) (q (q (w 0x6bc237814d033e 0x1c640ca804308be 0x100c1048221000e 0x82432d84f303ea) (w 0x654021845f0cda 0x68a053c2210e32 0x65402180a706fe 0x19e2053c2210e32)) (q (w 0x197a053c0a70c92 0x19dc32284f906fa 0x192428484fb0442 0x14d2053c719014e) (w 0x12bc33e40c18f66 0x67e101874a8203 0x29e33f80a70201 0x4ac33c844705cd))))))) (q (q (q (q (q (q (w 0x53405386490ca6 0x117c3e086410cda 0x5dc09487190086 0x1d0a12bc221032a) (w 0x15d434586950c22 0x17ec037878e855b 0xc441c284d701fe 0xdfe274839906ba)) (q (w 0xe16333863b0de5 0x196c339876d0cb1 0xeac1d78397064a 0x196c1bf8662872f) (w 0xdfc1cb866c86ff 0x170c46b85fb0dc6 0x1414003800903ea 0x145c0ed80690cfa))) (q (q (w 0x4a402a805903ba 0x13a438c814d0342 0x10ec0ca8221041a 0x117c1c2845d07da) (w 0x1f0c05384e90412 0x10ec1108043032a 0x95c38c829908ba 0x1994173864c80d3)) (q (w 0x19320eec5051002 0xb9e40086650276 0x95c03484b503ba 0x884021819508be) (w 0x29c28287190876 0xdfe04c81da80d3 0x10c3e180690c81 0xa6422e86790442)))) (q (q (q (w 0x95c24040698e32 0x1a40d18439038a 0x1c640ca80430532 0x111c33240698442) (w 0x19e21c2c73703ba 0x77433c44058a0a 0xb9c32041dd8c82 0x192a173c6370a0a)) (q (w 0x101433c8447070a 0x776173864103ba 0x1f64331835d0f1d 0x3fc1cb806f0132) (w 0x1b742fd81070dc6 0x19f40fa875d11ae 0xb9e33c866d0cb6 0xb9c3f385050ce9))) (q (q (w 0x10ec15582a70a2e 0x69425a81af0c82 0xfb40ee814d0342 0x13a4104871908be) (w 0x6543e18069014e 0x68a053c2210086 0x1a405381c508d6 0x1a611081950086)) (q (w 0xc9c13340a784ae 0xd341d4414d8672 0x68e0fb822e832b 0x7761f186fb0e15) (w 0x1352104c6c709a5 0xa9e18a823d0fde 0x13e20d4c1a90305 0xaae0eb834d041e))))) (q (q (q (q (w 0x14a2173c15311b9 0xe5e01583858a72 0x75a1d4c213106d 0x2d40f143ed826a) (w 0xb642d784ec8873 0x1672224c23d088e 0x3bc078445d8f7e 0x20e04181d681df)) (q (w 0x13d2078c13b11d5 0x13d21b4c44d06d2 0x974176444d889a 0x6ee10881ba88bf) (w 0x138a235c23d0eb5 0x2ca237c2010f9a 0x85442940b38a9a 0x8d2240c499093e))) (q (q (w 0x146a279c49f103e 0x61228bc4f9095e 0xa022a6c49f0ace 0x9da2b3c411057a) (w 0x9941a345d984b6 0x99420a83da8c3b 0x12cc25880328c6f 0x77c37b4033882a)) (q (w 0xc9c31b803309c6 0x2f2019c61d082a 0x2f624d844b07f2 0xfe4223869903a5) (w 0x77e24d849f0276 0xf6062803d117d 0x1660298059031d 0xf0a20ac14b0189)))) (q (q (q (w 0x9942cc461d8d2a 0x7a43b346378832 0x854317463b8102 0x1cb417c462f8426) (w 0x191634c81ce8c7b 0x196a324c57f0461 0x141c2d1464b918a 0xc5c23545a38932)) (q (w 0x127c28288528c9b 0x141c118464f8932 0x1446288867e8ca3 0x19cc32fc4c90cb9) (w 0x143628685cc8ccb 0x1736331837d0c61 0x198c33983270cbd 0x19b4075865a8cbf))) (q (q (w 0x109c32046678c82 0x1e4433146698cb2 0x19640ef8679118a 0x19b432d86670102) (w 0x12c4257867f0c82 0xf2335c4dd0966 0x21fc3658267000a 0x19ac01ec78302ea)) (q (w 0x137425880bf039a 0xf40c4466f89b2 0x73426e84d90cde 0x1a1201ec4b1017e) (w 0x1f4442c8107004a 0x1d6c331834d046e 0x230c35388c50f76 0x74c0ef85770cf2)))))) (q (q (q (q (q (w 0xc1c09d80810cb2 0x1904336865b0cce 0x127424f867f0cba 0x138425984b1095e) (w 0x21d433144d989be 0x19e42bb87910d4e 0x20432c81df03a6 0x19b432d86670276)) (q (w 0x127c33f865d0c82 0x136425984b1095e 0x1264282877e83bf 0x137610081de89b3) (w 0x231443f814d0cc5 0x12cc257867f0cb6 0x105c01e84dd09c6 0x1aa426c403d83be))) (q (q (w 0x186c01e414d8ff6 0xcc331403d839a 0x196c33388c50cb2 0x12cc25884af0cfe) (w 0x199c32c4033807a 0x2fc0c4803283bf 0x19e20c4c2010067 0x19b432d88c3029a)) (q (w 0x12c4257849f0cfe 0x192c33f414d8966 0x138c0a685150cc6 0xcc20b84b3095e) (w 0xcac23741898312 0x105c01e818909b6 0xce0e6861b0066 0x198c2ba82bd06b5)))) (q (q (q (w 0x23143fd832b0842 0x19ac46181df029a 0x1994320866d0cb6 0x12bc24f867f0ce6) (w 0xf601984b30962 0x198c0c4c2011191 0x19fc32d814d118a 0xf601e84b3095e)) (q (w 0x12cc32d88c50cbd 0x186c463803d0066 0xff44164033839a 0x17ec442867e807b) (w 0x4ec1fe84d70972 0x17c424c84bd0cda 0x19f4331850b017e 0xf433f414d8066))) (q (q (w 0x196c04088c50ea2 0x99417d80ab029a 0x17c4263865d0eba 0xcc33e850b017e) (w 0x217a0a6c663022a 0x1e6c32d84b91186 0x1d3401486050a66 0x142c0a68659080e)) (q (w 0x198c08a80330cfa 0x4ec1fe8554829b 0x100c26b432b893e 0x19fc195882c89b3) (w 0xc8432d8081118a 0x19f428584c70cba 0x230c45d44db8066 0x1d3430286930972))))) (q (q (q (q (w 0x136c32c8343080e 0x17c42858115029a 0xcc33e80bf0cc6 0x9361268298829b) (w 0xc94132847d0ace 0x136e25e866c8687 0x14041a1867910a6 0x127c25c867f1186)) (q (w 0x994192873b0932 0x19f4263865d0eba 0x23442cf43438066 0x127c28484030656) (w 0xcc33e83190102 0x19b41fe81ec89bb 0x19e42b384b7046e 0xc943ae826509ba))) (q (q (w 0x19f418c84c70cba 0x93c33c41ed8066 0xcac1ef84030cda 0x19fc46185010b3e) (w 0x196c040831903da 0x19f424f826d0686 0x12f43c241ed8066 0x18142bc81cf0687)) (q (w 0x19fc46185010e4a 0x2fc2ed849f0972 0x7b432c80330cfa 0x14042cf44dd829a) (w 0x20425b867f1186 0x101c26e865b03be 0x5340f685db0cb2 0xcc24f867d0c82)))) (q (q (q (w 0x100c37a414d817e 0x22143fa87f883db 0x17ec03e80710d42 0x6f40f644dd8b3e) (w 0x137e0bb86ca83db 0x1f52270c2ad039d 0x12dc33f4555864a 0x12f432d88c50acf)) (q (w 0x197e11486468c97 0x127c39483fb09b9 0xcc33e850b0932 0x137610a864b0cda) (w 0x104c26e86db0cb1 0x18fc10a873d0cf2 0x5343ae81750932 0x192c33684c70cba))) (q (q (w 0xcc33e80bf0be2 0x18dc32e44dd8cc6 0x19f43ae814d098e 0x1b5432646678066) (w 0x196c33386590e52 0x142c325866d09ba 0x2fc2f88663093a 0x8c226ec0330cfa)) (q (w 0x127c0e8868b0b02 0x62c01282768be3 0x1d3c15d82988317 0x394005815300b6) (w 0x70402180fb01ce 0x173432387c10236 0xe6410982110c62 0x230c26e814d041e))))))))) (q (q (q (q (q (q (q (q (w 0xaee3ae867c80b7 0x196202dc03300b6 0x12dc31b866d0c9a 0x196c3fd85770d4e) (w 0x16c24e849f0972 0x19f4263865d029a 0x106436d44dd8066 0xf0412d818a8c97)) (q (w 0x73c07c85990256 0x165c32384130386 0x1a0c33c85790d42 0x1cf430285fb0c06) (w 0x127c336872907f6 0x176c25e81750932 0x5d405f864b0cb2 0x19f4263865d029a))) (q (q (w 0x2cc2ce418b8066 0x17422280c90216 0x52c32382730be2 0x1d1c1e687d30cb2) (w 0x8dc21d83bd0cda 0x1a9c308875b01f2 0xd941aa83df0aa6 0x1b0c2cf85770d16)) (q (w 0x196c04083190ff6 0x131c280865d0316 0x127424f867d0cfe 0x5340ba805b0066) (w 0x1ccc1ec405b89ba 0x16c15d40b387ba 0xe4c14c40338066 0xce0f4803280b7)))) (q (q (q (w 0x32601982030c51 0xbea07cc0330c51 0xe043da414d84d2 0x84431886470136) (w 0x18c20c5c20f0426 0x12c43364273822e 0x4ec30584f0879b 0x196c0f3850706ba)) (q (w 0x1904331867f0cda 0x12cc24c849f0962 0xf321ecc4af1186 0x144433c81e70c9e) (w 0x12bc1cc88c30c82 0x199226ec3d90a2a 0x1e4420782690ed6 0x79c3274511867a))) (q (q (w 0x190433f866d0cf2 0x138c28884b11186 0x12bc07c833d09ba 0x2032064c3d90192) (w 0x19f21ecc49b07fe 0x1ef413340c98192 0x105c100887f0f4a 0x23bc2cc44dd82ea)) (q (w 0x199420b862909ba 0x105c21382688a23 0x8431184928be3 0xb0424384830f5a) (w 0x9a41ca81c7052e 0x1e940cf82f902ea 0x12c417d85f10966 0x144407c832f0172))))) (q (q (q (q (w 0x1eb2241c2010066 0x74249c29504b2 0x1bf4070847f00b2 0x46413380b3007e) (w 0x5d4035887f0966 0x12c41038665082e 0x67a02cc201067a 0x47432b420782ea)) (q (w 0x2e4103876b04d2 0x120c07c833d00b2 0x740c340598402 0xd400c80dd00aa) (w 0x81e0ff862481f3 0x16606480590cf9 0x326109811309e5 0x127411e830f05b1))) (q (q (w 0x120e08b80e0882f 0xbc07044f38076 0x126c24f86968a23 0x56c02080228c17) (w 0x56e0b887068083 0x1ae2311c17707b5 0x1a02312c1c5022e 0x234005464b838e)) (q (w 0x141c115464d812e 0x25c41e422b8932 0x195e09d83d88c9f 0x1672332c79909dd) (w 0x1e82333c7bf0472 0x1bc2b480d9004a 0x2e426b832b0c0a 0xcc31484c70cba)))) (q (q (q (w 0x196a335c0590806 0x8ac33f466f8972 0x195c336422b9186 0x19d610386408caf) (w 0xb4c33bc4bd0cb5 0x1b1c0e884f109ae 0x15fc2c0820b0d42 0x12dc461867f116e)) (q (w 0x7ac24c849f0806 0x2e433a80590a12 0xcc31484c70cba 0x15ec32c42d380b2) (w 0x19fc25c865b062a 0x19740de84810cd6 0x7ac0198629098e 0x19d402c866d0a12))) (q (q (w 0x131c32e80b905a6 0xb4e02c80330c52 0xf0c1a682291005 0x1d9411e84170c62) (w 0x8ac32384b70cda 0x1a4437186a10376 0x135c30285fb0d26 0x196428d86630802)) (q (w 0xc8c19683290cb6 0x121428482d305fe 0x18a426581cd0936 0x7ac263865d0066) (w 0x101c3a642d380b2 0x73c3f082d8882f 0x15c42bc85310c8e 0x8ac1ae86170c22)))))) (q (q (q (q (q (w 0x19fc25e865b0622 0x7ac24e849f1186 0x120620484b700b2 0x1dac01282d70bb1) (w 0x1a842cb80d909e2 0x167c2fd860300de 0x126424f831509ae 0x18a4263865d0172)) (q (w 0x140433b80590066 0x101c25b88c30cfe 0x19042408663049e 0x197405c8409040e) (w 0x7ac0198629098e 0x93e02c82d30cf2 0x196416bc6250c8d 0x18c40e783d90422))) (q (q (w 0x17ec04385790dc6 0xc4426b832b0c0a 0x18a424f84b90cb6 0xff428581eb0066) (w 0xcae02c866d0276 0x18c41a682f50cb1 0x168c278874d0cb6 0x82c30885fb0456)) (q (w 0x182c0e782370d16 0x4ec19588c30cfe 0x18a424c849f07fa 0x142c33681eb0066) (w 0x2e4331867500b2 0xcc31484c70cba 0x11f434742f580b2 0x131c32e865910a2)))) (q (q (q (w 0x234a195c5130732 0x18c42e6864704ae 0x14ac109821100de 0xcac18a823d0c16) (w 0xe640f584b90cb6 0xff4169867905ea 0x164127866d0276 0x16740d9855e85a7)) (q (w 0x47c1ac854d0306 0x1964005863104e2 0x2354048809f0136 0xd34168865b05d2) (w 0x114422084f109ae 0xab429786110bf6 0x8dc2ba868b0416 0x19fc30581cf0a02))) (q (q (w 0xff409d82d31186 0x18a42628499093e 0x7ac263865d0066 0x93e02c824f0cda) (w 0x195a138c0b9040d 0x1b8c350822b096e 0x101c28584d70bf6 0xca432d86590cc6)) (q (w 0x93c17f8323065a 0x18a40f582710c82 0x164263865d0066 0x93e25b88c28457) (w 0x142c0f7831103da 0x120433c867700b2 0x7b6331822b020e 0x19e40de80c904e5))))) (q (q (q (q (w 0x7b433682f50276 0xcc31486630a16 0x47402c81ef0456 0x19d411580330c52) (w 0xcc314865d0172 0x362019c059098e 0x7b604b80c9822e 0x8ae20386710e99)) (q (w 0x9ce280850b0cc1 0x1161c1804501fd 0x2a168c0870b89 0xcc3ae42d38dde) (w 0x166329803380b2 0x1b217ac00909bd 0x191a05dc0bb0c7a 0x4ac0c281b70f4e))) (q (q (w 0xf6610981d68657 0x1722240c32f0cf9 0x2d4390449b804e 0x141c25683cc893f) (w 0x79c257867f1186 0x198c32086590cb6 0x19f419b833f0ca6 0x137e477887e879b)) (q (w 0x5d40f180d10c95 0x137c33e454d83fe 0x12d433e43cd879a 0xd021e6c3cd09bf) (w 0x1bf420c855f8982 0x2e405a80d10292 0x1f743af459f90ae 0x171611e86e30d22)))) (q (q (q (w 0x201c1d983b5069d 0x1a4409d83c70b8a 0xa421a7c23d0dc6 0x139c2b882390456) (w 0xd7431084f509ca 0x12dc461867f109a 0x17ec350834f0cda 0x19640f5840709a6)) (q (w 0x142c17f86530c82 0x7d4319422b879a 0x8ac33745d983d6 0x18ce29284d68c17) (w 0x8ba31ec09b0f69 0x18f43238657836e 0x1a4c32d88c305ca 0x142c17f84d30c0a))) (q (q (w 0xf342ec8641079a 0x8ae329860b0456 0xd441b0849b0b39 0x6dc09a86bb030a) (w 0x191c2038571088a 0x1a8432086590cfe 0x18142fd85790ad2 0x83c28582ff09a6)) (q (w 0x182c11586530442 0x1be2115c3cd0bb2 0x20c0e742e5836e 0xd4641b86308107) (w 0x18bc26986050d26 0x194c285836185fe 0xf342ec822b0c16 0xbbc2a488728457))))))) (q (q (q (q (q (q (w 0xac086839d0a6a 0x5843ba800d0d62 0x12340cd874f069a 0x59413d847308fe) (w 0x4ec0de86f9030a 0x19b43f8851b0cf2 0x29c25b80430c4a 0x190432e865b0c8e)) (q (w 0x9b426580bf0422 0x16dc1158335065a 0x165430285690bf2 0x176417f84d30c02) (w 0x1d120cdc3cd0a16 0x19643980b100ca 0x191c31288b70cf1 0x66c320850b0cae))) (q (q (w 0x134c30286930456 0xf3428585d905fe 0xa8422e81ce8337 0x13d427284e700f2) (w 0x213439885ad0e46 0x190433f865b06ba 0x8ac19a819b1186 0x17ec35086050af2)) (q (w 0x142c2ec82ff09a6 0x84c318419b879a 0x18c43d1865a84f7 0x8ac19a83cd0336) (w 0x1efc041419b8ca6 0x42608485288107 0x22a0cdc19b0cc5 0x1d140e78139025a)))) (q (q (q (w 0x18142bc84ab0596 0x2a096c1ef09a6 0x1da405a822b8fe6 0x844323839d83c6) (w 0x11ce0cd81ff02ea 0x10640c781af045d 0x126e0ff8175007e 0x6ec32387690455)) (q (w 0x26c0ff8175093e 0x9c41a0854d0cf2 0x181434984730936 0x132c17f81eb09a6) (w 0x194c1e6850b0336 0x8441ce862a8457 0xd440ff81750426 0x7ac26986050d26))) (q (q (w 0x9c61e6850b05fe 0x194a1a8c5c70a19 0x198c0cd822b04e2 0x8ae015832a8337) (w 0x87c0ed83db07be 0x2d40fe8099017e 0x542c7853b10ae 0x1e4c12d87ab04c2)) (q (w 0xb0c2b9835d04da 0x1a44260865b0682 0x18142fd85b70ad2 0x19fc0fa84d30bf2) (w 0xf3c17f86410cba 0x2e405582730996 0xf340cd84bb10ae 0x2ac17742718cc6))))) (q (q (q (q (w 0xff41728646873b 0x4ac005866d02ba 0x87c0ed849f097e 0x7d404c81fd05fe) (w 0x5941e6819b0c82 0x2a138c27102ee 0xf6e04782e5813a 0x19fa239c20f03b5)) (q (w 0x14ee10c850d8976 0x44c20385498d3e 0x18c432d865903ea 0xc8c19686630c82) (w 0x1536138819b079a 0x217211ac1b70469 0xe941c681b309ca 0x1af438f84f109ea))) (q (q (w 0x12ec33f821906c6 0x180c35085c706a6 0x7d428582ff0bf6 0x7d445286310226) (w 0x66c1e686410cba 0x9c6331854d04e2 0x66c13881750b3d 0x195a0cdc3cd0996)) (q (w 0x3943eb42718422 0x26c11487b486a7 0xd3c41643cd8702 0xc8c196865b0cb2) (w 0x19040cd867307e2 0xbfc32984d30bf6 0x9c22a6c50b0bb2 0x5ac1cb45718a16)))) (q (q (q (w 0x1e8443c86eb0022 0x1ac4336810d0276 0x189433c84b7037a 0x17ec371826d017e) (w 0x1a4c2b485710c8e 0xe5e28584d30c0a 0xd021c1c3830531 0x191c26583cd072e)) (q (w 0x134c30286930ae2 0x66c339850b05fe 0x1764329854d0c82 0xea61d48630872f) (w 0x134c3028693072e 0x176417f850b0ca6 0x199c3bd43978cc6 0x139427385ad00f2))) (q (q (w 0x21341ae88ed094a 0x17ec461867f0cb2 0x9cc2ec82ff09a6 0x66c1968635072e) (w 0x11721e6c3230cb6 0x13d403c877b0542 0x129427284e70f56 0x21341ae88ed07e2)) (q (w 0x230c33f86730cba 0xbfc26985fb0d42 0x15360d9822e88bb 0xe34032854f0a86) (w 0x196412e82ed05e2 0x197432d812d066a 0xf3422e88c30ce6 0x16dc076819b017e)))))) (q (q (q (q (q (w 0x134c30286930bf2 0xe5c13985d905fe 0xd82032c6530c82 0x9cc03286530bb2) (w 0x1b9a032c663072e 0x602096c20b0d22 0x16dc2b285731062 0x402139c57d0b02)) (q (w 0x9cc138436180ca 0x9ce0f381b7026a 0x69a1cbc17903c5 0x18820d3c465038a) (w 0x16e4023815f104a 0x33c06885730016 0x1a41cb80ab016a 0x12943ce439785fe))) (q (q (w 0x191a1e6c0870caa 0x190417f8273072e 0xd7433683cd0c62 0x196c12e83f3095a) (w 0x79c283865d0cb2 0x80c197833f066e 0x1904461867f0ce6 0x1940cd83610cfa)) (q (w 0x1f12032c6630ca6 0xcb442b8269024e 0x1ba41e341278172 0x210a139c3b1047a) (w 0x1a7c1178113036e 0x1a4c0328127041e 0xbfc0fa84d70c0a 0x19041f886630a16)))) (q (q (q (w 0x1e9a093c19b0ce6 0x85c0ed8647093e 0xd8633f81fd041e 0x127c29a822b03b5) (w 0x139c150851f043e 0xd8427884f509ca 0x18142b481fd017e 0x7d426b85fb0d42)) (q (w 0xfc4331850b05fe 0x8ae33f86730c82 0x18c408982190d3d 0x1eac03780150456) (w 0x12ec33f835d0f26 0x19741a082c304da 0x1a4403282cd024e 0xbfc0fa84d70bf6))) (q (q (w 0x19f41f886630a16 0x49e0cd86730c82 0x49c115c4c10cb5 0x19603284b500ca) (w 0x7fc093c1170be5 0xb4a1cbc0b906c3 0x117604682d3812e 0x153e0f588a7045d)) (q (w 0xbbc2b2c5ff09a5 0x163e095818c8afb 0x49a2cfc11701ad 0x49a2ecc1ff0136) (w 0x2641cb45f3812e 0x167e04c859e8bff 0xb6c0c686910fc9 0x10612a80408c17))))) (q (q (q (q (w 0x1e8c318845d072d 0x19f405c81ff0ca6 0xe1c17e43978cc6 0xe5c2ff86310d92) (w 0xfbc26786030b8e 0x196c13486590a16 0xcbc191832d0cfa 0x19cc33182ff0172)) (q (w 0x191c0a9883c85fb 0x109413f8679111a 0x71c0f0818e84ff 0x191a0c7c03f03fe) (w 0x63c33c888d0c4e 0x7fc020866d04fe 0x6bc3874041807e 0x8440dd822f0cf2))) (q (q (w 0x10400586090c8e 0xfc1b080b503fe 0x51e0a386068083 0x107c33c888d0cd9) (w 0x33c22e418f884a 0xd04318804104ff 0x19cc0ff82cd0f46 0x1a4c0cd806505fa)) (q (w 0x134c2fd86e30c0a 0x19f428582ff03d6 0xd841d440418cc6 0x7ac26986050d26) (w 0x233c3bd43418a16 0xe5e0f5812b02a6 0x21c415087db0495 0xac41f584750776)))) (q (q (q (w 0x71c33c84290566 0xfbc0c3818d035e 0x19cc32c825d0cfa 0x8440a38646830f) (w 0x4ac1cb877b0016 0x129c1ea8165030e 0xbc440b838d0956 0x2ac05a80d105e6)) (q (w 0x180c2cb85d703fe 0x1ee41f786010b2a 0x196c19a865904ba 0x134c2fc85b70ce6) (w 0xbfc33e850b03d6 0xd0404d83a8830f 0x1a4c020865b030e 0xbfc0f584d30c0a))) (q (q (w 0x66c03282fd0cba 0x106331867d0a16 0x21ea0c3c1ff0b3d 0x19b42fd824b888e) (w 0x109420f84cf0cf2 0x239433642b187be 0x64411b81590b5a 0x19fc10c82b1050a)) (q (w 0xbfc02a80570976 0x61c318835f04d6 0x157c19a865b007e 0x19f428580410ca6) (w 0x7fc0cd867305fa 0xfc06b866300ca 0x7fc0cd82fd0abe 0x56603280410ca6)))))))) (q (q (q (q (q (q (q (w 0x71c2fd824b0cf1 0xac41f18191099e 0x83c33f866d06ba 0x5240ed84bb097e) (w 0xfc17f8159016a 0x142c2af83350cb6 0x66c33982fd0cc6 0x104329867d03fe)) (q (w 0x5c4305415980ca 0x524318800b06be 0x1bc0478099013a 0xfc32d82c302b2) (w 0x104329855f066a 0x7fc17f867d0a16 0x19417e865d0cc6 0x155c07140418336))) (q (q (w 0x3cc03180b10a96 0x16d42db85590ae6 0xb6c1c4838d0b56 0x84c043835f05a2) (w 0xfaa031c2c30226 0x108c3368679047a 0x7842a340e3883a 0x2d40ff815b0016)) (q (w 0xf1c0b2858e81e7 0xec41f2823d0f02 0x151407180f30cda 0x16e42dd86e30a82) (w 0xd8405580d10ae6 0xcdc32d81ff05fe 0x34619f865904ba 0x342079c507118d)))) (q (q (q (w 0x2fc031863104fe 0x97419b865b05fe 0x7fc079833f0cb2 0x34625a865280c7) (w 0xbf432e804100c6 0x66c03286630ce6 0x18e05c814c8083 0x1482032c2110469)) (q (w 0x3220a6c54b02d2 0x41c2f441598076 0x6dc09a8065030a 0x5a60ac806280cb) (w 0x161a0c3c10701b1 0x13c06d419b8542 0x36e05c804f81ba 0xfb20f0c1b710c9))) (q (q (w 0x72c44f42358422 0x9f400540838106 0x9f41ed424b8172 0x9fe0fe80b901b6) (w 0x37c00480070151 0x9a40cf803b02f2 0x80c05c80db0ed6 0x260b28856800f)) (q (w 0x2a625284a10c89 0x5e605a808d01b9 0x7fc05c82d301b5 0x2d402b80de833f) (w 0xa2414382550016 0xfc0ff841f02b6 0xa1604f800a82b7 0x7fc06d808d033d))))) (q (q (q (q (w 0xb4608b80de833f 0x1dcc37780f90015 0x3e60ba81ff0172 0x145c21b80f50419) (w 0x192c070872f08fe 0x2cc01c8117044a 0x3d60ff80f902ea 0x52e206814b0df9)) (q (w 0xe82142c6d70509 0x8412c42d38d7e 0xe540c887ad0526 0x9a417c805500ae) (w 0x2e43b580df0be2 0xa9212cc1ff0962 0x5c40a3401f803e 0xa4e07c84dc828f))) (q (q (w 0x1682179c4230dfd 0xbb416e810500be 0x164c2db86910ae6 0x9dc09981430b22) (w 0xb0c181823d119a 0x17e12e83e5017e 0xbf604780b501b9 0x2e406d86ef05c9)) (q (w 0xd4430142e583fe 0xcde0af864e866b 0x1a4318433f84aa 0x23405d40698f46) (w 0x2c04b81688177 0x15c432380b900d2 0x18143d186310d26 0x198c285831109a6)))) (q (q (q (w 0x18c405d864103ea 0x9d21a8c6630f46 0xd8618887ab0736 0xedc058814d07a9) (w 0x1e446887448163 0x8e411f80b10396 0xbb42b9838d06c2 0x16dc12e834f0f72)) (q (w 0x165c2fd85f90bae 0x7d426983f10c06 0x2c6161850b0622 0x1c320a6c35d107d) (w 0x5341d282d9055e 0x2d404680d9020e 0x1a441dd833f0016 0x191c30185c70bf6))) (q (q (w 0xa1c312842a8473 0x19b409d86eb046e 0x17ec37180690472 0x15c432387a30c62) (w 0x7d426986050d26 0xb0c135850b0622 0x19cc32e80b10cb2 0xec05f867d0c82)) (q (w 0xd4432e80b10cb2 0x198c3398041017e 0xb4a034c67d0c82 0x171c04b80d9020e) (w 0x95c00540b18c06 0x191c0a680b101b3 0x2c605c83110a16 0x84409a887700c9)))))) (q (q (q (q (q (w 0x2c401780d880cb 0x101c1a780650c8e 0x7d4188850b0cb2 0x15a42bc86930c82) (w 0x1bdc05c85fb0c0a 0x19633180b90176 0xf74204819708fd 0x5dc0a786230252)) (q (w 0x2c05a80c88163 0x1bc11b83370162 0x191c0a687750f56 0xd3c138866d0a16) (w 0x17ec32c8267080e 0x7d426986050d26 0x1e8c318850b0622 0x2ac0c340bb8cba))) (q (q (w 0x96c1578573074a 0x8dc03782870516 0x53420587ab05b6 0x1a442fc85b70cda) (w 0x134c30185c70bf6 0x19e206cc2c30622 0x9842c588270c4a 0x2ac17782f10712)) (q (w 0x1b8c2fc85b70622 0x9b416183cf0bf6 0x2c04681588253 0x4ec053812903da) (w 0x134c32380d907fa 0x18c4285831103ea 0x1a4c05d82710f46 0xc440fa84d30c0a)))) (q (q (q (w 0x2a05dc65d0a16 0x88408b802f06a6 0x53405882db00de 0x1e8c31886910c8e) (w 0x17ec1a7866d0586 0x142c18881f509a6 0x99c20381e1080e 0x134c30285690cb2)) (q (w 0x1974285831103ea 0x19405d803b004a 0x1043d1863100d2 0xc4432081f509a6) (w 0xbe331867d0a16 0x19615782830cb1 0x41c17883a504ba 0x1a606e80e10156))) (q (q (w 0xcac0c180b50011 0x7f411381db0256 0x6dc43440098132 0x94058c0090c8e) (w 0xb0c3d5823700d2 0x19fc32e826b06ba 0x16dc04c84bb01b6 0x18142b486930bf2)) (q (w 0x7d426986030b8e 0x7f4331850b0622 0x1a6320867307e2 0x1a431881130a91) (w 0x19040fa867307e2 0x9bc03240698cc6 0x41c17883a504b6 0x8dc06e80e10156))))) (q (q (q (q (w 0x15a420380b080cb 0x181434984bb0cfe 0x142c0fa831109a6 0x12fc1fe866c8163) (w 0x922004c1f50012 0x1114229845509ce 0x191c10b84f509e2 0x1a842b480b10012)) (q (w 0x1e4c1ae87ab002a 0x1a4430284bb0cfe 0x142c0fa84d30bf6 0x8c2004c3110586) (w 0x18c4058c1130432 0x1bc03280250012 0x19fc1ae87930f56 0x9fc32e82c30976))) (q (q (w 0xbc32981fd00d2 0x16dc34986910b8e 0x17e430285fb0c06 0x10432081f509a6) (w 0x19f433183110a16 0xb6c03780648013 0x1a442fc85b70f56 0x134c30185c70bf6)) (q (w 0x120a017c2c30622 0x5040eb406583fe 0x12dc108866d00d3 0x25c00586090c8e) (w 0xd7433f806500de 0x15e40ff8179005e 0xc440f584d30c0a 0x18c40cf865d0a16)))) (q (q (q (w 0x2433e86630f46 0x1bc093402f8082 0x9e4055839b05b6 0xfbc12e82ed0ae6) (w 0xbc012803f0cb2 0x19cc0cf865d0586 0x18c400481ff0082 0x1a442fc85b70f46)) (q (w 0x134c30185970bf6 0x19f4285831103d6 0x3d433f40bb8cc6 0x19b411e87ab06ba) (w 0xfc32c8267117a 0x5d407c865d005e 0x7ac3d186310176 0x19f4331850b0082))) (q (q (w 0x264032402f8012 0x196205dc6530072 0x6441f187eb0562 0x83c02a867f0cda) (w 0x3840ed84bb097e 0x18c41af83110a16 0x524331867d0176 0x2402081ff05fa)) (q (w 0x63206cc02f0ca6 0x1a440b885fb0e3a 0x1bc04e82db0016 0xb9432e82c301b2) (w 0xd7c188850b0ce6 0x198c33e80bb0c62 0x1040ff82fd0292 0x27601786530012))))))) (q (q (q (q (w 0x133c33c83350cb1 0x1bf41ef84130832 0x142c17e8149013a 0x44c32981ff0622) (w 0xbc05d863106be 0x198c020867d0012 0xb42004c0090072 0x191a017c2030172)) (q (w 0x16d42bc80a7046a 0x1bc04b82db0016 0xc0416181e70906 0xd74463409d8cba) (w 0x198c0bc802f013a 0x1922017c2030c82 0x84c08981e7025a 0x197204ec35f010e))) (q (q (w 0x18c404e8301000e 0x243318041005e 0x12d432d86530c82 0x196c004866301e6) (w 0x92c04b80dc800f 0x12b2017c1790172 0x1964257867f1186 0x12c4336866301e6)) (q (w 0x194c0f3865b0012 0x4440eb40bb8c82 0x230c1ae84f300de 0x3cc05d84af0cfe) (w 0x194c09d81e70cc6 0x80c258866d0c82 0xc04020865b0012 0x198c020802f0cba)))) (q (q (q (w 0x1c32d80090406 0x197439c8658805f 0x3663318301061e 0x194c017809d0c61) (w 0x364320866301e6 0x10432d8009000e 0x1e32d8009096a 0x12d4003803b0175)) (q (w 0x5f2003c65b0012 0x1e0416c880b0ac2 0x175c348843d08ee 0x16442c9881510c2) (w 0x1e9433c80e30566 0x4ac0a0864705e6 0xf9412e88cd047a 0x12c433683b100be))) (w 0x198c18086730406 0xa4c12c865d0586 0x196c02080070012 0x5f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32702415033070578003113039550061421117133556039684),(3,1008922876039078006),(4,1117015863158816853),(12,7969822190145161576581),(15,4706083593994918255770734557307016),(23,67707668007032004331249717),(25,974901),(30,139096341946409),(32,123159866187894),(34,9334975842585475784852),(36,72845344643623477736407197),(37,27179466782),(38,990895282651873428),(39,972878684850667668),(44,1474679),(45,1053966022829859020),(47,294034540367094739838975862231732125605896),(49,1035946675981058201),(50,7969754634501483561096),(51,963871486468358293),(52,93091014622876103306747924),(53,136904701190300),(65,119997251061348118198296605),(69,25388696716618210033680388),(83,11611168925),(84,304565894498710806495960145956),(88,11806492736652403212317),(89,1071983719269867686),(94,13134617770966043172905),(96,145687572529156),(98,1044936279962468516),(100,7969700589106730533000),(104,2039860),(106,70124191552762045392953493),(109,972895729361297556),(116,120409141117075),(117,3726625148993387438105),(119,102761941677051505128251421),(120,51177732276707787242508639621372780564),(121,16711164001),(124,1040450275608174745),(128,2072696),(132,217706389577757),(146,94019318333572),(147,6789163013784072274068),(151,13134568226422339739683),(162,170159296342097310288254824220715179458564),(163,828757450534707336),(165,8523427179287482089608),(171,8707655931443618734220),(173,8449581673792694198425),(180,69521204589641261888225428),(196,1121528813467664553),(197,1139527813981249589),(199,107602995033756785946566701),(202,9445746397715736690781),(205,32946327961800136819097604),(207,972895728354697369),(209,11806492734450896863257),(211,8892362071208375910540),(212,732891937394511141577309847560),(213,108203214755541699262816303),(221,11806492730052581957677),(223,91882494816277030928498725),(238,316949224417018739693548142628),(239,8412670170694995583001),(249,11806492721255951966233),(259,127004935659670),(260,15532735037344118931512),(261,3416373),(277,1482836),(288,107598235323386771469148165),(294,1053962173867958469),(295,15368429621),(300,5050889511435153070738874937057416),(312,11806492698716299173929),(313,2109625644956638054969594528473124),(317,10469482549),(318,127005942374550),(322,527423212047139118610511995016),(328,33853944816854227697106988),(329,9187519003381078499481),(333,58492928665735029439857723021235650585),(338,574473094970082794893887996036),(339,2454463748535957978315109410734116),(341,6247616059698093977970143184322580),(342,765085634516765142389776416804),(349,16644882551),(359,107598235323379625314517013),(363,1085478021652226092),(371,71333560125763489614766213),(375,12618117933655130808342),(378,1040449174016123032),(382,7969822201690033643656),(393,940872212958121492495334776862),(405,732915213238365811758548197384),(415,69218419543264208958324869),(416,3428106078009332644806049286258741),(417,117101545463845),(419,1121528813467541702),(420,93091900048575593386975268),(423,8458022326779873935866370470617129),(425,6936754982421794029715),(429,4739256843879183885464533017260613799374135337),(436,114852675792884722238455837),(447,6936804533563037032601),(449,1139539363418030237),(450,17784225822),(462,12618253056487828676693),(467,562166743172481012388667231381406129405982),(468,11806618839091237027893),(470,12987070831177568526361),(476,574474001664461016664517189785),(486,2596457943596896401296513328128029),(489,8892375579807966347400),(491,37783433305407043966271513),(492,11363446580123690835988),(493,99516675203221),(500,113643749955258445749608504),(514,16107184253),(522,8560320675682312306834),(523,13872528070708849877033),(525,8892362069009352695944),(537,70125113957525223174865049),(538,16040960230),(540,101166211080339),(543,14020102025498623565884),(545,13134563722822712401961),(546,14020102025498220527661),(548,21270183535850635891957489159732084809),(550,114852675792884723245228092),(555,1032473428561955796012945842181),(558,6789163013784072274069),(559,846786653983331405525146026057),(565,841829755338013664344149499929),(567,9445854489605358289065),(568,1139541013557887149),(569,828761848245551165),(574,1085496718316462281),(576,119311441272952),(579,9187383869000824160409),(580,11400664367031531569212),(583,12544200349122673451028),(584,6789217065776431997076),(585,5050901892044324138672418721046660),(589,792351448025078430859774099512),(591,86321931649171),(598,21270183483852317948311664950535168041),(620,113643749955255695292432425),(621,1744996),(623,1482872),(624,21270183501185594708728575764503871524),(633,7969898764533234868372),(646,1482876),(648,7969822190145161560197),(654,30224768984008544149979140),(655,213862125879372),(656,216056316706820),(657,218255339962372),(658,3088705),(659,220459195646028),(660,26575487006),(661,2454429084098647435464511446089748),(662,765085634516693074348163432468),(663,3481897),(664,3449173),(665,3547417),(668,3252489),(669,12147204125),(670,26105724958),(671,26307051550),(672,3481929),(673,26911031326),(678,11806492700915523772457),(679,38690090736083727416688660),(680,224307486343244),(681,3514649),(682,1040455223880638665),(685,119697676243873786583547933),(688,3350823),(690,12655042961845428879416),(691,1876092),(692,3547433),(697,103367511405016791560798230),(700,3547445),(701,968384431071895671),(702,2596448046423700939173793471332374),(705,11843386222602208739384),(706,3187055),(707,25390246441303525124358148),(708,3252549),(710,3252551),(714,3481969),(715,3514697),(716,127558852591785),(717,216061149134924),(718,217710416576588),(721,14020088511400132444189),(726,933445479859504793384852684860),(727,3121493),(729,2596457943596822537759024623157268),(731,3383639),(737,752181410979061879),(738,8458022326779873953882419053010980),(739,3514721),(740,218256615301124),(742,139103052759068),(743,3449189),(744,3121509),(747,3383655),(748,959359639899807894),(749,109961364316249),(752,3726688208735562776580),(753,123159664599129),(757,24629329950),(760,136904835653801),(761,6789163013784072274053),(762,114852675792889670577651741),(763,959359640101134483),(766,2596457950851595120717244131672120),(772,95119098536089),(774,7969961814928219381896),(775,316949223457684439227477295129),(777,316950433490434824910536146980),(780,1062946280693858461),(781,12080062489),(782,15680218908594258329668),(783,13134590746619634556964),(785,127558852591779),(786,1085478022726000793),(793,11843386222601269084216),(795,127008023060649),(796,13909390023763541131300),(797,10330613577174004998166),(799,1745020),(801,1139541005369638956),(805,1085494516138713224),(806,89070979195029),(808,11806479210457875284000),(815,139100905775148),(818,2596457951153457622729977198247972),(820,136904834613288),(823,2072660),(824,13909421554455739277353),(827,1876052),(835,2596457951153937301130137123430485),(836,2596457951153937301130137123127352),(837,3449141),(838,3911115109376611991556),(840,3416405),(841,3547457),(842,3481957),(845,1697927432289845280),(846,316949224417000717045949988896),(848,3416445),(849,3121473),(850,12544177830023884120084),(851,3514709),(853,8892375579807966347417),(854,9445818463007429754929),(855,12544673261168609632338),(856,544997683224715296),(857,11400632837985580810296),(858,93091014622876103306788909),(859,93091900251239226087456813),(864,2656538334189280370692),(865,2596457942085776020266374278848537),(866,113643639274794002418434104),(867,3449209),(869,963871486468358290),(870,477431043625173022),(871,1040450275608436883),(872,113643749955258444004630584),(873,13872496541112740782136),(876,2629941),(879,38690238323562511285649468),(880,12544330953511867547668),(881,3416421),(882,3088741),(885,13134626772667739963428),(886,6789194545579271938184),(887,101166412488854),(888,14056905430107817787460),(892,2454463747326441660207795185958948),(894,8560329674634894188680),(896,72846340749793457857699976),(897,76473450466227645872185513),(898,11400664364833179500600),(900,9445854489603344892057),(901,13134626775416653520932),(904,2596448046424069941616957513465892),(905,113643749955258444675735608),(906,1153058407294771353),(907,13872496543862190964792),(909,113643749955258444675719224),(911,316949224416928644058480771104),(912,86321730322579),(913,14020102025497213894707),(915,304564685462062108636824903716),(917,1032467685131204872661195202585),(920,2596457950850635799935824353992724),(924,1040450275608436889),(925,1013430327178879174),(926,309521886523464343041457225784),(927,93090424327065744601022489),(928,316949223789788885148257132585),(929,7708197101385844351988185782779940),(930,2596448046423479452127074812575764),(931,1040457422434017446),(932,113643749955250746483474457),(933,118209849376921),(934,113643749955250748094226473),(935,1139539909952176268),(938,77380144848943669944123561),(939,113643491687322366918598712),(940,13872496535615048327224),(941,102761941677051505598177305),(942,15436030071),(944,102762421305910970848714772),(945,89464606297072073175277604),(949,118761685827737),(950,13134568225872584286281),(951,12544200349672563974212),(952,16107184249),(953,118209849376915),(955,299612925157436706940099362845),(956,7969961814927749578888),(957,2454463747326441678226592547356708),(958,1785000614852978234564148115701768),(959,114852675792889672457035836),(965,11363464594522200285204),(966,12349259815),(967,1032480683002407275170045272084),(968,1121528813467541688),(970,9187383881097264046233),(971,267426484283635823224025587732),(973,84629271867924987473240072),(975,38690090871207109870420000),(976,732894659137843769623208861704),(977,4464643543925759844381),(978,9187559540176308601016),(980,21270183483852317948311664950333702164),(981,38690090754112971480793144),(982,9187415407943923081369),(983,103368729025234195102449734),(984,113643749955255696165109847),(986,8117414164280441512084),(987,13872514559910437724247),(992,127005204226211),(995,2596457951153937301121339956363320),(996,113643749955258445749223465),(997,113643639274794003491913769),(999,77380144830936419401334960),(1007,8892375604548789969060),(1009,65289410679062857581273236),(1011,131950053400697),(1012,113643491687314119574618153),(1014,13134568226422339821604),(1018,14647169687227289714692),(1019,32040260867454665727688722),(1021,93090424327065744601137177),(1022,97018510885593555963060265),(1023,12544200349672429223955),(1026,9445872508950931800237),(1028,108203214751036998446268454),(1030,107598235323386772274618404),(1031,124825944802264998271008838),(1032,8117346601489333903500),(1036,36264825269981265463183259767767128732610485977092),(1037,122060220711059),(1038,128654404575399),(1040,12544222869320035377172),(1041,13134590746069945851940),(1043,973128469445687188618243383332),(1044,12544213862120780636180),(1045,84628312650745602659000340),(1046,2072676),(1047,12544182333624451440660),(1049,141304223629408),(1050,99516675235989),(1052,3911115109377887330308),(1053,886400735498763035597200547881),(1058,106390194929469984315006999),(1059,2596448046424069747937433518227476),(1060,11806492730052850417705),(1061,77380144776859680579960904),(1063,7221379650771432515789579843346473),(1066,2596428229408179838537809418027033),(1067,99516943638678),(1069,93091014604860055328292869),(1073,103367511432038939215175750),(1075,871548477452536443167740338208),(1077,13134969048988400787554),(1078,25389988015727166691123218),(1079,316950433453518819314602049624),(1086,7708078259142072923930206574772253),(1087,136904701427881),(1088,1950129011422593072),(1089,6247130727656345772869639519543300),(1091,7424094809293786924120153528803364),(1092,13134635782615975370820),(1093,3911146645022921293870),(1095,14020102025497146785821),(1096,8117540287062857719961),(1097,1769961385082691605),(1098,1765463836863447070),(1099,13872528070709252390953),(1100,7708197101385844351988185782845500),(1101,1085496718383702182),(1102,7221300421399992323735570958688292),(1104,1085494515131949192),(1105,8892371071810292359304),(1106,1693419986855059512),(1107,794796195311950220212855808020),(1108,13909331477518141374500),(1109,7708078259142072923932405799493677),(1110,4612231007312170688537),(1111,118211795796121),(1112,299614134341569300789526421540),(1113,7221379650771543236786418746949652),(1114,14020102025498220863548),(1115,11806492730052850393129),(1117,11806492700915322322969),(1118,1040457421292904614),(1120,102762421305909871135760404),(1121,16911933493),(1122,4612122914324245553177),(1123,2039932),(1125,129205234147482),(1126,4381456082568430915963916080717860),(1128,6711386165),(1129,8117346604238918361236),(1130,127008023060633),(1131,13872514559911377305656),(1132,387334858734755858),(1133,8458527403595487221965543755251732),(1135,9445872508951938695356),(1136,8117553784115428565132),(1137,7221379654700699738004498948890644),(1140,12544200349672429264915),(1141,51177732276707787242508639621372739604),(1142,1032480683002335199981673553940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1798905,get4 s1798905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1798905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa940e38021090d 0x196433487950f4a 0x5ec12c826b005e 0x1c14982030962) (w 0xbe020865b0012 0x9a402f876b0cb9 0xbc012803f0cb2 0x19cc10184b10cda)) (q (w 0x196c00480070526 0x196c00480d10082 0x2e404d8168800f 0x225c30286930752) (w 0x198c0f3850b0ce6 0x72c43640098c82 0x1bac3bd81d70392 0x230c25e866d0276))) (q (q (w 0xb3405f80ed0972 0x17ec37183f1000e 0x19cc44b86050af2 0x19f433181e70a16) (w 0x225c30286930752 0x19f4331850b0ce6 0x10400485e303ce 0x2633e8641000e)) (q (w 0xbe04d80b90191 0x22a02fc18b1185 0x75c12081c90396 0x19b409d87410ef6) (w 0x2fc32c8407097a 0x18142bc80ed059a 0x178c26985fb0dc6 0x198c33e850b03ce)))) (q (q (q (w 0x66a04ec00700be 0xf140e481cb002a 0x1dec0eb80bb878e 0x19b41fe813b0e82) (w 0x17c04e826d097a 0x18142fd85790dc6 0x10401785e309a6 0x142c0f38007059a)) (q (w 0x1d32017c67d0cc6 0x1ce432c84070d36 0x84c089850b03ce 0x3242f1879e8193) (w 0x142c0f381130426 0xdc41ca40c98cc6 0x165c13b823705d2 0xc6c203874d0c06))) (q (q (w 0x22bc32c825b05f2 0x198c28580b90e72 0x2ec0e740d98136 0xff409d874103ae) (w 0x15e437184bd0cda 0x134c13686050bf6 0x9406c85e3013a 0x324318805f005e)) (q (w 0x10433e850b0012 0x79c00382cd0cc6 0x1c32984b30c82 0x22a004c0070982) (w 0x73c1ea80130242 0x12ac25382cb0e8a 0x9741a080ab05e2 0x16dc28580bf07de))))) (q (q (q (q (w 0x18142bc85f90bae 0x1962009c1eb114a 0x19742f1801309e6 0x7fc1668673033e) (w 0x3b426086530cc6 0x1f0400540138136 0x22ac3238065006a 0x22f433684b90cfe)) (q (w 0x15e4350849b04ce 0x229430285fb0d26 0x3e42ec865d016a 0x26c02f801302ea) (w 0x19f40f586630a16 0x1c00484c10ca6 0xfbc34e40138082 0x7ac28586590636))) (q (q (w 0x130432982130226 0x1bbc142402f8ce6 0x17e0ff80b901b6 0x51c0054065807e) (w 0xa0c0c782530c8e 0x38405a80570512 0x130432981ff01ba 0x4ac376409d807e)) (q (w 0x24404f81d70016 0x15e4371809d00de 0x1c7c30285fb035e 0x19742f1826b114a) (w 0x19cc017803f00ca 0x19f40f5850b03fe 0x18c410986630226 0x2426086530026)))) (q (q (q (w 0x2292017c041000e 0xbc07c865d0d36 0x4c31881130426 0x198c33e850b03d6) (w 0x1c00484c10ca6 0x1e00384b30082 0x263ac823d0c71 0x1872009c245078d)) (q (w 0xf2a017c5b10942 0x10612187ab0546 0x19610887fd04e1 0x27604680b70e41) (w 0x4a01bc037067d 0x841434013827a 0x232c14c4021854a 0xc3c1a740bb81ca))) (q (q (w 0x36611488048193 0x171206ec0790ffd 0xdfa071c31107f6 0x5440ed40ed82a2) (w 0x18c4076864681eb 0x3b61028219042e 0x3e635b84530911 0xb2088c0990921)) (q (w 0x72c23585210a6e 0x302089c4ab0392 0x236a056c02d015a 0x12940ea40c18416) (w 0x4a61b988e08243 0x4d411686d90f15 0x91a096c1e9036e 0xd5441c41358b12)))))) (q (q (q (q (q (w 0x4f610588ed03a2 0x1b320a4c1c50c31 0x87c0ed414d888a 0x5660af81a6829f) (w 0xb6a0afc0e50099 0x13c20b4c2c3060a 0xc0c22f417186aa 0xc5426741778586)) (q (w 0x5f610c85f482f3 0x20220c3c1510221 0x5f20c5c5d70f1a 0x10fc09e417d8d46) (w 0xdec05d413d8d42 0x10c408418d86de 0x65e0858528831f 0x1d820cac3870329))) (q (q (w 0x42c29f419b8606 0x1cc03f85e0833f 0x8f41fb88b30786 0x1e442374073862e) (w 0x1fe21185150402 0x9742db87af0315 0x62e16187610b56 0x61a0d3c31909a5)) (q (w 0x2ac2b94187840a 0x20ac41486cc838b 0x7860e4888283ab 0x12ac0f0801705b9) (w 0x18142bc87450e7e 0xc6426985fb0d22 0xa7415a41e18102 0x7420f6c48b091a)))) (q (q (q (w 0x8a603c821f8396 0x1e8a11ac4a705bd 0x7a446242398066 0x8fe10c85a283d3) (w 0x2ea120c3210e71 0x142c20b40bb8442 0x9260fe82fc848f 0x5da125c095093d)) (q (w 0x89409441778992 0x636110818c8253 0xee20eec4c503b9 0x141c0584257865a) (w 0x96601987448163 0x234a137c0330ef5 0x8841a94271814e 0x1960f3806484ef))) (q (q (w 0x3b213cc21d0799 0x86c07c40ed841e 0x9fe27f868681f3 0x322096c2110259) (w 0x85c0a640c987fe 0xa160198818829b 0x95a001c49d0005 0x7c430742578832)) (q (w 0xa960f787408527 0xa9a157c21b1155 0xf9413942a787f6 0xac618785c484e7) (w 0xa0a6c1b10299 0xd9403940038586 0x1ce22383170892 0x17b2091c12303c5))))) (q (q (q (q (w 0x174427842b38ac2 0xad61f383b1078e 0x16619e8059000d 0xbb2165c09f0a21) (w 0x2a164c3450592 0x29407f4095812a 0xa1c0298280814b 0x4ec3c5405384a2)) (q (w 0x4b40d886c081ff 0x1df4063822d015e 0x31e40785f8815f 0x962096c03f0e01) (w 0x1a440d8c2dd0956 0xc5411e84d10bf6 0x21c1ec422d87f6 0xfec18584ce850f))) (q (q (w 0x814212812c85a3 0x17240988348825b 0x4fc0eb41318a46 0xb4e098813f8112) (w 0x10ec32183fd01e1 0xb9628980d885bf 0x63a07ec04301f9 0xdf417240938126)) (q (w 0x5c62738170831f 0x13d2172c3650899 0x22d4366836508a2 0x131c2be42ed82e2) (w 0xd9422a84f485e3 0x131c2b2886285e7 0x10fc17286cc85f3 0xcd60b8868c85fb)))) (q (q (q (w 0x5c410a861105f9 0x1a84172813c85fb 0xbf209cc57f0272 0x19ca17ec6110a0a) (w 0x1084132857506b6 0x77c07f82bd068e 0x145433681890c82 0xc9c04082cd0962)) (q (w 0x128c25383a68313 0x219c360801105ba 0x208406683910746 0xb216ec5430b82) (w 0xe440c988670002 0x14e4066882105ba 0x15ac2a185c10a52 0x4dc0c040018096))) (q (q (w 0xb1416d404b87f2 0x64e458826e819b 0x1b94471426f8282 0x19e2162c3fb09aa) (w 0x5c40a642dd831e 0x1a4c350822f05e6 0xb940b88312829b 0x126410485808627)) (q (w 0x82608a83d70462 0x8c4117810b0625 0x100c319822e8627 0xc641044327837a) (w 0x141442442098a02 0x24e0c68092866f 0x17ec34986a10625 0x42c0f0418d8c0a))))))) (q (q (q (q (q (q (w 0x153c45381b50462 0xcfe28481a683c3 0x69a0bec17d0461 0x2ba1a0c2310a4a) (w 0x12640be40af848a 0x5f608785010682 0xbb21a4c2c10ea9 0x1a4c350822f0356)) (q (w 0x17e430285fb0bae 0xf8c1a081a70216 0x9d21a7c4c50762 0x16342d282630572) (w 0x165c45a859d0a3e 0x17ec30183650d42 0xfec3a486df0b5a 0xc4a131c209047a))) (q (q (w 0x17542e786930c22 0x1dfc2d780728573 0x1b7c1e184a1094e 0x1ce18b823d07ee) (w 0xc4e08a850b0681 0x15ca0f0c50903c1 0xbe218bc58d04c2 0x16342df8261071e)) (q (w 0x20bc0cd859d0b36 0x134c2fd86910586 0x62c32c42f9898e 0x80403f87910ce6) (w 0x12d432980810066 0x654247407f860e 0x96c2db86a710c6 0xaf41a3856f0aee)))) (q (q (q (w 0x19040ef80ff0672 0xc1c258866d00fe 0xcc04081890cba 0xb3428a84b50ca6) (w 0x19fc0f4865280ff 0x198c0c4c4af096a 0x215203fc67d00fe 0x19e420283370272)) (q (w 0x111c03941398102 0xbf4345888280e7 0x22ec117810b036a 0xf0c121813d0afe) (w 0xec41f081330286 0x12d432980810c3e 0xae4258866d088e 0x19f4257867f080a))) (q (q (w 0x58a09ec07f0cf2 0x1408d80c504ee 0x1ac17a80670d96 0x4f433981750c6e) (w 0x80403986590cd2 0x101409c82b90c82 0x19fc329866d0cc6 0x12bc25a84b10312)) (q (w 0x2fc33e807f0cf2 0x17ec085814c800b 0xc6426983410c0a 0xbb2033c0050a02) (w 0x8c4117810b0366 0x18142fd86930d42 0x140418c83fd09ae 0x2bc3524073800a))))) (q (q (q (q (w 0x11f402d407f8cba 0x197413186590aaa 0x1240b888b505f2 0x42c0a882270d42) (w 0x134c1a086470bf6 0x824331831900ce 0x19cc242817d0c62 0x19040028501069e)) (q (w 0x12625f866d00e6 0x98c02dc6370cb1 0x19cc18c84c70cba 0x19040028501069e) (w 0x7ec0ed40af80e6 0x191c0378151044e 0x190405780670092 0x18c425f866d00e6))) (q (q (w 0x126242800502fa 0x10c110815701f5 0x6bc323810708ca 0x153c0338341069a) (w 0x130c01980810d86 0x132c16680490ca6 0x5f431885010632 0x16a024c0050cfe)) (q (w 0x135c3ae865d0802 0x634320833f0da6 0x14040248679064e 0x12600283190cfe) (w 0xe1c431825b0b31 0xaf408d83ab1096 0xfec32086730cb2 0x13541ef83fd07c6)))) (q (q (q (w 0x15bc10585b70bf6 0x63c32381410e7e 0x12dc336831906fa 0x144c25d86530066) (w 0x1cac2fd405b8cc6 0xc641fd823d09aa 0x18dc03f40678066 0x17ec26a83e30ce6)) (q (w 0x82c2a986a70b02 0x50439f85770d16 0xc6421287030c8e 0x16c318810f0102) (w 0x19b40338659057a 0xcc1898663096e 0x1402484bb0ca6 0xff435980fe80b7))) (q (q (w 0x78433c40678066 0x204033864100b6 0x12dc329866d0066 0x1418c80490976) (w 0x7dc26f861a800b 0x8a002c0050093 0x2362018c03102a6 0x11042cd405b908a)) (q (w 0x148c29e812f0716 0x16a42d385a50486 0xa4167829b05b2 0x45435883ad02fe) (w 0x6cc18c835d11d2 0x66c007802c8053 0x14fc0008535104e 0x2b2000c8210a7a)))))) (q (q (q (q (q (w 0x21ac011400f8266 0x68421d805110de 0xa643718199034a 0x39c1a6837b0bf6) (w 0xff407b827109ae 0x19b40fd86410236 0x11c05184bf03b6 0x29c049800b02ba)) (q (w 0xb60fd80f48047 0x128c44985a70535 0x1e3c276812f109e 0x1ac41fe835d0a02) (w 0x1b8c3488319022a 0x16c06540518d42 0x11440ea888b0052 0xeb40d980510882))) (q (q (w 0x115c2e381f311d2 0x1a4c29986910dc6 0x135c30285fb0c06 0x19b4016864107fa) (w 0x4541ae8835097e 0x191c05380230cc6 0x141078501042e 0x8e28684df0632)) (q (w 0x14011853b0c61 0x194c25788c28047 0x1fd2014c0050046 0x1d3c238402d8286) (w 0x394005815305ce 0x173408d80fb0252 0x18c402180a70cc6 0x443ad40518382)))) (q (q (q (w 0x74c33684ab0226 0x1904040812b02aa 0x4122800e8023 0x22cc16281b511d6) (w 0x11a4336867907ea 0x4430c843b08da 0x70404082330f36 0x15e434985f90a16)) (q (w 0x171c2fd86e30d22 0x1814299863b0c06 0xa433e83190e2e 0x190431880510066) (w 0x230c10982110c8e 0x1410780230ca6 0x83c3208051022a 0x84432382131186))) (q (q (w 0x600280230ca6 0x142c28482dd0cc5 0x65c3b181ec801f 0x6f40e985c90b52) (w 0x3ac1fa84570d62 0x63c46886790276 0x17ec18c80810cc6 0x18042ca85690af2)) (q (w 0x401981a70c0a 0x191c014867d001e 0x230c10986310422 0x4600280230ca6) (w 0x3f425b801d02c1 0x5241498157069a 0x6bc33c82df02fe 0x4540f986b10f36))))) (q (q (q (q (w 0x15e429980430022 0x3c0d386050d26 0x19f418c800102f6 0x18c432380a70052) (w 0x230c04082130422 0x83c01186530066 0x1f7a000c049000a 0x16212815504a2)) (q (w 0x181434981150ca1 0x8e2f584788023 0x1a014c13b0309 0x114c3a14049823a) (w 0x1b1c11f86c480a3 0x16e2bf85810d42 0x1342025c1b90095 0xfe42e786c7017a))) (q (q (w 0x7c4054868880cf 0x1342039c03307ea 0x1fe01983f503e2 0x20630982ad0241) (w 0x24e1fa84fd09a1 0x1ce22384fd00e5 0x28e32d80010c51 0x13b2056c3e30e21)) (q (w 0x13b2057c4e50882 0x108403140bd8de2 0x80c19784e3081e 0x2a4254866480c7) (w 0xfd413740a989c2 0x1a61088068818b 0xbea065c4210e11 0x1cec00340b7816e)))) (q (q (q (w 0x5c42ce40e58066 0x17a075c44505e6 0xf1202fc03f0646 0x8a419a40f590de) (w 0x1c6038821e81ef 0x14207dc1fd01b5 0x14635086e3026e 0x29207ec4470151)) (q (w 0x4436240a5808e 0x16c0584011863a 0x114c44c405b863a 0x136073804c81ff) (w 0x109424a84350691 0xcb4306410b8582 0x486016859c8227 0x75a094c13101d5))) (q (q (w 0x4c604481b1002e 0x4e630286930375 0x1fb209ec3990a31 0x52635a81410896) (w 0x17ea0a6c15f0015 0x1a3446b835911da 0x1e2c0e48143077e 0x1404019807103a2)) (q (w 0x54603d844108a2 0x1e42bc86a10251 0x96430285fb0112 0xacc23d408989a6) (w 0x55e019884682a7 0xb6203ec07d10b5 0x140c1ae8449005e 0x19ca017c23d061e)))))))) (q (q (q (q (q (q (q (w 0xf3c134415f881e 0x58e1e7842a82c3 0x19ca0bec3cf04d5 0x102c339417f8822) (w 0x62e20c86728313 0x19ca0c6c40d0ce5 0x5d4339418f8826 0x656132867282eb)) (q (w 0x19ca0b9c1730ce5 0x1b3c33941978e8e 0x68637e86728333 0x19ca0d2c89b0ce5) (w 0x228433941af88fa 0x1ae03586728363 0x19ca0d9c87f0ce5 0x2cc33941b591aa))) (q (q (w 0x6ee10386728167 0x19ca0e9c2570ce5 0xf3c15d41d58c46 0x786325867283bf) (w 0x19ca0f4c27d0ce5 0x52c33941ed8482 0x7ce45186728297 0x2f2085c3cf0215)) (q (w 0x111c01784a3094e 0xd7428183f7047a 0x140410a8258805f 0x7de28084d2817b) (w 0x1f427381330289 0x1c8c27884f5039e 0x1f645a8071055e 0x1d5a0a2c32105ed)))) (q (q (q (w 0xc442fe41fb8616 0xfa2103c4ff06ba 0x4e601981eb0272 0x22020a4c2110291) (w 0xaac06042098422 0x30630285790bf6 0x1a210fc5090f91 0x7ac01983e30e0a)) (q (w 0x17c0b088ae844f 0x16dc1ce885680bf 0x135437c85f902ca 0x1d2211fc4c7060a) (w 0x3bc1174241880e 0x1a4430286930466 0xd9c27a40ef8bf6 0xcc0444233843a))) (q (q (w 0xf8c05440898436 0x94610d84530282 0x156c00b83670269 0xf0c1e284f506d2) (w 0x17ec25086e30d42 0xfd427e84d10d12 0x128445484ce826b 0x54434442578932)) (q (w 0x1f414f858684c7 0x1b8c35083c300e2 0x50c09984a10af2 0x1cc34486050bf6) (w 0x4019821500fe 0x10ca03ec3f5088e 0x2340934265884a 0x4ec0544269816a))))) (q (q (q (q (w 0x18a2135c44707f2 0x484148426f915a 0x4610a80108243 0x18a4331803303d6) (w 0x18a213ec033000e 0x19ba148c033000e 0x19fc14882938002 0x230c135427d84fa)) (q (w 0xb9c005426b8cfe 0x4ec1f380a88523 0xaae259867c8537 0xcc003827d0146) (w 0x460198010800f 0x198a003c513000d 0xcf4331427d8662 0xace1ba8662855b))) (q (q (w 0x198a15cc3330cc5 0xdf433142bb8a2a 0x46e08d8662858b 0x198a08cc1190cc5) (w 0xde433142cf86ee 0xaf615e866285bb 0x198a15fc2bf0cc5 0xc9433142df8676)) (q (w 0xbce194866285db 0x198a17ac36d0cc5 0x47433142f78726 0xbe61d78662823b) (w 0x146a17dc3990729 0x13240fd42fd8732 0x31622580c483f7 0x4d2116c0330459)))) (q (q (q (w 0xaf424b4135888e 0x6bc1268280860f 0xaf413e82f7032a 0x9060fc8240849b) (w 0xcb401d82bf0511 0x654176828085ef 0xc3e0fa88d68503 0xc4e27a812b08e5)) (q (w 0x196a192c2bf0505 0x77c26a43278002 0x932194c4cb07e2 0x8ac329424d82fe) (w 0x512198c3190066 0x19e40a2c195049a 0x2fc126c5db0cba 0xcc43e5830d063a))) (q (q (w 0x77c46b433183f2 0x132c32d833107e2 0x170a198c31903f2 0x65c140819904aa) (w 0x624263865d05da 0x19e43f384d88313 0x6220cbc1f90662 0xff432c866d057a)) (q (w 0x140426b824109a6 0x65c0fc83310652 0x654029866c8313 0xf7c1fe86590642) (w 0x131c26b82410cba 0xc9c0c486c509fe 0x14e0fc83310652 0x36c00c808f0b85)))))) (q (q (q (q (q (w 0x660fe874b0172 0x19620c4c34b05f5 0x131c32e857b048e 0x134a0cbc0530c52) (w 0x28406d419983ea 0x225c0f281ef0ca6 0x196432d865d036a 0xbfc18d83110612)) (q (w 0x18a427f81970332 0x28407d419780a6 0x7d446b80330ca6 0xc2c18a865d0cb6) (w 0xbfc02986290cb2 0x1974263830e8143 0x284029862903da 0x2840ef830e8143))) (q (q (w 0x28633683fd0996 0xcc329811d0031 0x196c182865d061e 0x14c31482ff0142) (w 0x28633683fd032e 0x3ee28081f509ad 0x194c32e82f30031 0x3ea00cc033098e)) (q (w 0x28633683fd0142 0xc3c00cc11d0031 0x3ee0298629032e 0xc1432e819505ed) (w 0x14040cc84bd0cb6 0xf7c1f884070cb2 0x65c050801901f6 0xc1a050c0530c52)))) (q (q (q (w 0x7f408840fb884a 0x6660b2874a832f 0x382085c1c70215 0xaf414141e58232) (w 0x7ec12e80c683db 0x2d40a540c787de 0x1ab40c2414b8376 0xa2414c80250552)) (q (w 0x65407281af0502 0x196432e82bd02fe 0x19bc17f8315060a 0xcc2b185fb09aa) (w 0x4ec01e82930c52 0x212a072c4b70cda 0xa1c31885cd0232 0x12e432d8315060a))) (q (q (w 0x82c09d82930c52 0x12dc33681eb01ca 0x13ec28585010cfe 0x10ec1088192835f) (w 0x89400784f90c8e 0x13ec0f586310b9a 0x3e280867f0a16 0x3c0ddc2870cdd)) (q (w 0x39410581af001f 0x7ac25b866d0276 0x142c280867f007a 0x3c33f40e589f6) (w 0x135430285790a02 0xf4416803303d6 0x20b2007c5010cfe 0x19fc00781af8276))))) (q (q (q (q (w 0x14042b3400f8a02 0xa142c2888683f3 0xaa0fdc5df0bba 0xf4423c85e70a72) (w 0x5ac012828304b6 0x11640db8181030a 0x4c11b82a103f6 0x14bc34a870b0dd6)) (q (w 0x15bc2ba842d0bae 0xbd404382870532 0x142c01982dd0b9a 0xec4280867f0526) (w 0x5ae0f580090cb2 0xaf40b580491095 0xcc00483050cb2 0x1214149862903d6))) (q (q (w 0x3c0d782ff007a 0x13ec28585010cfe 0x19bc07281f90cda 0x662004c5010cfe) (w 0x172c2eb83d503fe 0x96c0ca86eb0762 0xfc1458289046e 0x196432e82bd084a)) (q (w 0x418a83050c52 0x142c01984b90cb6 0x2432085010cfe 0x1f3a007c4cd05fe) (w 0xc5433740e5838e 0x70c23480fb0cb2 0x19b400781410c8e 0x140433f850b03f2)))) (q (q (q (w 0x3e004864109f6 0x3920b5c0330091 0x10940b582f905ea 0x21c17040e5857a) (w 0x22720b5c34d0b9a 0x13e20c0c1410422 0x60432384690446 0x15e434886e302d6)) (q (w 0x8f426a86050bf6 0x12e432d803307f6 0x142c280867f001e 0x392007c1eb09f6) (w 0x18a4007865905be 0x13ec25c865b0002 0x1904280867f0a16 0x140433f882d0012))) (q (q (w 0x73c04481208013 0x13d439184e50542 0x1a840b887c70b5a 0x18142bc82290bf6) (w 0x9c2007c03309a6 0x3ac32380a70c9a 0x431482590b92 0x17ec34881310d42)) (q (w 0xcc26986050af2 0x9c4323408983d6 0x224037812901cb 0xd341b386310232) (w 0x230c1148131001e 0x1a4435084b70cfe 0x134c30285fb0af2 0x2424281eb0066))))))) (q (q (q (q (q (q (w 0x2a044c0010c52 0xc34314409d813a 0x8a41694129807e 0x5c00a81d682d7) (w 0x5d43a5865c802b 0x19f410284c5098e 0x5d40d24017896a 0x14042864181831e)) (q (w 0x130432d8179030b 0x19f425f866d07f6 0x191a0bcc017096a 0xd9c318818701fe) (w 0x8f428080ed0b5a 0xc5425f866d07f6 0x12d433e84c10cb6 0x14342fd86a10dc6))) (q (q (w 0xd9c28640ed82f2 0x5e6260865b01ff 0x1bc32e832d0ef1 0x5e416c82e10586) (w 0xfc260865b040a 0x191c229850c82f3 0x61e25f866d030e 0x5e60c381790c61)) (q (w 0xec4095818b0341 0x12fc33683c30796 0x614267418b807e 0x5e40c586e30bf6) (w 0x196400b84b50cfa 0x1dbc32e417981da 0x61616f832d06ba 0xf7c01f820507a5)))) (q (q (q (w 0x12fc33683f50cf2 0x3820c5c4b50cfa 0x5cc1ed818f8092 0x19f41f180170316) (w 0xfc25f866d096a 0x6142864173840a 0x130432d817902e6 0x19e20bcc0ed0cb2)) (q (w 0xfd40c2c3e303c2 0x19f425f866d040a 0x3b432c803f096a 0x95c095814e8317) (w 0x12ec33f84ff04fe 0x19b41028099030e 0x19f4260865b097e 0x3d20a7c017096a))) (q (q (w 0x4b433c40f58626 0x3d422984470c8e 0x1edc2fd86e30d42 0x12fc336820509fe) (w 0x18c41af84b50cfa 0x3d6260865b029e 0x1432096c04901ad 0xd7c0b4806f01ea)) (q (w 0x19740c5814f0c62 0x130432d82df065a 0x3b432c84b50cfa 0x44e024811281eb) (w 0xb6c08f82c70d19 0x33603783db019a 0x1a840578187831e 0x19fc27f84cf0bf6))))) (q (q (q (q (w 0x53c318835f0976 0x5c25a867d040a 0x5e41228243007e 0x130432d84bf0cda) (w 0x3b432c80f502e6 0x109415e828a829f 0xfc102818e8317 0x5c076865901ea)) (q (w 0x197400181d2832b 0x5a416d811f0766 0x65403783db019a 0x19f426785f90bae) (w 0x9141218017096a 0x130432d84bf0cda 0x53c0c5867902e6 0xfc0bc823701ea))) (q (q (w 0x19f2001c0ed0cb2 0x33633c84b50a12 0xa08fc09903c9 0x33408f863101fe) (w 0x8dc07a814f0316 0x130432d820502f2 0xe0768659007e 0xf0c09583b10341)) (q (w 0x3d6212803f0796 0x3d421d81c701f5 0x12fc336818b046e 0x3342858173007e) (w 0x19f40b984cf09f6 0x19f2066c017096a 0x61207ac4b50a16 0x197407a84cf0f62)))) (q (q (q (w 0x17ec06682df065a 0xc2d886910d2a 0x19f425f866d040a 0x196401f8017096a) (w 0x814089400381da 0x3b432c803f002e 0x196c00183050cba 0xe25a867d0982)) (q (w 0x18c200bc02f0cd1 0x4115402f859e 0xe0018629019b 0x13bc218842f018d) (w 0x243b840c789ca 0x3b61fa80fc8013 0x197411b81290515 0xbfc0a283c9057a))) (q (q (w 0x134c32d84a106c6 0x17ec11984ef09ea 0x1a2c10586950c22 0x3b433c80330aea) (w 0xff432083df03ba 0x87405483fb0cb2 0x18a401f81b081eb 0x196407a81d700f6)) (q (w 0x7741fe83fb0c82 0x87407686790152 0x78401f865881eb 0x13440ff83e307f6) (w 0x184403d86c70c52 0x19e4019887d03ae 0x7ca07dc21d01da 0x93207ec1c3007e)))))) (q (q (q (q (q (w 0x3f4314826f061a 0x134c1f183fb0cb2 0x3ec10585fb09a2 0x87407686790066) (w 0x3b607a84530c8e 0x17ec29683bd09a1 0x21c1b388ed03ae 0x19b207dc21d0066)) (q (w 0x64420d812b10fa 0x70c212803f03fe 0x18142bc80090c8e 0x7ac46b85fb0d42) (w 0x98c33640fd8066 0x196c0e88005094a 0x3f4314800100f6 0xcc46b86050af2))) (q (q (w 0x240f582130c8e 0x1a840a884ee81fb 0x18142fd84a50af2 0x197418684d3017a) (w 0x84c019805b028a 0x196c03d800903d6 0x19b41f1863f0002 0x16000865b000a)) (q (w 0x16e0a0845301e9 0xf8c314803f0341 0x67407e8425000a 0x4ec320812b0cfe) (w 0xf0c03a87f6800b 0x139427386e302ae 0x1a242fd84a50942 0x87401983fb11ae)))) (q (q (q (w 0x1433c40fd83d6 0x4cc07e8659026a 0x19fc10e803301ea 0x55a002c00903d6) (w 0x223c09081cb00ea 0xefc46b85fb0d42 0x111c0f5821d0066 0x21f207ac4510882)) (q (w 0x18142fd85790d42 0x284076864081fb 0x3d407d865b01fa 0x2402d8647000a) (w 0x161a002c67f03d6 0x8cc03a829f0fee 0x1a840ab83c309ea 0x128427284e70dc6))) (q (q (w 0x134434485fb094a 0x1202dc21d0066 0x1c17e400589d2 0x3b6085818080eb) (w 0x6dc1fe802b0051 0x148429b80ed0c82 0x4fc33c81c90cb2 0x84406286b501c6)) (q (w 0x15a42bc80010282 0x17ec34880dd0c0a 0x2401981eb0e36 0x189432c40298622) (w 0x37600086290192 0x70c05380bb0521 0x237c1a680290c8e 0x116c14b8295044a))))) (q (q (q (q (w 0x38e1b983828177 0x64c1ef812501a9 0x20740e3882d0282 0x39c026820d012e) (w 0xa640f5831101d2 0x12bc21d84670cfa 0x196c000862909f2 0x191c10882250972)) (q (w 0x194c00380e301b2 0x15e407840d58976 0x1354026860500de 0xc440f783fd0532) (w 0x196c33e843b08ce 0x89425c84af09f2 0x194c01984b70cda 0x190206cc0e30976))) (q (q (w 0x194a06ac0d901aa 0xbe206cc00303d6 0x18a2073c11905be 0xaf407380e98526) (w 0x237a06ac0e301aa 0x1902073c0d5044a 0x19f206cc1ef01b2 0x196c257866d0176)) (q (w 0x39c1c082c5096e 0x196406a80030ca6 0x191c06e85fa81db 0x19f401483110e2e) (w 0x12dc32d84af0cda 0x79c1a68381058a 0x196406a803301ce 0x194a014c0ed0c82)))) (q (q (q (w 0xa601480d58976 0x12bc33e80d9054d 0x50401984b90cb6 0x118c234866d0c8e) (w 0x12ec32980290876 0x36606c810081bb 0x1902073c4bb0ca6 0x19b42fd80c90176)) (q (w 0x38c16284b70e36 0x89425c84f90cb6 0x37401980290012 0x12ec329810101ce) (w 0xa400380d48053 0x2a60a080a88053 0x21412282350025 0x2a622980a8810b))) (q (q (w 0x196c15c82cf1121 0x133a05dc237047a 0xb7c3f140c98636 0x9f415e82f881ab) (w 0x16e07a805a81bb 0x38e188835d001d 0x15e4350816b01d5 0x16a073c6050bf6)) (q (w 0x15e443e81430266 0x7ac01984d10c0a 0x3ae0be814a80b7 0x3b61d883e51019) (w 0x1472078c3ef0cb1 0x147207ac1c90262 0x744098822d0392 0x196c3188213050e))))))))) (q (q (q (q (q (q (q (q (w 0x23417f85790d22 0x18142fd806f0122 0x12426880d701be 0x7fc0bd819d0012) (w 0xe405a805d03d6 0x8e4044867880bb 0x196c318866d0272 0x24404682ff044e)) (q (w 0x12406b80df00de 0x17426280090c8e 0x3c426281ff0072 0x49a02ec0b50cb2) (w 0x1172046c62d0c9a 0x35c31881ff0172 0x1bbc04680330092 0x2360ff80b90072))) (q (q (w 0xc04682130ca5 0x1b40c4881a811b 0x7fc06d82f30172 0xe408e80de80db) (w 0x197405c81ff05e6 0x7fc01c80de8123 0x44a07dc65d0172 0x17c433e80fd898a)) (q (w 0x6443a5817502c2 0x197406d80d3003a 0x1dac07d805503fe 0x16cc32d401d8cba) (w 0x4ac11b867f0ca6 0x121c3d684af09f6 0x244046867d0e2a 0x17c02b806f00aa)))) (q (q (q (w 0x9243a5817502c2 0x2c07d80db01a6 0x740ff80b90dde 0x34c0b080fd0cba) (w 0x1d2c0ba80fb01b6 0x2a02bc65d03fe 0x1bbc00e8057016e 0x760ff865d0172)) (q (w 0x194a02bc65d0902 0x18c404882390006 0x74191865b00ae 0x2e40ff85f30cba) (w 0x7fc377800b0cba 0x194a02bc65d0172 0x23c0ba832d00ba 0x15c0ff877300da))) (q (q (w 0xcbc33e865d003a 0x1d2a02bc65d003a 0xcb402b816102ea 0x15e0ff865d003a) (w 0x154202ec59b1129 0x160c118405f8ac2 0x13e0fe804e80db 0x7f4067812307b5)) (q (w 0xac41ae850c811b 0x19f41fe82470bf6 0x9408e80d6811f 0x2de0f181650306) (w 0x40c28084eb0461 0x16f403b838f06d6 0x166c293868d0b7e 0xbbc1958345004e))))) (q (q (q (q (w 0xecc05b80ab016a 0xb641e382a3076a 0x1a4c2b486910dc6 0x18142fd82c30b6e) (w 0x1fa4153865d0bf2 0x7f4047801905e6 0x7d418a852b00de 0x19f411e812b07fa)) (q (w 0xcac012818e804f 0x131c3f486050ad2 0x36c027865d016a 0x8f4295806f004e) (w 0xff40fa81fd062a 0x19e2013c12b0cfa 0x9840bf858b104e 0xb0414140778cb2))) (q (q (w 0x1dc0568163046e 0x15cc1c4825b0042 0x197401284c705e2 0x2ac05a80b90656) (w 0x196409583bb059a 0x15a42fc85b7004e 0x135c2fd86e30c0a 0x7d418883fd0a16)) (q (w 0x2de32084b50cfa 0x77c01d804901bd 0x13a069c4b503fa 0x2dc06981e907b6) (w 0x12d4013865903fa 0x76402740b78c82 0x58c11b81ec809f 0x61a069c3bb0dd6)))) (q (q (q (w 0xa341478357010a 0x8431880d300ee 0xcac12d8025023e 0x15a434886e30ae6) (w 0x17e430285fb0b6e 0x2e432e830509aa 0x6402780ab016a 0xb340fa81fd016e)) (q (w 0x4ac33e83fd0776 0x190425a80270cb2 0x2ac18b859c804b 0x12411f80d70712) (w 0x131c0fe81bd1046 0x1b8c02085f90b6e 0x142c0fa84d70bf6 0x110c323404987fa))) (q (q (w 0x162c005859b02ba 0xe2412d826103aa 0x2ac05a82f10ae6 0x1042fc85b7098e) (w 0xff426b85fb0dc6 0x19e40bf812d0256 0x4ac0fa81fd0092 0xec263850b0cb2)) (q (w 0x197416f82ff011a 0x4b2024c659065a 0x20ea027c1fd03b2 0x14d42cd853d085e) (w 0xe341c4802b0a6e 0x2ac05a82f10656 0x1c2c009803b009e 0x1b8c02080490762)))))) (q (q (q (q (q (w 0x18142fd85d70ad2 0x197426b84c70bf2 0xbfc16f832d0a16 0x4ac0138659004a) (w 0x19041fe81f5017e 0x18c2009c4b50cfa 0x12ec088867f0162 0x7d40db80258c8e)) (q (w 0x83c06781da804f 0x1be40b2822f03c6 0x18143498027098e 0x7d417f850b09ae) (w 0x196416f832d0cba 0x1dda020c1fd07fa 0x44433f86310432 0x10409b86470976))) (q (q (w 0x135c3028693004e 0x7f432c82df0a16 0x10617f83fd03ea 0x181409b86930049) (w 0x7d40fe8247011e 0x191a012c67d0082 0xd9c0288631032e 0x76c33f820f0a02)) (q (w 0x12616c806f0976 0x17ec16186911182 0x6417984d50cba 0xbfc020823d004a) (w 0x19f41fe81f503fa 0xb0c02486e0804b 0x10634883fd03fa 0x26417080ff0c61)))) (q (q (q (w 0x10432e80db00de 0x8f43f485fb0d22 0x1260fa81fd062a 0x13e0fe803b0225) (w 0xc9406f825b0389 0x8dc028c03b023a 0x17e42fd85b70082 0x13c32e830509aa)) (q (w 0x7f400c80490cb2 0x9433e83fd03ea 0x10632084b50026 0x3bc107837f0c61) (w 0x1a4c1618027045e 0xc4428584d70c0a 0x2c433f402783ea 0x36c04c86310976))) (q (q (w 0x181434980270cba 0x104285831109ae 0x7f41fe8013004a 0x190425a867d03ea) (w 0x4c25f866c8027 0x28433f40138456 0x5d421c8414804b 0x5b2013c1ff031a)) (q (w 0x1061e883d5035a 0x14842c5855d04be 0x4cc2eb857900e2 0x2b42fc86050286) (w 0xcc280821511ae 0xf8c18f830d03d6 0x6ac0d140498762 0x19c410f404f8762))))) (q (q (q (q (w 0x20c21f859c80ef 0x2161b4821d111e 0xec02886af01c1 0x17ea01dc2c305be) (w 0x1461fd80c90562 0x2222046c4e70b39 0xfd42fd86890dc6 0x69a047c093088e)) (q (w 0x166a049c03301ce 0x11e401185e50716 0xec440483d1035a 0x2660aa86468047) (w 0x85c3498507045d 0x6a43d040ab836e 0x2c629b802b0a7e 0x230a042c6a10109))) (q (q (w 0xa7401140b589d2 0x5dc13a876d015e 0x175c2a086950c22 0x16ac2d885310b6e) (w 0xd7411e83e505b2 0x8e12e83010586 0x39a01cc03901c1 0xdcc02640af8436)) (q (w 0x2de1108646809b 0x191a05cc1c10c8d 0x11843234047808e 0x10e02186468193) (w 0x191a067c74f0c8d 0x186432340d38f6a 0x37e304864681af 0x191a053c0a70c8d)))) (q (q (q (w 0xdc32340ef84ee 0x3ee0ac8646806f 0x191a07ec2e70c8d 0x51c32340318062) (w 0x296052864681ff 0x1b2011c4c90045 0x1484045804f033e 0x72403080f700b6)) (q (w 0x75c0e78451002a 0x1a4c12881dd015a 0x17e42eb86050af2 0x17ec3508215116a) (w 0x13e01983e309a2 0x15b411781ab037d 0x175c30286930b92 0xf8c01984d10bf2))) (q (q (w 0x9ca02dc1430762 0x5dc15682750736 0x97446683030586 0x165c2e585b7047a) (w 0x18609d80ed0ba6 0x182036c2030195 0x2b61f9866d0406 0x196a031c0630cb9)) (q (w 0x3b61ae80cb8966 0x8f432c82d70751 0x1a2c2c084b30cb6 0xf9c054813b039e) (w 0x19fc46184fb03ce 0xe241cf40a98a1e 0x8f416a865d056e 0x1a3432d80db0b52))))))) (q (q (q (q (q (q (w 0x54259806f0b92 0x18542bc85c703ae 0x4ec10184f10c2e 0x114422081cd00b2) (w 0x13ec24281e70536 0x1294287867f1186 0x18c2081c1cb0392 0xd741b1865b1122)) (q (w 0x8dc0548103069a 0x143c33f81cd00b2 0x1c9c07682b48153 0x230c33f81e70152) (w 0x4ec1f384fb0a1e 0x32c05686588153 0x19b4054806d00c6 0x71c13240a981a2))) (q (q (w 0x8c32c803f0042 0xbac33f865b02fa 0x15c25780590966 0x80c00180f30846) (w 0x2a4242866d0c82 0x138c25a80588043 0x2ac30b40238406 0x18c416b80f90e46)) (q (w 0x79c25682790cb2 0x1aaa054c35d0a0e 0x230c054864102ea 0x196c257867f0ca6) (w 0x2a60af82030966 0x1bc32c813b0f51 0x7406d81b50c82 0x16405488c30cba)))) (q (q (q (w 0x196c28384b50ca6 0x80c25784b30cfe 0x190200ec0210cda 0xf7c211815f00c2) (w 0x194c06582030046 0x19b425a80630cb2 0x12c400e82bb00da 0x8625980a2803b)) (q (w 0xf04277401d803a 0x17ec02484a50d42 0xf8c02788d702ae 0x7c401984bd0cda) (w 0x196c186865d028a 0x13ec05f85db0632 0x19f418e80070cfe 0xd0c0eb4049803a))) (q (q (w 0x12402986050af2 0x19f418c865b03e2 0x126003867f003a 0x94c05b80a70299) (w 0x19b4167825105d2 0x1bc03d84bd0c62 0x13ec003867f0092 0xc740a282ff03e2)) (q (w 0xc3432e80bf0bb6 0x7433e83190cb6 0xb3c08d80dc800f 0x196c003807b0c62) (w 0x19f42ed831d0632 0x75a003c0bf003a 0x55c302857900b6 0xf8c019848509a2))))) (q (q (q (q (w 0x7c4004801d0cfa 0xc3432e81450cda 0x176c18e83190cb6 0x12605f801d0cfa) (w 0xc6432d84bd000e 0x1e7a003c01d0cfa 0x19f40f880330012 0x9ea003c007003a)) (q (w 0x1c05a867f0052 0x1c0668652800f 0x13e2608652800f 0x1c014810f0c61) (w 0x43c017865a80b7 0x433b402f8002 0x2dc052809480c3 0x1a8415780e5014e))) (q (q (w 0x7c430285fb0af2 0x18c4000865b0a02 0x7dc061804880c7 0x2d4087802f00c6) (w 0xc329803303e2 0x1c083801d0cfa 0x184336805b0cfe 0x196c031804e8093)) (q (w 0x41c000810f005e 0x12432080530cda 0x16c33f800700c2 0x1c08a801d0cfa) (w 0xbe082805c800f 0x14040f580e703ed 0x17e42db803a8093 0x5ba01dc5fb0d22)))) (q (q (q (w 0x1d8c221812f02a6 0x17ec2b486e30096 0x12e22581370c0a 0xc4418c80190c51) (w 0x122c02584d709a2 0xff403381dd0bde 0x660dc844b026e 0x122c02584b90049)) (q (w 0x19c0ee865b0bde 0xff422581b90032 0x4c3144019826e 0xc260865b0002) (w 0x20c08482308007 0x28430286930af2 0xc32981ef043a 0x181434981ef0a9a))) (q (q (w 0xc329821d0142 0xcc01e84d08027 0x96001865303de 0x6ea01ec0130acd) (w 0x15e401e866d0276 0x4c33f80250c0a 0x4e001865303de 0x9610e820b0109)) (q (w 0x79c012857f116d 0x87433e801d0cf2 0xc32981010cfe 0x6408040138026) (w 0x194c0f384b70cda 0x18c401486790006 0x129403240198026 0x113c104861709de)))))) (q (q (q (q (q (w 0x19fc0db821103ce 0x136a012c0030ca6 0x15e4350865b055e 0x28430285fb015e) (w 0x9433c801d0cfa 0x194c0f380190cfe 0x27432e40198006 0x38c0448305014e)) (q (w 0x79c01b84bd0cb6 0x230c33f801d0cfa 0x19e400186530052 0x38c18a8088804b) (w 0x7433e80030ca6 0x11c07d40378cf2 0x2dc053824b0016 0x9432c80370cb6))) (q (q (w 0xc32988c303ce 0x18c433c80290cfe 0x114407b808a804b 0xf1400a81c90396) (w 0x227445a81d7039e 0x19b409d82a507fa 0x15e437186a1004a 0x230c05086050bf6)) (q (w 0x74014867d0cfe 0x194c0f386310cf2 0x38200ac0bf0006 0xe12012c20300b2) (w 0x1e84290802b02ce 0x4342b480790162 0x1ac430280c10df2 0x1d410f80510622)))) (q (q (q (w 0x3400d80250cfa 0x33c00580c90cb6 0xa641a682c50702 0x114069804301de) (w 0x29c326804d022e 0xfe409d826b0cbe 0x194c0f386310066 0x540de80bf0006)) (q (w 0x52006c0130032 0x194c01981e700ee 0x93c32940158006 0x5433e401b8006) (w 0x3433684b10036 0x9aa006c0130032 0x79c030866d0972 0x432d80030ca6))) (q (q (w 0x3431480070cf2 0x7420288c6801b 0x194c004c0090cfa 0x2400640138006) (w 0x82004c0030ca6 0x27c012400d817e 0x562fb800b006a 0x11fc04b82bf0925)) (q (w 0x2cc133811901aa 0x12cc0ba81b300d6 0x2441758201003a 0x1e5400f80d48033) (w 0xab421384b3007e 0xf8422380808037 0x1e5c00a865a803f 0x37c08e801b0cb2))))) (q (q (q (q (w 0x244175817d0006 0xec400e867907c2 0x804258866d0032 0x7c0a080090c82) (w 0xc32980b50026 0x6400e8679088e 0x2432084b10cda 0x6608e8038802b)) (q (w 0x18a4156801500de 0x243208201001a 0x3ac0ad400d8cfe 0x24417582df007e) (w 0x7fc16f8018802b 0x6e03780090c82 0x660ff82b90031 0x15cc1728171005d))) (q (q (w 0x6432d8177006e 0x2d4013825d018e 0x1a842fc85b700de 0x196418584d30bf6) (w 0x4c33f80910036 0x19f4004864103d6 0xc3298033001a 0xb3c007865a8033)) (q (w 0x2ec072808f069a 0x1415786310232 0x15e435080190cda 0xc2c26986050bf6) (w 0xcc037801b0cb2 0x24433f80b50026 0x19f4004864103d6 0x660018653001a)))) (q (q (q (w 0x196c08c809b01c9 0x1411680690c62 0xc32981eb016a 0x104164805e8037) (w 0x9c078825d018e 0x13bc151801b0cda 0x16dc2eb85790d42 0x129425481c9069a)) (q (w 0x1cc42fc86050bf6 0x196418584d3017a 0x19fc05a80130066 0x2432081eb0122) (w 0xc329800d0cfa 0x190400a80198032 0xc1402440158012 0x26c326865b01fe))) (q (q (w 0x14318811901aa 0x6401f80150cda 0x190401981ff0122 0x194c33f80b50012) (w 0x16006867d0006 0xc32981f100f9 0x54030866c802b 0x18a4003867904da)) (q (w 0x19fc006867d000a 0x3d439f40158026 0x12f432d80930ff6 0x17ec34880090776) (w 0x134c302857900e2 0xcc00980150bb6 0x18a4006867d03e2 0x194c33f80b5000a)))))))) (q (q (q (q (q (w 0x8ec04640198006 0x1cc047873d005a 0x1c421f80190cda 0x18142fd85790d42) (w 0x5432c85db09a6 0x18a400381f10cf2 0x2d4006867d000a 0xc32980330cfe)) (q (w 0x3614980058026 0x19e200ac4af0009 0xc1431880c50052 0x1a425c865b010e) (w 0x3431480910422 0x2432080030ca6 0x3600a867d000a 0x21c31885cd01c9))) (q (q (w 0x66001865300de 0x640cd803b0cb1 0xc1426985fb0d22 0x18a40ff8091023a) (w 0x194c00980330002 0x190400a867d0006 0x3600680050012 0x3432d84b90009)) (q (w 0x15406e400d8cda 0x20cc01f82b303e6 0xf8c32c865b0cf2 0x134416886d107ea) (w 0xcc04884af0cfa 0x1400980090c82 0x19f200cc0030ca6 0x1c33c807f002a)))) (q (q (q (w 0x82c2fd80190c52 0x4c0018653001a 0xc32980d90cda 0x1600284b7000a) (w 0x34c00584f701f9 0x29c32680b904d2 0x1b8c0a4865f03fe 0xa433c83f50bf6)) (q (w 0x7ac38b86050af2 0x18c402b83090066 0x1425c865b0472 0x2432084af0cfa) (w 0x3a441680030ca6 0xcc0f58712800f 0x4e02b82ab001b 0x12cc33e831d0e2d))) (q (q (w 0x17ec00986290c36 0x2432080330416 0x1428380030ca6 0x12009c0070cfe) (w 0x7ac003867f0022 0xc2008c0030ca6 0x10c06982cb05c6 0x92c05b800b022e)) (q (w 0x7fc0f582af01be 0x15c00685fb0d42 0x19fc28380090c82 0xc3298005000e) (w 0x4c00886290136 0x181434983a909b6 0x443148057001a 0x194c004864103d6))))) (q (q (q (w 0x19fc00285070006 0x19b2005c2ab000e 0x4f42588023002e 0x19fc002801d0cf2) (w 0x196c0008629000e 0x35a006c0090016 0x18c433680990172 0x3c024843b088e)) (q (w 0x19f40f582070472 0x18a402b8301001a 0x2c32d835d0002 0x1c33f80b50a0e) (w 0xcc0048641000a 0x30ca6 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h63 h91 h93 h95 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u91 Z1580 91) 93) 95)
  have u87 := (R u95 (R u93 (R u91 Z1590 91) 93) 95)
  have u79 := (R u95 (R u93 (R u91 Z1591 91) 93) 95)
  have u127 := (R u95 (R u93 (R u91 Z1592 91) 93) 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u32 := (R (R (R Z4078 u63 63) u96 96) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u72 := (R (R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87) u103 103)
  have u8 := (R u72 Z334 72)
  have good : Claims4 f s1798905 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u91 Z1429 91),Z2664,Z3862⟩,⟨Z456,Z1865,(R (R (R Z2857 u87 87) u103 103) u127 127),Z456⟩,⟨(R u7 Z710 7),Z2224,(R u32 Z3277 32),(R u7 Z710 7)⟩,⟨Z992,Z2374,Z3616,Z992⟩⟩,⟨⟨(R u65 Z71 65),(R u93 Z1534 93),Z2690,Z3951⟩,⟨Z482,(R u37 Z1911 37),(R u57 Z2923 57),Z482⟩,⟨(R u1 Z814 1),Z2251,Z3319,(R u1 Z814 1)⟩,⟨Z1123,Z2458,Z3668,Z1123⟩⟩,⟨⟨(R u72 Z284 72),Z1728,Z2758,(R (R Z3998 u63 63) u127 127)⟩,⟨Z551,(R u72 Z2056 72),(R u122 (R u121 Z2982 121) 122),Z551⟩,⟨Z882,Z2270,Z3385,Z882⟩,⟨(R u72 Z1220 72),Z2560,Z3754,(R u72 Z1220 72)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2788,Z4151⟩,⟨Z598,(R Z2143 u58 58),(R u122 Z3094 122),Z598⟩,⟨Z914,Z2343,Z3506,Z914⟩,⟨(R u95 (R u91 Z1384 91) 95),Z2648,Z3816,(R u95 (R u91 Z1384 91) 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1446 u96 96),Z2674,Z3868⟩,⟨Z460,Z1869,Z2875,Z460⟩,⟨(R u32 Z761 32),Z2229,(R u32 Z3282 32),(R u32 Z761 32)⟩,⟨Z1018,Z2383,Z3635,Z1018⟩⟩,⟨⟨Z161,Z1546,Z2694,(R (R Z3959 u63 63) u127 127)⟩,⟨Z491,(R u101 Z1937 101),(R u57 Z2927 57),Z491⟩,⟨(R (R Z859 u89 89) u113 113),Z2256,Z3327,(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1135 7),Z2482,Z3691,(R u7 Z1135 7)⟩⟩,⟨⟨Z293,(R Z1735 u33 33),Z2765,Z4022⟩,⟨Z570,(R u57 Z2076 57),(R u57 Z3013 57),Z570⟩,⟨Z892,(R u101 Z2311 101),Z3422,Z892⟩,⟨(R u57 Z1244 57),(R Z2566 u58 58),Z3763,(R u57 Z1244 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2794,Z4155⟩,⟨(R u93 Z644 93),(R Z2165 u105 105),Z3158,(R u93 Z644 93)⟩,⟨Z921,Z2349,Z3515,Z921⟩,⟨(R u32 Z1406 32),Z2652,Z3823,(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1511 32),Z2679,Z3876⟩,⟨Z470,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2894,Z470⟩,⟨Z771,Z2235,Z3302,Z771⟩,⟨Z1022,(R (R Z2408 u39 39) u63 63),Z3652,Z1022⟩⟩,⟨⟨(R u72 Z179 72),(R u32 (R Z1629 u31 31) 32),(R u37 Z2706 37),(R (R Z3979 u63 63) u127 127)⟩,⟨(R (R Z514 u3 3) u27 27),Z2025,(R u122 (R u121 Z2974 121) 122),(R (R Z514 u3 3) u27 27)⟩,⟨Z869,Z2260,Z3337,Z869⟩,⟨(R u32 Z1184 32),(R u57 Z2490 57),Z3712,(R u32 Z1184 32)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),Z1752,Z2770,Z4031⟩,⟨Z581,Z2128,(R Z3074 u58 58),Z581⟩,⟨Z901,Z2332,Z3433,Z901⟩,⟨(R Z1311 u58 58),Z2615,Z3780,(R Z1311 u58 58)⟩⟩,⟨⟨Z443,Z1833,Z2799,Z4160⟩,⟨Z668,Z2194,(R Z3181 u58 58),Z668⟩,⟨(R u91 Z945 91),Z2362,Z3564,(R u91 Z945 91)⟩,⟨Z1410,Z2656,Z3829,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1516 32),Z2683,Z3881⟩,⟨Z478,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2919 57),Z478⟩,⟨Z797,Z2239,(R (R Z3314 u96 96) u127 127),Z797⟩,⟨(R u93 Z1058 93),Z2435,Z3661,(R u93 Z1058 93)⟩⟩,⟨⟨(R u72 Z184 72),Z1723,(R (R Z2748 u113 113) u125 125),Z3994⟩,⟨(R u91 Z529 91),(R (R Z2035 u8 8) u39 39),(R u122 (R u121 Z2978 121) 122),(R u91 Z529 91)⟩,⟨Z878,Z2266,Z3353,Z878⟩,⟨Z1195,(R u57 Z2503 57),Z3718,Z1195⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z1763 u97 97),Z2777,(R (R Z4113 u63 63) u127 127)⟩,⟨Z594,(R Z2138 u58 58),(R u122 Z3089 122),Z594⟩,⟨Z905,Z2339,Z3458,Z905⟩,⟨(R u122 Z1334 122),(R (R Z2642 u113 113) u123 123),Z3789,(R u122 Z1334 122)⟩⟩,⟨⟨Z450,Z1843,(R (R Z2830 u39 39) u63 63),(R (R Z4164 u63 63) u127 127)⟩,⟨Z701,(R (R Z2219 u105 105) u123 123),(R Z3208 u125 125),Z701⟩,⟨(R (R Z966 u67 67) u87 87),Z2369,Z3570,(R (R Z966 u67 67) u87 87)⟩,⟨Z1414,Z2660,Z3858,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u91 Z1430 91),Z2665,Z3863⟩,⟨Z457,Z1866,(R (R (R Z2858 u87 87) u103 103) u127 127),Z457⟩,⟨(R u7 Z714 7),Z2225,Z3278,(R u7 Z714 7)⟩,⟨Z994,Z2375,Z3619,Z994⟩⟩,⟨⟨Z87,(R u93 Z1535 93),Z2691,Z3953⟩,⟨Z483,(R u37 Z1913 37),(R u57 Z2924 57),Z483⟩,⟨(R u65 Z840 65),Z2253,Z3321,(R u65 Z840 65)⟩,⟨Z1126,Z2460,Z3670,Z1126⟩⟩,⟨⟨(R u72 Z287 72),Z1729,Z2760,Z4011⟩,⟨Z559,(R u57 Z2067 57),(R u122 Z2998 122),Z559⟩,⟨Z884,Z2275,Z3386,Z884⟩,⟨Z1221,(R Z2562 u58 58),Z3756,Z1221⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2790,(R (R Z4152 u63 63) u127 127)⟩,⟨(R (R Z625 u5 5) u29 29),Z2154,(R Z3103 u123 123),(R (R Z625 u5 5) u29 29)⟩,⟨Z915,Z2345,Z3509,Z915⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2649,Z3818,(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u95 (R u93 Z1487 93) 95),Z2676,Z3873⟩,⟨Z462,Z1870,Z2881,Z462⟩,⟨(R u32 Z764 32),Z2231,(R u32 Z3283 32),(R u32 Z764 32)⟩,⟨Z1019,Z2386,Z3644,Z1019⟩⟩,⟨⟨(R (R Z163 u3 3) u8 8),(R Z1552 u96 96),Z2695,Z3961⟩,⟨Z493,(R u101 Z1939 101),(R u57 Z2928 57),Z493⟩,⟨Z864,Z2257,Z3331,Z864⟩,⟨(R u7 Z1139 7),Z2485,Z3707,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39),(R Z1737 u33 33),Z2766,Z4028⟩,⟨Z571,(R u57 Z2080 57),Z3052,Z571⟩,⟨Z894,(R u101 Z2317 101),Z3424,Z894⟩,⟨(R u57 Z1245 57),(R Z2567 u58 58),Z3775,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2795,Z4156⟩,⟨(R (R Z647 u69 69) u79 79),Z2170,Z3178,(R (R Z647 u69 69) u79 79)⟩,⟨Z924,Z2353,Z3524,Z924⟩,⟨(R u32 Z1407 32),Z2653,Z3824,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1512 32),Z2680,Z3877⟩,⟨Z472,(R u101 Z1891 101),Z2908,Z472⟩,⟨(R u32 Z774 32),Z2236,Z3304,(R u32 Z774 32)⟩,⟨(R (R Z1044 u5 5) u29 29),Z2409,Z3653,(R (R Z1044 u5 5) u29 29)⟩⟩,⟨⟨(R u72 Z180 72),(R u32 (R Z1631 u31 31) 32),Z2722,Z3981⟩,⟨(R (R Z519 u3 3) u27 27),Z2028,(R u122 (R u121 Z2975 121) 122),(R (R Z519 u3 3) u27 27)⟩,⟨Z873,Z2262,Z3339,Z873⟩,⟨(R u32 Z1187 32),(R u57 Z2493 57),Z3713,(R u32 Z1187 32)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),Z1753,Z2771,(R (R Z4033 u63 63) u127 127)⟩,⟨Z583,Z2130,(R Z3075 u58 58),Z583⟩,⟨Z902,Z2333,Z3437,Z902⟩,⟨(R Z1312 u58 58),Z2616,Z3782,(R Z1312 u58 58)⟩⟩,⟨⟨Z444,Z1834,Z2806,(R (R Z4161 u63 63) u127 127)⟩,⟨Z675,Z2195,(R Z3183 u58 58),Z675⟩,⟨Z947,Z2365,Z3566,Z947⟩,⟨(R u32 Z1411 32),Z2657,Z3830,(R u32 Z1411 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1518,Z2686,Z3940⟩,⟨Z479,(R u37 Z1906 37),(R u57 Z2920 57),Z479⟩,⟨(R u72 Z799 72),Z2240,(R (R Z3315 u96 96) u127 127),(R u72 Z799 72)⟩,⟨(R (R Z1072 u69 69) u87 87),Z2437,Z3663,(R (R Z1072 u69 69) u87 87)⟩⟩,⟨⟨(R u72 Z185 72),Z1724,Z2753,Z3995⟩,⟨(R u91 Z535 91),(R u72 Z2052 72),(R u122 (R u121 Z2979 121) 122),(R u91 Z535 91)⟩,⟨Z879,Z2267,Z3359,Z879⟩,⟨(R u32 Z1197 32),Z2541,Z3721,(R u32 Z1197 32)⟩⟩,⟨⟨(R u72 Z386 72),Z1765,Z2781,(R (R Z4139 u63 63) u127 127)⟩,⟨Z595,(R Z2140 u58 58),(R u122 Z3090 122),Z595⟩,⟨Z906,Z2340,Z3488,Z906⟩,⟨(R Z1335 u89 89),(R (R Z2644 u113 113) u123 123),Z3801,(R Z1335 u89 89)⟩⟩,⟨⟨Z452,Z1852,(R (R Z2832 u39 39) u63 63),Z4165⟩,⟨Z702,(R (R Z2220 u105 105) u123 123),Z3264,Z702⟩,⟨Z970,Z2370,Z3613,Z970⟩,⟨(R u91 Z1422 91),Z2661,Z3859,(R u91 Z1422 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1434,Z2666,Z3864⟩,⟨Z458,Z1867,Z2859,Z458⟩,⟨(R u7 Z723 7),Z2226,(R u32 Z3279 32),(R u7 Z723 7)⟩,⟨Z996,Z2376,Z3620,Z996⟩⟩,⟨⟨Z141,(R u93 Z1536 93),Z2692,Z3954⟩,⟨Z484,(R u101 Z1932 101),(R u57 Z2925 57),Z484⟩,⟨(R u65 Z843 65),Z2254,Z3322,(R u65 Z843 65)⟩,⟨Z1127,Z2461,Z3689,Z1127⟩⟩,⟨⟨(R u72 Z288 72),Z1732,Z2762,Z4013⟩,⟨Z567,(R u57 Z2070 57),(R u57 Z3001 57),Z567⟩,⟨Z887,(R u37 Z2278 37),Z3388,Z887⟩,⟨(R u72 Z1224 72),(R Z2563 u58 58),Z3759,(R u72 Z1224 72)⟩⟩,⟨⟨(R u1 Z401 1),Z1799,Z2792,Z4153⟩,⟨(R u93 Z631 93),(R u122 Z2155 122),(R u57 Z3110 57),(R u93 Z631 93)⟩,⟨Z917,Z2346,Z3510,Z917⟩,⟨Z1394,Z2650,Z3820,Z1394⟩⟩⟩,⟨⟨⟨Z35,(R (R u93 (R Z1498 u89 89) 93) u125 125),Z2677,Z3874⟩,⟨Z467,(R u37 Z1875 37),Z2884,Z467⟩,⟨(R u32 Z768 32),Z2233,(R u32 Z3284 32),(R u32 Z768 32)⟩,⟨Z1020,Z2389,Z3645,Z1020⟩⟩,⟨⟨(R (R Z164 u3 3) u8 8),(R u32 (R Z1627 u31 31) 32),Z2700,Z3962⟩,⟨Z494,Z1957,(R (R u57 Z2929 57) u58 58),Z494⟩,⟨Z866,Z2258,Z3333,Z866⟩,⟨(R u7 Z1148 7),Z2486,Z3708,(R u7 Z1148 7)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),Z1749,Z2767,Z4029⟩,⟨Z572,Z2117,Z3069,Z572⟩,⟨Z895,Z2329,Z3425,Z895⟩,⟨Z1288,(R Z2590 u113 113),Z3776,Z1288⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1818,Z2797,(R (R Z4157 u63 63) u127 127)⟩,⟨Z652,Z2191,(R Z3179 u58 58),Z652⟩,⟨(R (R Z938 u3 3) u27 27),Z2358,Z3547,(R (R Z938 u3 3) u27 27)⟩,⟨Z1408,Z2654,Z3825,Z1408⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1513 32),Z2681,Z3878⟩,⟨Z473,(R u101 Z1892 101),Z2910,Z473⟩,⟨(R u32 Z777 32),Z2237,Z3307,(R u32 Z777 32)⟩,⟨(R u93 Z1054 93),(R (R (R Z2432 u79 79) u103 103) u127 127),Z3656,(R u93 Z1054 93)⟩⟩,⟨⟨Z181,(R u32 Z1632 32),(R u101 Z2729 101),Z3987⟩,⟨(R u91 Z522 91),(R (R Z2033 u8 8) u39 39),(R u122 (R u121 Z2976 121) 122),(R u91 Z522 91)⟩,⟨Z875,Z2264,Z3351,Z875⟩,⟨(R u32 Z1191 32),(R u57 Z2497 57),Z3715,(R u32 Z1191 32)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),Z1754,Z2773,Z4107⟩,⟨Z586,Z2132,(R Z3076 u58 58),Z586⟩,⟨Z903,Z2335,Z3439,Z903⟩,⟨(R Z1313 u58 58),Z2618,Z3783,(R Z1313 u58 58)⟩⟩,⟨⟨Z446,Z1839,Z2807,Z4162⟩,⟨Z685,Z2205,(R Z3184 u58 58),Z685⟩,⟨(R u91 Z952 91),Z2367,Z3568,(R u91 Z952 91)⟩,⟨(R u32 Z1412 32),Z2658,Z3833,(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1519,Z2688,Z3942⟩,⟨Z480,(R u37 Z1908 37),(R u57 Z2921 57),Z480⟩,⟨(R u72 Z802 72),Z2242,Z3317,(R u72 Z802 72)⟩,⟨Z1076,Z2444,Z3665,Z1076⟩⟩,⟨⟨(R u72 Z186 72),Z1726,Z2754,Z3996⟩,⟨(R (R Z541 u67 67) u79 79),Z2054,(R u122 (R u121 Z2980 121) 122),(R (R Z541 u67 67) u79 79)⟩,⟨Z880,Z2268,Z3382,Z880⟩,⟨(R u32 Z1200 32),Z2553,Z3746,(R u32 Z1200 32)⟩⟩,⟨⟨Z387,Z1773,Z2783,(R (R Z4146 u63 63) u127 127)⟩,⟨Z596,(R Z2141 u58 58),(R u122 Z3091 122),Z596⟩,⟨Z907,Z2341,Z3500,Z907⟩,⟨(R u95 (R u91 Z1372 91) 95),(R (R Z2646 u113 113) u123 123),Z3810,(R u95 (R u91 Z1372 91) 95)⟩⟩,⟨⟨Z454,Z1853,Z2833,(R (R Z4166 u63 63) u127 127)⟩,⟨Z703,(R (R Z2222 u105 105) u123 123),Z3275,Z703⟩,⟨Z973,Z2371,Z3614,Z973⟩,⟨(R u91 Z1423 91),Z2662,Z3860,(R u91 Z1423 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1440,Z2667,Z3866⟩,⟨Z459,Z1868,Z2869,Z459⟩,⟨Z758,Z2227,(R u32 Z3280 32),Z758⟩,⟨Z1017,Z2382,Z3632,Z1017⟩⟩,⟨⟨Z157,Z1543,Z2693,Z3958⟩,⟨Z490,(R u101 Z1934 101),(R u57 Z2926 57),Z490⟩,⟨(R u65 Z849 65),Z2255,Z3324,(R u65 Z849 65)⟩,⟨Z1128,Z2469,Z3690,Z1128⟩⟩,⟨⟨Z290,(R Z1734 u33 33),Z2764,(R (R Z4016 u63 63) u127 127)⟩,⟨Z569,(R u57 Z2074 57),(R u57 Z3002 57),Z569⟩,⟨Z891,(R u101 Z2304 101),Z3412,Z891⟩,⟨(R u72 Z1227 72),(R Z2565 u58 58),Z3762,(R u72 Z1227 72)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2793,Z4154⟩,⟨(R u93 Z635 93),(R u122 Z2159 122),(R u57 Z3111 57),(R u93 Z635 93)⟩,⟨Z918,Z2348,Z3512,Z918⟩,⟨(R u32 Z1405 32),Z2651,Z3821,(R u32 Z1405 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1500,Z2678,Z3875⟩,⟨Z469,(R u37 Z1885 37),Z2885,Z469⟩,⟨(R u32 Z770 32),Z2234,Z3301,(R u32 Z770 32)⟩,⟨Z1021,(R (R Z2406 u39 39) u63 63),Z3651,Z1021⟩⟩,⟨⟨(R u72 Z178 72),(R u32 (R Z1628 u31 31) 32),(R u37 Z2703 37),Z3978⟩,⟨Z500,Z2011,(R u122 (R u121 Z2973 121) 122),Z500⟩,⟨Z868,Z2259,Z3335,Z868⟩,⟨Z1182,Z2487,Z3710,Z1182⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),Z1750,Z2768,Z4030⟩,⟨Z576,Z2126,(R Z3073 u58 58),Z576⟩,⟨Z897,Z2330,Z3427,Z897⟩,⟨(R Z1310 u58 58),Z2594,Z3778,(R Z1310 u58 58)⟩⟩,⟨⟨Z440,Z1819,Z2798,Z4158⟩,⟨Z664,Z2193,(R Z3180 u58 58),Z664⟩,⟨(R (R Z943 u3 3) u27 27),Z2359,Z3563,(R (R Z943 u3 3) u27 27)⟩,⟨Z1409,Z2655,Z3828,Z1409⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1515 32),Z2682,Z3879⟩,⟨Z477,(R u101 Z1901 101),Z2911,Z477⟩,⟨(R u72 Z795 72),Z2238,(R (R Z3312 u96 96) u127 127),(R u72 Z795 72)⟩,⟨Z1056,(R (R (R Z2434 u79 79) u103 103) u127 127),Z3658,Z1056⟩⟩,⟨⟨Z182,Z1712,(R u101 Z2742 101),Z3993⟩,⟨Z523,(R (R Z2034 u8 8) u39 39),(R u122 (R u121 Z2977 121) 122),Z523⟩,⟨Z877,Z2265,Z3352,Z877⟩,⟨(R u32 Z1193 32),(R u57 Z2499 57),Z3716,(R u32 Z1193 32)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R Z1762 u97 97),Z2776,Z4109⟩,⟨Z593,Z2135,(R Z3078 u58 58),Z593⟩,⟨Z904,Z2336,Z3443,Z904⟩,⟨(R Z1314 u58 58),(R (R Z2641 u113 113) u123 123),Z3784,(R Z1314 u58 58)⟩⟩,⟨⟨Z447,Z1842,Z2813,Z4163⟩,⟨Z699,(R (R Z2217 u105 105) u123 123),(R u122 Z3201 122),Z699⟩,⟨(R u91 Z958 91),Z2368,Z3569,(R u91 Z958 91)⟩,⟨(R u32 Z1413 32),Z2659,Z3854,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u93 Z1532 93),Z2689,Z3948⟩,⟨Z481,(R u37 Z1910 37),(R u57 Z2922 57),Z481⟩,⟨Z811,Z2243,Z3318,Z811⟩,⟨Z1115,Z2456,Z3666,Z1115⟩⟩,⟨⟨Z187,Z1727,Z2755,Z3997⟩,⟨Z546,(R u72 Z2055 72),(R u122 (R u121 Z2981 121) 122),Z546⟩,⟨Z881,Z2269,Z3384,Z881⟩,⟨(R Z1205 u8 8),Z2554,Z3752,(R Z1205 u8 8)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2786,Z4149⟩,⟨Z597,(R Z2142 u58 58),(R u122 Z3093 122),Z597⟩,⟨Z909,Z2342,Z3501,Z909⟩,⟨(R u91 Z1375 91),Z2647,Z3813,(R u91 Z1375 91)⟩⟩,⟨⟨Z455,Z1858,(R (R (R Z2856 u87 87) u103 103) u127 127),(R (R Z4167 u63 63) u127 127)⟩,⟨Z704,Z2223,Z3276,Z704⟩,⟨Z982,Z2373,Z3615,Z982⟩,⟨(R u91 Z1428 91),Z2663,Z3861,(R u91 Z1428 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
