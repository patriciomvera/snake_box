import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277149) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 14362992726) (lf 125905692565667) (lf 125905692565667)) (lf 97926681079912863791333380) (lf 108203214782563847118569510)) (node (node (lf 1433735) (lf 1105972) (lf 1433735) (lf 1433735)) (lf 95119232770189) (lf 15906513101) (lf 1957999)) (node (node (lf 118209782161559) (lf 11274715176) (lf 118209782161559) (lf 118209782161559)) (lf 4228309031) (lf 1777753) (lf 139104060407996)) (node (node (lf 1302559) (lf 136351656640566) (lf 1302559) (lf 1302559)) (lf 106115557187757) (lf 123709890978005) (lf 3408169))) (node (node (node (lf 4630814725) (lf 3359079) (lf 4630814725) (lf 4630814725)) (node (lf 127005875314855) (lf 126458065109076) (lf 127005875314855) (lf 127005875314855)) (lf 98530627489893313900199942) (lf 62129454243913)) (node (node (lf 11879456905) (lf 917511) (lf 11879456905) (lf 11879456905)) (lf 7449600047) (lf 1712209) (lf 111225898279995991730552880)) (node (node (lf 119307280507017) (lf 138549740404776) (lf 119307280507017) (lf 119307280507017)) (lf 8120705079) (lf 66526963769417) (lf 3162371)) (node (node (lf 53330676293663) (lf 17047175226) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 9298154428528259072156) (lf 3359031))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 128104984289445) (lf 138553498501216) (lf 128104984289445) (lf 128104984289445)) (lf 119310502125705) (lf 136904835915977)) (node (node (lf 15944596496403) (lf 13087473688) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446959) (lf 5704933395) (lf 2072805)) (node (node (lf 102814874558611) (lf 138550008840236) (lf 102814874558611) (lf 102814874558611)) (lf 94902964506261946789871642) (lf 119311307448473) (lf 3293449)) (node (node (lf 106113677893777) (lf 13423370312) (lf 106113677893777) (lf 106113677893777)) (lf 140200551866527) (lf 106390194929471084095537184) (lf 3342661))) (node (node (node (lf 9887797121270329483268) (lf 3375485) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 58827831861283) (lf 17047715964) (lf 58827831861283) (lf 58827831861283)) (lf 12175328519692063703106) (lf 62129722712109)) (node (node (lf 86321931657349) (lf 100066027552796) (lf 86321931657349) (lf 86321931657349)) (lf 797232803100295312) (lf 121510599237829) (lf 16712016089)) (node (node (lf 88521223397525) (lf 16643981364) (lf 88521223397525) (lf 88521223397525)) (lf 33539064504365) (lf 14765744282) (lf 3195163)) (node (node (lf 1351717) (lf 2080835) (lf 1351717) (lf 1351717)) (lf 106115489988768) (lf 59930162520101) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 15302516836) (lf 125905692565637) (lf 125905692565637)) (lf 125908377215173) (lf 131407143297191)) (node (node (lf 1187857) (lf 12885426183) (lf 1187857) (lf 1187857)) (lf 6936768500368374268044) (lf 13758931085) (lf 13503516619794991923246)) (node (node (lf 7895918115861830975622) (lf 11274838056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465886920854) (lf 48934106603545) (lf 17114710206)) (node (node (lf 6375596059) (lf 13087752250) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 121510733455517) (lf 3440943))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 17047388244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7896134315035445444742) (lf 62129454227529)) (node (node (lf 14027202705) (lf 16912449543) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 62128917192777) (lf 974931)) (node (node (lf 972861642219094152) (lf 102266124582956) (lf 972861642219094152) (lf 972861642219094152)) (lf 4362510377) (lf 123709622509781) (lf 3252619)) (node (node (lf 53330676293657) (lf 12885549120) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405487) (lf 53332690001951) (lf 3440955))) (node (node (node (lf 79790579942186610048679940) (lf 3539315) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044931881915957412) (lf 136354743648356) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 128107668906181) (lf 136904835899561)) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446953) (lf 1744981) (lf 8121147495)) (node (node (lf 837756402579759250) (lf 12885426228) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178115550791936065562) (lf 136904298930329) (lf 3244301)) (node (node (lf 123705863905425) (lf 14362894422) (lf 123705863905425) (lf 123705863905425)) (lf 1581121) (lf 123709890896033) (lf 3260743))) (node (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (lf 102266259734699) (lf 1794255) (lf 62129722662989)) (node (node (lf 954848892909928580) (lf 13087506460) (lf 954848892909928580) (lf 954848892909928580)) (lf 3959873587) (lf 1761367) (lf 8389615675)) (node (node (lf 103914386186389) (lf 105565330604086) (lf 103914386186389) (lf 103914386186389)) (lf 68723570860077) (lf 53332555816989) (lf 3375389)) (node (node (lf 55528894275619) (lf 116561655005256) (lf 55528894275619) (lf 55528894275619)) (lf 811075) (lf 13134568226422340206660) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 16644694136) (lf 56628003266595) (lf 56628003266595)) (lf 125907840311429) (lf 1071984270166769830)) (node (node (lf 3288604689) (lf 14227767303) (lf 3288604689) (lf 3288604689)) (lf 8707709974640019669132) (lf 8707854109071898083468) (lf 139654017433774)) (node (node (lf 1677910037) (lf 13892911144) (lf 1677910037) (lf 1677910037)) (lf 104465886920854) (lf 66526426882121) (lf 70926889590849)) (node (node (lf 12819112095) (lf 116560715481146) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 139103322218701) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 14362214486) (lf 57727649128487) (lf 57727649128487)) (lf 44535120453701) (lf 57731139051561)) (node (node (lf 1812111379) (lf 85772107743256) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 101553901283135817486237712) (lf 1007667)) (node (node (lf 32437673631771) (lf 11543371820) (lf 32437673631771) (lf 32437673631771)) (lf 8120606761) (lf 123709622509721) (lf 3350935)) (node (node (lf 106113677910173) (lf 123158187999296) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372703) (lf 1843297) (lf 3408193))) (node (node (node (lf 110511187370117) (lf 3408249) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044931881915941000) (lf 136354877866086) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 8560262142083443769540) (lf 1117020816129425576)) (node (node (lf 46732801155093) (lf 126454038577176) (lf 46732801155093) (lf 46732801155093)) (lf 91882494649641645356941328) (lf 51133264076821) (lf 7986798647)) (node (node (lf 1286173) (lf 647220) (lf 1286173) (lf 1286173)) (lf 855787295844155546) (lf 6376104027) (lf 3260687)) (node (node (lf 2617548835) (lf 15302418532) (lf 2617548835) (lf 2617548835)) (lf 8657575985) (lf 123709555343520) (lf 3424585))) (node (node (node (lf 918828891648401540) (lf 10200743943) (lf 918828891648401540) (lf 918828891648401540)) (lf 59926672416781) (lf 7315529805) (lf 68726792429645)) (node (node (lf 47832446984211) (lf 117658213859356) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834789) (lf 103367511405016791359471638) (lf 70926889607261)) (node (node (lf 121506572181645) (lf 12214460470) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311925) (lf 68725987057749) (lf 3178785)) (node (node (lf 55528088969221) (lf 126457259802696) (lf 55528088969221) (lf 55528088969221)) (lf 46734412161093) (lf 13134568226422339960868) (lf 3490133)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 2080975) (lf 100616656707747) (lf 100616656707747)) (lf 8412634141899923931268) (lf 66527500755045)) (node (node (lf 10805715085) (lf 15033171975) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 909391) (lf 111225898279995991999184976)) (node (node (lf 84122774184073) (lf 125355600674856) (lf 84122774184073) (lf 84122774184073)) (lf 3691421721) (lf 53332287332377) (lf 70926621089889)) (node (node (lf 855771900802187414) (lf 126456320278586) (lf 855771900802187414) (lf 855771900802187414)) (lf 1135011022429847708) (lf 121510330736797) (lf 3424565))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 125359358771296) (lf 128104447402149) (lf 128104447402149)) (lf 99135754527527676485877768) (lf 108807751456828358694338600)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 941365585509941392) (lf 13651140118577370775602)) (node (node (lf 10404368998033204142098) (lf 125355869110316) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120705049) (lf 123709622493385) (lf 3514795)) (node (node (lf 123708011454623) (lf 136352327729216) (lf 123708011454623) (lf 123708011454623)) (lf 105015911309487) (lf 70925010313305) (lf 3522881))) (node (node (node (lf 110512261177481) (lf 3506553) (lf 110512261177481) (lf 110512261177481)) (node (lf 32438613270563) (lf 16912449648) (lf 32438613270563) (lf 32438613270563)) (lf 8560262142083443769480) (lf 109412288176133265261609002)) (node (node (lf 46732801122309) (lf 17046896664) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766697) (lf 12544200349672429731860) (lf 8121147497)) (node (node (lf 18143888187405) (lf 15033172020) (lf 18143888187405) (lf 18143888187405)) (lf 35738222026805) (lf 6376087579) (lf 3178773)) (node (node (lf 11208532131) (lf 16643981379) (lf 11208532131) (lf 11208532131)) (lf 106115624304816) (lf 6778806307) (lf 3195211))) (node (node (node (lf 1187975) (lf 11274616839) (lf 1187975) (lf 1187975)) (lf 97318390292645) (lf 6241755149) (lf 130307497500845)) (node (node (lf 100615582834835) (lf 136349911810076) (lf 100615582834835) (lf 100615582834835)) (lf 3557072917) (lf 14497276054) (lf 114852675792889672121417788)) (node (node (lf 8117288054694580748428) (lf 123157516910646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33538661785629) (lf 68725987057693) (lf 3227941)) (node (node (lf 55528894275589) (lf 17047289928) (lf 55528894275589) (lf 55528894275589)) (lf 55530236715013) (lf 108203214782563847118798918) (lf 3473751))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552453) (lf 15033172047) (lf 95119098552453) (lf 95119098552453)) (lf 117111747322053) (lf 131407277777095)) (node (node (lf 1433759) (lf 12214255623) (lf 1433759) (lf 1433759)) (lf 130303739125925) (lf 14027432077) (lf 62129856929895)) (node (node (lf 100615985488019) (lf 100066832859176) (lf 100615985488019) (lf 100615985488019)) (lf 3691307031) (lf 53332287348821) (lf 2089198)) (node (node (lf 2214846487) (lf 138550679928886) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 139103322218715) (lf 3440941))) (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360931) (lf 14227996756) (lf 100617059360931) (lf 100617059360931)) (lf 98531217785703672605851654) (lf 62129454243881)) (node (node (lf 14026940553) (lf 1106032) (lf 14026940553) (lf 14026940553)) (lf 91277957943850287122169894) (lf 53331750395977) (lf 111225898279994892218925104)) (node (node (lf 88520954912905) (lf 17047027752) (lf 88520954912905) (lf 88520954912905)) (lf 3691323417) (lf 53332287234073) (lf 3187075)) (node (node (lf 53328528777241) (lf 12885450816) (lf 53328528777241) (lf 53328528777241)) (lf 34638576148527) (lf 9298167940976408625308) (lf 3408183))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 128104447385737) (lf 17047486560) (lf 128104447385737) (lf 128104447385737)) (lf 128106595147913) (lf 136904835915945)) (node (node (lf 46730922074131) (lf 109961363914776) (lf 46730922074131) (lf 46730922074131)) (lf 62125695672361) (lf 6107619411) (lf 2072789)) (node (node (lf 120407060603027) (lf 17047060524) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665770) (lf 136903762026649) (lf 3326217)) (node (node (lf 123705863938193) (lf 14227767363) (lf 123705863938193) (lf 123705863938193)) (lf 140200551833775) (lf 106390194929471083827036192) (lf 3162439))) (node (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (lf 102816082665643) (lf 1695949) (lf 68726792478821)) (node (node (lf 117108525703317) (lf 102265050841116) (lf 117108525703317) (lf 117108525703317)) (lf 864788446912544912) (lf 121510330671253) (lf 16712007896)) (node (node (lf 88521223397517) (lf 16912449588) (lf 88521223397517) (lf 88521223397517)) (lf 33539064504349) (lf 1810525) (lf 3244315)) (node (node (lf 55528088969251) (lf 2080963) (lf 55528088969251) (lf 55528088969251)) (lf 565315) (lf 59930430971973) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 15436734566) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 117111478853765) (lf 130857454854342)) (node (node (lf 1140957193) (lf 12886007872) (lf 1140957193) (lf 1140957193)) (lf 8707709976289488486564) (lf 15906611405) (lf 140203773452463)) (node (node (lf 7896026205551422750854) (lf 13087604776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12752183462) (lf 53332287348809) (lf 17114710206)) (node (node (lf 6375596055) (lf 109963645616186) (lf 6375596055) (lf 6375596055)) (lf 139100906021021) (lf 139103053766813) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3441003) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 123159664394326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8486430125394151096454) (lf 62129454227497)) (node (node (lf 7674638256168252833928) (lf 16912539772) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 62127843385361) (lf 974899)) (node (node (lf 972865490711134344) (lf 105564659515436) (lf 972865490711134344) (lf 972865490711134344)) (lf 4362510361) (lf 119311441764505) (lf 3285391)) (node (node (lf 53330676293649) (lf 13893107776) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405471) (lf 52232909938719) (lf 3473723))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560081976655523119240) (lf 138553766936676) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128106595131529) (lf 128108474212521)) (node (node (lf 29139004497941) (lf 117657945423896) (lf 29139004497941) (lf 29139004497941)) (lf 62125695639569) (lf 48933972369429) (lf 8121147479)) (node (node (lf 981871590655615122) (lf 548916) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 136903761928345) (lf 3162383)) (node (node (lf 123708011454617) (lf 15033172035) (lf 123708011454617) (lf 123708011454617)) (lf 4362592289) (lf 123709823844560) (lf 3342663))) (node (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (lf 102266259726498) (lf 1794243) (lf 62129722662957)) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 103367511432038939215151174) (lf 8255266875)) (node (node (lf 121506572230805) (lf 12214362166) (lf 121506572230805) (lf 121506572230805)) (lf 68723570860061) (lf 68725718605909) (lf 3440925)) (node (node (lf 29140078370853) (lf 117661166649416) (lf 29140078370853) (lf 29140078370853)) (lf 1614019) (lf 13134568226422340206628) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 16912449615) (lf 56628540203047) (lf 56628540203047)) (lf 125908377182341) (lf 130857387475110)) (node (node (lf 5436088337) (lf 14228185172) (lf 5436088337) (lf 5436088337)) (lf 8707709976289488437388) (lf 663631) (lf 62129856946257)) (node (node (lf 1677893641) (lf 116559507521576) (lf 1677893641) (lf 1677893641)) (lf 104465886920854) (lf 66526426882073) (lf 70926889525345)) (node (node (lf 10671579287) (lf 117660227125306) (lf 10671579287) (lf 10671579287)) (lf 139100905906333) (lf 123709890863261) (lf 3326257))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 89464347790445215167578120) (lf 136353804124246) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 48933703852101) (lf 66528037642313)) (node (node (lf 5570256915) (lf 92369177608216) (lf 5570256915) (lf 5570256915)) (lf 12819226791) (lf 123709085556881) (lf 811091)) (node (node (lf 32437539397651) (lf 116559775957036) (lf 32437539397651) (lf 32437539397651)) (lf 8120606745) (lf 136903762043081) (lf 3416479)) (node (node (lf 123705863954589) (lf 125357211287616) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117047) (lf 53332690051153) (lf 3440961))) (node (node (node (lf 110512261111941) (lf 3424633) (lf 110512261111941) (lf 110512261111941)) (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (lf 7969930299079227113608) (lf 1049465172316979368)) (node (node (lf 29139004465157) (lf 10201464856) (lf 29139004465157) (lf 29139004465157)) (lf 97318524526761) (lf 48933972254741) (lf 7986667575)) (node (node (lf 18143888236565) (lf 1695796) (lf 18143888236565) (lf 18143888236565)) (lf 103366643761306) (lf 6241869907) (lf 3293455)) (node (node (lf 2885984291) (lf 15435874371) (lf 2885984291) (lf 2885984291)) (lf 96718788228421268288176160) (lf 1013430876934635680) (lf 3457353))) (node (node (node (lf 918828892453707908) (lf 10201653272) (lf 918828892453707908) (lf 918828892453707908)) (lf 90673421238059478307651620) (lf 5436448781) (lf 68726792429613)) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (lf 29140480991253) (lf 103367511432038939215052822) (lf 14020102025499227553884)) (node (node (lf 121508719730837) (lf 13893025846) (lf 121508719730837) (lf 121508719730837)) (lf 35738221912093) (lf 53332555767837) (lf 3326241)) (node (node (lf 29140078338053) (lf 13422690376) (lf 29140078338053) (lf 29140078338053)) (lf 55530505183301) (lf 15638241477) (lf 3539285)))) (node (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (node (lf 127004935774371) (lf 117661971955796) (lf 127004935774371) (lf 127004935774371)) (lf 8412670172895966150788) (lf 57731273498697)) (node (node (lf 11879456909) (lf 15033491552) (lf 11879456909) (lf 11879456909)) (lf 7449468971) (lf 1712335) (lf 111225898279995991999184944)) (node (node (lf 119307280507029) (lf 126455112319016) (lf 119307280507029) (lf 119307280507029)) (lf 8120623157) (lf 66526426865737) (lf 70926621089857)) (node (node (lf 1318945) (lf 12483166266) (lf 1318945) (lf 1318945)) (lf 1135012671898615964) (lf 139103053652125) (lf 3473717))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (node (lf 97318121824393) (lf 126458870415456) (lf 97318121824393) (lf 97318121824393)) (lf 99135754527527676485861384) (lf 136904835916005)) (node (node (lf 10403111059) (lf 102264782405656) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 1008921229322190992) (lf 2072825)) (node (node (lf 10404369013426501148690) (lf 126455380754476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8120508441) (lf 136904298930389) (lf 3547567)) (node (node (lf 88521223381137) (lf 138551351017536) (lf 88521223381137) (lf 88521223381137)) (lf 105015911309471) (lf 53332287299617) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831877675) (lf 2080880) (lf 58827831877675) (lf 58827831877675)) (lf 8560262142083443753096) (lf 1941613)) (node (node (lf 83418980732527781374738436) (lf 92369446043676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318390276241) (lf 12544182333624451366932) (lf 8658034777)) (node (node (lf 85837127663781805736280084) (lf 15301640244) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026797) (lf 6107586587) (lf 3211543)) (node (node (lf 11476967587) (lf 16644595832) (lf 11476967587) (lf 11476967587)) (lf 106115624304800) (lf 7181492323) (lf 3244363))) (node (node (node (lf 1302673) (lf 11275395112) (lf 1302673) (lf 1302673)) (lf 103915728511147) (lf 7315496973) (lf 139104127393965)) (node (node (lf 118207768879251) (lf 138548935098396) (lf 118207768879251) (lf 118207768879251)) (lf 33538661720085) (lf 118761685827734) (lf 14020088513050138345532)) (node (node (lf 8117414157133615939732) (lf 125356540198966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 68725718556749) (lf 3227943)) (node (node (lf 88255274378863047984037892) (lf 14227767375) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042086981) (lf 108203214782563847118798886) (lf 3490135))))) (node (node (node (node (node (lf 1106053) (lf 3277151) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 15034081376) (lf 125905692598437) (lf 125905692598437)) (lf 125907840344261) (lf 131407277777063)) (node (node (lf 1695903) (lf 12214919222) (lf 1695903) (lf 1695903)) (lf 130303739125901) (lf 14832738501) (lf 62129856897071)) (node (node (lf 118209782145171) (lf 102265856147496) (lf 118209782145171) (lf 118209782145171)) (lf 93696104730988573316399126) (lf 48934106603593) (lf 17114710206)) (node (node (lf 6375612447) (lf 17047142454) (lf 6375612447) (lf 6375612447)) (lf 139101174472891) (lf 123709890977949) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3457383) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 136353669906516) (lf 127005875298467) (lf 127005875298467)) (lf 98531217821735768159698950) (lf 66527500755017)) (node (node (lf 11879587985) (lf 16643981319) (lf 11879587985) (lf 11879587985)) (lf 11879702699) (lf 62127843418185) (lf 1007735)) (node (node (lf 720660063086346376) (lf 11543150636) (lf 720660063086346376) (lf 720660063086346376)) (lf 8120623145) (lf 66526963769369) (lf 3195139)) (node (node (lf 53328528777233) (lf 13087801408) (lf 53328528777233) (lf 53328528777233)) (lf 34638576148511) (lf 53332690034775) (lf 3227961))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 128104984289417) (lf 126459138850916) (lf 128104984289417) (lf 128104984289417)) (lf 128107132035269) (lf 128108608430249)) (node (node (lf 29139004465171) (lf 10201194520) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446957) (lf 5839151123) (lf 1876181)) (node (node (lf 120409073885339) (lf 12214255668) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665754) (lf 136904298930377) (lf 3178765)) (node (node (lf 123708011454621) (lf 14228676692) (lf 123708011454621) (lf 123708011454621)) (lf 140200551833759) (lf 106390194929469984315408416) (lf 3211591))) (node (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (lf 102815948431523) (lf 1679555) (lf 68726792478765)) (node (node (lf 117108257235077) (lf 105563585773596) (lf 117108257235077) (lf 117108257235077)) (lf 3691421747) (lf 14832803989) (lf 8389615723)) (node (node (lf 103914654638235) (lf 2080820) (lf 103914654638235) (lf 103914654638235)) (lf 68723570860085) (lf 53332555817045) (lf 3277083)) (node (node (lf 29140078338083) (lf 13422420040) (lf 29140078338083) (lf 29140078338083)) (lf 581699) (lf 57731139018789) (lf 3277139)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 917583) (lf 1368103) (lf 1368103)) (lf 125907571875973) (lf 130857454854310)) (node (node (lf 3288473613) (lf 13422362631) (lf 3288473613) (lf 3288473613)) (lf 8707655931444491223180) (lf 14832738445) (lf 139654017630414)) (node (node (lf 1253401) (lf 109962437656616) (lf 1253401) (lf 1253401)) (lf 12752183446) (lf 66526963769431) (lf 70926889590897)) (node (node (lf 10805829787) (lf 12482895930) (lf 10805829787) (lf 10805829787)) (lf 106115557073053) (lf 139103322218709) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 125358687682646) (lf 1384489) (lf 1384489)) (lf 8486466157489704943750) (lf 66527500738633)) (node (node (lf 1204243) (lf 2080775) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 62128917192721) (lf 1007715)) (node (node (lf 972865490711117960) (lf 13087637548) (lf 972865490711117960) (lf 972865490711117960)) (lf 8120705077) (lf 123709622509769) (lf 3293443)) (node (node (lf 87045020344130017658339344) (lf 116561118134336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200686117051) (lf 12913153249393756454942) (lf 3522875))) (node (node (node (lf 92918464454789) (lf 3277175) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 17047519332) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 128107668971721) (lf 136904835670185)) (node (node (lf 46731190542357) (lf 123155503644696) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446929) (lf 51132995624981) (lf 8121147447)) (node (node (lf 981886983952629915) (lf 1597492) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466222637226) (lf 9150593986187843240136) (lf 3211535)) (node (node (lf 123708011454609) (lf 15033983072) (lf 123708011454609) (lf 123708011454609)) (lf 4362575921) (lf 123709823844512) (lf 3375433))) (node (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (lf 1417261) (lf 119860593524930) (lf 68727060930637)) (node (node (lf 47832447000599) (lf 13892812828) (lf 47832447000599) (lf 47832447000599)) (lf 3557187621) (lf 103366625961301253300994070) (lf 8255135803)) (node (node (lf 121506572230797) (lf 13087719478) (lf 121506572230797) (lf 121506572230797)) (lf 35738221977645) (lf 51133398294557) (lf 3490077)) (node (node (lf 55528357437477) (lf 123158724870216) (lf 55528357437477) (lf 55528357437477)) (lf 1630403) (lf 13134550210374361710628) (lf 3424597)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 16913129596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8412670172896167502018) (lf 1908841)) (node (node (lf 5436219409) (lf 14362001415) (lf 5436219409) (lf 5436219409)) (lf 3288719403) (lf 647239) (lf 70926084202577)) (node (node (lf 84628054144109948558278664) (lf 117659019165736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 4362526773) (lf 53332287332425) (lf 70926889525313)) (node (node (lf 12819095707) (lf 123157785346106) (lf 12819095707) (lf 12819095707)) (lf 1135012671898730668) (lf 139103322218653) (lf 3375413))) (node (node (node (lf 7231862348606289805445) (lf 3375473) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121824421) (lf 138552827412566) (lf 97318121824421) (lf 97318121824421)) (lf 99135754527527676485877828) (lf 66528037642281)) (node (node (lf 82814444134824463330082835) (lf 94568200896536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 123709085524113) (lf 811059)) (node (node (lf 50031738724379) (lf 117659287601196) (lf 50031738724379) (lf 50031738724379)) (lf 4362412057) (lf 119311441666201) (lf 3449251)) (node (node (lf 106113677910169) (lf 126456722931776) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117039) (lf 70925010329681) (lf 3473729))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 25841543503907) (lf 17047535718) (lf 25841543503907) (lf 25841543503907)) (lf 8560226109437932765320) (lf 1117020815994978472)) (node (node (lf 46731190509573) (lf 136349643374616) (lf 46731190509573) (lf 46731190509573)) (lf 106114751783085) (lf 51132995510293) (lf 13798705064517816729654)) (node (node (lf 15944730714125) (lf 14227767348) (lf 15944730714125) (lf 15944730714125)) (lf 104466155389082) (lf 6241869851) (lf 3326223)) (node (node (lf 6644129827) (lf 917571) (lf 6644129827) (lf 6644129827)) (lf 106115691421873) (lf 6913040483) (lf 3490121))) (node (node (node (lf 139271) (lf 10469212167) (lf 139271) (lf 139271)) (lf 90673421238057828838834188) (lf 6241755205) (lf 59930162339885)) (node (node (lf 84022336846697872777953286) (lf 125354795368476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4094074917) (lf 119311441649815) (lf 14020102025499227553852)) (node (node (lf 121508719730829) (lf 116560447045686) (lf 121508719730829) (lf 121508719730829)) (lf 68723839311917) (lf 68725987057741) (lf 3359011)) (node (node (lf 55528894341157) (lf 136352864600136) (lf 55528894341157) (lf 55528894341157)) (lf 55531042054213) (lf 1062977070777794724) (lf 3359063)))) (node (node (node (node (lf 1409392645) (lf 3506533) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 123159530176596) (lf 100617059377319) (lf 100617059377319)) (lf 1630279) (lf 57731273498665)) (node (node (lf 14026940557) (lf 15301640199) (lf 14026940557) (lf 14026940557)) (lf 4228243495) (lf 1695943) (lf 111225344864161882050265136)) (node (node (lf 88520954929289) (lf 11275206696) (lf 88520954929289) (lf 88520954929289)) (lf 4362526761) (lf 48933972287513) (lf 70926620958785)) (node (node (lf 18144022470681) (lf 136351925076026) (lf 18144022470681) (lf 18144022470681)) (lf 1564735) (lf 9298167940976811344076) (lf 3506485))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 15033303136) (lf 128104984289447) (lf 128104984289447)) (lf 128107132035271) (lf 128108608659657)) (node (node (lf 84672462880915) (lf 105563317338136) (lf 84672462880915) (lf 84672462880915)) (lf 62125695688749) (lf 5839167571) (lf 2040037)) (node (node (lf 87421711769747) (lf 11543642156) (lf 87421711769747) (lf 87421711769747)) (lf 11511308769138041061416) (lf 123709622493337) (lf 3178761)) (node (node (lf 106113677893785) (lf 17047224384) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866551) (lf 106390194929471084095537232) (lf 3178821))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 32438747488291) (lf 138555109113976) (lf 32438747488291) (lf 32438747488291)) (lf 876611) (lf 62129722712165)) (node (node (lf 86321931657363) (lf 94568469331996) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 12544200348022960848916) (lf 8121032793)) (node (node (lf 85837127663780156267462668) (lf 15435874356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35738222026781) (lf 104576584825608357357961242) (lf 3277079)) (node (node (lf 11476983971) (lf 16912449603) (lf 11476983971) (lf 11476983971)) (lf 869299194305052832) (lf 6913024035) (lf 3260747))) (node (node (node (lf 1433745) (lf 11543830572) (lf 1433745) (lf 1433745)) (lf 97318390292621) (lf 14027432133) (lf 138554371768524)) (node (node (lf 100615985504407) (lf 17046929436) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 118761685827734) (lf 14020102025498287898684)) (node (node (lf 8117414157133615939724) (lf 126456051843126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570810909) (lf 68725718556701) (lf 3309863)) (node (node (lf 95119098552483) (lf 14228774996) (lf 95119098552483) (lf 95119098552483)) (lf 55531042021381) (lf 108202919607636519910162470) (lf 3539287))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 125905424130181) (lf 15301640271) (lf 125905424130181) (lf 125905424130181)) (lf 112713432342661) (lf 128108608413863)) (node (node (lf 927837191354318982) (lf 12483354682) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304007577765) (lf 15906480325) (lf 13503521126143666798638)) (node (node (lf 118209782210711) (lf 105564391079976) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 66526426882133) (lf 2089150)) (node (node (lf 4228112411) (lf 105565599039546) (lf 4228112411) (lf 4228112411)) (lf 103916399599773) (lf 139103053766869) (lf 3522861))) (node (node (node (lf 13221568645) (lf 3506535) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 138552693194836) (lf 127005875364007) (lf 127005875364007)) (lf 127008023060679) (lf 66528037642341)) (node (node (lf 14027071633) (lf 16644104312) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 62128917192781) (lf 974947)) (node (node (lf 972865490711134356) (lf 100067101294636) (lf 972865490711134356) (lf 972865490711134356)) (lf 8120623129) (lf 66526426767385) (lf 3227907)) (node (node (lf 53330676293661) (lf 109964048269376) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405495) (lf 53332690034719) (lf 3359035))) (node (node (node (lf 1122313) (lf 3473779) (lf 1122313) (lf 1122313)) (node (lf 792726454291169416) (lf 15301738596) (lf 792726454291169416) (lf 792726454291169416)) (lf 114912455598217) (lf 136904835899593)) (node (node (lf 46731190509587) (lf 13892780056) (lf 46731190509587) (lf 46731190509587)) (lf 62125695672337) (lf 102157552558725185994768402) (lf 138555109966036)) (node (node (lf 102815008776339) (lf 12482723892) (lf 102815008776339) (lf 102815008776339)) (lf 94905178124558541550600218) (lf 123709622395033) (lf 3195149)) (node (node (lf 106113677861009) (lf 14362001475) (lf 106113677861009) (lf 106113677861009)) (lf 7084410014100092207262) (lf 123709890961617) (lf 3227975))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (lf 95669055742114) (lf 1794253) (lf 68727060930661)) (node (node (lf 117108525670533) (lf 10469531676) (lf 117108525670533) (lf 117108525670533)) (lf 3959857203) (lf 990910679573102740) (lf 8389615707)) (node (node (lf 121506840682651) (lf 102266795671606) (lf 121506840682651) (lf 121506840682651)) (lf 33539064438813) (lf 68725987057755) (lf 3326235)) (node (node (lf 55528357404707) (lf 13893173320) (lf 55528357404707) (lf 55528357404707)) (lf 680003) (lf 59930162274341) (lf 3342675)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 16643981391) (lf 56628540153895) (lf 56628540153895)) (lf 117111747289221) (lf 127558852591782)) (node (node (lf 5435957257) (lf 13422878792) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488486540) (lf 15906480269) (lf 131407076245678)) (node (node (lf 13745439023113) (lf 11274936360) (lf 13745439023113) (lf 13745439023113)) (lf 12282282134) (lf 53332287348761) (lf 70926889590881)) (node (node (lf 10805829783) (lf 13893058618) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 123709890928797) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 126458199326806) (lf 22542605918217) (lf 22542605918217)) (lf 1646665) (lf 66527500738601)) (node (node (lf 1543675923) (lf 2080903) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 101553310987325458780586000) (lf 1007699)) (node (node (lf 1269787) (lf 109962706092076) (lf 1269787) (lf 1269787)) (lf 3557105689) (lf 136904298930391) (lf 3326211)) (node (node (lf 88521357631641) (lf 117660629778496) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372719) (lf 12913148743045081579550) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 3375481) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044931881915957384) (lf 15435956326) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 128107132035209) (lf 1117020816129425608)) (node (node (lf 46730922074117) (lf 125354526933016) (lf 46730922074117) (lf 46730922074117)) (lf 91880723694654925561987088) (lf 46734814781461) (lf 7986798679)) (node (node (lf 981886983952621714) (lf 13422362676) (lf 981886983952621714) (lf 981886983952621714)) (lf 104466222637210) (lf 1794139) (lf 3244303)) (node (node (lf 1335331) (lf 15301640259) (lf 1335331) (lf 1335331)) (lf 4362477601) (lf 123709823778976) (lf 3408201))) (node (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (lf 33538393350181) (lf 5436448837) (lf 68727060930605)) (node (node (lf 47830836371475) (lf 116558702215196) (lf 47830836371475) (lf 47830836371475)) (lf 3557187605) (lf 103367511432038939215151126) (lf 2072701)) (node (node (lf 121508719730843) (lf 109963377180726) (lf 121508719730843) (lf 121508719730843)) (lf 35738221977629) (lf 53332555767885) (lf 3522845)) (node (node (lf 55528894308389) (lf 125357748158536) (lf 55528894308389) (lf 55528894308389)) (lf 1613893) (lf 13134568224772871192612) (lf 3473749)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 2080847) (lf 96218610196643) (lf 96218610196643)) (lf 7822338331541218279556) (lf 62129454243941)) (node (node (lf 9731940489) (lf 14362402902) (lf 9731940489) (lf 9731940489)) (lf 3288719399) (lf 778319) (lf 62129722695761)) (node (node (lf 88520954929301) (lf 123156577386536) (lf 88520954929301) (lf 88520954929301)) (lf 3691421737) (lf 66526963769429) (lf 70926889394241)) (node (node (lf 12819095703) (lf 125356808634426) (lf 12819095703) (lf 12819095703)) (lf 1135012671898730652) (lf 139103053717709) (lf 3391797))) (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 17047404630) (lf 92919941079177) (lf 92919941079177)) (lf 99135754527523827993837576) (lf 62129453998121)) (node (node (lf 10134659219) (lf 10200973336) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 1008921229322191048) (lf 679987)) (node (node (lf 32437673615379) (lf 123156845821996) (lf 32437673615379) (lf 32437673615379)) (lf 8120705065) (lf 136903762043033) (lf 3482023)) (node (node (lf 123705863954585) (lf 12885819456) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117023) (lf 53332689952801) (lf 3506497))) (node (node (node (lf 110511187435657) (lf 3473785) (lf 110511187435657) (lf 110511187435657)) (node (lf 32438747504683) (lf 16643981424) (lf 32438747504683) (lf 32438747504683)) (lf 8560262138234951729288) (lf 7315742763)) (node (node (lf 46732801187861) (lf 138548666662936) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 12544200349672429731908) (lf 2039929)) (node (node (lf 51129237069845) (lf 14362001460) (lf 51129237069845) (lf 51129237069845)) (lf 1548349) (lf 8255168603) (lf 3522835)) (node (node (lf 87650737709102135901454371) (lf 1597552) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 869299194305052832) (lf 7181475939) (lf 3162443))) (node (node (node (lf 9961593105864873607174) (lf 10470088732) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307602444) (lf 5167947789) (lf 68726792233005)) (node (node (lf 87421443301523) (lf 10469900316) (lf 87421443301523) (lf 87421443301523)) (lf 4094074901) (lf 14497276102) (lf 14020102025499227422780)) (node (node (lf 6936696433977169445004) (lf 117659958689846) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311901) (lf 53332555702301) (lf 3178789)) (node (node (lf 55528357404677) (lf 138551887888456) (lf 55528357404677) (lf 55528357404677)) (lf 46734143692805) (lf 1892455) (lf 3408215)))) (node (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 127005338443943) (lf 125358553464916) (lf 127005338443943) (lf 127005338443943)) (lf 56630687899719) (lf 66528037642343)) (node (node (lf 10805715081) (lf 15301927012) (lf 10805715081) (lf 10805715081)) (lf 7449468967) (lf 1958095) (lf 111225898279995991998988336)) (node (node (lf 119307817394327) (lf 136350717116456) (lf 119307817394327) (lf 119307817394327)) (lf 4362526745) (lf 66526426865689) (lf 70926084087873)) (node (node (lf 53328528793629) (lf 138550948364346) (lf 53328528793629) (lf 53328528793629)) (lf 35738356244527) (lf 9298167940976811344028) (lf 3522869))) (node (node (node (lf 1122439) (lf 3539313) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 136354475212896) (lf 97318121808009) (lf 97318121808009)) (lf 128107668906183) (lf 128108608659625)) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 6107603027) (lf 2040021)) (node (node (lf 102815008792731) (lf 136350985551916) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 136903762026697) (lf 3211529)) (node (node (lf 123705863938201) (lf 13422362691) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866543) (lf 106389051217826615441096736) (lf 3227973))) (node (node (node (lf 9887797112474236461060) (lf 3219847) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 58827831894059) (lf 17047683192) (lf 58827831894059) (lf 58827831894059)) (lf 876635) (lf 68727060930667)) (node (node (lf 117108257235091) (lf 10469408796) (lf 117108257235091) (lf 117108257235091)) (lf 106114751733905) (lf 12544200349672429617172) (lf 13872528070710259417176)) (node (node (lf 85837127663781805736230924) (lf 917556) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311931) (lf 14832853147) (lf 3522841)) (node (node (lf 93469629776035) (lf 16913031292) (lf 93469629776035) (lf 93469629776035)) (lf 106115624206496) (lf 1876069) (lf 3342667))) (node (node (node (lf 1302663) (lf 425991) (lf 1302663) (lf 1302663)) (lf 103915460059301) (lf 14832771277) (lf 138554371571884)) (node (node (lf 118208171548823) (lf 94569274638376) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 14430027926) (lf 16980353213)) (node (node (lf 8117414157133615890572) (lf 12214730806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570745373) (lf 105181121531399715726917660) (lf 3326247)) (node (node (lf 125905424130211) (lf 14362001487) (lf 125905424130211) (lf 125905424130211)) (lf 97926090784102505085681668) (lf 108203214755541699262988326) (lf 3359067))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7e18a831f116d 0x298e18a832112c1 0x29964bd862712fd 0x299e3138619149d) (w 0x299c522861f148d 0x25f430f897e94cf 0x286c2868a1c94d3 0x28ac28889ec94d7)) (q (w 0x143429089ea94db 0x16942e04a6d94da 0x15dc2e245698ad2 0x143c2784577894e) (w 0x135a287c6d301da 0x262c4cb899107ea 0x29c6110824e94df 0x70e0e181b3010d))) (q (q (w 0xd2e1c3834b051d 0x1e2e3a5885d0f15 0x1e5e42888650f2d 0x218c539c86510a1) (w 0x29de37486f494eb 0x1f6a53cc7350f31 0xc23087271096 0x29f643287ea94f7)) (q (w 0x206a3dcc73b0f71 0x2a063cd8a7f907a 0xc394c7290e4d 0x4cc542c7491507) (w 0x2a1e0af815b00c2 0x1dc392885f0e99 0x21bc3d04a898006 0x2a2e43788208f43)))) (q (q (q (w 0x2a3e2fd8a8d902a 0x17540f6820f0bd6 0x21944314a918da2 0x9aa54ac7b11527) (w 0x2a5e149828f03b6 0x219a54cc7390fe1 0x14dc4f54a9b94f2 0x2a7e1f784da953b)) (q (w 0x2a860dc81cd010d 0x8aa551c1c1010d 0x1cc43aa4aa583ba 0x19c149473180ee) (w 0x2a9e09f834e8eab 0x21a554c8410d71 0x7841284aab8392 0x2abe2be86f6955b))) (q (q (w 0x2182558ca990f39 0x1bdc4208ab390de 0xecc3834ab58d72 0x2ae639d879e956f) (w 0x2aee2c9858508d9 0x183255eca8b109d 0x21544294abf8c7e 0x2b0e07c830c9583)) (q (w 0x2032562ca93106d 0x204c4084ac790ca 0x1c1a3dbc7b71023 0x65c0844ac9873a) (w 0x19fa565c30b061e 0x217c3ec4acd8916 0x2b3e03b84610e9a 0x20d2568c6850d06))))) (q (q (q (q (w 0x14d45194ad390de 0x72c0954ad58a96 0x72c51c4ad78a8e 0x221c00b4ad99366) (w 0x215440c49899312 0x9dc2f7878315b7 0x152c2a08a248f07 0x27164e2801695bb)) (q (w 0x4a256fca7d10a1 0x1faa570c54101be 0x1d82563c5c5158e 0x145c26f476190be) (w 0x109c3074ae38ae6 0x2b9e2be86fa95cb 0x12f426d4ae986fa 0x57a576c50715d7))) (q (q (w 0x106a577c37d0af2 0x2bc622c845708fa 0x82a579c3ad0e0d 0x2bd6128824f03b2) (w 0x20dc57bc865102d 0x1a8c57dc5f115f3 0x2bfe16b808695fb 0x1e12539ca73102d)) (q (w 0x2c064348785907a 0x11623b7c73b0edd 0x93a581c49b093a 0xc3a582c2d7043a) (w 0x6440434b078432 0x21aa585c2a91613 0x8641844b0d9026 0x8741d78310961f)))) (q (q (q (w 0x206c41e87ee9623 0xeae1d580869627 0x17b258ac80d0b89 0xfb422b4b179502) (w 0x2c6e00b8b1987d6 0x4aa58ec3b30e09 0x17b258fc1cb0a92 0x26cc590c5d50c32)) (q (w 0x2c9641e88689647 0x2c0613b8b010de9 0x1dae3f688550ed5 0x1bda593c54b0dc5) (w 0x1bda594c4dd0d5e 0x2a342ff4b2b8dd2 0x2cbe10c8016965b 0x13ea598ca9909b5))) (q (q (w 0x1c6c4af4b33884e 0x1ccc42886de966b 0x1f2641787c8966f 0x115c22c84050975) (w 0x1c1c52144059606 0x2ce6110824c9607 0x93259dc3c50619 0xabc0434b3d83fe)) (q (w 0x2d0655882fc967f 0x25025a1c0dd165d 0x235a5a2c36d06e2 0x19343714b4786e2) (w 0x8740434b498a96 0x2d361d3830c9697 0x1712410cad31041 0x942569c7130ae2)))))) (q (q (q (q (q (w 0x21a5a7c24f03b2 0x235a5a8c3b5076e 0xd644944b538d76 0xec41eb4b5586da) (w 0x2d661ce83d296af 0xc2258ac7331629 0xc325adc21d0772 0xb4c0434b5d877a)) (q (w 0xd4c0c88b3e96bf 0xf6259fc18d069e 0xea41d54b6185ae 0x2d8e13283528757) (w 0x91a5b2c13f06a5 0x4fc0434b6783fa 0x2dae38389bc96d3 0x21a5b6c3bd1379))) (q (q (w 0x1b7a5b7c3bf0782 0xb641f04b718c2a 0x2dd609f819896e7 0x2c0e0db81911605) (w 0x1cce39987eb09b5 0xd323b6c7390ed9 0x1f642304b778772 0x2de657c86a28fb3)) (q (w 0x2da25bdc2530699 0x98c5bb4b6984c6 0x4fc1dd834e96ef 0x1bda5becb77010e) (w 0x9941a64b7f8d62 0x2e0e0e583e09703 0x2ca25c2c2d916cd 0x1cd439c88670fe2)))) (q (q (q (w 0x1fb239cc7990f3a 0x2e1e4338b2990aa 0x1ac435b86f709ba 0xf4a39cc73905fa) (w 0x93a54ac6f7152a 0x26c25c4c2b50556 0x1ce25c5c1bd037e 0x7bc52447398ae2)) (q (w 0x23c21a4b8d92c2 0x12f4277408f886e 0x8bc0e88214971f 0xadc158834c845f) (w 0x2a6c37a4b918d22 0x2e4e173836505fa 0x2e5621686450851 0xb345cbc4ad0d45))) (q (q (w 0x2e6642f8724859b 0x2cca5cdc5d50bd5 0x1f5c2304b338202 0x21743de47238e46) (w 0x118406c84010fae 0x1b9c37284d909ae 0x1fac43186f30d5e 0x2941558086973b)) (q (w 0x1442058456973f 0x2e8e110860e9743 0x1e9a5d2c7a110c1 0x3f40434ab39566) (w 0x1c8442e8758974f 0x21a06dc00301b6 0x81c1264759814a 0x29d437a4ba98c92))))) (q (q (q (q (w 0x189c33386df1757 0x71c16f83de975b 0x2ec6245846c975f 0x1fd25d9c3a7069d) (w 0x21743a24bb590de 0x12b4230805f0fae 0x1ab437a47d7894e 0x205c4318bb78bd6)) (q (w 0x2eee31f82489773 0xf641f083b71545 0x18f43074aa3871a 0x404187463d884e) (w 0x18dc2548438977b 0x6de0db8aaa977f 0x1bec555c6ad0bd5 0x1cdc433881b1783))) (q (q (w 0x1cd63cc879b0e6a 0x9aa39bc193029d 0x1f72135c2ad03ba 0xc2a395c4610e56) (w 0x47412347998432 0x2f0e15d83d68fbb 0x2f161a28277073a 0x2f1e09782530691)) (q (w 0xc325e4c0d109b5 0x1b2452a4bcb8202 0x2f3e1fa84de979b 0x2f3a5e8c3f515d5) (w 0x19ac2f54bcf8a2a 0x15cc5e74bd38baa 0x1cda5ebc0d717ab 0x18a42f847378176)))) (q (q (q (w 0x40427d4bd987ea 0x2f762ea85e897b7 0x296a5efc4bd09ad 0x1f6c2304be18e36) (w 0x2f96366898497c7 0x17125f3c105061d 0x2b7c26c4be98952 0x1b7c5398b9a97d7)) (q (w 0x2fbe110830a97db 0xf4a152c2a504d1 0x2a0417e4bf18f72 0x2fd63a6807697e7) (w 0x1d7a5fbc32b1379 0x199c37a473b8e76 0x2fe62918be88ebf 0x1bcc40dcb251035))) (q (q (w 0x2fee40d85e8964b 0x1e2c03b4bfd8dea 0xb54043478b859e 0x107c2ff4bff85ba) (w 0x300e0e083aa9803 0x1a8a602c6671499 0x302637a8c07958a 0x30163248c0514b5)) (q (w 0x1362605cadb0bd1 0x303e37d8c0d970e 0xc3a5eec3f517b9 0x1abc26c4c11841a) (w 0x30562a286e29827 0x29ea60bc57109b1 0x115a60cc5db0bba 0x152c3268c1b80b6))))))) (q (q (q (q (q (q (w 0x136c58985e8983b 0x307e25e850507ea 0x1ad437d881b0bd5 0xccc46c4c218d62) (w 0x30961af8a769847 0x1bda613c3651655 0x30ae60b8c29970e 0xc3c18682b31611)) (q (w 0x30b619789649613 0x2ee2617c32f1245 0xca44b24c3190ca 0x1f7e3ef84609867) (w 0x1bda61ac3711379 0x248a61bc6e90af2 0x2ac426c4c39866e 0x30f635f8a289877))) (q (q (w 0x259261fc3291245 0x2c544314c4186de 0x28dc3698984962b 0x295436889849887) (w 0x21c1e08aa6988b 0x18ac48382d305b6 0x239449585e9137a 0xd5c1be837b0d5a)) (q (w 0x309c37e86f3130e 0x1fc4409886b103a 0x12f4281857109ae 0x199c389888b1356) (w 0x182c20e84ea954f 0x1bcc4da85b30c8a 0x1acc2ea89a7120e 0x12a434081ef0d5a)))) (q (q (q (w 0x1a8c34d85f10bd2 0x1fd44338839102e 0x2144437885510ca 0x189c36f884f10a6) (w 0x1afc4dc850d0d96 0xaec3898aa7135a 0x26f2553c9490cce 0x31263408c478e06)) (q (w 0x214c42a88390d36 0x143436586270dbe 0xbec5554c4b9372 0x218c60b86fd0de6) (w 0xbee2b887eb102e 0x152c326805b08b5 0x199c17b86fc9557 0x8340238232989b))) (q (q (w 0x26d4320860d08b6 0x215440c85eb0baa 0x241c0f78c4d10ce 0x34445e854b1556) (w 0x17aa119c9a70cce 0x1bcc3568c4d85ea 0x204c435881d0dfa 0x1a041198c170fe2)) (q (w 0x20dc351869b0942 0x1c4c17d88650f02 0x8ce2b886670576 0xb6c18c8b7d12d1) (w 0xdf41bd88e51256 0x309c37e898706ae 0x305c3f8881310d6 0x15c444589ab01a2))))) (q (q (q (q (w 0x4ac07584f08f03 0x1714379819b0d4a 0x204c3fa880d10d6 0x1fac3f8886f10ca) (w 0xa9c3064c4f8fd2 0x23940d78087173e 0x305c05f80d7025a 0x1284054841d189e)) (q (w 0x152c5558c1d00b6 0x26d44838781117a 0x8cc30a86170c56 0x140c2b886c7134e) (w 0x26ac26483f5097a 0x177c38986ef1116 0x252455383ef0cce 0x26b435f8c4a8467))) (q (q (w 0x26dc38986670466 0x2522119c2bb1362 0x1af44dc87818662 0x1fac26b4aa79366) (w 0x21442fa886507de 0x1a5c49586df040a 0x1af44dc865b0cde 0x13c234bc6c5135a)) (q (w 0xc3c30780eb083a 0xc6c4da89690442 0x1fdc41b869b0c3e 0x129c34b8b9d10ca) (w 0x252438989a91346 0x1af44dc86cb0a1a 0x1b144d68571097a 0x1a5e4d989a70c96)))) (q (q (q (w 0x2e7637e82f7182d 0x20ec41e88690fde 0x312e2b887130d3e 0x261c4de83c10e0d) (w 0x1fc4409886b184e 0x17d404383ef09ae 0x19bc495820505b6 0x192c34b8c4b0cb6)) (q (w 0x1c4c44589ab134e 0x1af44dc850d1292 0x1b144d68571097a 0xaec55389071366) (w 0x20e234bc2ab0d02 0x1a84553c85310aa 0x1a5c31984a90dbe 0x143415d87130d02))) (q (q (w 0x26cc35e89b90d96 0x26c44db8233188e 0x1a5e18d89688467 0x261c4de8707077a) (w 0x21544338c27188f 0x93a625c57110a6 0x26d41108c4f80b6 0x25a448388bd134e)) (q (w 0xccc30a86330c3e 0x312c36f831b0662 0x26b44a4850d0d96 0x26cc35e86c51372) (w 0x8cc4d889b70e26 0x314662486989897 0x1c4c17d8865106e 0x183a17dc4bd0cce)))))) (q (q (q (q (q (w 0x25a4110824f0882 0x1b8c59388bd0632 0x18ac4da89a7120e 0xbec30a86170c52) (w 0x1bbc2ef84c90d8e 0x4b405b810a85f7 0x35c0d64c538256 0x8cc17d4c5581a2)) (q (w 0x8ce4d889b71896 0xbee36586270dbd 0x1afc4d682331291 0x215441c8c508467) (w 0x26e431382fb10a6 0x199c4d887130466 0x26e2119c9b71896 0x140c28689ad0d7e))) (q (q (w 0x13ac2d4807698a3 0x114442f841d0e9a 0x26d400186410e4a 0xafc35385d50bb2) (w 0x18ac0f7869b0bd6 0x22f42a58b49120e 0x34406480d907de 0x1fb440c8c1709ae)) (q (w 0x219442a87f5106e 0x2184431886710de 0x1c4c4d489a31112 0x1d362b884bd0cce) (w 0x241c2878b491179 0x313430b862b0846 0x207438383bd12d2 0x1fc443788130fea)))) (q (q (q (w 0x1f1c17b8c170fd2 0x26f423087db1096 0x261c35686e70dca 0x1d3461386fd0de6) (w 0x26a44d188891892 0x1284333871318a2 0x12a44d384ad094e 0x26b42b884bd1292)) (q (w 0x1324363450f8d7e 0x8cc28786ef0bbe 0x26dc4d88c4b18a2 0x312642587be8e9b) (w 0x11840fc87db07fe 0x1b9c37285eb0bd2 0x1acc2754c4d8d5a 0x1b2c5cd85eb0846))) (q (q (w 0x13ac2ea842298af 0xc1ff84c50bd2 0x1efc62b81e903f2 0x1efe36587c70e4e) (w 0x315e42e87210005 0xffc35c87bd098a 0x17a40f481f905e2 0x1f6c23085d70bd6)) (q (w 0x159c2d987bf1096 0x252462686f30dea 0x210443388170e9a 0x21bc42a88650fea) (w 0xbec427885310a2 0x143c4dc86cb0c4e 0x199c11984a9094e 0x22244db87131896))))) (q (q (q (q (w 0x26c462889a91346 0x19c0dd817e8467 0x1b2c38786de85e3 0x130c2d284ea8a1f) (w 0x94402d88bc8e9b 0xd9417e47bf8666 0x9940ef481785ce 0x7f413282889897)) (q (w 0x1adc17784da989b 0x31661de870698a3 0x18f262dc70d136d 0x119c2cf4c5d8442) (w 0xc6c4bc459f8b46 0x317e4d88ab70b47 0x5a630c6a50ded 0x9445a780fb040e))) (q (q (w 0x318e16f8055024a 0x319610f868b0c19 0xaec633c4a90d45 0x5bc02d83d712de) (w 0xedc07f8199024a 0x18fc6318c65010e 0x240c33785eb12f6 0x22144bf897d12ee)) (q (w 0x167c0de896d12e6 0x5bc1eb4c698dde 0xc440cc81250476 0x5be1d981bd01fa) (w 0x88402a8a0b010d 0x2c4418881250086 0x4045f78a2e9417 0x167c0de816f1416)))) (q (q (q (w 0x1a3a0b7c3b30dde 0xc2c38582b50c0a 0x1b2459b4a0b8766 0x18fc37e897d10c6) (w 0x31ae4bf89030cde 0x282e2fa86151416 0x16c29a84270809 0x18cc5348c6312de)) (q (w 0x1aa425e86df12ee 0x215442887ed09ae 0x1bf4431886710ca 0x22144bf89030cde) (w 0x10342a6812c880b 0x1a3c11280170096 0x3e407e82b5010e 0xc2c38580410202))) (q (q (w 0x17cc20283b3061a 0x2fc1f786d70992 0x11a450583ef0e72 0xcc4387859d08d6) (w 0x167c0de826d159a 0x145c18d86ef0992 0x31aa2f9c56306f6 0x121450547398c2a)) (q (w 0xcc438785f308c6 0xc6c377826d159a 0x17ce2b1837b0a2e 0x143c505ca750df9) (w 0x8e448e89150cde 0x1c3c186830b0202 0x11ac2ce4c638c2a 0x1dc462a4c6b88ca)))))))) (q (q (q (q (q (q (q (w 0x12ec42e808918ab 0x128423f87c30b8a 0x107430f84550846 0x13c42878c170b52) (w 0x203442887ed171e 0x21bc43288550fea 0x10bc430886310ce 0x1b2c25e854d0dfa)) (q (w 0x247448a812d0cde 0x2444484890f10f2 0x81c07080250066 0x40407c81d9002e) (w 0xc2c63180eb0082 0x167c1bd86d7061a 0x158c28b83310e1e 0x17cc37784c918d6))) (q (q (w 0x13242cf81bd0766 0x1b7a631cc5f0dde 0x31b6534897d0d92 0x143c36f86a718d1) (w 0x31a63878c6d0bee 0x128442e8c550b89 0x107421184550f86 0x2e3c2788c170b52)) (q (w 0x21c4bb8089097a 0x49407580f701f6 0x1b64319896f00b6 0x37420283ef18d2) (w 0x17cc0ff8207002e 0x206463685f718ca 0x203441b88510fda 0x21bc43288550fea)))) (q (q (q (w 0x1bf4430886310ce 0x25fc48187390cde 0x25ac4b88973110a 0xcc43878c631106) (w 0x13242cf81bd18d6 0x317c28b831b0dde 0x31a2202c56306f6 0x215441b88511032)) (q (w 0xbf44338865017e 0x1cd461086fd1772 0x25fc532897b0cde 0xdec18d83310e1e) (w 0x19bc2f545f38ac6 0x2fc0b7891d1232 0x21543cf881905fa 0x1bdc43688670f76))) (q (q (w 0x1aac35286a70d92 0xcc4387850f0dbe 0x5be2f9856306f6 0x1b66339866f148d) (w 0x24725dcc4bd09e1 0xb7c0434c5597de 0xc44582824f01fa 0x28244f7822100b6)) (q (w 0x189c3198919113e 0x5bc30a8a6718aa 0x1bf4431886510a2 0x10142f983b30db2) (w 0xcc4387837b0992 0x5be2b18c5f0a2e 0x8844f7805b0499 0x291c30a8a670c66))))) (q (q (q (q (w 0xbe435484d8880b 0x218c43288510dbe 0x17ce43388550fda 0x17cc202831b14c9) (w 0xdec36c89190dfa 0x78428b83310e1e 0x1abc26b440583ea 0x219443387eb0dee)) (q (w 0x2826429885110aa 0x1fc63f88b0d0df9 0xbe44bf84df0cde 0x1c3c28b837b0636) (w 0x10140f085f507de 0x299418d873894cb 0x145c198870f06f6 0x8f41eb4739880a))) (q (q (w 0x24744cd83830616 0x17cc61386fd0cde 0x1b7a11ec37b0c2a 0x1c3c28b85f318c2) (w 0x299e1c1834e94cb 0x1a3c15582b50491 0x137a586c91d17de 0x21543f68c5585f2)) (q (w 0x2c3433786fd10ce 0x12142ce84690e16 0xecc11e85f507de 0x5bc0f084050e72) (w 0x1c3c2cf837b037a 0x158c62f85170662 0x1bbc264826d159a 0x17d41f78c5482df)))) (q (q (q (w 0x7d42f988cf0c2a 0x1fb4387851703c2 0x230a11ec86710aa 0x187c31988d118ba) (w 0x1aa425e86df1196 0x234430f850e880b 0xc2c08282211196 0x7fc1038017061a)) (q (w 0x101426b83ef0bea 0x1ce6439870f0a2e 0x189c2f586a70dbd 0x1b7c36488d0961b) (w 0x233c39c86150c7e 0xc6c45c83b3161a 0x21443f68819047a 0x218c433886510aa))) (q (q (w 0x234c459866f0dfa 0x1c3c199837b02de 0x158c62f85170662 0x13241368acd18d6) (w 0x884187416f8dde 0x315608089b50e73 0xc6c4d786c912d2 0x1c3c28b850f0dbe)) (q (w 0x2fc097817698bb 0x1ba45c983450136 0x21c0f08b9f05ce 0x18341278987072a) (w 0xe741de83c5049a 0xc6c4b48bef0442 0x26d44d3805b18ca 0x317430a861f0c66)))))) (q (q (q (q (q (w 0xcc4483826d0dde 0x21bc3d3888b1356 0x218c432885110c2 0xdec387866f0dfa) (w 0x158c0b788bd136e 0x132462f859f0666 0xfc092416f8dde 0x18944da4c5d8082)) (q (w 0x21c0b98c5c98bf 0xeb41da83b70732 0x2aa62ec3df07c2 0xc6c4b94c6180aa) (w 0x5d46308c5d18c7 0xf7c1f083ad0732 0x4aa0bac6ef0396 0x2212634c041007e))) (q (q (w 0x2ed44274c6d8636 0x31c65a8870698df 0x5d416f8c6d18c6 0x5d60b7826d0d2e) (w 0x5d4631c31b1171 0x3fc04341758666 0xb5c02d8ad70082 0x172424d8c5d0972)) (q (w 0x5cc1cc4c5d88fe 0x2ebc1f0812d075a 0x172462e82df00aa 0x126c6384c5d8b8e) (w 0x1ec02a8c5298db 0x317434b8c6918da 0x171c2e4826d0dde 0xccc0ba8c630d2e)))) (q (q (q (w 0x8845de417582de 0x1b2462a89ae98a7 0x4040954c558d96 0x13e2631c05b18bb) (w 0x141c4d78c698202 0x12d42e84c6d8a02 0x93c0db82e318e7 0x88402d854718ca)) (q (w 0x187c31989b5134e 0x219442886df0c2a 0x1c3433786fd10c6 0x222c4d5826d136e) (w 0xf0c1e2808685c7 0xc2c07c8b2e98eb 0x1540278c75061a 0x31de07e830c965f))) (q (q (w 0xb8a63cc307048d 0x31a2171cc6d0ac6 0xb8c36589af0a62 0xb7c57f42e3956e) (w 0x31f655b88bc98f7 0xccc1bd817505c6 0xcc4483416f82de 0xb8e0b78ab702eb)) (q (w 0x31fe18d83311205 0x21a0b7c16f05c6 0xc34171c3b1075e 0x3206080812b00ae) (w 0x320e2a381cb18fe 0x16c56b81011309 0x22bc0b78c830636 0x183a641c16f1432))))) (q (q (q (q (w 0x3f4043860b056a 0x13c463f891b083a 0x4b4075805b00ae 0x185430f80bf024e) (w 0x141c19886df09b2 0x320c51b86cb097a 0x72c2a388af1432 0x218443787f502de)) (q (w 0x1fb4431886510a2 0x19bc37e886710aa 0x26f42b1837b0e1a 0x1fd60b7833311b2) (w 0x141c36f861f14a9 0x218c43288510d96 0xdec386866f0dfa 0x14d402d812a9907))) (q (q (w 0x29a4517891b0202 0xcc436f831b0c3e 0x1bf4431886510a2 0x29a61bd870d0cde) (w 0x1b7c0de861f1369 0x218c432885114d2 0xdec386866f0dfa 0x29a430f88d094d3)) (q (w 0x2f3452185170dbe 0x218c43288511906 0xdec386866f0dfa 0x88431e88ce94d3) (w 0x232c11e88b9161a 0x219c42a88191166 0x218c43288510636 0xdec386866f0dfa)))) (q (q (q (w 0x109c27b423d8662 0x28dc40cc5350c7b 0x5bc2cf8a69047a 0x132413687f5159a) (w 0x290c2b183330dde 0x290a11ec16f0fea 0x5bc3fa823d0a2e 0x4940cb8086847b)) (q (w 0x6f458282df17de 0x93c4de8a19115e 0x248c46c805b0442 0xc6c30a80bf130a) (w 0x141c19886df09b2 0x29a411e86cb097a 0x132437787f50b3e 0x2194428816f0666))) (q (q (w 0x219c42a87ed10c6 0xdec386866f0dfa 0x10a4307423d8ac6 0x223c4b789c10442) (w 0x185431989e7121a 0x141c19886df0636 0x219442884e90d96 0x1c3433786fd10c6)) (q (w 0x18cc4fc47f586f6 0x218c43288510dbe 0xdec386866f0dfa 0x29a639c892293cf) (w 0x28dc4c281010662 0x1fd44f386cd11b2 0x279e28d89f88feb 0x18cc4f847f58fea))))))) (q (q (q (q (q (q (w 0x279c36f4acd8c3e 0x8f43fa8bcd159a 0x1bf4431886510a2 0xdec2b1870d0cde) (w 0x5bc52d816f0666 0x8f601780e882df 0x1fd60de81cb0b3d 0xc3418580fd1695)) (q (w 0x2b3659b886293cf 0x2cde24f849d0c21 0x2d2e35b82ef09b1 0x17d2641c4bd09b1) (w 0x3ec27c4c85840a 0x1acc26785ec990f 0x178e2f186fa9913 0x322e386831b12fd))) (q (q (w 0x22e220dc3eb0835 0x1682646c31b0666 0x323e055848d00ce 0x25da648c06702ed) (w 0x1672649c6cb0d9a 0xd3a64ac46308d2 0x2da41474c978abe 0x145c2838a2a96d3)) (q (w 0x145c28f88cc9933 0xa243228aa49937 0x32760fe8b4f170a 0x132464fc7f507c1) (w 0x13242cf838d0dde 0xb6463f4ca18dde 0x11fc25d4ca19942 0x1d4641787509947)))) (q (q (q (w 0x249a417cca10d2d 0x5bc4178ca18636 0x1fd4639482f991a 0x11a42d04c738a8e) (w 0x28641d5446388c6 0x309c4d04469875a 0x29d437b45a18ac6 0x10401f8ad6994b)) (q (w 0x32741598b84994f 0x5c407083d7002e 0x5c602d82d9071a 0xab4146848b0cf9) (w 0x91c32586450456 0x24101802904a2 0x2b5c05b817101d2 0x25b416c805b025a))) (q (q (w 0x1fd418d8c7f194e 0x328437784c90a8e 0x25b44b98aba82e3 0x20bc0b88c8c8457) (w 0x1dc20b8c16f0d2e 0x1dc0d6874b10ba 0x146c28b89ec8cfb 0x2b5e319897e8ee3)) (q (w 0x322426b4c9d8be6 0x329e57988fc9913 0x1fd41c08b7318fd 0xbf2654c6ef0992) (w 0x8ac47080d7193a 0x309c43687bb0f3e 0x32a44b382e706ca 0x1a5c18d896f0a36))))) (q (q (q (q (w 0x323441781710ac6 0x8ae1d6870882e3 0x20be1be836511c5 0x5bc6508c8b02e1) (w 0x322e0128c8e82e3 0x1894647cbef1369 0x322e6458292993b 0x322c13c80a10069)) (q (w 0x167400b848508fe 0x59c0b5816d0282 0x2df464b82651762 0x31ac1de834d069e) (w 0x5a0b5c387192a 0x5ac4de416d84ca 0x1bbc26481711116 0x2df61c38b7c82d7))) (q (q (w 0x1c0c347864514e1 0x6ec630847f096e 0x2cbc1e18c7500ce 0x1b7a538cc6b192a) (w 0x1c1a597c6c90c3e 0x1bbc44589bd14e2 0x21c07e830e94e3 0x88453882d305b6)) (q (w 0x22f44838b2f136a 0x219442883330662 0x5ac4c38c2710c6 0x26c428b870f136e) (w 0x32540b885631116 0x291a0b5c6ef0992 0x7041f04a7183de 0xe3464a82e31763)))) (q (q (q (w 0x5c41ec86ef0992 0x21ca635c16b071a 0x1bbc1998c6b193e 0x31ae0b5838d0992) (w 0x22cc17187f507b5 0xb74199833110f6 0x5ac1c68c6b05b2 0x5c426486ef192a)) (q (w 0x31ae53a86f282d7 0x322e3868b2f191d 0x26f264ac05b0259 0x26ac0b88c9f98ea) (w 0x26ac55d4ca19116 0x268255dc16b134a 0x7141f04ca98766 0x28641714cab871a))) (q (q (w 0xc22656c3b3115e 0x21c184c0410086 0xb7465683da995f 0x32ae1c681c51956) (w 0x22ca658c7071341 0x2aea659c3330662 0x5ae0b8816b1956 0x2dc255dcb6d02e1)) (q (w 0x814432825110a2 0x2eb461389b310c6 0x15463689b70e1a 0x1ba4472837d0ac6) (w 0x5ac62a8abb130e 0x118c0b88c9f02e2 0x1bbc0b5888b0992 0x2dc61e189bc9577)))))) (q (q (q (q (q (w 0x5d2636c88b036e 0x2aee19988bd1576 0x2aee55d82db1941 0x5d2650cb6d130d) (w 0x4044d74abb9576 0x32ae28085070256 0x2daa606cc0d0ded 0x1c3452d4abb9576)) (q (w 0x18cc2f982fc96d7 0x27e417380d70a36 0x1e7c52d89a111fa 0x168465ac86d0f76) (w 0x167c2b18c7316d6 0x20bc1d986ef0992 0x3a4092459f874e 0x340208005007e))) (q (q (w 0x118c2cf82e28b43 0x132437787f50b42 0x167e198892288c7 0x13243fa846307bd) (w 0xecc61144638dde 0x16843838c228b43 0x1234147446388c6 0x1c1c2cf45a18916)) (q (w 0x118c16c82dd195a 0x1fd6083830c88c7 0x5c40b584631575 0x118e55b894282d7) (w 0x5bc0b8816b1256 0xc394876282d7 0x5c606c816f8272 0x4fc06e80f70179)))) (q (q (q (w 0x98c1328087002e 0xe1c149828b00d6 0xa2e1c3829300ce 0x5b2142c2850699) (w 0xbc414780dd01c2 0x5f20b6c38700ce 0xd32394c38716d2 0xa2c0b687290502)) (q (w 0x2e0400b416d870e 0x5fc1c380dd01c2 0xa2e4378aa88503 0xa12394c141069d) (w 0xb6c0434285870e 0x5b414282808ec7 0x5b45b6869682db 0x222c4d589a502d6))) (q (q (w 0x2fac597416d870e 0x26bc65589b5097a 0xc2c08080550442 0x241c5b6830d13ce) (w 0x23942be80d70662 0x222c4d589b702da 0x6ec5be416d8d2e 0x185450486de8503)) (q (w 0x80c01a825107de 0x8644d780170d96 0x27c08080f9022e 0x279c186830b0132) (w 0x26944d8851716da 0x222c14088e50afa 0xee44f342859356 0xdf414281c9036e))))) (q (q (q (q (w 0xcc4483828111ca 0x1a5c44589ab02da 0x19c64f416d98b6 0xa1605f81790503) (w 0x7ec390885d0eed 0x13042f280210006 0x305c26f8a6503a6 0xa142b88365102e)) (q (w 0xe741a28343025e 0x268c444826d02d6 0xb9c34b888b1356 0x1e9c19883650dd2) (w 0x2194428886110de 0x21b43dd879f10c6 0x309c43388550fda 0x26da0e9c9b10ae2))) (q (q (w 0x74c19889071916 0x309c431886510a2 0x261c34b89b10ae2 0xa0414641d382da) (w 0x205c129865b03c2 0x219c3cf83430dea 0x21bc42a87bb0f4e 0x26ac427885310b6)) (q (w 0xd9437482e71116 0x317c4d34281873a 0x241c12487bf0442 0x49a142c6150662) (w 0x3e406e89a70a8e 0x7f44d980170c5a 0x269414282050406 0x1c8619889071116)))) (q (q (q (w 0x1ae439381d50005 0x36406484cd1096 0x195c23082810fb6 0xe741a283430aaa) (w 0xb9c4d489a31112 0x213c43788410f4e 0x219c37b857b0dea 0x1ba41b2885310aa)) (q (w 0x5e45e3828c83ab 0x222c4d589e68503 0x1ac070828088c3 0xa045a182468e4f) (w 0x1c9c230806700aa 0x26940b5881703c2 0x1ba417386971116 0x196c0b6898706ca))) (q (q (w 0x1ae460c8c8e8503 0xa0406c80c9099a 0x1bd42bd81d50ad6 0x2104433879f0dee) (w 0x21bc42a87bb0f4e 0x1b7c427885310b6 0x22240e98c550e42 0xb9c34b89a91346)) (q (w 0x5b44c383650dd2 0x17ca0e9c331120e 0x1e7c40b81e1050a 0x35c613886d0f76) (w 0x74c0eac8e50afa 0x74e0b689870d2e 0x32ac140c05b134d 0xcc448381d30a36))))))))) (q (q (q (q (q (q (q (q (w 0x26ac64f41d38d2e 0xa0412742859116 0xc42140c615193a 0xa0428789af0202) (w 0x218c4328851050a 0x15c40438c27043a 0x26ac5c581bb035e 0xcc448381d51116)) (q (w 0x874636831083ab 0x26c44d781b70202 0x241c0ea85170a0e 0x222c4d581d30662) (w 0x316c0b689870d2e 0x74e082830c82db 0x5b40eac3331179 0xa0635a85ea82db))) (q (q (w 0x327a142c8670df5 0x26ac198890705b6 0x11860b686971116 0xcc448382db13cd) (w 0x26ac2308333117a 0x5b60b686971116 0x1e9a230c0a51615 0x1eec3d6472190de)) (q (w 0x18bc31a8a468e4f 0x1e9e02a8b848eef 0x1eb60b6838d07c1 0xa3dfc04d048d) (w 0x2e643ad47258e4a 0x1d4403b475b8006 0x1f6e2138c1a8ea3 0x210625e80ed09dd)))) (q (q (q (w 0x2d2c30a8aad05f9 0xeb44c24a098dbe 0xe0418d83d7074e 0xecc1ef4a6582da) (w 0xc6c47088fd1553 0x16c56b896e955b 0x13642f986a91412 0x21443cf87ed102e)) (q (w 0x219c43287bb10aa 0x259c613886310da 0x17ce18d8c7f191a 0x1aa4504805b1969) (w 0x21443cf87ed09b2 0x219c43287bb10aa 0x167c613886310da 0x1bda2cfc82f1342))) (q (q (w 0x219c3f588639826 0x214c428885510ca 0x1a943548c0c8fd7 0x17cc554859e90a7) (w 0x1014469459f905e 0x136426f85e5119e 0x21543cf87ed102e 0x309c43688670f76)) (q (w 0x1b7c2cf8cb31176 0x35c2f987eb10a6 0xccc4178aad0afa 0x167e2ea85fa880b) (w 0x17ce18d85cd12f1 0x2aa451b8c6313f1 0x1e7e283851b0a02 0x244448a8c811219))))) (q (q (q (q (w 0x140419885f30f3e 0x17ce28385170a36 0x17cc6468aa91845 0x5ac3d68a65080a) (w 0xfb4215416d82da 0x10a61f68428880b 0x1a42215c3ed0859 0x127c346442d893e)) (q (w 0x10661f584188be7 0x29aa20ac3eb0829 0x127c347468d9932 0x8a602182288d1f) (w 0x42a348c2ad1549 0x104084410b8082 0x12de24d84b68213 0x12e225dc49b0975))) (q (q (w 0xfac20b44b98936 0x1e7e24f8b9e882f 0x328a3d6c3bd0e15 0x124c257449b8936) (w 0x108601e8420895f 0x1092211c03d0845 0xdc0244425807a 0xffe1f183fe8093)) (q (w 0x16ba2d6c4970b59 0x126434445af892e 0x10061f184008d13 0x1a1a258c4930961) (w 0xf9c26346878932 0x3d601c80f4898f 0x2e5210ac03b0429 0x18645cd47ed87da)))) (q (q (q (w 0xde01b822e90a7 0x3212117c5411741 0xe9c5334a098c7e 0xb3638f82cc94cb) (w 0x1c1a287c50d0a1d 0x14244204a67878a 0x29ae30e8a909083 0x2cfa548cb1915e1)) (q (w 0x127c5c84085810a 0x2ab61f48c18954b 0xa3ebc4930fad 0x1cb4001472f8e5e) (w 0x1cb63a780768007 0x1da3a5c74b00ed 0x1d5c05a40778ea6 0x75e3ba81d6816b))) (q (q (w 0x131a151c7890545 0x1f9c263474f8fca 0x15763ff855c898f 0x1ae232cc82b0cb1) (w 0x211435c47539086 0x1dd642486b88eaf 0x1b5235cc8470d71 0x21bc0eb46d5909a)) (q (w 0x1576437855c83af 0x20923c4c83d0fa5 0x20f441d47d3907a 0x1f5640987d48fcb) (w 0x1d4a3f3c8130ff5 0x21543e8475390ca 0x1d5e42a87568fa3 0x2d23c3c7bb0f0d)))))) (q (q (q (q (q (w 0x21743e140b58f76 0x1d2e42e874a8f77 0x1c923a3c85f0e8d 0x217c3ec472590be) (w 0x1f1e42587c68f87 0x1dea3bcc84b0ef1 0x212c3d2477b9096 0x1d0640387408f4b)) (q (w 0xa3ecc8070fc5 0x201c03b4003900e 0x1d0e3d7874280ef 0x1dca3b3c7af0ecd) (w 0x1ebc3bf47738f5e 0x1e4e3d787928eff 0x5a397c7af0e5d 0x119400b43eb87d6))) (q (q (w 0xfb61f6801688cb 0x5a235c46b002d 0x24b400b47af9382 0x1fee48580168fc7) (w 0x5a3ffc9e3002d 0x23a400b480793a2 0x20964e480169027 0x5a415c94d002d)) (q (w 0x25b400b483b934a 0x210e4ed8016907b 0x5a422c8c1002d 0x273400b484793be) (w 0x5e4eb80169093 0x11b2009c01308d9 0x54236400b8016 0x10861f28420802b)))) (q (q (q (w 0x1092211c3e50845 0x1254210442587ca 0x108e24a84228843 0x1012212c4950849) (w 0x12742144405893a 0x10ae24e842a8853 0xfb2236c0430d21 0x12743f643ed808a)) (q (w 0x1a4644787ae893b 0x1fea3d7c87d0fc5 0x22bc3ff47e390f6 0x1fee44f88068fdb) (w 0x20923ffc8771025 0x224c4e24807912e 0x2096440882a9027 0x20f2415c88b1075))) (q (q (w 0x229c421483b910a 0x210e4398844907b 0x2122422c8ab108d 0x228c00b48479136) (w 0x21063698840802f 0x2e4a03fc07f0109 0x1c345d640858dd2 0x212e1c38c969093)) (q (w 0xeac043813f06a1 0x3dc0a380bc909b 0x2464333891c828f 0x21762ec828a90ab) (w 0x213242fc5d70515 0x21961c082d505ba 0xd32437c04d0155 0xeec1a84877877a))))) (q (q (q (q (w 0x514532488b827e 0x23a616c83d69183 0xe041eb8c7717fd 0x154043490b874e) (w 0x3e40a3812516b6 0xb6c123414781be 0x3f41dc808700aa 0x7f410c830f0616)) (q (w 0xb6c1698cae925b 0x64c05d810a929b 0x25b603d82e08327 0x1a8a4d2c5cd147d) (w 0x7b45e949c1858a 0x272616186a2938b 0x20f24e6c6bb12c5 0x25924e8c0150026))) (q (q (w 0x15cc64149d78e0e 0x5400987fe93b7 0x277e2538ace8fff 0x20aa4f1c66b17b1) (w 0x299600a80130016 0x54009800b1049 0x2b5e26084d89577 0x1a8a578c52f0b99)) (q (w 0x2c4e84b0b8b6e 0x2c663608a4893a3 0x17fa59fc6410c19 0x1f1c2114b438baa) (w 0xc8c46b4b4b8e5a 0x2da625085ce96b7 0x2db62b2856f0fbd 0x1a3a5c8c3f50bd9)))) (q (q (q (w 0xecc38283df0556 0x19ac2548afc9727 0x36453d4afd8586 0x3342b984d8972b) (w 0x2be434d4b998a32 0x2c009883a973f 0x1a3a5d0c973002a 0x17aa5d6c605056a)) (q (w 0x254c55d4bc783da 0x2f4e57b87ce9577 0x2fae2ea861d0bd5 0x29923ffc00b0ffd) (w 0x13d41874a659356 0x19042ea89989833 0xf6c1d88bfe9837 0x1c8c3a24c5587c2))) (q (q (w 0x9dc139805f04b6 0x318e15b842c98bf 0x1362636c12f0ac1 0x17aa639c4bf0aca) (w 0x297a640c65d0bae 0x322e4c08c85956e 0x2354647c32f12c1 0x32661c78c54992f)) (q (w 0x2c00a80130fc5 0xfec3e149119222 0xa2a64ecc810be2 0x136264fc3e707d2) (w 0x1574651c4bf0aa2 0x32ae25f81350ada 0x15fe39588010afd 0x11d626c847509b5))))))) (q (q (q (q (q (q (w 0x1ef4175885d0801 0x10063ef87230e5e 0x200624984990d41 0x17aa42ec1a50b89) (w 0xe7438241e383c6 0x32d63668944995f 0x2e3a65bc09b07c1 0x8342fd4cb98d96)) (q (w 0x30460758c109977 0x211265eccb3116d 0x285400a800b0026 0x32fe1d9830c942b) (w 0x320464e86690f85 0x1bb423a87de993b 0x17fa660c6af0dd6 0xecc1ed4cc38842))) (q (q (w 0x331e5da84f0998b 0x2a7a664c6830bf1 0x17640f14a9f817e 0x124c24c869883c7) (w 0xf9c1f184d69997 0x124c24b85bc999b 0x334615d869a999f 0x334e45689e1159d)) (q (w 0x33561af83651291 0x2a0a66bc2250c19 0xc2a66ccbe30bb2 0x1acc2ff4cdb841a) (w 0x337e2eb85e899bb 0x2abe374836b155d 0x60e0c1818b0b81 0x1d52670c4c109b5)))) (q (q (q (w 0x2ca426b475585ba 0x2ca426f4ce390ce 0xe8c3964ce590ce 0x146460b43a3874a) (w 0x253c320895c99cf 0x33ae17183da99d3 0x1bcc21d87d110cd 0x2b42676c5710952)) (q (w 0x1a8c34d84ad094e 0x4c40ce815a95a3 0x33be2848c82833b 0x1bca678c7890fdd) (w 0x33ce28c857119ca 0x2492575c50915d5 0x23ca67ac8df071a 0x1f7a67bc937071a))) (q (q (w 0xd1432b81390ece 0x1acc26b46578686 0x19cc5e347678bd2 0x175c1fd840099f3) (w 0xa2c26b80c3019e 0x210467786d30b4a 0xba45da8519097a 0x15f46728aae9083)) (q (w 0x2b1434c4aaf819a 0x1bd267dc6f519df 0x19cc67eca7f10d2 0x1a042fc4cff99f2) (w 0x340e562869a9a03 0x2a0c5f185ab0e59 0x16ae27884f3098a 0x341626184c514f5))))) (q (q (q (q (w 0xc2c1868227174d 0x16042e64ba785c6 0x17e434984348b03 0x1fa43f78a8b0f12) (w 0x1b3c20f8c1f15d6 0x341e1fa85d50a3a 0x99a684c52f09ed 0x2e044224d0b83ba)) (q (w 0xab46854d0d8e52 0x2f3c58985f09a17 0x2442687c3f50c62 0x1082488cabb0652) (w 0x13042ff87250f8a 0x1c12688c6a9097a 0x261a689c2b3056a 0x6ec0744d1599aa))) (q (q (w 0x251a68bc12b0252 0x219a68cc37106be 0x1ba44c14d1b8eae 0x2b1434f4d1d92ce) (w 0x340438146f98df2 0x1f9c4134ac59516 0x121624285f49a03 0x262a68fc28b0f29)) (q (w 0x18545ec85eb1836 0x172c2a488ba9837 0x10d421b84a1021e 0x20745da87d509e2) (w 0xfd460f85e9102a 0x107c36784bd0baa 0x2c4c26b410f8a0a 0x158c691c5e91a43)))) (q (q (q (w 0x12f4282810f07ea 0xadc347410f8baa 0x43a692c7070e06 0x29f43fb410f8c36) (w 0x12f426c84eb1a4f 0x34ae2db84f29a53 0xf82696cab71341 0x34c60e08d2f85be)) (q (w 0xb8c0d88aff07b1 0x194a57fcd3119d6 0x20842fc4ceb8bee 0x34d653e84d89a67) (w 0x2faa69bc66b0d35 0x1acc2f74beb83de 0x277e25689de9a73 0x34ee20e80470871))) (q (q (w 0x1f3269ec0eb0255 0x34fe21a85f91516 0x42a6a0c4bd09d5 0x17a6a1c12d016e) (w 0x10126a2c74b0e8a 0xf626a3c42b0a66 0xecc0d88d4997fe 0x179c37d4cc5998a)) (q (w 0x1fa443082fd09ba 0x1dd63ba828b1572 0x110e22181c70255 0x1bf2696cd2d130d) (w 0x1afc4c88d190ae2 0x1c140cd8b589a97 0x268437e85630ba6 0x1a6c35186810942)))))) (q (q (q (q (q (w 0x1c543d988671072 0x7bc4a34b599a32 0x18545ac8adb0bd6 0x2d662a285d50592) (w 0x353622983ef0bd1 0x1b7a6a7c81b0df9 0x1a9c3568c6b98d6 0x354e211874c9aa3)) (q (w 0x30226aac0af01e9 0x20326abc6670c52 0x44c6764d359a6a 0x199c1fa862919e6) (w 0x33c6678843a99db 0x3566011802f0499 0x356e25e80d1182d 0x30ae25e85711855))) (q (q (w 0x262c087c10f1331 0x4b26aec64d0c86 0x1a0465d4d5f817e 0xecc58e830b1977) (w 0x358e05384529ac3 0x35746b2c4f71325 0x2b6c4338d4b132a 0x19344c5840517ba)) (q (w 0x26643718615110e 0x1c5435e89970cce 0x352a6b3c6bb133e 0x306c4ca8adb10ce) (w 0x241432981ef16b2 0x266c33387151ace 0x265c37186bb133e 0x194e4cc8d2d0d7a)))) (q (q (q (w 0x194c32183291209 0x1bca329c6e31a5a 0x219c2f489998d5a 0x29bc3f78b2914fe) (w 0x177c26485710e26 0xfd4314842f0cce 0x2d663218ba294df 0x22ec1978905021e)) (q (w 0x12f453789950a92 0x140444389930852 0x1aec4cf86670ca6 0x33ca087c99b085e) (w 0x3443898a6f0d5e 0x14dc29788bb132a 0x194c28083f5021e 0x1aec4cf899b0cce))) (q (q (w 0x24a466289a0821f 0x3464417837b130e 0x2ca443386fd06ae 0x26546ad85710e26) (w 0x152c2a289931176 0x199c087898b0a66 0x1aec4cf898f110e 0x43e4cd86530a02)) (q (w 0x265a329cc070df9 0x3522087c10f0d7a 0x263e0e081b105c6 0x43e08786bf1321) (w 0x2e6e33381ef1735 0x194a603c2c30ca5 0x17a260dc4a90af2 0x18141854cc58d5a))))) (q (q (q (q (w 0x251a696c3b3163a 0x1f4c3f7410f821e 0x16a42d28ace9a93 0x359e54987f69a97) (w 0x43c4b38317128d 0x35ae53e84d69ad3 0x35b62b386e70ded 0x261c49481bd16e5)) (q (w 0xd5c68c837b105e 0x24a632186e2905f 0x29bc37e86b317f5 0xfd42b885150e26) (w 0x3592537c6290cce 0x1b8c3218d5d080a 0x199c53789950a92 0x10bc35d899f110e))) (q (q (w 0x265c4cd86bf1322 0x1aec4cf882f0d7a 0x1d346b386f6905f 0x2f4c21a48878dce) (w 0x251a5b9c5e914df 0x14dc371482f905e 0x35a4417890497a7 0x2d244c5482f9176)) (q (w 0x2412417c8bb105e 0x2ee2417c82f1ad2 0x1ad42ff498b883e 0x35961da8aa09abb) (w 0x31c26b3c8030b59 0x199437a4d6985be 0x83412646658dca 0x2c5658a86fc9adf)))) (q (q (q (w 0x259c4178319128d 0x1abc37d410f821e 0x20be5498a7d09ae 0x251a662ccc50de9) (w 0x6c40434d7186f6 0x7bc2f84d738382 0x35de0f48a829aeb 0x35e6087832d1339)) (q (w 0xa5e14c82970bf5 0x35ee096818f0251 0x1c126bec0fd0255 0x17aa6bfc68b076a) (w 0x1ef41ff4d8194e6 0xb645c147bd98ae 0x1ac437a4b83871e 0xc6c65489669b07))) (q (q (w 0x35e44c3810f133a 0x14ac27e4ca99962 0x3e45704cb18202 0x361e07e83109b0b) (w 0xb7c16b82e3010e 0x33662eb8cd89b13 0x91a6c5c11b061d 0x1acc2f44d8d841a)) (q (w 0x1bd26c8c4db1b1f 0x1bca6c9c6e50cc6 0x127c3814d959826 0xac0558b509b2f) (w 0x77a6ccc005004a 0x1d62157c2af0566 0x23b43ff418d831a 0x1ffe22084288eb3)))))))) (q (q (q (q (q (q (q (w 0x81c0ff83ed0c1d 0xdf41b789ba91db 0xaa615487629b37 0x1d8e06b80cb1191) (w 0x30dc51389db1469 0x1e7453c8a9910ce 0x276e1b1876305fa 0x1c00882db0415)) (q (w 0x1ffc565824d049e 0x1ffe022830f09ea 0xc3c0cb80870dc6 0x183415b8b37008a) (w 0x88435e8ba30616 0x2841264d9d8c86 0x8f40964d9f8492 0x10a4127854b08c2))) (q (q (w 0x367407c810100aa 0xadc0cb80871b3e 0x1834187830b008a 0x88459b86bf1746) (w 0xb9c4ed4b378c86 0x1c5c38f8a5893b7 0x26bc11989ba9b3b 0x2a6443388629b43)) (q (w 0x269a6d1c79d14f2 0x24526d2c90d0652 0x369e48989170a06 0x25a26d4c0270835) (w 0x240a6d5c329062e 0x36b66d58907062a 0x36be194832f1179 0x36bc483832b1165)))) (q (q (q (w 0xa0614082fc9b63 0x4aa6d9c6070809 0x1cb26dac1270046 0x5e212fcbe304be) (w 0xd12036c0e100da 0x1d9456781390dd6 0x1641284db78ea2 0x13da6ddc64d1b73)) (q (w 0x16ba6dec501080a 0x9426dfc7251006 0x370e3268dc180b6 0x25126e2c6bf12a9) (w 0xc6445e4dc7863e 0x185c2fd4dc99292 0x14043714dcb8baa 0xc644af4dcd8c9a))) (q (q (w 0x66c08a4dcf92fe 0xc3439d83df01d6 0x8cc4c287f305c6 0xcac06883191ab6) (w 0x28a45218a3714c2 0x8ce35d8a1912ca 0x86459d81031049 0x31c46d0832b1b8e)) (q (w 0x8cc6898d97010e 0x14fc2a285330d76 0x8ce021864d0dc6 0x3746412832b1055) (w 0x25a26e3c32b1b8d 0x26aa6e3cdc71b92 0x8ca4d5c9530656 0x14c02382491b76))))) (q (q (q (q (w 0x373432682bb04a2 0x254c18c89728467 0x25dc18c895692e7 0x26bc19589569b9b) (w 0x273419589ba9ba7 0x2fdc4b24dd58d76 0x26dc195895e97ef 0x2cec08188429baf)) (q (w 0x22f418f88b90432 0x10c689808718e2 0xc7c45c4dd9918e 0x8cc6ec88d89bb7) (w 0x36ec124825100a6 0x1702119c2bb0c9a 0x185c2f545c19a6a 0x133c55a4d358baa))) (q (q (w 0x1bcc4338adb0bde 0x37763338d34899f 0x2b6c54c88671739 0x1c4c25e8b9d903a) (w 0x232c3338ddd0ae2 0x14cc45b88cf119a 0x1b8c35e85010a8a 0x1afc46481e10c9a)) (q (w 0x15c45ce4ddf8466 0xdf469888b0973b 0x96c6a54de186ae 0x128437483430b7a) (w 0xaf46cc839d021e 0x22d410583df0706 0x22c45518d731a62 0xbf426b80d707f6)))) (q (q (q (w 0x219c3908ab91652 0x378437e886110da 0x2d3c11088b905ca 0x12f40448059049e) (w 0x199c63885710e26 0x233c63288cd1196 0x14042a28533116e 0xaec32686e30d7a)) (q (w 0x21cc43888c503c2 0x1afc46488bf118e 0x378e63a830a9b33 0x22e4110824f00b2) (w 0x23446cc88bd063e 0x8cc15d864d1bbe 0x234c46c88c710e6 0x8746b94d99901a))) (q (q (w 0x37961d9830b07be 0x19cc08786e90df5 0x2a8c69888b50706 0x379e463887318e2) (w 0x31944688ddf11a5 0x35c17b88b11bce 0x232c2b884bd182e 0x14cc45b88cf119a)) (q (w 0x1b8c35e85010a8a 0x1afc46482bb0c9a 0x36645498a7d11b2 0x1bf433388d29bbf) (w 0x1af446688cf0ae2 0x232432686e30a8a 0xf446cc8a930d7e 0x2d4c6ef88bd079a)))))) (q (q (q (q (q (w 0xc6455b898296a7 0x1aec6cccdd5139a 0x1aec5304dd596a6 0x43a6eacdd51bbf) (w 0xe741d6830505d2 0x2594127820d0e0e 0x1e8439d8115008e 0x68c5cc87e90fe6)) (q (w 0x12f407686d3019a 0x25544ab895911be 0x2d4c15d83191b8e 0x14cc2a2853f0a02) (w 0x25fa6f3c64d0dc6 0xdf417e8b7f0e26 0x15c411981e1128a 0x219c3f98ab9019a))) (q (q (w 0x25dc25e8b991652 0x14fc4ba8b530a66 0x1b8c2a289791baa 0x2dfe6f388e10c9a) (w 0x43c6f3c3a707b1 0xddc1be836b1292 0x156409d4de986ae 0x205c00085bf0312)) (q (w 0x1f6419e80610962 0x1e443d287470ec2 0x1c4c168878f0f1a 0x1bdc138847b07a2) (w 0x4ee0468571181e 0xbf40878c5912c9 0x57c09d86b10dd2 0x219c4078de902b6)))) (q (q (q (w 0x1fcc5948ab90ede 0x1b5c06681a31732 0xbfc37185010576 0x2adc47e413b8ae2) (w 0x237c19588e50313 0x1c105413b8276 0x7640c781090702 0xc2c18683df07b2)) (q (w 0xb9c68f4109874e 0x42408786e9102e 0x1b3c2ea8763135a 0x28844778a1f0656) (w 0xaec09d8a1b1b8a 0x1c4c511413b83c2 0x1bbc6e288ef13b6 0x35842f184de84e3))) (q (q (w 0x28dc5458a9910ce 0x205c3ca879d14f2 0x23c451680d106fa 0x12f46e98a2f12ae) (w 0x1acc35786a90ae2 0x14fc299850104e2 0xcac4d642718dc6 0x374c25e8dc505a3)) (q (w 0x4ec138810f0212 0x14fc0f082bb085e 0x205a09dc6e30a66 0x4243f9810f1572) (w 0x3442be89b109b2 0x256447984bd0656 0x2cdc09d8a2b143a 0xaec1168b7f0d7a))))) (q (q (q (q (w 0x14045a9823303c2 0x1b8c29985450a7e 0x290a09dcdd50c9a 0x226c50289b11bca) (w 0x225c6f28a3684e3 0x9c46ad8dd31402 0x34440b879d1532 0x25246f2896484e3)) (q (w 0x9c6138888112a6 0x224c4d68de51451 0x78415d827113fa 0x15142808b530466) (w 0x1b8c29f813b0a66 0x351a138cdd50c9a 0x16412784550442 0x171463a83ef0942))) (q (q (w 0x2ca4408870709ae 0x2fdc37b886710d6 0x25544ac84bd0ae2 0xcac4d58dd31102) (w 0xf241e883cd079e 0x2d4c15d86e904e2 0x375429985450a02 0x9c632686e30a7e)) (q (w 0x43c0848c5917ed 0x8cc15d86bd04e2 0x1934371853316a6 0xfc021824e8213) (w 0x34c423483d88467 0x2592138cdc70706 0x303a19ec9850632 0x249c4bd80d10ce6)))) (q (q (q (w 0x2ca442043cd928a 0x19cc37d886110ce 0x21fc4a88cf512b6 0x1af41e683191296) (w 0x12f41ab86e90ae2 0x256418c8978879b 0x25d418c895487a3 0x37341e883cd08f7)) (q (w 0xcf21e6c151071a 0xf64119897316a2 0x371c1e68d310576 0x4ec0848271021e) (w 0x14fc2a285331baa 0x2d4c21786e30a02 0x42632682bb0466 0x4ee1eb82b91ae5))) (q (q (w 0xbf2138c42708ad 0x35cc1eb43cd9b46 0xb1449c44b18706 0xb14499453f9366) (w 0x2b6c2f745bf935a 0x1fc426c45e390ce 0x1a7a3a3c0cd0afa 0x193460a478d8d02)) (q (w 0x1e46374810e8f1f 0x17060d385730b81 0x1aec46b871311a5 0x2d64220824e8f4b) (w 0x1f6632686e30442 0x43c02f82591509 0x22d41c1827704e6 0x22c41fd8aa31a62))))))) (q (q (q (q (q (w 0x35c06c80c909ae 0x219c1e687871652 0x36ec37e81e110da 0x372463880891bc2) (w 0x1f6445c831f05ca 0x21cc438810918ca 0x140445b88bf118e 0x1af446786bb11ae)) (q (w 0x1b8c29988cb097a 0x210635f88c90c9a 0x36ec12880531bb1 0x234469a81e10492) (w 0x1af446786671082 0x210632686bb11ae 0xbe437e8b87182d 0x183a449c57105ea))) (q (q (w 0x3722220c4410476 0x231c439831f1ad2 0x22e41108de29137 0x226e46388731136) (w 0x22e44a9c2210ffd 0x2a445e8455063e 0x135c1f7889b05be 0x1af428088671652)) (q (w 0x232429988cb097a 0x193437184410d7e 0xdc46b488bc8883 0x377446884410dfa) (w 0x199c5ce88411126 0x235c46784bd0ae2 0x14cc35d86bd1196 0x21cc32686e30a02)))) (q (q (q (w 0x1afc46487a5118e 0x942220c8d3116e 0x210602987a5840e 0x2332220c44111b1) (w 0x11063268441182a 0x226e4ad832b1365 0xb6416f82671099 0xc2c10e82190962)) (q (w 0xf42133c3a70706 0x12c6220864d182a 0x21364ae832b1369 0x26ae06885710799) (w 0x2492168c2d112a9 0x25024edc36506d2 0x27f64ed896306c2 0x26ae28c82e71355))) (q (q (w 0x2806029840d08a9 0x15c4333837b0fe1 0x25ec4938ce70e26 0x1fc618c80d11306) (w 0x373c3f8888118e1 0x281625e897305b2 0x25cc502823318e1 0x373435e86bb0962)) (q (w 0x1afc23d86e30a66 0x110419e864d1b8e 0x23841be87468467 0x25ec55187130cce) (w 0x1fc618c87f11306 0x1ba41828ba50de5 0xe741d6810f05d2 0x199c36980ed0e0e))))) (q (q (q (w 0x25144ad87130ae2 0x373c10687f112c6 0x1f402c82df049e 0x373425e823300f2) (w 0x1b8c23d85010a66 0x12c435f86bb0d7a 0x19346e38973067a 0x1ba454a40598882)) (q (w 0xe741de810f1a32 0x1c4c22081a90e0e 0x252408480590ae2 0x1afc4aa8965156e) (w 0x1a6a03cc95f00b2 0x14cc37141099042 0x305403c89588353 0x368203cc64d12c6))) (q (q (w 0xcac02c87070766 0x14cc2d8844100f2 0xdf457f88fc8467 0x199c38986fd06ae) (w 0x219c35e8a4d14b6 0x29846ad85711652 0x28644578a29146e 0x1404299823317ee)) (q (w 0x16435f80790882 0x290a119c64d0dc6 0x2adc4d844b18f1e 0x8cc2588c150f1f) (w 0x110432680790656 0x2cc6bb00b2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,119860593524869),(9,119860593524883),(10,119860593524899),(11,89070240825456),(27,10846928735012479344649),(36,9740061028098951421956),(44,136902687924376),(54,66498483964537087903080581),(59,14942214005766452543494),(63,846779545088680080),(66,38690238400107759884599316),(71,99135754527523827993837585),(90,130869245464505973024653331),(109,1703885825068828578298268649308164),(122,10256632915856673923090),(132,108505815185863076356096048),(133,963870386419851410),(135,16711630906),(157,39548711528881885540352572892803997830),(163,4320663333398025713485222801203334),(181,8154023897059201384501),(182,29246525160310897252075375594937253941),(183,1825580282690812405835944039596036),(184,122515776477763327340115357399514867712006),(186,864783495552565301),(193,106390194929469984315006999),(196,106115154280476),(198,7600855791170697257094),(201,117659959255191),(206,703177749821822150881258446868),(212,136904768676041),(219,8301962670360853946502),(225,8301962670360853979270),(233,118210252169363),(234,864774699459543093),(235,124825206662251983023669283),(241,13134568226422339739683),(266,10846928735012546469922),(276,1035923583082487970),(277,140203706032315),(279,8560248627436069265541),(286,954853841182040210),(303,65798611401359282513404559324264660998),(307,62266800995639601359200390),(309,12483649703),(312,70126220906306276448305288),(320,7221300422609028972433429892464660),(322,15495828038946902474812),(325,15237560108916392214578),(331,108203214755541699262816303),(337,126941269622481847776002086),(338,102266461061291),(340,62266727163621812689158278),(343,105015105847459),(358,111225344855152483302383633),(360,116561118134297),(369,7600927858112060326022),(376,66497856833785376866992273),(381,113643749955255696165109847),(388,12752183431),(399,10201079863),(414,17047142425),(421,584365431650461100515561529484),(465,119686534117683002794442758),(469,7600927858112328761478),(486,21270183461566677158022136442858536980),(488,123157516910617),(501,887298196832829572),(502,109412279795844),(511,11953868503918762827780),(512,2531773935528479268854081369311158564116229034123961876484),(514,126457260597382),(522,1026937276964864197),(523,954875284611965060),(524,1026932878649892996),(525,1026937276964839556),(528,179226167279687),(529,179227241021511),(530,179227241136199),(532,117661167575174),(533,126458200121478),(534,17047609518),(545,576945347717733838148653465745),(560,927846538478362758),(561,106115154411564),(562,923326993851793540),(564,869299743993495686),(565,986377388634980484),(566,126456052408487),(570,12544182333624451440660),(573,116560447045657),(578,8707908163813372436644),(589,123160135082128),(590,1049456374277546118),(599,12396644407632368042000),(603,123159329734856),(604,114912656949392),(605,123159329734800),(611,15052948535398095282194),(615,11693407061299534870681953027767661169450737238037),(647,13872514559910437724247),(671,8412580083305594781745),(686,124826092304153396034289690),(692,871548476862213607912668135453),(699,871548477452536439868466921501),(703,2515281263158786803703400460992540),(704,1013430327178862752),(719,108203214782563847118823462),(720,8154384221869138354346),(721,1008906380210077749),(725,2096542207670886640602117310564065585510080379310240219140),(726,1576312652513886238),(727,1576312102422495262),(735,7822284272946888998961),(736,2596388618048038948790389746933780),(753,14056905428458348773412),(761,17047609574),(798,127008090284233),(809,2596457948433374528592112544874544),(811,234973840395912376422046390803157348393671558875545618),(812,126941712560545388294848554),(818,14020102025498220527661),(830,1582186419313723367543556622385158),(835,1648379043718709294),(836,1648378493627318318),(838,1008923978503233625),(839,16040902830),(840,900808995714924616),(843,864791192133959733),(860,15643388478538002350130),(874,14757935756350713413686),(876,125352715067437),(892,21270183535850636224070942279229472816),(912,3383611),(913,14352044320389790793794),(914,14499438098204019703812),(915,3547451),(916,855787295844049043),(917,14794766178158820032578),(918,14610172612439680614406),(919,15089733908562725355524),(920,15089787958356128956422),(921,15384980920975722315796),(922,765084727195193116863389728804),(923,119859250946199),(924,127005875314838),(925,3547417),(928,3318025),(929,3350793),(931,2596457946921479298736985873817625),(933,14351918195407746891782),(934,103367511445551387431854150),(935,14757800630218742456338),(936,14794640053176776130566),(937,15385134061506068627506),(938,71333744647247421903184017),(939,15532708014095745040434),(940,119860458913820),(941,10293580449398241935364),(943,114852675792889672457035836),(944,3219739),(945,954846687443263509),(947,7221379650771543236788617971671108),(949,2793757),(950,3514653),(951,3547421),(952,1008916275814670421),(953,3350817),(954,1393962652311383068177686592994413148746694676),(955,125352446599209),(956,3252517),(957,3252519),(959,3350823),(960,105561236963369),(961,2190750330703507660596640982794252),(962,3481901),(963,3547437),(964,3481929),(965,1582186420220897410657437207363590),(966,111229993524735999197446192),(967,1148541062563496000),(968,136901680930939),(969,3350833),(971,3088693),(972,104465886945443),(975,1076457628526428294),(976,3383607),(978,8560320671284265549957),(979,58337054131054968615149713),(982,140203705983159),(983,774708206148550700),(987,2892097),(988,3547457),(989,3187015),(990,1703910595355922394415119149875204),(991,6494015113553259929733),(993,14499618272979467206722),(995,3252551),(996,3285319),(1000,3449161),(1001,3481959),(1002,3514697),(1003,2292174757820739162940198795452420),(1004,9187518990734480244905),(1005,574474001664461016664517189785),(1006,53198971810228306418278551),(1007,15053020595190753755202),(1009,756693807639068712),(1010,3481969),(1011,3514711),(1013,933445479859504793384852619284),(1014,139648849559684),(1018,118210252169375),(1021,1026909785281298532),(1023,4706083594296670014247737111019665),(1024,13577380161131920351280),(1027,963859390498111574),(1032,3514721),(1033,954852191243370580),(1035,11363757331797655191572),(1036,127008023060633),(1037,3121509),(1042,89070240825396),(1045,864780198695960640),(1047,1032479775680781205898776838204),(1053,819744202422255670),(1054,1116981777828708472),(1056,8560320685028630929541),(1057,729666712316706840),(1058,1134996176338190460),(1059,1008895386771816544),(1060,309521886523486867637536489532),(1061,8154447273364171366557),(1062,126456722931737),(1065,13134626775416653520932),(1066,1026913082406707240),(1070,871548476862218111511825719313),(1071,124826092412248034099478578),(1073,7708157487304587147752997806112788),(1074,510089633756252594936701231238),(1079,62870636635070970534658181),(1083,1148521271623344298),(1091,21270183525942279542350091517575086140),(1093,6936818045461833441437),(1097,2596457946921811353642762271891493),(1101,125357211287577),(1120,986394433817075869),(1140,7121298999746791547040),(1142,70126220964827780487618706),(1157,510089633756279616533794332806),(1160,119860459012161),(1172,136904701575337),(1174,510087820219931203805260226694),(1190,62266690297157462326059166),(1193,4706091025262115885321561100714129),(1206,797232803100295327),(1220,837758600931737658),(1221,846786653983304383377491697686),(1223,510089633793173104681280577670),(1228,14020102025498287956060),(1234,9150575971235953311840),(1237,2596457943596822501729677848379417),(1248,911162558709718157057434591277),(1250,107598567378293647781240873),(1252,911162558709718157057434427433),(1254,16711122996),(1256,1117012568181407864),(1259,1556532),(1261,94566389096507),(1263,18777495616067495222860172620810403846),(1265,107598567364772951415431204),(1267,62266690297153062937165958),(1278,138550008324155),(1280,70126147083293487808192645),(1284,8707903660212067082409),(1285,13909421561056030588988),(1290,138553096503420),(1329,16643530807),(1330,119860459208768),(1331,17114259615),(1332,1144041311227265064),(1333,33249445000048514215288873),(1334,1008923977697927257),(1335,107900466719733738002497604),(1336,1026882291248734245),(1337,3088741),(1338,3121529),(1339,14020102025498287636539),(1340,3449141),(1341,2150158270771006118228631549427716),(1342,3416405),(1343,3481957),(1344,2924853),(1345,14647012050793696116740),(1346,9924645567924050903044),(1347,212522434562944746281378621978594027842483066687766532),(1348,1582191371073917402547305542893572),(1349,3383655),(1350,2941285),(1351,107900983327660189825122342),(1352,574473094970082794893887996036),(1353,3416445),(1355,71333560170801135491588236),(1356,3514709),(1357,3121461),(1358,9187455939787927240776),(1359,12544673261168609632338),(1360,8301962680807086891142),(1362,139654017286331),(1363,3088753),(1364,1148524020133920928),(1365,9187415407943923081369),(1366,255045572327589054522597621764),(1367,316950432235930107864447950873),(1368,2793781),(1369,3121467),(1370,2596457951153826530584904748990514),(1371,17114341559),(1372,3547445),(1373,14631403572),(1374,3088743),(1375,1071983720276500646),(1376,3449209),(1377,104465886814355),(1378,124830999246169991707115590),(1379,103065648925529754084966432),(1380,2089023),(1381,7896030713549163741318),(1382,14056995511447354933336),(1383,2150158270771006118235229424582662),(1384,33615965060129049614398735035811886233922446802950),(1385,871547570758171728897123156000),(1386,977391630326628438),(1387,12544200349672429223955),(1388,8412440461270913384512),(1389,3449189),(1390,977391630326628436),(1391,3088725),(1392,7859218283048077516936),(1393,102763159216205215224274964),(1394,1044962121573015718),(1395,114852565098906732856836125),(1396,114852565098906732856778781),(1397,12544177830023884120084),(1398,12544330953511867547668),(1399,703187724824866011978448142348),(1400,1121520017039089824),(1401,17114341563),(1402,70126110045674207448203396),(1403,3416421),(1404,3023205),(1405,13614183572338788302884),(1406,21269940102365923732520336028426641444),(1407,62266801000143200986570886),(1408,2596457951153457424542452978843660),(1409,88521357598816),(1410,8560158545546373832840),(1411,100616656674966),(1412,7600882805620897611910),(1413,7464243680950011142623852033867809),(1414,7627067462971090118860004261560356),(1415,855784545857069206),(1416,869295345141883030),(1417,2924885),(1418,2596457946921811371658809914654752),(1419,11400556267445663858724),(1420,139104864895076),(1421,574469467638996418572978274436),(1422,140203706032311),(1423,9187491964736656031880),(1424,13134626772667739963428),(1425,881482223827003506079927107620),(1426,13171551798108588179548),(1427,136904768561305),(1428,3449173),(1429,14020102025497213894715),(1430,107900983300638041969311782),(1431,13872528070709923864664),(1432,15827702778744751554580),(1433,8523368657784315240601),(1434,70926620696628),(1435,1121523313090568348),(1436,8560329682331811217544),(1437,140200014766230),(1438,8560320667435773747336),(1439,1121527164602753190),(1440,12580949703387970306068),(1441,108203214755541699464314918),(1442,1135001668459929653),(1443,9297843596031196307480),(1444,136902687924377),(1445,252563344724350988826827685894),(1446,106115422937238),(1447,1044931881915932808),(1448,9408767325230800699526),(1450,837764093053476917),(1451,7121289989798958989471),(1452,1121523314097316009),(1453,1134990677303025705),(1454,140200283398294),(1455,62266210636771150550663302),(1456,869299194305044649),(1457,846779545894019226),(1458,846779545692659869),(1459,6494033129601171218568),(1460,123709823385681),(1461,139646634795129),(1462,123314344747336099095494722),(1463,9408767324131020636294),(1464,864796144097943616),(1465,2190757759251544668352068463411268),(1466,7010605009111549714582),(1467,846779546565206189),(1468,107901352276054661988483120),(1469,104466222637099),(1470,62266579616690819971547270),(1472,855787295844180131),(1473,9335065917327674777753),(1474,7121222428107295973512),(1475,3121493),(1476,1076487866035806344),(1477,725165861937872960),(1478,1117018059966849061),(1479,103367511432038939215175702),(1480,107598235323386772274618404),(1481,1148544361770180768),(1482,144294679113628446740587288344055836196870),(1483,911162558709718157058575302673),(1485,881451091072486304541118472233),(1487,107901352276055761768742960),(1488,119860459126838),(1489,1044962120432017577),(1491,69823067010598546839830662),(1492,9187509965941898281093),(1493,13909421561056970244156),(1494,16040927399),(1495,869299193029795985),(1496,869298093987963025),(1497,869298094726373530),(1498,3383639),(1499,7708197101385844351988185782779940),(1500,103367511405016791560798230),(1501,8523427183136846692516),(1502,118209782268057),(1503,812122821504678280811744927752),(1504,7708197100478522779962659396091940),(1505,869299194304921649),(1506,234990100538392385368650638242613601571246093445054476),(1507,107598382910851810972770345),(1508,102761941677051505598177305),(1509,118210252169369),(1510,139653412757623),(1511,102762421346446116274118676),(1512,102762421305910970848714772),(1513,136904768675993),(1514,102762421346442267177754644),(1515,102762421346442267177951261),(1516,107598567396306945705582628),(1517,972895730301067417),(1518,107598382910852910686052425),(1519,12544200349672563974212),(1520,139646634762305),(1521,14610298737421724516418),(1522,139650191532151),(1523,118209782268051),(1524,871548477452536442068228710432),(1525,13134568225872584024105),(1526,2596448046424217520074248543731748),(1527,127006345191593),(1528,130870942632534542473625632),(1529,13171245513746675957780),(1530,14462598659850004201478),(1531,17047224345),(1532,871548477452536442067221741593),(1533,14056905430107817787460),(1534,2596457951153457622729977198313532),(1535,7600927850414807957638),(1536,886400735277397600363541504038),(1537,62266801013656198355067014),(1538,9372067513856114532461),(1539,21270183513566204138226585967612239913),(1540,2596457951153642108186760862728240),(1541,15532644956004581916740),(1542,2596457951152867254853227287904276),(1543,2535603290470436162648534027829268),(1544,12281241623),(1545,12544339963460102823956),(1546,136904768757961),(1547,102763306790159455309414420),(1548,977399329995546790),(1549,21270183513566204138249100117458419741),(1550,9187383881097264046233),(1551,267426484283635823224025587732),(1552,309517654655852345188011106340),(1553,139648178266165),(1554,14020102025498287677499),(1555,14020102025497213886517),(1556,12581255987749882396732),(1557,2596457951153051722295064096374804),(1558,17045987353),(1559,139649251450905),(1560,1032480683002407281767987249188),(1561,17046183977),(1562,1144019866857480245),(1563,114852675792875925004574749),(1564,139649252008001),(1565,11400502217102437531668),(1566,17047691348),(1567,139649251549237),(1568,139642339303453),(1569,139652339515511),(1570,139653413257335),(1571,864757653204058165),(1572,3252549),(1573,842268249215500451),(1574,56826413396899792099238028),(1575,8560194570494699421849),(1576,12544182333623511719987),(1577,1040449723704877209),(1578,62266801000143201255030918),(1579,14351864145614343290884),(1580,17114292407),(1581,864762055344726080),(1582,7969961814378463568008),(1583,224496517633718386492145986908729745885438107503951876),(1584,62870636635070971071570060),(1585,17047609535),(1586,1148545463831879849),(1587,911162558709718157058575507504),(1588,118761685704857),(1589,2596457951153937301130137123389528),(1590,14765744155),(1591,3088727),(1593,12544222869320035377172),(1594,9408767324130752200838),(1595,104465886863513),(1596,57732960187655974944956552),(1597,7600927850414539522182),(1598,1148518520494489624),(1599,100066833408053),(1600,13134590746069945851940),(1601,12544200349672563974164),(1602,136352395354232),(1603,118761685459091),(1604,59157542089216054855065195877165727765),(1605,136352394838070),(1606,100065759666229),(1607,136347495243801),(1608,56825896815999337094086801),(1609,117659958976631),(1610,7969898756287098986644),(1611,136349643374633),(1612,76472159018479008643022982),(1613,1008889887535603797),(1614,65305546110558776927524043133746167844),(1615,1860053724232704050),(1616,864796144097034298),(1617,12544213862120780636180),(1618,13909421561056970113084),(1619,106115422715932),(1620,12482723893),(1621,8377477002410449145708251564974100),(1622,106115691372688),(1623,17114710079),(1624,968391031162069145),(1625,92369178271797),(1626,100063679275060),(1627,869298092914122893),(1628,103367622112503381472485398),(1629,108207679151342560238952546),(1630,92369178271768),(1631,140200686051478),(1632,8276064954694311554513083642109972),(1633,7261909810680061145035885890830374),(1634,7708197101385844351988185782845500),(1635,124825944703176459210506262),(1636,886400735609457011388431745094),(1637,13577380161132188991567),(1638,1531274456747122755),(1639,12987084341976316444751),(1640,111227706128470859347492968),(1641,628905579811958223145068118032),(1642,105561505374267),(1643,1071984270166646947),(1644,2048768509300306193827614299308036),(1645,12752183335),(1646,108203214755541698256355366),(1647,13134568228071808999492),(1648,12544182333623511449619),(1649,14056833363716612964420),(1650,14056833363716612849684),(1652,1121524407165583412),(1653,1049464070926041191),(1654,21270183535850635891980007157868863513),(1655,115154907193743536816980048),(1656,103064763441275221303656456),(1657,2596457951153457591195981700079636),(1658,869298635421351964),(1659,8265010643660253265948),(1660,107599010100150317097525289),(1661,2596457951153642117196160751501372),(1662,13171551798108588179516),(1663,2596457951153310035264936822022185),(1664,2941271),(1665,115154907193743536816980016),(1666,2150150844642001512495152994762756),(1667,2292169807874376606242710715834388),(1668,136904298913990),(1669,11544125607),(1670,623979210713081393398359818364),(1671,2190750330402161762012256058769428),(1672,3991974965117418985082538607878866427692761092),(1673,17114194087),(1674,864793391425650749),(1675,534854175685103160875990188164),(1676,102262970523709),(1677,14056968488198980911154),(1678,1135009372893569078),(1680,13171389648178554486852),(1681,2190757759251544686370865824809028),(1682,2089190),(1683,2810197),(1684,292182262422707962826025648148),(1685,6936876267617840779204269000892438),(1686,1148546013587841207),(1687,869298093518225553),(1688,869298093518200977),(1689,111527760786504077349240902),(1690,13134590746619634556964),(1691,911162558709727164258098479149),(1692,13134568224771864559652),(1693,99139259629591258188087369),(1694,972865490711019543),(1695,19608344260406572436250161416688418884),(1696,103367511432038939215175750),(1697,534854781217969167059612000392),(1698,1582216129874555527191914881269764),(1700,2941269),(1701,17614238573116594006839822204813836294),(1702,59155027327946957275708018381730652258),(1703,13171551798107648524348),(1704,316950433453518819314602049624),(1705,6937391257021560604250989111468104),(1706,10256632915856673923093),(1707,2596457951153642076648368861839408),(1708,1044928033423794309),(1710,108203214755541697383784486),(1711,972865490711019541),(1712,886442144270600145499522392162),(1713,65289410742128095838478472),(1714,77077322963113418115260550),(1715,1765463836863447070),(1716,9408767325229861380230),(1717,15384998937023700680772),(1718,14020102025497549692988),(1719,1044928033289469991),(1720,837738254261764141),(1721,7600927848764735201414),(1722,107598382910851808959569961),(1723,982954919004746136508650536964),(1724,102258943934517),(1725,972864940955304072),(1726,7969817686545936883848),(1727,140203236270255),(1728,13909331477518141374500),(1729,14020102025498287636531),(1730,7859218299540953260168),(1731,855784545655709849),(1732,510089633608678640147733094534),(1733,977381735594664085),(1734,792726454156722215),(1735,13134568226422340083780),(1736,7221379650771543236786418746949652),(1737,14020102025498220863548),(1738,7708157487304587219812791068827668),(1739,2089167),(1740,1148556460155699225),(1741,1135012663307706397),(1742,138547122937921),(1743,1044928033423917201),(1744,1135030265762545728),(1746,900825489865244725),(1747,8265105231901643972648),(1748,1026937276964839561),(1749,105565330513961),(1750,105565331456053),(1751,105563317248041),(1752,105564391800885),(1753,1049448677696135302),(1754,972865490711134341),(1755,1924881752448672614255098183005977527084704378400391954438),(1756,8560194570494699405457),(1758,1035946125218070617),(1759,1927051767548320303795608844550148),(1760,8560194570494699405465),(1761,9187383869000824160409),(1762,16710795316),(1763,105565331324953),(1764,105563317338167),(1765,108203214796077944535818278),(1766,117659958689817),(1767,12214730777),(1768,864780198695960601),(1769,117660629778457),(1771,12885819417),(1773,100065759207448),(1774,13134644792563942072356),(1775,17047691388),(1776,477895937888498793270936510488),(1779,869298094726373552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94203cccdd09e1 0xb6c02682338406 0x924012824e8883 0x199c67e8ddc8963) (w 0x1bd435784f08fe3 0x208c4138a930fce 0x1b3c33385d50bfe 0x269c195894e9043)) (q (w 0x8741e1830a92e7 0x68c2bc8b14940b 0x2b4c417880c952b 0x104021830e9547) (w 0x140078dd0962b 0x103c01a4b53801a 0xef43c886f4881f 0x3ac411830d1526))) (q (q (w 0x1b3c2ea88210bfe 0x199c565820d0f23 0x21ac4088ad29043 0x15c432986fd079e) (w 0x17e21e7c4a90a2a 0x20545b98a8b0d2a 0x1a561fa85d517ba 0x2a8a565cd330d31)) (q (w 0xf845a8819b1bc2 0x231c4398d6907b2 0x15c435e88cf0cce 0x22f41b883ce9547) (w 0x12a428a87131546 0x1afc46483f5116e 0x199c02c88c30c52 0x1aec46b86bd119e)))) (q (q (q (w 0x1d8c67286fc9547 0xbe45ec4b7f8afa 0x2ca456d84df1733 0x199c1fa86fd10ce) (w 0xc3a5cec3710e2a 0x2fc106817b0176 0x107c4108c1f0f22 0x10a45ac88d10baa)) (q (w 0x2e742b18af11196 0x21cc5bf88b10386 0x1afc46483f5118e 0x199c02c88c30c52) (w 0x2a8c46686bd119e 0x1aec46b83710e2a 0xc7c45c8a05116e 0x232c3218dbc8177))) (q (q (w 0x21cc28085050dc6 0x35941f047919186 0x2ec45e8d6907b2 0x16455188cd0f22) (w 0x1afc46488c710e6 0x208663a87068177 0x234205dc0bb11a5 0x1ba45ac81e10fe2)) (q (w 0x43c3ff8d9f0e2a 0xecc1de8307117a 0x208437186bd119e 0x1ffe3838873118e) (w 0x232c3898d091199 0x231e35286cf0dea 0x1e44684898b1195 0x22f438a83cf119a))))) (q (q (q (q (w 0x2a2c43388c71ac2 0x2f7440a8adb176a 0x190c46884050baa 0x232443980eb0ffe) (w 0x199c461862906ae 0x16435f80bb11a6 0x1aec46b86bd119e 0x1c543748cfc8fff)) (q (w 0x234445e810f17ba 0xc3411083b3077a 0x18a433387ff061e 0x233c02c88c311a6) (w 0x235c35f88c90d7a 0x1ffe05d83570d76 0x22c4463c383021d 0x1bf437a857d0dd2))) (q (q (w 0x107c465498b86ae 0x23343c88d090d2a 0x2b6c433898b0e26 0x230c30d866717ba) (w 0x1b4446986bd119e 0x232443988d1080a 0x2dcc3568cfa8d2b 0x1c0c25487130d02)) (q (w 0x1074214852f119a 0x230c314850110e6 0x20bc41b47918cce 0x12a42b887130d32) (w 0x2b6c5cc8d90905f 0x2a8e31483f51652 0x1bec1c6857d1161 0x17a40fa86ad116a)))) (q (q (q (w 0x18a41ab83f517b2 0x33641454b7f8cce 0x15ac37880d90192 0x2a6426b84db0af6) (w 0x262c5bf8815103a 0x1b4c25e8aa310ce 0x20bc4668d091196 0x199c3c8860b0d02)) (q (w 0x1b8c28088d30c52 0x372417286950c86 0xd5c3ff88b9063e 0x235c45b83f50176) (w 0x233c35f86bb1192 0x231443888bf1186 0x24d205dc6bd00b2 0x1c0a18fc8f1071a))) (q (q (w 0x11420286958c06 0x14bc68487918dc6 0x2bc23ffccf7063e 0x374c4728a050386) (w 0x2ec4d88dc716a6 0x7d417e48bf9b2e 0x1ffe1ab87ff1317 0x35a24c5c37b1315)) (q (w 0x2a8243ec2d910fa 0xecc1da83d1110a 0x21f643e83d907c2 0x15f445f87ff1316) (w 0x314426f85630ae2 0x207455c8a9915d6 0xcac6cb8059103e 0x1ffe05d80d10632)))))) (q (q (q (q (q (w 0x2d6243ecd9710f9 0x22fc4da84e90852 0x2ec02c8dc716a6 0x23841c68926917f) (w 0x15f445f887d156e 0x1bd437d87130ac6 0x17a417a81f50d5a 0x219c3ff8bdd17b2)) (q (w 0x199c19583191546 0xfd405d851d0c52 0x1ba4594828485eb 0x3342be810f09be) (w 0xd5c4928cf50702 0x5445798398850b 0xfd4142826d0d76 0x2b6c3b347ff8a3a))) (q (q (w 0x21f637d88671652 0x2f6466f81e714f5 0x10ea45fc3f50c52 0x22fc40e87d516d2) (w 0x18a408980c3019e 0x21fc4a583f50a3a 0xc12061c95912a2 0x251410680ed1592)) (q (w 0x1e843218b590c1e 0x1fa44ae86b50d4e 0x30c5758d07183e 0x15ac57889570852) (w 0x1ba443e85630af6 0x237c0e28383021e 0x220431489590ffe 0x14741fa828506ae)))) (q (q (q (w 0x231c46f40cf8cce 0x1c4c6768a950dd2 0x147433380cf0952 0x15ec06140cf86ae) (w 0x249426b84db0ac6 0x43c40e83871532 0x1abc37386e90bd2 0x70c1fa851d0d5a)) (q (w 0x25644408d97140a 0x199c3148715079e 0x30e1ab80cf1292 0x10a45ee8b5912b9) (w 0x158c4338af115b6 0x70c061887d0dea 0x22041fa851d1b2e 0x1c541e78959140a))) (q (q (w 0x33c4a486670c52 0x1abc43e40c386ae 0x30c46f857d0e8e 0x33c6e389490e2a) (w 0x18a4333805906ae 0xbd41fa80bb0a3a 0x1ba462c810e8187 0x20540888cc6819f)) (q (w 0x2f7468386cf083e 0x10a425e8b59109a 0x220428e862912ae 0x1b8c321840481db) (w 0x2564076852f1a12 0x252438a80cf19da 0x147433380591b8e 0x33e17a88810176))))) (q (q (q (q (w 0x237c1e88713155d 0xeb46b98aa1021e 0xf641f083b3076a 0x220406180cf1ad2) (w 0x2ec28e83f505ea 0x1c4c54a40c39b2e 0x11ea067c5230952 0x2ec06182d1156e)) (q (w 0x2adc4b740c38d7e 0x30c4a789730632 0x25ea061c0bb00b2 0x226c4ad8319156e) (w 0x3662076c0bb0d7a 0x2ec35d80ed0186 0x7d45f98d348187 0x1a3c38140ed8cd6))) (q (q (w 0x44e3f3881c8223 0xfd42548cf1179d 0x15f40668c0e8387 0xed46b940cd897a) (w 0x1962142c3e107b2 0x26c2168c68304b6 0x2ea17ac7130e2a 0x373a1e7c0c31bae)) (q (w 0xf3c06180bb156e 0x30e1fa887c8177 0x260a1e7c6bb14b1 0x22f21e8c8d70632) (w 0x10a232ccdc71bb6 0x2d6411080451832 0xc3c0cb830a8fff 0xfcc1fc8a7a909b)))) (q (q (q (w 0x186c2ea8c00917f 0x41608284fe918f 0x25ea4aec61b1685 0x25ce48c895b062e) (w 0xc64550c32f1205 0x25141918900955f 0xb5c6b94ac9955e 0x2512575c3d907b6)) (q (w 0x2602578c961064e 0x2bc657883190666 0x2d0e16f804d04a1 0x34d25a9c39115fd) (w 0xc2a5b4c1f50cd6 0x10a25bfc21d0772 0x19bc5254429808a 0x247c19989009733))) (q (q (w 0x2e9619d8c8e973b 0x2b925f9c63f0c1d 0x13e2572c2210c8a 0x1efa21fc4ff087e) (w 0xe9c18547bf8406 0x30661fa84da9803 0x20f2628c1f5127d 0xb7c6dc4c71820a)) (q (w 0x331e1108bf2991f 0x24604980910d3d 0x142c46a8bdb1465 0x52a049c5010a46) (w 0xd3c055849102ce 0x9413f82790506 0x52e03280070066 0x9fe2ea861b0bd5))))))) (q (q (q (q (q (q (w 0x286400a80130fd9 0x124640485ac8507 0x16b61fc81f90bd9 0x1ec02a810b0255) (w 0x337e40d86fa99bb 0x339625486210869 0x42a673c7130df9 0x35ac3e74ced9af6)) (q (w 0x33d6145881499e3 0xbf268fc6ed0515 0x30ee06b85731876 0x3ac02380bf0251) (w 0x2a64278843709b6 0x205440e8bb50faa 0x175430d83f50bda 0x34ce282841f097a))) (q (q (w 0xfd42ff8d4909b5 0x175425e841f0a0a 0x1f7c2108cc89a8f 0x77411447df8f96) (w 0x130439787de83bb 0x2c14147df897e 0x5043f642839432 0xe1c0bf817b00d6)) (q (w 0x2676087899c9993 0x10aa202c0450809 0x11424e442b808a 0x35260218db2893b) (w 0x2e724e8ca1113a1 0x1ec03f4a11974a 0x2e762838cb880ff 0x34523aac38d0ea9)))) (q (q (q (w 0x192c4204ba59a32 0x28063258a009083 0x1efa5eec61b17b9 0xda46b847bf85b6) (w 0x30de1b58c369973 0x2cca476c63f11d9 0x2c545844b338a6a 0x334e50b8cd29613)) (q (w 0x3412683c6211a0d 0xe1c6864d0587ce 0x1ef61f187bc9a1b 0x30aa5cdc6231735) (w 0x1bb46554c2b8a06 0x345624b8d4a9957 0x263a4efc49313bd 0x18a40e1498f871a))) (q (q (w 0x22fe1f188be8387 0x2bf2699c6cf1a65 0x1acc6884afd8c6e 0x20be28a882e9a23) (w 0x1002400c80115a1 0x3c496440187c6 0x51e0068146925b 0x2bf20e1c5150385)) (q (w 0xf9c6884ad183da 0x2bf602a812487cf 0xd3a688c1450ac1 0x7f46254d4b870e) (w 0x356e29885cc9897 0x15f425e85051819 0x1ffe3ff86e29ac3 0x28c5a847d98fb2))))) (q (q (q (q (w 0xa226b2c03f0ba2 0x2a6c37d4d6b84c6 0x2e8254dc6e9102e 0x2a6a5d0c5990b12) (w 0x35c61bd867303ea 0x365653e8a931b29 0x1b8a061c6730185 0x1dc4184d978a92)) (q (w 0x366612c8a8280ef 0x5f26d1c2e71315 0x15c46b84db3828a 0x15c428b8c6a9b73) (w 0x2b461fa8ad098d7 0xd326ddc3a906a1 0x5145b14dbd875a 0x1a9437a4b63870e))) (q (q (w 0x14dc2a584289b8f 0x373e6d889489b93 0x27ca6e8c6670be1 0x27ba6e9ca470c62) (w 0x374e6e9862b0c6e 0x526eac3871701 0x185c48d4dd78b32 0x293a6ecc919123a)) (q (w 0x291a6edc61d0c56 0x37646ed8a450c46 0x376e33c80149bb3 0x526f0c67b0029) (w 0x1bc00a4de396c6 0x2d8c1c38c4d1bcb 0x37965b18de49bd3 0x5f26f5c4290c25)))) (q (q (q (w 0x375e5b183871bae 0xb264af82c91201 0x8061008ddb0521 0x116c22986410855) (w 0x37b62ea8cf49bb7 0x37be4918c331379 0x2dbc1de81bb0cb1 0x11846f48c031bde)) (q (w 0xe1c1f04c03801e 0x1e0619b87809bd3 0x1e0448383211205 0x37ce194891e9be3) (w 0x37c46fac9b912c2 0x37a26fbcdef077a 0x29726f4cdf717fe 0x37de5248a570cce))) (q (q (w 0x37a26fcc3291365 0x375c0ca800f0d7e 0x257a6f4cde51806 0x241a538c91d14e2) (w 0x37f64808dfb865a 0xaa46264dff8f02 0x300c6eb81951bd2 0xaa66f28387001e)) (q (w 0x3c62682db16bd 0xe1c1548b8096bf 0x300e4328dfa8553 0x312a6ebc8771b59) (w 0xdc44b44c4b8436 0x251418e89489bd3 0x258c18d89829bf7 0x380e198895e9c03)))))) (q (q (q (q (q (w 0x2982702cdbd14c1 0x21941478e079bc2 0x3c5b182651bca 0xa42704c9bd070e) (w 0x2d8c1328de51c0e 0x7f44914e07870e 0x1d6c6aa4e079c0e 0x382419b8e068eb7)) (q (w 0x21dc6de8df09aab 0xd346f283c116be 0x35566aa8265070e 0x1c926f8cc570e79) (w 0x52666cccd0192 0xe1c3808b630b36 0x382619788d29c0f 0x10b2705c42d0c25))) (q (q (w 0xca44dd4e0d8556 0x381c4b18e0f9242 0xa4414781fd10ca 0xe1c00782651bca) (w 0x26ec19489cc9c0f 0x384e245817c9c23 0x38444908b6516bd 0x35546f08a5d10ca)) (q (w 0x2d8c1328de51c0e 0x383a5b2c387001e 0x37945b28963189a 0x2d8c7038de1070e) (w 0x9947038de11c0a 0x26f25b2c38716c6 0xc744a24d558e2a 0x36ae6d58dfa9bc3)))) (q (q (q (w 0x37941c3828f10ca 0x373a6fdc265001e 0x19042148bbd0652 0x7f47068cd70c26) (w 0x25941328877051e 0xa3c4328dfb10ee 0xe1c00782651bca 0x1904552860c9b9f)) (q (w 0x1a045de8dea9bf7 0x20e419a869b116e 0xb244a78bd915b6 0x37ae315894912aa) (w 0xc2c21483b91c15 0x37ec6f58daf177a 0xe1c43b8c011aaa 0x290a1dcc65b04ca))) (q (q (w 0x2e026d7ca5b0e26 0xe1c0078d730752 0xe1c43283e09703 0x2e065c0800f04ca) (w 0x37ae63f83171301 0x2402702c2250615 0x312c4ad895f0772 0xa3c11281df03c2)) (q (w 0x184a703c265070e 0x37ec3634e0b954a 0x2d9437782a90402 0x9941128de510ee) (w 0x233a6fdc38716c6 0xee47044e0f865e 0xa3c70389231c1e 0x21dc11281df03c2))))) (q (q (q (q (w 0xee6625838704ca 0x382a703c3291359 0x9941c3822510ee 0x8945de83b89c17) (w 0x19545528cd68773 0x37ec70584290772 0xaa45b18de50402 0xe1c43b8c4b16ca)) (q (w 0x383466b43b984ca 0x80443b8c4b0caa 0x9941dc8b631bca 0x373c4914655870e) (w 0x77c14388771896 0xe1c13283b9044a 0x21dc4b246558caa 0x1b1a552c38704ca))) (q (q (w 0x77c1dc82871b9e 0x9946f28201044a 0x1bbc154838716c6 0x383459f420196ca) (w 0x2a941008c03123e 0x21dc11283b90caa 0x312c1c3800f04ca 0x8960b589ac8403)) (q (w 0x29e453f8867176d 0x312c6d642878f36 0x3742154c2011702 0x7c631581f107fa) (w 0x9944808dd71245 0xee232ac3c90773 0xe1c32a43b9989a 0x384a32acdab120e)))) (q (q (q (w 0x7f45af8291027e 0x37541dc84610caa 0x3c1328de51b56 0x4ea148cde3070e) (w 0x3c432828903b2 0x4ee13283871bca 0x17cc09d8bb10755 0x99414888651b7a)) (q (w 0x296a148c387001e 0xe9c09d43b99aaa 0x2d7c43b85f31bde 0x379413282911116) (w 0x344467413b870e 0x1ddc52b4291943e 0x36ac4804655923a 0x2e0410082a90d8f))) (q (q (w 0x2baa09dc13b1896 0xaa61c18d310756 0x19ac5b48617173d 0x127c3818a188757) (w 0x18a42548b78893f 0x107c5968bdc8eef 0x14ac27b488b8baa 0x2a9608084fe9433)) (q (w 0xc3a575c1ab0e61 0x2e1c3794b2d81f2 0x2d7e1fa866709ae 0xf5a5b1c53717b5) (w 0x19bc37a4b65837a 0x2e0666d8dca96f3 0x31aa5cfc41f09d5 0x2ec638686670c4e)))))))) (q (q (q (q (q (q (q (w 0xf5a601c2d902d9 0x1cbc3e54c4d8476 0x2176256885c98d7 0x339266bc50109ad) (w 0x2be434c4cdb883e 0xfd45e44d3197ba 0x355620683ea9793 0x4ec41e800517fd)) (q (w 0x160c4e84dbd893e 0x18ac5e34dcf8b22 0x18ac2f54bc78cd6 0x2f1e3538bc69bab) (w 0x375e32186411219 0x378e05180a9049d 0xf826f2ca7f0bd1 0x9c20c4dfb8722))) (q (q (w 0x382e4768bba804f 0x239261acc3514c1 0x366e6cd88fb06e2 0x19e410484110be9) (w 0x2e941ac89ba8413 0x24aa208c6d7133a 0x19e65a289bb06f6 0x38364c186d31469)) (q (w 0x383e47086d311e1 0xa242d0802f02fd 0x199c2f54e1180de 0x157c0a74e1383de) (w 0x298270ac17702fe 0x267270bc94306f6 0x26ba70cc36515e6 0x26d270dc9690da6)))) (q (q (q (w 0x260a70ec9690da2 0x101c1384de99bd2 0x15c45af405380a6 0x21a138c6a90d4a) (w 0x127c5be4087893e 0x6de24f81b6880f 0x279a584c49f1611 0x127c5a849e7893e)) (q (w 0x2dbe24f8b6e96a3 0x11825bec49f18e9 0x127c1714461893e 0x242e24f890a85c7) (w 0x219200ac49f0029 0x127c4964865893e 0x253624f894c925b 0x51a5ffc49f17fd))) (q (q (w 0x127c0094147893e 0x2e24f800a8027 0x2e9a63ac49f1931 0x127c62a4ba7893e) (w 0x326624f8d7298ab 0x263a6b4c49f1ad1 0x127c57f498f893e 0x208624f882095ff)) (q (w 0x2d4a133c49f04cd 0x127c6c44b53893e 0x63624f818c9ae7 0x31ea142c49f0509) (w 0x127c6b24c7b893e 0x80624f82009acb 0xaa209dc49f0275 0x1b3c52942a9893e))))) (q (q (q (q (w 0x28ac3698978893f 0x387e36789769b13 0x24ee49a86cf1275 0x293a24fc49f1469) (w 0x28c2710c97f0da2 0x28ba711c97f0da6 0x387a712c97d0da6 0x1b3c5224e1f8da2)) (q (w 0x1b3c5154e27945a 0x1b3c48a4e299476 0x1b3c5184e2b9236 0x1b4c5164a4f949e) (w 0x1b4c4f54e2d92f6 0x544034e2f92de 0x38ce36789ea9c63 0x1b3c4da4e3593e2))) (q (q (w 0x387c7124e37935e 0x2914368897a9c3f 0x38963688902948b 0x28825e4c51d1791) (w 0x260a71cc9750da2 0x286a529ca530da2 0x25e2510ca210d9e 0x27c271dca3b0da2)) (q (w 0x1b3c51b49f18da2 0x2fa271fca551c7b 0x2adc7064be98e3e 0x248a721c9bb1c83) (w 0x2abc6d88e45956e 0x2f22723c10d065e 0x28a4724cbdd1626 0x248a725ca55149a)))) (q (q (q (w 0x3152726c9f90c9a 0x2adc70f498f931e 0x286c36989749c9f 0x30563208c149ca3) (w 0xf2436b8e191c85 0x1a9438a875e9c33 0x20844a98b589c87 0x208632186e3162a)) (q (w 0x1f6457f83d50615 0x22bc6218b370442 0x391c05d8bf70c86 0x1a5468447d9821a) (w 0x43405d8bf68d2b 0x9c44fc49539c8e 0x28a452d8a431b5e 0xcf257fca61149a))) (q (q (w 0x1b8c29987ff0176 0x4343ec8e470c86 0x246e712891a8fb3 0xcbc4a98e45155d) (w 0x27e43338e4a92a7 0x16452d8a61149a 0x1afc3ec89530176 0x43435486bb0d7a)) (q (w 0x16242cc89d08fb3 0x166620584e68b13 0x254e2cd858b13a1 0x211a557c6a71c25) (w 0x36be009800b002a 0x384e00580131c61 0x38963698ab71301 0xd3a718cbe914b5)))))) (q (q (q (q (q (w 0x8740434e458716 0x18cc31389ee9c8f 0x291c31689f29c97 0x165c6d74e4b9c96) (w 0x2a0654085ee8b2f 0x7843088d3b0495 0x1a642f582bb0d02 0x1eb2125c6a70d46)) (q (w 0x389451946118d02 0x32642c4817e9b5f 0x80c035828904c6 0x1ca416c883d01ce) (w 0x267449f83ad1896 0xdf41b2837b11f2 0x20ea2c4c8a706ae 0x249c1d68c4b0e52))) (q (q (w 0xd5c1b2837b12ce 0x2e8464c817e9897 0x80c035828904c6 0x259c49380e705b2) (w 0xd5c1b2837b1896 0x1b3c52840e7910a 0x1b2c51742899466 0x3002144c2890d92)) (q (w 0x295a133c2670086 0xd8c4724a2f8c52 0xdc45134ba1930e 0xd644cf4c4b935a) (w 0xdbc1ac88e29c4b 0x26ea5d0cba11ca7 0xdc44c34e259c4a 0x292266ace2519aa)))) (q (q (q (w 0x1c5452b4e2597e6 0x184c24e860c9cab 0x39661be88e09caf 0x26e452f8ab715e1) (w 0x1f6619987d90656 0x101a0e9c1d31079 0x2d1c45e440785e2 0x2402b8d16968f)) (q (w 0x1f6446c4d178022 0x30fe61f89bc9cb7 0x390a21fc43f0809 0x39761fa862917f6) (w 0x2f6a72fcaa310cd 0x2f6a730cbbd0c0e 0x2e42731cbbd1a92 0x2e8a318c6a70c62))) (q (q (w 0x2364732c9291b92 0x1012733ce3f0c86 0x1b8c734c6430c9a 0x14dc735c10109fa) (w 0x1f647338e5b1cdb 0x39763338e5c9ccf 0x4a4230802f048d 0x297a6dac04f1b6a)) (q (w 0x135a61fcc3f1cce 0x399e35483f50a2a 0x260c4b78e5d12fd 0x1a9c4bd89751bd2) (w 0x14dc4948dac9bd3 0x311462187d911b2 0x1bd261fcc3f14be 0x6ec0964d039a06))))) (q (q (q (q (w 0x39be02b80869cbb 0x21a738c0571cb9 0xc2c186822701fa 0x36c2739cb1516fa) (w 0x12c0964e75964e 0x286c28589e89cef 0x140c28a89ea9cf3 0x369c1384e799cf2)) (q (w 0x248448e89191226 0x369e6d28329122e 0x369c6ce8329122d 0x1af435f8e751b4f) (w 0x1aec6d04e758d76 0x27ca73ace751b43 0x39ee5118a470c62 0x39cc070804b1cb9))) (q (q (w 0x19e41b883bd1a1a 0x369a025c4111b36 0x190431d86bb0d7e 0x36c2208cda11cea) (w 0x398a31dc41117a6 0x18ec3208db10a6e 0x145413844118822 0x232c36788d084e3)) (q (w 0x38ac1948e368c77 0x2df468b82289a1b 0x2ef458a830d0786 0x101435f81010a6e) (w 0x10446868db116c6 0x141472f4229987e 0x246448988551c86 0xca448a8921123a)))) (q (q (q (w 0x305435e804b1b4a 0x1aec6d885490d7e 0x174a025cc3f0452 0x135c09685630146) (w 0x724208ca99017e 0x199c739881d183e 0x26ec1fa8505155e 0x26b44d389b31ba6)) (q (w 0x1afc60a86bd0d76 0x22f448389af0a92 0x1aa4353804b136e 0x343461f82290fb2) (w 0x36c42978c688097 0x2082025c2290096 0x190c73242298d7a 0x18c01a42298452))) (q (q (w 0x86459e4063840e 0x2c545be89e69043 0x15c46148e66967b 0x2d8e35283710e2e) (w 0x38d45b186bb093d 0x1afc5a48e271442 0x18ec71b8e290d7a 0x2ff260ac7d90452)) (q (w 0x1c54333837107ea 0x127c30a8a211c6a 0x1afc5a48a4f1c4e 0x152435e86bb0dc6) (w 0x8a471b863b182a 0x8a63ec86a70d4a 0x12c1148e6d0175 0x101c4ce404b987e))))))) (q (q (q (q (q (q (w 0xd5c1b68359127e 0x80441e4229914e 0x24fc4ce80e101ba 0x8061b683590452) (w 0x802114c387080d 0x8061b788f912a6 0x101e0258df31371 0x20e434c86811cad)) (q (w 0xa2435385eb15b6 0xb6c5b3883c893f 0x19ac24f463b8f7e 0x12a45f98a490c52) (w 0x127e14489f50852 0xe8423b801f1a89 0xd1413b85ef073e 0x1e6c390878514fe))) (q (q (w 0x1a9c35286ab0f2a 0x17bc1fd8c5e9443 0x1ea43d58adb0f0a 0x96454447858d4e) (w 0xd141a4839f0742 0xbf406c80c90f0a 0x267439b854f1442 0x5e40bf812f0716)) (q (w 0x1a94355815112a6 0xe7e45289d9141e 0x19ac1cf8c3b11f1 0x2cc21d0c09b1492) (w 0xbf4512879d0a06 0x4b41f780bf0d86 0x93c6f180a508b6 0x1aa4355864500b6)))) (q (q (q (w 0xa241108b3d1466 0x23e23c2c7d911aa 0xbf45eb80bf1cba 0x207c40e8ab91532) (w 0x1b0c51283f50bda 0x10a45f98a49145e 0x2cf43c2805513ea 0x1f6446a86a70d56)) (q (w 0x127a3c2c2890442 0x1eae52b849f8e3e 0xe82510c7390511 0x93c52b88ed0576) (w 0x1aac3228add1672 0x46c28082010d52 0x18ec49f8089023e 0x235411080f90242))) (q (q (w 0x18ec49f87ab0fb2 0x288407c8121167a 0xa2410082210f0a 0x29221d0c7d911aa) (w 0x367c49f863f03ea 0x3e459e80550c76 0x88418781e10442 0xfbc2f186f48f0b)) (q (w 0x23b422d866f1492 0x191459c8de314ae 0x18ec49f86a70d4a 0x1d2a2f1c22100aa) (w 0x13b454185a904aa 0x17c20e87490e8a 0x135c1f783fb08aa 0x36406b80c904e6))))) (q (q (q (q (w 0x2ed43c38b291492 0x219c47685711856 0x140456e886110da 0x178c37a8b391bc6) (w 0x127c3378b010c8a 0x18ec49f8a57058a 0xdc438b808900aa 0x3ac07c8a5d167a)) (q (w 0x1aa43528a210742 0x28cc45289d9141e 0x235414487850442 0x163407442558fb2) (w 0x19142e68d590b2a 0x1b0c4f18a248743 0x27d42148bf31492 0xbf43cd8a7f0742))) (q (q (w 0x1e14355812d017e 0x3e431d893f0392 0x2cf402a8a570442 0x1f6446a82891442) (w 0x1741cf88f88743 0xfd460f878301ae 0x2fcc52486290cd6 0x46c51289f50852)) (q (w 0xb141d0853d0a8e 0x72431d893f14ae 0x3e459e808900aa 0x28cc35382011442) (w 0x235414487850442 0x80612a8a3f0fb2 0x27d421489e31c49 0x4b429e8547144a)))) (q (q (q (w 0x2ae456d82fd017e 0x19bc37a886d10ce 0x18ec49f8a570e2a 0x3e459e80550392) (w 0x80452e83711442 0x8843c28255147e 0x235435286ab0512 0x32745fa42018fb2)) (q (w 0x17f409a81310d0a 0x185420e815b14ae 0x9442298a490ae6 0xbc0188841144a) (w 0x22944ec8a0f01ca 0x2b3a12ac0bf00b6 0x97c541825d04c2 0x13740af8477003e))) (q (q (w 0xd0c2b981350262 0x37c1ce8a25068a 0x95441e81d3015a 0x2a2c3b68a9914fe) (w 0x1e543ce879b0e42 0x1a9c35286ab05fa 0x22944ec8a0f0d52 0x4a405f8219041a)) (q (w 0x29405380890336 0x16c09581bb11f2 0x7e3ec88d50202 0x1a9c2f48b1309b9) (w 0x2a0c12f40ad8d52 0xd0c09981350262 0x95635286ab068a 0x2a2c2fe8681195e)))))) (q (q (q (q (q (w 0xfec54387690e42 0x2b62b986a7015a 0x179c543876b09b9 0x15cc20e80ad0cd2) (w 0x3940188a2508a6 0x22944ec8a0f0d52 0x2fc1ac87d911aa 0x97e0f481f503f2)) (q (w 0x2a1c12a87210ed1 0x15cc20e80ad0cd2 0x37c1ce8a2517b6 0x7a412f883d03a6) (w 0x292452b81f903ea 0x78412886150c96 0x2940dd88f9003e 0x27645078089014e))) (q (q (w 0x2d744ce8359114a 0x8641068c5314a2 0x4ac0cd8129017e 0x2354100810100b6) (w 0x101427e401f8fb2 0x2cf40808c53003e 0x7e3ec88d50402 0x4ac00f81c9147d)) (q (w 0x8040808b3d00aa 0x20f200fc7d911aa 0x494056c0e101ba 0x2fa452b41d38376) (w 0x95626c8b29101e 0x23e40d380d70ae6 0x2354354805503a6 0x27d451f8b3d0fb2)))) (q (q (q (w 0x14ac29a8531144a 0x235410081010a02 0xc3c00f82190fb2 0x26e420382010202) (w 0x30fc3ec804b11aa 0x240c3698914803f 0x8063698a2a8097 0x20c212fc01f1b59)) (q (w 0x3442001c6890006 0x27c44b742619096 0x22e436988ca873f 0x101e0dd80868743) (w 0x35c6bd812d1c1e 0x127e3ec83a1017e 0x13b63ec8b490741 0x15245b182011bd1))) (q (q (w 0x394435e86e31c5a 0x383427686bf1c5e 0x190c3ec83a10d76 0x3fc02a80868403) (w 0x210a276c127025a 0x2f4c32c40138026 0x97c321801f0402 0x22f45e98e1a8403)) (q (w 0x7c3ec86430402 0x1b44468420184be 0x2d8c71d44fd9172 0x294c202839f1a12) (w 0x1afc35d8b491c72 0x387c27e86bd148a 0x1f6412f82011c3a 0x7fc41e4201803e))))) (q (q (q (q (w 0xc544dc425f840e 0x80400f85e39302 0x80618a8980803f 0x1a2c0db8dcf1ab5) (w 0x4b20dbc8a70e06 0x4045a645fd80ae 0x199c5928aae8e93 0x25bc13889748e97)) (q (w 0x39e457f476992f6 0x104440e476b9486 0xfd42828aaf183e 0x27e451489230cce) (w 0x1a9c3b58a37149a 0x23640e38a610d52 0x2c545d38a5b0fb2 0x1b8c30a86430c82))) (q (q (w 0x236462186bf0d7a 0x2bfa208c6bb0fb2 0x2c4c733476b8d7a 0x15242a5876a8edb) (w 0x1afc35d84110a02 0x248a208c7d911b2 0x396c7308985062e 0x1dae20886e30c86)) (q (w 0x10443b5853711b1 0x34b437144118fb2 0x104455b83a08ed7 0x1c4c5af43a18fb2) (w 0x2334461857111a6 0x235c280852f0a66 0x1aa435286bb0dc6 0x22e23c1c6bf1192)))) (q (q (q (w 0x22cc6968785862e 0x233c1d087830c86 0xe8635e84110fb2 0x199c1fa882f1b11) (w 0x38b47178e510c52 0x1a0455b8e231c1a 0x2c9c6e48e190c16 0x1afc35e86e31b2e)) (q (w 0x1e0e35d83a10822 0xc5c37a871312f1 0x383433386a51c32 0x2b6c4338e230d76) (w 0x38bc35f8e510c62 0x190c02581ef0c82 0x10443b58e2d0f06 0xeb408747ab8d7a))) (q (q (w 0x43e1ab836507b6 0x174c417c4a10875 0x127c2b184d1008e 0xc5c17e86fb110a) (w 0x219c3d581cb021e 0x207456d8ab90faa 0xfd40f78631103e 0x39440258d7f0cce)) (q (w 0x388c7068e2d1c5e 0x1af435286ab0ed6 0x1aec1d084110d7e 0x1e0c32086430c2a) (w 0x1aec7208410821f 0x135c2b88d88893f 0xfd4557881d1532 0x38b47178e510096))))))))) (q (q (q (q (q (q (q (q (w 0x152424f8ab71c46 0x190c320810f0a02 0x1af435487830c2a 0x12e20883a10d7e) (w 0x43e49083171305 0x190c208876b0d76 0xe8402585370dc6 0x1dac35e8972893f)) (q (w 0x14dc37186430822 0x1d2a318c3a10096 0x375c2b8874b8e26 0x1a944f489ed13e6) (w 0x244a3c1c6410c2a 0x1afc4ba87ab862e 0x1b8c32184110ed6 0x20c61d0804b0a6e))) (q (q (w 0x245a138c71304e1 0x1dac1388979062e 0x127c3c188310c86 0x1afc02585370dc6) (w 0x1dae31884110742 0x28f473d85710ed9 0x20c43b5891d14e2 0x1af424f86310f06)) (q (w 0x1b8c32086430d7e 0x1a541d0804b0a6e 0xe8402585370dc6 0x110c202404b8822) (w 0x2c541868bdb05c6 0x311429b81010dc6 0x2adc171c8d91c7e 0xe863ec804b09fa)))) (q (q (q (w 0x2d2448d874b1c41 0x3882208c6150d4a 0x15c4208839f04e2 0x291471c8e3b14a6) (w 0x1aec37186bd156e 0x1f6402582e30d7e 0x393c171439f8742 0x12c1d085370fb2)) (q (w 0x2e4a1cfc01f073e 0x10f420244118396 0x104470f8d090ba2 0xe7c2a48d970396) (w 0x1f6402582e30742 0x6d4043404b803e 0x2fc09242e3838e 0xe86702883c873f))) (q (q (w 0x37aa208c3b31795 0xaec37c443d845a 0x12c21e44438d02 0x229c6bf84ec893f) (w 0x46427c44fd8a56 0x20f449f821b170a 0x2fc07280df1316 0x1bd44368ab909fa)) (q (w 0x1aac24f891f0b12 0x14ac2088a490d4a 0x12c00f87d911aa 0x24fc6de88f889fb) (w 0xdec1be83d7133a 0x13b22c4c35706ca 0x247a318c63f18ca 0x11c5df46959bd6))))) (q (q (q (q (w 0x219c05f87d1024a 0xd946138425181a 0x1b5448f899d0f92 0xbfc62981010e92) (w 0x235400f86a90d4a 0x15c42fb87d90096 0x2dd42c4442589d2 0x267447c83ad0e52)) (q (w 0x16261ab836506fa 0xe8c340865b0121 0xd145418abf0bea 0x26740e7821b03fe) (w 0x4bc09e813f107a 0x1545a880870332 0x247c31f804f18ca 0x7c35286ab093e))) (q (q (w 0x229c45289d9141e 0x12c4c087d911aa 0x135c56983ef073e 0x2ca43f2881111f2) (w 0x36406b80c90e42 0x2184433886910d6 0x1a942c486f7181a 0x12c46a801f0d52)) (q (w 0x109425485710fb2 0x8846b9824e839f 0x23e40508dfa873f 0xe8e05f80d7024a) (w 0x2adc212c04b14bd 0x15434a4589803e 0x1d2e57c869c8dab 0x28923b5c7070849)))) (q (q (q (w 0x1b54095476d8d86 0x1b563ec804b11aa 0x1e0e02585890879 0x191454c8bd713e9) (w 0xbc17e8b430f3a 0x24fc47c80e903ea 0x2fc1ab838f0722 0x247c63d84ed07c2)) (q (w 0x2d4436a80fb0f06 0x2924355876b076e 0x132451981b7147e 0x16244c086d30eda) (w 0x229c6bf82e30d82 0x12c3ec88d5084a 0x314417e41b7803e 0x31ec1f08357071e))) (q (q (w 0x1fcc55c8317123e 0x7c35486ab09b6 0x385236ac04b114e 0x23e407d8391196e) (w 0x1b5405f80d70746 0x1dac1db83ad16a2 0x140456a89f507ea 0x1b4c519876d036e)) (q (w 0x1b0452485891302 0x7c2128d7f05c6 0x1f6402588d5114e 0xe8e07e8b3a836f) (w 0x12c00f8daf14bd 0x145438981ce884b 0x29740958d65147e 0x1dac31e89f5036e)))))) (q (q (q (q (q (w 0x235452f8425003e 0x1a520e7c04b0fb2 0x1c0c27b86091c16 0x1b1451281cf01f6) (w 0xecc21287d911aa 0x12c00f8a5f0ed6 0x1c4c2b189a4839f 0x19bc05f80851536)) (q (w 0x24fc48f812d03d6 0x73c5ff8c7b0142 0x2d441db87d911aa 0xeb44ce8365114e) (w 0x297400f8a5f0ed6 0x1be20e7c04b036e 0x36dc32b82950536 0x16f41f881850ab2))) (q (q (w 0xd0c1a284d715a6 0x21ac3908b291022 0x35c064886110ce 0x1c4c2548c0d0dee) (w 0x27d45128a3f0ae2 0x140456a852b0a62 0x2241b28a57039e 0xe741d68b51133a)) (q (w 0x1aa435286ab0ed6 0x22944ec8a0f003e 0x29743ec88d5114e 0x13a40258a5f036e) (w 0x78464741cf884a 0x27d405f82fd0c8a 0x21b413884ed1572 0x127c37a8a25123e)))) (q (q (q (w 0x1a94355871309fa 0x1f6446a84250822 0xed40e78a490cce 0x26741b288a716a2) (w 0x7c52f876b075a 0xa6e02581b714ba 0x180c0748d59123d 0x16042c28b8d0c12)) (q (w 0x2fc4e88a9b09ee 0x158c09687030966 0x321c2e68d650ba2 0x26741b2829b147e) (w 0x199c3b583ad16a2 0x1f6446a88a7003e 0x109452f81b714ba 0x295c02581cf1492))) (q (q (w 0x9c452b429b8096 0x14c44fa8a25147e 0x292414d8ad50a56 0x235421284e9039e) (w 0x12c0db8a5d0fb2 0x6dc6bf82e2836f 0x2354453801f14be 0x322a0dbc7d90096)) (q (w 0x12c0db8a510da2 0xcb44de401f803e 0x6de198801e8097 0x28dc5f2810114d2) (w 0x7c3ec88d90d96 0x9c62508434839f 0x23942c5859b14c9 0x2c00a80128537))))) (q (q (q (q (w 0x562958c688027 0x31f41f8c32d003d 0x26ba208c1cf0fb2 0x7c3658425865a) (w 0x6dc1f88906893f 0x104424f81010e72 0x30ea208c1cf156e 0x1b14128897503c2)) (q (w 0x148435486ab0c7e 0x22e4649881912de 0x1b340db89030fb2 0x54c2e2449f803e) (w 0x20441a282fd02ae 0x207c40e87211572 0x19ac0fa85eb102a 0x249c470849f12f6))) (q (q (w 0xf841ab838f0722 0x2d4463d896700aa 0x1c1c1ce83b7075a 0xfc44b48d7f05c6) (w 0x221435386a50d56 0x25fc25486330a42 0x240c40c896f12f2 0x324c3ec88b9036e)) (q (w 0x7c3668411039e 0x10444bc897f0e32 0x1220a9c01f0d9a 0x22f20abc437011e) (w 0xcb44b4449f865a 0x13f600f86cd0822 0xd5c1bd88e9124d 0x10e402381248b03)))) (q (q (q (w 0x249a27ac41d09ea 0x33ec32d866f1412 0xfbc27a860b0d02 0x1f44594863109ae) (w 0x1bdc6068867017e 0x25bc44286a90d4a 0x259a27ac63f1032 0x16061b28581075a)) (q (w 0x1b144ba857109e9 0x148438784a90c66 0x25e4649881912de 0x18fc63282e30b02) (w 0x54c4c184fd110a 0x1f6445c81b71206 0x7c36681cf0822 0x7c366841112fe))) (q (q (w 0x39e0738e5889eb 0xb8c41d80df09d9 0x94410d821f009e 0x92e29588850496) (w 0x86c5c28d3b0c25 0x3ec072883a8b03 0x181c17184fb09da 0x16262958885043e)) (q (w 0x16243098d3b048d 0x7d4493824b0b02 0x2b043f28b0d03c2 0x1a0415d87d115b6) (w 0x33ec604886710d2 0x199c25480e70dea 0x260c38786a50ed2 0x13f44bc852102a6))))))) (q (q (q (q (q (q (w 0x25bc27a897b0c5a 0x22e40db89031032 0x10440e78c930fb2 0x10444bf801f0d9a) (w 0x2cf2073c01f0d9a 0x1e9a0a9c3b3175e 0x3941cc883b0436 0x260a125c1730b1a)) (q (w 0x92c4ba816b0dfe 0x2ebc27683e1075a 0x11fc25c807d05be 0xf240e585cd0ba2) (w 0x14c440c8c8709fa 0x324c45c8903110a 0x73c0db80e70822 0x39e00f86cd0fb2))) (q (q (w 0x1b2407383f11369 0x25f45e68ab7003e 0x7c07386c90d9a 0x1152073c965003f) (w 0x2c220dbc0250066 0x14dc52f41cf8376 0x37407088128497 0x374070880687e3)) (q (w 0x37407088448823 0x13f66e48b5889eb 0x1606594880f17d1 0x13f66f784fd14bd) (w 0x2bdc53e8c89179d 0xd6c492458987ea 0x2482303cb55128e 0x2492304c90106e2)))) (q (q (q (w 0x184e5a2896306ea 0xcde19683371201 0x22521f8c0e307e1 0xe601c803d1772) (w 0x2092318c4951695 0x1efc412463d81c2 0x15cc06b8c828caf 0x26f461c84fc8d2b)) (q (w 0x1aae31786de89fb 0xc2c0808c631cad 0x13f627e8221061e 0x1b5670a819502ed) (w 0x251a37cc36f11b9 0x324404347699742 0x39ba3b5c00d0282 0xab40ee4783807e))) (q (q (w 0xab61a6830b03bb 0x17541fa8d210bd9 0xc2472383108f93 0x1f460f0824c8613) (w 0x492203c1af080d 0x21a3ecc0550376 0x3843ec8125035e 0x3744234819809e)) (q (w 0x874123483181c2 0x206416982031087 0x23c2422c005009e 0x237a425c95706de) (w 0x2f5a468c35d06b2 0x49246ec5730b02 0xfd439941cf839e 0x246e19689648e67))))) (q (q (q (q (w 0x40429a840509fd 0x296c5b4894292fb 0xb4c16d8086934b 0x1fb24dac1fd048e) (w 0x27c607080dd160e 0xcb452f4a098236 0x1bda517c9bd1443 0x28bc4b24a45959a)) (q (w 0x29463358942949f 0x21c529c13d0179 0x13c3f6830f043a 0x2c1c45787d9039e) (w 0x2ca44078e30839f 0x69c06b857309b2 0xfd46724a69897a 0x29c63248a4d14b6))) (q (q (w 0x296c03183ef19c9 0x1fb45d4830713ce 0x18e07c88af1042 0x231c2f6820d0fa1) (w 0x29342ea861b07ea 0x1e243e98a7100c6 0x2ee43fb87f915ee 0x14040e780eb0242)) (q (w 0x27e420f85431452 0x29a447e8a090a96 0x27e42a18a290a02 0x23f2031c9bd0a96) (w 0x18c4b241cf8ae6 0x29544be8a37149e 0x18e27e8def1486 0x4a4093809f1611)))) (q (q (q (w 0x187467c44fd8202 0xd743b447d18baa 0x4ac0538b088ed3 0x115c2068b1b01f2) (w 0x16c325882108b2 0x282655e85fe92fb 0x3552534c0e51079 0x292432584571042)) (q (w 0xfc0944a89914e 0x10243258456955f 0x23b459c440980b6 0x20aa476c2210c7e) (w 0x3941f64abd81ca 0x69c46e4aff95c2 0x2c960188a9091bb 0x136c0c580af0eb5))) (q (q (w 0x2ed453e8bb909d6 0x7a40fc87cd0f9e 0x14141fa8d33086e 0x107c30d810d097a) (w 0x14342818a24815f 0x2cc66998a4c8eb7 0x135c5b6877f006d 0x29f432e8685118e)) (q (w 0x1f3c5b98d3f1516 0x296c53884a90f9a 0x107c69983f50dc6 0x22b417f80af0c36) (w 0x29342ea8a1713c2 0x290c2818a550d7a 0x24a47358a37097a 0x28a40318def149e)))))) (q (q (q (q (q (w 0xdc72686e2806f 0x18c5278def045a 0x1afc527403792ca 0x1ab46f24037806e) (w 0x31ac21140638fde 0x1dfe0d08aea815f 0x115a2c3c5870b2d 0x2fa22cbca910066)) (q (w 0x37c402447cf8a2a 0x293e0648ad69253 0x10d2538c19b07a5 0x2b5e31483f519e2) (w 0x2af2575c40d0be9 0x206c6ba4abd81be 0x2d0e333862b0de6 0x2d1610181fd1075))) (q (q (w 0x19ac162877713c5 0x2d2e0648ce08eef 0xb145f487b707a5 0x19ac25489c08f6f) (w 0x34e426b49c18c52 0x2d364338adb1652 0xa2a263c72f098d 0xc544de4b558baa)) (q (w 0x1fb201bc037130a 0xdc4b24b6383fe 0x149464d88c8806f 0x2db635882fc96cf) (w 0x2dd62b784a70b89 0x36ca5c6c3fb09bd 0x31241ff458b8b16 0x1ffe32187fe9727)))) (q (q (q (w 0x17ea33dc67b14c9 0x94c139429d853a 0xb6016841694cb 0x105e25e850709b1) (w 0x107c5dc8d010c01 0xcb45194ba98a0a 0x20f41968824977f 0x2f3e6bc8946979b)) (q (w 0x1bda5f2c61b1a8d 0x31bc5dc46f78ad6 0x12f42828b9e97fb 0x309e28d86de982b) (w 0xfd43338cfd1ba1 0x2fc65f8885a9853 0x34da31ec0dd0c79 0x1540964c39858a))) (q (q (w 0x1b1e6d686c69877 0x4aa61fc3211305 0x363c26e4c4381fe 0x31462508aaa988b) (w 0x219c5948adb1b21 0x314e33383f50dea 0x294a614c6291851 0xfa42f441038206)) (q (w 0x1dec10a4a5387c6 0x2f462828bd08ef7 0x318e0bf806b1079 0x21a632c0eb1771) (w 0x41c0434c6985a6 0x15412341078082 0x161e2c6858698d7 0x2bf25b3c5b116cd))))) (q (q (q (q (w 0x14840494afd838e 0x1da60a887688127 0x18c2463c6cf118d 0x1b3c60a4631807a) (w 0x162e1c5858a982b 0x2f9254dc3651535 0x19140294be58d9e 0x1f6e29a87da80a7)) (q (w 0x20624dac00f1369 0xd944d54819800a 0xb4637582d09357 0x222a637c13b1991) (w 0x14dc730488b8c36 0x32260028db49907 0x33623b5c3870ed5 0x1c7c3bb4c8f87d2))) (q (q (w 0x2ea63678ba88eef 0x221a648c6211a61 0x1c7c3db48878ace 0x1dd600f87748f6f) (w 0x1f7a0a5c07b0295 0xf243b447df8d52 0x1f6e32287da8ed3 0xb4234ac5030d29)) (q (w 0x1b3c44542d18cc2 0x1f2630d87c88cc3 0x33322c4c5150b11 0x119c0a5488b81b2) (w 0x1f7e25e87de8297 0x31161fd86691889 0x256a631c0ad18c5 0x1e0c2294caf8d82)))) (q (q (q (w 0x2b1e2b98ac6996f 0x17b22c0c5730b01 0xf8c1f489cf0c4e 0x333619589009993) (w 0xec2ff4cd9866a 0x39a427b403b807a 0x15240738036807b 0x33860728e7681cf)) (q (w 0x1662678c03307d5 0x37c534459981ca 0x154426184ea94d3 0x245c5f78a3a99f3) (w 0x33f62ed85f89477 0x34062b584bf1819 0x17ba684c2191079 0x144436f4d0d8d6a))) (q (q (w 0x12240164d118c5a 0x122664785ec805b 0x23fa37bc6e70ded 0x345e4a1893f0176) (w 0x19de2bd86770df9 0x348624a8d4113fd 0x147472486af18a5 0x125c6904d2d8c52)) (q (w 0x43405d8cd89a43 0x34c62b9815a99b3 0x34de47d85931481 0x1712158c2b10d1d) (w 0x33644b04d39895a 0x34ee3888e5499b3 0xc2a69fc26903bd 0x188c4e24d41877a)))))))) (q (q (q (q (q (q (q (w 0x351e0c883c6938b 0x2f625c6c56f1719 0x27b451c8d5583ea 0x10fc27f4d5b926e) (w 0x118404f824e887f 0x116c24e8452813f 0x35d64e689609acb 0x35fe4c086bb1305)) (q (w 0x362652e86bd1495 0x2c666c486bb1631 0x18a460f86ad18a5 0x32bc4b14c538cce) (w 0xce41958cd8995f 0x10de3e6843699b3 0x2fda347c5f70d1d 0xd25fbc3c919b2))) (q (q (w 0x2032026c04d0406 0x1ab46ea45898b12 0x13542444d898de6 0x237a244c56f0aca) (w 0x24926c7c37306da 0xc4a37ccd8f0df2 0x35da189c21d0786 0x2e6434d4d7783f2)) (q (w 0x9fa5ccc2c51872 0x36863398d8f83ea 0xf8c4df8ce513a5 0x7fc12443e387ca) (w 0x26fe33380ce87cb 0x274e6cf8c690491 0x253a634c667143d 0x1dc3434ce5937e)))) (q (q (q (w 0x18942ff40778932 0xda6d3c6cb083e 0x2cba6d6c1c905c6 0x2aba652c70d194a) (w 0x33b40944aaf8082 0x36be3398bb699db 0x69c2b985890f9d 0x42c57e45898c52)) (q (w 0xa600380291b67 0x2ba6dac2191369 0x12f45ce84eb01e2 0x2c4c5e840af8a0e) (w 0x26e405d89bc9b6f 0x373e35d89ba9b7b 0x199c3f8828716d9 0x261c62d808496db))) (q (q (w 0x24ac4de867310ee 0x37c41581fd03b6 0xc6c48388bd12d2 0x2fc0f087810666) (w 0x1afc4dc8949005e 0x1b0c4dd86c51366 0x5d60ba894890ef 0x7526f2c6bf1372)) (q (w 0x25240fe839b01c6 0x1afc4dc86c310ee 0x37c0ea48779bca 0x1afc4dc88771056) (w 0x252243bc949005e 0x98c6dd4de583aa 0x33f26ddc3871932 0x15d45f14cfd8d06))))) (q (q (q (q (w 0xac43824de98dfa 0x17dc6924deb869a 0x29f454988629bdf 0x1f8662487e090c7) (w 0x4341998dbd1b61 0x198c3794c499292 0xdfc37e4dbd8dca 0x1bca6f9c66f1be3)) (q (w 0x346c37d4bfb97f6 0x37ee05c834e9a37 0xd5258bcb1705f9 0x36c213dc34f04f6) (w 0x1ba41454e058176 0xbf45a58b949c1b 0x15ec2b585d70bb2 0x21f41458ab91532))) (q (q (w 0x141440a881f103a 0x199c00f83f517b2 0x4045ae4b95897a 0x9dc23b85f09c1f) (w 0x19ec49544778cea 0x7c36589568cf7 0x80610089609c33 0x845c94e1b9372)) (q (w 0x387635f8a229727 0x2a364638a8d04fd 0x11a266fc67319bd 0x387e1f083d9038e) (w 0x2b0a3e8ccdf0fa1 0x1c4c6f94ac38766 0x3ec27d4cdf8af2 0x2bae3258aea9c43)))) (q (q (q (w 0x199433b86f717c5 0x2c1c57f81288ccb 0x16c29581011962 0x1bde31489b68cef) (w 0x2bfe02d86450499 0x2f0657b8a931781 0x388e33386290bd1 0x1acc25e89eb1462)) (q (w 0x2bdc53e850109ae 0x1c4c4cc8e229c4b 0x38944f48e1d0cce 0x26665498af70d7e) (w 0x266450e8bdf1455 0x152428086bf14fa 0x2bdc0f68dae9333 0x16c6bd4bdf9526))) (q (q (w 0x1c343af4daf8a96 0xe1c6dd817c9c4b 0xd1455986f49c4f 0x3e43ec8b3c8deb) (w 0x8646358b3c9567 0x29566928a5498d7 0x17c2692c5150185 0x19cc6624e2987de)) (q (w 0x15f420b4cc586ea 0xf6c1d88c7a9c57 0x36dc4f14e2d87c2 0x38be05f8e2a9b6f) (w 0x2aa5bcc36916f1 0x159c3794025804a 0xb9c1a44e318dce 0x98c0b1828e9c6b)))))) (q (q (q (q (q (w 0xf92147cc991b76 0x13c3d243e58432 0xe0c1d38b648f4b 0x379e1c28de696cb) (w 0x301e1bd866f180d 0x11a2680c6e71a01 0x38de1f083db05ba 0x31720b0c1611b75)) (q (w 0x15042044c5d8a6a 0xb8c08f8b108813 0x16c29a812c9c73 0x88c1854e3b837a) (w 0x38fe2b88b2a8447 0x3626435881d1b11 0x4b2720c3a70699 0xb8a270c4e109c6))) (q (q (w 0x16c0808c5d1622 0x390e3748b7889c7 0x11a2629c50518a5 0xe1470f83db05be) (w 0x393e40d875e9c8f 0x309a728c1f51b6d 0x2c544424e558c66 0x2c5655b87ec910b)) (q (w 0x12e2440c31b1101 0x22044424e598906 0x396e19188849103 0x397644086bd114d) (w 0x1c4c2b886e916bd 0x22aa72fc4bd0a06 0xeb44c48e5f0d76 0x1afc40988a30e0e)))) (q (q (q (w 0x3c002800d108e 0x10401f8b1f112e 0x3a244bc881114e 0x340958aaf037a) (w 0x1afc01f80050082 0x223a01fc881114e 0xfc2a58537112e 0x396c4398e5d113e)) (q (w 0xfe44088a7115e 0x3401f831d1055 0x16442800f000a 0x11402186430c1d) (w 0x22bc0888881114e 0x16002887b0102 0x2d7c006c06309ad 0xfd428a87130ae2))) (q (q (w 0xfe2fb8404801f 0x1942020c5f70c9d 0x17dc21540438bee 0x18e2fb85f2808b) (w 0x2952040c60b14a9 0x183452a41118c1e 0x10ae2fb846c880b 0x2952236c64114a9)) (q (w 0x190c52a45f38c8a 0x183631f8a548c17 0x2952301c60314a9 0x1a2c52a42218442) (w 0x18163028a548c1f 0x2952213c42714a9 0x87c52a421b8436 0x89e1138a54843f))))) (q (q (q (q (w 0x295231fcbbb14a9 0x2e9c52a46419746 0x191659c8a548c87 0x2952327cb3714a9) (w 0x2fcc52a465196b2 0x21ce5998a548d17 0x376243dcae514a9 0x1ffc52a48818bee)) (q (w 0x221659f8a548fff 0x772447ce0b14a9 0x14c52a41dd8bee 0x225e6eb8a5480a7) (w 0x295244fce5714a9 0xe7c52a47398e72 0x1f6e3ed8a54873f 0x2952451cc8314a9))) (q (q (w 0x17dc49d43a18742 0x22ae55f8a54914f 0x2952144c5f70511 0x23b452a48af9ce6) (w 0xab62fb82ac91db 0x295249dccc714a9 0x17dc1f14aaf97de 0x10fe2fb843e87c7)) (q (w 0x37aa52acaff14a9 0x17dc1584abf8bee 0x17de3868e548563 0x3c35786b317f5) (w 0x1c4c31483f50cce 0x1adc607400f8ae2 0x304c37d4ae58d62 0x1e7453c8a9910ce)))) (q (q (q (w 0x35c1be8ae505fa 0xb0c34d4aff8afa 0x98c0a58086963f 0x2ffc70882930696) (w 0x122c035813f02ce 0x52e002838708fe 0x21a0b3cc691445 0x142344087800a)) (q (w 0x11a6002879e8697 0x2d423cfc00513cd 0x145b749e7800a 0x2cde0028b7c9667) (w 0x5b2230c00508c1 0x14485416d800a 0x119600284649217 0x2c6a432c00510c9))) (q (q (w 0x142354b1b800a 0xfae00283ea88d7 0x31d259cc00517fd 0x143214b3f800a) (w 0x2d460028c548c87 0x35a25acc0051931 0x145a94b6f800a 0x2df60028d7296a7)) (q (w 0xa120c6c0050319 0x1463d4285800a 0xaa600282a89747 0x13b21cfc005073d) (w 0x1417144ed800a 0x8a6002822885c7 0x274a4bec00512f9 0x1404f49d3800a))))))) (q (q (q (q (q (w 0x2e9e0028c02813f 0x33c25ddc0051c3d 0x142034bef800a 0x2fce0028dba880f) (w 0x389a5fdc0051b59 0x141474bff800a 0x263e002898e851f 0x582601c0051c6d)) (q (w 0x1471c4161800a 0x138e00284e2981f 0x38b2609c0051c8d 0x387452b4005800a) (w 0x31a616f8c6098ab 0x300c5dd81b51671 0x31ee18b891c98eb 0x1e65da8a8b00f1))) (q (q (w 0x25fc641cab714b5 0x2ee40898bdc9933 0x323a663c41f0d9e 0x245a678cb4b01b2) (w 0x35a6466832f0176 0x290a6b9c36305f9 0x1aec5204d699ad2 0x36b607e80869483)) (q (w 0x88452a4dbb9032 0x24dc3358d5a9baf 0x138c3b84d5b9472 0x32b41ef468d8d1a) (w 0x37661c28bba8ee3 0x28fa6f5c34b069d 0x32c2705ca41065a 0x4aa658c677007e)))) (q (q (q (w 0x28c6304e1f85c6 0x32b45a782e3012e 0x8643cc8b7d075e 0x38b655b8a429c4f) (w 0x382c51f89b10b46 0xb5c0c645a39482 0x379c1d38bb307b6 0xccc466418d870a)) (q (w 0x168e2d189589483 0x1c6c1628bf10dbd 0x2fc62138e209767 0x278a6f3ce2d12f1) (w 0x1af451f4e0b83da 0x38e605d8a429c6f 0xbf2723c6bf1439 0xd9453b47358e6a))) (q (q (w 0xdf42be86fc9cab 0x9f409f8bfe9caf 0x265272dc8651672 0x18a41548b950dd2) (w 0x2bfc51589ed11e6 0x226428085370a96 0x1b8c2d18a031396 0xdec30586bf143a)) (q (w 0x28f433789b105ca 0x133437d48998b46 0xaa44ca86e90d72 0x262c50e80d711e6) (w 0x29fc55c88670d7e 0x17546ee881f15b6 0xb941bd801f1132 0x168c51e866f1362))))) (q (q (q (q (w 0x28fc35e8a3903ea 0xc5c18d88cd122e 0x1ae649b83150632 0x11244cc6bd1471) (w 0x6f41ef49cb89d2 0x29046b48a3e9407 0xb0c34083aa9483 0x2c9c48b846d163a)) (q (w 0x245a5caca431692 0x2e544d883291692 0x1a041068a8e972b 0x1c1418589c50baa) (w 0xecc48b861508da 0x290c17a8b49164e 0x27162d1801f172a 0x168c5218ab705e9))) (q (q (w 0x379a17ac6b912f2 0x331c5154a8f8d72 0x383c2688a3b01d6 0x265437e83bd16ba) (w 0x1ac437488671316 0x28746ad8c2915b6 0x2a3c4d883290d7e 0x18a417a82871486)) (q (w 0x177c0fa89c513da 0x290435c897906f6 0x22642d189370cde 0x175467a827e85eb) (w 0xbd617a8a3c84ff 0x1ae44bc832d0f1d 0xe7a17ac2f5147e 0x1ae62f9839f80b6)))) (q (q (q (w 0x190a17ac2f51485 0x154128478f838e 0xf640e389e69133 0x27160e38c3a926f) (w 0x17da51dc2e91c19 0x1ba43868b7914ea 0x290e10d8a549483 0x21a53ac42709ed)) (q (w 0x360436f4a8f827e 0x12ba352c6a50d5a 0x11be23783ff0fc2 0xa3217ac2f512b1) (w 0x40439c426b84d6 0x1b345158979095f 0x2cf23f0c6c90d96 0x3e45ae4a2b80aa))) (q (q (w 0x2e561de8abe96f3 0x1c070806b0da9 0x18b41cf89ec9877 0x2ba26adc6150c32) (w 0x17543338e231036 0x27b451c8a3d07ea 0x1b8c305864d0c92 0x1a344bc4d698b46)) (q (w 0xcb418d8c9b1362 0x1acc711468d8992 0x388a64dc3f509ba 0x28f41fa84dd1626) (w 0x1ab4357864d13da 0x1af451c8d690dc6 0x28fc06b85a30afa 0x26ec5010d1a)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2251609940123707495251472887627780),(2,869298094457823392),(5,14631403653),(6,2495003807733439070947687925432388),(7,4612194980717128228937),(9,119860458881048),(10,118211795673241),(11,89070240825456),(15,974901),(18,62870636617056572025176197),(19,1026932878649893001),(20,4340913555048982131126227610738821),(22,116561655931021),(27,1144037463540572278),(28,12618536781614682906631),(29,13208400238713586335751),(30,1121524414817165481),(31,13423403111),(32,1117020815994978407),(33,1117020815994716263),(34,14362927207),(36,9740061028098951421956),(37,139650862620725),(38,59243748495756043683463301),(41,65289927282490106413359206),(44,136902687924376),(49,17047609447),(54,66498483964537087903080581),(59,33854018603800831694340102),(60,8376927351593282970459234346778646),(63,103366643687583),(64,130857454583910),(66,38690238400107759884599316),(67,11678236816),(71,99135754527523827993837585),(72,111225898279995991998603281),(73,9150476873897981190217),(79,8560149530649933652113),(86,9150314730021503279224),(87,31240946853662787729694968644781354263002304528388),(90,130869245464505973024653331),(93,140204444033176),(97,20771662145633012960815346511126167597),(102,2535603290470288584192343247396889),(103,309519165960682791220285775897),(109,1703885825068828578298268649308164),(115,1144051209113960601),(118,279805582444863566835836362772),(122,10256632915856673923090),(129,824246153520513171),(130,118210789040275),(131,968374536876777616),(132,108505815185863076356096048),(133,963870386419851410),(135,1135007172930797621),(136,127556637737062),(137,2924887),(157,102815948365981),(163,64382199801014222205427859),(165,547231461933678811951114969221),(169,1148524020133863577),(171,54503702640835042062978554688285376516),(176,7121285480700766822549),(179,1026937271662518356),(181,8154023897059201384501),(182,3570132465858042450274347536351285),(183,1825580282690812405835944039596036),(184,122515776477763327340115357399514867712006),(186,105564391546944),(193,106390194929469984315006999),(196,106115154280476),(198,1139516821147672745),(201,117659959255191),(206,703177749821822150881258446868),(212,136904768676041),(219,8560226109437932511365),(225,279804977834523939713377796104),(231,1144000073769394261),(233,614067226774209781192432091256),(234,864774699459543093),(235,124825206662251983023669283),(238,94019519832167),(241,13134568226422339739683),(248,107599010140682712871411717),(256,136351656640577),(260,1044961021390069893),(266,10846928735012546469922),(269,92919941062758),(271,96218610196582),(272,100616656707686),(273,104465886994595),(274,66800973817955370804969525),(275,100617059360870),(276,66497819985342022083092628),(277,140203706032315),(279,8560248627436069265541),(281,8560081978854747472005),(286,954853841182040210),(293,1144033616793378936),(298,337580048373129268614706056121361532977172),(303,9150616477794412150904),(304,986392784549552285),(307,869297544702009501),(309,71333486338787194642399372),(312,99139628415845147576156228),(317,855786745417277594),(319,2474746158139572755249259975426084),(320,7221300422609028972433429892464660),(321,17047437516),(322,1148524020469465245),(323,765085634516765142389776416804),(324,136353804116071),(325,15237560108916392214578),(327,584366036150313937223810293917),(328,8412670144302153113621),(331,108203214755541699262816303),(333,1139532214645030940),(334,886400735498763035597200678959),(337,126941269622481847776002086),(338,102266461061291),(340,106115422822557),(342,7010609527556194762855),(343,105015105847459),(344,16040419431),(356,92363339235377),(358,111225344855152483302383633),(360,126941380505638513257439277),(369,106114550341785),(376,66497856833785376866992273),(378,15033794656),(381,113643749955255696165109847),(388,7010586999660775391376),(393,1148518522038853782),(399,7896075762185391144988),(411,11275280449),(414,17047142425),(421,106115691405456),(463,70125113998061468111806566),(464,74960411403094023478378598),(465,140200014766233),(469,316946806270209086154976133165),(476,139650862686333),(486,21270183461566677158022136442858536980),(487,16711123056),(488,1135007171857055797),(497,99139296414992465398530115),(498,8560320675133026279587),(499,59485062437015105915108400262820184068),(501,108312768168068),(502,109412279795844),(504,729669461565677652),(511,11953868503918762827780),(512,309054435489316316998789229652241035658715513474826244),(514,130857454321766),(515,95668317429913),(516,8449568162993812086937),(519,64382863798220936614838405),(520,7895936133009253769302),(522,1026937276964864197),(523,12544330956260780974100),(524,1026932878649892996),(525,1026937276964839556),(528,179226167279687),(529,179227241021511),(530,963875881494429749),(531,118210990497894),(532,14362935495),(533,100067035111527),(534,17047609518),(539,124523196739431040662667272),(542,136351656091689),(543,128107534270567),(544,1044930232648343685),(545,39714276677524641539101102248064319548),(560,12819243169),(561,106115154411564),(562,112710814679172),(564,131403519107230),(565,120407396073604),(566,136904835670118),(567,29017319088586640263872516),(570,12544182333624451440660),(571,7221280614359363798183568682098724),(573,116560447045657),(578,8707908163813372436644),(580,3969674219586561100392815582411545615609675780),(584,1837521430901375006),(589,123160135082128),(590,128107467563177),(591,864774699459452952),(599,968374536541249638),(600,1044931881915957381),(603,123159329734856),(604,114912656949392),(605,123159329734800),(611,1825629815405912092242252031639556),(615,11693407061299534870681953027767661169450737238037),(622,67706081330310645811683357),(624,8154420255612885737608),(625,7933005281335363051673),(630,65289927142860925175013524),(634,9297888682611179692156),(638,972895729294188692),(647,13872514559910437724247),(671,8412580083305594781745),(686,124826092304153396034289690),(692,871548476862213607912668135453),(699,871548477452536439868466921501),(703,2515281263158786803703400460992540),(704,6916581478613796245965975121559581),(707,139103053717600),(708,279804977834492407918379696157),(709,9335038892430503157900),(715,574473094970082794893888233608),(716,8117540287063193231493),(719,108203214782563847118823462),(720,8154384221869138354346),(721,15033401440),(725,2096542207670886640602117310564065585510080379310240219140),(726,107598235323386771469148165),(727,1576312102422495262),(735,7822284272946888998961),(736,2596388618048038948790389746933780),(753,1116998272918945845),(761,128106594902118),(763,113643639274794003492151369),(766,7969898751338826858641),(769,131407277514854),(770,131407277252710),(771,102266124640317),(772,1134999469436674088),(773,136904835407974),(774,128108473950310),(775,140203772993638),(776,140200283398255),(777,138550008356925),(792,3763460089245669244944),(797,614070551762994123787824332920),(798,729669461565677620),(799,8449401512213265809510),(800,1044943977483411558),(801,869295343665283174),(802,8560113501852780265574),(807,1121496923871871078),(808,1121505171148709990),(809,2596457948433374528592112544874544),(810,1117018063188656233),(811,52292277445516234018922548),(812,12886392984),(816,32644797613785568709779494),(818,8032775076166156673427449531826221),(827,7933059328928938008729),(828,1135012670756855861),(829,9335119974268372779052),(830,1582186419313723367543556622385158),(835,1648379043718709294),(836,1648378493627318318),(837,1031433177661751398),(839,16040444007),(840,900808995714924616),(842,12544222867120810532893),(843,864791192133959733),(850,316949828990609012000148881444),(853,113643749955258444944179241),(860,7416460412975978848358),(867,12886393000),(874,472949921383446610264605212812),(876,125352715067437),(890,2596457951153457433556250242990106),(891,864748859594186816),(892,94568469504061),(912,3383611),(913,14352044320389790793794),(914,14499438098204019703812),(915,3547451),(916,855787295844049043),(917,14794766178158820032578),(918,14610172612439680614406),(919,15089733908562725355524),(920,15089787958356128956422),(921,126034243333491482748854292),(922,20771378191898561837303292866312044564),(923,119859250946199),(924,100616656568422),(925,3547417),(928,3318025),(929,3350793),(931,2596457946921479298736985873817625),(932,968380035307593881),(933,107900798860221651819823152),(934,103367511445551387431854150),(935,14757800630218742456338),(936,14794640053176776130566),(937,15385134061506068627506),(938,8707732492637753811089),(939,15532708014095745040434),(940,119860458913820),(941,1117009262330716247),(943,114852675792889672457035836),(944,3219739),(945,954846687443263509),(947,7221379650771543236788617971671108),(948,102258943959069),(949,463042169349179571497212215443),(950,139104864895060),(951,3547421),(952,869295345208918160),(953,3350817),(954,170161456236170985723697901083265981628436),(955,279804977834492407918379769892),(956,3252517),(957,14646958014196714102818),(959,123616244075262640916799494),(960,12885893161),(961,905319193217540233),(962,819738698622246936),(963,3547437),(964,3481929),(965,1582186420220897410657437207363590),(966,111229993524735999197446192),(967,869295344202227814),(968,1148554808674287815),(969,3350833),(971,3088693),(972,104465886945443),(975,855784545856987280),(976,3383607),(978,8560320671284265689221),(979,58337054131054968615149713),(981,954855485616873525),(982,140203705983159),(983,774708206148550700),(987,18777313062001057206856292859377983520),(988,3547457),(989,3187015),(990,207996898847158477818741964804),(991,779215655408902277),(993,14499618272979467206722),(995,3252551),(996,255046176864330879080394727460),(999,871543943390394555002683662368),(1000,309521885859327508242703425577),(1001,3481959),(1002,3514697),(1003,2292174757820739162940198795452420),(1004,6235706646178032681105),(1005,7933005282983690838118),(1006,53198971810228306418278551),(1007,267897727131297793740453417331652345778334388377927684),(1008,8264902537479665410144),(1009,756693807639068712),(1010,3481969),(1011,3514711),(1013,933445479859504793384852619284),(1014,139648849559684),(1016,316950433490434824910536146980),(1018,118210252169375),(1021,1026909785281298532),(1023,1121506270660337766),(1024,4103511359879034376757658085426249045511487494),(1027,963859390498111574),(1032,3514721),(1033,954852191243370580),(1035,11363757331797655191572),(1036,6420228132309881241733),(1037,3121509),(1040,8560320675132556468360),(1042,89070240825396),(1045,864780198695960640),(1047,99139628415845147576139784),(1048,8264871014483444801632),(1053,819744202422255670),(1054,1116981777828708472),(1056,1031434827398979717),(1057,6752301060730723270792),(1058,55314739582013447204946053),(1059,1008895386771816544),(1060,309521886523486867637536489532),(1061,963856087936147517),(1062,12282282143),(1065,13134626775416653520932),(1066,1026913082406707240),(1070,871548477452536442068228349969),(1071,124826092412248034099478578),(1073,1032480683002335215376782557204),(1074,7121285482900595490973),(1079,62870636635070970534658181),(1081,968384433085423718),(1083,959372284820365376),(1085,968384433085554790),(1086,20771662155537440301522509057554415676),(1088,125355600715879),(1090,1121527162589200486),(1091,2596457949944125916191783693893692),(1093,7971828801270361396126752725704710),(1095,8449401512213265662054),(1097,2596457946921811353642762271891493),(1099,1121524407165583400),(1100,8560081976655388811409),(1101,125357211287577),(1103,1071974370401108070),(1105,9187528005630316191846),(1107,963864886244073516),(1109,1071982616738316390),(1111,1148518520562253926),(1119,2150185509078721673959301611405318),(1120,986394433817075869),(1123,13208332683068834390054),(1128,85766269542459),(1134,2292162378420272540179404249538589),(1140,7121298999746791547040),(1142,8449433037409314996326),(1157,7121285486199130292377),(1160,119860459012161),(1165,17046642753),(1172,1338738079320908069915986548015108),(1174,6899906537418279641241),(1179,9408708775685859319961),(1181,1031433178601300070),(1190,7010587004059828691102),(1193,1139547059998924920),(1198,108203214751036998446268454),(1206,797232803100295327),(1209,125356540756068),(1214,69218973071709751813152921),(1220,837758600931737658),(1221,93091900251237576618647572),(1223,869298094457856157),(1228,69291060137610711101637676802813689924),(1230,12483231802),(1234,13135225789351465885749),(1237,316950432567971496243014959129),(1242,6383334649110935617672),(1247,309519165702428374188352053273),(1248,911162558709686628011282538541),(1250,7969862727489610219665),(1252,911162558709718157057434427433),(1253,13355507799),(1254,16711122996),(1256,136354073247864),(1257,8560068465856641007774),(1259,1556532),(1261,94566389096507),(1263,2292174757820739162940200003551238),(1265,107598567364772951415431204),(1267,140200686117008),(1272,76773541815054589247013013),(1278,138550008324155),(1280,8449545644995675234437),(1281,869299193499590809),(1282,140200014897321),(1284,113945612398711187842842662),(1285,13909421561056030588988),(1288,16644374553),(1290,138553096503420),(1292,118211795796121),(1296,139654620258357),(1301,1148518521636069513),(1303,139654621298741),(1309,124826203092707527279206455),(1312,309521584181328966144806576173),(1313,7416352316139158839398),(1314,2596457951153937301127937294794812),(1319,12544200349672429494291),(1320,1144008870936289381),(1321,1603340847951945795),(1322,7416352317238737576038),(1329,16643530807),(1330,90675745743992145096056868),(1331,17114259615),(1332,9150544416351278243960),(1333,33249445000048514215288873),(1334,1008923977697927257),(1335,107900466719733738002497604),(1336,96720005997258559044681776),(1337,3088741),(1338,118761685852262),(1339,14020102025498287636539),(1340,3449141),(1341,2150158270771006118228631549427716),(1342,3416405),(1343,3481957),(1344,11400574281844173340708),(1345,14647012050793696116740),(1346,9924645567924050903044),(1347,212522434562944746281378621978594027842483066687766532),(1348,41210449367518525193892905716762476644),(1349,3383655),(1350,32644797613785567904186404),(1351,842268798367260816),(1352,574473094970082794893887996036),(1353,3416445),(1354,2596457946921811353640012016230425),(1355,71333560170801135491588236),(1356,3514709),(1357,37782916774040687840886804),(1358,9187455939787927240776),(1359,12544673261168609632338),(1360,819747494782476313),(1361,1042379669217645936607092088885),(1362,118210789040281),(1363,3088753),(1364,1148524020133920928),(1365,9187415407943923081369),(1366,255045572327589054522597621764),(1367,104465886945382),(1368,2793781),(1369,77075773269958246540673171),(1370,2596457951153826530584904748990514),(1371,17114341559),(1372,3547445),(1373,14631403572),(1374,7859177755599434850368),(1375,1148522371202113639),(1376,3449209),(1377,1148524020133732499),(1378,124830999246169991707115590),(1379,844313795997921729416268087325),(1380,12215189529),(1381,21270041536699583187071434083579592774),(1382,14056995511447354933336),(1383,2150158270771006118235229424582662),(1384,316946805938140662435689111593),(1385,871547570758171728897123156000),(1386,977391630326628438),(1387,2292162376909115265666066590277702),(1388,8412440461270913384512),(1389,3449189),(1390,977391630326628436),(1391,3088725),(1392,7859218283048077516936),(1393,102763159216205215224274964),(1394,309517654213071936775535353876),(1395,114852565098906732856836125),(1396,114852565098906732856778781),(1397,8707894637617837539461),(1398,12544330953511867547668),(1399,703187724824866011978448142348),(1400,16644489241),(1401,17114341563),(1402,70126110045674207448203396),(1403,3416421),(1404,3023205),(1405,13614183572338788302884),(1406,7121204404911619604625),(1407,37782916756040582982565917),(1408,2596457951153457424542452978843660),(1409,88521357598816),(1410,8560158545546373832840),(1411,100616656674966),(1412,100616119697552),(1413,7464243680950011142623852033867809),(1414,7627067462971090118860004261560356),(1415,855784545857069206),(1416,869295345141883030),(1417,2924885),(1418,869295344269279364),(1419,2109620692288900978903601092263956),(1420,8322482276),(1421,70125667436400930001584260),(1422,140203706032311),(1423,911162558709727166457323036713),(1424,13134626772667739963428),(1425,881482223827003506079927107620),(1426,4706083593994918255770734557307016),(1427,136904768561305),(1428,3449173),(1429,14020102025497213894715),(1430,100616455266451),(1431,13872528070709923864664),(1432,5152296605273077847883082464043044),(1433,140200551866512),(1434,70926620696628),(1435,140200551833744),(1436,106114751766686),(1437,140200014766230),(1438,1148518521636069520),(1439,1139516820879155360),(1440,12580949703387970306068),(1441,2596457951153642076654965596004393),(1442,6715394058485618589750),(1443,9298023787845046935576),(1444,136902687924377),(1445,12544182333623511719955),(1446,943342954659246046900113670180),(1447,1044931881915932808),(1448,869298094457856160),(1449,1139516820879122589),(1450,124826092412245835076223026),(1451,7121289989798958989471),(1452,106114550341789),(1453,1134990677303025705),(1454,140200283398294),(1455,21270183535850635891957489159732084809),(1456,869299194305044649),(1457,9371977406678926770308),(1458,7121285486199331594393),(1459,954846692007223385),(1460,13134590743870720876589),(1461,139646634795129),(1462,21270183513564995175554004592078651412),(1463,140200686002345),(1464,864796144097943616),(1465,2190757759251544668352068463411268),(1466,871548477452536439869004161056),(1467,846779546565206189),(1468,1148520721598849171),(1469,104466222637099),(1470,7121267468501817540761),(1471,102816619552937),(1472,886422498856803789577086885989),(1473,9335065917327674777753),(1474,7121222428107295973512),(1475,3121493),(1476,1076487866035806344),(1477,725165861937872960),(1478,102762421346443917250895892),(1479,103367511432038939215175702),(1480,107598235323386772274618404),(1481,14647093138680357363749),(1482,1148521271623344231),(1483,911162558709718157058575302673),(1484,7464550724837109141155108247576621),(1485,107599010140683813456879657),(1486,12618117933655130808342),(1487,846786653983331405525146026057),(1488,864793393506000949),(1489,106114751733918),(1490,105565599539261),(1491,32071134673644622206960305635852812341),(1492,272378244514514779922241994774),(1493,13909421561056970244156),(1494,16040927399),(1495,869299193029795985),(1496,309521886523486867637536563285),(1497,20106967040385967671505755085683925024),(1498,3383639),(1499,7708197101385844351988185782779940),(1500,103367511405016791560798230),(1501,869298094726316185),(1502,118209782268057),(1503,1117010361103949877),(1504,1032479775680835256241600561188),(1505,869299194304921649),(1506,234990100538392385368650638242613601571246093445054476),(1507,13134617770966043172905),(1508,102762421292397422382063641),(1509,118210252169369),(1510,1116981777828708417),(1511,12482781242),(1512,12544240881519320178708),(1513,136904768675993),(1514,102762421346442267177754644),(1515,102762421346442267177951261),(1516,107598567396306945705582628),(1517,972895730301067417),(1518,13134568225872584286281),(1519,1032480683002389265717458739241),(1520,139646634762305),(1521,14610298737421724516418),(1522,31133566489239492302782484),(1523,118209782268051),(1524,871543943390394556651951104032),(1525,13134568225872584024105),(1526,2596448046424217520074248543731748),(1527,108312969625746),(1528,7969961824273598406758),(1529,7121285480700766822554),(1530,14462598659850004201478),(1531,532505),(1532,871548477452536442067221741593),(1533,9371729704300569567350),(1534,113945612326644796839477270),(1535,66498041364285305107202188),(1536,106115422937254),(1537,869298094726291616),(1538,9372067513856114532461),(1539,2596457948433226900589728458186793),(1540,2596457951153642108186760862728240),(1541,15532644956004581916740),(1542,2596457951152867254853227287904276),(1543,8006756223334684565657),(1544,12281241623),(1545,9334921798840795529369),(1546,12618036868861838139465),(1547,102763306790159455309414420),(1548,102762421305909871135760404),(1549,21270183513566204138249100117458419741),(1550,9187383881097264046233),(1551,267426484283635823224025587732),(1552,309517654655852345188011106340),(1553,139648178266165),(1554,14020102025498287677499),(1555,113643749955258445145481289),(1556,2596457951153642076651117640908836),(1557,316950433490362758519331454996),(1558,17045987353),(1559,139649251450905),(1560,1032480683002407281767987249188),(1561,17046183977),(1562,1144052856702607413),(1563,14020102025497549430813),(1564,911162558709727164258098618413),(1565,472949921383505158709632508037),(1566,17047691348),(1567,1135007169977983041),(1568,139642339303453),(1569,7969961801734012739720),(1570,7221379652282700511306904238661652),(1571,864757653204058165),(1572,12885426201),(1573,9298113881829370470453),(1574,58337681405923517195878537),(1575,8560194570494699421849),(1576,9187383879995940347985),(1577,2596457948433116197610038185394196),(1578,8053981268),(1579,14351864145614343290884),(1580,17114292407),(1581,864762055344726080),(1582,7933005275836261277832),(1583,224496517633718386492145986908729745885438107503951876),(1584,62870636635070971071570060),(1585,41210530464962942217978345482055991416),(1586,103368729025234195102474310),(1587,911162558709718157058575507504),(1588,62871263824369477196325004),(1589,77075773301490041740353689),(1590,14765744155),(1591,76774906955189633609343124),(1592,74961333807872046344994936),(1593,12544222869320035377172),(1594,869298094726291609),(1595,104465886863513),(1596,57732960187655974944956552),(1597,92366493376565),(1598,1148518520494489624),(1599,100066833408053),(1600,13134590746069945851940),(1601,12953510000),(1602,136352395354232),(1603,118761685459091),(1604,65289041676625739242455173),(1605,136352394838070),(1606,100065759666229),(1607,250093812170447533423001124868),(1608,2596428236965737310255891595526217),(1609,117659958976631),(1610,7969898756287098986644),(1611,136349643374633),(1612,12952928310),(1613,7221379655909810011544118534676500),(1614,65305546110558776927524043133746167844),(1615,1860053724232704050),(1616,864796144097034298),(1617,12544213862120780636180),(1618,309521886523464344141237518396),(1619,106115422715932),(1620,12482723893),(1621,1022641234502095135462077472788),(1622,106115691372688),(1623,8322318388),(1624,7933059319032393703527),(1625,92369178271797),(1626,100063679275060),(1627,534852968530387177594783252633),(1628,102262970490925),(1629,108207679151342560238952546),(1630,92369178271768),(1631,140200686051478),(1632,8276064954694311554513083642109972),(1633,7261909810680061145035885890830374),(1634,7708197101385844333972135791304749),(1635,267426182052135883570458206230),(1636,13135108667724278554660),(1637,13577380161132188991567),(1638,92363339137049),(1639,12987084341976316444751),(1640,111227706128470859347492968),(1641,76770700660638330011238416),(1642,1135012671696379957),(1643,12544763301824874299460),(1644,17113292825),(1645,812122821726079750340384202820),(1646,534854781218009700555769921681),(1647,14020088508101597437981),(1648,7969952794534355280005),(1649,14056833363716612964420),(1650,4056791439896036513156491246805017),(1651,114852565058374337016070204),(1652,1121524407165583412),(1653,1049464070926041191),(1654,65289890285392777876488328),(1655,115154907193743536816980048),(1656,3791264174277464075806113353142517223489970182),(1657,2596457951153457591195981700079636),(1658,13171524772660922433586),(1659,8265010643660253265948),(1660,103367511427536988922372166),(1661,2596457951153642117196160751501372),(1662,108203214796076295335501894),(1663,2596457951153310035264936822022185),(1664,38690238323562511285583892),(1665,2596457951153642117196160751337520),(1666,262469585527588075253608267780),(1667,279805582444985181619504750612),(1668,74960153085638142573183096),(1669,11544125607),(1670,13134568224770857787428),(1671,2190750330402161762012256058769428),(1672,113643749955258444944171081),(1673,17114194087),(1674,2150175607069896720337866078683142),(1675,774702706844860456),(1676,102262970523709),(1677,2535603293493341052535310234648626),(1678,1135009372893569078),(1679,124825944748214654507376690),(1680,12618536781614682906703),(1681,2190757759251544686370865824809028),(1682,20771662145633013145300801646731165741),(1683,2810197),(1684,292182262422707962826025648148),(1685,6936876267617840779204269000892438),(1686,1427417852666956546035325347934166358295781396),(1687,869298093518225553),(1688,703179261901438377002587602964),(1689,534836342184368728903346888740),(1690,13134590746619634556964),(1691,9298154421375527026716),(1692,871548477452536442068228374545),(1693,136348099911745),(1694,972865490711019543),(1695,6862972516324257071267),(1696,140200283398310),(1697,534854781217969167059612000392),(1698,1582216129874555527191914881269764),(1699,7084410014100092207265),(1700,128106528039079),(1701,855786745148711066),(1702,59155027327946957275708018381730652258),(1703,13171551798107648524348),(1704,316950433453518819314602049624),(1705,6937391257021560604250989111468104),(1706,881447464110546499220133027885),(1707,2596457951153642076648368861839408),(1708,1044928033423794309),(1709,4543737651387730267733764409696352),(1710,108203214755541697383784486),(1711,972865490711019541),(1712,2596457951152682773895092763861012),(1713,65289410742128095838478472),(1714,65289890402512759688601736),(1715,1765463836863447070),(1717,56826413396900891879309452),(1718,14020102025497549692988),(1719,1044928033289469991),(1720,37782658519623655907237908),(1721,93089465064845414636953620),(1722,8322482228),(1723,119989614136321549866778630),(1724,102258943934517),(1725,972864940955304072),(1726,7969817686545936883848),(1727,100063880609846),(1728,13909331477518141374500),(1729,14020102025498287636531),(1730,7859218299540953260168),(1731,855784545655709849),(1732,8681188260796073312361909062017060),(1733,977381735594664085),(1734,792726454156722215),(1735,107598382906348209667743789),(1736,7221379650771543236786418746949652),(1737,14020102025498220863548),(1738,1032480683002407275170045272084),(1739,136904768757913),(1740,982944340645534065972954054660),(1741,1135012669683114037),(1742,138547122937921),(1743,1044928033423917201),(1744,107599010095646715792498733),(1745,93091900251240875354857492),(1746,900825489865244725),(1747,108203325431499792375685158),(1748,1026937276964839561),(1749,12886392873),(1750,824254399589310608),(1751,9187383865151862284436),(1752,105564391800885),(1753,4340913555048982131126227812106385),(1754,6752287546632903573640),(1755,279804977465557526442846486548),(1756,309515538777341526818572050452),(1757,55314776475501594624000133),(1758,14020102025498220863580),(1759,1927051767548320303795608844550148),(1760,8560194570494699405465),(1761,9187383869000824160409),(1762,16710795316),(1763,14020102025499026227260),(1764,136903761911961),(1765,108203214796077944535818278),(1766,117659958689817),(1767,136902083575872),(1768,107599010140684363212816420),(1769,125357748199465),(1770,107598567396306946577735716),(1771,7416415369282788204646),(1772,1139516821147615385),(1773,75263602228335191608819848),(1774,13134644792563942072356),(1775,17047691388),(1776,100059920629801),(1777,1044950023857815697),(1778,105563317805120),(1780,539070410129024256552091744578518364209212),(1781,869298094726135952),(1782,107901130937641026630336562),(1783,2089063),(1784,114852675792881974465896477),(1785,114852675792884723244965917),(1786,136352328122488),(1787,1135043460841013357),(1788,1026926274868060201),(1789,855787295843983507),(1790,105564391546920),(1791,12886278265),(1792,138550679928953),(1793,8121090089),(1794,1148554807063281717),(1795,954868679756390441),(1796,83570400337961),(1797,107598567364772951415431209),(1799,1148536115030319257),(1800,507612242114560930430376452229),(1801,119861130395734),(1802,465521675725584822268471689356),(1803,1144052855360430133),(1804,14362288247),(1805,136352328237176),(1806,16711024724),(1807,7969862730238389305480),(1808,972895730300821651),(1809,107599010140682713744089156),(1810,114852565098913881561800764),(1811,8560158545545971130521),(1812,13134969048988400787492),(1813,102763306898245296610058260),(1814,123158255820896),(1815,102764192359993925010366493),(1816,14020102025498287939675),(1817,963880279406862408),(1818,94905178115550792137392154),(1819,125909114749024),(1820,1121519463860207712),(1821,64987179264691596732604564),(1822,139652338999399),(1823,114852675792875926682304571),(1824,869298094726373546),(1825,14020102025498623172653),(1826,1139515171880018074),(1827,136904230830164),(1828,267426182052122370021991555097),(1829,125357748330601),(1830,1144051210186719272),(1831,107901352330105554702475324),(1832,279804977465557526443383431188),(1833,837755296960454709),(1834,14020102025498287628341),(1835,114852675792881973996199965),(1836,114912388055181),(1837,8117436689976502100125),(1844,136904835653801),(1848,7969898749689559416977),(1852,963886881912397913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e45f1829f0ef5 0x17543108cfd12ba 0x1dee26e8e468d1b 0x2c1c1888c89108d) (w 0x2f8e110810117ce 0x14045f186b914d9 0x271424d84528d73 0x211c072840b0b32)) (q (w 0x16c6c282f51b6a 0x126c0da8d7c8937 0x32c4536804500b6 0x23344d889790d72) (w 0x28fc199832d0636 0x140426e8a1d0ef6 0xccc4ac449b92b2 0x38e451f44dd919a))) (q (q (w 0x29fc71144dd89ba 0x21f435cc7ef0d5a 0x27b41fa862909be 0x199c57f81e11b86) (w 0x15f41be84dd0936 0x1dee4ac80d70b46 0x1af451c88cd947a 0x26c416c86bf143a)) (q (w 0x25e417a8959062a 0x28fc18d895893db 0x25624f6c97913da 0x2eea536c5a306fa) (w 0x389437489950702 0x1b7c4288a9314da 0xb646ad8a3d0e1a 0x168c4f6849b05ea)))) (q (q (q (w 0x256224dc4dd0fc2 0x2c423f0c9b1065a 0x1f76171821d0fba 0x25645d386c51439) (w 0xf242d18a3d0e1a 0x126c51c82050fba 0x27b43f082f505b2 0x1543b8449b89ba)) (q (w 0x1f8624d8e368b47 0xb643bdc77b1c8d 0x28e424d8a3f05ea 0x28723f0c7e1147a) (w 0x2cf416d86bf119a 0x27b417a82051472 0x7c26e87e1006e 0x233624d8a3f12b2))) (q (q (w 0x944324877b1471 0x28f459e82db00aa 0x1f8401b89ed119a 0x28fc4ac801f09ba) (w 0x2cf224dc2f50936 0xb4c043477b85b6 0x2cf44bc47e185b6 0xb644d88037062a)) (q (w 0xbd44ac801f05b6 0x31ac1d88036919b 0x265607e81fd161e 0x2acc01b8cf716ad) (w 0x20644ca88471062 0x9b404181af01fa 0x23cc17a8959003e 0xda4cac8cd0936))))) (q (q (q (q (w 0x2acc0438309075e 0x27b607c80dd0fb2 0x32b442382190f4d 0x6f45b283d71876) (w 0x27b4466826d19ee 0xbd44ac801f132a 0x1efa3d3c49b11e6 0x36d44238819060e)) (q (w 0x27b41e18b3700aa 0x7c3d38037132a 0x126c47982f512b2 0x21bc23e84b6806f) (w 0x91c10e8407010e 0x13c03580351b86 0x1e6442388310406 0x26c41968a3f006e))) (q (q (w 0x7c4ca89ed0f4e 0x126c47982f512b2 0x33dc1f04037919a 0x25e418a89b11716) (w 0x9b44ac88cd006e 0x137424d88f305ea 0xbd665683d8806f 0x25e41948e2d1361)) (q (w 0xdc48b8959062e 0x126e6108734806f 0x2d6459c83a907b1 0x12de1c08c030362) (w 0x35aa13cc27910c9 0xe040d88b591672 0x1cd61c08c7489bb 0x37a224fc333093d)))) (q (q (q (w 0x16fc51147a79b26 0x1c642908b2e8b7f 0x211e38c8a0c9063 0x27fa432cdef142d) (w 0x15c40688d290352 0x125c24a801f0a32 0x125e35e8a068353 0xdc3fb85711331)) (q (w 0x14042a483f51a42 0x2d243718bd313ca 0x1afc4fd860b003e 0x283224bc49710ca) (w 0x6a60d489e5001e 0x27fc6908d2717a1 0xdc2a2852f13ca 0x1afc4fd80d10352))) (q (q (w 0x1af450386e30a02 0x182c00f8497118a 0x1aec50941a990ca 0x243a0d4c1a9092f) (w 0xc2a28cc1a90652 0x23ce58e88cd8c0a 0x2c9a48bc3b31b2e 0x3c4f2895988da)) (q (w 0xc5c4b88917006e 0x281c50b86bf13f6 0x219428c89a90d7a 0x125c50681a9121e) (w 0x125c19788c4892f 0xda0d4c1a9121e 0x1c3c66744978a8a 0xcc450745198ae2)))))) (q (q (q (q (q (w 0x17dc50645458352 0x7c28c880f1582 0x14660d48a0f0a42 0x146448bc6c11425) (w 0x216442386de8a33 0x18b41fa84350faa 0x124c00f8519140e 0x6a45078521092a)) (q (w 0x211e3618a128a33 0x215c3f286990cce 0x18b450687190dbe 0x148424c8493003e) (w 0x14644fd81a9141e 0x25e63628a068933 0x126628c89fb0932 0x14660d4832d141d))) (q (q (w 0x284c1c7858d0e01 0x25e433586671262 0x3954579898c8b1b 0x332c50b88371526) (w 0x16343618a130e1a 0x28343198499006e 0x14644d481a9141e 0x25c425789fe8b1b)) (q (w 0xccc18d8511118a 0x332c41c8ac10dbe 0x15144878865003e 0x6a45078a0d0c66) (w 0x25e619988c4895f 0x196c257870d108d 0x6a45078a0d0b1a 0x6a41998a0e8b1b)))) (q (q (q (w 0x2e9c3378930908f 0x6a4507870d095e 0x27ec5068545121e 0x211c46281cb0b1a) (w 0x14644d48499006e 0x19ac3608a06895f 0x25c618d8970931b 0x29ba48bc4af122d)) (q (w 0x245c5038d5507ea 0x284c5c18931131a 0x146c42388c5095e 0x14644d4858d13f6) (w 0x126401b8a0d0c66 0x12542498545121e 0x26a2249c1a9141e 0x109c0884495865a))) (q (q (w 0x6a424a8a0e8933 0x12541cf8978892b 0x27942f981a9141e 0x283c4b888650926) (w 0xcc4487439f8352 0x6a60d48a0f073e 0xda1cfc48b0909 0x71401b44858a72)) (q (w 0x124e29d8036838b 0xda24ac52f006d 0x14f401b44af8a92 0x14be2ca80368a33) (w 0xda0dfc1bf006d 0x164401b45398b1e 0x14f62c980368a77 0xda25ac4b5006d))))) (q (q (q (q (w 0x171c01b44b38966 0x15262e480368a8b 0xda2a3c547006d 0x14c401b452d8a5a) (w 0x14a629480368a63 0xda0e5c1cb006d 0x161401b45838b06 0x6e60dc80368b0b)) (q (w 0xda0d9c1b3006d 0x72401b41cd839a 0x16362e980368393 0xda2c7c5cb006d) (w 0x173c01b45918b9a 0xde2e880368b27 0x167225dc5b10975 0x16c42a645958b62))) (q (q (w 0x16662a085988a9b 0x31a22cec07d17f5 0x14d45f845b1838e 0x172608680ba8b8f) (w 0x35522e5c71f1381 0x1b3c5cf45cd8cd6 0x17461e48ba68b9f 0x36222e9c6e90de9)) (q (w 0x1b4c05746f58cce 0x6a60d48950815f 0x1a3a369c71b165d 0x29c2c74847856e) (w 0x73401b458f8b22 0x1fac36f4865896a 0x1fae28b870f0ae2 0x1a82462c68f0e11)))) (q (q (q (w 0x3662350c685057a 0x15641a480d5018e 0x20242d7855718e6 0x16dc35087310e5a) (w 0x3560d481a5033e 0xd2a1a4c36b1489 0x12d422945b780ce 0x202619689548d43)) (q (w 0x32b2487c08312d9 0x8844554917839a 0x254628389569263 0x1cb24b6c1a91559) (w 0x6a45fa472d8352 0x1d460d4875092e3 0x1f0a398c1a90e61 0x6a439547c38352))) (q (q (w 0x1c8e0d487228e57 0x32724bcc1a918bd 0x6a4200498d8352 0x26560d48ace8803) (w 0x16aa4ccc1a91981 0x6a468245ab8352 0x26c60d48d449353 0x1e2a45fc1a9117d)) (q (w 0x6a43ef478b8352 0x19f60d4867c8fbf 0x323a3bfc1a90efd 0x6a453d49c18352) (w 0x12260d4848893cb 0x19922bfc1a90afd 0x6a467846658352 0x1a360d4868c93db))))))) (q (q (q (q (q (q (w 0x13620d4c1a90f4d 0x1cb23d3c4bd0a0a 0x1c7c63349fb9506 0x6c239806093ff) (w 0x18638289848037 0x56a239cc65061d 0xc2a060c1330182 0x37c3f64a07844e)) (q (w 0x15c6568bca941b 0x283e08081cb0256 0x300c1ec81cd0695 0x1aec6254a138702) (w 0x16340b9812c942f 0xaac17080a90142 0xf6c1ef87050732 0x11b422d42e18396))) (q (q (w 0x12bc3714a1d8a96 0x263e1c6898e9473 0x1c1a51ec6cb1a21 0x7340434a3f9666) (w 0x1a3c3814a6d8372 0x29ee59b870694df 0x2a0e099813513c9 0x2ab665681cd0009)) (q (w 0x2574020820d1b3d 0x7dc2378431085e 0x214c2f486a303c2 0x215c5458af70fca) (w 0x1b5c335884f10a2 0x175436480890c4e 0x302425080368863 0x2b3e5d183de88df)))) (q (q (q (w 0xf641ed807f1745 0x233667588cc80ff 0x1b8a587c1811745 0xda593c64d092e) (w 0x29da5abc59108fe 0x22640434a7786d2 0x2d6607e81249133 0x23b639c80f911d9)) (q (w 0x2e0e3d68cbb1801 0x1fb25c5c49509ed 0x21a5cfc0e101ba 0x3e406e87d90206) (w 0x29f457b87668207 0x2e9e5b58a608ecf 0x3174080859d1611 0x2fc62b98df097c7))) (q (q (w 0x1a4e25086931a99 0x29f431386671b21 0x3c7264bf595ee 0x14843168a4497f7) (w 0xcbc46c4a458e1e 0x1ac39487ec9807 0x1fb2610c13b0526 0x52e09d81410296)) (q (w 0xe0413c828f07b9 0x5140a5828284f3 0xa3e19e88d88297 0x5dc01787ed01ba) (w 0x9e41a583a700ce 0x52c5f9813b0702 0x25945cf8c0284f3 0xb6413e892302ee))))) (q (q (q (q (w 0x1d541a58c2106a2 0x2fcc09d838104f2 0x2e7c14742798296 0x122c14188c10276) (w 0x16dc0bb427d84f2 0x122c141827d04c2 0xe040a58bf304f2 0x80c61789648297)) (q (w 0x23640a084dd0fda 0x31bc0de8bf302c6 0x21a0b1c14b0276 0xa4c13184810156) (w 0x1fb40178e110046 0x1bc0be8141027e 0x19c6f540238276 0x8c141814517fe))) (q (q (w 0x52c72d816302c2 0xfec4f240238702 0x27404b845480df 0x19ac6c086aa812f) (w 0x1b2431185d503da 0x268401188fc8297 0x1bbc1b2837d1c2e 0x5861108c008047)) (q (w 0x2b5a0b1c71318cd 0x1dda0bec4bd083e 0x145446e427983ea 0xa3e391873c84fb) (w 0x7841718d5f05f9 0xcf61278251043e 0x250c6d780bf1315 0x2ae419e82d91746)))) (q (q (q (w 0x27e4673805b10da 0x1ad452d800f0cce 0x28e42b889650046 0x1aec53086bf1452) (w 0xd2e4de85d50c16 0x152c4fc800f14b5 0x1aec5308a390696 0x175435f860b1452)) (q (w 0xb744ed899c8697 0xf841ed89e7075a 0x148436f43dd86ae 0x6e45d183d889bb) (w 0x4b22dbc005155a 0x11aa355c05b0a82 0xb5c17147238436 0x1d562a38c948e7b))) (q (q (w 0x1daa24cc21b0931 0x2ccc1df83c10376 0x1ca61c380dd0e52 0xda3b5c4b50b19) (w 0x23b23bbc1c9096a 0x19dc20488c1808a 0x2c0c043440980b6 0x14a427b46778392)) (q (w 0x27cc2718a308a53 0x41a46ec5210a1a 0x2abc2148055056e 0x24ec47689310e72) (w 0x24c63ee85a2820f 0x1c6452f49db848e 0xbf44124aad94b6 0x2b5e0f080bf005e)))))) (q (q (q (q (q (w 0x227a5f9c5191449 0x2e9c52f442d885a 0x3006110889e97ff 0x23e4610c0d71b6d) (w 0x29245198a25127e 0x10b2617c96113ea 0x2abc1d9864300fa 0x212216c221177a)) (q (w 0x25844ce8a5d1bee 0x24c411d8b7c9877 0x3b61b080ec8477 0x25944d08a4d1286) (w 0x15f4431493194b6 0x319e5348a2498bf 0x1bf2634c69511f9 0x23bc51386670af2))) (q (q (w 0x1b7a637ca23143e 0x18943648079109e 0x2e8a639c511083e 0x54c52f4c759afa) (w 0x31d663a83de991f 0x25923eec73d0fb9 0x29f45cf8a2918d2 0x2ab436786df10a2)) (q (w 0xf543cf4c698c3e 0x32563ee800505be 0x143463480e51419 0x32b41838c8f15fa) (w 0x32544ed83df0432 0x28363ee8153085a 0x23f2634c39109e9 0x5f4530857316a6)))) (q (q (q (w 0x27e452684a9001e 0x1af45a48e791452 0x54c2168a0d0d7e 0x54c52d4a0d89d2) (w 0x2ebc0434a0d941a 0x361a64ac0fd060e 0x144ed8ba307aa 0x87464a49db8fba)) (q (w 0x151c0954c9593b6 0x2f945234c9d80b6 0x334a65dc9f31446 0x32ac23a818b0d0a) (w 0x29f42e78cfd0c02 0x213c4288bb51516 0x12f436786df18e6 0x4d42484cab883e))) (q (q (w 0x1ab434283450e62 0x173c6d386010316 0x1c845da8a8b00f2 0xb42248c41f0d9e) (w 0x1f0c4cc85db0eae 0x10e4024873f0e86 0x158c2b685930942 0x1e9c26d84750042)) (q (w 0x1e543e687e905fa 0x2e9c59f89430922 0x107c17388fd1956 0x27e44b28b9f1342) (w 0x43411688ad13c2 0x2fc10c820d06ae 0x2241d3839d0d9e 0xf541288615195a))))) (q (q (q (q (w 0x4940958501061a 0x14216815313b6 0x32545068c9d0476 0x12bc52f84bd0fba) (w 0x54c64a812b141a 0x1464514823b0fba 0x54c64a812b141a 0x54c52d823b0fba)) (q (w 0x171406a89428043 0x20443f28b3f0b7a 0x215c530872114fa 0xb9c427885110b2) (w 0x1c6441887eb0ae6 0x27e451489a10952 0x32c43a485310c3e 0x296c5cf88fd09c6))) (q (q (w 0x28dc45689e112ca 0x864002835702a6 0x2fc095850113b6 0x1f7464a823b024a) (w 0x35621686c90042 0x1cfe06f80e5100d 0x1d0e56a8a9d13e9 0x4ac06a81530495)) (q (w 0x28dc64a87dd0476 0x2932010c1530042 0x28dc5f280d58d7a 0x83451480bf085a) (w 0xb8c0928cbf061e 0x32b418841539622 0x8ee010823700aa 0x54e11d854302a5)))) (q (q (q (w 0x4ac0a98cbf14bd 0x54e58882e30476 0x20f4125c1ff0081 0x3a635f80e88623) (w 0x84017815301f2 0x28dc5988a288fbb 0x1af455487dd01c6 0x3f45d181e1085a)) (q (w 0x1f76010812d02a6 0x1f7441e8311169d 0x2e8c07c842f085a 0x4b4017815301fa) (w 0x32b463a43118042 0x1fae656879e8fbb 0x71c3f549db80aa 0x28da188c9db0622))) (q (q (w 0x54c07e8ba31552 0x2e423f5c311181e 0x44c506c5d50c36 0x2934514841f1772) (w 0x3ac01081e10fd6 0x2aa471e85430a02 0xc44607842d1746 0x2d8a089c15301fa)) (q (w 0x845548113040e 0x303c07e8ba301f2 0x2a32089c1530622 0x10433584b1041a) (w 0x10b4101893f14ae 0x3f45d1842f03c2 0x8412f8a491466 0x12c6089815301f2)))))))) (q (q (q (q (q (q (q (w 0x12c441e8041169d 0xc44090811304be 0x54c07c80fd1746 0x44e2178021085a) (w 0x49429b802f18e1 0x8ec58382e30256 0xfc08981011622 0x44e010842d085e)) (q (w 0x4920a9c2e71ae5 0x165a188cb1105c6 0x1afc35e854b008a 0x10b402d84e30c9a) (w 0x2e0c1cc44b18042 0x2a2c1d98a0307b2 0x185c5b4881513f2 0x253c497842d0baa))) (q (q (w 0x1aec64784b10226 0xc4407e8ba313e6 0x38cc010802f0406 0x10b464784b10226) (w 0x1fae3f486948a87 0x12c40898ac313f1 0xecc7264a03991e 0x280c34887991c4e)) (q (w 0x12c4089822d0a86 0x1af44f74543991e 0x323c25881130a86 0x12c65888e1e8227) (w 0x323c08981010a6e 0x143436f411393b6 0x10b436b80408a87 0x37c18849db8226)))) (q (q (q (w 0x7fc4ed4a0381f2 0x146409649db8042 0x19d45b94a9d8396 0x81c020467587e6) (w 0x44c36b80211553 0x276c58a4ac3885a 0x28a24edca031586 0x204a561c0f9197e)) (q (w 0x44c36b842d0496 0x276c5618aa90042 0x8408986d7085a 0x114c23f84ba8497) (w 0x15042cc8a9d138a 0x1d6c38c82fa93b7 0x72c3aa4aa98dae 0x2da457b88511552))) (q (q (w 0x288c50f89551266 0xbc10189db1436 0x28a24edc0450066 0x13842c64aa9956e) (w 0x3b617380ec89c3 0x38c03985b10fb9 0xae2588c5410d56 0x71c1718cad00c6)) (q (w 0x1e62588c42d1622 0x76c0fe8b110766 0x9045f784450806 0x9066c280210472) (w 0x114c0e584b50fb9 0x10b427180450a82 0x12ec3cc84648807 0x150c51b47dd995a))))) (q (q (q (q (w 0x2ab43648af710a2 0x214c52645438dae 0x1e5e3cb81529623 0x257c4cd88f70dbe) (w 0x1b2401081e111ba 0x2934528842d0226 0x2ebc1d385431622 0x840f0842d03fa)) (q (w 0x2fc08986d7155a 0x1f743f689c501c6 0x9042298403156e 0x276c55485411b0a) (w 0x92c271864b008a 0x10b408980210c2a 0x93c1838bae8483 0x2c52125cba3010e))) (q (q (w 0xec46c344039406 0x7645be8b4e8763 0x3f412541d98042 0x100c125c02f0622) (w 0x100e0ec8b050042 0x904582824b0041 0x138e11a83de8497 0x100c1258ac31025)) (q (w 0x138a0ecc24103b2 0x906010821d05c6 0x1bbc2e88b9f0731 0x87417182190226) (w 0x2cba125c3a70766 0x296c47e89a10f2e 0x2fc089842d03c2 0x31a41d383b30a02)))) (q (q (q (w 0xb8c09582410496 0x840ec8219043a 0x2cfc5d3424b8622 0x100e10e82e30226) (w 0x2bd45cf86c10731 0x8d411c82190806 0x9041d383b3005e 0x2592188c0210622)) (q (w 0x9041d983110496 0x90610e82e3000a 0xf7a125c02b10dd 0x8d41718241060e) (w 0x10211ac021043a 0x1dc4103824b089a 0x10b436b8021162a 0xec45d1824f0226))) (q (q (w 0x3b2120cc0f046a 0x23c4516893501ae 0x2592125c9571326 0x29342a18311934a) (w 0x151c201c7990766 0x44c21686d70082 0xec45d1824f0c2a 0x840ff81fd046a)) (q (w 0x138c596824089c7 0x2ae456b4241846a 0x2ee417383610ffa 0x1a445b2841f1312) (w 0x192c412823d0f5e 0x132421686c9040a 0x8d41d88ba3049e 0x8401780f901d6)))))) (q (q (q (q (q (w 0x138e08981d90a0e 0x1a4422984b50ee1 0x201c27187fb1a66 0x2e8c0ec81e117de) (w 0x10b402282350762 0x4b401784b101f2 0x138e01082410396 0x1465681730ed5)) (q (w 0x8f40e5812d18ea 0x12c407c81d90992 0x8412081cb025a 0x10b427181ff0082) (w 0x93c08986d70042 0x138e11a83b11746 0x10b2188c3111499 0x44c27186150806))) (q (q (w 0x93c01081ff03fa 0x100e11a83b11746 0x216440881cf0b89 0x1b2436b8aad0dbe) (w 0x114c2508ab70a2e 0x93c30a86d70082 0x11411a83b11746 0x44c0ec84e3085a)) (q (w 0x12c407c840317de 0x4b40de819b0042 0x81c58a41cf8482 0x12c407c8021039e) (w 0x2c520e7c4030482 0x3e420181cf005e 0x2ef401082410962 0x4742d141cf846a)))) (q (q (q (w 0x840e7823f0476 0x47610e80868043 0x73e30f862513e5 0x253a0ecc04f0465) (w 0x299c0434233865a 0x8411989a6846b 0x8ee16988428467 0x40a120c2a503bd)) (q (w 0x1092081cbbd043a 0xb4e4ab82a58042 0xb4e16986bd1465 0xec642080a91401) (w 0x2aca201cc790e0d 0xcb44ab44258822 0x12c60228220885b 0x1cc43bf85a70b85))) (q (q (w 0x10843e287cb131a 0x20442fd85ff0d0a 0x21640f08a8b15ee 0x944106884f10a2) (w 0x378c38d86d31436 0x15042a384a10152 0x115451982890a02 0x175430b8c1d08ae)) (q (w 0x10bc4e38895008a 0x255a271c08900b6 0x378c5558543977e 0x844d784e30442) (w 0x2cf451882d3145a 0x3c51c44e3946e 0x1aec35f8a351436 0x26bc4ab8a31177e))))) (q (q (q (q (w 0x27ac1698a2d0042 0x722271c4e30b47 0x1b8451a812b001e 0x109451b45c38d76) (w 0x28cc35f8a1a884b 0x28b440380f90b86 0x1545198a3113d6 0x1c543338c908ee3)) (q (w 0x1c1451a84a10d02 0x72418386bb10de 0x286c478827d0b86 0xd439f841112ae) (w 0x1dc43df820300ca 0x844d78db505b6 0x27ac3058a2d146e 0x28cc518849d183a))) (q (q (w 0x92a2e1c05500f6 0x1afc1cd8a1b172a 0x1cfe0a88a310d76 0x262a3b8cd8f12ad) (w 0x28d405f87151b06 0x12bc35d812d12ae 0x2ae443388390b96 0x6ec3b8881f15b6)) (q (w 0x24d4335873f11e2 0x844d780550b86 0x182c1698a2d146e 0x28c424e8c1d13d6) (w 0x2da2271c4e31466 0x2cf22e1c5cb15f2 0x255c1528a3709c6 0x1efc6da8806854b)))) (q (q (q (w 0x2cb45158b3d109a 0x1aec5df44e3946e 0x844d7877192ae 0x1ba472785e88eff) (w 0x185c2ea87150cce 0x1dfe3bf8a348f2f 0x844d789930f2e 0xa941f782d3145a)) (q (w 0x18446e547af8442 0x17a440a86119516 0x255c51a801f0cce 0xfbc3d78b950712) (w 0x185c2ea820d054a 0x24d451b8a310442 0x361a1c4c2d3145a 0x91c3df87e1166e))) (q (q (w 0x28ac5f783eb0712 0xe2649a82a5146e 0x9ae243806904d5 0x1c20c8d850835) (w 0x2a5c3b883968833 0xb6c20c848700d2 0x109459e8a0500aa 0x26bc49a838916f2)) (q (w 0xa941698a370042 0x2f606f80bc80d3 0x2f450d824b1461 0x15420c8467029a) (w 0x2de42128b3d1676 0xa941698a3701f2 0x2f6110806904da 0x19946e387c71985))))))) (q (q (q (q (q (q (w 0x2a2c433877f0e2a 0x19ac2f4881515b6 0x102c50d8a310c2e 0x844d789c7085e) (w 0x1754106806907de 0xfac1698a2d0442 0x4b20a6c2a5017a 0x23c42e18407095e)) (q (w 0x26bc020873f12ae 0x92e4f5826d145a 0x840a685a31462 0x88410e806905a6) (w 0xfac0188a371456 0xc2a05ec2a5017a 0x91c224812d08c2 0xc45158bef049a))) (q (q (w 0x28dc05e8b2d07d6 0x2814125414d854a 0x1a41698021029a 0x28c41f58031049a) (w 0x2cb451582a517de 0x150a034ca37017a 0x2fbc12680690c16 0x26bc05e8b2d1456)) (q (w 0x1a61528a370042 0x28cc05ecb490ffd 0x53601089af085a 0x28c43cb86bb1469) (w 0x264c2a183ef145a 0xa9403482191a82 0x53401089af146e 0xd6c49a406985a6)))) (q (q (q (w 0x8646a084e31326 0x1a451b8021135e 0x92e1ac8956829b 0x984114848b1c25) (w 0x80c42582930822 0xd5c49a894d00ca 0x2de44038b3d077a 0x264c5ae80fd029a)) (q (w 0x844d780690496 0xdb44ab414d946e 0x844d78069029a 0x237c31e87d880d3) (w 0x23f408089f0829b 0x53400f859d024a 0x21c02a8b5d160e 0x4045e583bb16fe))) (q (q (w 0x8a60808b5d1882 0x394c08188451311 0x2c1c11489470c0e 0x211441242298202) (w 0xd6446886070206 0x4045838229067e 0x40c422882a8453 0xcfc1b08ba11256)) (q (w 0x8a40808b070042 0x261c5ae89bc8207 0x40401089490206 0x9ac20a41038452) (w 0x7840fa80351256 0x26cc2ea83f5162e 0x261c17389ad134e 0x2b8c56f88308453))))) (q (q (q (q (w 0x81c01a83ef136e 0x2640e78b5d0452 0x2c2411084610b3a 0x7c0818bbd1796) (w 0x14dc4dc8531024a 0x252406b8535134e 0x13c094852b135a 0x13fa04cc0210202)) (q (w 0x2644724103807e 0x26601081011032 0x1f40418b710611 0x26601081010132) (w 0x88429a803f0209 0x2644158be709fa 0x2660808b070042 0x2f9c11081010205))) (q (q (w 0x14d427c410580d2 0x4160348101020a 0x114c36f841d1411 0x72405385170e32) (w 0x21c30a89b9136e 0x83410e82511b86 0x8464484610322 0x4042ea8bcb009e)) (q (w 0x3944d6802f003e 0x1f6c29a80211292 0x13c62e80990062 0x120425d8b028453) (w 0x1184052845b0612 0x26cc420864b15d6 0x8462e85350452 0xc4017804f0202)))) (q (q (q (w 0xfc5ed40998132 0x40a125c2210453 0x2c1c082882b0132 0x1ce401080690202) (w 0x1a204cc0690202 0x72409541039796 0x3274114410580aa 0x2ef411081051612)) (q (w 0x8a603481010a62 0x4ac02d824b1779 0x256a125c0690202 0x10fc1284261865a) (w 0x48c0818461005e 0x884125810109fa 0xfb2081c069177a 0x1a40808b07190e))) (q (q (w 0x40e0348bdb0206 0x1a2091c32d11bd 0xfc39c424b954a 0x40408185350496) (w 0x1ac41a3406980d2 0x874537424b8682 0x9ae18789650442 0xa9635a86ad0689)) (q (w 0xb4e20982070069 0xd0620f8bfd184d 0xd021a3c00f1399 0x10a44a7893b0c4a) (w 0x9321a0c6cb09d2 0x209410383b1023a 0x192c4768821008a 0x1a4274834100b6)))))) (q (q (q (q (q (w 0x47607e80f901d6 0xe264b28b3713ad 0x2ed43f28b0b171d 0xb1442788571766) (w 0x140c17d86270cd6 0x181c4af871d0d96 0x35041ce8925072f 0x3ac07e87991b6a)) (q (w 0x1c7408e896512b6 0x2554034850312c2 0xeee1c4805504d6 0x3ac1ce83bd072d) (w 0x140c38e811d12b6 0x24944b2826b00d2 0xe5c1dd8656872f 0x25841c489d7060e))) (q (q (w 0xe5e4aa826b01f2 0x256c1a38b49129d 0xeee1cb895512be 0x1541dd86491041) (w 0x9ac07c8825167a 0xe5a1ddc39712ca 0x27c09644118d7a 0x253c2a5864d1ab2)) (q (w 0xc1c59b895f068e 0x13c208895b13ae 0x25541cb89650776 0xe5e35f834784d6) (w 0x1543df8db51049 0x2cf41ddc0fd01f2 0x172c02089250442 0x215c3f2895b04d6)))) (q (q (q (w 0x1b2c38e86150dbe 0x1a41cb89610a1a 0x2cdc3854411929e 0x1046208895e8827) (w 0x2c8441281e118d5 0x29c22983ef0816 0x10662a0805b014a 0xe7449286071765)) (q (w 0x1e646da81a71a82 0x38c41288df0432 0x2cf420c86ab19c2 0x16c2a085f312be) (w 0x1b7c4288af70822 0x3e42748615093a 0x1b2c1a3826b01fa 0x2584034850d0e3a))) (q (q (w 0x378a208c95b072e 0x8bc22c88250432 0x257a20cc0550a82 0x8341dd89250b96) (w 0x1f9420c894f118e 0x1b7c42788571516 0x3e427480450c32 0x1c74365834704d6)) (q (w 0xe5c4b080690a1a 0x1a04202441b92b6 0x189c42b87e51872 0xeec4af892505f6) (w 0x1c74135841b0442 0xe5c4b080690a1a 0x104a20dc41112b6 0x1e64412804f1712))))) (q (q (q (q (w 0x104420d8087166e 0x259413580fd01f2 0x1e941f288248823 0x21c155841287cb) (w 0x81c16982470136 0x9a220dc04f01ca 0x2cf46a081df0776 0x20940efc1ff140a)) (q (w 0x31cc10689650836 0x1024214894f1276 0xe5c4b0871d0822 0x3ac07c80fd068e) (w 0x9a603484e904d6 0x2cb441281df160d 0x357424841df92ca 0x1b2c369884f1516))) (q (q (w 0x255425e895f083e 0x14643b4894f039e 0x5341ce8c9d0a02 0x251c04481c9020a) (w 0x3e45bc8b3d061a 0x83410c8221104a 0x259435e896103be 0x536134887f00d2)) (q (w 0x1ec347841312c9 0x81c126821d11da 0x32ba0e7c14d009e 0x25545ae89471482) (w 0x14644a7896512c2 0x249408283b1095e 0x8740e787e1010e 0x177c13483e5049a)))) (q (q (q (w 0x13a40228207000e 0x53402788ed0d9e 0x359a0e7c95f00d2 0x77e23a8ca30f86) (w 0x4940e48b370611 0x33f40c581df017e 0x2ed45458a7d182a 0x309c4b2884f10a2)) (q (w 0x252c4aa84bd0682 0x107c30a86cf04d2 0x14440a6804f11da 0x1c6c325894f00d2) (w 0x257c0e7864912c2 0x14640728128849b 0x305467e81de84d7 0x2ed45458a7d017e))) (q (q (w 0x2c0c4278851024a 0x93425e8c270302 0x144438d826b12aa 0x19244a78961083e) (w 0x252c0e786150c96 0x13c47686cf04d2 0x5364af8069029a 0x258438d85070239)) (q (w 0x5344af80690d7a 0x4743628954823b 0x53659e8964823b 0x9a428c812d0392) (w 0x73e50289648303 0x21c07e8b03024d 0x14640c08055039e 0x1540a6418184d2))))))))) (q (q (q (q (q (q (q (q (w 0x414584812a839f 0x77e0e782690a32 0x295422d81e11c51 0x34444a784b50be6) (w 0x20dc41c8af71582 0x189c335871b1872 0x25844af86810d96 0x1a4274864f113e)) (q (w 0x9a428c811d12b6 0x36d4492821901c6 0x37c41281df01fa 0x5340e7818101ca) (w 0x1c6c21886d2849b 0xaec4a7895f0a22 0x256c134824f0832 0x36d449282190992))) (q (q (w 0x37c41281df01fa 0x5340e7818101ca 0x1a4274824d008a 0x2be461c426b823a) (w 0x25821a0c66b1a6a 0x12d402043478d7e 0x1042708452872f 0x1b5c1cb80450a32)) (q (w 0x534126834704d6 0x6040e781df022e 0x474134806909d2 0x151c25a8d64829b) (w 0x1541f783f5129e 0x17543408c008303 0x2bdc3f285e91872 0x1c6c17d885110ae)))) (q (q (q (w 0x73e33584e90a0e 0x253c05f871518a5 0x2c9c09689630c26 0x73a0efc4af0d76) (w 0x1540ef89610c4e 0x25541c481810392 0x9a408e895b029a 0x257c492806909d2)) (q (w 0x1941cb80aa8303 0x209411081cf8882 0x1f840e480f90776 0x77e02a807b1b6a) (w 0x29f44288b351a21 0x77c09280bf1832 0x151c4b0894f0d96 0x12f44ad8501095e))) (q (q (w 0x4740a6806912aa 0x60413481c900aa 0x2f944a7424d8712 0x2fc1068221164e) (w 0x41409683bb03be 0x1540e48181049a 0x256c0a689550712 0x4760348269023a)) (q (w 0x27e43df83071189 0x1ec6da807d0d22 0x193422c414d81f2 0x7846c64181896a) (w 0x2b2a0efcd3317ca 0x1c140b387150d02 0x1aec51184a1144e 0x19451483070156))))) (q (q (q (q (w 0xfc407480e50f7e 0x7c2ea861b03be 0x1ec6da82db023a 0x53420f80bf01f2) (w 0x4b427480450302 0x2ea2074c069020a 0x83418387050d02 0x1b8c3df8a1f0c2a)) (q (w 0x3a452687fb0d7e 0x1ec6da8181029a 0x11408280f901d6 0x73a074c06909d2) (w 0x3a45e6814d85b6 0x41407c807b1b6a 0x182c19689d081d3 0x1efc127846508d6))) (q (q (w 0xb6c08e80e90442 0x41407c807b1b6a 0x1242b6828e81d3 0x1fa421c87a708ea) (w 0x2ac03c84a10f9a 0x23e420f85050d06 0x12f45d4801900ca 0x20f405689f514ae)) (q (w 0xcb44ec8a69144a 0x83430a864b0c92 0x814476824704a2 0x3ac07c80bf01d2) (w 0x4341168105025a 0x22408e801f00d2 0x12603d8db505b6 0x13405583ef04e1)))) (q (q (q (w 0x3e408d883d00ca 0x140403d8db505b6 0x25b454180b481d3 0x1e9c23a83f70ada) (w 0x2fc4ce88f909b6 0x3a40928b5d03a6 0x1f4c2ff86b50bba 0x1fe434187cd0fd2)) (q (w 0x2ee45d480790ffa 0x2764280807b1b6a 0x1a420f84bd114a 0x91c1068a570c42) (w 0x2c6205ac2db040a 0x7ea0c0c5df0afa 0x1d743bc80f50002 0x177434287510e5a))) (q (q (w 0x2ae42ff860102a6 0x62c3f487f31516 0x23e40c08d290f4e 0x2d740e980bf133a) (w 0x83405a80eb024a 0x81452b82470c42 0x43417f822d0bbe 0xb6c044826d003e)) (q (w 0x2294280807b1b6a 0x107c52f8519144a 0x151c25789f500d2 0x83405f8be48003) (w 0x20f407c8b2d024a 0x1a4000814d1492 0x1464512807b1b6a 0x6257854713ea)))))) (q (q (q (q (q (w 0x41108b2d0c75 0x474024832d095e 0x126196811c8003 0x8ec1018b3d0fd9) (w 0x3e407e80871b6a 0x3d653d8a5e816b 0x12405a812b095e 0x2cb43f640018002)) (q (w 0x36d405a8309166e 0x21c11d8203043a 0x600081c91606 0x2d62d480ef1739) (w 0x1a84095841d18c9 0x60604387830392 0x1c0a0c5c41d08e5 0x28c2c641cf8c06))) (q (q (w 0x18ec59e41fb825a 0x1a52126c0110432 0x474633875b158e 0x1c7c0d3804d19c2) (w 0x295c2508445089a 0x11041d88c61029a 0x44c4dc82db00ca 0x80c6eb8045009e)) (q (w 0x297c59e806909d2 0x3a403c87cc829b 0x3384534812501d6 0xa242208615009e) (w 0x3a6034841f09d2 0x2b403c87eb11f1 0x1534095812d01d6 0x404980e9144a)))) (q (q (q (w 0x1854214804f023a 0x26e452f8b3d0882 0x107c27482890226 0x83411089f500d2) (w 0x13c52f8b3d0c76 0x112422040e9907a 0x1ac6dd812d009a 0x3a40a688f9015a)) (q (w 0x20f402782030476 0x297c515824c809b 0x9442268c6081d3 0x54c0af81e100ba) (w 0x15cc3f98ab90ede 0x42a68695034e 0x37c633835d023a 0x49409588f9017e))) (q (q (w 0x267402a82db03a6 0x13407c8b79167a 0x26e452f806909d2 0x2652026c0e90226) (w 0x17ec3758b750d0a 0xa2c40785a90b4a 0x1fa459485c11516 0x12f4173869501ae)) (q (w 0x17544b080df8e3e 0x18543258a571492 0x66c45289d904a2 0xa2416d8089041a) (w 0x26742748b2d0442 0x2b8451280690eb6 0x101c47c81c900aa 0x2cf402680f90626))))) (q (q (q (q (w 0x44c4dc8a5f16f2 0x2ac40a9414d923e 0x78408e869501ae 0x1a45708a25029a) (w 0x72402a8b79133a 0xc4c20388f9167a 0x3e408989b914be 0x9520a6c91f009a)) (q (w 0x12f42b98129017e 0x1540cd8a250a9a 0x3e4189840711f2 0x2cf40e489f50126) (w 0x2cb41108045009a 0x13a408989b914be 0x1c5c61b415f80d2 0x1b0c4118a5d1526))) (q (q (w 0x57c3628a49118e 0x72447c814d13ea 0x26741068221080e 0x2de45968313167a) (w 0x26e452f806901f2 0x53648f804d0226 0x91c0ec80410441 0x297c3bd804f0406)) (q (w 0x19411a415f8bbe 0x3a452f8a6905a6 0x76602782030476 0x76451285810d29) (w 0x4740008a570126 0x27d4214815f1492 0x44c4dc806909d2 0x8ec20388f90336)))) (q (q (q (w 0x6026804f0406 0x28042a382090975 0x2924544864b0762 0x46eb8045009e) (w 0x13a4074883d0406 0x18444ce409380d2 0x276434a80df0fd2 0x13a41448a5f114a)) (q (w 0x8344b086170baa 0x2cf4044863b01bf 0x44c4dc8a5f0eb6 0x8ec20388f90336) (w 0x46eb804d009e 0x1a4074883d0406 0x21a049ca250126 0x102c6bd803500ca))) (q (q (w 0x295c049854114d2 0x80c11d80010cee 0x1340a6883d009e 0x3382000c91f01d2) (w 0x1362a0840b1ac6 0x29447c80df048d 0x13c034819b0376 0x24e04481131372)) (q (w 0x13bc26b85b30d45 0x3ac5da8a991072 0x49440a881d15b6 0x12f41f780310bd2) (w 0xd404d840281bf 0x24c0278a5f024a 0x2da4589869481d3 0x3a4056811d11f2))))))) (q (q (q (q (q (q (w 0x28943ad809301be 0x19ac2ea8617009a 0x24fc16283b11492 0x114144804f0012) (w 0x1c7c03484e91bae 0x297c59e81131372 0x2b6018812c8127 0x151c59e81c90d42)) (q (w 0x13a46eb80450126 0x24e0278a5f00d2 0x297a06fc5630b21 0x2582074c07d14de) (w 0x247c08989b904f2 0x1b20a6c001127e 0x4740fa8c2f0a7a 0x2944fa84c9029a))) (q (q (w 0x24ec524804f048e 0x24c214800b127e 0x53c03484e90002 0x297c07482211a82) (w 0x1ec48f81131372 0x319c207406d800e 0x24005806d144a 0x3a411082470136)) (q (w 0x172a005c91f009e 0x14641f781f515f6 0x319c6708035023a 0x2408989b9144a) (w 0x3942004c66b009e 0x105401a811d017e 0x2c23380090992 0x292430a80a50136)))) (q (q (q (w 0x88449d8645048e 0x24fc08989b901d2 0x24c21489f5009e 0x247c03484e90002) (w 0x19ac6b786608013 0x2e4fa8a490082 0x2c62004c00901e9 0x66c3db85c30af2)) (q (w 0x4741ce85010a32 0x4944fa88f90df2 0x3614559830d0252 0x88441e8c6701f2) (w 0x2cf402a893f0432 0x289408989b914be 0x24e69f883c80db 0x28140368b2d1a82))) (q (q (w 0x335c738406d94be 0x25e447c83fb08f2 0x2fc06c80d70dda 0x276417380ed0516) (w 0x2a6440a85d50112 0x207c3c38277103a 0x3a633581f516d2 0x297c5bc8d091a81)) (q (w 0x31ac10c824081eb 0x2c0748960829b 0x2cf402a82c50bbe 0xd6c03684bd14be) (w 0x44c4dc80f5133a 0x1a42748289127e 0x3d40a68a5e8017 0x30342808104829b))))) (q (q (q (q (w 0x34ec374857d1856 0x35c0a7cb19097a 0x3e408e81d311f2 0x1a4005814d107a) (w 0x1b452f8b3d00aa 0x26e407a899d06b6 0x24a005c93f0226 0x3d40058221165a)) (q (w 0x247c52f8009140a 0x1b0c61740098002 0x34ec3748d028017 0x12843a58bd880db) (w 0x14bc3618593144a 0x19ac4dc82c50392 0x29244fa8629127e 0x1db2005c1e10016))) (q (q (w 0x1b452e800b04f2 0xd6c16289f50c52 0x292433589b9133a 0x2ac434a400b927e) (w 0x8f406b875505fa 0x78447c86c3144a 0xb9c49f89b906b6 0x16ec695406d933a)) (q (w 0x1f943d9869f07a6 0x1e543cd8a79176a 0xfec2f740938e3e 0x1e1c57b82a512f2) (w 0x153c3fe87f70e4e 0x4bc39b80d90316 0x1aac0bc8a250eb6 0x164c04982fd017e)))) (q (q (q (w 0x2764036815112a6 0x2241ad81e1058a 0x19ac4ce82e7003e 0x3ac1ce893f1492) (w 0x26c04f8de3160e 0x44420e8055049e 0x1a043cc800b0be6 0x2cf412f811d113e)) (q (w 0x297c10c806909d2 0x23e2036c1131372 0x2c0405f81551c2a 0x34ec37480850ba6) (w 0x26c0368a5d072a 0x2c2f9824f013e 0x1a4274889f0d02 0x1ec1ad81e1058a))) (q (q (w 0x4741738b3d00aa 0x97c524866b133a 0x1e641ce8219127e 0x2e08989b914be) (w 0x19ac66385c317e5 0x12f4074406d8a02 0xb1403689f515ba 0xf4a036c01f06b6)) (q (w 0x4b40cd81c90e3e 0x207c05f87b900da 0x3ac0058d3501da 0x1a43cc8b07073a) (w 0x26741ad81e1058a 0x47452f8b3d00aa 0x292433581131372 0x2892005c93f04be)))))) (q (q (q (q (q (w 0x170c06b89f5009a 0x23e40e4804501da 0x1f942e5404d8376 0x17cc1e989f50f6a) (w 0x884557809f073a 0x66c0e4871f009a 0xd6c162806909d2 0x26e452f8b3d00aa)) (q (w 0x95c4d8404d8226 0x9cc13b81a70342 0x1e1c57b83d308ee 0x172c41f88370f72) (w 0x19ac1ad82c50c52 0x9644fd40938e3e 0x9cc0d080c904ae 0x2ae43c383d305fa))) (q (q (w 0x11540c587fd0f72 0x27d42f98add1bc6 0x22944ec871f0126 0x2241ad82c500d2) (w 0x26e452f8b3d00aa 0x19ac173801f0226 0x2abc1ce82210a02 0x96c23c857e8127)) (q (w 0x9cc13b84d70aa2 0x1e1c54c86ef171e 0x207c40e8395176a 0xfd40a886d5102a) (w 0x289461784bd17b2 0x24c3aa851913ea 0x3ac280806d155e 0xbc0268125025a)))) (q (q (q (w 0x20f45f780190056 0x292400f866b0016 0x13a44ec825f023a 0x240f082c500d2) (w 0x449f899d06b6 0x26e452f8b3d00aa 0x82a005c91f0226 0x6600880070bbe)) (q (w 0x2a4c66f86c114b9 0x1c7c0d383d30f62 0x23e44ce835b058a 0x289405f814e8057) (w 0x7240828519024a 0x23e400c8a490056 0x3e418681d3073a 0x2cf402a800b0022))) (q (q (w 0xd6c0048a5f00d2 0x247c08989b9133a 0x1a8a005c001127e 0x6dc2a384a10e3e) (w 0x2a3441c89f508ae 0x185c5b4866b15b6 0xcc08e8a49008a 0x83411082370472)) (q (w 0x2de46a080f504be 0xb1400481e10016 0x26e452f806909d2 0x449f891f0226) (w 0x1a5406b8b408003 0x60008a568013 0x32144dc832b12c1 0x2742000c00111aa))))) (q (q (q (q (w 0x2c5a005c5830a76 0x1bea008c36103ea 0x1c843ab88610aa6 0x156c68d40198f52) (w 0x6600c83450aaa 0x6fc28c85390b21 0x24fc2e489428057 0x307c17c8d32809b)) (q (w 0x17540078667095e 0x24cc49e806d8c36 0x24e45a4892f0d7e 0x249435d89410d7a) (w 0x2e2c007893c8127 0x1aec4a08093126a 0x24cc5a4892f007e 0x24e35e89390d7e))) (q (q (w 0x24f44a0800f095d 0x24c30586bb0dc6 0x1af449789331272 0x24e49f8b490d7e) (w 0x24fa04dc3291249 0x118c33c409f8d7e 0x2fac56d886719ce 0x3a64a08667124a)) (q (w 0x249c07ac3171249 0x15c404988ff01d2 0x24f44a0809f1266 0x11b437140e9916a) (w 0x3c497854b01d2 0x27c49988b5127e 0x24e204fc941127a 0x27e49f809f0d7a)))) (q (q (q (w 0xb82074c6bd127d 0x250c25783b31706 0x24945cd88151516 0x3d44938a0f114e) (w 0x27c25786e319d6 0x24c47f862b127e 0x175449e8941116a 0x23fa074c0e91272)) (q (w 0x23ca04dc0930136 0x23fc18b89270766 0x12bc49286e30126 0x24ac0748943127e) (w 0x1aec45a809f0136 0x118c4934093927e 0xcd447f409b8646 0x24a026c093009a))) (q (q (w 0x136026892b0136 0x24c026810d1a2d 0x24e2a38776809b 0x85204dc5f30931) (w 0x27e2fc85ff053e 0x3a6106859f0441 0x24ac026832d1249 0x2543c540f5956e)) (q (w 0x3d607a8942812b 0x32b2088c18f010d 0x72c2a383db0eee 0x60454f812c829b) (w 0x12f42a3807d00ae 0x5563c18c5c829f 0x24920afc6a51091 0x25434c41818636)))))))) (q (q (q (q (q (w 0x133414540958d36 0x6ae0d58d38831f 0x20020dbc68119a1 0x2e4c0d441d38c3e) (w 0x1bf471885e90aea 0x6a633385d51bba 0x7662a381cb0259 0x14b4383886513cd)) (q (w 0x249c0c0804c8413 0x87c627404d81ea 0x60639e8c1281eb 0x17c2057c5a5015d) (w 0x44c0420b83ea 0xd0c0c3816e842b 0x117c12d86eb1c6a 0x19ac105416f85ce))) (q (q (w 0x323446a41878dee 0x32cc46a423595e2 0xc6c4aa42379422 0x255211cc02112ea) (w 0x8e611c88c90666 0x25d211ec33112a9 0x8e448942419552 0x1aec5124239847a)) (q (w 0x8d211cc9ad0472 0x1b0c11c423d8002 0x8d457888b68473 0x936313820a846b) (w 0x243212ac2c7172d 0xa02134c96f0042 0x216c4288ab915ee 0x20b42d387c284d7)))) (q (q (q (w 0x17e414f868700ee 0x1de2ea803b12ba 0x27c0ab87410ef9 0x55e150829c813f) (w 0xa0626084bf13c9 0xa2649086c31225 0x27e3c487d3013d 0x130c14585570b9d)) (q (w 0x1aec52f428f976a 0x23644b28333053b 0x2e8a14fc021156e 0xa861ed83e1076e) (w 0xc6c458802111c1 0xb8646f82d38666 0x23f405d89370541 0x2564475430985b2))) (q (q (w 0x22c435f88ef0b9a 0x2da432788e10632 0x219c56d8309009a 0x279a184c6671caa) (w 0x2dbc15083d9039a 0xc26184871311fa 0x22c402d854b0679 0x23ac32788e10632)) (q (w 0xc4e30a86290c2e 0x12bc03684f7063d 0x1afc47783191162 0xc7e59388eb007e) (w 0x17541fa83fb0fbd 0xcf435f88ee867b 0x2a2c1458adb0bd2 0x218443381e903f2))))) (q (q (q (q (w 0xc7c3898e550fe2 0x7c47388750baa 0xd94374866705ce 0x256405d431f8612) (w 0x28e418c88b0868f 0x23bc1a388eb001e 0x238418f860b0d7e 0x38fa0c4c8fd0312)) (q (w 0x2c9c43388ef0e26 0xc4c4758a790d7e 0x9b416c81890c52 0x1bbc1b283090732) (w 0x62646f82e7067e 0x23ea184c38f0099 0x23d40c483138d76 0xa120c4c2e111f2))) (q (q (w 0xed45b0428596de 0x257a150c2a105c6 0x1af44ad82e1801e 0xc7e36b8d751b8a) (w 0x1321a3cab712c9 0x8ac1c0868114d6 0xf9a1adc3ad157e 0xa2c56d81e303e2)) (q (w 0x1bcc43088671516 0xd6c4a386e905d2 0x259410487130ae2 0x1b5c6ba8dc50cce) (w 0x1b4430a895f10fe 0x25143268901041e 0x191c4ad85d5068e 0x7c63718ce9129e)))) (q (w 0xc140e380571a79 0x22dc382839d13ce 0x208c6e583230d02 0x1ba417487530f46) (w 0x83e2ea820f0da2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136351723749416),(1,2251609940123707495251472887627780),(2,869298094457823392),(4,240186664894157129163659837469),(5,1139547059998621792),(6,2495003807733439070947687925432388),(7,4612194980717128228937),(8,2109620692288900974400001464967188),(9,119860458881048),(10,118211795673241),(11,89070240825456),(12,20771662180297449902364746847497969714),(13,9887819639268466335753),(15,974901),(16,106115154387097),(17,1144020416613294133),(18,62870636617056572025176197),(19,1026932878649893001),(20,4340913555048982131126227610738821),(21,117108525703264),(22,116561655931021),(27,118761215754336),(28,12618536781614682906631),(29,13208400238713586335751),(30,1121524414817165481),(31,13423403111),(32,1117020815994978407),(33,1117020815994716263),(34,14362927207),(36,824251650809995329),(37,139650862620725),(38,1409068),(41,65289927282490106413359206),(44,136902687924376),(48,130854635880502),(49,17047609447),(52,100616656592982),(54,41375324886994031025939231260631703605),(55,17614319690375003425671461013129576452),(59,267898183939766524827427024594004150859299438960590864),(60,8376927351593282970459234346778646),(63,869299194305142953),(64,130857454583910),(66,38690238400107759884599316),(67,11678236816),(71,99135754527523827993837585),(72,111225898279995991998603281),(73,110511187435616),(74,4103511359879074951480686716821763452901244934),(75,8560194582591139094669),(76,824251650809708608),(77,968384432145981542),(79,318033536017558753353735382952253964758507959936548868),(86,7969880736940317278341),(87,31240946831883885418410312599749803236114709921796),(90,103367622126013630464122899),(93,140204444033176),(94,1121496923871846502),(96,703177749821822151431014260755),(97,20771662145633012960815346511126167597),(102,2535603290470288584192343247396889),(103,309519165960682791220285775897),(106,17047691364),(109,1703885825068828578298268649308164),(111,118757994004573),(115,1144051209113960601),(116,886420382720331309042683936869),(118,34155954888288459867660308),(122,70125113921495876399997030),(129,972878136168620118),(130,7969754632302258954336),(131,8449509606301105332326),(132,108505815185863076356096048),(133,963870386419851410),(135,1135007172930797621),(136,95668317380752),(137,869295344739098744),(142,824251650809536564),(145,85770027671580),(157,102815948365981),(163,64382199801014222205427859),(165,316949224232528779857931640873),(166,7416460415725697441888),(167,3813890246367848004380812764932646320359530581),(169,11363460090922572947476),(170,64987179219658349439336601),(171,108203214755541699262930991),(175,174245343505418382651024761295963741978660),(176,869297544702009446),(177,911161652015353446086694477872),(179,1026937271662518356),(181,8154023897059201384501),(182,3570132465858042450274347536351285),(183,3501362647989698050778189707964489325845987332),(184,122515776477763327340115357399514867712006),(186,105564391546944),(190,2292167331389503088786219503059017),(192,9334921798841332474009),(193,106390194929469984315006999),(195,7221013222030961232167106725191725),(196,68915892922440421361541148),(197,846811137682981929225374326869),(198,1139516821147672745),(199,1022575349041095358548436992021),(201,117659959255191),(206,703177749821822150881258446868),(212,34714633593499626101381148613002825393715834011708),(213,871548477452536442068228644881),(217,88521357631584),(219,111229993745420627611582568),(220,106113677910112),(223,88521223381088),(225,279804977834523939713377796104),(226,106113677893728),(228,88520954880096),(229,106113677860960),(230,106113677795424),(231,140203370537062),(233,4103511361208363794494112530965218041241255942),(234,864774699459543093),(235,124825206662251983023669283),(236,7416460396481895006304),(238,94019519832167),(239,294033211463704174357991523675551434350612),(241,13134568226422339739683),(248,9187451444437321318452),(253,66498889792904510087241824),(256,136351656640577),(260,1148536115969925216),(261,107598382910851808959569965),(263,23295091099061799731584354637879961012012895862825),(266,136347495350312),(269,92919941062758),(271,96218610196582),(272,100616656707686),(273,104465886994595),(274,66800973817955370804969525),(275,100617059360870),(276,824251650809790550),(277,140203706032315),(279,8560248627436069265541),(281,7379521881134630641736),(282,16644489368),(283,136350717378613),(284,16979230784),(285,6752296556031584272520),(286,1116976278525091880),(288,116561185243190),(293,11584834534455803985946),(294,881449882146684703208727027757),(298,911162558709718157058575278097),(303,9150616477794412150904),(304,125352446558273),(307,869297544702009501),(308,7379566908329374957608),(309,933439434455683986144513785876),(312,99139628415845147576156228),(316,279804977834492407918379835437),(317,855786745417277594),(318,279804977834492407918379835421),(319,2474746158139572755249259975426084),(320,262468981064669255242208034820),(321,17047437516),(322,1148524020469407901),(323,765085634516765142389776416804),(324,92367298920488),(325,15237560108916392214578),(327,8376927351290867061626189736648754),(328,8412670144302153113621),(331,108203214755541699262816303),(333,1139532214645030940),(334,17047724152),(335,139101174423721),(336,1148524020469407897),(337,126941269622481847776002086),(338,11585001168741595570202),(340,106115422822557),(342,7010609527556194762855),(343,105015105847459),(344,16040419431),(356,92363339235377),(358,111225344855152483302383633),(360,126941380505638513257439277),(361,7121204406558940110876),(368,4612140935321771122740),(369,106114550341785),(376,66497856833785376866992273),(378,869298094457880720),(381,113643749955255696165109847),(388,139101174472748),(392,1603421120622854247),(393,136899667656732),(399,136895707815988),(411,11275280449),(414,3991987215448883090003042157713701515154210820),(416,2596428236965589736303300576649252),(419,12953509940),(420,21270183535853054370840062318959091741),(421,76775976785270116394491968),(429,631407757605909075014988521513),(459,74961998025780981220040800),(463,1044961022464073892),(464,74960411403094023478378598),(465,140200014766233),(469,316946806270209086154976133165),(476,139650862686333),(486,21270183461566677158022136442858536980),(487,16711123056),(488,1135007171857055797),(494,9408708760289273643069),(497,99139296414992465398530115),(501,108312768168068),(502,109412279795844),(504,729669461565677652),(511,11953868503918762827780),(512,37726371519691933227391262780672832271979590500356),(514,130857454321766),(515,95668317429913),(523,12544330956260780974100),(528,179226167279687),(529,179227241021511),(531,118210990497894),(532,14362935495),(533,100067035111527),(539,124523196739431040662667272),(542,136351656091689),(544,1044930232648343685),(545,39714276677524641539101102248064319548),(562,112710814679172),(564,131403519107230),(565,120407396073604),(566,136904835670118),(567,294030552176064481903455845149015278059568),(573,116560447045657),(578,119311307448416),(580,484579372508125134325294681740415988711428),(585,136903762026592),(586,136903762042976),(587,136903761928288),(589,2535568626940742411780187117355028),(591,105563317805109),(599,136903761535072),(600,963879733946556583),(601,114912723607648),(602,114912455172192),(603,106115422855325),(604,114912656949392),(605,114912656490593),(611,1825629815405912092242252031639556),(615,11693407061299534870681953027767661169450737238037),(622,113643749955258445145579593),(630,65289927142860925175013524),(634,9297888682611179692156),(638,972895729294188692),(647,13872514559910437724247),(652,119311307055200),(660,118211795796064),(662,119311441666144),(663,139103053258848),(664,119311441272928),(668,121510330343520),(669,139103053652064),(670,121509793472608),(671,8412580083305594781745),(674,121510599204960),(675,119310501748832),(676,121510061940832),(678,9150562459341049888865),(686,124826092304153396034289690),(692,871548476862213607912668135453),(699,871548477452536439868466921501),(705,139103053766752),(706,121510732996704),(707,139103053717600),(708,279804977834492407918379696157),(709,9335038892430503157900),(710,990910679237263456),(711,120960775757920),(712,120960775880800),(713,120960239009888),(714,9298154428528259072097),(715,574473094970082794893888233608),(716,990909029500002437),(720,8154384221869138354346),(725,255925562459825029370335068586517598784872419952738308),(726,107598235323386771469148165),(727,1576312102422495262),(728,7674714822310257369228),(731,869298094457823328),(735,954868685662224433),(739,968384431072108646),(740,140204444033049),(741,111225344823623436009480237),(742,107598567364772951415496749),(744,3914933431841384546748084184064053),(745,316950432973696283623354155034),(753,1116998272918945845),(761,128106594902118),(763,113643639274794003492151369),(766,7969898751338826858641),(769,131407277514854),(770,131407277252710),(772,1134999469436674088),(773,136904835407974),(774,128108473950310),(775,140203772993638),(777,138550008356925),(792,3763460089245669244944),(798,729669461565677620),(799,8449401512213265809510),(800,1044943977483411558),(801,869295343665283174),(807,1121496923871871078),(808,1121505171148709990),(809,2596457948433374528592112544874544),(810,1117018063188656233),(812,12886392984),(816,32644797613785568709779494),(826,2109620692289638938751737705054253),(827,95668317397088),(828,1135012670756855861),(829,9335119974268372779052),(830,158470228893074475671022075910),(836,1648378493627318318),(837,1031433177661751398),(838,32702415033070411809028937164888071762322244567074),(839,16040444007),(840,900808995714924616),(841,484597983728557160397603940590513384341585),(842,12544222867120810532893),(843,864791192133959733),(850,316949828990609012000148881444),(853,7859218291844841676948),(860,103065538362170447883739204),(867,12886393000),(876,125352715067437),(890,1059715363866708164164033257508),(912,3383611),(913,8080435104440829116518),(914,14499438098204019703812),(916,9408681745840482754707),(917,1806001730732261442),(918,1783450743219552262),(919,15089733908562725355524),(920,1841997538375368710),(921,126034243333491482748854292),(922,106115422855321),(925,3547417),(929,977365239832690760),(931,2596457946921479298736985873817625),(932,968380035307593881),(934,103367511445551387431854150),(935,14757800630218742456338),(936,1805968741356404742),(937,15385134061506068627506),(938,7416352313939464454240),(939,15532708014095745040434),(940,119860458913820),(941,1117009262330716247),(943,114852675792889672457035836),(944,3219739),(945,954846687443263509),(947,1032474637598514425730978979908),(949,8117540280463371935840),(950,139104864895060),(951,3547421),(953,3350817),(954,170161456236170985723697901083265981628436),(960,12885893161),(961,905319193217540233),(962,819738698622246936),(963,3547437),(964,3481929),(965,158471136067117589551607054342),(966,111229993524735999197446192),(967,869295344202227814),(968,1148554808674287815),(969,3350833),(971,309519165776233362133256470587),(972,104465886945443),(975,855784545856987280),(976,3383607),(978,8560320671284265689221),(979,12544200349122673844244),(981,954855485616873525),(982,140203705983159),(988,3547457),(989,3187015),(990,207996898847158477818741964804),(991,779215655408902277),(996,255046176864330879080394727460),(999,871543943390394555002683662368),(1000,309521885859327508242703425577),(1002,3514697),(1003,2292174757820739162940198795452420),(1005,7933005282983690838118),(1007,32702359268957250212457692545293912996525304233988),(1008,97318390276254),(1009,756693807639068712),(1010,3481969),(1011,3514711),(1014,139648849559684),(1016,316950433490434824910536146980),(1018,118210252169375),(1021,1026909785281298532),(1023,1121506270660337766),(1024,4103511359879034376757658085426249045511487494),(1027,963859390498111574),(1028,116556353404993),(1032,3514721),(1033,954852191243370580),(1035,11363757331797655191572),(1037,3121509),(1042,89070240825396),(1045,864780198695960640),(1047,99139628415845147576139784),(1053,819744202422255670),(1054,1116981777828708472),(1059,16040583271),(1060,309521886523486867637536489532),(1062,12282282143),(1065,13134626775416653520932),(1066,1026913082406707240),(1070,871548477452536442068228349969),(1071,124826092412248034099478578),(1073,1032480683002335215376782557204),(1074,972888033383817312),(1081,968384433085423718),(1083,959372284820365376),(1085,968384433085554790),(1086,20771662155537440301522509057554415676),(1088,125355600715879),(1090,1121527162589200486),(1091,2596457949944125916191783693893692),(1093,7971828801270361396126752725704710),(1095,8449401512213265662054),(1097,2596457946921811353642762271891493),(1099,1121524407165583400),(1100,70124191575281692797288601),(1101,125357211287577),(1105,9187528005630316191846),(1109,1071982616738316390),(1111,1148518520562253926),(1119,262473817026188621641226010630),(1120,69218899275718010443341960),(1123,13208332683068834390054),(1126,72241914931643120795181224),(1140,7121298999746791547040),(1142,8449433037409784758374),(1157,7121285486199130292377),(1159,97318323159199),(1160,119860459012161),(1163,869299743725199456),(1165,17046642753),(1172,1338738079320908069915986548015108),(1174,6899906537418279641241),(1176,76775202098590659752902676),(1192,963836846684151860),(1196,136902687793254),(1208,1765436344710070278),(1209,125356540756068),(1212,27404360062709431466254141568975897514718521327620),(1214,69218973071709751813152921),(1221,93091900251237576618647572),(1223,106115154419869),(1226,262470491963644309505084358662),(1228,1010261835289832953430967541780),(1230,12483231802),(1236,32039744327097051387052036),(1237,316950432567971496243014959129),(1242,6383334649110935617672),(1247,309519165702428374188352053273),(1248,30529029805961730265759748),(1250,7969862727489610219665),(1252,911162558709718157057434427433),(1253,13355507799),(1256,136354073247864),(1257,8560068465856641007774),(1263,2292174757820739162940200003551238),(1265,107598567364772951415431204),(1266,262470491963644302907209203716),(1267,140200686117008),(1270,462800802524104501441175937416931626360838),(1278,138550008324155),(1279,911158025053409143213663985712),(1282,140200014897321),(1283,104465886994534),(1285,13909421561056030588988),(1286,13134545706773861965860),(1287,65289927264471310797054048),(1289,869297544232280160),(1290,138553096503420),(1291,9187433417387113160757),(1292,118211795796121),(1294,75263307021876616808693862),(1296,139654620258357),(1303,139654621298741),(1308,136904768168032),(1309,124826203092707527279206455),(1310,13872528070709118427209),(1311,17114292368),(1312,309521584181328966144806576173),(1313,7416352316139158839398),(1314,2535603294400404365641304639086652),(1319,12544200349672429494291),(1321,1603340847951945795),(1329,16643530807),(1330,90675745743992145096056868),(1332,9150544416351278243960),(1334,106114550341728),(1336,96720005997258559044681776),(1337,3088741),(1338,118761685852262),(1339,14020102025498287628333),(1342,3416405),(1343,3481957),(1344,11400574281844173340708),(1345,2150123604822501335320604474130436),(1346,9924645567924050903044),(1347,212522434562944746281378621978594027842483066687766532),(1349,3383655),(1351,842268798367260816),(1352,574473094970082794893887996036),(1353,3416445),(1354,2596457946921811353640012016230425),(1356,3514709),(1357,37782916774040687840886804),(1358,7859182254250924245088),(1360,819747494782476313),(1361,1042379669217645936607092088885),(1363,3088753),(1365,9187415407943923081369),(1366,139654620782689),(1367,104465886945382),(1370,2596457951153826530584904748990514),(1371,17114341559),(1372,3547445),(1373,14631403572),(1374,7859177755599434850368),(1376,3449209),(1378,124830999246169991707115590),(1380,12215189529),(1381,21270041536699583187071434083579592774),(1382,14056995511447354933336),(1383,869299193029853342),(1384,316946805938140662435689111593),(1385,871547570758171728897123156000),(1386,977391630326628438),(1388,8412440461270913384512),(1389,3449189),(1390,977391630326628436),(1392,7859218283048077516936),(1394,309517654213071936775535353876),(1395,114852565098906732856836125),(1396,114852565098906732856778781),(1397,8707894637617837539461),(1398,12544330953511867547668),(1399,703187724824866011978448142348),(1400,16644489241),(1401,17114341563),(1402,70126110045674207448203396),(1403,3416421),(1406,7121204404911619604625),(1407,37782916756040582982565917),(1408,2596457951153457424542452978843660),(1409,88521357598816),(1411,100616656674966),(1412,100616119697552),(1414,7627067462971090118860004261560356),(1415,106114751733791),(1419,2109620692288900978903601092263956),(1420,8322482276),(1421,70125667436400930001584260),(1422,140203706032311),(1423,911162558709727166457323036713),(1424,13134626772667739963428),(1425,881482223827003506079927107620),(1426,4706083593994918255770734557307016),(1427,136902687924320),(1428,3449173),(1429,14020102025497213894715),(1430,100616455266451),(1431,13872528070709923864664),(1433,140200551866512),(1435,140200551833744),(1436,106114751766686),(1438,1148518521636069520),(1439,1139516820879155360),(1440,12580949703387970306068),(1441,2596457951153642076654965596004393),(1442,6715394058485618589750),(1443,9298023787845046935576),(1444,136902687924377),(1445,12544182333623511719955),(1446,943342954659246046900113670180),(1447,1044931881915932808),(1448,869298094457856160),(1449,1139516820879122589),(1450,124826092412245835076223026),(1451,118761014427744),(1452,6752228994339518447752),(1453,1134990677303025705),(1455,21270183535850635891957489159732084809),(1459,954846692007223385),(1460,13134590743870720876589),(1461,139646634795129),(1462,21270183513564995175554004592078651412),(1465,2190757759251544668352068463411268),(1467,846779546565206189),(1469,104466222637099),(1471,102816619552937),(1472,886422498856803789577086885989),(1474,7121222428107295973512),(1475,3121493),(1477,136903627685984),(1478,102762421346443917250895892),(1479,103367511432038939215175702),(1484,7464550724837109141155108247576621),(1485,107599010140683813456879657),(1489,106114751733918),(1490,105565599539261),(1493,13909421561056970244156),(1494,16040927399),(1496,309521886523486867637536563285),(1498,3383639),(1499,7708197101385844351988185782779940),(1500,103367511405016791560798230),(1501,869298094726316185),(1504,1032479775680835256241600561188),(1505,869299194304921649),(1506,234990100538392385368650638242613601571246093445054476),(1507,13134617770966043172905),(1508,102762421292397422382063641),(1509,118210252169369),(1511,12482781242),(1512,12544240881519320178708),(1513,136904768675993),(1514,102762421346442267177754644),(1515,102762421346442267177951261),(1516,107598567396306945705582628),(1518,13134568225872584286281),(1519,1032480683002389265717458739241),(1520,139646634762305),(1521,76774722550804788385218678),(1524,871543943390394556651951104032),(1526,2596448046424217520074248543731748),(1528,940873120095289137576087494685),(1530,8458074326306743374269866041704468),(1531,532505),(1532,871548477452536442067221741593),(1533,5152348603891629594592368145375272),(1535,139654890193025),(1537,139648177709097),(1538,9372067513856114532461),(1539,2596457948433226900589728458186793),(1540,2596457951153642108186760862728240),(1541,15532644956004581916740),(1542,2596457951152867254853227287904276),(1544,12281241623),(1546,12618036868861838139465),(1547,102763306790159455309414420),(1548,102762421305909871135760404),(1549,21270183513566204138249100117458419741),(1550,9187383881097264046233),(1551,267426484283635823224025587732),(1552,2292162375397847256624197068423197),(1553,139648178266165),(1554,14020102025498287677499),(1555,113643749955258445145481289),(1556,2596457951153642076651117640908836),(1557,316950433490362758519331454996),(1558,17045987353),(1560,1032480683002407281767987249188),(1561,17046183977),(1562,1144052856702607413),(1563,14020102025497549430813),(1564,911162558709727164258098618413),(1565,623996741613200803077034377236),(1566,17047691348),(1567,1135007169977983041),(1569,7969961801734012739720),(1570,7221379652282700511306904238661652),(1571,864757653204058165),(1572,12885426201),(1573,9298113881829370470453),(1574,58337681405923517195878537),(1576,9187383879995940347985),(1578,8053981268),(1579,14351864145614343290884),(1580,17114292407),(1581,864762055344726080),(1582,7933005275836261277832),(1583,1032480683002317199327327658004),(1585,41210530464962942217978345482055991416),(1587,9150314727822211350612),(1590,14765744155),(1591,7707939640084028432911537579655228),(1595,104465886863513),(1597,92366493376565),(1598,1148518520494489624),(1599,100066833408053),(1600,13134590746069945851940),(1601,12953510000),(1605,136352394838070),(1606,100065759666229),(1609,117659958976631),(1611,136349643374633),(1612,12952928310),(1613,7221379655909810011544118534676500),(1614,7416352313939464470624),(1615,1860053724232704050),(1616,864796144097034298),(1618,309521886523464344141237518396),(1619,106115422715932),(1620,12482723893),(1622,106115691372688),(1626,100063679275060),(1627,534852968530387177594783252633),(1628,102262970490925),(1629,564564738361775069973033828372),(1630,92369178271768),(1631,140200686051478),(1634,7708197101385844333972135791304749),(1635,267426182052135883570458206230),(1636,13135108667724278554660),(1638,92363339137049),(1642,1135012671696379957),(1644,17113292825),(1645,812122821726079750340384202820),(1646,534854781218009700555769921681),(1647,14020088508101597437981),(1649,14056833363716612964420),(1650,4056791439896036513156491246805017),(1651,114852565058374337016070204),(1652,1121524407165583412),(1653,1049464070926041191),(1654,65289890285392777876488328),(1655,115154907193743536816980048),(1657,2596457951153457591195981700079636),(1658,13171524772660922433586),(1660,103367511427536988922372166),(1661,2596457951153642117196160751501372),(1662,108203214796076295335501894),(1663,2596457951153310035264936822022185),(1664,38690238323562511285583892),(1665,2596457951153642117196160751337520),(1667,279805582444985181619504750612),(1669,11544125607),(1670,13134568224770857787428),(1671,2190750330402161762012256058769428),(1673,17114194087),(1674,2150175607069896720337866078683142),(1676,102262970523709),(1678,1135009372893569078),(1679,124825944748214654507376690),(1681,2190757759251544686370865824809028),(1682,20771662145633013145300801646731165741),(1686,1427417852666956546035325347934166358295781396),(1687,869298093518225553),(1688,703179261901438377002587602964),(1689,534836342184368728903346888740),(1690,13134590746619634556964),(1691,9298154421375527026716),(1696,140200283398310),(1697,534854781217969167059612000392),(1699,7084410014100092207265),(1700,128106528039079),(1701,855786745148711066),(1703,13171551798107648524348),(1704,316950433453518819314602049624),(1705,6937391257021560604250989111468104),(1707,2596457951153642076648368861839408),(1711,972865490711019541),(1712,2596457951152682773895092763861012),(1718,14020102025497549692988),(1720,37782658519623655907237908),(1722,8322482228),(1723,119989614136321549866778630),(1724,102258943934517),(1725,972864940955304072),(1726,7969817686545936883848),(1727,100063880609846),(1733,977381735594664085),(1737,14020102025498220863548),(1738,1032480683002407275170045272084),(1741,1135012669683114037),(1742,138547122937921),(1744,107599010095646715792498733),(1745,93091900251240875354857492),(1746,900825489865244725),(1748,1026937276964839561),(1749,12886392873),(1750,824254399589310608),(1751,9187383865151862284436),(1752,105564391800885),(1753,4340913555048982131126227812106385),(1754,6752287546632903573640),(1755,279804977465557526442846486548),(1756,309515538777341526818572050452),(1758,14020102025498220863580),(1759,1927051767548320303795608844550148),(1760,8560194570494699405465),(1761,9187383869000824160409),(1762,16710795316),(1764,136903761911961),(1765,108203214796077944535818278),(1766,117659958689817),(1767,136902083575872),(1768,107599010140684363212816420),(1769,125357748199465),(1770,107598567396306946577735716),(1771,7416415369282788204646),(1772,1139516821147615385),(1773,75263602228335191608819848),(1774,13134644792563942072356),(1775,17047691388),(1776,100059920629801),(1777,1044950023857815697),(1778,105563317805120),(1781,869298094726135952),(1782,107901130937641026630336562),(1785,114852675792884723244965917),(1786,136352328122488),(1787,1135043460841013357),(1788,1026926274868060201),(1789,855787295843983507),(1790,105564391546920),(1791,12886278265),(1792,138550679928953),(1793,8121090089),(1794,1148554807063281717),(1795,954868679756390441),(1796,83570400337961),(1797,107598567364772951415431209),(1799,1148536115030319257),(1804,14362288247),(1805,136352328237176),(1806,16711024724),(1808,972895730300821651),(1813,102763306898245296610058260),(1815,102764192359993925010366493),(1821,64987179264691596732604564),(1823,114852675792875926682304571),(1824,869298094726373546),(1825,14020102025498623172653),(1826,1139515171880018074),(1828,267426182052122370021991555097),(1829,125357748330601),(1830,1144051210186719272),(1834,14020102025498287628341),(1835,114852675792881973996199965),(1836,114912388055181),(1844,136904835653801),(1848,7969898749689559416977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2594107835b1339 0x35d46e28667097a 0x1934480895f0dae 0x255c371864712b6) (w 0x253c3718ce903e2 0x135a0f8c347128a 0x2bcc4b2420f8a06 0x1440964323933a)) (q (w 0x1ca409d863d104a 0x184c1bb88df080e 0x35d435d8965129e 0x25245fb88b70dae) (w 0x1284329434783e2 0xfbc1288aab0576 0x2b6c6ee85e903c2 0xd321adcce710ce))) (q (q (w 0xfbc628435d877e 0x12f428184d70b8a 0x115c05380ac86ef 0x3462053c4591522) (w 0x35d40f88949068e 0x2cdc18540ad8dae 0xd1e4b28d131bc2 0x21c18e83a31289)) (q (w 0x31721a3c965068e 0x1c146ed839d14e2 0x21b434084a10f72 0x340c60483ef128a) (w 0x1ba43cb831d0ebe 0x199c38a861512ca 0x1f4056805712be 0x193448082c9068e)))) (q (q (q (w 0x2fdc45b8ce9129e 0x25246ba86bd12b6 0x2b637186d703e2 0x1a0436781091b95) (w 0x383c3d6820d12ae 0x2b44ce8de11a82 0xb244af87150cce 0x1854674864d1202)) (q (w 0x256c5fb88b70dc6 0x25944a786bd1aea 0x2b636b81f11292 0x1b5c6ba82e11b89) (w 0x2d7a0f8c0ad0213 0x12f41fa84d70d72 0x1e445c542e18a0a 0xc764b280ad085e))) (q (q (w 0x15f42c881bf11bd 0xc744ab82e10ac6 0x37146ba895f0e2a 0x7c60f880ad0dae) (w 0x2b9a18ec60b0dc5 0xaa402688df06fe 0x2e2c4ab42a98e6a 0x251c174828b097a)) (q (w 0x1b442ea86670552 0xc8e37483228553 0x205456d88670552 0x1b5c01f8ceb17ba) (w 0x256c4af8667085e 0x255c0e78b8a8553 0xf7406f887d0a0a 0x185405683f50dae))))) (q (q (q (q (w 0xaa419189650dc6 0x72c371895f0cce 0x37140f88949063e 0x2b436b89451aea) (w 0x233458e41cf92b6 0x1b5c08989650766 0x73c37180ad085e 0x20dc05f873283e3)) (q (w 0x128405186a3025a 0x141417085630b1a 0x7243338715097a 0x22bc4af82c912ae) (w 0x37146ba80ad1146 0x259408e86e30c2a 0x2b42178ceb0dae 0x252408e86e312b6))) (q (q (w 0x2b408481cf03e2 0xe0402640ad92b6 0x72625780ac8213 0x25220e7cbf7116d) (w 0x2adc4a241f199b2 0xb2633381628553 0x43417f80bb1591 0x253a0f8c1f10552)) (q (w 0x2b40e4854b063e 0x2b12056c1f1116e 0x2b20e4c6cf083e 0x2b22056c9650d7a) (w 0x15c437941f180b2 0xc7e59f804c8553 0xc8e056833912c1 0xc8c4a4820912c9)))) (q (q (q (w 0x253c28989570a4a 0x82605689610a4e 0x32fc5f180571959 0x2522080c101061a) (w 0x1372191c0ad14c6 0x2a9c0b143478c66 0xe0638c8633068e 0x1642168c5db05a1)) (q (w 0x14bc3ac43898b0e 0x14ec69b43a3942a 0xdfc3a343a38746 0x119423585948763) (w 0xefe102804c8777 0x233a1eecbf71195 0x40451943e597ee 0x8146e043e793ea))) (q (q (w 0x4744a242058c96 0x2b44b08321066e 0x2b44b08339116e 0x1a8c14c869887ef) (w 0x100e1bf8bde8533 0x42203c33314bd 0x72440a401185ce 0x1e32204c5d517ba)) (q (w 0x127c46a440b8942 0x2adc46c440f8d76 0x103c35d88d5191a 0x29cc613440f916e) (w 0x22da208c62713c6 0x236463e83c9093e 0x105633589c88827 0x104c20cc6bb11a9)))))) (q (q (q (q (q (w 0x109625186748837 0x4b2216c719163d 0x285205bc12b016e 0x82445b443188fe) (w 0x1bbc0118c348413 0x286c3a489748047 0x145c4c88c4b16ce 0x99c45844398a1a)) (q (w 0x2d1c45c88bb046e 0x1bbc18d85250dae 0x241221fc37d06ca 0x38ea222c8db096e) (w 0x25dc4b7844981c6 0xc6c222809905a6 0x241a222c331065a 0x1114226c96900d2))) (q (q (w 0xdf421c804d087e 0x1484377836506f6 0xcc4196831b0a1a 0x10fe39a804c8873) (w 0xa2404c82391305 0x266198832d0636 0x235c11cc41b1171 0x149428b84390132)) (q (w 0x22e204cc31b0a1a 0xa26292831b0826 0x1a448980151229 0xae45798062802b) (w 0x25ec07689670752 0x25fc325804d03b6 0x85c5a789b5048e 0xb8c0da883b05ae)))) (q (q (q (w 0x4a40958ae1017e 0x1e4c167406380b6 0x108434987cb0d46 0x17ec2ff8685083a) (w 0x21844348a8b0fca 0x353c33385d50352 0x1b0c4c185790cce 0x1aac04480e311c2)) (q (w 0x83410b82e3010e 0x25ac4ba804d136a 0x2d3c325897b12fe 0x544b7805b1746) (w 0x1b0c4c14129889a 0x2da456d886719be 0x25fc325897b0252 0x3ec5d1883b169e))) (q (q (w 0x1b6c36e806301fe 0x1124470805b0132 0x25dc4ba896f18fe 0xc6c196844d002a) (w 0x148428683310512 0x18e00f85010a2e 0x7d43398d4f10a5 0xad415980608253)) (q (w 0x4a40268203048e 0x25ec4c182e31746 0x1b0c2b1812d1af6 0x18c2cc80e50d8a) (w 0x16c4ba80990db6 0x113400a8c7f12de 0xcc4144831b065a 0x140428b85210a1a))))) (q (q (q (q (w 0x171c1178b1a80c3 0x18421385f30136 0x25d44b78c7f00b6 0xcc4144801512ee) (w 0x148428b85010636 0x16c02040158a1a 0x3762030c2470492 0x98c02640638302)) (q (w 0x198c33882808133 0x1ba41738ae90516 0x1fa40f481f9003e 0x28c2094cb2910ce) (w 0xfc5ea8bd11716 0x182c51c403f93e6 0x27cc01f8bd50303 0x2fdc46980d71692))) (q (q (w 0x16b40e8809e807f 0x283430d8505083e 0x7c4f98cbb07ea 0x291c2ea8a7f0992) (w 0x25fc034864f1692 0x8b401f87ef062a 0x234c52380d702a2 0x31ea01fc9b717ee)) (q (w 0x39a45c5409f8c16 0xda0d4c4af0dc6 0x107c3f7878904e2 0x6a45188bd10a0a) (w 0x31ec5a489f307ea 0x18540e580d7013e 0x27e4bf84af0dc6 0x295c04f86bd148d)))) (q (q (q (w 0x320c4db409f9906 0x76e35e8a5683a3 0x4a609485e115d1 0x1cd452c899d0dd2) (w 0xbf40fa804d071e 0xc5c48e82a106ae 0x275445087f31572 0x291c52d82e501ae)) (q (w 0x193463d421783b6 0x2f5c3a189f30dc6 0x291c04f8a570d2a 0x219c10b409f83b6) (w 0x7444bf809f1652 0x11fc25c409f936e 0x74625780370b22 0x5c20edc28514b5))) (q (q (w 0x133406141718192 0x175413f80110996 0x185430581f507ea 0x1af43718a470db2) (w 0x1bea008c6e9003e 0x1b640fa83f5169a 0x12bc2b886bd148e 0x2d244f980110a02)) (q (w 0x234c089897f05ca 0x257c1c6804d06ae 0x26741c88a590dd2 0x315436b81db0706) (w 0x2ec52d40118dae 0x4a40a940bb821a 0x1fcc5948ab910ce 0x4a6374857d09be))))))) (q (q (q (q (q (q (w 0x4447b809f12bd 0xf2470e80bb11a6 0x7243f440118dae 0x36f423880768177) (w 0x3054047843517ba 0x2a2c3c48a7f10ce 0x1fa43f78b29176a 0x15c41fa861b09ae)) (q (w 0x1de20f8503097a 0x444db831512bd 0x36d46b8804c811f 0x21346a08119133a) (w 0x76e05f8219160e 0x2a44f981df0ffd 0x158c2b8858d164e 0x2cf408d81170232))) (q (q (w 0x25fc0348b0703b6 0x3740708017011e 0x291c2e488d3017e 0x296c4af803f11ee) (w 0x288c1e780110dae 0x10da08bc6bd0d7e 0x28c40e48505083e 0x11c1fa8b8b0baa)) (q (w 0x27cc30a8e690c16 0x6fc59386e3025a 0x291c2e488d3095e 0x296c4af803f11ee) (w 0x1af435f8a230022 0x19044bf411b822e 0x1dc214860b011e 0x1afc51189d509d2)))) (q (q (q (w 0x257c00f86bd148e 0x444db811b0e2e 0x25fa03bc9f3079e 0x1dc034808f862a) (w 0x296c4af85c911a6 0x23a03bc011136e 0x1dc2a58e71167a 0x257c01f88f7022e)) (q (w 0x234c35f86bd1446 0x444db8a5b0b92 0x4418d8a568023 0x1de2e8804c807f) (w 0x4452b832d12bd 0x25fc01f895e811f 0xfe04789b70042 0xfc469833312bd))) (q (q (w 0x164201fc01114ae 0x1fa047c1cb0a62 0xe9c156407f874e 0x46e1368394822f) (w 0x1320e4c26d0735 0xe3402641db870e 0x8be16e804c842f 0x132124c2db0099)) (q (w 0x80c02641fd83fa 0x98e13683988407 0x132138c2930099 0x9b4038427f851a) (w 0xa0616c804c80e3 0x132142c3930099 0x1ac026426584ca 0xa26136867e80d7))))) (q (q (q (q (w 0x132039c26d00e5 0x194026428d85aa 0x19e033804c80cb 0x132149c26d15e9) (w 0x2ddc02642b3970a 0xb56178804c8573 0x1320b6c16d0099 0x168402642d99216)) (q (w 0xb76496804c85b7 0x132178cb390099 0x2d44026438791d2 0xe3e1368d0a871b) (w 0x1321c9c26d0a7d 0x1efc02643958882 0x4ee09d804c8733 0x184a1cdc26d0cf1))) (q (q (w 0x2d1402643a784da 0xf3e631804c8753 0x132209c9d30099 0x352c02644219b6a) (w 0x10e63f0804c886f 0x132220c26d0b7d 0x9b4487427b84f6 0x11264c7804c888b)) (q (w 0x24c2229ca130099 0x1ca4026445b84da 0x118613689fc88bf 0x132136c26d0621) (w 0x814026423b8476 0x8161f289b2809b 0x1362188c3fd0679 0x248a063c4c1018e)))) (q (q (q (w 0xcf64de88d90042 0x21e21f2c03f1239 0x21c444188890042 0xf9418b895e88c7) (w 0xc5c1f244658e26 0x25fc55b89b688d7 0x1c5c3898a5b08ca 0x11c606b812888cb)) (q (w 0x12bc21a85b30f91 0x34cc28284bd182a 0x20545da83f5083e 0x10d6506881d0faa) (w 0x25da239cbf71185 0x15c455a447580d2 0xb9c00f87170dd2 0x39c371447786b2))) (q (q (w 0x12063398afe88f3 0x2b21b2c3650159 0x121e46b89830632 0x19cc58b86b71c91) (w 0x3442ea83f503ea 0x29fc686898a8923 0x19cc3f987ef1572 0x2a044c5449983ea)) (q (w 0x12645e486b70d66 0x19cc1fa80d103ea 0xe8e2c183a28933 0x152c32181c70bf9) (w 0xb663c782d8893b 0x3752251c6291219 0x12de333875f1036 0x23dc0c48ca711c5)))))) (q (q (q (q (q (w 0xa0422941898d7a 0x1b45c588f088a7 0x2b447d8e690c16 0x23ac47786bb0dc6) (w 0x23dc59386bf095e 0x172445886bd11ea 0x3c18944b991fa 0x15c41ad431391ee)) (q (w 0x2b447d8d9b0cce 0x23ac326805b0d76 0x172445888ef0626 0x239425c871f11fa) (w 0x23d430b85d50312 0xc4e35f88f70d7a 0x2b21adcd770e59 0xc4c32788e1062a))) (q (q (w 0x236a0c4c18911ca 0xc4e47281890652 0xc4a25cc2b70ced 0x2382189c8fd156e) (w 0x62446d8313062e 0xa341ec4189815a 0xc2418f82e3075e 0xcc416988da8627)) (q (w 0xf6a169c18911f2 0x53c043431f875a 0x214453e884f176a 0xe8e37783a2829f) (w 0x1ab4376806f0bd9 0xebe375885e80df 0x2c6a057c0af13c9 0x17cc02d809b0b8e)))) (q (q (q (w 0x136140804c8137 0x23940c4812311f1 0x7dc0f387bc8247 0x237a0c4c5eb0bd2) (w 0x29da091c12305a6 0x1b243398619159a 0x12fe31684dc85a7 0x58a260c36b1655)) (q (w 0x71409141638c6e 0x136619889648997 0x297a26dc50b19b5 0x35c24d44df8d7a) (w 0x30f4270c37d0afa 0x293431581ef0cce 0x259414e8a6109be 0xa7626c8a5f14b6))) (q (q (w 0x58e161866f02c5 0x2fc56d826d0939 0x1bf424d89f910ce 0x19bc011857115a2) (w 0x2934315896503d6 0x1614141449d94b6 0x1274257858d0a7a 0x2f7c41b84150942)) (q (w 0x1af45148a4d0c56 0x29840118a5b0d7e 0x26f40de89650d76 0x300c09189bd0892) (w 0xa0e14e898512ca 0xa0c14ec33114bd 0x39c096428392ca 0x2594194828281cf))))) (q (q (q (q (w 0x1af42708a4c8507 0x1afc51c8a290c2a 0x29845ff866f08ca 0x1aec14e441592ca) (w 0x7ac20a849d92ca 0x296c61688d912ca 0x9b46f68a4c882b 0x2ffc51c846d0d7a)) (q (w 0x28dc17386e9097a 0x151c1c18a0f1342 0x25944de801f029a 0x158c0fd414d94c2) (w 0x14146db84d7017e 0x207451b8a99097a 0x278c1fa86431146 0x28e435e8a4d19d6))) (q (q (w 0x26f452d8bff095e 0x7ac116814d13f2 0x105409181c512ca 0x53624e8c33137a) (w 0x48c0a6802b1451 0xae4b28c03082a 0x296c55687131bbd 0x300a015c02b029b)) (q (w 0x126a0e2c965095e 0x185452681ef0cce 0x8c52d86e30d7a 0x35c2be81c512ca) (w 0x112409186bf1452 0x259435d8a610772 0x259414e814d0056 0x27e2015c9850506)))) (q (q (q (w 0x2c9c5268a290932 0x2ffc35e84530d7e 0x26144b2802111b2 0xee4530802b1246) (w 0x1aec000414d94c2 0x26f40f5cbe1038b 0x248c4c2814d031a 0x7ac4c2414d8056)) (q (w 0x116c327418d8056 0x5344d082e70d7a 0x48c06585b70612 0x8446c896516a6) (w 0xac491818d137a 0x8446c8407130a 0x26144b2818d137a 0x48a0c6c02b1246))) (q (q (w 0x34428e84490252 0x185c1fa88d90922 0x28a44fc87ff0042 0x2c9c1f283b9149a) (w 0x2dac00086bd0d7e 0x26840c68a610046 0x25944f088ad029a 0x4a60158923130a)) (q (w 0x1ffc33380d11a59 0x2c9c5268a2913f2 0x8c09486bd0d7e 0xf94491898512ca) (w 0x39a0a6ca610056 0x10e2072c04f01ca 0x2c943aa40e79afa 0x193435f805b183a)))))))) (q (q (q (q (q (q (q (w 0x44c072418d895e 0x185c5b640e58dae 0x51c07287ec83d7 0x6344fc8c1f1452) (w 0x1145bf82dd0cee 0xf9430b822909d2 0x1af452681810baa 0x3960158923130a)) (q (w 0x27e445f841f19f9 0xa2c60e84c3098a 0x1e5c43083ef1516 0x3944d08c250dd2) (w 0x7ac0fa81e905da 0x8c094801f115a 0x1b5c08989bd12ca 0x8a427480450cce))) (q (q (w 0x6042ea83e50c2e 0x248c4c286bd149a 0x33f44d440e58056 0x21841f98a8b0516) (w 0x199c61286e90f2e 0x51e20f85d50c2e 0x4b409380551b59 0x51c726418d8cee)) (q (w 0x7e40f482f30826 0x248c00f88ad03c2 0x7d41f289650046 0x8744d086e90fe2) (w 0x2fc0c6808316fe 0x26f4526818101ca 0x44c25782290d7a 0x1b5c1f2814d11b2)))) (q (q (q (w 0x4a40158923130a 0x3964b28a610046 0x151c02d88c112f9 0x48a089c22909d2) (w 0x8402541298a72 0x25940158923130a 0x297c61180e514be 0x53a025c96501ca)) (q (w 0x3962a3805b1afa 0x259446c83330389 0x51e025802b130a 0x51c01086bb145d) (w 0xac491898512ca 0x246c4de404b8096 0xf24199833c828f 0x297c0158985029b))) (q (q (w 0x5340a3414f92ca 0x51e4b2802b130a 0x5360158985038a 0x1620c0c2670245) (w 0xac4c289230042 0x1afc0a741c5829e 0x28a400780d483f7 0x27e40a7814d14c2)) (q (w 0x12c01583e5038a 0x1afc00040d583f6 0x51e0158985028e 0x1af423c8bfb1499) (w 0x534530804b07ca 0x51c5148bf711b2 0x288401580d5137a 0xae4b280d5137a))))) (q (q (q (q (w 0x26a025c06b0069 0x4ec091406b8a6a 0x35620687da8137 0x51e4b2831b0055) (w 0x1fb20a6c2170245 0x1540278087055e 0x2e8c18c88d9048e 0xc544de83171246)) (q (w 0x2c5a0a7c9650056 0x53c0f082431abe 0xf7c1ce8305041a 0x388407580ff1746) (w 0x205451b87a109f6 0xfd41a58bdd00da 0x182c7348c051c9a 0x72c51c8a4d0c2a))) (q (q (w 0xb9400f84af0d7a 0x26f40a38a5f14b6 0x236418b8923062a 0x2594011802b0632) (w 0x293400789f88047 0x297c52d86bd1692 0x236418b8923028e 0x8c01589650632)) (q (w 0x8e0a38a5f1bbe 0x30f2015c0e30245 0x8e0a38a5f0046 0x1aec036c6bf144d) (w 0xa0418483e081c7 0x53e0c98352828f 0x71602a80b719b9 0x29f462f86951469)))) (q (q (q (w 0x6fc09141fb81ae 0xcc3ed8cec837f 0xa4c6e18007005e 0xbe02d854b0c16) (w 0x1e743598a991831 0xce1fa82fd162e 0x8a10bc1f50901 0x2ec5e84229966e)) (q (w 0x2ee2ea86190046 0x2b32121c57119cd 0x99e3868e430c66 0x244a03cc41f00f1) (w 0x1aec490426d8d7e 0xa760cd8bf88507 0x2482157c3691c7d 0x3c48642ed862e))) (q (q (w 0xf9449089191226 0x26dc00789a685e7 0x7c65a433d86e2 0xc8e19189448697) (w 0xf944908ddd1231 0xee651f802286a7 0x8a1f9c7050045 0x8944dd44078e0e)) (q (w 0x102430542259292 0x307437186910c2a 0x201c33383290fc6 0x12bc5c580170ff6) (w 0x8c1f583ed0d7a 0xfae0568960802f 0x381424f80010cb1 0x26b21f6c3290046)))))) (q (q (q (q (q (w 0x2dca204ca251012 0x10562ea861b07ea 0xfd41fd83fd0801 0x11260e583e08803) (w 0x114e33b853109d9 0xc2c18682270221 0x96412d89e48223 0x15ec33886fa88b7)) (q (w 0xc6c198826888f3 0x1206307802284d3 0x1c34374857d0691 0x1ba417387568693) (w 0x5fc0914491803e 0xef61de802282ff 0x349224ec43f1339 0xda42ef89f51ba6))) (q (q (w 0x9ca1b4c5710dd2 0xbac0f181d70462 0x75e0f685d904b2 0x2ab2118ce5507d5) (w 0x2f5c3a142eb863e 0x8ac011431f8d2a 0x130e57980228457 0x66c384844307bd)) (q (w 0xa8401144438b8a 0x13662a08a748543 0x8426fc31b12f5 0x22412b867c89c7) (w 0x110c1ce89e70686 0x265c13186e902a2 0x2b4c2de818515e6 0x218443587211022)))) (q (q (q (w 0x15c428a84a919ce 0x1afc5a48a1f13de 0x1b642718a490046 0xb94086889d0792) (w 0x1bbc010897b12b6 0x95e52387130542 0x28b429b803d17a5 0x339c4338b290d2a)) (q (w 0x16ba221c95b0af2 0x2b4c2de8805030a 0x21ac68088110e56 0x30dc28a84a91ac2) (w 0x2d244cb89ef0dd2 0x1c4c4e782a10212 0x197c4ad80d70af2 0x1162221c4430cda))) (q (q (w 0x40c327805b1396 0x25ec48c854b0c9a 0xcb418a83291492 0x2b4c250895b02a2) (w 0x291c3898863101a 0x69c1028a1f0af2 0xb9c64f41039366 0x1022271c01f0dd2)) (q (w 0x381405644098792 0xf240868339144a 0x13c02544ef8046 0x7841f7881307e2) (w 0x17a4637845f0276 0x2bdc549899d176e 0x33ec41b86ad0dd2 0x289c0b384a90d32))))) (q (q (q (q (w 0x12e50f8a230c52 0x2652027c7030045 0x279416085ab01de 0x1a6c0f4843319f2) (w 0x16b42f486fd1b26 0x2a4c3f388351bba 0x208c4138a8b15ee 0x2b2c2fc84a50956)) (q (w 0x2e2c2ea8a1b083e 0x12c51c8e690c16 0x59c70387151226 0x287c4e188910dde) (w 0x288c01184ef1192 0xf240568a17003e 0x38c0278681144a 0x2d24489404b944a))) (q (q (w 0x12c4f48e0701df 0xf2405684ef1192 0x3bc4f4404b944a 0x288c02586290c56) (w 0x13bc4648a1f144a 0x2641ae404b9012 0x18a461888368133 0xdd438a866b0b96)) (q (w 0x3bc5a489e881df 0x172430588c91472 0x25540fa8e071226 0x288c01183c9144e) (w 0x12c50f8809144a 0xf24702802281df 0x1bbc0714167944a 0x3be4048a2501de)))) (q (q (q (w 0x7ac50280bf0319 0x1b8c5138ceb0e2a 0x10bc0b384af0d76 0x7d41e48a170046) (w 0x3bc50f831512ea 0x20240258a251446 0x381c593891282cf 0x27a44048a250792)) (q (w 0x743eb416782ce 0x38c0f58d6d19be 0x1c7c1d586a30d06 0x219c41c827702ce) (w 0x2da440f8adb0f0e 0x11044e18a1703ea 0x185c025866b0792 0x20245128a2301de))) (q (q (w 0x102435e8955143e 0x3be0ed81228097 0xfda0b3cc590045 0x2ccc01141db865a) (w 0x6d462142c19c8a 0x16c3a18dc11746 0x8a1aec4e9085e 0xcac5a34375956e)) (q (w 0xca430443ab8792 0x102604c802287e3 0x110609f8433810e 0x5dc05581450861) (w 0x15416a81bb0492 0x2ae09d84f500ce 0x2ccc04c8a8f086d 0xeac1f880ab0046))))))) (q (q (q (q (q (q (w 0xdb41ab83c919aa 0x2661b7812306e2 0x11041b781230582 0xdbc091836d06ae) (w 0xf3a055c3591af2 0x4ec1ab86bb03b6 0x2ac5e7845f0376 0xd641b781230132)) (q (w 0x1aec4e8413b86da 0x162c09d859b03b6 0x2ac5e781bb00ce 0xd641b781230132) (w 0x1062055c02306da 0x2640558bf703b6 0x2ae2858be88133 0x1a6c09dc68107e5))) (q (q (w 0x16bc0b88c2a8583 0x1d843a8880304ba 0xd0c2ac81390eca 0x293c0d083cb068a) (w 0x14543e785bd0356 0x15c437482e70952 0x2ca443084e30e42 0x38fc435881110ce)) (q (w 0xc544c141398132 0x68618a896e82e3 0x25243c0831b0899 0xb5602589ac8357) (w 0x195204ec09d1cb1 0x81c5754359807e 0xdbe707802286db 0x283a00dc08b0035)))) (q (q (q (w 0x7c4578408b8a8e 0x6ae0ed81aa83e3 0x9321b8c505198d 0xd7c3cb424d8cd6) (w 0xd1e38c834686bf 0xa2164c6290591 0x142406640298042 0x5f6282817c819b)) (q (w 0x1e21d5c6350859 0x1b3c14740798d9e 0xd0630b8340851f 0x10d202bc057014d) (w 0x1b9c00c40a78c36 0x74e38c81d28033 0x1f7a0b7c45d02dd 0xecc01143cb8d66))) (q (q (w 0xeb61d680228767 0x8a1e2c3c50045 0xed401143c38786 0xede1db8022876b) (w 0x48a011c3c10045 0x504091416982d2 0x50e0a181228283 0x48a09ec13d0245)) (q (w 0x594091413f827e 0x5160a2812282cb 0x48a06ec0dd0245 0xe0c09143918722) (w 0xe2e1c581228707 0x48a0dec1bd0245 0x70409141bb8376 0x5ce0b981228383))))) (q (q (q (q (w 0x48a070c0e10245 0x6c4091406780ce 0x6be0d781228363 0x48a1e0c5850245) (w 0x6cc09143cf8a7a 0xa1614281228367 0x48a0bdc17b0245 0x5dc091417982f2)) (q (w 0x5260a881488247 0x98a039c15100e5 0x5440e4417782a2 0x726340804e82a3) (w 0xfc63f282638d32 0x1324112441990ae 0x1aac4d3442d8dde 0xcc451e849f120e))) (q (q (w 0x199c37e88671582 0x25244d9837d136e 0xb5436284e50252 0x316c2b18549085a) (w 0x21c0c88406885b 0xb5424284b50b22 0x1b7c51e8507134e 0x1b2c2508c5b0832)) (q (w 0x26bc3138667085a 0x39546234191936e 0x25a220cc94918b6 0xc6c4d389070226) (w 0x25242fb8331093e 0x1e7a089c6c505aa 0x5b41248439078a 0xc6c33b890712d2)))) (q (q (q (w 0x252462d849f0f02 0x21a124c6c505aa 0x6ce2c8858f0366 0x2a4c20c866f0491) (w 0x6444d9811310a2 0x44e4d786cb136e 0x101a0c8c13f0331 0xf0c0434249878a)) (q (w 0x20aa216c79f0833 0x24a2218c0e101ba 0x1f54125843b04b2 0xe7440e80c90f52) (w 0x2abc2e68db71546 0x25241fa81f50cd6 0x1b044c389b3072e 0x26ec1ab838b025e))) (q (q (w 0x26dc089817f02f2 0x268c44484a10a8a 0x224280822d021a 0x26e430a806900fa) (w 0x211c20341138dc2 0x1af44d9424b809e 0x12f431884f084b3 0x7f4101882a8717)) (q (w 0xe5e0dd80868407 0x1b8a21acb4900b1 0x373a01ec495007a 0x26cc4db803d001e) (w 0x10de21a89a70d7a 0x26bc2148d070ca1 0x25244db80d1086e 0x1af44d98435134e)))))) (q (q (q (q (q (w 0xdc46088660886f 0x10a46e786670ca2 0x10dc45e844d09d2 0x26cc11689b712d2) (w 0x10de21a89a70d7a 0x3cc10984ab06b5 0xdc4330841501e2 0x3c628280a7083e)) (q (w 0x3c33384af063a 0xc6445e86bb1376 0x26dc4d18889135e 0x269c35e89b31292) (w 0x2262079c437086a 0x7d42098439043e 0x1254371421383c2 0x182c35d89bb001e))) (q (q (w 0x26cc21a89a7136e 0x3ce12580f30d7a 0xc76483832f1291 0x11c417435b81e6) (w 0x2fc2b1812d0b1a 0x12f42828bd109ae 0x2a646d588a3135e 0xfd45ec881d0faa)) (q (w 0x12bc371846d134e 0x25240f784e1037e 0x18ac35d89bb0cce 0x22f40798907136e) (w 0x33ac371437186b6 0xd6c45e84af0bbe 0x4b2209c0f306e2 0x88a028c05101c2)))) (q (q (q (w 0x3f465b882b0786 0x114227844b01f2 0x88e27e812d024e 0xc2c0b481dd06a9) (w 0x205c4c383bd055a 0x1b8c0288223017e 0x207c55c84131b56 0x13840df83711736)) (q (w 0x18ac35d89bb0cce 0x241c4a481ef136e 0xd6c45e84af01e6 0x345428184ea83bb) (w 0x1a8c14c89af0596 0x128420e84270d66 0x287422b8dd51902 0xfbc1fd8adb0fca))) (q (q (w 0xaa45a1886710d2 0x18ac00f89a31112 0x199c1ad88bd0a96 0x11942b886f50fce) (w 0x241c4a481ef03ba 0x88e23689b701e6 0x13ac41985a90e61 0x26bc34482cb0a06)) (q (w 0x109c34c86a30532 0x287422b84a1083a 0x152c315801f1112 0x1bd43f3835b117a) (w 0x11b40ee84650ae2 0x2b6c41c86e50d5e 0x199c11186ad1baa 0x3cc483894903de))))) (q (q (q (q (w 0x29d44d74223936e 0xab2154c4d70a06 0xcf46e742cb877a 0x1e0a19ec1dd1292) (w 0x25a415c83bd18ee 0x241c1f78223062e 0x26ec1cd835701e6 0xd6c45e86bb19aa)) (q (w 0xaa2111c949067a 0x2a641118b430d5e 0x26ec23285710dea 0x25240f789b70d76) (w 0x152c0ee80f3120e 0x88e19e835b117a 0x373c1ab82cb1749 0x88c07989071b56))) (q (q (w 0x90c40d8b9a8447 0x26dc35d89bb0cce 0x77407989071292 0x354c4d742a98446) (w 0x222c27e89e50f8a 0x32040f183fb09a6 0x3640648adb1ba2 0x2a643f386c7017e)) (q (w 0x1bd424d88670a96 0x15c43338243134e 0x268c444800f08ca 0x7bc4db862b003e) (w 0x22f407989071292 0xaa411181dd06b6 0x83a079c2591b9e 0x1afc16a41dd897a)))) (q (q (q (w 0x1a62079c0f3041f 0xef41f942238276 0xd32154c68104b3 0xac61de82590562) (w 0xae6015812909cd 0xb2e2bc84a9180d 0x2fd42f882f91291 0x146c333862d15ee)) (q (w 0xcf61fa80f31372 0xd3636f801f1291 0x18b428d833d10a2 0x26cc07989b90e1a) (w 0x3cc1a689b8867b 0x3f408c8420869b 0x26cc0768ca08233 0x21dc05f86c51bae))) (q (q (w 0x1b0c4dd435b9292 0xef44c389b704ce 0x2af410c86cb0616 0xbfc116844d0a22) (w 0x1e62133c0f31372 0x99c4d389b706b6 0x4641874267957a 0x86655e821904ce)) (q (w 0x2d02133c1bd07c1 0x7d406b8bd506f2 0x11446d48458861f 0x247c21e83ea86b7) (w 0x2404192894486e3 0xd841f5441398fe 0x282c36f4415933a 0x10de0ed8696886b))))))))) (q (q (q (q (q (q (q (q (w 0x11061db83b5010d 0x1102225cc3f1375 0xfd4238444f80aa 0x267c0b0898288a3) (w 0xb8a22bc2e705ca 0x35403540f581ea 0x11761d983de81ab 0x248222fc48107e5)) (q (w 0x258c01084718662 0x12561988962890b 0x122c23f802504e1 0x18a44fa402580ca) (w 0x19672583591492 0x10b2138c13b01d1 0x11fe0968d7b0376 0x47e08f81bb1611))) (q (q (w 0x127a245c3b307e5 0x19c04341ab8356 0x3bc09f834e894b 0x442269c0230957) (w 0x4460dd80870786 0xc2a272c38f0615 0xef418644e78786 0x13be16f844089d7)) (q (w 0x29b227ac1cd1a5d 0xa361ec83db051a 0xf84117c22f0881 0x70417882f489ef) (w 0x25ea17ac38d0362 0x4fc04344f986ea 0x245c14644fb9bd6 0xc6c27c438d871a)))) (q (q (q (w 0x1bbc58c84f992b6 0x142618d8a4889ff 0x101a289c4c31339 0x160c047451d8882) (w 0x1496340848a811f 0x149434e45278d36 0xc2618482a08a57 0x25ea297c44107bd)) (q (w 0xca448c4539862a 0x14f63478aae8a77 0x26cc0ed86bb1491 0xc544ad44ff89fe) (w 0x53426584f68a7f 0x4a42c844f7880e 0x5a249c4930a87 0x15407080dd0842))) (q (q (w 0x5e04384af031a 0x25ec1e283c30a76 0x233c27f8a4b062a 0xfca29dc95b0656) (w 0x25ec371830b175a 0x12bc025853b062a 0x150c4ad832b119e 0xcac46781bf095e)) (q (w 0x29244ad84f71366 0x256c1d984de89ef 0x53414684f71366 0x98427b428d9366) (w 0x37ec07087fa89bf 0xa3626f828c89ef 0x6f41f0822f07b5 0xeea26fc14d045f))))) (q (q (q (q (w 0x165416d802504ca 0x5fc09181450282 0x1194525402580ce 0xa84467406789fe) (w 0xbd44bd89730632 0x5064d9814d12b6 0x92132c14d05e9 0x13dc3cf84390376)) (q (w 0x3bc16e83bd0956 0xcac467828d09fe 0xc544bd83291232 0x11fa012c14112b6) (w 0x2fc16dc54b00b6 0x1ba409c8c2b13de 0x22740258025132e 0xa3403384ff1496))) (q (q (w 0xc544bd80690132 0x2464008832b119e 0x76c524895b0652 0x3bc15840258282) (w 0x292435f80248097 0x1642012c14103b6 0xe0c1ed413982e6 0xa362658141875a)) (q (w 0x4b44e282450a5d 0x95c2578a390272 0x292446781bd0542 0x25cc18d83191366) (w 0x292c012837b062a 0x4e64bd895b09fe 0x1e2150c4af0b21 0x13ac18580eb041a)))) (q (q (q (w 0x1ba46044079877a 0xf7c1c182bb132e 0x292c012837b000a 0x1609c895b09fe) (w 0x76216ec2df07ad 0x284675858d02e6 0xaac04386050152 0x122c22283db0616)) (q (w 0x1b8c0de845d0766 0x233c09c80a1895e 0x292419489b3065e 0x9448c895b0662) (w 0x2564311852683b3 0x21a43f2816313de 0xb0c0ec80670486 0x1afc52386d9143e))) (q (q (w 0xcbc4d98a49119e 0xdec48c83290662 0x256c27f8a4b004a 0x20d45cc41638272) (w 0x11ba0ecc2a900f2 0x14140ec89970dd2 0x1b8c4f787ff0c2a 0x1b6438a8393164e)) (q (w 0x12bc35f8011143e 0x233c5248069037e 0xdd44d9889b03b6 0x13fc525802506f6) (w 0x7660b1813912b6 0xaae3748079132d 0x18844ff8c09106a 0x27bc254850b0ffe)))))) (q (q (q (q (q (w 0x764033895b06f6 0x4e444d88cf00d2 0xe4c27f8a4b0db2 0x26cc0ed8a490022) (w 0xf3216fc02502c6 0x12f405f8ae51126 0x287c23f85710a06 0xb7c2a586bf00b6)) (q (w 0x233c52480690db2 0xdec4d9889b03b6 0x256c27f8a4b004a 0x76403381630272) (w 0x14406829c85bf 0x12a431085711b2a 0x1ffc50f82910a46 0x4435f89ef0db2))) (q (q (w 0xecc52488cf00b2 0x256c16f84f90042 0x4e401284ff1496 0x160ec806702c6) (w 0x9648c8df912b5 0x33ac02786031715 0x219428e41399472 0x25cc1ba802482c7)) (q (w 0x7440758104804b 0x2ed4305841f1772 0x1fa456c84af1472 0xc643d38505119e) (w 0x35c4f7803d145a 0x1afc50f8b270afa 0x13fc525801f0a7e 0x1424012800512b6)))) (q (q (q (w 0x1fa20ecc97b12b6 0x1e9c2828d610556 0x26cc102871500d2 0x13fc525857d06fa) (w 0x144ad8a1f01ae 0x27bc3ff83750c42 0x9400886bf164e 0x98452441d983b2)) (q (w 0x26ca130c1d9040b 0x764524826109f2 0x9861de830a83b3 0x265a148c109132d) (w 0x2a4c31080790982 0x2ac405880d0ffe 0xc544bd80690a16 0x292c2bc806713de))) (q (q (w 0x140ec81a709fe 0xcac46780250022 0x14e2055c95b1366 0x35c081850300d2) (w 0xdf405586bf143e 0x76427f8a4b000a 0x26cc19588cf004a 0x2ae4d9820512b6)) (q (w 0x1afc12b8443143d 0x292c4ad800506fa 0x292400881d909fe 0x40e01280ab09f2) (w 0x2a4c1ec84c10521 0xecc36c880d0502 0x27bc4bd80cf17f2 0x233c02c81a30632))))) (q (q (q (q (w 0x13e452480110206 0x19c4ad837d0156 0x292c00281d90af2 0xf92002c02509fe) (w 0x960028dd30946 0x134c20484a502fd 0x2bdc5498cc480cf 0x3cc4dc40ab90a2)) (q (w 0x27d435d89f681e7 0x7660df85908207 0xfda102c40f11ad 0x1e0412bc0f30652) (w 0x1e0c1708da48523 0x49c27e80fd122a 0xfac6d886c7025a 0x241c19b83e50e2a))) (q (q (w 0xf041e78910853b 0xa8448f42ab920e 0x36c40df82ab066e 0xa44483833707d6) (w 0x164425c84068543 0x3406142ab809e 0xd52006c67307ea 0x21a061c3bd09ca)) (q (w 0x101c0498481078a 0x141400642df809e 0x2c3b5400d897a 0x151c2408677010e) (w 0xad615a83f28017 0xbd636186bf14b9 0x24141de82a91701 0x7a40fc83cb0922)))) (q (q (q (w 0x225c2708c450baa 0x240c64d86e30c2a 0x2a2c18a8b2915b6 0x1c5472b886110ce) (w 0x21e448488550afa 0x12bc002801f07ca 0x2b406b832b1166 0xa4448382a10506)) (q (w 0x37f448f420f841e 0x39a107c291041e 0x269c0b6854700b6 0x39e079833d0e1a) (w 0x17a417786f119e9 0x12f400f8c1f1a46 0x39c4db416d87ea 0x252421b849f037e))) (q (q (w 0x39e16a80f3041e 0x26dc150c70d05f5 0x141c20b8a7d10a2 0x3cc4a481ab01ae) (w 0x1416a80e70afa 0x1b2c366844c81cf 0x87427342ef81e6 0x1f4041842c843b)) (q (w 0x10dc03ec219031a 0x39c079820f0a32 0x3cc4a4849f1292 0x5fc1108d8a8107) (w 0x12042a3809d078e 0x16442c98145032a 0x1584125804f080e 0xe8c0df87010cf6))))))) (q (q (q (q (q (q (w 0x108441540e7850a 0xf1404380550732 0x2cb402784070902 0x35c07980bb0442) (w 0x8a205dc94901ce 0x2ec4d384070126 0x127c0d5820f000a 0x26ec4a480f3086e)) (q (w 0x1b0c16a40bb8106 0x20c4dd80bb01cf 0x2ee19e89b68107 0xf1c0a2c1971939) (w 0x13c20382b71a8e 0x2ee05d89a6832b 0xee40ca419785aa 0x65610781970126))) (q (q (w 0x16343cc84b50831 0x1d546be82250862 0x16c2a380f3037e 0x65c10b8948832f) (w 0x65403485070176 0x1bbc16a820f01e6 0x252205dc0050106 0x3cc0cac9690636)) (q (w 0x21c0898de2832f 0xf141e1809d01d2 0x101c2c885930d02 0x2fc06c8a8b009e) (w 0x7d40c38db7102a 0xbbc1d181bf1292 0xfd401f8627045a 0x13a407982d5134e)))) (q (q (q (w 0x7d461040e980d2 0x1a407489490227 0x20c16a89a7032e 0x83c05d89bb007e) (w 0xe8c0ec40e9800a 0x3a42a380bb1376 0x3b41de8ca88177 0x2ec06b82df080e)) (q (w 0x3a4002803f0106 0x252416a820f032e 0x2ee31383588107 0x65a074c31b01e5) (w 0x83c041851900fa 0x1f462488bc80fb 0x20e1e287f480fb 0xec42be86a90869))) (q (q (w 0x25da0c3c37f0a3e 0x6820cbc3eb062a 0x2d2406f871505c2 0xfac0cb85e3095e) (w 0xfac0b8803f037e 0xc545ee896e81bf 0x1c5437e886715b6 0x5c404c857d0cce)) (q (w 0x2d2451c860b01be 0x37e1f585e30022 0x3be07784d30865 0x9c206fc1db01bd) (w 0x218412383071516 0x7ac0f080171cae 0x1ffc00887150cce 0x2b404c801f1692))))) (q (q (q (q (w 0x63405f8a390c2a 0x21c08280550872 0x4257821d0492 0x77c0814017845a) (w 0x10e40438055002e 0x8740c680bf0492 0x42578b490ffe 0x76c00bc069045a)) (q (w 0x189c3338434820b 0x19dc072806882e3 0xb5408280de81cb 0x205403c899c81bf) (w 0xfd42828bdd06be 0x2c9c23987ff0c52 0x8b400088d30cce 0x22ea03ccbf7040a))) (q (q (w 0x21445498c2502ce 0x141c5fb82a10cce 0x196403c803f0e22 0x2fdc06f820507ba) (w 0x76c70d407985aa 0x1e427480690352 0x37e002820f00fa 0x76c5fb803d11a9)) (q (w 0x1f4002820f00f2 0x29c4b7407981be 0x28e4305831512ee 0x37e0fa85e31692) (w 0x16c2a38d431939 0x83c06f83ea820b 0x1bea06fc07d000a 0x1c540f5416799c6)))) (q (q (q (w 0x63405380bf0206 0xe9c3ff821d03ea 0x442578b49015a 0x1406f80690002) (w 0x37e03e820f045a 0x309a081c32d0645 0x1c4431683f50156 0xbec07282328157)) (q (w 0x87403486cb0a0e 0x1a436580ab007e 0x83c00287110206 0x112a055c0df00fa) (w 0x83c06f80ab0092 0x6a470d404980fa 0x12410784e900d2 0x40a055c2d500f2))) (q (q (w 0x83c02484e900d2 0x1e416a80ab00fa 0x1241f688b68093 0x802024c07d17ee) (w 0x2fdc20780170d76 0x1e61908944802f 0xb5400281db002d 0x5e107804900fa)) (q (w 0x260418a86ef1ae9 0x2ae35d822d0002 0x37e107804900fa 0x13c0058b030289) (w 0x30e2005c6bb080e 0xbec42b87e50392 0x103c19084750a0e 0x1f438d82d517ee)))))) (q (q (q (q (q (w 0x1406f8627002e 0x5e1078049007e 0x5c274806900f1 0x12420780df065a) (w 0x5e03e820f17ee 0x8b435f80011c35 0x85200bc017041e 0x76c00b40498d7e)) (q (w 0xc5c48f401780fa 0x1e626f8016809f 0x1e403ec3171165 0x99445c407987d6) (w 0x1e600b807909be 0x1e206fc52d02c5 0x2a82072c2ff1592 0x1e407283eb04ca))) (q (q (w 0x9944c14079802e 0x40e4e0816c81cb 0x364064856b0af6 0x36dc282800d1852) (w 0x21e41f28915112e 0x19cc1bd81f5062e 0x267467587ab0dd2 0x1f409c828d1472)) (q (w 0x141f58017004a 0x1bec2668912801b 0x2ae443383171b46 0x205440f8adb0516) (w 0x22044ce85eb0dd2 0x5c4ac828d0baa 0xdec17281f5003e 0x1f4002867307d6)))) (q (q (q (w 0x1e417683eb001a 0x13c1f5831907d6 0x1d44f6400d87d6 0x13442b589790516) (w 0x11e437d80d9099a 0x1e1c54c88671b46 0x207456d84e31572 0xfd47058815103e)) (q (w 0x19cc1bd81f5003e 0x1d637482e70586 0x1d446180a112dd 0x5c002828d133a) (w 0x234c050897e80fb 0x2844c14139802e 0x25d20a2c017040a 0x58e00b88c90142))) (q (q (w 0x5c45980a11205 0x20540c787d08143 0x2e6c07682e70dd2 0xa34236899d0baa) (w 0x28403e84970dc6 0x4e40a2837b02c6 0x3403c8017000a 0xfaa03ec3eb003e)) (q (w 0x225a050c07d065e 0x125c4ce86e301da 0x34424c890d051a 0x284490891307ca) (w 0x1e400b800500fa 0x1d452b407d87d6 0xa344ce800513ea 0x11402b4075802e))))) (q (q (q (q (w 0xa9c1d080870086 0xc3418580fd01f2 0x1d406f854700a2 0x289448f84cb08ba) (w 0x260411b80170766 0x1e41f5807d14ba 0x132c249800d801a 0x111c0134043802e)) (q (w 0xae42c68a9d08fa 0x4a426585190056 0xfac0218237004f 0xfaa006c00d002e) (w 0x27c5114043862e 0x225c1e58b5480af 0x2ca456d8c9b188a 0x7e443088671516))) (q (q (w 0x1ba454d8ae903d2 0x10fc51c899d0c2a 0x35c2be83e5003e 0x1d418c88b280eb) (w 0x242443c891310aa 0x5c00282e50086 0x199c270407587d6 0x234a03cc1ef0c56)) (q (w 0x90203ec079013e 0xfac04fcc9900f2 0x37e1ba89028143 0x5c00280750142) (w 0x2861ba898280eb 0x5c03a80f985da 0x28e203ac3eb001a 0x244c45984e10c2a)))) (q (q (q (w 0x1433981f5062e 0x27c06f41298632 0x3400b80050252 0x5a03ac07507d6) (w 0x1d61f5807501f2 0x141f5807914ad 0x1d452e8a25123e 0xfaa006c6bf001a)) (q (w 0x3400b8c8b009e 0x1d615d82c0801b 0x27e17f84130019 0x340a094c3b30825) (w 0x251c15d86e90276 0xe3421f845d06ae 0x1c3433383310826 0x4a464c81cb0c5e))) (q (q (w 0x32f40068017000a 0xbc209cc09f001a 0xecc1ef814598ee 0x4e410289830396) (w 0x4e604f801701be 0x58e0068129002d 0x1a9c04589511091 0x1ba461484b7129e)) (q (w 0xf6c4aa8357128e 0x1c344a28027051a 0x72c04f800d0662 0x1409c81ed002e) (w 0x9e0068e0302c6 0xb0c20188370581 0x326431786730e1a 0x340028163004e)))))))) (q (q (q (q (q (q (w 0x37c00b8139013e 0x3465e809f002e 0x9e00b809f0142 0x22e013833b0019) (w 0x5c1ba83271205 0x36013800d0116 0x2c9c46485051185 0x14040e288d50d7e)) (q (w 0x11444fa4027839a 0x12bc51289d9114a 0x22e08281c50a32 0x14040e280271195) (w 0x12644b74027839a 0x2c9c23d83eb0632 0x12bc0e2409f8d7e 0x31b400940a1839a))) (q (q (w 0x164c3d484b3068a 0x59c1f585631546 0x22e425e83f505d2 0x9c46588c91186) (w 0x2c9c00886670d7e 0x2841b286e9039a 0x3340a64013807a 0x1afc6e6847b013e)) (q (w 0x4c01e80110cce 0x267427a86e906ca 0x101c1ce83ad0882 0x3524159401386ea) (w 0x28945a7852902ee 0x2ca456d8c9b18ce 0x158c0b986fb10ce 0x163c05f803f1bee)))) (q (q (q (w 0x1ba41da853108a6 0xd5c02a83ad133a 0x27d41db8ba30892 0x3400984410126) (w 0x40a04fc005002e 0x36dc61480d90192 0x15ac2bd803f00ca 0x19cc1f5816703ea)) (q (w 0x267437488a5029a 0x12f41ab8017075a 0x33600289f507ea 0x2894066808b07d5) (w 0x28cc01381c50a32 0x23542248093013e 0x8b400280130002 0x73400683b71746))) (q (q (w 0x5c1d6899d0882 0x4c0008af0804f 0x1400b8027045a 0x11a2009c407001a) (w 0x9e1ed83d90372 0x232c23a831b12ad 0x24e52089668117 0xc6c646826912ea)) (q (w 0x253c5208954813f 0x71428c809f128e 0x73436b8235020a 0x27e27a814d1926) (w 0x1dc066c31b12e9 0x2554288834881bf 0x37c4ab8947129e 0x1b5c01f80650e1a))))) (q (q (q (q (w 0x41411a40df9926 0x14640e241038dae 0x5cc0d94139839a 0x13d411a853108a6) (w 0x4c01f86d7013e 0xedc1da83b3075a 0x27e00b8441001a 0x40c06f81390469)) (q (w 0x21a206fc1cd0dae 0x158c25086fd07e2 0x8d201bc58f006e 0x13d41ab80370a62) (w 0x1c34313866701be 0x1b5c0068005007e 0xedc1d983ad0026 0x27c00b8441039a))) (q (q (w 0xde65489468027 0xeb4006817709e9 0x27c00980170882 0x2842434013880e) (w 0x297401e83b30882 0xf7c0e58486813f 0xc6446b40a18502 0x2b3c03d81d107d6)) (q (w 0x1ee52e8b270996 0x28403d811307d5 0x1afc51380111306 0xf451a8b2713ee) (w 0x38041ba809f14ba 0x1400b800d0026 0xa42468072801b 0x4e0e685b10b26)))) (q (q (q (w 0x3600b83750019 0xa636b80bb0009 0xdc201ec6bb0019 0x5c1d9803d0826) (w 0x9e01383f2807b 0x1ce29886ff0555 0x9a01ec03d080d 0x27d2013c4f50882)) (q (w 0x1e6c53f85cd0016 0xfc06b815301da 0xe22005c1f50d76 0x2c512807b8a32) (w 0x72c0a386bb12c2 0x18c0138391006e 0x44c4b7400b881e 0x414045831b12ea))) (q (q (w 0xfc03981cb0042 0x9c1c881cb028e 0x2e1db800b081e 0x72c0e285450025) (w 0x2e457e40738042 0x2aec2b081490326 0x51c03980130966 0x8403183910396)) (q (w 0x9c22083b7081e 0x14006803d0016 0x2d5c55d4013802e 0x2c009808f0a62) (w 0x5c01e840f0396 0x1ec203800d000a 0x3400b840f0396 0x2c35d8af08017)))))) (q (q (q (q (w 0x2e00b800d06ea 0x95a006c17501e5 0x281a009c00d066e 0x21405f829d0786) (w 0x2c2b8800506a6 0x5e4908855015a 0x2f2c04183c302a9 0x984113829c804f)) (q (w 0xd4c00b80bf179e 0x140c25e8893182e 0x2ca456d8027122a 0x18242a5824310ce) (w 0x2b41f282f310aa 0x22cc00085710e2e 0x3419b80131242 0xb5400580050d8e))) (q (q (w 0xf60dd80ee802f 0xdbc01e86951229 0x11dc0f4831080e7 0x17544408ddd06be) (w 0x6bc088407b800a 0x20e43989150d2a 0x2da403d8073179d 0x2a2c5948adb0106)) (q (w 0x2154121886110ce 0xfac30483e505e6 0x2424005800503b6 0x22cc363892110f2) (w 0xb5400b8013120e 0x1ce35f88d4802f 0x4c00b86bf123d 0xf42fe80ee8027)))) (w 0x2f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136351723749416),(1,2251609940123707495251472887627780),(2,1867876),(4,240186664894157129163659837469),(5,1867872),(6,12886278208),(7,4612194980717128228937),(8,16711491696),(9,9298185939429046026264),(10,66526963769397),(11,65289410692564859564163100),(12,2535593386950343254033372371443762),(13,1207009233309114377),(15,974901),(16,106115154387097),(17,12819325087),(18,125357748715625),(19,968384433085481113),(20,15301812329),(21,117108257234972),(22,116561655931021),(23,5050884552722417912172619294883885),(25,17282012686477014447850929587883376660),(27,1523770),(28,12618536781614682906631),(29,13208400238713586335751),(30,842261651272335388),(31,1384560),(32,1117020815994978407),(33,8053514281),(34,14362927207),(36,117106041864232),(37,842273742544797724),(38,8449514115398290841644),(39,1116985074618130485),(40,7969898751338826735644),(41,65289927282490106413359206),(43,64078713683755433613238301),(44,136902687924376),(48,614087174751281763766183862375),(49,1139516821147558041),(50,136354744303721),(51,66497856896837420581224476),(52,100616656592982),(53,7933005268139209949286),(54,138555176222804),(55,32519783070739305150512144114379777160194314780676),(56,918813498284212269),(57,117108189888536),(58,111228185964501404075524200),(59,3914923525599806564439251615129644),(60,37783101282028115233939485),(62,2535598336594400474280815447220248),(63,869298094726373545),(64,130857454583910),(66,38690238400107759884599316),(67,11678236816),(72,111225898279995991998603281),(73,30908242610068742830359638696058601517),(74,4103511359879074951480686716821763452901244934),(75,8560194582591139094669),(76,4362575925),(77,102815276302364),(78,14027391117),(83,616540384777203827046689087524),(85,139099563294785),(86,2039860),(87,2096544452537557699698179626675299484103860335472285892612),(90,103367622126013630464122899),(91,972865490711109768),(94,1121496923871846502),(96,703177749821822151431014260755),(97,102816619380781),(99,12544200349672429297683),(102,954863184681533493),(103,309519165960682791220285775897),(106,8449577170191120539750),(109,1703885825068828578298268649308164),(110,84122639949852),(112,84122639835164),(113,16711123028),(114,9298028276051041681436),(115,16980115540),(116,105557411684405),(118,34155954888288459867660308),(120,22746325391795440772760733902655088439395726303238),(121,12885884992),(122,574464933872088021575065084006),(124,1135013220244750389),(128,7933005281335362920566),(131,8449509606301105332326),(132,106115557187628),(133,963870386419851410),(135,1135007172930797621),(139,7121289991998452072551),(140,55314591981037060606828588),(141,1135012671898730541),(142,824251650809536564),(143,977381735259119644),(145,6936696432327499284508),(148,106115691249785),(157,1556591),(158,87421577486364),(159,102815008776220),(160,106115422748700),(161,120406926319644),(162,7121298996998280781868),(165,316949224232528779857931640873),(166,106115556016156),(167,7896053243094186147991),(168,1135012671897575453),(171,108203214755541699262930991),(175,174245343505418382651024761295963741978660),(176,869297544702009446),(178,103914654621724),(180,103914251919388),(181,8154023897059201384501),(183,427412432494233002523461965661257422913540),(184,2596457950851595143240190339514428),(187,1135011022428807197),(188,8117288053044910587932),(189,8117414157133414563868),(190,279805582445007700717958987849),(191,8117414157133011845148),(192,869297544702009372),(193,106390194929469984315006999),(195,2596457950851226167817520254525465),(196,484580037182980160625620989160150578380806),(197,846811137682981929225374326869),(200,7010605009111549657116),(201,117659959255191),(202,105565331071040),(206,703177749821822150881258446868),(215,88521357598748),(216,106113677910044),(219,111229993745420627611582568),(222,106113677860892),(224,106113677795356),(225,279804977834523939713377796104),(226,65289890285401574774874257),(229,106113677860960),(231,10201079860),(233,500915750973237376465208421054021623857158),(234,864774699459543093),(235,68628616563011850228200275941207121955),(237,991297),(238,12544222869869724082244),(241,13134568226422339739683),(245,2596457948433190047622982569066516),(248,110513133649945),(253,69291120977385886115492917314985566237),(254,92919806844972),(257,7084310923361001144364),(260,10201276468),(261,107598382910851808959569965),(265,574455261174155399752902418469),(266,136347495350312),(269,92919941062758),(270,12282355881),(271,96218610196582),(272,100616656707686),(273,111228185743816775661584464),(277,15973490875),(279,869298092443533340),(280,14020102025499093336123),(282,16644489368),(283,136350717378613),(284,139098421903384),(285,6752296553832225243180),(286,1116976278525091880),(289,114852565058374337016012860),(293,103),(294,107598862566730122054246445),(298,911162558709718157058575278097),(300,15973441719),(303,9150616477794412150904),(304,12550856870),(305,13577380161132188991568),(306,106115153362972),(307,869298093987930140),(308,7379566908332663439413),(309,933439434455683986144513785876),(310,136900472635432),(316,279804977834492407918379835437),(317,855786745417121836),(318,279804977834492407918379835421),(319,8707655929794820931628),(320,106114751733804),(321,136900472963112),(322,139100904849436),(323,765085634516765142389776416804),(324,138554371571757),(327,1022569605905550898165438816306),(328,1572905),(329,70126110045672555966136365),(331,108203214755541699262816303),(332,111225898279994892218925103),(333,1139532214645030940),(335,139101174423721),(337,126941269622481847776002086),(338,11585001168741595570202),(340,12550856815),(342,7010609527556194762855),(343,114852675792875926682296365),(344,103366643867751),(346,12752117927),(356,111225787599526601201098800),(357,21270183513564994954066971069170130973),(358,111225344855152483302383633),(360,15495773987504701005869),(361,316950433453496299666459287597),(362,14228652116),(364,7121285486197787639852),(365,75263048686379948175425564),(366,7121298999746523037841),(369,106114550341785),(373,74960522106099005740032097),(375,864775249081139240),(376,106114751643692),(377,76170739305892333002432552),(378,14295203960),(381,113643749955255696165109847),(388,1139516819939467308),(391,250093207523047754730945486877),(392,487303126885849986572636982142785829486598),(393,1139516820878991404),(398,105564391079961),(399,6896556577464458072935522265112605),(401,12886392884),(411,11275280449),(416,316946806270209086155781414948),(419,13872496543863264780361),(420,2535600817613446976234896474202141),(421,12214804599),(422,13872816304933762170944),(429,574473094970082798742581878982),(430,574469165407681139150396006520),(436,41210124660774403716715514705358463017),(438,1062975419631083653),(440,136351657033848),(442,1581239),(443,3925393980336700700826416549200602077265043488),(448,309521584181328978790801023024),(449,106115557187612),(451,7121298999746523037740),(453,465525886129805328843679251686979050586128),(455,11476983853),(456,139101174472732),(458,1044928032014377004),(459,783714856452956188),(461,1135012663307706413),(463,1044961022464073892),(467,138542827675693),(468,6715376041886810030124),(469,911160443089542840855797538857),(470,12953575611),(471,124825944788752548711850034),(473,12953575607),(475,12953575583),(478,12819325111),(479,125905424130092),(480,121510732496924),(482,12819292319),(485,3991987215448883050388356179430819170743271428),(486,21270183461566677158022136442858536980),(487,121509792972828),(488,1135007171857055797),(497,99139296414992465398530115),(498,917544),(499,614076596908542469906945982536),(501,983092),(502,105563317346357),(505,1949886),(511,11953868503918762827780),(512,4605269960899894220033884055410376224876412934),(514,130857454321766),(515,190),(516,103366643802156),(517,111229993889535815687438384),(520,2596448046424401973994289273085988),(521,12215189625),(522,102262634946605),(523,12544330956260780974100),(525,139100503080984),(529,179227241021511),(530,2109620692289971016173861495947309),(531,118210990497894),(532,14362935495),(533,100067035111527),(536,7084279391566741110812),(538,2596457950851595120723841470103612),(539,105565331071029),(540,97318121750572),(542,136351656091689),(543,106115422691372),(544,12953575568),(546,97318054649901),(548,869298093987930208),(550,7084238822330750910504),(551,869299742785609865),(555,76169447840110603485487155),(557,1825605051164074658084740332044292),(559,12752117862),(560,138542559223853),(561,288260065650212871),(562,8658067553),(564,131403519107230),(565,7516643381),(568,1134999473396588597),(569,109961363914817),(570,963863239258193974),(571,309514632082976828491880161333),(573,116560447045657),(575,65288746528713412728389660),(576,16040452198),(578,9298028308493279133817),(580,484579372508125134325294681740415988711428),(581,15973490871),(586,138546787590185),(589,2535568626940742411780187117355028),(590,869278848775569452),(591,105563317805109),(594,783713206043770908),(600,963879733946556583),(601,114912723607648),(605,114912656490593),(607,113643749955258444944253001),(609,1581243),(611,1825629815405912092242252031639556),(613,106113677393948),(615,11693407061299534870681953027767661169450737238037),(620,968391031363149926),(621,99136086636484344456749124),(622,113643749955258445145579593),(623,106113140097052),(624,309517654655852341339250524189),(625,1860055370077528117),(630,65289927142860925175013524),(631,106115691323561),(637,7121289991997847896092),(647,13872514559910437724247),(649,12952993850),(654,1581200),(658,12953509999),(661,911182206336853585299631636528),(670,1076464776828534953),(675,119310501748832),(678,9150562459341049888865),(686,124826092304153396034289690),(692,871548476862213607912668135453),(699,871548477452536439868466921501),(708,279804977834492407918379696157),(712,120960775880800),(713,120960239009888),(714,9298154428528259072097),(715,574473094970082794893888233608),(745,316950432973696283623354155034),(761,128106594902118),(763,113643639274794003492151369),(773,136904835407974),(774,128108473950310),(792,3763460089245669244944),(799,8449401512213265809510),(800,1044943977483411558),(809,2596457948433374528592112544874544),(836,1648378493627318318),(837,1031433177661751398),(838,32702415033070411809028937164888071762322244567074),(842,12544222867120810532893),(850,316949828990609012000148881444),(853,7859218291844841676948),(912,3383611),(913,8080435104440829116518),(914,14499438098204019703812),(917,1806001730732261442),(919,15089733908562725355524),(920,1841997538375368710),(925,3547417),(929,977365239832690760),(934,103367511445551387431854150),(935,14757800630218742456338),(937,15385134061506068627506),(938,7416352313939464454240),(941,1117009262330716247),(945,954846687443263509),(947,1032474637598514425730978979908),(950,139104864895060),(951,3547421),(953,3350817),(954,170161456236170985723697901083265981628436),(962,819738698622246936),(963,3547437),(965,158471136067117589551607054342),(969,3350833),(976,3383607),(978,8560320671284265689221),(979,12544200349122673844244),(988,3547457),(989,3187015),(990,207996898847158477818741964804),(1002,3514697),(1003,2292174757820739162940198795452420),(1005,7933005282983690838118),(1010,3481969),(1016,316950433490434824910536146980),(1023,1121506270660337766),(1024,4103511359879034376757658085426249045511487494),(1032,3514721),(1035,11363757331797655191572),(1053,819744202422255670),(1054,1116981777828708472),(1060,309521886523486867637536489532),(1065,13134626775416653520932),(1070,871548477452536442068228349969),(1085,968384433085554790),(1086,20771662155537440301522509057554415676),(1090,1121527162589200486),(1091,2596457949944125916191783693893692),(1093,7971828801270361396126752725704710),(1095,8449401512213265662054),(1097,2596457946921811353642762271891493),(1099,1121524407165583400),(1109,1071982616738316390),(1123,13208332683068834390054),(1142,8449433037409784758374),(1196,136902687793254),(1208,1765436344710070278),(1226,262470491963644309505084358662),(1228,1010261835289832953430967541780),(1230,12483231802),(1237,316950432567971496243014959129),(1247,309519165702428374188352053273),(1248,30529029805961730265759748),(1256,136354073247864),(1263,2292174757820739162940200003551238),(1266,262470491963644302907209203716),(1292,118211795796121),(1309,124826203092707527279206455),(1312,309521584181328966144806576173),(1313,7416352316139158839398),(1314,2535603294400404365641304639086652),(1319,12544200349672429494291),(1321,1603340847951945795),(1329,16643530807),(1330,90675745743992145096056868),(1332,9150544416351278243960),(1342,3416405),(1343,3481957),(1345,2150123604822501335320604474130436),(1346,9924645567924050903044),(1347,212522434562944746281378621978594027842483066687766532),(1349,3383655),(1352,574473094970082794893887996036),(1353,3416445),(1354,2596457946921811353640012016230425),(1356,3514709),(1357,37782916774040687840886804),(1361,1042379669217645936607092088885),(1367,104465886945382),(1372,3547445),(1376,3449209),(1380,12215189529),(1385,871547570758171728897123156000),(1386,977391630326628438),(1389,3449189),(1390,977391630326628436),(1398,12544330953511867547668),(1399,703187724824866011978448142348),(1400,16644489241),(1403,3416421),(1406,7121204404911619604625),(1407,37782916756040582982565917),(1408,2596457951153457424542452978843660),(1411,100616656674966),(1414,7627067462971090118860004261560356),(1415,106114751733791),(1419,2109620692288900978903601092263956),(1421,70125667436400930001584260),(1424,13134626772667739963428),(1425,881482223827003506079927107620),(1426,4706083593994918255770734557307016),(1428,3449173),(1430,100616455266451),(1431,13872528070709923864664),(1444,136902687924377),(1445,12544182333623511719955),(1447,1044931881915932808),(1452,6752228994339518447752),(1453,1134990677303025705),(1460,13134590743870720876589),(1465,2190757759251544668352068463411268),(1469,104466222637099),(1471,102816619552937),(1475,3121493),(1478,102762421346443917250895892),(1479,103367511432038939215175702),(1485,107599010140683813456879657),(1489,106114751733918),(1493,13909421561056970244156),(1496,309521886523486867637536563285),(1498,3383639),(1500,103367511405016791560798230),(1501,869298094726316185),(1504,1032479775680835256241600561188),(1505,869299194304921649),(1506,234990100538392385368650638242613601571246093445054476),(1507,13134617770966043172905),(1509,118210252169369),(1512,12544240881519320178708),(1513,136904768675993),(1515,102762421346442267177951261),(1518,13134568225872584286281),(1519,1032480683002389265717458739241),(1526,2596448046424217520074248543731748),(1528,940873120095289137576087494685),(1531,532505),(1540,2596457951153642108186760862728240),(1541,15532644956004581916740),(1542,2596457951152867254853227287904276),(1547,102763306790159455309414420),(1549,21270183513566204138249100117458419741),(1550,9187383881097264046233),(1557,316950433490362758519331454996),(1563,14020102025497549430813),(1565,623996741613200803077034377236),(1570,7221379652282700511306904238661652),(1572,12885426201),(1574,58337681405923517195878537),(1579,14351864145614343290884),(1600,13134590746069945851940),(1611,136349643374633),(1618,309521886523464344141237518396),(1628,102262970490925),(1636,13135108667724278554660),(1638,92363339137049),(1647,14020088508101597437981),(1650,4056791439896036513156491246805017),(1651,114852565058374337016070204),(1655,115154907193743536816980048),(1657,2596457951153457591195981700079636),(1661,2596457951153642117196160751501372),(1663,2596457951153310035264936822022185),(1664,38690238323562511285583892),(1665,2596457951153642117196160751337520),(1671,2190750330402161762012256058769428),(1678,1135009372893569078),(1679,124825944748214654507376690),(1688,703179261901438377002587602964),(1690,13134590746619634556964),(1704,316950433453518819314602049624),(1705,6937391257021560604250989111468104),(1707,2596457951153642076648368861839408),(1725,972864940955304072),(1727,100063880609846),(1738,1032480683002407275170045272084),(1742,138547122937921),(1744,107599010095646715792498733),(1751,9187383865151862284436),(1753,4340913555048982131126227812106385),(1756,309515538777341526818572050452),(1759,1927051767548320303795608844550148),(1760,8560194570494699405465),(1761,9187383869000824160409),(1764,136903761911961),(1768,107599010140684363212816420),(1771,7416415369282788204646),(1774,13134644792563942072356),(1778,105563317805120),(1785,114852675792884723244965917),(1786,136352328122488),(1791,12886278265),(1792,138550679928953),(1793,8121090089),(1796,83570400337961),(1804,14362288247),(1805,136352328237176),(1813,102763306898245296610058260),(1815,102764192359993925010366493),(1824,869298094726373546),(1825,14020102025498623172653),(1834,14020102025498287628341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3600683370025 0x4e0068335063a 0x340098ccd120d 0xa6c01e8066801b) (w 0x4e142809b0862 0x247a01ec46b12fd 0xa4400680678d76 0x361488907066e)) (q (w 0x14f203dc4a904c5 0x261c12c8b7f077a 0xd344288a931caa 0x25243878437002a) (w 0x26ec33380f30c4e 0x2c002800d007e 0x8546e1896e8107 0x37441d408b845a))) (q (q (w 0x25bc2a5801701c2 0x12c55740178136 0x11ca00bc017077a 0x85400b804b80b2) (w 0x3c1f5822d062a 0x36bc1cb408f85aa 0x34d406e80b7043e 0x22c12781e10752)) (q (w 0x25bc2a5864d00b6 0x11d204dc22d042a 0x4ac05f80ff1856 0x26c21c81af1b5e) (w 0x3c4b7805b0a96 0x199c121886715b6 0x190204dc22d042a 0x17543a6860b083a)))) (q (q (q (w 0xe423b83af0802 0x140c25e81dd149e 0x1c5c04d806909d2 0x21845da8571003e) (w 0x199c12188671652 0x85437482e70132 0x8540258039845a 0x8b4047899d062a)) (q (w 0x23e16a800f07d6 0x10e44ce802304f5 0x1a4441808b150e 0x7a410a812f0096) (w 0x34c462281e103f2 0x35c2708695062a 0x294c166808f034e 0x1dbc5948adb0fca))) (q (q (w 0x90c436886710d2 0x8b416a8571001e 0x12e1f580990cce 0x12c024c3150091) (w 0x14006822d0016 0x2672025c08307d6 0x8b410a80170072 0xe5425d835a802f)) (q (w 0x25bc035842700a6 0x1a5418f806908ea 0x90c4338b29002e 0xc5410a86bf05aa) (w 0x199c006822d0016 0x185404183eb0132 0x1402586170c52 0xe602c88c2802f))))) (q (q (q (q (w 0x12c314801711aa 0x1ea00bc00d000a 0x5a025c8570fca 0x302a00bc08303b6) (w 0x1bf443e88670d5a 0x3400b803e80a7 0x3074592847e802f 0x27dc02d864d0a96)) (q (w 0x1f34545868c811f 0x136c0f485650ade 0x12a420f80a702fa 0x114047801f07ea) (w 0x8b40058005017a 0x1a4274801113ba 0x2b404183151306 0x3400b88d714ba))) (q (q (w 0x12c40c5404585aa 0x152c2e284a108b2 0x1fdc406805b0c9a 0x15cc13e81fb13ee) (w 0xb542818045034e 0x2c6ce8011000a 0x1a42748099003e 0x2b404183151306)) (q (w 0x3400b88d714ba 0x5e00b8a5d0d7e 0x2fdc00b81db0105 0xbe424440178106) (w 0x2f445a581dd01b2 0x11628b862707ea 0x88459682031bad 0x10c408c8b068107)))) (q (q (q (w 0x5fc07e84a4811f 0x11fc10e811f024a 0xa1417b84170ac6 0xbf4064806e8133) (w 0xf141f9406f85ce 0x2540448681010e 0x2d40e98297059e 0x26644f285e70f26)) (q (w 0xbe411d8b8d15da 0x2ed4116806f03c2 0x29f442d8ab91516 0xebc42b87e515ee) (w 0xb9c3a986ed109e 0x189c36f88510baa 0x1be25e85170e32 0x1714043819b16b1))) (q (q (w 0x2564ca89df0112 0x26e0c185a9171d 0x84412e82970545 0x2c8204fc1570d0a) (w 0x252050c3fd03f2 0xbf433484d50136 0x7a404f88531646 0x26410e80a100de)) (q (w 0xebc3a986ed011e 0x1754009898705ce 0x1144d3805b0106 0x25a422684bd0d2a) (w 0x2bdc408894901d2 0x2ed45458ab914fa 0x216c42888591582 0x22f417786df109e)))))) (q (q (q (q (q (w 0x222400b800d045a 0x1431387191346 0x312400580f30a2e 0x1162bb87bc8027) (w 0xfc00980e7002d 0x37441e4013801a 0xc54009406f81c2 0x20e009832107d6)) (q (w 0x852047c31507d5 0x26611680958d76 0x26204fc4a90445 0x5c006808303b6) (w 0xc5407940138026 0xef41588aae802f 0x9cc1ce8b7a8107 0x21b43dc878707a6))) (q (q (w 0x19ac38f89830486 0xb5400281f5058a 0x109c129814e8133 0x2b6c548827316d2) (w 0x219c028812b0f0e 0x19342a5819b10da 0x25bc04c824300b6 0xb1433580831306)) (q (w 0x14005827903ea 0x3400982d507da 0x11a415388848133 0x36bc09680a5010e) (w 0x152c3f880bf005e 0x25bc68e808500b6 0x140fa866b1306 0x2fc16d89f6805f)))) (q (q (q (w 0x12f42ea80ed08ee 0x26740178069017a 0x9e41d3871f0132 0x3cc16a83ed000a) (w 0x4c1f58017042a 0xbe006822d0016 0xd54035816500a1 0xf4c1bb839d12ee)) (q (w 0x8c1aa40698a96 0x2dc0b4806b0216 0x66c09680510256 0x9cc5b4825300d2) (w 0x1e1c5948adb1022 0x21b4433886b0f72 0x90c2b8805b0a96 0x19ac38f898312de))) (q (q (w 0x2c13c81f5058a 0x4c16a83ed000a 0xaa41a04023801a 0x46c01183bd155e) (w 0x3cc1d3871f005e 0x5c10a800503ea 0x8b4005801307d6 0x5c10a86bf001a)) (q (w 0x5e006822d07d6 0xfa011c20d0609 0x57a00bc00d002e 0x19ac1cd81f5002a) (w 0x2524017c6270e32 0x8b400289bb05de 0xcb408e832280d3 0x5c009800d00d2))))) (q (q (q (q (w 0x7c01740698016 0x2c00989bb1292 0x22da017c017000a 0x1a4017832d0672) (w 0x1a945d54017802e 0x5c01f402f8dbe 0x23c0794017801a 0x341168017012a)) (q (w 0x1012047c1db00d3 0x25a4110824f036e 0x1f945b485f30636 0x214442b805b15ee) (w 0x1c6420886df134e 0x145c4db80290cd6 0xbbc034800b05aa 0x25240fa800d045a))) (q (q (w 0x1b0c0028013011e 0x23c0ea4017802e 0x23c4a48069002e 0x445318214802f) (w 0x20c4ce4011845a 0x7d40f580ed1306 0x20e5a4800c80d3 0x1a404180bd12dd)) (q (w 0x35c2c48315042a 0xfac0fa8373045a 0x2ac008871f02a2 0x14005800d002e) (w 0x12416a40118026 0xfac006822d0022 0x460ed83eb07da 0x2972024c03f0019)))) (q (q (q (w 0x1a603289f51836 0x20e30c86c917d9 0x9d407582950715 0x6940ac812504ee) (w 0x15e421a408f8336 0x256339837f0e1e 0x19ac0fa80150105 0x3cc4a480998e32)) (q (w 0x23c2b489c08143 0x2fc2b9809b0bd6 0x26bc34a8948811f 0x29f43b383ef0fb6) (w 0x15cc28b86df10a2 0x29611682ef01e6 0x35ec2028469049d 0x25a405f82210d56))) (q (q (w 0x7d41bc831b04d6 0x17cc07986270cd6 0xbec4a4854100b6 0xb5426c89af0a1a) (w 0x189c38c866b014a 0x3cc6f280a101e6 0x3400580050092 0x5e00880170026)) (q (w 0xd0c5b983f908b5 0x13cc35784c50b6a 0xa3c181830109e2 0x175420f842505d2) (w 0x2a2c4638bb50e42 0xbbc02583468143 0x1c64335862d045a 0x1240798de501e6))))))) (q (q (q (q (q (q (w 0x4c0088017134e 0x360058005001a 0xfac07681411339 0x6f4280812d017e) (w 0xf6c27782668023 0x90a009c1bd0722 0x1aac512401786f6 0x7ac43380bf002e)) (q (w 0x7d45b4837b15b6 0x29741f587130cd6 0x8b40de83e51692 0x2c3c1eb40498026) (w 0x9bc3f283ad03a6 0x1b9c42b894706ae 0x2cbc04182d302e2 0x19ac28b85711762))) (q (q (w 0x252c43f87190d92 0xac355404b8132 0x258c0258954814b 0x4c02480a50132) (w 0x12611681bd07ca 0x337c06b876d14b9 0x2b6c55c886705fa 0xde45b482e5103e)) (q (w 0x2d244c0804903ea 0x2c00683eb0042 0x12e002822d07ca 0x31c1fd8d1f13c9) (w 0x29f43b382d10622 0x2b040f381f71516 0x2cbc041884f10a2 0x19ac2ea85730a2e)))) (q (q (q (w 0x21fc38c86c90c2e 0x2552053c0991296 0x251417480a70d86 0x12403180370042) (w 0xf940258099001a 0x29e002800b045a 0x2ae01081c70389 0x642e98133098d)) (q (w 0xeb401b82e91476 0x79c0fb8407073a 0x145c2868adb1a6a 0x337c04a886110ce) (w 0x2514053896306fe 0x842ea887f1296 0x185c335800d0092 0x12c04c87190d92))) (q (q (w 0x14005822d07ca 0x8e07580228093 0xf61f583750079 0xf92025c39107b5) (w 0x3401e80a79c06 0x10e0218066816b 0x10c05cc6bb1301 0x1afc00b89128087)) (q (w 0x25d205dc91f1242 0x43c4c080170d7e 0x19ac02180bb062e 0xfac5b48adb10ce) (w 0x9c4ab404386ea 0x52c2868413017b 0x10c38c80991202 0x2c00281bd016a))))) (q (q (q (q (w 0x247a021c049001a 0x2e408740b58506 0x337c05a831706ea 0xf45b48adb10ce) (w 0x257c198803d87d6 0x34024804307ca 0x255a05cc0050016 0x52c28684130202)) (q (w 0x2e438c80991202 0x14021803d0d92 0xf6024800d0016 0x15d439580a10e9d) (w 0x96c05985710b72 0xd0c1a28e550df6 0x1ba43908a3b10ce 0x267400c881515b6))) (q (q (w 0xe0c1ce86731b42 0x99c1ef8a5d06ae 0x7c2ea81bd0026 0x19a00cc2e50c36) (w 0x99a021c00d0026 0x3fc58b8ba306ae 0x14dc096812b017e 0x3c421d8a35008e)) (q (w 0x277425483f50a2a 0x7d400b89f714ba 0x219c40e87d50cd6 0x2054545803b15b6) (w 0x185c00f85d516d2 0x2972024c2e5037a 0x1b8c050c9f50592 0x11041ef82bb048a)))) (q (q (q (w 0x6f4280801100aa 0x6415d82c88023 0x2a2c01d89f514ba 0x185c00f85d5102a) (w 0x2b6c41c801107c6 0x465b4881d0faa 0xaec4ce83ad07bd 0x289c38982c91caa)) (q (w 0x12400886bf13d2 0x2b6c41c88670cd6 0x25d2008c1bd16d2 0x25bc4c186bf001e) (w 0x840088019842a 0x3400580430176 0x2b6c433866b007a 0x1db2008c00516d2))) (q (q (w 0xdc07680d70d76 0xf94008800500c6 0xee033800d07d6 0x27dc52e8bd700d9) (w 0x219c0088cdf0076 0x2da440e8adb1532 0xf4005800507ca 0x20e4295401187d6)) (q (w 0xc5c2548adb1302 0x27d43358b690586 0x3400586bb14ae 0x4430e83eb007a) (w 0xdec029403b800a 0xfd428a867308ca 0x1afc5118a590ae2 0xfac4f98a570093)))))) (q (q (q (q (q (w 0x5c4f440538c3a 0x149408740b393ee 0x2cc25482c90d3a 0x219c41c80a10d7e) (w 0x19ac5b482c315b6 0x8b430e803b00a6 0x2c00283eb0022 0x29c008c03d001a)) (q (w 0x94402a851c8077 0x24040f086a30576 0x215c0a580830fca 0x253c25f85210952) (w 0x19ac04c87190082 0xf4006800b0076 0x1b2400286190dae 0xcc41f240118022))) (q (q (w 0x19cc38780828077 0x10638c814a807b 0x8d2029c29f0469 0x1aec02940838002) (w 0x3952053c00d0022 0x34403640b388ca 0x267405980ed11ae 0x2da456d88670986)) (q (w 0xfac04183e50cd6 0x44006800b014e 0x29e033806d800a 0x2b241d683830559) (w 0x248466f80b3133a 0x2da456d8867014e 0x1b445983e50cd6 0xfac008800d0016)))) (q (q (q (w 0xcbc11c406d800a 0x1b41f58011062e 0x235c0598512814f 0x2da456d8867065e) (w 0x1b40538e090cd6 0x34005800507d6 0x2641f2406d8022 0x29c0298900814f)) (q (w 0x14008800b0dae 0x257a029c00d00da 0x14c19882090082 0x1b400280110016) (w 0xee04c803a8083 0x251c48081810469 0xf404a82d303da 0xec10489630e1e))) (q (q (w 0x1b5c30c86c90082 0x34005800500da 0x70422040118022 0xd7201dc3d907c2) (w 0x28cc01ec4270b2e 0x3400584c90a06 0x1472020c05b0a02 0xf2029c4d90156)) (q (w 0x28cc3a1805b0be6 0x1324187800913ea 0x7d4008800d0016 0x1db401ec379000a) (w 0x2d41f582e70d76 0x11a2021c0430dde 0x2eec11583db088a 0x26741d68063070a))))) (q (q (q (q (w 0x1aec041800d0086 0x2b5421188868087 0x1cbc09684010f96 0x16c2f9804109ae) (w 0x27d435985d70bb2 0xf94389800f099e 0x36443088671652 0x36e437d80bf0192)) (q (w 0x7d400f80110dd2 0x1433988a513b2 0x15c410a82e506f6 0xd42020ca5d0016) (w 0x21b409f878714ca 0xf5c37e82bb1746 0x26741d6838305d6 0x7d400585710082))) (q (q (w 0x29741bd80050ce6 0xa92020c00d037a 0x36c3988137074a 0xfe434485d91066) (w 0x2b6c1058c810bd6 0x219c15e82c70e42 0x8c46ab8cfb10c2 0x43445289d90dd2)) (q (w 0x7d4339828705fa 0x5ea036c2e506f6 0x2e8c329813f0ac6 0xeb41c183d70576) (w 0x12a4389806d133a 0x2944fa806507ca 0x6f40208a250056 0x854008800d0016)))) (q (q (q (w 0x29741bd80050ce6 0xae02183eb0106 0xa4c00380e11b65 0xedc2208ba300aa) (w 0x2f4c203800d0042 0xe2003c0110c16 0x10646b8039801e 0x1b620383b307a1)) (q (w 0x10602080d11b72 0x232402c87ff08f5 0x1afc4ce80070082 0x2c01583e50986) (w 0x141f58011001a 0x256417940078086 0x9b2015c00b0d7e 0x267401588b31356))) (q (q (w 0x247c49084650986 0x44006800b000e 0x10c00283eb03ea 0x35ec5d180f4800f) (w 0x17cc56e86ab0083 0x1764001409980b6 0x17ac15e86990007 0x19403484a91902)) (q (w 0x34c062809913ea 0x2b6c3f282fd017e 0x21b443388691572 0x28941f28cdf0e26) (w 0x85433982e5007a 0x2c4ec88a514ba 0x140fa8011001a 0x2bfc4fb403d86f2)))))))) (q (q (q (q (q (q (q (w 0x33ba04cc1f5061e 0x119466f86290952 0x1a0404c80e313d2 0x14046e482e50102) (w 0x2d24371866b0032 0xf41f2860b0d7e 0x3400580050042 0x1c04180198022)) (q (w 0x28d201ec3eb0086 0x115c04c80090a66 0x14041bc81f515fe 0x15e454d85128013) (w 0x1afc3b1800901c6 0xf9430586e30cd6 0x340058019007a 0x141f581f50022))) (q (q (w 0x30a004c0070086 0x56c4ce8903025e 0x32c3b78a9b0632 0x337c459886d0346) (w 0x2484015866b0af2 0xde4004891f07ca 0x440058043000e 0x1e00283eb03ea)) (q (w 0x6f402583b30879 0x1c11683eb046e 0x354a004c6bb001a 0x222c0b784010f8a) (w 0x75c3ad84bd03ba 0x1e1c5948adb07ce 0x219c4c08721176a 0x364217886110da)))) (q (q (q (w 0xda437d83170192 0x7c26485711b72 0x1ba41bd8673114a 0x1694058855c8033) (w 0x1f5c1f380db0ace 0x175c2ec801d0952 0x302421e88610d66 0x8c461d8cff1602)) (q (w 0x295c161862b0e26 0x2c19f86e90032 0x1c0fa801f0022 0x22944ec800d021a) (w 0x29741bd80050ce6 0x3428983eb0012 0xf602489f28033 0x20e434e85251305))) (q (q (w 0x145455184a9062e 0xb0c3358a2713ee 0x17c0648a848087 0x12b4253888d13d2) (w 0xfa42ec801d0952 0x21467f8b011812 0xb0c02184650dd2 0x267420a803d0cd6)) (q (w 0x1afc4ac84c3004a 0x44006800b0032 0x8b400283eb03ea 0x235a00cc009000e) (w 0x122c45c401d865e 0x340c19783170d02 0x18ac00e84650dd2 0xd84704866b0586))))) (q (q (q (q (w 0xfac00380090032 0x144c00680050016 0xdd421e4009801a 0x66006800707d6) (w 0x1194165401d8d76 0x27da01eca2713d2 0x1f42b980d71a1e 0x15c012866b007a)) (q (w 0x2c08686bf12b2 0x7d4008800d0792 0x2322012c22d000a 0x235c03e803d8d7e) (w 0x6400e8025065e 0x141f580070012 0x12a003c00d0792 0x4c0de84130766))) (q (q (w 0x6600680070013 0x1b5c199841b0469 0x660038019003b 0x9da012c07b0089) (w 0x67c0ac8971057a 0x9542ec8725004a 0x314664824d0bd6 0x20443f280d701a6)) (q (w 0x215c135878715ee 0x118c42d885110b2 0x1c6400a831b0dbe 0xf2400583e50cd6) (w 0x140fa801f001a 0x43419883790052 0x1c00e8019000e 0x762428e008033)))) (q (q (q (w 0x1a9400e837b1091 0xa41f2866b0e32 0x1c006800b002a 0x6400281f5003e) (w 0xdec014802e803b 0x5446b86730e1e 0x1c005801d0666 0x6400281f5003e)) (q (w 0x8d200cc0070662 0x2404009801d86ea 0x2445b40138dae 0x1c00680130676) (w 0x1d41eb40138032 0x390c4a383ad0706 0x214442b8a930fca 0x2554052894e804b))) (q (q (w 0x1b7a021c5170a42 0x841a58043004a 0x2aba012c70f037a 0xa401282350766) (w 0x44006890112be 0x258c00286730dae 0x2c00380190026 0x253c0de8026804b)) (q (w 0x143c26e820912ae 0x1a9c4288945005e 0x1ba467f8bdf064a 0x258c387867308c2) (w 0x982013c62f03da 0xe0c2098e41071e 0x941168027128e 0x3400580050026)))))) (q (q (q (q (q (w 0x253a009c019000e 0x145c290895500a6 0x79c05740258a02 0x12f420b83af011e) (w 0xff41fd87db12ae 0x15cc063876707de 0xd9c174894b10fe 0x16c57b8a7d176a)) (q (w 0x15040294027929e 0x19ac4a7802712aa 0xd2c4a2895f0e32 0x9403180370042) (w 0x1e1c40887e500f6 0x216c428885910ae 0x941a586df109e 0x257c38c866b0042))) (q (q (w 0x2c0028029003a 0x1c36b8011001a 0x2552012c0130032 0x145c4a7895709b2) (w 0xa404a84dd0a1e 0x4400680210696 0x15e437e88671582 0x14339801306fe)) (q (w 0x240401289630e1e 0x9e00580070032 0x129c6a881870311 0x257c01480c1019e) (w 0x2a540d18161006e 0x9c10488b7046a 0x21b4433876f15b6 0x1c3c1bf85790dfa)))) (q (q (q (w 0x240401289630ce6 0x1b5c008800d0016 0x6443f8005000e 0x2f44a740138026) (w 0x2f1c58684dd0a1a 0x20dc41c8af71582 0xb8c33587190756 0x122c22f895f0d02)) (q (w 0x22dc1d9862f03da 0x4c116833b0826 0x2c00280070032 0x3d2003c011001a) (w 0x17cc35582e305ae 0x17cc020812c8023 0xa0401d401380b6 0x8f200cc14d1242))) (q (q (w 0x1c00c84df0d76 0x3200cc00d07d6 0x325a012c00709be 0x2d6a013c0250d76) (w 0x6401380e509be 0x3200cc007001a 0x1b5c00e40098012 0x99a004c00d0012)) (q (w 0x11c400ec14d0502 0x9c19988d6804f 0x3400c800912c6 0xc240334009800e) (w 0x35fa00cc007001a 0xfac00c8313062e 0x104a00cc00d000e 0x3400c83130612))))) (q (q (q (q (w 0x1aec11a4019800e 0x6600c800d06ea 0x9fc541805d02b9 0x2f7432d86690cba) (w 0x944123860b0856 0x7e40f4876f14fe 0x1fcc3f7804703c2 0x2f5c28a81c30066)) (q (w 0x845a489f70c52 0x35c4ee88a90502 0x3e41b182e70ae6 0x297452c843f133a) (w 0x24840108e00804f 0x9c1988963004e 0x1b4006402792c6 0x644b18a27004e))) (q (q (w 0x3400580050012 0x6617a8009800e 0x235a013c5f31b81 0x24841998e010042) (w 0x243618963001a 0x45c16c402f8032 0x6424a802e8067 0x22ca004c0090d86)) (q (w 0x534117803b0502 0x4aa00cc007001a 0x110402a82470046 0x84a011c3df073a) (w 0x1dd2017c6150c2e 0x9c45285d50796 0xf2c1d740419692 0x223437188971506)))) (q (q (q (w 0xbc622804113ea 0x8c0cd81b51a62 0x7e4173801f0af2 0x1ba4615874303d2) (w 0x21842718a8b0f42 0x2b6c594886d0ede 0x22c1be824310ce 0x2140f08021001e)) (q (w 0xa0406b87130cce 0xc442f4400f87ca 0xac2ea86170eea 0x2b6c007891f10f2) (w 0x219c0f48a8b09c6 0x1c4c121808510c2 0x1ba417383e50cce 0x143778007001a))) (q (q (w 0x241be800b0af2 0x1c006849d01ae 0x235401c88d2801f 0x2c002800f1166) (w 0x7f4534400f8012 0x19401380110057 0x1c14080050c2e 0xac0114011801a)) (q (w 0x91a011c2810d56 0x9e6ee81e1056a 0x110401385f301e9 0x2b7401181c705c6) (w 0x8e512828100b6 0xd1404481310f15 0xfcc1e4839d0882 0x9e14c86990d02))))))) (q (q (q (q (q (q (w 0x8c4fa80a10952 0x229410a8a250022 0x1c843d087130dde 0x1f944338adb10c2) (w 0x143338ce710d2 0x34003800b0af2 0x355a008c0090dd2 0x27a431484a9004e)) (q (w 0x4435f8b491122 0x1f9443087210e26 0x143338ce710d2 0x34003800b0af2) (w 0xa008c0090dd2 0x2a6c64085eb01a6 0x199c54d80c50cce 0x7c17380108007))) (q (q (w 0x3424e800906fa 0x9b448f4011800e 0x4600783e50022 0x3c00880731191) (w 0x5c2007c01907d6 0xf9400f870f002a 0x8e2bc801186fa 0x8342ff841d1431)) (q (w 0x17543f881e100c2 0x253c545895709b2 0x2914430850d12aa 0x1ba461b81711762) (w 0x1c3c36b857906d6 0xa4010834b0502 0x1c011890107ca 0x24002800b001a)))) (q (q (q (w 0xe1c20482e28043 0x8401b83ad0212 0x2c00280231202 0x860048007001a) (w 0x3c0108011116d 0x2c00280190af2 0x1afc02b400f8012 0x9400683c914ae)) (q (w 0xc67d401187d6 0x27d403484a9057e 0x1ab45cd8a530dde 0x1bf44338adb0bd6) (w 0x2c389857906fa 0x18ac004866703de 0xa00cc8a5000a 0x129c001ccfb0532))) (q (q (w 0x267400c842f07fe 0x10f439782d90f82 0x1e4003800d114a 0x3140698bc1106e) (w 0x37445cd8a530936 0x2b6c2f586ad03c6 0x15e41be86fd10ce 0x199c0f7800b0e26)) (q (w 0x66002862b0012 0x26444f484a90005 0x1afc4ac843f1122 0x2e6c2f586ad0032) (w 0x219c41b8adb14a6 0x1c4c03c86fd1782 0xdf4008862b0cce 0x3400580250af2))))) (q (q (q (q (w 0xfac0f78009000e 0x9943c24003800a 0x4403c803c8023 0xfac00188d511a6) (w 0x140048007001a 0x11045e14003801e 0x5141eb40118702 0x5340de84130252)) (q (w 0x2f2c4ab4019845a 0x30dc4338ac10a1e 0x42401940218e1e 0x104c1d98021128e) (w 0x18bc19888b70032 0x14007822d0006 0x24003800d0016 0xedc178803a8007))) (q (q (w 0xbc41ec400f829a 0x53400783db0362 0x25ba007c007001a 0x244a00cc10d03e2) (w 0x179467986bf155e 0x8638986670c2e 0x200414b808d0f15 0x6c08a40238baa)) (q (w 0xc3428080eb152a 0x1d1401188970dc6 0x1c4c0d183c918ae 0x1cec4308a8b137e) (w 0x339c43487e510da 0x223200dc5790cce 0x6a011c87900b2 0x4d40fc81e90042)))) (q (q (q (w 0x138c40b80c1033a 0x56c430801f0dd2 0x32c0d1876f15de 0x21b455c8319042a) (w 0x15e41be866719ce 0x4241a7401b8666 0xecc011801b133a 0x56c10a812f0032)) (q (w 0x339c436876f0632 0x4341f28667137e 0xccc1be81a30af2 0x14007832f0196) (w 0x24003800d0016 0x21ec70c40198006 0xdac3748171194a 0x86084807e8037))) (q (q (w 0xdc1b5801b19c9 0x24044af8af10042 0x2b4003800d000a 0x1c3c001810d0412) (w 0x3c2bc801907d6 0xfac19d80090016 0x4a001c0030032 0x1f6c29a806b0062)) (q (w 0x164808957129e 0xa003c5df0005 0x130c4a340098d8a 0x94422783de8017) (w 0xc30683bf0502 0x19bc3198434801b 0x4e1908948801f 0x18e200cc6c10005)))))) (q (q (q (q (q (w 0x17d40014007800e 0x8620680028037 0xa011c2070005 0x223c001402583fe) (w 0xa61b68002804f 0xa015c63f0005 0x22ac001402f8d16 0xce30680028063)) (q (w 0xa01bc39f0005 0x1af400140398f4a 0xf647680028077 0xa020c25f0005) (w 0xefc0014043809a 0x11e0838002808b 0x5e2001c0d50005 0x87c01840498286))) (q (q (w 0xe439180268063 0x86c013404b8066 0x19bc319809e804f 0xabc4a383ad007e) (w 0x5a026c963129e 0x3fc0c840178cde 0x6f41d683d71746 0xc6240803080a7)) (q (w 0x1141c3844f04a1 0x1f9402680458502 0xd1c42888571526 0xc41718033007e) (w 0x14001800912aa 0x32026c22d09d2 0xfa02bc03105c6 0xd5c02b800f801e)))) (q (q (q (w 0xd2c2748005009a 0x145c3878235045a 0x2418d89550ae2 0x64c1a7404d9c02) (w 0x2fc65c8125075a 0x15c45498d950dfa 0x16c01f80450cde 0x123404b807080b3)) (q (w 0x2ee40bd8123083a 0x2fc09280eb0326 0x145c0ee841707de 0xeb416e84fa80bf) (w 0x2ca443386fd1972 0x15c4387834b00be 0xb8c022866f12ae 0xa2202fc05b007e))) (q (q (w 0xa40108035091e 0x11402f80e10046 0x145c02c87f700b6 0xc4171800912aa) (w 0x102a010c0330e1e 0x18c40408455057a 0x4940758bb9083a 0x105c011c3ef017e)) (q (w 0x21744338b2903ba 0x20dc04d802117e2 0x16c02c87f7101a 0x145c387834b085e) (w 0x255c00489550ae2 0xc417180450cde 0x42010c03f0066 0x842a6894f0156))))) (q (q (q (q (w 0xd2c01f80450cde 0xc6c70080330012 0x134018823505c6 0x6b433780908023) (w 0x12843b9803f15a6 0x20422a87cb0d02 0xfbc5dc841d0846 0x4940ee809b01d6)) (q (w 0x2ed459487e51022 0x219c434886b017e 0x1ba41578c0d10c2 0xcc1e48383128e) (w 0x12f42b8803105c6 0x10bc1ab800912aa 0x2174011402180b6 0x20440ee84170136))) (q (q (w 0x21ac5da8b290fca 0x19bc430886710d2 0x16c010803f1be6 0xb8c3878033085e) (w 0x25542b885170062 0x253a010c0570012 0xd5c02b8021001e 0x15c402689570022)) (q (w 0xc6c38789550a2e 0xd2c7008af1046a 0x3c4b740118012 0xdec1a58003001f) (w 0xc411a82e300ee 0x864a2800912ea 0x25c22a84830975 0x64c5dc8179083a)))) (q (q (q (w 0xfbc05f812501d6 0x2ca457f81dd082e 0x21844338893176a 0x16c01f80170cde) (w 0xf240b585710066 0x1c3c01882e300ee 0x844bb800f097a 0x8d4171807706f6)) (q (w 0x251400a85710e1e 0xc400889751306 0x6420980090696 0x460ed8194801f) (w 0x1c34c400f801e 0x1eec34084a11052 0x1074211808108aa 0x2fc09280eb1772))) (q (q (w 0x140c0ee8c1707de 0xc02d8a33097a 0x245128571085e 0x1e3898033045a) (w 0xb4091855f02fd 0x5623382890036 0x2f1200dc0370b29 0x5ec0bf812f00ba)) (q (w 0x5600a801a8043 0x494220823f07ad 0x5402080fb15fa 0xdec05f82f90042) (w 0x1e1c43087210cde 0x295c512801710da 0x2974029899d0dd2 0x7cc0f28dbe802b))))))))) (q (q (q (q (q (w 0x541e6801b9a02 0xdec4ec88a509d2 0x6144338b29149e 0x15c425485bd15a6) (w 0x20444fa85150e26 0x295c512801710d6 0x3134096401594ba 0xbc0e280bf0882)) (q (w 0x28cc214854d0f4e 0xb940198571002a 0x1f9400389f51302 0x2ed44338b2910d2) (w 0x24512801710c2 0xc417180570cde 0xfac00f8a57046a 0x66200ac00f14ba))) (q (q (w 0x862208087027a 0x154090821b107a 0xcc128802b0072 0x1a7a011c03105c6) (w 0xa615d83d50276 0x10407d8afd0041 0xc417184ed0046 0x21c07b883c8043)) (q (w 0xbc0e281270436 0x2401084290a9a 0xe401882e3001e 0x9c03740218066) (w 0x54014802101ba 0x1c4fa87130952 0x219c59488690fca 0xb8c3378861176a)))) (q (q (q (w 0x15c00b801f0062 0x295c0048a25046a 0x5600783eb14ba 0x35c57f86950035) (w 0x2b4c2de8185002a 0x27d428a84a9149e 0x2ca43f28811000e 0x219c434886b176a)) (q (w 0xdec00b866f10c2 0x1c4c11a82e300ae 0xfac00f803114ae 0x29742b889d9114a) (w 0xdc4004800f144a 0x640078e1b001e 0x2c6c0128a42800f 0x151c02d80b700a2))) (q (q (w 0x1c11a84cb0066 0x29044a7400f8022 0x2e4aa89630016 0x33418d809304d1) (w 0x8d400e800b1c02 0x241a584c3007e 0x73c4a4400b801e 0x2e0058010801f)) (q (w 0x104a008c4cb0b21 0x38bc002400b8016 0x244aa842f0eaa 0x164a481cb045a) (w 0x10c0028b871be5 0xf2401f870d046a 0x244aa857d000e 0x258c4a2800b0026))))) (q (q (q (q (w 0x251c2618012800b 0x146c01f86330692 0x25141a58005129e 0x2c004895512c6) (w 0xc4b740058826 0x2b0471585f712ee 0x1c346f988671652 0x3401f80d70afa)) (q (w 0x10dc18d81cb12ea 0x241a58007046a 0x104c002800b1c02 0xf3c4e840038032) (w 0x110425989d0800b 0x164c0038003080e 0x2e1e085908013 0x2c00180050021))) (q (q (w 0x8d400381cb0a8e 0x12c03780488017 0x2a40018033169e 0x164c20384410146) (w 0x13c00381cb0782 0x26041e08593013a 0x1c11a81cb07d6 0x22005c0030016)) (q (w 0x8d400381cb000e 0xc00580050016 0x5dc2244005800e 0xeb40e5800d1746) (w 0x2604203804f076e 0xfac0028235000e 0x640018e1b0006 0x3a002c3750007)))) (q (w 0xf2003c005093e 0x37fa004c04700b6 0xc0038009000a 0x8b40028df4800f) (w 0xec00380030002 0x496 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h28 h58 h63 h90 h111 h117 h120 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z4117,Z897,Z897⟩,Z1735,Z2619⟩,⟨⟨(R u71 Z328 71),(R Z3904 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1108,(R u101 Z1934 101),Z2806⟩,⟨⟨Z529,(R Z3981 u90 90),Z529,Z529⟩,(R u28 Z1346 28),Z2223,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z705,Z4047,Z705,Z705⟩,Z1528,Z2356,Z3509⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z952,Z4135,Z952,Z952⟩,Z1787,Z2653⟩,⟨⟨(R u71 Z366 71),(R Z3931 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1149 7),Z2011,Z2884⟩,⟨⟨Z581,Z3997,Z581,Z581⟩,(R u28 Z1401 28),Z2240,Z3317⟩,⟨⟨Z768,(R Z4064 u63 63),Z768,Z768⟩,Z1556,Z2380,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1009,Z4151,Z1009,Z1009⟩,Z1853,Z2681⟩,⟨⟨Z441,Z3947,Z441,Z441⟩,Z1191,(R u57 Z2074 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z631,Z4015,Z631,Z631⟩,Z1468,Z2264,Z3357⟩,⟨⟨Z798,Z4080,Z798,Z798⟩,Z1595,Z2458,Z3641⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3873,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1041,(R Z4167 u63 63),Z1041,Z1041⟩,(R u37 (R Z1888 u5 5) 37),Z2757⟩,⟨⟨Z477,Z3963,Z477,Z477⟩,(R Z1231 u120 120),Z2154,(R u122 Z3092 122)⟩,⟨⟨Z679,(R Z4031 u90 90),Z679,Z679⟩,Z1505,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3443⟩,⟨⟨Z864,(R Z4101 u63 63),Z864,Z864⟩,(R (R Z1658 u92 92) u128 128),Z2548,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z4121,Z909,Z909⟩,Z1752,Z2639⟩,⟨⟨Z334,Z3909,Z334,Z334⟩,Z1123,(R u101 Z1938 101),(R Z2832 u63 63)⟩,⟨⟨Z541,Z3985,Z541,Z541⟩,(R (R Z1388 u89 89) u92 92),Z2227,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4052,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1535,Z2362,Z3539⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z966,(R Z4139 u63 63),Z966,Z966⟩,Z1813,Z2659⟩,⟨⟨(R u71 Z370 71),Z3935,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),Z2028,(R u57 Z2921 57)⟩,⟨⟨(R Z596 u92 92),Z4001,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u28 Z1405 28),Z2250,Z3322⟩,⟨⟨Z777,Z4068,Z777,Z777⟩,Z1581,Z2389,Z3593⟩⟩,⟨⟨⟨Z162,Z3841,Z162,Z162⟩,⟨(R Z1018 u92 92),Z4155,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z1858,Z2688⟩,⟨⟨Z450,Z3951,Z450,Z450⟩,Z1200,Z2117,(R u57 Z3001 57)⟩,⟨⟨(R Z646 u69 69),(R Z4019 u90 90),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1472,Z2268,Z3375⟩,⟨⟨Z802,Z4088,Z802,Z802⟩,Z1606,Z2476,Z3647⟩⟩,⟨⟨⟨Z289,Z3877,Z289,Z289⟩,(R (R Z1073 u69 69) u117 117),(R u101 Z1895 101),Z2765⟩,⟨⟨(R Z491 u90 90),Z3967,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 Z1248 57),Z2170,(R u57 Z3112 57)⟩,⟨⟨Z684,Z4035,Z684,Z684⟩,Z1509,Z2333,Z3451⟩,⟨⟨Z873,Z4105,Z873,Z873⟩,(R u37 (R u1 Z1678 1) 37),(R Z2562 u58 58),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,Z4127,Z930,Z930⟩,Z1757,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z342 7),Z3921,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1127,Z1957,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u28 Z549 28),Z3989,(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R Z1392 u92 92) u123 123),Z2231,Z3277⟩,⟨⟨(R u71 Z739 71),Z4056,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1542,Z2369,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,(R Z4143 u120 120),Z977,Z977⟩,Z1819,Z2663⟩,⟨⟨(R u1 Z392 1),Z3939,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),Z2034,(R u57 Z2925 57)⟩,⟨⟨Z602,Z4006,Z602,Z602⟩,(R u28 Z1409 28),Z2256,Z3328⟩,⟨⟨Z787,Z4072,Z787,Z787⟩,Z1585,Z2435,Z3615⟩⟩,⟨⟨⟨Z182,Z3859,Z182,Z182⟩,⟨(R Z1022 u92 92),Z4159,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z1865,(R Z2695 u120 120)⟩,⟨⟨Z456,Z3955,Z456,Z456⟩,Z1208,Z2130,(R u57 Z3014 57)⟩,⟨⟨Z652,(R Z4023 u90 90),Z652,Z652⟩,(R Z1497 u125 125),(R u37 Z2278 37),Z3386⟩,⟨⟨(R u1 Z814 1),Z4092,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u28 Z1624 28),(R (R Z2486 u111 111) u128 128),Z3654⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3895,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1092,(R u37 Z1908 37),Z2770⟩,⟨⟨Z509,Z3972,Z509,Z509⟩,Z1293,Z2194,Z3161⟩,⟨⟨Z696,Z4039,Z696,Z696⟩,Z1513,Z2341,Z3469⟩,⟨⟨Z880,Z4109,Z880,Z880⟩,Z1723,(R Z2567 u58 58),Z3713⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨Z945,(R Z4131 u63 63),Z945,Z945⟩,Z1761,Z2649⟩,⟨⟨(R u71 Z362 71),Z3925,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1974 7) 37),Z2880⟩,⟨⟨Z574,Z3993,Z574,Z574⟩,(R u28 Z1397 28),Z2236,Z3281⟩,⟨⟨(R Z754 u111 111),Z4060,(R Z754 u111 111),(R Z754 u111 111)⟩,(R Z1551 u90 90),Z2373,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1000,Z4147,Z1000,Z1000⟩,Z1843,Z2671⟩,⟨⟨(R u65 Z418 65),Z3943,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1177,(R Z2060 u120 120),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z621 u5 5),Z4011,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u28 Z1413 28),Z2260,Z3337⟩,⟨⟨Z794,Z4076,Z794,Z794⟩,Z1590,Z2447,Z3619⟩⟩,⟨⟨⟨Z186,Z3863,Z186,Z186⟩,⟨Z1028,(R Z4163 u120 120),Z1028,Z1028⟩,Z1869,Z2722⟩,⟨⟨Z460,(R Z3959 u63 63),Z460,Z460⟩,Z1219,(R Z2140 u58 58),(R u28 Z3061 28)⟩,⟨⟨Z663,(R Z4027 u90 90),Z663,Z663⟩,Z1501,(R u37 Z2291 37),Z3412⟩,⟨⟨(R u65 Z840 65),Z4097,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1654 u92 92) u128 128),(R u57 Z2497 57),Z3663⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3899,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1103,(R u37 Z1914 37),Z2798⟩,⟨⟨Z522,Z3977,Z522,Z522⟩,(R u28 Z1302 28),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3182⟩,⟨⟨Z700,Z4043,Z700,Z700⟩,Z1517,Z2345,Z3491⟩,⟨⟨Z884,(R Z4113 u63 63),Z884,Z884⟩,Z1728,Z2615,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3752,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z4118,Z902,Z902⟩,Z1749,Z2626⟩,⟨⟨(R u71 Z330 71),Z3905,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1109,(R u101 Z1935 101),Z2807⟩,⟨⟨Z531,Z3982,Z531,Z531⟩,(R u28 Z1349 28),Z2224,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z710 7),Z4048,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1529,Z2358,Z3530⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z954,(R Z4136 u120 120),Z954,Z954⟩,Z1788,Z2654⟩,⟨⟨(R u71 Z367 71),(R Z3932 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1151,Z2022,Z2885⟩,⟨⟨Z583,(R Z3998 u63 63),Z583,Z583⟩,(R u28 Z1402 28),Z2241,Z3318⟩,⟨⟨Z771,Z4065,Z771,Z771⟩,Z1564,Z2381,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1012,(R Z4152 u63 63),Z1012,Z1012⟩,Z1854,Z2682⟩,⟨⟨Z444,Z3948,Z444,Z444⟩,Z1195,(R u57 Z2076 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z632,(R Z4016 u63 63),Z632,Z632⟩,Z1469,Z2265,Z3359⟩,⟨⟨Z799,Z4085,Z799,Z799⟩,Z1597,Z2460,Z3642⟩⟩,⟨⟨⟨Z284,Z3874,Z284,Z284⟩,Z1051,(R u101 Z1889 101),Z2758⟩,⟨⟨Z479,Z3964,Z479,Z479⟩,(R Z1232 u120 120),Z2161,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z680,(R Z4032 u90 90),Z680,Z680⟩,Z1506,Z2329,Z3445⟩,⟨⟨Z868,(R Z4102 u63 63),Z868,Z868⟩,(R u37 (R u1 Z1666 1) 37),Z2553,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),Z4123,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1753,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z335 7),Z3910,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1124,(R u101 Z1939 101),Z2850⟩,⟨⟨Z545,Z3986,Z545,Z545⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2228,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u7 Z723 7),Z4053,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1536,Z2365,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,Z4140,Z969,Z969⟩,Z1814,Z2660⟩,⟨⟨Z386,Z3936,Z386,Z386⟩,(R u71 Z1165 71),Z2030,(R u57 Z2922 57)⟩,⟨⟨(R Z597 u92 92),Z4002,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u28 Z1406 28),Z2253,Z3324⟩,⟨⟨Z778,Z4069,Z778,Z778⟩,Z1582,Z2395,Z3594⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,⟨Z1019,Z4156,Z1019,Z1019⟩,Z1860,Z2689⟩,⟨⟨Z452,Z3952,Z452,Z452⟩,Z1201,Z2121,(R u57 Z3002 57)⟩,⟨⟨(R Z647 u69 69),(R Z4020 u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1487,Z2269,Z3382⟩,⟨⟨Z803,Z4089,Z803,Z803⟩,(R u28 Z1612 28),(R (R Z2482 u111 111) u128 128),Z3651⟩⟩,⟨⟨⟨Z290,Z3878,Z290,Z290⟩,(R (R Z1075 u69 69) u117 117),(R u101 Z1898 101),Z2766⟩,⟨⟨Z493,Z3968,Z493,Z493⟩,(R u57 Z1253 57),Z2191,(R u57 Z3123 57)⟩,⟨⟨Z685,Z4036,Z685,Z685⟩,Z1510,Z2335,Z3454⟩,⟨⟨Z875,Z4106,Z875,Z875⟩,(R u101 (R u65 Z1692 65) 101),(R Z2563 u58 58),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z4128,Z935,Z935⟩,Z1758,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z343 7),Z3922,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1128,(R u37 (R u7 Z1962 7) 37),Z2862⟩,⟨⟨(R u28 Z560 28),Z3990,(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R Z1393 u89 89) u123 123),Z2233,Z3278⟩,⟨⟨(R u71 Z742 71),Z4057,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1546,Z2370,Z3551⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,Z4144,Z993,Z993⟩,Z1829,Z2664⟩,⟨⟨(R u1 Z405 1),Z3940,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1172 71),Z2052,(R u57 Z2926 57)⟩,⟨⟨Z605,Z4008,Z605,Z605⟩,(R u28 Z1410 28),Z2257,Z3331⟩,⟨⟨Z788,Z4073,Z788,Z788⟩,Z1586,Z2437,Z3616⟩⟩,⟨⟨⟨Z183,Z3860,Z183,Z183⟩,⟨Z1023,Z4160,Z1023,Z1023⟩,Z1866,(R Z2696 u120 120)⟩,⟨⟨Z457,(R Z3956 u120 120),Z457,Z457⟩,Z1209,Z2132,(R u57 Z3015 57)⟩,⟨⟨Z653,(R Z4024 u90 90),Z653,Z653⟩,(R (R Z1498 u89 89) u125 125),(R u37 Z2281 37),Z3388⟩,⟨⟨(R u1 Z817 1),Z4093,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1630,(R Z2487 u128 128),Z3656⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3896,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1098,(R u37 Z1909 37),Z2771⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,Z1296,Z2195,(R Z3179 u58 58)⟩,⟨⟨Z697,Z4040,Z697,Z697⟩,Z1514,Z2342,Z3475⟩,⟨⟨Z881,(R Z4110 u120 120),Z881,Z881⟩,Z1724,(R u122 Z2581 122),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z947,Z4132,Z947,Z947⟩,Z1763,Z2650⟩,⟨⟨(R u71 Z363 71),Z3926,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1988 71) 101),Z2881⟩,⟨⟨Z576,Z3994,Z576,Z576⟩,(R u28 Z1398 28),Z2237,Z3282⟩,⟨⟨Z758,(R Z4061 u120 120),Z758,Z758⟩,(R Z1552 u90 90),Z2375,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,Z4148,Z1002,Z1002⟩,Z1844,Z2675⟩,⟨⟨(R u65 Z424 65),Z3944,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1182,(R Z2061 u120 120),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z625 u5 5),Z4012,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u28 Z1414 28),Z2261,Z3339⟩,⟨⟨Z795,Z4077,Z795,Z795⟩,Z1591,Z2453,Z3620⟩⟩,⟨⟨⟨Z187,Z3864,Z187,Z187⟩,⟨Z1032,(R (R Z4164 u63 63) u120 120),Z1032,Z1032⟩,Z1870,Z2753⟩,⟨⟨Z462,Z3960,Z462,Z462⟩,Z1220,(R Z2141 u58 58),(R u28 Z3071 28)⟩,⟨⟨Z675,(R Z4028 u90 90),Z675,Z675⟩,Z1502,(R u37 Z2294 37),Z3424⟩,⟨⟨(R u65 Z843 65),Z4098,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1655 u92 92) u128 128),(R u57 Z2499 57),Z3665⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3900,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1104,(R u37 Z1915 37),Z2799⟩,⟨⟨Z523,Z3978,Z523,Z523⟩,Z1305,(R (R Z2220 u105 105) u123 123),(R Z3183 u58 58)⟩,⟨⟨Z701,Z4044,Z701,Z701⟩,Z1518,Z2346,Z3501⟩,⟨⟨Z887,Z4114,Z887,Z887⟩,Z1729,Z2616,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3754,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,Z4119,Z903,Z903⟩,Z1750,Z2627⟩,⟨⟨(R u71 Z331 71),Z3906,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1112,(R u101 Z1936 101),Z2813⟩,⟨⟨Z535,Z3983,Z535,Z535⟩,Z1367,Z2225,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z714 7),(R Z4049 u63 63),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1530,Z2359,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,Z4137,Z958,Z958⟩,Z1791,Z2655⟩,⟨⟨(R u71 Z368 71),Z3933,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1158 71),Z2023,(R u57 Z2919 57)⟩,⟨⟨(R Z593 u92 92),(R Z3999 u90 90),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u28 Z1403 28),Z2242,Z3319⟩,⟨⟨Z773,Z4066,Z773,Z773⟩,Z1565,Z2383,Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1015,Z4153,Z1015,Z1015⟩,Z1856,Z2683⟩,⟨⟨Z446,Z3949,Z446,Z446⟩,Z1197,(R u57 Z2080 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z635,(R Z4017 u90 90),Z635,Z635⟩,Z1470,Z2266,Z3372⟩,⟨⟨Z800,Z4086,Z800,Z800⟩,Z1598,Z2461,Z3644⟩⟩,⟨⟨⟨Z285,Z3875,Z285,Z285⟩,Z1054,(R u101 Z1890 101),Z2762⟩,⟨⟨Z481,Z3965,Z481,Z481⟩,(R u57 Z1239 57),(R u122 Z2162 122),(R u57 Z3110 57)⟩,⟨⟨Z681,(R (R Z4033 u63 63) u90 90),Z681,Z681⟩,Z1507,Z2330,Z3446⟩,⟨⟨Z869,Z4103,Z869,Z869⟩,(R u37 (R u1 Z1672 1) 37),Z2557,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z4124 u120 120),Z917,Z917⟩,Z1754,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z337 7),Z3915,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1125,(R u101 Z1940 101),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z546,Z3987,Z546,Z546⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2229,Z3275⟩,⟨⟨(R u71 Z733 71),Z4054,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1540,Z2367,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,Z4141,Z970,Z970⟩,Z1817,Z2661⟩,⟨⟨Z387,(R Z3937 u63 63),Z387,Z387⟩,(R u71 Z1167 71),Z2031,(R u57 Z2923 57)⟩,⟨⟨(R Z598 u92 92),Z4004,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u28 Z1407 28),Z2254,Z3325⟩,⟨⟨Z779,Z4070,Z779,Z779⟩,Z1583,(R Z2406 u63 63),Z3596⟩⟩,⟨⟨⟨Z179,Z3855,Z179,Z179⟩,⟨(R Z1020 u92 92),(R Z4157 u63 63),(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1861,Z2693⟩,⟨⟨Z453,Z3953,Z453,Z453⟩,Z1202,Z2124,(R u57 Z3003 57)⟩,⟨⟨(R Z649 u69 69),(R Z4021 u90 90),(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1495 u89 89) u125 125),Z2270,Z3384⟩,⟨⟨Z804,Z4090,Z804,Z804⟩,(R u28 Z1617 28),(R (R Z2484 u111 111) u128 128),Z3652⟩⟩,⟨⟨⟨Z291,Z3879,Z291,Z291⟩,Z1076,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z2767⟩,⟨⟨Z503,Z3970,Z503,Z503⟩,(R u28 Z1290 28),Z2192,(R u57 Z3124 57)⟩,⟨⟨Z687,Z4037,Z687,Z687⟩,Z1511,Z2336,Z3456⟩,⟨⟨Z877,Z4107,Z877,Z877⟩,(R u101 (R u65 Z1698 65) 101),(R Z2565 u58 58),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,Z4129,Z938,Z938⟩,Z1759,Z2647⟩,⟨⟨(R u7 Z344 7),Z3923,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1971 7) 37),Z2867⟩,⟨⟨Z568,Z3991,Z568,Z568⟩,(R u28 Z1395 28),Z2234,Z3279⟩,⟨⟨(R u71 Z745 71),Z4058,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1548 u90 90),Z2371,Z3563⟩⟩,⟨⟨⟨Z87,Z3826,Z87,Z87⟩,⟨Z997,Z4145,Z997,Z997⟩,Z1839,Z2665⟩,⟨⟨Z410,Z3941,Z410,Z410⟩,(R u71 Z1174 71),Z2055,(R u57 Z2927 57)⟩,⟨⟨Z609,Z4009,Z609,Z609⟩,(R u28 Z1411 28),Z2258,Z3333⟩,⟨⟨Z790,Z4074,Z790,Z790⟩,Z1588,Z2443,Z3617⟩⟩,⟨⟨⟨Z184,Z3861,Z184,Z184⟩,⟨Z1024,(R Z4161 u63 63),Z1024,Z1024⟩,Z1867,(R Z2699 u120 120)⟩,⟨⟨Z458,Z3957,Z458,Z458⟩,Z1210,Z2135,(R Z3024 u63 63)⟩,⟨⟨Z657,(R Z4025 u90 90),Z657,Z657⟩,(R (R Z1499 u89 89) u125 125),(R u37 Z2285 37),Z3390⟩,⟨⟨(R u1 Z830 1),(R Z4095 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1634,(R u57 Z2490 57),Z3658⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3897,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1101,(R u37 Z1910 37),Z2772⟩,⟨⟨Z514,Z3974,Z514,Z514⟩,(R u28 Z1299 28),Z2205,(R Z3180 u58 58)⟩,⟨⟨Z698,Z4041,Z698,Z698⟩,Z1515,Z2343,Z3477⟩,⟨⟨Z882,Z4111,Z882,Z882⟩,Z1726,(R Z2590 u113 113),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3782,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z948,Z4133,Z948,Z948⟩,Z1765,Z2651⟩,⟨⟨(R u71 Z364 71),Z3927,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1146 7),(R u101 (R u71 Z1997 71) 101),Z2882⟩,⟨⟨Z577,(R Z3995 u120 120),Z577,Z577⟩,(R u28 Z1399 28),Z2238,Z3283⟩,⟨⟨Z759,Z4062,Z759,Z759⟩,Z1553,Z2376,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,(R Z4149 u120 120),Z1003,Z1003⟩,Z1850,Z2676⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3945,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1186,(R u57 Z2067 57),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z626,(R Z4013 u120 120),Z626,Z626⟩,(R u28 Z1416 28),Z2262,Z3351⟩,⟨⟨Z796,(R Z4078 u63 63),Z796,Z796⟩,Z1592,Z2456,Z3632⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1034,Z4165,Z1034,Z1034⟩,(R u37 Z1883 37),Z2754⟩,⟨⟨Z467,Z3961,Z467,Z467⟩,Z1222,(R Z2142 u58 58),(R u28 Z3072 28)⟩,⟨⟨Z677,(R Z4029 u90 90),Z677,Z677⟩,Z1503,Z2299,Z3427⟩,⟨⟨(R u65 Z849 65),Z4099,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1656 u128 128),(R u57 Z2503 57),Z3666⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3902,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1105,(R u101 Z1932 101),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z525,(R Z3979 u63 63),Z525,Z525⟩,(R Z1313 u58 58),(R (R Z2221 u111 111) u123 123),(R Z3184 u58 58)⟩,⟨⟨Z702,Z4045,Z702,Z702⟩,Z1519,Z2348,Z3505⟩,⟨⟨Z891,Z4115,Z891,Z891⟩,Z1732,Z2617,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z4120,Z906,Z906⟩,Z1751,Z2630⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3908,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1115,(R u101 Z1937 101),(R Z2830 u63 63)⟩,⟨⟨Z538,Z3984,Z538,Z538⟩,Z1384,Z2226,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z719 7),Z4050,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1534,Z2361,Z3534⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3791,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,Z4138,Z961,Z961⟩,Z1799,Z2658⟩,⟨⟨(R u71 Z369 71),Z3934,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),Z2025,(R u57 Z2920 57)⟩,⟨⟨(R Z595 u92 92),Z4000,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u28 Z1404 28),Z2243,Z3321⟩,⟨⟨Z774,Z4067,Z774,Z774⟩,Z1580,Z2386,Z3589⟩⟩,⟨⟨⟨Z141,Z3839,Z141,Z141⟩,⟨(R Z1017 u92 92),(R Z4154 u120 120),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1857,Z2687⟩,⟨⟨Z447,Z3950,Z447,Z447⟩,Z1198,Z2086,(R u122 (R Z2998 u90 90) 122)⟩,⟨⟨Z637,(R Z4018 u90 90),Z637,Z637⟩,Z1471,Z2267,Z3373⟩,⟨⟨Z801,Z4087,Z801,Z801⟩,Z1600,Z2472,Z3645⟩⟩,⟨⟨⟨Z287,Z3876,Z287,Z287⟩,(R (R Z1072 u69 69) u117 117),(R u101 Z1891 101),Z2764⟩,⟨⟨Z484,Z3966,Z484,Z484⟩,(R u57 Z1242 57),(R Z2165 u105 105),(R u57 Z3111 57)⟩,⟨⟨Z682,Z4034,Z682,Z682⟩,Z1508,Z2332,Z3449⟩,⟨⟨Z871,Z4104,Z871,Z871⟩,(R u37 (R u1 Z1677 1) 37),Z2560,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z4126,Z926,Z926⟩,Z1756,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z341 7),Z3916,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1126,(R u101 Z1941 101),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z548,Z3988,Z548,Z548⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2230,Z3276⟩,⟨⟨(R u71 Z736 71),Z4055,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1541,Z2368,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,Z4142,Z973,Z973⟩,Z1818,Z2662⟩,⟨⟨(R u1 Z389 1),(R Z3938 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1169 71),Z2033,(R u57 Z2924 57)⟩,⟨⟨Z599,Z4005,Z599,Z599⟩,(R u28 Z1408 28),Z2255,Z3327⟩,⟨⟨Z785,Z4071,Z785,Z785⟩,Z1584,(R Z2408 u63 63),Z3613⟩⟩,⟨⟨⟨Z181,Z3858,Z181,Z181⟩,⟨(R Z1021 u92 92),(R Z4158 u120 120),(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z1863,(R Z2694 u120 120)⟩,⟨⟨Z455,Z3954,Z455,Z455⟩,Z1203,Z2126,(R u57 Z3013 57)⟩,⟨⟨(R Z651 u69 69),(R Z4022 u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1496 u89 89) u125 125),Z2276,Z3385⟩,⟨⟨Z811,Z4091,Z811,Z811⟩,(R u28 Z1623 28),(R (R Z2485 u111 111) u128 128),Z3653⟩⟩,⟨⟨⟨Z293,Z3881,Z293,Z293⟩,Z1087,(R u37 Z1906 37),Z2768⟩,⟨⟨Z506,Z3971,Z506,Z506⟩,(R u28 Z1291 28),Z2193,Z3158⟩,⟨⟨Z688,Z4038,Z688,Z688⟩,Z1512,Z2340,Z3458⟩,⟨⟨Z879,Z4108,Z879,Z879⟩,Z1712,(R Z2566 u58 58),Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z944,(R Z4130 u63 63),Z944,Z944⟩,Z1760,Z2648⟩,⟨⟨(R u71 Z361 71),Z3924,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),Z2871⟩,⟨⟨Z573,Z3992,Z573,Z573⟩,(R u28 Z1396 28),Z2235,Z3280⟩,⟨⟨(R u71 Z748 71),Z4059,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1549 u90 90),Z2372,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z999,(R Z4146 u63 63),Z999,Z999⟩,Z1842,Z2666⟩,⟨⟨(R u65 Z415 65),(R Z3942 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),(R Z2058 u120 120),(R u57 Z2928 57)⟩,⟨⟨Z611,Z4010,Z611,Z611⟩,(R u28 Z1412 28),Z2259,Z3335⟩,⟨⟨Z791,(R Z4075 u120 120),Z791,Z791⟩,Z1589,Z2444,Z3618⟩⟩,⟨⟨⟨Z185,Z3862,Z185,Z185⟩,⟨Z1025,(R Z4162 u120 120),Z1025,Z1025⟩,Z1868,(R u37 Z2710 37)⟩,⟨⟨Z459,Z3958,Z459,Z459⟩,Z1213,(R Z2138 u58 58),Z3052⟩,⟨⟨Z659,(R Z4026 u90 90),Z659,Z659⟩,Z1500,(R u37 Z2290 37),Z3410⟩,⟨⟨Z833,(R Z4096 u120 120),Z833,Z833⟩,(R Z1653 u92 92),(R u57 Z2493 57),Z3661⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3898,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1102,(R u37 Z1912 37),Z2773⟩,⟨⟨Z520,(R Z3976 u120 120),Z520,Z520⟩,(R u28 Z1300 28),(R (R (R Z2217 u105 105) u111 111) u123 123),(R Z3181 u58 58)⟩,⟨⟨Z699,Z4042,Z699,Z699⟩,Z1516,Z2344,Z3488⟩,⟨⟨Z883,Z4112,Z883,Z883⟩,Z1727,Z2594,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z950,Z4134,Z950,Z950⟩,Z1773,Z2652⟩,⟨⟨(R u71 Z365 71),Z3928,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1148 7),(R u101 (R u71 Z2000 71) 101),Z2883⟩,⟨⟨Z579,Z3996,Z579,Z579⟩,(R u28 Z1400 28),Z2239,Z3284⟩,⟨⟨Z762,Z4063,Z762,Z762⟩,Z1555,Z2378,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3832,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1008,Z4150,Z1008,Z1008⟩,Z1852,Z2677⟩,⟨⟨Z440,Z3946,Z440,Z440⟩,Z1189,(R u57 Z2070 57),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z628,Z4014,Z628,Z628⟩,Z1447,Z2263,Z3352⟩,⟨⟨Z797,Z4079,Z797,Z797⟩,Z1594,Z2457,Z3635⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3868,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1038,(R Z4166 u63 63),Z1038,Z1038⟩,(R u37 Z1885 37),Z2755⟩,⟨⟨Z470,(R Z3962 u90 90),Z470,Z470⟩,Z1225,(R Z2143 u58 58),(R Z3073 u58 58)⟩,⟨⟨Z678,(R (R Z4030 u90 90) u120 120),Z678,Z678⟩,Z1504,(R u101 Z2311 101),Z3439⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4100,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R (R Z1657 u92 92) u128 128),Z2541,Z3670⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3903 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1107,(R u101 Z1933 101),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z526,Z3980,Z526,Z526⟩,Z1341,(R (R (R Z2222 u105 105) u111 111) u123 123),(R u122 Z3203 122)⟩,⟨⟨Z704,(R Z4046 u120 120),Z704,Z704⟩,Z1520,Z2353,Z3506⟩,⟨⟨Z894,Z4116,Z894,Z894⟩,Z1734,Z2618,Z3733⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
