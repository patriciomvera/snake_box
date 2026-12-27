import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2292490 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 97318390276241) (lf 7449960491) (lf 131953610063926)) (node (lf 82209907429036952849055752) (lf 35738356244535) (lf 140754602934462) (lf 14362312790)) (node (lf 8117414157133615890572) (lf 1925315) (lf 3457357) (lf 8117414157133615890572)) (node (lf 8486322024707295297670) (lf 68725718556701) (lf 17046757502) (lf 8486322024707295297670))) (node (node (lf 11074084997) (lf 12684927125) (lf 1957999) (lf 126456722931776)) (node (lf 10537345173) (lf 140200686117039) (lf 3350935) (lf 10537345173)) (node (lf 14966841503) (lf 1695943) (lf 3309933) (lf 14966841503)) (node (lf 102815948431523) (lf 123710025162911) (lf 131951596797976) (lf 102815948431523))) (node (node (lf 22541129293829) (lf 1531963) (lf 141303419363565) (lf 1597564)) (node (lf 7896026205551422750854) (lf 1441187618913386528) (lf 3178785) (lf 7896026205551422750854)) (node (lf 123708011454621) (lf 6241820741) (lf 3441021) (lf 123708011454621)) (node (lf 3288719403) (lf 9445746397716005126304) (lf 105564391079976) (lf 3288719403))) (node (node (lf 918828892453707908) (lf 35738221912093) (lf 8389615707) (lf 819279)) (node (lf 10404369013426501148690) (lf 8486466157489704943750) (lf 3359035) (lf 10404369013426501148690)) (node (lf 11611185285) (lf 696345) (lf 1597575) (lf 11611185285)) (node (lf 1450033) (lf 6913040425) (lf 11543273516) (lf 1450033)))) (node (node (node (lf 1204359) (lf 132503030833297) (lf 1941613) (lf 12483067962)) (node (lf 11879587985) (lf 69823350956087) (lf 141304358904001) (lf 131956428636256)) (node (lf 6375612447) (lf 100344827939109294114897932) (lf 3424597) (lf 6375612447)) (node (lf 97318121824393) (lf 123709890863261) (lf 100065759117336) (lf 97318121824393))) (node (node (lf 11074183301) (lf 1499191) (lf 110620845065368920025317422) (lf 1695939)) (node (lf 1237015) (lf 140200551866551) (lf 3244303) (lf 1237015)) (node (lf 35736342732817) (lf 62127843418129) (lf 3342703) (lf 35736342732817)) (node (lf 1417261) (lf 9371954918371161129118) (lf 94568469331996) (lf 1417261))) (node (node (lf 110512261177481) (lf 104466222637226) (lf 132507057660081) (lf 13422461000)) (node (lf 88520954929289) (lf 1153027620231151792) (lf 3227943) (lf 88520954929289)) (node (lf 123708011454609) (lf 14899929286) (lf 3359103) (lf 123708011454609)) (node (lf 7449468971) (lf 7315693667) (lf 13892911144) (lf 7449468971))) (node (node (lf 647215) (lf 12953559227) (lf 1711436586065690684) (lf 17046683727)) (node (lf 981871590655615122) (lf 110514207752328) (lf 3350935) (lf 981871590655615122)) (node (lf 56628540203047) (lf 598041) (lf 1106004) (lf 56628540203047)) (node (lf 35737416605713) (lf 843817) (lf 123156845821996) (lf 35737416605713)))) (node (node (node (lf 1597603) (lf 132504104607889) (lf 68727060930605) (lf 13087801408)) (node (lf 1812127763) (lf 69823216705583) (lf 141304291786944) (lf 16107044964)) (node (lf 10805829783) (lf 15906480325) (lf 3244383) (lf 10805829783)) (node (lf 92919873962120) (lf 123160135041180) (lf 13087473688) (lf 92919873962120))) (node (node (lf 188423) (lf 1396149973036613654) (lf 132507192058031) (lf 14362894422)) (node (lf 100615582834835) (lf 140200551833759) (lf 3490065) (lf 100615582834835)) (node (lf 123705863954589) (lf 132506252353741) (lf 3424627) (lf 123705863954589)) (node (lf 130303739125925) (lf 6510338081) (lf 123155772080156) (lf 130303739125925))) (node (node (lf 42333143965709) (lf 104466155389082) (lf 9445818464107209818288) (lf 126457259802696)) (node (lf 84122707067016) (lf 1153027620096835744) (lf 3178801) (lf 84122707067016)) (node (lf 11476983971) (lf 122060220711062) (lf 3506559) (lf 11476983971)) (node (lf 12819243183) (lf 131407143297191) (lf 11275108392) (lf 12819243183))) (node (node (lf 1433745) (lf 12685107357) (lf 2089087) (lf 15435874388)) (node (lf 51129237069837) (lf 745551) (lf 3522881) (lf 51129237069837)) (node (lf 127004935774371) (lf 14832853147) (lf 15033491552) (lf 127004935774371)) (node (lf 91882494582086001678942224) (lf 827433) (lf 11543740460) (lf 91882494582086001678942224)))) (node (node (node (lf 1409359877) (lf 3691405347) (lf 110016382146554406048989228) (lf 12885590080)) (node (lf 84672462880915) (lf 140200686117051) (lf 3227907) (lf 15436054630)) (node (lf 12819095707) (lf 663631) (lf 3342687) (lf 12819095707)) (node (lf 32438613270563) (lf 105784551419033653416149022) (lf 117657945423896) (lf 32438613270563))) (node (node (lf 1368199) (lf 12752183462) (lf 9372022478413690945710) (lf 1597540)) (node (lf 118209782161559) (lf 1581121) (lf 3277083) (lf 118209782161559)) (node (lf 106113677893785) (lf 132505178546321) (lf 3219847) (lf 106113677893785)) (node (lf 8707709976289488486564) (lf 123709890896033) (lf 10469998620) (lf 8707709976289488486564))) (node (node (lf 112711552868493) (lf 68723839311931) (lf 1007667) (lf 688207)) (node (lf 32437673631771) (lf 112163408068740) (lf 3359031) (lf 32437673631771)) (node (lf 11342749859) (lf 712777) (lf 11274616839) (lf 11342749859)) (node (lf 16040452267) (lf 15503769766) (lf 139649252048936) (lf 16040452267))) (node (node (lf 2214731785) (lf 106115557073053) (lf 1720444884026638398) (lf 123159664394326)) (node (lf 88521223348365) (lf 12175328519692063703106) (lf 3244363) (lf 88521223348365)) (node (lf 127005875298467) (lf 68725718605909) (lf 15436144742) (lf 127005875298467)) (node (lf 106114751783081) (lf 1925227) (lf 117659958689846) (lf 106114751783081))))) (node (node (node (node (lf 1106053) (lf 132503030833321) (lf 16040960235) (lf 109963645616186)) (node (lf 10805715085) (lf 35738356244511) (lf 1153061708313116862) (lf 139652339056726)) (node (lf 2214846491) (lf 1925339) (lf 3490125) (lf 2214846491)) (node (lf 1384489) (lf 68725718491165) (lf 85772107743256) (lf 1384489))) (node (node (lf 13221568645) (lf 1548453) (lf 69826572574823) (lf 131954281152576)) (node (lf 10268876933) (lf 140200686117023) (lf 3547567) (lf 10268876933)) (node (lf 1318945) (lf 1827023) (lf 3260783) (lf 1318945)) (node (lf 129205167038635) (lf 140202833862815) (lf 10201563160) (lf 129205167038635))) (node (node (lf 40133315338245) (lf 94905178124558541550665770) (lf 132507192107217) (lf 17047249022)) (node (lf 1253401) (lf 106115691421873) (lf 3277089) (lf 1253401)) (node (lf 106113677861009) (lf 12544200348022960848916) (lf 3473789) (lf 106113677861009)) (node (lf 3288719399) (lf 1153045214564843680) (lf 11274838056) (lf 3288719399))) (node (node (lf 647185) (lf 68723839311917) (lf 8389615675) (lf 1695844)) (node (lf 102815008792731) (lf 114362699792580) (lf 3391803) (lf 102815008792731)) (node (lf 1368103) (lf 794697) (lf 13422362631) (lf 1368103)) (node (lf 35737416622125) (lf 925799) (lf 109962706092076) (lf 35737416622125)))) (node (node (node (lf 1335431) (lf 106114751733905) (lf 68726792478821) (lf 126456320278586)) (node (lf 14027071633) (lf 69823350956079) (lf 141304358772929) (lf 15033401440)) (node (lf 2080595991) (lf 14027432133) (lf 3178845) (lf 2080595991)) (node (lf 792726454291169416) (lf 123160135155916) (lf 102264782405656) (lf 792726454291169416))) (node (node (lf 13221666949) (lf 1396149973036711974) (lf 132507192090855) (lf 688195)) (node (lf 47832447000599) (lf 140200551866543) (lf 3260687) (lf 47832447000599)) (node (lf 53330676293661) (lf 101553901350691461298487368) (lf 3482023) (lf 53330676293661)) (node (lf 59926672416811) (lf 9371950412022486253726) (lf 109961632350236) (lf 59926672416811))) (node (node (lf 110512261243017) (lf 104466222637210) (lf 1153054011731837136) (lf 117661166649416)) (node (lf 88520954912905) (lf 1153027620231151776) (lf 3326247) (lf 88520954912905)) (node (lf 2886000675) (lf 122060220711062) (lf 3383707) (lf 2886000675)) (node (lf 7449468967) (lf 13134568224772871192612) (lf 11274977320) (lf 7449468967))) (node (node (lf 9961593105864873607174) (lf 106115557187757) (lf 1711436586065559612) (lf 14362001492)) (node (lf 981886983952629915) (lf 114362699792520) (lf 3375425) (lf 981886983952629915)) (node (lf 88859811084653856798556166) (lf 1794139) (lf 14362001415) (lf 88859811084653856798556166)) (node (lf 62126769446957) (lf 925797) (lf 11543543852) (lf 62126769446957)))) (node (node (node (lf 873787397950718084) (lf 8855234388183685070992) (lf 68726792429645) (lf 109964048269376)) (node (lf 10134659219) (lf 69823216705567) (lf 141304291655872) (lf 1015908)) (node (lf 12819112095) (lf 13758931085) (lf 3277151) (lf 12819112095)) (node (lf 96768366002312) (lf 1826911) (lf 109961363914776) (lf 96768366002312))) (node (node (lf 319495) (lf 11437260579116744491030) (lf 140203907735727) (lf 15033172035)) (node (lf 118207768879251) (lf 7084410014100092207262) (lf 3162391) (lf 118207768879251)) (node (lf 106113677910169) (lf 132505178579089) (lf 3252619) (lf 106113677910169)) (node (lf 130303739125901) (lf 6510321697) (lf 10469802012) (lf 130303739125901))) (node (node (lf 24740957888517) (lf 1548349) (lf 1153054011731607728) (lf 131954818023496)) (node (lf 87971199107208) (lf 1614019) (lf 3244337) (lf 87971199107208)) (node (lf 93469629776035) (lf 5839167561) (lf 3539327) (lf 93469629776035)) (node (lf 16040468655) (lf 15973802182) (lf 126455112319016) (lf 16040468655))) (node (node (lf 1433759) (lf 103916399599773) (lf 1720444884832075870) (lf 16107044948)) (node (lf 85837127663780156267462668) (lf 876623) (lf 3547567) (lf 85837127663780156267462668)) (node (lf 100617059377319) (lf 14967070875) (lf 819207) (lf 100617059377319)) (node (lf 97318524526761) (lf 925769) (lf 139649520484396) (lf 97318524526761)))) (node (node (node (lf 4630618117) (lf 3691405331) (lf 132507057873069) (lf 117660629778496)) (node (lf 46731190509573) (lf 106115691372719) (lf 3252619) (lf 139653412798566)) (node (lf 14966579355) (lf 778319) (lf 3490145) (lf 14966579355)) (node (lf 58827831877675) (lf 123710025195735) (lf 123155503644696) (lf 58827831877675))) (node (node (lf 1630343) (lf 12752183446) (lf 1974385) (lf 15435874371)) (node (lf 118209782145171) (lf 1441187619047702576) (lf 3326235) (lf 118209782145171)) (node (lf 123705863938201) (lf 132506252353681) (lf 3375485) (lf 123705863938201)) (node (lf 8707709976289488486540) (lf 1153045214564942032) (lf 94569274638376) (lf 8707709976289488486540))) (node (node (lf 95118293049477) (lf 33539064438813) (lf 1666398938913718322) (lf 1695828)) (node (lf 32437539397651) (lf 127008023060679) (lf 3408183) (lf 32437539397651)) (node (lf 11611185315) (lf 712729) (lf 11275395112) (lf 11611185315)) (node (lf 12819226791) (lf 130857387475110) (lf 100067101294636) (lf 12819226791))) (node (node (lf 3288473609) (lf 12684992669) (lf 140203773386943) (lf 14362116182)) (node (lf 8117414157133615939732) (lf 1695949) (lf 3260747) (lf 8117414157133615939732)) (node (lf 6715398561535624495238) (lf 68725718605853) (lf 16107044871) (lf 6715398561535624495238)) (node (lf 132503030849705) (lf 7449976939) (lf 123157516910646) (lf 132503030849705))))) (node (node (node (node (lf 1335429) (lf 106114751766673) (lf 16040943787) (lf 12482936890)) (node (lf 10805715081) (lf 69823350956091) (lf 140203706269886) (lf 15033204832)) (node (lf 2214846487) (lf 1053962173398220994) (lf 3178833) (lf 2214846487)) (node (lf 3288670247) (lf 105180088500219139439820828) (lf 92369177608216) (lf 3288670247))) (node (node (lf 10000375941) (lf 1548437) (lf 69826438324327) (lf 12885917760)) (node (lf 10537312389) (lf 105015911309487) (lf 3162383) (lf 10537312389)) (node (lf 35736342749213) (lf 1958095) (lf 3285391) (lf 35736342749213)) (node (lf 1053937981860438178) (lf 140202699612375) (lf 139648178307096) (lf 1053937981860438178))) (node (node (lf 92919001391241) (lf 94905178124558541550665754) (lf 132507192107185) (lf 13422420040)) (node (lf 2214797335) (lf 141300197744817) (lf 3293473) (lf 2214797335)) (node (lf 123705863905425) (lf 1761367) (lf 3506557) (lf 123705863905425)) (node (lf 7449485359) (lf 1153045214430625952) (lf 13087604776) (lf 7449485359))) (node (node (lf 385055) (lf 68723839311901) (lf 8523833403) (lf 15435874383)) (node (lf 102814874558611) (lf 936859236700815496) (lf 3440955) (lf 102814874558611)) (node (lf 56628540153895) (lf 6510157849) (lf 13422878792) (lf 56628540153895)) (node (lf 35737416622121) (lf 7584145449) (lf 11543412780) (lf 35737416622121)))) (node (node (node (lf 1335443) (lf 132504104607913) (lf 68726792478765) (lf 131953878499386)) (node (lf 14027202705) (lf 69823350956063) (lf 141303419248833) (lf 139653010145376)) (node (lf 6375596059) (lf 14832771277) (lf 3277149) (lf 6375596059)) (node (lf 96768366002340) (lf 123160135155868) (lf 105563317338136) (lf 96768366002340))) (node (node (lf 13221798021) (lf 1396149973036711958) (lf 140203907735787) (lf 1597524)) (node (lf 47832446984211) (lf 140200551866527) (lf 3293455) (lf 47832446984211)) (node (lf 87046200935750735069642768) (lf 101553901283135817486237712) (lf 3359091) (lf 87046200935750735069642768)) (node (lf 90673421238059478307602444) (lf 1843297) (lf 10469670940) (lf 90673421238059478307602444))) (node (node (lf 7379454313395251101828) (lf 855787295844155546) (lf 1153054011731837104) (lf 123158724870216)) (node (lf 720660063086346376) (lf 9445602264933595480224) (lf 3195179) (lf 720660063086346376)) (node (lf 11208532131) (lf 14899929238) (lf 3408255) (lf 11208532131)) (node (lf 11879702699) (lf 1892455) (lf 117659019165736) (lf 11879702699))) (node (node (lf 1187975) (lf 106115557187741) (lf 14020088513050138345532) (lf 15033172052)) (node (lf 1286173) (lf 114362699776136) (lf 3408193) (lf 1286173)) (node (lf 96218610196643) (lf 6241869851) (lf 14362402902) (lf 96218610196643)) (node (lf 62125695672337) (lf 7584129065) (lf 126455380754476) (lf 62125695672337)))) (node (node (node (lf 1089541) (lf 8855301943827497287824) (lf 68726792429613) (lf 12885549120)) (node (lf 10403094675) (lf 106115691405487) (lf 3187075) (lf 17046683748)) (node (lf 14966595743) (lf 15906611405) (lf 3293535) (lf 14966595743)) (node (lf 96768365985928) (lf 69825364451415) (lf 10201194520) (lf 96768365985928))) (node (node (lf 1122439) (lf 105015642742935) (lf 140203773452463) (lf 15033983072)) (node (lf 100615985504407) (lf 9371810785588751483038) (lf 3227927) (lf 100615985504407)) (node (lf 123705863954585) (lf 132506252353737) (lf 3449251) (lf 123705863954585)) (node (lf 130303739076749) (lf 12986944728738600452128) (lf 126454307012636) (lf 130303739076749))) (node (node (lf 86321394720901) (lf 35738222026797) (lf 1153054011597390000) (lf 13422788680)) (node (lf 87971199090824) (lf 1630403) (lf 3260721) (lf 87971199090824)) (node (lf 1351717) (lf 712789) (lf 10200743943) (lf 1351717)) (node (lf 11745452199) (lf 15973802150) (lf 131952670539816) (lf 11745452199))) (node (node (lf 927837191354318982) (lf 12953559213) (lf 1720444884832075838) (lf 1015892)) (node (lf 85837127663781805736230924) (lf 745539) (lf 3162443) (lf 85837127663781805736230924)) (node (lf 127005338443943) (lf 122060556427418) (lf 1106020) (lf 127005338443943)) (node (lf 106114751783085) (lf 925737) (lf 109963377180726) (lf 106114751783085)))) (node (node (node (lf 4630814725) (lf 3959840803) (lf 132507057627309) (lf 123158187999296)) (node (lf 10268876947) (lf 106115691372703) (lf 3285391) (lf 16107143280)) (node (lf 12819095703) (lf 909391) (lf 3514795) (lf 12819095703)) (node (lf 10994736874783114616866) (lf 140202833862875) (lf 10201366552) (lf 10994736874783114616866))) (node (node (lf 1122313) (lf 12282282134) (lf 7584210993) (lf 16107044931)) (node (lf 118209782210711) (lf 1441187619047702560) (lf 3391773) (lf 118209782210711)) (node (lf 106113677893777) (lf 5839167571) (lf 3391869) (lf 106113677893777)) (node (lf 8707709974640019669132) (lf 1013431976714698912) (lf 100066832859176) (lf 8707709974640019669132))) (node (node (lf 112711552966797) (lf 68723570860077) (lf 8523849851) (lf 14362001487)) (node (lf 50031738724379) (lf 7896134315035445444742) (lf 3424567) (lf 50031738724379)) (node (lf 11611218085) (lf 794709) (lf 11543085063) (lf 11611218085)) (node (lf 16040452263) (lf 7584145509) (lf 102266124582956) (lf 16040452263))) (node (node (lf 3288604689) (lf 864795044787617948) (lf 140754603065566) (lf 126458199326806)) (node (lf 8117414157133615939724) (lf 1794253) (lf 3293515) (lf 8117414157133615939724)) (node (lf 8486285992611741450374) (lf 68725987057693) (lf 16107233392) (lf 8486285992611741450374)) (node (lf 132504104607919) (lf 7315742763) (lf 12214632502) (lf 132504104607919))))) (node (node (node (node (lf 1597573) (lf 132504104607917) (lf 130857723322538) (lf 123157785346106)) (node (lf 11879456905) (lf 35738356211759) (lf 141304358904033) (lf 126458870415456)) (node (lf 4228128799) (lf 7315628109) (lf 3211601) (lf 4228128799)) (node (lf 92919941079177) (lf 123709890977949) (lf 94568200896536) (lf 92919941079177))) (node (node (lf 13221601413) (lf 12617810068) (lf 69826438291503) (lf 13423370312)) (node (lf 702645114753925252) (lf 105015911309471) (lf 3211535) (lf 702645114753925252)) (node (lf 35736342732825) (lf 1712209) (lf 3309935) (lf 35736342732825)) (node (lf 1053944579064422562) (lf 8265145767599913156766) (lf 92369446043676) (lf 1053944579064422562))) (node (node (lf 110511187435657) (lf 94905178124558541550600218) (lf 132507191877809) (lf 13893173320)) (node (lf 84122774184073) (lf 869299194305052832) (lf 3211559) (lf 84122774184073)) (node (lf 123708011454617) (lf 122609976533143) (lf 3539325) (lf 123708011454617)) (node (lf 3154468903) (lf 6913040483) (lf 109962437656616) (lf 3154468903))) (node (node (lf 647199) (lf 68723570745373) (lf 1711436586065690716) (lf 16107044943)) (node (lf 120409073885339) (lf 936859236700815496) (lf 3522875) (lf 120409073885339)) (node (lf 56628540137507) (lf 794649) (lf 688135) (lf 56628540137507)) (node (lf 35737416605737) (lf 843849) (lf 117659287601196) (lf 35737416605737)))) (node (node (node (lf 1597587) (lf 132503030800529) (lf 68727060930661) (lf 12483264570)) (node (lf 7674638256168252833928) (lf 69823216705591) (lf 141304291786976) (lf 15435874404)) (node (lf 10805829787) (lf 14832738501) (lf 3211615) (lf 10805829787)) (node (lf 792726454291169416) (lf 121510666272924) (lf 10201096216) (lf 792726454291169416))) (node (node (lf 7231862348606289805445) (lf 1396146124410372118) (lf 140203907735783) (lf 14362001475)) (node (lf 84023517438318590189256710) (lf 140200551833775) (lf 3326223) (lf 84023517438318590189256710)) (node (lf 106113677910173) (lf 132505178579145) (lf 3391859) (lf 106113677910173)) (node (lf 103915728511147) (lf 6510338141) (lf 117658213859356) (lf 103915728511147))) (node (node (lf 24740957921293) (lf 103366643761306) (lf 1085498367919390896) (lf 13422592072)) (node (lf 87971199107220) (lf 1153027620231053472) (lf 3522861) (lf 87971199107220)) (node (lf 11476967587) (lf 14430027926) (lf 3441023) (lf 11476967587)) (node (lf 11879702695) (lf 7449927719) (lf 123156577386536) (lf 11879702695))) (node (node (lf 1302673) (lf 12685107373) (lf 1711436585126035516) (lf 819284)) (node (lf 51129505521691) (lf 647245) (lf 3506497) (lf 51129505521691)) (node (lf 100616656707747) (lf 14967087323) (lf 15033171975) (lf 100616656707747)) (node (lf 35737416572945) (lf 827465) (lf 131952938975276) (lf 35737416572945)))) (node (node (node (lf 872488965) (lf 3959873587) (lf 68726792233005) (lf 13893107776)) (node (lf 10403111059) (lf 106115691405471) (lf 3195139) (lf 131956831289446)) (node (lf 10671579287) (lf 14832738445) (lf 3318163) (lf 10671579287)) (node (lf 32438747504683) (lf 69825364418591) (lf 10201235480) (lf 32438747504683))) (node (node (lf 1237127) (lf 104465886920854) (lf 8855513644349823500462) (lf 819267)) (node (lf 118208171548823) (lf 9371810785588483047582) (lf 3162395) (lf 118208171548823)) (node (lf 123708011454623) (lf 123709085524113) (lf 3187075) (lf 123708011454623)) (node (lf 6936768500368374268044) (lf 123710025212065) (lf 131951865233436) (lf 6936768500368374268044))) (node (node (lf 95118293082253) (lf 35738222026781) (lf 1007715) (lf 139651399532616)) (node (lf 1269787) (lf 46734412128261) (lf 3309873) (lf 1269787)) (node (lf 95119098552483) (lf 794711) (lf 10201653272) (lf 95119098552483)) (node (lf 12819226795) (lf 130857387475110) (lf 11275305000) (lf 12819226795))) (node (node (lf 1187857) (lf 12953559197) (lf 1720444884831944766) (lf 17046683732)) (node (lf 121506572230805) (lf 876635) (lf 3195211) (lf 121506572230805)) (node (lf 127005875314855) (lf 1810525) (lf 15435874311) (lf 127005875314855)) (node (lf 132503030849709) (lf 598057) (lf 12214501430) (lf 132503030849709)))) (node (node (node (lf 10000343173) (lf 3959840787) (lf 130307833036972) (lf 12885721152)) (node (lf 10537312403) (lf 140200686117047) (lf 3326211) (lf 139654083887216)) (node (lf 14966579351) (lf 1712335) (lf 3391845) (lf 14966579351)) (node (lf 102816082665643) (lf 140202833862871) (lf 126454038577176) (lf 102816082665643))) (node (node (lf 13745036271621) (lf 104465886920854) (lf 7584194609) (lf 16107724912)) (node (lf 6715326495144419672198) (lf 11806208975238779502624) (lf 3522845) (lf 6715326495144419672198)) (node (lf 123705863938193) (lf 6241820755) (lf 3416479) (lf 123705863938193)) (node (lf 8707709976289488437388) (lf 1153045214564941984) (lf 102265856147496) (lf 8707709976289488437388))) (node (node (lf 918820095555379332) (lf 68723570860061) (lf 8389615723) (lf 15033172047)) (node (lf 10404368998033204142098) (lf 8486430125394151096454) (lf 3522871) (lf 10404368998033204142098)) (node (lf 11342749829) (lf 696393) (lf 12886007872) (lf 11342749829)) (node (lf 16040583343) (lf 843877) (lf 105564659515436) (lf 16040583343))) (node (node (lf 5436088337) (lf 1564735) (lf 140754603065534) (lf 131955757547606)) (node (lf 8117414155484147122316) (lf 1925325) (lf 3342667) (lf 8117414155484147122316)) (node (lf 8486322024707362447494) (lf 68725718556749) (lf 1106044) (lf 8486322024707362447494)) (node (lf 106114751766697) (lf 7449960547) (lf 126456051843126) (lf 106114751766697))))))
set_option maxRecDepth 524288 in
private def p2292490 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc641964399863a10a2195c31b07310c9618c832a815f00c405741d3864a074a026c0350099030601b80c08cf3075435c417f807205fa0bec03902f910de192843682f700e40bd4181807206021d4c6790d490c8e19183a887570c8c1d543a786460e9a170c2d505c10b7616a82dc88730c9421c42df85aa0b7a07bc0f70e3102fe01b80be8e6f0e7c1df46eb85b61cda255c4ab00d5125e24b80008a970fc41fa869089cf13cc27344e18a961382044c0890dd51dde05d823a8eeb0e7c19a83ba888f111c24141f7841207dc03a47738342092226ac3350779130e26a852509851dc61aa83610b3102f605e823a8edf0dbc240434b81720d2a3b6c037007208da3b5c04b01a91da613981a3049112be216847e872f021c01742cd84da12bc1664395872e0e5436644af853209b425785088ecf058c0c944a5894a01aa3b2c35f06ba1932252c4a50a6e13023b1c0b707420d2a3b0c45d08d512ae29284aa8ebf0d741b0859a8cf30d741aa86788eb31074228474f8e9e1d6216cc2d305b10b3614c82cc8ebb10bc22946b781da0e3a1dbc3b702921adc37f843309051d6e059834c8dfb08ec11c80b50df91d662298455062a100c182475786de0d223aac30f061a0b8a364c4210d911d4e14e829b00e91d461aa867a8d8b171436285a68e9f0b4c16a82e28dcb082c37242b1855e0ac403a408f808a023a3a6c325063e114a21ac41508221a421c5c30307150e460ba843507a90e361c882fd07191d2e0ab81a1036d1d260d081528e8f05d421883d48e8b08d40c9474388ba11da3a0c04b03250f4e21783d28e7f118c1be846a8e7b1cf434644ff89fe0be239ec35d0ced1ba611e823b03b61ba239dc17304711ce613b82268e6f012c17440ab815608b239ac20503ea01d2268c4d100d5129e253806a865f0cbc22a473382ee08e2398c0bb04791cbe12b872d824e0af2395c0b9069d143605c823a819303240c544fb82de08e224ec50d05f2127427d472980ba06fa35ec1350d791c9e05c823c8e4b0594115471f83d6104438f470188c60a3c38084688e3f118c14084690e371ac415d4719812a0dc407446d9811201d20b4c1690e3116be05b834c82d305a42d8871f0db216bc16d871b0b6e0cd417585ad0b660d841f885830096169a391c39b06911c8614482ba8d831b04270471f8b6a0f7c2d9471d83f601d21e7c3cf08e91c6e1f585b28e3316ac1f785b28deb0b6c1e94347868e0b9236cc3550b59142610881fd00e913d619c8074897b02e41a641d38112074c03a4495892a13d417c416986ba16b2056c0b90de501ee116822b015a05a40b3849a80f31174234404188ca090a01fc45908ed00f609c813b0c3900660ee81d30325005e29a8508802b01ec03c8041007e006400b803d015200542c285d70b960d742e786d90dea12f42d347118e2201d407182a704951c460cf87108e2b076c0c944f785b60d42021c4f705f1005600a803f0b2e00fc00a80a900861c542c94717842e0a0412247158b3a0d542cc86f307be167a389c26f04951c4615282488e1f0d74324425584aa183a386c68b04c617a2385c39f06991c2615582ad00e91c1e1cf84808e0b06841274297852a0a5a354c24b049e044c354470383e601d2380c4770d9614ea37fc2a1054601d20a6c193029a065237ec17300e91bee0d081b88df307ec0c946f58276034a354c1d700e912f61328381058212f407a456182ba080c0ca42e7856208ea00ac043007a0054173856100760c2c2b242e78152010c03b803d002a0b9c323862701a6034404e80130d5219240c8835d02da1bd432646f385b60d3a331c45d082a11a2173c0a900ee00f400a866305ce034c068809d0c521aa4009819102da1bcc37ac13500e91bce00981710de60d741ef86708de70f7c3434663815201dc01e86f30cc619bc1ae868501a6034409a86f500ea073c0c846f788c611aa37ac639013a1aa2379c19300720654068809d0c521aa2378c16f04791bbe14f847e8ddb004c314c2d305aa0ba2173c2fb0c520c7c19082d905cd0a5e14b80748dcf05cc37346eb83a21ba608980748dcf0a6c11b44bf863e0c8417544a3894612fa372c1f900e9147e29f851e8dc70a6412546e186ba19ba185c2eb05d20c2c16c46df86ba172a359c6b303fe080c31146b38bbe08342f744cd8a72133225ec6b3097918b631680128dbb0cd417546db8ad2196c03a46d98da6034a36bc61f028e1a1236ac3550cdd1b4e2e081470b9d1b461068452896714dc25946cf851e11da366c06b05f2129c29c84f68d8f1ac4160451b8a3a146a2a4c6c70a91137e25184de8d97152c2a440bf822e025c05f46c9872611ca2a7c54f09bb14d426e46c78a9613aa362c389070e0c12361c35b0c9514b622d846b0a5a1b062a5853a8d7f0e0423546bd828a01d235dc20d02660b3a257c0e30495128603584a1095d1ae60a881808d6f04dc0a480748357090c23481ab05751ad635882bc8d6714fc27646b189da14f629f853c8d5f0cec1e044d98a96136224dc00100d6125c29c84a68933000424d849889e3128c27844f980020be424c853309f11ab620f8303071d1aae231846889a3129429b84d0826304fc09880748d5305640af80128d4f05dc0c94301829e069418080128d4b19ac1ab866c8d471a8434783e30d211a861f583df0d2d) (q (ReplayFast.packedGroup 6 0xaea126c0a500b603fa10ac38308dd07d60508738837b02c411e416582ca08c20ddc15d044d068610b838a82ff06a420f41578d621c420a9c1e90d99046632d835f05f6191a07ec2630e221ac433140578232002c13981a100ae101c12482ad02ae03f40da87a902a605e61f585d082a709cc00581a100ae03f40da840704920ab40ab83ed0f51046607e817903ea06d420382730342015c0ad81b7037a054c20e81cf042a0ada07ec2730016068402b840701fa093408c815783ee10740dd411984e6015c0d080fd049a04641f240fd880e09cc00581a100ae1c143d5874b011205fc0ab8119037a038c07e474b83421d2c0dd841d0f4d1eae13987728e0b060c0bfc2730342015c0ad81b702a6073c0bf440784e6068402b8705080d1e061b0858c8e0b09cc0d080570e0a004412780e30232106c3c087a98d220fc42ea478184e6015c0d0824f01c604641f6815b044e172c050873f86c21612298c0a1044d0fb61f68530856f0adc3b9453184e6001438281a100ae00340ad81bd0a62152a0bcc1a102f2056c0a947038b9614be1f8866e81fb0c5407e440782b606f20fac2730016068402b81f502b606da02bc27300ae1dca0dac1710e7d0466005874b04021c0a02bc1a100161c14139805d00ae004414b8709049e046429782b70f02077c0da840687cb1e9c3d4868f07ca1a423d4c3e107da1a5a3d3c5d10baa0f742e9438b851e08aa17fc2ff07151c1613980e70e091e9614c82488e9316241b085f680ab04f402a8100894b1294096403f807e1c9239fc1570e9110ae0d1841b0856101a22dc045019910de181843684f309e422d439586360e52298c41d0a611ba601c86e88e53097c39f44bf883a1ca217dc2fb097d0b8601d82e085bf00ec16f47a3833e09223d0c1a3049d1e7e204846e85bb00ec16e479d8ea602f403a479b84e6039407f4799847a047411c4797855211fa01cc037007208f23cac173055e08e23c9c17704791b262088078884f0b6c37a86c906910a2e145842708e91e4618884548f1f05640af85008f1b098c331478b86220b62190c61903d6179218fc27b044d08ce10b828f04650bee17d831f06421b641714789809606523c3c04903291e160bc823c8f07033c00f80d28db3008c16c410f821e1b623c0c1d703b6054a3bfc25b04891df6007801105aa184428a4461841607e43a98075047f02d411f437b86f61182088c0d5022203423bdc1770326035406881110d891de6264849e834f06fc0db841b034d1d9e09e87668edf10ac37a472984061ca23b3c12f00e913d63ae874f09e91c7614f82cb05921c740e9443786de1dbc21b847c8eb30e7c243847c8e9f10bc23e812108fd0b9e05a82e68e9b080c226471f88be1034234422f8ece08ba2a7c4750a9e08c2230c46108d51c76088823a88b704f4097875308b51c6603c82890d691c4613182ba88b71cd41644437854210da0eac45b0a8105460ea81508d8f0394125415182a20692362c20f0e39125e19a82ec8667086410d84968413082419987588d871b1c23746b988ba0a2423b46a5840e09d416844bb848609141fe80df097613fa33cc0bb0de5190e1b0859c8c83177420a86088c7f0e4c3a1462d850618b415e44e386560e6427185128c73029404f852a8c6b198417c463188c6097c35f462d82060912313c42d08f907960f2828b0575185e0bc83d48c230e7c1a4452186ce19b220cc28f08e90be620c82f90a4117263488685090e1a522e2c3690c91127624e83848b23103c33745818cc218dc2b986cc8a0b0b4428282ca8ad30d842d1455f8b460d8433a449b8cb6126a1e0c3310781156e12b812b0579155e083810908ed14fe2e4853e8a930584113453f800e004400784fc8a2f152415e4505853a142210ac07300de085224dc0070935125630b8516851b0a2c146849e86330c6424a850482fb076c0be4423884611d228bc011001e001c28b4539880201ac29383988a671b2c23a449b802214ca1edc47508420f6a0cbc197093514de34283f10b9d045e08b8097018106ce0d986c30b2506ce1ac83690b3106c61548250805f06cc0d8802e849b038c153824c83eb09ac0fa8205052e01d4071824c8a6b196c0d081a3000e14ce007852a8a63106c0088502859b1224166452f84e61c42009c57d002514962b885248a4715fc291451d8aae147228bc55f0a2d14ae2b4862c8a2b15b428a45038aea140a280c5810a0113f62ad84fc89d3159427442d580760b52182c0390cf10b8619082e085bb0c8416e42df86420b7a008c0110609001e0038304801f003c18240138c7e004a292c6350025148e32080128a3b164400945178c22004a28ac6310025140e31c80128a03190c00944fd8b8a004a274c62700250b5616a801285a70b4c009400189d20002265c4e9099512ee27484ba85f3145c17c406b8a2e01aa262c517098913ce28b851489c7149429144c98a66132225ac5330969010e29c8042892f14e424b44b78a6e12da267c4f3099d116e29a845a895b14fc25644b18a7e138a254c51d0951020628e8080861314ac184445b8a62116a256c52f08b50c2628083088953140c18442f989fa0be2040c4b1010101ae256806a893f12a40354001893e0002314c74d0e9d0ede24683b68853098c38f430b8c520c2a196c5c90d8905ae019816a8633) (ReplayFast.packedGroup 6 0xcc1c086bf024a04a429d85470a821364365803f09e2005c392816508ea0a2c146821b084a12d403d80ae8037117439e83ad0b72099401983810d7e0494094853b0a8e150436584f10946005c23a84770e420714255806b094e144c25c852707320bdc1ff832b067a14b410d833301c2026c1a1801b01e501ee253833d00f6145c1ca45b9887616e23e6c50d0472202c2e647bb894a1e86082855708b208b221cc21708ca20040d04109857a0aec03e810882a7078c0a9430b80960c2a0a9c26302a501ee018807a823b00e421c404d823a01320f7c27303dd1d8e02487cc8df709bc37d473184e61e82126c27b0499116e0a1845a8a030eb428046c984ea06ea2dcc3610033201436480190d39148e2dc835f0eda195200cc5a30afe1cf41aa835f0d02195402583e30d320b6c1758763066e01d400c817507ad06d62f8815d0f7606d411380a3013a148a364c6c9101a1cf4364845d0e621afc2db88050fee012c3adc35f0ca51cc640287310d921cf429d85470d9613c43a1839306aa0d7c33f86530eb6012c2e787f7032a16dc0f0826505751cc63648731101b0d842d04731900a1b24144871b8c021f5c40146c986c2201440688110d92203c1f587308d93098c0f5871b0d9120461f5859c901f117413286bf0a76151c36584f108ea10f415d476d80961fda284c76d0a112036402828904fe0f8c1f585fd06aa16742868239101705dc33e480986be1952403c30d071d20163d4854b02f113f6080805b09f9200e1aa867e8e13003c00387088213042425241e58a76151c36584f103ca1d0a400c2430fff052c0b541ef81ca03ec1c383890f4107960f282bd021207ba3fec6c50f0e05cc0c647878d8a1e1c03a46fd80961bf23fdc04b0dba034405c82e08ff310c403a47f78276028406a47f585c21b720e7c04b032206540e786c507ca1fce05b80d28fe3011406a47ef86aa192a3f6c7d70fd70d5433e47e986aa17323ebc0b90f961cac37887d6857f098409481e9057d1cc62d985eb063f057418f46c984c61b2235fc2650d7d14c63b887990e621b14298818c8fcf0d5434047e58b7e09c42d344fb847602e42e684fb0a291f8600f802b092d1f7e2c5826f0b0d1f76058823a8e7b11c415c873c8a9f070c0e2854e817702ec1a6473d87621d7a2e7c15f02b2004a21cc7990d8a062a052c2db0bf1027e2d385bb00ae027c05284fc83b3076421c453182b2057c28e41538e3e054a019c3810065134626881f08a030d9c3af8596863f028418f43b187621cf21e7c09d014614021d8c3b10c3a173c2fd83cf0fc1145e16b809b068501ee199807a879f1a2c33682890eca0ea40258517079e16c41c080330ec2048c2a380d509e2027405187210a4a07840a643cf88ba0a2405080d501a2048c05482bd09d61f7c26c86cb0d0e0f3c11845178d16099428b80a10b61145e12981bb0e190ec63f085cf06ba17dc30c82890cea1f742d683b1063b094c131831d0bc90ec622e8289076211ac1d783b30a2e1d0a1d8c53b0a8e1b2c27883b10e8511e60f08452863b0574298431b863a0c6c23c47e3896a02ba3f0c4f70a6d1f7e14484eb0d961d0c1c981630ec904ae095826505791f76095837d00651f6e2f882590bb9152605185488f4303943d0800e8df7056c37d44f786ba1c0a1edc3630c91058e36584d905b613dc0548231045a058c22c83da8fa7079c13082ba8067099435a8760806300c401982308f7b079c388403f89b21b2c01f45cf8b9e1f4c01a80450fb605dc28487990f7a01d23edc5cf0fa6012c16f872b07511f4e2e787d9075202e43e5872b0de21f4a3ecc09d016203423e6c33905d5173e2e787cd0d0e0ea405c87cb069e1e143ebc09d0fa7028c16a47cd8f9a173c04e80a30faa1f4c1d447d586ba19c23e9c0b9069e1e1416a47bb84de17c22e7c7d307d2173a146c1e50f760af414682c08fa70d743e8c3e90b951f3e1ab866a8f9b0ea43e5c0b9080f03440678085080d0ec61d882bc8f930b7c39547c782b2057c29247c5857a0aec03e81e309491f0e0ac815f0a551f060ac815f0a291efe1f383df0c9d05f611e817d047507be15d82bd03de12923cec0350f391ef60ef83d4851b07bc14647bb824a04a424f40cd80b614aa026c06f02260334010804c8f67001c00887b28f730ce43ae446182ee11823dbc143026601d23dac0b301a11ece007851c8f63001c00780110a051c1600387048f5f1b1435347ad81721c2a3d5c44b011a113205ec075056202f23d3c039056214223cec04700e91df61d384848ef71e2c22745c586c217123b3c42f07ad1d4e154870687e70fcc34883ef0ca50fce1f983eb0c9d184616d86108e97001c00780110a291ce61fb83f10c9d1cd621787588e3b10bc2254709802213a2377c71d0ddd046613f848080af046402b46e582321b92087c119021d118608c84608e0b04643be46ff82321e7213cc11904f113d608c84f48dfb04643bd46e982321d9a362c1190d89141608c8504800f0464003400f8232003a35ec1190e69004608c80108d5304643a9408982320222158c1190561196e08c87088c8f046437f43b782320eda166c1190599142608c86fc83ef04640fb440782321ba21f6c1190a110f9608c86bc87170464354429782320a5a03ac11900e904c608c813085f70cd417142b78502))) (q (ReplayFast.packedGroup 6 0x11a2052c2a9090211fc3bb8239074a01ec0b1401f86c20ae406180e10f2a0e7c05e8627041e1d4c052827d01761f0c11380a7003e1c1c0c582350e15029609f80a503621aba036c36106ce19b4036836106b61714335861107c619c2036c3610cda17dc33a85e504c6030c339806d0c0a118c10b8281033202ac335839f0e6a189c098872f057a16b409180fd0252126c16f8387017d04c6276853d08d60ddc09685c480db0d84339866d0cea1794131806d01c30d6c335406d868a0d841cf87070eb209fc15582ad0db601b4107833b01c216b409382bd09da14f42e283bb02620ddc3cf41b1870e126a0d5c2810e521ac409541a182ee1d9a0ccc46304c6136c26c84b10a7a13ac0d54165885e0f5207fc0ff010603ea0b1c1b1049209c407441318672115205fc3a5017d044e08982b2825b121c3ba4129890e0cd41cf83c281bf087c06f41098d6a11a207ec3890781038609886af070e02942168704815b181c14085fa813f197404f40a582620e24357409f8c5e15ac366407b880a0542032c21d0332010202ec74307260dd2019c79b00ba1cc2018c7db04c6095200dc35506be192a00cc0170032172c00d85ad0b2e19d418e80170032172c00d85ad0b2e00c418f85e48063005c33a801b0cde159c32c80a502ca0eb4331853b0a8e1b2c2788743021201943e2401b802e165c05281650032172c076866f0cea099400d85e507d619cc2e583ff0665006e33a845d0cde06a4331853b0a8e1b2c278874308ea0e4c210801b066603f415e8335009607840918497089e135418886ac80370fac33940198a5e005e0b28019002e006c2e885b30b3a0d7c3b6864e803700642b9866107d21a3c0b2859d002e16cc09d85b90d22029434980a1003617ac13d803104b2182402b842b03de140c02d8101070e0e243d840318b3a15cc33085b90d2216cc09d801b0bd6117431b83ad03ca11ac234837706f20dfc39c835509aa040417c867b073601741fc87b0803711741d682630f7a079423584eb06ee1ce4365863f09a9005e00c807b0bfa167405281650062198431b85730d260fa400b801a8063174434985b90d2215d4019812306aa0d7c33d864f0096073c069815f02b202cc28140198516029403d83f102c6059400c80e10062148c2eb40318062094c00c826304b20f7c1f781cb015a16ec2e985bf0b4e10ac04f813b00ae0cb40f784fc815b098c025876d0ac216a2018c0190062175c1ef83ef051900c62dc83ad08ba05a41ef83ef027600c427584ed0d9600fc29e87430f1a1d841c9837709aa04a2018c35507be11742dc82bb057a01f401880ad0aa6153426f853d0ec201e419f83c9095a086410d81a100ca153c09680af096613020d0c07d03e2134c26b84c9098a05ac0968105046104a62f1827b039502b603e84750aae0714056403185760af403e866303c614ec26c86cb00620c6c3dd40e187be0fbc15280e104ae099430785d7036a1a62070c2bf075a0aec15e8129024a0ad422e81a101c214ec0e28532854b0a9415fc4ed0a7a068415ac5d7051b1a6432a835500960a3434042a584c20eb415f82bb057a07840f1812501c2175c34c8655066a012c36e8193032a125c1e8815f0ef503860d083550a761364365803106361d0c25580e10a260bd4195428b814a01ec1f881630b72059430085bd07be0fbc1aa85ff068617d20e5c5ab0c06178c328813b0142015c0f7842b09d2016c14581008343117435f416382ca16241f885a30aaa163c2ca80e10b0616142dc85a107be0fbc3b8859f0b261dbc16d83350ec61c8c17d86dd0f6600d41c483110396068427586cb0c7e058a0e5c25304c6161c0ae84be83430af415d812303c20ef422783a10ff1038622e85b904ca1afc29d83df007e006a056c1f1098604b203dc07b01c200640b280ad039501ee0708165054a006423882b9015a01ec0d086990bae1e4c39980b50e8e0ad2152c019015a01ec0d0857f0bae1a641528732868717e4025828d85b61b72052c0a502cb11c415c83b10e7a165a052c28904fe0d0c052859d0cde17f400c828d0ba202b603d8164814b0d0c1f2828904fe02942fb83df0e061ccc33840a58512006405680a487ff012c2b040a587be0fc42ff85bd00960d5405286dc87cb165c144858901c301ec070434386860e56327835f0cdd0d461af859286870a241998343015a0fbc2fa40ad84fe01ec286835504fe02b21a1c3ef0b2502b62cc80ad0f990cce1f78648861707ac2ea42f78b4e09ec2dd40bf86a202fc1ba42a7882e103427f42a5854e0a9436283e500ea01143a280d2805b00b4169428d8096143439987f485170e1c1c48006839700e40b4835506be028409d80cf0f9602c405a85cd0c961f043fe41a188ba1afc29d835506be1b2c01c81a103961f2c2e686fd0c95072e04e80a309f609fc23a84210c2e0b54395851483431fb42e9416581c202b61aa835f07e202b2079c27f0fa502b6347867b015a193a070c0190b3e00e4070858502ee14c2070c3f10b3901ee03583e90e7a00641e680e10fae0b8403d87be81c30f7c2e8407b8ff61f84185406b87be167201fc21709b2138436581a1008211d40e5840108720e642658528802f005c12c821708ba16e401986bf024a04a429d854709b2138436584f10342010423a8721038614e200bc45d04ca) (q (ReplayFast.packedGroup 6 0x1a2c234845906360ca4068811101520b3411740ad84d206c202ac4db0a7a00f4345866d00aa055423784db0a7a147c34584690682115c1e5405589b614f401e81510bf61a2c2f4822700aa0e042d881f504e2187430380ad042e066202ac46f0d1500f609485e90d16094c12e82670e1a181c2d8861d053200f40fa80a105161e9436382c7039a053c0d287c704aa084c17f805482530ec411e85b10a6e19b4050812906be193211ec5e90d16099c346845d0cda1a14331853b0d960ea43b283df03dd05460a882dd0479054629b817707be1a1203dc15100f60c0c3be42dd81720ea210cc45b052e08ea0d0c1a10432012c16e430b807611fa099c30b02660a1a059c18501650cb601d847c8653012c192c7650cd90c8617080d285070a0c09282bc863b1a1418dc3eb0d110ace23f847d089a1eac090829103a20a4c159431384b6092a185c2bf05920a6c17043058456011414b4301852e0b3a17ec28d09010b16162823f05b50bee05a8074841710d434e416b81e206c409982b4811f082c0474003800605aa078c00301e1036600180d88103000c04040a580060292016c003005906c600181b085f3000c3c342f580061ff210ec00304390b8600187b68433000c10c42df80061bba16dc0030dc9043e001810e85b3000c37f4279800609e20f6c00303d90b4e00186e8859b000c36242bf8006141215ac0030d790ac600182d2854b000c376429780061aa2044c00301110a4e00182b08523000c32d428d8006191a145c003059907de00181f683a7000c0e9428780060fb2136c0030715096e001829680eb000c03a425580060c020cbc25b032d08c62c8867283b30d842954163879a07620a5c3cd029500060b1800082cb059400041a183420002115c7330001087e3c28000843b1184000421b8f72000210cc7af0001083e38e8000840b1bac00041f1885600020f7c427000107b627a800083cf1bd400041e587a600020e7c76f0001072e3a78000838f19e400041c3872200020d6c75d000106ae379800082eb05d4000417182e200020c2c2db00010606218800082ef05dc000417d879a0c120a9c3cd030104f61eb800082730f64000412d879a1a8a01dc42f000100de1e682e0806b0f3416f400b8d4e0002004c2690dc5000e0058003001214ac01d8035006e0d541ae835f0ada15c42b282eb0de60cd400083e30af904a609c876a81e30b441658205052d03661368081027a1ba414b81ce81030b2c1688211052d00063ea868701b21a5c00086210ce20d8400c869b090e02042cf857906aa03c433e81450cb61c1a06cc43b0d450206000862102a617fc30580810d31007623286ce800306ac33e80010d36070c09482770faa1a1c245839f02fa167c0a38737078610dc4034001838609d42f6869902521a5c134860b02a617fc13b85b504a61f54332863b0aee0a3c2088463042e01e438081c90a76151c2a280d901b6037427086cb099e0cac0208065017e143c28985190336000402184ab00a60e0c0f68329095200740d64129838609a4305869902a617fc10b82750bda09dc2da82530af210ec094859f0faa1a1c0a381ab0cfa04b434d828f038e14ec0c241c788c61384365804101fa02fc3bf874308ea066c06e84e2825b0e7c096412986ce1a1c094868e825b12341e1833b0c8e111c167412982a617fc21d81c304d2182c34c82750bda094c2bc81c7007e1a6c09481ca807f118c14783f1007e14ec331412982520edc09641cb86d219420e3c35b0cf9070e33883610b3e1a3c33881c30396051c0e382d083871f5434381c30d1d073e0fe82c8838f071c1f885d283970d7434341c78af21b941af835506c2194433e859f00961fca0e1c48d0d4105ae16882cb053a1b920a9c15302d506ae1aa8670830b18c4338415382a6072a0bec3610ce1054e0a985790a1a1aa40a180b901a6011c3e441538faa1a1c0a9867106c2167c3d6816b8fd619c20a9c69b0c4219c400bc361002d052e00680b102f903c61b0835506be006433e865102521a6a040c6650c7615dc12c8463010207541ae83610a8e1a1c2cf86bf039e16d2040c46304b20a0410b81d50a8e11ac2348307002a136c26c84b109d6091412182bd06da0ff41d980ef09390056231825903aa151c234846b060e0a0410b822d0456041427584ef09c20914121810b01220db40e3814b07fa12ec27c80430d9a06ac07780f1098e141c00a816b07ea0fdc0c28325010104161408217045608b4231825908d211ac18382b7057a070c21f818500fa031408283b309a212941bd815283ab0a0410b84f109be139c15b82bd0456090c31681c300fa06143bc87fe839f030c0e7859f0ce2174c3b6835f0ca1073e1f8868e839719c41b0859e839309143608468836b012c0c84027804e0c4c16c40b381660d3a0d8c2d10592050c14b419788ca091402080d901b6065a0d7c4650831058e217879682af092c0d78250827f0754236413188be102c233410d852a1e8a07ec293048a043423b40bf8522090c0e48474817b0bf4181841e8177079c18540ab88d611bc2318640814b05143db83b080db0a1c0f18710803f007c1b083670cda121c339836100730fac337401f86c203840368361007214841b086750f2a02f403780a50c0a118c2f2826305720e7c00f867309020c84208827f02ae) (ReplayFast.packedGroup 6 0x136400281a900be19dc02e805b0bee0f9c10b82810c9208b415e83ff018a165a02fc61904b20a14080405b840601741f3805b0c921404141405d80761d3202cc00500b200e433980258e06081c13a815d0d9206fc3528025010603e402f4059807219cc002802f8cde0fbc381864904060cba002c67501ce00bc2fb80cd06d619bc002867702a2186402c85ad04f60fc42e581bb0c720f7c04b40598012181412f80cd06d600bc2fb80050cee118c234854709e21c0c066815d0406016402d859680b30d9c02c81b10231001633780090c0a0174076825f00f2151c27883f10b96001430c8019050a0162002c20302ba09d409982bf01a2001414b829b01fd01760048605035216b402e861904b20a1406f405d84f6074a017c66f005e0fc42e5402f8cde00bc33b805d0a020ffc1ed405d819a06c41ef832c805f0334017805d0b2e006430c81470d490176066866f06b6171408183df0cd600ce0c28756805f0024302802f0b5a0c7c280402f851e085c076825f0e520a2c0a1853b01ae1b2c02e4009801218640a7859701ce081c1b38032801319d402a80090cee039c0f880190cde09bc38183ef02ba080c32480950b5a00bc25f80fb0935025622e8265024e0d9c141840902121c6413f822b0bed0166132872c8013039c004832d00ab0f7c337400984de025402a80950012186413786770a5e172c0ae824f0e2600640cf812101ce0be42e2405580b2093c0cf805481d307dc2284009812a09bc33a8009049501de09b814900e9002604a80090cee096c03b8121056a09fc1c9826f0c56117407880ad006604bc091866f0b2e0a643a185ad06d615342a8837d0a7a146c2338131076a0d9420784130631025608d8373012a09bc0dd8702812b03dc04a802f01d1016623d815704de092c1b982490346126c08d819f00ea01643b9816101d214ac0178639021e0c3c1cb416184de092c04a822682af0574381410f84de00bc36383150a5605840df40558cde1c0c1f583df07de015433981ed0c91040e1ad85c506ce19ac0fa823d04a9037e22e86190c56040403c846b060e037c27586cb0e8611d41fd83af05e5037e183845d0ace18ac15e82bb00fa037c23a855707f6071418140df860e154c27383b3070a0bcc28583fd096e091c121810301bd040622e86190ace14ec2a386cb09e211d415e82bb0aae01f40e2852f087a0c8a07dc367045d03960fa82ea81c7084c01e40cd883a106c24d4085834e120202dc0a703290126024818e80af0b34229405582520ab4242811b02ad00ce13580f10592052412d402f80ae09cc31c8055019a00cc2958161049a016c07180e501f606fc0db8311033e00bc042807481f702243d1810e81cb09cc24d85350ed202240db40cd80ae03ec08080e50199039e01c867280ab039c02a432987e21a52023c0b9028e034c02382970a190c961af867684af07d40c2810505c6094417587550db104160b28149026e095a031c0630209075603181d4802b018c00a419780c6065a18cc06306310a9e03182a68647018c268431d80c61f1218dc06309750c0e03186cc85e7018c24e404380c6010a178c06309fd0bbe03184a085bf018c25542d980c6127a13cc149052d04ce09982be83a709e416582d1053a0ad204fc3610b0d01a616c82970e75019e10081490079018e17982f105de01a403380630b020f7c04f415184ea0b7a04fc6610606054432c82f305e20bbc034806700c60d541ae835f013e19140c281f506360bac36c830f06220954128844b08aa07cc0e9431b8cb20bcc17882ef00d2019c031835506ba0c1404f42e3830a0b8a182c18503ea0b8a0a8c2f305e20bbc034806700c6160432c835d02a205ac181c3eb0ccd0546181861502a219a2181c65906ba0bcc031806900ce0bbc17881650cce0fac2c0413d88a6062409e408b84da022c12a42ff82be028c113428383ea115208ac25504a204540a4825780ea0a1c0c084528393051c128414388c6072205fc465017d03f623280fc820f041c3d040a584ae0a0a047c143011d01c603880a485bb0eb424742d3875a124a14cc3ad06450a561d683a685170eb41c6403d878600f2138c3bd007909b61df803c84ab0eec01e4251878a00f20a2c145007905260a4803c826b04d401e4137826e00f211ec39b007908be1c3803c828f051c01e421b877200f2109c33b0079080619b803c83eb0cd401e41f3874200f20e6c3a3007906c61ce803c834f0e7c01e41a5866200f20ccc389007905ae243803c827704ec01e4165891a00f20aac48b007905060a0803c82a3005c32c4139830a04e20a7c26b02d504be13580f1025e0b4c15a8295059100f601e8536825308040f9807481930b840b980c90dcd002e182800a81ff020c0d340d183fe09d4164405581fe09b407d403d863a01542cd803d07fe0c92053c0450f4d025e0b8816480ab0d84336403d807a1d7c3364005800a00340538226807b1a14192803d0146027429285370f8e012c0c883df02e100f62f4868b0d0a1054094853700aa00f203dc1430fe101561ef83ef07d61934344804b091208340c9821b02ea0a3435d8074807b015429b803d025205442fd868b0cbe18cc2b7861d029e151c278831b07be0fbc00a864d0c0e012c06880d50222048c16682bd032a064c13f87c70166025c03d8250829f)))) (q (q (ReplayFast.packedGroup 6 0x4fa093c67302361804001880c8237188c08d860c823b005c339411b822e16dc34e867306c218c42d0853b09b21c6c31e857b025a005208bc117023316841b08672822f0284089813b0ed60fca089c35d0ce5043e0cf8030821b0274364406f822e0304037831282170d5430d409381a6024c06a410984ea00c2081c14700e301c4018402f82aa00ba02ec0190b1900be02e802e80c7085c140825908c6009415e82b700fa018c121862d03820c8a031c4e509c2137429d8062820308240184067834e019a061c1f50185022e0d3808a81ff0d5438140fb830603e600b870281cf0dbc01e40e587e21ce40c2867a81bf07d40e4409182aa06c404840cb8b320d8433540c9829a054a063c71103d2098c38f831d05de0dec153821505e103163f180de818703bc01e4041842e0a3c020409f840e00c201ac03509010256135810c8123019c17e405f882a017a042c1750e8100c601885df0bca0d741b08587028e0d542f3835f0bc6030c2f7816503ea0254128803d050e08f43144031812217ac1f585ef006217742f2835f013e0d7400b85e30be605ac0d380848123179c1aa85e4810b021401ac0e7052100c601a85db0bc2157401885f1004b0a0410b84eb09b208b4276853d09c2118c12c8015048a11a4235810b012200941b68307063500c601a85db0502090401882bd0246179400b835d06be0d542f985e30bce069c2f583eb0bde02d60b580b481870fac2f540b583ea00f2053c1550109011e0b282cb014e0b2201ac5e5008e0d841ae8034814f04dc143408982ca0a0a03dc16b0359011e02385e480a707d412a404786ba011a027c16b0615011e04f85df06aa0d7c2f385e3003f14343938021003d00d61aa835f0b0e179c02385e2805b014c0278217018d00ae0b28077059d00a61018788803f08d40ed80750f3a007a010c0c300320b9c33b80b504760b9c09080b5069a0d54341400d80960392005c00b0e560084005800d01721f2c06586f10fb20b52010c00b01461f2a006c00d001602e4069804b008a1c9c0b9817700ea048401a834a803f0514069400d8a1a002e00f800b001a05bc05380210f820472010c67b00f6002c0b7801f0f3219ec0d083eb0cfd002e005801f004206f4158802b014e00b40c580d5011208e2010c021003e1e9c037800b005200b433d817705ea01ee1ee867e8053007c3d380450fb10086325835f0cd5002e010801f0f4e002c014801f0f4e01143ec85148017007c3d38045001500a6022864b01460d8c0a280d4804300840bb81b5037a1f02010c04b006e0ba200fc0030c360344341400b82de05640c8400380060564001800b018a02e40588021009603fa005c07b0e4e007c1ae800302b2000c0a380d5005203e4058800b006e01ec07d82db003e00b428a835309d20b9410080c880f7000c0b980f9001602e401b816f016200b4174807b005203fe28a835909d103ee14e823e803f000c00f87c281f31b9c19040c9852e088416340c58006061c0228297046d000e06280c90006034a063c065032d000e00180c5018e01140c4830081e3012c06940c981f6000e06380c5000603c416d82c3047d031606280c881ef0b6c3c440c781fe0d6407c817301ee02d403a807b018e02c407f816f0016028c1a28037056213a41728357040103de07c817305c203dc06940ff81f205cc170816f01fe034c3c1801f008a01a428a40ff81f203ee0b9807b016a031c16d819480f70b8403d82fb019d03e6162818b01ef011414b85088017087400540f183160324022830081df051409a80748117021423e808b04da0a4c14881df0225039e0a282010079037e0f481e305b103660b8813881af07d412840d181860062066c1f5089503160fc82e0815b05940a382ce812f07d409d8250807f00fc33b4083882a11ba01fc03f06c21692038c1650d4900fe192803f0cad01560fa82ec807f012c34a83df07d61a7c01f805502e20f3c08880d500e201d202ac69507d61a7c02581b503261e3c04182cc807f05d437c401f813a02c410c400983620cb2002c0e700aa00142f28675007e186404b8677007619bc38183ef003e19242cb8009017a02b4062832d03960a52062c205039e0c4420f40ad809607d422982ed059a1e2c0518110812f19bc00c878d08ba14ec38183ef0d9619241b381f506b619ac0c282e305d604f436c84210eaa11cc1c98254807f015433780e7007e165c1f7864906ce095c070403f8cea015433780e7087600142f280970e06083400580ad0bee181401f8677038607b4199409784ce09742d680d90c09025609b81f30079020e04e811080f30834314405f84ba1aaa02ec2a3051a0b6c0a482d0805f0b24165813705b500160028674801300ec1594005800a08c401780090e06016e0ae81770406063202cc5c50b2d00be017867300b2016c0fa83670b2e0fa41ff85ca80b700bc339800508121f44101845480b30f9c324402f8b220012012c281042e118c27584ed09c214f4121802508d60f8c1fe830707be18d2004c0090bed009612f837a8013015400486050c56159c00280590c32001420480390ce600bc0124059842e118c12c8281002a075426d84d90a8e12c4275846b0486091415e830706da0ff41d980ef05e50016073852f0b96057400486050cea118c02c861904b211a42a384f10a76) (q (ReplayFast.packedGroup 6 0x110c2018441062a01140bd80e700210116077844308820c5408d804500ea04a40b5811f019d05ae2218441007904a609480a082d305fc033416786de00fa09fc13f029e0b4207dc0ff01f601d20b1c01706be184a0b0c1f502ca1b42038c07700e1057600b878082b702ec01f4129825200f20abc165062a040c0a9804c82ab0d5425e861a82a702f435b412986de1ada026c147029e011c16881fd050e048406180a1009a089a076c185016a0d22024c24f0496075c0be810700ea04a4024406181da0182075c0ed01d50146028816882a306640b4414f84ee05a2050c0a102d1053623882dc828711c41d5403f88fa00fa09dc481007d04e623f803e824b120c01f4119839a00fa089c155007d0436155803e820f0ab401f40ff854600fa07dc2a1007d03e6157803e81ef0a7c01f40f5886600fa072c42d007d00ee01d803e81c311ec01f40d9855200fa063c489007d00061f880008113117423a406f841a022200bc0170031016e00c8618807306c401f4035834a1e4200cc66f07be00e40178019007e00ec002816b0f9e079c1ed402387d600ba00cc05b057219d423880190cde001424882d30f1a0f7c29d870307de1b2c32481f5006a0b8c0c280d905d6008c29581c7069217dc1c986b880b70ae433a8471000a124421d82d300de19bc1f882b9000a11c4248843b0c0a18ac2b385cb00c6016c2fb406f805e00140b5803f00de110433780190b8a00d41ef81e680df00bc002816b007e006404d802f000a05ac29785c5006a172c0fa806f00ce113c08681130232058c0138304817705ac01f40b5834e00fa007c6e10cde0bfc05a809d0a0605641aa835f0cf6193c00780f6816b0ae436b80a98cde025e3b5809186be193a045c04b041a1e240a6804b02be140c04e87b4809f013c1f4854b03ca1b54072408186c219ba03ec0b1080d01b60b2825680cb059415f8279008d013e1fa83f107d20fdc02781830c9e1a4430f806502ca1c0c12b875080cb060c27b404f81f600fa021c269010100d61b080e0803f187c00b866e803b0f7c1f485d0801f07cc2d740078022001c00780310a7e0b5400640158b96007400b803f06aa173400a816905ee1f942eb83610b0a02841ae835f034e04ec3e585c70b7a10a405a8132802b03b41aa801d002e00fc15c85d7002a03d42e683610b0a0d741af81a70b8e00d40b5806c802b00741aa85cd06c216142ac85c3013616fc318853b09b20d741af85c7003e16f400a83e300c500761b0835d0b0a17042eb82690b7e09dc0b4810904a61b4c027803f003a16f409c87e8805b0d7c2e3401d87021d8429d86cb09c2151423185590b86085c1478041003a03f4016824500ca066c1c980dd01b601b40b2835506561444287803d0932010c19382d7082e12a203dc52709e60d54195406d82f204ca027c27702aa0d542e681a7007a09b4186838f06be02442e3400187d60fbc1ef81330b8e07d402785d701f200fc0b58001041e01ec2df81e100be151c278816b0bae098c1608711024609fc257817f062a0942027c3eb02660f7c2de806d04fe0a24027803e80db175c2de807d00da020e1b085ca80fb098c20a84eb09da136429e846908b202a4116406d8bae098c2ac806d057a1c44091807d03c207ac05d80830a76136436583ef07be171c0fa807b007e117423a8743020e10841c982ef089e09c4294831507320fe40bf407b83ea01ea041c7110176098c15e806d0b0a0ae42ac85c30106198c0638377007e04940b5808b02d2173404b83590b8d02a605483ef0b8e0f7c0d580ff0b990026004803e828304ec0b4413f828205a201fc03f0652176209ec25f0ded02060b28081008d020e13180828167012c06c80b3054904e611287ca826f01bc14140df82ca037a040c25b0292020209ac59306c21922064c0c9032504ce00985d480630044018405b87be0fac02d802e8263190c3374031801e001c0ec851c805300a401840e981d200c202dc05b006104be2a48030825304a4018412d83e200c204ac095006102f60d480bc815706a4055412787fe00c208ec6a50061046e2b0803080c306a40304119834600c208bc1ff0061044e0dc8030821b06fc01840f5835209f2057c41b0061029e20e8030813709bc018407f82b600c2037c2030061019e0ae803080a309ec018402f8f52004e08c867306ba00bc3118673002e1a7c033865300a2004a033c35f0ce5004e2e7812d036a070c0b880ef0026028c3b54051805e188c08e869f013a04b4339835f0ca61dac0e180ee805f1a74028812d022e16dc134800300ce19cc1c08113005e051c34f845d08ce14ec365835f0ca6012c07881ef012601ba033c05108120ae4134843500621acc08685490df6004a028c1190226046c028867300ce027405185cf002605c40da875a80cf051c339876b0eb50146339835d014e183409380670d3e0a3c23282170ce6045c2db863d0af61a7412f83810c6214ec2a3854309b2138436584a30082091407e80bf035e11dc1b0840101b6037419585110a1e144c25a84cd00860b7c05780510466059c24c819d01360b5c20b80f500fe0c22053c3550ce5019e339835d0ce6045c2db869d0c1a118c12f811b024e085c0338803014e046a033c02f04ea00c40aa8673051a04bc33f80670eb504be08b85b707020cf4348820b078e) (ReplayFast.packedGroup 6 0x2e00580070226051c01385bd01ee0054165400b8452001c08980270b0a051c00a82cb05a203fc07d808d010e00f40698093016a0302003c01100b6001c004803100160d7c09a800f016a0d842d18263082a0fac00980bb03ea007c01e825503c2048c1bb86c2801f013c005c03100b6001c004800f016a002c1af8655006a02ec02280528017001c0078345001602d4008800906be008c00980bb00a2007400d801f03f6030a00dc2630bea158c301805f08c6151c1ef81d4801f001c00483eb002602ec00d81f5001e003402b8037007500e600f806480630024003803907d6004c05d8031007d01460a280e2803f07d400f8282807300e4027c105019500e602d835f07d6004c09387ee804b019c028808480230044027401d816a00fc012813a8023004400e8006806b0fac009401180b6001c008800906be184c1f5804b0c4607d4007805500ae0b3401a80e502fe0a0a008c0070022007605d80230025004602d80070046188c1af861303ea04dc00880af014e00e424a4001804e00042e04007804e175c01385c1000e016c004801d01760fac099401d8702099400483eb06be04cc2e3801d00c100e601c825480c307d401d80cd08a6102400881e10d86048c06b400f80e6003a003c007004e020c2c2405986c2016a027c78100b50126017802387d60022003c0090092000402d81410012009c0168023017607d401e8251023200e40a88011000e0394074402d804e00b2024c5c1004f0fc4004402583be041c03a401f8022095200cc1f5019a004408a400f8232030a004c66f06ba02042ce866f00321a44004861f06be193c1fa85d1001e042400f80810b3a012433783550cf6028c04e85030012187c01280268093002430f80810b3a051c00c869107ea02a42e8401f803202042ce80090c3e053c007854b0ba1006600c80090c3e02042ce801f0ba2022c1ca402180b2094200fc0190012187c37083e900da1ce200cc6d50cf5002600c83550ae6002401080190d26007c304838104c202ac29d84d909c2151c27880490bfa04c433d800b0a1a03cc2e8404988c60d841308281042e0d5438b82b7014a08b406d80c4803f0ae400f813100320d741aa867b016a028434885c9007e04ec0ef810701de038c03a4021804204c2012c15f02b2140a010c0190042023c1ae8141012d008602785d080131a4c15c80190262007c050869100120094028809b0702182409e854709e200841aa867b0a1a09fc07c855b00ea02ec0778213009100960988009003204bc0128227013a140c1aa867b001602e42e883e9043d009600c8693004a0e0415c8131001204bc00f80a10d22019c03f80210a0602743ee80b1029609fc06c803b01321824075813d06e6151c0ad84f1025500960988009025e023c05b807f00fa140a004c01901421a4409880090ba2049c04840098572007c349801901420094304809b00f21a441f4835d017600ec096800902721ec40838060804b17f434886370ae609640318281004a0d741f48739057602ec0fa803b08f102de028808f044d028615c801f00320d7c1f1835d06aa02843274079821a01e2050c0ed0cf5023e050813080c3040403a4027828e012c07880b705b606340b680750402023c0308027062e0d1c138409f86ba016a042c0a1044d01e6087824880df02141704059802200f4228836f02860382019c3df0065012605a803c808b004402280bb03ea0d841aa85a30d0202d406180f508a2074409240458066004400b862500de0112019c675006600ec00b862506be195403687e68067004401980170c4a059406680ce806719d400880bb019a2022008c0d100220c54019816500b207d403c804880b30c540688011013e00ce02d835f06aa02f400b801f092a186c1ef81ce8023034400b801102ca016c1af83550c26186c01983df003d0046002805901ce0dbc0fa803d028e030c03980d106aa005c30d803300220fa402b85c081cf03441af809f017b005c309405981a202f402c809f02b902f600280d1017a0572068c011017600fc05d816701a207d405d831502361d2c33d80af01ce186c08e80570001047605d80730232030c065411b81a207d405d8453020a084414380fb02320492082c35500b5039e05e80d181ce0c5432480bb06aa0194325803f0806111422180d081cf02ec2e2835906be165c335805b028e02d401e8443042603ec09240cf8caa0d7c33a403f816a00fa05ec01102c2012600e8048813f027c0ab810302ca0c541068153027d027e0b2800500cb17141a8404982ca004418a804908a6041404f8287017a1adc0a78047024200f2024c165062a112410d813f02a60472008c403062a05fc008804902120192024c0cf0092110c222840308820c54002801701a303d4077835f007a0dbc3148708819f0044024840308820c5424a836f02aa0012024c441000a04c43c0801700630f7c01d4011888a100c220831508760044067818302d203440ee807100620dc400287490f02157c1b080170aaa163c01d835f00c604d42c587df0091033e0088441019e01c4002878106c2005c2c283e90075033e00e8180802311142018315002207740c080d1003900462228403062a03bc00880cf01a305a40c640cf8206110c2018441062a00f41b7853f092a0fa4068803a808b0fa42eb401181de))) (q (ReplayFast.packedGroup 4 0x13413386630a761b2c0a3845d03ea00f41c9874308e609fc210804700320f8400a4003801600040b280050016000400180090022001c0b2820d027e099c331853b0d9611741af859302c2108423983930071000e0048011000e00040058165041a04fc13386630a761b2c0218003015a09fc044842102c2001400380090022099c331853b0d961d0c04484e108ba002c1af86030bea085c020824501fa02fc0cd80dd00f60f7c1cc40018012002c003805d0002004c00d80070016003402d8017030a042a00dc3df0011004e02d8163000d0046017867506c219d4003800b002e18942d180090066037c404400b86ba1c0c1b3805b06c600242cb864906ae0f7c009400780120fc400386df000e1404008800b000e0d5c1ae83db0027006c025801301a9006e05180b30cd5004e08882db00dd002e0038501000e0d8c005870f000d002e00483e100161b7c003400b8012060c00583dd0265002e008804b000608340058011018e083416482230f11004604f800680171c5406440078036002c00381130046004c106802b015a03d40088125016a06ca00dc00b000e044c07d81490036008c07180128037001c07d8149001603fc16d8009022602d41f5801304260082008c0f502c1002e00580070226003e1b080048017002400583f10b09) (q (ReplayFast.packedGroup 3 0x161400a8001022e001c22e81090012103c1aa84670b3214ec365800304fe0b1c03b8149012a162c14780690b11000e22e8423000500660088064802b04cc023807103be0582009c5690023002c00081030091002e0058007002e016c01385c10002019c1af861300520122007c13300020d742e5812707b5002e003805900b9000601180008007117423a842103cd0006017800b000605940078000801b0594106813e8007016c1b08001801600040b28003001a164c1af8004801b002c0008165000a002c000800d00da000c3b8400d80d6000e001800b00020594006802d000900360048011000e002c001800102ca) (ReplayFast.packedGroup 2 0x2c0018005000e0004004814d08760fc4007400b8a020002001c35d000300241f880010b96016c001800d0091000600483f10006001c00b800100161704012815c8017000c00080230266040c006873e8007000c005800502ca0122001c00907e2002c00081090022004c1c0801906c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292490 : (runProg 6 (evenMask 217) (s2292490,get4 s2292490 0) p2292490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h52 h60 h64 h90 h92 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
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
  have u59 := (R u60 (R u52 (R u44 Z3060 44) 52) 60)
  have u28 := (R u60 (R u52 (R u44 Z3072 44) 52) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292490 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1220,(R u37 Z2716 37),Z4046⟩,⟨Z360,Z1554,(R (R Z3260 u123 123) u125 125),(R Z4145 u126 126)⟩,⟨Z704,(R u101 Z1899 101),Z3675,Z704⟩,⟨Z969,Z2348,Z3938,Z969⟩⟩,⟨⟨(R u65 Z64 65),(R u90 Z1331 90),Z2806,Z4074⟩,⟨(R u90 Z478 90),Z1588,Z3328,(R u90 Z478 90)⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1997 71) 101),Z3816,(R u71 Z751 71)⟩,⟨Z1054,Z2415,Z3956,Z1054⟩⟩,⟨⟨Z153,Z1447,Z2887,(R Z4100 u126 126)⟩,⟨Z545,(R (R Z1632 u28 28) u64 64),Z3469,Z545⟩,⟨Z800,(R u44 Z2128 44),Z3876,Z800⟩,⟨(R u7 Z1132 7),Z2485,Z3984,(R u7 Z1132 7)⟩⟩,⟨⟨(R Z298 u69 69),Z1514,(R u57 Z3111 57),(R Z4120 u114 114)⟩,⟨(R Z625 u5 5),Z1817,Z3589,(R Z625 u5 5)⟩,⟨(R u90 Z907 90),(R u60 (R u44 Z2239 44) 60),Z3914,(R u90 Z907 90)⟩,⟨Z1182,(R u52 Z2651 52),Z4003,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1224,Z2753,(R Z4059 u114 114)⟩,⟨(R u71 Z368 71),Z1560,Z3299,Z4149⟩,⟨(R u7 Z714 7),Z1931,Z3710,(R u7 Z714 7)⟩,⟨Z1002,Z2370,Z3943,Z1002⟩⟩,⟨⟨(R u65 Z69 65),Z1341,Z2829,Z4084⟩,⟨Z493,Z1592,Z3385,Z493⟩,⟨Z772,Z2027,Z3825,Z772⟩,⟨Z1076,Z2432,Z3961,Z1076⟩⟩,⟨⟨Z186,(R (R Z1495 u89 89) u125 125),Z2901,(R Z4105 u106 106)⟩,⟨Z577,(R Z1654 u92 92),Z3501,Z577⟩,⟨Z804,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3880,Z804⟩,⟨(R u7 Z1145 7),(R u52 Z2542 52),Z3989,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u90 Z1527 90),(R (R Z3180 u58 58) u64 64),Z4130⟩,⟨(R Z647 u69 69),(R (R Z1868 u108 108) u116 116),Z3613,(R Z647 u69 69)⟩,⟨Z935,(R u60 (R u44 Z2243 44) 60),(R Z3922 u106 106),Z935⟩,⟨Z1196,(R u60 (R u52 Z2656 52) 60),Z4010,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1228,Z2768,Z4066⟩,⟨(R u1 Z398 1),Z1568,(R (R Z3312 u124 124) u126 126),(R Z4154 u114 114)⟩,⟨(R u71 Z736 71),(R u101 Z1937 101),Z3753,(R u71 Z736 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z2381 u106 106) u126 126),Z3947,(R (R Z1020 u92 92) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1366 u28 28) u59 59),Z2839,Z4088⟩,⟨Z522,Z1598,Z3397,Z522⟩,⟨Z788,Z2051,Z3837,Z788⟩,⟨Z1109,(R u44 Z2442 44),Z3973,Z1109⟩⟩,⟨⟨Z262,(R (R Z1499 u89 89) u125 125),Z2909,Z4109⟩,⟨(R (R Z596 u92 92) u108 108),(R Z1658 u92 92),Z3545,(R (R Z596 u92 92) u108 108)⟩,⟨(R u65 Z849 65),(R (R Z2222 u105 105) u123 123),Z3885,(R u65 Z849 65)⟩,⟨(R u71 Z1163 71),Z2639,(R Z3993 u114 114),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u90 Z1532 90),Z3211,(R Z4135 u106 106)⟩,⟨Z661,(R u37 Z1879 37),Z3619,Z661⟩,⟨Z947,(R u101 Z2311 101),Z3926,Z947⟩,⟨Z1205,(R u60 (R u52 Z2662 52) 60),(R Z4015 u126 126),Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1250 57),Z2776,(R Z4070 u106 106)⟩,⟨(R (R Z436 u89 89) u105 105),Z1583,Z3321,(R Z4160 u126 126)⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1962 7) 37),Z3757,(R u71 Z745 71)⟩,⟨Z1028,Z2404,Z3952,Z1028⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2858,(R Z4092 u114 114)⟩,⟨Z529,Z1606,Z3446,Z529⟩,⟨Z796,Z2056,Z3868,Z796⟩,⟨Z1124,Z2476,(R Z3978 u126 126),Z1124⟩⟩,⟨⟨Z289,Z1504,(R u57 Z2925 57),(R Z4114 u106 106)⟩,⟨Z602,(R (R Z1763 u106 106) u114 114),Z3572,Z602⟩,⟨(R u90 Z892 90),(R u60 (R u44 Z2231 44) 60),Z3899,(R u90 Z892 90)⟩,⟨(R u71 Z1171 71),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3998,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1540,(R (R Z3236 u59 59) u64 64),Z4140⟩,⟨Z689,(R u37 (R Z1888 u5 5) 37),Z3665,Z689⟩,⟨Z958,Z2335,Z3930,Z958⟩,⟨Z1213,Z2700,Z4042,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1221,(R u101 Z2729 101),Z4053⟩,⟨(R u71 Z362 71),Z1556,(R Z3262 u123 123),Z4146⟩,⟨(R u7 Z707 7),(R u101 Z1901 101),Z3677,(R u7 Z707 7)⟩,⟨Z970,Z2349,Z3939,Z970⟩⟩,⟨⟨(R u65 Z65 65),(R u122 (R u90 Z1332 90) 122),Z2811,Z4075⟩,⟨(R u90 Z480 90),Z1589,Z3339,(R u90 Z480 90)⟩,⟨Z758,(R u101 (R u71 Z1999 71) 101),Z3822,Z758⟩,⟨Z1058,Z2418,(R Z3958 u126 126),Z1058⟩⟩,⟨⟨Z154,Z1469,Z2888,Z4102⟩,⟨Z546,Z1634,Z3472,Z546⟩,⟨Z801,(R Z2142 u58 58),Z3877,Z801⟩,⟨(R u7 Z1135 7),(R Z2486 u108 108),Z3985,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z306 7),Z1515,(R u57 Z3112 57),(R Z4121 u114 114)⟩,⟨Z628,(R (R Z1865 u108 108) u116 116),Z3591,Z628⟩,⟨Z917,(R u60 (R u44 Z2240 44) 60),Z3915,Z917⟩,⟨Z1184,(R u60 (R u52 Z2652 52) 60),Z4005,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1225,Z2758,Z4060⟩,⟨(R u71 Z369 71),Z1562,Z3300,(R Z4151 u126 126)⟩,⟨(R u7 Z716 7),(R u101 Z1932 101),Z3742,(R u7 Z716 7)⟩,⟨(R Z1017 u92 92),(R (R Z2376 u106 106) u126 126),Z3944,(R Z1017 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1363 u28 28) u59 59),Z2833,(R Z4085 u106 106)⟩,⟨Z503,Z1594,Z3386,Z503⟩,⟨Z774,Z2032,Z3830,Z774⟩,⟨Z1080,Z2434,Z3968,Z1080⟩⟩,⟨⟨Z187,(R (R Z1496 u89 89) u125 125),(R Z2906 u116 116),Z4106⟩,⟨Z583,(R Z1655 u92 92),Z3506,Z583⟩,⟨(R u1 Z823 1),(R (R Z2218 u105 105) u108 108),Z3881,(R u1 Z823 1)⟩,⟨(R u7 Z1148 7),(R Z2566 u58 58),(R Z3990 u106 106),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1528,(R (R Z3181 u58 58) u64 64),(R Z4132 u106 106)⟩,⟨(R Z649 u69 69),(R (R Z1869 u108 108) u116 116),Z3614,(R Z649 u69 69)⟩,⟨Z940,Z2276,Z3923,Z940⟩,⟨Z1197,(R u60 (R u52 Z2658 52) 60),(R Z4011 u114 114),Z1197⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1231,Z2770,Z4067⟩,⟨(R u65 Z415 65),Z1569,(R (R Z3313 u124 124) u126 126),(R (R Z4156 u114 114) u126 126)⟩,⟨(R u71 Z739 71),(R u101 Z1938 101),Z3754,(R u71 Z739 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z2382,Z3948,(R (R Z1021 u92 92) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1367 u59 59),Z2841,Z4089⟩,⟨Z523,Z1600,Z3422,Z523⟩,⟨Z790,Z2053,Z3854,Z790⟩,⟨Z1112,(R u44 Z2448 44),(R Z3974 u114 114),Z1112⟩⟩,⟨⟨Z264,Z1500,(R Z2910 u116 116),Z4110⟩,⟨(R (R Z597 u92 92) u108 108),(R u101 (R u65 Z1692 65) 101),Z3547,(R (R Z597 u92 92) u108 108)⟩,⟨(R (R Z859 u89 89) u113 113),(R u44 Z2225 44),Z3886,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1165 71),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3994,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1534,(R (R Z3232 u59 59) u64 64),(R Z4136 u106 106)⟩,⟨Z677,(R u37 Z1880 37),Z3620,Z677⟩,⟨Z948,(R u101 Z2317 101),(R Z3927 u114 114),Z948⟩,⟨Z1209,(R u60 (R u52 Z2664 52) 60),Z4016,Z1209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 Z1251 57),Z2783,Z4071⟩,⟨Z458,Z1584,Z3322,Z4161⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1973 7) 37),Z3762,(R u71 Z746 71)⟩,⟨Z1032,Z2409,Z3953,Z1032⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2859,Z4093⟩,⟨Z535,(R (R Z1628 u28 28) u64 64),Z3449,Z535⟩,⟨Z797,Z2057,Z3873,Z797⟩,⟨Z1126,(R Z2482 u108 108),Z3980,Z1126⟩⟩,⟨⟨Z290,Z1508,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4115 u106 106)⟩,⟨Z605,Z1799,Z3574,Z605⟩,⟨(R u90 Z895 90),(R u60 (R u44 Z2233 44) 60),Z3900,(R u90 Z895 90)⟩,⟨(R u71 Z1172 71),(R (R Z2646 u113 113) u123 123),Z4000,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u90 Z1543 90),Z3257,(R Z4141 u114 114)⟩,⟨Z701,(R u101 Z1889 101),Z3666,Z701⟩,⟨Z964,Z2339,Z3931,Z964⟩,⟨Z1215,(R u37 Z2703 37),Z4043,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1222,(R u101 Z2742 101),(R Z4056 u106 106)⟩,⟨(R u71 Z365 71),Z1557,(R (R Z3263 u123 123) u125 125),(R Z4147 u114 114)⟩,⟨(R u7 Z710 7),(R u101 (R Z1904 u69 69) 101),Z3689,(R u7 Z710 7)⟩,⟨(R u52 Z977 52),Z2351,Z3940,(R u52 Z977 52)⟩⟩,⟨⟨(R u65 Z66 65),(R u122 (R u90 Z1333 90) 122),Z2817,(R Z4077 u126 126)⟩,⟨(R u90 Z483 90),Z1590,Z3382,(R u90 Z483 90)⟩,⟨Z761,(R u101 (R u71 Z2000 71) 101),Z3823,Z761⟩,⟨(R Z1072 u69 69),Z2420,Z3959,(R Z1072 u69 69)⟩⟩,⟨⟨Z184,Z1470,Z2889,Z4103⟩,⟨(R u44 Z553 44),Z1641,Z3473,(R u44 Z553 44)⟩,⟨Z802,Z2170,Z3878,Z802⟩,⟨(R u7 Z1139 7),(R Z2487 u108 108),Z3986,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z314 7),Z1516,(R u57 Z3118 57),Z4122⟩,⟨Z631,(R Z1866 u108 108),Z3593,Z631⟩,⟨Z926,(R u44 Z2241 44),Z3916,Z926⟩,⟨Z1187,(R u52 Z2654 52),(R Z4008 u106 106),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1226,Z2762,Z4061⟩,⟨(R u71 Z370 71),Z1563,Z3310,Z4152⟩,⟨(R u7 Z720 7),(R u101 Z1933 101),Z3746,(R u7 Z720 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z2378 u106 106) u126 126),Z3945,(R (R Z1018 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1364 u28 28) u59 59),Z2834,(R Z4086 u106 106)⟩,⟨Z509,Z1595,Z3388,Z509⟩,⟨Z780,Z2034,Z3833,Z780⟩,⟨Z1102,Z2435,(R Z3971 u106 106),Z1102⟩⟩,⟨⟨Z190,(R Z1497 u125 125),(R Z2907 u116 116),Z4107⟩,⟨(R Z593 u92 92),Z1656,Z3519,(R Z593 u92 92)⟩,⟨(R u65 Z840 65),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3882,(R u65 Z840 65)⟩,⟨(R u71 Z1158 71),Z2594,Z3991,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z319 71),Z1529,(R Z3183 u58 58),(R Z4133 u106 106)⟩,⟨Z652,(R (R Z1870 u108 108) u116 116),Z3615,Z652⟩,⟨Z944,(R u37 Z2285 37),Z3924,Z944⟩,⟨Z1198,(R u52 Z2660 52),Z4012,Z1198⟩⟩⟩,⟨⟨⟨Z35,Z1233,Z2771,Z4068⟩,⟨(R u65 Z418 65),Z1581,Z3318,(R Z4157 u114 114)⟩,⟨(R u71 Z740 71),(R u101 Z1939 101),Z3755,(R u71 Z740 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z2394,Z3949,(R (R Z1022 u92 92) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1384,Z2850,Z4090⟩,⟨Z525,Z1603,Z3425,Z525⟩,⟨Z791,Z2054,Z3861,Z791⟩,⟨Z1121,(R Z2459 u64 64),Z3975,Z1121⟩⟩,⟨⟨Z284,Z1502,(R Z2911 u116 116),(R Z4112 u126 126)⟩,⟨(R (R Z598 u92 92) u108 108),(R u101 (R u65 Z1698 65) 101),Z3548,(R (R Z598 u92 92) u108 108)⟩,⟨Z864,(R u60 (R u44 Z2226 44) 60),Z3895,Z864⟩,⟨(R u71 Z1167 71),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3995,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u90 Z1537 90),(R (R Z3233 u59 59) u64 64),(R (R Z4138 u106 106) u126 126)⟩,⟨Z678,(R u37 Z1882 37),Z3661,Z678⟩,⟨Z950,(R (R Z2325 u105 105) u125 125),(R Z3928 u114 114),Z950⟩,⟨Z1210,(R u60 (R u52 Z2665 52) 60),Z4038,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1253 57),Z2795,Z4072⟩,⟨(R u90 Z469 90),Z1585,Z3324,(R Z4163 u126 126)⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1974 7) 37),Z3763,(R u71 Z748 71)⟩,⟨(R Z1046 u5 5),Z2411,(R Z3954 u114 114),(R Z1046 u5 5)⟩⟩,⟨⟨Z141,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u52 Z2866 52),Z4095⟩,⟨Z538,(R (R Z1629 u28 28) u64 64),Z3452,Z538⟩,⟨Z798,(R u57 Z2067 57),Z3874,Z798⟩,⟨Z1127,(R Z2483 u108 108),Z3982,Z1127⟩⟩,⟨⟨Z293,Z1509,(R u57 Z3106 57),Z4116⟩,⟨Z609,Z1813,Z3575,Z609⟩,⟨(R u90 Z901 90),(R u60 (R u44 Z2235 44) 60),Z3901,(R u90 Z901 90)⟩,⟨(R u71 Z1174 71),(R u52 Z2648 52),Z4001,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1550 u126 126),(R (R Z3258 u123 123) u125 125),Z4142⟩,⟨Z702,(R u101 Z1891 101),Z3668,Z702⟩,⟨Z966,Z2345,Z3932,Z966⟩,⟨Z1217,(R u37 Z2710 37),(R Z4044 u114 114),Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1223,(R (R Z2748 u113 113) u125 125),Z4058⟩,⟨(R u71 Z366 71),Z1558,Z3298,Z4148⟩,⟨(R u7 Z713 7),(R u37 Z1913 37),Z3690,(R u7 Z713 7)⟩,⟨Z999,Z2359,Z3941,Z999⟩⟩,⟨⟨(R u65 Z68 65),(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2824,Z4080⟩,⟨(R Z488 u106 106),Z1591,Z3384,(R Z488 u106 106)⟩,⟨Z770,Z2011,Z3824,Z770⟩,⟨(R Z1075 u69 69),Z2430,Z3960,(R Z1075 u69 69)⟩⟩,⟨⟨Z185,Z1471,Z2895,Z4104⟩,⟨Z574,(R Z1653 u92 92),Z3500,Z574⟩,⟨Z803,Z2214,Z3879,Z803⟩,⟨(R u7 Z1141 7),(R u57 Z2490 57),Z3987,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z315 7),Z1520,(R (R Z3179 u58 58) u64 64),Z4124⟩,⟨Z635,(R Z1867 u116 116),Z3596,Z635⟩,⟨Z932,(R u60 (R u44 Z2242 44) 60),(R Z3921 u106 106),Z932⟩,⟨Z1193,(R u60 (R u52 Z2655 52) 60),Z4009,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1227,Z2764,(R Z4063 u126 126)⟩,⟨Z386,Z1566,(R (R Z3311 u124 124) u126 126),(R Z4153 u114 114)⟩,⟨(R u71 Z733 71),(R u101 Z1936 101),Z3752,(R u71 Z733 71)⟩,⟨(R Z1019 u116 116),(R (R Z2380 u106 106) u126 126),Z3946,(R Z1019 u116 116)⟩⟩,⟨⟨Z87,(R (R Z1365 u28 28) u59 59),Z2837,Z4087⟩,⟨Z515,Z1597,Z3390,Z515⟩,⟨Z787,Z2049,Z3835,Z787⟩,⟨Z1104,(R u44 Z2436 44),Z3972,Z1104⟩⟩,⟨⟨Z261,(R (R Z1498 u89 89) u125 125),(R Z2908 u116 116),(R Z4108 u114 114)⟩,⟨(R (R Z595 u92 92) u108 108),(R Z1657 u92 92),Z3534,(R (R Z595 u92 92) u108 108)⟩,⟨(R u65 Z843 65),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3883,(R u65 Z843 65)⟩,⟨(R u71 Z1161 71),(R u52 Z2601 52),Z3992,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u90 Z1531 90),(R (R Z3184 u58 58) u64 64),(R (R Z4134 u106 106) u114 114)⟩,⟨Z656,(R u37 Z1873 37),Z3618,Z656⟩,⟨Z945,(R u101 Z2304 101),Z3925,Z945⟩,⟨Z1199,(R u60 (R u52 Z2661 52) 60),Z4013,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1248 57),Z2773,Z4069⟩,⟨(R u65 Z424 65),Z1582,Z3319,Z4158⟩,⟨(R u71 Z742 71),(R u101 Z1940 101),Z3756,(R u71 Z742 71)⟩,⟨Z1025,Z2401,(R Z3951 u106 106),Z1025⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1388 u89 89) u92 92),Z2855,(R Z4091 u114 114)⟩,⟨Z526,Z1604,Z3441,Z526⟩,⟨Z794,Z2055,Z3866,Z794⟩,⟨Z1123,Z2465,Z3976,Z1123⟩⟩,⟨⟨Z287,Z1503,(R u57 Z2923 57),Z4113⟩,⟨Z599,Z1730,Z3550,Z599⟩,⟨Z891,(R u60 (R u44 Z2229 44) 60),Z3896,Z891⟩,⟨(R u71 Z1169 71),(R (R Z2643 u113 113) u116 116),(R Z3997 u126 126),(R u71 Z1169 71)⟩⟩,⟨⟨Z334,(R u90 Z1538 90),(R (R Z3234 u59 59) u64 64),(R Z4139 u106 106)⟩,⟨Z685,(R u37 Z1885 37),Z3663,Z685⟩,⟨Z952,Z2329,Z3929,Z952⟩,⟨Z1212,(R u60 (R u52 Z2667 52) 60),(R Z4041 u106 106),Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1254 57),(R (R Z2804 u114 114) u126 126),(R Z4073 u114 114)⟩,⟨(R u90 Z472 90),Z1586,Z3327,Z4164⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1988 71) 101),Z3776,(R u71 Z749 71)⟩,⟨Z1051,Z2414,Z3955,Z1051⟩⟩,⟨⟨Z152,(R (R Z1392 u92 92) u123 123),(R u52 Z2872 52),Z4096⟩,⟨Z540,(R Z1630 u64 64),Z3458,Z540⟩,⟨Z799,(R u44 Z2118 44),Z3875,Z799⟩,⟨Z1128,(R Z2484 u108 108),Z3983,Z1128⟩⟩,⟨⟨(R Z295 u69 69),Z1510,(R u57 Z3110 57),Z4118⟩,⟨(R Z621 u5 5),Z1814,Z3579,(R Z621 u5 5)⟩,⟨(R u90 Z904 90),(R u60 (R u44 Z2237 44) 60),Z3910,(R u90 Z904 90)⟩,⟨(R u71 Z1175 71),(R u60 (R u52 Z2649 52) 60),Z4002,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1553,(R (R Z3259 u123 123) u125 125),Z4143⟩,⟨Z703,(R u101 Z1892 101),Z3670,Z703⟩,⟨Z968,Z2346,(R Z3936 u126 126),Z968⟩,⟨Z1219,(R u37 Z2712 37),Z4045,Z1219⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292490 ok2292490)
