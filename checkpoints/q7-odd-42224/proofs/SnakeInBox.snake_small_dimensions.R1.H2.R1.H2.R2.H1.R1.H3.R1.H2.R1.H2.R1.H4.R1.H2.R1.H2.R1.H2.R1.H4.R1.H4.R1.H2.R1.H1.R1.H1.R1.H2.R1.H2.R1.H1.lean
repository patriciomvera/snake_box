import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 102266795671606) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 132506252353741) (lf 14167680482238421401696)) (node (node (lf 1695903) (lf 15033172047) (lf 1695903) (lf 1695903)) (lf 34638307581975) (lf 139103322218653) (lf 3473719)) (node (lf 10268893333) (lf 35738356211759) (lf 1974501) (lf 3416479)) (node (lf 88521357631641) (lf 7896134315035445444742) (lf 13577380161132323242064) (lf 94568469331996))) (node (node (node (lf 4630683653) (lf 109963645616186) (lf 4630683653) (lf 4630683653)) (lf 130303739125925) (lf 14161584277) (lf 3244301)) (node (node (lf 7674638256168252833928) (lf 138552827412566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105565331456152) (lf 140202699612375) (lf 3227973)) (node (lf 18143888236565) (lf 140200686117039) (lf 9224444023324234498218) (lf 11543830572)) (node (lf 12013838499) (lf 13490495625) (lf 1024101) (lf 139648446742556))) (node (node (node (lf 1237127) (lf 125357211287616) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 118211594469526) (lf 3424537)) (node (node (lf 10182836931262867980292) (lf 139654889193596) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 35738222026805) (lf 1013431976714698912) (lf 3424599)) (node (lf 4228128799) (lf 11806208975238779502624) (lf 139104127639725) (lf 15033171975)) (node (lf 125905424130211) (lf 6241787981) (lf 139105000063196) (lf 138549740404776))) (node (node (node (lf 9887797121270329483268) (lf 16107724912) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446953) (lf 9224371956933029675162) (lf 3506473)) (node (lf 47832447049751) (lf 106115557187741) (lf 15369543845) (lf 3506535)) (node (lf 18144022470681) (lf 1613893) (lf 69826572574823) (lf 100065759117336)) (node (lf 56628540203047) (lf 909391) (lf 140203773386943) (lf 139649520484396)))) (node (node (node (node (lf 1597573) (lf 109963377180726) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 123709085524113) (lf 3227907)) (node (node (lf 2214731785) (lf 15435874383) (lf 2214731785) (lf 2214731785)) (lf 1396149973036613654) (lf 139103053652125) (lf 3391803)) (node (lf 720660063086346376) (lf 69823350956063) (lf 1974441) (lf 3441023)) (node (lf 106113677893785) (lf 44535120453641) (lf 13577380161132188794928) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 123157785346106) (lf 13221568645) (lf 13221568645)) (lf 8707655931444491223180) (lf 14094467220) (lf 3244303)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 105016045559979) (lf 9371950412022486253726) (lf 3424585)) (node (lf 85837127663781805736230924) (lf 140200551866551) (lf 62129722712109) (lf 12214919222)) (node (lf 15235113123) (lf 12175328519692063703106) (lf 16980599019) (lf 102265856147496))) (node (node (node (lf 22541666164741) (lf 139650862661696) (lf 22541666164741) (lf 22541666164741)) (lf 16040583343) (lf 53332287348761) (lf 3244315)) (node (lf 86321931657349) (lf 33539064504365) (lf 15772459235) (lf 3318163)) (node (lf 6375858207) (lf 11806492703664705503264) (lf 139104396091597) (lf 15435874311)) (node (lf 125905692565637) (lf 14027432133) (lf 139104060407996) (lf 102266124582956))) (node (node (node (lf 95118293049477) (lf 17047249022) (lf 95118293049477) (lf 95118293049477)) (lf 97318390276241) (lf 68725987057741) (lf 3457325)) (node (lf 118209782210711) (lf 139100906021021) (lf 196819964190790) (lf 3342703)) (node (lf 53330676293663) (lf 13758963909) (lf 69826438324271) (lf 13087473688)) (node (lf 1384489) (lf 1958095) (lf 140203706269886) (lf 548916)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 1761491) (lf 3326211)) (node (node (lf 9731940489) (lf 16912449615) (lf 9731940489) (lf 9731940489)) (lf 12819292311) (lf 69825498701911) (lf 3375425)) (node (lf 50029859659795) (lf 69823216705567) (lf 7449976939) (lf 3342721)) (node (lf 123705863905425) (lf 12101460473106039095364) (lf 16175177937) (lf 10469629980))) (node (node (node (lf 13221798021) (lf 138550948364346) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 52232641372183) (lf 3490065)) (node (node (lf 7748434236364146507923) (lf 131956697071716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816351084699) (lf 106389051217826615441096736) (lf 3162443)) (node (lf 121508719763613) (lf 140200551833759) (lf 68727060930605) (lf 1105987)) (node (lf 29139809902627) (lf 1794255) (lf 17114816731) (lf 109962437656616))) (node (node (node (lf 40133852274697) (lf 14362894422) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622121) (lf 6376087579) (lf 3178785)) (node (lf 702645114753925252) (lf 35738221977629) (lf 15772442787) (lf 3473761)) (node (lf 14966595743) (lf 12953559201) (lf 139104127590573) (lf 16912449543)) (node (lf 1026915284316102788) (lf 15906480325) (lf 69826438225983) (lf 109962706092076))) (node (node (node (lf 918828891648401540) (lf 123158724870216) (lf 918828891648401540) (lf 918828891648401540)) (lf 12282388643) (lf 139103322218715) (lf 3391797)) (node (lf 1253401) (lf 864795044787617948) (lf 1612349146650951718) (lf 3457393)) (node (lf 35736342732817) (lf 13758931077) (lf 140203907735727) (lf 117657945423896)) (node (lf 1333088032240467976) (lf 62128917192777) (lf 70927023841345) (lf 1695796)))) (node (node (node (node (lf 2483101701) (lf 138550679928886) (lf 2483101701) (lf 2483101701)) (lf 90673421238059478307651620) (lf 14430134419) (lf 3514795)) (node (node (lf 14026940553) (lf 123159664394326) (lf 14026940553) (lf 14026940553)) (lf 1499289) (lf 140202833862875) (lf 3506497)) (node (lf 120409073885339) (lf 106115691405487) (lf 15906726059) (lf 10470088732)) (node (lf 2617548835) (lf 114912455614661) (lf 2056371) (lf 125354795368476))) (node (node (node (lf 188423) (lf 12885549120) (lf 188423) (lf 188423)) (lf 7449600047) (lf 12617996333166656798742) (lf 3195157)) (node (node (lf 29139004465171) (lf 138553901154406) (lf 29139004465171) (lf 29139004465171)) (lf 9224227824150619963546) (lf 106390194929469984315408416) (lf 3293515)) (node (lf 8117414157133615939724) (lf 35738356260913) (lf 139104396091627) (lf 1105999)) (node (lf 29139809902597) (lf 1925339) (lf 2072701) (lf 123156577386536))) (node (node (node (lf 7379454313395251101828) (lf 15302418532) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695672361) (lf 14832853147) (lf 3375401)) (node (lf 30238650343447) (lf 68723839311901) (lf 15906676963) (lf 3391845)) (node (lf 12819095703) (lf 1614019) (lf 8855504637150434525356) (lf 85772107743256)) (node (lf 30239724216359) (lf 1695823) (lf 14093889002892771967038) (lf 125355869110316))) (node (node (node (lf 1433745) (lf 138551887888456) (lf 1433745) (lf 1433745)) (lf 837769598262853778) (lf 15101305037) (lf 3522869)) (node (lf 10330573015638421454868) (lf 35738356244535) (lf 1892581) (lf 3252619)) (node (lf 53328528744465) (lf 56630687899719) (lf 8855513644349823500462) (lf 131951596797976)) (node (lf 32438747504683) (lf 101553310987325458780586000) (lf 70926889525345) (lf 15435874356))))) (node (node (node (node (node (lf 1106053) (lf 105565330604086) (lf 1106053) (lf 1106053)) (lf 102815948431523) (lf 123709085556881) (lf 3162371)) (node (node (lf 1695919) (lf 15034081376) (lf 1695919) (lf 1695919)) (lf 170428463505446) (lf 16980353229) (lf 3506487)) (node (lf 10805780631) (lf 35738356211743) (lf 1876169) (lf 3359103)) (node (lf 123705863954589) (lf 8486430125394151096454) (lf 13577380161132323242032) (lf 10469408796))) (node (node (node (lf 4630814725) (lf 12482895930) (lf 4630814725) (lf 4630814725)) (lf 130304812884133) (lf 14832672917) (lf 3326221)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (lf 1531963) (lf 140202699579551) (lf 3342663)) (node (lf 33537319477269) (lf 140200686117023) (lf 1941613) (lf 425991)) (node (lf 15235063971) (lf 14027399305) (lf 1024053) (lf 94569274638376))) (node (node (node (lf 1368199) (lf 126456722931776) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 122060220711062) (lf 3473689)) (node (lf 86321931657363) (lf 35738222026797) (lf 123709957996704) (lf 3490135)) (node (lf 4228112411) (lf 11806492703664705601584) (lf 139104396091621) (lf 15033491552)) (node (lf 125905692565667) (lf 7315529805) (lf 139105000063164) (lf 139649252048936))) (node (node (node (lf 86321394720901) (lf 16912449603) (lf 86321394720901) (lf 86321394720901)) (lf 62125695639569) (lf 1810525) (lf 3522857)) (node (lf 84023517546408279781031942) (lf 139101174472891) (lf 1062975421309026468) (lf 3539303)) (node (lf 35736342749213) (lf 55530505183301) (lf 62129856897071) (lf 102264782405656)) (node (lf 88859811084653856798556166) (lf 1712335) (lf 140204511707358) (lf 12214255668)))) (node (node (node (node (lf 1204359) (lf 12214460470) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 132506252353681) (lf 3252619)) (node (node (lf 5435957257) (lf 15436734566) (lf 5435957257) (lf 5435957257)) (lf 12819292339) (lf 1826911) (lf 3522875)) (node (lf 1269787) (lf 34638576148527) (lf 1646761) (lf 3473791)) (node (lf 123705863938201) (lf 48933166964745) (lf 16175194349) (lf 10469531676))) (node (node (node (lf 13221601413) (lf 125356808634426) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488486540) (lf 120960373522580) (lf 3260687)) (node (node (lf 12013707411) (lf 138553498501216) (lf 12013707411) (lf 12013707411)) (lf 105015911276699) (lf 1843297) (lf 3457353)) (node (lf 121506840682651) (lf 140200551866543) (lf 68727060930661) (lf 12482723847)) (node (lf 8338730055520019054755) (lf 1695949) (lf 16980599003) (lf 105564391079976))) (node (node (node (lf 40133852209157) (lf 13422362691) (lf 40133852209157) (lf 40133852209157)) (lf 1450033) (lf 48934106505241) (lf 3277083)) (node (lf 10537345173) (lf 33539064504349) (lf 15369789603) (lf 3375457)) (node (lf 10805829787) (lf 11806492703664571285536) (lf 139104396091565) (lf 15436144742)) (node (lf 1026915284316102818) (lf 14832771277) (lf 2089087) (lf 105564659515436))) (node (node (node (lf 112710479093893) (lf 13422420040) (lf 112710479093893) (lf 112710479093893)) (lf 132503030833297) (lf 53332555702301) (lf 3522861)) (node (lf 6715326495144419672198) (lf 139101174472877) (lf 196819964190758) (lf 3375473)) (node (lf 18143888220177) (lf 15369576645) (lf 110620845065368920025317422) (lf 109961363914776)) (node (lf 26940786663461) (lf 1712209) (lf 1148555359906676926) (lf 1597492)))) (node (node (node (node (lf 1597603) (lf 125356540198966) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 1794259) (lf 3350935)) (node (node (lf 10805715085) (lf 16913129596) (lf 10805715085) (lf 10805715085)) (lf 855784546461073558) (lf 53332690001951) (lf 3408193)) (node (lf 10404368998033204142098) (lf 69823216672815) (lf 7449960491) (lf 10200743943)) (node (lf 123708011454617) (lf 12101460469257547055112) (lf 1085498367919390896) (lf 13892812828))) (node (node (node (lf 7231862348606289805445) (lf 139650460008506) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 1540282755513507910) (lf 3358995)) (node (node (lf 1220629) (lf 138553766936676) (lf 1220629) (lf 1220629)) (lf 7010609527555859234970) (lf 106390194929471084095537184) (lf 3195211)) (node (lf 6936696433977169445004) (lf 7084410014100092207262) (lf 62129722466349) (lf 1597575)) (node (lf 55528357404707) (lf 1925327) (lf 17114816699) (lf 11274936360))) (node (node (node (lf 40134926016521) (lf 15033172035) (lf 40134926016521) (lf 40134926016521)) (lf 62125695688745) (lf 14967087323) (lf 3359011)) (node (lf 1237015) (lf 68723839311925) (lf 8634112179769926238370) (lf 3490145)) (node (lf 10671579287) (lf 869299194305052832) (lf 130307497500845) (lf 16912539772)) (node (lf 1368103) (lf 13758931085) (lf 1720445434923434078) (lf 13892943916))) (node (node (node (lf 9961593105864873607174) (lf 125357748158536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388627) (lf 16980353243) (lf 3424565)) (node (lf 18143619768341) (lf 1135012671898730652) (lf 15504007367) (lf 3482023)) (node (lf 53328528777233) (lf 15369543813) (lf 140203773485287) (lf 123155503644696)) (node (lf 1333091880732508168) (lf 53331750363153) (lf 70927023743073) (lf 14362001460)))) (node (node (node (node (lf 1409392645) (lf 139650191573046) (lf 1409392645) (lf 1409392645)) (lf 90673421238059478307602444) (lf 14698569875) (lf 3547567)) (node (node (lf 11879587985) (lf 125358687682646) (lf 11879587985) (lf 11879587985)) (lf 1581225) (lf 140202833862871) (lf 3522881)) (node (lf 837756402579759250) (lf 106115691405471) (lf 16040943843) (lf 11274616839)) (node (lf 2886000675) (lf 13490512069) (lf 1859795) (lf 126454307012636))) (node (node (node (lf 319495) (lf 13893107776) (lf 319495) (lf 319495)) (lf 91277957943850287122169894) (lf 122609976631495) (lf 3211543)) (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 9224218816401005428890) (lf 123710025212113) (lf 3342667)) (node (lf 8117414155484147122316) (lf 35738356260897) (lf 132507057873069) (lf 1695879)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 139105067180221) (lf 125355600674856))) (node (node (node (lf 24740957921293) (lf 15435874371) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446957) (lf 14967070931) (lf 3408169)) (node (lf 47830836387863) (lf 33538661785629) (lf 15369789637) (lf 3359079)) (node (lf 14966579351) (lf 1630403) (lf 1957999) (lf 92369177608216)) (node (lf 56628003282983) (lf 663631) (lf 1720444884026638398) (lf 126455380754476))) (node (node (node (lf 1302663) (lf 139651399532616) (lf 1302663) (lf 1302663)) (lf 33538661720085) (lf 16980386013) (lf 3359031)) (node (lf 10330573011789929414664) (lf 35738356244527) (lf 1974503) (lf 3449251)) (node (lf 53330676293657) (lf 98530627489893313900199942) (lf 9372026984762365821102) (lf 138548666662936)) (node (lf 32438613270563) (lf 101553901350691461298487312) (lf 70926889525313) (lf 16107044916))))) (node (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (lf 129204227498147) (lf 132505178579089) (lf 3187075)) (node (node (lf 927837191354318982) (lf 15301640271) (lf 927837191354318982) (lf 927837191354318982)) (lf 170428463505430) (lf 14832738461) (lf 3522871)) (node (lf 88520954912905) (lf 69823350956087) (lf 1876137) (lf 3383707)) (node (lf 123705863954585) (lf 8486466157489704943750) (lf 13577312605488510795824) (lf 100066027552796))) (node (node (node (lf 10000343173) (lf 13893058618) (lf 10000343173) (lf 10000343173)) (lf 130303739076749) (lf 14765670596) (lf 3162383)) (node (node (lf 1234000593027235859) (lf 125359358771296) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1414164371881812010) (lf 8265145767599913156766) (lf 3375433)) (node (lf 51131384569877) (lf 105015911309487) (lf 62129722712165) (lf 1105972)) (node (lf 11476983971) (lf 936859236700815496) (lf 827445) (lf 11274715176))) (node (node (node (lf 1630343) (lf 131954281152576) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 999917328870719638) (lf 3490073)) (node (lf 10268876947) (lf 35738222026781) (lf 123709823778976) (lf 3539287)) (node (lf 4228112407) (lf 11806492703664705601568) (lf 132507057823949) (lf 15301640199)) (node (lf 95119098552453) (lf 7315497029) (lf 139104999932092) (lf 11543150636))) (node (node (node (lf 95117487743109) (lf 16913031292) (lf 95117487743109) (lf 95117487743109)) (lf 97318524526761) (lf 68725987057755) (lf 3309867)) (node (lf 118207768879251) (lf 103916399599773) (lf 1892455) (lf 3309933)) (node (lf 35736342749209) (lf 11953832472922519257092) (lf 69826572574767) (lf 105563317338136)) (node (lf 6715398561535624495238) (lf 1695943) (lf 140204511707326) (lf 12482723892)))) (node (node (node (node (lf 1335431) (lf 13893025846) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 8265082710607389065360) (lf 3285391)) (node (node (lf 3288604689) (lf 16107044943) (lf 3288604689) (lf 3288604689)) (lf 12282388631) (lf 53332690034775) (lf 3277119)) (node (lf 32437539397651) (lf 34638576148511) (lf 1080990369708572840) (lf 3506559)) (node (lf 123705863938193) (lf 44535120437257) (lf 132507192107217) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 126456320278586) (lf 11074183301) (lf 11074183301)) (lf 8707709974640019669132) (lf 14765555860) (lf 3293455)) (node (node (lf 10403111059) (lf 139653010145376) (lf 10403111059) (lf 10403111059)) (lf 105015911211163) (lf 53332689952801) (lf 3490121)) (node (lf 121506572230805) (lf 140200551866527) (lf 62129722662989) (lf 12483354682)) (node (lf 1351717) (lf 1794253) (lf 16980598971) (lf 11274838056))) (node (node (node (lf 40134925950981) (lf 13423370312) (lf 40134925950981) (lf 40134925950981)) (lf 26941189365801) (lf 53332287234073) (lf 3391773)) (node (lf 10268876933) (lf 68723570860085) (lf 15772475619) (lf 3408225)) (node (lf 10805829783) (lf 12953575613) (lf 132507057627309) (lf 16107044871)) (node (lf 1026913085091496068) (lf 15906513101) (lf 70927023726687) (lf 11543273516))) (node (node (node (lf 112711552966797) (lf 13893173320) (lf 112711552966797) (lf 112711552966797)) (lf 8855301943827497287824) (lf 12839492372788972978204) (lf 3359023)) (node (lf 7895918115861830975622) (lf 139101174472861) (lf 1612349146650951718) (lf 3408241)) (node (lf 35736342732825) (lf 13490495621) (lf 140203907735787) (lf 10201194520)) (node (lf 10920688686960707141640) (lf 53331750395977) (lf 70927023841393) (lf 13422362676)))) (node (node (node (node (lf 873787397950718084) (lf 126456051843126) (lf 873787397950718084) (lf 873787397950718084)) (lf 59926672416805) (lf 1728659) (lf 3449251)) (node (node (lf 10805715081) (lf 17046683727) (lf 10805715081) (lf 10805715081)) (lf 1581239) (lf 69825498701855) (lf 3440961)) (node (lf 102815008792731) (lf 96114251527134608856825886) (lf 16040960235) (lf 10201653272)) (node (lf 123708011454609) (lf 12101460473106039095304) (lf 2056419) (lf 117658213859356))) (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 1540282755513507862) (lf 3522835)) (node (node (lf 15944596496403) (lf 139653278580836) (lf 15944596496403) (lf 15944596496403)) (lf 9224227824150620029098) (lf 106390194929471084095471648) (lf 3244363)) (node (lf 8117288054694580748428) (lf 9371810785588483047582) (lf 59930162339885) (lf 13422878792)) (node (lf 29140078370853) (lf 1794243) (lf 16846250171) (lf 13892911144))) (node (node (node (lf 40134926082057) (lf 15033983072) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605737) (lf 14832853203) (lf 3260711)) (node (lf 30238247673875) (lf 35738221912093) (lf 1876069) (lf 3514795)) (node (lf 12819095707) (lf 565315) (lf 139104127393965) (lf 17046683655)) (node (lf 30239321546787) (lf 15906611405) (lf 1720445434923434046) (lf 117659287601196))) (node (node (node (lf 1187975) (lf 126457259802696) (lf 1187975) (lf 1187975)) (lf 12550824099) (lf 14832853149) (lf 3473717)) (node (lf 13745439023113) (lf 1135012671898615964) (lf 16040911047) (lf 3506545)) (node (lf 53330676293661) (lf 8412634141899923931268) (lf 140203773485231) (lf 125354526933016)) (node (lf 1333091880732491784) (lf 62127843385361) (lf 70927023743041) (lf 15033172020)))) (node (node (node (node (lf 4630618117) (lf 105565599039546) (lf 4630618117) (lf 4630618117)) (lf 97318390292645) (lf 14832787653) (lf 3383707)) (node (node (lf 14027071633) (lf 126458199326806) (lf 14027071633) (lf 14027071633)) (lf 1581209) (lf 123710025162911) (lf 3547567)) (node (lf 981871590655615122) (lf 140200686117051) (lf 16040943787) (lf 11275395112)) (node (lf 1306066984232058915) (lf 13490512009) (lf 1728691) (lf 131951865233436))) (node (node (node (lf 581639) (lf 117660629778496) (lf 581639) (lf 581639)) (lf 12819243183) (lf 122060220809414) (lf 3375385)) (node (node (lf 29138736029701) (lf 138554572243056) (lf 29138736029701) (lf 29138736029701)) (lf 9224227823600260169882) (lf 123709958095056) (lf 3178833)) (node (lf 8117414157133615890572) (lf 70922862583841) (lf 139104127639781) (lf 14362001415)) (node (lf 55528088969221) (lf 1679437) (lf 139105067049149) (lf 126455112319016))) (node (node (node (lf 42334217707533) (lf 15436636262) (lf 42334217707533) (lf 42334217707533)) (lf 62125695672337) (lf 16846151899) (lf 3424553)) (node (lf 47832447000599) (lf 68723570810909) (lf 15906676933) (lf 3424615)) (node (lf 14966841503) (lf 1728707) (lf 62129856929895) (lf 94568200896536)) (node (lf 56628540153895) (lf 647239) (lf 140204578824383) (lf 131952938975276))) (node (node (node (lf 1433735) (lf 14362001487) (lf 1433735) (lf 1433735)) (lf 1387141674136010772) (lf 15101304989) (lf 3408183)) (node (lf 10330573015638421454856) (lf 35738356244511) (lf 1892553) (lf 3187075)) (node (lf 53330676293649) (lf 98531217821735768159698950) (lf 1974385) (lf 139648178307096)) (node (lf 58827831877675) (lf 123709085556937) (lf 70926889394241) (lf 16912449588))))) (node (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (lf 129205167038635) (lf 132506252353737) (lf 3195139)) (node (node (lf 1187857) (lf 15302516836) (lf 1187857) (lf 1187857)) (lf 170427993604118) (lf 16980353181) (lf 3359035)) (node (lf 10805780629) (lf 69823350956079) (lf 1974473) (lf 3408255)) (node (lf 88521223381137) (lf 1646665) (lf 13577380161132323012656) (lf 102265050841116))) (node (node (node (lf 11074084997) (lf 117660227125306) (lf 11074084997) (lf 11074084997)) (lf 6936768500368374268044) (lf 14765670548) (lf 3211535)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 1414164371881811994) (lf 9371954918371161129118) (lf 3408201)) (node (lf 85837127663781805736280084) (lf 105015911309471) (lf 68727060930667) (lf 12214255623)) (node (lf 12013887651) (lf 876635) (lf 17114833147) (lf 100066832859176))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 53332287348809) (lf 3522841)) (node (lf 10537312403) (lf 68723839311931) (lf 15504023779) (lf 3277149)) (node (lf 6375596055) (lf 96718788228421268288176160) (lf 132507057823917) (lf 15301927012)) (node (lf 125905692598437) (lf 5167947789) (lf 1139548160517701820) (lf 100067101294636))) (node (node (node (lf 95118293082253) (lf 17046683715) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 53332555816989) (lf 3391789)) (node (lf 118209782145171) (lf 139100906021037) (lf 61029808136231) (lf 3285391)) (node (lf 53328528793625) (lf 11953940561512599404548) (lf 69826438324327) (lf 10201096216)) (node (lf 8486285992611741450374) (lf 1827023) (lf 140204511576254) (lf 12885426228)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 1053944579064430763) (lf 8855378520966094717072) (lf 3293443)) (node (node (lf 82209907429036952849055752) (lf 16107823216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819292327) (lf 69825498701915) (lf 3350935)) (node (lf 50031738724379) (lf 69823216705591) (lf 1925227) (lf 3539327)) (node (lf 123708011454621) (lf 48933703852041) (lf 16175194321) (lf 109961632350236))) (node (node (node (lf 13221666949) (lf 131953878499386) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 1761367) (lf 3326223)) (node (node (lf 12013723795) (lf 126459138850916) (lf 12013723795) (lf 12013723795)) (lf 138001528610971) (lf 106390194929471084095537232) (lf 3539273)) (node (lf 103914654638229) (lf 140200551833775) (lf 62129722662957) (lf 12886007872)) (node (lf 24741763391523) (lf 1925325) (lf 17114816747) (lf 13087604776))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688749) (lf 1794139) (lf 3490077)) (node (lf 10537312389) (lf 35738221977645) (lf 15504007331) (lf 3440993)) (node (lf 12819112095) (lf 12953575585) (lf 139104127590605) (lf 16107233392)) (node (lf 1026915284114751620) (lf 14832738501) (lf 70927023595583) (lf 13087637548))) (node (node (node (lf 918820095555379332) (lf 117661166649416) (lf 918820095555379332) (lf 918820095555379332)) (lf 12550856883) (lf 15101305051) (lf 3375413)) (node (lf 7896026205551422750854) (lf 139100905906333) (lf 196819494158374) (lf 3441009)) (node (lf 53328528777241) (lf 15369609413) (lf 140203907735783) (lf 13892780056)) (node (lf 1333091880732508196) (lf 62128917192781) (lf 70927023841377) (lf 647220)))) (node (node (node (node (lf 1089541) (lf 131953610063926) (lf 1089541) (lf 1089541)) (lf 90671650296583557193433100) (lf 14698602707) (lf 3482023)) (node (node (lf 11879456905) (lf 17047347326) (lf 11879456905) (lf 11879456905)) (lf 1499305) (lf 123710025195735) (lf 3473729)) (node (lf 102814874558611) (lf 106115691405495) (lf 15906726115) (lf 10469212167)) (node (lf 7084274890716363292816) (lf 12101460473106039078920) (lf 2056403) (lf 123155772080156))) (node (node (node (lf 73735) (lf 109964048269376) (lf 73735) (lf 73735)) (lf 7449468967) (lf 1540279456911376406) (lf 3178773)) (node (node (lf 29138736029715) (lf 131956831289446) (lf 29138736029715) (lf 29138736029715)) (lf 9224227824150620029082) (lf 106390194929471083827036192) (lf 3260747)) (node (lf 8117414157133615939732) (lf 1581121) (lf 110016824868412175078228012) (lf 1695751)) (node (lf 55528357437477) (lf 1925315) (lf 16846119099) (lf 117659019165736))) (node (node (node (lf 6198790635083801870468) (lf 15301640259) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26941055115281) (lf 16846135515) (lf 3326247)) (node (lf 47830433718291) (lf 68723839311917) (lf 1603340847750348836) (lf 3539297)) (node (lf 14966579355) (lf 581699) (lf 9298240007368016167116) (lf 17046757502)) (node (lf 56627600613411) (lf 8707854109071898083468) (lf 1720445434923302974) (lf 123156845821996))) (node (node (node (lf 1302673) (lf 131954818023496) (lf 1302673) (lf 1302673)) (lf 12550824083) (lf 139103053766813) (lf 3506485)) (node (lf 10330320810210796666888) (lf 1564735) (lf 1071983720075411622) (lf 3539313)) (node (lf 35736342700049) (lf 1630279) (lf 140203773452463) (lf 126454038577176)) (node (lf 1400875) (lf 62128917192721) (lf 70927023611969) (lf 15301640244)))) (node (node (node (node (lf 2483200005) (lf 13087752250) (lf 2483200005) (lf 2483200005)) (lf 103915460059301) (lf 14832787605) (lf 3178765)) (node (node (lf 14027202705) (lf 131955757547606) (lf 14027202705) (lf 14027202705)) (lf 1384601) (lf 140202833862815) (lf 3178821)) (node (lf 1286173) (lf 140200686117047) (lf 15772442795) (lf 11543085063)) (node (lf 11476967587) (lf 14027399365) (lf 137454121795762) (lf 138548935098396))) (node (node (node (lf 1122439) (lf 123158187999296) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 122060220809366) (lf 3408153)) (node (node (lf 10182728842672787832836) (lf 139654083887216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1548349) (lf 123709958095008) (lf 3359063)) (node (lf 2214846491) (lf 70922862469153) (lf 130307900350637) (lf 14362402902)) (node (lf 55528894341157) (lf 5436448837) (lf 139104127525053) (lf 131952670539816))) (node (node (node (lf 9887797112474236461060) (lf 16107044931) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416572945) (lf 14967070875) (lf 3457321)) (node (lf 47832446984211) (lf 106115557187757) (lf 15906676901) (lf 3457383)) (node (lf 1318945) (lf 1859779) (lf 69826572574827) (lf 10200973336)) (node (lf 56628540137507) (lf 778319) (lf 140204578693311) (lf 138550008840236))) (node (node (node (lf 1433759) (lf 14362992726) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 139103322218701) (lf 3424567)) (node (lf 10330573015638421438472) (lf 69823350956091) (lf 1892521) (lf 3219847)) (node (lf 87046200935750735069642768) (lf 127008023060679) (lf 70926084186193) (lf 92369446043676)) (node (lf 10994736874783114616866) (lf 114912724066449) (lf 70926084087873) (lf 17046683700))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfea071c03901c5016601f8058881f0f8c207440d87c61032076c04101d903be02080ee81d7010407541e78086079a2bcc3e90af1079602181e4894f0f9c253437586b20dd2269c3e90af512a61af84d2894b0f9c254438587ce12921adc35b07090e061ad838087070d6c1c149eb848627aa012c03f004925f61f3897c922301044884a1f8812021250ec56109d50ae615c80728c0f0004303863a943703744134a1983ba285e2ad84ea9283122c2f5468b8d3a1a2a343c7050d0d09ae04d894084cf09ac1338084942b080c15a46498b6a0ad2304c11300021824324445788ae114c2f349ef904a27ba509c26f14230b945064a0f84de28362da82070569282e2b685e494130f2c1ea8592940f06ec4584a058b6a280e28a85e48ca319440394a018ab613da328c6250dfa19424ffc5730bc91b9e2ad85868c6f0f9c1f184c28c57094c1318315862a18dc03942b98dce18aa159c2b90b320aca4fec1bb0fb127ee033813293f3039421f445588aa114c21e49f7837e06d43dd49f5865e0cc404249f387e216224f8c0d3087d27be396808493db034c245843e93d7147410649e9891a10ca2f7c5ef0bad1be603381870279180e37e860300011a8637c86a093cf166414585e48d8310cc0e886a48c2b12cc30a86c080af15242e04025812a0094082805693cb23d432c49e385a6212235dc6bb07512786477834493bf06ec0fa49dd8b4623024edc0fd13320d2a4ecc5a30ffd275e1b589c493ab121c21349d388e611824e8c3f30729273e2cd84f6939b0be41a088ef139524fe06c80d511d1197e49f865e9397037414249a586f213ba4acc44d1355191e22689a48c831bec320461b8c36191a470c5a710d2225c4ac88e106de2712470c5a710d2225c2d488e11393165c21249c784fa18fc07f49c5916a270e2d287fe93830de427449bf8b4a22d24dec29d109126ee2cb84c507921092469c3d10849187630e80dd11a526e634a867f132526de036822c8c2f185c32f49b591d607d232ec6fb0cb926ce17c81dd132624bc0f949b183ea0d24475c8eb0cb926be1f8817b072e0d244d6c8eb0d5126ae1f884b893530b144d446b58d6a0ea24d4c16d0689269e130805503ea03fc32f86f30c8526960b7805501fd268e17585c8934315542e4499f86de138a35bc2c3068518361d4860d0d6d2676036822e9337076418582828c8b1b5432248db8b2a132446d85c0933323ac320499785ce081c11648f9830a23e24cac3f10729264e0ee8282932300e401d8286931f07740f748f1859e23c24c6c59f057a104c0a9811c83e307740f8498b860a17d41a146bf88e6262a346c47b0859074638286be8397072c00381d088b3116408e46378c561b9c34640bf800202fc30186fd0c6d262e209842a9313125c20b843c930f12642f1498588261092358c0cd085115be2d3856e8c0b181435883a89307158424885d88c0f1bfc30349818a2a15ec1248243056925fe2b088ca92fb055c22f84a692f70b444b84979861e0a124bbc64f010a25d608a8327056d193e100864e92e715842c0464f864a0ad230cc6190c9d25c649c834a92df0b0c4184949858225224b6c32b065a02124b5c8410a8621124b4c2030575259e0658965890e0c6e208842686330c6418d49638922175a4a8c2b70576053c4a8496185d217124afc0cb021125762cd842692b70ff426249598b5216ac1dd4957890e0bb42e24955859e0b043e4492b86420c8c04246db92561b6a4a9c2cf05a61f7a4a8c24101091936380864c929f12f42628151032d25361e883cf0b8115be2b785e49297169c2e0494985f20d024a3c5b3057925161bf844092870c7c2f2431b863602124a0c23d029e021249fc6170ce919a637986688db31c0436c493d8a96170a30ac6150d9d199e3808666927715442e1493984fa2344349481f903e1cb400a49378b4e178a32ac6e70ca924d647e834292670be4479493192261b2a497c8ed0cb124b60ab811c8d0b1a1421a861b0d8924ae38286ea92530c3c2eb46b381f219ee33d87050c79189e03983a90c4e1bfc359492788fa109a492c4870b89248e2d385c2924311ec21348f1860a23c41a1491f8966247634c86d38daa1b4a48dc4e1085124662088440922f160c2e9890b92261baa47ec5d50e0723f4381469b89221a6c48585d6922b186c34249138e0a1c0a36ec6dd0df61c22488c153015a03aa487c61d0d7e10d2486c16d0695242e30d870e9213104421f4907890e171a482c7090cff1bec33f49038e121bec36049018826167a47fc2bf0a46170a47ec7050d2119e630d86788b1b104421e44c18b1a1302338c0fb0c7f19c4380863e91f7031420a842691f30644042462f8d46184e03986130c5d23de033808491eb1c1436d48f384aa07741a088f1850623be34888ed8e0a19ea475c6fb0d2923a600080730c0e1bfc31346218252049c030810d0c42182e00086098c161822473c5a510e5239643985a50fd9238e30d869a91c311cc24183ba91bf034c14248dd863e0ca417848db88e211fc1dd48d980ee01e419948d780020ea430486f90d69235623d85c08ce7185433948d38cf60a12468c7010ce1233e17282ad045523360c6818301090ede1db80149197077427548c983c2158c275446b87de11ac25c48c788ce123425948c586d61092461c25b0685) (ReplayFast.packedGroup 6 0x285613a8a1495f309dc08b82b6841b06941064af789f6141c1be4aab8bee2aaa57ac30505092bce16887fc8c5f122c0af84be86f713ac27481db0c5e0dea578c1dd13262bbe2788aed8c621a02575c425084e2ba6017837495cf11e420084c4943f12fc262849f143d2b962378499097d2b8e138827306b12b8606d80d711d12b7e0db8add931e289c32c4adb83ba13bc371891513252b6624d858c95af166c2144ad58ba6242c2c045758aea179254ac1dd09d6156c54a828295a719043674ad185a61f92567c4910ba52b360e8848b08652b2e434828695130f6c1ee8a8914860e52486c26112192b261878963120a272a563c7ed158b13f43fc4ac3861e2b064c98905148908ce11b823303dd0c3606c830c957f15b42d785e2957b0a040f94abb84a20c1c1a14ab9858e0b343f34ab784be05dc1a5416782ce036407e499193221c9a55ac25b0f452ace0e8843692ef0a0c4bb8284956329a407e4aaf8996138a0dec049037a07d20ccc1f5033207ca534ca6903e50c361868284955b224c009800900221bea555c17b06892aa617f826105820d0a512c5ab0b521dbc0048a248a87150c2e04aa78b5216ac51ccaa114712a9612b81f49547152c2aa8a9e9543150c2a78a9f911e004c0048011002928e645888870a92004c0048a38950f152c5434a9d8fba150c3ec4a9b8f3a150c3cc4a998b5216ac51a4a978aaa150451a4a9585ee1792549c25904c21f2a512c76f0b5216ac5124a91858a2a3e0ba8344951b07bc00c81f28d6f0bfc35b4a8b807200dc07e4a8987b60f842c34a878aa222c2542c35d06be167a541c3db07be12da17dc25105f60d0a540c7e1116a29fe2a885c694fb12443f946078c0e038a53dc3e107be174a188c495062129de3da8a768cab0be41a2869111da1a1c489897905060a941538a750bae175406a80d9046e066c228811303c619543254a798a46170253bc009002600443544a7585fe2912539c5610ba512b62c384ad0bb114962af85250b050c4618885d6922f158448b4a7180fe01dc1364a6f8b5214f42e34a6d8ab61792535c48b086929a60e980d3052528ce41d8a32941b002450649fd836a27f2533c65f03e929960da8a3c81d303a42204a638d22244c2ec4a61836a25c252fc3070612183a52ec54f0a7a28d252dc2ff12c528d63f88a3494b314542bc4a57814e03b252ac17b02da1e5a529c80d0026002400886f094a310d4527c1d10c7903a607484a7087929364b1880e9207240c2194a4b85fe29261a18a478e0629162b085d494871a243774a2180122882520c2eb0a96172251fc48f092a189a51ec05503e9273e4e78444833b07ec0ce405b84ae016c10d4a3b8fa61f742a48a29801228a251cc0110d5928de3f885c90b8a14e42a485ab146b004c00880090da928ce009801100121b7a518c6630d5d28be0ec8565050624142ea49af80aa09844d74a2d935a0e5a511c8251456288a000c0010cca07fa515c5c50b9216a42d58555001128a600880130d39289e47689928d6f095435b4a25802600443794a238b8a17242d485ab0aaa28860098011103d283600980110d71274e02a844d132925de0ec8976932f122c2f3497783aa24fa4a3c0fb0cf625e2434c6830ca610da432c2590b1121862c4865d0ddd21760ee828690b30f74317835690ab266407f408f80b60fcc0474851836e07d2426c1d905051eb63d987ad11d120d60a980ad01dd201e2cb84268817102c26245578ae61334290422f86e600c42ab822e8fd7080c32480128f9f09dc50680108f5f13242cf478d84de0ca44a343b584ee09d41da476987aa0f44215474384ea0aea39dc59708511cce2ce842a8e331dfc0dd87988e0b0d64215406f805601ba380c22b044e14ec2a380130012073237fc2e512ed00563a780148dfb1d0c37e46fb8ea61bea379c7150de51bc639486f08dbf1cbc36f46d58e4a1b52364c73f0d911b0e3a586c28d731c6435c46ad8e8e1ab2355c7570d551aa638e86a88d3b1c8434e468f8e6a1a3a1ddc5ab132d0e0e39d83ba86b70f941ad438187ca0e021bec3e507050d5e1ee835686f70f741bd435786ae0df21bdc35706f50eee39983ba8027004c1dd400980120eea008c0110775005643080148dfb215400a46fb90ca0052379c76900291bc640380148dbf20d400a46d58fd60052364c85100291b0e42e80148d731e3400a46ad90b20052355c86900291aa63d780148d3b1f3c00a468f909a00521dac3b500290d761ae801486b30d6400a435f86be0052308c68f0c21195e34786568c471a3c31143a98d920ea2039c6c900e5000636480008c731bfc31c46258dfa1892052c69d0149198e34e86628cd71a7433546898df61aa2336c7010d11023e36a808e8ca71b5436146358daa1ab2319c6f30de118c637986de8c5b1bcc355423b8e0a08ea0cec705033918a6382862887531ae41d4423b8cda08ea0cec6530339029631a80a48c5318cc052408f8c62023a039c62d00e5189631280728c1f18a403940018c1e0002308c611000118ae130862a927f00e449f497784de25da4c0c3e9130124ce1618932937711e44dd48db86be236a4c1c5f31305265e20989d28c9f15044cb457b84de193a0f1c03b03c515ae1f0856a86cf0d541b3436586aa0d921bec03d06f90dee01e837a87f30f6c1fc43fb87b6)) (q (ReplayFast.packedGroup 6 0x8861bc844b1639087644b801300221aaa050c7ed178a1fca032c6950691009e03280050062009c10f821d04420adc05083d702560472559c37915652b5606780c70da9157e29e85c28a5717cc295846908ca157c56a4bdd8a6222ca5edc5a5115d2f662d2889a842308441144381808a0e025ebc5a311712f562128427005e029c1af4bd389222d125e8c541179f11cc51a4bcd92c61fca5e5c2ed091217225e4c58d01d20eb4229831b15d210925e3c5a510252f162b0899e97870fcc25b4bc185ca045c09d4bbf8b660ca42f24bbd8b4a1f9a1a3c5ff02f60fc41a34b298ab62ca25ddc5a50fc52d1e1bc80dd168e13a25dcc3790ee1018e031813295ff2bfc2c04bb78bca178c0ae8384976b2e943bd4bb3890a11d40044bb18852109c1e78374975f03b43c64b11962210da5d6c51b0b3d1b6e36d858281db02b40764bab8b461dea5d4c75f174f16943ba4ba58b461d7a5d1c5a310312e8640c85a110252e7e2d18b9d8b421fda5cdc5710bc92e661f483e70bc52e5e2fb896282a705ec5c340ed82a603b2025c0bd009603fa5cac4990b62179a5c9c5a30f812e462d287ba8bfb17f42ff88bc839b001400781cc971f168c3fa4b8d8fee28362d087fc85bb0b7416888468f271e4c5064b8b85a62e261308342933f0de42238491133d2bae208847b15d5292e2fa8a4a970f015422680fe970b16b42db8aac9707090412281aa96f3004c5bc441b883602a42304b81802200240684b7f836a1d743ed87d116f61f525bec7c7036a1e9a5bdc1dd16cd2de60088009070609e45424b7788ce123c25944b987e212ba091c123024a12e2301c6030d3e0d925bac4890a92171a5b9c45308ae0c842f1408b8116022425b4b718ace189a5b7c703155523a60ec81d511d12db60ad80ea96d711f4493818f084a131406783c906e92da647688f5050e13bc069837708812d9e06e844b15952d962eb893109652d8e208858d12322d0c0ad842716c3114c2534abd8c36198c55e80fc96bf126c2214b5d819610b2246c493091a189a5adc379086d2d660dd81ee96af0c1c184862696ab074421945658ac6161a2afc5650abe189a2f7c9130bdd2d4e1a2899901f920be1f8882e96a3118c2124a4380a60fd45a78a430b0d2d3e1bc8394969b15844e04b4b891616325a4c2d706852d1e5888438968b0fc425b46b38d660a125a1c441087a056c05380ea96831b5c36788e3167a0d2a485c5d912162c9259fc91314892cf632e864101fe09ec0fa461f923a12da02fc6250c3e017a59dc8f50d492ce62088424966f13342cf4b3586da1ac2599c0bb0c8d2cc62248aab121e1a42597caff0b0d23be4778284965b178c2f2848b05ee12dc595c91d06912ca624585e2964b0fc42c34b1f8a5e160a585c5ab08e61712511ca230f912c260bd834895ff1b6c2744321864215e24cfc4e912e71b843298432905f17cc4b9467b850e19ec07d482784b228f2412c2490af1208612a8ade8cbf197c51e472d897a16f60a884a48843098418289b91315023e3f285a30b4a20c4415808f0b2a13642648aff0b81023e3f285a51056168c41885bd163e1ea4047872d035a06d441287c90aa2138c0178421103e02ac2cf472d8fca169441584f90e5a140c1be88210b4620c4585882f163e1ea4047899f0f9215445928b2b05d60bbc231841f08f620744138786933f1f942d2882b0a0620842d18831163e1ea44cf8763161620bc04780b304b228f432d88d104fa0afc594499f8b7a023c06680c5103d16f64cf808f0fca169441584cb16522c24595841f084616f427181a10b3d2cae2e08597104a13842124b098fca169441585bf09ba26145844b29964a137c29e882515fe1712593c8ed11ea2a52585c50116152c962e185c90b522bfa591c17b04c201541f880ff0c86190431986950d9e161c1a485d1096d2c8621a8a4f01f128860ee8561050e2bb4275499f9062168c3f24825904a16ac2d48b09133e288258fc50516152c7607c8b1b949e10da57fc82508e62bfa58cc5a70b3d2c5e0b780f8962b0de456d4b13932623bc1a44b118ca61b82587c69506812c3623d85c4811f023c585c82b0b4a1f924d7c44d135d2c1e31686d09193098451e408f8fca168c418808f0e57104c2398426811f2c1c1b787e50b4620c44128b09144216a4047841d0b81023e4128b0706de28843f285a3106216a4584836b10421cb43958823124220a427c85010a0a20b41be882f0f52170423184870f0e209c40e82950b86200417581dd0f9206d412c81ef0cb2198447688f513260a1c46588c9028a158418a817300a6023a413c82907e217fc130817505a20d2c34c86d3097212d4223848b087a209a583c7e50b4620c4412868d0d7e20a45848b0b09c613e42828503105a1ea44108b0d0906288421487e50b4620c42d484870e5a104420a8827088e0edc3f285a31062170c1788295053a20043b180dd160d0ede0e181c9076d2c3621585970b812c2e35f88250b36132457f842a9613209429e854f14412c1e0ee8acb86f22b2a475c8eb03e52c1647a84ee936b26d41a54b038b3a109a580c8e10a852bfe2418a2085c30af415a82e1023905a60b4834495a30b1c5684347868e2bf62c48afb8c661a5a55cc2c10ff9215655c881c848f091412385e4803302f44b8834b00322152106c23f0419) (q (ReplayFast.packedGroup 6 0x222a041c4910d09017e04183b300be223c5e2850b10d90f9661f834887b30b8c2e143b39866224c44b85a718550ec61bc8b1c87570b3c46142e18c221a8a02fc05f0f69085e1bc843283cb017c27f87b4832701a409d40ad91d20a1a040c17b04c201545a08b4480bf1fc402f883b01020a743b7408387ca0f9c2c6887e8103017c41d8295015a203404083e507ce10f443f83b318850206078819305ee02b402f883b03d20f941d8808301020fa42cd859d0b2e0a54406830f011e085c43f83b3111613dc0f283ab001e0b821d9c0dd1442223a1d5c1a503c9085e1f2808107ce31020c9c3e507ce16340c9876f00be0a7441d41938326220c43f80ad111e085c4368bc51885085e43f8193110602b41d5821710190eae44789cb0cfe1c2427e89831115064e43f805f1076064c3b78217101a272c06e86830c8a0eac43685a50a06221a1d5c05f1076064c3b7844b00aa03f40af8636842f017c14a883a80bf017c056c8971732169c61b405f911e09841d585f51886158402f88fd112624d43e98217058202b210bc88f04c217d42b089350fa623f444983ab149602b60478b85185d017e4478c430ac217d4256880d04c20ec41d983ab05fe023c2d18893170a0a643b7805f0b06148c2e182bf05ce0ba43e98793036a303a02fc4ad101a0bdc17f808f03d2310c27285a3112602b414c876f03ee0eac5c28309060e223c2fa82610e6e0f6437b866b0cc631146238049185e1f4c16781b5042e3124607805e985f0b9c2e18551185d312616785331869311e02782990edd3116447826113be07d444381b50fa60b9c49d4c3f95f6161a256c33704fe30fc2568c43911613e461744ad860a223c2fa826107620ecc1d58421158615842d18993057e0b440478893170a19fc3c98c2d0e1212b44414c3f987e225a620c443083203aa447c88f0fe130fe041808107ce0fa42f48b990b660cca447c88f185d30f6069843891d7074c475488f8a02223a61dc1b504f930e617c8a90951f0b44547428983ba0a2215ec47b0979064e0c98636815b09bc2d683b10106020415a82bd05d20474056800f03ce0a4a61bc5a3112530d612a81b5043130ce2d187f0986316944204c2f8b4a221a4b0c5ad12c124d61678934985b12042e24c2b87d20f9c2f1889684070ba4101496992d222fc2f8884498532dec43b4a15915e06ec3fc4a078cc607ca47ec8fd171525a62fd85ed109123de476891315ea1b964f685d6895b1a5437784ad069114de1d486e50a6d1be606586f887af1efc50387fa844b12141eb42038b5a2492096c2e5025a09d41018597056a0894006800712d223dc50a8c1a984f168c45e4c25874a13f41ad48f7838623dc1164c2397221e92610c5a317e120d63fd82610f49025e0aa826b047a021404b8109052220d260fc7b904c222a260ecbd90fe523de29f88f693031fec3a1c5a511611bfe45285a50fe90c662cf898109ee10441c0422584060034003896905ca09d4036806700260c644b684d10e8616d40aa86ff066a2e0c12482250a41302645085a111352e4e2d187f8949b20fc422883710922f144214a15801a001c4b482e50b5a121c2e387018aaa1504009422b8456153438048f78aa6004a2b2c7b90f621edc60487bc825b0034003896904ea04b4609801309a216d42cf42af8ff629143fc41a3949a204209ccb930f4904b6101800d000e25a417282750aca04b40e184cb170604e41b780130a7e1d0c116815511ed04e626581c3084a138c242853f002504b62b28203001a001c4b482e5176204e42128485025a1d0c009413984060b9413a800d000e0dd41e883cf07a626dc11581a304d604e4157859e8acb0034003896905ca28542b285ad090a10941b78c1b973e30665f887fc982f1f9c60ac5a3108d304e1b48485084930461b680cf0851303e05d816d12e130362d38c0b8b860f542e249d180a62742604c7bf178a1f0a603c30f05053016239848314a50166253807702a20164084463f8c7e09f24b4c2e5023216dc1da8968980716b453785c70a9e294a399c3730e6530060bc804f01f9282e2d78a0a8e8716d43a14bff84ee1bc25fec5b702320ada324c5190c912fee2e18b7508ee14e45294bf98a72170a4fcc41913f12fde45a8305102517be55585ef0d2119460dc81b10c1505fe328817e97eb19644768282961f19745874bf385ee0be42f385b3011d2ece2138bb317610016208858d1686056c5d8800501d52fc62d288b297df153429d8aac97db046409d4bd591c22dce23985c09487098c521422f86e208ba57bc5b115ed2b862268ae0924310444904b478be6291232ac5f50ca92cc62488b30845f00ac1174b2388962d1a57bc3b916e512361ef848c91d300ec474490b8be6242a570c5ff16452aa601c8ae0943f18dc50f49af8bfe26ba51fc3df147d1fae2cd8bd48c070d5430147ad8bea2aa238dc71b0f59159613a87ea84a7094c2b24ab9808a2bda42acad110a9296e2fb8a5a94eb17d453a4aa3858e2ae242cc03d10b128ee51d8aa18a822a8a54ec53d15412a1e5438a9c8aaf16bc2ab4a298fa628a25c2c5b5170901be1e9806e86b701141ad437d808a0df210ec897001208725f5c26103dd2fa60f88be794620e525f2c20705752f8e1b5842897c315042e14bdf81ba112458b4b1d87e20e424f0c9e10505) (ReplayFast.packedGroup 6 0x1dbe272850306f91bc62d684110d622ffc602831b018a1dbc62686f097ff16b426487af17fe33ae13a8c90993305d416c8344952317dc64c494591da244c372828491bf237c4a247c98fbe0b1c3e448018bee332454888008107020c142411d82aa0472531c2610ac2298c1a44ce9980e24142eb4ce789f21fe2672ccdf0f8a1fec49e8ccf999e28da671c8b1127a1f62670c7f909f61fea66fc2ef0f891c2e5ba85c50b8611dc29c8a348bb30c142b085d90e1618c44bf4cdd8b5a0ba40618277022e2be415d820704023344099813700da11dc0084be584ee045c5f2801099b716b41748a7f08ee122403481c90c9e00225fdcbfb0b8933660ee8c0693e316744f88284832703240c94c978186325a634c47318d1335e0ee89a4965709845958b4499ab329449e883499a700ac1ba4c9784ee039464b4cd1829e0cd2667c4891531333664187d6969309545a44ca9823232a2665c5510e05332618282ff1001325e20c8c96998f2ec4018842893a30de4223817504c20fc41a586950d2e1a6434486330da62744592858904a62d14235851109190e761ce837c89cf139c2c349d581962752662c48712db201c4b64acf959e1fe265cccb90fb5330e2d288a493cb2794278405f8b2e16d402f4cc185ce1f1265fc5a50f31329e0658ca6997b1e6c3ce8bc50f1d32ee1308a4a99731f543e88bc50fb932de059827c973311cc5cc4abb859e06d449c823e84af1f9452d87f282e32cdc1f1842682c72aec0b1834502e20d2a045c257011532d61678c3a994f121c17788070b8d05ce2238172992316b42cf41a584de06925bbc2cf194d2b3e05087fa858b0b1416087828acf1fcc168879482e712441bc890309220de42198175092217dc36281d111c61b2c1a2816916ee05cc1e083070c4e159c567470586ba1c12645c1811915320e177893d0a9616a42d585c909123162381c5ad1905079e38181e48117022c0fa417f88ee3242044c08902fd06960d281e699670de43c74439807200f421c4c35859e30d24fdc00b022e27ec0424cb18a9228d20d2c293034a0ad2656c17515220d143f887e4994b329465687c5195f0b543c14cad847e32ae1688780995311dc09b423f859e09541a141e785260ad411f81e6994f09541a54ca586860d1412a81750f012f0e177892482e705cc5e1417184be297a0b1c16302e2183a651c2e714fd05a618481689943244c5cb884e993f228452d883092a7254c3fe82d70f8925564aa87e505861f12638cc710da901ae244806b0279327656888550ff91ea63d487a4897317cc25c4c9b8b4622aa64cca9114c31c0c52d487f84aa2982058c2730832039c43f80b0966f16a459b4c97822e02c264ac4831919324e175893a991b00240098c8c9923122400447cf87061f3a358c3730d6127fe2d789fe991f0dcc0e484e2991b00443794c8b830e0212644c0090022004c3564c87840e155a642c54111b5320e17385c299031f5c2a08c5898ff169c2f24b5d890e2d7263ec7af06dd31ee48e834a98f309845924c7789fe142c1be4c758b5216ac1b74c738ae6133427b47f18fe20b44160878698e30b0440f4c6f8a7a138a636cb43085131ae2d787ae98d3120c62c4c67865209bc1494c658a9e316a631c2e9056d304e2088c1298c3120c239821c98bf0dbc59c4c5d88f2256a627c47f189d316e004801100261b2262cc0110012004c37e436f86e60dbc62bc38318ab0044009835898a7004400980090d8531462418c4f8a9e252a626c4cb0b3d21b6242886c9897169c24d841108f6248421f802f0b8a12fc053812f01a1311e2d98c469893004c3474c4784de167a622c1ad09c5310e1b680cf08591ea616087a8988301040228440987f15c40424a1f9106287a492c8e1124926ae2ff89aa9867118c6194a3b8afa170c2e2858b0a7228ec22985e2986f150453b4145828a03f2619c523129530be12d8c2d82f617fc1a54c2b85de24ea5d9c29112312e662418a32970326ec53b4b7988f61ed25b6c83f052a20425a0c87508962272574c0d3123128ae2098a768c3f05ec30f8344800b104400284409443169c1778924941f27dc4fe87a293eb122c5a249e388c612d24bec59b083a138a4b6c42d12a313742e0492b96da10f247ec4111189017e02f8bb28e03017c380422b80be08aa04bc05f012d04b602f812c91f3017c5c048db80be2de2004c05f0011004602f8010919b017c515401380be004a135c05f04d5230e02f89f4912f017c4b6489380be24aa133c05f04cd223e02f88da9117017c47c488780be2542042c05f0109220e02f88cc86af169c2d9885485c30b841ab487f92fa10fa42ac08f10aa0b04423486d819e0dc421642dd85ba1e7c16987889077278c460480d8b8a302c2e18c2d08e21e4c2a087808fe31e24165808e8f9f017c50787cf00122a123f5c48707c6081c3c047d381a22ec2017c425005e109a3dac425084e2534574476f815609d4378473788ba167a351c1b50fb51a162d6808e8a8f2a1c3ef8547117919ae18d889c8c6f2a1c2e146119032121c3c244ad86d610b21e0c4b3078212da1f4c5ad0b8d0f9e3cf848508ea2ab21f1c48708e6120c3c941e585fe07921d9c4cf0b360dfc4a2858d01d2010422987ea857b142445b41e585820d1202fcc3311260f8c1f3805f057a220a02fc05f03ca)))) (q (q (ReplayFast.packedGroup 6 0x169454043918f8609842ff881b036a169445a83910f4205d41a586950cba0e9c27c88ba89cf140c43d439181962d744b3872b11460d8424387c304c217fc40d836b06de21ec53783f1088e13e417488bb10660be41c844cf90920b4416782c10f421f84393883287230d0c34886950d2e23b434486330506139c1c843a783ba2faa19ac05311d10c662648c6e85f70a7c00d4245997a1e520f5c8150327205c4078bc5101105f608c84770325058e1748ca88037006c3fa801b1936006c41f81630bea01662d280591149058e00d883f0f720a64408816302e7229c2d284f91149058e182874110a622040ee8ac1132622a433e88ed11a219b4348823f0fae320c2a587970e060b4441489e102c60a9c08681210ca209f20b8c3051581016628088a88037006c02c87e682d31c3409ac6530269016600d80591829055618d842906d60df42c6844102b62d8209ac447042d044e61887e680b3006c3f3801b00b230c441e81130afa140c27c8a4c82271404422405980360a6440184110fce05a409a830f103a016406280cd02aa1b7a02cc7e708220c6c2148473090628cc0898c3108221ac41b580590dbd05a62f988450a0230c20aacceb099630c209ac01b0f560a643f388030b4a210427c88430a022b04422405981ca01644fc411389a233aa02fc48b1211006e02f801b027102462d187a480bf006c2fb829900be02443f18305022604d418285f702a9044e14c87e3060a17dc208811302ab1ff464c8782826b1a444898bcc812317dc00d805f05321f8c18280910ffa1fcc4b1870f122a2e7c4c98ce681230a6400d805f0fc60c142fb84110ffa0244089c9450d21024618285f716921f140488343106a025e2808b9e8123032c208842918822b4464b812d06b21ac45cf405f80360a645d183050532006c02f8ba301221a443f585f708221dba048c5f7151e01ce2d1879e80bf006c14c809100bd01c609682e50b3a165c209841506ba0ad443682070011017e02f801b05322e8c03887eb0d2101c608f85f7047e168c3a88891114201c4248808f10aa327c67482fb03ca0d0c0b4870f03aa07ac0be8679122a1a2c13e82b900e62bd415282a70146192c3328113074e07fa038c071025a0b940658753012e109c214848508ea2e145f283590d622fc204bc753025a0b94065859d0b2e104c20a835d10da01a40048207056a0aec04b88cf0a7e306202fc01b0532017c048c3051745017e065831b08ea1214208801b0bee0a645d1809100be023c3b786910b4a1eb42d188b30217140445e405f819610442148c41192e0b9409683590d62304403480090062017c103822d044e14ec28b824b14e2167c25389f111da1a441a182d317e102462fb815500e317dc11f80298b461f7a00dc29900361e9c0b887b70f4a1e9c18285f700521dfc34d8a8e80531e9c18285f701962d742438173011e1ea452d870f11c6245434581e515ea0a9c0af80d30216042409b81350052024417783d300e105ce4ea84130b2e121c5ae82e90b8e0f4453b8a6f172105c618285f70822259c3bf87a5151e05563b78690803705c414c801b02aa023c66481730fe62a443c14173811e17dc4ea841304ae1c3c47186b70f8a2a5c65341558bee1fcc3f18491060a055434d864e82ab1f8c2d689d516ba121c17487270b361674209870b0b8e1fec52e83d10bb215643fc86490a320aec0aa8335048a13f418c401b82e217dc14c8173060a006c04784cf0fd61a4454787ad0f2a1e7424884fb19d207743cd44cf811e0c142fb89d5090e165c2d287eb0d2208fc3d68a870b81006e18285f700361fac348823f194a2a3c26747eb8b4a0c142fb88ed1226264c4b1889d09f2226a267c5ad05ce24f418285f70f2a1e7424882610bb21e6c08e84cf0fd6109c01780c50d711fae08e84cf0b5a0f8c3f584cd166e150429082770ab61ae44858b350f1d047617385ad0b3a104c20a80bf0fd6081c2e385550f2502fe15a811d0575006e2d683050bee03c408f89d516ba121c17484130b8e148c1e887270b4a200412a81b5047e0b3c55d88f10d221a4c01d81d511da244c3338af5172e086c051884f003602fa400ca2914de1f62393cb5d0b5a0ba424385c707a2275420988df0a820e0a0b9c1710532200417b8cc917fe1e140b988150b4a13e4409417385a2203c40588050e4e05cc40485a50a06204a5ffc5ad0e5227545ae848711be0ba42ce84130b8e2fec601864911ef0f442ac48018e5216e42fb88010f8e23dc3c286110196275465388df100e104c2aa8c8491ef17dc3788a8e91bf2754653812d19ba104c1ae85550a820022400c23f0de31a4448981a282e3259c20885f7053205c43f18783060a05d432786910d3223b44898a270da61fe467088df0fda0fc4378831b005e031436a84cf011e1b9637289788de310442318473090612d451a848b13e22cda327c783195a16b43c18175194a0d241738cd482e3259c20885f705321bc4182864f0ede1a4411f8a8f0f3605c427d808f0f5a1e723b7c30511ed193e18285f703ba264c340867f0c621c242eb848b0b1a0ddc277417192ce10443c0879b099e05c406280cd0d7105c620884cf063610a40b883e304ee1ae401580310c9d133e2678cea8de3259c2fb87850b4a204c3788cc910021a4448985d7091616343b784f91029) (q (ReplayFast.packedGroup 6 0xbc06383588cdb1fcc3f187f5060a0374598446d8bde27b45a9428388222f220f6c44d089622620b8c5ad194503361b980cd085900c60188358811311b414f808908da05c414c81ed09f21ef20f6c501066e07b42e583910cda1a1428184f91112216c40a88b706fa21d4182826113161ba43488695113a23b432e8283050a037c070833503ea06b40da87db0aa223544478c7509c519b60f685a3075713e445c417188da02240f685cb066e0e44272866d0d0a0a64281837d0dd214040b887a70f7e0c142fa8b3f0d220d141d5815f0f46154446a85a90b562e020b8c171102e21dc44f8305162905c62fa856104c205c465d808f199616b45be88d50a46153c29e858314a61bdc3958679196d19b623680890cda1f0414c881902e2042a336c46d0112168c0f64665884a136c2cf44218b2e16d42db81ff86de10920f6c7a505321404484413f8a021fea044c46d12aa022414f87ba8113255423681ff0b960cdc1c8866511660a645fb881308f61a1404488af09f613f445885f504c22e24348869711da18cc14181d3024216a42d588071912041c4dd412188f623543da85230b3610442c183811401022623681ff12aa172c19b83910cca22cc14c881317ee11ec34284ab09ca10844c98a130cfa23443368945011e0a9c15280890a9623542d485ab100e2084644408993261a0430b867d11a2077444287d913fa095447981f904fa07b409f8121011125162d6894511aa0b9c29c89fd147209f4059872a92ab11b42d281fe91bf11ec395868d100e253461b88d4866b013419a4821820e2b9a332c46d0b4607fa1dec0cd002907fe3fb829f0b960cdc17d85a10ffa11ec1d482990fc61e9441087f919c213ec27e81ff0fd90ea615f89630b9225542e241ff84c217d418285cb066e0bec3f787e913161a4434b838d11da1a1c4898b610c66237c29287e5180e0a9c15285d703aa122c22881ff097e12f4332819107520ef42074821866e172c17d82990f4a1f8c18281dd02e21fec55c86e90fe620843f28c070d0218c466b85070fd9208641088de8dd32484080891888db11b43ad8505175115ae208892118ee2d0a236c75f066e07a45d2877b05421ba43b985f7174e14043bc826108da15ac243875902ea0d2c34b86330a061dac58f856117c915ae5d3846d0a021de437487730ad62f9627c877688db0b0416782d10ec61d7423687588ad717dc130856119761d8c13785ad17ca1bdc4718b8906960bdc0ba875905d229bc34d856a97cb2c9432b46e98d0a11ec5d3850109f21de43bb8cbb0ec609bc2d685c109b2153c29e89011919195e281876a8ad72ff46464513890a11d440e438d8a5e06dc34986950d2e1b6432e863309ae07d41c68588846f00f401d84ee833723b43438913180e0a942ea82370a26066c2b586570dd12f3615f82e717152e8e46f87f4971705b44868ab506952dd628f81a909512a1600480131509066e0cd8c0696c323b44264b5d8166058a5a4c2e905ce1e02013c3ad004d28ee2d38a3a810311340404a2f8b4e255a013c077004d02062ff808086270c4c517490b9996242a08bc2e5022d1836174860c966f0c3c674487f859e21fa4fdc2e513f524d612a8934966b0b44607446d85de11b22ecc2e90bb105f6172817c95230bfc5484b1f8bfe31e257ac5fb171515a6177856892eb09bc4ba481d85ca2072568c5a70b892b062d68c62956f11ec634454789aa151a1ecc5ad07b10fe62a58bee87a70f4c66943c38c4a1af42b08b4d0b06161c1e183f895030cdc64e4089806e0222538c54b0e05237e66088de94d3145c2544a4d853e1d7a524c8f113421dfc3d18a0f04b6303a36eca450dba2d324d0c5ad05ce1c0c4d085410b8a11c453b4a23915e32ec4584955953215544aa4a138eea22c445782990842204a4fcc7fb19762b1a4f8c54f1451242e15f85ad11e2242a4f2c79d19761e6a4eac011001231224d0c47f134127462aa8a5292c70afc4788caf11bd25162e185c5181614e42388c88901b0bbc2e4468585821a1415f82d1059e2032484c9090fc5242e2e185c5181614f4238879305aa28a2484cce702e21fea46fc7c5054616b438187271816150446f48f18902258246fc471146905c62fa817083c72dec409419b854a066c0f14117825a04f409b8069022e1b52467c05503e503de0bb8ab7009e1a54320865d14d203da136c20104d9219e01e8037007627940f9481d97ca16d4008480584c22922400c5f10bea22f23f5c47f0b8117362e684e88f9f096c58f460981aa18223b7c6d315051a6e244869a8eab10dc52780fa80cb190403247278b8a16b4511470b84aa2142363cccf0e1508d611a84ea8d37153c2e3468b891211dc519464f81ba020a15cc6990da61a4448983c1057212ca325c2d1059e33343cb460d8b5a18345fd88168c1b16b413785d918c61f7408c8b7517f228a22ecc5ad0ad204b41378a1318c604643e74569891212562aa85c688db16b40968a7f19b6122423b8be50de50ae62ec846d0d8e18342eb85d5092a15a415c45d9891e175a17dc2fb0ffe0e4617d89dd05f61ffc14c82fb115a0a7c1c888bf099f14044df43918f86133c40d8849072217643d085a5116a139c13085ff02ea0d2c34888ed10ce1d541c384f911760df40ee89d1050e2ba445145d98fc2032c24382ef100e) (ReplayFast.packedGroup 6 0x11ec47888d5161a2de415f82e7082a104c03385490a720e0c47c800900261c12033c8f10a1a26042fa80670fda21cc07bc78f067a1f42033c5ad00ce29243d2406780aa09841a186950d2e197431981f303a6048200cc05f01120bfc04780670a0a022402f82ff011e019c07885cb066e006415084110b5a09bc64884c706fa055423d857a8033022402f82ff011e03c419b82a105ee0c1403383fb0b5a03c4137820d0872140452a83ed04de172c27c8565003221dc44f88b70f3a22a402a849106f202ec07f8b550c7900662e5856514aa0fb418382f70bea098422e886b109621bc3c782d101762cd4486801901ee06c434a8aa90c8203e222ec2610bea0fb402a8a8908ba091405d8ae088bb09842fa8a551132214c3cb88a705a202ec59a8561148600640d88908887311ec46a854f0a7a13644b6890111f10fee2d687e304de0fec3fa850109f22b3a1fdc47b11aa29742098664878702ec43f433d84b606fc59a425f8a12205a033c30500ce097c14b8bc6867332e43eb425f852e1f8a033c0f100ce04962e583370b5a10445bc82a104de0a0c64884f306f90476130805514aa0d2c4da869503761c6432088a50176054a033c5ad01e2172c19b812504be17dc2fa806710e221dc101847b11aa1ed42c88413129e12f403b84a480cf049412f833d0bea17dc2d6830505fe0bdc19c806708ba183402a8445023a112c05d89c7037627f41738ce280cf049412f85f70bea0ce419e85cf0b5a0c144fb8203067601545ec844b138e02ec3c2826f00cd0cee3dc87bf08f623543da85490a7228aa033c05517b2112c21c89c701761e643c8879d00ce13ec3cd4339860a1f8c3d287f70fde1c8c3f987fb04de019c27d87f8824b0c1417b80f106720cec09287ed10120b44106878e824b03c41e181250d0a0fec236860c87f70b4415f85ad0ace04743c0877f092224f4040879c824b03c41e182bf0b5a1f8c3d287f30f8a09bc1068055089624f415b87830ff603b414981d303e6198432286d301fe04944d58ba287870b3c16a87e3041a1e0a12fc5ad060a0bfc17b80f104be0f0c3d887ed10e620243e881bb041a0b9c49e878f10ee098459a43c387f60f0a236c20d10221e9c407849101010fee2d683fb0b4a1eec44d87d909220b9c0408ce287f7169445283fb0fb108362ec820c88bb1ee44d087a2823b16b43c08797023a2de2222c7d511320fee173847b0e4d0f0e2d680f10fc61e943e28cc104de01542ec893d056e1e0c3fd883501da2434475829284bf0c1412f83ab9776204a12fc21305ee03c412f87b10fda09544fe820d06c72cd43c7425f84260bdc078820d06c6097c0bd830886c716944fb87bb0f32095459a43098f4a1fdc02a8070841b09bc2d6848705d22b042e382b501da1924106829284bf1e943fb87f500aa01c4478816d0f0505a6222891108c1042e2da87ae80e306dc4934067860e0c2417b837908960154033863d0cb21a941c9839506c601c412f8177156101c631286bd07f5019e17b837903a223d44d284e903a6174461e829280bf306c282807100ce306c04487c1021605a404782ff10f20154455844d0bee05ec551834516a61a44069891300be175a0b4c0f1066e0a8427c85cb02a9042e0388067183622ac1d588a110f22f14085406798361414038808901e20cdc3e082a100e2306c0448501117a05a4047826f00ce0f0c210c4f906f90f0e2088989078611e45568b850f5d0f0e210857a80cf21e403388a082d32a8c65d83aa80cf140445e880109561ff40b483ab04c20cdc2b08b3f126a1a443ef834300ce0b720b4c44b117a098440080550ea2218c4488309060e13e445c85611486297c0b488c9033206e43288aa9016e2acc31e80fa82d3196432e88f50dde0f0a038cc1b0a0a01c460d808902d2023c2f7845d0b461fb422687f488bb10442d182c705fe1e943f687f500aa11b2074c411188224642c680e901ce114c22e8b39005e0d645718c4c82d303c419b82a10b9605a427c815588223104137837d02aa24642c680e9014e114c2db8b39005e167c265835882d313e404885a302d10fb60f685f110e105a63fa85f107da1fcc2488b970fda05a43fc45f183da112443743ed860e0c243fa817b0be21c343f9849108721fa43f687f900aa0fb22f7c2c705fe168c5c78a7d0bdd18562db836e87db12441bc86151042267c1f683f316e101c62d180708af710444c487af18bd01c660d850500e2023c1638c1b0a021e943fd8cbb19cd01c60448071064f03c408bc337054101c660d8071057e0b643928953064e1e0c2bd847d110604b456a811680e3022428087a50ff620d427c85f10ff201c417b8804864f16d42db842108f228d2038c7ed00aa1c9413785f106fa1fe419387c500e21e0c0b6890d0d221a5448986410cba29cc558848b089616343f943278ac217c429889170b06122c375858d11ea27043f943258cfa109a033c47d0ea601c409682e5064e0c943748883010a105403386fb027b033c09e470d8be229ec440870d02f61dba4a2c03d006e0e52484c30715520882038c071121110e65458a4f087124e60b680bb12720d12372c91311da1b92032c06501f9249e12a89b488db05ec2f8846c921304b4374488f84c2274c4d68b088c2b27a42328614904312dc58383948dd311f4493867d884a))) (q (ReplayFast.packedGroup 6 0x47665d8ab51495019e00c85031719017e17f833a8033017c04480f10b96019c00c811d052e2d8c27f837c823b0a5c2b540f787e2187a00cc0670a0a019c0f4801900be022407b8125011e0a5c0e6833f0afa0fb409081e50582047408f8cc302f62aac348869511da1a1c4898ca10c82264415381a30622175c025845113c2066c4bc81df0c1107963f987f515921f8a0e6c3ed03d20c1c18281cd0582047408f8cc302f62aac32a86f0839b0fb43f687f502f6095c498820c824b0fb42d68125052e080c0e6811d8756307406e864f023a1e5a0e6c7830cda0b5415f893d0f8904961f682970242049444f88a90c9e205a090c1211011049614b8307183a1bfc0bd8491168a1b2c489861d034504861f6886f0c9e21c207bc0670032017c044829709fe03dc0478509024103de28480f6824311ec263812502422022092c12502ab272c60e412591da19fc3488709055e175c31781e48243205c40786dd102903de14b84ab0b5a23c458682e709fe0eac07b85f5024a21da07bc1210fda21cc07b887682430484092c89f0ff61e7422580dd02390486090844b01ba04943fb811d0f31049622581250ff21e6c19e87da824b0de45888b4c82430a8c44d87f3088a0cf43ca411d82da02ec3594067823a019c02f808901e2172c19b812105421084074412188f62ce40b88950823b308c033808901e2172c19b811d024213ec150837d0505047604480670032017c09083071302239408e896501662b8437f411d94aa09841a486990da60474226888f168a0ddc5a5411d8fea1e5c168811c8243019c02f808901e20cdc090841112422bac23d87b5005e10941d789bb07a20f4c1e485c9025e03444a782f1001e073403c809b04210486078812480cf006402f808900ce05540478501024205543df81eb08f613e40b887a90f7a2354525855115690486090850107da0c1c18282e10fda21bc4388a610f590c163fd889f11520b0419d42e1860a0b043d682e119761a444898b9709f2229a090c47b09f205c458688d5057e148c2a883090bea32ec0908874861311ec0b888d50a7a135451c82b9882607fe26e842482e3165c2d485ab03fd05560aa81710a0207ae2e584f90ac905c62d688f1161a11ec3bf84f90a861ef43df85f5148e2f320aac15502e221bc438849103d6140443b41eb8bee05ec53184f910e905c6280815507da0c1c0f587fb113e22a40bd8491057206d43ee817108c62d9215cc88d0e9a217c2d684d50b720ae43ee82e70c6d0ae60bd82cf16ee187c49c83f3057107ae0aa830707da16b418281eb02be05ec52a848705d21a6c0b88a6f0fae31645ae8aba83d70c1c170826100aa0fb42d689b100ca0d240d681b501ba1a5432080ff09f202ec0f5826f067215440b8897d0f5e0f8a0f5c1eb10210b861308055109e1cf444c817b07e2223c4d78ae113620f9401180b70362158417041558b5a23c423d88d51216332c27c854306121fb443b878f0fa217d40aa430989aa16e402a83090bea1fec44f8a9b0a8e112c0b680bb036a271a184c52309aa16e409087fb1536151c0aac1b51271048613083430d2a1a5c32e86331192160c2b086a30ff1019e00c805f0112019c04788e50b96019c0aa81210f6e1ea418487b906772dbc52d43098afa12ac23d833b0b5216ac2798a76824305540908309067f17dc37f43098afa0c240bd86fe86130c240f286911226169444d8a5b11490c263f987f5152213641618308824301540aa857d00ce0fec23d84fb183a112c090815f02da0cfc26284bf07d6122c1d485a5115e159e1bc83958d820e521d4c7f719c213641bc8be710a104862e584fb183a112c02a81210b4a22bc1bc83a9016603fc31e81d111ea173421943a988f61a34403872b129a235429c8c88824311ec19b87f7075228dc0908cdf05e2152c46a85ab153213ce200872d13750fee02a81550afa11ec60e844b07f6057c0b684bf0916175c38788e30d6e136465f85a50fb22a1c40644d999ca1e0a1fdc47b07f607941d4834482ab019c0aa83ed060e260426c87b70f721ea41f884910c3d13661838c1d00aa0c1413087ad0d221a54489865d14b6277c45241559846015460e844b02aa131e2fa898082ab260423d826102aa057c25f848b0bae1c3c47187ad07520d0a236c5a9156d11763ca878516f61e6a1fdc47b0d221a5448986410bae03fc24580b3097a1a34395880708020dd446a85390011055623d83490d221a5448986410bae03fc24580b3097e12f434683c9013a103a090c255161e2142033c067040604843d887ed10e621c43c781bb0bee09ea090c06702aa080c52a83ed024217dc3dc87f5114a1e5c325805503760d1e05d89c68243019c0aa820314aa04845c882030b5a0d1c2e185c5127a14e44fe827b07c50d1e02a82bf05ce0d144fe8695127219743cc870b169104862d681211816170c2e28539179d055603383ed04060c1c0aa87b10fda21cc3c781bb04f50c1e2fb85f5115105560aa83d70ff61e7413dc2d1127105562d68155184609ec24385c70a460c14183817b19850c1e02a8261069226c434a81bb167a0d1c45243058fe61fd4248817b165509ee02a826114aa0d244d886950d32190436980ff041a09ec08e420d8fe62f4c3fa4155857e0ba452a8121023a2e42090c2bf06123302033c5ad01e2) (q (ReplayFast.packedGroup 6 0x2c409c833d07e602443e087a51722169c19b82b918a211ec2398a770a7a170c46e82f118fe179c28e838502ae1e321f9c297016103de2d380f6867b02c409c80f1052e1dfc3d183b30f4a05b404887c10b4e312c3dc83e90f7e096c2ff8c2f067a1a5c3dd86330a060f4c3d843e98b4e0a5c208850709f614041be87b51232120c239829114ee15b463f409181620a5c04840b1866e03c405882a087a717fc1f8844d0dce2cb216bc5070a02097e27d837d000902c609c80b104be13041d983e907e605b416b87d50f8a02ec07c844b0a161f4216bc4c70a16096c0b685a709fe141416b80bb01f2112c47342d78fda1fe41e9840505ad131e3f9850517b103e606e80f8898304e41e1425f827207fe0ff825e88a302ec06e816d01f107fe0b6850503fd03e61bf80f917e618f4245890e87e703c41e4c50b0a0a31dc002425f8a121e72058c1390162097a15ec2bd0f3d02c61e183f30bf602c43e3850510260cf43f140b18bf605b41e480b1011d0f0e2828345997e1e0a15ec5a30f05097e1a28509117907fe12f80f10a12142c63b84ff10ee001415e889f0786037405d8220827307fc09c82970f4a121c5c882b98b4e1704628853d057229da07bcc7f0bc60bdc07b413982720a5c0ff444587e2096c57e8c2e83ff07fc3d187c50a0a0fee2d287d883ff0fec2e5844503fe1e9c1f4c3e90fc5111615f892483ff0fec2438203011e07fc2288b9105f2169c2438445066e03c45ec80dd13961a0c32985a505b213fc43988af08962d6a228c5a7090e080c0ff82f9066e1e9421087f502f611143f989cd04b60f0a222c4110a161ed2210c0f105b2312c27f87ed0fe61fe406e89cb08960de443441ff8b4e1704628853d11b6104c2d381ff0b81102e2d3854282ab05541f987c0880b18743f9415582aa02421fdc33701e20a840aa83f287f3168c3e243f38ffa14145f843458b460f0a0aac505173d02c6058833701e20b642828c77000a2e8417c83450d2223b40aa43e98a0a2f1a1e4c5b312a60cdc07882d909fe141463b800507921f443ed87d501ba0f041e9c2f717e61794245855b16450f2612d834b0d221a5c4768633171a0f242ad85e505ee16944e5889a8793096c3e78bdd0b050f0e28487fa878323bc1a243b3875632ac3e243ab85aa0b3c3c140938276024c09b43a98b1e12f21bfc0dd0d650d2622d84a4823b102c08e433f95f60d0a19dc19903e6076c5544339810a225c5cd4311923e0d1208ec8c302390c262a487ea860f230c04e84bc860b313c29e88da83cb12044a588f103ca14e418288db030612645ca83330ae224da182c481129623c40f2853911b612642608936847707e411d4169882e12840b442ff879a103a170ca9d147214e4458414f829e0cca07bc48b0bfe03da16cc50b05410b5e3488340857717ec5c442af88fe0a0e2aa894a84af12041784211856e045415a8201010a2ff41fc8267080a009c4ce420d932e2c820f5c82905f220420f3c587096e156c4a041e58a9212244a541cd8a2a28d20ddc51d048615e20d4c383035106be56984b28353004454241a5836e07ba0d1c1af03ae06720cdc5a70b6620c2092cbfd001104762f385e5093e30fa08bc45f125903b62d5801080db2f04036881c817f0b6457940b18f920b5c4b740838016000c379405f81ba112404140198032142c02f408b972622e202fc08901e2045c0768019023a141c045805f011213f405f87b90f7a1efc0bd87a50a060c1c2088019011203c42e581250162023c0f38a44817f006428180890116006408e80ed0a0e0c1c208805f01e2172c09286ff0162023c4c0826116121a444898a7517b60aba058c411188209bc64880b1090e304c1f483250a2e04b42ac40b184de16b405884a9001e001c0d480d10e5602fa058c26f0772147c05f82bb015202c2092c2f705fe023c2d6826f19222dd415a40ed811203c419b82a1003213f40458019023a141c02f850301da308c18386ff130202241308b090d22244c5cb8a45113903b604480f105ee0bfc04785ad04de0adc07681a48117047402f801908f62c342cb85a90b56019e017842506d2315a02fc0190a16006404480f1066e140c1508019023a017c0338507011617dc04482bf024a023c17f898115561a444898a75158a175c245858d06fe2f6a092c4110bee02240bd80190b960b9c174826f19220ecc0cd81250f461dfc3dd833d0f7d066e2fb82bf0fee33043fc87fb185e2bec2b087ce81170064281819a80bf006428580190a06022c00c819b023a141c5c885f7011205ec15f8125011e017c60e412585ce0ba450781250fba0f0c3ce408b8032066c2fb808902f6047415f87a50fe61fdc02f84490922023c1748cc10f0609541a586910d2a1a5c34c89130cba18cc36988c7078209540db84910fd21c8c3f785f7070e141c563808b0ff6260c2928b568337019c37f412184b61efa08ec0190a06306a033c0190a06047400c80670a0e1d0a08ec0190a0600642858019024213f40448067057e066c047811d05de2e442fa857d04c2288c0dd8b3513c9047608e8bda833717d415f82e705d22924507812584c22cd465f41218032140c61080678032019c28387fa80cf006403384fd0ff2140c3fb85610a1617d42be82bf00320e1c04487a513f2023c17382e919821e0c3e78afb1715) (ReplayFast.packedGroup 6 0x275c21641058a9e10ca03cc8e1080a046c03c87ff08f6235408284330a7a26fa082c47b129a256c1fe84251672054203cc47b11aa17140cb807901960a7417883bb086625344ad83fd1672064408283a5008a0d6c27a88970bc90eee29e8107098a1024501889702ab1d1c097c5a50e4901e623d85c511aa01e4090c351069a31742f28515086501e603c87e70a0630c203cc0b311aa148c23d85c5057e065c21c850305b2142c0e5812100f2080c09780cf018e131462e839f0866109428b85150b3a31fc0aa8ad50d52283c13e86750c2e19a40f7821903a607dc2d286ad03570eec13881aa80f30b6446a819708f601e42e244398f8a0abe28183fa80f3237403c419788f60abc2a0843280f3235423d85e70bca127c28a8433129a256c1fe819700f2025452c84f507490eee2cd84d100cd046e23d8413118a00bc1dc83ad080a238446a85c50ab20b9c5e189c509322b941dd841b01a2061408d440588f6238446a83090a721014219c38300260024008840786b20d74212440591c211ec20384bd0a8612644e243e98e5606a21e3c53504360f1c26b426381e202c4451821f0f85069e2cb85ab0b5210ac3b4800906e906862b181db09e103a60ee837901c2037c27886510dc6183c33180ab80a602a613181f28037006c23d81710b8210142a781a08037140c27c837d108614143d5883708a203a42e5801b18a21014055880303ba06840548bd5129628cc4be8c6b06320d841f4844101a613243d5880303ba0a8435880e5050e1b7c34081a70c62108650b852087d320fc41e844706f22edc2ad84f116762c720d0c53d09ba16fc0d040ab81561f9a074c4f90a0603a427c883705f6212441f845110860df45e28b63107903a641f8849106e1144421837d178a03a441e43d3861e1b921e4c1b503dd006e2cb85950b5e16c41b78a330e76109400d83d509c50ede0ee8af109e21b8c48a8663050e07bc070862a861b05bc258405180a205e407e411381762f7a055c2990eca169c39782970f56044c055837315c6136c26e859f083a252a056c30d01590bd6338827c841306d410442f38b6a185216ac47b12d90ae62d982b503761792154c17b07a5054625e8151069107060e088251729085610a8586844711cc64a421f852e0f22105c55d09d1073e2d88986838f05d416a834a8383126449b40ab880a0afc2818837039e20fc22681c10b8202ac5cc848706321e2417881ad038e05bc3d5820980aa271a0e0c5bf0381073e23d88d5038314f42a781a1930a28ca089c4d50b5a080c66584050f121f2c15f80bb036a09f433b86750c8a185c0898503106d044e05d8647022620fc4b588d482271f2c5498a64815702ec2438788815321242d381e9035a170c5ea894b057e121c2418789146602a4549811310861f9c0e580ab03de196432d88ed11ea234413e80bb0eca0a6454a8802833f29b446541138aae27fc0cf82a90482082a055c4c90b4e074c0ee88030156167420a82f111ba07042f2820913d502ae62382f081532f54424894b090628cc3978bbd10820edc20a891b0037044c3d583e9057e1f9c01680b3035a2ef442084510036212405587650a0609f441b86770cea191430b8a3d08422a4c3c480d1043e088c32380a9107e138415082b90f1a0bca055c01b10922ef442083e9005a031406586df0996070c0d084df08660bd200dcc1708a22ef442081130f560fa415f87e7005a02cc0d6801b0eca140c13e88370cee19d4322861708421e240688647015620fc21c847b02e1006e2e58bbd1082044c00d84df039d11464228bbd0a022102219c8e11632107c2e041cf88f617042d485ab020e26ec51941c198ce0ca44c64113839e070408941cf839e071c08941cf805a14140e743e98fce0fa460a4421805a06b406580c70eca1b7c51e81c315250fa608983e9080b17142e18c0b08e614f451943f38b9217142d5870087d316a42d58a330906153c2e44327875a0ee42ac43078b5a17120d2c25903490ae623d89c911a9083e47a897e83ff0be44c94155865e0a3c0d58519041d048612a8120828b161c2c485110a6d03e60a3828481ef05040a240b181621e945c880b105721edc078809102aa172c5e1877f02da07fc19383070f72112415f80f90f7e1544628894b17aa118c53b85030f6226ac07b86cb0ab615cc47a89c10f790c1e2e58bc30e3a169c23d82af11aa237c2a088f909322e541838ae4857302c404881550f4a0c9c5c884110b4e172c2a8850309f231445ea837d14ee246414687ae83ff169c60685c30b8a15042398a7681f3169c2e5854b129623545ea848314ee15b455f8c7f02ba0e141f482d681630a5c048815503fe0fcc2e58bc3066e03c41e480f9011e1fc420282b90a0a2f64058844908a22f1a058ca550f2e1e142ff80dd016110162d382af11aa0b642a8854116f2104c46d40f98b962f0c2d382e70e062c3460685c50a8229542398c0507c62adc07c8c5a87e70fcc04782970b962f0c3c1833701e20f243f187f305f2272c4768691135217fc21087f487e7169c1738703181a2f442e241ff82aa024414b85cb178607fa07cc0bb089203e21e0c2e70e0617142398aa0867b1b1421942b98f2e02ec52a8811113203e428583ec84430374110422f88ea2fb209cc2e500d200cc1178207044d02c617c83c08123))))) (q (q (q (ReplayFast.packedGroup 6 0x4742d68019053e22ec03c88d5028a1ed42868413061211d20a2c08b114e1404627843882870ee40e0411d823a084c19b80a70116229c00c82991176238414f836d028a050c26081e505e1050e0a1850c828b252c12b85c28287022c453853d03820c1208ec0191176022c45387db023a050c2a08555082d050e04588a7003222ec2d388d4823b006445d85a70116229c3ed854b11a9029e3fc8bd70eee022c45387f9014e210c1fe80190d0a07a445d88e100f211ec1508c4b129621d45a08143023a02cc346872b05aa253462985390a1904763bb80550116229c3fc874b04fa271c33a815f0c2e047446488b682871fe40da8a150aa21f6a053c08b114e11ec0a28295102a1ddc3fc829b0f7a029c21780dd098e21d45a08055028622ec5178ad10f360bac05d8b7f05e9050e04588a705361ef43bb84c710ea015414a847b014e10bc5a0881501ba147441687f9128e169405982d5115d029e44e866b16721044292408b8ff22f5c0538777041a1fe4255831505f616cc27088b702861ef442182610bfe022c23184870f3607540ba86970d3218cc36985a5115e140c43a83f1164a2ca425a4315814e0a743bb420d8ff208345eb421f85f22bd2106c82d014e1ddc28b87f90956029c3bb81430f7a0dfc04584e1116e0cdc2ff801904c20bec470821f102a0be41a185a50d221a5c45788ed0c660a1406984730a060df443a8919041a2c7a10fc0a705321dda106c55b176d050e053829f0eed029e04584e1116e1fe405385ff0bf217cc42188b91176238457b8143057e248c6068c5303b214543ed8c7f05920c74416414389c222dc05385ff108617cc04588bb15ee17e445c88e1062a1fe42418c5303b21f6c0a1827d036a06fc3de8505115d050e05384e1116e17cc2fc88b911c217fc421808b11762bdc2418c5303b21f6c243879b02de0fa418a80f108c61fe433786770cea23b432286190da6185c093814310ea0fc459984b10f7a122c10f85e7113a0c7c10688148287210c3fc888910b61d242818295115e0a6c40a87bd04b2050a1f4c7f9089a11ac43a43158ff202ec1f441d985d62f820a1c9df16b206f402781d912ee050c18a810d11d1029e04580a70f3605bc3fc80bb08c6138445b85a5115e140c43a89590dae186c5c385050f790fa6243879a86ff1fe4053879b05b60b2c3ed882d0ff22e4c45c8ccb17b5029e5c988b9090e022e053808a860f21644e940a7814e12ac18d872b085a201c213866b0b3a0dfc18388ba86ff0dfc3bb84e1116e17cc00c88430a3a0a544168ac910290dfe05384ab063610b440384270b3a104c14e82fb172622e4183c94d0b822edc28a83e8859b17fc63d89aa84e30bbc48341d584c210120a2c7f9057e171418385c903aa20b42aa82c90fb5029e0a280a7016609c4065879b059a22742238875053e1ef427088b70ff20a742818843142a05d4130897a859b104459c851f020109c605387f90eee1124226889d10ea23f45ed4145814e138445b85ff10860a7414a87770892113444e887508222ce41cd8b42814f1444416814509c222dc05385ff0bf217cc42188b91176238414e8a2f0eee1e6c0b78271082214c459c42718eee02cc44e820d052a2052106c0dd06fe0bdc10641458ff20afc16582cd05921e6c45c87db019e031c1f986c2814f1fe40a2889d082200bc2d185a5117222bc462817106fa110405386c30996167c1388101168514c614a85259686147e1cd837c828b051443a84c78ff211ae2818bda828b1fe40a28bda86430984616414589c222dc288882d016605143bb83210f362e4c45c84c710860ff4130846b1859131e17684c70b890c863bb87f90a4a2f5c3bb816f09c222dc1908b450d961b5c489861b0a3e24a43238815052e1ef228fc4e1116e0c845a286d10c661ddc1f888bb11c2252c29185310bca147c17b837f102914c62ad8580864313842458491117623844a585e70bc614f4190452589c222dc42183fd121a11ae4cc8152828b135427088b707e202cc3fc888910b6032c3cd829f0f7a0a74421826102ea101443f86970d32168c31986d3118e11ac0a2451f917623844a145118ff22f5c28f87770a221f6c05984e1116e1fe428e88430bfe05ec43f83fc8a3f14443ed80b309c222dc3fc80cb0f360b6c2d188b9053e1ef40da827d0ce61a5428e88430bfe05d45bb451d8b5a0b8c2e24517853a210a27fc213054613fa288c21305462e4c45c84ff85ce1c9a279c167180203ec14380bd016e23a21a3c44d00aa0d1a270c7f90b4a140445744c18612130456844d98a622192263c5c90a9e0752260c5c308e211d629c8c5283ab16ac2d48c52833b07540ce44398a7a105e0e08c52880b05d4168834a827b01a409e4105884a2abc18c841302090ff600c80b111750db614e8843003203ba1b4c16f068d0d6e20b843d131212841c8410182021102072c41901ca110209ac1350d050b660aa8892832f16bc5d685e482430db41b48c54823716bc2ba40ef8a06306c03cc8e108f601e4490872b084e10b42ce841506d60da41f4811b11aa17140cb85150bc6179424f835b01de048423d842d06da0dac21384150776003423d842d06d6109c2ce895d05b20ff41d0810903962e0c44543fd853e0b621ddc6ad0b4a1b521adc8dd065e055450f41518b4a1d1a08dc47b00f2) (q (ReplayFast.packedGroup 6 0x2fac184c65911ea232a0b9c1b502e607ae0ee8993125e2faa084c059115a0ce414c829d107e0c240f5808f10220a7c3dc817304c215f4470830503ba26cc4c98551008e1a04476894b17aa185c3188691156e2fac4a484c9035a057c271897d18fa108c08480af04f2081421043398fea0c962818cc28613084c27f848308e6320438142b78a0e22a2151c1e905360a7c4228779003202c445f426b8dc2194c10b41218b4a0b82001c0030241099e0018c8a8063000c018421180060842112c0030671087e0018a84841b000c19241cf80062b8a0e0c003076905560018358825f000c1af411d80060d72074c00304d5021600188c280fb000c44b407b8006224a03ac00304cd0196001888680bf000c042404585b630ea021c2ed090e255c55385c8807f0dc411240398072181a00ac0bb162d0036001803f0df603c41ae8359001a121c0688428801b000c203400b92561102001c00d0016000c00a81e900f9010617c8b12802b002c001800d0daa00543478503006b16943564015801a002c0018035002a14041dd40358006003400580350df600fe2d186d4806b0474006800b0006070436480350dfa01ec01f86df008217cc14e86f300be2b2417b808f07b20b8c28e8203041a116428c82b2808300340058003007e1b7c1c381c10d921aa4032811d008a010c355829d145e1bcc1848b7b06ea0eb41c180d10d7d00fe0068003001600d437e83f100821aa408e801904c200fc2ff86ab11c22cb42ad8b1f07ca1bd45f986d313e901060068003001600d437e80450082111c48c86c8807f0034001800b006a1bf401f804102be05d40bd86b912be1bca01ac00d0006002c01a81e900ea0a6c01ac00d0016000c01a829d0de61aa407481550d1d03a6001800d001603a201ac003001a002c35480350d1e03a6281845c806b0474006800b00061b7c00c86ab05461b2415b8015025e1ab421c837903ba1b540e780e90df6087c17b80350bca0a1c2ad8aee81d30034001800b0d56019446a81430a7a0e0a01ac1cf023a0de400c800d0006002c35587310e7200d417b82f9060217942ad80e9076d117609786ac88730b543a3414389ca050a0ddc4e503750ae627282b8882f139452c43fd89ca11721f4c4e514d109162728244873b13941ce408b990e022a1eac9ff01150eb6639808a8753139457b437f89fa022a1bec56f01150db62ab808a862f15dc04543158ae6022a182c4e50a190bee27a808a85ab13e4045425789ca15e20f3c4f70115054627284a8828b133404540ef89ca0df2041c4fb0115019603280ef079a0f5400680030016054436f80190d560a8c26284bd0e7e122c08e815f028a1cd407783d107aa003421680b3020e020c06e844b164105460f3807b075a019407783cd07aa0034020829d010612f40a28735008a054448c84a4828b03bc1e683d1008a00fc1d2406581de0f341e88045007e01941d2873480cb0c14006800300161bf407783d107aa2ce439f82d50e9e019412b855503ce1c843a783090e8e047406e844d00aa096442886590cc21c94476864502890196006800300161b7c17d826100aa019212bc753060a03bc1ea83d116721cfc12b8309823a13e40458b7b0a0a1c7216ac0ef060a03c428485450e3a0b5427d874a860b1c5414f871d001a000c00586fd01de0f341e883d50a4600fc59c842d184a032c39a86b90e4a0a7436f82b70e9e0fc413085ff15fa075217dc00d0006002c00c80b10d55095e2d0874683cf0a6c38e40ef81de1c740068003001601f614d80758dbe0064355829f0162020a032c44b023a037400c800d0006002c355807d00f601d42ff83f102f603f403286430c820bdc17c86330d9e27bc2d981e681df1c9412b800d0006002c07786df00321aac17ac5a705b3120c2e042578b461d4a10fc9b915e9073e006800300160064355811d0b4e16cc3a9881f05f226e410f40ef85ea055439a80ef0a061d1a077c1550e6a073c2e582b7075e0eb403e807b00ea011402084d509fa24642bc80ef070a0b642f44155823a0114020815509f2022c5bd89190e7d0546392811d05461cfc5bd874b09f205420e7c2b70e9e0ebc1d6807d008a010c001800b09a6073c3a584f709fa13e42cd8747053a095c5b587d284af0474006874b053a020c3ab807d00f601d4001800b0dfa129c2f982570e7e2b244f783d90b421d4a17ac29d0e29073e3ab811d03ba2874371891500fa01ec03a8c0713de0f640e742d5870e047413f8045001a020c0028b7b0e7d0ade2808154854701140208b5e841b11cc1064257808a010c02089ce825704ac15941e580aa07c20a2c11d0e621ce402a84f2823b047414a8728823b0034001800b0dbe00640e7800d0006002c35586df028a0a8c394872518e20a6414b811d0dfa07940a8420d89060e0a0f2c00d01061c742d385010a061d3c39a826105522bec616411d801a000c00586ab0b4e235408e85a50e8e13e4627853d02860e0a08ec47b12960c2408e85390705073e3a985a30e490706022804112310516394807d00f601d4021800d0006010400589ef04de319c3ab8293062e006436f40a78ef21efc44f8c29102d022e0458843053a029a08bc5b30bca179c0a289eb056a0acc13b8116828b003c13a8117056d047623781cf09320ea2045c7f917ae022c453847b014e) (ReplayFast.packedGroup 6 0x1ad2165c0790c1d0a1e03c893e84470c3c56e4171980e0a1c50d8762805b23842d585a90b2a0dbc165802d090605c2016c5a90b560dbc01688e10022004c00c86df044628d2016c5ab0b52165c0168009090610aa068c11f01a10b2e271854f0022004c00480190dbe088c52e42458cbe09f2111c2cb070e16a42d5836f11c2140428282d50816088c12287bf14ee2f142418b390f6d0b2e47085ad0a02023c282850305aa102c43b87b10be62b0c14a8808848b102c2d6808f0b5216ac1b788e10b2a135402a840905960f8c59c824500860bb45e28c650b910b2e226805505962ccc1b48643035a06d431984e30fba148c417440b831e05c2204c5ad011e16a42d5836f0b2a15444d184e307c6063c0d682cb089a0da2203c259036a197c02242238b520a7411181708807116c39b424f8ac6093c2c3440188a6116c21243f3878202741dd43ed864a2afa1f0c91d18710f7e395842707b6063a03cc0790fdd06ce0c785c4833b06cc0ce4051889a01421eec4ab08190f6e25584a6870b12ac1c24059898601621e0c4bf00b10eee25e8058876f131402c4191832201620cac19500b1060e0c18058830b061402c43b5892e01621cac47100b10e4623780588707100c02c4375881201621b8c4bb00b10d7e24e805886bb127c02c433989320162192c49b00b10b26200805884df11e402c426988fe0162132c47d00b1062e0c58058831b063402c422d890201620c7c47b00b1050e0c7805880f301e416a82c880f3168c4488079067203bc43581430eda1134225805910fa10446258921112a2d0c00c82951071050e1168891053a20e400c8142845b0ce443580ef00f20f841ee8059088e21f414c841108820a7c40580d30f6607742788aed050d01e6448822d00f20164137889511c20c94134887d067203bc132858d09421044220829d052a2d0c005800508520d660578c7c84d309a443583398a060b22134c07900b209a43b6829d04cb20e42ff8264864b22543d9829f0eda02c414d883884df2244116807900b217cc132c265111909a61ef83dd07b601541ca42658b4a1404442407987be0f8423d8079003220e428e82951046202c18785db0e1e24544c9826880f30f7c1ee889500f203bc56c887d12e60992116c891045a01641378143912a050c164c5a51109050e23d850118a203b40a1843284df11ec1ef80191072147414a882310162cdc0ee826985361eca116c22d04d21b2a116c22d112109a647a8264845b2a0c2d28885045a1e440ba816f10720a743b6422d87be0f6c257846309560f841ee8269045a102c4a5888d0a462bfa134c17112ad09961ee83e109d1022e2a0808a845b08b400c839100b21df4132887b0b4a22d4134826f13b90ae60da892684df113400c817b11c209bc3d08501117e098c3f085510b82118c1668261056f14143e14263817605ec00c85ff185e21fc34a87c304c6190414b8113103509be4708bc3090e1f8458085c1117e148c2ff844484d30afc168883b124a1e82132c0190a0626fa116cc15042f006c61841ed819e165c5c2848506e210aa007c00f000e034209bc44b169d024e134826500bd01960498065026d06fe1378329057105ce103853f045901665c780590fe905660f480b0829b0bac2a58a4108da170a08bc2e9120d04260758159029a0d4a076c53d1295017612c83c880b322ac02c8019107e042455b80ed0fae330c14e877305361ee42818871022e16ac62c854f17961e5c02e82d4822f01540da89570a861e5c45480bb04b2299c02240ed85d60fcc46689a30b8a1bf42aa80ec82130c944388019107e16a40ec87d712ae1e5c16d829d0ee602ec02e829b0f72015408482d5114904260df827d0cea185c4ef8259010622a202ec019017620fc14d87b9036a011402a86750c2e07c45b64059915622b447080590ee60424047805d14421e5c05d82cb064a21c40b9883f0162295408b81e900aa16942f185e7114a0bdc2808551183e252c1a08ab70d2a0c5432080ef01fe16340f6417385d6076455b8ad0822f07a42458a210f2e02ec52a85a5114a14042a88c1f12962adc16a887100aa03bc4d98811012221c444c83ed01fe293c10b4091882224641468c6a80bb22b445580590212023c3b987d7022e20fc04882b709160c940da825505921d04429888110e21694452850118a222a451e81730cb2196c3cb81d10cce2344243827d129602cc05e80b70a4614f418d821b186a316444c83ed03f207ec0fe844f086a235c02e8aa8856f22b445580590ee623842f185e704920adc05d8797090e252c2d288a50a02105c16a42b79156238445685e705ee178c12487d700b21dcc084808f022e20fc04881b504aa0b243a08881157609f433a86730c2e19a434a834102ee29540b284871296148c61a81f90c261c44300857d147a105c1bf8870822f330c3b98a2f0f2e02ec28088a905361ee428181b504b2011432f8870821322b410182b702120c741718116821322b415b87d704061e5c02c8773107e04240b98090856f0b9c3818ad10a822ada0b9c0bb036a011433a861711920c944384109915a01643b980b104061e5c05d88e111520f0415b85010fae21c44528255008a015433a861713bd0166456829d053e0a6441f87b9102204243eb8059036a05cc17b8c7f0ab6169445282d503ba))) (q (ReplayFast.packedGroup 6 0x2661d183a1012a0e742008919146a0e14037c483076d011e3f683550fce00643ff850b0f4a141c3fd88350fc60ea43fe88e10a061fdc04c87e513660be40ff804703d62b6c34088ed035a06dc1bb86310d2200a4465855b18fe178c46c815d00be08f412081cd152e170c4a58229057e0bbc0378343074a17fc1b841cd8672114c2ff8ad1057e0d0a04cc7ed06aa1f9c00c87ff0a0e1fec1d487fd0a061fdc28582a111c21f8c3d281dd106a10ac1fd855b07c6232c2ff86e301320ce433181a5005233043818c0d03990fee63f85e305ee2b7c0148cc10e0613fc606854107f510ae291852f08171c0c01443a98fda16841d443fb88a628d204cc0990bcd0f8e36d88ca86ab1fb428387ed06aa0ea628187f686ab0a6c3d287fb158e0a543f181dd0b421ff41aa87ff11c20ea4014842b03490ea617581d9181a17141d48a3486ab07744bf86e3122a198c66c81a5011e00a466085ad0a3a07646058bce84c70bac0144043908222cc021879884730d541318366846b182c07082ca8463123c2e94217847208d20c1c56d04622afa088c41918d503560c18110806b035401a8487042e0bb44ab80a90b2e16a42d5806711cd035601a87e7090e0bb428e829b052a1b1c49280a901c61f943d287e30fda1fec06a837e864716a42af4035806a0bb40d3c2170fcd00d61c38323006a069c1f18ad487f3218451e403586460e1c01a81a7890e02a42e481a712ad00d61918487015200d41f1c48712ae165c2e485a90b56234c0094035818e033c01a43238fce30c424380a88607178c2f2832307090a16137842482af117c0ab83848133026403e41c186060a120b1c163019207021a4c4cb04ea167a157c911087d08c62f2815d0709038e0d985c90b2e16a447b8424815300b42e240298f8a02a401440cd88220a5463640a98f8a02a415787d081531f1406680a90f960f8c3d1801911c21f841a480e30fba14041fd40e3889a01540bd8a9305521bdc37788e3167a0c82054c7c501520fea06ac5f3158502a614d87c5052a0fe43c087a30f8e033405d83490f9a1c7c28182d50a021f440ee87dd00aa1134599867b0c7a190c06c80d511da185c4c981f10152233c11880e287f300b417685c30b8a11dc222434987f21f7c20583490fb1111629e89f0869300b40fc854f069110562ff81d4819b03343ee85010fb2102e2d287c486c711cc2d584130f6903363ae82990f8e0a7c3d183f90fbe0a743e58a93003223843e280cd07f617fc00c87e118a20b5428187d107e20d244a58463090e1e040ba81d516261a641b18bf2869314f426e8a29020b11cc4c240cd831e0d240fc83fb019a137426f81050d390fa60c787b487c700640ac87e0877b0fa42cf437586f2158448185da86cb153c29e801085cb114c1c241918822113a0c2c191030a017a170c415023909b6170894a82e7084c178414f8bc6179c042807d0492053a04cc19106ea016201fc375076d00ce172837300d200cc11781730012154c01f89b7133a026413640c38b660b940618af900fa0cac196818713f5031621480c507790d260c788fa81c7194416540c1918223840c7838709aa030407185910b810b0e226805504c20fc437b86ef0dea238c30d86630d121b4c584834b02a603f40de89d3096e03dc55e81230862028a071c8c1070e1354470818f018217043da83cd0822103c03b834907e503060c787b5076e0eec20984110b79028e05180e30c7618e406041fb909223840ec8c610b8902a602780a88043008c010827c83f3063c2e041698b6211540b4418d8ada2afc1ae84448223063402f407184d21702024c1b70586096c29785ff02f630b403886910d261a5c1c6804f00921a1c33386d90c6608641e384d70f9e07ec0fe81f90c060d942ad869f18fe102c1f182f702220a9a211c10d021e108a22cc33106ba179a163c2c705f226e415d444f864a10f2020c1750081111603a8592887328241ee442b964e196208cc3250bcd01962db811900c90da60da825906d1101e05d840686d328f451889d284c71a841b442458a82274209bc5ff13e502b600d8137048a148c05680f1005a098c0ac894b0b860a842318487031e0afc46e817b0bfe30b42f3869906c7122c36984b484c7148c00c87e1059e00640168262848b148c00c802d0afe09143f082cf04c71704243818f04c61e82122c0ad003202c44a58503048a121c0c781b507e20d8a15bc1db091904de00d813700320adc0568019048a10ac1f5802d0a0621ec1f8818f077617042a7853d09ba100410e442b8a0606d41f581a902f617fc1f8887f166a1e3c0598cc4835331440d4424587d61f842818c510fa20fc40d4c18f01da0eec19c8432826f006c05680f1005a10ac0f482a1048a10e437b86ef11c619e43448c510a0603bc22287d100aa04dc3ea858d12321284048828d0351111616781b5185a09f40c780b312d910e612280ad005a16142c4855b0bfe178c4f38339005a31440c780ed0351091621580ad00321f8416781b508721bdc2c485ff0a06063c4b6887b0166091221cc0190cc628f4273442b80320ade05882b6815b0064130825b01621f8203cc07901590cee03c833a884701e446b433580f20cd2210c0790a55105e03c8aa886f701e41bd440d80f2189a205c0790c09102603c86ba87c701e4312436980f2) (q (ReplayFast.packedGroup 6 0xc7c2f180f105361e9404382fb062a05a451a408b803a1fcc1928003070e008c2cb85af0b62113c51a80ef05f617a403d834f0706016200ec00300460a543f1829b0f4a2dec16a8b9f0046000c14a87e305361e945bd82d50fee015406e844b085e0e1c02b87fb0ffa00742d38363145e0c0c3c1831502de28d407e8c0d0c7a0d340e88a6b0bcd01e62d38b8c8047000c1c380570fce056441a87a501e21fec150827f00f20b54077802303221fcc04585970b5e16c451a836f0509022e3fd827f00460214051809901161ff204cca5d03f1022e22580550fd21c8c2fd801f02be05b43c1826507820edc24583eb0acd007e1bc844b00aa02644da834b0d2a190432e868901fe06645a7801f07ea022a051c2bf036606fc540402380aa11341f8817b0bfe042415486f70dde1bd4471861b0cc61a2436983211612054c07b80fd11922d3c1cb81230046028a084c5970b66169c2d785b115020dbc5a882cc80f3000c3f3815900ae1fdc08480790b4e2832084c05700061fdc3fd80db973e007202bc501173a140401f80570ebd026658d80fc8117035c30580db0596094419d4087852a1f8c00183870ebe03bc5bd87f3089e0c942cb84190bce110c1a68108810b0ce41c883f3010a179a02bc7fd0b4e021c26a80570a0e07e41b185391961015e02b8002810f14043fb405781e21ff42d3838709aa020c077808b010e120c02b408b870e0d8a043ca350ada060c2f28bb304bd01e63d2817b0ff620d42ff82c30551007626a87fd070e15f400e87e700321ffc470803f0ebe05643d28363031e0fa40fc82a108220c143f983810896016c51a894d079a155421683b7005202cc0af81b7134d016e1ea828f0759007619b84d50ffa00fc14a875f0fc6063c28e87e500b60074037c29b0f49016e0c782eb1346155454c81b2803b01540c784d50afa1fa43918029006a038c2978259036e1e0c15f88510cb2196c476819d0cce1b644cd83c700b6086410d84d703fa00741b08423050e10b403c80b30c510186125825906a60b7c014403f853200fc0308047171a1ffc63f858b0ada021c4a54061808e000c3fd803f0fc603c41c3829d149a1f9c1828835171a1ffc1ea80f1149a1e9414e87e7000631fc470855b062e179c0308b1f0dee238c037808788ae120c51a406f8bfe2b4408182bf05f20d2c047817512c21e0a030c18506ba0ce402f8a35070601ba01fc7e301e21fdc001838705ee2e7c3fe80470ffe238414e8a4d0fce1e9401f87fb060a20d40308213010e063c4a58ad101162364178818b05fe0eda045c7fb0fee084c17b832b00fa06141f983b7064a0e0c1c08559075a074c5fa81a4810f084c2ff8103071a0d0c24383b280c31fec3f382f700060e1c014806107e2040c23180870132023c606808b06c628d2081c5ff12962b4429182bf067e04da043c029010e0fc42ff84630132170c2918541026e28d437b847711c60b141a140998bfe0afc66f83430f061a640ba86d3096a2ca41f240878aaa0bd2030c02900060e1c03088d9010e026413482828133103c51a8339072a0eea043c541062a0db42f1824106ba0cca030c0291982022c60685c5072a28d2024c8ed0d221a0431985ff026e23fc1a1403f81e229343d2829d0fce0bdc3f18003070e020c02481b7005228ec538854b057e337c3f288d912961e0c0ff803f0d0223b40ba86310d220d04465824b0ab610e42c9404980060bdc14e87e701e229343d28083162a1fcc1c380ef009207c44c78255005228ec538854b19be1f944a5878303fe118c01f8adb0d0605d41c583890da62d2c2584049870e03bc32c88ed15d20a22023c019053a1f9a01fc03f0b1e0b241b885e3157e16c451a403f807e011c1ae84530bc201d45048a34808f0e1c07782f700b2040c2218b150fe500fe29d818c804b01d411540038fda0dfc3f68503171a0d543f38019008e0a643af87ed0ffe142c3d285070ff620d43f4872311c2000c28780250bc6179c2ad851b0a2a0bdc14580851632170c4a581f9010e104415f84630bfe05ec19087f307ca1a4422483ef11ea13ac15b8310804b000c28783550fce006402382990ebe1fb428187f70ffe142c3d285070ff61fa4391848b004a0bdc145832f010a0ca41988291010e1f94030894b15a2150401488dd0092035401f406189160d543f3801911c21fb43ff850b0a0e20d43fd87a50fd21c8c231818f090e17fc0bd82e500921e0c16283430822110434986950d32167c1cd864d0cba1b4c56b81bd096a02cc1f781270252043c03086230811009600183550fce0064470804705321d7c3f685030fee1ffc28587a50a0e1fec41a87e90e4631fc2ad85150b86252c0fc82bf08c6121c2ff817b06421e0c34886930d2a1a5c34c88f50c9a197431986d3037a160c3e78587096614b421583f708921f943f98411032e0a342208377073613b421481d701661882001c3550fce0064470804705321fb43ff85070a16026412b807f048e09242f3815d000628d4241894b167210b41e68385184a00941db415d88b6114c25084010e5600bc0e78a57052502661aa87e70032238402382990ebe1fb428187f70ffe141c3fd850b0f4a1fa43918c7f177e279c2f1808506620a443f2809902ba28d419c845312021cac0248ad102a2337c007415d929a120c1ff8b391849) (ReplayFast.packedGroup 6 0x34379420391422dec43c41c9848208f4081410f8b520722036c0dd128d0196032806c8053043c01440c5818a00a2012c0250051038e10980e28403084c1934035842600d2056c213015907ee0fd802883fb091401440c3818600a20f9c495005107c6647802880db01b40144033806600a20ecca710051073613880288127024c014414d829a00a20e5ca11005107260ec8028827b04f401441c5842200a209cc1390051070e2898028837f332c01441bd8ad200a20bec17d005104b60968028836f24ec0144027804e00a20d4ca41005101d603a8028834b268c014419f840e00a20cec2050051065e2a08028832b14fc014418d84261562034c0690051062e177802882f308a4014416d8aa600a20b4c5550051059e10981ca82bb14ec01441598a9a00a20a4c54b005104fe2a8802882530b9c0144127838a00a2091c1c90051013e0278aa4816b23d4119824d03b6085c11d40a5821a02d405286c5086d044602c83c10796103a087c02d19250426100802881f3052407c4103844e00a2046c3f70b0e023425a40c58206138c64781c305c20312081c53f0aa62a7a07ec41112322f8c07740db8ebe036c07e40fb87e209842ff817503aa1a5c34c86330da62c7c09b855b0a46178c2e080f78916278a06dc0db052a1d943af80190efa2ea407b82bf058206fc04740f78cae0a543b2801911c21df43af8779052e1d6c13080d90bfe0e1c1f880ef01ee31fc2ad8b1f0dee238c33c84050eb230ac0148cb50166121c597831b177103de06c82950eca0064470877d052e1d6c13085ff05ee0cc4148834302061a5c3198b250ab6178c48c82e481b303643b2801911c21df40c781f91752314407684dd020a323206cc0f7175202a419180d881ef0bac014875f052a0b8c3b1876101ee1de41a6829b0eb603ec07ec2d5174d03ee0ee85a500ba1dd432c802d11da23d466c819f0ef903de07b877d00321d940c7875f01f60d441db85a505921dd4512854281f7063c2e48549144a171207bc18f0b4e252c2a485390b16323419c85e281b30e5406c40db8a022ea206cc269191902fe53f8028814722cc28287c0814322fc00c8450813322d400c88408117044c05d863e80f31694001406f8b46000a028c44d02f60142030c0b10eb5014613082cc8083063c59c83250b1a0e641dd40238b6601f42f5400380461fec041800300461fec0208061003a1ffc1c380190fce01443f9829504bd0146020800300461fec00e87ff00321f9c3af85090f4a2dec0284061827e008e03082d50006008c03740618046000c030806f81b61fda030c0410ebe000c1c380ef003a1ffc00c87e700460a543f185050f4a2dec0ee87f30b1a0334208891909160d7c1da800b16860dbc05783df02161ff43f285ed166d011e1878cd9120a176a020c01d008e1ffa011c01d0ffe00643f38023003a1ffc00c87e70082014614a87e2808301043f9801d0ffe17cc06e8ac900de023a020c01d0ffe018402087e5082210bc001844d0be600643f3829505361f8c3d28055158601e41e9831300a2059c352830680c3104400e87ff000611342f983f1070e00643f387e90e46034c21f891909160ddc077829505360b543f187a50fee036402a89d310421a94344816f02f20f4c3678783011e12e410184210ff9010600e87ff0006113400c87e7052a0a6c3f187a500aa01e407e80fb02be05bc059878312ca1ff403086a511da01045ce407981e20e1c31e8643041e18b416a89d306ee0012037c01d0ffe000c22683870fe6028424882d50fee2944001801d0ffe00643f3829b0f4a015422680fd02de1e0c1018a0c80c300743ff800300321f9c03089d300dd018600e87ff00321f9c1bb806f003a1ffc00183f1089a03c413f838700aa0e5c1b0805701420b545ce4057882231b2020c01d0ffe00643f382d50a020a240ee87fb05ee083c030803f8cb207ca00ec01d0ebe010416a803e808300743af800300f21f9c02b87fb053e0a643d288350fc60774020808b0ffa17ec163808f0b66026424583250fe60de458286590d221bac0f980a3071e161c26c855b0052179417b807d05760afc05f878304ca1be2051c37903ba2c5417b85e50ab6027e13584f08133179c2f18bf30492156c0c2805907d6161c51386ea8117010400e875f007e015c00183870b4e31440c781a90132103c19c83f2808300743af803f05321f8c02b80790fce0a7c41a87a500060e1c07787fb0bfe028c2d3808b088e1fcc4b3809f0f0601043f2408b803a1d7c00180a30b4e00fc14f87a505321f8c0ee807900ae1f9c41a838701de1fec04588ed160a07fc1bc808f013e1fca045c5a70dd6022c619813681471ff403c87e7003a1d7c02b87fb070e03bc14c829f007e1f8c3d2883509aa0b1c0ee808f0b66027c3f9844706f22c1432c86a50dd6022c5468b1d026e11a423285270471027e07284110d620d2436a408b87e217fc36586eb095e2ca458f4079803a008e14e875e803b03c40118003070e00743f9807900f5021e20c8111015e110203dc29502d2104448c800b000a03340578c6b06dd01e6001802300f60a6c3d280570ff600743f9838701de0b5417d8079089a0ddc4e986890d9e0e1c1f885e3091610ec5c68a2f0f6a1e0c231830c80f7008c00e87f3064a022c2f3807b032a016404f83f30796)))) (q (q (ReplayFast.packedGroup 6 0x7fa015c1dd036a01740f58659003f0bdc47a8a1918fd00760018073000a0a743c480190f42169c0fc801d000a0a743c480190f42169c2df801f0672179c2f183c10492061200fc01d0006007c3c9854f197d007e2df8005053a1e2400c87a1000603b465f401d800a0a743c480190f42169c0d94005800a007414a80030056007c15f82dd06ae06ca00fc005003e085c3cc401f8eb2007414a8789000a00ac00183c30efe001c3ce878b0e2e135428182d50f1e03bc0c887951966008400f85fb0f3e169c0fc80ad027d008613080550072112c0bb816505961a8401088c9033206e43288417016e1d52010c65b0cc2234431a8b4f07260efc0108366807306840ed8a070dc5007e1e1877f000e1e74130878b0e2e007a015c7590f12000c13f80790f3200ac28183c30efe001c3ce83210d2a1a2432e864102f617fc130878b0f1e0154226808102a626544ed8199009602dc0a38431007100ae00182bf05ba0eac1ab81b6803b0d1416a8005003a00141e182a10b4a1e64281878f07861dfc3ac838707fa03bc03d400587861dfc3d080190f120a540158043040e03bc002806d0f0a0f0c3bf80070f3a104402b8b43084e023c0c78ac30bda1e7a036c3c30efe001c3ce802b0f4200643c482950f0a17cc56187870086081c07780578822015c2c6891900162d0c21382f308a60d62021c0030b4a140c3cc402b80060b5465f4007812e01bc0018007023e0cdc280857d0b4a010a003c501068a141c0158295013e000c04180070ec220242d18075103206a40878c04800f00ac14a80e7013e000c041800700f21dd445a889b10e602ec2d1844900aa01d403680c11165039e283825e813f140404f40c183b2023a04fc29b1845020e28080970106053460d40978006001c2be84510032133a041c0070afa140404b808308a2026400c80c10a0e21ea041c5070006140447380e7052a1404015808304be203a041c0f301ce020c2848501000627dc04f802b000e07740f2865911da03fc60488a302e204060c7851c81ff03bc14a802b000903ce28485011845039e284850100062e4404185010006239c2178003052a00ac2d281e281cb01bc070c2030f81036606c8baa813f00ac06c8bb480eb06d40b782db068d00ae280802a80c303840e0402b853a001c03c8098800f0184283857d0426114414c8501010600740778217044e204c439802b011e07fc02c889b01e6001c50540598d0218c466b400780c20a64015821311b2085c283808301de0074280805908220404072858d094603cc5d885e10bbe017c1d78007047a0f7413c83bd0b2500ae0308083042e089c28082991026077400e850710e603bc02c857d042611442d9809f13261a0430b80ff065a046444d8411020203cc6638bb1085200ac073807502ba067c0bc41198d0218c41bc8135165213c207fc0610106085c11385010532204c00e809f1326141c43980ef00b2084c50585e701e6122c09a889a813f01840418217044e140414c881303ba0074283887301de01642be821308a20bdc5f98a0b0bca122c2ad80f31136111c1bc809e81e71044080835b063610a41e78c8881d3077c0eb87a681cf09541e4406180c21404610801c80c31404283836300c203fc2a4801080c3018404785a700b215b40c18bbf05ad018607480610a0e020c07785010b4e104422083630f6a0a3414880e70906282c10f406181d20a5c2be821308a2036c030801d0a02141c02c820f01fe239c226857d042611440a482550106140428388e7036a01540fa86630b4a226c1bc85a701e60bdc10885e681ff172c5ea82f5002103ce0a488e70b4a015444d837901e503a6283857d0426114428082d7003a020c07480b1174d03a62d281e310e50166283857d0426114400e822b03d20164150808301de03a417b8329011e140410b877510e6064402a889b06f2112c07980ff1841035613280d5076d03fe2d3814903f103ce16081b504aa07d432c865b0cba07444688695196a0d04079843681d303bc074844f0b2e0462074c01d01d2085c50580590bca179c2b8848b06720044164805904560074280877510e6226c02a844b04de0de419e83b70c36057c06a80ff01761e6202cc01d0b4a0164505850102b217942f385710672061464482c904de0eda0acc01d01d314042d38c2080b308cc0418501053208ac00e81590b5e16c42ef85dd0b4a32241648059077603a450441598456007410982990a02020c11982f701de09140ac85a507da0902122c2f706b609120acc501003a056416485a51911056611980830a020a64115801d0afa084c228805902be061407482490656164c04788db0b4a0564499881280b30bdc02c8325048b1694120c89b162a204a119c50111ce0072115c57d04261144058801d04661694115423b820e0eda119c5090eb508ae14f85010f7508a606c877a844f140428487ba8437168c43c4213842600720f1c89b03c61dd2109c5a50a02084a10bc5a50039084e14d87bb042e0a745cf88b306fa0a5410988130eea2dec16b889a842f085c10cc29b0f75085e14e831f102609fc3ba82d71136020c5bd82138a0e21ca107c3b9041d0846245833c841f16bc0c1420583ba2da2009c2a30f7d00460098010833b13440ce852080230044004820484072064101877a840f1e3c1fe8758840b) (q (ReplayFast.packedGroup 6 0x2842cf88a108b21074225837900be0e4c1f98acd0d49003600388bd10c61d4400c8035016200240328463001a140c43c805104ca10a4002841101760084450400d80ca008c20f8463000e22f400c8035016207a40788009066e0144132826f0722001400782a1155a101c26480c118d609cc0064065884a10b40598b391142001c45e88630ea20084011c50310f1008626a8019006a02c4004844b00460b541bc80208047104c2cd8019006a02c407880090412269c0118c4480630ce401a402781e2169c000402382da06540084001800200645ea8023003200d405881e90002009c2d28019006a0cdc54385ff0049009e09f8023003200d405881e9000211cc20983b900120cdc2d28099150e062c002890d0d2a19040128b3310e60dfc3958105005e003c15086ad039e0544201841a804b02141504023800211cc2e0813f174d0006000801102d20b62000c027004a00140048337032e023c00c803503f205d400085ff0b82008c05881e9000e01940188877068e06b41eb82d5063225f426480c118d6073c053406583d2008c150806500630e1c2d2803080cb07a443b834707ae0b540778090800300140cb8019006a07e40008065174d01a622389aa80cb001c3bc85050a061d6c07d876a8003001c0cb81f90b4a000403284630b81000600c80350162065c287800904f62a3c0d881b90d221a5434b868711ea190431982a5054e2ccc0fb810d00620db411b80690002108c1f7825280d3212c281885680cb006401a80b102ea002417b82fd07aa179c2f2848b0ab601a401880650642112448f4069966611340d74065803200d405880090062098419088670d221a5c34c88f50c661b4c046837a806322c42818876804f04a40138011032e102a013c48303e5009601281cc8013002405c4025837a01b2004c009004a0b4400282d305820b3c15f819b0b86065c0b4801108ee2b42004c02505820b3c15f808f0b5a00240cb85c2801302e416782c105a20014012808f01860024096802702fe04bc08e8b18804f009415f8ad0804b0b4400282cf066e215409682d3057e031c03286fb00d207b401383e7033e009403f8077022a25d4159813300fa3342012c2d3066e0b3c168800510aa04b406382bf00ca1bec01383e7033e01a4049822f004a00cc5f84027859e0b44002833710aa04b416982bf018e019437d8069027a04ec04f8095013a026c018812d018e019437d81ed00d208bc0cf82b1055a2ab407a802700e500c61688005059e0cdc42a812d05a60afc06380650df604f404f809b00d200c4081409f825a031c03286fb00d204ec09e814b00be2c0c04f4033824600ca018c2d305a20014167833710aa04b406382bf00ca00c4216406584ee0192063c0cf018e1bea07ac1c50396049205ac3011099013e0e880b517d607d402781d701ea182c21a8493059503ce192803481cf02ec022409995a20262064c4130722109a060c19503e102fe23b800480d707e42a7853d00d502b61da82af08c1012e05980bb00960c6a050c32f0235018e1c883390b62018a035c18f0865018e1e083f3029d008e0038778801309dc13a80090b3a006e0aa80cb0851002600480030b3a1ac461040098036008c064859905d2058c03580090b86281403e82ab00c5024e04981270205008e0568187030203242ce8599004602840608117090e1ccc3b480b9017e0632060c59902fa06f400440bf8b320892050c023031202b434589608047006c0c380ad04ce01f405f80a10486008c229886d001102fe60d80c90e6502e600c8034815b099c0c380ad006a01f408d40ad8b96006a050c1310255027e0848807085a0ad401881c880cb070c032401b8036000a04bc879178a228200dc06f0b4a0a7400d408183ba0c2402e401b806a0064423801b01310126170820c808706d41f88463090e00140e3817500721a4434a8699136a02e4476865d0da6017425a80f9066900d604080350ffe168c46085a5116a00b400388bf0092010c2e08487000a140c43d82d50a0a1f0c0da840703ba09643be81ef137a19742ff869503a9010e3ff85a31182169402188b48107137408240818ffe168c46085a5116a00b40fc80438a9e14f426e8105043900d63ff85a31182169445a802d027e07e43ff85a31182010c1318849009204a441982f90b4a22d403d8005006a001c45f85ff02ea27843ff85a5116a012428287c303ba0b5201ac7ff0b4a22d42d188c1057e00d403d81fb05a20012039c0cf027101b60cb8010806b0b3c16d80350009015e0038012809301243e182971035012e13280048093206c0258057066e001c05089690bfe230402489c48097206c3ff804b000a01b40398081138622d44ee87ff0efa0cdc24380970166020c43f40978ffe0b3c19b84ad10f6015415c808382f60122040c9c50ffe00144ee807b831600b424380be80e70a6440d406d80961ffc00289dd10920bb4492404b903627640258057852a2122025c7ff118226fc00388bf0ffe0cdc02481d50d2a190402582990ef9012e3ff80bb0c8e139a024c02d000e22fc3ff81f905320b5409f80ad0ef9010e3ff89dd138a00b42e2832318c100e60ba887e803b050c002c003197e001414e878900321e8415e85a7003a001c3ce83c30efe098400182990f0a140c16a878f005606fc04782f90092) (ReplayFast.packedGroup 6 0x8fc01982f910550026009884100321fdc0068775000a0a7c4fb87bb0532204c0158007116217fc12d88e10012215c34a86970cba18cc1d3837f10e6010c53c813680670064470803e8057004c4208005000e22c43fb800d0eea0a7c14c87bb13ee204c00c800711c2063c0fc8035031a145401982f703d60dfc01581d317ea017201ac3d1079a08ec2164005800a004c420801911c21fdc0068775000e22c402c81750bfe0a6414f88130f76105413086910d2e1a6447686330da6010441581ff06fe21cc1f88137164a148c2ad85c101ee00d2020c0131082006447081290816302c02040598fee004c420800d0eea0064470818f03f2065c0b48c89019200c408383c0800b001400988410032238402c4041832e017a009c29b002500ee01180328027018400987bb00c6001c01d8201053a1dd4291804100ca00f2020c7bb000e22c412c87f70eea27dc03280410b8a165c47085a90be6019c02d4065800e22c43fb80e700ea19d4439861700ca0dfa009c01300c30a5440940138f76018c00388b104b20a743ba87f713ee00ec0c780130a3a00f42dd882b080e21cc1bf822300c1018e131806280cb077402e4037804600da031c03b021e05a402fcb0b191100ee14e877507b220ac01d85a90b8600f40878007116207e402f887306fe0a5440980610be62b0c28587ba80c30a54409837f000e22c43fb850b069a1eec019855b0101017e3fb800711620184087403b8fee017c644803b090617242e082630b2e001c14e806711621dd44398061880e086202fc5ab16e5016e43983f107f1004e003818f002501662e185c51816065c05f8c88807f010401f85c4807700f401d85c880ab069c60b405183a2037424884490869013e02085c4807311040ad803880570514015803503ce03cc1c0404b81e610f2002c18b0009012611680048083121c002403f85d2001201ec2ed000900ee24480048073172c1ed40358bc600d201bc5e7006900ce2f2803480570c5401a4027894200d2011c31d006900862d78034803716cc01a40138152038a008c0d70149003e15180a68003003c14f85030056004400280210002004c00d85a310321f0420a86910822081416a401b8b46004c008800502ea008400084d5001221e445087c1088e098420a82cd11c6119c01382d48023003c14c8011001e00340448035000e0cdc065829f0046030c096803305c2006a011c5a3006e003c06582d5053e008400088190f8206d41d381dd10ba196406988f501fa13bc4508379004500de010800f053e000434086170b4620643e081b5074e0b52015c299001d0046047800f000200442d182991031009e1bc8261088e0fc435786e30dee2d3c1d8820b026e01341e282388023004417c80210002001c00985fd00122e2434888ed03fe0b52010c001003f001c6134013800e004c0008c26802700440068089006a140c00782d501de0a6400082610026168c4318879103207740c888a106f22c1432c80ab074e13bc371891510ba007c06f8650803f02d403082ca802700f401b803b160a00fa008c00109aa168c051400f800200345d54001801a022401a85a7000e0024628800f002201ec09f8001037e00142e08bd50a060a6416a808f02ea118c46d80ef09920304009801f05f207740ff89e10d0217fc3188877018a016444f808702aa28640ce401f8b4e205c07d8808802705d414f8299000e004c3d3801f0bfe0f82008c00d011200840068089006a004462880ed086500460068089006a003c0038011002617fc12d8463090e00140ba84050d321b4c013801f05a9009e282875a803f001c00985ff0a060a7c3d880ef07e201a425a8b4b0f6d00460068089006a003c00384d5001206d412a802700220a6416a802b04da205c24381dd000a07bc0ba8659003e23ca015c00d011200d400882d50532140c013800f18a2169c2dc802b1012294c07d861101d900460138255001a022401a800f18a2001c00487790ece036c28180110bfe1d843b5804301d9009e00680890043020c5ea400f8b4e07e4041806a801b0cdc0788019006a02c40f4800d0b4e00e40fc802118a214f400780108043014419b800d0072001c00c80350b4e07e40138201016207a40b385230366063c12a81b501e20a842d280210cea185c33481ef119230d40e9887303ee01040d5804902e62ebc633404998860122010c33701e2006401a80b103d200e400682a1000e169c0fc80270402063c65a80e70166012c002842d129a00440508021073e035201cc03900b6014201cc05b02f6006401a800d004e02c402a8b770d2a19743488255036a00244b880b7017a02cc01c84871192258418d808f0b4a1d1442b887311360dfc224804e80b7003400c80350072121c058802704aa06d4004817b00aa25c405980f112963144076801109ba1afa02ac00d0072121c00c80350bfe252c02a80831539015601c800d090e006401a894b0bfe006401a800d004e0154003820080ab04840064039803200d4058800d004e001405d803900ea17fc012850300a3001c3a14025800e21da010c3050702016a006c5a30019003e2d88024801b308400388bd003200d405881e900120cdc006836106d621e402a800f00aa0c8422683f11459003e1b5887906e60d8401a80f105aa018c15084db01de0dbc0e781910b5e))) (q (ReplayFast.packedGroup 5 0x21ba009c00500160a6c00180370f621edc3d38013053a1d6a009c16f017601b2002c29d0009002e02d829b006e002c0248013053a0a54072401380b6002c00e8015000e00dc077829d01e6012c14a81110886106403b80ea80170a7402d806f00360064009800b0006007c027877b11420de41b4401f852a001200dc037003621e200cc29b0f8200b401e85c500be302c05f8a768027016c14a829d00520a6c01b806f000a0382006c05b002a001c011801900ca0032005c0030b46004a002c05b002a00dc077858d08220334013800b000a016200ac29d0029004e01f8012802b000c00a80d9052a007a004c03905c6147402f8008803f016c00f8025000600cc00a856100de00840248407007200b40c781f902020a6c01d808f0f4e10cc18780c90826015401787b701a2112c03183748043000c01a80210cb223d414a805b1196206201ac29b0f8100ce02d801505360a54014801f0ac2000c01b80ef0b4600cc07087c10b1a104406683b50916002c020804700a2023a00fc0250006015c00f81b500b6001c3bc8057006e03bc14a800f102e24640f280d30cb223b442e401f800600a400f4025806a016c01b80250ac2000c14a8809053602043d84035806e000c014821a803700b401b803d0b8a017c60580bf13a9005614a805b0006001c01b80ef0036064c00785610be60134029803505b62f141f88771109e113405d806b11a20054034827c80a7016c01b800701de006c00780030b46025c027c02d007a013a026c05b006e001c077801b001e000c2d18029012d00d63b5803510dd006e208801b1686109a015c05b06f206d40ee8be900e20174565804d00a619640d1802a80e3016c185856315e101b6110805a80d717cc35386cd0dda1c1c02d856104620fc441789450b0e093c299852904ba2d1c2068a3f02822d1200ac05b0dd61bdc47a89130c3613ac2ea8281002901a610a882e807f00b401e85c50b8602fc01f406781ba2172032c15703760aca031c48b083500e6016803900e101260168049007a1712005c441015e002a018c03107220f0202ac4130159000602a8001000500860da8826800b0084020400180020012014c029000901861b2800480bf0c8c002402d805a001202dc2d50009016663e800480a3042c002404392da0012020c36f000900fe54e8004807714f400240398a9e001201bc503000900d608980510c7900ce40c8263031e20640d28b0b03f900ae06f82348037115401c843c8033006c01d4013800e22f2006c01b006d00261ca8a76800b01e43fb8c21002621040158007116217fc002825b0fee00343ba8299053e204c3dd8009038e) (q (ReplayFast.packedGroup 2 0x14006829d00de0384016822901761ec43db87a700120de42258b6700da023c0f080e902be05840b580110e36063c0fc80170062010c03080d0801b0a5414e805b00260014037800b0536000c0038037001e038401480190ece1c4c3b587710ec20fc4223802b011e0b8c0064019836a0b6c20388090116) (ReplayFast.packedGroup 1 0x414a805b001a0a74005829b0006001c01b8005001e01bc11480e1017600a40048045080e19bc404886f11da019a004c05b0006002c00a80370536))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h90 h106 h108 h123 h124 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u124 Z3052 124)
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u28 := (R u92 Z1394 92)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4034,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1051,Z2051,(R Z3285 u60 60)⟩,⟨⟨(R u71 Z331 71),Z4118,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1358,Z2371,Z3577⟩,⟨(R u92 Z575 92),Z1558,(R u124 (R u116 Z2684 116) 124),Z3875⟩,⟨Z785,Z1813,(R Z2880 u52 52),Z3961⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4053,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1109,(R u106 Z2152 106),Z3375⟩,⟨⟨Z386,Z4145,Z386,Z386⟩,(R u92 (R Z1441 u90 90) 92),Z2420,Z3635⟩,⟨Z653,Z1588,Z2748,Z3902⟩,⟨(R u65 Z845 65),(R u116 Z1860 116),(R u58 (R u57 Z2951 57) 58),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4073,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),(R (R Z2220 u108 108) u123 123),Z3434⟩,⟨⟨(R Z465 u42 42),Z4167,(R Z465 u42 42),(R Z465 u42 42)⟩,Z1501,(R Z2485 u128 128),Z3719⟩,⟨(R u7 Z713 7),(R Z1627 u28 28),Z2788,Z3925⟩,⟨Z894,(R u37 Z1907 37),(R (R Z3205 u122 122) u128 128),Z3997⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4096,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1200,Z2325,Z3514⟩,⟨Z512,Z1529,(R u116 Z2583 116),Z3791⟩,⟨Z759,Z1712,Z2811,Z3943⟩,⟨Z935,(R u37 (R u7 Z1974 7) 37),Z3257,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1067,Z2055,Z3321⟩,⟨⟨(R u7 Z339 7),Z4122,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1366 u28 28) u59 59),Z2375,Z3591⟩,⟨(R Z594 u108 108),Z1563,(R u124 (R u116 Z2691 116) 124),Z3883⟩,⟨Z796,Z1825,(R Z2885 u52 52),Z3965⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1125,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3385⟩,⟨⟨(R u65 Z418 65),Z4149,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1475,Z2434,Z3654⟩,⟨Z678,Z1592,Z2757,Z3906⟩,⟨(R u65 Z856 65),(R u37 (R Z1888 u5 5) 37),(R u121 Z3136 121),Z3983⟩⟩,⟨⟨⟨Z155,Z4078,Z155,Z155⟩,(R u71 Z1175 71),Z2230,Z3445⟩,⟨Z477,Z1505,(R u121 Z2519 121),Z3756⟩,⟨(R u7 Z725 7),(R Z1631 u28 28),Z2793,Z3929⟩,⟨Z909,(R u101 Z1932 101),(R (R Z3210 u122 122) u128 128),Z4001⟩⟩,⟨⟨⟨Z290,Z4102,Z290,Z290⟩,Z1220,Z2343,Z3531⟩,⟨Z538,Z1536,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3825⟩,⟨Z768,(R u106 Z1749 106),Z2821,Z3947⟩,⟨Z970,(R u101 (R u71 Z2000 71) 101),(R (R Z3262 u123 123) u128 128),(R Z4020 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1075 u69 69),(R u121 (R u106 Z2093 106) 121),Z3327⟩,⟨⟨(R u71 Z361 71),Z4128,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u92 Z1373 92),Z2388,Z3614⟩,⟨Z612,Z1569,(R u37 Z2703 37),Z3892⟩,⟨Z802,(R Z1839 u52 52),(R u116 Z2897 116),Z3969⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4063,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1137 7),Z2188,Z3397⟩,⟨⟨Z436,Z4154,Z436,Z436⟩,Z1490,Z2457,Z3661⟩,⟨Z694,Z1598,Z2768,Z3913⟩,⟨Z866,(R u101 Z1895 101),(R u121 Z3143 121),Z3987⟩⟩,⟨⟨⟨Z159,Z4088,Z159,Z159⟩,Z1187,(R u37 Z2291 37),Z3469⟩,⟨(R Z487 u90 90),Z1512,(R u121 Z2532 121),Z3761⟩,⟨(R u71 Z740 71),(R u92 Z1644 92),Z2797,Z3935⟩,⟨(R Z916 u90 90),(R u101 Z1937 101),Z3231,Z4005⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4107,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1276 121),Z2358,Z3564⟩,⟨Z546,(R Z1547 u90 90),(R (R Z2619 u52 52) u59 59),Z3829⟩,⟨Z772,(R u106 Z1756 106),Z2841,Z3952⟩,⟨(R (R Z994 u28 28) u52 52),Z2028,Z3268,(R Z4024 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1098,(R u121 Z2106 121),Z3337⟩,⟨⟨(R u71 Z367 71),Z4140,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u124 (R u92 Z1430 92) 124),Z2411,Z3618⟩,⟨Z635,Z1581,(R u101 Z2736 101),Z3898⟩,⟨(R u1 Z814 1),Z1845,(R u121 Z2941 121),Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1149 7),(R Z2195 u59 59),Z3413⟩,⟨⟨Z446,Z4160,Z446,Z446⟩,Z1497,Z2461,Z3668⟩,⟨Z702,Z1608,Z2781,Z3919⟩,⟨Z878,(R u101 Z1901 101),Z3158,Z3992⟩⟩,⟨⟨⟨Z190,Z4092,Z190,Z190⟩,Z1195,(R u101 Z2311 101),Z3508⟩,⟨Z499,Z1516,(R u116 Z2568 116),Z3776⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1692 65) 101),Z2802,Z3939⟩,⟨Z922,Z1958,(R Z3236 u59 59),Z4011⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4112,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1282 u90 90),(R u106 Z2366 106),Z3570⟩,⟨(R Z569 u28 28),Z1554,(R u124 (R u116 Z2675 116) 124),Z3854⟩,⟨Z776,Z1773,Z2855,Z3956⟩,⟨Z1025,Z2033,Z3278,(R Z4029 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4035,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1054,Z2052,Z3317⟩,⟨⟨(R u71 Z332 71),Z4119,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u106 Z2372 106),Z3578⟩,⟨(R u92 Z578 92),Z1559,(R u124 (R u116 Z2687 116) 124),Z3880⟩,⟨Z788,Z1814,(R Z2881 u52 52),(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1120,(R u106 Z2161 106),Z3380⟩,⟨⟨(R u1 Z389 1),Z4146,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1447,Z2427,Z3651⟩,⟨Z664,Z1589,Z2753,(R Z3903 u90 90)⟩,⟨(R u65 Z847 65),(R u116 Z1863 116),(R u58 (R u57 Z2953 57) 58),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),(R (R Z2221 u108 108) u123 123),Z3436⟩,⟨Z467,Z1502,(R (R Z2486 u108 108) u128 128),Z3722⟩,⟨(R u7 Z719 7),(R Z1628 u28 28),Z2790,Z3926⟩,⟨Z897,(R u37 Z1908 37),(R (R Z3206 u122 122) u128 128),Z3998⟩⟩,⟨⟨⟨Z284,Z4099,Z284,Z284⟩,Z1201,Z2329,Z3515⟩,⟨Z519,Z1530,(R Z2592 u122 122),Z3792⟩,⟨Z761,Z1724,Z2813,Z3944⟩,⟨Z940,(R u101 (R u71 Z1988 71) 101),(R (R Z3258 u123 123) u128 128),(R Z4017 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1070 u69 69),Z2057,Z3322⟩,⟨⟨(R u7 Z341 7),Z4123,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 Z1368 92),Z2382,Z3596⟩,⟨Z599,Z1564,(R u124 (R u116 Z2693 116) 124),Z3884⟩,⟨Z797,Z1827,(R u116 Z2886 116),Z3966⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4059,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1126,(R (R u106 Z2168 106) u122 122),Z3386⟩,⟨⟨(R u65 Z421 65),Z4151,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1485,Z2435,Z3656⟩,⟨Z682,Z1594,Z2764,Z3907⟩,⟨Z859,(R u101 Z1889 101),(R u121 Z3137 121),Z3984⟩⟩,⟨⟨⟨Z156,Z4079,Z156,Z156⟩,Z1182,Z2232,Z3446⟩,⟨(R u106 Z479 106),Z1506,(R u121 Z2523 121),Z3758⟩,⟨(R u71 Z733 71),(R Z1632 u28 28),Z2794,Z3930⟩,⟨(R Z912 u90 90),(R u101 Z1933 101),Z3211,Z4002⟩⟩,⟨⟨⟨Z291,Z4103,Z291,Z291⟩,Z1224,Z2344,Z3534⟩,⟨Z540,Z1541,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3826⟩,⟨Z769,(R u106 Z1752 106),Z2829,Z3948⟩,⟨Z971,Z2011,(R Z3263 u123 123),(R Z4021 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4044,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,(R u121 (R u106 Z2096 106) 121),Z3328⟩,⟨⟨(R u71 Z362 71),Z4129,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1393 u123 123),Z2389,Z3615⟩,⟨(R Z621 u5 5),Z1571,(R u37 Z2716 37),Z3895⟩,⟨Z803,(R Z1842 u52 52),(R Z2909 u128 128),Z3970⟩⟩,⟨⟨⟨Z87,Z4064,Z87,Z87⟩,(R u7 Z1139 7),(R (R Z2191 u41 41) u59 59),Z3401⟩,⟨⟨Z440,Z4156,Z440,Z440⟩,Z1494,Z2458,Z3663⟩,⟨Z699,Z1600,Z2769,Z3914⟩,⟨Z871,(R u101 Z1896 101),(R u121 Z3144 121),Z3988⟩⟩,⟨⟨⟨Z160,Z4089,Z160,Z160⟩,Z1189,(R u101 Z2304 101),Z3477⟩,⟨Z493,Z1513,Z2537,Z3762⟩,⟨(R u71 Z742 71),(R Z1656 u128 128),Z2798,Z3936⟩,⟨Z917,(R u101 Z1938 101),(R (R Z3232 u59 59) u61 61),Z4007⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4108,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1277 121),(R u106 Z2361 106),Z3566⟩,⟨Z547,(R Z1549 u90 90),(R u116 Z2623 116),Z3830⟩,⟨Z773,(R u106 Z1758 106),Z2843,Z3953⟩,⟨(R (R Z995 u28 28) u52 52),Z2029,Z3272,(R Z4026 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4049,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1102,(R u121 Z2109 121),Z3339⟩,⟨⟨(R u71 Z368 71),Z4141,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u124 (R u92 Z1438 92) 124),Z2414,Z3619⟩,⟨(R Z646 u69 69),Z1582,(R u101 Z2738 101),Z3899⟩,⟨(R u1 Z823 1),(R u116 Z1847 116),(R u121 Z2942 121),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4069,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1151,Z2207,Z3424⟩,⟨⟨Z452,Z4161,Z452,Z452⟩,Z1498,Z2463,Z3670⟩,⟨Z703,Z1609,Z2783,Z3920⟩,⟨Z879,(R u101 (R Z1904 u69 69) 101),Z3193,Z3993⟩⟩,⟨⟨⟨Z261,Z4093,Z261,Z261⟩,Z1197,(R u101 Z2313 101),Z3509⟩,⟨Z500,Z1517,(R u116 Z2570 116),Z3784⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1698 65) 101),Z2806,Z3940⟩,⟨Z924,(R u37 (R u7 Z1962 7) 37),(R (R Z3237 u59 59) u61 61),Z4012⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4113,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1305,(R u106 Z2367 106),Z3572⟩,⟨(R Z570 u28 28),Z1555,(R u124 (R u116 Z2678 116) 124),Z3861⟩,⟨Z777,Z1787,Z2856,Z3958⟩,⟨Z1028,Z2035,Z3279,(R Z4030 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1056,Z2053,Z3318⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4120,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u106 Z2373 106),Z3579⟩,⟨Z583,Z1560,(R u124 (R u116 Z2688 116) 124),Z3881⟩,⟨Z791,Z1817,(R Z2882 u52 52),Z3963⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4055,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1121,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3382⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4147,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R (R Z1469 u25 25) u61 61),Z2430,Z3652⟩,⟨Z671,Z1590,Z2754,(R Z3904 u90 90)⟩,⟨(R u65 Z849 65),(R Z1866 u108 108),(R u58 (R u57 Z2955 57) 58),(R Z3981 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4075,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1172 71),(R Z2222 u123 123),Z3437⟩,⟨(R u106 Z470 106),Z1503,(R (R Z2487 u108 108) u128 128),Z3724⟩,⟨(R u7 Z722 7),(R Z1629 u28 28),Z2791,Z3927⟩,⟨Z902,(R u37 Z1911 37),(R (R Z3207 u122 122) u128 128),(R Z3999 u90 90)⟩⟩,⟨⟨⟨Z285,Z4100,Z285,Z285⟩,Z1209,Z2332,Z3524⟩,⟨Z523,Z1534,Z2594,Z3816⟩,⟨Z764,(R Z1734 u42 42),Z2815,Z3945⟩,⟨Z964,(R u101 (R u71 Z1997 71) 101),(R (R Z3259 u123 123) u128 128),(R Z4018 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1072 u69 69),Z2059,Z3324⟩,⟨⟨(R u7 Z342 7),Z4124,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u92 Z1370 92),Z2383,Z3610⟩,⟨Z605,Z1565,(R u116 Z2696 116),Z3885⟩,⟨Z799,Z1831,Z2888,Z3967⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4060,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1127,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3388⟩,⟨⟨(R u65 Z424 65),Z4152,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1487,Z2444,Z3658⟩,⟨Z685,Z1595,Z2765,Z3908⟩,⟨Z864,(R u101 Z1891 101),(R u121 Z3138 121),Z3985⟩⟩,⟨⟨⟨Z157,Z4080,Z157,Z157⟩,Z1183,Z2241,Z3452⟩,⟨(R u106 Z481 106),Z1507,(R u121 Z2525 121),Z3759⟩,⟨(R u71 Z736 71),(R u92 Z1633 92),Z2795,Z3931⟩,⟨(R Z914 u90 90),(R u101 Z1934 101),Z3219,Z4003⟩⟩,⟨⟨⟨Z293,Z4104,Z293,Z293⟩,Z1233,(R Z2354 u42 42),Z3536⟩,⟨Z541,Z1542,(R (R Z2617 u49 49) u52 52),Z3827⟩,⟨Z770,(R u106 Z1753 106),Z2834,Z3949⟩,⟨(R Z991 u28 28),Z2022,Z3266,(R Z4022 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1089,(R u121 (R u106 Z2100 106) 121),Z3333⟩,⟨⟨(R u71 Z365 71),Z4130,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u124 (R u92 Z1427 92) 124),Z2392,Z3616⟩,⟨Z628,Z1577,(R u101 Z2729 101),Z3896⟩,⟨Z804,(R Z1843 u52 52),(R u121 Z2939 121),Z3972⟩⟩,⟨⟨⟨Z88,Z4066,Z88,Z88⟩,(R u7 Z1146 7),(R (R Z2193 u41 41) u59 59),Z3410⟩,⟨⟨Z441,Z4157,Z441,Z441⟩,Z1495,Z2459,Z3665⟩,⟨Z700,Z1604,Z2772,Z3916⟩,⟨Z875,(R u101 Z1898 101),(R u121 Z3149 121),Z3989⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,Z1193,(R u101 Z2307 101),Z3503⟩,⟨Z496,Z1514,Z2541,Z3763⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),Z2799,Z3937⟩,⟨Z919,(R u101 Z1939 101),(R (R Z3233 u59 59) u61 61),Z4009⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4109,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1279 121),(R u106 Z2362 106),Z3568⟩,⟨Z548,(R Z1552 u90 90),(R u116 Z2626 116),Z3831⟩,⟨Z774,Z1761,Z2847,Z3954⟩,⟨(R (R Z996 u28 28) u52 52),Z2030,Z3273,(R Z4027 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4050,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1103,(R u106 Z2148 106),Z3341⟩,⟨⟨(R u71 Z369 71),Z4142,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u124 (R u92 Z1439 92) 124),Z2415,Z3620⟩,⟨(R Z647 u69 69),Z1583,(R u101 Z2742 101),Z3900⟩,⟨(R (R Z833 u25 25) u49 49),(R u116 Z1854 116),(R u121 Z2944 121),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1163 71),(R (R Z2217 u108 108) u123 123),Z3432⟩,⟨⟨Z454,Z4163,Z454,Z454⟩,Z1499,(R (R Z2482 u108 108) u128 128),Z3689⟩,⟨Z704,Z1616,Z2784,Z3923⟩,⟨Z880,Z1905,Z3194,Z3994⟩⟩,⟨⟨⟨Z263,Z4094,Z263,Z263⟩,Z1198,(R u101 Z2316 101),Z3510⟩,⟨Z503,Z1519,(R u116 Z2579 116),Z3787⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1703 65) 101),Z2807,Z3941⟩,⟨Z926,(R u37 (R u7 Z1971 7) 37),Z3252,Z4013⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4116,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1309 u25 25) u28 28),(R u106 Z2368 106),Z3574⟩,⟨(R Z571 u28 28),Z1556,(R u124 (R u116 Z2681 116) 124),Z3866⟩,⟨Z778,Z1791,Z2859,Z3959⟩,⟨Z1032,Z2048,Z3280,(R Z4032 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1058,Z2054,Z3319⟩,⟨⟨Z334,Z4121,Z334,Z334⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u106 Z2374 106),Z3589⟩,⟨(R u92 Z584 92),Z1562,(R u124 (R u116 Z2690 116) 124),Z3882⟩,⟨Z795,Z1818,(R Z2884 u52 52),Z3964⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1123,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3384⟩,⟨⟨(R u65 Z415 65),Z4148,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1470 u25 25) u61 61),Z2432,Z3653⟩,⟨Z675,Z1591,Z2755,Z3905⟩,⟨(R u65 Z854 65),(R u37 Z1885 37),(R u121 Z3132 121),Z3982⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,(R u71 Z1174 71),Z2228,Z3439⟩,⟨(R u106 Z473 106),Z1504,(R u121 Z2516 121),Z3746⟩,⟨(R u7 Z723 7),Z1630,Z2792,Z3928⟩,⟨Z903,(R u37 Z1912 37),(R Z3209 u122 122),Z4000⟩⟩,⟨⟨⟨Z287,Z4101,Z287,Z287⟩,Z1212,Z2333,Z3528⟩,⟨Z535,Z1535,Z2613,Z3823⟩,⟨Z765,(R Z1737 u42 42),Z2817,Z3946⟩,⟨Z966,(R u101 (R u71 Z1999 71) 101),(R (R Z3260 u123 123) u128 128),(R Z4019 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1073 u69 69),Z2060,Z3325⟩,⟨⟨Z360,Z4125,Z360,Z360⟩,(R u92 Z1372 92),Z2385,Z3613⟩,⟨Z609,Z1566,Z2700,Z3886⟩,⟨Z800,Z1836,(R u116 Z2891 116),Z3968⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4061,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,Z2170,Z3390⟩,⟨⟨(R u65 Z427 65),Z4153,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1489,Z2456,Z3660⟩,⟨Z690,Z1597,Z2766,Z3910⟩,⟨Z865,(R u101 Z1892 101),(R u121 Z3142 121),Z3986⟩⟩,⟨⟨⟨Z158,Z4087,Z158,Z158⟩,Z1186,Z2276,Z3456⟩,⟨(R u106 Z484 106),Z1511,(R u121 Z2529 121),Z3760⟩,⟨(R u71 Z739 71),(R u92 Z1638 92),Z2796,Z3932⟩,⟨(R Z915 u90 90),(R u101 Z1936 101),Z3221,Z4004⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4106,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 Z1274 121),(R u106 Z2356 106),Z3563⟩,⟨Z545,Z1546,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3828⟩,⟨Z771,(R u106 Z1755 106),Z2837,Z3950⟩,⟨(R (R Z992 u28 28) u52 52),Z2025,Z3267,(R Z4023 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4046,Z35,Z35⟩,Z1097,(R u121 Z2102 121),Z3335⟩,⟨⟨(R u71 Z366 71),Z4131,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u124 (R u92 Z1429 92) 124),Z2409,Z3617⟩,⟨Z631,Z1580,(R u101 Z2732 101),Z3897⟩,⟨Z805,(R Z1844 u52 52),(R u121 Z2940 121),Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),(R (R Z2194 u41 41) u59 59),Z3412⟩,⟨⟨Z443,Z4158,Z443,Z443⟩,Z1496,Z2460,Z3666⟩,⟨Z701,Z1606,Z2778,Z3918⟩,⟨Z877,(R u101 Z1899 101),(R u121 Z3150 121),Z3991⟩⟩,⟨⟨⟨Z188,Z4091,Z188,Z188⟩,Z1194,(R u101 Z2310 101),Z3506⟩,⟨Z497,Z1515,(R (R Z2564 u49 49) u52 52),Z3764⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),Z2800,Z3938⟩,⟨Z921,Z1957,(R (R Z3234 u59 59) u61 61),Z4010⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4110,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1280 121),Z2365,Z3569⟩,⟨(R Z567 u28 28),Z1553,(R Z2646 u123 123),Z3832⟩,⟨Z775,Z1765,Z2850,Z3955⟩,⟨Z1023,Z2031,Z3274,(R Z4028 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4052,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1107,(R u106 Z2150 106),Z3372⟩,⟨⟨(R u71 Z370 71),Z4143,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u124 (R u92 Z1440 92) 124),Z2418,Z3632⟩,⟨Z652,Z1586,(R u101 Z2745 101),Z3901⟩,⟨(R u65 Z843 65),(R u116 Z1856 116),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),(R (R Z2219 u108 108) u123 123),Z3433⟩,⟨⟨(R Z462 u42 42),Z4164,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1500,(R (R Z2484 u108 108) u128 128),Z3716⟩,⟨(R u7 Z707 7),Z1626,Z2786,Z3924⟩,⟨Z882,(R u37 Z1906 37),Z3204,Z3995⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4095,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1199,(R u101 Z2317 101),Z3512⟩,⟨Z509,Z1528,(R u116 Z2580 116),Z3789⟩,⟨Z758,(R u101 (R u65 Z1704 65) 101),Z2808,(R Z3942 u90 90)⟩,⟨Z932,(R u37 (R u7 Z1973 7) 37),Z3253,Z4015⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4117,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1341,Z2369,Z3575⟩,⟨(R Z572 u28 28),Z1557,(R u124 (R u116 Z2682 116) 124),Z3868⟩,⟨Z780,Z1799,Z2873,Z3960⟩,⟨(R Z1046 u5 5),Z2050,Z3284,(R Z4033 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
