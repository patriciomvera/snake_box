import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2483658 : Store4 := (node (node (node (node (node (lf 1204357) (lf 69823216705591) (lf 2056437) (lf 1204357)) (node (lf 7822230220957683957892) (lf 132505178579145) (lf 141304224686273) (lf 7822230220957683957892)) (node (lf 125906229469349) (lf 9298167940976408625308) (lf 109962437656616) (lf 125906229469349)) (node (lf 106114751766673) (lf 1080992019110232232) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 92919001325701) (lf 140200551833775) (lf 16980549845) (lf 92919001325701)) (node (lf 84122707067016) (lf 121510330785941) (lf 3424597) (lf 84122707067016)) (node (lf 819750800968704162) (lf 123709890896033) (lf 131953475846196) (lf 819750800968704162)) (node (lf 12282388627) (lf 139104396091627) (lf 12282388627) (lf 12282388627))) (node (node (lf 1302673) (lf 125907571875973) (lf 16980599019) (lf 1302673)) (node (lf 10671579287) (lf 794709) (lf 3416479) (lf 10671579287)) (node (lf 163830319906859) (lf 125909316706469) (lf 139650460008506) (lf 163830319906859)) (node (lf 4362526773) (lf 140203907735787) (lf 4362526773) (lf 4362526773))) (node (node (lf 46732801187861) (lf 1794253) (lf 9445872513900345131228) (lf 46732801187861)) (node (lf 8265006124671624773776) (lf 123709890978005) (lf 116558433779736) (lf 8265006124671624773776)) (node (lf 12819226791) (lf 9076870068535266394278) (lf 2080894) (lf 12819226791)) (node (lf 9224227823600260169882) (lf 132507192107217) (lf 9224227823600260169882) (lf 9224227823600260169882)))) (node (node (node (lf 9463472261) (lf 106115691405495) (lf 2056439) (lf 9463472261)) (node (lf 10268893331) (lf 132505178546321) (lf 3383707) (lf 10268893331)) (node (lf 8412526040113556504708) (lf 140202833862875) (lf 138549740404776) (lf 8412526040113556504708)) (node (lf 132503030800529) (lf 16846266603) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 110511187435657) (lf 9371806279240076607646) (lf 16443416757) (lf 110511187435657)) (node (lf 981871590655615122) (lf 1098999269653364884) (lf 3424613) (lf 981871590655615122)) (node (lf 2751782949) (lf 1153045214564941984) (lf 1490998) (lf 2751782949)) (node (lf 1482805) (lf 139104396091621) (lf 1482805) (lf 1482805))) (node (node (lf 5436219409) (lf 1026932878649892996) (lf 17114816731) (lf 5436219409)) (node (lf 14966579351) (lf 794697) (lf 3359103) (lf 14966579351)) (node (lf 1053937981860438178) (lf 8707908163813707907236) (lf 125357211287616) (lf 1053937981860438178)) (node (lf 450585) (lf 140203907735727) (lf 450585) (lf 450585))) (node (node (lf 117108525670547) (lf 14027432133) (lf 1720444884831944766) (lf 117108525670547)) (node (lf 8338730055520019054755) (lf 123709890928845) (lf 131951596797976) (lf 8338730055520019054755)) (node (lf 62125695688749) (lf 9076870067985174806694) (lf 138551887888456) (lf 62125695688749)) (node (lf 16980123835) (lf 132507057856721) (lf 16980123835) (lf 16980123835)))) (node (node (node (lf 10000375941) (lf 106115691372719) (lf 2056419) (lf 10000375941)) (node (lf 12282159251) (lf 1080987069898653840) (lf 3326251) (lf 12282159251)) (node (lf 127004935774371) (lf 140202833862815) (lf 100067638165556) (lf 127004935774371)) (node (lf 3959857203) (lf 16040943787) (lf 3959857203) (lf 3959857203))) (node (node (lf 900803498022609028) (lf 17248559295) (lf 2023655) (lf 900803498022609028)) (node (lf 121506572181645) (lf 14161600663) (lf 3408241) (lf 121506572181645)) (node (lf 97318121808009) (lf 15504023779) (lf 126456051843126) (lf 97318121808009)) (node (lf 1499191) (lf 139104127590605) (lf 1499191) (lf 1499191))) (node (node (lf 11879587985) (lf 1646665) (lf 208915598884972) (lf 11879587985)) (node (lf 123708011454623) (lf 14832853203) (lf 85772107743256) (lf 123708011454623)) (node (lf 8707655931444491223180) (lf 1892455) (lf 139650862661696) (lf 8707655931444491223180)) (node (lf 434201) (lf 1144046262788374702) (lf 434201) (lf 434201))) (node (node (lf 117108525703317) (lf 15906480325) (lf 9445881521099197104318) (lf 117108525703317)) (node (lf 95119098552483) (lf 123709890863261) (lf 100066027552796) (lf 95119098552483)) (node (lf 97318524526761) (lf 132506789404873) (lf 126458870415456) (lf 97318524526761)) (node (lf 12953428125) (lf 132506789224625) (lf 12953428125) (lf 12953428125)))) (node (node (node (lf 13221798021) (lf 140200686117023) (lf 1859763) (lf 13221798021)) (node (lf 88520954929289) (lf 1794259) (lf 3359035) (lf 88520954929289)) (node (lf 100617059360931) (lf 1843297) (lf 109963242962996) (lf 100617059360931)) (node (lf 12148170915) (lf 62129722662957) (lf 12148170915) (lf 12148170915))) (node (node (lf 774704907479523460) (lf 125907840344261) (lf 8523849851) (lf 774704907479523460)) (node (lf 6375858207) (lf 135254830104726) (lf 3449251) (lf 6375858207)) (node (lf 8560081976655523119240) (lf 15504007331) (lf 1523770) (lf 8560081976655523119240)) (node (lf 1107989974220161190) (lf 1957999) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 10403094675) (lf 8560226109437932765320) (lf 17249050875) (lf 10403094675)) (node (lf 106113677861009) (lf 9224371956933029675162) (lf 102264782405656) (lf 106113677861009)) (node (lf 16040468655) (lf 196819964190758) (lf 1867876) (lf 16040468655)) (node (lf 1531963) (lf 1657386792662171696) (lf 1531963) (lf 1531963))) (node (node (lf 117108525670533) (lf 15906480269) (lf 141304358904033) (lf 117108525670533)) (node (lf 99517413531813) (lf 8265136760400524181660) (lf 98967321215016) (lf 99517413531813)) (node (lf 132504104607919) (lf 132506789388457) (lf 132504104607919) (lf 132504104607919)) (node (lf 16980025517) (lf 9445818464106941382832) (lf 16980025517) (lf 16980025517))))) (node (node (node (node (lf 1335429) (lf 69823216705583) (lf 2007267) (lf 1335429)) (node (lf 7822230220957885309060) (lf 132506252353741) (lf 141304224555201) (lf 7822230220957885309060)) (node (lf 125905424130181) (lf 1826911) (lf 116559507521576) (lf 125905424130181)) (node (lf 132504104607917) (lf 1080992018976014504) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 110511187370117) (lf 140200551833759) (lf 16980549813) (lf 110511187370117)) (node (lf 87971199107208) (lf 121510330671253) (lf 3342687) (lf 87971199107208)) (node (lf 1035923583082487970) (lf 141302345474209) (lf 138550545711156) (lf 1035923583082487970)) (node (lf 12550824099) (lf 132507057873069) (lf 12550824099) (lf 12550824099))) (node (node (lf 1433745) (lf 125908377247941) (lf 16980599003) (lf 1433745)) (node (lf 12819095707) (lf 6510256153) (lf 3441021) (lf 12819095707)) (node (lf 129204227498147) (lf 134705543946405) (lf 1572928) (lf 129204227498147)) (node (lf 450613) (lf 132507192090799) (lf 450613) (lf 450613))) (node (node (lf 86321931657363) (lf 1925325) (lf 2089087) (lf 86321931657363)) (node (lf 11208532131) (lf 139103322218715) (lf 123155503644696) (lf 11208532131)) (node (lf 16040452263) (lf 8781695141208057757862) (lf 116561655005256) (lf 16040452263)) (node (lf 12953542837) (lf 132507192107185) (lf 12953542837) (lf 12953542837)))) (node (node (node (lf 10000343173) (lf 106115691405487) (lf 2023651) (lf 10000343173)) (node (lf 100615985504407) (lf 132506252353681) (lf 3162383) (lf 100615985504407)) (node (lf 1368103) (lf 123710025195679) (lf 98967589650476) (lf 1368103)) (node (lf 132504104607889) (lf 15906726059) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 110512261177481) (lf 1581121) (lf 17114783975) (lf 110512261177481)) (node (lf 981886983952629915) (lf 1098995421161226388) (lf 3457381) (lf 981886983952629915)) (node (lf 3288670245) (lf 9445746397716005126304) (lf 109963377180726) (lf 3288670245)) (node (lf 1387137825643986964) (lf 132507057823949) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 10805715081) (lf 1026937276964839556) (lf 17114816699) (lf 10805715081)) (node (lf 14966841503) (lf 794649) (lf 3383707) (lf 14966841503)) (node (lf 1417261) (lf 9003056068993060733092) (lf 126456722931776) (lf 1417261)) (node (lf 4362510361) (lf 131407411994799) (lf 4362510361) (lf 4362510361))) (node (node (lf 117110136283283) (lf 14832771277) (lf 9445881521099734106334) (lf 117110136283283)) (node (lf 1351717) (lf 139103322218709) (lf 138548666662936) (lf 1351717)) (node (lf 62125695672361) (lf 132506789404901) (lf 139651399532616) (lf 62125695672361)) (node (lf 12953493677) (lf 132507057856689) (lf 12953493677) (lf 12953493677)))) (node (node (node (lf 13221601413) (lf 106115691372703) (lf 2056403) (lf 13221601413)) (node (lf 12282224791) (lf 1745107) (lf 3178801) (lf 12282224791)) (node (lf 100617059377319) (lf 17114587355) (lf 102266661453876) (lf 100617059377319)) (node (lf 3959873587) (lf 9224444023324234498218) (lf 3959873587) (lf 3959873587))) (node (node (lf 900812294115631236) (lf 12953460897) (lf 16577781943) (lf 900812294115631236)) (node (lf 14832345237) (lf 14966907031) (lf 3457393) (lf 14832345237)) (node (lf 128104984289417) (lf 15772459235) (lf 131953610063926) (lf 128104984289417)) (node (lf 105015642841255) (lf 9298240007368016167116) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 14027071633) (lf 114912455614661) (lf 208915598884956) (lf 14027071633)) (node (lf 106113677893785) (lf 16846135515) (lf 92369177608216) (lf 106113677893785)) (node (lf 7449468971) (lf 24025874535) (lf 1638472) (lf 7449468971)) (node (lf 532521) (lf 1144045712696983726) (lf 532521) (lf 532521))) (node (node (lf 99516071190661) (lf 13758931085) (lf 9445881518900173848766) (lf 99516071190661)) (node (lf 99517145063587) (lf 139103053717709) (lf 1277980) (lf 99517145063587)) (node (lf 106114751783085) (lf 132506789404841) (lf 131956428636256) (lf 106114751783085)) (node (lf 16980123821) (lf 9445818464107210014928) (lf 16980123821) (lf 16980123821)))) (node (node (node (lf 7231862348606289805445) (lf 140200551866551) (lf 1728691) (lf 7231862348606289805445)) (node (lf 720660063086346376) (lf 1728659) (lf 3277119) (lf 720660063086346376)) (node (lf 127005338427555) (lf 123710025212113) (lf 116560312827956) (lf 127005338427555)) (node (lf 12148170899) (lf 68727060930605) (lf 12148170899) (lf 12148170899))) (node (node (lf 918828892453732493) (lf 112713432342661) (lf 8389615675) (lf 918828892453732493)) (node (lf 10805829783) (lf 135254024700054) (lf 3187075) (lf 10805829783)) (node (lf 1044928033423917192) (lf 15772442787) (lf 109963645616186) (lf 1044928033423917192)) (node (lf 1107989974220161174) (lf 69826572574823) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 10403111059) (lf 1044945627757707400) (lf 16980599021) (lf 10403111059)) (node (lf 123705863905425) (lf 1810525) (lf 105563317338136) (lf 123705863905425)) (node (lf 11745452199) (lf 131407277777063) (lf 1884262) (lf 11745452199)) (node (lf 11585104751532957909034) (lf 1657386792527724592) (lf 11585104751532957909034) (lf 11585104751532957909034))) (node (node (lf 117110136283269) (lf 8707854109071898083468) (lf 141304358904001) (lf 117110136283269)) (node (lf 95119098552453) (lf 9298167940976811344028) (lf 100066832859176) (lf 95119098552453)) (node (lf 106114751766697) (lf 128108474212521) (lf 106114751766697) (lf 106114751766697)) (node (lf 1135012671697289372) (lf 9445818463007429755056) (lf 1135012671697289372) (lf 1135012671697289372))))) (node (node (node (node (lf 1335443) (lf 69823216705567) (lf 2007251) (lf 1335443)) (node (lf 87421443301523) (lf 132506252353737) (lf 141303419248833) (lf 87421443301523)) (node (lf 125906229502117) (lf 192420978090014) (lf 123156577386536) (lf 125906229502117)) (node (lf 106114751733905) (lf 16040960235) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 110512261111941) (lf 7084410014100092207262) (lf 16443547861) (lf 110512261111941)) (node (lf 87971199090824) (lf 1098999269653364932) (lf 3375461) (lf 87971199090824)) (node (lf 1035927981531652258) (lf 1153045214564942032) (lf 102266795671606) (lf 1035927981531652258)) (node (lf 12550824083) (lf 139104127639781) (lf 12550824083) (lf 12550824083))) (node (node (lf 1433759) (lf 125908377182341) (lf 16980598971) (lf 1433759)) (node (lf 14966579355) (lf 696393) (lf 3473789) (lf 14966579355)) (node (lf 129204361715875) (lf 9003074085041039229124) (lf 109964048269376) (lf 129204361715875)) (node (lf 532535) (lf 140203907735783) (lf 532535) (lf 532535))) (node (node (lf 99516071190675) (lf 1925339) (lf 1720444884832075870) (lf 99516071190675)) (node (lf 11476983971) (lf 123709890977949) (lf 125354526933016) (lf 11476983971)) (node (lf 16040583343) (lf 9076843046387410583718) (lf 123158724870216) (lf 16040583343)) (node (lf 12953542829) (lf 132507191877809) (lf 12953542829) (lf 12953542829)))) (node (node (node (lf 11074084997) (lf 106115691405471) (lf 2023635) (lf 11074084997)) (node (lf 10671562903) (lf 1008921229187940496) (lf 3260687) (lf 10671562903)) (node (lf 96218610196643) (lf 17114603743) (lf 102266124582956) (lf 96218610196643)) (node (lf 8855234388183685070992) (lf 16040943843) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 110512261243017) (lf 12953575601) (lf 2089207) (lf 110512261243017)) (node (lf 1286173) (lf 9003002017000365523092) (lf 3359079) (lf 1286173)) (node (lf 92919941079177) (lf 1153045214564843680) (lf 116560447045686) (lf 92919941079177)) (node (lf 12148056213) (lf 132507057823917) (lf 12148056213) (lf 12148056213))) (node (node (lf 11879456905) (lf 15503794375) (lf 2072701) (lf 11879456905)) (node (lf 106113677910169) (lf 598041) (lf 3408255) (lf 106113677910169)) (node (lf 11879686315) (lf 9003074083391570215076) (lf 131954281152576) (lf 11879686315)) (node (lf 532533) (lf 140203773452463) (lf 532533) (lf 532533))) (node (node (lf 86321931657349) (lf 15906513101) (lf 9445881521099734106302) (lf 86321931657349)) (node (lf 55528357437477) (lf 123709890928797) (lf 139648178307096) (lf 55528357437477)) (node (lf 62125695672337) (lf 128108608659657) (lf 131955623329876) (lf 62125695672337)) (node (lf 12953493661) (lf 141303419347121) (lf 12953493661) (lf 12953493661)))) (node (node (node (lf 11074183301) (lf 140200686117047) (lf 2056371) (lf 11074183301)) (node (lf 819742003801809042) (lf 14698586323) (lf 3473717) (lf 819742003801809042)) (node (lf 127005338443943) (lf 14967070879) (lf 105565196386356) (lf 127005338443943)) (node (lf 12282405043) (lf 1941613) (lf 12282405043) (lf 12282405043))) (node (node (lf 95117487743109) (lf 1153027620231053472) (lf 2023607) (lf 95117487743109)) (node (lf 14832345229) (lf 135254830104774) (lf 3482023) (lf 14832345229)) (node (lf 792726454291169416) (lf 15369789603) (lf 138550679928886) (lf 792726454291169416)) (node (lf 100617327796375) (lf 9298240007368015970476) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 7674638256168252833928) (lf 1044949476249747652) (lf 1711436586065690716) (lf 7674638256168252833928)) (node (lf 123705863938201) (lf 14832853147) (lf 98966247473176) (lf 123705863938201)) (node (lf 11879702695) (lf 196819964190758) (lf 1736788) (lf 11879702695)) (node (lf 532505) (lf 1974385) (lf 532505) (lf 532505))) (node (node (lf 117108257235077) (lf 15906611405) (lf 141304359002353) (lf 117108257235077)) (node (lf 125905424130211) (lf 139103053717661) (lf 109961632350236) (lf 125905424130211)) (node (lf 106114751783081) (lf 128108608430249) (lf 139653010145376) (lf 106114751783081)) (node (lf 16980123805) (lf 9445818464107210014896) (lf 16980123805) (lf 16980123805)))) (node (node (node (lf 84122371432581) (lf 140200551866543) (lf 9224480056518695862450) (lf 84122371432581)) (node (lf 720660063086346376) (lf 1744981) (lf 3350935) (lf 720660063086346376)) (node (lf 127005875298467) (lf 141302345490653) (lf 125356405981236) (lf 127005875298467)) (node (lf 12550856883) (lf 68726792429613) (lf 12550856883) (lf 12550856883))) (node (node (lf 918828892453707908) (lf 125908377215173) (lf 8523833403) (lf 918828892453707908)) (node (lf 12819112095) (lf 135254830006422) (lf 3375485) (lf 12819112095)) (node (lf 1044931881915957384) (lf 23891640421) (lf 116560715481146) (lf 1044931881915957384)) (node (lf 1107986125593821334) (lf 69826572574767) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 7748434236364146507923) (lf 1044949476249747592) (lf 16980549853) (lf 7748434236364146507923)) (node (lf 123708011454617) (lf 68725987057693) (lf 1245208) (lf 123708011454617)) (node (lf 12819226795) (lf 128108608413863) (lf 1966192) (lf 12819226795)) (node (lf 11585104751532957909018) (lf 132507192107241) (lf 11585104751532957909018) (lf 11585104751532957909018))) (node (node (lf 6641530511650192507012) (lf 1712209) (lf 141304358772929) (lf 6641530511650192507012)) (node (lf 125905692598437) (lf 9298167940976811278492) (lf 105564391079976) (lf 125905692598437)) (node (lf 97318390276241) (lf 132506789159081) (lf 97318390276241) (lf 97318390276241)) (node (lf 1135009372759752860) (lf 24831279154) (lf 1135009372759752860) (lf 1135009372759752860))))) (node (node (node (node (lf 10872832132) (lf 96111964126363120197550110) (lf 2007219) (lf 10872832132)) (node (lf 100615582834835) (lf 123709085524113) (lf 3547567) (lf 100615582834835)) (node (lf 125906229436549) (lf 15101321435) (lf 131952670539816) (lf 125906229436549)) (node (lf 132504104607913) (lf 15906726115) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 92919001391241) (lf 9371810785588751483038) (lf 16443547829) (lf 92919001391241)) (node (lf 32437673631771) (lf 990909030104334484) (lf 3391845) (lf 32437673631771)) (node (lf 1384489) (lf 1013431976714698912) (lf 105565330604086) (lf 1384489)) (node (lf 6863008549520194945170) (lf 130307900350637) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 11678236816) (lf 954875284611965060) (lf 17114816747) (lf 11678236816)) (node (lf 12819095703) (lf 696345) (lf 3539325) (lf 12819095703)) (node (lf 837765199746654370) (lf 9003074085041039229092) (lf 116561118134336) (lf 837765199746654370)) (node (lf 450601) (lf 132507192058031) (lf 450601) (lf 450601))) (node (node (lf 117108257235091) (lf 15705260236) (lf 1720444884832075838) (lf 117108257235091)) (node (lf 12013887651) (lf 139103053766869) (lf 126454038577176) (lf 12013887651)) (node (lf 1450033) (lf 9076870068535266164902) (lf 131954818023496) (lf 1450033)) (node (lf 12953542813) (lf 141303419347177) (lf 12953542813) (lf 12953542813)))) (node (node (node (lf 13221568645) (lf 140200686117051) (lf 2023603) (lf 13221568645)) (node (lf 12282175639) (lf 1080978823225868432) (lf 3326223) (lf 12282175639)) (node (lf 100616656707747) (lf 15101321375) (lf 1409068) (lf 100616656707747)) (node (lf 3691421747) (lf 16846282987) (lf 3691421747) (lf 3691421747))) (node (node (lf 756688309946753156) (lf 12953575585) (lf 17114783927) (lf 756688309946753156)) (node (lf 14832378013) (lf 1098999269653250196) (lf 3285391) (lf 14832378013)) (node (lf 128104447402121) (lf 1153045214430625952) (lf 123157516910646) (lf 128104447402121)) (node (lf 1098977826827436180) (lf 139104396091597) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 14026940553) (lf 15436677319) (lf 1711436586065690716) (lf 14026940553)) (node (lf 123705863954585) (lf 14967087323) (lf 3539327) (lf 123705863954585)) (node (lf 15906218149) (lf 9003074085041038983332) (lf 138551351017536) (lf 15906218149)) (node (lf 434217) (lf 1080995317913796782) (lf 434217) (lf 434217))) (node (node (lf 99516339658901) (lf 14832738501) (lf 9445881521099733975230) (lf 99516339658901)) (node (lf 55528894341157) (lf 139103322218701) (lf 92369446043676) (lf 55528894341157)) (node (lf 91880723694654925561987088) (lf 128108608659625) (lf 138552693194836) (lf 91880723694654925561987088)) (node (lf 16980123829) (lf 132507057660081) (lf 16980123829) (lf 16980123829)))) (node (node (node (lf 13221666949) (lf 140200686117039) (lf 1859795) (lf 13221666949)) (node (lf 1253401) (lf 14295916691) (lf 3522869) (lf 1253401)) (node (lf 127005875314855) (lf 1144037465621479582) (lf 1474612) (lf 127005875314855)) (node (lf 12550840499) (lf 68727060930661) (lf 12550840499) (lf 12550840499))) (node (node (lf 95118293082253) (lf 117111747322053) (lf 2056315) (lf 95118293082253)) (node (lf 6375596059) (lf 122059885166742) (lf 3359091) (lf 6375596059)) (node (lf 1044931881915957412) (lf 15772475619) (lf 139650191573046) (lf 1044931881915957412)) (node (lf 855784546461073558) (lf 9298226494919463764140) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 10134659219) (lf 936859236700815496) (lf 208915598770268) (lf 10134659219)) (node (lf 123708011454621) (lf 14967070931) (lf 100065759117336) (lf 123708011454621)) (node (lf 12819243183) (lf 24025817126) (lf 1835104) (lf 12819243183)) (node (lf 335897) (lf 1657386792662171728) (lf 335897) (lf 335897))) (node (node (lf 117110136316053) (lf 14832738445) (lf 141304359002337) (lf 117110136316053)) (node (lf 125906229436579) (lf 9298167940976811344076) (lf 123155772080156) (lf 125906229436579)) (node (lf 132503030849705) (lf 132506789388489) (lf 132503030849705) (lf 132503030849705)) (node (lf 12148121757) (lf 9445818464107209818288) (lf 12148121757) (lf 12148121757)))) (node (node (node (lf 92918464454789) (lf 140200551866527) (lf 16980549861) (lf 92918464454789)) (node (lf 87971199107220) (lf 186923151433748) (lf 3547567) (lf 87971199107220)) (node (lf 127005875364007) (lf 123710025212065) (lf 126455917625396) (lf 127005875364007)) (node (lf 12282388643) (lf 132507057873125) (lf 12282388643) (lf 12282388643))) (node (node (lf 148437157003280) (lf 117111478853765) (lf 17114833147) (lf 148437157003280)) (node (lf 14966595743) (lf 1108007568218308758) (lf 3391869) (lf 14966595743)) (node (lf 1044931881915941000) (lf 195720318328868) (lf 125356808634426) (lf 1044931881915941000)) (node (lf 1107989974220062870) (lf 132507192090855) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 1220629) (lf 1044949476249731208) (lf 16980484317) (lf 1220629)) (node (lf 123708011454609) (lf 68725718556701) (lf 109961363914776) (lf 123708011454609)) (node (lf 16040452267) (lf 9076870068535266394310) (lf 2064508) (lf 16040452267)) (node (lf 12819325099) (lf 141303419363565) (lf 12819325099) (lf 12819325099))) (node (node (lf 7822230220957885309074) (lf 123709085556937) (lf 141304224686305) (lf 7822230220957885309074)) (node (lf 99517145063557) (lf 9298154428528259072156) (lf 1376296) (lf 99517145063557)) (node (lf 132503030833321) (lf 1049465172316979368) (lf 132503030833321) (lf 132503030833321)) (node (lf 1564735) (lf 2023669) (lf 1564735) (lf 1564735))))))
set_option maxRecDepth 524288 in
private def p2483658 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xaf205cc31905b60e6c22b84bf098212c425e84cb099213b421c81cf09a600fc1c684e6807f0eec232846707ae0f6405c804902d200fc247849d09460c121c6c43106ea093430182070c8e099c1c68365022e19da103c26f04d609520ecc1d909ce10c412685d7057a105c181846507720dd41af41d987761194233830303fe070c26b84350ca505b616d839b08ae12fc26084b1097a132c2648059035219b40e1802d0b6a023c06e80a50736113429b84390cea119423380b907b2052c0b68169007e02cc24681fd095e076424d82068ceb0ee41dd853108620dd4126864704de096a336c0dd05e20d3e21a808f013e028c00580290b2a06ec147c2130422011a02cc28f00b20bc60e181cf09f50166147834f0cda01640e784fc80b3052c14e844d035201640a5844d03520bc202cc21508fa037411a842f08de11b418d831102b219d402680a5014602cc02b81fd09760164040819d03c2000c0a4466d851e0b1c308c1cf09a50a3e1a782c7029611340d4828f085e19b430884db042a19ec178846e8cf70c7c18882350b8b06142e246118cf6037410a8611046a061c0ba867d063619d233ec42f08e211bc20a838f0372045c1e742238442088c023467b885e0b142a2802d061a023c05182b901b6106c2e4466d88fa0c8c26d82c50a8a162e016857d811e028a239c1170c390a3e1a7828f08fa1972147c58b04d60d3c18d8473058e0b142be814b089a06a432e8321051e009c30880a5041e02cc0fe428f84d60c84336828f02ea00b42da8679811a011a2bec4db09be15f4143842d0bc611ba2c5c2c70b1619de0e184d68b170d3c0a5865d01ba162c0c281750ceb0cb418880468b1711340d4867488e70d3c239858a8ceb037411a820f03fa02d43368671804e0152239c67108f20c3423982170ce511ce0c3847908e60c7c11a447388f219d4238c473081211c233ac3c90ce90bc6225857d05e207f233ac4790ce7161c1964671830e11e414583210cd919be16284de8cdb178c11a458b869e0b1c26d858b050a17c616285448b1711e4162854506fa0c342f8858b065912ee13184ba869f0b042ab4349869e100c1a4466b804e011a180c37706890bee180826105f5183e012860e8cd310d420e466787fe100c08a83c706c119960c48663805604f2330c1910355197e21c84688cbb070c293465b805a04f232cc40907fe0ebc230465785760af414c83168ca7194c15c46558b2a06ea329c41b037517260de81bb02c21722328c213008d0abe21481af08360aaa153c2a7080a0aba327c4090371193601680d3014a17840368063000d192e255833e8c9300b412d4647849a180c1af833704cd0f6e22885ab07b5122e0c08173008d05be0b7848b007d173e19e84ab8b9e12aa322c39708a1190e03585988c8309a41fd4495892a06aa31fc43f0ac118f6044805c8c77045c0dc463984e60d3231bc36b068d18d604881bc8c67023c15d4631811e06ea317c36f068d18b60c383fa8c57026409a462986fa0fea12bc5e70882104c20082568c4f08ec008827a8c4b043c0dc462384820d2a310c6090206187e09d8347069609c400782468b83040c2e0458b819e162a30ec08f037a186e04f80a30c33002c2ca4617811e06f230ac331086209341b683648c270dbc09b405980b20b54054461181b2061411a460f820604ea305c4130c15090e12182a48c1b0cc411e836d0695182e15284410886090c1334609884a040c122834a8c0f032c023460587420fca301c30705320ad2300c08b008d17fe14a82a48bfb05dc02345fb873e0ccc1a245f980ea0aaa12bc57f0bf102760088013013a0acc12b45f9846e0a922fbc18b02f2011a2fac08f049a0aea2f9c43908a117c61e4817707f117be0b1815902790bd60bd82f48bdb0c3c02345eb849a0afa10fc42f0375087610e821f008d17a6186842d08dd16560cf859485eb03c409a420d80e20bd421082930551082e105820c82e305c402345e78882110c13345e58b4e12f22f1c2170432011a2f0c13d01c604fa2efc2090375177608781bc834b044c02341a3834a068c00345db81f205fc09f45d9887e11822ebc24d08620aea2eac439073a11422e9c00700ce129614b82aa86af12941ab45d18876114a2e7c4b509891736212823d0695172e087819f0379083610680468b8f044c2e38211037f103c0df415782ae172605e80468b8f08440db45c582ea011a2e1c4b1094f130425345c181ea001a2dfc425082e0cd42db82aa8b7b0eb40c18285090a0fea2ddc067014116e6142832e8b6f019c00344a9897212a22dac0dd014516ce03b80a08847108c214856e8b630dec080813a8b5f061c1fc45ad85260aea2d5c585096116a603580068b4f132c26445a5852e001a2d1c33106de0d822d0c2450b3f066c2cec199000d016e060805b0129166e15c82b70862093a2ccc0f7020e001a2cbc06b00f6001a2cac1a1000d164e1d88266890f121c24b459185260ad22c7c067052e0aa22c6c34b068e09c4123458b81b6011a2c4c3fd097912de06680d9008d1226072812487fb122425b83fc8b0f034406f80468b0b130425f44a5894a160e26584ac892b12542c0c4b5095515fe17382f304cd12ee13282fe892710ec228448b891612ec249457d888e1124133457b81e603fc0034579847a0a922bbc0f3000d) (q (ReplayFast.packedGroup 6 0x12cc19e4593833a177a2c5c2a50552005c1244589851e06e40dd811f0c01161e0ca81bc8b0310d404785ac8af3109411e834b0806105c155456b8be615362d583d88a97160426284508a6f11442d583d6892f0e7424b453182c60482297c3ab073e099a282c3b908c913de181865e89eb060c03044f186e213be2198339023a0d82242c4850aad13b62ab84850ab9139e1668562843f085410f44e386620db41a344d1858e1552265c4310bd5132619a834c89070bec2aa43a9883e0ea423043bd8906155a101c43d04060ef423344c7866a001a25dc30309730eec232430184720c0225ac385079d12ce2e183d8895f015c00344ad82c2048a250c43d093d05660ac83ce893f0eec23340c38186032c16c449d8882110c2c94499849a0d7c20b82b4892f03b419f418d80820632248c17d02e1123629582cd09ad122616582c909bd0f2e212833308390e36014828900a90d9e212857886c7019c31e4305884a0d3215ec36308160d9a0edc4b509650276004809c83b30df4332416d805a16c20a0c3730ccd029e212860c8127056c24440618a86052c01a854d0942074416282c1028213042b884d109c6136426f82df00c2139c21a81910876174415e84bd098e132c24f8499095a132424b866101d6029c0ff8235090a13a40ec8093095e04fc09a83750919050616082c5039e0e341e582df02820d3c28041538a9613b20a0c2c50282139c0a9843908a612f426584c909da07fc32f8303064e05b4143828e82a7162c2b541418b1612ea053c43b03b6077432f846702a6029c0a08305093a12421e5c4ef09ea0f2c27b438d83860a740d482f109e21494295852f05be1744016838d097212f42da80a50a6614dc2658089095a020400a813f026a0dd408583590a6113b621a808f0146027c30c81ba89cf085423e8234897311f41868328894307942a14473886209341af444d849a19221c6c4850b710bee16384dc84ef007c09a415f838614a20abc4cb0931050e0288156816b02440dd403f828603a201ac03f006a143a008c0270ce2029413b8011007900d605a854d0a8600d40bd815f0ae10a7e21a80930375057e14e844d006a05cc23981810ca2011c04580a3013e002c21a8654806b00d414f844d053a0bec0af846303ca14140e881cf097a131c26884d909a6132c24f8061032212b42648497035603ac1c6823501a2161c0898135058a137c21a84ae871b07440e784d308720a7c226829d05f6121427482c509be076421a8093095e0e3409a848d89ce042c1ac415f806a15c401a829f089a0a7417d815f057a11f42178235063e19f42378113082a06e20afc035053e113414e82fb090a08d40af82bc853f082410a82db0a0a130c25c84a1058e1344030829e857b07442764035889a0a7417d8473006a08d418e8435011e194a0b6c43502da023c12782bc806b06a414e844d05f60a3c01a848d089a0a7423980270af915d61e483f68ae7132c25683528ae307443084565811e0ada2a8c02d014915360f885428a97028c2a0c029051d14ee135827507ed02d601f80b50a1d128e162853a816b02d42518507858a14aa251c4a3016a0b6c0c782c503ca14ec21d85890ba1128e05a85f0893b127425144bb858a0b042b241398862168a05ac03f0a8602d409c84c08767010c02082288273143c226829d027211cc0d482f102f600b405285b500ae07c425d8081000603ec008813f026a0dec1ba812502b6054413a83b286b30eec1ac42b7856e103415e450585b6174428240378872114a01ac473050e00a402a8037006a16d40528057010102d601f850f089a0a7405a854289c70b0416384e28273143c09c844d053a02d209cc50f02720bc2282c4530872150209cc139005a13060e181d109ad04e6242828503060df41fc85bd098203ec2478139059e058c33944c1850a0df41fd8275053a092c12f42ff815a0bfa0afc31f01be161c2f183c908e102d60f882fa810b021404f405981120ae201fc2c700b200fc2a1815f016a123616281cf0a0102d60a5829d089a06a40c382c50582137c2b28473090a08d405a82d5838614aa0d1c1bb0372022c0d240b5830e03741048211042607f402380b5051619c20afc14b091a13b42608611050a121416d843908a612f426584c9089a06a41be818707f2123c1dc82e505a60b5423381ff046a161c0fe815f0bde078401281a28983123416084e2897f0a3c0dc44af8056009402385950937044c0dc448d8296113414e84730352073c16084bf090a0a1424d832d06fa12341788235095e08240fe44bf85f614141be81870c9912be178808f086a028c04f861d0052008c0318595000e06ec08c865089371214142832d059e1234247c3f907f609d41c28266891b05e40c585ec88e7034c06e82fa807f0b1c01f854d09d20b142b382c10ae6070c0e785330a0e0f2e047802d0b6900fe01f82f7858a154a0b6c43108e502e60ff83b908cd00fe16d80590172113414e803f058205b40e783750a0905b6218824d040e0bdc0b4c2d1059e0ad201fc39b08ae12fc26084b1097a132c26482c1073615d42b88439007d02e616d839b08ae12fc26084b1097a132c2648059058e0c6405c816d0aa210e40b4803f0a9505a61638059017205b40e784fd005a0dd4218824d0c06081c12e864704ce0c6c14383cb0cf2) (ReplayFast.packedGroup 6 0x2dc2344629883e0b1430584e08a1b0654342445388a6115c21d850c814f1664053405181b612dc02843ab832a06e20d0c3ab07f502d60d080b482e318d40b88136844b0a24314418f831e064429240bd817a08922f4c5e90aad1abe1ae855a8897112c2b04391884e16320a4c3910291185630a855a8d4300842ca468786fa1a1a28fc24d0a3d1a5e162851883f307e42874687805a176a33ac39d0baa03bc32546378a560b14296425b832a18c2006c2370549002e11e825b04aa013c017800d001615e22d4c4390c890d1e34b85a8868b0ccc1a340bf847a0dec2e680bf0af10a9e03a82a682b70cc41b58637068a056c00c401d80ea0072329c02d0042194a2cec073020e06ba0efc0f503bd11361ba844c83bf067c0ef427388521672070c42501c103ee21a80fa82b710cc350401384e6004a090c15b024103e607c850e8c2f10d430b45bb83aa16ea324c37d0b62192408981368c930df42d88649008d19b60878136893310c424c45bb8b76195e0e285288c7b071426b463b804e02922efc69d0b2916ee2dd85bf839a145a2ddc4dd0d7a065421a808f0096172c2ef45b7802a001a2bbc3bb0cad15ae01080a48a630e6c1dd856a883317541ce864a881f0e7419f435d886618ea106c1d509d503ee14d80910571038611e86bb014d02fe03a85be815f10640d7405180a2155a050c19b00ca06ba041c421052a16da028c5430d6614c402880830b7502662148674810710a403b829305560aa42bb826f015e0bf416780a1044e103c0cb81990cf60ae40fd8007011a020c070824f01f60d7433640518b761acc298807708420a4c10682a905ce15dc05f80a1044e103c0cc867b0572001c04c80ff0106014409a824f06ba04fa05fc0bf062d16760d781010d5d15de03b80a5013e00842bb80890b3916ee28b81c10c79014605280bb00a20382050c06505360224050802d0b35006600c80068a6313fc2dd85308cf7103c33d463d8b7614a2009c013049114c60e981c70a4d0d7e1b2835f01c614c22e8c65300320aaa2bbc02d004201dc21481af01e604042d28652844f01dc21481af0d0e15da0efc10f0c4a0cd411381df01d116ee2ab86bf0d821afc21a808f0d6a17442e5824f005a1acc2dd863c8d83045c219808f037e1aac2e5869d000d174604785d08d7f150c35ec1d309fd1aee08380f70b4a0aaa35cc19500951ade16485528d6b10d404785d10096028412780230b291ace1608554809710d404780a1013e012c2e444ab884a12aa358c0f1092204d22c3c073035d06960d281b6895b12b42c345df80ca177a357c429035e03fc32945bd888216f2350c3390d4117762dd80a100ea16542ee80068c07101c20c81170c06165230dc08f0c351ab62a282c50a8d158e16485628bf310942fc43a7874e0c12355c117036d17e612285f88d53062c1fd46a785561a9600786528d4708e41a5466b813e0294046866a8d4304741b2401d803a029234fc029008d11462a684508c070dbc301469d8042191c0508143002a04d2273c2c709cd1a6e08b86730b29107619a841c854f08fc1534699875e0a041f94237846e099a309c29306cd17062e086128cfb0dbc33e4697854a005c154467d86621704301867c8d2b05ec030469387361142090c0e502411a460ca81ae8c6310d4318440b881603a2347c4350b211a3603b85a08c1b0de4080860c8d170c0c193c3270aad1a2601a854689f3140c01a84f885871374161855486a7160c1a9462183a6073c28a432b8656155a136c3f904da0fd2307c1d709f50d1e1cf83468beb00d4296405985360162113c1bd037203a40ae8226882f100c20b44af886a17d220bc417095d16a621485a88b4310942d046038c1e18820bec36d0c0503ee0be80fa8ccb0dec332465588f61952319c4350c6518de198863686030eac180436385360d8a0dfc435037d19fe0eb867e8c230dc4308468780e61a1607f81ae895708f4155445589561152341c40b07fe0d1a13bc1850c9103ee07d82768c1f0dec307468186f60d12285c50b0a4519fe0e884f8853f0a3c14f80468cfb18d4018813a895f0a941548017095d142e0f9850a8cf7106c15a401f830a007c09f46798bca12821b0c33902220d820dec1bd018e06e224ac39901de125419f4675852e15ec20d81ae867b0cf425584568ca70aac154826f0491152e1cb854b0ca519ce09b800d027919b60be801f01f604fa312c19f0c49199e1cd85f28ccb0094330c103027d195e1cb856a8b5316a41544655842e0f242364653872e0cfa328c38507a50d561dd84bd0b060d52326c02d027d1926015813e86d30cdc1df8368806700cc0514647813e002c05146398bca197a125c00f049518d609b804d027506fe0d08634836f06fc0db427984f218e22c4c4330b1118f603a80068c3b022c05140bb814a02ec0504619883e0d12308c3bf066e11ca306c187026d180e19886150a6211ca2fec24d0b0114fe25384968a1b14341ce853e89670e5c259440d881a0aaa2f7c00b002a04ea1a9c3bb06a517b603b82ae8bd709bc12545df80e6001a2e8c2b70576195c20d80cb053d170e14982a48b7b0cdc20e45b980ea0aac00780a08b6f0b9c1544083847e17e203fc07f0002020a2dac0750b6d0d261228015069116860d785a1055d05260ad80e5029116c60c485fc8967))) (q (ReplayFast.packedGroup 6 0x8d209cc0df01a2011c1e38115027117361bd85cc893710d4147849b053d123e142848e8cfb0554092457d86fa0a1412f40518afa023c02885c88277040421380030042125c1c9813b02ee049232dc4270d29190621082eb08c118a616d832a8c3f0344112c30f065906260c482248c330df40c3848e84d70ca4135832c8c2b0bbc230460b835a04fa2fdc0d101be011a2f8c30706490ea602e83a882db0cc4080842706de05b430f45e785160cb22b3c37d0cf9151e2d883f88a7b0b8c1778266823f023c30a824d056e047c34940e1808203820a9c08f01ba054a267c029051e18c2251c077013d127621d8272890f01dc21485d1014a1a94157430b86e20a142eb8431049a1a6c30a817d04ba08e408d82670d3e05a4067830a88b3121406f80d10cb5002e126800a86cf0a541708366888b08f430985fb06a10fce1df83f284af10c4149825686a30ba416ac2e104cd09e6184826680bb0174356426f8d2e146a02ec1ef03a60172071c0e30245074e0e78516835f07fc10081b90a210636141832e80bb13fc0f785e7093a104420f805d04721a0202ec459031a017428b418d893a10441bc81870c82186202ec60b00ba0b5416281d280bb063408180f5000e182c02e8567058a15b20d5c117037d017631f81f5031a03ac305843f0886110422284370812104c20a84a3016a07fc109821101560f4402e81170b45017624f84cf090e06ac02f809100b906360d78517088611041338547083e104413c83b1069a09a413781cf03a2070c11c83510c160b143148503031a14b21a8c52b09be14040c6c3510319128e0c881a3894614f20c6c409082a068a022c0450319151e30584430882104420f85bb04ce151c1d8834d047217c2363c1cd0a351b1628d81d3838614b20d7c415083e074c0d741df89ce13720e9c1d3083e10442f383b1069a005c305843f081207bc36285030a8e07540e284e10a5a01940ef80068d8b107c0f784110bce0ec41a682390d8716ec2f841d3883e182c2f383b108220d3411c81d28d5b16ec2a141d383a607bc356407d815a01f2305c41f088215fc30546c1850613d2185c30b064d1ad606880468d570a1c06f832c8d37093412a469582020282349c30f008e1a7c143825c85af037404f42a5859e0b5c152458b8526162a342c28b0bc5095e12682b480a70ca40298324801b003412b83a108c119f614283fa8ce30c34235465b808e17dc1e383f889eb0374197443d845613d205bc43d016d156e11586948aaf0df432d435181b2156a18cc47b06a10146021805085fb0c6417e42f986320be2146c31905190a4618c8290862f0c6418b432d865a155a194c3290aad0c961928556865f0cbc2ab40db81b6155a06fc0df0aad033e067855681a303442ab4307860e155a172c2e50aad0b8e171855686470c8c2ab42e185c2155a06ec0dd0aad0c86190855685170a2c2ab4287850e155a142c2850aad0c7e18f855686370c6c2ab430f861e155a188c3110aad0c2e185855686130c242ab430d861a155a18ec31d0aad0a0e141855685d30ba42ab42ef85de155a13fc27f0aad11e623c855685db0bb42ab40d581aa155a175c2eb0aad11fe23f855688ef11dc2ab447d88fa155a06bc0d70aad18161df860486cb10c412683648cb7061c32d462b85961372206c3ff0819171e25b81130c56171a330c37d0c9919560cc80f3035d188e1bd86228c77036431d45d3882a06ea0ecc117030e07641478304817f08f421280bf01ea040c2e946518caa011a070c08b0065029e053806b01c1167612682ba872706542ce400d884215fc006433788820cdc1df83928c6b0dcc240818707420efc1fa41a3851e068a1aec35d049e1602277c08b036d02e608e84ef017206e22adc1850ce10d461e4821708e108961a8822482b30d440ac400586a2001222ac4550ab50c16182855a814f029c2ad44b586a212d209cc1390ab5126624c855a82b7056c2ad436186c2156a070c0e10ab50d7e1af855a8bfb17f42ad45bd8b7a156a2d1c5a30ab5180e301855a8c5f1a6c2ad46118d56156a226c44d0ab517062e0855a8bbb19f42ad44cb8996156a257c4af0ab50da61b4855a88e711cc2ad417d82fa156a2ebc6110ab516262c4855a89c7138c2ad44f189e2156a277c4ef0ab505060a0855a8bab175c2ad411b8236156a08fc11f0ab5045608a855a822304442ad411d823a156a126c24d0ab50f1e1e3855a86b70d6c2ad43cd879a156a1dfc3bf0ab50ce619c855a822f045c2ad442b8856156a218c4310ab50dce1b9855a86df0dbc2ad437586ea156a1bfc35106fd10ce219855a86db0db42ad437186e2156a049c3510125048e1a88122879f0d441e7412586a2049215ec2bd0ab50d961b2855a878b0f142ad4337866e156a198c3310ab50f4e1a883d2849f0d44127436b86d6156a1c0c35107010fce1cf83f2874f041419983a6895b10ec34942258512010c1be83f90ca2089224bc0210cc111d623a85d88137171c25b809a88d3173c2ea4005832a001404384ad03751156198862e86bb00b421a808f0bb9007e081801e860b0dcc34d835c85770a6c04482ba848b085412d410785ba0812057c429048a041c057830484e709cc24b40338c8e00ca139c39d08a9066e0cd806b04e505760ae8392840b0e6c22b41dd85120fe205bc20503ba) (q (ReplayFast.packedGroup 6 0xa3c116828b07f5098614486a883db07b42794243890a0a141f98331084e0c043318266834f0b04006415b886609342ce84af080a0a64297815a80b70c1c02d82d882431094174824281cf0b342a94041878e0fd2006c00d090611fc02086ad01ba1752006c42108fe010417183a904c200342c540bd839a150a04ec43106c1010602086ac80b3087433540438c3e17da020c2ef00820e8422084a50905010617781e9017a0e8423f81ef01ba027419b863506d2010414584310786048402c80e706520acc02140e781ba0f0c218845d0b7a0ac4021405981ce09e40d3831b00b10f0e30d8588808318d423f83a106d20efc302804107ed0da623f8406813b037417781f503e60e8422084a504c611fc1b482850c3e0cb42fb83f70786011c1c6809d00790da60f7824f06d2155428381ef058a070c28c4369886a023c15d809f0c8e0202090c3a1066e04841b4415d87860572203c28506e21812177c26705de13740e8831983de145a177c47f05de1b0213cc407082a118205ec4a3087e0ebc13c8475017a11fc18c8685095511d6251853c887f02f421f84a308fe133c14585e30a7a11d425583ff06221942267c0bd094611fc26785fb0a7a0cba267c1790ae902f6251843f08fe14f405e44ab887e11bc23883ff07c21762251c3c108fe10fc2ad43b38a2a1a242a7425b8a020b2428082cd09a6128c34e4245852612aa028c195048a10d402840d58bee1a02051c11d000d01462678050809b0354279404381ba00cc0518043009a096c0f483b280e301c427941f183e213ca2eac2e30d451136120844c89eb10c427a42ed85da13ca06bc0d709e512961de8640883b066420e42af847a109403b84a5055d15ae21286bb0d21143e14985d481fb05ec07e44f586721674003407380e615aa222c48509e90a0e0b2821c83430a0c0d04141890a0b84183858b06520ffc2fd8591049e05021f8c377084a11121a2c1610469010606e85f707e20104196413d8be204f2151c3790689052e15180170bd503f607e850e81b7052c06d4011829600421dac14b076901160a5804489231244287443d887a143a229c14b08a500fe01f850e82e305c4287414982960522338c6870a1d176e358850e8917122c287406180c2143a17ac2f50a1d16862ed850e829b0534287417382e6143a01ec14b00790ede0a583b682f705ec287403b829600ea01cc14b0071051e0a5814682a305442874109829604220fdc14b03f507f60a581fc87470e8c287414f829e143a078c0f10a1d05fe0bf850e8303060428741f183e2143a0fbc1f70a1d156e2168670890f0264243433b8202168201fc33b007d05162ad850e821b0cec086814501d117f616082c9039e18ac0e181cd09fa0ae6294821f834a140c2808293011e17f42a085b90572165410f44fd8a4e069427e44a3885201dc14982ab01ba128c2d0808901ee006235ac0a300ae02920f5c1eb0a1d1666142837707f50abe03b8599055d0036175842105260032351c3070651177e05885de8acb10842b24459850a0dc422c4189831202c2326c42702021a8a1a6c37108e504161ca839b084e0d34082850e874f0e9c28743ad875a143a2eec2850bb902f618680bc81fb0dec07e864c8d3b037414984868cf30b6c1944663850a116427a8611859e0cb227ac28509e9180e0b585308bff03f428745f18bc204922d5c2050b5617a61cd83d88bbf180c35745dd843a0cb22a0c08f07fe101c0dd821f0a820142006c2850be200320f2c1ab022e17720c1c1830a1d03360f2850e8083010406680c9006507ce0f9850e8b9713fc0dfc529037e13722e3c42108261104221823705590cd607a83348983130428b45b7822a04d22d4c429047e01ec155458180ee1542286c02d0a190ed6198834b069a0dac1da405b80b6166a024c3d900920f5a058c11706ea02c20b7c4850acd0126024816e863311ec18c85fb06550ce61ba8338866b0cd42e6456585ce17fa15cc08f0b0210d4149824f0b720ae42ca86310c2e01440b080cb0d3d14361bd813e86bb12142fd823483130a3c118818886ab0d542d4425b877a096c35a823484b7037c1de8234836719e425640db846a035c0fe40c181820b62058c213051e1714331401181b6009c02a80a5002202c419741a5834a185c08b835d0d6606fa0d2c1a5011e06cc2ef41bf834a10d404781bf0b2a185c089811704b6172402385c70196093c2b2425b804e036c05141bf834a10d404786470d3a036c0d985c8834b10d40478631083606fc2ca82b90c8e0c3c06d81a4837f023c308835d04b606fc16086c6837f026c2a141b58c46001a096c4290a19026e04d808f0259026e0da85e9011e10d40df809b0b9616da364c28b065d17a60da81130d92043c04385b70bd11b2608984b701451a9610a856089df084c277449583221252350c0dd0aa11a6e24285e7051d0046008832e8c030374052412d836a04b4013828f036d171e01680a2836b171c08984b7036a023c0518027093517a625b863b0c02027a2e3c617036b1a842f481350b8e06d405145e98d421714066861c8af30054052422386f615e210ec0db019e011a05ec42d0bd211ac0298329044608740b280bc8d2f036c143832c86730ce408883648b1f0bac2c7469582f20dcc08a81368c47040c311469389020ea2340c48501ba) (ReplayFast.packedGroup 6 0x27a032c06500ce020a08dc37307f2061c0bb85b107e6137410e822481cb012c007800d04ea0edc0bf837301461ab4115848507f207ac14280c581b60d4406240db8a6a070c29140c584de070c2fa40ad85aa020a007c04b06e609d400683ad073e003c08080c9090a061c09c823507f20a2c10581fd05ca099a007c27500960dcc1cf83ad01460034062813f026e0444056848507e6003c21384250105003e1da800f000e099c17080830b76028426d40ad86e604dc08a83f9015a0c6c190828b050a08d402380c704ce0b442cd40c5873e0eb402580a304ea061c0bb83ed015b0fcc133800d059e0b8417280830b76109c26d83b50bba02b412381970b0d028e06280db04ea028c1cf80e48147053c06280db04ea0b6c0c480a301cb099c17080e48147003408d839507120e1405184390b9e113a051c2ef0145062627281d50a9100c61fc813f051600c20a7c04b04ea0c74167831b04ce0e140a783f9061e16c20a7c04b018a0df4096c0e709b9046e106854e81b7036c062804b05b600340c3811b025a07fc0c4814f0606039c27581a78c7200da0a7c04b01b604b4117869a828f1214196412d830e12140db823501be034418f8649049e19ec24d411b890a04b206dc04b023612140c380db025b1a9411a835d063e045e1e4844881b7012c08d814f030e09d4006812d076e040406d81170356170206dc379030e121400680c3046a036c06f819d093504b60a780eb018a00341cf814709a2012c00680c501d6046c0a7839f028e07441c28187090a0e5416d8209006e130c254833f0a3a04b4214829301e606b40d3800684130a74025811b030e1214006852308460a4c07981ad0af6069e0d383e90619069e0c3848507f20df42e8414789d61064272411b81d6031413a800d02360b84133839f0746051c0d381d509b9069e2a784190a91051e13c82ef07120e1413f411b818a03962aa85bb058e136a064c5bf0a8503160d2804a815700bc23540a384f211aa041c5bf0765012e27f80830d7e071c29480dd090a09d4006801d0d0203540c183ef01160cb404f82cf018a02cc17f807704ce07f41c4838b033a078200ec48501ba0034147828b065a0b3c30d804b01660bfc15080dd051e084c104801d0156054c30d86330c2e0d8c12780a28107020c26e40c3851e0844116828b07a60fe2060c2790d4a11b2041c1d709fd015e02b860f09ad015e0e381c909a501061db81ea80730bdc2aa402f885e10b41334009890211bc1b880090d3200bc2eb8266805f0024020846f06e2120401785f703ba0fe402381a700ae0af408d850f082e0d32017c443008200e414c802e80730a6401c846e80af094c2b24039862a132a004c46f049a00241e3846f0512011c14083bf04ce0c5402083c708de0024144804705020efc133844307c212042308405005e0ffc15f402f81920302004c3bf03de07d42378009075e00bc01c82670106159411f807d00ae143a01cc02f00120f8c22d83af078e0efc02081f503e611bc24082a7096e00f4133838d052a011c0618234805f11bc1b880410d2600241d7802e80130efc020869303ea07cc23783710902098401c8009005f09341254009890211bc1b881f303ea01041df8261060a00e41fd8233078e011c0f78659049a002412e802f05760234040809e801308ec13d800904b100e621084610886171c11b826704f6189c01c404188de0dc4240845f01ca05e402040e585e207cc0f480e5028e0cdc2bf40e588de0bc417382f306e2099c1df833709e2039415e852908de07bc0e1851e85e311bc006837103ea10c41268169040e0be20d3c1a70aa90956178851684970954125825c88e30b142aa446f8aa60b24006430586e618b20eec37103b906de0c383048287072c28b4079821e00b42ed8135011618740a181b68017136c07382c706da002c2aa406980d201e4003446384361172143c3b9089101b6011806d014909fe171846a840309fc11d825e83f70a1c02a41b3840206ca056c0ad03f50be605682f885fb02b417e41fd815a07f2040c0ad010100f6056803c807702b401d4039815a00e2054c0ad015102ae05680aa80ff02b403f41f783ee13ca172c2e509e501b603684f280f301e427940b3816613ca069c0d309e5079e0f384f283eb07d4279406380c613ca034c06909e501be03784f28453118c114431788c60c5a1e9c46307a50f4623183d088d711ac2b0446d88de158222ec46d0ac11126238856086230c442b0444788fa158210cc2190ac1085e10b8560844308842b04313862615821e6c3cd0ac1083e107856087930f242b043c1878215821e2c3c50ac1086e10d8560888311ec2b0442b88561582217c4490ac110b62238560861710b42b04279885e158205cc19f017108c61188278842b05ac2d541e5834a07920adc15b0615062610a818882770de409d411f86da047a14bc43908cd066e14b819a875316fc1d4441d884e107221fc1010a1905be0c3816e815f01ec057434788520d1a096c07b02590e86210858e8727109c1c9433787420cda05ac43501690fce0ea83f2880f0dec32643f38392149a1d4c5150c42070c27e41cd8a2207342934369801a1572184c3090ac10d8623b8560861b10a41a3819b05c2123a177c4790ac10b8e186856085b316a4159c655000d0ac620a864e84f3)))) (q (q (ReplayFast.packedGroup 6 0x111c2ac803109a6135c13c86a5011a13a42b884d503c60eac0f684d9087603842fd80210792015408c841304e60b7c1a384e081c3111c11a85f7062211241f2862904e503561e480e8811b03b41ce81cf09aa078c26c864b095900c627f8139018204942ac813f011a050c0708279006206540dd808b01aa1572070c5330d020354079831107ca03820a1c39d088e05ac29f84b107b20ee4074408d827e04e406e84470286073c11a81ed0a42035406781790119050e2ac80c101da04e40e781e703da144c21d854a827f04940a181388183049409c813f0182157a091c08b09de048c0cf81ba827f111c27d84d304f21a9406e813e8183049426e81390ab207ac0a381490182052e0a685208183052406e844702960b8c2248329029e03040628415085a06040b98183079e16220a7c53307820d420a5c0dd088e08ac171814b0ada05360c18680829700d4194414983d603742238397039e095406680c50a26059c245843b06220a1c22841478d4a09520a1c6a50a5104960e384fe821306c412a40a985d20632022c311050d00c622380dd0d4a08d413c812503fa0114225819d0b2600c40848087015104fe062848b0622022c2e980c08273150c0ea8139037e1afa09cc1c50a8504de1e2837307f104be142812f0acd03961b4855e806309e42258031043603940f0404b86c218fc171804b06520a0c2364031889600c2099c44106e20774136802e802b00542224131822603140bd85c503fa0c4422580c082271a9422385fb02260ac417180c0825f0004192412581aa07f40458592823709e422380d70d4a08d40c385c5062211b42248415085a056435740b183fe12840584117870e0e14239410f841e1172086c09508d9042618480c081ff07ac0f18452811b0c3c04685dd006503ce220844906220352074c2e3089103960a481b880f703e421481950d22165c087807b02e2053420581bc81c303740a34027888e03740138095046a061c2e28175026604c41888449096a0f3c34180c7885a11b2017c42b012a00bc06340db85c611b2067c18b088208d2063c3c508821172062c6a5088e08d2001c0030bde19f424b40b3880a0a6c0da40ad889a13d2051c14309b902762cf8089044d021616684dc80f703cc336406581ba1214000809b011e186c30b80e10066019431881610bee0a2c00e86a504620fdc13183d306d5019606e8485000203842fb80d5003a08c429d837f06b6185a031c6750ab1015613c822108b900862fd82170041012e171830b08d50106171830b0b2100c613c84628043121418f81170bf500460ca8668801f139c337400180020f741f1804b001a09d41c2800f006204dc0b180a307be0f8400883b703d601d410e8351004207da008c00d002201d41a885fb03da008630882fe8023109c09f8661014200843468040801f00041f1838507ba0ee4051804b04ea0b6c00684c1015a1a040ff800f078a036c14b85e5006d003e0b283d3027a009c04a4001809609d40068001001e02b402680a3001e003413a8001015a08ac062400f8002012c13a800d002200c4007848507da0152007c00d04ea012c00080310022003c330806303d60edc1bc868d092e196c02040638022012c0068275000200c400780558cc20d4403d400f801a09d4025800100620044007817f02ee0fac1db84270276196c263834b0d1a091c13382cf0bb901062638390806304041db80f88023000400780a3009609d40068075090a061c008832107f20de40204011809a061c242800d046a07ac1db837902021834018816100060492000c0a304ea00341328011098201d40f682ff0096028c0088075030e1214260839f00c600041c58387074609d4176819b007a001c0cc80f3006203a408683e9025e0d742fd80550c0e0cb2008c275009609941cf80a300c60e8c04283e707d60fa400880650002092403d808380ee10a404c85d10bd9019600680dd01050046051804b05b6003403280110d01025610c8217008d00460ff80dd065a004418180cb008e085c0d380da810b012c051839f00c60e8c1328275001a1ab424281870d0203741fc828b0416020c0fe80b3013e031c023821702c204dc07580db08321562041c1ed05fe01dc243407b8d861552039c5bf0cb901962df865d0a2d018e1be804d00ea018c00a404d86fa0a1424285ae802b00b42a8814b0af90006025807306fa099400780a3009609d4006824f00ca000400a8074800301d4000831f009a0bfc33d822707510196007824f00e60fac1f3800101460194068831f01ba025415b40658006028c02582350106049403d8003014604941cf8265009609d4006806481070e7c13280a3009609d4006816100f6019626081ed01fe0bfc032813480f700842bc813480e7000c00780a3009601cc242818707f219cc1908345024901ce0518073009501d61f9863d09b501ce1f9800d09ba0054031c0cf06460c842a34015804201cc05280750105003e051804b001a0dcc007848507da0c8c00a400f81ca0e8c132800f00960dcc0518275001a046c1f7832105160a1404e8015046a082c03d80070272130408481fd0d2a018c0428046827307b40cd82fe80f719cc08a8047018e191c26081ed01fe0bfc09f8065885201ec04c86a6802b02741f984dd00ca001c01080a5002a04fa032c0650112) (q (ReplayFast.packedGroup 6 0x952011c0130ab2008402481eb024e01340258397039e015412a8513003a124c25e84c30b06169c254806705c20ba413380730c02008c01f800680e7008402481eb0ab2004c02581cf009a049c1cb805504aa144c24984bd0b06169c26184a900ce0b8417482670b6a00fe19f819f004200240758129007e0d6408e4067809200742ac8397004207ac00982a7000e0cfc0cf8009087215641cb80dd025204ac1ac83db0866047413e81af09ee0c9a026c0550ab200840248067009a0e5c004843907aa004c093838303d6144c12a8493097a169c21a808f06a602e42da82d680cf073c0094049804207ac0248516809b07ac28540498026049c2b8401d80ce021c16b401389fe004c01080090ab2013400e802d009201cc21c80750c8a12f403c807701f2160405d821d09220d4c2db40798b7e145203ac049017901ce02480210b7602842a782eb07420a9c00380f100f206a4039404981ba154401680210012156402585b5010a0bd40858354803b1ab4010817b0456013400980090ab2012c1cb8055003a07ac28b81d109b2064424984bd098a055c2d381db040602dc058804907760dd431786ae803b0074260404d8d5a0024096809b0d3a004c2ac804b072e013428880550a26124c03d84bc80ab0084066404d825a026c0af404b804207cc2af401d804207aa009c01309fd0056147801d0d91004e2ae8021002a015400986710191004e03a8055004215740bf804d0b7e10a403b80f90106012c04c82a90026168409a800102a2024c1b94075834a015600a805500e901ee21c819307f901562ae812d06fa1374010804d039601ec28b404d8a8600562ae80e5009a015406e801480ab121401080cd013601540c7817f01ba08d40048485015210e401080a280ab008402a40a38282099c1d183fd097a00dc16d83290b16032c201840102ba08a2026c55d090a00840bf800901ca10e4096816f009a04bc1ca83b90606119426685850be502862a781f90a29027613b849a810b044417a405f84a20b1412d850280431564004805f0872008432283990b9d017e2af805f03de1ab202fc05f0a2e073c04281c305920b1412886ad01120374050809b013a1422050c2c903860b14356808901ba094429a809d877a0bac210832f0b8609a42c5405f8a2e073c05085bb0386017c051854480bf1564010805f0d5a054c04e405f839a13ec29a81e900be1492050c1d30141028e280852b01360272050c08d0d5a145c16082b9013b074426e408d8386145a037c4390cbe119c18183b90931017e24a84c100be1a82031c473022e0d940b183d080431564010839d08d20022027c1e3030e12141428459009a05bc0ec823500020f1c19580cb0451012e03b80990ca500ce364803280431ab4010803183de157a010c5170042012c072402f811e027a010c06300110036185842f062611b2004c009013a07ac0184009801a156401780090042028c1cc80ed0c96041a010c0a10abd00262ae800d001215641ce802f01da0274010842b006211041e2808d03da0b7432584528013157401080310012157a017c4ff0142028c010809d001a00bc24483750586095c19c824d05260c4c1a3820705f900be051855901420034017855d0732157c16e833c805f0274018802108820f141b9818704da0fe4017804f0c1601ba051c03103da0272050c0a301390236225810e8113140c04d852c80df0084018800d08820dcc1e28187026e09b4099863b05190086010862b0019008600680210d6d01460bc8234804301bc018800d0ab2022401081ef03c6071c0288535011a1492010c02109fd023616e849c811307b4018406f804200c400685fd0582095428d86a50a8218c404782930b721652023c6a504f212dc0678123008d00862ac800d006201bc046855d013a028c04480eb004210a403b809901420b62044c2c1073200b419f84a90986041c211856f0b6601dc04c808905b1028e0f78030813b012c006408d8ab200c4016809b030e11041be85570cc204f408580eb07920fd41ca8357067d01be01680d3009601bc052404b8bfa145a018c543001a1adc00682cb09ba1afc018800d005a0b042aa80770b6602642d4809c80631afc05185170382069429440218d66003609c8021001a18fc223808d00a5003609c8021088e18fc02981390ab200840188319042e13740f4853903e600342ae805900be1252018c0210c7e04e42238053004204e422386a5012a00c40f7844709ba0c2c171869700960bac0848636804300842af40538616036a010c0210272156402980ab022603140c380c10ab902ae02980210272111c055855d030e03541ae40ab80a6008409c84470ab202ac07480e101de17ec171844907720f34185846d086e19142b984bc81df014c0108139088e08d40b385c503fa0c4422483b90bd212c42c2867901fd03860bd81eb01c103a622381e30182038611a80dd0981030622381670b8a0c4422483b9096502ae1cb84470156059c0bd85c5062211240f383b90bd212c40f684a70b0a124c20780ef0a2502ae06b823480a70b8c09c809501be111c2f382e30272025406f84470ab215741cb830b00a609ac19682db04fa115c26281db07ae0ee4055408d888e00c404a4021804213fa02ac1eb0a2d00860eb802080630b8c35580e68043157c06081250272) (ReplayFast.packedGroup 6 0x4c401e40178022111c17186ab012a0034029842d04ce012c2ae401580220084260803d00c2005403780930b2a126c0c2827701be04a404280a1002d00560058061004200440118439004e010c03f8037097a145c2d381d10386005425c84d703fe0c0c21a80fb0c4a001c060801f014e0094100817b0076006a021c027087200442ae8285090a0264014c037097a169c01480018002010c0914029890a0c94197830301a217dc28283f8804f008c01082df0aa9008e0058011027e042403380210526032c09a812105b6009c01185a900d6050c01484ff008a0eec0828049040a05ac2a64049823a0d42022c13f03ae13a2011c023024e00f2011c0cb05b604d402a855d0046145a013c2930242042422382e306161aac1338095018d008e0e884d3001610e401b84bd0b4e127c0ff82670982020c05a80f500f9004600886b302660a4c0668027069e10d404785950045009e05f825480230084013804500220b0a023c19500c201e404e401180ea019c14980cb026a16a4035814300220b4c17e859704ea03c406a40458586009c14985a9026a01ac0a180290596135c0e384d2805301e408140278586009c010803d026a032c0338061005201f405e80250182007c13a825f030e0a42014c055016a03ec10986a5054a0c5a013c517059619da010c1ed0abe00a40108027038e054c294402782a614a400581f1008e157406b8049088e079c12a81c300da009c03085130d6a12b400384c5015217840ed827702ce171404a80450bd1012600581f1008e15740d981e70386144a023c22b027e1114142848505ca186427c402183da008201ac1c70a5100862af81d3005208ac28b84c103e2008401a84ff0016035c08d8439008e15741cd83bb0a6e17cc13e84bd0b4e1a2c2324021807a074427082ed0042044c0344047801601840b78485030e02dc0618234805307b4014402f80161a9404d804708820142014c0490582034c014804d00ae01c40174057839e146a027c0e70a3500a6069804d0362022402a806700e20aac206806d013e029420d85a5011600a434f8119097d013612a80bf0d89012e208840101750126160855503da00f408980488043044c03380550041012603481348043040415680a70b49002e00580e100421554359810705ed00f633f857109a900e6223842f06121a5c086402b80ba01cc0438614802f03d401e802b03f5003e35a8080801714a4092800b007201d4031802101d203bc03c80490156003c07b80ff0222001c00b8058801f0084031803900161554046807501de03a403c80ab04e2012c1338117001d012e0108555085610bc14c812f0166003a005c04f007201d403180210b76012c2aa800b058a02b42a280a30099002e2dd800a8097013c01c807500c6008406d852d00ae0b14295804b01b204f206dc04f024902b616280db0a89013607280f90099013e01c8063004216ec2aa82c5015a013c2a9804d011902b617d80ad0a89013e027855281cf073c281403984aa039c010803881cf02b407040b3885603a4171824d01660ad2024c42b079a0122025c04d009503860108482811b01d403c80ea80c70084359404d81d20384031404b886203a4070824d06be0392024c11501d90086024804d00960694010404d8042145c03b86b8809314a4092852900420124046402189ba039c02a80210396150c026804a8043008426e40b18162099a010c0210a2d039e26e85290042023203dc07b0ab9002607384de8007000c0044027804e00220a1c4c7001105061c88008816702cc00440ad815a0022005c00b001104860908008827f0fc4004413d8486002209dc2a3001104e60d08008826f15ac0044135848a0022099c2af001104be20e800882570cec00441298bfe002207ec0fd0011048e2cc8008823f101c004411d874e0022082c1050011044e19a8008821f10fc004405d80ba0022085c13b001104261b38008820f047c00441038b9a0022080c223001103fe32d800881f3056c00440f782da002207ac623001102fe05f800881e70e4c00440f18c860022077c36f001103b62d1800881d7115400440e986620022072c4e3001103861b6800881b705f400440d986d60022057c0af0011007e00f800881ab132400440cf8b1a0022066c5f90011032e309800881931a3400440c18cca002205ec349001102ee180800881730f2c00440b7873e0022058c3a5001102ae1a58008815303d400440a782060022051c0f7001102861a1800881330ddc004409384820022043c3b1001102161a0800881070ccc004407b86f2002203cc101001101d6213800880e7107c004406f84720022033c23d001101861bd800880ab1094004404d8012177c0f24049801201dc198842506de182432d82b28043002405380e6801300842dd8543009207ac28b800909ba026c025c1cf09fd01262dd8543004214a40f5808c807f13840e4852c80130b2c004402381b21722009c435032a0a3c14f81190755002600980090aa9005621c849f06ea01ba004c2fb0d5a00840f581d30d5a03742dd80150a2e0084004855900c210f40a281670302157412a85770785005635680210a160084356802303860052011c09b03e6142200ac1f30a69004e356803f0046008402481eb01ba004c0e78521029612140548014807f004c01081eb024e))) (q (q (ReplayFast.packedGroup 4 0x5c004805f0016000c242801700ea0004127807900f604ec0c3813904ce077c18382990b220d44007400980020022012c00b002e13fc07f807900ea00042ae807b0216050c06780770255008e171830b065209ac0b482fe80430004005824f0082077a00bc1d3002d007e24280dd0002023c0328032802f000c28b80170029006e1628088802f025c0e185ca802b000409640118b4e12ea007c40900b50036000855280071adc000c00103de00440078153000200440fa800f01ba00340014011802207bc0004011801e005404d801104a20a7428b81cf043d005600782c100990046160804e801f18ac26e84d1001b00041de802b00ba042405884a48003157c006800f02660044006800f0016000400a84ff0c0607aa00ac00b021e03f40b385308023004422380dd00420b8c185832904d600e417f400f801a004406e8021002a054c001c00b04aa018401685510006003a00ac29d0022054c0264001802215742228285090a0002006c023002a006c0108011088e155416f801703d60b1c17186ab012a00340298449082210b41dc8267042a047c269401b802a008c005801b0aba007c16381eb0c06134c0f1804709b206cc26b401f89c200fc0eb80470a05006e21c801100420a1424280990aaa0b7c01440158022005422380210982) (ReplayFast.packedGroup 3 0x412782c50aaa001c0088666800f1574005801b002e00340048195058a15540018001049e1a3c21a8293061e0c1c2d681210bee099c04880b7017202bc1c7800707ee0a2c009401b801610e400b800903d60004127801b0cce077c008c4bd00221a3a00dc00309d9003e00b800103de15a2004c529038e003c0058009088e005c00a84ff00f20324000824f03da07bc06e8022801f005400b84ff00f2000416080c90ac500260048031002d002601a8017001213fc03c80c90002003c00d852a801f002c00b81e3004a000400781b3034500260048001091a002c00b81e3001e06cc0e484d8801f07ac00b40098aba)) (q (ReplayFast.packedGroup 2 0x4007800d08e100060058003002e00240ca8001000e03cc04d80dd001a00443528279018a00bc0dc800502aa0e040a180e3028100460058009002e001c0f5809b09fe0044301855c8023001c00480030136007a006c003002e002403b80c9003a04dc0518018800f000c010800b002e00240f5800d0872) (ReplayFast.packedGroup 0 0x50002000c35e40058cae0002001c1a509ba0754000c543002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483658 : (runProg 5 (evenMask 217) (s2483658,get4 s2483658 0) p2483658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  intro h28 h33 h44 h58 h64 h94 h107 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u59 := (R u60 (R u44 (R u28 Z3062 28) 44) 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have good : Claims4 f s2483658 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1566,(R u121 Z2931 121),(R u65 Z21 65)⟩,⟨Z491,Z2049,Z3305,Z491⟩,⟨Z905,Z2381,Z3987,Z905⟩,⟨Z1222,(R Z2698 u124 124),Z1222,Z1222⟩⟩,⟨⟨Z181,Z1597,(R u121 Z2978 121),Z181⟩,⟨(R (R Z596 u92 92) u108 108),Z2150,Z3710,(R (R Z596 u92 92) u108 108)⟩,⟨(R Z964 u67 67),Z2476,Z4030,(R Z964 u67 67)⟩,⟨(R u121 Z1277 121),Z2781,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z320 71),Z1754,(R u121 Z3136 121),(R u71 Z320 71)⟩,⟨(R u71 Z742 71),(R u60 (R u44 Z2235 44) 60),Z3875,(R u71 Z742 71)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u53 53),Z2577,Z4064,(R (R (R Z1046 u5 5) u17 17) u53 53)⟩,⟨(R u28 Z1395 28),Z2834,(R u28 Z1395 28),(R u28 Z1395 28)⟩⟩,⟨⟨Z459,(R u101 Z1891 101),Z3205,Z459⟩,⟨Z808,Z2356,Z3951,Z808⟩,⟨(R u71 Z1172 71),Z2642,(R u33 Z4101 33),(R u71 Z1172 71)⟩,⟨Z1499,Z2888,Z1499,Z1499⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1580,(R u121 Z2935 121),(R u65 Z62 65)⟩,⟨(R u107 Z523 107),Z2056,Z3341,(R u107 Z523 107)⟩,⟨Z915,Z2411,Z3997,Z915⟩,⟨Z1227,(R u101 Z2734 101),Z1227,Z1227⟩⟩,⟨⟨Z185,Z1605,(R u121 Z2982 121),Z185⟩,⟨(R Z647 u69 69),(R Z2166 u108 108),Z3778,(R Z647 u69 69)⟩,⟨(R u28 Z972 28),(R Z2484 u108 108),(R u33 Z4036 33),(R u28 Z972 28)⟩,⟨Z1288,Z2790,Z1288,Z1288⟩⟩,⟨⟨(R u7 Z344 7),(R Z1761 u97 97),(R u121 Z3143 121),(R u7 Z344 7)⟩,⟨(R u71 Z749 71),(R u60 (R u44 Z2240 44) 60),Z3880,(R u71 Z749 71)⟩,⟨(R Z1072 u69 69),Z2590,Z4073,(R Z1072 u69 69)⟩,⟨(R u60 (R u28 Z1404 28) 60),Z2841,(R u60 (R u28 Z1404 28) 60),(R u60 (R u28 Z1404 28) 60)⟩⟩,⟨⟨Z473,(R u101 Z1932 101),(R (R Z3234 u59 59) u64 64),Z473⟩,⟨Z859,Z2366,Z3956,Z859⟩,⟨Z1186,Z2646,Z4112,Z1186⟩,⟨(R u94 Z1530 94),Z2897,(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1584,(R u121 Z2939 121),(R u65 Z66 65)⟩,⟨(R u107 Z535 107),(R Z2061 u103 103),Z3525,(R u107 Z535 107)⟩,⟨Z947,Z2418,Z4017,Z947⟩,⟨(R u57 Z1242 57),(R u101 Z2742 101),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R Z189 u67 67),(R u94 Z1636 94),(R u121 (R u107 Z3039 107) 121),(R Z189 u67 67)⟩,⟨Z696,(R u107 Z2211 107),Z3827,Z696⟩,⟨Z1008,(R u121 Z2516 121),Z4045,Z1008⟩,⟨Z1341,Z2796,Z1341,Z1341⟩⟩,⟨⟨(R u71 Z368 71),Z1818,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u71 Z368 71)⟩,⟨Z794,(R u101 Z2307 101),Z3939,Z794⟩,⟨Z1125,Z2594,Z4078,Z1125⟩,⟨(R u60 (R u28 Z1410 28) 60),(R Z2856 u103 103),(R u60 (R u28 Z1410 28) 60),(R u60 (R u28 Z1410 28) 60)⟩⟩,⟨⟨Z479,(R u101 Z1937 101),Z3261,Z479⟩,⟨Z891,Z2370,Z3963,Z891⟩,⟨Z1209,Z2679,Z4148,Z1209⟩,⟨(R u94 Z1540 94),Z2904,(R u94 Z1540 94),(R u94 Z1540 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1589,(R u121 Z2943 121),(R u65 Z71 65)⟩,⟨Z577,(R u121 (R u107 Z2102 107) 121),Z3589,Z577⟩,⟨Z954,Z2435,Z4022,Z954⟩,⟨(R u121 Z1270 121),Z2766,(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨(R Z294 u69 69),Z1750,(R u57 Z3106 57),(R Z294 u69 69)⟩,⟨(R u7 Z725 7),(R (R u107 Z2219 107) u108 108),Z3861,(R u7 Z725 7)⟩,⟨Z1019,(R u121 Z2529 121),(R u33 Z4051 33),Z1019⟩,⟨(R Z1389 u92 92),Z2806,(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R u65 Z418 65),Z1867,(R u94 Z3188 94),(R u65 Z418 65)⟩,⟨Z801,Z2325,Z3944,Z801⟩,⟨(R u71 Z1165 71),(R (R (R Z2619 u35 35) u52 52) u59 59),(R u33 Z4091 33),(R u71 Z1165 71)⟩,⟨Z1447,(R (R Z2881 u52 52) u64 64),Z1447,Z1447⟩⟩,⟨⟨Z484,(R u101 Z1941 101),Z3298,Z484⟩,⟨Z901,Z2377,Z3981,Z901⟩,⟨Z1217,Z2686,Z1217,Z1217⟩,⟨(R u94 Z1544 94),Z2910,(R u94 Z1544 94),(R u94 Z1544 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1568,(R u121 Z2932 121),(R u65 Z22 65)⟩,⟨Z492,Z2051,Z3306,Z492⟩,⟨Z906,Z2382,Z3990,Z906⟩,⟨Z1223,(R Z2699 u124 124),Z1223,Z1223⟩⟩,⟨⟨Z182,Z1598,(R u121 Z2979 121),Z182⟩,⟨(R (R Z597 u92 92) u108 108),Z2161,Z3757,(R (R Z597 u92 92) u108 108)⟩,⟨(R Z966 u67 67),Z2477,Z4032,(R Z966 u67 67)⟩,⟨(R u121 Z1279 121),Z2783,(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1755,(R u121 Z3137 121),(R u71 Z321 71)⟩,⟨(R u71 Z745 71),(R u44 Z2236 44),Z3876,(R u71 Z745 71)⟩,⟨Z1056,Z2587,(R u33 Z4065 33),Z1056⟩,⟨(R u60 (R u28 Z1398 28) 60),Z2836,(R u60 (R u28 Z1398 28) 60),(R u60 (R u28 Z1398 28) 60)⟩⟩,⟨⟨Z467,(R u101 Z1892 101),Z3211,Z467⟩,⟨(R u65 Z840 65),Z2358,Z3953,(R u65 Z840 65)⟩,⟨(R u71 Z1174 71),Z2643,Z4105,(R u71 Z1174 71)⟩,⟨(R u94 Z1527 94),Z2889,(R u94 Z1527 94),(R u94 Z1527 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1581,(R u121 Z2936 121),(R u65 Z63 65)⟩,⟨Z525,Z2057,Z3382,Z525⟩,⟨Z917,Z2412,Z3999,Z917⟩,⟨Z1228,(R u101 Z2736 101),Z1228,Z1228⟩⟩,⟨⟨Z186,Z1606,(R u121 Z3036 121),Z186⟩,⟨(R Z649 u69 69),(R Z2167 u108 108),Z3780,(R Z649 u69 69)⟩,⟨(R u28 Z981 28),Z2485,Z4038,(R u28 Z981 28)⟩,⟨(R (R Z1313 u30 30) u58 58),Z2791,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1763 u97 97),(R u121 Z3144 121),(R u71 Z365 71)⟩,⟨(R u71 Z751 71),(R u60 (R u44 Z2242 44) 60),Z3881,(R u71 Z751 71)⟩,⟨Z1076,Z2591,Z4074,Z1076⟩,⟨(R u28 Z1406 28),Z2845,(R u28 Z1406 28),(R u28 Z1406 28)⟩⟩,⟨⟨Z476,(R u101 Z1933 101),Z3258,Z476⟩,⟨Z864,Z2367,Z3958,Z864⟩,⟨Z1195,Z2674,Z4113,Z1195⟩,⟨(R u94 Z1537 94),Z2898,(R u94 Z1537 94),(R u94 Z1537 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1585,(R u121 Z2940 121),(R u65 Z68 65)⟩,⟨(R u107 Z538 107),(R u121 (R u107 Z2093 107) 121),Z3545,(R u107 Z538 107)⟩,⟨Z948,(R u107 Z2420 107),Z4018,Z948⟩,⟨(R u57 Z1248 57),Z2748,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R Z190 u67 67),(R u94 Z1646 94),(R u121 Z3040 121),(R Z190 u67 67)⟩,⟨(R u94 Z697 94),(R u107 Z2214 107),Z3829,(R u94 Z697 94)⟩,⟨Z1015,(R u121 Z2519 121),Z4046,Z1015⟩,⟨Z1378,Z2800,Z1378,Z1378⟩⟩,⟨⟨(R u71 Z369 71),Z1845,(R (R (R Z3181 u30 30) u58 58) u64 64),(R u71 Z369 71)⟩,⟨Z796,(R u101 Z2310 101),Z3940,Z796⟩,⟨(R u7 Z1145 7),(R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59),(R u33 Z4079 33),(R u7 Z1145 7)⟩,⟨(R u60 (R u28 Z1412 28) 60),(R Z2858 u103 103),(R u60 (R u28 Z1412 28) 60),(R u60 (R u28 Z1412 28) 60)⟩⟩,⟨⟨Z480,(R u101 Z1938 101),Z3262,Z480⟩,⟨Z892,Z2372,(R u33 Z3966 33),Z892⟩,⟨Z1210,Z2680,Z4149,Z1210⟩,⟨(R u94 Z1541 94),Z2906,(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩⟩,⟨⟨⟨Z87,Z1592,(R u121 Z2944 121),Z87⟩,⟨(R Z593 u92 92),(R u121 (R u107 Z2106 107) 121),Z3610,(R Z593 u92 92)⟩,⟨Z956,Z2463,Z4025,Z956⟩,⟨(R u121 Z1271 121),Z2768,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R Z297 u69 69),Z1751,(R u57 Z3112 57),(R Z297 u69 69)⟩,⟨(R u71 Z736 71),(R (R u107 Z2220 107) u108 108),Z3866,(R u71 Z736 71)⟩,⟨(R Z1020 u92 92),(R u121 Z2532 121),Z4053,(R Z1020 u92 92)⟩,⟨(R Z1390 u92 92),Z2811,(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨(R u65 Z424 65),(R Z1868 u108 108),(R u94 Z3193 94),(R u65 Z424 65)⟩,⟨Z802,Z2329,Z3945,Z802⟩,⟨(R u71 Z1167 71),Z2627,(R u33 Z4093 33),(R u71 Z1167 71)⟩,⟨(R Z1469 u30 30),(R (R Z2885 u52 52) u64 64),(R Z1469 u30 30),(R Z1469 u30 30)⟩⟩,⟨⟨Z486,Z1957,Z3299,Z486⟩,⟨Z902,Z2378,Z3982,Z902⟩,⟨Z1219,Z2689,Z1219,Z1219⟩,⟨(R u94 Z1550 94),Z2911,(R u94 Z1550 94),(R u94 Z1550 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1569,(R u121 Z2933 121),(R u65 Z31 65)⟩,⟨Z520,Z2054,Z3310,Z520⟩,⟨Z908,(R (R (R Z2404 u39 39) u43 43) u45 45),Z3992,Z908⟩,⟨Z1225,(R u101 Z2729 101),Z1225,Z1225⟩⟩,⟨⟨Z183,Z1600,(R u121 Z2980 121),Z183⟩,⟨(R (R Z598 u92 92) u108 108),(R Z2164 u108 108),Z3775,(R (R Z598 u92 92) u108 108)⟩,⟨(R Z969 u67 67),(R Z2482 u108 108),Z4034,(R Z969 u67 67)⟩,⟨(R u121 Z1280 121),Z2784,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z330 71),Z1758,(R u121 Z3138 121),(R u71 Z330 71)⟩,⟨(R u71 Z746 71),(R u60 (R u44 Z2237 44) 60),Z3877,(R u71 Z746 71)⟩,⟨Z1062,Z2588,Z4067,Z1062⟩,⟨(R u60 (R u28 Z1401 28) 60),Z2837,(R u60 (R u28 Z1401 28) 60),(R u60 (R u28 Z1401 28) 60)⟩⟩,⟨⟨Z469,(R u101 Z1901 101),(R (R Z3232 u59 59) u64 64),Z469⟩,⟨(R u65 Z849 65),Z2359,Z3954,(R u65 Z849 65)⟩,⟨(R u71 Z1175 71),Z2644,Z4107,(R u71 Z1175 71)⟩,⟨(R u94 Z1528 94),Z2895,(R u94 Z1528 94),(R u94 Z1528 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1582,(R u121 Z2937 121),(R u65 Z64 65)⟩,⟨(R u107 Z526 107),(R Z2059 u103 103),Z3386,(R u107 Z526 107)⟩,⟨Z944,(R u107 Z2414 107),Z4001,Z944⟩,⟨Z1231,(R u101 Z2738 101),Z1231,Z1231⟩⟩,⟨⟨Z187,(R u94 Z1634 94),(R u121 (R u107 Z3037 107) 121),Z187⟩,⟨Z652,Z2168,Z3784,Z652⟩,⟨Z999,(R Z2486 u108 108),Z4041,Z999⟩,⟨(R u94 Z1331 94),Z2792,(R u94 Z1331 94),(R u94 Z1331 94)⟩⟩,⟨⟨(R u71 Z366 71),(R u107 Z1799 107),Z3158,(R u71 Z366 71)⟩,⟨Z790,(R u60 (R u44 Z2243 44) 60),Z3882,Z790⟩,⟨(R u94 Z1104 94),Z2592,Z4075,(R u94 Z1104 94)⟩,⟨(R u60 (R u28 Z1407 28) 60),Z2850,(R u60 (R u28 Z1407 28) 60),(R u60 (R u28 Z1407 28) 60)⟩⟩,⟨⟨Z477,(R u101 Z1934 101),Z3259,Z477⟩,⟨Z877,Z2368,Z3959,Z877⟩,⟨Z1198,Z2676,Z4136,Z1198⟩,⟨(R u94 Z1538 94),Z2900,(R u94 Z1538 94),(R u94 Z1538 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1586,(R u121 Z2941 121),(R u65 Z69 65)⟩,⟨(R Z540 u67 67),(R u121 Z2096 121),Z3568,(R Z540 u67 67)⟩,⟨Z950,(R u107 Z2421 107),Z4019,Z950⟩,⟨(R u121 Z1265 121),Z2753,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z285,(R Z1657 u92 92),(R u121 (R u107 Z3041 107) 121),Z285⟩,⟨(R u94 Z698 94),(R (R u107 Z2217 107) u108 108),Z3830,(R u94 Z698 94)⟩,⟨(R Z1017 u92 92),(R u121 Z2523 121),Z4048,(R Z1017 u92 92)⟩,⟨Z1381,Z2803,Z1381,Z1381⟩⟩,⟨⟨Z386,(R Z1865 u108 108),(R (R Z3183 u30 30) u58 58),Z386⟩,⟨Z797,(R u101 Z2311 101),Z3942,Z797⟩,⟨(R u71 Z1161 71),(R (R (R Z2616 u49 49) u52 52) u59 59),(R u33 Z4085 33),(R u71 Z1161 71)⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2859,(R u60 (R u28 Z1413 28) 60),(R u60 (R u28 Z1413 28) 60)⟩⟩,⟨⟨Z481,(R u101 Z1939 101),Z3292,Z481⟩,⟨Z894,Z2374,Z3968,Z894⟩,⟨Z1213,Z2683,Z4152,Z1213⟩,⟨(R u94 Z1542 94),Z2907,(R u94 Z1542 94),(R u94 Z1542 94)⟩⟩⟩,⟨⟨⟨Z178,Z1594,(R u121 Z2945 121),Z178⟩,⟨(R Z594 u108 108),Z2117,Z3613,(R Z594 u108 108)⟩,⟨Z958,Z2464,Z4028,Z958⟩,⟨(R u121 Z1274 121),Z2771,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R Z298 u69 69),Z1752,(R u57 Z3118 57),(R Z298 u69 69)⟩,⟨(R u71 Z739 71),(R (R u107 Z2221 107) u108 108),Z3873,(R u71 Z739 71)⟩,⟨(R Z1021 u92 92),(R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58),Z4056,(R Z1021 u92 92)⟩,⟨(R Z1391 u92 92),Z2815,(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨Z436,(R Z1869 u108 108),(R u94 Z3203 94),Z436⟩,⟨Z803,Z2345,(R u33 Z3946 33),Z803⟩,⟨(R u71 Z1169 71),Z2630,(R u33 Z4095 33),(R u71 Z1169 71)⟩,⟨(R Z1470 u30 30),Z2886,(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩,⟨⟨Z487,Z2011,Z3300,Z487⟩,⟨Z903,Z2379,Z3984,Z903⟩,⟨Z1220,Z2692,Z1220,Z1220⟩,⟨(R u94 Z1551 94),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59),(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1574,(R u121 Z2934 121),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z522,Z2055,Z3339,Z522⟩,⟨Z910,(R u107 Z2409 107),Z3995,Z910⟩,⟨Z1226,(R u101 Z2732 101),Z1226,Z1226⟩⟩,⟨⟨Z184,Z1603,(R u121 Z2981 121),Z184⟩,⟨Z602,(R Z2165 u108 108),Z3776,Z602⟩,⟨Z970,(R Z2483 u108 108),Z4035,Z970⟩,⟨Z1282,Z2786,Z1282,Z1282⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1760 u97 97),(R u121 Z3142 121),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z748 71),(R u60 (R u44 Z2239 44) 60),Z3879,(R u71 Z748 71)⟩,⟨(R Z1070 u69 69),Z2589,Z4070,(R Z1070 u69 69)⟩,⟨(R u60 (R u28 Z1403 28) 60),Z2839,(R u60 (R u28 Z1403 28) 60),(R u60 (R u28 Z1403 28) 60)⟩⟩,⟨⟨Z470,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3233 u59 59) u64 64),Z470⟩,⟨(R u65 Z854 65),Z2361,Z3955,(R u65 Z854 65)⟩,⟨Z1182,Z2645,Z4110,Z1182⟩,⟨(R u94 Z1529 94),Z2896,(R u94 Z1529 94),(R u94 Z1529 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1583,(R u121 Z2938 121),(R u65 Z65 65)⟩,⟨(R u107 Z529 107),(R Z2060 u103 103),Z3390,(R u107 Z529 107)⟩,⟨Z945,(R u107 Z2415 107),(R u33 Z4003 33),Z945⟩,⟨(R u57 Z1239 57),(R u101 Z2740 101),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R Z188 u67 67),(R u94 Z1635 94),(R u121 Z3038 121),(R Z188 u67 67)⟩,⟨(R u94 Z694 94),(R Z2169 u108 108),Z3823,(R u94 Z694 94)⟩,⟨Z1006,(R Z2487 u108 108),Z4043,Z1006⟩,⟨(R Z1338 u92 92),Z2793,(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z3179 u58 58) u64 64),(R u71 Z367 71)⟩,⟨Z791,(R u101 Z2304 101),Z3886,Z791⟩,⟨(R u94 Z1120 94),Z2593,Z4077,(R u94 Z1120 94)⟩,⟨(R u60 (R u28 Z1409 28) 60),(R Z2855 u103 103),(R u60 (R u28 Z1409 28) 60),(R u60 (R u28 Z1409 28) 60)⟩⟩,⟨⟨Z478,(R u101 Z1936 101),Z3260,Z478⟩,⟨Z882,Z2369,Z3960,Z882⟩,⟨Z1203,Z2677,Z4138,Z1203⟩,⟨(R u94 Z1539 94),Z2901,(R u94 Z1539 94),(R u94 Z1539 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1588,(R u121 Z2942 121),(R u65 Z70 65)⟩,⟨Z546,(R u121 Z2100 121),Z3570,Z546⟩,⟨Z952,(R Z2432 u103 103),(R u33 Z4020 33),Z952⟩,⟨(R u121 Z1268 121),Z2764,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z287,Z1749,Z3105,Z287⟩,⟨(R u7 Z720 7),(R (R u107 Z2218 107) u108 108),Z3833,(R u7 Z720 7)⟩,⟨(R Z1018 u92 92),(R u121 Z2525 121),Z4049,(R Z1018 u92 92)⟩,⟨(R Z1388 u92 92),Z2804,(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R u65 Z415 65),(R Z1866 u108 108),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u65 Z415 65)⟩,⟨Z800,(R u101 Z2313 101),Z3943,Z800⟩,⟨(R u71 Z1163 71),(R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59),(R u33 Z4089 33),(R u71 Z1163 71)⟩,⟨(R u60 (R u28 Z1414 28) 60),(R (R Z2880 u52 52) u64 64),(R u60 (R u28 Z1414 28) 60),(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨Z482,(R u101 Z1940 101),Z3293,Z482⟩,⟨Z899,Z2376,Z3973,Z899⟩,⟨Z1215,Z2685,Z1215,Z1215⟩,⟨(R u94 Z1543 94),Z2909,(R u94 Z1543 94),(R u94 Z1543 94)⟩⟩⟩,⟨⟨⟨Z179,Z1595,(R u121 Z2977 121),Z179⟩,⟨(R (R Z595 u92 92) u108 108),(R (R (R Z2142 u34 34) u41 41) u58 58),Z3620,(R (R Z595 u92 92) u108 108)⟩,⟨Z961,Z2465,Z4029,Z961⟩,⟨(R u121 Z1276 121),Z2780,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1753,(R u121 Z3132 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z740 71),(R u107 Z2222 107),Z3874,(R u71 Z740 71)⟩,⟨(R Z1022 u92 92),(R (R (R Z2563 u49 49) u52 52) u58 58),Z4059,(R Z1022 u92 92)⟩,⟨(R Z1392 u92 92),Z2833,(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨Z440,(R Z1870 u108 108),(R u94 Z3204 94),Z440⟩,⟨Z804,Z2348,Z3948,Z804⟩,⟨(R u71 Z1171 71),Z2641,(R u33 Z4099 33),(R u71 Z1171 71)⟩,⟨(R u94 Z1475 94),Z2887,(R u94 Z1475 94),(R u94 Z1475 94)⟩⟩,⟨⟨Z489,Z2048,Z3304,Z489⟩,⟨Z904,Z2380,(R u33 Z3985 33),Z904⟩,⟨Z1221,(R Z2697 u124 124),Z1221,Z1221⟩,⟨Z1553,(R u121 Z2930 121),Z1553,Z1553⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2483658 ok2483658)
