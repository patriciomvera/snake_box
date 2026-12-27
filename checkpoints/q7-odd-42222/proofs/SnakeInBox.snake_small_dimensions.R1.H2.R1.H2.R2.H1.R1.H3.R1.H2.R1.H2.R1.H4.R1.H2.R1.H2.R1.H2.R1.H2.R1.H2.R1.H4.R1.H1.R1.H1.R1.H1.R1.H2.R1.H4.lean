import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456051843126) (lf 57349) (lf 57349)) (lf 55528894341157) (lf 1630279) (lf 3195139)) (node (node (lf 385041) (lf 16913268860) (lf 385041) (lf 385041)) (lf 95669055742114) (lf 48934106603593) (lf 3359031)) (node (lf 117110136348821) (lf 3691307031) (lf 59930430971973) (lf 3506553)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 68726792429613) (lf 98966515908636))) (node (node (node (lf 78582687194285503361908741) (lf 109964048269376) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905424130181) (lf 128107132035271) (lf 3178765)) (node (lf 3288604689) (lf 1433647) (lf 136903762043081) (lf 3227973)) (node (lf 118209782210711) (lf 136902151184567) (lf 127558852591782) (lf 11275395112)) (node (lf 1318945) (lf 106115691372719) (lf 13577299093589848621104) (lf 98967321215016))) (node (node (node (lf 1122439) (lf 13422420040) (lf 1122439) (lf 1122439)) (lf 127005875314855) (lf 5436448781) (lf 3424537)) (node (lf 1234000593027235859) (lf 1450033) (lf 68725718556749) (lf 3391829)) (node (lf 119307817394327) (lf 9150449853405433594008) (lf 8121032777) (lf 14362402902)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 991319) (lf 109962706092076))) (node (node (node (lf 110511187370117) (lf 117661971955796) (lf 110511187370117) (lf 110511187370117)) (lf 6789194545579406164104) (lf 51132995510293) (lf 3309863)) (node (lf 46732801187861) (lf 97318390276241) (lf 140202833862871) (lf 3244399)) (node (lf 10537361555) (lf 106115557187741) (lf 7449976939) (lf 100065759117336)) (node (lf 11476983971) (lf 565315) (lf 208915800236124) (lf 117659824472116)))) (node (node (node (node (lf 1106053) (lf 105565599039546) (lf 1106053) (lf 1106053)) (lf 88255274378863047984037892) (lf 126457260597382) (lf 3293443)) (node (node (lf 9961593105864873607174) (lf 138553766936676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11068532859376786292772) (lf 48934106505241) (lf 3522875)) (node (lf 30238247673875) (lf 855785096552431766) (lf 1603338648727093284) (lf 3375485)) (node (lf 2214846491) (lf 35738356244535) (lf 15906668716) (lf 10469531676))) (node (node (node (lf 10000375941) (lf 125357211287616) (lf 10000375941) (lf 10000375941)) (lf 8412526040113757855906) (lf 128107668906181) (lf 3162383)) (node (lf 11879456909) (lf 4228243495) (lf 123709622493337) (lf 3457353)) (node (lf 1253401) (lf 106115288703145) (lf 7047274597) (lf 12080701492)) (node (lf 35736342732825) (lf 140200686117023) (lf 2072825) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 125357748158536) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 6241755149) (lf 3522845)) (node (lf 84672462880915) (lf 35737416605737) (lf 15101305045) (lf 3359063)) (node (lf 6789122479188201341064) (lf 1531963) (lf 136904835916005) (lf 15301927012)) (node (lf 123705863938193) (lf 11806492703664705503264) (lf 712759) (lf 125355869110316))) (node (node (node (lf 110512261177481) (lf 136353669906516) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123400) (lf 1531274456545656852) (lf 3457321)) (node (lf 99516071190675) (lf 169328347742228) (lf 123710025212121) (lf 3408241)) (node (lf 1286173) (lf 139100906021045) (lf 7315742821) (lf 109961363914776)) (node (lf 29139809902627) (lf 55530505183301) (lf 140203773386943) (lf 136351522422836)))) (node (node (node (node (lf 1335431) (lf 116560715481146) (lf 1335431) (lf 1335431)) (lf 125905424130211) (lf 48933703852101) (lf 3416479)) (node (node (lf 1302663) (lf 17047535718) (lf 1302663) (lf 1302663)) (lf 103915728511141) (lf 66526426865689) (lf 3350935)) (node (lf 84023517546408279781031942) (lf 855785096552431766) (lf 1892455) (lf 3473789)) (node (lf 4228112407) (lf 35738356211743) (lf 140203773452463) (lf 117658213859356))) (node (node (node (lf 13221666949) (lf 17047224384) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 8560262142083443769480) (lf 3293455)) (node (lf 14026940553) (lf 12819243183) (lf 136904298930329) (lf 3244363)) (node (lf 10330573015638421454868) (lf 136901614280873) (lf 7047274569) (lf 12483354682)) (node (lf 10625612834976808796176) (lf 140200551866543) (lf 2072805) (lf 125355600674856))) (node (node (node (lf 40134926082057) (lf 17047289928) (lf 40134926082057) (lf 40134926082057)) (lf 10920688686960707141640) (lf 909391) (lf 3277089)) (node (lf 29139004465171) (lf 35737416572945) (lf 16980353181) (lf 3318163)) (node (lf 7969822190145161576584) (lf 172627285327898) (lf 136904835915945) (lf 16912449543)) (node (lf 123708011454617) (lf 106115691421857) (lf 1693423836756508760) (lf 17047060524))) (node (node (node (lf 1155085) (lf 125358687682646) (lf 1155085) (lf 1155085)) (lf 32438613270563) (lf 12617996333166656798742) (lf 3457325)) (node (lf 86321931657349) (lf 169328347742228) (lf 123709890896033) (lf 3228023)) (node (lf 10478164982626875818004) (lf 106115557138589) (lf 59930565189677) (lf 15033630744)) (node (lf 55528894275619) (lf 55531042086981) (lf 140203706269886) (lf 105565330604086)))) (node (node (node (node (lf 2483134469) (lf 126456320278586) (lf 2483134469) (lf 2483134469)) (lf 95119098552453) (lf 99135754527527676485877828) (lf 3514795)) (node (lf 2214731789) (lf 8707655931444491223180) (lf 119311441764505) (lf 3473729)) (node (lf 100615985504407) (lf 101717107974297) (lf 128108608413863) (lf 10200743943)) (node (lf 10671579287) (lf 106115691405495) (lf 8657936433) (lf 136349911810076))) (node (node (node (lf 73735) (lf 15301640259) (lf 73735) (lf 73735)) (lf 100616656707747) (lf 876623) (lf 3227927)) (node (lf 7674638256168252833928) (lf 16040452267) (lf 1810587) (lf 3178833)) (node (lf 88520954929301) (lf 136902151184537) (lf 7047258153) (lf 1105999)) (node (lf 123705863954589) (lf 7084410014100092207262) (lf 1876149) (lf 17047027752))) (node (node (node (lf 84122371432581) (lf 15301640271) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331913224) (lf 123709085524113) (lf 3227941)) (node (lf 46731190542357) (lf 97318524526761) (lf 192420910841886) (lf 3457381)) (node (lf 32437539397651) (lf 855787295844155546) (lf 136904835670185) (lf 85772107743256)) (node (lf 2885984291) (lf 869299194305118368) (lf 136904768684216) (lf 12080144436))) (node (node (node (lf 9887797112474236461060) (lf 17047404630) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736881380318601250) (lf 118761685827734) (lf 3424565)) (node (lf 117108257235077) (lf 12416622741) (lf 1013431976714698912) (lf 3408249)) (node (lf 121506572181645) (lf 139101174472861) (lf 8389501005) (lf 138548666662936)) (node (lf 29139809902597) (lf 125907571875973) (lf 8658067521) (lf 116560447045686))))) (node (node (node (node (node (lf 155655) (lf 136351656640566) (lf 155655) (lf 155655)) (lf 55528357404677) (lf 98531217821735768159698950) (lf 3227907)) (node (node (lf 647185) (lf 2080992) (lf 647185) (lf 647185)) (lf 102266259734699) (lf 66526426882133) (lf 3359035)) (node (lf 7822230218758660702340) (lf 1396149973036613654) (lf 59930162274341) (lf 3539321)) (node (lf 8117414157133615939732) (lf 9298023808194401697964) (lf 59930162339885) (lf 100066027552796))) (node (node (node (lf 10000343173) (lf 116561118134336) (lf 10000343173) (lf 10000343173)) (lf 99517413499013) (lf 119310502125705) (lf 3195149)) (node (lf 5436088337) (lf 4228259887) (lf 119311441666201) (lf 3211591)) (node (lf 6715326495144419672198) (lf 101717107875993) (lf 1071984270166769830) (lf 11543085063)) (node (lf 18144022470681) (lf 106115691372703) (lf 13577380159482921353264) (lf 100066832859176))) (node (node (node (lf 1237127) (lf 116561655005256) (lf 1237127) (lf 1237127)) (lf 100617059360931) (lf 6241755205) (lf 3473689)) (node (lf 10134659219) (lf 35737416622121) (lf 68725718556701) (lf 3424597)) (node (lf 101715094462601) (lf 9150418326558640242840) (lf 8121032745) (lf 1835015)) (node (lf 106113677893785) (lf 1441222253865320496) (lf 991287) (lf 116559775957036))) (node (node (node (lf 110512261111941) (lf 15034122324) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123428) (lf 1531274456747122756) (lf 3326247)) (node (lf 46732801122309) (lf 106114751766673) (lf 140202833862815) (lf 3285391)) (node (lf 12550643867) (lf 139101174472891) (lf 7449960491) (lf 102264782405656)) (node (lf 93469629776035) (lf 581699) (lf 208915598770268) (lf 15033860148)))) (node (node (node (node (lf 1204357) (lf 12482797626) (lf 1204357) (lf 1204357)) (lf 88255274414894044026257412) (lf 126458200121478) (lf 3318163)) (node (node (lf 1187975) (lf 17047519332) (lf 1187975) (lf 1187975)) (lf 11068532859376786292748) (lf 66526426882073) (lf 3277119)) (node (lf 47830433718291) (lf 104465954168998) (lf 1603340847750348836) (lf 3391869)) (node (lf 2214846487) (lf 35738356244527) (lf 1957999) (lf 109961632350236))) (node (node (node (lf 11074117765) (lf 126456722931776) (lf 11074117765) (lf 11074117765)) (lf 8412490009117514285188) (lf 7969930299079227113608) (lf 3211535)) (node (lf 14026940557) (lf 7449468967) (lf 119311307448473) (lf 3490121)) (node (lf 18143619768341) (lf 106115288703129) (lf 57731273498697) (lf 12214255623)) (node (lf 35736342732817) (lf 105015911309487) (lf 2040037) (lf 116559507521576))) (node (node (node (lf 22541666164741) (lf 126457259802696) (lf 22541666164741) (lf 22541666164741)) (lf 6715398561535624495238) (lf 663631) (lf 3178785)) (node (lf 1220629) (lf 26941055115281) (lf 16980386013) (lf 3244381)) (node (lf 7969714099905612644488) (lf 172627486793770) (lf 128108608659657) (lf 15435874311)) (node (lf 123708011454621) (lf 1441222253865205792) (lf 1684412238180040758) (lf 126455380754476))) (node (node (node (lf 110512261243017) (lf 138552693194836) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034107016) (lf 12544200349672429617172) (lf 3522857)) (node (lf 117108257235091) (lf 20669964324) (lf 123710025212113) (lf 3441009)) (node (lf 18143888236565) (lf 103916399599773) (lf 8389501035) (lf 10201194520)) (node (lf 55528088969251) (lf 55531042054213) (lf 17114710238) (lf 138550545711156)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 99517413499043) (lf 57729796874309) (lf 3449251)) (node (node (lf 1433735) (lf 138555109113976) (lf 1433735) (lf 1433735)) (lf 97318390243469) (lf 66526426767385) (lf 3375425)) (node (lf 87421443301523) (lf 104465886920854) (lf 7449927719) (lf 3506557)) (node (lf 10805829783) (lf 34638576148527) (lf 16040902830) (lf 15033663516))) (node (node (node (lf 13221798021) (lf 14227767363) (lf 13221798021) (lf 13221798021)) (lf 30239321546787) (lf 8560262142083443753096) (lf 3326223)) (node (lf 11879587985) (lf 16040468655) (lf 136903761928345) (lf 3260747)) (node (lf 10330573011789929414664) (lf 136901614280857) (lf 7047274537) (lf 12886007872)) (node (lf 10625612834976808763408) (lf 140200551866527) (lf 2072789) (lf 126455112319016))) (node (node (node (lf 79790579942186610048679940) (lf 14227767375) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10920940892388331929636) (lf 1712209) (lf 3326241)) (node (lf 46731190509587) (lf 4362477609) (lf 139103322218709) (lf 3514795)) (node (lf 7969822190145161560200) (lf 105015911211163) (lf 128108608430249) (lf 16912539772)) (node (lf 123708011454609) (lf 106115691389089) (lf 16712016089) (lf 100067638165556))) (node (node (node (lf 24740957921293) (lf 126458199326806) (lf 24740957921293) (lf 24740957921293)) (lf 58827831877675) (lf 119311441649815) (lf 3522861)) (node (lf 99516339658901) (lf 169328347742228) (lf 1013431976714764496) (lf 3252619)) (node (lf 10478164982626875768844) (lf 139101174472885) (lf 68726792478765) (lf 125354526933016)) (node (lf 29140078370853) (lf 55531042021381) (lf 140203706269886) (lf 12214362166)))) (node (node (node (node (lf 4630618117) (lf 136351925076026) (lf 4630618117) (lf 4630618117)) (lf 125905692598437) (lf 99135754527523827993837576) (lf 3547567)) (node (lf 2214731785) (lf 8707709976289488486540) (lf 123709622509769) (lf 3522881)) (node (lf 118208171548823) (lf 136901614297269) (lf 131407143297191) (lf 10201653272)) (node (lf 12819095703) (lf 106115691405487) (lf 7315529777) (lf 138548935098396))) (node (node (node (lf 188423) (lf 16643981379) (lf 188423) (lf 188423)) (lf 127004935774371) (lf 1486246156383649858) (lf 3277079)) (node (lf 1204243) (lf 12819226791) (lf 1826971) (lf 3211601)) (node (lf 101715094462613) (lf 136901614182553) (lf 66527500738633) (lf 14227767303)) (node (lf 106113677910169) (lf 9371810785588751483038) (lf 1745077) (lf 98967589650476))) (node (node (node (lf 92918464454789) (lf 16643981391) (lf 92918464454789) (lf 92918464454789)) (lf 92919941079177) (lf 14027391120) (lf 3309861)) (node (lf 29138736029701) (lf 106114751783085) (lf 15101321431) (lf 3506533)) (node (lf 102815008792731) (lf 103366643761306) (lf 1117020816129425608) (lf 92369177608216)) (node (lf 1306066984232058915) (lf 869299194305052832) (lf 2072701) (lf 109963242962996))) (node (node (node (lf 95117487743109) (lf 15302656100) (lf 95117487743109) (lf 95117487743109)) (lf 96218878664867) (lf 999917878962077846) (lf 3473717)) (node (lf 117110136316053) (lf 846777897163456660) (lf 1013431976446263456) (lf 3424633)) (node (lf 121508719730837) (lf 103915996946589) (lf 8389500973) (lf 17046896664)) (node (lf 55528894308389) (lf 125358554284229) (lf 8658034753) (lf 117659958689846))))) (node (node (node (node (node (lf 286727) (lf 138550679928886) (lf 286727) (lf 286727)) (lf 55528894275589) (lf 127008023060679) (lf 3252619)) (node (node (lf 647199) (lf 126459138850916) (lf 647199) (lf 647199)) (lf 102266259726498) (lf 48934106603545) (lf 3440955)) (node (lf 7822230220957683957892) (lf 105015777091735) (lf 1603340847951945796) (lf 3187075)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 68726792233005) (lf 102265050841116))) (node (node (node (lf 11074084997) (lf 117660629778496) (lf 11074084997) (lf 11074084997)) (lf 125906229502117) (lf 128106595147913) (lf 3244301)) (node (lf 9731940489) (lf 7449485359) (lf 136903762043033) (lf 3342663)) (node (lf 7895918115861830975622) (lf 136901614297257) (lf 130857387475110) (lf 11543830572)) (node (lf 35736342749213) (lf 140200686117047) (lf 13577380159482652917808) (lf 102265856147496))) (node (node (node (lf 1368199) (lf 117661166649416) (lf 1368199) (lf 1368199)) (lf 127005338427555) (lf 5167947789) (lf 3490073)) (node (lf 10403094675) (lf 3288719401) (lf 68725718491165) (lf 3473749)) (node (lf 119307280507017) (lf 9150449853405433495704) (lf 7047028777) (lf 1835143)) (node (lf 123705863938201) (lf 1441222253865320480) (lf 843863) (lf 117659287601196))) (node (node (node (lf 92919001391241) (lf 125358553464916) (lf 92919001391241) (lf 92919001391241)) (lf 8560081976655523119240) (lf 1531274456747122708) (lf 3408169)) (node (lf 83418980732527781374738436) (lf 106114751733905) (lf 17114587351) (lf 3309935)) (node (lf 12550660251) (lf 103916399665325) (lf 1630363545496281130) (lf 105563317338136)) (node (lf 1351717) (lf 1613893) (lf 1711438235534458972) (lf 125356405981236)))) (node (node (node (node (lf 1335429) (lf 109963645616186) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 1646665) (lf 3326211)) (node (node (lf 1302673) (lf 136354877866086) (lf 1302673) (lf 1302673)) (lf 11068532859376786243596) (lf 66526426865737) (lf 3309887)) (node (lf 47830836387863) (lf 104465954168982) (lf 13134568226422339960868) (lf 3416479)) (node (lf 4228128799) (lf 35738356244511) (lf 7449927727) (lf 10469629980))) (node (node (node (lf 13221601413) (lf 136352327729216) (lf 13221601413) (lf 13221601413)) (lf 8412526040113556504708) (lf 8560226109437932765320) (lf 3244303)) (node (lf 10805715081) (lf 7449600047) (lf 136904298930377) (lf 3162443)) (node (lf 18143619751945) (lf 136902151184565) (lf 57731273498665) (lf 12214919222)) (node (lf 35736342700049) (lf 105015911309471) (lf 2040021) (lf 117659019165736))) (node (node (node (lf 22541666230281) (lf 136352864600136) (lf 22541666230281) (lf 22541666230281)) (lf 8486285992611741450374) (lf 647239) (lf 3211553)) (node (lf 29138736029715) (lf 3288703017) (lf 15101304989) (lf 3277149)) (node (lf 7969822190145161576596) (lf 172627486793754) (lf 128108608659625) (lf 16643981319)) (node (lf 106113677861009) (lf 106115691421881) (lf 2039929) (lf 136350985551916))) (node (node (node (lf 7379382255801213173892) (lf 17047388244) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1400875) (lf 990910679573102740) (lf 3309867)) (node (lf 99516339626131) (lf 20669964308) (lf 123710025212065) (lf 3457393)) (node (lf 18143888236557) (lf 139100906021021) (lf 7315742765) (lf 116558433779736)) (node (lf 29140078338083) (lf 46734143692805) (lf 17114710206) (lf 17047126068)))) (node (node (node (node (lf 89070240841860) (lf 15033909306) (lf 89070240841860) (lf 89070240841860)) (lf 125905692565667) (lf 44535120437257) (lf 3482023)) (node (node (lf 95668115996806) (lf 17047683192) (lf 95668115996806) (lf 95668115996806)) (lf 6936768500368374268044) (lf 123709622509781) (lf 3408193)) (node (lf 100615582834835) (lf 106115288719541) (lf 131407277777095) (lf 3539325)) (node (lf 12819112095) (lf 34638576148511) (lf 17047609518) (lf 125354795368476))) (node (node (node (lf 7231862348606289805445) (lf 14362001475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724216359) (lf 647245) (lf 3358995)) (node (lf 14027071633) (lf 11745452199) (lf 9150562459341049888920) (lf 3293515)) (node (lf 10330573015638421454856) (lf 106115288604825) (lf 8121032805) (lf 1105987)) (node (lf 88521357631641) (lf 140200551833775) (lf 2072757) (lf 136350717116456))) (node (node (node (lf 79791760533807327459983364) (lf 14362001487) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10920940888539839889416) (lf 5436416017) (lf 3359011)) (node (lf 46732801122323) (lf 3288670225) (lf 123709890928797) (lf 3391845)) (node (lf 1269787) (lf 104466222637226) (lf 136904835899561) (lf 2080775)) (node (lf 1335331) (lf 7121298999747529801888) (lf 16712016057) (lf 102266661453876))) (node (node (node (lf 24740957888517) (lf 136353804124246) (lf 24740957888517) (lf 24740957888517)) (lf 58827831894059) (lf 122060287959238) (lf 3375413)) (node (lf 117108525703317) (lf 101716973625493) (lf 8302034753247350751392) (lf 3342711)) (node (lf 88521223397517) (lf 106115557073053) (lf 8389501029) (lf 126454038577176)) (node (lf 24741763391493) (lf 97926090784102505085681668) (lf 8658067577) (lf 109963377180726)))) (node (node (node (node (lf 2483200005) (lf 138550948364346) (lf 2483200005) (lf 2483200005)) (lf 99517145063557) (lf 99135754527527676485877768) (lf 3178761)) (node (lf 3288473609) (lf 8707709974640019669132) (lf 136904298930391) (lf 3547567)) (node (lf 118209782161559) (lf 106115288719529) (lf 130857454854342) (lf 10469212167)) (node (lf 14966579351) (lf 106115691405471) (lf 13577380159482921549904) (lf 17046929436))) (node (node (node (lf 319495) (lf 16912449603) (lf 319495) (lf 319495)) (lf 100617059377319) (lf 5436448837) (lf 3293463)) (node (lf 1812111379) (lf 16040452263) (lf 14899970202) (lf 3244369)) (node (lf 119307280507029) (lf 7084382990303170461848) (lf 66527500738601) (lf 14228185172)) (node (lf 123705863954585) (lf 1581121) (lf 1135043460841767092) (lf 100067101294636))) (node (node (node (lf 110510650499205) (lf 16912449615) (lf 110510650499205) (lf 110510650499205)) (lf 97318121824393) (lf 1744981) (lf 3211559)) (node (lf 46730922074117) (lf 106114751783081) (lf 17114603743) (lf 3539301)) (node (lf 10671595675) (lf 104466155389082) (lf 1049465172316979368) (lf 94568200896536)) (node (lf 11208532131) (lf 869299194036617376) (lf 1711438235534458972) (lf 12080242740))) (node (node (node (lf 95118293082253) (lf 15436873830) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 122060220711062) (lf 3506485)) (node (lf 99516339626117) (lf 1499191) (lf 1013430876934635680) (lf 3449251)) (node (lf 121508719730829) (lf 139100905971885) (lf 7315497005) (lf 92369446043676)) (node (lf 55528088969221) (lf 125357748953220) (lf 3162371) (lf 15033876534))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047142454) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88253503491431971867082756) (lf 117661167575174) (lf 3285391)) (node (node (lf 647215) (lf 136354743648356) (lf 647215) (lf 647215)) (lf 1417261) (lf 66526426882121) (lf 3473723)) (node (lf 1237015) (lf 105015642742935) (lf 1603340847951945764) (lf 3219847)) (node (lf 8117414157133615890572) (lf 1564735) (lf 16913375460) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 15033958464) (lf 13221568645) (lf 13221568645)) (lf 125905692565637) (lf 114912455598217) (lf 3326221)) (node (lf 10805715085) (lf 4228243499) (lf 123709622493385) (lf 3408201)) (node (lf 7896026205551422750854) (lf 136901614297241) (lf 1908841) (lf 12080021511)) (node (lf 35736342749209) (lf 140200686117039) (lf 13577380158383141290032) (lf 105564391079976))) (node (node (node (lf 1630343) (lf 15034024008) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 7315628109) (lf 3522841)) (node (lf 10403111059) (lf 4362477615) (lf 1567320846287601692) (lf 3490133)) (node (lf 119309428007061) (lf 9150449853405299277976) (lf 66527500509225) (lf 15301640199)) (node (lf 106113677893777) (lf 11806492703664705503264) (lf 843831) (lf 15033794604))) (node (node (node (lf 110511187435657) (lf 126458065109076) (lf 110511187435657) (lf 110511187435657)) (lf 8560118005452542083208) (lf 1531272257522401300) (lf 3424553)) (node (lf 86321931657363) (lf 1482805) (lf 17114587295) (lf 3342703)) (node (lf 12550627475) (lf 103916399665309) (lf 1941613) (lf 10201096216)) (node (lf 24741763391523) (lf 46734412161093) (lf 139104060407996) (lf 126455917625396)))) (node (node (node (node (lf 1204359) (lf 12482895930) (lf 1204359) (lf 1204359)) (lf 99517145063587) (lf 57729796874311) (lf 3350935)) (node (node (lf 1433745) (lf 138553901154406) (lf 1433745) (lf 1433745)) (lf 103915460059277) (lf 48933972287513) (lf 3326271)) (node (lf 84023517438318590189256710) (lf 101167352037526) (lf 1062977070777794724) (lf 3441021)) (node (lf 2080595991) (lf 35738356211759) (lf 13503516619794991923246) (lf 116558702215196))) (node (node (node (lf 11074183301) (lf 138551351017536) (lf 11074183301) (lf 11074183301)) (lf 8412526040113757855876) (lf 8560262138234951729288) (lf 3260687)) (node (lf 11879456905) (lf 11879702695) (lf 123709622395033) (lf 3195211)) (node (lf 48930482233353) (lf 101716973658265) (lf 8121032807) (lf 12482723847)) (node (lf 10625473221738958618640) (lf 140200551866551) (lf 2039989) (lf 15033761832))) (node (node (node (lf 40134926016521) (lf 138551887888456) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 778319) (lf 3244321)) (node (lf 46730922074131) (lf 4362477613) (lf 14832803997) (lf 3162463)) (node (lf 7969822186296669536392) (lf 1414164371814563866) (lf 136904835915977) (lf 16644104312)) (node (lf 123705863905425) (lf 106115691421873) (lf 8658034777) (lf 138550008840236))) (node (node (node (lf 7379454313395251101828) (lf 15034138710) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 32438747504683) (lf 1761367) (lf 3440941)) (node (lf 117108525670547) (lf 169328347742228) (lf 123709890961617) (lf 3482023)) (node (lf 15944730714125) (lf 106115557138605) (lf 68726792478821) (lf 117657945423896)) (node (lf 55528357404707) (lf 55530236715013) (lf 17114579134) (lf 102266795671606)))) (node (node (node (node (lf 1089541) (lf 125356808634426) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 57729259970569) (lf 3490053)) (node (node (lf 1187857) (lf 17047715964) (lf 1187857) (lf 1187857)) (lf 8707709976289488486564) (lf 119311441764553) (lf 3440961)) (node (lf 118207768879251) (lf 101717107974313) (lf 131407277777063) (lf 3383707)) (node (lf 14966595743) (lf 11732412989545260630046) (lf 7315726385) (lf 126454307012636))) (node (node (node (lf 1105927) (lf 1835075) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 876621) (lf 3178773)) (node (lf 14027202705) (lf 12819226795) (lf 1827037) (lf 3342667)) (node (lf 10330573015638421438472) (lf 136902151184553) (lf 7047258185) (lf 13422362631)) (node (lf 106113677910173) (lf 140200551833759) (lf 1876181) (lf 138549740404776))) (node (node (node (lf 79791760605864921497911300) (lf 1835087) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920940892388331929608) (lf 12396576851988690042896) (lf 3178789)) (node (lf 29139004497941) (lf 4362477585) (lf 139103322218653) (lf 3424613)) (node (lf 32437673631771) (lf 104466222637210) (lf 128108474212521) (lf 2080903)) (node (lf 2617548835) (lf 869299194305118384) (lf 16711884985) (lf 105565196386356))) (node (node (node (lf 42334217805837) (lf 138552827412566) (lf 42334217805837) (lf 42334217805837)) (lf 10994736874783114616866) (lf 122060287959190) (lf 3391797)) (node (lf 99516071190661) (lf 12416622757) (lf 1013431976714764448) (lf 3375481)) (node (lf 88521223348365) (lf 139101174472877) (lf 7315693613) (lf 136349643374616)) (node (lf 55528357437477) (lf 97926681079912863791333380) (lf 70926889590849) (lf 12214460470)))) (node (node (node (node (lf 4630814725) (lf 17047175226) (lf 4630814725) (lf 4630814725)) (lf 125906229469349) (lf 114912455614661) (lf 3227913)) (node (lf 5435957257) (lf 8707709976289488437388) (lf 123709622509721) (lf 3178821)) (node (lf 118209782145171) (lf 106115288719513) (lf 130857454854310) (lf 11274616839)) (node (lf 14966841503) (lf 140200686117051) (lf 13577380159482921549872) (lf 94569274638376))) (node (node (node (lf 581639) (lf 2080835) (lf 581639) (lf 581639)) (lf 127005338443943) (lf 6241787981) (lf 3408153)) (node (lf 1812127763) (lf 16040583343) (lf 1810525) (lf 3342673)) (node (lf 88520954929289) (lf 9150449853405433594024) (lf 57731139051561) (lf 14362001415)) (node (lf 123708011454623) (lf 35738356162593) (lf 991335) (lf 105564659515436))) (node (node (node (lf 92919001325701) (lf 2080847) (lf 92919001325701) (lf 92919001325701)) (lf 101716168335497) (lf 51133264076869) (lf 3227943)) (node (lf 46732801155093) (lf 106114751766697) (lf 15101321375) (lf 3359083)) (node (lf 102814874558611) (lf 106115557187765) (lf 1117020815994978472) (lf 98966247473176)) (node (lf 11476967587) (lf 869298094524989600) (lf 208915800236140) (lf 116560312827956))) (node (node (node (lf 95118293049477) (lf 16644833400) (lf 95118293049477) (lf 95118293049477)) (lf 102815948431523) (lf 1777753) (lf 3522869)) (node (lf 117108525670533) (lf 4228309031) (lf 1876069) (lf 3473785)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 68726792429645) (lf 94568469331996)) (node (lf 29140078338053) (lf 125358554259588) (lf 3187075) (lf 125356540198966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221244cc2cf0785 0x118a44dc5350a5e 0x203440b881107d6 0xdd40e583da913b) (w 0x7240dc8094913f 0x228e38686769143 0x1c3437c48a58df2 0x19e2454c70b114f)) (q (w 0x1bcc35848ab8c26 0x22b6003843b0c06 0x22be046808f0771 0x1a6a458c70d0d81) (w 0x1bbc36c469b8c36 0x141c45ac67b1167 0x1c3028602916f 0x1804383862a8c07))) (q (q (w 0x55c302c0070112 0x5c403a88b982b2 0x1bf434b417382e6 0x8aa45ec6fb1177) (w 0x1a0245fc00b0026 0x1c3438546818e2e 0xf14461c6951183 0xa6c0ef8284918b)) (q (w 0x186436341df853e 0x2326455870e918f 0xbaa465c5e305da 0x74c04a48cd83f6) (w 0x71c04a48cf837e 0x234e10082ea91a3 0x25246ac1f305d5 0x18ca0ddc1bb039a)))) (q (q (q (w 0x1a94319c0890c1e 0x18a4382861c91af 0x25202bc08900ae 0x130c2f0461d839e) (w 0x236e463867c91b3 0x18fa46ec7170e11 0x19fa33bc6770e1a 0x122c42248df8c36)) (q (w 0x238e15f859491c3 0x147a472c1a90795 0x1bf437d48e78a9a 0x23ae08a830c91d3) (w 0xf2a476c8c10dd1 0x66c09248ef9186 0x17ba478c30b061e 0x1c1c35748f3833a))) (q (q (w 0x23d6044843b0c56 0x17aa47bc4e10bd5 0x74443f48f989ba 0x12cc251887491f7) (w 0xccc19787b491fb 0x16d42dd886a8667 0xcac19787a691ff 0x12bc0e881509203)) (q (w 0x1b5e37e86d69207 0x2416146850b0cde 0x20b239ec73d0129 0x21fa483c33b066a) (w 0xcbc3f44909895e 0x3ac0a7490b8676 0x228c34a44ab8956 0x243e2028520921b))))) (q (q (q (q (w 0x11da488c8bd0791 0x130c2f2491389c2 0x245e1ff842e922b 0x1b52305c60b0c79) (w 0x2466374863d8e1a 0x1b5248dc2dd0129 0x1bbc33846d5914e 0x1922453c7110ce3)) (q (w 0x185433d46498c36 0xb7411e8268923b 0x248611c830e923f 0xac4491c1950129) (w 0x249e3698712924b 0x24a611e83a10621 0x1b1636c86ef0d89 0x14221cec39d0129))) (q (q (w 0x17b2495c2ef116a 0x1bbc388492d874a 0xa3445385de925f 0x24c625985d8914f) (w 0x24ce26185f90bc1 0x11e249ac8bd0795 0x65c2f74937880a 0x24ee12082669273)) (q (w 0x17043ba84050edd 0xedc186493d8b7e 0x1ecc20287ac927f 0xbca4a0c5bf0b82) (w 0x250e36c86150cf6 0xf2a4a2c4e108f5 0x8441334947921a 0x252e26e84f69293)))) (q (q (q (w 0x17624a6c27f052d 0x2524a7c4b30ab2 0xe641864951847a 0x9a40ee826a92a7) (w 0xe9c1d4809492ab 0x209a4acc3d912af 0x1704437495b838a 0x257e1c383c692bb)) (q (w 0x253a4b0c5b50ef1 0xebc186494f8676 0x25962da889292c7 0xe724b3c2d90129) (w 0x183c35b439d8736 0x25a613f835a8c1f 0x9824b5c4e109ed 0x56c04a496d841a))) (q (q (w 0x25c627085ee92df 0x25ce1d883b30129 0x65c0ca85ef1105 0x1b042334197837a) (w 0xf2c34a86118c22 0x70e0e1895a8d83 0xd5a4adc3ab06a9 0xe241a6497586ca)) (q (w 0x1abe357843a92ef 0xd5a4adc27d12b5 0x256c04a815b075a 0x25e613f835492b7) (w 0x11a24bdc2df12d9 0x186633e86190d8e 0x1c3c361c6fd0d85 0x1fa40fd888692fb)))))) (q (q (q (q (q (w 0x26062a385d092ff 0x14244c1c8b505d5 0x261e06f82ec930b 0x6d60e081b50129) (w 0x27e20d809f0831 0x177a4c4c6fd0e1d 0x2636178898b9192 0x263e2058553080d)) (q (w 0x10ea4c8c11d126d 0x252356c5ff0d5a 0x11d24c9c0b30566 0x124c3c58995880a) (w 0x47423b499788fe 0x11fc4cb87591333 0x266e1d285ee932f 0x265c2e885fb0f0e))) (q (q (w 0x1e5c3c8878309c2 0x1e742df85c10b86 0x90429049978f26 0x267e2978796933b) (w 0xf1246ec8dd0d05 0x46404a49a18342 0x269626d84749347 0x148412085c30f05)) (q (w 0x265c29385430efa 0x1e424cfc997133e 0x14bc3cb84050b82 0x1e2a297c997133e) (w 0x14be4cb852f0a82 0x85611382150029 0x3942fe87050c6d 0x22a42ef40e5800e)))) (q (q (q (w 0x18bc371868a8c6f 0x115a3c5c089072e 0x192c35c81af00a2 0xaa404486290bfe) (w 0x17fe051825304b2 0x734172833507b9 0x8a4006822e8f2f 0x8be1cc83568453)) (q (w 0xbca364c7170d91 0x229417548a981be 0x177c46183c2932f 0x98a4d3c389133f) (w 0xea446849a98a9a 0x23461ba83d707be 0x269a452c8a505d9 0xb3c2bd89ab8bf2))) (q (q (w 0x10142a58520935b 0x26c624985d0935f 0x18724d9c11d061d 0x100429241bd837a) (w 0x18762d284190b16 0x19e4309870f0bc5 0x22ee45d86408c27 0x41c1c381310782)) (q (w 0x19124dac30f0616 0x26e638089b78da6 0x4ca4ddc5d10262 0x14424989b11372) (w 0x10ec30386b29373 0x1ace45285d08c0f 0x9824dec2390615 0x37c233413f827e))))) (q (q (q (q (w 0x474191830c937f 0x270e2df88909383 0x4da4e2c3770bcd 0xc324e3c48f00a2) (w 0xfac23349c9823a 0x27362bb85069397 0x273e1f585370a19 0x19924e8c11d08f1)) (q (w 0x17ec2e849d38c7a 0x1ac6358843a93ab 0xc3a4ebc5c3100d 0x1bf433349d9823e) (w 0x24d649a85d08ccf 0x24d24edc2410615 0x1c1431449dd8bf6 0x19a235cc0890d72))) (q (q (w 0x18ac04446158c2a 0x277616789dc8c57 0x190230dc61b0c8d 0x15d42ef46418dfa) (w 0x191649386448c8f 0x141436cc92f0db1 0x2524efc5df125f 0x23c24f0c2e305b6)) (q (w 0x23b42d349e38472 0x222a4f3c5df13cb 0x25f423249e983f6 0x19a24f5c5e312fb) (w 0xfac2824669923a 0x27b6118830e923b 0x26924f7c1fb05dd 0x12b42ec49f1880a)))) (q (q (q (w 0x27d6035842e93e7 0x14124fbc4b30ab2 0xfac23389f98d8a 0xdc417d49fb8902) (w 0x27fe1c3831293fb 0x15d4500c6370ba1 0xaec4914a038a6a 0x11b2491c30f061a)) (q (w 0xbb2502c4d5094e 0xf2a33bc1370cee 0xc3245dc1351176 0x8c41894a078636) (w 0x7ec29c82589413 0x1ade35b843a9417 0x1192506c32905f5 0x28461768a0f91b6))) (q (q (w 0x201a509c49d08ed 0xbea50ac8790b92 0x171c4034a178662 0xc744944a199122) (w 0x187e379861e9253 0x1a350c6f30d41 0x61a2fec7050bfa 0x60a50dc07d0382)) (q (w 0x9fc0f14a1d82be 0x26264c485e0943f 0x288e1768a218cf2 0x12fc24880df141d) (w 0x252507c0df05da 0x9044d74a258e62 0xe9425b85ee944f 0x28ae2e187fc9453))))))) (q (q (q (q (q (q (w 0x17d42f04a2d9452 0x235433c86fd0e1e 0x28b65168826945f 0x28c611f85910a3d) (w 0x1bea519c6f90ba1 0x249c2f246fb9312 0xd841ab49278d8e 0x1dd4513876886c3)) (q (w 0x289e29a85069313 0x5ec02180410291 0xe9c1d48385012a 0xcd41ee83df073e) (w 0x28d403280b8946b 0xf7c1cf838502fa 0xb9c0e8833507ba 0x170c3f8417d8bb6))) (q (q (w 0x10c0208150946f 0x28e627d84e3012a 0x17ba51dc5c30e59 0x28e42748a3b12ae) (w 0xcd40be82e505ba 0x28b41438a3703a2 0x28ee2e1876082fb 0x2520beca0f02fa)) (q (w 0x1ac48180430236 0x13c451a845b05ba 0x5ec1c24903866a 0x1e5c1ef8153073e) (w 0xcd448182e500ca 0xbb2277c4ef09e2 0x170c3fd44f18196 0xb9c27789038b82)))) (q (q (q (w 0x28ec51b82870bb6 0x5f65168a0f02fa 0x2662277c11d02a1 0xedc04a499989c2) (w 0x127c4cc4a35876a 0x170451fc825147b 0x13ac2748a389483 0x1e5c1ee82dd0bde)) (q (w 0xc8c52081d1074a 0x246e172891a9483 0x17bc27684e307ba 0x1d9438d83a5063a) (w 0x28b4507817d1482 0x283c514876482fb 0xd74006828089db 0x30c1c284b9020a))) (q (q (w 0x2bc0a9815102f6 0x13ac27482b31472 0xf641ee85ef0bda 0x13a61d2831f03a2) (w 0xa1c22e85db05ce 0x1e9c25f8a2e89d7 0x5f451684ed09d6 0x8040f987b089d7)) (q (w 0x28a651787a289db 0x12fc0be84eb0b86 0x474278814c82fb 0x19fc2e18a29063e) (w 0x15ec2f287150d3a 0x12bc0e884bf0bea 0xe8c1d0809489d7 0xcd427881529453))))) (q (q (q (q (w 0x1a7433f84eb00d6 0x17d42bd85e50e2a 0x13ae25781d1097e 0x5f427585c110f1) (w 0x5f4507877b1062 0x13c6035815089d7 0x13ae0be84eb1105 0x1742507c19b0129)) (q (w 0x1c3437c88510a82 0x17d42bd85e50e16 0x28b42468850945b 0x5f60be84bf09d6) (w 0x522275c02f0209 0x4644a84a2d822a 0x143a4a8c30d0616 0x45c23b4a2f8436))) (q (q (w 0x1a7433f82ec9473 0xbbc33482529483 0x1b4c33e82ec9487 0xb6c1ed4a458d8e) (w 0xf7a523c957012a 0x1f40bf4a49866a 0x2936241886e9497 0x1dc2527c1fb0f91)) (q (w 0x255c4eb4a518922 0x29562c8809494a7 0x1b8c3174a578be6 0xb7c1a183d88c5f) (w 0x2966202847a8dc7 0x14bc52dc0e105d9 0x1c3434e86f90cfe 0x1c2e2f0870b0e2a)))) (q (q (q (w 0x1c36229858b0b49 0x192a52ec0e11445 0x211a52fc6290e0a 0x297c0444a61891a) (w 0x298e2c5859c94bf 0x299621d860f0ca5 0x12fc2668a5d0f05 0x288a533ca2b0b86)) (q (w 0x17d45334a6981be 0x29ae2e187bc94cf 0x220a4adc36b12b5 0x19c5144a6d874a) (w 0x70c18f83d502a2 0x29345288a61023a 0x150c3594a6188fe 0x1dc43d780df14df))) (q (q (w 0x29c62fa831d063e 0x299c5308a6d07ae 0x29863a2882706ea 0x29b63ad81fb0ee5) (w 0x6dc1ba8a7107b1 0x294418f83d894e3 0x25451481b714e2 0x1d1417182db06ea)) (q (w 0xb6e533882714c2 0x20c2530c06b02a5 0x133416d4a71946a 0x29ce18f83de85b7) (w 0x29d61d287571451 0xc2602180450611 0x178253bc11d08f5 0xaf42c9497d92fa)))))) (q (q (q (q (q (w 0x29ee27085f294f3 0xc4a53ec5f50e15 0xc3253fc043008a 0x12443b74a818242) (w 0xb6c53e4a838906 0x13a43e842db897e 0x176c22e82e70f8e 0x13a4534875c89d3)) (q (w 0xb6c3df85f5097e 0xa520bec17d14ce 0xb6e1b5818506a6 0xd5a274c2bf0129) (w 0x130c52e4a6782be 0x244a53ec78714bb 0x28fc4184a85893e 0x150c3d34a3f8b82))) (q (q (w 0x209c51f8a36950f 0x1e1c261870a9513 0x57c08141c38386 0xb6c0c38185005e) (w 0xdac04a82db80fa 0x1e9a1d5c3ab075a 0x150c14c88290436 0x1f413685670a02)) (q (w 0x28d41a585df137e 0x20c4341870f0d8e 0x19f438b86fd0da6 0xbb435986750cf2) (w 0x117417383ab1012 0x124451b873302fa 0xe1c544876501be 0x37c2618a228437)))) (q (q (q (w 0xd1c08f830c8533 0x20a42878a2f042a 0x26fc2b383e50a02 0x209438786c70bbe) (w 0x149c2e086fd0da6 0xbb435986790cfa 0xb9c14c87870436 0x124451b87330b9a)) (q (w 0x17d4544876501be 0x209c0e48a708437 0x1e1c10d8a370e66 0xeae54487650532) (w 0x17ca1d6c16306ad 0x209441584e10b22 0x17042df88a11062 0xa643c383ab104e))) (q (q (w 0x86c54487650e66 0x3140c3421b8bea 0xa4c1488215030a 0xf9428088290a1e) (w 0x1b1c2ef84670ace 0x19f437e86d30e1e 0x1acc17685270cf2 0x28fc3b2849101be)) (q (w 0x28dc399817d104e 0x70c10aca7d0436 0xa4605989248387 0x209c45082d9150d) (w 0x1d9424880df0d66 0x85410d87330386 0x275a0e1c5f514fa 0x1c5c3414215873e))))) (q (q (q (q (w 0xbb41a686750437 0x51c27b4299902a 0x55425d829907be 0x1f450d81850196) (w 0x51e10a838706ea 0x85621d860f0cc5 0x1c541a6869d0d11 0x294a14cc5e102aa)) (q (w 0xf6c0e1817d028e 0x25ea0a3c1c306ea 0x29cc0a343ab80ca 0xe720a3c1c306ea) (w 0x98216dc37505b6 0xa1414a439d80b6 0xb9c16d83da8c1f 0x70c1ba817d08ba))) (q (q (w 0x180400342db828e 0x1f40aa81848c03 0x1a0c1c38957069a 0x201c33a871707b6) (w 0x1d843f780df05da 0xdd40be82db0b86 0x183a33cc1470386 0x314081800d005e)) (q (w 0x28a403e8185030e 0xb6c1ed83750742 0xdd40be845d05ce 0x51e33c81470386) (w 0x18ec16dc62f0111 0x183e20289f48743 0x1d62317c4050a39 0xbb41ee80df063e)))) (q (q (q (w 0x1e0c3ce867f074a 0x14bc38185c30d3a 0xe941ee463b94ba 0x19fe22c80948cf3) (w 0x51e0e181470c75 0x70e2f8870d09f1 0xa0231dc95709c6 0x293443146838572)) (q (w 0x92e022824a8d13 0x48a126c0450499 0x10c09341238086 0x4960218124824f) (w 0x1ba036c04100d9 0xebc2f9406f8082 0x43e01d810e8d8f 0x115a088c03b0221))) (q (q (w 0xfc20144578896 0x14e01c80528807 0xfd202ac03900a9 0x113c26c43f587c2) (w 0x1366228858e889f 0x8da1fbc3e107ed 0xc7448f4237807a 0x1bf62a68a2e8b1f)) (q (w 0xeaa1b0c39906c1 0xe402b43ab866a 0x1c2e2fa8a0280af 0x17fa386c32312a1) (w 0x183400345ff8896 0x1e30480068c1b 0x222010c6170041 0x18a404446098c5a)))))))) (q (q (q (q (q (q (q (w 0x22631880888c2f 0x76a060c6350181 0x1ad421d41db8caa 0x159636f85648877) (w 0x172a314c6f50b95 0x1c5c06045cb8de2 0x76e38b81da8183 0x1aa22b2c7170ac9)) (q (w 0x1bbc376462d8dde 0x18d636986aa8c63 0x19ca010c6d30041 0x1a7433546558d3a) (w 0x19ce38286ce8cd7 0x188a30bc7050c2d 0x1c1c30046238e0e 0x1a7638386ae8c03))) (q (q (w 0x196231cc6f30c71 0x1bcc32f46598de6 0x172e37985ca8cbf 0x222003c6d1000d) (w 0x1b4421d40898da2 0x189e34886268877 0x198a329c6910ca5 0x1a4434746638d22)) (q (w 0x1836348860c8d1f 0xf8e22683e30805 0x52201c7350029 0xdc00a4691808e) (w 0x1aae39c80148d53 0x52357c7250029 0x1d5c00a46b58e42 0x1b463a480148d9f)))) (q (q (q (w 0x52369c7410029 0x1ccc00a46df8e52 0x1bbe39680148ddb 0x52378c74f0029) (w 0x1d1400a46f38e36 0x1c162a389b88deb 0x8222ffc18d0bfd 0x180c32b86b10afe)) (q (w 0x59c00a42098bfa 0x195e2ba87b082cf 0x1b3a383c05b0171 0xd8238bc9c3048e) (w 0xebc1ae436182c6 0x1dc424988468e4b 0x121c249876e8e6b 0x1ce447087688e73))) (q (q (w 0x1dec24988508e73 0x1fd424987608e8b 0x21bc245877091c3 0x24962c3829e923f) (w 0x18124a8c0650129 0x23d2201c4030d56 0x49a355c2c70ad6 0xd2a4dcc199018e)) (q (w 0x16a442749f584de 0x16bc3f54a03909a 0x235c1f14a238b52 0xb342d3444d889a) (w 0x20a41b987e491af 0x28be2b385770bce 0x190a51fc2c90785 0x15dc4e7462d8c5a))))) (q (q (q (q (w 0x293616983c28c87 0xbb2529c8a30d2a 0x294c1764a7181ae 0x207406f838914a7) (w 0x288c2d4886b0ef2 0x3f407686f094e7 0x2a1e2da87e894fb 0x294a545ca731126)) (q (w 0x206c1c48a8b01be 0x294e53988690eee 0xa32539c49d12d5 0xd32165c2cb00e6) (w 0x1cc03a82711172 0x19d410d828d0512 0x35c174867b0ce2 0x1d608480c080e7))) (q (q (w 0x306028854504b1 0x2562084c5670bcd 0xd0c174c3df05c6 0x1d3c1bb85b51173) (w 0x2a2e459850692b3 0x1fa429c88b711a9 0x16c42da888712fe 0x25643e685e70ace)) (q (w 0x16c44434a8d85fa 0x1cc548c577151f 0x235433a821b13ea 0xde43f4879903e6) (w 0x20ec1668a8d06e6 0x1f343bb885b0e9a 0x20b444a82fd12b2 0x23562da834280e7)))) (q (q (q (w 0x25c44acc5c910e9 0xe1c44a89f590fe 0x1ce52985a900e6 0x1ce03985a91035) (w 0x294e29f83eb0a11 0x29cc546c5c910ed 0x1cc44988971102 0x2a4e24e877080e7)) (q (w 0x164a54ac58b0b3d 0x18c454a42b38566 0x19e415985ec952f 0xaec12642b3874a) (w 0x2a6e0d487929533 0xe1c3f189710fd9 0x30c0924a9d8786 0x2a860fb8506953f))) (q (q (w 0x2052551c4dd0bdd 0x12b440a4aa5893a 0x251c1764aa7901a 0x6c2228078928f) (w 0x2a542f64aa9937e 0xec01c8132952b 0x293e0f98a4e9557 0xc4a556c90d0785)) (q (w 0xc3a557c231020e 0xe8c4f04ab188e6 0x1882559c3df07b2 0xa2403c82730d5a) (w 0x162c2f64ab5851a 0x2ae62cf8ab7870e 0x11d255dc90d05d5 0x85411b4abd8936)))))) (q (q (q (q (q (w 0x15a62b48506842b 0xbba062c0c50205 0x25fc29c8103916e 0x179c2b385b1110e) (w 0x273255fc7e901be 0x19ec45981f30a72 0x18c433d49cd85da 0x25fc29c82ef0b3e)) (q (w 0x179c2b385b1110e 0x2b061ed82c10fd2 0xddc3e689cd151d 0xe942f6858b1582) (w 0x21a406f8803112a 0xa324e6c7e90eee 0x21d42428aa91522 0x18ac0f989710c46))) (q (q (w 0xe1c1c587cd112a 0x2afc3cc83c30702 0x231c338869510fe 0x228c0d381ad0352) (w 0xbb44a3867d0cf6 0x1d344e6882d05a6 0x21a43f480df10b6 0x16a440d85b50eee)) (q (w 0x8c418549cd80e6 0x2a460fd85391486 0x2a44554c5ab1111 0x225c1d283dd0582) (w 0x2a463bc80df0642 0x115c2d2851309b1 0x15a4521850907e2 0x37c0fd85390182)))) (q (q (q (w 0x18cc35f86e71552 0x18c434a83c30716 0x69c0d686151166 0xbb44a3867b1146) (w 0x37c548882f05a6 0x21743a8886b0fd6 0x16bc402881d0ef2 0x15a60fd8a528a27)) (q (w 0x1cc4e685131125 0x144e1bb8ab280e7 0xbea4a3c56714c5 0x16a43da49cd8446) (w 0x1ce0398a438f6e 0xf0a531c1e704b1 0xf12548c2c30716 0x119a559c1a7071a))) (q (q (w 0x1b342634abf87c2 0x110c23346cd8c0e 0x7c12c444388ca 0x140c2cf401f8096) (w 0xb1415482ad04a6 0xb4c48885d08a07 0xb4c49a49118a86 0x10f42354ac18a86)) (q (w 0x2b0e2d3843f887e 0x24461c681a71221 0x2b1622584510b49 0x2b1e01d80390269) (w 0x4da564c12d04b1 0x2822565c04d035a 0x7ac2834a09870e 0x2b360fd850683d7))))) (q (q (q (q (w 0x2b3e16682d30f7d 0x2b463eb89ef1051 0x2b4e3f689ef1115 0xf7c1ed83a50685) (w 0x137427c4ad58582 0x1f8c56cc45315af 0x159c16989870b4e 0x2b762e487e095b7)) (q (w 0x2b7e3f187d309c2 0x7ec527874913c1 0xd0c1ef8adf05de 0x17b42f5892d0752) (w 0x167a3a4c70311be 0x2b443a4858b15aa 0x159c2d88ad315b6 0x1c0c46f85cd0bce))) (q (q (w 0x150c2e886ff0c62 0x1f823a4c5b50922 0xb4c54e8ad18b82 0x1c0c46f89870d36) (w 0x2a7624885430ba2 0xddc3dd8a2f1541 0x16c43f28a9d0fae 0x237c2da8749130e)) (q (w 0x174437c863d0e06 0xf7a3a4c4910a86 0x24b44ab83430152 0x2b642ce4a2f8bda) (w 0x2b6c3eb8a2f0b16 0x1ca42f381870ace 0x7dc5644a2f8fc6 0x1f5c56787bb126a)))) (q (q (q (w 0x1f9451783790702 0x16d43f687810b62 0x1d2406580df01b2 0x1c0c46f866b0b9a) (w 0x150c2e886ff0c62 0x126c4b547498922 0x95408389ec945f 0x27b60d4893484ab)) (q (w 0x2a0a3a4c74900e5 0x2a7623f8a5112d6 0x16d43af8a6d05d5 0x16c43b94ac989fe) (w 0x174438188df1592 0x1d243bd8a9d0a86 0x4bc2e8474980e6 0x1a5437c8a0b0796))) (q (q (w 0xbac33d88a30c2a 0x1f7a564c1fb05a6 0x1f7c0fd88b705d6 0x159c2d888ff10ca) (w 0x13844304ad38bce 0x277423f848b09ee 0x1f0c3c781a910c6 0xdcc1be837f1046)) (q (w 0x2b242d8886493bb 0x218c4b888609593 0x1acc3fc848b074a 0xde43c780d70b86) (w 0x27743ef8ac91046 0x150c3b68ad310da 0x115a3a4c0730e92 0x169c15586b98d72))))))) (q (q (q (q (q (q (w 0x16fc26c49dd8b3e 0x2b2615580890dca 0xc54569c3a50619 0xc541d2830a95ab) (w 0xa2c0fa807895b3 0x10dc2b682730512 0x15f45614437859a 0x2abe55782568adb)) (q (w 0x18cc458856d0d6d 0x10dc37c86ff0c62 0x2a4448886170c42 0x27b449a81ad0d36) (w 0x17443818655059a 0xfc44ee44378922 0x94c12c850d009a 0xb342bb81f70182))) (q (q (w 0x15b611b82568183 0x2b0e12c81d704ad 0x95a56dc5b91111 0x213c2b080511592) (w 0x114c24d85a50b4e 0x220427084f909ee 0x21743a885c110ee 0x244437f86310cd6)) (q (w 0x1c0c30d8acb05a6 0x158644b84910ba2 0x217441e8751086d 0x1de42b0881c886f) (w 0x13dc24d845a8ac3 0x1f444084e109f2 0x21743a880c10f9e 0x18c437c863d0cd6)))) (q (q (q (w 0x27b43cd89110dfe 0x170443b889705a6 0x222424885d10e06 0x158406581870b72) (w 0x1c0c46f89870fd6 0xb4c4f6879b0ba2 0x3063bc881d0922 0x3740968a630c05)) (q (w 0x6b43048437019e 0xdec54883cb0f9e 0xb4c4f6879b0182 0x217441e87511222) (w 0x261c3f5866b0d36 0x174438188df103a 0x1822060c7790922 0x3044354437835a))) (q (q (w 0x70a060c0730e92 0x1bfc318888109c2 0x170443b84910ba2 0x70e2e18805074a) (w 0xf7418a89870fd5 0x158416081c28ac3 0x237c2e18805074a 0x70e24885d10e06)) (q (w 0xf622b0c63b148d 0x225a31dc3a5062a 0x20bc3bc886b0386 0x150c03987490182) (w 0x16d43d040c180e6 0x1edc3d5875b130e 0x12442e8870311be 0x25c20e1c7ab0eb6))))) (q (q (q (q (w 0x16c43d84749874a 0x1cc3db81c30a6a 0x1d1c47a40738182 0x23d2060c8591072) (w 0x82a0e1caab157e 0xf40eb86090cb2 0x374096825704b2 0x15e42b58ac50386)) (q (w 0x18c454885df0af6 0x19ac30d88b11182 0x1be437f81ad0d36 0x1c2c48889350e06) (w 0x75e16984910ba2 0x1d4626085790bb9 0xa4e4fe829307a9 0x1e4c07680fd0de9))) (q (q (w 0x1a7c1fb8466907b 0x12c2488abf0d5a 0xdc41b7877e9223 0x291e249884293db) (w 0x1f418a8a290525 0x298e0d683ca8527 0x16e44454aab85a2 0x1f4414981869593)) (q (w 0xa4e4eb87570f3a 0x237c4c381d70fad 0x2b7e24885d10e06 0x36c570c1e90c01) (w 0xbb4175862b019a 0x237c5488ab31556 0x111c4564ab38d36 0x177c06680db03d2)))) (q (q (q (w 0x230417682eb0bc2 0x111e38186f911be 0x11640908a3514ad 0x24f427084f508f6) (w 0x1da43bd87610eea 0x294454185c30b7e 0x1c6c2e8847f091a 0xfcc0fe85088e37)) (q (w 0x295e02883f6927b 0x1ac2571c1550305 0x177c0394ae58ad6 0x12442e886f91182) (w 0x2ba62dc882895cf 0x75e17381d70aea 0x124409b89c71221 0x1cc0eb8ae69223))) (q (q (w 0x2b9e2dc879483af 0x1f22575c5b90181 0x62c4e34aed8b72 0x23042ef4aef8e0a) (w 0x2bce2488a0095e3 0x1a7c0d88aef07ed 0x1a7435689110c9a 0x2162577c491157e)) (q (w 0x62c0994af58b72 0x2444577804b0362 0x124455f869d0c9a 0x6c60c4834c8317) (w 0x62e248818b08cd 0x964105801f08cd 0x196c02682d51586 0x130c57a843b0316)))))) (q (q (q (q (q (w 0x1c0c30d866b05ce 0x15ec2ba856b077a 0x1be44588abf0af2 0x23042f084910ba2) (w 0x62e24885d10df2 0xa4c31d85b90ffd 0x3644f680cb0b86 0x62e2ba857b0316)) (q (w 0x82e15582a504a5 0x1cc0eb818b15e5 0x13dc270886c8317 0x122c43181d790c2) (w 0xe1c4b8429388fe 0xb562dc8864854b 0xa4c500863b8aea 0x1dca0c5c0730316))) (q (q (w 0xf12488c70b0b72 0x1dea0d8c38d0362 0x24463b68911153a 0x158616082e30ac1) (w 0x62e039818b1221 0x174423f848b03ad 0x208c55988630e06 0x1cec41988530fbe)) (q (w 0x158444f41d795be 0xdd43f688b9074a 0x18c42e6857b0f76 0x1e0439485df0dfe) (w 0x1be446087e311b2 0x174438188df130e 0x1cc0c581d70922 0x15862b585de83af)))) (q (q (q (w 0x111e37c84471182 0x1cec22382930ba1 0x75c3ef88531066 0x2b920ebc18b00e6) (w 0x38c0f484c10c06 0xbac2f085df01aa 0x1be446f88c105da 0x1dac3af871b0e06)) (q (w 0x75c3b687670e32 0x207a0c5c0730316 0xd1417d41d789ba 0x1d8c57988108527) (w 0x205a223c18b00e6 0x111c2dc856b8aea 0x1f52223c18b00e6 0x1c0c46f8447130e))) (q (q (w 0x20443b184910ba2 0x1014437418b8316 0xe1c2f84447908e 0x1c3c36184628e37) (w 0x227e24d89f09067 0x22e62c285730d6d 0x18220c5c5430315 0x1f9a488c3950726)) (q (w 0x5c24f6c7db0a9e 0x11920d1c1570346 0xb4c4724a9d890a 0x2ace242846691cb) (w 0xba256fc11f126d 0xaf412542e986de 0x2a82125c5210a3a 0xc84186451d8b02))))) (q (q (q (q (w 0x177c46482ea95df 0x2bce2ba81fb1193 0x2bd62ef88ed0b39 0x2bde45987110bbd) (w 0x207a57cc51d0b02 0x1c3c2ef4afb89c2 0x7ec4c588a895fb 0x23b42cf48a98aea)) (q (w 0x2bfe47785e491db 0x1812580c4e108e9 0xc3a086c10d0216 0x15c45504b038632) (w 0xc3412489a2960b 0xc7c51489a38616 0x252e264894a960f 0x13dc27e84e30cfd))) (q (q (w 0x24ae0fd892a8cff 0x10aa584c5c71009 0x12745804b0b87ca 0xad40f08280961b) (w 0xaec15e85ec856b 0xf144868986961f 0x2c463188698921b 0x5440a781c10209)) (q (w 0x2c56264846c9627 0x204a4f1c31713c5 0x37c4954b1792e2 0x2c6629385069257) (w 0x2c6e28286c508c5 0x2c762f582bf0b25 0xf7a58fc4dd0bde 0x2c8e0e38b2185ca)))) (q (q (q (w 0x167a592c3b50b25 0x188403c4b278aee 0x27841eb46178c2e 0x2cae12383129653) (w 0x109621281cd02a1 0x13f42f681a112bd 0x114c40f85e5097e 0x1bac2cf85a70b16)) (q (w 0x257e2fc86970e1e 0x7ec596c5af0fa9 0x149c4af86d70a0e 0x99a4afc4ad05a6) (w 0x99a597c0270066 0x177a598c023005e 0x16342d246ab8d56 0x7ec129458d8a66))) (q (q (w 0x2cd61698b338a72 0x7ec57bcaf70a19 0x2ce62e28818966f 0x153c59c4b3b8aa2) (w 0x1b6c463889d167b 0x2cec3d281fb1632 0x11742d4881d0aea 0x22762d588170bb2)) (q (w 0x1e140e581d709ed 0x12fc2d4881d0986 0x75e4048815113a 0x75c2408b3d1019) (w 0x25c440a41d78bb2 0x75c409881f074a 0x2c0440941d79012 0x205440f8b3b0f0b))))))))) (q (q (q (q (q (q (q (q (w 0x176439885590812 0x15744af8814913b 0x20742ba889d0f4a 0x16ac40b85d90b52) (w 0xfac59b489d83ae 0x1e9440685750bf2 0x75c44e85510a9e 0x176429385ab102e)) (q (w 0x205a0ebc5a9103a 0x17e4454489d8b56 0x1d8c2d588171153 0xc8419387a51012) (w 0x16a440e81d7064a 0x257e1f5892a83af 0x2c665598aa51025 0xfac40984a11019))) (q (q (w 0x2cf62a8899c966f 0x1d8c4af87a51672 0x204c20388150962 0x14dc20681d70e62) (w 0x75c55381d7154a 0x27964f285e483af 0x2ca20ebc1d71139 0x2a960e381b71452)) (q (w 0x2b32553c5ad1021 0x228c1754acd8aea 0x3341764b298cca 0x2a9a59cc62b0c02) (w 0x145c18541d783ae 0x2cb259fc3a5125a 0x237c46641d783ae 0x7ec4e78b418dba)))) (q (q (q (w 0x16bc3ea85751687 0x16ac40b85ad1022 0x14325a2c5a9103a 0x22c42314b478aea) (w 0x2d2e2a885d89693 0x16a440e85550ad5 0x2cec20487848ad7 0x205425885d90aa2)) (q (w 0x207c19d840d0e62 0x1e163b18b450f4a 0x1d8c3c2894f1019 0x153c2e388189677) (w 0x75c3f783390bb2 0x1d8c3c2880d0966 0x16ac57988168f0b 0x20742fc85af0faa))) (q (q (w 0x1e943c288090b52 0xe1c1e147859676 0x33c06e86009677 0x2b325a6c133168b) (w 0x37c44e89ef116a 0x2a9c3c285a9103a 0x48a299c533165a 0x11d4009889d833a)) (q (w 0x2d3e20289370496 0x15a4406854f0942 0x37c4f7867b1166 0x16ac40887d5102e) (w 0x4a440985ad0b5e 0x20643c281d7049e 0x75c3f785c90a66 0x8d411986048a67))))) (q (q (q (q (w 0x15a619b85d8846b 0x15ac2ac891d1019 0x205c29987a50a4e 0x66c27445558aaa) (w 0x17bc2f58477115e 0x1724409849d09c2 0xef40eb87ef0e62 0x15cc2ef44e9902a)) (q (w 0x14cc2aa87a48ad7 0x172459b88168aab 0x15542ec8b190b56 0x19f433d88c71166) (w 0xcdc3c280df130e 0x13a440485330f4a 0x2cb455381d70fde 0x57425e41d7903e))) (q (q (w 0x20344d8876282bb 0x11d423b8405023a 0x174423f881509c2 0x170c3f785c11026) (w 0x13a60eb881b103e 0xf641eb89391325 0x6dc04a4533874a 0x7ec28641b7838e)) (q (w 0x180406882ec838f 0x20422aac1f1040a 0x17ec40d45738b66 0x12342b9473183ae) (w 0x15ce0eb881b126a 0x204c3f78a3d103d 0x75c40d85c10b86 0x904191830a8f0b)))) (q (q (q (w 0x22be3c28762902f 0x205439885730352 0x15ce0eb881b0a76 0x23042ef856f0411) (w 0x203c06884e90df2 0x8140f8872f1016 0x8260fd82010e62 0x290438189b1115d)) (q (w 0x20542b9881d0412 0x1cc40eb881b0a76 0x1d8c3c288148413 0x13a60eb881b1362) (w 0x15ce1e2810713fd 0x182240ec8a509d1 0x205c3f7839105ae 0xe1c3b1872f101e))) (q (q (w 0x229640c87a50546 0x6940d582c70c55 0x180c30088a5078a 0x1a6c40e80d101ae) (w 0x1cc410484e90e06 0x1cbc405880f1032 0x75c40d880d0a76 0x3460fd820503e2)) (q (w 0x8260eb85bf1035 0x342274c65f0c11 0x2bec23b40d18412 0x1d8c2e187ef023a) (w 0x11fc24384931026 0x75c40d880d102a 0x75c4ea881a8cbf 0x1cc646f82ea8e5f)))))) (q (q (q (q (q (w 0x14ec32f89970e5d 0x3440eb881b101a 0x54c0c9814e81a3 0xc8c08c81508cbf) (w 0x6ac16b83ca9017 0x203e2028b00901b 0x206c2e08813103e 0x206406884a703ae)) (q (w 0x228c17642098412 0x82440a481d8d2a 0x2296191893a8413 0x204c3f784051339) (w 0x75c40d85c10b86 0x207a457c0d10aa6 0x170c3f7811d128a 0x20544098763080a))) (q (q (w 0x1cbc23f84830922 0x7ec17988a30df2 0x206c45787a50a7a 0x204407080d103ae) (w 0x16fc40c40d18412 0x3460eb881b01a2 0x8262c883a70bd9 0xfd236ac6d50a0d)) (q (w 0x207a1fac5fd0d3e 0x170c40987ef0e92 0x20540eb881b0b82 0x12aa068c0d11012) (w 0x46418844ab822a 0xb7451480950bfb 0x177a397c33505ca 0xaec0f1456f8ade)))) (q (q (q (w 0x108c20347ef856e 0x84434885209013 0x35c3b648198442 0xb8411648af81c2) (w 0x99c134800b0026 0xc3c239880911e2 0x2542ec8473808e 0xafc023830f0336)) (q (w 0x16ac4ce830b0a3e 0x20262a882410b5e 0x24ee13180af04cd 0x12cc14884eb02a5) (w 0x474032840704d2 0x25449d8809022a 0xc2c02382bf0336 0x16bc4ce851f061e))) (q (q (w 0x20262a882410b5a 0x21ec4a2c53f12bd 0x265e28c840892bf 0x27be0a6802302a1) (w 0x9d635882750c11 0x9aa092c1990249 0x16bc3ef419980d2 0xdec17d49ff8b5a)) (q (w 0x2bee2948506954f 0x1f0a580c39907ad 0x1f1258cc823059e 0x285a596c825059e) (w 0x3b43ca4a17843a 0xf945594b378da2 0x2d4e261897c96a3 0x364261892708c9))))) (q (q (q (q (w 0x15a6256856896ab 0x15a250bc0fd142d 0x87436745698ab2 0x15a44414b57841e) (w 0x2cf4211826896b3 0x108e2ac85d90482 0x9aa239c24108e5 0x4925adc0630442)) (q (w 0x9041874125818e 0x18c1fc842c96bb 0x2d7e10c826a80c7 0xc2a5b0c2e100b6) (w 0xc3a5b1c23d076a 0x17825b2c043008a 0x23cc49f4b679182 0x17aa479c095146a))) (q (q (w 0x8041784b698a2a 0x2db649785e296d7 0x2bea5b7c3870bdd 0x250e2bb82011286) (w 0x27aa592cb250bd5 0x6da5b8c4c301b2 0x2dce1ef83d7074e 0x2cda5bac3af0bd9)) (q (w 0x101a59bc79501fa 0x2cf412080471562 0xc3c0cd830a9563 0xfa41f788ac96ef) (w 0x2de646085e4915b 0xf5c1ec82dd036d 0x8042bb8afa96f7 0x28a4540809496fb)))) (q (q (q (w 0x23c036858e96ff 0x101e023840680db 0x98a478cb6511e1 0x8f416e806d004a) (w 0x1534290406d8b1e 0x2dec5918a288b1f 0x243e2a9890e9647 0x8641ce4b818482)) (q (w 0x2e0e1cc830a873b 0x163a0ccc2e50331 0x2842d14b858482 0x14ac28340a18146) (w 0xfbc1028508970f 0x1940938150840b 0x1b642f143ef811a 0x107431681349713))) (q (q (w 0x2d265a486a68c5b 0x10220ebc1d71035 0x11c2054409808e 0x206e023898e8817) (w 0x275a4c7c045132d 0xfc22647178e2e 0x11361928808807f 0x18a404c55716b5)) (q (w 0x14ac48e40638aae 0xe76170839c8a57 0x163248ec3b71271 0xc7403642c5858a) (w 0x16362a6881880db 0x248a40cc4a31321 0x4c4f1492396ca 0xfd61f083f49273))))))) (q (q (q (q (q (q (w 0x100a4c8c31d1645 0xec08644038d52 0x8d601e8234821b 0x22b2354c3751549) (w 0x14e428148ad87c2 0x265e56289dc8a07 0x148a355c2d70d55 0x1d2291c045008e)) (q (w 0x4449c4075819e 0x277604785929273 0x1aaa4cbc03d132d 0x83450f46ab8bf2) (w 0x297e52f81ae93c7 0x2a96270849f09ed 0x180a591c31f0619 0x17625adc1f903d2))) (q (q (w 0xc942118ab19562 0x2e2e2708a388847 0x138427d80b112ad 0x2bc5074b8d8082) (w 0x1041ef83d90562 0x8a41fd80348563 0x283e13e82948453 0x2db2309c61305e1)) (q (w 0x17625c7c58107d6 0x26025c8c3390962 0x12342334b93891a 0x9ec14a4b9587d6) (w 0x2b5e2668ad6972f 0x2b5a1acc39b06b1 0x2dcc1ec8957016e 0x1ff4403872d0396)))) (q (q (q (w 0x150c36b85068737 0x17445bc86f895af 0x2e6606f846496e7 0x58e1b5816312d1) (w 0x12ce25284b3080d 0x25a629c85451091 0x2e6e4b485370f61 0x1e825cec2d30f5d)) (q (w 0x153c2054b9f85a6 0x13d25d0c4330856 0x15d44494ba389aa 0x29325d3c887174b) (w 0x8ec4f14ba9917a 0x2eae06f877693c7 0x2e0a5d6c3271365 0x4ec1854b838642))) (q (q (w 0x10ca595c2471656 0x2d1a5d7c4ad0a9e 0x7f629c81fd07e6 0x1dca5a3c1a10791) (w 0x101a5d8c86501be 0x260a5d9c4ad093a 0x2df65be89838402 0x283223ec10708f9)) (q (w 0x187c3044a0d842e 0x12fc0c1405580aa 0x2ede08a830e976b 0x118a039c1a100e5) (w 0x249e1f58575124e 0x177a274c4e9046d 0x13142f24bb98af6 0x196c10344c58af2))))) (q (q (q (q (w 0xe241e14007800e 0x2eee2fd82cf0cb7 0x2ef629589190b39 0x2ac25dfc3eb137d) (w 0x18e40884ab1864a 0x21344d788868c73 0xf2a5e0c88d10ea 0x2ca412c4abb9576)) (q (w 0x2f0e24e89f09653 0x2a862bb85391541 0x221c5e2c5390a0d 0x2f1e2f385b10ace) (w 0x2114430894510e1 0x185412a81329793 0xbbc33e867b136e 0x2f2e46d898684ab))) (q (q (w 0x7ec29c85750205 0x15442a787a88207 0x2efc1f589f8979b 0x1ec42478b9b0cae) (w 0x27e63d587a90f6e 0x2f3e05880b704d1 0x2efa5e8c48f1731 0x8c2364bd391b6)) (q (w 0x8e10c8265004e 0x9e2478bd3130d 0x1e4a5e9c3e508d9 0x20125eac4cb09a2) (w 0x37c0814a8d951a 0x1e8c3ff87f917af 0x2f6e27285ee97b3 0x12e60bf84b9030d)))) (q (q (q (w 0x20925eec9711101 0x20aa5efc7f10b92 0x21ea5f0c7f10b8e 0x227423a4be395e6) (w 0x13b4527879e913b 0x293e1c38aa289db 0x1ff25f2c5c5111d 0x1fea5f3c86f0b92)) (q (w 0x2f9443b4be98b8a 0x20042e4887297cb 0x2fa62e38be897d7 0x2fb643885c51109) (w 0x2fbe43e85c510dd 0x2fc63d985c50f59 0x13844b883051425 0x1ffc2e4887097e7))) (q (q (w 0x1fd42e4884497eb 0x169455b83c297ef 0x19ec45586310d2e 0x2fc45798bec97f3) (w 0x17e45f14bfb8bf2 0x21125fec7af17c7 0x1e8a425c84b0b8a 0x1e9c3d683210b92)) (q (w 0x20a41908bf497ff 0x19ec2cc8a8a9803 0x16660fd82eb1652 0x1662545c4e116d1) (w 0x1714415459980a2 0x2fa45f54b69904a 0x2fae272847497d3 0x300e44285c70ffd)))))) (q (q (q (q (q (w 0x25c2602c5c70f45 0x95a592c4e1164a 0x1ab4154869f14ae 0x26fc55f81c3003e) (w 0x277451a401f81be 0x11c27089710bd6 0x212c4a28bec8387 0x2efe2478bbe957f)) (q (w 0x301e3fc85c710cd 0x2bca584cb09111d 0x166643288430b32 0x30260d084bf12d5) (w 0x302e25084ad17dd 0x303643385c510c1 0x7a607c5f915e5 0x158425681a712d2))) (q (q (w 0x216443d83cb0786 0x185408182d30bf2 0x22ac38786970cf6 0x26dc56588c70886) (w 0x37c23f89870cfa 0x12842568be69823 0x21f42e387fc9827 0x305e2e58608982b)) (q (w 0x224460cc5c510f1 0x218c26b878e9837 0x218c5df887a983b 0x303455f8bf0983f) (w 0x2f346078848957f 0x307a5e6c54f109e 0x2fb25e5c8631796 0x24b260fcc0d004e)))) (q (q (q (w 0x251443645338a66 0x210a610c7b91116 0x308e424884f17ae 0x20bc4118bd71051) (w 0x309e5ec8a8c984b 0x30a6444894510d5 0x30ae43085c90ff1 0x222c616cbd710d9)) (q (w 0x16ac2d488970f72 0x30945ff4c2f8b5a 0x30ce1d78aa29863 0x209c3d78be31101) (w 0x2a8a5f1c5ab0b52 0x2ebc61ac459146a 0x24ac59483e50092 0x213c29c82d303f6))) (q (q (w 0x1d4c444886b1852 0x24ae2d685ab0b52 0x18ac53f82a10cfd 0x1a741c3818d0342) (w 0x2b2c52683cb0ac2 0x1a5c38784bf0982 0x19f44558a21136e 0x216441c82ed090a)) (q (w 0x1d1c5d8886510e2 0x4a42fc8af305a6 0x24ac150c5ad0b56 0x19a412b4a218bae) (w 0x16641188051130e 0x25a429082d31846 0x16a44958a21080e 0x19a62ea85ad0b56))))) (q (q (q (q (w 0x195c2fc898b130d 0x16a433487ab0f6e 0xb9c19e85ad0b56 0x30c46178be30252) (w 0x19a62d685ab0b52 0x172408180df10c1 0x2a342d685ab184e 0xc845ff8c010b52)) (q (w 0x40e2d58669077a 0x218c44088a910f5 0x19a62d685ab0b52 0x30a44278bcd13e5) (w 0x22a62d685ab0b52 0x29342b081a7003d 0x149c5e689c71596 0x231c30a86970e1e))) (q (q (w 0x22ac26085d9136e 0x2844608867d0cf6 0x21c442c82ed090a 0x303c2fc8bb110ca) (w 0x16ac2d4812905a6 0x153c4f9492b8b5a 0x19a449588a89317 0x27cc3d748a98206)) (q (w 0x22a4495c9f90a9e 0x40c2d685ab0b52 0x271e61287a69153 0x16a42d685ab1152) (w 0x28862d488809153 0x28844318bd710f5 0x13b253fc5ad0b56 0x9541ee84e313c2)))) (q (q (q (w 0xe9406f88cf0bde 0x12245ec859916ca 0x308c2e48c2900a2 0x29fc4c58bc912d2) (w 0x16ac45482090b5a 0x24ac0818c2f0b52 0x16b42d585a90206 0x9562fc86468207)) (q (w 0x13b64c388ab0e1e 0x22a65ef8bf51856 0x16a41928337151a 0x24ae08185ad0b56) (w 0x285459e8bb31105 0x40c2a8892b0bb2 0x23cc2398b3c94ff 0x17643a98a8d08e7))) (q (q (w 0x2d942394baf8aa2 0x22a4239c5510bb2 0xb9c53f8a31175e 0x16b42d585a90252) (w 0x22a649581030aa2 0x108c4c883cf0615 0x1d5c50a844d0482 0x2efc5fb44238aa2)) (q (w 0x261c33e88c71826 0x28c42398bf51856 0x24ac2ec88a90846 0x4a417381030aa2) (w 0x220a081c5ad0b56 0x108e61088511786 0x16b42d585a9138d 0x108c5f98be29153)))))))) (q (q (q (q (q (q (q (w 0x16ac09482e7067a 0x214219ec1030b5a 0x30a4427492b9842 0x302443d49c78f6e) (w 0x251424786771422 0x308c028859901be 0x24ac4fc89690b33 0xcf41908b4f138e)) (q (w 0x4a408185d70baa 0xcf62d485ab0b5a 0x40c2d685ab0845 0x19a633487ae8847) (w 0x27e233bca8b1619 0x149c2a789c70b32 0x16b42d585a90bb2 0xcf6211833d0206))) (q (q (w 0x27e4611895f10c5 0x12842d485ab0b5a 0xcf6081833d093a 0x222c43684ed1061) (w 0x16b42d585a9112e 0x97c00589168847 0x148423a819d0246 0x213a091c405126e)) (q (w 0x16a4444886b004e 0x211a12fc5ad0b56 0x16662d685ab1796 0x114c34d89a109f5) (w 0x17e429b8af50e2a 0x2194421857504aa 0x69c16380c09257 0xf141e187510ac2)))) (q (q (q (w 0x1a5c38785f904aa 0x16ac49589871156 0x208212fc25f0b5a 0x97c4118829004e) (w 0x66c2c58095012e 0xe1c0238a130bd6 0x16644b88b0d09c2 0xc9409184231462)) (q (w 0x40c19e85510bae 0x97e09485ab0b5a 0x97e12f8b4b0679 0x24ae250849d0b31) (w 0x176212fc25f0206 0x97c19b85511256 0x2c32081c103067a 0x2f9458488810386))) (q (q (w 0x2fc212fc1030b52 0x19a40818be90542 0x277404a425f84be 0x284c2f5819b057e) (w 0x2c3427080470543 0x40c334825f12e2 0x2f9212fc8a90846 0x102423a433d97f6)) (q (w 0x19a424e84e104be 0x16ac2d488a9067a 0x11e212fc4230206 0x2afa334c043008e) (w 0x22a608185ad0b56 0x2fa419289f317dd 0x24ae12f85590206 0x2c244afc3250bb1))))) (q (q (q (q (w 0x97c2ac81030b52 0x300a4d0c92b0942 0x17641928c0709da 0x156408185ad0b56) (w 0x24ac250825f104e 0x1384150425f9342 0x19a4081825f12e2 0x97e49584a10846)) (q (w 0x1662150c10317dd 0x307c42544ed84be 0x108c276892b961a 0x97c20485ad0b56) (w 0x9c428425f8206 0x21b46178b590847 0x97c2d685ab1116 0x2c241d28bdc89db))) (q (q (w 0x13b408185a917ca 0x2f5c3d749a184be 0x16b42d5886310f6 0x2f5c5f849c79342) (w 0x16b42d58c0d17da 0x17aa4d0c9a10206 0x25c4270895713ba 0x40c4e389a10cd2)) (q (w 0x40c605825f09da 0x1ece60287b29343 0x10244548b0d138d 0x22a627681031342) (w 0x15a42ec84a10541 0x97c45483370ab2 0x1024495859904bf 0x16b42d584ed04be)))) (q (q (q (w 0x150c2e841038206 0x21e444f89c284bf 0xa8608188950b82 0x124406f85fb14dd) (w 0x1666081889509db 0x237c17585b713d1 0x225c2fb89810e06 0x4a43a288310b66)) (q (w 0xa844288103112a 0x166443642a19106 0xa8641887b90542 0x25742ccc10310fd) (w 0x24ae2028bea9153 0x17dc57949a1892e 0x16cc440887b138f 0x1ebc41385b70b32))) (q (q (w 0x200c1808b3493d3 0x13b43d743018f6a 0x27a42cc882710c6 0x4c44da830089db) (w 0x2f1c1c087990352 0x2a8459987cd0462 0x26dc094834705a6 0x231c5cc84bf0c2a)) (q (w 0xbbc33d88b30cfa 0x221c2d9886901be 0x20b417385b112fe 0xf02180c1030f6a) (w 0x18541698a0b025e 0xbbc45586970cf6 0x121443a8971070e 0x16cc43480df0602)))))) (q (q (q (q (q (w 0xb9c2d8888712fe 0x20b43da84ed0542 0x91c47843018206 0x40c2db8868868f) (w 0x138424a84748783 0x794025825091e3 0x151428782a907ee 0x159c315869f0a4e)) (q (w 0x63434e86ad003e 0x29342b083cb0bbe 0x130427f85f905a6 0x1a5c33d86151422) (w 0x26dc56588ab0e1e 0x231c4df83e501be 0x216c1e089870cfa 0x224c3da874d1076))) (q (q (w 0x7e081882d0602 0x1ed400f8c0f110d 0x40c41683011126 0x12e2db8886803f) (w 0x1ed40818869181e 0x40c41683011126 0x114c16285ca8783 0x23d435884f5071e)) (q (w 0xf2c0c684bf0342 0x29342b08aab0bc2 0x216c2fc82d30ea2 0x18c4081874d1076) (w 0x22ac38786970cf6 0x121443a84e1130e 0x224c00f847f0782 0x40c3da882d0602)))) (q (q (q (w 0x203a00fc4ed0542 0xaa427442c58936 0x4b40f48257007a 0x1acc55582eb031a) (w 0x18c45628a4d126a 0x1bfc34d88df0cd6 0x17ec2a185d10e06 0x7c2e185bf05a6)) (q (w 0xf0645b82ea8603 0x106a1fbc49b1329 0x1e1c31a84d517a6 0x260406580d70e02) (w 0x17d402885470e0a 0x41c41085b3105e 0x11d423b8401080a 0x13842df882b092a))) (q (q (w 0x20a2274c5c1104a 0x20844a2869f8b62 0x20942df882b113e 0x1c1627488230b82) (w 0x13cc2f784591469 0x101424d847b0086 0x170c3f885bf1056 0x5f42e0882509c2)) (q (w 0x13a44118705105e 0x17d42a386b29057 0x1c14417882b1042 0xc04274882301be) (w 0xc0600f84ed0542 0x13a6447880f10ed 0x219a382c5b310c1 0x13a438282c50b66))))) (q (q (q (q (w 0x124423f85c10b7e 0x210c2d9884e89d3 0x13a6249849109d2 0x16dc382caf310e1) (w 0x223e2e088611057 0x27c443385b71109 0x11fc2df888f15e6 0xc0427485cf0922)) (q (w 0x219e15084ed003e 0x210c57985b71091 0x13b415084e910ce 0xc042e784930922) (w 0x16dc3d84301803e 0x124c2d987b70e16 0x125423a89410f52 0xa842e087ad09c2))) (q (q (w 0x13a600f830109da 0x284448684bf00e5 0x25c41c383af0bf6 0x170c3d187a70252) (w 0x13b415085c10f5a 0x13a43d5849101be 0x2af2039c01f0602 0x173e2e087ad1282)) (q (w 0x1acc2e785410f51 0x37c24880730bee 0x1eb427084e90f56 0x7c2e083010f4e) (w 0x4ca00fc2a109da 0xe945ed40738196 0x170400f886f0ffa 0xa8644185990b86)))) (q (q (q (w 0x2842180c5671389 0x16c444944e98986 0x225a2e7c10309db 0xe9455148678b62) (w 0x21da45bc903111f 0x16c4486c8050e92 0x173c43385c30b82 0x12fc18087d08b9f)) (q (w 0x22cc5cc8aa10a0e 0xbbc33e867b118e 0x16cc43680df0922 0x225c44581fb0a7a) (w 0xa842e78103112a 0x223c40142ef803e 0x2232180c1030b92 0x21342e3849b101e))) (q (q (w 0x21a41d289451006 0xc0443a85b312e2 0x173c0818893110e 0x116424d84fa90cf) (w 0x251446780950fea 0xe9c3ff87f90e5a 0x16cc4b883a50752 0x24342e188b709c2)) (q (w 0xbbc43385c10b86 0xbbe150801f0b9e 0x26bc22c82490129 0xd842fa818a8b9f) (w 0x21b40be89d70252 0x22541de82ef0b6e 0x7c15081cb0206 0x37c24884e90f3a))))))) (q (q (q (q (q (q (w 0x225417785b710da 0x233c4a543618206 0x12543348971074e 0x21a4180887510cf) (w 0x138425e43018206 0x11fc407884c916f 0x22dc25f8a1117a2 0x86c463834d02aa)) (q (w 0x223443a86750cfa 0x75c2e385c905da 0xe1c1d2839f1006 0xc0618080df1546) (w 0x7c15083610206 0x240c43387f8901f 0x22de2e18aa3074a 0x12442a185f50d65))) (q (q (w 0xd8440788b701be 0xd86177801f0542 0x13cc0d084530c59 0x21443a2805109ee) (w 0x11dc2008405020e 0x4a424a84db134a 0x170443c853d1386 0xbba316c103112a)) (q (w 0x203e1b0888b185a 0x222c40784c90c59 0x2a8c316c3610542 0x2514434480f8542) (w 0x25ac5178495109a 0x200c46785c910ea 0x22de08188870e9e 0x233c27b849517b1)))) (q (q (q (w 0x170c481872d09c2 0x203c1d283a7116e 0xa84316836105de 0x2e9c2f1480f803e) (w 0xbac45588b78e1e 0x176c08182e712fe 0x13243fc48cf897e 0x170c0be8aa3074a)) (q (w 0xd84316880f119e 0x7c1de82a105de 0xe9455182a085df 0x1ed43dc85c30f46) (w 0x7e081801f05de 0x26dc34b85730261 0xa86176867d1156 0xbbe2a085351091))) (q (q (w 0x22021b0c3af0625 0x1c2c43d44c98b66 0x4a44d087350b6e 0x132445485991106) (w 0x13262cc85bf10fa 0xe942b9c31d0615 0x1cd6481862d8482 0x203e43a85c51119)) (q (w 0x203c2df85c110e5 0x21ec4d78846901f 0x17ec35985350a82 0x218c12080df0922) (w 0x209c43e886f0ffa 0x17042df84c9003e 0x1ff2264c5990b86 0x170c441801f0c5a))))) (q (q (q (q (w 0x16fc43e84c90b32 0x83413244c98b32 0x2e8c01180b10d22 0x145404a88a105c2) (w 0x2252011c4d50b22 0x270c44a426593ae 0x222c5df88508b33 0x19f446385b11702)) (q (w 0x7c2d9886d130e 0x40c44a85c110f2 0x1a4655184c88c5b 0x163c44348738c5a) (w 0x21342038bbf1153 0x17a425e48cf8206 0x55446785530a3e 0xe1c1d781d7069a))) (q (q (w 0x12fc10d88c710e6 0x261c50886750cfa 0x16cc43480df090a 0x18b400f824110ea) (w 0x55c26348738206 0xd2c1a6844304ea 0x19f4508821b118e 0x75c04b848f0cea)) (q (w 0x213436580df130e 0x21a41c383af146a 0x16cc4b8889f0b96 0x1d343a7887308de) (w 0x1444081885b1076 0x132431685db05fa 0x1b2e24886b2898f 0x1acc29a85b110e1)))) (q (q (q (w 0x218406f84910bf6 0x60a439c5c1104a 0x7240aa87c30702 0x30743c7834d1132) (w 0x32c06b821b0d36 0x26c435986f70e06 0x210c2fd84930a82 0x132439e88111046)) (q (w 0x16c417789d49133 0x124400f8241121e 0x233e4c388a30df2 0x233c4108bbf0d3d) (w 0x22644c3867d118e 0xed42d98873121e 0x1a441c383b7075e 0x7c120862d098e))) (q (q (w 0x18b624a89f0898f 0x1d142db870b1115 0x21e426481290c5a 0x18b608188950b82) (w 0x4cc0d386390d61 0x105c15080bb0ad6 0x1bf4428858d0fa2 0x140444589af0a1e)) (q (w 0x26fc2ef83e50ace 0x149c4db88c70e1e 0x1acc33e88ab0982 0x37c248898714d2) (w 0x17dc43c862d10da 0x225441888970b82 0xbf4081883f10be 0xa86263801f0482)))))) (q (q (q (w 0x107c45084dd1745 0x1e644ce8a051462 0x129c3a780cb01ae 0x95402544178aa6) (w 0x105c17688ab0e1e 0x12e00f84c90206 0x43430481a70269 0x7c420a82c70c06)) (q (w 0x814282859f019a 0x1b5c31882ed05d6 0x1c4422a88df0c36 0x95457a87150e1e) (w 0x14942c58ba70bf2 0x12242c788870a6e 0x7c1208875080e 0x21343a6883b10b6))) (q (q (w 0x4d608188930096 0x81406681f10c19 0x237c36b82ed05d6 0x14dc12a87150e1e) (w 0x11bc31485b7110e 0x1444025884d026a 0x224c3a6883b05fa 0x2d442e5404b8206)) (q (w 0x15ec3e686b10dfa 0x1d442ef85610ace 0x231c38785bd0bf2 0x37c4c3867d1156) (w 0x20b4449804b10d2 0x40c173885b1076 0x131c00f82fd0a22 0x4b8542))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1338767792904755849467804898082820),(15,11274723353),(16,129659803073003585993244677),(17,1563324313818502568460189595193594023822553552980492304518),(19,454910296507981849),(31,3763523139640452431888),(37,8523260553795635421209),(41,9740061028098951421956),(42,1582206226354241226135316910358532),(43,193140408490553001469529890820),(49,8449545644995675234437),(54,70125077104573321095487640),(55,900812294115631236),(57,10330847766002016632840),(58,15237393441090730926099),(68,14942214005766452543494),(79,99135754527523827993837585),(80,13577380159482920968209),(96,68912682878179236649353232),(98,7822230220408129495172),(104,837725059920863261),(114,1703885825068828578298268649308164),(129,16710541337),(132,139102986403949),(134,1764762774112797123438590556241924),(135,10256777031044749778962),(136,10256777044239291965458),(145,315820422585933428256979003163089342636184),(146,117658147291287),(147,963870386419851410),(159,455615133428830169469295992983),(163,29246525160310897252075375594937253941),(174,122060555935901),(177,102815948365981),(179,842262201163104388),(185,25942680003081725013854013281011702741382419578886),(190,8154023897059201384501),(197,4462655055601273933253487398690857),(203,10805829785),(204,70125113998062017867710609),(209,85837127659277656353087508),(216,11807330407830214107167),(218,783714856385847430),(219,869290396399935622),(221,869290396399902854),(222,1013405584475758726),(225,9408875429215654699191),(227,107598382910851808959569961),(235,12483231802),(237,1860009738398629923),(239,71333560170801135491588236),(245,13134568226422339739683),(254,13134644785965663854597),(258,13134550210372683866117),(260,140203236270255),(261,10920972448372451778596),(266,2150187981331948967366226124005410),(269,3383611),(276,37887298245936500254359793774514733189),(279,869298094726373530),(282,1582191373794258791636246970105860),(283,10847144912193109418018),(293,8560329690579020873890),(294,1035923583082487970),(298,208915598712897),(303,1693423836756377641),(306,17047683254),(314,8032027344664215815837699281125382),(328,105015240040582),(329,5030513007506928803138783608504468),(332,5719067192327915683899),(336,9371986426523772428313),(338,140202833797183),(344,7121289990347640987785),(345,9408875411621388148896),(346,11544125607),(354,1148544913673740489),(357,90673421170501635002310673),(362,116560380067924),(365,14794640053176776130566),(372,77076142272406910624071814),(375,125357748330601),(384,77078171598909196909060121),(388,104465954168967),(409,833265447134494760),(414,76170813164933918459699253),(419,69823362117971330217476242),(428,7121289991997915218074),(432,1148520721598955670),(461,7121289990349117431862),(462,6789181034780523896965),(464,10293634499191645536262),(469,58337054131054968615149713),(470,104466222637213),(480,486445941139087396),(497,179227241136199),(503,4381530368342878032642343640907921),(506,207996898847158477818741964804),(507,1040455223880638665),(513,3286111874179291240596150509764612),(515,14362935495),(516,15436677319),(517,15436792007),(529,9371846764900968210457),(530,4726336288503675602130811822981265),(539,980472087565787576298069237766),(541,1824016128436437058),(543,12544182333624384331796),(545,1531272257522475028),(547,1040454672580264008),(550,1121523313090568348),(551,23488880670),(555,1513254010118275088),(569,42374193257632716425534210603008467096),(574,122060220710935),(597,64382716314359581811826824),(601,136903761911961),(604,846764701413179532),(610,1711438235534204957),(611,9335092938376353325081),(612,15032819737),(620,1648378493627318318),(628,4612082381927397695508),(629,7822230225905956069522),(630,136354810790008),(631,65289927187904618030112904),(632,65289410679062857581273238),(641,911213334147512749254072721449),(649,76471679362600695548346502),(654,13134644787616005070889),(657,130857454854279),(661,13134568225872584286281),(663,206718655995932),(665,9408708775686396371078),(682,973113961892958792121441296390),(688,208915800236139),(690,1860047126492176426),(692,1121520015763841193),(693,1711438235534450733),(694,49187399129987718660769329979488223240),(695,1711438235534450789),(697,869299193969451174),(710,8523427179288354660498),(711,1040457421292904614),(716,17047683302),(743,4685803662991538966735140351623302),(766,7010591510957521100953),(767,402911604041399708471092697861372992782342),(768,14499438098204019703812),(769,14647012050793696116740),(770,1582191371073917402547305542893572),(771,1806001729926955074),(772,14610172612439680614406),(773,3318039),(774,15089733908562725355524),(775,574474001664461016664517189785),(776,1878049428829929492),(777,4612172457768235859988),(778,3481897),(779,1582216129874555527191914881269764),(780,1391662868097171476),(781,3547417),(782,500950147141096252994918639208333608255536),(783,3252489),(785,3219725),(787,3350797),(789,14462598659850004201478),(791,1071984270166909129),(792,3481969),(793,15089787958356128956422),(794,3514697),(795,207266532794476),(797,954862635194359892),(798,3416421),(800,3449113),(801,13134536690777708666916),(802,3121433),(803,208915800236133),(804,3547421),(809,3350817),(810,3547437),(811,1026913082406707240),(812,3252517),(813,11806492703664504234032),(815,7969822189595405746312),(817,3350823),(819,3449129),(820,14497276039),(821,3547433),(824,3481901),(825,3187039),(827,9408961002007695204567),(828,9408708773487305949344),(831,631417430230437543553942159494),(832,3383607),(833,131403183644834),(836,1008923978503233625),(839,3350847),(845,3547457),(846,1769972932907991106),(848,3252549),(852,58337460022478833164984454),(853,7707625157974313791026465851293702),(854,1751958534398509122),(855,774708206148550700),(856,1783483731790102594),(857,4722911475605067702292),(858,756693807639068712),(859,1837526927318548546),(860,200569863221943473470368251910),(864,316939249561341645258653696020),(865,3449173),(866,2924885),(867,1148548761762881719),(868,3383639),(869,38690090808155065349775380),(870,37480611536674782240587804),(871,139648849559684),(872,1026909785281298532),(873,963859390498111574),(874,1697916440126726180),(875,3449189),(876,3121509),(879,810737003167514676),(881,41209982844859937989801820802660958360),(886,864780198695960640),(887,819744202422255670),(888,1116981777828708472),(889,729666712316706840),(890,123156175143044),(893,207266532794460),(894,8707903660212067082409),(898,68916667501026888198299689),(899,62870636635070970534658181),(901,68727597736024),(902,7010586999660439797894),(907,1144006124372000889),(909,140203706269759),(914,1148520721598988442),(919,58337423101966889293914246),(920,29058572324),(922,9408879926766491476089),(924,963880281621602393),(926,954858789118541908),(930,1144024266716422233),(932,1148541614467588279),(936,1711438235534270541),(962,123707541626938),(965,193137688850243785514731831302),(971,869299193029795985),(985,126456052383784),(1015,105015105847459),(1028,8449514110450958409861),(1029,65288746528717261757423752),(1030,1441222253865050129),(1031,16644882646),(1035,1040435979809530009),(1036,1040449724912951449),(1037,128107467563177),(1038,21542379540),(1045,64685390238887538667724841),(1049,1715922041469313092),(1054,1008905833206161436),(1061,126458200129608),(1075,1148541614467752129),(1095,140202833617079),(1101,126459139006569),(1102,65289927250954462520598674),(1103,127008694264009),(1105,3416373),(1106,70126220757662197494259848),(1107,38690238400101712033775628),(1108,74961924103674708737589348),(1109,3449141),(1110,262473816583466763872196771846),(1111,954846687443263509),(1112,3416405),(1113,3481957),(1114,2924853),(1115,126946509335567273261203548),(1116,15053106174029034176557),(1117,316939248823381792174238777352),(1118,3088705),(1119,1026915284316102803),(1120,3416445),(1121,3121473),(1122,1715941831134920736),(1123,3514709),(1124,576529479028351012),(1125,563009333223661588),(1126,169331569106985),(1128,631407757495534894384887865478),(1129,169331569106989),(1130,9335169495721661759640),(1131,111225898257474693447917609),(1132,1711438235534270493),(1133,2793781),(1134,3121467),(1135,3547445),(1136,7379517368187006689334),(1137,17047609535),(1138,11806492703663296061465),(1139,1071983720276500646),(1140,3449209),(1141,855785096552325267),(1142,14056995505399369891888),(1143,1715941831134806048),(1144,1148541614467752134),(1145,9408668240540299559046),(1146,262466865186185465617560240134),(1147,140203706294487),(1148,17114710241),(1149,1116998821265743992),(1150,977391630326628438),(1151,12147720276),(1152,833265447134036008),(1153,14362787961),(1154,32644723678169043006947340),(1155,833258850064728128),(1156,1117012018089631864),(1157,833258850064728116),(1159,1040449724912836774),(1160,119686534117683002794442758),(1161,1148541614534877334),(1162,14020102025498287841309),(1163,574473094970082794893887996036),(1164,3023205),(1165,869292046204256390),(1166,140200014782623),(1167,1008923974476701785),(1168,828762948092846230),(1169,828762947555868816),(1170,76170739197792748142100620),(1171,38690238368600706784075849),(1172,869295345141883030),(1173,1148544913069760713),(1174,140203706032311),(1175,1715930838636208196),(1176,1121523864054464665),(1177,1711436583582310429),(1179,1040450275608436886),(1180,7896030721796641939608),(1181,8560118005452542083217),(1182,13134550210373489074181),(1183,1148519072331456662),(1185,463926290513502228),(1187,13577880128861890216016),(1188,70126146975189502417723528),(1189,1148541614534860960),(1190,71333560175304735051776163),(1191,136902687924377),(1192,6420228132859636949126),(1193,869297544769233046),(1194,8560118009301034098824),(1195,1148524020670529670),(1196,136353804124215),(1197,6899906537417474179206),(1198,15034138745),(1199,1121523865061089449),(1200,99516003876888),(1201,1148520721666203798),(1202,136351589564536),(1203,6530926617748053295238),(1204,125357748199465),(1205,9408852908468806017184),(1206,55617081735402543207702664),(1207,6899865996224600604806),(1208,140202833797310),(1209,1148522920890466438),(1210,855786745685713050),(1211,1414166021082112026),(1212,855787295844180131),(1213,58337459977440638203617416),(1214,4722929483406507679764),(1215,9150611980239077974053),(1216,13872528070708245897257),(1217,196269603987501),(1218,468429891147571236),(1219,169330495365145),(1220,567041524507777975106390261784),(1221,1121523315909402808),(1222,4722929492200251490324),(1223,128106528039079),(1224,7121289989798489202822),(1225,1076457628526428294),(1227,61147084221961880928570894525732732944),(1228,9408852906269715390617),(1229,140202632290487),(1230,1044962120432017577),(1231,4722929492201057009712),(1232,1148544913002635465),(1233,69822476674255791487844486),(1234,123709555400902),(1235,38690238400111058822291504),(1236,69823915520289693616095396),(1237,4612172442925231693872),(1238,562985691509088301),(1239,1040457422434017446),(1240,13872528070709319639065),(1241,968375087236694169),(1243,3514649),(1244,117659959255191),(1245,316949223900419794599369949204),(1246,855785096552456355),(1247,12544182333623511719961),(1248,968378385771602073),(1249,17047535737),(1251,4612231009511999447081),(1252,968378385838825625),(1253,12544240882069075992596),(1254,6936804533563640938629),(1255,13134568224771998818340),(1256,972895730301067417),(1257,2924841),(1258,1693419987324829761),(1259,17047142521),(1260,968375087236694163),(1261,1040435979876753577),(1262,16040902801),(1263,4722929492203674574916),(1264,869292046472691846),(1265,1040434329870999715),(1266,38690238400132501513830448),(1267,4722929492203674402864),(1269,4612172457770585071636),(1270,9187527986383426224180),(1271,7969822190145161576581),(1272,1040455223477985481),(1273,1121523865665216696),(1274,1148554257172987959),(1275,9187383881097264046233),(1277,32644834507273716128882708),(1278,7121271974300132548756),(1279,16710795316),(1280,4722929499350768615512),(1281,109959485259848),(1282,8301994210404001357972),(1283,1121500773102297238),(1284,100615380787239),(1286,7121289988699246108820),(1287,56826413396900891879309452),(1289,1121520017173307542),(1290,17047404726),(1291,9187325324954447356037),(1292,17047535798),(1293,66497856833785376866992273),(1294,66497856896837421186056339),(1295,842268249215500451),(1296,16711942268),(1297,16711122996),(1298,837765198806908986),(1299,1603347995045961764),(1300,869299743725060230),(1301,15033876601),(1302,55617339931263982684496008),(1304,1148545463831879849),(1305,1873567821851328600),(1306,1148522920622030982),(1307,105565331071040),(1308,999917878961709203),(1309,100065759666200),(1310,1148541614467506329),(1311,11806492703664705478697),(1312,29058572308),(1313,92367299215400),(1314,22884556820),(1315,7822320273704750841881),(1316,7121289985950198530201),(1317,56825896815999337094086801),(1318,1441222253865320489),(1319,17114603583),(1320,1008889887535603797),(1321,13134536690777708634148),(1322,9408915964907010261126),(1323,802215371406632653983806726148),(1324,8523395679932774949014),(1325,169330495365149),(1326,576529477484847133),(1327,193132549993065123368197554182),(1328,65289410679062857581273236),(1329,11806492703663765790737),(1330,1301598571661459522),(1331,855787295844049043),(1333,100067101843500),(1334,8412471985915394564120),(1336,169328347684889),(1337,9408960997608910413984),(1338,106115691372688),(1339,8191327264457341984921),(1340,16040902823),(1341,1148548761964437694),(1342,9150400301163470823544),(1344,968378385838825631),(1345,963853891261898837),(1346,1148541614467260566),(1347,139104864895028),(1348,105563384913984),(1350,138552827887740),(1351,139104864895076),(1352,11806492703664504168489),(1353,1121515618656518168),(1354,111230584099777781137473584),(1355,15680808893340053209136),(1356,1035932928931324066),(1357,1008892082800304153),(1358,12544200349122673451028),(1359,963857191877664917),(1360,195719848108073),(1361,17114603710),(1362,9408852908468738457753),(1363,6789217065776431997076),(1364,138555176222820),(1365,11806492703663296028689),(1366,1391682657964245040),(1367,732917933985353549356053225480),(1368,9187523510827922940073),(1369,12544177830023884120084),(1370,3345258794723617902105299819091628498043928580),(1371,17113669695),(1372,111230583820543608855453744),(1373,4722659245985703952416),(1376,4722911466807431077920),(1377,10920940892388331905032),(1378,1657395038596489264),(1379,1261056276323049479),(1380,17047134308),(1382,13134644787616005136425),(1383,105564659392553),(1384,117659824758836),(1385,1148524020201087126),(1386,1148524020133961878),(1387,15532703504998760521764),(1388,1148524020133961894),(1389,138550612820068),(1390,117659824218164),(1391,8523368657784315240595),(1392,973040820109872077192202076164),(1393,8117414157133615890459),(1394,14610384316260005019714),(1395,99516272115740),(1396,105565263790144),(1397,54707804497707343846555664),(1398,99517345857580),(1399,1121502422839517334),(1400,229256765349996),(1402,4722929493303454662736),(1403,38690238400132502117711908),(1404,4722929490004449533993),(1405,1603340847884836900),(1406,230906032791660),(1407,38690238400125902631862304),(1408,7121289991998519304368),(1409,824258248752439446),(1410,13134563722822712401961),(1411,8523265057397478129798),(1412,138553901629564),(1413,7969930299079226622021),(1414,1148554809278390470),(1415,17114194087),(1416,3023169),(1417,35893456212645044486814573693890527364),(1418,1013428677709955220),(1419,9408852891974117277754),(1420,954868685662224433),(1421,32644834507276465109377092),(1422,140203169398975),(1423,17114644705),(1424,7121289990348245041297),(1425,869299193969320086),(1426,1148544363917926583),(1427,111225898266481894111969325),(1428,3837161484502868197384),(1429,8523251546599267180693),(1430,963875884916981809),(1431,8560176560494236450949),(1432,8560118005452541960325),(1435,8412530538214551486492),(1436,419240837358325359305714266051415610802180),(1437,1441256892709478448),(1438,1121523314097316009),(1439,9408888943311595176119),(1440,196269603987497),(1441,3984951630217771130921),(1442,118780098020886115820675078),(1443,11806641357087226445872),(1444,1481734860846047300),(1445,1121523315305283753),(1446,65304004585526153747135320181203599366),(1447,574474001664461016663577657496),(1449,4722929481207282638868),(1450,38690238400123704950628377),(1451,1144013822497169554),(1453,119988322805682997972582406),(1454,1040432681274646678),(1455,70124486732196270763475077),(1456,8560118007651766509701),(1457,1148519072331587753),(1458,12349530247),(1459,229256765349980),(1460,126458200064064),(1461,1387164214124453908),(1462,4612172464368527310916),(1463,17114579007),(1464,4612172455571360030745),(1465,38690238458681496498307160),(1466,140203705983159),(1467,101167352037535),(1468,1878071421747167324),(1469,58337681405931763667280006),(1470,56631627259949),(1471,64986884076261718455615622),(1472,1040449724912951465),(1473,1121502422638190758),(1474,1040457421293019305),(1475,13134568225872584187940),(1476,196271215050844),(1477,9408852906269715144851),(1478,631417430082859082967732715657),(1479,37782769240638638900453421),(1480,1121523865665151129),(1481,13872528070708044570665),(1482,12544330961208448983060),(1483,56826007564026570526187660),(1485,1026930677478400073),(1486,123156577132593),(1487,810740296265924657),(1488,75263602228335191608819848),(1490,1135043453593165925),(1491,1135043460841013357),(1492,1697927432625438761),(1493,9150269673679700271125),(1494,1121514516997521561),(1496,8412670144302153113621),(1498,6936696433977169444957),(1499,828762947891437715),(1500,208915800236077),(1501,11806461178467112640557),(1502,2596420808720891114214337937014857),(1503,12544240880419003080729),(1504,74959525675627517491986504),(1506,1603340847750127652),(1510,623997044029325864427015643189),(1511,8560230603689764896913),(1514,16980353052),(1517,17114521790),(1519,117660630564928),(1520,126456723587136),(1522,138553901891708),(1523,15034138806),(1524,15436791990),(1525,140202229817542),(1526,126459139768420),(1527,15436873942),(1530,125358688354404),(1531,117661167435848),(1532,93398927981225627894685744),(1534,8412724196295452401717),(1537,126459139506276),(1542,126458200227924),(1543,563005483121025065),(1546,15436873910),(1547,2434141718200997725459446180741126),(1548,17047404647),(1549,17047535830),(1557,117661972742228),(1561,140202833567927),(1562,9408852902420485169286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d6292881b0a3d 0x35c1f28a050a5d 0x23a417685050196 0x1c5438788df0dae) (w 0x14d412a85750e72 0x4a443b88710e16 0x132220ac5c10992 0x16dc20a841791ee)) (q (w 0x115615084c70096 0xbac01182010f9d 0x1c0c06b88df0f36 0x124c2fd85d10d66) (w 0x132400f884f1112 0x15ec3e4448985de 0x23043ca85df0046 0x26c435986f901ae))) (q (q (w 0x132400f88490926 0x10f41fa402385de 0x141406d80cd03e2 0x237c36b82ed05d6) (w 0x1c543878af50e6e 0x1c2c12a85750926 0x12242fb80230bee 0x48422a858b05de)) (q (w 0x11dc23a8669023e 0x105427084951342 0x131c00f82410992 0x16dc22e804b0542) (w 0x2084249870a8047 0x209441788291342 0xa8426385b70046 0x1f12011c04b0b82)))) (q (q (q (w 0x140443886fd0af6 0x26fc2ef83e50ace 0x19f445588c70e1e 0x17dc06f89870d66) (w 0x4a443b88611506 0x1b2a066c5c1003e 0x36e09488651762 0x36a150c491148d)) (q (w 0x150435940db8e16 0x21ac06f85fb07eb 0x1f0220ac2a1109e 0xf942b3857b0dfa) (w 0x231c38789bf0bbe 0x210c4c3867d1156 0x166c1e5443d803e 0xf9420d8419025a))) (q (q (w 0x177c0f285670a1e 0x237c460863505d6 0x1c0c37c87010d36 0x10f42a085d10d66) (w 0x7c2a685f70542 0x7c120858f0802 0x10f417780da887b 0x243c15084150bee)) (q (w 0x33600f8241019a 0x243c41085f507e9 0x209441780df0922 0x170401180cd1046) (w 0x7c12084c70096 0x1a0438d83028047 0x172443a84e10e12 0x954025c4c90206))))) (q (q (q (q (w 0x20b411885b7110e 0x11dc08385b31126 0x132443a84e1092a 0x8c40185c904ca) (w 0x69c59c40cd8206 0xf140f882d7058e 0xbfc17582050786 0x12c34d88df0dae)) (q (w 0x14dc12a87150e1e 0x33447388870bf2 0x1d3441d885b003e 0x41c2d98893105a) (w 0x11d4202884d08ee 0x132424a826509c2 0x8c40185c910ea 0xb04131404b8206))) (q (q (w 0x18c4175859f03ca 0x95438a871111be 0x16dc4438ba70a6e 0x162c28d85150bf2) (w 0x224c202884d0096 0x13842d9849508ea 0x20b440185c910ea 0x4a41a084c9003e)) (q (w 0x40c011826505ce 0x16dc38587fe8097 0x201423a840511c2 0x240c27085b3092a) (w 0x4a4264804b0b86 0x12e081802304ca 0x159c2bd86fd0f99 0xc0a066c5f90bbe)))) (q (q (q (w 0x146c2708b6f08fa 0x40c2e48875082e 0x261c33a86810992 0xb1442640db8462) (w 0x172443a8265177e 0x13b21a0c1031006 0x123c4df83e5019a 0xd0444380db1782)) (q (w 0x19f445588c70e1e 0x200c43485c9130e 0x1444264801f105a 0x12c081802304ca) (w 0x1bf42bd87bc819b 0x16c440285df0ace 0x1c3c3f8801f0bf6 0x231c4df83e51156))) (q (q (w 0x1fe424889870cfa 0x334011804b0b86 0x2efc44f87f481b7 0x19f446380db0ffe) (w 0x170c48187f9130e 0x1324011804b019a 0x1664592880e8047 0x171c40184c90097)) (q (w 0x3360818023111a 0x200426481030095 0x8c06685bf0b86 0x40c18088948047) (w 0x2dfa025c0230992 0x15342c6806d1276 0xc7412089d91702 0x1b4211888a80db)))))) (q (q (q (q (q (w 0x170443c87571702 0x12c4eb89c30252 0x21b2066c01f0046 0x225a066c0cd0b66) (w 0x1b444580cd0e16 0x270c43c8b810e8a 0x7c094875713ae 0x1b602585c10046)) (q (w 0x16c43fc80270ffd 0x266c16287f50b66 0x170c036873509c2 0x7c26480230096) (w 0x13244338734804f 0x12c00f802300da 0x17d42a089b0819b 0x1fe44c388a30df2))) (q (q (w 0x1fd40138805019a 0x1cd4270899b058a 0x1b402585c3003e 0x200200fc0230992) (w 0x1b400f880f0e92 0x8c02585bf0b86 0x256a00fc1030992 0x14fc4c240239436)) (q (w 0x12e0fd802787d6 0x1b64358889109e 0x4c00680671625 0x36e00f877a819b) (w 0x952081c01f0ee1 0x9961f58537125e 0xb165d6851913a1 0x1ee444b8c0f1115)))) (q (q (q (w 0xc0641885a90b56 0xd061e18a0904a1 0x257a1fac3011129 0x12cc4ce44158aa2) (w 0x15443bd8415882a 0x156420444179836 0x11e42ec84238aa2 0x40c21ec4a5023a)) (q (w 0x105e192801f082e 0x99222ac3eb125d 0x238c18542658aea 0xc9460d8241026a) (w 0x12261208bac88fb 0x8f420481bd09e1 0x12245b28bad13a2 0x36c258847d023a))) (q (q (w 0x2d7206dc325082e 0x36c44a44178646 0x14dc49740db87ea 0x201413287f487eb) (w 0x2d2a23ec7ff0ff2 0x1dec25283010676 0x225450c8a15003e 0x303c3b940db81b6)) (q (w 0xc0600f875b0ef2 0x213a244c8ed0bbd 0x131e3d48849181e 0x2ff4264c06d0f6d) (w 0x13c6033809489db 0x14065b28a351345 0x16a418083271261 0x166602c81528a33))))) (q (q (q (q (w 0x16ac2d6851909d9 0x2612276c8270b52 0x211c28cc1fb07d6 0x16b43d7887b10c6) (w 0x13b42a785490a4e 0x7406a8ae089db 0x176200ec2ed05d6 0x17143ba4549894a)) (q (w 0x334126459b8ede 0x2d9418683b5146a 0x4742528327175a 0x12944e840cd8b5a) (w 0x9340668408849b 0x13b45f782e70206 0x16ac18040cd81b6 0x12fc27e424d8b52))) (q (q (w 0x2fe438784530bc2 0x13ea276c5f91156 0x32c0a980b109ba 0x73c16984ed05da) (w 0x195c22a825489db 0x2f3427687b10f56 0x16ac4c585ad0992 0x12c428085d90a4e)) (q (w 0x3342d4824d064e 0x2c427e445581b6 0x32c2318153097e 0x27ec0e784c9918e) (w 0x2b342ba85010db6 0x25a441783eb0902 0x16a441188211052 0x12c42d6898b0b56)))) (q (q (q (w 0x1d943d38825064e 0x36c066801f08aa 0x16a42d5833c88ab 0x266219ec45516d2) (w 0x9343b24455893a 0x33419e8455049b 0x11ca066c0db003e 0x154417385ab1462)) (q (w 0x154420a433d864a 0x252219ec33d082b 0x28d438644558472 0xcf45f7447396ca) (w 0x15d41f589de89db 0x149c606884b0bf2 0x16b44a78bed17ca 0x12c42d585a90bb2))) (q (q (w 0xcf45b4859b09da 0x2a0219ec325003e 0x1762276c095146a 0x172e00f85bd9526) (w 0x172c2118b0d0ee1 0x10f419e8325003e 0x36c0668325067a 0xcf61238520819b)) (q (w 0x8c408c8a550a3d 0x60a128c2510682 0x2cac0f18181051e 0xd4400a8155048e) (w 0x143c13b80bb07f2 0x9440f281e916b6 0x20404b809b072e 0x1944345866d035e))))))) (q (q (q (q (q (q (w 0x1f34303843b0d62 0x6342b3857b097e 0x1d442b085e1070e 0x1c3c52683cb0bbe) (w 0x22ac10d86150d2e 0x216c17e86750cf6 0x7143a7874d1076 0x1ddc52e879910fe)) (q (w 0x17ca13bc2d3003e 0x6bc050858b09ba 0x29341e58387031a 0x7c2ef87150d36) (w 0xa3e32682d310fe 0x216c147857915c9 0x1584358428f9076 0x1ba446083418ea2))) (q (q (w 0x7406a8b5b051e 0x216c13b82ed05d6 0x9de52e874d1076 0x13c0c68a65035d) (w 0x29341e587510ac2 0x185434b870f04ae 0x297400f867b1156 0x8a147c54505a6)) (q (w 0x15e447a402386d6 0x177c2b082a9031a 0x1a5c3878253149a 0x19ec455804f0c2a) (w 0xb4c1758b291576 0x1d441548214887b 0x1a5c3878a4d0ac2 0x95a10ac8ab051e)))) (q (q (q (w 0x6c411b862b0136 0x1c2410d865d1522 0x1c5434d83cb0cd6 0x12fc01181d68363) (w 0x1c3c36184630362 0x8e16982fd0682 0x26c594852704a1 0x1adc32981af012e)) (q (w 0x29343a88561031a 0x22ac30a86970e1e 0x216c1758abb0cf6 0x7c3bb874f1076) (w 0x9462fc8a5d05a6 0x9de2fc854b04ed 0x17840d88c3303ad 0x354301802308c2))) (q (q (w 0x1514176801d0196 0x9dc4268481042a 0x7cc0fc81e90f9a 0x17e452e879904a2) (w 0x20ec42d82fd05a6 0x7c3bb874f0e9a 0x16c4449887f0a22 0x203c3da85b710d2)) (q (w 0x140c02a402390ea 0x2aec526809b031a 0x19ec3188615003e 0x261417588ab0d2e) (w 0x15629c82d31652 0x23e20d8c74f1869 0x6c421584330a2a 0xfac024884d095e))))) (q (q (q (q (w 0x14e44c28b2907ca 0x1ddc2d9886905a6 0x221c407887f003e 0xb9c3da802312fe) (w 0x6c460788928363 0x1ed406d8023110e 0x11da011c0cd105a 0x2a1443f41b1893e)) (q (w 0x1ddc011811d01b6 0x11ea011c01f019a 0x47424f84e10386 0xb844b686f08387) (w 0x164409a4215873a 0x9de191847284a3 0xe34222801b0c2d 0xd34146850b0716))) (q (q (w 0x19ec10d86711166 0xfc455a401b8cea 0x1a1c36b86710a16 0x9c4302428f8d0a) (w 0xd341a8838b071a 0xbc407180d5051e 0x5541b681d70036 0x5a42688181030e)) (q (w 0x6e3a6883b10b6 0x1f342a68201110d 0x9dc03282151276 0x7941208323022a) (w 0xa3e1208323061e 0x4121a8c417101d 0x19fc59884d709a6 0x190c434436d8aa6)))) (q (q (q (w 0x101c2c788870b66 0x19ec459836d109a 0xb9c0a980cb05e2 0x1f340e7808f051e) (w 0x1941208115042a 0xc8c407835104ee 0xdb63a7801f0eee 0x384038801b0f31)) (q (w 0x15dc1f589fb120a 0x101c2c788870a6e 0x12bc09e8869109a 0x1f34167836d0952) (w 0x25c03281cf042a 0xc8c1a8811504ee 0x203c147824110ea 0x6e43f801f0eee))) (q (q (w 0x213420386431151 0x54c25484af10d2 0x237c36b82f10196 0x15ec2ef87150e1e) (w 0x73c10a87cd0bf2 0xd4408a827700ca 0xa3c43f801b1126 0x1ddc191880f0482)) (q (w 0x127c43f401b803e 0x55c301827480e3 0x9d61a6834b02b2 0x1940a881cf10fd) (w 0x39c378428f84ee 0x7040a4835181e2 0x1ddc038801a86db 0xc8c08e828f003e)))))) (q (q (q (q (q (w 0x8c00f87770036 0x6e06d80cd105a 0x1eb2011c01f0499 0x294a066c7a30b92) (w 0x1724437424d93a6 0x16ac6078bf4851f 0x3345ef85a9151a 0x340a189168867)) (q (w 0x17642d6824b08f2 0x16ac202854f094a 0x50e00d80230866 0x300c2d48c0f1611) (w 0x50c5f087b30b56 0xaa460b41438036 0x2b141e1818d05fe 0x1a5c33d86311576))) (q (q (w 0x1b217fc2eb1156 0x94c17f85f90b5a 0x19ec01c804f0c2a 0x10cc23782eb1652) (w 0x6c263896905a6 0x29743ca406d8286 0x29cc2d681c510ca 0x1a5446085e1097e)) (q (w 0x13842fc8b6f149a 0x1b40fd887b1112 0x144421980230b56 0x8e06d801b0b52) (w 0x14141f585ad0f55 0x195c12a870f0dae 0x1ea42d58b9b0f62 0x50c2d480230f6e)))) (q (q (q (w 0x1b65a08acc8047 0x20842a285ab1052 0x8c3d385a9105e 0x2c744b840238286) (w 0x10cc0118c1509c2 0x1522011c01b01b6 0x17243b741438676 0x7c4a782ff8ec2)) (q (w 0x12c4147847c8867 0x10cc2d685ab0bb2 0x7c17f833b0b52 0x48c2ec428f8aa2) (w 0x12844a785ab0b5a 0xf0a091c28f0aa2 0x2542219c38f058e 0x11ce0a681530236))) (q (q (w 0x1db21fac57507e9 0x16a43bc85ad04ca 0x48c00f87730ed2 0x6c14785ab0286) (w 0x2f7a091c0230aa2 0x48c3b289070a92 0x8c00d801f0aa2 0x1d842e387748247)) (q (w 0x10245868c148287 0x48c5f48143129e 0x6c06d801f0046 0x88410886f08047) (w 0x88627285ea8247 0x6f4132c4cb1549 0x1d3c2f58591051f 0x23dc43f44c789c2))))) (q (q (q (q (w 0x6c40185c910ea 0x21a2281c02301b6 0x13344a5879914ba 0x140c2c881bd154a) (w 0x224c416874f0bf2 0x172443a887f098e 0x6c40185c7111a 0x8c06d801f0eee)) (q (w 0x200c2e4887500e2 0x7c00d80230eee 0x8e19c877a8037 0x1b6a06dc4b11105) (w 0x120456689fb0992 0x21b43dc857507d6 0x220c43c888b10a2 0x7c3bd81cd112e))) (q (q (w 0x15442a78b65160e 0x8c2d585d90a4e 0x7c3bd8a150b5a 0x7c3bd80db0b52) (w 0x21b428c87b881b7 0x149c2d6888b10a2 0x153c00f80230bb2 0x8c2d585d90aa2)) (q (w 0x12943b844c9803e 0x7c06d84c9093a 0xc8459f85d881b7 0x19e405481808993) (w 0x12fc3ac87710396 0x1c3c17885e3115e 0x141c36e86d711be 0x1d6c53685750a72)))) (q (q (q (w 0x82454f80950482 0x10c092819d0616 0x1dcc57785ef0b5a 0x1de419083a50b56) (w 0x7c06d82ff0b52 0x146601387688a07 0x16b42eb8b4f0eda 0x1d6c19085030ee6)) (q (w 0x7c2d5833714da 0x1514293806c8a8b 0xcdc3ad85a90ef2 0x1b600f85ab0ee6) (w 0x153c3ad8a6d0a31 0x16b43b685bd0aa2 0x7c3b9850300da 0x2a4114406d8b56))) (q (q (w 0x5141ee801513c2 0x2340e68115027a 0x1054479824715de 0x82449885ad074a) (w 0x17642598521008a 0xb9c5c88be70672 0x51603680db0b56 0x2fdc2d680271855)) (q (w 0x154406681fb0a9e 0x36c2648bf5028a 0x6041c240278b56 0x278405484b70976) (w 0x46429983dd012a 0xc44021813d0282 0x24b42f785171706 0x2f9c19c83a50412)))))))) (q (q (q (q (q (q (q (w 0x16a40a280270962 0x9e06d806d05ce 0x211a066c5ab10f5 0x16b4431413d8a9e) (w 0x237c46687ae8283 0x149c2ba85050dba 0x4f40a083eb0aa2 0x9c25285d91442)) (q (w 0x19dc066806d0672 0xce401384a50bb2 0x1022013c0db00da 0x2c8c4e88a29084a) (w 0x129408e85d916ca 0x8c3bd8c1b1432 0xe944b881028047 0x9c01181430b36))) (q (q (w 0x29e4185406d803e 0x8c60a83a5125a 0x1b419c801f004e 0x74415940cd8036) (w 0x108420440db8672 0x2fa42708b0d09f6 0x12c45c881d101b6 0x9c011806d019a)) (q (w 0x9d2011c01b003e 0x91c185402787ce 0x474591406d8de2 0x16428040cd874a) (w 0x45403680f902a6 0x2b3202cc3a51646 0x8c44a406d8a72 0x21d4263887e81b7)))) (q (q (q (w 0xa3209ec8030b92 0x2a8203bc57d00ee 0x1ed41788141916a 0x464434891b01c2) (w 0xe941ee8b2300b2 0x80429983790f32 0x221c18f85130f9a 0x36c10481bb0b62)) (q (w 0x6c3a7801f0eee 0x24642d040598046 0x21a4254887e8287 0x606484884c828b) (w 0xbc433d88b30c86 0x80402c814501c2 0x144c1bc87cd0f32 0x16c4443831f0a66))) (q (q (w 0x1ddc06d82090376 0x8c00d874f003e 0x7c3bb80db027a 0x139423b40598046) (w 0x21a44a5887e81b7 0x1b209ec023112a 0x1b6466867b1166 0x138443f4145910e)) (q (w 0xace5ed88748453 0x1ddc18f89f51005 0x8c44a801b003e 0x18bc2f4847485e3) (w 0x21d21f3c54b080a 0xc7c40185c908ee 0x8c00f87770036 0x200c2e488750452))))) (q (q (q (q (w 0x1ddc44a801b063e 0x9a114c023003e 0xc0c234823307da 0x19f4340821b118e) (w 0x216c07082ed0cea 0x241c3da874d1076 0x1ddc18f8803077a 0x9e011801b003e)) (q (w 0x13ec3cc80ab0971 0x25ac25f802709c2 0x8a4083813b10fe 0x172443a83e7109a) (w 0x7c3bb831f1006 0x75c1e68387027a 0xbc44ab8097073e 0x8c3a7801b112a))) (q (q (w 0x1ed402c8893028a 0x7c3bb83bd120e 0x21d403880230036 0x6c18f88030b92) (w 0x9e011801f0eee 0x21fa09dc2410e5d 0x46449f413d8046 0x4f6551813c828b)) (q (w 0x21d42e48803074a 0x8a6011801b112a 0x2252178c96b10fd 0x21fa09ec023027a) (w 0x4f40138151171a 0x1ddc44a82290036 0x232a1f3c023003e 0xc428a850f0ace)))) (q (q (q (w 0x4141c289a5044e 0x54c2f580cb02f6 0x13844b58b8d097e 0x16dc1f3811710fe) (w 0x7c3bb82e707be 0x4f41cf8229004e 0x164449801b112a 0x12fc17842278046)) (q (w 0x7cc2bd80cb0c26 0x2bc3e687b502a6 0x1ddc11389e11236 0xea41148027003e) (w 0x225409e874f12ae 0x8c02c88930036 0x8c00f877700e2 0x2cc43da42278452))) (q (q (w 0x25fc28d8515020a 0x184c4d2894b099a 0x12fc0a985eb0196 0x13845c5896b171a) (w 0xb9c2ba813d10fe 0x224c00f87770036 0x8a4013889500b2 0x1c40118227110e)) (q (w 0x8c00f87770452 0x8c3bb801b11f6 0x3344014027803e 0x203c44685c7112a) (w 0x6c0118777004e 0x136c23b401b803e 0x2d6c1a04023823a 0x21e40118882804f)))))) (q (q (q (q (q (w 0x275c00f877b0b82 0x127c44140238036 0x1dec2e088790046 0x1db2011c01b003e) (w 0x40a02cc01f0b6e 0x17043b780231226 0x1bca038c01f0036 0x91c218809500ba)) (q (w 0x152c4d785cf0492 0x48408f8043080a 0x28c027841c820b 0x1a8c32683e3035e) (w 0x7445780a3831a 0x18d43598ac1149a 0x1c0c380869b11be 0x4143b4848d1302))) (q (q (w 0x16fc2fd854300e2 0x17043b787190ece 0x7c00d85c30ec2 0x1d9402c845d0206) (w 0x17ec02a4059803e 0x1dac529805587e6 0x1b7428487650e32 0x14f41278a6d0e62)) (q (w 0x7c00d80590ee6 0x1db42d9830080e3 0x7c3b2805900e2 0x257400d4059849e) (w 0x416229841880e3 0x36a08fc5b710c5 0x170c3fe8023023a 0x36e03880590036)))) (q (q (q (w 0x4f6068838704e9 0x7ec4c283eb00a9 0x21842d888710a7a 0x170439f88550b66) (w 0x10c14740558036 0x13842f585911226 0x36c02c802300aa 0x17dc2e0882a80ab)) (q (w 0x92433f42278036 0x1692114c5230a3e 0x150c5268abb0bfe 0x170439f858b05a6) (w 0x1a5c33d86310c2a 0x9d600d82eb1156 0x2112114c54b0451 0x130413a82291726))) (q (q (w 0x1c3c37c85e1097e 0x170417588ab1146 0x17dc52e89030046 0x137427a42298036) (w 0x9d62b389e708a6 0x91c25e81610da5 0x137427a841f0a42 0x150c13a850f07f2)) (q (w 0x7142fb85c105a6 0x58626689030a96 0x35446086030681 0x12342e886b30df2) (w 0x7a40b088450a8e 0x8c11481e503f2 0x71441a88550e7e 0x89c4308a5d0f22))))) (q (q (q (q (w 0x1c1400d85c10bee 0x6c2e088770bee 0x89e011899902c3 0x27c43fa85470879) (w 0x170c3fb87f30e56 0x106a114c01b0bee 0x124352846107c6 0x18d40a9860d0bc2)) (q (w 0x1c0406580d51182 0x174435981c50df2 0x1fe452e848d0f06 0x27c43fa85470b6e) (w 0x17dc11481f903d2 0x1cac3f9833f100a 0x16fc2e682e7044e 0x36c0b0824f0b82))) (q (q (w 0x6c2e1805900aa 0x20144e387fe82c3 0x170c02a8161044e 0x15606d80590036) (w 0x15441289990fe1 0x170c2e0805901b6 0x28a02ac01b0046 0x237c31a8a4d003a)) (q (w 0x1c0c38080e10d36 0x17ec56089810d66 0x12bc43088450a8e 0x1cfc41a80710952) (w 0x16fc00f88250ede 0x15423f801b0b82 0x218c0258846803b 0x1dc443d84990946)))) (q (q (q (w 0x7402a85b1003e 0x230401382ea8097 0x1c0c37c80d511be 0x211c2a389810d66) (w 0x215c41b87431102 0x40c24c84a310c6 0x7402a847f0036 0x17dc44040278096)) (q (w 0x6c025802700b3 0x2ea44c04027904e 0x1da44b883870bf6 0x9c24f849b0eca) (w 0x7c02a847f003a 0x33400ec01b0046 0x1c408187fd0046 0x1742013c01b0b86))) (q (q (w 0x5043e2404b8df6 0x7ec184851305d6 0x1dbc438831f03a2 0x170400f83a512e2) (w 0x9c00d80230b62 0x132c27b4055803a 0x1d84270849f03a2 0x170c00f80551206)) (q (w 0x7401180270036 0x8c447802680ab 0x252c3fc40a3803a 0x127c0e8896b02fa) (w 0x7c4818761100a 0x9c1de801b0b86 0x28c02a801d0046 0x7440b87ac803b))))))) (q (q (q (q (q (q (w 0xbaa013c01b0b82 0x9a40f282c1155a 0xc8c0358553114a 0x743d740558482) (w 0x40c038811d082e 0x28e251892a80e3 0x6c2e180710ff9 0x1704013876e80e3)) (q (w 0x1eb2013c01f0036 0x170400f875b147a 0x1c400e80230036 0xd341c08ae2819b) (w 0x86c3e281c509ae 0x38437b82010f22 0x1acc2e889850196 0x16cc430848d07d6))) (q (q (w 0x163c43888450a82 0xebc3c28055080e 0x9c1c380710046 0x20942fd801f0ede) (w 0x6c2e080cd0482 0x7640b580e481b7 0xbb41758205017a 0x1b5c1a6834b078a)) (q (w 0x123410d869b11be 0x1c2c38487150e1e 0x21c406d887704aa 0x101c422858f0a82) (w 0xe1c1d7878500aa 0x33412085fb004e 0x20d439f801f0ede 0x1c400d85c1104a)))) (q (q (q (w 0x1e5c13b40278046 0x1dbc0138055874a 0x8c00d85c1003e 0x187c0294027819a) (w 0x118420d809f0682 0x1c0446086350bc2 0x1acc2e880e30df2 0x1de42db876d091a)) (q (w 0x742c784010b62 0x1da42a087670ed6 0x3341208027121e 0x6c00f87650bf6) (w 0x5540d08bb480a7 0xf1423187590702 0x32c457875d069a 0x80410d869b1162))) (q (q (w 0x1bdc38186f90d66 0xfac3b185d1130a 0x1db41c383af091a 0x243c3b485b312e2) (w 0x90403880270046 0x27e00d801f019a 0x1d642f986c70279 0x2bd426a82d70b16)) (q (w 0xfa4208846d13ce 0x141406581f107ca 0x1db417682eb040a 0x123410d88df0dae) (w 0x1c2438a870f08fe 0x1de42ba82550e16 0x17ec0298773013e 0x1c643b3876b0a82))))) (q (q (q (q (w 0x8c270890f0ed2 0x3341208071004e 0x266c00d801f0eca 0x8c038802709c2) (w 0x14c08e81b080a7 0x1c4011802709c2 0x100408284f4804f 0x178423a84bf08c2)) (q (w 0x1be438088c10c6a 0x1fe424685d10d66 0x6f413288050b6e 0x1384396854d1462) (w 0x1fd42a08071093e 0x1d8400e87a30146 0x17ec0118903003e 0x6c2e180270fe2))) (q (q (w 0x32c1f28b1480a7 0x237c36b82ed0a0a 0x15d412a87150e1e 0x1c424f85b3100a) (w 0x1d8405187f50a82 0x1fc40118903003e 0x6c2e180530ffe 0x135c552409f804e)) (q (w 0x164407081bd0f06 0x11f424685eb0d66 0x17ec029809f0ff2 0x1c4270872d0a82) (w 0x7c3b080a30fea 0x9c3f880231206 0xeaa029c01b0b86 0x3e41c286ef0476)))) (q (q (q (w 0x201204fc17b09a6 0x27c3fc817d0996 0x1e5c23983df073e 0x13ec22d808f05ca) (w 0xef419a81d112d6 0x127c0518b8b00a6 0x1d843d1872d09c2 0x7403880271206)) (q (w 0x170c00f82e70046 0x70c43e401d8036 0x203c4e187751002 0x17342df85c3003a) (w 0xd1a00dc01f0036 0xcc216401d8026 0x874378401f804a 0x3dc3784023841e))) (q (q (w 0x94037402781d2 0x2340ca8149004b 0x1be45e85d080a7 0x252038c2c90795) (w 0x27e007815f1496 0x297a020c04109e1 0xb4452f409b8136 0x2c0a051c3c3078a)) (q (w 0x87436940bd9532 0xfac30840cd841e 0xb64170809481b7 0x248a072c20d04c2) (w 0x40e0a7814d015a 0x14b428e4105823a 0x54405a8922827b 0x10bc1fc8015022a)))))) (q (q (q (q (q (w 0xc8c2ab84550862 0x3e4378414180d6 0x15342c688a4829f 0xb41fe41618482) (w 0x5ae109894c805b 0x5f61bf83810f75 0x273208dc11b08f5 0x2d2420c41b181ee)) (q (w 0x1bba0dec53707d6 0x283a0e1c20f043a 0x83437741e985b2 0xe8408741f18432) (w 0x7e610b82fa821f 0x816315855505d5 0x3cc553420d834a 0x8a62a88ab0844f))) (q (q (w 0x996107821d0de5 0x1eda13aca7d0f31 0x18aa147c805062e 0x16e443d42e5835a) (w 0x84c47586f085e3 0x52180c7cd0446 0x3dc185835503c2 0xc26475830905f6)) (q (w 0x1e7c11182130d69 0x83c10e86ae867f 0x9e2107c33f042e 0x1df210ecb0503d6) (w 0x1ed213cc7a506ce 0x130434e433f8046 0xd1e10b82268683 0x2bda1d0c7950f92)))) (q (q (q (w 0x1bc21d5c3eb0aea 0x2c9a111c2230426 0x1b0c23343e3859e 0xeae29b83aa87cf) (w 0x4c21f4c8c311b1 0x14435c43ed8c8a 0x115c2d143f9809a 0x105606581048823)) (q (w 0x4bc096843f07f1 0x2b0c2b643f98072 0x10760d384368833 0x6a406c83ed11b1) (w 0x18ac0868b4c87db 0x186c3358aab1586 0x12044e5410d8d36 0x832210c0cb083f))) (q (q (w 0xf0c1e282d7058e 0xb92106c69b11be 0x14dc28242e5834e 0x1d7a216c3eb084b) (w 0x272a198c33b0662 0x15fc2ee443791b6 0x1fc378443d8982 0xe404d443f830e)) (q (w 0x11561b383ac8137 0xd944f1802705f5 0xd1a23dc217065e 0x26f459b4347865e) (w 0x85c18b82fb0b72 0x1184098447d86ca 0x6b416b83c888c3 0x12660d583ca8793))))) (q (q (q (q (w 0x48602181210129 0x1c7c169854304ad 0xbb201cc039007a 0x150c3ad403d81aa) (w 0xdbc50640d58eee 0xe6e1b8839a84af 0x29320b5c36502d5 0x128c30744b38bf2)) (q (w 0x39600880e4896f 0xc221d0c32f0741 0x16bc23d43098632 0x62e127818a88f7) (w 0x2b02162c4a50589 0x66c02944a58bf6 0x27e1b5809e80a7 0x12da25ec5311779))) (q (q (w 0x15d456b44b78aa6 0x1f6c08e8a58898f 0x1f4a264c7e10fce 0xd4421f44d38b6a) (w 0x16c42da87e4887f 0x140e18b8b5c89e3 0x1de2284c31713b5 0xc22287c877023a)) (q (w 0xc643e683650602 0xc2633186e68603 0x28fa289c47f0299 0x3e42cc4519870e) (w 0xce01980148a37 0x1bd20a7c0eb029d 0x61a077c0ef01fe 0x2abc09940ff81fe)))) (q (q (q (w 0x1dfa28fc61b0cd6 0x1e7a291c36706ca 0x191a296c77d06f6 0x8e437845319182) (w 0x151618c89c88a67 0x152640983670f21 0x155600780090de5 0x155e3f384050fc1)) (q (w 0x7b630181ed05d5 0x38e07181ff05e5 0xeb43be41ff83da 0x1e0c396896e85e7) (w 0x14243e5456d84fa 0x15b41aa45798f7a 0x85c17d831706ae 0xe1c2df85c30af2))) (q (q (w 0x15b604b80cb0a46 0x299c4ad820f0525 0x148c3be879f0e42 0x444305868c8527) (w 0x170c45d85c1072e 0x15b4149804d05a2 0xe1c1de8129012e 0x173406780cb0692)) (q (w 0x14f42e8404d8922 0x14243a387010e3e 0x1cac3a585b9136e 0x16fc2e1878b158e) (w 0x12441a48387009a 0x16e423e87fe809b 0xbca23ecaed0223 0x11f2179c4a50a46))))))))) (q (q (q (q (q (q (q (q (w 0x1244179447d8e16 0x11f4179456d88fa 0x1341c8856c85e7 0x1ed2026c3870922) (w 0x16bc443456d8b5e 0xeb43cc45798b72 0x20d22bec5230b5e 0x25c439f457f92e2)) (q (w 0x15f22c6c7550e86 0x1aaa026c387009a 0x11f4149458f8ea2 0x17341de8129012e) (w 0x26ec29a81108527 0xb6c01d87230e3e 0xeb4297403b8526 0x27409b89b70e02))) (q (q (w 0x1ada088c4910a46 0x25f446084c10ac2 0xf2c360869507c2 0x100a088c4910222) (w 0x1c7407680fd02c6 0x400180050e46 0x1a3c01d811105b6 0xe1c2e183970d16)) (q (w 0x1294248804d0692 0x165c2ef40018922 0x190446086970796 0x64409889bb0c7e) (w 0x602684910002 0x15f2001c44311e9 0x25d2000c3870002 0x10f447a400582aa)))) (q (q (q (w 0x1244179403b8ade 0xe1c000838f0afa 0x4dc04e82da8003 0x1a2c5b3863f158e) (w 0x13626180d9072e 0x1341e58b670d29 0xfb40c884c30b86 0xfa41e5404d8922)) (q (w 0x2026c04d0546 0x16bc3e6409d91b2 0x192400281708223 0xe1c088809d0e2a) (w 0xd2402684c301b2 0x1616780018002 0xf2c34a88c11771 0x1792000c001000a))) (q (q (w 0x16bc43f40058b0a 0x2762d78894809b 0x21d2088c9710ff5 0x281c3f9413192e2) (w 0x29ec43a41379076 0x25c43c9417190fe 0xd241b385490f3a 0x2742d781708323)) (q (w 0x20dc2bf883e82e3 0x167c20984568527 0xbce04082ad0b46 0xe5e04082ad0821) (w 0xa221f4c2b50615 0x1954301828b0032 0x100e384871500ea 0x100c2b583410bc9))))) (q (q (q (q (w 0x75434181708683 0xd540aa826d0682 0xa1c0c8829306ae 0x1074172858d0af6) (w 0xe3c2e481a90b1a 0x5c600083bf070e 0x1e431085650d59 0xa242d180190882)) (q (w 0x1c4432a86310516 0xab42bd87090e2a 0x6403c4341854e 0x177a1c7c28b0512) (w 0x1634149878b0682 0xa4e1c3857b0692 0xc6c4de8a170029 0x1cac38f836714ce))) (q (q (w 0xde01b874d0e3a 0x103c227812b08e1 0x1aec17983971566 0x1e431086230ce6) (w 0x168c2cf80190882 0x1b0c318828b0512 0x1c3c38886c90caa 0x12142bd87090e2a)) (q (w 0x1e2c2ef82a7055a 0x5c42bd8293006e 0x69c0d48349070e 0x6600083bf035a) (w 0xfa201bc4550e39 0x27408881310636 0xe1c0c88355009a 0x295c0994111850e)))) (q (q (q (w 0x180c067810b1566 0x121403c86250d42 0x1304222846280f3 0x7d40f38079019f) (w 0x1b0c145828903ee 0x1c54387861b0caa 0x1e2c15385df090a 0x49409b8349006e)) (q (w 0xe1c094846f06ae 0xd7201bc1110af6 0x281c1858125056a 0xd9c3c187990636) (w 0x5c4088846f006e 0xe1c09482870032 0xefc0d681a70352 0xeb43ce40198002))) (q (q (w 0x6a400c857c806f 0x1200cc3870002 0x1cfc47a40058982 0x170c00c4079906a) (w 0x4462a187ae8217 0x17442df887d0a12 0x4c61c383ac8257 0x4ce35b8627071d)) (q (w 0x4de54d89710f21 0xe1c00081a90262 0x14242a187b88263 0xda0b8c5d11386) (w 0x40d483870262 0x15ac00281328263 0x1be415386551182 0x14bc2bd878b0e06)))))) (q (q (q (q (q (w 0x4c41b387890e3a 0x69c0d483490216 0x6400083bf035a 0xeb2085c0190b82) (w 0x17040d481370a46 0xe1c000810b0032 0x6a40858523006e 0x62fc83870002)) (q (w 0x11543c680d916a5 0x217c4b88855090a 0xe1c00085f910ae 0xc5c13a82fa8003) (w 0x663da833f1272 0x9cc1388b450005 0xa2c067838e8007 0x6b417286230006))) (q (q (w 0x1c3c36187150caa 0xb3c2ef88ef0bbe 0x25c443a84850af6 0x216c3a6883b0f9a) (w 0x3b417d400382d2 0x1ed400c8217062e 0x2e9a00cc37b02d2 0x43201bc5db0b72)) (q (w 0x279c1fc851f01ba 0xf2c38786c3090a 0xb4c2ef87150d36 0x37629c8578819f) (w 0x21d400c8037019e 0x75c094800312e2 0x200c42d874d1076 0x2a74159400390fe)))) (q (q (q (w 0x2364261870f0d86 0x16bc001879901b2 0xe241c6838b070e 0x2742fc800103ae) (w 0x23d43558a628007 0x230401bc5610ea2 0x17dc38186f90d36 0xc1528902819f)) (q (w 0x42c00088148217 0x4341c487fc821b 0x170458b410b8216 0x20540018001070e) (w 0x16e444d410d8002 0x12943d641318a12 0x17342e0880f0a12 0x1742099c49112e2))) (q (q (w 0x4c62fb84910262 0x150c09885b90f61 0x124438585f70ba2 0x15843a88aea8263) (w 0x1c2c09886f91182 0x4cc0d685f70922 0x1d0c067812a8263 0xe340988857106e)) (q (w 0xe1c085810d0716 0x42e00185f70922 0x20fc42f8755019d 0xe341c4880702e2) (w 0x17dc085881f0716 0x41c380030922 0xe2e087ac8003 0x1f4a03cc85500f1))))) (q (q (q (q (w 0x155c5c240cf8036 0x1f9c3d087e50fb6 0x16fc2a185350a82 0x27ca085c5c10ba2) (w 0x1c3c01b410d8ab2 0x43411440378d2e 0x216c01b410d864a 0x293c3f140378e9a)) (q (w 0x4c600d80010257 0x1fb2099c4bb0e49 0x4c400081378036 0x4c62da88768003) (w 0x5c6000838712e2 0x5c4437838717b5 0x1f844b887e282e3 0x94a0b8c38702e2))) (q (q (w 0x1f8a0c8c53903ee 0x1343f141e78b6a 0x42d78892809b 0x5c42e080010fd6) (w 0x7d615c859282e3 0x4ae0b885b50255 0x4aa0b8c6eb07c5 0x16d409b412b8036)) (q (w 0x4ac000889704eb 0x4ae57886948003 0xf141e181a70b1d 0x1be434d88c10527) (w 0x124443f42a58e06 0x150c03783c28567 0xad62fd806f85a6 0x201215cc8c50bbd)))) (q (q (q (w 0xc6e44982e58b86 0xc2a1a0c9ad0f45 0x1a4c259435d875e 0x14321c6c6810717) (w 0x1724401438f8dba 0x33e2e180ce872f 0x33c1d6c01b0fd1 0xfa600d87e2877f)) (q (w 0xb1c01b88ab130d 0x41e283c3034e 0x17e406f881d1076 0x37e00082a4806f) (w 0x1f643f484910216 0x42e2fc87dd0e4e 0x21d2152c1950771 0x8044e74397872e))) (q (q (w 0x8862c582208773 0x2b614880ad04d1 0x22321fcc57515fd 0x100e2d788030b8e) (w 0x1d44163870b0181 0xf0c0d381ad0ac2 0x1be434d88c1078a 0x4060c5d10e06)) (q (w 0x16e420184911136 0x18f421644038bf2 0x1c3c09683e6881f 0x69c01f803b0836) (w 0x1a9c1e284330792 0xfac29b840f0d2a 0x213401dc48f0002 0x20ec4438ba71006))))))) (q (q (q (q (q (q (w 0xfe2fc874d10b6 0xfc24882ef0181 0x17e4201851107ee 0x16bc2da846f0002) (w 0x16d418d84e10b72 0x28ac43f403f8b5e 0xa4a01fc5af007e 0x1b7436b869b0e1e)) (q (w 0x11842f240c18002 0x1a5434b88c10c82 0xbea096c001078a 0xc5c1bd861b00e6) (w 0x1ed402b87cd0e2a 0x12cc16782c70b1e 0x216c3a680010786 0x15e1f687991076))) (q (q (w 0x15c34a88c104a9 0x14ac09681a7035a 0x14141f98afb03ca 0x1d3442d883b0182) (w 0x75453e40578a52 0xdec32c82fb040e 0x1e643e6841d062e 0x6a416782c70f6a)) (q (w 0x1a6c1e283c30966 0x15c22f85e50e2a 0xfcc24d8477020e 0x2bec282884d03ca) (w 0xb9c00085290a56 0x2e9c44384e1007e 0x20ec06085b90b6a 0x16bc2fc874d10b6)))) (q (q (q (w 0xfdc216884c80af 0x2e9c0608057111a 0x1d3442d883b110e 0x16bc2fc85b90b6a) (w 0xfdc177405789c2 0x37c2df85d1110a 0x12443a3883910b2 0x30606f85d080e7)) (q (w 0x15c248870b00e5 0x15e2fc85b909c2 0x21ec039c5350181 0x21fc41b88570e86) (w 0x16bc2fc80570566 0x85c49240578b72 0x1e6c3e7837b00fa 0xf0c0d482c1059e))) (q (q (w 0x13b4381869b078a 0x1edc14785d116c6 0x12442fd806f0a6a 0x15c44987531112) (w 0x16bc2dc803f05fa 0x1fa201fc0010b6a 0xea01bc03f006e 0x1f943ed85f90aea)) (q (w 0x1c9c3ee87d90fa6 0x14542ec83050036 0x2544ee851107ee 0x66c02385eb057e) (w 0x25c4586849d1426 0x11bc27080370b56 0xde01f83e9007e 0x17341df801b0215))))) (q (q (q (q (w 0x1fa201bc03f006e 0x15e00d803b9446 0x2a3a060caa91125 0x15a060c0c10b52) (w 0x251a02bc037007e 0x13e42f585e708a6 0x1f8c26b817d09c2 0x6840d482cf0f02)) (q (w 0x1a6c31883c50786 0x14d42e887030dfe 0x1fac2fd85b10fca 0xfc01b84910036) (w 0xe5c01bc0570002 0x4ac259403f8b5e 0xb3c00c87cc80af 0x1c5434d83c30966))) (q (q (w 0x2d543cc803f0c8e 0x21d44438ba7090a 0x4a42d785b90bf2 0x662ed80370002) (w 0x1f8201fcb110785 0x41e00c80370b8a 0x1f9c08680570f41 0x15d42e487d3020e)) (q (w 0x1fa42d585f90fca 0xdc00080190fc2 0x288c4b24019809a 0x6600c803b8076) (w 0x1362ba853713f5 0x1f8200cc01b0031 0x2b6c3f540578262 0x1cc438410789e2)))) (q (q (q (w 0x1f8402b85b90bee 0xdc39f8855106a 0x642e080190922 0x16e444340198036) (w 0x15e2888592806f 0x6444a85af026d 0x15045c0885080e7 0x17444eb89c310f2)) (q (w 0x1bc06f87b90b82 0x1d5400088970bee 0x124400c883f10be 0x600c827500e6) (w 0x6602d82190069 0x25202dc4e702b9 0x7e2037c1df00fa 0x16ec1d64073862e))) (q (q (w 0x2e1a06fc00110d2 0x16ec434410b8402 0x24ec4b38262821b 0x4b600089fe8257) (w 0x1fe20aec0df0036 0xe1c4cf417d8b86 0x13842f78b190af6 0x21ac3e185f7077a)) (q (w 0x57400088630002 0x66c2e088608337 0x17920cdc15d0002 0x6c3dd41a78af6) (w 0x75618a830a835b 0x78a0eec1dd0615 0x8fc12841f98506 0x1efc0fb87a6840f)))))) (q (q (q (q (q (w 0x160428342519052 0xa3e2c085de84eb 0xa4e414882f0f7e 0x642072c23901c9) (w 0x1b1420f4191859a 0xc1636b8aa085df 0x1dda18dc01b0fad 0x9f41ac43ad82ba)) (q (w 0x1aaa1acc36b036e 0x17e41e183c5034a 0xb5c1638a5e877f 0xd540fa85ec858f) (w 0x896112822685af 0x160c14684450a19 0x71e45a81c6878b 0x1b721e4c01b15a1))) (q (q (w 0x37c41643e79482 0x23d4355849881bf 0x2e221f6c561098a 0x151209ec13d0b02) (w 0x45c23c43f3874a 0x15ac00286b087ef 0x1ac2a98266800b 0x103e2ba84248807)) (q (w 0x1c434a863d04e9 0x104629e85f703ee 0x26a209c63d0a39 0x94c12c818d0552) (w 0x106e335869b0786 0x26f220ec5f50c8d 0x1fc07f441f863a 0xd3446e85de80ff)))) (q (q (q (w 0x45405e830c81ff 0x28ca05ec3190026 0x21f2212c53d0826 0x28b2216c891163e) (w 0x2494140443d81d2 0x2a0448d89bd06aa 0xf641d1891a8503 0x9c40ed444187be)) (q (w 0xbbc32141db8466 0x1d60ac80748467 0x107a177c4cf0305 0x128c277441f8732) (w 0x7a610c81e88887 0x8ca184c30909b1 0xd843ab444f8402 0x22c0228043144a))) (q (q (w 0xd8639680930122 0x439e88f10de9 0x155418a86ed0776 0x3c581831316ca) (w 0x11400880090086 0x24c048808b008e 0x11e1b083490e5a 0x1ca21a4c3a50ead)) (q (w 0x11e02383618036 0x1cb40218b0306c1 0x16b439e4361808a 0x2441b085550002) (w 0x22e008808b0126 0x22c3a785c10e81 0xd241894047808e 0x1ccc39680450086))))) (q (q (q (q (w 0x14d42d24043808e 0x11e37183da808b 0x1022021c5c30085 0x14442ad408b8a22) (w 0x24e288840a8123 0x10b2189c5210859 0x152c21643498a4a 0xeee2a7842c86c3)) (q (w 0x10b2204c5530859 0x1534216440b8aa2 0x117e28a842c88ab 0x10b2230c5110ab9) (w 0x164421642418482 0x11f628b842c88e3 0x10b2202c4050859 0x8ec2164247848e))) (q (q (w 0x8fe11f842c8477 0x10b2124c2490859 0x24dc2164245848a 0x130630e842c8933) (w 0x10b2273c9a90859 0x111c21644ed933a 0x13be56f842c888f 0x10b2278cb070859)) (q (w 0x2cf4216424b8496 0x145e452842c8a2b 0x10b228ec62f0859 0x824216444d889a) (w 0x147e40c842c8413 0x10b2290cb810859 0x296421642298452 0x1496595842c8a47)))) (q (q (q (w 0x10b209ac1350859 0x12dc2164417882e 0xcf619e842c896f 0x10b2162c2c50859) (w 0x1444407454993b6 0x1406280842c8a97 0x10b200ec01d0859 0x584216413b8276)) (q (w 0x15365c2842c82c3 0x10b2284c5090859 0x11ec21645038a06 0x100e201842c88f7) (w 0x10b216bc51105ad 0x14440fa4207840e 0x2f628880bc83eb 0x1d3a216c511163d))) (q (q (w 0x6c36f40438086 0x3c00480430b5e 0x38430940098022 0x2400a400f8986) (w 0x5644e84788023 0x252021c49708e9 0x2446840958012 0x125e004899288f3)) (q (w 0x255a288c0090e19 0x244b9454f8012 0x154e0048a348aa3 0x51a148c0090521) (w 0x244f041478012 0x59e00481668aab 0xba2278c00909e1 0x240db42e98012)))))))) (q (q (q (q (q (q (w 0x156e00486a8836f 0x2dea2aec0091321 0x2439745658012 0x15be004891a8ad7) (w 0x6ea239c00908e5 0x2409d41bb8012 0x50600481408277 0x1ba095c0090255)) (q (w 0x24056406f8012 0xce0048032815b 0xd620dac0090369 0x2414043598012) (w 0x2600484408503 0xabc0c980b30129 0x8fc04a42af87b2 0xb7c0ce8263047f))) (q (q (w 0x126423a83370332 0x111c3d787c70942 0x8042938529108e 0x141420781e503f6) (w 0x66643785750a16 0x100a0cec2cd04b1 0x1522131c3230482 0x4642aa44418646)) (q (w 0x126653a83dc888f 0x1ff2285c0571259 0x93412945498a42 0xc3c2518231108e) (w 0x93629e811d020a 0x190a1fbc40507ed 0x6c0f3457d83ee 0x130c5c741e79102)))) (q (q (q (w 0x1e0ec80068aff 0x13a20ecc3870a89 0x237c46944e981c2 0xc6456988828b07) (w 0x1be22c2c01b0fc6 0x4744ae458d8826 0x16bc43f85850b1f 0x28fa2c2c01b0fc6)) (q (w 0x170434d886f03b2 0x1643e385df0e2a 0x16bc43f81e70bb6 0x1614413801b0fc6) (w 0x1ebc3e381e70af6 0x16bc2df887e80b3 0x6c3f180590482 0x1642c7830e80b3))) (q (q (w 0x1f8c2d7887f0632 0x170c43f40598036 0x16ec43141d98b5e 0x21fc02c8a2a861f) (w 0x16600d87e30b5e 0x209a2aec3710ab9 0x91c431800115b2 0x170c44187fd0b76)) (q (w 0x1f8c2d7887f0b7e 0x161602c87710036 0x209c4fe83151455 0x21fc02c87710002) (w 0xc3c00d87e30b5e 0x1e4c41e801b0fc6 0x16162c2801b0fc6 0x1f8a178c53505e1))))) (q (q (q (q (w 0x2dca2c7c01b0b76 0x163c43182b30986 0x1f1c2bd80590ee2 0x1f8c2d7887f0bea) (w 0xbc42c281e70036 0x6c3f185af10fe 0x87c08885d085e3 0x1c2c387887b11d2)) (q (w 0x16bc43f85f50bbe 0x79c3e3857b03ce 0x1f8c2d782b305e2 0xc3c02c87710036) (w 0x2b6202cc01b0fc6 0x163c4314111848e 0x474281421f8002 0x170c3f1886f0ffa))) (q (q (w 0xace00d85bf0b82 0x19413b42f190fe 0xae40c482c68a07 0x258a163c9a701fe) (w 0x16bc1784585822a 0x87e1f4821f0ee2 0xa6216bc3af05ad 0xa660c3817f097e)) (q (w 0xbc603e854f1105 0xe1c02c83750532 0x5dc5cb429983ce 0xa520bbc375036e) (w 0x20f40bb83d505e2 0xca410b825702d2 0x87c413837505be 0x17d414c417780b2)))) (q (q (q (w 0x1a1445582ed0196 0xca443f87e30696 0xadc0db83df066e 0xdd40f382df04da) (w 0xe1c10f882700b2 0xa640bb83e88533 0x159419483e882ef 0x87c413837502ee)) (q (w 0x57c177417780b2 0x1bd4267807e8533 0x51c43180ef0532 0x58c413837505be) (w 0x1fe0f385f500b2 0x57c0ba81e90de9 0x58c1ba81b706b2 0x20f412b40ef80b2))) (q (q (w 0xcdc1ef414780b2 0x51c3f1807f10fe 0x5dc40a816301de 0x209c16f816906ea) (w 0xc3203fc059043e 0xc3c3f140ef8326 0x237c4608a7111b2 0x1dc44d887030df2)) (q (w 0x1e4c42385410566 0x51e0f385f500fe 0x16e43f18a5d023d 0x79c2fa807f0f26) (w 0x247c2e18548823f 0x21ec38585bf0566 0x47e0f38147023e 0x1764431847f09d1)))))) (q (q (q (q (w 0x1e4c0f385590b5a 0x87c413833700fe 0x47c43f85af0fc6 0xfac522846a828f) (w 0x16b443184c301c2 0x1f8c03f879303ce 0x21fc2d5887b0b5e 0x57e0a38847023e)) (q (w 0xfac24083e70331 0x57c2d6886301c2 0x1f8c43d8147108e 0x47c43f85af0b56) (w 0x87c413807f0f26 0xfac234407f83ce 0x8f409f8928823f 0x19424c413f8376))) (q (q (w 0xb8416c8094828f 0x73453a83d682bf 0x209c02c836f07be 0x92c009801482eb) (w 0x9344374015880a 0x89c43d81e50b82 0x1ebc02c80f3044a 0xc642d7887f00fe)) (q (w 0x1a220bbc0010ee2 0x12cc2e883870a8a 0x1c54387869b11d2 0x1ff40bb879311b2) (w 0x45ce81d90ee2 0x150c0f385f510c6 0x1fc3d785af10fe 0x164223817480ff)))) (q (q (q (w 0x1c2a02cc827062a 0x16e443d805914a2 0x79c431831515a6 0x1fc41385af10fe) (w 0xfa42d7887f1456 0x217a02cc58f1106 0x16203fc059085a 0x12c402c41758ad2)) (q (w 0xc2a0c9c5d902ef 0x12b402c419988fa 0xeec2508014836f 0x7362028312802b) (w 0x1120ecc4cb00b1 0x129c02c404585a6 0x72e0e5805883cf 0x1620f4c49d00b1))) (q (w 0x135c02c421f8952 0x7260e48058844b 0x1620e2c1c500b1 0x138402c424b89aa) (w 0xa6626e8058849b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,117659019452456),(2,980563363789814047049249210413),(3,1338767792904866543444695304945668),(4,7121289990349184639136),(7,4612172453919945162781),(8,10872832132),(10,75263565276285953167786086),(12,59243748495756043683463301),(13,53),(14,7896035226495378194534),(15,8560226109437932511365),(16,129659803073003585993244677),(17,9150400305012298367096),(18,900812295524974729),(19,9150400301163202388088),(22,125357748953229),(25,108312969625746),(27,136351589531748),(28,1333157856799105031),(29,8322482228),(30,169330495365139),(31,1661898635606474800),(32,905319193217540233),(33,999917329072070854),(34,911162559004875067786774716457),(35,5030515483991691649145729809907864),(37,4722929499350500081752),(38,4612140929824212983828),(41,495233748711197223085636001940),(42,1148524020133863577),(43,16040444007),(44,224),(45,140202497794205),(49,8449545644995675234437),(54,68726255165481),(55,584364524919202901947090976925),(56,11806492703663564595232),(57,6936800029964013740180),(58,124824727087445609443172371),(59,11068393247788337758237),(60,64681442446477639754694672),(63,843855),(68,14942214005766452543494),(69,13423403111),(72,1117020815994978407),(73,14362927207),(74,11678236816),(77,23575750731575332442406921),(78,17047134328),(79,463042169349179571497212215443),(80,13577380159482920968209),(81,435582698888922691917070840074863045181446),(86,70124745022639900491784337),(94,6752323574879495544935),(96,8322482276),(98,7822230220408129495172),(102,7896021708000048857174),(103,12215287929),(104,837725059920863261),(106,1116985076766023704),(109,15385039469420346941460),(110,99513856237609),(111,136352327729177),(113,1387155418031431685),(114,55617339989819574940057736),(119,855785096552390815),(127,4722929492200855658522),(129,7969822202789545296020),(130,7969961814929762885780),(131,8322318388),(132,139102986403949),(133,107598382906348209667743789),(134,136351589531732),(135,1744480358463926014094042604896262),(136,9408708772937415811174),(141,8191327264457341788313),(143,12544240884268099248148),(144,968374536876777616),(145,9150616477794412150904),(146,117658147291287),(147,963870386419851410),(149,70124486718683272657010846),(150,136893560160281),(152,117659891892310),(153,1148540513076830378),(154,1071974370401108070),(155,2080948),(157,7121267468501817434214),(158,4612149944720518651945),(159,477900472504160116484951253145),(160,69218973071709751813152921),(161,13171470723968238485552),(162,1148519072331456665),(163,477900472504160116484682752137),(167,9150544416351278243960),(174,8053596185),(175,97318390276254),(176,69217755442460957411967078),(177,102815948365981),(179,102815210102916),(181,8707705475438841536675),(184,126941933921472073383288877),(185,25942680003081725013854013281011702741382419578886),(186,136902688121001),(187,16711884953),(190,116560447348820),(192,1117012014868136008),(197,544757697216916351233681203241),(200,1333121018059104294),(201,136904768422041),(203,10805829785),(204,8818593110412297166950),(205,9408974501257744490521),(206,10920940890739064471560),(209,85837127659277656353087508),(211,1711438235534327853),(214,12081004588),(216,6936804533563640979589),(218,95668317429913),(219,16711885001),(221,106114550341785),(222,30528771542542451040919622),(225,6715430087282637553718),(226,10805813401),(227,93393504530379916156772393),(228,10805813393),(229,12953329821),(230,1044953324540182630),(234,869299193969549478),(235,12483231802),(236,2072797),(237,124823767838733881284263971),(238,855785096552423587),(239,71333560170801135491588236),(243,14564368585),(244,16711885015),(245,13134568226422339739683),(246,983017480915911197966488092676),(248,6715394058485618589750),(250,16040419431),(252,6862972516324257071267),(254,13134644785965663854597),(255,983017481616946023962465419270),(258,51177326554227825285614408649511403526),(259,1148535564469084262),(260,140200685985894),(261,10920972448372451778596),(262,71947061670375303459125108978225487878),(263,815242252061605928),(266,5030493195932348730587519055364216),(269,3383611),(270,59156690237917128825461407159616364585),(271,14564368537),(272,17114521711),(273,9150400307211321622648),(274,16980353181),(275,6789217065776431997081),(276,1121506270660337766),(279,869298094726373530),(281,30528587061584315644411924),(282,1582191373794258791636246970105860),(283,10847144912193109418018),(285,92919941062758),(287,761200156850913382),(288,100616656707686),(290,96218475946086),(291,100616522457190),(292,100617059360870),(293,14832803997),(294,17114587351),(296,8412580083309285474341),(298,208915598712897),(299,869294245496037524),(303,1693423836756377641),(305,7416415369282788204646),(306,6678482553739794333720),(314,13134644787616005070884),(315,1148518521636069520),(316,6973684503757633945628),(320,23021193365589260484274907533760482800222055202956),(327,1711438235534401581),(328,12819243169),(329,114857251049329200911614016),(332,2089183),(336,954873080286224409),(338,7084410014100092207265),(343,58337681405931764204232855),(344,7121289990347640987785),(346,544983937786036265),(348,4722929492201057009696),(354,9187528005630316191846),(355,174245343241648008091603076845050144161798),(357,90673421170501635002310673),(362,116560380067924),(363,1148521271623344231),(365,14794640053176776130566),(370,138550679928953),(372,9408708773487171707040),(377,7464758668539825558256884598046767),(383,117659959230488),(384,614075690361886853051016216620),(386,231453976010793),(388,1328622920084013102),(393,127556637737062),(397,12886376512),(408,1121498023382646808),(409,833265447134494760),(414,1044943977483362406),(415,9150400302811999830056),(416,55012323461460085367480360),(419,815246651652546713),(420,130855172620390),(424,9150314730021503279224),(430,1148520721666203814),(432,128108474212454),(438,5030493192607359946244923663122552),(453,1855551770315964457),(454,1400688207951544361),(455,15938473325626191806500),(459,136353804632184),(461,7121271974851029213238),(462,6789181034780523896965),(464,68915450200581002192322588),(469,4722929488354108579876),(470,136349643374657),(476,107598382897332214319980589),(479,63144820480365259176496424994962907142),(480,486445941139087396),(482,881503981245039526144649830436),(484,14362771577),(497,111225898266481894112108589),(502,517282369436115798952969460374936968470534),(503,4381530368342878032642343640907921),(505,9408807857626910466201),(506,1715940184283488324),(507,7969961824273598406758),(508,38690238368600705240268832),(513,60755311598653848641806438),(514,118210990497894),(515,14362935495),(516,128106594902118),(517,136904835407974),(519,1603350193599225924),(520,37783396429922298933616672),(521,15385147564608570368041),(522,7969961814929762885653),(523,824251650810232934),(524,6004321182859828938082193601011720),(525,589390329264561714445249165234363777122328),(526,208915598876773),(527,869297544702009507),(528,12544457061998149673033),(529,136904835653801),(530,38690238458677647133483049),(537,1441222253865263151),(539,11400542749499083792404),(541,1824016128436437058),(542,55617340025843423485517960),(543,41210530464962942217978345482055991416),(544,855784545856987238),(545,64987179224166896868991112),(550,1121496923871871078),(551,30528587061584316181356564),(554,128108473950310),(555,1513254010118275088),(559,131407277514854),(560,1049464070926041191),(568,140203772993638),(569,534855083523274103454310801556),(572,77076142272404161912217757),(573,56523960567554251311480934),(574,131407277252710),(580,4722929493303454662704),(587,131403519107230),(594,544983937785864224),(597,64382716314359581811826824),(601,1441220604597878825),(603,7933005282983690838118),(604,846764701413179532),(606,316945899502057398890404642889),(608,500950145822645538060945668086800054779952),(610,1711438235534204957),(611,15532721526544095584292),(612,4503229777422639882737690241204276),(617,139100435169332),(620,1648378493627318318),(627,69217792367483099658092646),(629,7822230225905956069522),(630,1044943977483411558),(631,7969961824275611672678),(632,869295343665283174),(640,9408668240538890272870),(641,1148518521636069513),(644,855784546662424678),(645,1148524020133904487),(647,9297983254902872915992),(648,855784545856987280),(649,6789122479188201341017),(650,1121505171148709990),(651,70124449807177977076711526),(652,11806776465076047421481),(653,65289853400915678338359429),(654,1071984269093052518),(655,968384433085423718),(656,968384433085554790),(657,8191327264457543041126),(658,7010586996361904955494),(661,13134568225872584286281),(662,6973684503756694421532),(663,206718655995932),(664,229256765349989),(665,74960153085638142573183096),(674,968378385771700377),(677,16644751463),(678,1031433178601300070),(679,140200686117008),(680,140200551866512),(681,140200551833744),(682,106114751766686),(683,7416487432919978786868),(685,7121271975400248189085),(686,869295345544536221),(688,208915800236139),(693,7121267468501817540761),(694,99517077585960),(695,106114751733918),(697,869299193969451174),(700,12147687524),(702,13134536690777708666921),(703,37782769240634789804220445),(705,238051045842989),(706,9408681751889541537939),(710,13909408038711806238761),(766,7010591510957521100953),(768,14499438098204019703812),(769,14647012050793696116740),(771,1806001729926955074),(772,14610172612439680614406),(780,1391662868097171476),(789,14462598659850004201478),(792,3481969),(793,15089787958356128956422),(794,3514697),(795,207266532794476),(797,954862635194359892),(798,3416421),(803,208915800236133),(804,3547421),(810,3547437),(813,11806492703664504234032),(815,7969822189595405746312),(819,3449129),(821,3547433),(845,3547457),(854,1751958534398509122),(865,3449173),(870,37480611536674782240587804),(871,139648849559684),(872,1026909785281298532),(873,963859390498111574),(874,1697916440126726180),(875,3449189),(876,3121509),(879,810737003167514676),(886,864780198695960640),(888,1116981777828708472),(889,729666712316706840),(893,207266532794460),(899,62870636635070970534658181),(901,68727597736024),(907,1144006124372000889),(920,29058572324),(930,1144024266716422233),(936,1711438235534270541),(965,193137688850243785514731831302),(971,869299193029795985),(1015,105015105847459),(1028,8449514110450958409861),(1029,65288746528717261757423752),(1030,1441222253865050129),(1037,128107467563177),(1049,1715922041469313092),(1105,3416373),(1107,38690238400101712033775628),(1109,3449141),(1110,262473816583466763872196771846),(1111,954846687443263509),(1112,3416405),(1115,126946509335567273261203548),(1116,15053106174029034176557),(1119,1026915284316102803),(1120,3416445),(1123,3514709),(1124,576529479028351012),(1126,169331569106985),(1130,9335169495721661759640),(1131,111225898257474693447917609),(1132,1711438235534270493),(1135,3547445),(1138,11806492703663296061465),(1140,3449209),(1146,262466865186185465617560240134),(1150,977391630326628438),(1151,12147720276),(1152,833265447134036008),(1153,14362787961),(1157,833258850064728116),(1160,119686534117683002794442758),(1162,14020102025498287841309),(1163,574473094970082794893887996036),(1166,140200014782623),(1168,828762948092846230),(1169,828762947555868816),(1171,38690238368600706784075849),(1172,869295345141883030),(1174,140203706032311),(1177,1711436583582310429),(1181,8560118005452542083217),(1182,13134550210373489074181),(1185,463926290513502228),(1191,136902687924377),(1193,869297544769233046),(1194,8560118009301034098824),(1196,136353804124215),(1200,99516003876888),(1204,125357748199465),(1210,855786745685713050),(1211,1414166021082112026),(1212,855787295844180131),(1213,58337459977440638203617416),(1214,4722929483406507679764),(1216,13872528070708245897257),(1217,196269603987501),(1220,567041524507777975106390261784),(1222,4722929492200251490324),(1223,128106528039079),(1227,61147084221961880928570894525732732944),(1229,140202632290487),(1235,38690238400111058822291504),(1237,4612172442925231693872),(1241,968375087236694169),(1244,117659959255191),(1246,855785096552456355),(1248,968378385771602073),(1252,968378385838825625),(1255,13134568224771998818340),(1258,1693419987324829761),(1259,17047142521),(1260,968375087236694163),(1263,4722929492203674574916),(1266,38690238400132501513830448),(1267,4722929492203674402864),(1269,4612172457770585071636),(1270,9187527986383426224180),(1271,7969822190145161576581),(1275,9187383881097264046233),(1279,16710795316),(1280,4722929499350768615512),(1281,109959485259848),(1294,66497856896837421186056339),(1295,842268249215500451),(1299,1603347995045961764),(1307,105565331071040),(1308,999917878961709203),(1309,100065759666200),(1311,11806492703664705478697),(1313,92367299215400),(1316,7121289985950198530201),(1325,169330495365149),(1328,65289410679062857581273236),(1331,855787295844049043),(1333,100067101843500),(1338,106115691372688),(1339,8191327264457341984921),(1345,963853891261898837),(1347,139104864895028),(1348,105563384913984),(1352,11806492703664504168489),(1354,111230584099777781137473584),(1355,15680808893340053209136),(1371,17113669695),(1372,111230583820543608855453744),(1380,17047134308),(1383,105564659392553),(1386,1148524020133961878),(1388,1148524020133961894),(1390,117659824218164),(1395,99516272115740),(1396,105565263790144),(1404,4722929490004449533993),(1406,230906032791660),(1408,7121289991998519304368),(1410,13134563722822712401961),(1413,7969930299079226622021),(1415,17114194087),(1420,954868685662224433),(1421,32644834507276465109377092),(1424,7121289990348245041297),(1430,963875884916981809),(1431,8560176560494236450949),(1437,1441256892709478448),(1441,3984951630217771130921),(1443,11806641357087226445872),(1450,38690238400123704950628377),(1451,1144013822497169554),(1455,70124486732196270763475077),(1456,8560118007651766509701),(1457,1148519072331587753),(1461,1387164214124453908),(1462,4612172464368527310916),(1464,4612172455571360030745),(1465,38690238458681496498307160),(1466,140203705983159),(1467,101167352037535),(1468,1878071421747167324),(1470,56631627259949),(1482,12544330961208448983060),(1487,810740296265924657),(1488,75263602228335191608819848),(1490,1135043453593165925),(1491,1135043460841013357),(1493,9150269673679700271125),(1499,828762947891437715),(1500,208915800236077),(1501,11806461178467112640557),(1506,1603340847750127652),(1511,8560230603689764896913),(1514,16980353052),(1517,17114521790),(1525,140202229817542),(1548,17047404647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162159c4df00b1 0x116402c42b789c6 0xb7e257805885b3 0x162177c49b00b1) (w 0x125402c42f1893e 0x7460e88058861f 0x1621acc4cd00b1 0x6fc02c43bb89b6)) (q (w 0x6e60dc8058837f 0x1620e9c1d300b1 0x13f402c41cf839e 0xfa6279805887cf) (w 0x162216c4f700b1 0x13d402c444789f2 0x16627d805888b3 0xfda004c31d0011))) (q (q (w 0x65407743f78946 0x6562bb83b881df 0x76a09fc335027d 0xa8c17941db83de) (w 0xbce2fc83ec8547 0xee600d85b50fb9 0x1f721f6c24d14ed 0x93403c44958b5e)) (q (w 0x126e15f80568933 0xfa621680b507d1 0x1f7224ec4050085 0x217a24fc5bb0036) (w 0x14d42ce44998932 0x2174228844b0aea 0x6c24a444b8772 0x6c2dc87dc88a3)))) (q (q (q (w 0x10141778474892b 0x216c24184988943 0x10d424f885308a2 0x10e40418087010a) (w 0x1e4420840508ea 0x20c23f8483091a 0x10e421a8087010a 0x114442d849f10a6)) (q (w 0x14d437588e90ba2 0x125442c85f50896 0x114442d83b910ba 0x74c02c407980fe) (w 0xb7c0a0407f85b2 0x2160df80948107 0x21e3ae80010f7d 0xe2a0a0c5f70315))) (q (q (w 0x1ba1c5c34b0436 0xa7c13d817900b6 0x84c3bd837b052e 0x3f407686f302c6) (w 0x1dba02dc0f30002 0x9b41c543b989ca 0x28ec3bb438b8712 0x6e413d8094886b)) (q (w 0x91c0a081e30166 0x23042f085bf097e 0x17dc0b1845d0d2a 0x10e617c830a8283) (w 0x62c0bc829d03c2 0xf0c1e583870342 0x84c1bd85f70282 0x3f407686f302c6))))) (q (q (q (q (w 0x1ddc3ad805b0582 0x10d400080f308ba 0x3cc2da87790b5e 0xedc4de41418002) (w 0x1c5434d865b0ec2 0x16e417c87730c8e 0x1de40a0815f0bf2 0x1dec02d82c10b6a)) (q (w 0x3b437981630ec6 0x16e079800101fa 0x3945ca80690ed1 0x16e45bb85530ee6) (w 0x1ddc18b8239137a 0x1c3c3618a3b0b5e 0x16bc3bb85f70bbe 0x43a034c0010ef6))) (q (q (w 0x63c05f82d10586 0x1e41c480ff134e 0x8c418185c90bf2 0x1d841c4871903c6) (w 0x1d841c4838b071a 0x2fe3ad85670426 0xae41a781890145 0x2a44384821b0002)) (q (w 0x17dc2ef87150d36 0xe1c21c40a380f2 0x91c0f1826d0146 0x2fc2d787770b7e) (w 0x5a406580690eb6 0x58c3b182130e32 0x407e80ed0de6 0x258402d856701e6)))) (q (q (q (w 0x16e07980870002 0x2ddc0af858700dd 0x9ec2e187f1062e 0x58c109823b03c6) (w 0xdec2d7882d09fe 0x2ba42d7882d0b7e 0x3b407e86ed0b6a 0x1a6079805b010e)) (q (w 0xfac12684a11041 0x16fc2338831003a 0x170c3f884911162 0x174200ec0cb0eca) (w 0x14f400e86f90bea 0x20a42d7882d0922 0xbe42da85b9105e 0x1d9437680690f4e))) (q (q (w 0x3b407e80f300b6 0xf7c1d18554803b 0x1a62ad805b87b2 0x21a2037c2d90855) (w 0x1e40b940a39756 0x43e03c878a817f 0x2220a0c0790c11 0x1e4315408980f2)) (q (w 0x5e603c82da82e7 0x181a0c4c0790c65 0x1e4356418f80f2 0x9ee03c843a83c3) (w 0x244215cc07911e9 0x1e411a42c380f2 0xb4603c88ac846b 0x26a102c0790409)))))) (q (q (q (q (q (w 0x1e4106409b80f2 0xb6e03c88b8841b 0xefa17cc0790d99 0x1e4179430380f2) (w 0x1603c800485e7 0xb1a1a7c0790835 0x1204232407980f2 0xe2e2d78868858f)) (q (w 0x10e20283bb0085 0x4a43a2886d10f2 0xe362df848b0922 0x97e1c685f504bd) (w 0x4144f780e90e2d 0x275c18c89b3023a 0xe8e2fb85d0871b 0x1fb443c82f10719))) (q (q (w 0x248a1c6c01b0b82 0x21e40e78319023a 0x6c2e0838d0fda 0x97c3bd89d7071b) (w 0xefe1bf878e84bf 0x177220dc3af10d9 0x10d62ba84c70e1e 0x10e60df81d30129)) (q (w 0x5f221dc29910d9 0x10ec2f7838b075e 0xc54034443b90da 0x176c2c3406986f6) (w 0x21b455b84888897 0x1c5434d82d30966 0x112a228c5f50bbe 0xb52225c8ff0b72)))) (q (q (q (w 0x26cc3b642d58a6a 0x1c2c24382a110c2 0x139c20488651086 0x9045bb815f0256) (w 0x5f2095c217062e 0x9b41a54467862a 0x153c436429b8536 0x1c2410d829b014e)) (q (w 0xdbc21d88110bbe 0x112c2da886b0bea 0xdbc1eb83df070e 0x247443640a788ce) (w 0x15542e187f900b6 0x16e1b78467014e 0x16fc09584510f55 0x208c16a85c30ff2))) (q (q (w 0x16e2da886b00b6 0xe2a053c58b0911 0x153c1eb405b80b6 0x4ae0df81d30aaa) (w 0x16e47f863b00b5 0x18c41f1822110d9 0x17041e588610d32 0x6a62fd85350352)) (q (w 0x2304110cbb911fd 0x16c3e185fb0d2a 0x1eac2df85088537 0x1c3c11042d5860a) (w 0xf0c3fc838705aa 0x2c642fd829b1776 0x219402d87c31046 0xf640df856e8443))))) (q (q (q (q (w 0x1c3a14dc32907ae 0x23fc2fa8bb9098e 0x1f0c14d87ab03ee 0xe940be429b80b6) (w 0x88414d82d590da 0xefc0cd422190ca 0x66e02d87c30352 0x170412089b310c1)) (q (w 0xcbc2e187f90b7e 0x2c64436819b0eda 0x16c16a819b9046 0x6a63d5822110ca) (w 0x884432805b0335 0x24b4436419b8f56 0x17d429a84890b16 0x2545b1886c8537))) (q (q (w 0xb041ee81bf03a6 0x21ac2e187f90536 0x6a40cd83730652 0x219402d87c30aee) (w 0x2be20cdc7ab0442 0x14d41b9886b0bea 0x1bac55c8a3e8353 0x17ec182886d0d2e)) (q (w 0x66c16681a91046 0x16c3e185770442 0x43a0cdc8650a6a 0x6ac51f859f055a) (w 0x104434a86e9034a 0x17d429a85770826 0x17bc0fa8132821f 0x106c284886d16ea)))) (q (q (q (w 0x208c58c810f0f56 0xd9c1af886b0f1e 0x16c3e1873b06d2 0xbf40cd881110ca) (w 0xebc16b8508821f 0x43c0cd881110da 0x6a65ba886c8267 0xc14375859f0b16)) (q (w 0x2c642fd81330f56 0x16c3e185771046 0x66c40888650a6a 0x3bc24b81a880b7) (w 0xe6418a8b0107b2 0x66c408810f00b6 0x66202dc38b02fa 0x6dc2ec40ef88c2))) (q (q (w 0x7140a9410f8ab2 0x16e2dc805a8267 0x58620b811502c1 0x5f602d801b0fbd) (w 0x9340ccc1e908e9 0x6a601e81fe8337 0x14120dbc1d102a5 0x26cc43c41f58c7a)) (q (w 0x16fc2e089d70482 0x7fe2d78895065e 0x4ca110c5f5112d 0xb64585413381e6) (w 0xb562fa85de8537 0x170c44a42d79182 0x21b21b3c8070b5e 0x15d44f543698b76))))))) (q (q (q (q (q (q (w 0x222c06584c30922 0x16ec2dc825710da 0x21421c5c1ff0ef6 0x14840ac827305a2) (w 0x21e41a6834b0a0a 0x14d451385c103de 0x16e4284888b070e 0x15ec1b387550b7e)) (q (w 0x1c3c36b87090436 0x17d41c587d11772 0x20c404e879d103e 0xa0401482fa83df) (w 0x4940638b570d9e 0x107c185823d12a6 0xd7c2dc81ff045e 0x7bc1b383170732))) (q (q (w 0x157441885b5112e 0xda2014c3671062 0x7fc3bd80290002 0x160410083c08053) (w 0x1f4c1cd8782824b 0x7fe16e81ba83df 0x2982117c5bb0ed9 0x8ec0e6428185be)) (q (w 0xecc0e0809e839b 0x39c53385510762 0xb6402c409f86d6 0xafc15240e7839e) (w 0x179a152c5530aa2 0xb4614381d90b12 0x17ac1f482a50859 0x12152c2f117b6)))) (q (q (q (w 0x252002c8c10352 0x2faa0d4c1cf032e 0xeec23b438b861e 0x98409f81468733) (w 0x7441ee41478646 0x4ee53a813b0646 0x4d2110c2211129 0x384119439b8482)) (q (w 0x21d443487cd0f32 0x8ce3f4884d110e 0x4ec04785950735 0xc8c4d98441074a) (w 0x4fc1ee413b8482 0xe6e0328a750646 0x9761cd825d0ad5 0x15ba0a7c14f10d1))) (q (q (w 0xe6e19183dd1016 0x25209fc1ff027d 0x7fe08c83070f2e 0x51c2b783cf0bf9) (w 0x2609f80090646 0x26004823d03fd 0x51e03582df02a1 0x21e20ffc5c50275)) (q (w 0x9740a8805505e2 0x7fc09f80090646 0x3ac07c86d28013 0x3ae178815080ab) (w 0x96c0328a750621 0x4ea004c0090646 0x3e61cd83a51832 0x4fe0328a750a21))))) (q (q (q (q (w 0x5dc09f81d101f1 0x3aa07cc13b0a96 0x47449480090376 0x2252004c32301f2) (w 0x3844a140eb874a 0x1f843c888710f8a 0x4ee0e7814881f3 0xfb209fc05f16bd)) (q (w 0x6c3f041bb85e2 0x16fc2d5887483ff 0x202405b806284b7 0x9762df887480c7) (w 0x96e203825b0a99 0x1ac0b080930105 0xb7c217408384b6 0x7fa12dc06b0126))) (q (q (w 0x9042018bb7019a 0x13b2066c32304b6 0x64c12e425b880e 0xc465be87e084bb) (w 0x33412d832304b9 0x96e0e78150819b 0x1b4c08a825d8ba6 0xe6e03288750646)) (q (w 0x162c2fc85750979 0x1c1c2f6887708a6 0x9740e783070b52 0x1ec01a805510c2) (w 0xb841cd839d0432 0x24412832301ca 0x2114205887110f2 0x23443a881b13ee)))) (q (q (q (w 0x3e4430405580ca 0x2360b485af0b5a 0x14ac3f085bb10c1 0x32c5b540f98216) (w 0x5dc09981530fc2 0x70407c86dd11be 0x1f142bb808d0f22 0x21c4191806500aa)) (q (w 0x27dc422840b0106 0x9dc06688751036 0xb6413b405590f2 0x206c43c82df0856) (w 0x3342e6809100d6 0x6207cc08300aa 0x394369401980f6 0x140c13b8b77073a))) (q (q (w 0x42e43c8323176e 0xf8a07cc0f90482 0x17ec09a858b007e 0x904220803f870e) (w 0x20c43880cd0a4e 0x2cb43e2882500aa 0x1542df800901f2 0x6607b801880ab)) (q (w 0x277a066c5b503fd 0x3e629485f90aea 0x209407c80cd10ed 0xf9404188710012) (w 0x17f2066c24100aa 0x9841ce815f0aa6 0x140c0198011019a 0x1f1402a88790646)))))) (q (q (q (q (q (w 0xff425583fe819b 0x33413b80650016 0x15404188790646 0x21dc2da8310819b) (w 0x24412813381f2 0x21c412080cd07ca 0x54a0ffc0550106 0x2343c881b502ee)) (q (w 0xc2a046c2870122 0x98421481530522 0xc4281803304ce 0x21e40ff8bb70022) (w 0x2320dac0550646 0x33404181b516c6 0xcc008803104ce 0x7fc5db850300aa))) (q (q (w 0xc2a046c32310f2 0x2342058875007e 0x98413382c10a4e 0x7fc5db85030066) (w 0x244128323019a 0x154041887110f2 0xb3c29a803e8067 0x21d44a78228807f)) (q (w 0x21c40048825007e 0x1f1419189bd0106 0xfe01982390216 0x42c3e283e50265) (w 0x209402a80330472 0x20c438803f0012 0xfe17881048067 0x96a02ac9c10065)))) (q (q (q (w 0x22c53b408380ca 0x248c04a8147033e 0x26cc11e82410106 0xcc08e832305e2) (w 0x55c15c403380aa 0x2362e0803280ab 0x1941ce80e50dbd 0xa0c08c81150646)) (q (w 0x2d8c13b835d03c6 0x2edc36f89210422 0x902066c3230fda 0x16ac3f480cd0b7e) (w 0x17c2e28160819b 0x1fb2066c033019a 0x54c0e780e584ee 0x2d8a082c21f0646))) (q (q (w 0x532085c7ed0646 0x42c04a8119032e 0x87c191810500ca 0x42e2e087e8820b) (w 0x41407a8033089a 0x16b43f441058b7e 0x24616c80908233 0x1be2082c1050231)) (q (w 0x32c026411983ea 0x43c0a987eb0fb6 0xc8c08581770b52 0x1f7c07281cf00ca) (w 0xcc06687e5020a 0x1ec04880b8809b 0x1714120409196c2 0x24617080908173))))) (q (q (q (q (w 0xe32066c01b0099 0x51404e8319028a 0xc6408140e58632 0x16bc1c688948207) (w 0x254020825a820b 0xfa085c3070576 0x11fc15a403f8632 0x8e410a82768267)) (q (w 0x18c04841478026 0x98c049832300be 0x9dc019846f0432 0x16ec1fd4063912a) (w 0x9dc06685b90032 0x1bc403186f1112a 0xc8c28181468033 0x3a40664063912a))) (q (q (w 0x45413b80650292 0x18c44a83230032 0x22540e782768033 0x663da801900c7) (w 0x1bc018c03102a5 0x24c16f8277039e 0xcc237832304c6 0x152a037c05f112a)) (q (w 0x2463da803308de 0x336434821f0a35 0x224c09a85f9014d 0x20b4019846f0b6a) (w 0x145c29382410012 0xc8c06640a780be 0x134065844e819b 0x11741fd80a7006a)))) (q (q (q (w 0x2cc0548577019a 0x9042a68261110e 0x20b416783230122 0x213402f87cd0012) (w 0x11bc00c806f080e 0x225413b87b50066 0x7e437840358f6a 0x1614299835c80df)) (q (w 0xca048c8950646 0x11fc04140a78b8a 0x3042fc84c312fa 0x9045db806e8167) (w 0xd45b18091014e 0x643da88950646 0x1be2d98232806b 0x273a048c5f90911))) (q (q (w 0x111c43484530286 0xb3c0e782250b66 0x14dc3e68577105a 0x7940378887109a) (w 0x213429b80911126 0x221c2bb882d059e 0x13ac140406f8f9a 0x134422340918b66)) (q (w 0x10240568bcf0122 0xc8c4de85e900de 0x9dc09181350b16 0x225411c803308de) (w 0x12e43cc40918012 0x3fc45380cb02de 0x224c1c185f9131a 0x9a405680a90122)))))))) (q (q (q (q (q (q (q (w 0x162c2f4806f0812 0xb3c019846f026a 0x13413b806503ca 0x48c443857703ae) (w 0x26f41c382390f9a 0x2441688950646 0x2460e7815280df 0x1be01985c500dd)) (q (w 0x118c139844905f1 0x231c2ed8289051a 0x1b7436d83830caa 0x273c1f581690972) (w 0x87c42688690466 0x18c0a9847f0502 0x1bc378802b005e 0xcfc09188870aee))) (q (q (w 0xcc23783231076 0x75c01a81e5059e 0x9dc03280190f9a 0x1ed4004882d112a) (w 0x8b4013813a8057 0x4c08a800b09fe 0x21a406580b28017 0x73c041821f0292)) (q (w 0x4541b687990016 0x9dc032802b0026 0x20b401a88950646 0x2e00c87b50012) (w 0xc8c00580b906b9 0x2e3da88950066 0xc7412080eb0615 0x2c3bb80df0f6a)))) (q (q (q (w 0x20b400583ac8033 0xb7428588948057 0x6600c87b50056 0x15ca017c1d307b9) (w 0xd63da802b01d6 0xbe017808507b9 0x8f418e8895074a 0x1ed400c802b006a)) (q (w 0xae00d875e8033 0xd63e685af0359 0x27244d980e50215 0x18e16f83190f8a) (w 0x1be01a808d010d 0x20e1d185310df1 0x16e43e787c90bee 0x151c24687bb0b6a))) (q (q (w 0x1e7c3df80350f82 0x170401a406f80de 0x42a031c08700c6 0x18c037408585be) (w 0x16ec3dd40638f76 0x732031c0630f86 0xa642f7406f8812 0x18e00d8062810f)) (q (w 0x18c053c2991335 0xabc1eb40638fa2 0x2ce0208442815b 0xd601a806314d5) (w 0x203421983910409 0x18e46f869b041a 0x6da05cc0e70aa1 0x1fc2a740c185be))))) (q (q (q (q (w 0x336177824d17b6 0x200a06fc30f0731 0xbc43d640e98032 0x42e00d878081d7) (w 0x1762091c3770069 0xaf402b41358642 0x1fb41d2892d0616 0x15e09a89ed0642)) (q (w 0x1f4c2ec85c713d9 0x5456e413580ae 0xce402b87d30fb6 0x1f4a00ac135066e) (w 0x5402b81358b8e 0xa6405c85ee802b 0x17e42ba89a703ae 0x173401d87ed173e))) (q (q (w 0x1f6c4a785ab0fca 0x1d7c2ec83270fa6 0x543eb89ff0002 0x10bc05a803080af) (w 0xc2a018c431122e 0x2c3c09a80b58aa6 0x5143e940b98fda 0x1fb405c80950b8e)) (q (w 0xe1c5a384428173 0x114c34d85ed1742 0xf943e987150b16 0x171c323848913ce) (w 0x17e429387ed01f2 0x2e7c05c80670aea 0x1d7c4f687db0ab2 0x16ac3f289ff0002)))) (q (q (q (w 0x173400a87d70076 0xf9a00ac0570baa 0x12fc0d4805788a6 0x18c41d885e50b4e) (w 0x1a5434c81d71182 0x1e845cf84b3134e 0x1fb41c381290662 0x249a05cc5f90b9a)) (q (w 0x2e42ec40f98902 0x2f6c2f5808b08be 0x54206824d0336 0x14dc2ba8add0fda) (w 0x2e600a85cd0076 0x12fc216824d15b9 0x74438787ed0bc6 0x155423c41358aea))) (q (q (w 0x130c2168781056e 0xfac1048b6d097e 0x1fb42ec8527002a 0x4d436b857d006a) (w 0x15d42e3840b0f42 0x1f5c19c81d10bb2 0x1f4c01d89ff0172 0x2e63f280150b9a)) (q (w 0x1fb41d280ef1259 0x176400a840d0012 0x36a004c0b9064e 0x169c0a986e90196) (w 0x12fc1f384530162 0x15d42fc848101f2 0x14045cf87e1039e 0x27fc01d8015058a)))))) (q (q (q (q (q (w 0x13419385d90a4e 0x103423085cd0fda 0xc9c2ec87e5002a 0x2e400487d7009a) (w 0x43af400982ee 0x1f5a058c7df009b 0x7a456e40b9825a 0xfac31e840e81b7)) (q (w 0x36c05387d281df 0x171423e40db8172 0xe942ec830b125a 0x4b606d80b90642) (w 0x4b609685c90fa5 0x66c3f284010379 0x16425f84530b56 0x17bc2a781d307d2))) (q (q (w 0x9342d687df091e 0x1f8406d80150172 0x243af4015825a 0x263f685ab002a) (w 0x5600485bf0fd1 0x11fc12684750aae 0x122c3f084930fb6 0x2e63f680090fd2)) (q (w 0x36e00485c30fd1 0x2c616f81e70161 0x4b62fa857b0b3d 0x1df42fa857b16a9) (w 0x2a0c3da875b0f6e 0x443041358f6a 0x43b9413b8ede 0x51e2bd88c88287)))) (q (q (q (w 0x6ca0b7ca1f0de1 0xa920bcc1790ca2 0x27543f44197849a 0x15043f4419b8012) (w 0x139424e419f8012 0x16fc1e4819f0fb6 0x66c00487e90fda 0x1f6c28f875e8337)) (q (w 0x1f4c3ef819f0002 0x16fc2e183c90336 0x1fa44ea80090fd2 0x26243b9419b8012) (w 0x173429a80d50a82 0x3562e0876f0b7e 0x276449d801f0de5 0x1bc20480b5179e))) (q (q (w 0x7e20283170482 0xe1c2f4813308e9 0x2b643b2840517b6 0x17043b7801f0eb6) (w 0x16fc00d875f0ef6 0x17043b784050692 0xc140b841338b7e 0x9544b041718bf6)) (q (w 0xcf41b087731182 0x1bcc0888765080a 0x1dec2e0876f09de 0x67e2df801b0ebe) (w 0x1ba20d6c57512c1 0x1dcc0d6859f033e 0xd842c585fb05a6 0xcf412383490eca))))) (q (q (q (q (w 0x35427786f30222 0x1dbc00f875b080a 0x6c3af877b0b82 0x17043b782ef0b7e) (w 0x1dec2e083b8803f 0xb6423e843081ab 0xc1c09085f300ba 0x92420282ef0a46)) (q (w 0x1dec2e0876f01aa 0x7e2df801f0266 0x1dea02ec2651275 0xfac1fa40d58bde) (w 0x11543b98111883a 0xc5c12089d900ba 0x16fc24682b50eb6 0x17043b7801b0ebe))) (q (q (w 0x154c1c3801f0ed2 0x8bc3bd83a50eca 0x258406a801b0ebe 0x1dec126801b0ebe) (w 0x65200fc5c10ede 0xb6425a405d9306 0x4862da802a81ab 0xd2099c57711ad)) (q (w 0x62435f419f86fa 0x4843bc41ad88ae 0x6d602d87de8367 0x54a0dbc32b05d1) (w 0x1d7a061c1510186 0xcc3d341518172 0xa5401a41bd8fe2 0x79e2fa8434839b)))) (q (q (q (w 0xd20fcc27d0069 0x7640cb41ff88f6 0x816178842c832f 0xd20b5c16b0069) (w 0xdbc01a406980d2 0x8461bd80348413 0xd210ac36b0069 0xb8c01a422586ea)) (q (w 0x85e10b80348453 0xd2109c2130069 0xd9401a42198432 0x8be1438384845b) (w 0xd2119c29f0069 0xa7401a4239852e 0x77e0ef80348483 0xd2115c2870455))) (q (q (w 0x9fc01a42558702 0x1ee03d803484b7 0xd203ec07d0069 0x155401a425d92f6) (w 0x98e1438ace84c3 0xd2132c2e90069 0x25e401a426792ea 0x95e12b803484d3)) (q (w 0xd20b1c1630069 0x7c401a4227844e 0x88e111803483e3 0xd213bc43f0069) (w 0x1cc01a427d868e 0x946143825080e7 0x22fa13fc2870525 0x11c01a4283850e))))))) (q (q (q (q (q (q (w 0x57e0af8034808f 0xd20d8c1b10069 0x4ac01a409f813e 0x4fe09f80348257) (w 0xd20b7c16f0069 0x743c34035836e 0x50c414401d91b2 0xfac0fa86648287)) (q (w 0x7d616983f8836f 0xa1e0b580a90481 0x1d820a1c14310c9 0xa463f887f90002) (w 0xa4e3bc800110d5 0x6c14ac5af0011 0x6260c482da852f 0x2f12038c5f700e1))) (q (q (w 0xa762ba86470db2 0x58c1a88a1d04ed 0xa7e00d800884ef 0x26ca152c2bf0351) (w 0xc640728545010a 0xabe18c843c810b 0x54a085c5b50215 0x4207bc0f700be)) (q (w 0xd2008c06f07ee 0x191c573403583a2 0x1e04085879b0bea 0x14bc37c88c10036) (w 0x1062085c2970f32 0x8da027c081009e 0x82c58281eb0612 0x1be4335863d0322)))) (q (q (q (w 0x7ae2bb81f70e06 0x15d403489150215 0x14f42c686f91182 0x17d4564889704be) (w 0x4141b34069912e 0x16ec43680010ef6 0x1ee40348368820b 0x42a014c09d0052)) (q (w 0xa41b340698396 0x532014c8310b6a 0x27616f80c10562 0x1da014c1050051) (w 0x4da03bc2cd03e6 0x12ec22340298052 0x416125810a8183 0x42a09bc1630215))) (q (q (w 0x71c466414d844a 0xbcc1c8830282c7 0x1a5c3878433098a 0x3d607a810a838f) (w 0x30e03280c307dd 0x2d20e5c1c50215 0x3aa0f9c0950486 0x170c3d140eb8b82)) (q (w 0x17043d683f30417 0x9bc0ab8188844b 0x1c3c1a5834d0bc6 0x8942b641578d0a) (w 0x6263ad87a70052 0x17d42bd85410911 0xaf42c5802f0582 0xc541d28ad90be2))))) (q (q (q (q (w 0xa43d6820b049a 0x1eb401480cd0f52 0xbc2378134805f 0xdc43db81890252) (w 0x17343d383730412 0x17042b6402f8ada 0xc640758414819b 0x1d6c2e187a308ca)) (q (w 0x82a075c6c30002 0x3ac24687a9010a 0x43ad88d90e1e 0x15b42fb80cd0f5a) (w 0x65c3db84c3005e 0x1eb4000875b077a 0x3ae0178029019a 0x1d6c079803f0681))) (q (q (w 0x9e41bf87b70002 0x1eb4075810b0a5a 0x1eaa017c02f019a 0x15b2017c02f0b76) (w 0x40408540cd8b9a 0x36e06d87d281d7 0x4060af82190399 0xa2043c0870051)) (q (w 0xbc422c41358532 0x65e2f780288313 0x12004c0090fd1 0x16ac0a140059146) (w 0x13642df8b7d0eee 0x1b940d780810142 0x24540c7827b0ca2 0x15ec22e85610ea2)))) (q (q (q (w 0xf0c1e5818d0dd2 0x1c643b380050d2a 0x28a0c7c2cf0bf2 0x136417685bf0b56) (w 0xa2c10085630286 0x2040508099051a 0xf2c374857b08ba 0x17e416780050d2a)) (q (w 0xf40f686e10caa 0x237c07187670e32 0xa8a040c18f0e2a 0xa9c234828b088a) (w 0x6bc0a084c3115e 0x1ba42bd845d0102 0x1a541e183cb031a 0x195416785f9000a))) (q (q (w 0x1af4327870f0d86 0x1d9c38c803d03da 0x63c38a88df01c6 0x43d540058ef2) (w 0x9bc02a403d8f4e 0x141a02ac34b069a 0x74452440818ae2 0x6a417884728133)) (q (w 0x36406b87de8143 0x35e1dd82048147 0x8540e2835904ed 0x1d3441d80630216) (w 0x8540e2827680c7 0x18c38a85de81c7 0x176c27f8ba70bf2 0x1c52031c82d075a)))))) (q (q (q (q (q (w 0xe242ef8079041a 0x18c100814680f3 0x2e9c0ae807903ae 0x20ec27f882d0bf2) (w 0xf62031c5db0e9a 0x20ba0a0c32b06be 0x1c2c3f541478526 0xe2c014415d82a2)) (q (w 0x16ec00d8150831f 0x42a0e2c2a10252 0x19c04841cd86b2 0x25458780b48123) (w 0xa407282df0122 0x120423140b58632 0x15e405a884d07d6 0x88c113810b0986))) (q (q (w 0xc64005824f017a 0x2a1c44985bb10d2 0x21d205ac6c305ce 0x2d445b41ed807e) (w 0x89c08584c303da 0x93c18c80bd0446 0xb9c543889309fe 0x16ec43485790016)) (q (w 0x2f60c3810a816b 0x2e945b684bf0986 0x14fc0e782af014a 0x2d4280800b07d6) (w 0xa418c82fb0446 0x224c2bc85bb10d2 0x40c0c082e7150e 0xc6417d8223022a)))) (q (q (q (w 0x24616f8090814b 0x21341f58ba716d9 0x42c261809112d2 0xa428080a50422) (w 0x2c18c85bb10d2 0x13fc1738a871126 0xa2005c0b50af2 0xf52052c301075e)) (q (w 0x2b541d282610272 0x2d61048319028a 0x191c384821b0695 0x78c1c385f904da) (w 0x4e644982470a4a 0x22c16381bb10e9 0xa6c234408b909a 0xb7c03380b30126))) (q (q (w 0x32c38786c30116 0x73c04780fb10d2 0x24cc18c802703e6 0x20b401480e50272) (w 0x42c07d88690986 0x2c07980270426 0x2a1c44980a503ae 0x2d4014406785ce)) (q (w 0x2e01b800b00ce 0xe240eb822d04d1 0xa1c04a4067870e 0x9141ad81650b0e) (w 0x8b42dc825b02de 0x84c2da800d0026 0xe2401a882c8027 0x200c136834b0052))))) (q (q (q (q (w 0x178c384821b0016 0x21a426185b9174e 0x224c00981d70b76 0x84c113810b0b6a) (w 0x19e03384b28027 0x20b401ac0350051 0x78c11d87b500ce 0x1a6c00588030026)) (q (w 0x16e45d385e30e2a 0x42c2dd88690986 0x16d44498213044e 0x57c16f865e8027) (w 0x17e02f8409027e 0x213401b80070755 0x12cc0ac87b500be 0x86c34d89770696))) (q (q (w 0xb9c46c87090e2a 0x4c013874d1076 0x200c1c480170bf2 0x7f411a40078016) (w 0x1b5c0d281ab04a6 0x130c0e381f50cce 0x88c05d809f0216 0x75c11682fb03ca)) (q (w 0x20ec1698539134e 0xa400588030e9a 0x9aa00bc82d0bf2 0x3e4032884d0812) (w 0x21d4103815f012a 0x55406481170226 0xe2400380ff0de2 0x7fc08581d70986)))) (q (q (q (w 0x5c3da827d042e 0x16e42bc8869174e 0x20b401485f90b76 0x4c013800b1006) (w 0x4ac13240078bb6 0xa7410485db0442 0xbec3da888703ca 0x1c10482570b72)) (q (w 0x200c2e38013004e 0x1e2da88930016 0x4e4498ba71355 0x16e419982d30b6a) (w 0x20b4005880303ae 0x154200bc0070656 0x5ac12080378152 0x8e202fc25b04d2))) (q (q (w 0xde1aa8241006e 0x1bc4064811712b1 0xdc2a8835300f6 0x1ec0b340678052) (w 0x1ec0b2809480f7 0x9c401806704ce 0xa401b81f900be 0x38c08540378016)) (q (w 0xa202fc4bf0986 0x17c5bc86e9152a 0x20b45bc86951676 0x17c16080070656) (w 0x2e9c2fc82e70076 0xec01b82330a72 0xccc17380170b6a 0x221c003832b105a))))))))) (q (q (q (q (q (q (q (q (w 0x5e00382f70b72 0x67c0eb82d30025 0x2c4018017045a 0x1c195882d0666) (w 0x16e42c340078b72 0x1e08685b5000e 0xb2420986950785 0x20b44d388028017)) (q (w 0x4411f8b2e8027 0x23f425b865f0062 0x1024013806b065e 0x5e43a806f080a) (w 0x42a018c33b0325 0x29c0144037842a 0x754056830c80bf 0xf840e34067862a))) (q (q (w 0x17e452d88ab0c32 0x101a037c4c301c2 0x1ee019854d08de 0x116a045c3f10359) (w 0x16bc003408f8156 0x24e16f80e6800f 0x109204fc32f01ed 0x14e409940a58bee)) (q (w 0x2b62428b70814f 0x7d2022c5fb0089 0xe9401440b38bf2 0x2ee1cf8028816b) (w 0xa2064c4710051 0xed401440e1876e 0x39e1d3802881c7 0xa207bc3a90051)))) (q (q (q (w 0xec401440f98766 0x44e2f8802881ff 0xa208bc5ed0051 0x56c08540298bd6) (w 0x3ce079810a8257 0x42a076c0ed0215 0xde4085413386e2 0x4fe0e0810a8273)) (q (w 0x42a0a2c17b0215 0x3c408540fd81fa 0x1f603e810a81e3 0x42a0aac1c90215) (w 0x95408541598372 0x57e108810a82b7 0x42a0b2c1830215 0x5fc0854167830a))) (q (q (w 0x5a60b4822e8217 0x18c42ce858b0051 0xfa40ac809482d7 0xeec0cc416f885a) (w 0xa424d819682f7 0x3f407686ec82ff 0x3f62d7831a81db 0xeec2ec842308e9)) (q (w 0x101c2e285148303 0x108c0bd418388de 0x184078815282f7 0x3c62c5811280c3) (w 0x61607a810508d9 0x2f20bfc13502fd 0x59a076c0ed00fa 0x4642e8418780fa))))) (q (q (q (q (w 0x12342ba85f50a76 0x20a41f580fd105a 0x66605a81968327 0x54c0a482f1024d) (w 0x3dc0738094824f 0x1a409983de8293 0x6b62e18892833f 0x2c6a0dcc3bb0051)) (q (w 0x6ee00d81b507d6 0xbaa0e0c5c30ffd 0xb405e41c79156 0x7e41aa402d830a) (w 0x73e05a83dc8393 0xbea0f1c3bb032d 0xacc08d41ed81e6 0xcc402411b85e2))) (q (q (w 0xd5a0f9c5c10b86 0x50a01bc0370256 0x41a075c0f301d6 0x3fc0e4410785ce) (w 0xde07c803681ff 0x4ae2d785c3110d 0x15140e4c5c110e1 0x50c2d7888703eb)) (q (w 0x12cc3d841f9877a 0x178438a869b011a 0x50c0be85fb0986 0x144a0fec3bd070e) (w 0x42c36882b5018e 0x1f409f81b10f62 0x7f40af80eb0742 0xe1c07080e3012a)))) (q (q (q (w 0x41c2d7888703f2 0x31e1de81430632 0x3860af80eb05f5 0x84c07081fd03e9) (w 0x221c0838319018e 0x7041de81430b5e 0x31e2dd85af110e 0x8ac02080e303b9)) (q (w 0x102030c06102a6 0xc645db82af0492 0x70401f81c88083 0x16bc44383bd01d6) (w 0xfc2dd8142807f 0x14643d8403f877a 0x50c43880330a8a 0x1a6c2e187ff077a))) (q (q (w 0x222426185e10e2a 0x17ec2dd817d0b6a 0x15e42e080c7007e 0x31e0e98b20807f) (w 0x3861ef82290291 0x722033c0b500cd 0x3ae2d788870776 0x3ac01f81991051)) (q (w 0x27201fc12b0ffe 0x2bc012409d83a2 0xfc00d87e4804b 0x2be09a842c807f) (w 0x402075c149032d 0xb2006c00d050a 0xb6082821f01ea 0x3aa06fc11d01bd)))))) (q (q (q (q (q (w 0x8f418540eb80fe 0x40605a831d0872 0x15bc083c2b30331 0xc74080810b839e) (w 0x4760e6842c8203 0x3e615f80f90129 0x167c0c682ab0135 0x1ba41e5819104b2)) (q (w 0x104c00586950cca 0x7dc2c085f90a72 0xd3c1e5409b8592 0x26c3da412b8d36) (w 0x2400385af105a 0x26e094803f0036 0xbec08a82130dd9 0x28dc18c81030362))) (q (q (w 0x3cc0c9882105be 0x1f5c0af85bb02fa 0x52c1dd89b88207 0x6c0814115885a) (w 0x15c05341038136 0x208425f86eb05be 0x17d40c981e7098e 0xb52053c03f0396)) (q (w 0x143436b870f0b02 0x5f410f818507ca 0x40c2c08251014e 0x26c01f87a70a7a) (w 0xe8c16b86f8814f 0x1b429e87db091a 0x252081c03f0aea 0x2bf201bc0ff006e)))) (q (q (q (w 0x15d42fb80ff898e 0x123408c83a2827f 0x4662ba853d07d6 0x4640a1c5c30fe9) (w 0x4fc0f282fb0632 0xfc08180f302be 0xf241dd84c88207 0x170c3e985bf0b82)) (q (w 0x103401f806d0233 0x26c053810305be 0x1bac02b85a6827f 0x17dc0f384c7097e) (w 0x15e2ba82d30a7a 0x116201bc15f006d 0x279c22989030776 0x79417d8319039a))) (q (q (w 0x4fc079815f00ae 0xb4c2ba810305be 0x14f405385f70396 0xfa02bc09b007e) (w 0x12342e886f901de 0x17dc01f87a90a76 0x3be02b809b014e 0x83a081c01b0f41)) (q (w 0xc6407282fb0082 0x3cc2df85c30f46 0x3bc0e5810302be 0x33a020c09b00ae) (w 0x16ec02bc3c901be 0x10604d804102fa 0xb2409586dd04e9 0x18417d40ef83ee))))) (q (q (q (q (w 0x170c3d1831901ca 0x4943d0802f01e6 0x4443d482df007e 0x10429a80ef0396) (w 0x4a4053809b0bee 0x2304147402f807e 0x17dc24685d10df2 0x3962dd817c80c3)) (q (w 0x49407787a1005e 0x29c2fb80410a6a 0xbe094803f0136 0x58a020c0fd1059) (w 0x108443b409b87d6 0x10b404783bb017a 0x179c449817707ce 0x233433e88c7039a))) (q (q (w 0x245018b430ace 0x2ba047c1cb000e 0x224c0bb80a7839a 0xfc0e5808f02b6) (w 0x23c16f80a6811f 0x16cc449408f8396 0x23c0be80a78b5a 0x23e0178a43005e)) (q (w 0x280a07ec1f70e61 0x3f607e86dd032a 0xb7c0e681cb015d 0x2be01f803b01fa) (w 0xe3a07ec539007d 0xf940fb85830aee 0x2bc0be821f030a 0xec01f808f01fa)))) (q (q (q (w 0x23e0178a43005e 0x20bc057c5b50635 0x114c1dd818881fb 0xc4c26084bf080e) (w 0x16fc129823108c6 0x4ae24683eb0a7a 0x79417d831905c9 0x22c431a86310256)) (q (w 0x1be438086ff0cd6 0x213c24689d50e06 0x14f42e681cb0abe 0x3cc16985fb007e) (w 0x143c0a5412b82be 0x170c2e08049100a 0x4a436e866b04b2 0x141a09fc2d30a7a))) (q (q (w 0x21443b414b8a7a 0x56e2e185c1100a 0x6e4229858b0089 0x4aa022c3bb00b2) (w 0xf22095c7eb02b6 0x4ac5ea85b501ae 0xbc04780fd0396 0x16cc3f540d78036)) (q (w 0x35c0be412b8b76 0x35e017801b0256 0x4ae3db85b50205 0x275206bc02f01ae) (w 0x213c0d6848d03d6 0xfc29e81710b9a 0xb7c09f814a82b7 0xfc2bb81f702b6))))))) (q (q (q (q (q (q (w 0x1fac2df80f301ca 0xbc0e5882f0036 0xa209fc0d7011e 0x2bc0b8858b026a) (w 0x23c09f803f0a7a 0xbe017812b01ae 0x16bc047c06d0011 0x117400081470eee)) (q (w 0xfc07280d78082 0x51e00d8008827f 0x16d40a3413f827e 0x174209fc02f027e) (w 0x17d42ba84910daa 0x3b401b414b8a7a 0xde0af818b026e 0x38c08b85bf0191))) (q (q (w 0x25400e82fb068a 0x79401b815902aa 0x23045bc84bf0296 0x117424885d10df2) (w 0x17d43b2853d0b9a 0x3943eb815f0aea 0xfc09f801b0fae 0xde057882f005e)) (q (w 0x42e1801f0521 0x16ec3af409588ba 0x2e404140c980da 0x16ec03685f70a7a) (w 0xdc04a817d0192 0x20e01f802f027e 0x20c00d88ff0fd5 0xdc04a817d0b66)))) (q (q (q (w 0x7aa01bc02f027e 0x16fc24885d10b86 0x131c375812d0bea 0x1f5c072853d03ee) (w 0x4fc01b82630036 0x3f40178765007e 0x1c409782588107 0x3bc20986950cca)) (q (w 0x14f40fb80a50bee 0x540f540718592 0x2e40cd81710b86 0x16ec00d803f0a7a) (w 0x1c40d9800102fa 0xbc01f8037027e 0x16ec3d040158106 0xde3ad801b007a))) (q (q (w 0x65a00ac02f002a 0xeec0dc842d054a 0xf62e18040805f 0x2dca038ca890081) (w 0x20e24885f50aea 0x10404ac53d0986 0xc6c038876501ca 0xba038c03f002a)) (q (w 0x296178802f83b2 0xc6c03885b5105d 0x3261e4814680e3 0x12a071c08f007d) (w 0x17dc08c804b891a 0x130c071853d0036 0x38e178803f02fa 0x38c00d802f0fd5))))) (q (q (q (q (w 0x1c400a80c905e2 0xf142be8996805f 0x1ba432a86d704a6 0x69438a870f0cca) (w 0x2cc0d384130356 0x7dc26185390bf2 0xfc00385810592 0x1414156808a8193)) (q (w 0x19ac36b84b30072 0x1c5438784890d36 0x17944f281ab034a 0x12c16985750166) (w 0xe62fb84c30a7a 0x5f403880150192 0xea025c02f007e 0xee025802f05ce))) (q (q (w 0x112045c5c10261 0xf0c0d486990c62 0xa40cb8387057e 0x17ec04583bb05e2) (w 0x12c01d803f05a6 0x35a014c02f00e2 0x40d981210072 0x5401f817d0052)) (q (w 0x874144402980e2 0xc6432a86d70026 0x54c33687150e1e 0xaa4024808905e6) (w 0x64412c81a1034a 0x1a54332880d0796 0x1d340fb800b0826 0x16bc07d80071076)))) (q (q (q (w 0x1b42ba85f90012 0xfc10f853905a6 0x2e0148071002a 0x2c009c0570051) (w 0xa405380290b76 0x2e01485bb0026 0x1b43af80b90e15 0x17ec4724013811e)) (q (w 0x240cd87030d36 0x4c0d9801b0172 0xa401f800b0b76 0xa7a005c01500e2) (w 0x1eb2009c00b019a 0x1ea408185c1010a 0xfc2e187a30222 0x1e8c06f8002802b))) (q (q (w 0x1ed400a817d0b86 0x2c095800b0026 0x712005c00b006e 0x240414040138086) (w 0x5612781cb01e6 0x208400a803d0521 0x1be4460801d00e6 0x543b284910ba2)) (q (w 0x17d4410831b02be 0x2c01f81930a6a 0x6f200ac17d0082 0x10412785c10b86) (w 0x740418764803b 0x104005803f0a6a 0x560be80150986 0xa6261849116e5)))))) (q (q (q (q (q (w 0x3f418d85bb0029 0x7600e800a802b 0x9ac04f811b092d 0x102400884050a3a) (w 0x65a008c06b05be 0xbe1dd81b901f2 0xde00d85bb0fad 0x174437c88c104fd)) (q (w 0x17d401f8535002a 0x104248882f0082 0x2bc0be801d0eca 0x18c4014015806e) (w 0xde0038146803b 0x7b200ec01d1125 0xe610b832f02be 0x60a01bc903006d))) (q (q (w 0x93c01dc019129e 0xdc01985c10066 0x5f400082fe806f 0xc940878182807b) (w 0xf42e0824f0032 0x2201bc0370276 0x1c401889300c6 0x1060bd8030807b)) (q (w 0x4201cc039019d 0x16fc0678011865e 0xcc2e181f10fea 0xeec1788a3908de) (w 0xe426181ba8087 0x14d42ba8043091a 0xf4237803302fa 0xdc23780330082)))) (q (q (q (w 0xcc020803d03e6 0x2c00a803708de 0x7341f44039807e 0x1e403781d7005e) (w 0x1c643b383bb0ec2 0x17e42ba877703d2 0x240be80010366 0xbc1928180805f)) (q (w 0x43bb85af03d2 0x451d402f82fa 0x10e0be802f007b 0x10a022c5870465) (w 0x2c01b802f003e 0x540be8001007e 0x2df4205402f8072 0xe5a018c01d0062))) (q (q (w 0x2c01880090b5e 0x20cc2f14031807e 0xc401d8032806f 0x182018c00b049e) (w 0x23448140398a6a 0xc6018800b0077 0x1bc2021c01b01b5 0x12604f80a10fde)) (q (w 0x8c17881cb01e6 0x68406580488097 0x1a6c36183c7023e 0x130c0d387150e1e) (w 0xb3c01182f10096 0x1222011c3870bf2 0x17e429b802301e2 0x160451c8041059e))))) (q (q (q (q (w 0x5a011c3bb05e2 0x242c011884d0b8e 0x200c449801d0012 0xcc0208015007e) (w 0xbc018800b08de 0xcc021401782fa 0x16fc008402388de 0xcc0a185c30386)) (q (w 0xbc41dd8a3908de 0xe400580310046 0x5c0f9803f002a 0x46017817d0016) (w 0x5e00082950eed 0x1400b801f0079 0x5f4000802f0022 0x641cb4005802a))) (q (q (w 0x1400585a9049e 0x5f40008121014a 0x482008c005002a 0x540be80010076) (w 0x5e00580050022 0x11bc01985c309a5 0x484008801b002e 0x2c0be8001000a)) (q (w 0x16ec0044001802a 0xfc2d68019003a 0x16cc000800b049e 0x2e2e180058002) (w 0x2008c5bb0001 0x46008800500ae 0x44005801f0ec1 0x16ec3f5400b800a)))) (q (q (q (w 0x54431b819a8023 0xfc00085bb0aea 0x17dc005801b0252 0x6c0088005002a) (w 0x600085b30002 0x162d780070eed 0xbbc0754007828e 0x15d425f81ba8017)) (q (w 0x112008c48f0a72 0x67c00880bd05ea 0x3dc0a4826100fa 0x16c0a68069007e) (w 0xeec42681970002 0x1ed4449800712b2 0x472003c1470b5e 0x461dd806905de))) (q (q (w 0x51c2d78959000e 0x41c13040078002 0x5e05a83db002b 0x51c2d780671005) (w 0x1e000814d000e 0xf9c0b284270229 0x87c07a802d030a 0x76082800100d2)) (q (w 0x741a180e1008d 0x1a40a685bb0b5a 0x1c00b801d8002 0x1e0008069029a) (w 0xfc42689690135 0x460088958802f 0x49a00fc2e70529 0xf641418053004a)))))))) (q (q (q (q (q (q (w 0xcac17d819f013a 0x8e099806901e6 0x25a402881b70339 0x224c2c081f7109a) (w 0x8c3bb8011007e 0x51c02d801f0f6a 0x1e003800105fa 0x19c0f7832d1005)) (q (w 0x1c0a382e70266 0x16ec0a340078002 0x73a003c0070023 0x3a00ac31f002a) (w 0x2012007c1fb0aea 0x16bc0a3401f80be 0xfc00780088047 0x2ec0a0400f8f6a))) (q (q (w 0x180c06980be804b 0xe54161839302f2 0x9c048402d83b6 0x200c0ea84f1048e) (w 0x1544268387005a 0x20428683f107d6 0x195436b82cb127a 0x1c54387821b0c92)) (q (w 0x75c2f1813d0e12 0x74419580dd004a 0x143bb81f70b02 0x20ec00083bd007e) (w 0x2132002c4c30e9a 0x21d41dd811f0016 0x2b42f1870f0d86 0x2e9c43480d90986)))) (q (q (q (w 0x3c0028001007e 0x8c3da889310d2 0x19a002c011000e 0x170c00240078412) (w 0x1dc13980548017 0x71c342866f0696 0x543e9400f83ee 0x401a81d10036)) (q (w 0x1a40a683da8023 0x1d84003802a802b 0x4600580010022 0x7dc00285f50539) (w 0x1e8a008c03f0022 0x2c000801100be 0x2e000800b003e 0xeec23f807f0389))) (q (q (w 0xfc0a4870b1206 0x46002800b0002 0x17440898a970dfd 0xb0413084910566) (w 0x400e8015036a 0x240a00ac03f0a7a 0x6d438585bf0026 0x6c0088015012a)) (q (w 0x15d400285f50016 0x2e45004011807e 0x15d400880070036 0xfc29e80010bea) (w 0xa003c00b000a 0x66410540038776 0x1c00080038006 0x7dc07f4007800a))))) (q (q (q (q (w 0x1c01f85810bea 0x140008003000a 0xeec2e088768007 0xb92003c0050006) (w 0x1400180070332 0x12043b440038002 0x1ddc2d681750eda 0x160e9847f0186)) (q (w 0x12003c3350185 0x1c3bb876f066e 0x972002c1d308fe 0x3ec0c78169131e) (w 0x47c0a7886912aa 0x5142f1870f0d86 0xfa40658ba7097e 0x2ec07382f10142))) (q (q (w 0x15bc04c8065066a 0x524049884d01ee 0x400181350046 0x174004400b807e) (w 0x3dc2b7814d033e 0x4601f884d0002 0x2401b85810411 0xfac008801b0986)) (q (w 0x14003821f10d2 0x264049884d0016 0x8c00c8777066a 0x15bc127803f026a) (w 0x5240e9800301ee 0xca40a340058002 0x2e0cf8146800f 0x11ac101812f0041)))) (q (q (q (w 0x5cc0b683f10c02 0x9cc13780bf00aa 0xd2c1a681a304e2 0x1c4c10d80750c92) (w 0x178c36187090e2a 0x160406c84c302ae 0x2c0a38209021a 0x1d3441d8007018e)) (q (w 0x75c127802301d2 0x5242b78005012e 0x41c380bb01ee 0x160438003007e) (w 0xf641eb81bf092d 0x15bc2c381de800f 0x524073807d029a 0x400180bb01ee))) (q (q (w 0x4619480ce8017 0xbc4050814502dd 0x4c092815c8027 0x240c00880c7033e) (w 0xfc005856f0a6a 0x3dc07380b5000a 0x4d400081490006 0x17940b587108017)) (q (w 0xfa402c84bf08a6 0xbc400d815c8027 0x4406382090026 0x17d429a85751206) (w 0x2d40028003007e 0x4d4000814903a6 0x6606887d4802b 0x16c014857f0ed1)))))) (q (q (q (q (q (w 0x4c17882ef061e 0x4406381691206 0x1400185f50a6a 0x5240e980b50176) (w 0xfc2c081350002 0x16043800b002a 0x142e182971125 0xc0808005100a)) (q (w 0x76408440038002 0x2409a8093002e 0x16a419587b510d2 0xc1e685b30292) (w 0x16a41a140058002 0x1600180050b6a 0x2354000832b019e 0x21c00180050b9a))) (q (q (w 0x111a002c00100be 0x4d40ec83e901aa 0xcd419b814907a6 0x2f2005c0870b66) (w 0x296a008c187018a 0x24434884d086e 0x3400880a3019e 0x111c23f82ef0156)) (q (w 0x39c1e981d907d2 0x78c05d80f70292 0x48c2d9800b0776 0xc7419b8329007e) (w 0x400283350242 0x33c1cb400b8006 0xc168800a801b 0xcdc194800c8017)))) (q (q (q (w 0xf340f18005063a 0xa002c0010016 0x3040b3400b8b52 0x3c004401197aa) (w 0x643da883b0e9a 0xe1c067800f807e 0x8a40058097016a 0xf7c05b80a90022)) (q (w 0x2ec0a481d3000a 0x45a008c0010006 0x16d40084007800e 0x140018001000e) (w 0xdcc005800e8023 0x441b181390246 0x52404b83870006 0xdcc05a80cf0002))) (q (q (w 0x21c00180010022 0x31c0a480068017 0x2134177842c800f 0x21a41dd805d03b2) (w 0x48c00485a9001a 0xdcc067800706e6 0x2c085803f000e 0x16cc0008003000a)) (q (w 0xf4404340038006 0x1400580070006 0xe2db80018002 0x2002c5b10001) (w 0x58400040078b72 0x603d80008013 0x10a005c04d0fad 0x3e02f800d800e))))) (q (q (q (w 0x3c0be801b0015 0x1ac004400b8006 0x2c408c40018002 0x13c0d74009881a) (w 0x78413d864b0cc2 0x12942b08751031a 0x19ac34d85430786 0x260437c88c10e06)) (q (w 0x243ed85f7091a 0x1e843ec812905fa 0x1fac3eb8001173e 0x3c00d800302fa) (w 0xf22004c00d0016 0x1bec4c040118a3e 0x17dc00887db091a 0x1fac3eb87a10986))) (w 0x6c000800302fa 0x34005800f0012 0x1c0a38005000e 0x2fe))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h48 h56 h58 h59 h63 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4045,(R u1 Z3 1),(R u1 Z3 1)⟩,Z882,Z1765,Z3319⟩,⟨⟨(R u7 Z305 7),(R Z4151 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1072 u69 69) u117 117),Z2225,Z3572⟩,⟨Z485,(R u59 Z1361 59),Z2553,Z3863⟩,⟨Z700,Z1546,Z2771,Z3962⟩⟩,⟨⟨⟨Z61,Z4067,Z61,Z61⟩,Z906,Z1850,Z3372⟩,⟨(R u7 Z342 7),Z1129,Z2257,Z3635⟩,⟨Z538,Z1427,(R (R Z2644 u113 113) u123 123),Z3900⟩,⟨Z758,Z1584,(R u56 Z2882 56),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z952,(R u37 Z1909 37),Z3434⟩,⟨(R (R Z410 u25 25) u41 41),Z1182,Z2346,Z3708⟩,⟨Z579,Z1443,(R u56 Z2664 56),Z3924⟩,⟨Z795,(R (R Z1627 u28 28) u30 30),(R u59 (R u57 Z3002 57) 59),Z4005⟩⟩,⟨⟨⟨Z182,Z4132,Z182,Z182⟩,Z1017,Z2135,Z3505⟩,⟨Z459,Z1220,Z2414,Z3821⟩,⟨(R u109 Z632 109),Z1529,(R u37 Z2703 37),Z3943⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1666 1) 37),(R (R (R Z3181 u30 30) u58 58) u61 61),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4050,(R u65 Z19 65),(R u65 Z19 65)⟩,Z887,(R (R Z1814 u97 97) u103 103),Z3325⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4156,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1098 u30 30),Z2232,Z3596⟩,⟨Z496,(R Z1388 u89 89),(R (R Z2565 u49 49) u58 58),Z3873⟩,⟨(R u7 Z707 7),Z1554,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3966⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4073,(R u65 Z66 65),(R u65 Z66 65)⟩,Z912,Z1858,Z3382⟩,⟨(R u71 Z363 71),(R u7 Z1146 7),Z2262,Z3656⟩,⟨Z546,Z1431,(R u56 Z2648 56),Z3904⟩,⟨Z770,Z1589,(R u122 (R u121 Z2973 121) 122),Z3987⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,Z961,(R u37 Z1914 37),Z3458⟩,⟨(R (R Z436 u89 89) u105 105),Z1193,(R u109 Z2356 109),Z3716⟩,⟨Z593,Z1447,Z2675,Z3928⟩,⟨Z799,(R Z1631 u28 28),(R u59 (R u57 Z3015 57) 59),Z4011⟩⟩,⟨⟨⟨Z186,Z4137,Z186,Z186⟩,Z1021,(R (R Z2142 u41 41) u58 58),Z3512⟩,⟨Z469,(R (R (R Z1309 u25 25) u28 28) u30 30),Z2462,Z3827⟩,⟨Z652,Z1533,(R u56 Z2754 56),Z3948⟩,⟨Z866,Z1724,Z3257,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,Z894,Z1829,Z3331⟩,⟨⟨(R u71 Z327 71),(R Z4161 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1113,Z2239,Z3613⟩,⟨Z519,(R Z1392 u123 123),Z2594,Z3877⟩,⟨(R u7 Z722 7),Z1559,Z2850,Z3972⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4078 u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,Z1869,Z3388⟩,⟨(R u71 Z367 71),(R u71 Z1163 71),Z2268,Z3665⟩,⟨(R Z569 u28 28),Z1435,(R u56 Z2653 56),Z3908⟩,⟨(R Z782 u48 48),Z1594,(R u122 (R u121 Z2977 121) 122),Z3993⟩⟩,⟨⟨⟨Z161,(R Z4113 u63 63),Z161,Z161⟩,(R Z991 u28 28),(R u37 (R u7 Z1974 7) 37),Z3472⟩,⟨Z446,Z1199,(R u109 Z2365 109),Z3756⟩,⟨Z597,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2682,Z3935⟩,⟨Z803,Z1635,(R (R Z3078 u28 28) u58 58),(R Z4016 u63 63)⟩⟩,⟨⟨⟨Z247,Z4141,Z247,Z247⟩,Z1028,(R Z2192 u41 41),Z3531⟩,⟨Z477,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2476,Z3853⟩,⟨(R Z675 u30 30),Z1538,Z2760,(R Z3953 u48 48)⟩,⟨Z873,Z1729,(R (R Z3262 u123 123) u128 128),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4060,(R u1 Z41 1),(R u1 Z41 1)⟩,Z902,Z1839,Z3337⟩,⟨(R u7 Z336 7),Z1125,Z2253,Z3617⟩,⟨Z525,Z1423,Z2630,Z3895⟩,⟨(R u71 Z742 71),Z1580,(R u56 Z2874 56),Z3977⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4091,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z945,(R u37 Z1880 37),Z3425⟩,⟨Z386,(R u71 Z1171 71),(R u109 (R u101 Z2311 101) 109),Z3689⟩,⟨Z573,Z1439,(R u56 Z2660 56),Z3919⟩,⟨Z788,Z1600,(R u122 (R u121 Z2981 121) 122),(R Z3998 u63 63)⟩⟩,⟨⟨⟨Z178,Z4120,Z178,Z178⟩,(R Z996 u28 28),Z2055,Z3491⟩,⟨Z453,Z1209,(R (R (R Z2406 u45 45) u48 48) u63 63),Z3780⟩,⟨Z605,(R Z1497 u125 125),Z2693,Z3939⟩,⟨(R u1 Z817 1),(R Z1655 u128 128),(R (R Z3103 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4146 u63 63),(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1049 u5 5),(R (R Z2220 u105 105) u123 123),Z3566⟩,⟨Z481,(R u122 Z1330 122),(R Z2485 u128 128),Z3859⟩,⟨Z696,Z1542,(R u56 Z2767 56),Z3958⟩,⟨Z878,Z1754,(R u56 Z3279 56),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4047,(R u1 Z9 1),(R u1 Z9 1)⟩,Z883,Z1791,Z3321⟩,⟨⟨(R u7 Z306 7),(R (R Z4152 u48 48) u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1073 u69 69) u117 117),Z2226,Z3589⟩,⟨Z490,(R (R Z1362 u25 25) u28 28),Z2560,Z3864⟩,⟨Z701,Z1548,Z2772,Z3963⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,Z907,Z1853,Z3373⟩,⟨(R u7 Z343 7),(R u7 Z1137 7),Z2258,Z3644⟩,⟨Z540,Z1428,(R Z2645 u123 123),Z3901⟩,⟨Z759,Z1585,(R u56 Z2883 56),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4105,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z954,(R u37 Z1910 37),Z3436⟩,⟨(R u65 Z415 65),Z1187,Z2348,Z3710⟩,⟨Z580,Z1444,(R u56 Z2665 56),(R Z3925 u48 48)⟩,⟨Z796,(R (R Z1628 u28 28) u30 30),(R u59 (R u57 Z3003 57) 59),Z4008⟩⟩,⟨⟨⟨Z183,(R Z4133 u48 48),Z183,Z183⟩,Z1018,(R (R Z2138 u41 41) u58 58),Z3506⟩,⟨Z460,Z1222,Z2418,Z3823⟩,⟨(R u109 Z635 109),Z1530,(R u37 Z2716 37),Z3944⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u1 Z1672 1) 37),(R (R (R Z3183 u30 30) u58 58) u61 61),(R Z4027 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,Z889,(R (R Z1817 u97 97) u103 103),Z3326⟩,⟨⟨(R u71 Z319 71),(R Z4157 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1100 u30 30),Z2233,Z3610⟩,⟨Z497,(R (R Z1389 u89 89) u123 123),(R (R Z2566 u49 49) u58 58),Z3874⟩,⟨(R u7 Z710 7),Z1555,Z2806,Z3968⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4074,(R u65 Z67 65),(R u65 Z67 65)⟩,Z913,Z1866,Z3384⟩,⟨(R u71 Z364 71),(R u7 Z1148 7),Z2264,Z3658⟩,⟨Z547,Z1432,Z2650,Z3905⟩,⟨Z772,Z1590,(R u122 (R u121 Z2974 121) 122),Z3990⟩⟩,⟨⟨⟨Z155,Z4109,Z155,Z155⟩,Z964,(R u37 (R u7 Z1962 7) 37),Z3469⟩,⟨Z440,Z1194,(R u109 Z2358 109),Z3745⟩,⟨Z594,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2676,Z3929⟩,⟨Z800,(R (R Z1632 u28 28) u30 30),(R (R u59 Z3024 59) u63 63),Z4012⟩⟩,⟨⟨⟨Z187,Z4138,Z187,Z187⟩,Z1022,(R Z2143 u58 58),Z3515⟩,⟨Z470,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2463,Z3828⟩,⟨Z653,Z1534,(R u56 Z2755 56),Z3949⟩,⟨Z868,Z1726,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,Z895,Z1830,Z3333⟩,⟨⟨(R u71 Z328 71),Z4165,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1114,Z2243,Z3614⟩,⟨Z520,(R (R Z1393 u89 89) u123 123),(R u59 Z2612 59),Z3878⟩,⟨(R u71 Z736 71),Z1564,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z3973 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,Z919,Z1870,Z3390⟩,⟨(R u71 Z368 71),(R u71 Z1165 71),Z2269,Z3666⟩,⟨(R Z570 u28 28),Z1436,(R u56 Z2654 56),Z3910⟩,⟨(R Z783 u48 48),Z1595,(R u122 (R u121 Z2978 121) 122),Z3994⟩⟩,⟨⟨⟨Z162,Z4114,Z162,Z162⟩,(R Z992 u28 28),Z2011,Z3475⟩,⟨Z447,(R u56 Z1200 56),Z2367,Z3763⟩,⟨Z598,Z1487,Z2683,Z3936⟩,⟨Z804,Z1638,(R u122 Z3092 122),Z4017⟩⟩,⟨⟨⟨Z261,Z4142,Z261,Z261⟩,Z1032,Z2205,Z3534⟩,⟨Z478,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2482 u128 128),Z3854⟩,⟨(R Z678 u30 30),Z1539,Z2762,Z3954⟩,⟨Z875,Z1732,(R (R Z3263 u123 123) u125 125),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4062,(R u1 Z42 1),(R u1 Z42 1)⟩,Z903,Z1842,Z3339⟩,⟨(R u7 Z339 7),Z1126,Z2254,Z3619⟩,⟨Z526,Z1424,Z2639,Z3896⟩,⟨(R u71 Z748 71),Z1581,(R u56 Z2875 56),Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4097,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3427⟩,⟨Z387,(R u71 Z1172 71),(R u109 (R u101 Z2317 101) 109),Z3690⟩,⟨Z575,Z1440,Z2661,Z3921⟩,⟨Z790,Z1603,(R u122 (R u121 Z2982 121) 122),Z3999⟩⟩,⟨⟨⟨Z179,Z4126,Z179,Z179⟩,Z999,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3495⟩,⟨Z454,Z1210,(R u109 Z2409 109),Z3782⟩,⟨Z628,(R (R Z1498 u89 89) u125 125),(R Z2694 u120 120),Z3940⟩,⟨(R (R Z833 u25 25) u49 49),(R Z1656 u128 128),Z3158,Z4022⟩⟩,⟨⟨⟨Z285,(R Z4147 u48 48),Z285,Z285⟩,Z1050,(R Z2221 u123 123),Z3568⟩,⟨Z482,(R Z1335 u89 89),(R Z2486 u128 128),Z3860⟩,⟨Z697,Z1543,(R u56 Z2768 56),(R Z3959 u63 63)⟩,⟨Z879,(R (R Z1759 u97 97) u102 102),(R u56 Z3282 56),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4048,(R u1 Z10 1),(R u1 Z10 1)⟩,Z884,Z1799,Z3322⟩,⟨⟨(R u7 Z315 7),Z4153,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1075 u69 69) u117 117),Z2227,Z3593⟩,⟨Z491,Z1373,(R (R Z2562 u49 49) u58 58),Z3866⟩,⟨Z702,Z1551,Z2773,Z3964⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,Z908,Z1854,Z3375⟩,⟨(R u71 Z361 71),(R u7 Z1139 7),Z2259,Z3651⟩,⟨Z541,Z1429,(R (R Z2646 u113 113) u123 123),Z3902⟩,⟨Z761,Z1586,(R u56 Z2884 56),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4106,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z956,(R u37 Z1912 37),Z3437⟩,⟨(R u65 Z418 65),(R u56 Z1189 56),Z2349,Z3712⟩,⟨Z581,Z1445,(R u56 Z2666 56),(R Z3926 u48 48)⟩,⟨Z797,(R (R Z1629 u28 28) u30 30),(R u59 (R u57 Z3013 57) 59),Z4009⟩⟩,⟨⟨⟨Z184,Z4134,Z184,Z184⟩,Z1019,(R (R Z2140 u41 41) u58 58),Z3509⟩,⟨Z462,Z1225,(R u109 Z2420 109),Z3824⟩,⟨(R u109 Z641 109),Z1531,(R (R Z2722 u49 49) u61 61),Z3945⟩,⟨Z864,Z1712,(R (R Z3184 u30 30) u58 58),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4053,(R u65 Z22 65),(R u65 Z22 65)⟩,Z891,Z1818,Z3327⟩,⟨⟨(R u71 Z320 71),Z4159,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1102 u30 30),Z2237,Z3611⟩,⟨Z500,(R (R Z1390 u89 89) u123 123),(R Z2567 u58 58),Z3875⟩,⟨(R u7 Z713 7),Z1556,(R u56 Z2813 56),Z3969⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4076,(R u65 Z68 65),(R u65 Z68 65)⟩,Z915,Z1867,Z3385⟩,⟨(R u71 Z365 71),(R u7 Z1149 7),Z2266,Z3661⟩,⟨Z557,Z1433,Z2651,Z3906⟩,⟨Z775,Z1591,(R u122 (R u121 Z2975 121) 122),Z3991⟩⟩,⟨⟨⟨Z158,Z4111,Z158,Z158⟩,Z966,(R u37 (R u7 Z1971 7) 37),Z3470⟩,⟨Z443,(R u56 Z1195 56),(R u109 Z2359 109),Z3746⟩,⟨Z595,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2677,Z3933⟩,⟨Z801,Z1633,Z3052,Z4014⟩⟩,⟨⟨⟨Z189,(R Z4139 u63 63),Z189,Z189⟩,Z1023,(R Z2165 u105 105),Z3524⟩,⟨Z472,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2465,Z3829⟩,⟨Z654,Z1536,(R u56 Z2757 56),Z3951⟩,⟨Z869,Z1727,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4033 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4058 u48 48),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z897,Z1831,Z3335⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z4166 u63 63),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,Z1123,Z2250,Z3615⟩,⟨Z522,Z1421,Z2626,Z3879⟩,⟨(R u71 Z739 71),Z1565,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3974⟩⟩,⟨⟨⟨Z87,Z4087,Z87,Z87⟩,Z922,(R u37 Z1873 37),Z3401⟩,⟨(R u71 Z369 71),(R u71 Z1167 71),Z2273,Z3668⟩,⟨(R Z571 u28 28),Z1437,(R u56 Z2658 56),Z3913⟩,⟨Z785,Z1597,(R u122 (R u121 Z2979 121) 122),Z3996⟩⟩,⟨⟨⟨Z163,Z4116,Z163,Z163⟩,(R Z994 u28 28),(R u56 Z2030 56),Z3477⟩,⟨Z450,(R u56 Z1201 56),Z2368,Z3776⟩,⟨Z599,(R (R Z1495 u89 89) u125 125),Z2688,(R Z3937 u63 63)⟩,⟨Z811,Z1653,(R u122 Z3093 122),Z4018⟩⟩,⟨⟨⟨Z264,Z4144,Z264,Z264⟩,Z1038,(R (R Z2217 u105 105) u123 123),Z3563⟩,⟨Z479,Z1328,Z2483,Z3857⟩,⟨Z680,Z1540,(R u56 Z2764 56),Z3955⟩,⟨Z876,Z1734,(R u56 Z3275 56),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4063,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,Z1843,Z3351⟩,⟨(R u7 Z340 7),Z1127,Z2255,Z3620⟩,⟨Z529,Z1425,(R (R Z2641 u113 113) u123 123),Z3897⟩,⟨(R u71 Z749 71),Z1582,(R u56 Z2880 56),(R Z3979 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4099,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z948,(R u37 Z1906 37),Z3428⟩,⟨(R u1 Z392 1),(R u71 Z1174 71),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3691⟩,⟨Z576,Z1441,Z2662,Z3922⟩,⟨Z791,Z1606,(R u122 Z2998 122),Z4000⟩⟩,⟨⟨⟨Z180,Z4128,Z180,Z180⟩,Z1002,Z2117,Z3500⟩,⟨Z455,Z1213,(R u109 Z2411 109),Z3783⟩,⟨(R u109 Z629 109),(R (R Z1499 u89 89) u125 125),(R Z2696 u120 120),Z3941⟩,⟨(R u65 Z840 65),(R Z1657 u128 128),(R (R Z3179 u58 58) u61 61),Z4023⟩⟩,⟨⟨⟨Z287,(R Z4148 u48 48),Z287,Z287⟩,Z1051,(R (R Z2222 u105 105) u123 123),Z3569⟩,⟨Z483,Z1341,(R Z2487 u128 128),Z3861⟩,⟨Z698,Z1544,(R u56 Z2769 56),Z3960⟩,⟨Z880,(R (R Z1761 u97 97) u102 102),Z3317,(R Z4043 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4049 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z885,(R (R Z1813 u97 97) u103 103),Z3324⟩,⟨⟨(R u7 Z316 7),Z4155,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1076,Z2231,Z3594⟩,⟨Z493,Z1384,(R (R Z2563 u49 49) u58 58),Z3868⟩,⟨Z704,Z1553,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3965⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4072 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,Z909,Z1857,Z3380⟩,⟨(R u71 Z362 71),(R u7 Z1143 7),Z2260,Z3653⟩,⟨Z545,Z1430,Z2647,Z3903⟩,⟨Z764,Z1588,(R u56 Z2885 56),Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4107 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,(R u37 Z1913 37),Z3439⟩,⟨(R u65 Z424 65),(R u56 Z1191 56),(R (R Z2353 u45 45) u48 48),Z3713⟩,⟨Z588,Z1446,Z2667,Z3927⟩,⟨Z798,(R Z1630 u30 30),(R u59 (R u57 Z3014 57) 59),(R Z4010 u48 48)⟩⟩,⟨⟨⟨Z185,Z4135,Z185,Z185⟩,Z1020,(R (R Z2141 u41 41) u58 58),Z3510⟩,⟨Z467,Z1288,(R u109 Z2424 109),Z3825⟩,⟨(R u109 Z644 109),Z1532,Z2753,Z3946⟩,⟨Z865,Z1723,(R (R Z3208 u125 125) u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z892,Z1824,Z3328⟩,⟨⟨(R u71 Z321 71),Z4160,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1110,Z2238,Z3612⟩,⟨Z515,(R (R Z1391 u89 89) u123 123),(R Z2590 u113 113),Z3876⟩,⟨(R u7 Z716 7),Z1558,(R Z2832 u63 63),Z3971⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4077,(R u65 Z69 65),(R u65 Z69 65)⟩,Z916,Z1868,Z3386⟩,⟨(R u71 Z366 71),(R u71 Z1161 71),Z2267,Z3663⟩,⟨Z564,Z1434,(R u56 Z2652 56),Z3907⟩,⟨(R Z780 u48 48),Z1592,(R u122 (R u121 Z2976 121) 122),(R Z3992 u48 48)⟩⟩,⟨⟨⟨Z160,Z4112,Z160,Z160⟩,Z970,(R u37 (R u7 Z1973 7) 37),Z3471⟩,⟨Z444,(R u56 Z1197 56),(R u109 Z2362 109),Z3750⟩,⟨Z596,(R (R Z1471 u30 30) u61 61),Z2681,Z3934⟩,⟨Z802,Z1634,(R u59 Z3058 59),Z4015⟩⟩,⟨⟨⟨Z190,(R Z4140 u48 48),Z190,Z190⟩,Z1025,Z2170,Z3530⟩,⟨Z473,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2472,Z3830⟩,⟨Z657,Z1537,Z2758,Z3952⟩,⟨Z871,Z1728,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨Z35,Z4059,Z35,Z35⟩,Z901,Z1834,Z3336⟩,⟨⟨Z334,(R Z4167 u63 63),Z334,Z334⟩,Z1124,Z2251,Z3616⟩,⟨Z523,Z1422,Z2627,Z3881⟩,⟨(R u71 Z740 71),(R Z1579 u63 63),(R u56 Z2872 56),Z3975⟩⟩,⟨⟨⟨Z88,(R Z4089 u48 48),Z88,Z88⟩,Z943,(R u37 Z1876 37),Z3412⟩,⟨(R u71 Z370 71),(R u71 Z1169 71),(R u109 (R u101 Z2304 101) 109),Z3670⟩,⟨(R Z572 u28 28),Z1438,(R u56 Z2659 56),Z3915⟩,⟨Z787,Z1598,(R u122 (R u121 Z2980 121) 122),Z3997⟩⟩,⟨⟨⟨Z164,(R Z4118 u48 48),Z164,Z164⟩,(R Z995 u28 28),(R Z2033 u48 48),Z3488⟩,⟨Z452,(R u56 Z1202 56),Z2371,Z3778⟩,⟨Z602,(R (R Z1496 u89 89) u125 125),Z2689,(R Z3938 u63 63)⟩,⟨(R u1 Z814 1),(R Z1654 u128 128),(R u122 Z3094 122),Z4019⟩⟩,⟨⟨⟨Z267,Z4145,Z267,Z267⟩,(R Z1046 u5 5),(R (R Z2219 u105 105) u123 123),Z3564⟩,⟨Z480,(R u122 Z1329 122),(R Z2484 u128 128),Z3858⟩,⟨Z689,Z1541,(R u56 Z2766 56),Z3957⟩,⟨Z877,Z1735,Z3277,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4064 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z905,Z1845,Z3353⟩,⟨(R u7 Z341 7),Z1128,Z2256,Z3632⟩,⟨Z535,Z1426,(R (R Z2642 u113 113) u123 123),Z3899⟩,⟨(R u71 Z751 71),Z1583,(R u56 Z2881 56),Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4101 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z950,(R u37 Z1907 37),Z3433⟩,⟨(R u1 Z398 1),(R u71 Z1175 71),Z2329,Z3696⟩,⟨Z577,Z1442,Z2663,Z3923⟩,⟨Z794,Z1614,(R u59 (R u57 Z3001 57) 59),Z4002⟩⟩,⟨⟨⟨Z181,(R Z4130 u63 63),Z181,Z181⟩,Z1004,Z2128,Z3501⟩,⟨Z456,Z1219,(R u109 Z2412 109),Z3801⟩,⟨Z631,Z1527,(R Z2699 u120 120),Z3942⟩,⟨(R u65 Z843 65),(R Z1658 u128 128),(R (R (R Z3180 u30 30) u58 58) u61 61),Z4025⟩⟩,⟨⟨⟨Z290,(R Z4150 u48 48),Z290,Z290⟩,Z1054,Z2223,Z3570⟩,⟨Z484,(R u59 Z1359 59),Z2541,Z3862⟩,⟨Z699,Z1545,Z2770,Z3961⟩,⟨Z881,(R (R Z1763 u97 97) u102 102),Z3318,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
