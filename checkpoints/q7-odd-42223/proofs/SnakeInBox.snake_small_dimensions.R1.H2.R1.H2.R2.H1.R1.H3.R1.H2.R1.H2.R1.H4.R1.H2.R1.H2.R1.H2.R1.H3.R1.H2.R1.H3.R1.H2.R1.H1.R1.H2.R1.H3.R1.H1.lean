import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2480834 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 9371806279240076607646) (lf 123709622460577)) (node (node (lf 5435957261) (lf 102266661453876) (lf 5435957261) (lf 5435957261)) (lf 97318121808009) (lf 8560262138234951729288) (lf 128108474212521)) (node (lf 100615582834835) (lf 97318524526761) (lf 119311307415701) (lf 549504032302579762)) (node (lf 10805829787) (lf 101717107875993) (lf 8255168603) (lf 9445881521099734106302))) (node (node (node (lf 10000343173) (lf 3244383) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 55530505183301) (lf 15772475619)) (node (node (lf 1204243) (lf 1490998) (lf 1204243) (lf 1204243)) (lf 129204227498147) (lf 7315628109) (lf 59930162339885)) (node (lf 396334361072549908) (lf 3557187619) (lf 9076798002144061571270) (lf 9224480056518695862450)) (node (lf 53330676293657) (lf 12550824107) (lf 123709890978005) (lf 3285391))) (node (node (node (lf 9740061028098951421956) (lf 92369177608216) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 56628540203047) (lf 125908377182341) (lf 9003074085041038983332)) (node (node (lf 46732801155093) (lf 1572928) (lf 46732801155093) (lf 46732801155093)) (lf 15906218125) (lf 1513262256791060496) (lf 17114718443)) (node (lf 7969822190145161576596) (lf 6863008549520194945170) (lf 5973401625) (lf 17114783975)) (node (lf 123705863905425) (lf 35738356244511) (lf 69825364418591) (lf 3178773))) (node (node (node (lf 1207006482650996740) (lf 117659019165736) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1384489) (lf 44535120453641) (lf 57731273498665)) (node (node (lf 12147925125) (lf 125358687682646) (lf 12147925125) (lf 12147925125)) (lf 12819226795) (lf 6107586579) (lf 1153052362330144976)) (node (lf 1319061) (lf 105015642841255) (lf 119311441666201) (lf 16846119099)) (node (lf 15235080355) (lf 106115691405471) (lf 53332690051153) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (lf 88255274414894044026257412) (lf 4362584112) (lf 9445746397716005126304)) (node (node (lf 3288604689) (lf 117659824472116) (lf 3288604689) (lf 3288604689)) (lf 8560081976655523119240) (lf 876621) (lf 7315742763)) (node (lf 118209782161559) (lf 12953460911) (lf 9002984002601856041108) (lf 2007251)) (node (lf 10671579287) (lf 864792845495992488) (lf 16846135515) (lf 9408965512754617893054))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 55531042086981) (lf 55531981545509)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 837765199746654370) (lf 14832771277) (lf 15906726061)) (node (lf 88520954929301) (lf 3691405331) (lf 9076798002144061472918) (lf 134705476960436)) (node (lf 12953329823) (lf 12953542829) (lf 15101305045) (lf 3178761))) (node (node (node (lf 92918464454789) (lf 116558433779736) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707747) (lf 1630279) (lf 4353927054535982596134)) (node (node (lf 10268876947) (lf 123158724870216) (lf 10268876947) (lf 10268876947)) (lf 4228259887) (lf 14027432081) (lf 17114718383)) (node (lf 1269787) (lf 29140413874196) (lf 5973385289) (lf 16577781943)) (node (lf 2617548835) (lf 69823350956087) (lf 123710025195735) (lf 3277079))) (node (node (node (lf 13758505101) (lf 1376296) (lf 13758505101) (lf 13758505101)) (lf 216195324652584968) (lf 3837319128084159971336) (lf 7047258185)) (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 14295916691) (lf 1153052362061512880)) (node (lf 14832279693) (lf 135801968320663) (lf 123709622395033) (lf 69826438225983)) (node (lf 29139809902627) (lf 140200686117047) (lf 436900847076180000) (lf 3309867)))) (node (node (node (node (lf 1409359877) (lf 3211601) (lf 1409359877) (lf 1409359877)) (lf 99517413499043) (lf 4362469408) (lf 6913040483)) (node (node (lf 9731940489) (lf 139650057355316) (lf 9731940489) (lf 9731940489)) (lf 32438613270563) (lf 1925325) (lf 4501501009324950700074)) (node (lf 819742003801809042) (lf 11879686289) (lf 52232641470487) (lf 2023635)) (node (lf 14966579351) (lf 279255615845777434) (lf 14698569883) (lf 17248821441))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113757855876) (lf 117111747322053) (lf 468429893160960036)) (node (node (lf 10403111059) (lf 1523770) (lf 10403111059) (lf 10403111059)) (lf 26941055131685) (lf 13758931085) (lf 15906480301)) (node (lf 119307817394327) (lf 12550840499) (lf 48934106603593) (lf 974935)) (node (lf 123708011454623) (lf 1532077) (lf 53332690034775) (lf 3195149))) (node (node (node (lf 110512261111941) (lf 139648178307096) (lf 110512261111941) (lf 110512261111941)) (lf 127005875314855) (lf 179227241136199) (lf 9076870068535266394278)) (node (node (lf 14295408787) (lf 139651399532616) (lf 14295408787) (lf 14295408787)) (lf 7449468971) (lf 15101206673) (lf 1144045712696983726)) (node (lf 14698143899) (lf 34638307680279) (lf 53332287234073) (lf 8523833435)) (node (lf 3422904355) (lf 34638576148511) (lf 123710025162911) (lf 3277083))) (node (node (node (lf 385055) (lf 105564659515436) (lf 385055) (lf 385055)) (lf 468400752277356552) (lf 110514274869385) (lf 15638257893)) (node (node (lf 47830836387863) (lf 126459138850916) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622125) (lf 981902380739747986) (lf 974931)) (node (lf 2214846491) (lf 9076626847213796245654) (lf 1008925627905540248) (lf 572024230268092478)) (node (lf 55528894275619) (lf 105015911309471) (lf 141302345490653) (lf 3309873)))) (node (node (node (node (lf 2483200005) (lf 3195229) (lf 2483200005) (lf 2483200005)) (lf 95119098552453) (lf 141300197744817) (lf 6913024035)) (node (node (lf 11879587985) (lf 116560447045686) (lf 11879587985) (lf 11879587985)) (lf 10994736881380318601250) (lf 5436448837) (lf 16040943787)) (node (lf 18143619768341) (lf 12953460881) (lf 4353827965996922093590) (lf 2056371)) (node (lf 35736342749209) (lf 549471593488007194) (lf 53332555817045) (lf 3195139))) (node (node (node (lf 22541666230281) (lf 3342703) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 125907571875973) (lf 9003074085041039229092)) (node (node (lf 46730922074131) (lf 117660629778496) (lf 46730922074131) (lf 46730922074131)) (lf 486415151055323172) (lf 53331750395977) (lf 69826438291503)) (node (lf 101715631349897) (lf 12282388643) (lf 6510288983) (lf 8523800631)) (node (lf 12953329809) (lf 105565599989932) (lf 53332690001951) (lf 3244303))) (node (node (node (lf 110512261243017) (lf 102265856147496) (lf 110512261243017) (lf 110512261243017)) (lf 127005875364007) (lf 15436792007) (lf 9076870067985174806694)) (node (node (lf 14295441557) (lf 126458065109076) (lf 14295441557) (lf 14295441557)) (lf 11879702699) (lf 6107603027) (lf 16040927441)) (node (lf 102815008776339) (lf 531458844581576742) (lf 119311441764553) (lf 17114816747)) (node (lf 12013838499) (lf 69823216672815) (lf 140202699612319) (lf 3195173))) (node (node (node (lf 1433759) (lf 125355869110316) (lf 1433759) (lf 1433759)) (lf 101716705222823) (lf 128107668971721) (lf 15638257833)) (node (node (lf 10256632915856673923090) (lf 139653412798566) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 35737416605713) (lf 414379549934632980) (lf 1007667)) (node (lf 4228112411) (lf 101717107974313) (lf 6241869907) (lf 140204578824415)) (node (lf 29139809902597) (lf 140200551833775) (lf 123709890961617) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (lf 55528357404677) (lf 1581121) (lf 9445746397716005191888)) (node (node (lf 2214731785) (lf 105565196386356) (lf 2214731785) (lf 2214731785)) (lf 128104447385737) (lf 8560262142083443769480) (lf 15638012073)) (node (lf 118207768879251) (lf 11879702701) (lf 9003002018649834406084) (lf 2023669)) (node (lf 10805829783) (lf 106115288703129) (lf 6376087579) (lf 9445881521099733975230))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 55531042054213) (lf 15504007331)) (node (node (lf 1543675923) (lf 105565599039546) (lf 1543675923) (lf 1543675923)) (lf 129205167038635) (lf 6241755149) (lf 1639370194860933196)) (node (lf 396330512580509704) (lf 3557187603) (lf 8191327264458147414166) (lf 16443547861)) (node (lf 53330676293649) (lf 12550824091) (lf 15101305051) (lf 3293443))) (node (node (node (lf 9740205143287027277828) (lf 98966247473176) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10846928735012546469922) (lf 954875284611965060) (lf 1892455)) (node (node (lf 46732801122309) (lf 139650862661696) (lf 46732801122309) (lf 46732801122309)) (lf 8707655931444491223180) (lf 14027432137) (lf 16040943791)) (node (lf 7969822186296669536392) (lf 1482805) (lf 53332287332425) (lf 17114783959)) (node (lf 123708011454617) (lf 69823350956091) (lf 12913153249393756520478) (lf 3195157))) (node (node (node (lf 9731940485) (lf 123156577386536) (lf 9731940485) (lf 9731940485)) (lf 26940786663461) (lf 44535120437257) (lf 7047274569)) (node (node (lf 14295408773) (lf 126458199326806) (lf 14295408773) (lf 14295408773)) (lf 16040452267) (lf 12470404365078758055954) (lf 1153052362330144944)) (node (lf 1319053) (lf 100617327796375) (lf 123709622493385) (lf 2089087)) (node (lf 8338730055520019054755) (lf 140200686117051) (lf 53332690051105) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 4362584096) (lf 9445746397715736690848)) (node (node (lf 5436088337) (lf 123157382692916) (lf 5436088337) (lf 5436088337)) (lf 8560118005452542083208) (lf 876635) (lf 7449960547)) (node (lf 100615985488019) (lf 97318390276241) (lf 9003002017000365523092) (lf 2007219)) (node (lf 12819095707) (lf 833265998702641304) (lf 14967070931) (lf 17249067233))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (lf 6641602578041397330052) (lf 55531042021381) (lf 57731139018789)) (node (node (lf 3422740499) (lf 123157785346106) (lf 3422740499) (lf 3422740499)) (lf 1053937981860438178) (lf 15906513101) (lf 130307900350637)) (node (lf 84122774184073) (lf 3959840803) (lf 9076798001593970114710) (lf 2023543)) (node (lf 15100813471) (lf 1581243) (lf 15101305037) (lf 3211529))) (node (node (node (lf 110510650499205) (lf 117657945423896) (lf 110510650499205) (lf 110510650499205)) (lf 127004935774371) (lf 56630687899719) (lf 4353900032388126785574)) (node (node (lf 99516071190675) (lf 125357748158536) (lf 99516071190675) (lf 99516071190675)) (lf 7449485359) (lf 15101206729) (lf 140203773485287)) (node (lf 1270064574955216914) (lf 3557064724) (lf 48933972287513) (lf 16577650871)) (node (lf 2885984291) (lf 69823350956079) (lf 140202833862875) (lf 3326231))) (node (node (node (lf 13758472325) (lf 139649252048936) (lf 13758472325) (lf 13758472325)) (lf 468400752277372964) (lf 3837319128084159954952) (lf 7047258153)) (node (node (lf 30238247673875) (lf 126458870415456) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715651750) (lf 14698602707) (lf 1153051262549885104)) (node (lf 1810581) (lf 7010591510958326464662) (lf 1008925627905638600) (lf 572024230805094494)) (node (lf 55528088969251) (lf 140200686117039) (lf 436900846807679008) (lf 3178801)))) (node (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (lf 125905692565667) (lf 12953575601) (lf 7181475939)) (node (node (lf 10805715081) (lf 102266795671606) (lf 10805715081) (lf 10805715081)) (lf 58827831877675) (lf 1925339) (lf 16040960235)) (node (lf 963857191877664914) (lf 106114751733905) (lf 52232641372183) (lf 2023603)) (node (lf 14966841503) (lf 549473243359494186) (lf 16846119067) (lf 141304291655872))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 125907840344261) (lf 128108474179749)) (node (node (lf 7748434236364146507923) (lf 139650460008506) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 59926672416811) (lf 15906611405) (lf 130307497500845)) (node (lf 119307280507017) (lf 12148170915) (lf 5973401685) (lf 974903)) (node (lf 10805780625) (lf 1581237) (lf 69825498701915) (lf 3244301))) (node (node (node (lf 92919001391241) (lf 94569274638376) (lf 92919001391241) (lf 92919001391241)) (lf 100617059360931) (lf 127008023060679) (lf 8781695141208057757862)) (node (node (lf 117110136283283) (lf 117661971955796) (lf 117110136283283) (lf 117110136283283)) (lf 4228243495) (lf 1008921229187940496) (lf 17248936173)) (node (lf 12550627475) (lf 30239992635415) (lf 6510288921) (lf 8523833403)) (node (lf 6644129827) (lf 69823216705591) (lf 140202833862815) (lf 3178785))) (node (node (node (lf 148437157003280) (lf 116559775957036) (lf 148437157003280) (lf 148437157003280)) (lf 97318121824421) (lf 114912455614601) (lf 128108608659657)) (node (node (lf 47832447000599) (lf 1867876) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622121) (lf 1744981) (lf 974899)) (node (lf 2214846487) (lf 9076653869361651826838) (lf 1008925627771322520) (lf 572022031244836926)) (node (lf 29140078370853) (lf 140200551866551) (lf 123710025212065) (lf 3244351)))) (node (node (node (node (lf 4630683653) (lf 3244381) (lf 4630683653) (lf 4630683653)) (lf 125905692598437) (lf 17248559281) (lf 15504023779)) (node (node (lf 14027071633) (lf 117659958689846) (lf 14027071633) (lf 14027071633)) (lf 96218878664867) (lf 6241787981) (lf 9224444023324234498218)) (node (lf 13745439023113) (lf 1466419) (lf 4353854988144777674774) (lf 1859795)) (node (lf 53330676293663) (lf 4501284809600976371738) (lf 53332555767885) (lf 3227907))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (lf 56628003282983) (lf 125908377247941) (lf 8707908163813707907236)) (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 486415151055323148) (lf 53331750395921) (lf 1648378493627318318)) (node (lf 119309428072601) (lf 12282388627) (lf 53332287348761) (lf 7986798679)) (node (lf 15100813457) (lf 1564735) (lf 69825498701855) (lf 3260687))) (node (node (node (lf 756688309946753156) (lf 105564391079976) (lf 756688309946753156) (lf 756688309946753156)) (lf 819750800968704162) (lf 1646665) (lf 1908841)) (node (node (lf 99516071190661) (lf 1736788) (lf 99516071190661) (lf 99516071190661)) (lf 11879702695) (lf 5704933395) (lf 17248936145)) (node (lf 120407194820755) (lf 531458844581576726) (lf 119311441764505) (lf 17114816731)) (node (lf 15235063971) (lf 96114251522628260181950494) (lf 1144037465621479582) (lf 3309861))) (node (node (node (lf 11678236816) (lf 1409068) (lf 11678236816) (lf 11678236816)) (lf 97318121824393) (lf 8560262142083443769540) (lf 128108608430249)) (node (node (lf 10256777031044749778962) (lf 2080894) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737416572945) (lf 396363501956268052) (lf 811091)) (node (lf 4228112407) (lf 101717107974297) (lf 8255152219) (lf 140204578693311)) (node (lf 55528894308389) (lf 140200551833759) (lf 141302345474257) (lf 3227973))))) (node (node (node (node (node (lf 141839281831940) (lf 3162443) (lf 141839281831940) (lf 141839281831940)) (lf 55528894275589) (lf 35738356162593) (lf 8302034753247350751392)) (node (node (lf 3288473609) (lf 109963242962996) (lf 3288473609) (lf 3288473609)) (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 1049465172316979368)) (node (lf 100615985504407) (lf 106114751783081) (lf 8117540287063797563540) (lf 2056437)) (node (lf 12819112095) (lf 101716973658265) (lf 14967087323) (lf 9445881521099197104318))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 46734143692805) (lf 15772442787)) (node (node (lf 1812111379) (lf 109963645616186) (lf 1812111379) (lf 1812111379)) (lf 129205167055019) (lf 7315496973) (lf 1639370194860736556)) (node (lf 396334361072549896) (lf 3959873587) (lf 9076798002144061571222) (lf 16443547829)) (node (lf 10625756950164884619280) (lf 9224227823600260169882) (lf 14832853205) (lf 3326211))) (node (node (node (lf 9740205152083120300036) (lf 100065759117336) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 10847144907794660253730) (lf 1026932878649892996) (lf 61029808136231)) (node (node (lf 10182836929063844724740) (lf 116561655005256) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 3288719403) (lf 15101206733) (lf 17114718439)) (node (lf 7969822190145161576584) (lf 3557179428) (lf 6510288981) (lf 17114783927)) (node (lf 123708011454609) (lf 35738356211759) (lf 12913288357932669026334) (lf 3211543))) (node (node (node (lf 112709673787525) (lf 125355600674856) (lf 112709673787525) (lf 112709673787525)) (lf 22542605918217) (lf 3837319128084159971396) (lf 7047274537)) (node (node (lf 14295670933) (lf 1753174) (lf 14295670933) (lf 14295670933)) (lf 12819226791) (lf 14430150867) (lf 1071986469257216176)) (node (lf 1810593) (lf 105015642742935) (lf 123709622493337) (lf 69827243663455)) (node (lf 1351717) (lf 106115691372719) (lf 53332689952801) (lf 3326247)))) (node (node (node (node (lf 10872832132) (lf 3342667) (lf 10872832132) (lf 10872832132)) (lf 99517145063587) (lf 35738289045536) (lf 9445746396616225063072)) (node (node (lf 5436219409) (lf 125356405981236) (lf 5436219409) (lf 5436219409)) (lf 8560118009301034123400) (lf 181426532859980) (lf 8255299691)) (node (lf 118209782145171) (lf 11879686313) (lf 9003002018649834291348) (lf 2056439)) (node (lf 14966579355) (lf 864792845361676440) (lf 16846151899) (lf 17249067201))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (lf 8412526040113757855906) (lf 11953868503918762827780) (lf 486445941139456068)) (node (node (lf 5570224147) (lf 125356808634426) (lf 5570224147) (lf 5570224147)) (lf 1053944579064430763) (lf 14832738501) (lf 15906676941)) (node (lf 88520954929289) (lf 3959840787) (lf 1777753) (lf 1040503)) (node (lf 106113677910169) (lf 12550840493) (lf 14832804045) (lf 3227913))) (node (node (node (lf 92919001325701) (lf 125354526933016) (lf 92919001325701) (lf 92919001325701)) (lf 100617059377319) (lf 179226167279687) (lf 4353927054535982366758)) (node (node (lf 117108257235091) (lf 126457259802696) (lf 117108257235091) (lf 117108257235091)) (lf 3154468903) (lf 123709085524113) (lf 140203773485231)) (node (lf 10671579283) (lf 9002839869819446395028) (lf 5973385241) (lf 2056315)) (node (lf 2886000675) (lf 69823350956063) (lf 123710025195679) (lf 3195163))) (node (node (node (lf 918828891648401540) (lf 98967589650476) (lf 918828891648401540) (lf 918828891648401540)) (lf 468396903785332744) (lf 119310502125765) (lf 57731139051561)) (node (node (lf 47830433718291) (lf 1835104) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 14430134419) (lf 1007735)) (node (lf 1810573) (lf 9076653869361651925158) (lf 1008925627905638552) (lf 572024230805094462)) (node (lf 29140078338083) (lf 140200686117023) (lf 436899747296051232) (lf 3244337)))) (node (node (node (node (lf 4630585349) (lf 3293523) (lf 4630585349) (lf 4630585349)) (lf 125906229436579) (lf 17248559295) (lf 6778806307)) (node (node (lf 11879456905) (lf 105565330604086) (lf 11879456905) (lf 11879456905)) (lf 58827831861283) (lf 15705260236) (lf 15906726115)) (node (lf 963870386419851410) (lf 12953460905) (lf 4353854988144777773126) (lf 2056419)) (node (lf 8191210140627843104918) (lf 549473243359494170) (lf 9224371956933029675162) (lf 3162371))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546787) (lf 125908377215173) (lf 130307497435301)) (node (node (lf 1220629) (lf 109964048269376) (lf 1220629) (lf 1220629)) (lf 59926672416805) (lf 8707854109071898083468) (lf 1957999)) (node (lf 101715094446217) (lf 12148170899) (lf 48934106603545) (lf 8523800679)) (node (lf 12953329817) (lf 1581229) (lf 53332690034719) (lf 3162383))) (node (node (node (lf 110511187435657) (lf 98967321215016) (lf 110511187435657) (lf 110511187435657)) (lf 127005338427555) (lf 14362935495) (lf 9076843046387410583718)) (node (node (lf 10268876933) (lf 123159530176596) (lf 10268876933) (lf 10268876933)) (lf 7449468967) (lf 1728595) (lf 16040960209)) (node (lf 14698111123) (lf 34638307581975) (lf 5973286937) (lf 8255266875)) (node (lf 11208532131) (lf 69823216705583) (lf 140202699612375) (lf 3277089))) (node (node (node (lf 1302673) (lf 117659287601196) (lf 1302673) (lf 1302673)) (lf 92919941079177) (lf 119310502125705) (lf 128108608659625)) (node (node (lf 47832446984211) (lf 139653278580836) (lf 47832446984211) (lf 47832446984211)) (lf 35737416605737) (lf 46734814781461) (lf 1007715)) (node (lf 4228128799) (lf 9076653868811560468630) (lf 1794139) (lf 141304358985951)) (node (lf 24741763391493) (lf 140200551866543) (lf 123710025179345) (lf 3277119)))) (node (node (node (node (lf 4630814725) (lf 3277149) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 9445602264933327044768) (lf 15772459235)) (node (node (lf 14027202705) (lf 123157516910646) (lf 14027202705) (lf 14027202705)) (lf 129204361732267) (lf 6241755205) (lf 1941613)) (node (lf 18143619768329) (lf 3691421747) (lf 122610110881991) (lf 1859763)) (node (lf 35736342700049) (lf 12819325107) (lf 1567305453124927564) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (lf 56628540153895) (lf 117111747289221) (lf 9003056068993060733092)) (node (node (lf 29138736029701) (lf 125357211287616) (lf 29138736029701) (lf 29138736029701)) (lf 486415151055273996) (lf 53331750363153) (lf 1648386740300103726)) (node (lf 6789122479188201341064) (lf 12550824099) (lf 5973401673) (lf 7986798647)) (node (lf 15101075617) (lf 35738356244535) (lf 69825364451415) (lf 3293455))) (node (node (node (lf 900803498022609028) (lf 109962437656616) (lf 900803498022609028) (lf 900803498022609028)) (lf 1035923583082487970) (lf 44535120453701) (lf 7047274597)) (node (node (lf 117108257235077) (lf 139652204838996) (lf 117108257235077) (lf 117108257235077)) (lf 12819243183) (lf 6107619411) (lf 17248936113)) (node (lf 981886983952621714) (lf 531454995955236886) (lf 123709622509769) (lf 17114816699)) (node (lf 11476983971) (lf 106115691405495) (lf 1144036915530088606) (lf 3211559))) (node (node (node (lf 1187857) (lf 139649520484396) (lf 1187857) (lf 1187857)) (lf 101716168335497) (lf 7969930299079227113608) (lf 15638241481)) (node (lf 10256777044239291965458) (lf 11215841098488869093392) (lf 414379549934518292) (lf 811059)) (node (lf 6375596055) (lf 106115288719529) (lf 6241869851) (lf 140203773386943)) (node (lf 55528088969221) (lf 7084410014100092207262) (lf 141302345474209) (lf 3211591))))) (node (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (lf 88255274378863047984037892) (lf 35738289045536) (lf 9445746397716005191840)) (node (node (lf 5435957257) (lf 116560312827956) (lf 5435957257) (lf 5435957257)) (lf 8560118009301034123428) (lf 745549) (lf 7449976939)) (node (lf 118208171548823) (lf 11879702697) (lf 9003002018649834406036) (lf 2007267)) (node (lf 14966595743) (lf 106115288604825) (lf 14832853203) (lf 9445881518900173848766))) (node (node (node (lf 11074117765) (lf 3342687) (lf 11074117765) (lf 11074117765)) (lf 125905692565637) (lf 55530236715013) (lf 1876069)) (node (node (lf 5570207763) (lf 116560715481146) (lf 5570207763) (lf 5570207763)) (lf 129205167022243) (lf 14027432133) (lf 15906726117)) (node (lf 396334361072533512) (lf 3691405347) (lf 9076770979996205891734) (lf 16443416757)) (node (lf 10805829785) (lf 12953542837) (lf 123709890928845) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 109961363914776) (lf 84122371432581) (lf 84122371432581)) (lf 10847144912193109418018) (lf 1026937276964839556) (lf 4353927054535982596166)) (node (node (lf 10182981044251920580612) (lf 117661166649416) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 3288719399) (lf 123709085556881) (lf 16040911023)) (node (lf 7969822190145161560200) (lf 3557179412) (lf 53332287332377) (lf 16577781975)) (node (lf 1335331) (lf 35738356211743) (lf 12913288357382577635358) (lf 3227927))) (node (node (node (lf 11611021453) (lf 126455112319016) (lf 11611021453) (lf 11611021453)) (lf 26940786647049) (lf 3837319124235667931144) (lf 57731273269289)) (node (node (lf 117110136283269) (lf 139652339056726) (lf 117110136283269) (lf 117110136283269)) (lf 16040452263) (lf 14698586323) (lf 1153052362329948336)) (node (lf 1220749) (lf 135802505322647) (lf 119311307448473) (lf 69827243663423)) (node (lf 24741763391523) (lf 106115691372703) (lf 436900847076180048) (lf 3195179)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (lf 125905424130211) (lf 35738289045536) (lf 1859683)) (node (node (lf 2951695242168969035784) (lf 1474612) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8560118009301034107016) (lf 1794253) (lf 7449960491)) (node (lf 118209782210711) (lf 12953460909) (lf 1761367) (lf 2023651)) (node (lf 12819095703) (lf 1531963) (lf 14967070875) (lf 141304358772929))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (lf 8412526040113556504708) (lf 11953940561512800755716) (lf 486445941139456036)) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 1417261) (lf 15906480325) (lf 15906676909)) (node (lf 101715631349911) (lf 12282405043) (lf 53332287348821) (lf 974951)) (node (lf 123705863954585) (lf 1532085) (lf 1826911) (lf 3178765))) (node (node (node (lf 110511187370117) (lf 1245208) (lf 110511187370117) (lf 110511187370117)) (lf 127005338443943) (lf 179227241021511) (lf 9076870068535266394310)) (node (node (lf 12147925139) (lf 1638472) (lf 12147925139) (lf 12147925139)) (lf 4228243499) (lf 14027399313) (lf 140203773452463)) (node (lf 12550660251) (lf 1499191) (lf 6510288969) (lf 8523833451)) (node (lf 3422871587) (lf 34638576148527) (lf 140202833862871) (lf 3244315))) (node (node (node (lf 253969) (lf 100067101294636) (lf 253969) (lf 253969)) (lf 468400752277372936) (lf 128106595147973) (lf 7047028777)) (node (node (lf 30238650343447) (lf 139653010145376) (lf 30238650343447) (lf 30238650343447)) (lf 26941189365801) (lf 14698569875) (lf 974947)) (node (lf 990879889287708812) (lf 9076653869361651925142) (lf 977398781112287384) (lf 572024230804963390)) (node (lf 55528357404707) (lf 105015911309487) (lf 123710025212113) (lf 3260721)))) (node (node (node (node (lf 2483134469) (lf 3178845) (lf 2483134469) (lf 2483134469)) (lf 99517413531813) (lf 141300197744825) (lf 7181492323)) (node (node (lf 14026940553) (lf 109963377180726) (lf 14026940553) (lf 14026940553)) (lf 10994736874783114616866) (lf 1679437) (lf 16846266603)) (node (lf 1253401) (lf 11879653521) (lf 4353854988144777773078) (lf 2056403)) (node (lf 1318945) (lf 549473243359428634) (lf 1810525) (lf 3187075))) (node (node (node (lf 40134925950981) (lf 3309935) (lf 40134925950981) (lf 40134925950981)) (lf 56627600613411) (lf 117111478853765) (lf 9003074085041039229124)) (node (node (lf 29138736029715) (lf 116561118134336) (lf 29138736029715) (lf 29138736029715)) (lf 216197523944275980) (lf 1712209) (lf 69826438324327)) (node (lf 119307280490633) (lf 12550856883) (lf 53332287348809) (lf 8523800663)) (node (lf 15100813465) (lf 1482925) (lf 69825498701911) (lf 3211535))) (node (node (node (lf 110512261177481) (lf 100066832859176) (lf 110512261177481) (lf 110512261177481)) (lf 127005875298467) (lf 15436677319) (lf 9076870068535266164902)) (node (node (lf 12147957909) (lf 125358553464916) (lf 12147957909) (lf 12147957909)) (lf 7449600047) (lf 5839167571) (lf 17248936169)) (node (lf 14698373275) (lf 279253416822489110) (lf 123709622509781) (lf 8255135803)) (node (lf 11476967587) (lf 69823216705567) (lf 122610245099679) (lf 3178789))) (node (node (node (lf 1433745) (lf 123156845821996) (lf 1433745) (lf 1433745)) (lf 128104447402149) (lf 128106595147913) (lf 15638257865)) (node (node (lf 47832447049751) (lf 1884262) (lf 47832447049751) (lf 47832447049751)) (lf 26941055115281) (lf 414379549934633028) (lf 1007699)) (node (lf 6375612447) (lf 106115288719541) (lf 6376104027) (lf 141304358985919)) (node (lf 55528357437477) (lf 140200551866527) (lf 123710025179297) (lf 3350935)))) (node (node (node (node (lf 9463472261) (lf 3211615) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 1613893) (lf 15369789603)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102815948431523) (lf 7315497029) (lf 59930565189677)) (node (lf 18143619751945) (lf 3959857203) (lf 122610110881943) (lf 1728691)) (node (lf 53328528744465) (lf 12819325099) (lf 1567303803656110156) (lf 3260675))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 56628540137507) (lf 125907840311429) (lf 9003074083391570215076)) (node (node (lf 46730922074117) (lf 126456722931776) (lf 46730922074117) (lf 46730922074117)) (lf 11879686309) (lf 1513254010118275088) (lf 16040943847)) (node (lf 7969714099905612644488) (lf 12550824083) (lf 48934106505241) (lf 7986667575)) (node (lf 106113677861009) (lf 35738356244527) (lf 52232909938719) (lf 3326223))) (node (node (node (lf 900812294115631236) (lf 116559507521576) (lf 900812294115631236) (lf 900812294115631236)) (lf 1035927981531652258) (lf 40136939708425) (lf 57731273498697)) (node (node (lf 117110136316053) (lf 123159664394326) (lf 117110136316053) (lf 117110136316053)) (lf 11745452199) (lf 5839151123) (lf 16040730801)) (node (lf 1319067) (lf 531458844581478422) (lf 123709622509721) (lf 16846250171)) (node (lf 12013854883) (lf 106115691405487) (lf 1843297) (lf 3227943))) (node (node (node (lf 2214731789) (lf 100067638165556) (lf 2214731789) (lf 2214731789)) (lf 128105521160359) (lf 8560226109437932765320) (lf 15638241449)) (node (lf 87421443301523) (lf 11215908654132681342992) (lf 119311307530437) (lf 679987)) (node (lf 6375858207) (lf 106115288719513) (lf 6376087635) (lf 9445881521099734106334)) (node (lf 29140078338053) (lf 9371810785588751483038) (lf 141302345441489) (lf 3227975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x235247ec4350a05 0x232247fc8d30a72 0x231a480c8df0a7a 0x240648085390a9e) (w 0x240e28b86ff06b5 0x241607b85b9078e 0x8f432486fd06b1 0x242621184f6920f)) (q (w 0x242e33c82510519 0x2436106821d0019 0x243e0dd81ab00f5 0xbf43da883d0fd5) (w 0x1e9c3d247eb80e6 0xc5c37447a5800a 0x20ec404491189a2 0x244e002848d0f36))) (q (q (w 0xd1248ac31d068d 0x1e743cd4917863e 0x1eda3cec0050f37 0x140398799107e) (w 0x246e0fb862e9233 0x13bc390491d8c22 0x24862688608923f 0xd1a491c1a10815)) (q (w 0x7ec1a24925863e 0xc5c029828c924f 0x24ae35786389253 0x18e2483c73d120d) (w 0xd12112c6af044a 0xd64119828703ca 0x24be11e8358925b 0xd12498c1dd04bd)))) (q (q (q (w 0x7cc1a249338402 0x1cc3d387be926b 0x232a3dfc8030f4f 0x1bf41ae49378cfe) (w 0x233249cc73d0c92 0x70403d493b8cca 0x3342748506927b 0x25062728520927f)) (q (w 0x19224a1c541118d 0x62c2ca4945847a 0x25262728524928f 0x19424a5c5af0ed5) (w 0x149a4a6c61b0cea 0xf24204494f89ca 0x1c6c27f863c92a3 0xdc40c7811289ff))) (q (q (w 0x20fc403495386da 0x2556039848d0f6e 0x1ba23f0c8350fc1 0x1c9c46d4957862a) (w 0x37c2b3814292b3 0x24de49b885c92b7 0x1b8a4aec67d1119 0x13a4059495f862a)) (q (w 0x258e066800c92c3 0x1f9a4b2c4cb0905 0x3340a147e7907e 0x20fc3e649678ace) (w 0x25a63a185248f9b 0x14cc4b5c4d709f5 0x187c4b1850892db 0x111a4b7c7230e36))))) (q (q (q (q (w 0x25c62418481094e 0x8ba4b9c4e70a0d 0x8be147828d03aa 0xa324bac30500f5) (w 0xdaa4bbc305049a 0x61403d497987ca 0xdaa4bec2dd12f7 0xdca4bfc2490672)) (q (w 0x25e41f289818e26 0xf8403d4979849a 0x261618e83489307 0x261e1f487450f01) (w 0x2626308865d0c61 0x262e124833906e1 0x1c8c4c6c4350c79 0x114c3a38526931f))) (q (q (w 0x200641a88009323 0x94414549938f92 0x1d141fd836e932b 0x266630d8636932f) (w 0x266e27287430a4d 0xa324cec20f0515 0x93403d499f860e 0x268e12483709343)) (q (w 0xa3a4d2c3dd06dd 0x18324d3c28d03aa 0x141a4d4c4cb0ad2 0x1a2414c49ab8e36) (w 0xdaa15ec2b7057a 0xdba344c24d07de 0x183c31849ad87e6 0x26c62db876e935f)))) (q (q (q (w 0x23ea1efc3df1305 0x6dc09f49838eba 0x26d61e988c29367 0x26de2e787430f05) (w 0x1ea4dcc0110695 0x6521fbc3f507ee 0x87c1a6414f829e 0x26ee403848c832b)) (q (w 0xdba0a9c15312c1 0x1abc32049bd8e96 0x26fe39184350436 0xa324e0c4350c6d) (w 0x15a44d949c385ca 0x1ce41e9835a9367 0x1b2418386e8938b 0x1bcc37c876e938f))) (q (q (w 0x272e3a983929393 0x1dc63b986ed0ee1 0x1dce1a386ff09f5 0x2736233808708c9) (w 0x176a4e7c4d70a2d 0x18b24e8c18d0b1e 0x1152343c6870d16 0x1e624e9c4590cf6)) (q (w 0x184431749d5907e 0x1e5c402848c93af 0x2016267807a8f2f 0x276618c830900f5) (w 0x276e32787150f01 0x277602784370901 0x18da4efc0dd0a11 0x278e35389e18c3a)))))) (q (q (q (q (q (w 0x102a4f2c30700f5 0x41403d49e7832e 0x1724275852093d3 0x1afc310864e93d7) (w 0x884220863c93db 0x19cc31e49ef8e46 0x140a4f8c61b086a 0x20f43e049f38876)) (q (w 0x1f0600280c70f2a 0x1fd24fac2210515 0x1cc1ed87bb106a 0xc4c1c3841c8feb) (w 0x2411849f7837e 0x3041a5422d845a 0x198411e826a8463 0x27ee33a828693f3))) (q (q (w 0x1952497c73d125d 0x186c3a384530ce6 0x27fe084837093fb 0x110a49ec1af1279) (w 0x18e431e84af004a 0x28064f782210516 0x18f2501c31f1269 0x15540914a058872)) (q (w 0x6240ae4a07807e 0x10c42ac85029413 0xd62505c7170e0a 0x202a506c239079e) (w 0x9c23d0c48d0f42 0x10ec31f480b83ea 0x2846124836c941f 0x1822509c12d0509)))) (q (q (q (w 0x3041a44a158b5e 0x28660f28916942f 0x18e250dc0c109f5 0xe041b74a1d8cea) (w 0x1cbc47c4a1f8212 0x152c01f81269443 0x28961dd836c9447 0x13f2513c10906dd)) (q (w 0x108c4b54a298846 0x28a62a18a2892d7 0x28ae31886fb09f5 0x482504c0b11411) (w 0x9c2516c5470342 0x8cc1354a2f8066 0x28ce08485269463 0x18b251ac7170e1a))) (q (q (w 0x135c27b4a378c22 0x2026404848c9473 0x24ba51dc10d06e1 0x18e251ec325077a) (w 0x19f431b4a3f8ce2 0x135c27c4a418866 0x2916128836c9487 0xc94523c3bd06b1)) (q (w 0x292e0c6815c9493 0x1042526c201122d 0x2d41a34a4f85ea 0x18443234a518a16) (w 0x1ede3db807294a7 0xd6a52ac44b0c95 0x254a52bc0f30e7e 0x1bfc27c49538492))))) (q (q (q (q (w 0x28de2118a3694b3 0x296e07780eb1231 0x13e252ec31d0689 0x1c341b64a5f8dee) (w 0x1414384850c94c3 0x143606081268a0b 0x1c9c1a6871f0a11 0x149423a852a94c7)) (q (w 0x299e381870914cb 0xdc41b782e512f5 0x29ae25e846894d3 0x29b61b7827d06e9) (w 0x1232537c23306e9 0x13ac2ed480d901a 0x25e2538c5270a52 0x1b14327497986fa))) (q (q (w 0x20ec3d64a738e82 0x29d620f84f68f5b 0xd6253bc0590519 0xeec1ac4a79858e) (w 0x1fee41d87fa94f7 0x29f641e87950009 0x29fe26e85b10a29 0xc5c540c0570519)) (q (w 0xaae34c82aa9507 0x107234cca59068d 0x2a161be8a59862a 0x1492543c61b14e5) (w 0x1bcc1a34a8981d2 0x14602889f49517 0x18ea4fac4d70a31 0x13da31dc6410e0e)))) (q (q (q (w 0x1c343c246418dee 0x14c04f47858f0e 0xfe41fd807a8f0f 0x25d61898974951b) (w 0x2172547c1f314b9 0x198c433493b9276 0x224a49dc93b0cde 0x7cc4324a918756)) (q (w 0xc7c54848658402 0x107c23d4a91863a 0xf9c1f2807a9527 0x12b4254847a952b) (w 0x2a660748516952f 0x1482510c72d1441 0x12522c3c5870b0a 0x1ba437584b30d26))) (q (q (w 0x2a76126836c9537 0x268254fc1010279 0x2a861b7836d020a 0x149253dc23314f5) (w 0x13d43184aa38206 0x14cc27b44f58df6 0x79452e4aa589ae 0x2aa618e8926954f)) (q (w 0x2aae33b86c50dd1 0x22a2556c31d06b1 0x2abe45588b30b6e 0x2ac639887331135) (w 0x2ace2a2853311bd 0x21e255ac31d125d 0x1b144ed4ab783f6 0x1eee41a87ba93b7))))))) (q (q (q (q (q (q (w 0x50255cc033027d 0x20fc3ec4abb81d2 0x148c38885288fb3 0x1abc10d863a8a47) (w 0x2af63a3894c8a53 0x1cc3da883d0fa5 0x2afe357863a8fa7 0x2552560c4f509ed)) (q (w 0x24522dec5c10b7a 0x77c3904ac38182 0x21040fd884c83bf 0x2b1602c8146909b) (w 0x148a517ca2f028d 0x3044924ac78212 0x16242c287829593 0x1d2c087836e9597))) (q (q (w 0x1fbc41a87d4959b 0x201c41f88308fab 0x1f3a246c48d0d76 0x1e6e0a580050f36) (w 0xc0e188830300f5 0x1f5a188c9251145 0x141038795107a 0x1e56086836e840f)) (q (w 0x19423ebc6fd0c5d 0x187c0f147ef8e2a 0x26a63c589a8900f 0x25f2567c0c1068d) (w 0x8f413640998132 0x2b46211846692fb 0x18fa3ccc7990009 0x1e72569c70f0e06)))) (q (q (q (w 0x2b56191832103f2 0x2b5e3a2875d0f11 0x275600289d50f89 0x145a3ddc7bb00e5) (w 0x193a56cc4d701e6 0x192256dc74708a6 0x1e3420e4add8c22 0xb8c1554adf87d2)) (q (w 0xb8e55988fe8557 0x27c247fc2df1261 0xfcc56b49318e46 0x896392822493e3) (w 0x27124bbc37d12ed 0xcdc34449c5864a 0x275e32e89d68d13 0x2a0a4eec56713b9))) (q (q (w 0x15342864a838d06 0x2ace29a8ad88a1b 0x290a48ec6611239 0x1cfc4824a438a66) (w 0x2a861c08aa0920b 0x123cfc79f0009 0x1ee403940058f46 0x1ed63da80728f47)) (q (w 0x138a039c7bd00e5 0x20f441744e3902a 0x1ed641e87b48f73 0x1f0a3d8c83f0f61) (w 0x20fc40c47bd907e 0x1e6641f87988f87 0x1ffa40ac83f1375 0x20ec3e347ff9076))))) (q (q (q (q (w 0x1f7e41d87de8f8f 0x123cfc8350f3d 0x20940394005904a 0x138e41284e280e7) (w 0x1f923e5c7f70f95 0x1cfc55947e58fee 0x194c38786568fef 0x195e18e835a8ca7)) (q (w 0x2066385871f0a15 0x13a407f81590165 0x1c8c31f40ff867e 0x185630a870082b3) (w 0x27a412c6130e01 0xc8c3ce482f8092 0x1c8c47e48358642 0x154267809e9077))) (q (q (w 0xcfc19e800c907b 0x1c8c30e8720907f 0x14943a3845691fb 0x153c42349bb8a46) (w 0x15544254ad78aa6 0x250c4234ad98a7a 0x1d842ca494395b2 0x2b86029807a95b3)) (q (w 0x40407f813d0d12 0xc2c14240ff819a 0x4141f7807b00a6 0x78c387837106da) (w 0xcdc14f820b0492 0x26ae38389aa853f 0x3a409f827d0281 0x183213ec23306ba)))) (q (q (q (w 0xa1a571c4d10f16 0x141a09ac289026a 0x193a572c7050e2e 0xd62573c7410d96) (w 0x7dc1384ae98e72 0x18e4257844295d7 0x1efc22844af8c7a 0x8d40f3826c8f7f)) (q (w 0x8e411a8a5a95db 0x2714578c35915df 0x2bce1e98739064a 0x3257ac2f50811) (w 0x20dc35d4af78666 0x160c0a54af980e6 0xe40cf812695f7 0x16cc2dd8954833f))) (q (q (w 0xa5c0a5839a95fb 0x1cc3dd87e90fa2 0x19b42118a2a8737 0x2bfe308864a8fa3) (w 0x2c063d187ff089d 0x20324d8c7371361 0x18c2581c5990b36 0x1d4c4d84b058846)) (q (w 0x2c26172825c960f 0x26c2585c42308d5 0x203a586c7530786 0x1e8a587c4bf0f2e) (w 0x3f2588c3cb079a 0x7cc55b4b138b76 0x152e2a587d0956f 0x1f4611980e906e9)))))) (q (q (q (q (q (w 0x1dba58ac5af0a2d 0x105c1ba43d787ae 0x166427c441786e2 0x12dc2f54b1789b2) (w 0x2c6e1e1876e9633 0x13ea58ec6b50ca1 0x1e6426d87010c52 0xf5a314c1eb03fa)) (q (w 0x1dba58fc7530b76 0x10ba590c17502ee 0x136c27c84fb093a 0x1ed43db87f90f32) (w 0x1d4c0be83d69647 0x2c962db80fc87af 0x2c9e26c857709f1 0x2ca60cc817d0241))) (q (q (w 0x1d4c59083d70241 0xbcc1df840887af 0x2cb61e0840a9657 0x13643804b2f8332) (w 0x2bce01a8af29663 0x25b427c849d0b39 0x205c41185c309ae 0x170e59387b50f76)) (q (w 0x2cce3d0881d0b39 0x2cd627c849d09f5 0x2cde01a801d04e1 0x1e7259cc42f12d9) (w 0x171c38080ed0656 0x12fc21785eb0c26 0x2c5c27d8b35102a 0x3f41de8af09677)))) (q (q (q (w 0x2bc637f84d709b6 0x2cd459d87551029 0x203c41187c915e2 0x1edc3dd87a30ff2) (w 0x2bc60d08b170f6a 0xbcc59dc3bf081d 0x12fc2e385ea967b 0x1ed43dd880f1046)) (q (w 0x7341354b3d967a 0x48c01a87990396 0x1f240a580fd0732 0xefc3db87bb0f9a) (w 0xfc1364b3f877a 0x2d0e1e18af49683 0x2d16135801304dd 0x1eda599cb351665))) (q (q (w 0x205420782fb05e6 0x13e459a868b0bc6 0x2d1e19684db0e02 0xe601c819d024d) (w 0x29ba5a4c79d1621 0x7e45a44a6f8776 0x4825a4c3210646 0x1ccc43f4b4b82f6)) (q (w 0x2d3e0d08410969b 0x273a5a8c4cb0c11 0x13143044b538e62 0xcb6196879c96ab) (w 0x9ba5abc3d106b5 0x2d6601f8a070fa2 0x7ae0f5832d0c51 0xf5a196c1a11675))))) (q (q (q (q (w 0x72413743d78e5a 0x1c94479462984e2 0x23b43c588fa9677 0x10240d083c316b7) (w 0xedc43d4b5d8822 0x2d745b0c2f516bf 0x23025aecac9111e 0x223c5ae8b638766)) (q (w 0xecc4474b5d9592 0x236c5ae88b096cb 0x2cd44064b5d909e 0x2d9e37b87550eae) (w 0x23b40d08b171679 0x193c38a877f0b9e 0xe4467867708a6 0x2cf647d86c511ca))) (q (q (w 0x173c4908a8d0f09 0x288c0d088ed16d3 0x228447b86c5167a 0x1cbc59a88fb11ca) (w 0x1bc439687310e66 0xcb2378c54d0e56 0x49c01a8af105e6 0xe40d08a2d1446)) (q (w 0x184419587009447 0x273c076844f0f3a 0x173c47284d70a2a 0x233c26586090b5e) (w 0x200c5b381eb0a96 0x7ae3d387a30f6e 0x132c467803f1615 0x2cac0f5454b896e)))) (q (q (q (w 0x173c472896d0856 0x23ec01c854b0c12 0x15343788a2311da 0x129403041eb9162) (w 0x152e15c84a5856e 0x2c8a0f3c1e70522 0x1d1419781e716b2 0x2cfc244839a83cf)) (q (w 0x7d437f84d90b3a 0x9c427d896d09fa 0x2d9c3da8817166e 0x400180390f4e) (w 0x21ea1cdc54d006a 0xef41db88a103ce 0x2b2444784090776 0x153401c87b50f5e))) (q (q (w 0x79e564888f16c2 0x223c0f38b610735 0x79e46d884f1592 0x79a1cdc61f0c7d) (w 0x23ec51181eb1656 0x22c45ae854d0de2 0x3f20f3c8db109e 0x2c345a3812715e6)) (q (w 0x170c3e481a1145a 0x2c9c3b680390f76 0x15343a983c30ede 0x182426588ce8073) (w 0xcb413788ed007e 0x16bc01c82f305aa 0x1d4c1e1876f0eda 0x213c45886f103ce)))))))) (q (q (q (q (q (q (q (w 0x22c459788db16ba 0x2d842084039909e 0x2da447681a103cf 0x239445088f70d8a) (w 0x223c39887330e5e 0x213a0f5c84f1592 0xcbc537432d969e 0x2284137840f0e8a)) (q (w 0x1fdc074811b0232 0x16bc2e788e5139e 0x1bc60ce87a28913 0x7243ce8b2b0822) (w 0x233c01f827104de 0x23b424486090996 0x213c05f80b9065a 0x2b2444781eb16c2))) (q (q (w 0x2d7a0f5c84f0a9a 0x223c0f588fb1686 0xe4597884f1592 0x213c46d8b5d1162) (w 0x7ae564888e8073 0xcb61ac8aef06b5 0x213a01ac0351015 0x7aa244cb6303d6)) (q (w 0xe4244480b96c6 0x145201cc8db1162 0x288c47684cb142a 0x114c47284d70e62) (w 0x153447d8a730892 0x104408c85188913 0x114c47284d70e62 0x23ec2448a730892)))) (q (q (q (w 0x12262a682f51686 0x122443d822503d5 0x3c409041eb8c36 0x29cc1eb88fa8913) (w 0x66424488e508a6 0x894527887a87af 0x6641eb80c1111e 0x7ae30d854d03d6)) (q (w 0x202a1ebcb63111d 0x23cc46788f703d6 0x196c335866f0cca 0x213c4588b5d0072) (w 0x1d143c1403991b6 0x1226275872083d7 0x21a2405c3c30815 0xfc23440398072))) (q (q (w 0x28562aa88c4902f 0x21f2511c3b710ed 0x6742084aef876e 0x1fc417f4af185f6) (w 0x1fc61e9876c85ff 0x2bce3db81e90f31 0x2c2e21581fd1455 0x1d2431182570ca1)) (q (w 0x1022593c6771647 0x9ba59bc2f30796 0xcac1cc4b3d86aa 0x1b043ac877e967f) (w 0x2d6637d864a968f 0x2d5e19280ef16ad 0x18b2506c3251419 0x5c41ca4b5d8c26))))) (q (q (q (q (w 0x2d8e104826c82e3 0x102a30ac32b0c29 0x246a0b8c3c102e2 0x186c11246138c26) (w 0x2da63848636844b 0x21ce50183b510e5 0x13be27783350e41 0xf461e883cf0f45)) (q (w 0x13da5b5c68b0e01 0x96a5b6c62d0df6 0x16dc3b542e785ce 0x1ce43b74b6f8e6e) (w 0x8f41374b718792 0x1c1c38d850896e7 0x1c8c21a863d16eb 0x2de6079835e96ef))) (q (q (w 0x1e624fcc1f713f1 0x2462193c3270652 0x1e8a5bdc0f101da 0x325bec8090b7e) (w 0x2e0619c8b7f8676 0x253a153c2a703c5 0x244a5c1c74b0212 0xdc25c2c4dd09be)) (q (w 0x184a5c3c32f06f6 0x9644f446138d3e 0xdfc54a836d06de 0x2e2e37c876c9713) (w 0x140c283802d0889 0x2e3e2658484971b 0x2022088c1830221 0x8cc5124b918ffe)))) (q (q (q (w 0x2e560fc8af29727 0x11f24d2c3371349 0xf241ad4b97883e 0x1d4c4584b99863a) (w 0x279618b89e49737 0x11325cec4c30969 0x3ea5cfc7990ffa 0xd643cf817b0f92)) (q (w 0x66c2054ba186ba 0x325d2c3c71747 0x159c2844ba78882 0x2eae38f85069753) (w 0x2eb607485af1375 0x2e9a5d7c61b0ca9 0xd3453183350666 0x84c113800c974f))) (q (q (w 0xccc1bc89529763 0x27e617a89f89767 0x145a5dac44b0c8d 0x14ec52b8bb78dfe) (w 0x10dc4ef453b81e6 0x142401281429773 0x1bec3234bbb81ba 0x2efe0748522977b)) (q (w 0x2e5e3188033172d 0x3e25e0c75112a9 0x27241ac4bc38156 0x2f1e26b8514978b) (w 0x2f025e4c1fb1159 0x1ebc0304bc18e9e 0x64c5664bcb8f6a 0x148c2938a710e3e)))))) (q (q (q (q (q (w 0x1d2412b8374979b 0x1c3c5194bcf8672 0x16e43fa4bd18e36 0x6c3e04bd38b6e) (w 0x2f5e05180f897ab 0x2f66010802b0515 0x2b561a58ad5068d 0x25525edc41f0a15)) (q (w 0x11f25eec3cb079a 0x1f5c1a2447d8136 0x20d405b834697bf 0x2f863db87a30f32) (w 0x2f8e2dc85b112a9 0x10425f2c1910229 0x2fa617d8be78346 0x2e941e281a312a9))) (q (q (w 0xd125f5c4090822 0xc74204835904c6 0xf2439c8aac84c7 0x2cf659e812497db) (w 0x2fbe05c80bf0f31 0x3cc5f8c44b13e9 0x1bfc28c4bf38e7a 0x8e411a891897eb)) (q (w 0x2fe6225851a97ef 0x1b8a5fdc1c90689 0xbb41464bfd861a 0x3006225851497ff) (w 0x1652601c23304d9 0x2d6428a415182a2 0x21c04185ea980b 0x1dfc0c98780980f)))) (q (q (q (w 0x2702604c6c50e82 0x1e2c3bf49c18e46 0x114c5c14c0b8b9e 0x2a1e3388a869707) (w 0x2012606c1970241 0x2b6a402caab1812 0x27f630d89fd05ce 0x1942607c449178d)) (q (w 0x2b6a608c6bf0c42 0x89256dc6bf0c42 0x80417e42258ce2 0x30560f8879c9827) (w 0x18c2609c1fb1825 0x249a60bc3450dfa 0xe041b64c198dfa 0x192260dc2510e92))) (q (q (w 0x1e8a60ec2cb058e 0x17b42f4808d02fe 0x60c0a14c1f8592 0xe044854c21828e) (w 0xe0408281449847 0x309e04287f4984b 0x30a634182330511 0x10b24cac3811329)) (q (w 0x2e22216ca7d0ff2 0x156c4a74b898e92 0x259a615c1090e96 0x4141b94c2d8202) (w 0xc4c1828a9500f6 0x1d3c3804373870e 0x1d6c3a18488985f 0xb8417281e28913))))) (q (q (q (q (w 0x30ce3b084949863 0x154601f8551024d 0x30d612d874904b9 0x16dc32386f50ed5) (w 0xdaa61bc44b0e6e 0x11d422a436b9302 0x2606107800c88eb 0xcec51d4c398442)) (q (w 0xa1c04a828a9477 0x30f619c800c9877 0x972012c025088d 0x840a24c3f8012) (w 0x17c0a240218282 0xce412b83709883 0x188435f86589887 0x172c3ad8782988b))) (q (q (w 0x6260c48112988f 0x24622a8c1a10aa1 0x10141c981cb058a 0x15c1474c498346) (w 0x313602c828e9897 0x313e1f586c90f01 0x314628380d30019 0x2632629c80f097d)) (q (w 0x884147498d843e 0xf2c35c876c98ab 0x2c40c44c578e6a 0x6260f6879c8163) (w 0x146262cc25106e1 0x1c6c2854b5996b2 0x284262dc9ef01c6 0x8641474a118672)))) (q (q (q (w 0x254e19c89528433 0x317614380230519 0x317e12683f906d9 0x142428384ad0889) (w 0x16b42d28494895b 0x110462d861d18c3 0x1c7c1a64c5b93de 0x1652631c4e9121a)) (q (w 0x13c439045958b46 0x1d741f9878089e3 0xdc40c7836c98cb 0x26c437b851498cf) (w 0x109c4894c698b6e 0x12f42354c6b8842 0x197c3088a5498db 0x12f40d185ec94ab))) (q (q (w 0x13b4086852a98df 0x254e005895298e3 0x194257fc65f15fd 0x32639c6230496) (w 0x140c283802d015e 0x9341f7836c98eb 0x1741454c77866e 0x2b3403d4c3b9876)) (q (w 0x1744bb4c79952a 0x8c143405d80ee 0x25dc126830500ba 0x2ebe33a8bae80bb) (w 0x38c63dc0d10019 0x10d434089e098fb 0x146340805093c3 0x31fe1ee833706d9))))))) (q (q (q (q (q (q (w 0x32061288749175d 0x320e38787030c71 0x176a5decbbd0a31 0x18ba642c1930b16) (w 0x18c2317c6110cbe 0x1252643c427040a 0x1422644c5a10b4e 0x443e04c8b886a)) (q (w 0x323e049805e991b 0xd32648cc210229 0x325606d8c93843a 0x12be381870f095d) (w 0x2c16308865f1609 0x2e3a64bc1dd04b9 0x68c3d14b8f8ad2 0x102420883bf1933))) (q (q (w 0xb84174869a9937 0x30ca64ec70d0e1e 0x18845734c338ebe 0x2b6e33b8ada95cf) (w 0x28ea638c74b18e1 0x14cc5a94a3b8e96 0x29063568a4096a7 0x28fa153c33d054d)) (q (w 0x1d2c5194a3f8c36 0x302e3a18c0a9467 0x313a62fc74518bd 0x197c51b4c4f8f1a) (w 0x278639189e08cbf 0x276a4fec67313f9 0x14c45f949db8e82 0x2636340898c946f)))) (q (q (q (w 0x316a02ec37d00b9 0x1445004bf38e46 0xa7e1c0829e80a3 0x2eca500c723174d) (w 0x1c9c6284ba78016 0x314638d8c749767 0x3fa5dec73b1779 0x1cfc5bc40ff8702)) (q (w 0x14ee39f853a96f3 0x31a2481c73f1205 0x189415347378e6e 0x2636392898c854f) (w 0x2dd2628c70718a1 0x316e4e084350ace 0x31a63918b750c6d 0x2b625b4c71b16d1))) (q (q (w 0x1afc34d415782ae 0x1252151c2a30d52 0x2c7256cc6b10d52 0x1ce45cc4b1d8466) (w 0x1cf411e835c9733 0x19b45754c75863a 0x327e4e4892e95d7 0x84610882230019)) (q (w 0xdba111c7d30349 0x1a9c24a47d386fe 0x1e72651c6ad1943 0xffa652c1f903d2) (w 0x319c1b681e305c2 0x2a8e2768aa285c3 0x20da653c6a70c71 0x8041a54ca980e6))))) (q (q (q (q (w 0x1ba425586e29957 0x313e38c8c4e995b 0x13e2657c0bf1615 0xf4c5744cb18182) (w 0x1bec3b4851495d3 0x14f4497864b0c9a 0x199c11e844b0e7e 0x29ae01e8a6a925f)) (q (w 0x32ce35586b30929 0x1ace10986b3141d 0x2f5a25ac5ad0969 0x275606180bb13aa) (w 0xd62507c0bb0f31 0x16a65ac6fd0dde 0x19ac46b405b812a 0x1bcc1ab4cb790be))) (q (q (w 0x31dc03d435786be 0xc94574435f98ce 0xca4075835c95d3 0xbd40f982b89973) (w 0x32f61dd84089977 0x1eda65fc20113ad 0x20541788cc185f2 0x3316051835c9987)) (q (w 0x2ba24a8c2f512a1 0xfc5754cc7847a 0x332e0f9834a9993 0xd5a063c7bd018d) (w 0x68c3d34ccd847a 0x334641a8344999f 0x334e01b88350f45 0x2c445f3c2f917cd)))) (q (q (q (w 0x289e3a58a2699ab 0xdc266bc23b04dd 0xdec1a64cd98202 0x3a428d4cdb865e) (w 0x7760ee825a99bb 0x8a466fc4e90019 0x16dc4e74ce1842a 0x24660e4891899c7)) (q (w 0x339611980e906d5 0x287e3a58337143d 0x286a673c3bd0811 0xcdc1b84ce98846) (w 0x236a676c0e919d7 0x126c2f54cef98c2 0x10d4282449b8bd2 0x33ce357887a99e3))) (q (q (w 0x168c67ac4eb02ad 0x33e62ac883a99ef 0xa8a67dc0b50691 0x141a151c6210ebe) (w 0x1c8267dc6f319f6 0x274146458d8b1a 0x14461d4cfd812e 0x141a67fc61b1872)) (q (w 0x33fa016c503005a 0x30451645038cea 0x27ee61c89fa945b 0x149267fc41f0a09) (w 0x1abc4e04d0193a2 0x139467c4d038c36 0x24aa682c5a919f3 0x171a495c21b0c36)))))) (q (q (q (q (q (w 0x171a683c5ed0aee 0x2adc4294d09904e 0x684092485390ca 0x2ade3ac849490cb) (w 0xdaa685c1d504b5 0x2f82686c2330776 0xeec2054d0f8592 0x344e2cb816e9a23)) (q (w 0x2a2a68ac17b0249 0x1b2403d4d178182 0x346e39688fa9a33 0x2a1a68ec92711c1) (w 0xbd46794d1f88aa 0x19cc30d89c10822 0x1c82690c72f11ee 0x33cc0ac4d23866e))) (q (q (w 0x3443d8441044e 0x228419c833b149e 0x1104071850a9a4b 0x225c19c833b001a) (w 0x1efc2334d278e46 0x102c092841f02f6 0xbec17980b50a16 0x19bc01f8411068e)) (q (w 0x1efe398872f0de6 0x142c694c43b0929 0x1d6454580b51a57 0x1efc69387210912) (w 0x154c39187330e56 0x33ba244c4e50342 0x122469287210eb2 0x1cac30d8d1f09ca)))) (q (q (q (w 0x3484391873309e6 0x122639788f70342 0x23023dfc75d1a45 0xd12244cd1b0912) (w 0x5c45788b2b15e6 0x22ac1a380bd016e 0x237c30d84e50f7e 0x122445d88eb113a)) (q (w 0x1bb4379872b0e46 0x1ccc398872f1a36 0x1efe33b8a728913 0x2276379892711e5) (w 0x2a1a244c8690912 0x236a539c8d308a6 0x1224579c6f3159e 0x2aac011805a8913))) (q (q (w 0x341422c405b9262 0x19f4242847b00b6 0x158c02dc4350996 0x29cc46c4aab91a6) (w 0x1e2c555855d00b6 0x115454388e280b7 0x1e141b2865094e7 0x186c33886c512d2)) (q (w 0x228447b84e50aae 0x16c53985cf11b6 0x33bc67d405b8f16 0x7ec60587050eb2) (w 0x23cc27285570d8a 0x16c46d88f711ca 0x122468d81170e56 0x345c39987310e5e))))) (q (q (q (q (w 0x131c2d3860280b7 0x26b619b89ac898f 0x1d6c54684c70929 0x1b1460587850eb2) (w 0x1cbc43385570f16 0x21842e7873310ae 0x122468d873100b6 0x131e3628c0a8913)) (q (w 0x16c2448acf10bd 0x187c390405b8de6 0x1e3436289868913 0x16c45088f710cf) (w 0x261e68d87330e5e 0x343598a0310f5 0x33bc28580e301a2 0x1c5469488b1092a))) (q (q (w 0x1d6c3ae87170e0a 0x1ace68d89870eb2 0x1e1428e8c030cb1 0x33ec3c686c5007e) (w 0x282c0fd866b119e 0x125467788f307d2 0x16c39588a111ca 0x1c1438a87330e62)) (q (w 0x261c3ad87590e2e 0x249a505c6b31a36 0x1acc50588f10de6 0x21cc45346b38e5e) (w 0x346c4c3875d0d66 0x16e4348d1700b6 0x1c82359cd1106e9 0x34a431e487389da)))) (q (q (q (w 0x249e39888e491e3 0x141c1dd851d0f11 0x2a2c05a8c610816 0x1c1c38a88ed0342) (w 0x94460886510ca6 0x139433c86c50e56 0x228402d8d1b124e 0x261e39788f70e66)) (q (w 0x186c4f78b810e41 0x261c4604a0b8cea 0x141c236850a930f 0x94462e8b8088db) (w 0x219e38c88669517 0x9441f4837d06da 0x1cac02d8d1b130e 0x238a4c3c7331142))) (q (q (w 0x23da555c72f0e62 0x2bcc4c38c038e5e 0x24444e3807a930f 0x302a579c4cb1812) (w 0x1e2c57947ef8fde 0x19ec39586510e2a 0x1b143294af38d8a 0x2bcc604c4550cf2)) (q (w 0x18846448c5095e7 0x19e42ab86511646 0x261c02d82510e56 0x155c27289690d8a) (w 0x9444c38af30b9e 0x1942579cd1b00b6 0x234a4e9c65913a6 0x314639886f3159e))))))))) (q (q (q (q (q (q (q (q (w 0x28523f7c6790fdd 0x1fbc6284a158a9a 0x1b14395805b130e 0x346c579805b04a2) (w 0x1fbc39988a08fdf 0x236656788d88fdf 0x279430185a11535 0x43c3c586830996)) (q (w 0x13944a0852508ae 0x173c02d872b0aae 0x227c4c38a211556 0x23643f7872f0e66) (w 0x16e37987ef0e5e 0x7ec211866d0c61 0x1bbc46d88f3119e 0x102453782688cdb))) (q (q (w 0x26401582848ddf 0x1fbe02680210286 0x4f2028c67500a1 0xdc45458bd90132) (w 0x1341c0825106d6 0x19b63368868913f 0x1ea46cc1b3028d 0x66c624498780aa)) (q (w 0x236602a88d89443 0x2312023c047028d 0x231a537c8d30a6e 0x14be537852f0a86) (w 0x34a22a1c5af0f09 0x9244ce4a6f91fa 0x2a6e5468aa0933b 0x2a8603d8a8d1599)))) (q (q (q (w 0x1b8a555c2570ca9 0xbec64d409d813a 0x1bcc59581710f6e 0x1b3c4e94acd8dda) (w 0x2a6c03d871d15e7 0x27944854c4984a2 0x31762d1849498a3 0x2b82644c1b300f5)) (q (w 0x33ee0a08147020e 0x2ff267ac5d519e9 0x6b403d4bfd8cf2 0x89c0ac4d05837e) (w 0x2b2c6944d178882 0x2b2e39185090a0e 0x265a68fc25106e5 0x11044ef4d21820a))) (q (q (w 0xe04128836a93bf 0x34965c083709a47 0x349e51d8c3d06e1 0xe04128889f1a49) (w 0x34b637983449a4b 0x227e33c889f1a4d 0x34b2693c05b109d 0x1c8c4ef484d909a)) (q (w 0x2b2c5e7896293bf 0x1c843ac87750ef6 0x186c08485251702 0x228427289df0e46) (w 0x349c399872b1a36 0x22c23bac92711b6 0x1e64566877b8762 0x24d40f4887b0f3a))))) (q (q (q (q (w 0xd1c06180bb068a 0x23043ba88ed0de6 0x3244d94775913a 0x10e4238800d0202) (w 0x2b9c3558b230c76 0x26a244ec6730d96 0x16ac24a49a9836e 0x2ac444e89a90b46)) (q (w 0x7940f9887514e6 0x1cc468d872f1a5a 0x21d639886f31a3a 0x4244b48717098d) (w 0x228468d88750b9e 0x131e3998d270eea 0x1dd6130805b1099 0x2b3428e89f11161))) (q (q (w 0x1e6465286c5150e 0x30c05d834503d2 0x236c68d86f3068e 0x131c69389270ab6) (w 0x213639988a111da 0x1dd42ad85610cd9 0x249c2638261109a 0x228c1d888708cdb)) (q (w 0x19b633688c08eeb 0x249c336855f109d 0x1f4a263c05b098e 0xfa4493810910ce) (w 0x349c2638d1b0e56 0x2882263c7331142 0x28644ca40a5814a 0x2e02336c0590cf6)))) (q (q (q (w 0x1c2c38e825100a2 0x156c5dd800c80a3 0x134628484d8212 0x3142433c339001a) (w 0x348c0828c4900a6 0x21841c08d1b0e56 0x16c398884b098e 0x22a43368c0890eb)) (q (w 0x212c68d887507e6 0x131c430825100b6 0x2734020405b8e62 0x131c434466d88ce) (w 0xdc41fd8866898f 0x4241c08d231476 0x16c68d872b1a4e 0x1ccc45084c704a2))) (q (q (w 0x268c006405b9806 0x50c06e8b81098f 0x39c006472b92ce 0x188c555486781a6) (w 0x188c10682e090eb 0x22761bc8251065e 0x13b40868d010165 0x87425649278676)) (q (w 0x31c24b3c727069a 0x13b408680b313a2 0x268e0d98a6892d3 0xc24d4c0bb1441) (w 0x4040a949b3887e 0x139c0ab4153866e 0x29ce06a800c9443 0x4c44d14aab8192)))))) (q (q (q (q (q (w 0x319c0998c509347 0x195438e83711597 0xe0412887490cf2 0x2b9e011805e959b) (w 0x2eee03a8185027a 0x28a25e7c19b0bd1 0x310a514c4231582 0x283c3db4ac18e92)) (q (w 0x300e0d181f903d2 0x1bbc0cd81a319a5 0xbd40f98a4f126a 0x302619b83b110f6) (w 0x249420481f91351 0x1d4c1e1880b122e 0x302445889a9863e 0x223c43488cf166e))) (q (q (w 0x15ac08488fb1887 0x292624c74909e6 0x24941ca840903f2 0x1d4c1e1880b122e) (w 0x2182652c8a7063e 0x2c344444cd3961a 0x340644088870ab6 0x22c2652cca510bd)) (q (w 0x156c68dc8e5161a 0x224268ec8fb194a 0x2a62680cd1d1a02 0x233c4728c090b6e) (w 0x21ec49a86ff166e 0x156c43483b10e92 0x223c47d852d11b6 0x3e2604cc491a02)))) (q (q (q (w 0x12645c84c498646 0x179c3a78751089e 0x16dc4d88737154a 0x2a962db8bc68933) (w 0x2f5c07c80ab068d 0x2e8e1e68ba29723 0x2d4c22789931721 0x236c47285b7154a)) (q (w 0xd3c08b88fb1746 0x159c2b0845b0c86 0x1c024c9c52d1812 0x26c434583cd1786) (w 0x2052345c74f16de 0x2f0e2f4849b0b32 0x66c0d18b371601 0x200c3e5868b1786))) (q (q (w 0x2a945a9844f0ffa 0x222444385b709ae 0x159c4c9889110aa 0x45c604845b0ac2) (w 0x1a2e321852d069e 0x21da4c9c3b11155 0x1a2c4764bc38762 0x7a43e0468b9182)) (q (w 0x137c1a3834503f2 0x2b2c6754c098dfe 0xe041288749066e 0xbb433c8a8a9a03) (w 0x348c1b883bb0812 0xe0412887490212 0x102418d8a249a3b 0xa340f282ed068a))))) (q (q (q (q (w 0x1d2402c867b132a 0x274a512c38104a2 0xeec35a836d0e3a 0x9443a489b10ed6) (w 0x115456649d38b6e 0x2b363458a251a3a 0x220437b8a9919d5 0x22242db8b0d13a6)) (q (w 0x1d24084889e9a3b 0x347444fc38104a2 0x1d242968acd1122 0x3476345838104a2) (w 0x2b3668e8acd1115 0x274a680cd010d15 0x22e468088a30ea6 0x230c3458381113e))) (q (q (w 0x228a345cacd1176 0x1bdc3a9851719da 0x16dc128874913a6 0xebc68d48a39172) (w 0x33b62db88e4959b 0xebc5118b431155 0x22c45a1887a9447 0x34061d783b710d2)) (q (w 0x3a45a94d1d8d16 0x230468e88fa9a4f 0x2eee5dd834c9a3b 0x338e4728ce311b5) (w 0x32696c5b716a5 0x34c60658d2f81b6 0x34741288acb170d 0x1d24345832f06f6)))) (q (q (q (w 0x68c3e38b108d17 0x290c5a985e917ae 0x2c3a565c3cd0b6e 0x103c24d85eb05f6) (w 0x1ae40d187ba961f 0x34765d187710816 0x3472699c2f90821 0x2e443e487c719aa)) (q (w 0x1f245eb4cd59746 0x34765e087bb166a 0x202c4928c571805 0x22a43a98917163e) (w 0x238e44488d311c6 0x300e0cd81a31a39 0x1232669ccd310b1 0x126c58782f30896))) (q (q (w 0x1d4435c8c03081e 0x16dc4d887710e9e 0x2242044b0f89ae 0x2cac0b882230786) (w 0x5c63a9831f1016 0x9c4041c0830445 0x7cc5278b37079a 0x2f0c601c2f515ea)) (q (w 0x45c0b888ab1787 0x222c43188eb0cca 0x1f2407c48ef91de 0x4243a58c4281f3) (w 0x156c46d88fb0ac2 0x34d61d8887a9887 0x346c67185b719aa 0xd3c08b88f711ca))))))) (q (q (q (q (q (q (w 0x335647d852d09e6 0x233c2db8c091801 0x301c1384d3791ca 0x23dc08b8d369a73) (w 0x1a2c66a88db0ace 0x193269bcc430a5a 0xbcc11d840905ae 0x16e45c887c90f76)) (q (w 0x112c28a851914d6 0x1994604856711a2 0x34dc47c88e711ba 0xd3c08b8c4319aa) (w 0x2e42473c52d0d16 0x239c43448f98f8e 0xbec11148e7911e 0x23ba5c8c4090816))) (q (q (w 0x239e460868b11ce 0xdba477c0e9139d 0x310e19b8ceb1612 0xdbc1dd8b610811) (w 0xcbc472874b0212 0x2b3266ac8e706f6 0x21a44738cd50a1e 0x218c51188e699ab)) (q (w 0x2c245c348e799aa 0x239e47388c09447 0x2bbe20482f515dd 0x32473c8e711f5) (w 0x335609e8b09809a 0xdc44d189690492 0x25a6084874b0702 0x22bc58dc7531635)))) (q (q (q (w 0x934688836a915f 0x65c0d981a700f6 0x341c0804d027a 0x115c4b4833b0672) (w 0x3446279856b0212 0x35461e874b098d 0x4241c08d110192 0x1922263c4f30ad6)) (q (w 0x239a61ec6f50eca 0xdaa263c68b098e 0x2a0c03d4d119342 0x1a24124897f07e2) (w 0x32260d38c889a6f 0x1a2469b8aab027a 0x158468d80590702 0x23942db8d2711ce))) (q (q (w 0x229a263c4c70ac2 0x2aac4b483371636 0xe043a5855b1316 0x14c0d9813c9a6f) (w 0x1c7c55589689a77 0xe043a5852b1316 0x202c05284088a57 0xc7c1e18753072a)) (q (w 0xd1c1a280a58032 0x145c4544969863e 0x22a269ec6f70ea6 0x1dbc1e188a517f2) (w 0x2222457c8af1a7a 0x22bc55785b712d2 0x14ac2d78d36915f 0x34440d38cd48a57))))) (q (q (q (q (w 0x2abe1c08d3b12fe 0x54c55783f100f5 0xe0406c8d3b0d12 0x2abe22588ce82a7) (w 0x15ac0a9c1531a35 0x239c34584570a56 0x159c46d452b898e 0x2394557851a91cf)) (q (w 0x4245fccced11ee 0x14b4473852b01d2 0x2dba263c4c70d16 0x69c03d452b8d6e) (w 0x13406a8d3b027a 0x2302473c00d0d17 0x343432544c7898e 0x145437b86fb0ede))) (q (q (w 0x87c392834c96df 0x1e643ee824299db 0x22417882229a1b 0x23b269bc40b0812) (w 0x93414244c7898e 0xc04185807a9a7b 0x269a105c20b050a 0x1462185c68313ca)) (q (w 0x23ea69fc4df0146 0x30fc02f44c7898e 0x69c642813f06ea 0x148c38f807900ea) (w 0x1d2c22b8a3314e2 0x19f44794c3f8212 0x1e5c3a88b309a83 0x1a944158829106a)))) (q (q (q (w 0x191c4c486b70852 0xabc352c61113ae 0x189c00781e5045a 0xc60b180308f2f) (w 0x112432d8d410f2e 0x58e3a58a7108de 0x2e0400682530d65 0x6cc03d816308df)) (q (w 0xdec09f8197034e 0x30fc3a589270212 0x21620b1c4c70c86 0x2492359c91704da) (w 0x2f2442c40a5814a 0x19f43598797814a 0x8cc64b83a50cb6 0x1e44e88c8506ea))) (q (q (w 0x28d453885230e3e 0x58c01984771466 0x190c61f874b0212 0x1b46894163898e) (w 0x107c2198cb309ee 0x22b2219c63d0c72 0x245c35988590cc2 0xe94219879708ef)) (q (w 0x8cc12e8c9703aa 0x4fc1ba8033009e 0x1d40d389d1190a 0x1c2426a84eb00f2) (w 0x28d453885230e3e 0x1d2c2248a3317a2 0xe963218c3f0212 0x12ae31b84ab1941)))))) (q (q (q (q (q (w 0x13ac255877b0459 0x16bc292871b0e12 0xbc24284b70bd6 0x202c3a5846f0e96) (w 0x65c0d381b300f6 0x249c084837b027e 0x8b63218c3f0e96 0xfbc237c9171161)) (q (w 0x2e04006825306ea 0x13c084874b130e 0xfc40f2846e8957 0x2e0400681d506ea) (w 0x794116804f0956 0x30fc3a589270212 0xc2116c4c70c86 0x1a9443c40318872))) (q (q (w 0x214c4348665149e 0x65c01883b1001e 0xc60cb880b1162 0x123c2238b190909) (w 0x187c29285af0bb6 0x94c1ba8c310e36 0x1ec018800d1702 0x4fc0cb81a70366)) (q (w 0x1d2c493810909e6 0x8b42638643187e 0x5bc16086e48063 0x214c4e885db0b0a) (w 0x30c438d861f14ca 0x94c1ba82dd05d2 0x12ac2398b81001a 0x249c0848a71130e)))) (q (q (q (w 0x13c09c822d0e96 0x131c3218c3f0062 0xbd40f982688583 0x8cc1d8887b10d2) (w 0x111e19b83f106ea 0x11be47981fb08dd 0x13ac219847390d2 0x1494533871b09aa)) (q (w 0x12ae3a581930316 0x11dc43481fb11e5 0x135427589d10866 0x42451985230e12) (w 0x22c2219c643187e 0x1ace43486a59406 0x175c533479790f6 0x175e31d863d1966))) (q (q (w 0x192a052c0a51159 0x11dc05286110cba 0x10cc23887970bae 0xdd4119825d03c2) (w 0x131c61f8055009e 0x424019844700f2 0xfc4052c6430e96 0x2e041608139045a)) (q (w 0x190c61f8031009e 0x12ac0524433898e 0x15409c822d0212 0xc40278b810582) (w 0x10cc2638643187e 0xc62638163074a 0xc402ac37b111d 0x23e4588403191ca))))) (q (q (q (q (w 0x2ce2052c3cd05f6 0x20243e587fb17ae 0x19143b5874f1606 0x9c413781fb03f2) (w 0x166c332844b0b6e 0x14ac4aa41398b32 0x166409c8c071a3a 0xf2c56580a50b36)) (q (w 0x2d4c26b8b0f079a 0x21a4052caa50b6e 0x223c1a781170273 0x23042a2803106f6) (w 0xec4665887a8063 0x1540188163816a 0x2494458405590d2 0x223c160c0b5045b))) (q (q (w 0xc6018837b00aa 0x2d41d88ccb10e1 0x2ae202ac31110b6 0x293c3778311832e) (w 0x9c21d2c2f503e6 0xbd40f98a4f0622 0xec4332887b0623 0xc8c6464433898e)) (q (w 0x24d4138834b0642 0x111e69a82f503e6 0x145a23bc665022e 0xc423b44ab9812) (w 0x14ae3918c8a88ef 0x21a2377c08d0bd5 0x11de1bd888f08ee 0x11c42ed8187027d)))) (q (q (q (w 0x149428385090b0a 0x1d2c4a784e508ae 0x4fc391846e827f 0x329468d81090c86) (w 0x11dc0188869098e 0x3292237c37b111e 0x364443479781b2 0x11dc23787978f2e)) (q (w 0x10b2018c03106f6 0x19f462d442d893e 0x4fe084813e88df 0x145a018c0311181) (w 0x24c53444778b6e 0x1d2c08481430282 0x127e0278b808127 0x42461f80930286))) (q (q (w 0x334c05288e28ff7 0xd3c08b85450ff6 0x32941a18643098e 0x2c343fd8888814b) (w 0x1fee32184c71102 0xb8c46d813911c9 0x20261d7888e8273 0x45c19b80930272)) (q (w 0xc40528829869e 0x24c68d40a5898e 0x131c3fd832f1057 0xc42638829014a) (w 0x261c4f38144814b 0x115c12983bb07e2 0x2f34675836f1886 0xcdc321874b0212)))))))) (q (q (q (q (q (q (q (w 0x4e406b888e8ff7 0x131c1a781170ff6 0x175a09cc0a50062 0x5144ae888d08e2) (w 0x21b432581a70c22 0x7545a1866507fe 0x2154172823303c2 0xb041b783711102)) (q (w 0x354064800d1702 0x115c22481090e96 0x1d2c5e680d70c86 0x4e468d84c70212) (w 0x2222052c031014a 0x13cc08b8139888e 0x3a425542c18cca 0x16dc27981170866))) (q (q (w 0x131c19b80930582 0x14e409c42c1911e 0x24c27981170582 0xebc33284c7066e) (w 0x4e601880a510d2 0xb0621a867d08f5 0x4e605280d90271 0x346c09f870b0125)) (q (w 0x2940188643098e 0x230405280d90272 0x50c24f84568063 0x1d2c0848bcd0126) (w 0x4e617b8d38814b 0xc4443b81711325 0x424052837b1116 0x218c3328643022e)))) (q (q (q (w 0x199408b8bc2827f 0xc441d7888a8623 0x17045c843ff90c6 0xf0c3a98c570ede) (w 0x237c1ff88ab022e 0x222a09fc863027e 0x218c18883ff81ae 0x131c01888bb027e)) (q (w 0x22ac0b883fe8623 0x218c45d813f0622 0xc626381170062 0x34d209fcc190c61) (w 0x131c3a58109074a 0x5c644788e5066e 0xe9449a80e9176d 0xec429c85b710f6))) (q (q (w 0x223c47b8749066e 0xc60b88031098e 0xc20b8c3ad10f5 0x26a44474031875e) (w 0x25a445843119162 0xeb6018888f074b 0xeb4197837b1055 0xc64348031098e)) (q (w 0x1e5a0b1c163111d 0x35c01881630622 0xc646088690062 0x34c20b1c17b0a2d) (w 0xcbc08480931582 0xc4476431186f6 0xeb60848bcc8063 0x2dba1ffc4d50a29))))) (q (q (q (q (w 0x198c225843399ba 0x4040648142888f 0x2944c58a7288e3 0x29a224fc3810212) (w 0x2e0408081450136 0x120c2408439001a 0x1641c08681133a 0x112c2db84328957)) (q (w 0x1e5e4d3800c8baf 0x5860a181610289 0x1e5a2ebc6630bad 0x16434189e513ba) (w 0x294064849e8ff7 0x30e44ca449f8702 0x1bdc4e948298cea 0x32415c5b70a2e))) (q (q (w 0x1d2c24f485381ba 0x50a24fc031098e 0x218e1c0898b1556 0x218c436c0e919c5) (w 0x23dc22388cf00b2 0x218e47285b70702 0x34ec0268b8114d1 0x3641c081430282)) (q (w 0x31dc3fd88ae90e3 0xe040a381b300f6 0x40407480d908b2 0x22ba43bc871020a) (w 0x14c02c807b18ee 0x21c4074810510ee 0xc41c084c710c6 0x131c0b04863893e)))) (q (q (q (w 0x127c43680310702 0x5044bf8aaa82c3 0x1a2403d81a707e2 0x16468d8bf901d2) (w 0xe04263816100a6 0x51a0b0c49f0062 0x364283838102ca 0xa9a344c7110e06)) (q (w 0xda4457800d041e 0x34a40a980e90202 0x1a240268059095a 0x36428385090b4a) (w 0x218c381871102c2 0x54e24f8031098e 0x1642388c210ff5 0x54c171890101b2))) (q (q (w 0x11640188381098e 0x1fbc5bf4153893e 0xe046918ac106e2 0x20aa0b0c2510e92) (w 0xb8c472816101d2 0x20ac47241618702 0x31dc40588a8854f 0x23640a3807b032e)) (q (w 0xa9c29c890100b2 0x36443880e9020a 0x227c0b087490702 0x230401884c702a6) (w 0x29a4612415391da 0xe044f28317020a 0x32c080814282c3 0xb841cf81e2854f)))))) (q (q (q (q (q (w 0xb861248a110c3e 0x115c1d68acd02a5 0xc5e26380310702 0x50c1b4c98b1a5d) (w 0xb8c22589f501d2 0x23ac46a88c911be 0x54c15383ad062e 0x115c26380310702)) (q (w 0xe7e06b834c862f 0x127e3818471921a 0x54c153832f062e 0xc5e26380310702) (w 0xe0408483690149 0x25c410e828e814b 0xcbc1c0868302c2 0x29422c81618956))) (q (q (w 0xc41c08153054e 0x321b4c317098e 0x25c41c0899d0872 0x1a0c1c082a70902) (w 0x1c0c3a58459192a 0x54c197831706d2 0xc5e26380310702 0xd3464a820d0019)) (q (w 0x31421b4c0df0e4e 0xc5c3a4825118ce 0xe0426382a706d2 0xc5e0a9832f0062) (w 0xe0410f82e10019 0x2b42170c04d065e 0x23a4171865d0896 0x23ac46a88c911be)))) (q (q (q (w 0xcc0a982e1159a 0xc5c02c8457075a 0xb8626380310702 0x32c0808a690281) (w 0xcbc1c084c705c2 0xc418b805302a6 0xe04197847085c3 0x57c0a042e38e06)) (q (w 0xb8c06581010166 0xe0426382e10e22 0x57e0188153065e 0x83410f8cdf0959) (w 0x13406f8727069a 0x227400642e180b2 0x9445c3835f0202 0x14c170815f0e92))) (q (q (w 0xe042638317009a 0x57e0a9832f0062 0x16dc22381611169 0x151405284591172) (w 0x57c45f88bb116e 0xc41c08153054e 0x131c153849f098e 0x54c19780310702)) (q (w 0x22e43a583ac814b 0x16445a84570bae 0xe0426388bf014a 0x22ec45b85450062) (w 0xc4445140a582be 0x131c45b8545014a 0x22ec018838102a6 0xa9c1b440a582be))))) (q (q (q (q (w 0x57e197838105c2 0x131c0188153014a 0x2960cd8b2c8063 0x2ee19180bb068d) (w 0x2e52018c03111f5 0xc8c5ea41539656 0x5861a2834b0642 0xb8e19083230f81)) (q (w 0xc4600c81c90f81 0x142218bc201182d 0x321d6c4ad005e 0x127e1148471842a) (w 0x2be2255c0111615 0x131e5b887710e9e 0x12643fe859b1029 0x26c4227874f0ea2))) (q (q (w 0x8cc3294499954a 0x22437745d78d6a 0x1bbe0f286308d13 0x195432781d505cd) (w 0x1fee014844485cf 0x333a320c6410ed9 0x2e6c5b8480b8336 0x1c7c544835a9057)) (q (w 0x103a431c7130636 0xd62436c1a305f2 0x21c616382cb1716 0x2efa43bc23d15b9) (w 0x199432689390892 0xcfc48f4879847a 0x148e08385229117 0x223626b84db01f5)))) (q (q (q (w 0x21a445083c904c5 0x340444742638062 0x12ec3d3426384c6 0x12ee35d848d1072) (w 0x1dc42f582d50c8a 0x1d441ac89050a2a 0x2dc437c86f70e9e 0x227629c85b70792)) (q (w 0x1dba131c2631181 0x112c602489f975a 0xd1229bc5370cce 0x283c451c83503da) (w 0x1dba455c6990186 0x22ac2cd85e31782 0xbc417c87a30f6e 0x22ae5d184090816))) (q (q (w 0x22b63cc8be70f6d 0x1902457c21b1905 0x1eec06282d50036 0x3ec3e287c90f7a) (w 0xb543dd40c58146 0x1bdc446876d0f92 0xd62062c0c509f2 0x2a943b889c90c8a)) (q (w 0x12661e485b70932 0x68c207808d0bd9 0x112c16a84c68c83 0x241455287710346) (w 0x15142db889d0932 0x16ec5e744998792 0xd64062835a898f 0x16ee1018988818b))))))) (q (q (q (q (q (q (w 0xf242db84991789 0x190426380c48933 0x3161e485450932 0x12662a286691451) (w 0x21ea320c65d14a5 0xe923dec3c91156 0x151445087bd0762 0xc942f180c4874b)) (q (w 0x102c1d788b11056 0xe94450888f0792 0x236c01888c1022e 0x29740518310818b) (w 0x2972188cbed1732 0x40c57b43a58402 0x51c0a0804d05c2 0x259a170c38501be))) (q (q (w 0xda22f1c34d043e 0x13a42f147bd870a 0xd1a1b4c0df06d2 0x13cc08b831d0622) (w 0x223c06280311142 0x141c0b282e08623 0x1c9c06f855b09ca 0x22763938c6285c3)) (q (w 0x23942db83af1055 0xc418882e11142 0x1a1a018c0c504c6 0xc446040c58cd2) (w 0xcd4065834c8063 0xb861198bfe84c7 0x2241658b210445 0x1c741a643118816)))) (q (q (q (w 0xc601888ec9057 0x2462455c7fd089d 0x102c5568089058e 0x7b445648b78812) (w 0x22ee01e8bf6915b 0x142245fc0dd12dd 0x232621a893119c2 0x6432b80a3116d)) (q (w 0x1d843af8d2a916f 0xec443e48d58e2e 0xc601888fa90fb 0x23665d28cc317d5) (w 0x1140378b25180d 0x10ac3cc87ab0f8a 0xc841918ce91436 0x2a94589406f8dfe))) (q (q (w 0x10bc231845f0bd6 0x1e6453e87c50ff2 0xc841918a1b002a 0xf24133806f0dfe) (w 0x2b3c1188a2d0822 0x1be0d0850d1246 0x151c037859b0d31 0xc4476884f0182)) (q (w 0x136c0a5406f91b6 0x1bc460454789b2 0x237e35a86e480df 0x13da471c2d30c91) (w 0xbd457548e99526 0x23e65998a5e91d7 0x22c2480c923109d 0x38400649199a6a))))) (q (q (q (q (w 0xebc45840cf819e 0x240448fc3c301c3 0x1be018806f111e 0x2406276810d0a49) (w 0x1ba357c6af0dd5 0x1be3b1840309e6 0x249e450837910d1 0x25765748b1d0ed9)) (q (w 0x1faa4b3c19d0f6d 0x1bc47649938596 0x26560b888b080df 0x2fc24d4c7491489) (w 0x1da432649d18a62 0x274e22386630896 0x112c4f3c7691779 0x3002507c4470cc6))) (q (q (w 0x259250dc4d70a62 0x191a4b2c4590d06 0x262c69847658eca 0x157c3a581090126) (w 0x32540064a29865e 0x3122516c7070c46 0x10cc38089f50b82 0x10ca519c4d7069e)) (q (w 0x90a219c6f50eca 0x315c19087c90fc2 0xd3c3808a3315fe 0x1d96308844b09ae) (w 0x1f860a2824d1279 0x51a49ec053028d 0x30ea519c1b701ae 0x312c03d4a3597b2)))) (q (q (q (w 0x2ca522c68313ca 0xa1a0a6c10b029a 0x1a0c4f28a45049a 0x4244e888e4948b) (w 0x5dc5c849d181d2 0x8c2529cb370816 0x297e5788acf1692 0x9ba532c01d1069)) (q (w 0x7341224a67807e 0x6643784a718726 0x5de0bb82228de3 0x259a298c53112d5) (w 0x1d2c4ff49678332 0x27fe3e8812492d7 0x34d2529ca530edd 0x297c539c5df1806))) (q (q (w 0x23e637b88f894bf 0x28ca544c74f0ea2 0x1d241b64a3380b2 0x283c67289d29527) (w 0x283e2b48a3293a7 0x1ea519c32706b5 0xc8c1a34aa5821e 0x77616f81dc9573)) (q (w 0x21d2258c4b10ff5 0x1d144d647fb8e92 0x24063a5890090eb 0x195a4d6c05b1559) (w 0x19c4681465780b6 0x24ae338892a955b 0x2e0a27fc72309fd 0xdec1534acb8ab2)))))) (q (q (q (q (q (w 0x295639d8a54854f 0x286a568c5671771 0xcec0a64a1b8e76 0x2be63a48d1e829b) (w 0x30f2330c66110ed 0x19d469246ed8dda 0x2136272884c90ef 0xda2505c7491415)) (q (w 0x1c8c4644369870a 0x28a61bd8a289193 0x14da2f1c7270bc5 0x63c5dd45378e76) (w 0x2a6e3a28a9a9617 0xd7a330c73d0cc1 0x1d2443b435f866e 0x282e3918a0a90ef))) (q (q (w 0x28b21b4c72706d1 0x1cf443c4a2d870a 0x22b60ff88ac90f3 0x102c204808902ed) (w 0x1d4c5388ae882ef 0x1be41ad4a71864a 0x295a586c1731642 0x26f2587c7391716)) (q (w 0x1d2462c49bd86f2 0xde44d44b1386f2 0x1d2412883749633 0x2394084884e963b) (w 0x2cc3888a68964b 0x2cc61e188b0965b 0x1bc2ef83af14a6 0x1d4c0704b338e5a)))) (q (q (q (w 0x19744654b339666 0x33b44794b398cc6 0x4f401984670846 0x14cc225866313a2) (w 0x6dc50788e5119e 0x2ccc4348a2901ae 0x1cb4197806f109e 0x283e2af809293a3)) (q (w 0xd32514cb9304d5 0x12b25a4c0db0452 0x11a5b7c059009a 0x2d467f404781ba) (w 0x22ee01b88ba96e3 0x112c02d84330ec9 0xa641918c2e8867 0x91c3ee87e70f32))) (q (q (w 0x91e02d82cd039a 0x53a07cc79f01f1 0x10e45c7414f820a 0x25923b2c67d009e) (w 0xe0402c8a1f1352 0xbc006479f8ad2 0x28fc31b87fb12cb 0x14123fdc61b0ce2)) (q (w 0x30925bfc44101ba 0x22fc5bb4b83835e 0x10d434088bf931e 0x2e2e30e8ca6970f) (w 0x3cc58785d706ad 0x2e3e0168c7a8baf 0x21ea5c9cbf514ad 0x227c4e242118422))))) (q (q (q (q (w 0x13a4256489f8ea6 0x2e3e5c78506972b 0x2e4a4aec73912b9 0x1d846944b9381e6) (w 0x2e6e3b087209733 0x13025d6c6ad0c6d 0x23f25dbc7b5101e 0xcfc00648fd8ebe)) (q (w 0x2eee1928a569773 0x17aa5dfc03f11d5 0x14ea5e1c49b18a6 0x126c25f453b8b6e) (w 0x8fc52d44bf8bd6 0x2f161ac835b0482 0x27464e8837b109d 0x2ccc47b8b1910d1))) (q (q (w 0x22841dd832f13a2 0x21724e8c3c911b6 0x19ac33488cd1836 0x108c18b48cd8cba) (w 0x2332599c8cf111e 0x19a44528897066e 0xeec46d884f1666 0x4fa44bc3c90786)) (q (w 0xf0c48c413f83f6 0x21ba44bc9d1112e 0x225c479486f8762 0x233619b879e912f) (w 0x1e7c434866b14bd 0xeec44788b1066e 0x297e1e488a10786 0x2f2619b879f196d)))) (q (q (q (w 0x7ec0b0c161027d 0x2f243cf885f179b 0x229c44c8887066e 0xf241e183bb14be) (w 0x23cc4e88897109e 0xc40378848912f 0x229e39687630806 0x1bbc1a64897912e)) (q (w 0x297e57a8d348ddf 0x69617e87d50349 0x233c47b85330865 0x287c3cf89a911ca) (w 0xbf64348381066e 0x21ec11786831665 0x14c3c3806700c6 0xfbc1f8807b09a2))) (q (q (w 0xe040db834305fa 0x2894467406790d2 0x19c32e866911ee 0x297c434840905da) (w 0x213c44b88a71012 0x1d4c188876c80cf 0x177c03384091162 0x23cc3968897114e)) (q (w 0x197c15a8b0480cf 0xbf634186e8845f 0x4fe3358423027d 0x2cdc2058b0d1721) (w 0x229c45085df0e5a 0x10ce03388a08623 0x1db459082cb0349 0x2c3469b41a58112)))))))))) (q (q (q (q (w 0x197e2ef872d0816 0x1e7e2198897114e 0x2c3437c8a790445 0x10242058089034a) (w 0x229c2ef879f0e5a 0x10cc44b80670622 0xac4159862e80cf 0x19e03388da834b)) (q (w 0x30c159c1ff0695 0x23dc29989d28623 0x23344d488e5119e 0x22c419b8381143e) (w 0xf241dd872d1142 0x10ce42788a70786 0x3414681010fc1 0x1645c1899d13ca))) (q (q (w 0xe0433f85690eca 0x102c5908d368ecb 0x239405a8a0e8f3f 0x5cc5908b531512) (w 0x102c2ef822302ee 0x102417c82f10e5a 0xe043b288cf0a92 0x213c03388a7066e)) (q (w 0x10cc32f47658866 0x197e3b288a1114e 0x197c45887530f3d 0x10cc39688a70bbe) (w 0x1db459089928cbf 0x2241d888b10ea6 0x197c43d84090816 0xec639682610866)))) (q (q (w 0x1bfc33280c3048d 0x9a415b834b0dfa 0x1fc0f9893514e6 0x27440418223111e) (w 0x102445883c9079a 0x177c2088b43166e 0xec443482f5114e 0x91e1e1877a8447)) (w 0x91c52987530ef5 0x21a439688a70bbe 0x88e111887b0762 0x123cb291325))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222653386473476),(16,7969822190145161576581),(18,1026937276964839561),(22,9003002018649834406021),(24,1144037463540572278),(26,3837138964855463813125),(28,8117522257819062239384),(35,65289853400915678338359429),(40,8523427187535832834217),(42,7084306410959777734676),(45,974901),(46,70125077104573321095487640),(51,1026937271796375576),(55,1008876143438897217),(57,222654191878160),(65,3541982045879048273929),(73,65289927187904619238072468),(76,12819243169),(78,9445804952208547651729),(82,53330676506655),(88,117658147291287),(93,5704687635),(98,499958389288804420),(99,14499519157499955658756),(103,12148031637),(112,1482810),(124,16321753078515690612342788),(127,64382199801014222205427859),(136,819743653069250706),(154,70124191552762045392953493),(156,257520848090868979302872154129),(159,454910296507981865),(166,945856537733267603),(167,67102393593633675196752025),(168,9224371956933029675167),(169,160950038718478291258126254096),(171,999920078253867195),(172,8707894651364685938852),(175,7969952807180618244249),(176,31435797930614756380803096),(177,35666780062882019517390879),(184,12550840364),(187,3542202739855123136536),(196,14646953510047129419780),(202,73752924434039987816964244),(207,3579064689608527872017),(210,3800484182881995169835),(238,100067035119783),(239,75566940623001156505100451),(243,99510164725792),(245,9445881521098123100343),(259,30224768984008544149979140),(261,55616971036922052972101768),(264,99516876472364),(268,70124486732196270763475077),(273,954832945695694872),(274,127008962420909),(278,12482682900),(279,3800484189480675581997),(280,46732801245209),(291,18444965488325148412005363655647592464),(305,9002839869818506780819),(318,4381418948600595886251992049705010),(335,6899906537418279641241),(337,129208119943341),(339,7969817698090406273160),(341,131403183644834),(345,29140078198789),(350,737829794609565677363315097612),(352,8449581680390435315910),(368,8560118005450527875111),(369,3099291723202612600836),(371,609136625549358428175966994597),(382,9445804936813304217769),(383,14905257468874591666192),(385,11879686302),(389,7416419872882348507272),(392,46732801318917),(395,468429891147571245),(403,216057726263300),(406,292172589650920822259486687236),(427,34088551759894),(431,74355837817346209709605008),(436,65289853472984818926297241),(437,855785096552431766),(441,74356059173768196061970585),(461,9003074083389556687011),(463,9002839869819446395033),(466,55529028624429),(470,604183655912936430039031128212),(488,1783460091014864912),(491,524340),(495,106115691405456),(507,140200551866512),(511,7785057475544413298758),(523,77682560577619534917451926),(534,32946327961800136819097604),(547,3732416491514034475475223639154761),(566,73752592523266994701131924),(567,8707894644217054699668),(568,1031423831544316036),(569,125356809191477),(570,119311374540937),(571,38387748641263419956805654),(574,65289410742128095838478472),(580,75566940623002805772632227),(582,4095654622005155168302),(588,3726679202636424093732),(589,436900846807654432),(591,125906229436562),(594,663568806056638442142450188292),(597,31435797948646747076108293),(598,604183655912936430039030988932),(599,74659729681894429093560452),(600,125357748953229),(602,8707822583874506489996),(605,274854729019146898384798203934),(607,101553347939365898644881424),(611,4685909894469522038815),(625,14942268070955837972498),(631,75566940623001157109194899),(632,5071211541165059919798140304507026),(634,3837377677628765667349),(639,8560320693827207323812),(641,4949479940807540128452388091789458),(642,990910679573102740),(646,382835107532316680),(657,8191327264457341788313),(660,1044961020786090153),(661,8449581680390569533588),(663,963886881912397913),(664,454911396825079828),(667,31133418946813199529615398),(669,4685909891718998056985),(673,1153061708312854623),(675,1270061829732941851),(677,80999801004296306214174724),(680,3578997148809330630676),(707,9076793500193768792262),(710,74357940935343790536409266),(714,9224385468831423414426),(733,463926291520135173),(734,38387305910397901178519568),(737,237713202778018648455519567888),(747,574474000999981850562608422937),(753,4381527900321481439729077982666900),(777,481942341511651369),(778,4501537034272000925731),(788,468400752277348360),(791,486445391383437348),(797,1062977070777794724),(800,531485236082286662),(809,1071984270166769830),(811,34088551882774),(816,495452590638030889),(822,5354813653491273922465216791248900),(835,499958389490360388),(836,436900846807425041),(837,6789185538379278893189),(844,414379549934395412),(850,102258138521641),(855,9445777926760881848493),(857,102265856106541),(886,4686026994657910317094),(887,4949363559935925648426429181608004),(888,1783461189653897241),(917,40878142398283763899837342708879507592),(923,4685909892270431715390),(952,69826371108926),(953,396363501016621076),(954,105557411708972),(962,1153061708313116862),(963,62870636635070971071570060),(970,74356870862036485904154771),(971,70124486732194070196715652),(972,216056316706820),(973,3320567072149536391172),(974,218255339962372),(976,220459195646028),(977,217706389553168),(978,224852409729028),(979,224853215133712),(982,3252489),(984,3219725),(986,213858098855952),(987,215507366297616),(988,3187055),(989,220455168622608),(990,7859128224800700571794),(991,1148544913740734662),(992,3099206139966084235268),(993,3219805),(995,3252503),(997,3350807),(998,3219739),(1000,9076653868811559428119),(1001,74356059205296692592320662),(1003,486445941139071012),(1004,3219749),(1007,3252519),(1010,3350823),(1011,3219755),(1013,1807988108998335512592),(1015,534847829968333896031388483717),(1016,4686022498755333808183),(1018,38083487868852574695440400),(1019,423386199433338905),(1021,73753182900152591858458770),(1023,3252551),(1024,3285319),(1026,77380661420840772978475182),(1027,8449410519962276364451),(1028,1531956),(1029,1842025578270933025),(1030,224307486343244),(1034,216061149134924),(1035,31435318297265438485454873),(1036,990909029164671124),(1042,4501537037571811065906),(1044,69823915515782244624121992),(1045,9003033526252892094612),(1047,62870636635070970534658181),(1050,218256615301124),(1053,8449599696438547857609),(1054,7416383839136856023180),(1055,12550824068),(1062,604179726793211598816805068946),(1065,959355791340642450),(1073,67103352950424095817187383),(1074,3579064702802667421704),(1075,117110136389781),(1078,436884902143959057),(1079,102816551452716),(1080,4686004453566807679023),(1081,75566940623001156840734867),(1082,1148520721666203798),(1083,8523427186985137283222),(1084,67103352950386161659338793),(1086,139650527117356),(1093,75566940623001157109244051),(1094,10256772556582583205911),(1102,7859263336088862007444),(1103,4381532852081638324510356417241143),(1105,1787958192144408580),(1109,215511124738119),(1110,240180014621494573192085487634),(1111,9113754549483296104617),(1115,292173496603562474859313479701),(1117,22064925534484117701410825),(1119,574473397201542202150675054745),(1124,69823915664425224804671636),(1130,75869098223371226216620180),(1132,32040113293503725050454061),(1135,1062977069368344687),(1137,35667370430758769427734575),(1139,55617007930408000696795282),(1140,4706053881015717925476176705003602),(1141,3726571101399275610120),(1143,5571448186699267104853),(1144,604185469892033728732838142116),(1148,37178380095288521704251412),(1150,74357608907455764484284594),(1151,126456052408487),(1152,999917878961954963),(1153,3468384250457521315862),(1154,3579064714899979952159),(1155,4058752127206357917737),(1156,3726656682439264059465),(1157,8523224525002375504008),(1158,99517145063570),(1159,15100919969),(1160,9445804950009054306449),(1161,3911115109376611991556),(1162,3691421716),(1163,3959857188),(1164,475180),(1165,3984965149814423920681),(1166,486445391383207977),(1167,99514325671999),(1168,9445746397716004733073),(1169,53330676531225),(1170,3959857172),(1171,101716972716072),(1172,8560118005452541993105),(1173,1099005318040756393),(1174,4705974643180616152296367273189426),(1175,38387195193896963911598121),(1176,1040457422299799716),(1177,55528894382125),(1178,29140413947945),(1179,1049448671051579432),(1180,4058752127205888016406),(1181,126457260343401),(1182,65288783422205408773832849),(1183,9003002018649833939091),(1184,9076798002144061595846),(1185,117661167190105),(1186,35667370430758769427669033),(1187,75566055071195379099230367),(1188,9076798002144061595798),(1189,1004372544080232558),(1190,9076870067985375895718),(1191,9076770979996407218326),(1192,571992890495311913),(1193,74356833941526190025367704),(1194,3911115109377417396240),(1195,9445804950007913652393),(1196,16443154516),(1197,64382716314358482300223624),(1198,4990047236500343923828955613192247),(1199,9445804952208547520681),(1200,7859114700806403817619),(1201,959355791340642436),(1202,108312969625746),(1203,1765446791144415257),(1204,572010483352559669),(1205,7932928714643804045465),(1206,47834460618772),(1207,69219378967641615043338372),(1208,574473094970082794893887996036),(1209,9003002020299303198868),(1210,106114751733918),(1211,8560158545546373832840),(1212,869295345141883030),(1213,105015038714000),(1214,3837386668332527419400),(1215,7010591510957722460310),(1216,1031417234474549380),(1217,16845856894),(1218,30240126828564),(1219,905319193217540233),(1220,56631627382820),(1221,9076626847213192241302),(1222,8449626716386239094953),(1223,8560320698775009566884),(1224,8523368657784919367830),(1226,12147179564),(1227,9408668240540568117398),(1228,9003074085041173471428),(1229,9408812373323179147414),(1231,8560118008751278309512),(1232,824251651749822608),(1233,74356944621990632886640793),(1234,9076667381809868628118),(1235,8560118009301034098824),(1236,8523251547150365376681),(1237,1022438076189417620),(1238,34088551882790),(1239,1022374296796299300),(1240,572024229395619902),(1241,69218567076679453313663109),(1242,9371810715761507786807),(1243,9445881521098324631742),(1244,29139474128901),(1245,8191327264458147430550),(1246,64986773391292577327947926),(1247,8560320691627378450601),(1248,8707908163813708046537),(1249,70124745022643749386526856),(1250,69822948237334),(1251,9445881511201578803369),(1252,69825297104947),(1253,571991241496346666),(1254,3837319124235667931153),(1255,4353854988144777797654),(1258,210466129132587454921537937429),(1259,59380540940324),(1260,12953460894),(1261,9445881511203122495678),(1262,8560248627436069265541),(1263,8449581680390569140357),(1264,8707921674611717644457),(1265,1099007517265797316),(1266,11879653534),(1267,2576123542325278635753786657202198),(1268,824254399589310608),(1269,9076811514592278274246),(1270,1108014716520554694),(1271,8560320698775009304709),(1272,1148548761762881719),(1273,73752924596188818204934349),(1274,4353827965997123420182),(1275,9445602264932320223377),(1276,3800484178484351311913),(1277,69823915520289693616095378),(1278,69823915659915026832359586),(1279,4989943235028163053393220659781640),(1280,69218973125745250625945748),(1281,32439150157865),(1282,73753035317191153861034117),(1283,328785314464317460),(1284,119859250946199),(1285,75566387153117803982545065),(1286,531457195314110505),(1288,9076653869361651851427),(1289,455615133428830169469295992983),(1290,116561655046169),(1291,382835108740366361),(1292,11073445941),(1293,463922444504834121),(1294,73753182900152593737392292),(1296,999920078253891771),(1297,4990042272649342409390900605296790),(1299,7932955736791659724953),(1300,4989928379747691700900711121625124),(1301,31435797948646748888268820),(1302,69823841719803699407298706),(1303,4381456084685895986375413943574564),(1304,752158315597078564),(1305,14499672300780288917508),(1306,574464631308560197744541761685),(1307,3800421139085892444185),(1308,414379550068875332),(1309,968375087236694163),(1310,463906499706937385),(1311,1099008066954502308),(1312,1099004218328064201),(1313,50583374045204),(1314,7416419880579332604062),(1315,4353724367810517680166),(1316,531460494117494822),(1317,1004422576154566802),(1318,55529297059885),(1319,35737148137504),(1320,73752592523266994364391474),(1322,463926292795432998),(1323,391847256133091353),(1324,9445602264933326987424),(1325,16624427273292065200537604),(1326,3691421732),(1328,9261121310098747441318),(1329,65289853454972069885542548),(1330,1787966988774432805),(1331,3837251556495415623705),(1332,74355727132375418508853392),(1333,31435650374687562276347921),(1334,74355948493304303560343689),(1335,619044377030187124733630783666),(1336,727947130257991412769911849000),(1338,887259710033141842),(1339,70125113957525223174881433),(1341,860279345967980594),(1342,213857293451268),(1343,4353868500592994476102),(1344,70125113957525223174881425),(1345,905324691513983121),(1346,9445602264933259878560),(1347,140203236565190),(1348,4686026990258857091092),(1349,70126220762173494709846185),(1350,140200551833744),(1351,30240126902313),(1352,106115086327859),(1353,8523251547150365376678),(1354,106115691372688),(1355,8560284664479895593158),(1356,5571448186699267104850),(1357,9408663734191557648528),(1358,74355948497810652570968233),(1359,55617339931263982684496008),(1360,77076953929147253691629712),(1361,9076798002144061104275),(1362,968374536876777616),(1363,11073413173),(1364,55529028624425),(1365,10872889493),(1366,1040457422299799725),(1367,109958075703367),(1368,14362787959),(1369,4353854987594887520281),(1370,463904850171043881),(1371,140204578652364),(1372,3556933651),(1373,7969822190145161560087),(1374,8781690636508180324518),(1375,1044961020786090148),(1376,1040432681274597526),(1377,46732935602201),(1378,65289410679062857581273236),(1379,8191327264457341984921),(1380,46733204037657),(1381,8523364153085176242329),(1382,963869834583220289),(1383,46732801359897),(1384,9002970490153102155909),(1385,1112518865702125732),(1386,218256615219220),(1387,109961364119641),(1388,15906586797),(1389,129208120172745),(1390,4353927054535982620710),(1391,9408708773487305949344),(1392,783719254499467401),(1393,9408852908468805566609),(1394,1130524467246309524),(1395,900812295524974729),(1396,69822948237350),(1397,3726571092053426774024),(1398,3837170490052855488520),(1399,9371761210250601414697),(1400,35736879570961),(1401,631423777496863933121885970598),(1402,35738289020969),(1403,99517815996548),(1404,8523265057399088947353),(1405,1270067323734286354),(1406,38387305919409498479771664),(1407,4353895527687310065702),(1408,3763460089245669244944),(1409,1837526928593756245),(1410,463926292661215268),(1411,572010484828979259),(1412,761197407736316041),(1413,40545510826309376730891530528487579796),(1414,4686004453566807547935),(1415,4685968438514153873433),(1416,1783495275789672464),(1417,8523220020303370723478),(1418,8227779330014840504342),(1419,436899197540278292),(1420,8523251546600475345065),(1421,572022030170857531),(1422,8523251546600273944726),(1423,572022030372134943),(1425,1071984270166646947),(1426,100615448084504),(1427,1071983718397567139),(1429,35738087710761),(1430,3732416506929425325266455986593936),(1431,35738087579673),(1432,102263104741439),(1434,396363501956341780),(1436,125357748199527),(1437,16443154532),(1438,2109588495269298967992738181750792),(1439,549471592951078938),(1440,3837251552646923583513),(1441,571992890763747369),(1442,468400752277372933),(1443,1153061708850094302),(1444,73752924434039987816833157),(1445,3246910701343672049684),(1446,100067638698036),(1447,53330676416537),(1448,9445746397716005068960),(1449,51682885672982),(1450,9445746397716005101728),(1451,531457195313979417),(1452,292185285143085369019565654038),(1453,17248010336),(1454,486447590608248900),(1455,1482796),(1456,99510164791337),(1457,48518931464351934650942240337627774980),(1458,1581108),(1459,15053097155285377048596),(1460,1062977070777917636),(1461,4501537039771236974642),(1462,32644834507276465109377092),(1463,4949472509238775234862699766775945),(1464,990910679572062229),(1465,3837386668332997222408),(1466,1022435876964696212),(1467,70126147119328882098208916),(1468,391847256132993049),(1469,26295833830209098598187012),(1470,119687567279481713177509904),(1471,8449599696438547390597),(1472,12282388612),(1474,3911101602428839280644),(1475,69218973125754595669475481),(1476,8523265057399155925136),(1477,1099007517265797284),(1478,604183656060523895077528502472),(1479,9003002018649834406050),(1481,35666558697440188184322073),(1482,604183655912936424537983180932),(1483,4381515518200931344485162485579785),(1484,9261319493223376789691),(1485,74357940935341590908985522),(1486,8707854107422362206348),(1487,3173164278886158188548),(1488,2393537275542229060697059556999172),(1489,69825498456095),(1490,53330676473887),(1491,74356833937021490886369432),(1492,73752334255334215747051668),(1493,9003002018649834152084),(1494,9003056068993060806852),(1495,9076838541686392299686),(1496,125905692565650),(1497,66498890031626628634001540),(1498,35667370430758769427931209),(1499,3542139695506580029456),(1500,102816351010948),(1501,391847256401567769),(1502,33249297426088779860983830),(1503,3726571101399275610137),(1504,4686026979260921790480),(1505,117269383594356077916061712),(1506,292184981398848812186400325636),(1507,4353854988144777797702),(1509,2804112281280459153412),(1510,3837377677076996628504),(1513,240189082819596848264777154576),(1517,9003002017000365129797),(1518,38387305887873854989656080),(1519,486445941139087396),(1520,16019964363487499526471684),(1521,32040113316027771239383056),(1522,1004420376862843026),(1524,53330676359185),(1527,1769961385082691605),(1529,1044961021926908037),(1531,16624242828372074685399044),(1533,29140413898787),(1534,9445804952208480247977),(1536,35667112131297494145056841),(1539,436900846807162889),(1541,1148555359906701527),(1542,725127920196173844),(1543,7342335617775384059989),(1544,1108014716520554662),(1545,91882088771732427979923472),(1546,14647169687227289714692),(1547,468429891147571236),(1550,4353900032388126613551),(1551,119687235224578136406892576),(1552,7969822189595405746312),(1553,8523220017553987543176),(1554,65288746528717261757423752),(1555,311979932621640293555389054985),(1556,7416383844085396471847),(1557,968391031162069145),(1558,64382716314359581811826824),(1561,16845996219),(1562,1112484776747786402),(1563,38387453524891685003911241),(1564,125905424130194),(1568,4381495706021261492624337459609732),(1570,1108014716453175462),(1571,9445881518899301408958),(1574,70125113957525223174865049),(1575,1148553157863170223),(1576,8523224525001905651848),(1578,70126146975193350909526149),(1579,572024229798092847),(1582,128657961754828),(1583,9408668240540568248489),(1584,15705284821),(1586,9445881518900173562039),(1587,9076626847213796245663),(1588,71335183677956398759051412),(1589,32040260867454665727688722),(1590,31435650374687562141933576),(1591,3579082729848782200849),(1592,999917328065290387),(1593,9076870068535265927331),(1594,463901001746030614),(1596,64986884076261718724296848),(1597,117108861214852),(1598,14295515285),(1599,9076667381809868628134),(1600,1040457421293019305),(1603,3837377684774920298501),(1604,11678261401),(1607,900812295256481924),(1608,4381530368342877960579801465110664),(1609,73751264213560905203613829),(1612,14610258191279034998814),(1613,14610258191279907536926),(1614,1112518866104737967),(1615,4685936917165052977193),(1616,130307497607372),(1617,15906676954),(1620,201763470950416),(1621,55528894341140),(1622,1153052362061488304),(1623,31435797948646747076239365),(1624,3394597273064513642521),(1625,130307497607341),(1626,54429986775078),(1628,531454995149824019),(1629,3984789483037120610345),(1630,12818325552),(1631,486445391383273517),(1632,14462540114705189806110),(1634,4353679326865300561939),(1635,572013781484757033),(1636,3726571092053426774041),(1637,29140078370836),(1638,463904850170945558),(1640,218256615178244),(1642,455613017550364399190490120338),(1643,3837386664484639416328),(1644,74355727132375418844422291),(1645,9002835366218879410324),(1646,5571448186699267104838),(1647,117112149655684),(1648,1031441426817654949),(1651,35738087776304),(1655,15705284692),(1656,8449599696438547783828),(1657,15906676780),(1658,1148538865957134523),(1659,1013431976647647419),(1660,1031445275377049801),(1661,534855083523274103454310801556),(1662,8560230603689764896913),(1664,99517077643329),(1666,106114550341785),(1667,7099155351487940967603626408411166),(1668,15053110669932885622814),(1669,819750800968704165),(1670,16322195845417702990692356),(1671,155996465025001866579073433604),(1672,57430765657765662059315344),(1674,3246910701343672049672),(1675,8707894651364685750405),(1676,140203772854416),(1680,9408668240540568117401),(1683,83019436843093),(1684,1053968221517553861),(1686,572010484829167638),(1689,35737148063761),(1690,1531948),(1692,257520848090868980952139595793),(1693,6789163011584847675537),(1694,55617340003333672759754888),(1695,4353827965996116385811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480834,get4 s2480834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a134c3791489 0x91c3b743b180ae 0x1dba123c72d0eda 0x10ce3968a890b86) (w 0x197e58886f11a65 0xa4619582911395 0x14323b2ca650461 0x2f843788411010a)) (q (w 0x1dcc190801d0eca 0x223c0608231159e 0xf2c1d7877b8a9a 0x2a24123479f879a) (w 0x1dec06082f305e2 0x2240cc83af111e 0x177c3cf84090816 0x91e396854d00de))) (q (q (w 0x2bec1ca477b9662 0x2fc3ce87cd0656 0x10cc37889670172 0x1d4c3b6876f0596) (w 0x91c03785df1162 0x102c0cc84090112 0x1be396854d0ef6 0x1fda123c78b136d)) (q (w 0x5c03044338b5e 0x2f1a00bc2bb0572 0x27941d840618e62 0xec61dd82468573) (w 0x1e0c3c085d31a31 0x16ac490477b8f16 0x1b24487479f921e 0x2cfa3eac7850c12)))) (q (q (q (w 0xa565f7814b052a 0x32b437386ad0d09 0x183448782db04b2 0x1a162d584c50ade) (w 0x1f5626285ab0fa9 0x2d2a3f0c78b0b9e 0x5fc0b147f782ea 0x2c741c6887482c7)) (q (w 0x1d744584897866e 0x202640488b0914f 0xeec123c24711d9 0x8bc47948cd91ca) (w 0xa3c46787eb0cfe 0x1f402482690822 0x23dc00689e5121a 0x317c087810d154a))) (q (q (w 0x26f458c83791422 0x264e197874304c2 0x264c0f3c1e710d1 0x68445088e50776) (w 0xefc1e083bd119a 0x27a466c88f1012 0x279403280490992 0x4340068aa5032e)) (q (w 0x284462f8993021e 0xcbc3a189bd06f2 0x1d643f084948093 0x13262d588ec80cb) (w 0x79c0cb81a10072 0xeec27981170092 0x1d6424a83c1077e 0xe3c1de88a10eb6))))) (q (q (q (q (w 0x202444788e5119a 0x1260fb826a8073 0x22840f3c3bd01c1 0x10ce21987828fc3) (w 0x9740f0800b09e1 0xae45a980e906ea 0x16ac0348ae30ade 0x16bc36086c5092a)) (q (w 0x13443c18781188e 0x1e2c03b80750376 0x1d1428784f30ef6 0xdbc5b0892683c3) (w 0xcbc1a783bb01d2 0x120c55788f68573 0x1b5c36d86c509e3 0x112401987830f12))) (q (q (w 0x2d4c4fa81250b5e 0x15b40d084110572 0x13cc08b81e111da 0x1cc429a850f0776) (w 0x20263f0832f0e8a 0xbd40fb866b04d5 0xedc520887b11e6 0x249c1bc82330d0a)) (q (w 0xcbc1a7836f06ea 0x1f542d7877911de 0x1cc428784f30f16 0x1d6c24a87150e8a) (w 0x1f3414a46858eb2 0x2e404289550f6e 0x2d4c09081250b62 0x23b40d084110572)))) (q (q (q (w 0x14d41dd81170d0a 0xefc3a687e10e8a 0x125424b88a70782 0x2e640487590eb6) (w 0x1ad43628add11ed 0x2dec3aa8614852b 0x166416489550fea 0x68424d85e90822)) (q (w 0x16bc3c58af111da 0x32bc14a87890f02 0xdd449382330cd6 0x1bc074817b06de) (w 0x1cc429a84d70776 0x1f841978745069e 0x2e439288f30e0a 0x1e0c2d789ce852b))) (q (q (w 0xcc27842b98e62 0x1b5c36d86c50892 0x6843c489f5024a 0x2d4c476856d0b5e) (w 0x1c1414a82b90f16 0xeec27981170172 0x1d1439885350a1e 0x33c1a640b98fc2)) (q (w 0x21a44938ba7043e 0xe6214ac32f069e 0x1d5c2c1870103a6 0x2fbc413832b0b8a) (w 0x74e3db87a70b86 0xe601c80b9111d 0x228205ccd2706dd 0x2b0c01c42b9877a)))))) (q (q (q (q (q (w 0xec4472432b9142 0x1fdc613850c8763 0xd1c208831f0592 0x1bc1d888ed0342) (w 0xd3c2a680390182 0x286c315842e8763 0x3a444b88f70c92 0x6842ce857716a6)) (q (w 0xb5c16982c90822 0x1fcc40d87f907b6 0x2cd400e876514fa 0xc8c45882310ee6) (w 0x1a6437e831f0642 0x1bc2018117068e 0x58c1a783430776 0x3042a6805b09ae))) (q (q (w 0x58e19583b10072 0x233a118cac31141 0x2b24453432b88fe 0x1baa01cc03902c6) (w 0xdd41c6827f04f2 0x1bc47d416386de 0x1b0424a40398072 0x9fe2d58b5484f3)) (q (w 0xe363bf86c1092a 0x23b21d8c0391245 0x13ac2ca43c19246 0x151c2be84f887b7) (w 0x1f345b383950296 0xb1c0ce89670f4e 0x102c20480eb0232 0xe41ad835916ae)))) (q (q (q (w 0xb1e19287330a9a 0x1d0c4db8c4700c9 0x9fc1ed849480cb 0x1b041fe890f0316) (w 0x173c3a1877f05d2 0x15bc30343db80ca 0x1a0c488442f96a2 0x13c65dd88b08937)) (q (w 0x1436197868503c1 0xe361c685a31241 0x22841d782c71161 0x1ab433e86e0858f) (w 0xe342d18ab68a6b 0x173c3c5892104fe 0x2a843a283c1121e 0xcaa13fcc5f11ca))) (q (q (w 0x14c413b8275083e 0x1124268837109f6 0x18454680e90232 0x23b40e9850d16a6) (w 0x2cbc0ce81a105e2 0x135c037840b0812 0xd3414a88f30e62 0x9fc2878ba7019e)) (q (w 0xebc45883b710f6 0x1d1408b80390a9a 0xcbc1a7892710d2 0xedc43d8af5058e) (w 0x5f42e240cf8072 0x9de03e804483a7 0x1d7467b82791815 0x8c444742798b9e))))) (q (q (q (q (w 0x78403288e484ff 0xc7c45388b107e6 0x11fa032c78b0636 0x19456741e180ae) (w 0xf04447827f022e 0xff2032c039019e 0x1cfc5c940cf830a 0xc7418f889284ff)) (q (w 0x1d543ab88f8852b 0x1d14546877a858f 0xdc617684068657 0xf6c13c879f07ed) (w 0x173c60589b70d92 0x19438284030f16 0x182213cc3b111da 0x13440dd879f18ba))) (q (q (w 0x302c1958b470d92 0x23b21c6c78b0b9e 0x1c0c1c683b78762 0x9e603282790e0a) (w 0xfcc1c6cac91161 0x9bc11d8b7a8783 0x1f4432443db8c52 0x1ad4381870b0a2e)) (q (w 0x1c0c3c187810b5e 0x2cec44743fd8e0a 0x165c606842e89f7 0x45c55985af1486) (w 0x3cc3c5854d09e6 0xfdc13b81248a1b 0x9043d588b112ce 0x33345198a37064a)))) (q (q (q (w 0x153401c8a5706ae 0x2c543bf424181e6 0x2fc12088f70d8a 0x228407984330a1a) (w 0x1e2c26b8ab10a9a 0x19447287050e06 0x2392120c3b704f2 0x13ec032427784f2)) (q (w 0x101c08e83da876f 0x2dec24d8c1d10d2 0x18542178b150efa 0xcac03e82c7121e) (w 0x13cc08b88b1119e 0x9e41d887050072 0x18441fe83f307f2 0x14c4120878b09ae))) (q (q (w 0x25b42158a430b2e 0x1cc4032854d0cba 0x2622163c277076e 0x1af421486490392) (w 0x20e43aa8757102a 0x2dec3d387b70c2a 0x197439884d701e2 0x1e7c62e44298c22)) (q (w 0x243c3c58b47085e 0x10a460e8406885f 0x1f42178b150232 0x13cc08b88b10656) (w 0x1c14381803900de 0xff41f983f904f2 0x135c2a6865d0c22 0x90403287310f16))))))) (q (q (q (q (q (q (w 0xedc13b82c7017e 0x11243df88ce84f3 0x1cc43838bc70a62 0x1e2c362877f0b5e) (w 0x21ea163c7030e0a 0x201456c88cf177e 0x2c4c1b888690dce 0x134458a80e90232)) (q (w 0x172c398870b0656 0x1b143c083f90efe 0x223c3c587030e0a 0xe413c88f7058e) (w 0x135c120854d00ca 0xec447683b704ee 0x16bc54c81628073 0x45c62387831946))) (q (q (w 0x1534381870b0806 0x1e2c13b84d700b6 0xe41a184f30e52 0x1c14120832b09a2) (w 0xe412083c100ca 0x21aa01cc3b111da 0xe447d406595de 0x1b0434d403980de)) (q (w 0x5462ec815080df 0x18ba0b1c2051829 0x72410342418402 0x9e6107828684ef) (w 0x146a163cd291759 0x26fa195c0e90b5e 0xcec3ca43718d06 0xede35686ea8763)))) (q (q (q (w 0x10221e0c03911b5 0x67469943fd85e2 0x10be0f3840a8853 0xaea219cca90d79) (w 0x684217449b8946 0x128e0ba8d14885f 0x1436197837706d9 0x1cc422586630c95)) (q (w 0x70468280308a63 0x15b60be86568a8f 0x324a2b7c49f1261 0x2bd22bec32f06f2) (w 0x93c5794595877a 0x16ae64881428b3b 0x1e0438c8cdd06e9 0x19fc35745b18e8a))) (q (q (w 0x145407b8b008b87 0x279c28d45d98a2e 0xe4c168876c8c2b 0xde40ca42d187aa) (w 0xcdc5494195865e 0x18ae3af872087ab 0x2e62317c4cf0dd1 0x199c53346578ebe)) (q (w 0x147628e84548d0b 0x227a34cc7530fe1 0x645f046af87a6 0x1a044f789808e2b) (w 0x10c424a474d970e 0x1d9614a83448863 0x44609480af0221 0xd741ac817b01f5))))) (q (q (q (q (w 0x4a60108c4081f7 0x1104114882b02b1 0xdc234476d8e4e 0x25543db84b90f32) (w 0x40c293477994d6 0x2a2c4d4477b89da 0x163c52547958cf2 0x27ac2ea80308f3f)) (q (w 0xc602d84eb0a42 0xe043a581090e55 0x2872275c0590ab6 0x19ec145472b8c36) (w 0x1b243c447bf80b2 0x2dc55c47cd8b5e 0x1f5639188d48fa3 0x1fc60f483210689))) (q (q (w 0xd7416b80f50ef1 0x1bf430c8617196a 0x14c453f864d0b72 0x1cc411e844b0a6e) (w 0x19f44e045b98cde 0x2fe05f8a2a8ef3 0x9c40ba82d30105 0x2a6a3f9c40904d6)) (q (w 0xe04080833b1a76 0x404511836e8fef 0x1fe61bd832f0016 0x2a7a111c0390445) (w 0x3a450348058196 0x20ae0bf85169013 0x5ec04280131a1d 0x484093840b0822)))) (q (q (q (w 0xd1c190834b0342 0x49e5f481528027 0x22fa0a9c4d71211 0xaca41cc4350ace) (w 0xc7c1cc42b3817a 0x13942ad85068733 0x9e61248278912f 0x2a6a45fc04d18a9)) (q (w 0x1d144fb8d05189e 0xdf418a878d15be 0x1dcc00e834a919b 0x4c44bc47738186) (w 0x14e423b41319a0a 0x235605a891488ef 0x23be3c186db0f11 0x102a47cc03f12f9))) (q (q (w 0x19fc375417382e6 0x1a9c3704909862a 0x19c633888f6921f 0x115a485c90b11ed) (w 0x190c36844578c86 0x116632184588da3 0x23da30dc61b11ed 0x1b1447b46218c42)) (q (w 0x193e32788f68d8b 0x23da32ac65511ed 0x194c47b46518ca2 0x196632c88f68ca7) (w 0x97212fc64304bd 0x190c47f425d8c86 0x19de33b88f691ff 0x23da339c67311ed)))))) (q (q (q (q (q (w 0x19ec47b47498e92 0x19d633a88f68cf7 0x23da33cc67911ed 0x1d0447b47478e8e) (w 0x94612888f68e83 0x23da311c62311ed 0x1b2c47b46bf8d7e 0x1b3e36788f68d97)) (q (w 0x23da363c6c711ed 0x95c47b445388a6 0x92e12588f684af 0x23da127c24f11ed) (w 0x95447b425984b2 0x24464c888f684ab 0x24ea490c93111ed 0x2c8c47b49318c86))) (q (q (w 0x25f659388f69277 0x23da4c0cb8911ed 0x28fc47b4991950e 0x267660888f69327) (w 0x23da4dbcadb11ed 0x276c47b49bd93fa 0x89611288f6937f 0x23da4e0cc4511ed)) (q (w 0xa8c47b49d1975e 0x140e28188f68547 0x23da4e9caad11ed 0x21dc47b49db93f6) (w 0x279e50588f690ef 0x23da4ccc99911ed 0x24ac47b49eb98a2 0x27ee5fe88f69257)))) (q (q (q (w 0x23da028c05111ed 0x2be447b494d929a 0x281e56088f693fb 0x23da505cacb11ed) (w 0x20a447b42e785ce 0x232646488f69053 0x23da507cc8111ed 0x2c6447b49a99352)) (q (w 0x287e58988f6943b 0x23da511ca2d11ed 0x1fec47b4a2598e6 0x175e2eb88f68ff7) (w 0x23da4f6c9ed11ed 0x257447b4a2b9846 0x28b655e88f692bb 0x23da2b7c56f11ed))) (q (q (w 0x1efc47b47958f2a 0x1cae39588f68f7f 0x23da2cec59d11ed 0x190c3fc43d587aa) (w 0x150e2a185b08c87 0x19e43a482510ca9 0x1a0c26781e08b63 0x133e2ac852083c3)) (q (w 0x12d232ac86f1125 0xefc1fe443d887a 0x7b41a38b2f0e2a 0xff6214831f068a) (w 0x2e04084837f0041 0x12d616d825a8853 0x1c5627287470e41 0x1fca0b9c173116d))))) (q (q (q (q (w 0x26a23f9c41103e6 0x4141b547f98702 0xe1c20c897510df 0x224e1f488cc8833) (w 0x2a5245bca950839 0x3192466c79500a6 0x115c61548f78e8a 0x34140a244eb89d6)) (q (w 0x24404b8786946f 0xf9454a89a71a0a 0xe1c1248a1106e6 0xdce2b3874c8123) (w 0x24423a6c3c90815 0x19e432949118ab2 0x1ad41198645147f 0x2e4c58783570892))) (q (q (w 0xd5e07987330792 0x24a520c6c50efd 0xcbc5a44a458ab6 0x1c6c31f4a4b86f6) (w 0x15bc06988c894a7 0x13a424f84fe94bf 0x2ddc27f850a94cb 0x29da27fc723086a)) (q (w 0x187c0064a67870e 0x29de16b86bc94e7 0x18dc274820f12c9 0x1a9c30e88fd1716) (w 0x1e5253cc7230cfe 0xdf418a8a83152a 0xcc41b4479584a2 0xda62ad83689507)))) (q (q (q (w 0x232216dc2db1a15 0x6fc49e48c98ace 0x2a1e3408a04927b 0x1b123dfc24b0f7d) (w 0x2a26290878508ae 0xd32545c67d131d 0x1de2549c32f06f2 0xcec66c4a998c36)) (q (w 0x2a863418c4c953f 0xd6a43ac10110e9 0x16c52e834702e6 0xe0443a4173863a) (w 0x2336466890a954b 0x34141268a1312f1 0x10d42b3896e9217 0x2f44518be09427))) (q (q (w 0x154c20882f90026 0x1da42f448a38342 0x2e8c451865e955b 0x68420889230592) (w 0x228e1e9895c8cbf 0x205a4aec53d1801 0xc5453348178aaa 0x205e337881694cf)) (q (w 0x23b22b1c56311d9 0x1e3c47641bd837a 0x15962b288ec8f1f 0x23b23c8c79111d9) (w 0x6dc47641bb8376 0x16a62d488ec836f 0x23b23c5c78b11d9 0x131447645a78b4e)))))))) (q (q (q (q (q (q (q (w 0x17c62f888ec898b 0x23b22e7c5cf11d9 0x173447645cb8b96 0x174e2e988ec8b9b) (w 0x23b22e8c5d111d9 0x17cc47645ef8bde 0x132e26588ec8be7 0x23b2266c4cd11d9)) (q (w 0x134447645ff8bfe 0x180630088ec89a3 0x23b22fcc5f911d9 0x17ec47645f58bea) (w 0x15a62b488ec8bf7 0x23b22aec55d11d9 0x155c476455f8abe 0x17de2fb88ec8aaf))) (q (q (w 0x23b20e1c1c311d9 0x17f447645a18b42 0x168e2d188ec8bfb 0x23b22e4c5c911d9) (w 0x6bc47641b18362 0x6ae0d588ec835f 0x23b20e2c1c511d9 0x183447641c18382)) (q (w 0x180e30188ec8c1b 0x23b2303c60711d9 0x181447646098c12 0x182e30588ec8c0b) (w 0x134a2edc5df0bb5 0x177c2b844d38bbe 0x15ce2ef85728ae3 0x1e4a2b5c5df0ad5)))) (q (q (q (w 0x19fc29445df8bbe 0x151e03b85468a53 0x14d23c9c5a51441 0x1ce434c44c38986) (w 0x1a661c3893c8a6b 0x3002476c68314cd 0xe1c466493d8e76 0x242e1c3890a919b)) (q (w 0x23e2163c48f058d 0x1cec4ae46678cce 0x5d60ba8b0c91f3 0x1762168c75305a1) (w 0x1cd422345d98e7e 0x28861e98a70888f 0x2f1244fc739113d 0x70c306473d8e7a))) (q (q (w 0x1b1c3744a678ad2 0x714538c07b13b2 0x61e301860d030e 0x120c24084a70929) (w 0x2ac626586ea8903 0x2ace3a185cf168d 0x26e303809b0c05 0x297a55bc453099d)) (q (w 0x169c3014a5f8ac6 0x70c0a04ab9898a 0x26dc218847a957b 0x132c2b185c908a6) (w 0x2b2610f82629583 0x2b2e229855d08f5 0x44609781110699 0x4be26681c50c15))))) (q (q (q (q (w 0x13362c885930e41 0x14c22c5c58b0b19 0x192a2c6c6fd06a6 0x11521a9c6fd06a6) (w 0x164650782511476 0x164e003800b0455 0x97256dc4c50c19 0x139455b4add83aa)) (q (w 0x1d045204ab78e8e 0x243e35f890e9483 0x1c82400c8011045 0x2b0256fc32f0e92) (w 0x1d1c22984cf0cee 0x168441d44cf89ca 0x2e2c478483b89ce 0x6c453848f18e46))) (q (q (w 0x92538c791038a 0x2b2c3068483152e 0x19dc2ae845314e2 0x1b0c3714ac18996) (w 0x75c4b24acb80f6 0x1d7c34d82a30b26 0x1afc5c589e30d4e 0x20cc35d45938c36)) (q (w 0x1d7e4f286e88d77 0x2b8e3a185cf0f05 0x22da558c6831561 0x134a300c4d10c02) (w 0xbdc52d4af380ee 0x1a1457681f505de 0x7d611e803f0cce 0x120a177c4d10c15)))) (q (q (q (w 0x71403d42f78996 0xc0c37341b18362 0x1d1c2298586838b 0x2be62e785208b0f) (w 0x2bee10184270c61 0x2c0629e85b7088d 0x271a586cb9704e1 0xcbc69049c78d06)) (q (w 0x28c651889c0961f 0x1b82589c5cb1481 0x1ea253c637094e 0x198c5da41bb8376) (w 0x21dc0808828962b 0x1bc400c879c9053 0x24943e882c50396 0xe4c204840b122e))) (q (q (w 0xf1420441cb863e 0x2fa43d182f310ef 0xe145644b19974a 0x6c1a54ac98e4a) (w 0x53403d401b803a 0x7608080c91a76 0x292c145830704bd 0xe14004804d117e)) (q (w 0x244a004c21f0e4a 0x536350869f03de 0xcbc1288c6713d5 0x244e127899e8517) (w 0x267e34184cb0909 0x5f416a86870865 0x27d452a8647139a 0x112c30884231436)))))) (q (q (q (q (q (w 0x18063c886008d0f 0x1d2c54a8a9d18f1 0x2a76340898e9437 0x132c0db85690c19) (w 0x2c862ad89de963b 0xd6407582350f31 0x21ca075c3271466 0x13142214873866a)) (q (w 0x257e3c8895e8887 0x5ca591c2fb16e5 0x16dc3444b278792 0x1e440e1841c9653) (w 0x11ac24e848c9663 0x113c3ff86ba891b 0x1dc437b874f0a2a 0x113e2db85391362))) (q (q (w 0x17aa045c08b0bcd 0x123203fc07f0102 0x194c32d844f180e 0x179c11986b50892) (w 0x1bdc28a86450976 0x3dc4e4835905aa 0x1d443b8874f1206 0x16dc39985391362)) (q (w 0x10400182448103 0x1f8c24e846b1176 0x1cc2ec8bc10f52 0x196c2f380810f6a) (w 0x112432286530976 0xd6428a823305aa 0x1bdc3a8874f0d6a 0x1dc44e480f701ea)))) (q (q (q (w 0x14e439989031362 0x51a001c53b0b6e 0x145a040c0590ace 0x17a21a8c6ff06a2) (w 0x2ca469c444f8b3e 0x18e2246c5b70a72 0x22c2f4449d8c36 0x12ee1108a868117)) (q (w 0x179a182c3051a09 0xffc236451588ba 0xeac45843ff8892 0xf4c1e488c108db) (w 0x3d428b40038006 0x132c370453b89be 0x1aee2b48ac48bb3 0x183237bc3d314ad))) (q (q (w 0x22ee2b187ff8996 0x240e27484370019 0x26c617c82f10f45 0x2a341fb82e9019d) (w 0x326a067c77f0f06 0x2940f6879d1362 0x6bc03d49c9922e 0x1a0427f41af8382)) (q (w 0x13943a18af889ff 0x14c45b46818aae 0x2a1e1c082851216 0x2c22466c9fd1199) (w 0x236a4fec33b0672 0xce4555485390a6 0xa144858363027a 0xd8e1c089fd062a))))) (q (q (q (q (w 0x112c29886fb0a31 0x3a43978b25119e 0x341c0801c93fb 0x25e4098813d009a) (w 0xd8c1b7871112fe 0x258a562c4150702 0x10544bf8ac501ba 0x15ac59840dd8702)) (q (w 0x1054513841b01ba 0x27f206ec3630702 0x37409982850466 0x106c466852d022e) (w 0xe0420d8aa10702 0x233c580879081bb 0xdac47d8b250837 0x1640298a9b152a))) (q (q (w 0xe0408b8419050a 0x5021b1c363119a 0x34141c0869913d2 0x1a661248aaa8833) (w 0x3741b1824d0832 0x14c50d88c681bb 0x2d621b1c38100b2 0x112c33189638e5e)) (q (w 0xc14485497f8a7a 0xd944fb807a860b 0x104c437490b820a 0xe0454389fd92ea) (w 0x3744854a1b81ba 0x512485ca1b049a 0x22da513c0590ad2 0x3741c0805304f6)))) (q (q (q (w 0x4f206eca1b060a 0x92448580dd1556 0x3761c083051436 0x9d40298a9506d5) (w 0x1e1a182c0dd0702 0xc1409e860102ce 0xc4c4bc8d050702 0x341409e4313952a)) (q (w 0x28da45bc38112f2 0x2c1c2b2490b92f2 0x40406688b692f3 0x70c2b281469437) (w 0x23341c08b00946f 0x2a1c06c8a36950f 0x30ac46788e50702 0x23ea51bc8cd08ae))) (q (q (w 0x28de46d8a371126 0x28da485c3811215 0x25d44d34a378d06 0x159c4ee8c25001a) (w 0x286c4bb8d050702 0x277646684eb08b2 0x21ba50dca1b0019 0x27f44d3486f87ce)) (q (w 0x75606e838103aa 0x25fc4fec41b11a1 0xd944fb889311ca 0x25d403d828d0466) (w 0xac45b80e9020a 0xe0427589dd1436 0x7544bb80dd119a 0x25fe0f0856a89d7))))))) (q (q (q (q (q (q (w 0x20bc1b289f70bfe 0x25d403d8459051a 0x22dc20c81050212 0xe04017802b004e) (w 0x25dc68280dd119a 0x22da017ca3709d6 0xbc00681010192 0x22da017ca3703aa)) (q (w 0x25fc59841d58d32 0x17fe013882e89d7 0x106434cc02b0019 0x9340ea82490202) (w 0x1ec22c84eb01ba 0x414084836512ca 0x92413981d50202 0x3744668381049a))) (q (q (w 0x13420eac02f09e6 0x9ce2ff84790ad6 0x2a5459886830ad5 0x13cc06e800d04e6) (w 0x21bc4ba828d005e 0x9ce09881d50702 0x1ca4304858b0bb9 0x2a541b3878702da)) (q (w 0x2cc430083130f22 0x76c47688930ad6 0x3740ec820f041a 0x21bc4ba802f09e6) (w 0x4c609881d50702 0x13cc476856b0625 0x4040ea836b005e 0x4c609882730702)))) (q (q (q (w 0x7944798b05119d 0x6d40a3416d841e 0x23340b6802e83b7 0x25d4146868301ba) (w 0xbe0ea838110de 0x1a64098838103b5 0x4c44858101005e 0x262c34c402f81ba)) (q (w 0x4243a58a3b116e 0x3741c081d5005e 0x404011800c805f 0x8e06e802f060a) (w 0x4c6469841b11b9 0x14cc5de844b13f9 0xd8c58288e082db 0xbac35a81e502da))) (q (q (w 0x1c0c1d6813103ae 0xa0c04887110266 0x9d4437807b18be 0x107401181d9041e) (w 0xa040968053152a 0x3a4084812b01ba 0x23340178059060a 0x8c1078b390702)) (q (w 0x233406e802f00b2 0xfc45c582ac8047 0x414633836b0e06 0x9e416c89e5061a) (w 0xce4124820f100e 0x334059402f8702 0x319c0c58711095e 0x1341c089e504f6))))) (q (q (q (q (w 0x2312048c1010676 0x268414340dd8446 0x14c1c080910316 0x1c3c0ad88f08123) (w 0x25840488a6d1a22 0xcec0298381019a 0x8c45a80dd0202 0x3419d8a9b11a2)) (q (w 0x246029804d005e 0x229418f87530729 0x5240c5807b07de 0xeec06e80cd12c2) (w 0x2344048827506d6 0xcec08088851536 0x134029800d1592 0xbc01188b50702))) (q (q (w 0x229455285468123 0x794126891700f6 0x6044f2828f051a 0xe040668961027a) (w 0xcec32d80910e5e 0x232c56488850202 0xa3a095c6630cba 0x265c45289e51432)) (q (w 0x4ac06e88d110ea 0x2b2419d8101110a 0x196c0488023116a 0x198c32e88cb0702) (w 0xc1c082868a8123 0x24400688bf13ca 0x198c32e88cb005e 0x862048c3810cb6)))) (q (q (q (w 0x1c9c2be40dd809a 0x4b61808d3c8257 0x14c452a8619040d 0x13b4126801c8263) (w 0x7619d838112d6 0x5da099c2d51a19 0x1cb44b4876f05a2 0x52618f83c30ea6)) (q (w 0x320adc7271525 0x8c460416d953e 0xec44c588e682ef 0xe041b5824d0e96) (w 0x29a20eac8e50212 0x843f781c106c2 0x7543a581090702 0x5120ebc8e50abe))) (q (q (w 0x2b1a0ecc0530382 0x289c0edc19308ae 0x9440ec8a6900f6 0x75c5c0896b049a) (w 0x1d2c08483810abe 0x1ea0ebc1d511ca 0x25ac126825103b6 0x8402c80531702)) (q (w 0x23940848381028a 0x102c0bb402183aa 0x75401081970776 0x7661978a1e8043) (w 0xa14110806711f5 0x45c12683f905ba 0x156c0ea81770702 0x1a2c472804d0042)))))) (q (q (q (q (q (w 0x3447281090702 0x4243a583811316 0x74472402191ca 0x1be41cb401d8042) (w 0x5de16280218722 0xbda0eac8bf0019 0x18320edc0590ad2 0x14c04f814702d2)) (q (w 0x16744f4409f8382 0x2a6c546871d06d6 0x1d2400e850f0702 0x604596416984a2) (w 0x62c1b5418180ea 0x1e43888c350166 0x88c46d400b8016 0xdbc1dd8065041b))) (q (q (w 0x50402f85670016 0x1c0658181027a 0x2c3c0828075065e 0x37c106400b86f6) (w 0x32e265860480cb 0x2bba0c0c0d70281 0xdec587886b0776 0x1d2456e839e8433)) (q (w 0x8641b5836f0e06 0xdec0828079065e 0xdbc56e87488433 0x11c4033427386d6) (w 0x4f40a0804f0ace 0xcbc08b834d1616 0x864005810506f6 0x2e10c8065030a)))) (q (q (q (w 0x616393872500cd 0x2c13980650699 0xcbc08b8219030a 0x2e082807906f6) (w 0x1962032c17f0815 0xc34550421988aa 0x10dc23e804684eb 0x1a0c0ed427b8ace)) (q (w 0x2a544ba8a8083b7 0x1072140c37d07ce 0x1162141c7910362 0x2af2147c4850ab2) (w 0x188431542c58aca 0x2a7216cc74905a3 0x1bb43b842dd8c3e 0x1ae411d83cb18ae))) (q (q (w 0xbde265860285d7 0x219a180c9030a09 0x24341a680df12a6 0x1c44393832f06f2) (w 0x5da182c4e509d2 0x10240ce8be10f36 0x2f40e587570816 0x2cbc18f8347016e)) (q (w 0x9de13b813082ef 0x4ce52a81331629 0xc84191801b0859 0xc4e1a28c1717be) (w 0x1f44686832117f5 0x2da453c8d2886c3 0xd8e33f871109ce 0x191c32582d50485))))) (q (q (q (q (w 0xb5c165840886cb 0x2bc45f043678d7a 0xe5e36088f68723 0x12221cfc1b10c11) (w 0x1e4455843ad8672 0x94433d82808763 0xf2e0c1807a8503 0x25121f7c66f1681)) (q (w 0x33121f8c7330cca 0x6413643298652 0x173c22a40198022 0x1b1433c8785137e) (w 0x1b143c444198f16 0x10b62d788f88837 0x1c82238c70b1755 0x1e2223cc61f067a))) (q (q (w 0xe4033447d8d96 0x576003815c890b 0x122606f83850101 0xd6a257c40502e5) (w 0x1a345b544eb878e 0x151e2b1883a89db 0x141a2bec78b1565 0x29422cec4e50aae)) (q (w 0x14222ffc72314a6 0x10de393843701ce 0xd465bc835106b9 0x180627484e50229) (w 0x15c2315c65714dd 0x1d4c451464b89ca 0xeb63a583ac8cf7 0x1a2e285864b0a09)))) (q (q (q (w 0xe641c981790f35 0xc7c24582930eaa 0x160c0ff879a82f3 0x1dbc58f83450152) (w 0x16c4e283950522 0xb72054c753063a 0x25f410c4291841e 0xa4e31182570e92)) (q (w 0x50e0a08c8f0285 0x110a04ec09d09a5 0x6ac0dd43958996 0xe662ab86ae8377) (w 0x10cc41885b51029 0x191c16a8afd0d7a 0x1042221c61115fe 0x19a43168631056a))) (q (q (w 0xb5c47145838c22 0x210c072815a85af 0xb5c204468d9092 0x66c39787b70d33) (w 0x7434646af8346 0xebc67388b08d1b 0x21a4346888f1142 0x16662cc84f68d1b)) (q (w 0x1664346844b14fd 0x1abc40a879909c2 0x1a7c35085830342 0x80410181ef056a) (w 0x18c431681e503ee 0x1844334872f0a9e 0x10346378bdc89c3 0x207440586bd0b3e))))))))) (q (q (q (q (q (q (q (q (w 0x20543d0880d1062 0x10440d18bca881b 0x2ac28c4583920a 0x160c68684df09da) (w 0x1a3c4eb82bb03de 0x1084211840d0d3e 0xb5453f84e1084e 0x2954308844b0c8e)) (q (w 0xaee39786690a9e 0x160e28c817d12b9 0x34343f184df00e6 0x112c32382d506ca) (w 0x137c27646af8e5e 0x23643db8799064e 0xb5453f86af120a 0x1cbc2a7844b0c8e))) (q (q (w 0x2074405844e8ddb 0x1a7c3d0880d17c6 0xbe437681c913ae 0x109c21084230576) (w 0x191c16a8a7f09c2 0x153c52a86110896 0x1cda15dc72f0cd2 0x202c35e859f155a)) (q (w 0x1e844068831103a 0x184c15d444f902a 0x13842108423089e 0x112c32382d514fe) (w 0x19a42a78a550c22 0x131c4aa42bb8e5e 0x207417c86bd0b3e 0x20543d0840d1062)))) (q (q (q (w 0x117403285ea881b 0x153c0cd8ba506ca 0x301c047444f8e5e 0x1fc17c81a3097a) (w 0x207c22785c70f6e 0x13b203fc54f0fba 0xd941938a33015a 0x17a42f3840508ba)) (q (w 0x1e8c41387df0b8e 0x31bc3cc86b70f4e 0x66c03285e8811f 0x167c6378017011e) (w 0x7bc03f87b10f86 0x1adc15d842713ae 0x108c210840d0d1e 0x1cbc334861109c2))) (q (q (w 0x108c206869f0a9e 0x1962a784e10842 0x1fe0cd81a30f6d 0xf1c2f5845d06c9) (w 0x15dc2f5408f82fe 0x113e63784bd081b 0x12f64198b110d79 0x117438081cf15fd)) (q (w 0x17a42f5857b0af2 0x153c30885b5011e 0xd92047c72f0cd2 0x11743808aff039e) (w 0xf242f485eb0af2 0x23c21987690ece 0x122c30884bd0fbe 0x153c3978669089e))))) (q (q (q (q (w 0x1452047c4e10816 0x7343808aff0af2 0x184415e82b703a2 0x794100868c839b) (w 0x1dbc20283c3039a 0x2f2c3f385b30ea2 0x68c0d0807f0866 0x194245808f0336)) (q (w 0x108415d84270846 0x196397854f09c2 0x2f2c3f38b430579 0x17ac0cd807f0866) (w 0x8dc01e84630886 0xbd41358aeb0c8a 0x153c03281f70c26 0x109c21086690e5e))) (q (q (w 0x15ec2f3406589c2 0xc9c121408f8b02 0x15e42f341cd839e 0x202c68441d18afe) (w 0x167c2f685e70336 0x1f0c04788150e9e 0x7945a7868c811f 0x1a4412089d70562)) (q (w 0x1c040e888150d3e 0x23ac3248427039a 0x191c22e808f08be 0x108c21082bb00ca) (w 0x1cbc334861109c2 0x219434641cd8a9e 0x8de4eb82b103ca 0x2b434f86911956)))) (q (q (q (w 0x7442718815014e 0x8dc34840a78c22 0x17b2056c6110d3e 0x66c64c41d1881a) (w 0x2ac056880d03a2 0x1c040e787990646 0x1f8c3ef87e5014e 0x1084211808f039a)) (q (w 0x117432482bb084e 0x194323845f11d6 0x19a42a784e10c22 0x2e94660408f8e5e) (w 0x7bc121807f0822 0x20743d0869f13ae 0x1fc2f681d10b3e 0x117c475808f0fba))) (q (q (w 0x194323864908ba 0x1844334872f0a9e 0x19627084210846 0x19417886110d31) (w 0x2182032c72f0cd2 0x2bea047c01d1856 0x1a8440a40a78cd2 0x155c42540ab8d3e)) (q (w 0x30ac42f40ad9092 0x178a0e6c8611082 0xde41978a1110ce 0x2c441008cd0839f) (w 0x173c0e788511086 0x2b43a584e51282 0x7340eb88491096 0x1e2c54441cf8776)))))) (q (q (q (q (q (w 0x139442887430b9e 0x212442580ad0792 0x23ea056c3bb108a 0x8de45081d78792) (w 0x173c2908717048d 0x22a2120c55f0e86 0xe941de88891506 0x904469889b0aca)) (q (w 0x73c05683bb046e 0xf24435423788ae 0x8dc43088570482 0xeec22b81cf015a) (w 0x1c9c18b888e815b 0x16a42828507083e 0x253c0748121016a 0x13942ab88a10e96))) (q (q (w 0x19a422d88db08ae 0x4860eb855500ca 0xf040e7c5571281 0x115c09087430b9e) (w 0x2b4472806508b6 0x29c208840b05f2 0x194308845b149e 0x2b41178410815b)) (q (w 0x13cc1118686815b 0xc8c19081328243 0x223c1008a5d068a 0x184405386110e5e) (w 0x111a053c0ad149e 0x150c47d81338ed2 0x14f439788a1124e 0x8be1dd86b50896)))) (q (q (q (w 0x23ec45089270265 0x191c032822f0f16 0x295411986110896 0x29c0568a4f0a7a) (w 0x29e39786690816 0x16fc3a883cd0edd 0x2edc34f80ab0d7a 0x1cbc334864713ae)) (q (w 0x2044178844b0c22 0x1084260880f0f72 0x137449e40ad80ca 0x1eac3d680ab16fa) (w 0x2552099c69f0842 0x24f428d84dd01e2 0x16fc055422f8896 0x16f41b384331062))) (q (q (w 0x1a7c0998041045e 0x19a432389d708d2 0x112c29e86110e5e 0x109c21082f105ea) (w 0x1462056c989015a 0x1eb43ce804101da 0x1045be88f88083 0x112c29e872f170a)) (q (w 0x3dc3d140418842 0x257428d84df0f3a 0x3b6225853d0e5e 0x1e741ad83c70f45) (w 0x4ce37f84df0a22 0x4cc276858d0a31 0x1cbc323804101da 0x14f452a86af0896))))) (q (q (q (q (w 0x2042020c6690c22 0x13040bf817d1466 0x1042348bb701da 0x112c29e84210d5e) (w 0x1844334872f14aa 0x80c0f782b50c5a 0x19a417a82f1015a 0x2eda020c0650c22)) (q (w 0x3143508b850b06 0x19a4323862d08ca 0x112c29e86110e5e 0x191c16a81ef00ca) (w 0x112c334872f0c22 0x14f433489cd14aa 0x2b62dd89890896 0xe62062c3a91161))) (q (q (w 0xb7c32840ed89ca 0x21ea099c2ab0552 0xc3c43d41ef8752 0x16441288502846f) (w 0xaa655f887a8483 0xaae3ae83f70f11 0xac619283d31395 0x180a15ac1af0c15)) (q (w 0x26a215bc4cb0f16 0x132424a405180a2 0x97e4d3825e8577 0x134c67e8077012e) (w 0x21ea15ec6e9195a 0x12cc24a421b8436 0x14ac67884e705bf 0x84e109887a861f)))) (q (q (q (w 0x1afc3a384550ca5 0x17344ec4327933a 0x1e4453886eb0c12 0xe662658a6686cb) (w 0xea646d82231181 0x22ba1e6c5a30575 0x132c15a43f78cfe 0x10363978640856b)) (q (w 0xf3c4d682cd0041 0xf3e41f87208043 0xbb417a8cf30dd5 0x115461c82dc8843) (w 0xb7627284e919be 0x2812213c80b0821 0x1c52219c2290ce6 0x173c52044438e4e))) (q (q (w 0x1ab4253444f8f16 0x103222fc67108bb 0x804189448b8896 0x142253c65d00ca) (w 0xcec39040518502 0xca45d0428199be 0x6419487c0897b 0x2cf41648a5a8983)) (q (w 0x131e08d81190032 0x134e3428b45173d 0x67a270c66111e5 0x200c3cc87a70032) (w 0x169c24a419f8ffa 0x10d42a38cf913c6 0x1c8c46788e50cfa 0x10741d9838a89c7))))))) (q (q (q (q (q (q (w 0xeec26982ed037a 0x186465c89070c9a 0xe446083f10f22 0x984399834f11b6) (w 0x13b6332823d109e 0x2304062c0c510f5 0x241c49c83c903ea 0x213c11e8665198e)) (q (w 0x116c22b868111f6 0x138427684e311ca 0xbfe03982fe89c7 0x8f433280f31271) (w 0x131c2a882fe89db 0x239217fc2c901de 0x18fc2b987090a4e 0x31b420f8ad302b2))) (q (q (w 0x7d40f28cf305fe 0x113422d803f0cce 0x112426982c9033e 0x3a4077860f0c32) (w 0x24e41f8864d120e 0x8f433287331972 0x13b4271855309c2 0x2c0c53a40ef909e)) (q (w 0x1de433e88db0c76 0x3ec2dc8cf3119e 0x7943cc87a50f8a 0x24d41a283290032) (w 0x3bc08b83d7122a 0x183c11e86650e66 0x185c30c86fb0dfa 0x17aa00cc4e107e2)))) (q (q (q (w 0x1a8c00b41599a0e 0x179c250849a802f 0x118400b84870b8e 0x1ea43d782990086) (w 0x1ed441187e9105a 0x113200bc7bb00e6 0x21c01e81591002 0x9bc00b81a3007b)) (q (w 0x2c8a00bc2f5168a 0x11845b1403d807a 0x56407d844d0002 0x208c3e487db1006) (w 0xf43dd80730f4e 0x1f641044001847a 0x101403f826b168a 0xf141e4823d0002))) (q (q (w 0xd1c194879c8003 0x1ccc2578b451632 0x3ec051891480e7 0x1cc01e87bb0f92) (w 0x5ec11e86650e66 0x201ec3c50792 0x3bc08b803d002e 0x5ec399864d0cc2)) (q (w 0x186437e823d1272 0xef41e483f10c2e 0x19944838019078a 0x1e7460387a28003) (w 0x2f0a00bcb4504de 0x5c17d84050f6a 0x42dc80f50a26 0x5ec30c8019078a))))) (q (q (q (q (w 0x24e41f8864d120e 0x611e86650e66 0xf143d382fb084d 0x14e42268803078e) (w 0x1ccc32680010a9e 0x1994483823d0cca 0x663328906802f 0x14ac45a83830285)) (q (w 0xf627289df01be 0xe0c06f849f14c5 0x26140f28a8a80e7 0x231c21a80731112) (w 0x14b447088b911a6 0x183c33080170a8a 0x1f2c07d80a30142 0x153c326844d1006))) (q (q (w 0x1bf439980ef022e 0x24e4000853907e2 0x2242039c23d0cca 0x21e4a78743068e) (w 0x15140438347110d 0x3ec05180e90892 0x193422688030f96 0x1bf407781170a9e)) (q (w 0x8f433289390a72 0x1cc43c85af0ed6 0x1bd439980010a5a 0xf446d408787e2) (w 0x153c0778261010e 0x8f449c80e900e6 0x14b42a280170cca 0x266c47a40178002)))) (q (q (q (w 0x16bc3b5801711ae 0x1124074807310f2 0x198432689390dea 0x8f4332873307e2) (w 0x600085450a5a 0x6200bc44b0c99 0xf6000878b03ae 0xe6433e859711d1)) (q (w 0x5c46785690996 0x1ce3c8853309ae 0x2304137803d0841 0x236c24180730066) (w 0x198447982c10cfa 0x5c46785690996 0x8f4332873311ca 0x5e22c800101de))) (q (q (w 0x1c8c38d8ad11425 0x132c33e86ea807b 0x24540fc84bc80e7 0xfc430c831d068a) (w 0x293c041826e810f 0x51a07ac66505ea 0x21a057c145015e 0x143c08b823d0e66)) (q (w 0x91a043c0ef002e 0xf2444088910eba 0x5c00c8a3d0776 0x1e4207dc0870002) (w 0x1bd44a541458002 0x157c39983f110f2 0x67e0778001002e 0x1d643ad84a90929)))))) (q (q (q (q (q (w 0x173c57186070c16 0x641dd819f1122 0x70c04380170abe 0x220c0a280ef0002) (w 0x26d2043c08701f6 0x157c43c40fb877a 0x157c2e78878828b 0x67e0778001002e)) (q (w 0x3bc0008145002d 0xf1407a887c828b 0x640778117047a 0x1bd43b58001033e) (w 0x3d639985af07e2 0x22cc07a83a71185 0x5ec1f886f50ed6 0x21c11e873306ba))) (q (q (w 0x5142d7819f0032 0x51637e83f081eb 0x3ec0e183830301 0x5141ae80f501d2) (w 0x157c0438019033e 0x1ccc0778001002e 0xed443d4001847a 0x20842e3808a802f)) (q (w 0x22343e487c70f76 0x15145218b1709f2 0x21e51e88c08033 0x223c045ca03002d) (w 0x15b2043c0870766 0xb400640ef82fe 0x3d62ad84e5127e 0xe1c03c81ad19f5)))) (q (q (q (w 0x2a61e980a881f7 0x181a0a2c71d1445 0x11242eb41818abe 0x261c23f419f84fe) (w 0x75e15783b8835b 0x21ea0fac21710f5 0xafc43d4209861a 0x89e113887a842f)) (q (w 0x21ea123c6b110f5 0xb0c43d427f8d52 0xab615782ac8533 0x8aa036c2af00d9) (w 0x1aac43d422b855e 0xa86150887a857f 0x21ea14dc29b10f5 0xc0c43d429d853a))) (q (q (w 0xa7e14f887a8583 0x21ea161cbb110f5 0x2b6443d42fb9966 0xc0e495887a85ff) (w 0x21ea105c20b10f5 0x14a443d430d86e2 0xdc62e1887a86bb 0x21ea1c1c9fb10f5)) (q (w 0x89443d439993a6 0xa8e151887a844b 0x21ea1d3cd1710f5 0x9d443d41c5838a) (w 0x4b6096887a84eb 0x21ea099c2af0265 0xfdc43d40dd81ba 0xbee17d8638855f))))) (q (q (q (q (w 0x2fa180c3010a0d 0x19fc5c540bf8856 0x1894150869a876b 0x30740448c128543) (w 0x197430884090816 0x97c14643b980b6 0x174c067860a84bf 0xf0442740cf80f6)) (q (w 0x1c02f80ae851b 0x3de07b84ea8783 0x18dc634802b12dd 0xa0a154ccf30552) (w 0xc5433f837d00ba 0xede26283b687af 0xfc6363824f1299 0x335a1fbcaf30dc9))) (q (q (w 0x5fc25f442185e6 0x108403f87b70816 0x1e6440987a90086 0x2fa43f8879d14fa) (w 0x109e2a280390cca 0x2092215c37b1009 0x1d5c1c9444d8eaa 0x1c401082cd0296)) (q (w 0x16c1de8359048a 0x13140e24021863e 0x36c026814680e3 0x944494816881b7) (w 0x1394488414b8cf2 0x1d4c1e181ca82d3 0x264a0a4c1490397 0x47c3e0424599e6)))) (q (q (q (w 0x293c13880110646 0x1fc40f98ccb126a 0x8f4260411f85ea 0x2cbc1c842cd922a) (w 0x245c0fc81e91656 0x37c0fa815a83d3 0xe4e2b3815e8723 0x118642784f111c9)) (q (w 0x17e02f80750c01 0xa6e129829b100d 0x51c0a0805313d1 0x6dc35d4487835e) (w 0x12862d485068937 0x186c4f389ef05b9 0x5a16eca0f0cea 0x13a45d444a9874a))) (q (q (w 0x1c8c21a8373019a 0x12be11f8be086e7 0x120225eccdf171d 0x26dc3a384530062) (w 0x114e2b080590d06 0xd32240cb1311f5 0x2cc224fc725093e 0x11d409e44bf93b2)) (q (w 0x4040a144758282 0x14ac67088388983 0x112c5ac44c781be 0x13863618c8889a7) (w 0x328c4798cbf111d 0xcc434e849304fe 0x138438c871d0d36 0x1942152cc89054a)))))))) (q (q (q (q (q (q (q (w 0x1c4c38e824f0cf2 0x104417a88688927 0x13ae02d8b4c89c7 0x124c46084e30545) (w 0x6d40cb84e1054a 0x138c69a42a39912 0x254442f42a5832e 0xa9446044939132)) (q (w 0x1ac4d942a5836a 0x2394225806089c3 0x55c2d788db119e 0x4ec01881650a5e) (w 0x19fc22b88bf17e6 0x1c7c38983f113ca 0x138424a84bb1912 0x223c06a804d0442))) (q (q (w 0x6d415182a50662 0x69c0db871d0e16 0x18652e88a08063 0xcc409dc88f0402) (w 0x34d401888f3066e 0x69e1d1816e8063 0x2f92151c31b1269 0xa960a3813d0a3e)) (q (w 0x12ee2d48565171d 0x2282270c3ab1181 0x138444788fb164e 0xe22276c3370662) (w 0xa4152863d0cfe 0x18fa00fc01f004e 0xa96385871d154e 0xa9421f806f0929)))) (q (q (q (w 0xe840b785851946 0x7c38c871d0746 0x35419f870b0e3a 0x223c27688a10062) (w 0xcdc19884e10806 0x7c1d288f2803f 0xcc469a888f1142 0x1a9c31f401f866e)) (q (w 0x1254035843c80df 0x1e2436986db0d82 0x1c64389839d0f06 0x156c43142a58f26) (w 0x228400183c911ca 0x16c00f82a511f6 0xa9619b8331111e 0xd140f2863911e5))) (q (q (w 0x1c2c18d871d1266 0x1e0c3c486d70da6 0xa9410688fb073a 0xcc438c8713111e) (w 0xaaa152c01f1a6a 0x1c4c03388fb0d82 0x69c035849500c6 0x1254037871f02ae)) (q (w 0x69c03580270052 0x35438e811702ae 0xa9425d801f0062 0x9e385871f067a) (w 0x88c24982210769 0xe743c587828063 0x1c4c018806b91f6 0xcf425d801f0e32))))) (q (q (q (q (w 0xcdc69a870b0e3e 0x9c2d184c9092a 0x19c0354027854a 0x45c15284bb004e) (w 0x1c7c38c87130e16 0x34270801f067a 0x228200fc33f067a 0x2c741e68473072e)) (q (w 0x88c47d878b14ba 0x23dc458402789e6 0x29741a288a1063e 0x1e2c58e83cd0d82) (w 0x88c47d886903e6 0x7dc582403189e6 0x6bc2af8cfa80cf 0x1be101814c80d7))) (q (q (w 0xdb41b782590795 0x55e2e68946829b 0x1a6a0c0c5c90301 0xa3446041a7853a) (w 0x2d42d4859c8407 0x227a152c347053b 0x96432842ab87a6 0x1c8c2d389f2867b)) (q (w 0xe5e1248a34867f 0x233a076c73301d9 0xcdc5cd439d8cde 0xe8e2c4850a8743) (w 0xf2e47280031141 0x342a0eec1dd0d35 0xa0a16dc2db07ee 0xb9c1c5870d02ae)))) (q (q (q (w 0x42c26680b282af 0x55c3a48b810ff6 0x15942ab850108aa 0x1b7c03d85cd0c0e) (w 0x139c2d0836509a2 0x1b1c35f81b11a52 0x2664220849d0c36 0x24020abc7910e46)) (q (w 0x13342c580b30a02 0xe9a0d8c10d09ca 0x8544c742bf857e 0xa3c23f43658c3e) (w 0x104c26886ea851f 0x1e44560438b952a 0x1b1c172865287ef 0x15942d0850685cb))) (q (q (w 0x274370443d89ce 0xc7449a8016813b 0x11fe38c8a60887f 0xcfa249c5cf11f5) (w 0x278c24a82c70e36 0x151c2b184350cfa 0x198c235433f8e46 0x82433c80dc88d7)) (q (w 0xd2c1718344893b 0x12ee337826a85c7 0x1152270c6c511f5 0x1fca227c991089e) (w 0x6244d844ed85ea 0x13e647f829889e3 0x1462280c72d1635 0x52c13a84d7155e)))))) (q (q (q (q (q (w 0xd3c1c0801d13aa 0x820a5c84f00b6 0x52c45083bd0772 0x143e787ed0fc6) (w 0x79401c81f102c6 0xe040ea402190d2 0x72452388a10fee 0x23cc103867f038e)) (q (w 0x21a4010c2090042 0xe442781271392 0x2ec0528917063e 0x249405a85450ee6) (w 0x236c11188fb00b6 0x107c22481ac8297 0x19418b840d119e 0x2a9400641ad8cba))) (q (q (w 0x20f44348063005e 0xe442788cf084e 0xbc55281d480c7 0xb4c25d41c98702) (w 0xbd40f9817f0fea 0x18c0e4886915ea 0x1ec03e81ad11e6 0x1b5c36e8c89029e)) (q (w 0x23bc20d86b50d92 0x1d141f989f10f06 0xe442785af069e 0x260c47d80bb0622) (w 0x13c443b40639162 0x3bc0a7ca5d115a 0x88c05d80631142 0x34d40a588db0622)))) (q (q (q (w 0x18e447814b1162 0x245c05280bb024d 0x8447d40ef9162 0x2ec3b98869016a) (w 0x245c4928501014a 0x34d445880ef063e 0x18c447805b0a8a 0x8646d8039109e)) (q (w 0xfcc1c080b90039 0x2e940a740b98e8a 0xb3c2528cba81df 0x20d40cd87b30f46) (w 0x293c17a81f317d2 0x2e4434893515ea 0x22c400f80ef1142 0x88c05d88fb1392))) (q (q (w 0xe442780210622 0x7e03188db111e 0x68c03f82cf0a95 0x1ecc4d884110812) (w 0xd1419088350f32 0x2ec0c483448043 0x1afc32840638622 0xb1a05cc6710c3a)) (q (w 0x1252093c7230922 0xadc55c814b8b42 0x23942e7857d0f16 0x14b42aa8541119e) (w 0x23ec0e58918829f 0x233c09884188313 0x2b944e380ce8263 0x3f409885630996))))) (q (q (q (q (w 0x1f404281250f16 0x259c5f087450822 0xef41df82431142 0x5dc3e287dd0776) (w 0x245c23981f10f32 0x2f405b8b2f03d2 0x16a42018347016a 0xe446d8189029e)) (q (w 0x2de48c831f071e 0x1254206875908f9 0x167c226849706ce 0x4942d785130a22) (w 0x214344815903a2 0x20cc60f8745011a 0x22845f0881b1042 0x245c1de81f102c6))) (q (q (w 0xe448c80a5063e 0xb241dd87d10ec6 0x2f40d084110816 0x33e2a9805b0026) (w 0x1f434487cd00f5 0x7c44508be10e8a 0xeec0528917077a 0x684208840b0592)) (q (w 0x24642a98013017a 0x139c2d2875b02a2 0xe446d80b7019e 0x149205bc8f30312) (w 0x33e3a5810f0ba2 0x17ac3348463062d 0x128c0bf87a9008a 0xbe4100802114fa)))) (q (q (q (w 0x1f44205841105ea 0xc8465580bd0342 0x2dc47985531266 0x26c45bd882a8043) (w 0x7aa022c2f905e2 0x23ec4c185af0f16 0x67408c8b110a2e 0x16c1dd80450822)) (q (w 0x293445883a51142 0x24cc41a83210dfe 0x23cc65580bd0042 0x6644d84045816e) (w 0x20d402284090816 0x23cc65580bd1266 0x133c4674045816e 0x107c31889890cd2))) (q (q (w 0x11447285570a0a 0xe446d85a90402 0x1bf465580b50042 0x11605b88f31266) (w 0x133c6558b711311 0x15542a088cf11ca 0x842d480450a5a 0x236c05b88f30402)) (q (w 0xcfc46740218072 0xe446d85550aa6 0x172c47d40458042 0x245c0f285fe816f) (w 0x119c458841f063e 0x1a04472844b1a6a 0xe742d4804519e6 0xcfc22b88cf007e))))))) (q (q (q (q (w 0x3f601c88db0042 0x91407e80bd04ed 0xa940f288fb11ca 0xc7c48b89250396) (w 0xcfc4678d351162 0xe446d87230c4e 0x11aa05ec0210fa2 0x23404288cf083e)) (q (w 0x1fac122830d06ba 0x2940f481e510d2 0xe446d8723122e 0x1044010840b0592) (w 0x246402280bd0342 0x1414147864a810b 0x33d42b8408d8a16 0x23421a8d2912e6))) (q (q (w 0xcc2f58cef096e 0xcdc251817f14f2 0x22843fa82dd0e8a 0x4c33f80ef016a) (w 0x21a420587d10566 0xbe417888b1114e 0x10441fe88fb05ea 0x1c8c08b81a10cbe)) (q (w 0x11401c88db0042 0xf1c2574013810a 0xb5437f836114ae 0x1142698bbd0a32) (w 0x233c02d82b30cc6 0x236c0108013067e 0x2f82019c0850072 0x7b437e840705ae)))) (q (q (w 0x3c41a5834709e2 0x198c019811d0236 0x21402d82b30fa2 0x4c19f88cf0076) (w 0xce01c88db0042 0x2e3c48a83ad1141 0x1c8c2728557053a 0xfc019405b8b52)) (w 0x16c472844b08ce 0xcfc46780450cc6 0xe446d80210026 0x67))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,60480052191273),(1,69825498636343),(2,222653386473476),(4,70126146961678702662951015),(5,6752323574879898247233),(9,53330676457497),(11,1581100),(12,2555823798236161842001762878414868),(13,4630945797),(14,100616656592982),(15,116560312934465),(16,125348688076825),(17,106115154387097),(18,1026937276964839561),(19,4624887092308903139423761035862052),(22,9003002018649834406021),(23,8560320675132556468377),(24,497702676322282763787742650413),(25,9223835945004152823833),(26,3837138964855463813125),(28,5704785945),(30,1031449123533430937),(32,255046176679795873351557554192),(34,48932629946393),(35,65289853400915678338359429),(36,3837377657285250457638),(40,69218419633351046926245990),(42,7084306410959777734676),(45,9224403479381238612021),(46,70125077104573321095487640),(47,527426234952074045781106040964),(48,12214247460),(49,1787975784867446829),(50,3800484196077745479725),(51,3800484189480675549225),(53,64986551989824697419333728),(54,918813498284212269),(55,4021845121112090124306),(56,77380034168477575533035564),(57,9445795941158921568352),(63,1765464384605634593),(64,64382716314351885700243604),(65,3541982045879048273929),(66,35737685032985),(67,56628808704041),(69,106106831937577),(71,7859204788742070648872),(72,7379521881134630510695),(73,65289927187904619238072468),(76,12819243169),(77,9445732885817342435424),(78,77380034168492422027870305),(79,5192831711502730727315548369199200),(83,31133566426178101128306720),(84,4685909876325365489709),(85,1769974583719051309),(86,31133566489232894897692717),(87,7969822190145161552008),(88,117658147291287),(91,122610244370528),(92,1108014716318695526),(93,5704687635),(95,31435797948646746740695045),(98,12952485932),(99,14499519157499955658756),(101,8191345279405808418912),(103,7969961829223414095968),(109,65288783476253552574406789),(110,70124486732194070666453036),(112,1482810),(117,118781315487992128087465988),(118,64987622018051469314842679),(122,9003002018100078198937),(123,4353823450300854714399),(124,16321753078515690612342788),(125,65289927228429318027944084),(127,64382199801014222205427859),(136,604169751974581125365510643863),(143,3837301105437970898985),(144,2393581855892634962867146916962369),(147,1044961022799683789),(148,534850550051423522048869318800),(149,7859137233649222713477),(150,55617339998826774261727276),(151,77379443782593027605930080),(153,609136625364710828609026965549),(154,70124191552762045392953493),(156,257520848090868979302872154129),(157,100067638550573),(159,454910296507981865),(161,534850550051423518200377278596),(162,8375637053915691892838),(164,69823350923317),(165,1053963823135424608),(166,609123930094064865860432035942),(169,3726656682439398301769),(171,325349159708378895057096490936897555447904),(173,7859137233649222844564),(174,981886983952621701),(175,7969952807180618244249),(176,31435797930614756380803096),(180,968391031363125350),(182,74355727132368821506220164),(184,12550840364),(185,35738289102901),(186,572022027553349663),(188,32340942629207549694590980),(192,77379370009135226016702560),(194,1103481423031443480),(195,633895425929192633554361434208),(202,9003042532902391062676),(207,574442565386721367666364702745),(210,3800484182881995169835),(211,75566645439072129009442860),(213,10805829728),(215,95668317397088),(216,40878710337944548478050622164568522899),(219,10805780576),(221,11678261344),(222,12953329760),(224,88520954880096),(225,106113677860960),(226,9445804952206936621100),(230,59848580335907143879557144),(231,9076798001594171441248),(233,12913288357932669026327),(235,105565599989805),(236,824258248953741414),(237,905332388095271008),(238,619041959436878880845826687143),(239,75566940623001156505100451),(240,905332389907341457),(243,99510164906039),(247,12953542700),(250,99517145063468),(257,14228652184),(260,11879653420),(261,55616823449457014810411052),(262,14228119617),(264,99516876472364),(265,125905155678252),(267,11879620652),(268,74357719574409956944035942),(269,125905424130092),(274,125906228920364),(275,125905155432492),(277,6641584561993418833965),(278,12482682900),(279,160630891546948053393114602613965475487760),(280,100061262815257),(283,12953460780),(288,604183957553964904102937952358),(290,1099004214166470700),(291,15906480172),(293,92919941062758),(295,96218610196582),(296,100616656707686),(298,96218475946086),(299,100616522457190),(300,100617059360870),(302,783718705347706983),(303,574459795531526292528778248295),(305,9002839869818506780819),(308,7416415375880193605790),(313,470472832268456844783858786454),(314,7416419872882415575084),(316,70126146975197199670255779),(317,527423212563747031865845940357),(318,4381418948600595886251992049705010),(319,15906725932),(320,5071211541165059897263096381726852),(321,7121298997547969658976),(325,74355727132377068313051238),(326,14228324417),(328,1031441426146468003),(329,1071974371340607590),(330,102266795630643),(332,8707655929794820931628),(333,69217755483005449894387756),(335,6899906535218853650476),(336,9224444023324233981996),(337,98409847824425),(339,7969817698090406273160),(340,604184865318384903032535195692),(341,65289927305007551975219255),(342,1053944579064422445),(343,1112518865701904428),(344,69822948237354),(346,77379443782593026330927200),(348,100059920719931),(349,128657693294688),(350,42540123653067608339101475412367958113),(351,8671001163217266319404),(352,11879563308),(353,125905155538988),(354,64382421166437909583265888),(358,2393581855892007624931158438199320),(360,74357940975869038209417318),(364,73753145912065761513717862),(365,39549320097733549837842482221934747745),(366,9224403478279714316390),(367,130307833176282),(368,8560118005450527875111),(369,378331508173373444),(370,1044943978020331622),(371,609136625364764877852272533606),(373,4685941425712683933737),(375,9445732883614561083488),(379,9445732885817342894176),(381,73753035317191155001884716),(382,9445804936813304217769),(383,15906586668),(384,73752592536779442850381972),(385,1099004214502015020),(386,959382731389051049),(389,7416419872882348507272),(391,71637488919836350890975380),(393,3837377677078271795236),(403,1058473469204021350),(404,531454995149791251),(405,8227927965295285297222),(406,292172589650920822259486687236),(414,74357719601438150637248614),(415,125908377215072),(424,292182262275129489041381335062),(425,35667149065308140458106903),(427,51081801748077405184385049),(430,125907236102188),(431,74355837817346209709605008),(433,71335072925431611939766441),(434,8560320691627378516131),(436,64987622018081161632620697),(437,855785096552431766),(440,9445764404414980104236),(441,8449626716386238996633),(449,9445804952204318916652),(453,77379960363480287330885728),(454,102260286070809),(456,7859137233649222754348),(457,7859218299542832488601),(458,954878033189175392),(459,4706014259680241662268149599502485),(460,1031441426145919020),(461,9003074083389556687011),(462,13422633001),(463,77379443800611274406346848),(464,74357940935341590908985527),(465,75869098178331381450965140),(466,55529028624429),(467,8707894651364685422636),(468,14228652159),(470,75566866768464819942514851),(472,8707768532430694457440),(474,1099007517063979172),(475,9445777926760680521824),(480,534850550051423522048869294224),(485,117659959025761),(486,15705284704),(487,75566940623001156505264260),(488,1783460091014864912),(490,7010605022307299934310),(491,567036991404983894360278106208),(493,17282053248809157928040318413396049924),(495,106115691405456),(503,328785315336847385),(504,1108011414159958118),(507,68916704772859192939429984),(510,292766414929240089),(511,40545916528975950091537754915636707415),(518,60480052568134),(523,77682560577619534917451926),(528,3837386673830488252424),(532,65289927228437015951573145),(533,6752323570481449033864),(534,1004359347591594057),(535,815204863230533657),(536,1053962173867958469),(537,73752924623202167483834470),(539,7969952822025367494789),(542,9002997513396912554080),(543,106106563502121),(545,75566202622626670157643878),(547,455617247499204227614418591817),(551,9408965503406217936992),(553,64987179260187996836380725),(555,13423403111),(556,14362927207),(558,77380255538428507475165389),(559,77380255538426858006224998),(560,963872585039724599),(566,1581114),(567,8707894644217054699668),(568,990910679572963476),(570,64684873982274299883602068),(571,4686004472810408919062),(572,75566940623002805772705955),(575,1130507972424163494),(576,9445858986051112845408),(578,1026937271796539457),(579,534845714311278601930317922400),(580,7859218298442515480729),(581,495452590638293065),(582,38387232132428803246161937),(585,122609975935072),(588,3726679202636424093732),(589,7416419872881677336672),(590,6789163011583706447916),(591,8449437547608159715474),(592,9002984002601855647840),(595,31133566534274938283925549),(596,106109650526261),(597,31435797948646747076108293),(598,604183655912936430039030988932),(600,125357748953229),(602,819752450236145826),(606,9003002018649834012804),(607,7121298997546761527392),(608,4381495706021814930975345630929028),(609,1153052361860161737),(610,14027432032),(611,70126147119328882098348185),(612,14832738400),(613,14027399264),(614,9076897086833690034331),(615,968391031362732128),(616,14026940512),(617,292185285143085369019766980630),(624,16040050790),(625,92363339178016),(629,12215287927),(630,31435613377605626633723928),(631,75566940623001157109194899),(634,3837377677628765667349),(636,584362711161498060632718368812),(637,16442490932),(639,69219120699707185345888404),(640,69825297129531),(642,990910679573102740),(646,9076667383459068944550),(654,122610110759111),(657,8191327264457341788313),(664,463924643527991334),(666,69826370822199),(667,31133418946813199529615398),(669,4353854988144777551891),(683,119311441764448),(686,119311441666144),(687,119311441272928),(689,119311307448416),(690,119311307055200),(692,119310501748832),(693,977398781112287329),(695,8449568162992671047782),(696,977398780306587745),(707,8154447287659701805158),(709,9076897086833958805682),(713,604185772123488610947104571494),(714,292766415063457833),(716,3579078226249960276036),(718,9003002018100078084192),(720,121510733455456),(721,14832853088),(723,121510330736736),(724,14832803936),(725,534854781291855219797137703048),(728,1017922379719188582),(740,122610245099616),(742,122610244640864),(744,122609976205408),(745,140202699120736),(748,9445804952208547586144),(749,1144036915529629793),(751,141304291393633),(759,122610379268192),(760,141302211256416),(761,122610378874976),(762,122610110832736),(763,122610110439520),(764,121510599204960),(765,141302076940384),(766,141302076547168),(768,959382731321753751),(769,9445732885817342951520),(770,8191345279406278180960),(771,9445732885817342558304),(772,9445732885816805687392),(773,9445732883617782431840),(774,9445723876418527690848),(777,481942341511651369),(778,2576158204948905229210320479182870),(781,15369789542),(784,15772442726),(785,15235047526),(788,468400752277348360),(789,609135718375319831090558361778),(791,9445804950007443751057),(797,1062977070777794724),(801,74355690229874573739974759),(807,9076870068534930620518),(808,9076870068534930358374),(809,1071984267951915110),(810,100059450884140),(811,1130529414847176891),(812,9076870065234516426854),(819,3800358072196287201305),(822,5354813653491273922465216791248900),(824,15638241382),(825,128108474212454),(826,128108473950310),(827,15638012006),(828,15637749862),(829,74357498213433237096063031),(834,3800358068347996520473),(835,2555875795345253617333719280558153),(837,604181237950558181843465830497),(850,102258138521641),(857,102265856106541),(863,16040943718),(867,16040452198),(869,140203773485158),(871,140203772993638),(872,1144045712696524903),(887,4949363559935925648426429181608004),(888,1783461189653897241),(891,4685864840329091760153),(906,75566866754954021261688934),(917,9003074083387744747622),(926,31132127499067310207008772),(928,17114783846),(931,16577650790),(932,16577388646),(934,69823350890528),(943,9445804950007913455774),(946,102266795630628),(950,71335072925416768129892485),(954,105557411708972),(956,1062975421309165769),(957,9076770979995400216723),(962,1153061708313116862),(967,141304358510688),(968,17248559200),(970,905329640255856742),(971,70124486732194070196715652),(972,216056316706820),(974,218255339962372),(975,122608030015634),(977,217706389553168),(979,224853215133712),(986,213858098855952),(987,215507366297616),(989,220455168622608),(990,7859128224800700571794),(991,60755311598652749063069798),(992,3099206139966084235268),(1000,3556974611),(1001,74356059205296692592320662),(1002,9261296970277437530260),(1003,486445941139071012),(1007,3252519),(1008,100067705364543),(1011,3219755),(1013,1807988108998335512592),(1016,3557105699),(1020,7010587004609315938406),(1021,73753182891128349166551142),(1023,9445723876418057928800),(1028,680083678659026964),(1029,1842025578270933025),(1035,360328107062009881),(1036,990909029164671124),(1044,8449433037409784758374),(1062,604179726793211598816805068946),(1065,729667262273962068),(1075,117110136389781),(1078,436884902143959057),(1079,7121271975399778410649),(1080,4686004453566807679023),(1081,75566940623001156840759443),(1093,75566940623001157109244051),(1099,9003002018100078125204),(1102,7859263336088862007444),(1109,215511124738119),(1110,240180014621494573192085487634),(1117,9445723874768790487136),(1119,70126146975193350909665413),(1124,69218862391235961693569126),(1130,9999671349),(1132,32040113293503725050454061),(1135,1062977069368344687),(1142,905329639316308121),(1144,8560320698775345209508),(1148,463922444504809545),(1150,74357608907455764484284594),(1151,100067035111527),(1156,9445795941159391469737),(1158,99517145063570),(1159,9445791439210440949862),(1161,8560118008751278063718),(1162,3691421716),(1163,3959857188),(1165,3984965149814423920681),(1166,486445391383207977),(1167,99514325671999),(1168,1031441426146426982),(1169,53330676531225),(1170,3959857172),(1171,101716972716072),(1174,4705974643180616152296367273189426),(1175,38387195193896963911598121),(1176,109962437927015),(1178,29140413947945),(1179,1049448671051579432),(1181,1071984266945257574),(1182,3800452665933491224649),(1183,9003002018649833939091),(1185,117661167190105),(1188,9076798002144061595798),(1195,9445804950007913652393),(1196,16443154516),(1197,64382716314358482300223624),(1199,8781713156154108223584),(1200,7859114700806403817619),(1201,31435871735624143372337174),(1202,108312969625746),(1206,47834460618772),(1208,574473094970082794893887996036),(1209,9003002020299303198868),(1210,106114751733918),(1212,65592084716189600811827259),(1213,105015038714000),(1216,7121267469050499432550),(1217,16845856894),(1219,905319193217540233),(1220,56631627382820),(1222,8449626716386239094953),(1225,1099008066819752038),(1226,12147179564),(1231,7969898771131109802080),(1233,74356944621990632886640793),(1234,9076667381809868628118),(1237,1022438076189417620),(1239,1022374296796299300),(1244,29139474128901),(1245,8191327264458147430550),(1246,69218936178212807294337126),(1248,1108014714238320742),(1249,70124745022643749386526856),(1250,69822948237334),(1252,29318849468125857821376516),(1255,4353854988144777797654),(1256,9076829517442761146470),(1259,59380540940324),(1260,12953460894),(1261,69217792367483099657945190),(1263,8449581680390569140357),(1264,8707921674611717644457),(1265,1099007517265797316),(1266,11879653534),(1269,6789226070776260657254),(1270,1108014716520284262),(1271,8560320698775009304709),(1274,4353827965997123420182),(1276,3800484178484351311913),(1279,4989943235028163053393220659781640),(1280,69218973125745250625945748),(1281,32439150157865),(1283,828762947690086502),(1284,119859250946199),(1285,7933059328928937877606),(1286,531457195314110505),(1287,1031433178601300070),(1288,9076653869361651851427),(1290,116561655046169),(1291,382835108740366361),(1294,7010587006259187490918),(1296,88860733674069567843188776),(1298,9076870068531105128550),(1300,4989928379747691700900711121625124),(1301,6752301057431114416230),(1302,8781681621609257156710),(1303,4381456084685895986375413943574564),(1304,609137531025688538342926655524),(1305,14499672300780288917508),(1308,414379550068875332),(1310,463906499706937385),(1311,1071965574308085862),(1313,50583374045204),(1314,64987621946024667106189460),(1316,531460494117494822),(1317,9003042532902390931589),(1318,55529297059885),(1319,35737148137504),(1320,73752592523266994364391474),(1322,463926292795432998),(1323,391847256133091353),(1324,9445602264933326987424),(1325,16624427273292065200537604),(1326,3691421732),(1327,8449568162992670687328),(1330,8560320693827207323829),(1333,31435650374687562276347921),(1337,125909316288644),(1339,1648386740300103743),(1341,860279345967980594),(1342,213857293451268),(1343,4353868500592994476102),(1346,9445602264933259878560),(1349,1031448573777617060),(1351,30240126902313),(1352,106115086327859),(1354,106115691372688),(1355,8560284664479895593158),(1356,1062975420436652134),(1359,9076626847212990832787),(1360,7416419876731041906841),(1361,9076798002144061104275),(1364,55529028624425),(1365,10872889493),(1368,9445795925764081000544),(1370,463904850171043881),(1371,999917329072070758),(1373,7969822190145161560087),(1377,46732935602201),(1379,8191327264457341984921),(1380,1031423831812808851),(1381,77379960377012525682901136),(1382,963869834583220289),(1383,46732801359897),(1386,218256615219220),(1387,109961364119641),(1389,9445723876418326364256),(1391,75566866754951270469378150),(1392,783719254499467401),(1394,1130524467246309524),(1395,900812295524974729),(1396,69822948237350),(1398,3837170490052855488520),(1402,35738289020969),(1403,99517815996548),(1408,55617339782617703767531593),(1409,1837526928593756245),(1410,463926292661215268),(1412,761197407736316041),(1414,35893375125102029574022451082675167268),(1418,4353927053985891147849),(1424,8449577176790941769861),(1426,100615448084504),(1427,69823350890549),(1432,7121298997547969486944),(1441,571992890763747369),(1453,17248010336),(1454,486447590608248900),(1455,1482796),(1456,99510164791337),(1458,1581108),(1462,32644834507276465109377092),(1463,4949472509238775234862699766775945),(1466,1022435876964696212),(1471,8449599696438547390597),(1472,12282388612),(1477,1099007517265797284),(1478,604183656060523895077528502472),(1482,604183655912936424537983180932),(1486,8707854107422362206348),(1490,53330676473887),(1497,66498890031626628634001540),(1500,102816351010948),(1501,391847256401567769),(1502,33249297426088779860983830),(1507,4353854988144777797702),(1510,3837377677076996628504),(1513,240189082819596848264777154576),(1517,9003002017000365129797),(1524,53330676359185),(1531,16624242828372074685399044),(1543,7342335617775384059989),(1550,4353900032388126613551),(1551,119687235224578136406892576),(1552,7969822189595405746312),(1554,65288746528717261757423752),(1556,7416383844085396471847),(1557,968391031162069145),(1558,64382716314359581811826824),(1561,16845996219),(1563,38387453524891685003911241),(1584,15705284821),(1589,32040260867454665727688722),(1590,31435650374687562141933576),(1592,999917328065290387),(1594,463901001746030614),(1597,117108861214852),(1598,14295515285),(1599,9076667381809868628134),(1603,3837377684774920298501),(1604,11678261401),(1614,1112518866104737967),(1615,4685936917165052977193),(1616,130307497607372),(1617,15906676954),(1622,1153052362061488304),(1624,3394597273064513642521),(1630,12818325552),(1636,3726571092053426774041),(1637,29140078370836),(1638,463904850170945558),(1642,455613017550364399190490120338),(1645,9002835366218879410324),(1647,117112149655684),(1651,35738087776304),(1655,15705284692),(1656,8449599696438547783828),(1657,15906676780),(1660,1031445275377049801),(1661,534855083523274103454310801556),(1664,99517077643329),(1666,106114550341785),(1669,819750800968704165),(1684,1053968221517553861),(1686,572010484829167638),(1690,1531948),(1695,4353827965996116385811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236c16e83571141 0xe7408f408d8072 0x16c472808d10d2 0x114019844f11f6) (w 0x84009833f010a 0x22c2019c03911b6 0x10ec0198c3307fa 0x236c0428021083e)) (q (w 0x19fc31e40338072 0x332c30f81e510d2 0x1c8c05a8c7d0696 0x21401c88db0042) (w 0x196c08f40458066 0x328c1b1863710d2 0x142c40c871b09ce 0x1c8c1fe88b1008a))) (q (q (w 0x4c2d480850042 0x4e019803911b6 0x1152010c0cd0981 0xce00e8a0f0a1e) (w 0xd4201ec03d06e5 0x2e32022c54101e6 0x1c4438185ef0bea 0x21624288da80b7)) (q (w 0x2872046c555119d 0x1c940ca40a5865e 0x3be3928a4a817b 0x21ba078c0e70255) (w 0x33cc15740fd86fe 0x46630e82be821f 0x2eca02ec02300b9 0x8241b8411b99be)))) (q (q (q (w 0x39e073876c823b 0x243a08fc6791225 0x1cfc29d41258ce2 0x4c619b82d88257) (w 0xba0a7c3150761 0x244498402f8cfe 0x54630d84328123 0x36a028c37d00a1)) (q (w 0x84c14d40db870a 0x58e2b384c682b3 0xd4a0bbc7611115 0xde4145417f8de6) (w 0x2633f80088313 0x9ea0cac73108ed 0x13642cc404b8096 0x6b610982fa8333))) (q (q (w 0x117a0e4c5690569 0xe0424341cb8c36 0x3de39f80f683a3 0xfda0a6c7490299) (w 0x1ce40ba41d5899e 0x7a6338859282eb 0x1020f5c73b1629 0xcc120404185f2)) (q (w 0x88e01183d6840f 0x134a120c7230551 0x10541c542438e76 0x86003802084ef) (w 0x6c213dc3d910e1 0x1cfc02241b18676 0xa2e29e8446808b 0x1a1a147c01309d9))))) (q (q (q (q (w 0x1cec090429b8e76 0xa762ac89488243 0x23ea152c74511f5 0x1d6447d42a98e86) (w 0xace3ad88fa855f 0x23ea15ac74111f5 0x1e3447d42b78eee 0xb1e1f988fa857f)) (q (w 0x23ea164c77d11f5 0x1b2447d42cf8d82 0xb561f488fa85a7 0x23ea16bc3e311f5) (w 0x175447d42d98d9e 0xbc61fd88fa85bb 0x23ea17cc3f911f5 0xfb447d42fb87d6))) (q (q (w 0xc461fa88fa861b 0x23ea18bc6cd11f5 0x1e3c47d43218d96 0xd462e988fa8697) (w 0x23ea1a9c78511f5 0x1e0c47d43578f02 0xd8e3bf88fa86c3 0x17721b3c78911f5)) (q (w 0x1d8c36843718ec6 0xe2e3b185da86e7 0x177a1c7c7630801 0xb4c4bd439d8ec6) (w 0xd8c04d83610c0e 0x13821d8c7050e06 0xd5a1dcc6b50916 0x279417e43bf85a6)))) (q (q (q (w 0x26c0d5807a85fb 0x3540a3409b8c0e 0x6441c5404f809e 0x3642d4850481ab) (w 0x6ae16383568323 0x25ca1ebc5a512e5 0xb1c12d43d98b42 0x36444b425b8622)) (q (w 0x159406c84a087c7 0xfae33b85d887d3 0xaa4249829d1375 0x28fa14ec4e50aae) (w 0x2641b543ed89c2 0x82c1428105184a 0x82e124856700b2 0x2ada124c6770c5d))) (q (q (w 0x77a06ac16901aa 0x9424141df8c46 0x6e403d402588f6 0xacc15784948373) (w 0xa9416a8360850b 0x13441b986e887e7 0xf9654a83e50826 0xfd6392861b15bd)) (q (w 0xdc4214816b0125 0xf9c268860b0b0a 0x1e440e182d5152a 0xa1424084948127) (w 0x64c3af43e796b6 0xad41b183570bde 0x1e444ab43f78cf2 0x1ea1fcc6830996)))))) (q (q (q (q (q (w 0x280217dc30d05f6 0xbea1fdc56501be 0xba41b9825f00a6 0x21a400088a086e7) (w 0x100634983cc87fb 0x104e50a8549108d 0x6aa20ac91d11e5 0xaa40e741ab854a)) (q (w 0xaa41b141cf8926 0x108c5b644198926 0x23cc46d86690a92 0x1a742d4841b919e) (w 0x1a9c1e644278b2e 0x12cc6504427884e 0x1a0c20a88688853 0x10a4213869d0cee))) (q (q (w 0x80a219c2df04fe 0xd4c04c860b0ac6 0x2d6c43482fd06a2 0x16a401240998996) (w 0x12cc22c80990ad2 0x109c2658b5b0dd2 0x2641fb88688133 0x124479409996b6)) (q (w 0x2bd445e404984fe 0x8cc1dd80490cd6 0x1a5c15a865106ae 0x1ba4176869504fe) (w 0x105421384cb16b6 0x9fc34b869d0132 0xbec1a883528093 0x1ba4024831913b2)))) (q (q (q (w 0x132c5ad82df0866 0x1262d18429084e 0x12cc02482850831 0x223a024c40116b6) (w 0x1a743eb83b3142e 0xfe443481f70cd6 0x12cc24a8693084e 0x168c17f8ca311e6)) (q (w 0x239204cc5a911b6 0x19dc0ea8025181e 0x236c47984cb123a 0x23944eb81d485bf) (w 0x182c2d782df0a66 0x236c04c884f0ad2 0x21a40fb85a9037a 0x1cb434e879107f2))) (q (q (w 0x328c47982ff0092 0x12cc2d184950d26 0x21204cc4270996 0x328c04c88c10b52) (w 0x1b9204cc0490b46 0x75604c86e30bf6 0x106415982af0575 0x108c15dca3911ca)) (q (w 0x2d6c1f588cf0a92 0x16a446d80990b2e 0x136c03784f485bf 0x108c27b84fd09b2) (w 0x233c20d86690a92 0x214460879107d6 0x189c04c859705be 0xf32037c5a911b6))))) (q (q (q (q (w 0x92037c06f0d7e 0x280c2364025952e 0xecc1fbc88f05bf 0x132c17a8b0c87f3) (w 0xfe4434440183ee 0x197420088c107f3 0x100634188690c22 0x6dc5ad84930c15)) (q (w 0x106e4608203010a 0x1a0c200845907f2 0x100627984cb0c4e 0x116420d814f07f1) (w 0x189c04c8401004a 0x9627984cb00de 0x239426b8cb116c9 0x15a42ae8203109e))) (q (q (w 0x165c27980250a5a 0xfe62d488da804b 0x19c1fc4401804a 0x10040378869119e) (w 0x63c0b5814087f3 0xc541c3841d0803 0x106e0e1879107f2 0x5c47983a516c9)) (q (w 0x1ec17486e30cfe 0x1e440e1841d09a2 0x452214c9d90132 0x134421481290782) (w 0xb2208ac34f0386 0x182c373858506e2 0x24c45041298132 0x276420e8129022a)))) (q (q (q (w 0x23ca049c1c30f22 0x27c1fe83f90ce2 0xba403d838f03de 0x1bac37384930d6a) (w 0x70c3c880990c16 0xf3204fc4bf13b2 0x1c0426a8521193a 0x1d4c33c861108ae)) (q (w 0xba445886e3064a 0x134403d82fb07be 0x2640a7809f0bde 0x1e441c38315083a) (w 0x8c45087330386 0x106c00b409f91e6 0x223a04fc8f3013e 0xecc19280b5068e))) (q (q (w 0xf840c788b10282 0x2640a7809f0126 0x1e441c38315083a 0x24e01188a10386) (w 0x157c46d815311c9 0x165c049852d0aca 0x23cc04c814f119e 0xba4200838e8127)) (q (w 0x17e44af82fb07be 0x24c484867f09a2 0xc540118387083a 0x24e0e187910132) (w 0x2e5204fc5a90419 0x65c5174115800e 0x84433582f50822 0x1ef41a6886903ca))))))) (q (q (q (q (q (q (w 0xfa20a9c8f301be 0x6142b281530e3e 0x1b920a9c20d022e 0x19dc35f806f042e) (w 0x26426581e51312 0x14242d3814b083e 0x13a41318115127e 0x45c0c2862702a6)) (q (w 0x456106856501be 0x39c04f82150235 0x4544798ca307f6 0x45c0c280df07b2) (w 0x228204fc20d0aca 0xeec1e480e7814a 0x54e1d78460822b 0xc1427288a10792))) (q (q (w 0x158c2d480ca830b 0x102c49185af032e 0xebc45883c30a02 0x65c3a640cb909e) (w 0x159c0af84891142 0x2282065c0850196 0x2d7c230804103b2 0x12c40b780b1075e)) (q (w 0x6142ce850b11ca 0x213c49185a901ca 0x102c0cb88cf0e4e 0x2c604288f30196) (w 0x24344bc80ff1161 0x37c0ad815f003a 0x1a3c0d2829682bf 0xac429a8a21047e)))) (q (q (q (w 0x1f7c3f380e115d2 0x9ec0ba87a30f6e 0x224058815f1142 0x23cc042840b032e) (w 0x32c467872d04c2 0x101405389948163 0x2c41e483c3022a 0x29e06588cf11e6)) (q (w 0x29e053891f0811 0x37c1978a451599 0x29e0538d008163 0x223a065c58701a9) (w 0xe943f540d58292 0x228418e80f704f6 0x102417680891456 0x239402c872d0816))) (q (q (w 0x213c33488cf08a6 0x21a432e84030026 0x1fe208ac88f0cd6 0xeec1e488a1066e) (w 0x197443481150293 0x223c009884f0cd6 0x28aa08ac0d51162 0xe04128835f00a6)) (q (w 0x57e3a4840905da 0x1faa0bac0131799 0x106020828b0b82 0x794100820b10a5) (w 0x10446783130102 0x3fc0af8611183a 0x102c20481970112 0x7439680d51162))))) (q (q (q (q (w 0x13cc0ba88690702 0x213c08a8b271142 0x1ea020c88f0026 0x214c0068c210096) (w 0x804616812d053e 0xc4c2b3805903ca 0x12e1c084f3119e 0x12c145876903d5)) (q (w 0x1040a4861108b2 0x21a400e83810a1e 0x45459388a102ea 0x4c42780d51162) (w 0x13cc05388f3111e 0x293400b4041810a 0x10446083ab1162 0xafc1ab404b91e6))) (q (q (w 0xa8c434408189c2 0x2604197888f0046 0x280c5b24085802e 0x1072044c02310d2) (w 0x1152053c319057e 0x230206ac64f0832 0x3fe23088b1077a 0x223a08ac4e106ad)) (q (w 0x155c472412d8026 0xef42058a570342 0xcbc18d88b11142 0x236c38f870b005a) (w 0xccc19a800d0072 0x16a20a4c12d0662 0x57e01c88db0342 0x102c0bac2b91161)))) (q (q (q (w 0xcc4197814902be 0x29ac467412d825a 0x1ff4472816908a2 0x3a41aa823d01d6) (w 0xcd457b40eb81e6 0x7469a81748293 0xcac1b3415f90d2 0xa941c0847f06d6)) (q (w 0x321c3e0891482d3 0x5c428c888f09be 0x22840ba8355047e 0x8cc20686b502d2) (w 0x57c14d8a550896 0x10443483bb022e 0x18442a780650c4e 0x219a0afc65d0e5e))) (q (q (w 0xa941bc815b1422 0x223c0fa817102ea 0x57c427828d0026 0x10443483bb00ca) (w 0x107c0f0415f8c4e 0x23cc22c807b1312 0x2f4086810b03ca 0x934433800d02b6)) (q (w 0x3c41b6836f1422 0x2634020410b86f2 0x1f84085870f054a 0xa340968013111e) (w 0x42e46783bb109e 0x5244c481e50221 0x18042848437083e 0x1c9c06f818311e6)))))) (q (q (q (q (q (w 0x122401e895b0ace 0x4461c280590726 0x19fc467806511e5 0x8cc17682871542) (w 0x21a43978a4919ce 0xbb4550415b810e 0x4f4082826882d3 0x1640b48411032e)) (q (w 0x2bd40fb8a2882d3 0x5a4434817185ea 0x13ec32e8065119e 0x22841978cdb0e06) (w 0x56e070834302b6 0x22844348a3d01c1 0x56e0ad837b070a 0x5a62af83510a45))) (q (q (w 0x1cc4399801d1141 0xbec14280808307 0xa041614185856a 0x63e30e8213074e) (w 0x11c20d2c1b70c09 0x5320b2c0db02ca 0x5360d9807b05f2 0x2a7c2158259130d)) (q (w 0xbe41b641b386f6 0x7be4d1842a83c3 0x7d615282c706dd 0x1ba465684d10309) (w 0x4270420b89c2 0xd4425f42118d6a 0x182210bc2bf06a6 0x4a4306423f8592)))) (q (q (q (w 0x25604a8ae68253 0x82a12cc45505cd 0x82e18a86790696 0x295c2258a771779) (w 0x124c563426381e6 0x6f416a8a8484d3 0x8cc121427b8696 0xb1c0fa836d01d2)) (q (w 0x7220fac2a5066e 0xb1c1ea41c986a2 0x92465681848487 0xefa140c2bf0cee) (w 0x1202143c9830622 0x2d7c441428b8566 0x6ae4c181aa852f 0x26424a82cf0389))) (q (q (w 0x18341a880b70992 0x15a45ad84cb0c16 0x34d40ae816e8537 0x12c42228351016e) (w 0x2d6c45d8adb0c0e 0x64406c85a9036e 0x9c467415d8aca 0x7ec0ae88db027e)) (q (w 0xaea013c8f31182 0x2d7c447413f8b2e 0x9e4348027053f 0x2dc22a8a310929) (w 0x2d6c3038adb0926 0x26bc32c42a3856a 0x157c22a826b0466 0x1bc15a84e10546))))) (q (q (q (q (w 0x19ac46780670846 0x94306406783ee 0x2d6c03385690996 0x1c143879e80cf) (w 0x16c222816f00f6 0x2b6c25884d106a2 0x64445d860d0c0e 0x236c2d480d90aca)) (q (w 0x2d6c46082f500ce 0x21a401381b711e6 0x16c143807a804f 0x183430384d106a2) (w 0x1dd202dcb5b15b6 0x19e47981fb122e 0xa5a037c2f906a5 0x4c427406780ce))) (q (q (w 0x9c0338b5f111e 0x26241ff89c080cf 0x107c21887110b5e 0xf6428285070c06) (w 0x233c11985630996 0x1cc42a08cc904d6 0x2564072859d11ca 0x236c2d48b5b111e)) (q (w 0xbd442780130072 0x19c0fb866b1182 0x9e434802711e6 0x722033c5690ffd) (w 0x1c5c20c407980f2 0xabc16784188393 0x1be169806e852f 0x180a151c2f100f5)))) (q (q (q (w 0xac602482ff016e 0xbfc24a810700e1 0x106438b82b30a4a 0xa5c2af84930552) (w 0x41e2d3814a80e3 0x6aa0a5c6770ca1 0x27fc34242b98d6a 0xfb215dc03f0a7e)) (q (w 0x1c6420c42c384a2 0x2d6c035834d05a6 0x78612681e08593 0xbf2126c251147d) (w 0xb9e26584e100f2 0xbfa0f0c2a503c1 0xee409083830516 0x6dc14d41218a66))) (q (q (w 0x233c33481208517 0xac455841218516 0xa6e10485690996 0x213c46d812111c9) (w 0x4865ad88db0072 0x5a20e0c1c105dd 0xb4c270807b08ae 0x124c14d80710382)) (q (w 0x23040908b5b0abe 0xe442788f3004e 0xb9a038c8c111b6 0xe94447412196b6) (w 0x1c1c38e86ee82d3 0xee433c864f0c1e 0x108c22a80ad056a 0x706472845b0cd2)))))))) (q (q (q (q (q (q (q (w 0x35c0e0849b119d 0x9320e0c13b070a 0x116c58283b908aa 0x1e422c89ea849b) (w 0x934467805903b6 0x2394447820116b6 0x5142d8424d8702 0x11540568251153e)) (q (w 0x5161c0845b0846 0xa9c612830b0019 0x233c2b4805901b6 0xcbc0f081af028a) (w 0x7041528381049a 0x23cc460802711ca 0xb4c09f83b081b7 0x35c0358b5b0592))) (q (q (w 0x152409d8385121a 0x157c2498aa30846 0x4ee287801d0552 0x233c5ad802505ed) (w 0x36c249855f0276 0x1c446d802711e6 0x230446d8039109e 0x75a038c15d004b)) (q (w 0x6dc2d488bb00b6 0x16e5ad80250aca 0xd4c1b180991939 0x17f42f982af062e) (w 0x141c0a38107035e 0xe1406f889d16de 0x942b280270e4e 0x36c02d807081b7)))) (q (q (q (w 0x394283405b909e 0x3fa038c7270b52 0x1c9c072859d075e 0x45c009888f0b52) (w 0x36e460802500b6 0x5bc2478a0903b1 0x12c422288cf015a 0x142c2b188e5083e)) (q (w 0x1c41d781bb0b3a 0x23cc2d480e516be 0x78418280f10e4e 0x36c44788a1124e) (w 0x98402d8013025a 0x9601288c1004e 0x2aa44474027802e 0x9443488f30766))) (q (q (w 0x97419c87d280b7 0x1822038c10501fa 0x12fc10b83510dbe 0xb541bf841d07f2) (w 0x9c42788a10386 0x941a588f300b6 0x14b4097808c80b7 0x3a414e88da815b)) (q (w 0xcb41ad81fd017e 0x2b41928a5711ca 0xb5c17d88b100fa 0x1ccc335834b0776) (w 0x1f4108835280fb 0x2ac63588aa80fb 0x1bec26e891b0c62 0x146c28b8235047a))))) (q (q (q (q (w 0x7dc079812b008a 0x19ac39885410c26 0x1a7420f8b9c808b 0x262424a88cf00d2) (w 0xb3c1dc807b082a 0x260c0d582870102 0x2dc1a881f70696 0x11445082d5054a)) (q (w 0x16bc24988e507f2 0x23cc013805b10d2 0x46c46d4069804a 0x44c2fb89cf000e) (w 0xa0c20e825301d2 0xcbc1bb850d06de 0x1a44588a03111e 0xa9416a83f913b2))) (q (q (w 0x150439880451142 0x16bc1a8849311ca 0x23cc08b80250696 0x116013805b10d2) (w 0x21a41a5807d1141 0xb4c262839e80d3 0xacc157849507f2 0x1a416a83f306a6)) (q (w 0x23cc02d8027008a 0x26a013c0250696 0x1162af806b02d6 0x22841d984a9111d) (w 0x9c13d88f3004a 0x7c4604025804a 0x6202dc025004f 0x2fdc5818a330146)))) (q (q (q (w 0x103c0cd880b00fe 0x8e417a873310da 0x2c0c24c80428033 0x4e43da87a70f52) (w 0xeec1e383670b5e 0x8e44c184ab0032 0x9c413582b51162 0x7dc4fc85950c26)) (q (w 0x19ac1088b5f05ea 0x236c01288a10a8a 0x16c460886911e6 0x8cc65e836c8033) (w 0x5c45af404384d6 0x19ac197820306f6 0xa9401288f3003e 0x6643480191182))) (q (q (w 0x1c8202dcb5f003d 0x1a63078611056a 0x223c0fd866b02c1 0x862035c4f311e6) (w 0x18c203ec71b09ca 0xb440348cef17b6 0x1a64c182b509e6 0x1a438d814b00f9)) (q (w 0x22c411982110662 0x27e4673826b056a 0x1c9c5af82f503ee 0x23cc33588a101be) (w 0x7945b0804280d3 0xa94197837b19b6 0x1c9c06f866b00d2 0x64479884f00d6)))))) (q (q (q (q (q (w 0xa7a00cc8691182 0x293c46080698026 0x6446080250342 0xad408a401990d2) (w 0x8cc584828880d7 0x138451280a10652 0x16c012407d856a 0x1f43e0405b9182)) (q (w 0x29740f2820503e2 0x213c0c18679068e 0x30a203ec31d09e6 0x1f04467832900b2) (w 0x79410281f102be 0x1f452e891502e6 0x60c1308b5f111e 0x1f610484f3109e))) (q (q (w 0xa4c128849d02d9 0x143c1c082a509c2 0x66c3f5409b803a 0x102c20482cb0346) (w 0x28e308815f03d6 0x233c18981e504e9 0x223c04d865d0146 0x22841c0801d0722)) (q (w 0x213c02d84f300fa 0x64130802511e6 0x16e46080691182 0x156c1b481650959) (w 0x22c2034c72701ae 0xe0412889170486 0x80425381691142 0x1f600f888f09e6)))) (q (q (q (w 0x2db45ae859b11b1 0x151421181990cd2 0x1a8434f88d88137 0x151421181990136) (w 0x339c1708a488137 0x16434183af1162 0x60c1c2809b119e 0x24340f789708137)) (q (w 0x6240ad8459043a 0x51446780590d06 0xa9400e832f0a1e 0x35c46d809b1142) (w 0x16c460807d070a 0x26e00c88f3004a 0x11541f682331491 0x60c467806900ca))) (q (q (w 0x26c1d788b1113a 0x16c03e838501ae 0x230447980250032 0x122408f8c888147) (w 0x2ae1c280590222 0x19422a82c31141 0x2ac46780690146 0x35c1c2809b113a)) (q (w 0x6402d88f300fa 0xa8a034c0251182 0x15e0c480a500ae 0x102c1dd81e701cd) (w 0x4c44781a100ca 0x4c217888e80cb 0x15e152805680fb 0x78402b810b0815))))) (q (q (q (q (w 0x233c03e88a1124e 0x4b40d0888f00ca 0x2304034884f0026 0x64130802511e6) (w 0x270c12f401980b6 0xafc341841d004b 0x1c403d4057862a 0xb541528d05014e)) (q (w 0xecc00c405b86fe 0x1a6184841c80cb 0x23cc4478a4d08d9 0xf4439e40718032) (w 0x194038407d864a 0x276414088ce80cb 0x138415a8081061a 0x26e38c898080e3))) (q (q (w 0x22c44c182d70101 0x233c18a82808147 0x6e2052c4e110d2 0x19400b40ab8352) (w 0xc8432840198032 0xd82032c2b50c42 0x2b615482b305ba 0x10600c80411181)) (q (w 0x66447804b0031 0x12e0748d2d1649 0x6600c83b30081 0x1182020c54d033d) (w 0x2fe45883d301da 0x40416240db9142 0x281c42640e7819a 0x156c50581090042)))) (q (q (q (w 0x62010c02306fe 0xb7447840ed8c4e 0xc641248d0b08aa 0x1944327836300ee) (w 0x138415f8185050a 0x186c3388127056a 0x55c37140778032 0x1e443388cf3046e)) (q (w 0x62078c019067e 0xd944de40fd844a 0x3ac52d40ff8ce6 0x3c4e28ae9141a) (w 0x3ae19881491162 0x49c33d8c331161 0x2bb407584430ce2 0x3ae467866f007e))) (q (q (w 0x1d1c07580ff0031 0x186c2a9800311ca 0x6443488a10e66 0x643388b8a81d7) (w 0x4161e4892281ff 0x16740a9410b9182 0x23041e4811701ca 0x1cac450810b0132)) (q (w 0x42e00c821f0e46 0x3ac52f83af017d 0x3f445081170216 0x13a42b740bf8032) (w 0x193c38a872108aa 0x19c42708127050a 0x6415a861b0e46 0x230409680bf01d7))))))) (q (q (q (q (q (q (w 0x6205fc88f16ca 0x93c4ed410b8732 0x50467d89750206 0xe1c06c81b501f6) (w 0x274207dc0190ab6 0x1c4466f84550496 0x27bc39183e901f6 0x6401e861b0cea)) (q (w 0x44610580768207 0x91409382db0ca1 0x1c8c3388cf309c2 0x44e00c82b50c36) (w 0x87c5648af70699 0x1c8c33a89ef070a 0x45600c80df0c36 0xc9c35f84b503a9))) (q (q (w 0x8a410a811b020e 0x45430d867111e2 0x1c8c21e8a5f0aca 0x32083c01901be) (w 0xcd419984551642 0x3ac0b1864f0e3e 0xad430d867109c2 0x37c46441158032)) (q (w 0x524315411b8032 0x277c28483d71162 0x13942ad87470556 0x41c08a800311ca) (w 0x46c45080df0e46 0x2fc447884f0032 0x1441be8206817f 0x139c1d040518032)))) (q (q (q (w 0x45600c8723020f 0x46e00c87230d15 0x4044b084cd0929 0x1fec5c089ed019a) (w 0xe646798455074e 0x186c3918671024e 0x8408fc0190e92 0x4be0c6838a8257)) (q (w 0x2a642b389e3061d 0x643388723086a 0x4ee39180188273 0x6209fc4350031) (w 0x87c00c41418e4a 0x51e33f8018828b 0x620a4ccf30031 0x187c00c414b8c3a))) (q (q (w 0x55e31d801882a7 0x620adc63f0031 0x18dc00c415d8c72 0x586220801882bf) (w 0x620b1c6330031 0x10ec00c41658c6a 0x5ae21c801882d3 0x620b6c67d0031)) (q (w 0x8a400c4171842a 0x62611080188307 0x620c6c20f0031 0x1a9c00c41998c7a) (w 0x3b607689368337 0x620cfc9ef0031 0x278400c41a39946 0x6ae67c80188353))))) (q (q (q (q (w 0x620dccd290031 0x11bc00c41bb93be 0x75e5bf80188383 0x620eccb8b0031) (w 0xd7400c41e791fa 0x7c61cd801883df 0x620fbc4c30031 0x195c00c411d823a)) (q (w 0x2f605e801883f7 0x620fec7d50031 0x264c00c42018ff6 0x82e3388018840b) (w 0x62107c2790031 0x248400c421199e2 0x85e4e88018842b 0x6210cc61b0031))) (q (q (w 0x2a2c00c421d945a 0x8863bc8018843f 0x62077c0ef0031 0x22fc00c422593c6) (w 0x8d653280188453 0x6211cc8290031 0x2b2400c41e983d2 0x92627f80188487)) (q (w 0x62092c1250031 0x2400c424b91e2 0x93622e80188013 0x62127ca990031) (w 0xbc00c42518522 0x94e23c8018805f 0x6212ec3030031 0x81c00c415182a2)))) (q (q (q (w 0x97e1878018840f 0x62109c2130031 0x72c00c41ad835a 0x9d61d380188397) (w 0x62039c0730031 0x86c00c410f821e 0x89e11380188437 0x620acc1590031)) (q (w 0xedc00c42238446 0x906120801884f3 0x6201ec03d0031 0x127c00c427b87e2) (w 0x91612280188507 0x62143c3b50031 0xd9400c42919212 0xce01980188527))) (q (q (w 0x6205cc0b90031 0xcfc00c429b875a 0x46608c8018853b 0x62093c1270031) (w 0xfd400c418f831e 0x665398018853f 0x337c06983a309dd 0xa4c0a881a3001a)) (q (w 0x86409d813f049e 0x60c0cc40d38416 0xab20a8c13b02c2 0x3fc12586c7020e) (w 0x5c412b893b03c6 0xcbc3a482190276 0x81a07fc0fd0416 0x2d0c458410786f2)))))) (q (q (q (q (q (w 0x337c434829f1866 0x34c07f8151020e 0x4ec10580fd024e 0x3ac46087490432) (w 0x2fc447832f16ca 0x34e3b08252817f 0x22c43a381fb079d 0x4ec00180a911ca)) (q (w 0x58427380bf0432 0x3ac1d580da81d7 0x92c09d8199042a 0x5c45082190416) (w 0x3f40f2806081fb 0x9543294061817e 0x3f62e6845500f6 0x3c609d825d01e1))) (q (q (w 0x139408582ab0189 0x31600188e50ab6 0x4ec12580eb0331 0x8aa075c20b0432) (w 0x22c4619825301f6 0x1d1c1a1813b0556 0x23942ad84e50376 0x6aa07fc0c50006)) (q (w 0x3fc07540cb8196 0x31410c820b024e 0x23942ad80cb017e 0x3f442940038006) (w 0x60430384d10daa 0x26421e8187127e 0x82c3c882050496 0x159410c813b09e6)))) (q (q (q (w 0x962062c2150386 0xf8c388821102c6 0x40c1f485a90322 0x3142b282190276) (w 0x184450800301b2 0x18600988c08007 0x31605f8003109e 0x2302065c13b0489)) (q (w 0x2fc00188a1164e 0xc840ee80648007 0xbfc0af81b9055e 0x19610d82190276) (w 0x2d6c03282850901 0x32c10c820b024e 0x68c159807080cb 0x93c42780131182))) (q (q (w 0xb7422a407188b6 0x2741b1864f0346 0x138410581cb050a 0x1c415a8219057e) (w 0x4c46080c50276 0x2304088884f017e 0x31442780bf0026 0x3163ca88c080e3)) (q (w 0x280c45881150345 0x3143a4821910d2 0x1c4085824f0026 0x8cc20b40c5909e) (w 0x216408688a507de 0x84c0fd8965122e 0x82c122815f03ca 0x2e0438a80510e92))))) (q (q (q (q (w 0x32e10c813b04ea 0x2594075c1b10371 0x2740af82130d7e 0x8641058127048a) (w 0x46a04ec7490276 0x342d280d10362 0x32c04e40fd8276 0x32e03880bf018a)) (q (w 0x80424a80d107ad 0x864105812713da 0x15c422a87490276 0x2fc06280710196) (w 0x584071811a818b 0x3160a480c48197 0x434638812f0165 0x34619d84e501fa))) (q (q (w 0x454071c1e90929 0x280c458820b024e 0x144062886901fb 0x1c43a4813b0432) (w 0x4c46080bf0686 0x3c2062c84f017e 0x4c06288c10686 0x3ac22a40c5817e)) (q (w 0x4ec10c824f02be 0x86407e40eb8e92 0x14443483430e92 0x31409d80131182) (w 0x4e42780bf00e2 0x146001813b0256 0x4c428585ad0929 0x65400684d502c2)))) (q (q (q (w 0x95c074810110a6 0x22c408a8c7f134a 0x1d2427982190112 0x4ec01088e506fe) (w 0xc6409440718026 0x95c1b6879109a2 0x39c023800d0672 0x6fc02880710aca)) (q (w 0xdfc3a4808500ea 0x4ec00980030042 0x524085809c8043 0xc1ce8013023e) (w 0x17bc37540218042 0x149416080f50be2 0x42427280cf0426 0x82c08f8149048a))) (q (q (w 0x4c2b287490276 0xca010c0030042 0x2e2023c013007a 0x92c24a822b04ae) (w 0x14940dd8b810b16 0x4c09d810909ca 0x86409380470e92 0x49c07140518416)) (q (w 0x1c609d82190416 0x21a450188b1022a 0x8405f8343008e 0xe10c80030e92) (w 0x44a010cbb90e29 0xc09d825d0216 0x34c0dd800c8113 0x27609d84e702ee))))))))) (q (q (q (q (q (q (q (q (w 0x196001808900c9 0x193c01e80fb08a9 0x864270820b00ee 0x1de00182b50026) (w 0x67c512802108a9 0x193c009813b007a 0x14741b340218432 0x34c04e825b0ace)) (q (w 0x1944010807109ce 0x864270820b0c9e 0x260c15a80130276 0x59434d40218686) (w 0x142416e824b092a 0x4cc1a080cd1546 0x156c272871503be 0x193c328828508aa))) (q (q (w 0x864270820b024e 0xf415a80130276 0x840ba8af510d2 0x1dc05f83431182) (w 0x8603280030026 0x32015c02b0455 0xa1413a818f01d6 0x524122893b0c9e)) (q (w 0x864270820b024e 0x8400182b50276 0x4c2ad8050807b 0x854015813880a3) (w 0x24ec327805108aa 0x4c10c84e10416 0x2fc1a18047056a 0xe0018021007a)))) (q (q (q (w 0x141c2d5805f0285 0xd22009c1d70276 0x19ea010c31d03e6 0x21fc3a382190416) (w 0x2a4458402b9102 0xeac01588a1007b 0x55a015c0170796 0xecc0154047883e)) (q (w 0x14600180268057 0xae001802b0751 0x1aa02fc00311b5 0x32b4142821d14f6) (w 0x19e427082bf062a 0x196275888f063a 0x85a035c2610149 0x6d422a856b04fa))) (q (q (w 0x1ac05a884f08b6 0x223c18e83471586 0xac15a805f00ca 0x196450800309d6) (w 0xafc0a482370dc5 0x612035c4e10416 0xafc14081f70632 0x280c051407189c2)) (q (w 0xad4447886900d6 0x1961d980650056 0xc101405180a2 0x8cc52480e080d7) (w 0x82c32840778e66 0x1dc15a821909c2 0x19446080510056 0x1bdc458402b9142))))) (q (q (q (q (w 0x61c2ae88e5109e 0x1e44265814f0132 0x1efa028c31d0cf2 0x2bc027800d031a) (w 0x6f41c3856900b2 0x22645678844809f 0xeac447829500a2 0xea4001802b009e)) (q (w 0x146038804f8006 0x1aa032cacf109d 0xac02780510242 0x19ec3a38888809f) (w 0x210c44083d30082 0xc10c888710fe 0x236c118884e8083 0xeac33c80030082))) (q (q (w 0xe3c0c980448083 0x1e5a022c74704f6 0x181c0b780c9026e 0x1d40c9818b00da) (w 0x11422a82e5071e 0x24c20e82790452 0x6f433c8791062a 0xeac0208017070e)) (q (w 0xc1d4804f0056 0x13845ad80d48083 0xa12022c2b50432 0x8642708b5b049a) (w 0x104022c0450e0a 0x1060158679009e 0x13e21280c312d9 0x223c450843f10d1)))) (q (q (q (w 0xc1d480418082 0x1ae105804480a3 0x2d6c033804907d5 0x230401c884f09c2) (w 0x6dc035800311b6 0x236c4608039109e 0xc01580510082 0x7dc09283e68073)) (q (w 0x82c5ad80450996 0xecc1d4404189c2 0x10401c80458006 0x89c0ab402b8056) (w 0xe34427403982d6 0x17c028c88f0093 0xc14688c10756 0x86416c833c80bf))) (q (q (w 0x22c45840678e92 0x236c434804b134a 0x8c08b87490006 0x223c02f802b06fe) (w 0x5c1ee86a48097 0x8c434837f097e 0x223c025808500ea 0x26a025c05f0056)) (q (w 0xdfc3a48081014e 0x17c0da804b05aa 0x16411c404b8056 0xc1d440338066) (w 0x74c4fa405f8096 0x12c013804080d7 0x80a020c05f0006 0xe02080030766)))))) (q (q (q (q (q (w 0x1ba2022c0450081 0x25404b8873056e 0x6cc215827308ea 0x193c03d800d0202) (w 0x534270820b00ce 0x1d2410c88c10016 0x3bc1bd8045065e 0xecc66d81710066)) (q (w 0x504015800301ae 0x62466f40038082 0x4fc09d82490a16 0x68c0d4400b84a2) (w 0x31f40058c610b4a 0x91c24a400b84a2 0x139c66f82750232 0xae09d850b0e36))) (q (q (w 0x87a019c14b0929 0x2202020c1530426 0xc43f8855010e 0x52c13f8220808b) (w 0x4fc63e802b18c2 0x223c43482df0082 0x14446d83b30016 0x97a005c3b30756)) (q (w 0x159c06c81c1044a 0x1060b6813b027e 0x1a2022c3ab0089 0xdfc011805b057e) (w 0x22c2025c00305aa 0x15c11983ab15d2 0xe1c45081b511da 0x146005800300b2)))) (q (q (q (w 0x14402bca8f10d1 0x14600b888f1142 0x8c02cc2df10d1 0x5c447805100b7) (w 0x842005c3b30016 0x1462b185a901ca 0x7c202fc2350a15 0x5b412040678426)) (q (w 0xf2034c567027e 0x5c01ec8a10756 0x554059406d911e 0x2e04006810d092a) (w 0x4ec0658a5102d2 0x7941438cef09ca 0xc7c4928345016a 0xeac45888e50276))) (q (q (w 0xc544678b01041e 0x8c447837d028e 0x236c001806d0016 0xcc2c780b280e3) (w 0x2e04068810d18e2 0x32c08d800d02d2 0xc3a584e508ae 0x54c109815c8067)) (q (w 0x32c63d803280eb 0x1de09d84bc8067 0x8cc1ba80b51011 0x22c413683dd03fa) (w 0x21a4501803f03e6 0xcc19c829b109e 0x2c49888cf0276 0x1b43a584e500e2))))) (q (q (q (q (w 0xcdc0f340338006 0x12544348a031162 0x1d2c01985ad0b4a 0xce038806d09ca) (w 0x1ae435b84b9045d 0x16dc61b848d102e 0x21a447281f30896 0x2b5c4678033109e)) (q (w 0x1c439a800b1262 0xce44780170006 0xc4428b011111 0x280c1d588a880e3) (w 0x30ac1bf8b01011e 0x206001800b08ae 0x1c4040800b119d 0x2c1bf84571856))) (q (q (w 0x1b401980170006 0xeac024403391b6 0x223a019c033111e 0x223c00b805b007a) (w 0x107c08d40338066 0x1f4677803b18da 0x7b405a879d050e 0x24543e881e503fe)) (q (w 0x198c1d588b114ba 0x4ec427800b15ae 0x199a01dc00311b6 0x228401d886903e6) (w 0x2c00b88cf109e 0x2a440328003111e 0x174055403b911e 0xdf40a38315083a)))) (q (q (q (w 0xafc1d586b30016 0xf616a8017111e 0xdca01dc0330076 0xc5420e82bd059e) (w 0xafc0058387028e 0x6d402280498006 0x6d40248058808b 0xec0198045002e)) (q (w 0x1140da804a808b 0x92a019c0330076 0x17240a9803b831a 0x16a4016860700ee) (w 0xb609d855709ca 0x11609d85a907c5 0x236c060892508d9 0x66c13b4049909e))) (q (q (w 0x166111800307ca 0x1e440a3802d0091 0xcc4478869037a 0x1e440058058805b) (w 0xb601688e48093 0x68c24a85d11595 0x157c04981810c0e 0x8c012805304f2)) (q (w 0xc541c3841d028e 0x21a400187910386 0x96019802d11ca 0xb604684131091) (w 0x112c18e861514ad 0x233c45080f30cc6 0x51c024888f109e 0x2c28789430e5e))))))) (q (q (q (q (q (q (w 0x9443480030066 0x2a441dd892c804b 0x8c1c38b311142 0x223c4348147062a) (w 0xcc01280030e5e 0x961fb80168047 0x109c11f40238046 0xbec26882910dd2)) (q (w 0x12618a834b0016 0x115c4a181cf0059 0x2b424a402d8006 0x20dc1314053852e) (w 0x7b44728179000a 0x1d943e8805303fe 0x51c18a804904f2 0xd2c0128869002e))) (q (q (w 0x22c445081bd005a 0x223c01183ab052a 0x213c00588cf0cc6 0xf2002c0030066) (w 0xd4a002c0050046 0x14c41dd86fb085a 0x14f44b1817f06b2 0xc331872f0896)) (q (w 0xe1c0248a58802f 0x960e1834b028e 0xa1424a814b034d 0x71426884c500f6) (w 0xd4c05b83510292 0xf600180010d6a 0xaa42af81c90a41 0x1ad400b88e50926)))) (q (q (q (w 0x6001823d0002 0x233c01288691142 0xc1a5800b08ae 0x1ad411e80168017) (w 0x233c1fe886911ca 0x8c00540178006 0x70c0258033000a 0x160198023000a)) (q (w 0x12005c06b178d 0x18444740058766 0x2302011c84f000a 0x4144504025800a) (w 0x8a019c0e5017a 0x684271404996be 0x940198049109e 0x219a019c023109e))) (q (q (w 0x36a025c0bd072e 0xde40254053875e 0x8c0a2814700a6 0x946808033053a) (w 0xce00282030046 0xc02025c2cd0005 0x8941498c6100be 0x3940a0813f02da)) (q (w 0x21a405e87e080a7 0x8c012840b149e 0x8c07280250342 0x2eea02cc84f0092) (w 0x16e45888a102ea 0x4b420383bb0575 0x34fc091405d8006 0x67437883db0f3a))))) (q (q (q (q (w 0x17401a84210c52 0x2f443482f5007e 0x198c225805b054a 0x167401688cf11ca) (w 0x16a40248051075e 0x8c0a0803301ca 0xc01280590e5e 0x8e0028203109e)) (q (w 0xb60b08b7504e9 0x7aa019c1170045 0x119430784b711be 0x7bc10d841f02ba) (w 0x198c0a481470412 0x3201ac0030896 0x1dec1eb80190076 0xaa4272855b0376))) (q (q (w 0x8c02084570276 0x7fc4dc40198006 0xee01984670cda 0x1d4087877b0019) (w 0x153c07688c710ba 0x524296813b0a72 0xc011806908ae 0xb62968149005a)) (q (w 0x241c28af70505 0x2600180230486 0x318401a83e311c9 0x21a40a3821b03b2) (w 0x36409d802d119e 0x233a016c0230082 0x34fa01ac0230082 0xf1447288ad0896)))) (q (q (q (w 0x297448a8ba50032 0x3643978b2702e6 0x6601180030a9e 0x24940ff8d3f1391) (w 0x2c040fa88b1122e 0x228404783810896 0x223c43481470032 0xb402084570e5e)) (q (w 0xd42a780250cc6 0xb8a00cc0230006 0x1194234801504ce 0x5ec3dd40158066) (w 0x17842cf851b103a 0x7e43e0402d94fe 0x2f4c56a89171a7e 0x12e401685e9183e))) (q (q (w 0x104420582f3002a 0x153c3f8804b17d2 0xcc225872f0cca 0x19c01540158006) (w 0x994171402b8276 0x119c2f280370a6e 0xc019844b08ca 0x7940a5815a805b)) (q (w 0x6c01582e319de 0x239400a802d083e 0x1fc402588a11856 0x36444788cf0a9e) (w 0x1994397813b09e6 0x8c01984570032 0x9403481490006 0x31c03f40158046)))))) (q (q (q (q (q (w 0x9c4191823b0022 0x104449a8ccb04d6 0x1994279888f03e6 0x64012801505ea) (w 0x2d7c008c0030066 0x660048868802b 0xc008808701c1 0xa940f280428037)) (q (w 0x4ec1bd8cdb0162 0xcbc011801101be 0x6c450402b8022 0x198c00c82f50056) (w 0x4406f8053119e 0x8c0018025002a 0x92c0dc8b748023 0x4ec21e8565050e))) (q (q (w 0x560a380230022 0xfa42d484e90025 0x442b2813b008a 0x1674009401b8046) (w 0x442b2813b127e 0x16bc0d240138046 0x135423288f9096e 0x15942828507083e)) (q (w 0x112c29e80110276 0x752015c0230006 0x22840e883070d86 0x141c28481b914ba) (w 0x6340c4888f19be 0x15940a3801503ca 0x8c008813b087a 0xd3c1c4801a802b)))) (q (q (q (w 0x6e0028011053a 0x73400885a90055 0x24c442e801b10ae 0x13cc14e8457002a) (w 0x5600180330022 0x65c0d78a4f02b1 0x12dc0a186050712 0x16bc28c846501d2)) (q (w 0x222447c853d0896 0x984012872f110a 0x167414e80150cca 0x24fc0eb800d08e2) (w 0x141c26a8505083e 0x8c09d80110aca 0x4a00dc003000a 0x1832009c0050712))) (q (q (w 0xa840d786d70db2 0x159409d8159035a 0xae011819b0022 0xac0018665051d) (w 0x340dc801b0026 0x2b9428284711356 0x942b2893f03ae 0x54130813b087a)) (q (w 0x16a40118011053a 0x4e01180d90022 0x8c00980df0031 0x665af8012802b) (w 0x9bc207817d0105 0x8f41e48ccd193e 0xbd404f837b1142 0x4c00882eb0032))))) (q (q (q (q (w 0xcc00a80250cca 0x1da00cc0230006 0x3bc66d85a902e2 0x115c46780011142) (w 0x4ec00c829d16b6 0x4c06f80110aca 0x60018023002a 0x4013401191b6)) (q (w 0x13e41444013800a 0xc10d804d0052 0xea45ad40158046 0x4c00a8395023a) (w 0x5240a3820903de 0x24ba00ac0050002 0x225445a88b9063a 0x157c2b4888310b6))) (q (q (w 0x6601180050006 0x6e0a4816d0071 0xf41dd8ab5111d 0x2aea013c00316b6) (w 0x225400c8c75036e 0x8c1c4888310b6 0x4c10680050006 0x9c45040198002)) (q (w 0x54009801910d2 0xbc06e800c802b 0x8c0a382090702 0xa6000820c8033) (w 0xae011855f04d1 0x3e2016c2c706e9 0x27d405d803582fa 0x135c22587f111f2)))) (q (q (q (w 0x21a446788e50a92 0x115c014802b111e 0x1cbc006800f0036 0x5400c8013069e) (w 0xc0088033004a 0xde14580228037 0x2ec01ac04f0069 0x135c22588f913ea)) (q (w 0xac46788e50a92 0xa4447803708ae 0x4c012801b038e 0xcc00a834f0e5e) (w 0x267a009c0030022 0x8c026856902d6 0x180c2498458802b 0x2d6c265856903b6))) (q (q (w 0x3200dc0230006 0xf343034015802a 0x2d6c2af8493052e 0x55a01cc023036e) (w 0x2c20f85750346 0x2394225803d8076 0x208453e87a90072 0x29740f680630176)) (q (w 0x152418e800f0312 0x233c450800d0cc6 0x984106872f002a 0x40018011028e) (w 0x279404c8072801f 0x8c5ad80790036 0xec0d18046802b 0x29f42e287a90aea)))))))) (q (q (q (q (q (w 0x112c07b893d1042 0x239403180bb09ae 0x152452e803903fe 0x2284467831d0cc6) (w 0x3c0e3818d002a 0xc1068261028e 0x2282007c0010022 0x7c007801b80ae)) (q (w 0x4009888f004a 0x6bc0748cd48073 0x112c2d7806f13ea 0x135c29988cf11f2) (w 0x741c0802f002a 0x7c1068b5b0e5e 0x400180110046 0x191c15c88b08077))) (q (q (w 0x24d422586fd063e 0x115c467802b11ca 0x223c43486650062 0x7c1068b5b0076) (w 0x4c3978039004a 0x401180110006 0xbe0178aaa8027 0x4d447f81670531)) (q (w 0xc0a4821b0412 0x235400940318046 0xe60028883112a 0x8c01c802f0025) (w 0x4c05a888300aa 0x51c0184005800a 0x21540148026805f 0xbc002801f10fe)))) (q (q (q (w 0x1952013c0010026 0x2d448a8347063e 0x21a2013c013004e 0x223c00788a10042) (w 0x7c00980b5004e 0x2082007c001000a 0x23e42bb800b15aa 0x152426b8a430896)) (q (w 0xac43488cf11ca 0x223c106803708ae 0x4c05a872f0032 0x440078005003e) (w 0x8b2005c0010006 0x14cc04888cf03ea 0x4400e8381002a 0x21a200cc0230006))) (q (q (w 0x223c10680191996 0x1400f800f0016 0x160008013016a 0x40f783950239) (w 0x157c154877a8017 0x5c450400f8046 0xdc22b800b001e 0x14003802916b6)) (q (w 0x40018025003e 0x1ea440f803c8027 0x7b40ff8a7d0f32 0x1524225834503ca) (w 0x233c472831d0cc6 0x5422b800f1142 0x2843978261028e 0x40018011041a))))) (q (q (q (q (w 0x14009888f0036 0x3e0008025003e 0x23e43f8803513e9 0x23942a484d70896) (w 0x223c0158869119e 0x2d6c01b800b08ae 0x284003872f0052 0xd3c012801f000a)) (q (w 0xc0088033001e 0x2b8409e40078002 0x7841b781b705e2 0xa9400c8381016a) (w 0xb4458400b8046 0x24d4135831f0466 0x21a433282f503e6 0x223c10682a50016))) (q (q (w 0x3c080833b000e 0x8c0028025003e 0xa000c0010006 0x8a002c0230c86) (w 0x28f4001400781de 0x2e66d80228007 0x24007c0d70045 0xebc00040098002)) (q (w 0x22c400188a08023 0x94004801110d2 0xa94002800c8007 0x1c00581710052) (w 0x50400780250006 0x90002 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h62 h64 h94 h120 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u78 := (R (R (R Z3978 u14 14) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480834 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,Z882,Z1605,Z2479⟩,⟨⟨(R u7 Z338 7),Z4018,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1008,Z1868,Z2689⟩,⟨Z522,Z1209,Z2158,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z733 71),Z1428,(R u37 Z2290 37),Z3259⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3753,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,Z1724,(R u121 Z2525 121)⟩,⟨⟨Z387,(R (R Z4048 u62 62) u126 126),Z387,Z387⟩,Z1056,(R u37 Z1913 37),Z2772⟩,⟨(R (R Z569 u28 28) u140 140),(R u57 Z1244 57),Z2217,(R u121 Z2945 121)⟩,⟨Z777,(R u94 Z1478 94),Z2356,Z3324⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3940,(R Z162 u3 3),(R Z162 u3 3)⟩,Z935,Z1758,Z2593⟩,⟨⟨Z456,(R (R Z4077 u62 62) u126 126),Z456,Z456⟩,(R u94 Z1122 94),(R (R Z2035 u39 39) u56 56),(R u120 Z2834 120)⟩,⟨Z595,Z1282,(R u60 Z2233 60),(R u121 Z3036 121)⟩,⟨Z802,Z1556,Z2401,Z3412⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3991,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z970,Z1825,Z2651⟩,⟨⟨(R u78 Z483 78),Z4141,(R u78 Z483 78),(R u78 Z483 78)⟩,(R u71 Z1169 71),(R u57 Z2083 57),(R u120 Z2906 120)⟩,⟨(R u94 (R u78 Z690 78) 94),Z1378,Z2258,(R u121 Z3150 121)⟩,⟨(R u65 Z853 65),Z1582,Z2437,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,Z889,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2485⟩,⟨⟨(R u7 Z342 7),Z4026,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1019,(R u37 Z1876 37),(R u37 Z2710 37)⟩,⟨Z529,(R u120 Z1217 120),Z2167,(R u121 Z2933 121)⟩,⟨(R u71 Z742 71),(R Z1442 u124 124),(R u101 Z2310 101),Z3263⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,Z910,Z1729,Z2551⟩,⟨⟨(R u1 Z398 1),Z4057,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1070 u69 69),(R u101 Z1933 101),(R u120 Z2783 120)⟩,⟨Z573,(R u57 Z1251 57),Z2221,(R (R Z2998 u124 124) u126 126)⟩,⟨(R u78 Z787 78),(R u94 Z1528 94),(R u78 Z2368 78),Z3351⟩⟩,⟨⟨⟨Z179,Z3951,Z179,Z179⟩,Z945,Z1765,(R Z2616 u179 179)⟩,⟨⟨(R u78 Z467 78),Z4107,(R u78 Z467 78),(R u78 Z467 78)⟩,(R u7 Z1137 7),(R u120 Z2053 120),(R u120 Z2841 120)⟩,⟨Z599,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u60 Z2237 60),(R u121 Z3040 121)⟩,⟨(R u1 Z814 1),Z1560,Z2409,Z3427⟩⟩,⟨⟨⟨(R u78 Z288 78),(R (R Z3997 u62 62) u126 126),(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R Z991 u28 28) u148 148),(R Z1843 u164 164),(R u60 Z2661 60)⟩,⟨⟨Z493,Z4147,Z493,Z493⟩,(R u71 Z1175 71),(R u121 Z2100 121),(R u120 Z2910 120)⟩,⟨(R u78 Z696 78),Z1387,Z2267,Z3231⟩,⟨Z866,Z1586,(R (R Z2458 u64 64) u176 176),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3690,(R u1 Z37 1),(R u1 Z37 1)⟩,Z895,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z361 71),Z4033,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1028,(R u101 Z1892 101),(R Z2722 u181 181)⟩,⟨(R Z540 u67 67),(R u120 Z1224 120),Z2183,(R u121 Z2937 121)⟩,⟨(R u71 Z749 71),(R (R Z1468 u30 30) u157 157),(R u101 Z2320 101),(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z87,Z3820,Z87,Z87⟩,Z916,Z1749,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u65 Z424 65),(R (R Z4063 u62 62) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1077,(R u101 Z1938 101),(R u120 Z2795 120)⟩,⟨Z579,(R u121 Z1268 121),Z2225,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z794,(R u94 (R u78 Z1534 78) 94),Z2383,Z3373⟩⟩,⟨⟨⟨Z183,Z3959,Z183,Z183⟩,Z952,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2642⟩,⟨⟨(R u78 Z473 78),Z4113,(R u78 Z473 78),(R u78 Z473 78)⟩,(R u7 Z1145 7),(R u120 Z2057 120),(R Z2858 u103 103)⟩,⟨(R u78 Z629 78),Z1353,Z2241,(R u57 Z3117 57)⟩,⟨(R u1 Z828 1),Z1565,Z2415,Z3446⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4002,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z996 u28 28) u148 148),Z1848,(R u120 Z2674 120)⟩,⟨⟨Z500,Z4153,Z500,Z500⟩,Z1184,(R Z2112 u97 97),(R u57 Z2921 57)⟩,⟨(R u7 Z707 7),Z1391,(R Z2274 u124 124),(R (R Z3235 u64 64) u191 191)⟩,⟨Z873,Z1591,Z2464,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3743,(R u1 Z43 1),(R u1 Z43 1)⟩,Z902,Z1641,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z368 71),Z4041,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1049 u5 5),(R u37 Z1906 37),(R u101 Z2742 101)⟩,⟨Z547,(R u120 Z1228 120),(R Z2194 u171 171),(R u121 Z2941 121)⟩,⟨Z764,(R (R Z1472 u30 30) u157 157),Z2330,Z3319⟩⟩,⟨⟨⟨Z158,Z3825,Z158,Z158⟩,Z922,Z1754,Z2589⟩,⟨⟨Z444,Z4071,Z444,Z444⟩,(R (R Z1098 u30 30) u150 150),Z2022,Z2824⟩,⟨Z589,(R u121 Z1276 121),(R u60 Z2229 60),(R u57 Z3012 57)⟩,⟨(R u78 Z798 78),(R (R u94 Z1548 94) u126 126),Z2389,Z3385⟩⟩,⟨⟨⟨Z187,Z3983,Z187,Z187⟩,Z961,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2646⟩,⟨⟨(R u78 Z479 78),Z4135,(R u78 Z479 78),(R u78 Z479 78)⟩,(R u71 Z1158 71),(R u57 Z2070 57),(R u120 Z2891 120)⟩,⟨Z637,(R (R Z1363 u28 28) u155 155),Z2251,(R u121 Z3142 121)⟩,⟨(R u65 Z845 65),Z1571,Z2424,Z3489⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4011,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1001,Z1861,(R u120 Z2680 120)⟩,⟨⟨(R Z514 u3 3),Z4161,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1196,(R (R Z2140 u58 58) u170 170),(R u57 Z2925 57)⟩,⟨(R u7 Z719 7),Z1422,(R u37 Z2281 37),Z3251⟩,⟨Z878,Z1597,Z2472,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,Z883,Z1606,Z2482⟩,⟨⟨(R u7 Z339 7),Z4019,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1012,Z1869,(R u120 Z2692 120)⟩,⟨Z523,(R u120 Z1212 120),Z2164,(R u121 Z2930 121)⟩,⟨(R u71 Z736 71),Z1432,(R u37 Z2291 37),Z3260⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,Z907,Z1726,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z389 1),Z4050,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1058,(R u37 Z1914 37),(R (R Z2774 u56 56) u62 62)⟩,⟨(R (R Z570 u28 28) u140 140),(R u57 Z1245 57),Z2218,(R u121 Z2980 121)⟩,⟨Z778,(R u94 Z1479 94),(R u78 Z2359 78),Z3325⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3942,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z938 u3 3),(R Z1760 u97 97),Z2594⟩,⟨⟨Z460,Z4078,Z460,Z460⟩,Z1125,(R u120 Z2049 120),(R u120 Z2836 120)⟩,⟨Z596,Z1288,Z2234,(R u121 Z3037 121)⟩,⟨Z803,Z1557,(R Z2404 u39 39),Z3413⟩⟩,⟨⟨⟨(R u78 Z284 78),Z3992,(R u78 Z284 78),(R u78 Z284 78)⟩,Z971,Z1831,(R u60 Z2655 60)⟩,⟨⟨(R u78 Z484 78),Z4142,(R u78 Z484 78),(R u78 Z484 78)⟩,(R u71 Z1171 71),(R Z2086 u33 33),(R u120 Z2907 120)⟩,⟨(R u94 (R u78 Z692 78) 94),Z1381,Z2260,Z3211⟩,⟨Z859,Z1583,Z2439,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2486⟩,⟨⟨(R u7 Z343 7),Z4027,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1020,(R u37 Z1885 37),(R u37 Z2712 37)⟩,⟨Z531,Z1220,Z2168,(R u121 Z2934 121)⟩,⟨(R u71 Z745 71),(R Z1444 u124 124),(R u101 Z2313 101),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,Z911,Z1732,Z2557⟩,⟨⟨(R u1 Z401 1),Z4058,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1072 u69 69),(R u101 Z1934 101),Z2786⟩,⟨Z574,(R u57 Z1253 57),Z2222,Z2999⟩,⟨(R u78 Z788 78),(R u94 (R u78 Z1529 78) 94),(R u78 Z2370 78),Z3352⟩⟩,⟨⟨⟨Z180,Z3952,Z180,Z180⟩,Z947,Z1773,(R Z2618 u179 179)⟩,⟨⟨Z469,Z4108,Z469,Z469⟩,(R u7 Z1139 7),(R u120 Z2054 120),Z2843⟩,⟨(R (R Z621 u5 5) u14 14),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2238,(R u121 Z3041 121)⟩,⟨(R u1 Z817 1),Z1562,Z2411,Z3430⟩⟩,⟨⟨⟨(R u78 Z291 78),Z3998,(R u78 Z291 78),(R u78 Z291 78)⟩,(R (R Z992 u28 28) u148 148),(R Z1844 u164 164),(R u60 Z2662 60)⟩,⟨⟨Z496,Z4148,Z496,Z496⟩,Z1177,(R u121 Z2102 121),(R u120 Z2911 120)⟩,⟨(R u94 (R u78 Z697 78) 94),Z1388,(R Z2270 u124 124),(R (R Z3232 u64 64) u191 191)⟩,⟨Z868,Z1588,(R (R Z2460 u64 64) u176 176),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,(R u94 Z1634 94),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z365 71),Z4034,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1032,(R u101 Z1901 101),(R u101 Z2729 101)⟩,⟨(R Z541 u67 67),Z1225,Z2188,(R u121 Z2938 121)⟩,⟨(R u71 Z751 71),(R (R Z1469 u30 30) u157 157),(R u101 Z2322 101),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,Z917,Z1750,Z2583⟩,⟨⟨Z436,Z4064,Z436,Z436⟩,Z1080,(R u101 Z1939 101),Z2798⟩,⟨Z581,(R u121 Z1270 121),(R u60 Z2226 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u78 Z795 78),(R u94 (R u78 Z1538 78) 94),Z2385,Z3375⟩⟩,⟨⟨⟨Z184,Z3980,Z184,Z184⟩,Z954,Z1799,Z2643⟩,⟨⟨Z476,Z4132,Z476,Z476⟩,(R u7 Z1146 7),(R Z2059 u103 103),(R u120 Z2887 120)⟩,⟨(R u78 Z631 78),Z1355,(R u60 Z2242 60),(R u57 Z3118 57)⟩,⟨(R u1 Z830 1),Z1566,Z2418,Z3469⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4008,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z997,Z1851,Z2676⟩,⟨⟨Z503,(R (R Z4156 u62 62) u126 126),Z503,Z503⟩,Z1187,Z2117,(R u57 Z2922 57)⟩,⟨(R u7 Z710 7),Z1392,(R Z2275 u124 124),(R (R Z3236 u64 64) u191 191)⟩,⟨Z875,Z1592,Z2465,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3745,(R u1 Z44 1),(R u1 Z44 1)⟩,Z903,(R u94 Z1647 94),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z369 71),Z4042,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1050,(R u37 Z1907 37),Z2748⟩,⟨Z548,Z1235,(R Z2195 u171 171),(R u121 Z2942 121)⟩,⟨Z768,(R Z1473 u157 157),Z2340,Z3321⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,Z924,Z1755,Z2590⟩,⟨⟨Z450,Z4072,Z450,Z450⟩,(R (R Z1100 u30 30) u150 150),Z2026,(R (R Z2829 u39 39) u56 56)⟩,⟨Z591,(R u121 Z1277 121),Z2230,(R u57 Z3013 57)⟩,⟨(R u78 Z799 78),Z1553,Z2392,Z3386⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3984,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z964 u67 67),Z1818,Z2647⟩,⟨⟨Z480,(R (R Z4138 u62 62) u126 126),Z480,Z480⟩,(R u71 Z1161 71),(R u57 Z2074 57),(R u120 Z2893 120)⟩,⟨Z638,(R (R Z1364 u28 28) u155 155),Z2253,(R u121 Z3143 121)⟩,⟨(R u65 Z847 65),Z1579,(R Z2432 u103 103),Z3495⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z4015 u62 62) u126 126),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1002,Z1865,Z2683⟩,⟨⟨(R Z515 u3 3),(R (R Z4167 u62 62) u126 126),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1199,(R (R Z2141 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨(R u7 Z722 7),Z1423,(R u37 Z2284 37),Z3253⟩,⟨Z879,Z1598,Z2475,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3661,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z884,Z1614,Z2483⟩,⟨⟨(R u7 Z340 7),Z4022,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1017,Z1870,(R Z2697 u124 124)⟩,⟨Z525,Z1213,Z2165,(R u121 Z2931 121)⟩,⟨(R u71 Z739 71),Z1434,(R u101 Z2304 101),Z3261⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,Z908,Z1727,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z392 1),Z4053,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1064,(R u37 Z1915 37),(R (R Z2777 u56 56) u62 62)⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 Z1248 57),Z2219,(R u121 Z2981 121)⟩,⟨(R Z780 u14 14),Z1499,(R u78 Z2362 78),Z3327⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3943,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z940 u3 3),(R Z1761 u97 97),Z2613⟩,⟨⟨(R Z461 u14 14),Z4105,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u7 Z1132 7),(R u120 Z2051 120),(R u120 Z2837 120)⟩,⟨Z597,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u60 Z2235 60),(R u121 Z3038 121)⟩,⟨Z804,Z1558,(R Z2406 u39 39),Z3424⟩⟩,⟨⟨⟨Z286,Z3993,Z286,Z286⟩,Z973,(R Z1839 u164 164),(R u60 Z2656 60)⟩,⟨⟨(R u78 Z485 78),(R (R Z4145 u62 62) u126 126),(R u78 Z485 78),(R u78 Z485 78)⟩,(R u71 Z1172 71),(R u121 Z2093 121),(R u120 Z2908 120)⟩,⟨(R u94 (R u78 Z694 78) 94),Z1384,Z2262,Z3225⟩,⟨Z864,Z1584,Z2444,Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3670,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z892,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2487⟩,⟨⟨(R u7 Z344 7),Z4028,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1021,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2714 37)⟩,⟨Z535,(R u120 Z1221 120),Z2169,(R u121 Z2935 121)⟩,⟨(R u71 Z746 71),(R Z1446 u124 124),(R u101 Z2316 101),(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,Z912,(R Z1734 u33 33),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z402 1),Z4059,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1073 u69 69),(R u101 Z1936 101),(R u120 Z2791 120)⟩,⟨Z577,(R u57 Z1254 57),Z2223,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z790,(R u94 Z1531 94),(R u78 Z2373 78),Z3353⟩⟩,⟨⟨⟨Z181,Z3954,Z181,Z181⟩,Z948,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2619 u179 179)⟩,⟨⟨Z470,Z4109,Z470,Z470⟩,(R u7 Z1141 7),Z2055,Z2847⟩,⟨(R u78 Z626 78),Z1338,(R u60 Z2239 60),Z3105⟩,⟨(R u1 Z823 1),Z1563,Z2412,Z3443⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3999,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z994 u28 28) u148 148),Z1846,Z2663⟩,⟨⟨Z497,(R (R Z4151 u62 62) u126 126),Z497,Z497⟩,Z1182,(R u121 Z2106 121),(R u57 Z2919 57)⟩,⟨(R u94 (R u78 Z698 78) 94),Z1389,(R Z2272 u124 124),(R (R Z3233 u64 64) u191 191)⟩,⟨Z869,Z1589,(R (R Z2461 u64 64) u176 176),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3704,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,(R u94 Z1636 94),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z366 71),Z4035,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1041,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2732 101)⟩,⟨(R Z545 u67 67),(R u120 Z1226 120),(R Z2191 u171 171),(R u121 Z2939 121)⟩,⟨Z754,(R (R Z1470 u30 30) u157 157),Z2325,Z3317⟩⟩,⟨⟨⟨Z155,Z3823,Z155,Z155⟩,Z919,Z1752,Z2586⟩,⟨⟨Z440,Z4067,Z440,Z440⟩,Z1089,Z1957,Z2806⟩,⟨Z586,(R u121 Z1271 121),Z2227,(R u57 Z3010 57)⟩,⟨(R u78 Z796 78),(R u94 (R u78 Z1540 78) 94),Z2386,Z3382⟩⟩,⟨⟨⟨Z185,Z3981,Z185,Z185⟩,Z956,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2644⟩,⟨⟨(R u78 Z477 78),Z4133,(R u78 Z477 78),(R u78 Z477 78)⟩,(R u7 Z1148 7),Z2064,(R u120 Z2888 120)⟩,⟨(R u78 Z632 78),Z1358,(R u60 Z2243 60),(R u57 Z3123 57)⟩,⟨(R u65 Z840 65),Z1568,Z2420,Z3472⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4009,(R u71 Z320 71),(R u71 Z320 71)⟩,Z999,Z1853,Z2677⟩,⟨⟨Z509,Z4157,Z509,Z509⟩,Z1193,Z2126,(R u57 Z2923 57)⟩,⟨(R u7 Z713 7),Z1393,Z2276,Z3240⟩,⟨Z876,Z1594,Z2466,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3746,(R u1 Z45 1),(R u1 Z45 1)⟩,Z904,Z1657,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z370 71),Z4043,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1053,(R u37 Z1910 37),Z2753⟩,⟨Z551,(R u57 Z1239 57),Z2201,(R u121 Z2943 121)⟩,⟨Z775,(R u94 Z1474 94),(R (R Z2353 u14 14) u62 62),Z3322⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,Z926,Z1756,Z2591⟩,⟨⟨Z454,Z4073,Z454,Z454⟩,(R (R Z1102 u30 30) u150 150),Z2029,(R (R Z2830 u39 39) u56 56)⟩,⟨Z593,(R u121 Z1279 121),(R u60 Z2231 60),(R u57 Z3014 57)⟩,⟨(R u78 Z800 78),Z1554,Z2394,Z3388⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3987,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z966 u67 67),Z1819,(R u60 Z2649 60)⟩,⟨⟨Z481,Z4139,Z481,Z481⟩,(R u71 Z1163 71),(R u57 Z2076 57),(R u120 Z2894 120)⟩,⟨(R Z651 u69 69),(R (R Z1365 u28 28) u155 155),Z2254,(R u121 Z3144 121)⟩,⟨(R u65 Z849 65),Z1580,(R Z2434 u103 103),Z3500⟩⟩,⟨⟨⟨Z334,Z4016,Z334,Z334⟩,Z1004,Z1866,(R u120 Z2685 120)⟩,⟨(R Z519 u3 3),(R Z1205 u56 56),(R (R Z2143 u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R u7 Z723 7),Z1425,(R u37 Z2285 37),Z3257⟩,⟨Z880,Z1600,Z2477,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,Z887,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2484⟩,⟨⟨(R u7 Z341 7),Z4025,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1018,(R u37 Z1875 37),(R u37 Z2703 37)⟩,⟨Z526,(R u120 Z1215 120),Z2166,(R u121 Z2932 121)⟩,⟨(R u71 Z740 71),Z1437,(R u101 Z2307 101),Z3262⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R u65 Z67 65),(R u65 Z67 65)⟩,Z909,Z1728,Z2541⟩,⟨⟨(R u1 Z396 1),Z4056,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1067,(R u101 Z1932 101),(R u120 Z2780 120)⟩,⟨(R (R Z572 u28 28) u140 140),(R u57 Z1250 57),Z2220,(R u121 Z2982 121)⟩,⟨(R u78 Z785 78),(R u94 Z1527 94),Z2366,Z3328⟩⟩,⟨⟨⟨Z178,Z3948,Z178,Z178⟩,(R Z943 u3 3),(R Z1763 u97 97),(R Z2615 u179 179)⟩,⟨⟨(R Z462 u14 14),Z4106,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u7 Z1135 7),Z2052,(R u120 Z2839 120)⟩,⟨Z598,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2236,(R u121 Z3039 121)⟩,⟨Z811,Z1559,(R Z2408 u39 39),Z3425⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3994,(R u78 Z287 78),(R u78 Z287 78)⟩,Z982,(R Z1842 u164 164),Z2657⟩,⟨⟨Z486,Z4146,Z486,Z486⟩,(R u71 Z1174 71),(R u121 Z2096 121),(R u120 Z2909 120)⟩,⟨(R u94 (R u78 Z695 78) 94),Z1386,Z2264,Z3226⟩,⟨Z865,Z1585,(R (R Z2456 u64 64) u176 176),Z3519⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,Z894,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2488⟩,⟨⟨(R Z360 u136 136),(R (R Z4032 u62 62) u126 126),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1022,(R u101 Z1891 101),(R u37 Z2716 37)⟩,⟨Z538,(R u120 Z1223 120),Z2170,(R u121 Z2936 121)⟩,⟨(R u71 Z748 71),Z1447,(R u101 Z2317 101),Z3300⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,Z915,(R Z1735 u33 33),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u65 Z415 65),Z4060,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1076,(R u101 Z1937 101),(R u120 Z2792 120)⟩,⟨Z578,(R u121 Z1265 121),Z2224,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z791,(R u94 (R u78 Z1532 78) 94),Z2382,Z3372⟩⟩,⟨⟨⟨Z182,(R (R Z3958 u62 62) u126 126),Z182,Z182⟩,Z950,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2641⟩,⟨⟨(R u78 Z472 78),(R (R Z4112 u62 62) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,(R u7 Z1143 7),(R u120 Z2056 120),Z2850⟩,⟨(R u78 Z628 78),Z1341,(R u60 Z2240 60),(R u57 Z3116 57)⟩,⟨(R u1 Z825 1),Z1564,Z2414,Z3445⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4000,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z995 u28 28) u148 148),Z1847,(R u60 Z2667 60)⟩,⟨⟨Z499,Z4152,Z499,Z499⟩,Z1183,(R u121 Z2109 121),(R u57 Z2920 57)⟩,⟨(R u78 Z700 78),Z1390,(R Z2273 u124 124),(R (R Z3234 u64 64) u191 191)⟩,⟨Z871,Z1590,Z2463,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3742,(R u1 Z41 1),(R u1 Z41 1)⟩,Z901,Z1639,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z367 71),Z4038,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1046 u5 5),Z1905,(R u101 Z2734 101)⟩,⟨Z546,(R u120 Z1227 120),(R Z2193 u171 171),(R u121 Z2940 121)⟩,⟨Z758,(R (R Z1471 u30 30) u157 157),Z2329,Z3318⟩⟩,⟨⟨⟨Z157,Z3824,Z157,Z157⟩,Z921,Z1753,Z2588⟩,⟨⟨Z443,Z4070,Z443,Z443⟩,(R (R Z1097 u30 30) u150 150),Z2011,Z2817⟩,⟨Z587,(R u121 Z1274 121),Z2228,(R u57 Z3011 57)⟩,⟨(R u78 Z797 78),(R u94 (R u78 Z1543 78) 94),Z2388,Z3384⟩⟩,⟨⟨⟨Z186,Z3982,Z186,Z186⟩,Z958,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2645⟩,⟨⟨(R u78 Z478 78),Z4134,(R u78 Z478 78),(R u78 Z478 78)⟩,(R u7 Z1149 7),(R u57 Z2067 57),(R u120 Z2890 120)⟩,⟨(R u78 Z635 78),(R (R Z1362 u28 28) u155 155),Z2250,(R u57 Z3124 57)⟩,⟨(R u65 Z843 65),Z1569,Z2421,Z3488⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4010,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1000,Z1854,(R u120 Z2679 120)⟩,⟨⟨Z512,(R (R Z4160 u62 62) u126 126),Z512,Z512⟩,Z1194,(R (R Z2138 u58 58) u170 170),(R u57 Z2924 57)⟩,⟨(R u7 Z714 7),Z1421,(R u37 Z2278 37),Z3241⟩,⟨Z877,Z1595,Z2468,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3752,(R u65 Z62 65),(R u65 Z62 65)⟩,Z905,Z1712,(R u121 Z2523 121)⟩,⟨⟨Z386,Z4045,Z386,Z386⟩,Z1054,(R u37 Z1911 37),Z2760⟩,⟨Z557,(R u57 Z1242 57),Z2203,(R u121 Z2944 121)⟩,⟨Z776,(R u94 Z1475 94),(R (R Z2354 u14 14) u62 62),Z3323⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,Z932,Z1757,Z2592⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,(R u94 Z1113 94),(R (R Z2034 u39 39) u56 56),(R u120 Z2833 120)⟩,⟨Z594,(R u121 Z1280 121),Z2232,(R u57 Z3015 57)⟩,⟨Z801,Z1555,Z2395,Z3390⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3990,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z969 u67 67),Z1822,Z2650⟩,⟨⟨Z482,Z4140,Z482,Z482⟩,(R u71 Z1167 71),(R u57 Z2080 57),(R u120 Z2895 120)⟩,⟨(R u94 (R u78 Z681 78) 94),(R (R Z1366 u28 28) u155 155),Z2256,(R u121 Z3149 121)⟩,⟨(R u65 Z851 65),Z1581,Z2435,Z3501⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4017,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1005,Z1867,(R u120 Z2686 120)⟩,⟨Z520,(R Z1206 u56 56),Z2145,(R u57 Z2928 57)⟩,⟨(R u7 Z725 7),Z1426,(R u37 Z2287 37),Z3258⟩,⟨Z881,Z1603,Z2478,Z3645⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
