import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2446918 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107536496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 1695949) (lf 139104127590605)) (node (node (lf 918820095555379332) (lf 17047249022) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204227498147) (lf 972894631594852500) (lf 16577650871)) (node (lf 117110136283283) (lf 270246767524986900) (lf 1826911) (lf 3227943)) (node (lf 33537319477269) (lf 17114259615) (lf 9076870068535266394310) (lf 11543969816))) (node (node (node (lf 4630814725) (lf 138550545711156) (lf 4630814725) (lf 4630814725)) (lf 125905424130181) (lf 13758931085) (lf 140203773485287)) (node (node (lf 1187857) (lf 15302516836) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 48934106603593) (lf 16846119099)) (node (lf 7822230220957885309060) (lf 9076626847213796245654) (lf 9371950412022486253726) (lf 3293515)) (node (lf 1319071) (lf 55530505183301) (lf 7584161893) (lf 139648178307096))) (node (node (node (lf 1237127) (lf 12482797626) (lf 1237127) (lf 1237127)) (lf 96218610196643) (lf 132506252353741) (lf 974899)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 6510288921) (lf 17114718431)) (node (lf 7896026205551489900678) (lf 12416639129) (lf 15504023779) (lf 10470088732)) (node (lf 123705863954589) (lf 125908377182341) (lf 128108474212521) (lf 138548935098396))) (node (node (node (lf 110512261111941) (lf 1597519) (lf 110512261111941) (lf 110512261111941)) (lf 3837174995301750308872) (lf 14295916691) (lf 1859763)) (node (node (lf 29139004465171) (lf 138553901154406) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 14967070931) (lf 3350935)) (node (lf 7969822190145161576596) (lf 68723570860061) (lf 130307497435301) (lf 14362001415)) (node (lf 2886000675) (lf 3837319128084159971336) (lf 68727060930661) (lf 131952670539816)))) (node (node (node (node (lf 1597573) (lf 102266661453876) (lf 1597573) (lf 1597573)) (lf 10773348927598900822020) (lf 1925327) (lf 9298226494919463764140)) (node (node (lf 647215) (lf 123158724870216) (lf 647215) (lf 647215)) (lf 1053944579064430763) (lf 4353854988144777773126) (lf 8389615707)) (node (lf 99516071190661) (lf 101167217918116) (lf 105784551419033653416149022) (lf 3211569)) (node (lf 86322065875085) (lf 12349472928) (lf 9076870068535266164902) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 778319) (lf 9372022478413690945710)) (node (node (lf 3288604689) (lf 16107823216) (lf 3288604689) (lf 3288604689)) (lf 1433771) (lf 53332287348761) (lf 8389500989)) (node (lf 30238650343447) (lf 3825655861) (lf 123709958062288) (lf 3244381)) (node (lf 14966579355) (lf 55531042086981) (lf 57731139051561) (lf 100066027552796))) (node (node (node (lf 22541129293829) (lf 13893058618) (lf 22541129293829) (lf 22541129293829)) (lf 127005875314855) (lf 132505178546321) (lf 811091)) (node (node (lf 3025491222364862709779) (lf 138552827412566) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030833321) (lf 119311441764505) (lf 1040481)) (node (lf 13745439023113) (lf 101716973658265) (lf 15504007331) (lf 12080701492)) (node (lf 88521223381137) (lf 1630279) (lf 1080992018976014504) (lf 100066832859176))) (node (node (node (lf 110512261243017) (lf 14362894422) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160359) (lf 1744981) (lf 1040503)) (node (node (lf 29139004497941) (lf 139654889193596) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 16846119067) (lf 3162383)) (node (lf 1269787) (lf 1532087) (lf 1044961022799544484) (lf 15301640199)) (node (lf 12013838499) (lf 119310502109321) (lf 132507057873125) (lf 12215222326)))) (node (node (node (node (lf 1597587) (lf 12080242740) (lf 1597587) (lf 1597587)) (lf 99517413499043) (lf 7315529805) (lf 62129856897071)) (node (node (lf 1433745) (lf 139651399532616) (lf 1433745) (lf 1433745)) (lf 8707655931444491223180) (lf 122610110881991) (lf 17114833147)) (node (lf 117108525670533) (lf 101167217803412) (lf 140202833862875) (lf 3178821)) (node (lf 87971467575436) (lf 680003) (lf 7047274597) (lf 13892780056))) (node (node (node (lf 11074183301) (lf 116560447045686) (lf 11074183301) (lf 11074183301)) (lf 30239321546787) (lf 1827023) (lf 1085498367919587536)) (node (node (lf 10805715085) (lf 17047347326) (lf 10805715085) (lf 10805715085)) (lf 1958063) (lf 53332287332425) (lf 16980590828)) (node (lf 84023517546408279781031942) (lf 31339638497305) (lf 1013431976446263456) (lf 3309933)) (node (lf 1318945) (lf 97926681115943859833552900) (lf 132506789404901) (lf 10469629980))) (node (node (node (lf 22541666230281) (lf 125356808634426) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 1728595) (lf 2056439)) (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (lf 11879653521) (lf 123709622493385) (lf 925793)) (node (lf 3246879176145877778440) (lf 67624059232299) (lf 55531981545509) (lf 1105987)) (node (lf 123705863938193) (lf 98531217821735768159698950) (lf 7449960547) (lf 109962437656616))) (node (node (node (lf 7379454317793297612932) (lf 15302418532) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560118005452542083208) (lf 414379549934633028) (lf 8523800631)) (node (lf 46732801155093) (lf 12148170899) (lf 51133398294557) (lf 3293455)) (node (lf 120407060603027) (lf 1499311) (lf 4353927054535982596166) (lf 16107044871)) (node (lf 12013887651) (lf 8560262138234951729288) (lf 130307900350637) (lf 13423181896)))) (node (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 14027432133) (lf 132507192090799)) (node (node (lf 1433759) (lf 14362992726) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 9076770979996205891734) (lf 17114816747)) (node (lf 7822122132367603810436) (lf 531455546046693414) (lf 140202833862815) (lf 3342663)) (node (lf 6375612447) (lf 1728707) (lf 62129454243881) (lf 125354526933016))) (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (lf 56628540153895) (lf 53331750363153) (lf 1085498367650955440)) (node (node (lf 14026940553) (lf 126458065109076) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 48933972287513) (lf 2072812)) (node (lf 118209782161559) (lf 12416639157) (lf 7181475939) (lf 3187075)) (node (lf 53328528777241) (lf 125908377215173) (lf 132506789404841) (lf 123155772080156))) (node (node (node (lf 79790579942186610048679940) (lf 139650460008506) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786647049) (lf 6107619411) (lf 2056419)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 977398781112287384) (lf 3227907)) (node (lf 119309428007061) (lf 12550758555) (lf 486445941139456036) (lf 1105999)) (node (lf 15100813465) (lf 8486466157489704943750) (lf 1941613) (lf 117659019165736))) (node (node (node (lf 95118293082253) (lf 16107724912) (lf 95118293082253) (lf 95118293082253)) (lf 1342130966160039970) (lf 117112149942421) (lf 17114783975)) (node (lf 99516071190675) (lf 12550824083) (lf 68725718556749) (lf 3277089)) (node (lf 981871590655615122) (lf 2089119) (lf 131407277777063) (lf 17046683655)) (node (lf 29139809902627) (lf 745549) (lf 132507057823917) (lf 14362706006))))) (node (node (node (node (node (lf 1106053) (lf 16912842876) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 1794253) (lf 139104127590573)) (node (node (lf 918828891648401540) (lf 13422420040) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167038635) (lf 117112082825364) (lf 1144050110474928310)) (node (lf 86321931657349) (lf 252230719546621972) (lf 53332690034775) (lf 3244331)) (node (lf 51131384569877) (lf 1144016572148727966) (lf 9076870068535266394278) (lf 98966247473176))) (node (node (node (lf 9463472261) (lf 139650057355316) (lf 9463472261) (lf 9463472261)) (lf 99517413499013) (lf 15906480269) (lf 140203773452463)) (node (node (lf 2214731785) (lf 15435874383) (lf 2214731785) (lf 2214731785)) (lf 1450159) (lf 5973401685) (lf 2072701)) (node (lf 1237015) (lf 1515577) (lf 1843297) (lf 3342667)) (node (lf 14966595743) (lf 55531042054213) (lf 62129454227497) (lf 92369446043676))) (node (node (node (lf 1368199) (lf 13087752250) (lf 1368199) (lf 1368199)) (lf 100616656707747) (lf 132505178579089) (lf 1007715)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 16174686383) (lf 5973286937) (lf 1148555360443678942)) (node (lf 7896026205551422750854) (lf 101717107875993) (lf 15772459235) (lf 11275395112)) (node (lf 10805829785) (lf 7822338331541218279556) (lf 132506789159081) (lf 139648446742556))) (node (node (node (lf 92919001391241) (lf 14227767363) (lf 92919001391241) (lf 92919001391241)) (lf 128104447402149) (lf 14698602707) (lf 1728691)) (node (node (lf 46731190509587) (lf 139653412798566) (lf 46731190509587) (lf 46731190509587)) (lf 3959873587) (lf 16846151899) (lf 3178761)) (node (lf 7969822186296669536392) (lf 68723570810909) (lf 1062977070778040516) (lf 14362402902)) (node (lf 3615787041520735256611) (lf 3837319128084159954952) (lf 62129722662989) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 12080144436) (lf 1204359) (lf 1204359)) (lf 95119098552483) (lf 1794243) (lf 1957999)) (node (node (lf 9961593105864873607174) (lf 126457259802696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 4353854988144777773078) (lf 8389615675)) (node (lf 117108257235077) (lf 101167217918100) (lf 105785658228184424664121374) (lf 3244337)) (node (lf 88521223348365) (lf 1597507) (lf 9076870067985174806694) (lf 13087473688))) (node (node (node (lf 10000375941) (lf 109963377180726) (lf 10000375941) (lf 10000375941)) (lf 8412490009117514285188) (lf 909391) (lf 1974385)) (node (node (lf 5436088337) (lf 16912449615) (lf 5436088337) (lf 5436088337)) (lf 16040452267) (lf 5973401673) (lf 8389369917)) (node (lf 47832447000599) (lf 31339772715033) (lf 1013431976446263456) (lf 3211615)) (node (lf 1302679) (lf 55531042021381) (lf 7584161865) (lf 102265050841116))) (node (node (node (lf 22541666164741) (lf 116560715481146) (lf 22541666164741) (lf 22541666164741)) (lf 127005875298467) (lf 132506252353681) (lf 811059)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 11879686289) (lf 123709622509769) (lf 1024113)) (node (lf 48929945346057) (lf 12416524441) (lf 15772442787) (lf 12214255623)) (node (lf 10805813401) (lf 56630687899719) (lf 7449976939) (lf 102265856147496))) (node (node (node (lf 6198790635083801870468) (lf 15033172035) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6789194545579406164104) (lf 51132995625029) (lf 974951)) (node (lf 46731190542357) (lf 12282405043) (lf 1126021967331868826) (lf 3211535)) (node (lf 87421711769747) (lf 1532079) (lf 1062975421309026468) (lf 15301927012)) (node (lf 15235063971) (lf 8560262142083443769540) (lf 139104396091627) (lf 12483657786)))) (node (node (node (node (lf 1597603) (lf 13893009460) (lf 1597603) (lf 1597603)) (lf 125905692565667) (lf 6241755205) (lf 110621361578709332567638062)) (node (node (lf 1695889) (lf 14227767375) (lf 1695889) (lf 1695889)) (lf 1062946280693907596) (lf 9076798002144061571270) (lf 16980599019)) (node (lf 117110136348821) (lf 1499191) (lf 123710025195679) (lf 3342661)) (node (lf 86321998758028) (lf 811075) (lf 57731273498697) (lf 116558433779736))) (node (node (node (lf 13221666949) (lf 117659958689846) (lf 13221666949) (lf 13221666949)) (lf 56627600613411) (lf 1958095) (lf 1085498367919587504)) (node (node (lf 14026940557) (lf 117661971955796) (lf 14026940557) (lf 14026940557)) (lf 1450033) (lf 6510288981) (lf 16980590828)) (node (lf 100615582834835) (lf 3825639465) (lf 123709555343520) (lf 3244399)) (node (lf 18144022470681) (lf 117111747322053) (lf 128108608659657) (lf 13892812828))) (node (node (node (lf 40133852274697) (lf 126456320278586) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 5839167571) (lf 2023651)) (node (node (lf 12013756563) (lf 138553498501216) (lf 12013756563) (lf 12013756563)) (lf 16174686377) (lf 123709622493337) (lf 3162371)) (node (lf 3246879176145877762056) (lf 549472143847866410) (lf 59930430971973) (lf 1597575)) (node (lf 15100813469) (lf 127008023060679) (lf 16040960235) (lf 11274936360))) (node (node (node (lf 1155085) (lf 15435874371) (lf 1155085) (lf 1155085)) (lf 8560118009301034123400) (lf 414379549934632980) (lf 7986798679)) (node (lf 46732801187861) (lf 12282388643) (lf 53332555767885) (lf 3326223)) (node (lf 120409073885339) (lf 1499295) (lf 4353927054535982596134) (lf 16107233392)) (node (lf 15235113123) (lf 8560262142083443769480) (lf 139104127639725) (lf 1409103)))) (node (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 15906513101) (lf 140203907735783)) (node (node (lf 1695903) (lf 15033172047) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 9076798002144061472918) (lf 17114816731)) (node (lf 7822230220957885309074) (lf 531455546046693398) (lf 140202699612375) (lf 3162443)) (node (lf 2080595991) (lf 1859779) (lf 7047274569) (lf 126454038577176))) (node (node (node (lf 319495) (lf 131953610063926) (lf 319495) (lf 319495)) (lf 56628540137507) (lf 62127843385361) (lf 1085497268139327664)) (node (node (lf 11879587985) (lf 131955623329876) (lf 11879587985) (lf 11879587985)) (lf 11879702701) (lf 5973385241) (lf 2089087)) (node (lf 100615985488019) (lf 101717107974313) (lf 6778806307) (lf 3219847)) (node (lf 53328528744465) (lf 117111478853765) (lf 128108608430249) (lf 125354795368476))) (node (node (node (lf 79791760605864921497911300) (lf 13422362691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3837174995301750325284) (lf 5839151123) (lf 2056403)) (node (node (lf 15944596496403) (lf 138553766936676) (lf 15944596496403) (lf 15944596496403)) (lf 3691421747) (lf 1008925627905540248) (lf 3252619)) (node (lf 119309428007049) (lf 1126002723126591642) (lf 468429893160960036) (lf 1695879)) (node (lf 15100813457) (lf 1646665) (lf 62129722712165) (lf 123156577386536))) (node (node (node (lf 112711552868493) (lf 16912449603) (lf 112711552868493) (lf 112711552868493)) (lf 96218878664867) (lf 119311307415701) (lf 17114783959)) (node (lf 117108257235091) (lf 1482805) (lf 51132995575837) (lf 3178789)) (node (lf 981886983952621714) (lf 12550856879) (lf 128108608413863) (lf 17046757502)) (node (lf 55528088969251) (lf 745551) (lf 139104396091597) (lf 15033794656))))) (node (node (node (node (node (lf 1204357) (lf 17047060606) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 1925325) (lf 130307497500845)) (node (node (lf 647185) (lf 116561655005256) (lf 647185) (lf 647185)) (lf 129205167022243) (lf 118761551593620) (lf 8523849851)) (node (lf 99516339658901) (lf 270246767524872212) (lf 53332690001951) (lf 3309867)) (node (lf 3394471143134332141588) (lf 1515697) (lf 8781695141208057757862) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 102266795671606) (lf 10000343173) (lf 10000343173)) (lf 125906229502117) (lf 663631) (lf 8855513644349823500462)) (node (node (lf 3288473609) (lf 15436734566) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 48934106603545) (lf 68727732019293)) (node (lf 30238247673875) (lf 31339772813353) (lf 3579091739248066953248) (lf 3178833)) (node (lf 10671579287) (lf 46734143692805) (lf 7047258185) (lf 11544002588))) (node (node (node (lf 1630343) (lf 109963645616186) (lf 1630343) (lf 1630343)) (lf 127004935774371) (lf 132506252353737) (lf 1007699)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 11879686313) (lf 123709622509781) (lf 1040509)) (node (lf 1253401) (lf 12416622761) (lf 15369789603) (lf 1409031)) (node (lf 123705863954585) (lf 8412634141899923931268) (lf 1049465172316979368) (lf 11544100904))) (node (node (node (lf 110511187435657) (lf 14228676692) (lf 110511187435657) (lf 110511187435657)) (lf 101716705222823) (lf 14430134419) (lf 1126035161941164210)) (node (node (lf 46732801122323) (lf 138554572243056) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 14967070875) (lf 3211529)) (node (lf 7969822190145161576584) (lf 1423171021246464028) (lf 1062977070778040484) (lf 15033171975)) (node (lf 11208532131) (lf 114912455598217) (lf 68726792429645) (lf 139649252048936)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 99517145063587) (lf 1925339) (lf 62129856929895)) (node (node (lf 1187975) (lf 131954818023496) (lf 1187975) (lf 1187975)) (lf 792728653582860428) (lf 4353827965996922093590) (lf 8523833451)) (node (lf 117110136316053) (lf 828761849185206420) (lf 105785658223678075989245982) (lf 3244349)) (node (lf 720662262378037388) (lf 565315) (lf 1908841) (lf 109961363914776))) (node (node (node (lf 11074117765) (lf 12214460470) (lf 11074117765) (lf 11074117765)) (lf 8412526037914533249156) (lf 1712335) (lf 4169459615997977296944)) (node (node (lf 5436219409) (lf 16913129596) (lf 5436219409) (lf 5436219409)) (lf 1433767) (lf 48934106505241) (lf 68726792364093)) (node (lf 47832446984211) (lf 3825655849) (lf 123709958062240) (lf 3244383)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 7584161833) (lf 13087506460))) (node (node (node (lf 40133852209157) (lf 117660227125306) (lf 40133852209157) (lf 40133852209157)) (lf 6715398561535624495238) (lf 8265082710607389065360) (lf 679987)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 16174686381) (lf 123709622509721) (lf 1024097)) (node (lf 3246879176145877778452) (lf 833265998702641304) (lf 1876069) (lf 12214919222)) (node (lf 123705863938201) (lf 98530627489893313900199942) (lf 7315742819) (lf 11274838056))) (node (node (node (lf 7379382255801213173892) (lf 15033983072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123428) (lf 46734814781461) (lf 974935)) (node (lf 29138736029701) (lf 12550840499) (lf 53332555817045) (lf 3244303)) (node (lf 102815008792731) (lf 1532063) (lf 1062977070777794724) (lf 15435874311)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 132507057873069) (lf 1409091)))) (node (node (node (node (lf 873787397950718084) (lf 116560312827956) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436579) (lf 7315497029) (lf 132507192090855)) (node (node (lf 1302663) (lf 14228774996) (lf 1302663) (lf 1302663)) (lf 1062944631225090188) (lf 8191327264458147414166) (lf 16980599003)) (node (lf 117110136283269) (lf 30239992635415) (lf 140202833862871) (lf 3211591)) (node (lf 87971467526284) (lf 1614019) (lf 57731273498665) (lf 117657945423896))) (node (node (node (lf 13221798021) (lf 123157516910646) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 10805715081) (lf 123159530176596) (lf 10805715081) (lf 10805715081)) (lf 62125695639569) (lf 53332287332377) (lf 2072826)) (node (lf 118207768879251) (lf 3825639449) (lf 1859683) (lf 3285391)) (node (lf 53328528793625) (lf 125907840344261) (lf 128108608659625) (lf 116558702215196))) (node (node (node (lf 40134926016521) (lf 131953878499386) (lf 40134926016521) (lf 40134926016521)) (lf 22542605918217) (lf 6107603027) (lf 2023635)) (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (lf 132503030800529) (lf 119311307448473) (lf 3187075)) (node (lf 88520954929301) (lf 549472143847866394) (lf 59930162274341) (lf 13422878792)) (node (lf 10805780625) (lf 7896134315035445444742) (lf 15906726059) (lf 13892911144))) (node (node (node (lf 1207006482650996740) (lf 15436636262) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 8560118009301034107016) (lf 396363501956268052) (lf 7986798647)) (node (lf 46732801122309) (lf 12282388627) (lf 68725987057749) (lf 3277079)) (node (lf 120409073868947) (lf 2089143) (lf 4353900032388126785574) (lf 16912449543)) (node (lf 8338730055520019054755) (lf 8560262142083443753096) (lf 139104396091621) (lf 1695916)))) (node (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 99517145063557) (lf 14027432077) (lf 132507192058031)) (node (node (lf 1695919) (lf 15034081376) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 9076798001593970114710) (lf 17114816699)) (node (lf 7822230218758660702340) (lf 4353683833214512447510) (lf 122610245099679) (lf 3195211)) (node (lf 10805829787) (lf 1613893) (lf 7047274537) (lf 131951596797976))) (node (node (node (lf 581639) (lf 138550679928886) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 101553901350691461298487312) (lf 974947)) (node (node (lf 14027071633) (lf 138552693194836) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 6510288969) (lf 572024230805094494)) (node (lf 118209782145171) (lf 101717107974297) (lf 7181492323) (lf 10201653272)) (node (lf 10625756950164884652048) (lf 125907571875973) (lf 132506789388489) (lf 126454307012636))) (node (node (node (lf 92919001325701) (lf 13423370312) (lf 92919001325701) (lf 92919001325701)) (lf 3837174991453258285064) (lf 14430150867) (lf 2056371)) (node (node (lf 29138736029715) (lf 139653278580836) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 1794139) (lf 3293443)) (node (lf 6789122479188201341064) (lf 33539064504349) (lf 486445941139210276) (lf 14227767303)) (node (lf 1335331) (lf 3837319128084159971396) (lf 68727060930667) (lf 125355600674856))) (node (node (node (lf 95118293049477) (lf 16913031292) (lf 95118293049477) (lf 95118293049477)) (lf 102816082665643) (lf 118761551708356) (lf 16577781975)) (node (lf 99516339626131) (lf 33538661720085) (lf 68725718556701) (lf 3309861)) (node (lf 1286173) (lf 17114292407) (lf 131407143526599) (lf 85772107743256)) (node (lf 55528894275619) (lf 876623) (lf 139104396091565) (lf 15302230116))))) (node (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 10773132748219717271556) (lf 1794255) (lf 139104127393965)) (node (node (lf 647199) (lf 117661166649416) (lf 647199) (lf 647199)) (lf 1053937981860438178) (lf 1761367) (lf 8389615723)) (node (lf 117108525703317) (lf 101716973740181) (lf 69825364418591) (lf 3178801)) (node (lf 3394471143134332092428) (lf 1515681) (lf 9076843046387410583718) (lf 102264782405656))) (node (node (node (lf 11074084997) (lf 12214362166) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 647239) (lf 9372026984762365821102)) (node (node (lf 5435957257) (lf 16107044943) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 6510288983) (lf 8389501021)) (node (lf 47830433718291) (lf 31339772813337) (lf 123710025179345) (lf 3342673)) (node (lf 1302683) (lf 55530236715013) (lf 7047258153) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 12482895930) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 123709085524113) (lf 1007667)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 97318390276241) (lf 119311441764553) (lf 1040497)) (node (lf 18143619768341) (lf 12416622745) (lf 15772475619) (lf 1409159)) (node (lf 15100813471) (lf 8412670172895966150788) (lf 1080992019110232232) (lf 98967321215016))) (node (node (node (lf 110512261177481) (lf 14362001475) (lf 110512261177481) (lf 110512261177481)) (lf 97318121824393) (lf 14698569875) (lf 2023543)) (node (node (lf 15944596496389) (lf 139654083887216) (lf 15944596496389) (lf 15944596496389)) (lf 3691405331) (lf 14698569883) (lf 3178765)) (node (lf 7969822190145161560200) (lf 1423205656064114716) (lf 8707908163813707907236) (lf 15033491552)) (node (lf 11476967587) (lf 128107668906181) (lf 13429734148749317144652) (lf 12081004596)))) (node (node (node (node (lf 1335443) (lf 109963242962996) (lf 1335443) (lf 1335443)) (lf 125905424130211) (lf 1053962173398220994) (lf 69826572574823)) (node (node (lf 1302673) (lf 138551887888456) (lf 1302673) (lf 1302673)) (lf 1062946280693907620) (lf 4353854988144777674774) (lf 8523833403)) (node (lf 99516339626117) (lf 99517749035156) (lf 123710025195735) (lf 3350935)) (node (lf 87971467575444) (lf 581699) (lf 62129454243941) (lf 10201194520))) (node (node (node (lf 13221601413) (lf 13893025846) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 1695943) (lf 132507192107217)) (node (node (lf 9731940489) (lf 17046683727) (lf 9731940489) (lf 9731940489)) (lf 16040452263) (lf 5973401625) (lf 563017030879117372)) (node (lf 47832447049751) (lf 3825655833) (lf 123709957996704) (lf 3318163)) (node (lf 1826975) (lf 97926681079912863791333380) (lf 7047028777) (lf 109961632350236))) (node (node (node (lf 40134925950981) (lf 123157785346106) (lf 40134925950981) (lf 40134925950981)) (lf 8486322024707362447494) (lf 8855378520966094717072) (lf 549504032302579762)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 132503030833297) (lf 119311441666201) (lf 8389533793)) (node (lf 3246879172297385738248) (lf 1531963) (lf 59930162520133) (lf 12483354682)) (node (lf 10805813393) (lf 98531217785703672605851654) (lf 7315742763) (lf 13087604776))) (node (node (node (lf 7379454313395251101828) (lf 15301640259) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560081976655523119240) (lf 51132995510293) (lf 974903)) (node (lf 46730922074117) (lf 12148170915) (lf 68725718605909) (lf 3260687)) (node (lf 102814874558611) (lf 2089147) (lf 1892455) (lf 15436144742)) (node (lf 12013854883) (lf 8560226109437932765320) (lf 139104127639781) (lf 1597612)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 7315628109) (lf 140203907735787)) (node (node (lf 1433735) (lf 14362001487) (lf 1433735) (lf 1433735)) (lf 1062946280693858444) (lf 9076798002144061571222) (lf 16980598971)) (node (lf 6641530511650192507012) (lf 252231819058266134) (lf 123710025162911) (lf 3227975)) (node (lf 1302559) (lf 1630403) (lf 7584161895) (lf 123155503644696))) (node (node (node (lf 73735) (lf 125356540198966) (lf 73735) (lf 73735)) (lf 56628003282983) (lf 62128917192777) (lf 1085498367919390896)) (node (node (lf 11879456905) (lf 125358553464916) (lf 11879456905) (lf 11879456905)) (lf 1369155862660497424) (lf 5973385289) (lf 16980590828)) (node (lf 100615985504407) (lf 3825541145) (lf 6913040483) (lf 3252619)) (node (lf 18143888220177) (lf 112713432342661) (lf 132506789404873) (lf 117658213859356))) (node (node (node (lf 40134926082057) (lf 138550948364346) (lf 40134926082057) (lf 40134926082057)) (lf 31339370061861) (lf 5704933395) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686353) (lf 123709622395033) (lf 3195139)) (node (lf 88520954912905) (lf 549471593488007194) (lf 486445941139456068) (lf 647175)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 9224444023324234498218) (lf 116559507521576))) (node (node (node (lf 86321394720901) (lf 16107044931) (lf 86321394720901) (lf 86321394720901)) (lf 1400875) (lf 414379549934518292) (lf 7986667575)) (node (lf 86321931657363) (lf 12550824099) (lf 53332555767837) (lf 3178785)) (node (lf 837756402579759250) (lf 2089135) (lf 4353927054535982366758) (lf 16912539772)) (node (lf 1351717) (lf 647245) (lf 132507057823949) (lf 14228488276)))) (node (node (node (node (lf 4630683653) (lf 131953475846196) (lf 4630683653) (lf 4630683653)) (lf 125906229469349) (lf 15906480325) (lf 140203907735727)) (node (node (lf 927837191354318982) (lf 15301640271) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 1777753) (lf 16846250171)) (node (lf 7822230220957683957892) (lf 531455546046595094) (lf 8265145767599913156766) (lf 3244363)) (node (lf 10805829783) (lf 46734412161093) (lf 57731273269289) (lf 138548666662936))) (node (node (node (lf 1122439) (lf 139650191573046) (lf 1122439) (lf 1122439)) (lf 88859811084653856798556166) (lf 132505178579145) (lf 974931)) (node (node (lf 14027202705) (lf 139652204838996) (lf 14027202705) (lf 14027202705)) (lf 11879702697) (lf 53332287234073) (lf 17114816735)) (node (lf 6715326495144419672198) (lf 12416639145) (lf 6913024035) (lf 10469212167)) (node (lf 10805829789) (lf 125908377247941) (lf 132506789388457) (lf 131951865233436))) (node (node (node (lf 110511187370117) (lf 647235) (lf 110511187370117) (lf 110511187370117)) (lf 3837174995301750325256) (lf 14698586323) (lf 1859795)) (node (node (lf 46730922074131) (lf 131956831289446) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 6376104027) (lf 3326211)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 128108474179749) (lf 14228185172)) (node (lf 2617548835) (lf 3837319124235667931144) (lf 68726792478821) (lf 126455112319016))) (node (node (node (lf 112711552966797) (lf 17046683715) (lf 112711552966797) (lf 112711552966797)) (lf 102815948431523) (lf 118761551708308) (lf 16577781943)) (node (lf 117108525670547) (lf 270246767524986916) (lf 105181121531399715726917660) (lf 3211559)) (node (lf 51131384569883) (lf 17114259631) (lf 135805726941383) (lf 92369177608216)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 132507057627309) (lf 15436447846))))))
set_option maxRecDepth 524288 in
private def p2446918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112c31b4ab786de2ad6362880495670d8c1af87aa956303c44f34aaf869a0e22556ca7b08e12aae487884e9553186c31946f78dee022a553c4b70966222237bc6e90e721bda538c5f9043615b239ac091011e0e0a24dc74f14e2213224ac4950caa126a377c7350ddd28563348a14954b12cc25d8796954708043fe4a7d94fa11da550c2db12292a7e25984a311812a76336866f10652a6e16d831895330b341c44a978bfe18da54ac329066a1e121e3c395078d2a4e2db861b0c712a4622984a301e611ca547c44913412a361b182fe9517185c2f68636951303cc4f34a71899629c2543c1db1341244616d832912212a1607884729507114c251847095030d8c1804a7f84020c0a53ec39d0ad929ee324846d0ab529e609a84968acf086c2a0856694ef16fc2b64a758356027a501c669140529ce1b98371013d29c628a8531088e2682537c32906661f22536c82f0faa24544524a6b8d160d4a534c44b1341247e32d86c287030e042d7859b0fbd0e0648f87d0857f0b4415f437f86fe0e0404f4a6782720592532c433085a18e2531c453091929862de856293b701844ed4a5f8a82294252ec5410a8618a252dc4b7141d2966105827f0519295e13f81f4839301e40e481948da71ce4369800094ab04ac0a74a53824a053a528c6790c3616020abc0b5004a055c0364a2994520c02527c483090a117426d4a4d868a0c42391c72307fd292e074830094930bb41874a4785b60c72522c0e914870d741804a4188ba131c23f4a3f88720f8251ec4810cc60c3a51dc30d0cc6120251cc0e902a5128622984a1146f0e8c23a4a3580d20fc2519c4f508e528c63228472945f04a409286da945b0b6c181490f86be243a515c303145319342394a27825619dc18d4a09879615d215dc2cb0576027a25fc4bf1411241e19a89068dd71bac0454a25821a0c2a511c0d9060106a60d4817a944310fc31d4a1f89ee11ca50ec45308e5286e10f834506112866112830e942f16c42b2413d827a0c8250ac66f107d1c7e38f83fe9427176435c4a118a6e155a507c55b0c9211d2506c4b114170e8c23b4a0983722812503c4b9140b015c0a94a038cd6238a500c6590b8215924ffc5b50ac927f619a89f981e20c0a4d3c691110222c44fc89a693f7170c31d49f9900a27de30386b893eb0efc2b549f3846a0c624f8c2a703da0a2a4f7c0570986053a4f6c3bd0ad1190e35786430ab127ae4e9822104e215942b4841f00520f0a490c1c5124127a62a0867d07a616cc2c349158cea24524f3c2db13cb0ca418049e388f20f0a4f0c5950472096a4efc2390b3e09724eec0f10609276e110827093b30efc23e49d788be120a4eac541077216cc2b449d384420f042b449d18c3618e44e7c3790585273630a85470b01272e28886c293930b0404f49c78bd2150c2b149c582161202161c2d70586027a38dc449013d0a9605d82a5013d1b5636a871b07fd270e29b8558934b1ae435a85eb0bf626922e8c5cb0ba2155a4e0c453091526fe1ef80a707b926f607884b90602193423a49bb8c3e0b0431c49b98ce20c6a4dbc1d9071126d61dc8562936715142b2471d8e3a0ffa4d8c4f508ed26be13f835a92fb0dac4be499986b606844cc49ad8572027a4d5c6910d6926a632f847e934f1a4c4d2c695081d268e22284d70a6526861bb8379013d267e13981e504e9267613f828e93370b2410d827493330aa404f49978a82158a4cac211061d264e10883089323085c184498f842e0b2413a498d883e1ac24c5c3d30cfa12624c4c4610901261e1dc8568930b090c1798320930714dc2c8855a930300541ca839707e125fe146828f084602024bec36d013d25ee15181a1013d0afe15f809e92f30834184497785de0c224bac5fd0d6525ce22f847e92e307640af494f8cbe15144a7848092df114c23a496d8bf20b344b5c4450c7525a633d849692cf0bc44b2c0f90615258e1628217068a09aa4b0c2c505a620024afc6030d65257610d85c104dd256e26a80fb02c5256627b84b308ed255e10b87fc90cb219400a49558cbe11f24a9c75f112a027a4a8c4450a65253e07d8014929b118406b484390861d3c00a494b83b223324a4c2d30c71251e3308568928b152c332494381160ffc375873b0e3925061ce8480927f117424c493d85e20404185493b82d20d5249cc6970cc924de2a085b50b0524d60d280d1027d24ce22e84969263069c275492f8bb21aca496c2390ae524ae2fc82cf052e02cc31d4887895e221a494c45d0925249e07d892588c211fa491c2ed061124860eb809e923f167444548fb86ea23ea48ec1d50711246e089830e8de702e413746e18e32022c37086f2923307b41284917838e076c04f491584720c6247dc34b06f20b4c04f806311f5244e2fc82250ac9244610082fe921f0b74180490d852e0a4c0f3828a9217112c297490988ce1992115c005001e08aa36dc00101161b5c39d86ea8db3000436d86d8920f0b7417f490588c61272481c2db0601240616d8329060523fe06c830e91fb00041ff86d90e6e1c7a47dc27304ea079412848f988960b5431c48f786960e2247ac0f3060123ce366888e91e3122c326831a894f23c425384bd110d23c646084ab111123be25384c10f2922ce45984a7116923b61dc847c91d723ac46b859711b123ae2d0859111bd) (q (ReplayFast.packedGroup 6 0x115c06f8474912b22b4009800900221eb2373c8950dcd2c5634a86930f22002458a4b1396261faa5bcc5f50d612dde02881b702a52ca65948b758bfa181c5b8c8a900260024008801496c72dc42fe8b62938319b44e04b73888a14ba5b8c8010bea1ff25b7c7e70c0e17cc3ad4ad784022b5a5b6c2eb06720c225b5c20112012c563c886930d2a2c525b4c25b0036097a5b3c05704b92ba657482e3104d2d96175833906152d8e30188d896c3012c0a94b5f87320e6c3324b5d882a11da284c473082611d226fc4df0a112d6e1c8838d08e9137e22a84df08e52d6637486eb0e221b5c22b847308ea104c1d746f78dee06f2574c39115d12d5e17481fb0a7629ec3274b518faa2d425aac22306212d4e2f1871e96a3002400980110e412d3e1b982c2969b033408e4b4b88aa13b42394a61876a29825a4c3b50b66158a42ec55904b614d411785828dcf002442e46d58daa1b9a5a3c38906e60aea5a2c4b91661287e2298a1e961f00245874b43807200dc0a74727887a1b7c393475b90261d6a5a0c2eb04c2097c0fb822f061a0c8406c8123029d2cfe4178013001200443af4a1f896a03ac50f4b3d845227b259dc2eb06112ce611283088c4f16042c382af0c4d2cde1ce855a966b1b7437883ce966719d411c85950a6e15d2598c5a90746283a588c00916212cbe2fe86b8965b01440dd815296570cac0a9814d00a228ba58ec04b04b9032622b812501912c3644a8b1d16192ca63fa88010bf62c660048b18964f115c239475b80260044004875a964b122c4264b1390922c4a591c2ef0f592c4e58e8b1296430bc407e830a95db16a45764b1f80021c1413c4b1d8d6a1ae434986950c0e002258dc195032203f40bd4b198022004c38e4b1783ee0c22338c67105c60cac4dc8b0b06312c5600980110f152c4e35a86b90d261a543038b11802600444214b0f8026004439c4b0d8d6a1ae434986950c0e2176009885c961708d41188a2e96130e9423b46e1884e1b841e84b078ad2159420f83c2960b19c418c4b038cf218842c04b01919a169c3ed40d1834a03440a14aff80f20a3257ec65b08fd278e31085470bad23be47788c1095e1e5a48cc7a109862242443c919110e1e3248cc4ab09861e5247dc8fb0f2e130c44448fb898212f43c64881892a125c33e83d690fb150c332487985f20bdc205487585be0b8436c4871859625f2436c2f706b521a6331848290cb1e8c10087ba90c30b6c18d45858b0a194c2c4417582ea102a42ec0110eb120a61ca8482901b00bc040422d85260a342f685f90026002411647ef86ee23ea24dc8490935122e33b848a802b1dcc00a47cf8ece20a23d6c77710191e2e39e878a8ebf1d343f7475b8e921f3a3acc75f10c91d063b187ac8e771dbc39d47398e821ce239bc76b0e6d1cbe3bd872e8e431d0c390471d8e8e1c7238bc7550e2d1d4601989e2881f1d6c207470f8eb21c3a1cbc045072d0e2e3a8838a8ea7010c48c43d9885e0f621eac42f07a90f5e21783d687a3109c1e843cf884e0f3a1e6c42707990f461c783d0879f0e3c1e743cd871e0f32207c753081d004e009840e8013002420740118022103a00ac879002920a64368014901b21f400a478b8f1600523f7c82900291f3e40680148f5b21a400a473b90ea005239cc7ad00291cde43880148e5f220400a47218f9e005238ec7ef00291c5e42e80148e1f218400a440b881600521cbc39700290e2e1c5801487330e6400a4395872a00521cdc39b00291b7e38786de87ff1cbc1ff408b8e5e022a000c72f00011c0639b87008de31cdc38b46ed8e761c7236bc73b0dad1ba639c86e887ff1c841ff408b8de2022a374c6e901151b76376808a80031b7400046df8dbe0002517c039145d27ae00489ea95f7128c50e49a5872a26924f7c33713dd253e1cd894e8917129424545678b6a159a4d1c1d91345278e1ca89e2953f16444e1499585de26524dcc2e31371266e2df899a92db16f44b6423f807608fa309c42b0c250ebe1c683ae8a1b10a4286450988521422285c4290a150ec61c683b0875b0e341d6405b806e016a02cc03700b10f4601e83d0879f00f41e743cd807a0f3221ec425087904c601c813094bb10cc52e42a588660a924c9c2ef13250f0e1ca83c280df00fc037406b807e01aa036c03f00d9113e216844e889b10b422641438082050a09fc041027d0506020814092330a9c48c424f8086093a312c4330c490936021824c84a3010c12848b3953e22ca1e2c3950789189e21986268a4310c4290451f8862147a1ecc39707b10f561cb83d48c5310cc31443d7872e0f5a038c03f00e1055e01f8156926b010449a4af98a6e15ca57bc8530b36211257ac5150a592bce33e83d30b01122e229812b091528d61e98a348ddf1bbc04548f585b623d2578c4570c9d2bbe095831c8daf1b5c0004aed87460f7a575c23904b92ba61c9864e95cf169c2d688d895cb182c2b94ae3921e0364570c93b031d2b7e1d183dc92f70e8c2ae40bb817625ea56ec36309fa28a256dc6590b052b66325855895af156456ac64b06052b4e28a8445099614a215ec2cf057a027a568c28103e92b3e1ac828c959b1b2c5624acb866a0ccc3bf4ac982721252563c6c50ef52b1636288e6958701a40b34ac181e20c0255fc37511a92af610088d8957717e42b64ab985ae) (ReplayFast.packedGroup 6 0x58a621c29b053215ca620c2ff0c96156a61fc1fd0db130f62d88996922716c44894c3b852e0a342f6828a97a7073c5e94af38c2a151c5794c0b85a60d141364bd3837e027a5dac54113d22f145794b258a8217e410d85648e372a4c323871a962317ac3594af7839623da52fc5b114bd29a61e98bd293a3145436146478c3619e40d786c289371b3442786cb10aa1b1442c8647093526de11c85768e9f0b6c52546478bb221243a7837906ee26841618917089618dc317c6c11215126e36288590d962154366884f10921d3c24d88530c360de44d082c308962c94588449b8e9e2124366884f0d96215436288590936212c2b78647109a26dc42283cb09562bdc33589d10c5e29a42808511091211445da84350a4e0f745e3c39d08f92ed63e582d3162129a636288590d962154366884f10921d3c1bb89a1122e242a317c49b109626dc4e887cb0e9e2124366884f0d96215436288590ade191c4268845079612ac57b866b0c16187c2b889170a6a192429b848910a214042df852f086a18bc60583dc93a31d3c42486cd109e1b2c42a86c510b215bc323884d108a0f2c57b866b13a2182c2bb823906ea20924e8c74f10921b3442786cb10aa1b1442c856f0c8e213442283cb095627444288a6910921d3c5928bb5139e18da5dac84917692c962888a870a5d2746129856f15ee211433586cb10aa153429b8a9f0b8a15d412a87eb07c20b3421a8638936f1d3c42486cd109e1b2c42a86c510b2126c42584d1088a14a429985190a22245c161861f1621191e33d8515098a24a41eb8445150e14c224dc6c510b21b2c42a88490e9e273c24d86c510b21b2c42a86cd109e191c28889d1088a26dc31d49d18a2a213422984a30cda1404424874f108a2c944e8885317030f2c2444b2590921d3c534464789361b1442c86cb10aa1b3442788490e9e29a436288590d962154366884f10921d3c31c861f122e14ba24dc6c510b21b2c42a86cd109e21243a789cf0c8e21142e1844515261f2c429866b06ea0ddc4128917065a08e459285310936135c2218786964b1b1442c86cb10aa1b3442785110d822c4631b89b78fd621245458b108c8f1b3442786cb10aa191c3c389b706460d041a3834b104a20243e5891105b621442d8891510a5191e61d8c3d18761b2c42a8339068a20943e58b8110a216c44298b250d5e191c5e34b258d8a216436588550d9a213c27e87ab03a62c925c0c4b70d8a216436588550d9a213c424874f178213f43d587eb03a62e0261ec323101230f442889bd874626f261ec1450d8a216436588550b7e0dd41a64c3b8d8a216436588550d9a213c424874f06ee245c54c87ea98730b6c17f4c37859218ca61ac2db144d30ce1e5848e837706ec0a846db846a08c436d4c31835a04fa617c2cd0bf2158c2b2863b044e10641e14c238cea04ac25683cb184530b628a8493092a11940d5813e98570bbc178884297ff0cac5ff4c29952e1baa613c61b14a216242a48c25855a0932611c31d184319342464c1f8bbe07ec47e4c1d81b2054a60dc0df01de1b5a588c5ff1621306654b831c8a0b15042a282508a0714142818942982f00940188270982b08bc2bb4c1383ee0c3a608c499092606b4607c0cb027d303620183c498170e742b14b5388a612222edc5db16a5302622e847c97cb156c0238be4980f151c3324c0582161204014816298070eec4e24c0181d212fa5ffc64d0c7e1bea5fec6df0e25048642486b90bd617ec5fa8b108237046c002812097f7073c5fcc2d107112bbe11c8aee95ab03c456a4bf7806215a25fac6950d6926962fa86b3134a19642b14beb861a28ec17882ef17d52fce2a0858697e3198c23f4bef843e29325f6c4d509012fae1e0839497d318fc22984570aea2f9e36b871507992726102830285ab0b544e44be5873a0fb256ac33104022b54100855a97c7067c09f4be1888a0fd25efc47d17bb11fc5edc03307892f66220853297af012c073815297ab116422d88fc97a71a0409c893e97a30a140fa4bcf85e60bd41ca4a9785ca0b9c36b444382560c7a167c2cf08862a5a5e6c3b9179215a25e5c51512512f2632f8480978f0cac48a4bc5855e09325e1c22515752f061d185a90aae19242384bbf844a251c59c4bbd86160c4417882ef044a2eee114871c974b1ef40878ba497731ea4087875e92df12944b74a1d894a28725dbc4b514652ed62fb85e916212ece23382f10cc92ec60418194975f235444888cb088a132c2994ba58f7a03f439d49138a82244a592c8490e9e2e9428083750a2a2c9441246198c3218da165c389059626825d6c10f01fa1d625d5c713075d2ea614f829b04b52e061bb89a11702242a5d3c5390aad27ce17189f2974b242c4d04ba385c604a418d4ba18c2e1a643614b9f87ba220a5cec71f0a761b621b2c6d90e1a0d925cdc3ab0406283a5ccc2e306ad1cc617189148bcf179c1ff8730972f11542384b9580ae0f7a5c9c4c311092e463dc80fd021e1f3a5c7c05707c12e36178875e97170e441c68470971315042d985648ed3227c437876912852e1e2318664970b269c35a4b4f86722d3c1c447078e0e0ada37dc31916160c6a104c6d304c21bec1044b838a8a15aa5c0c5190a22027c03c8b1a96ff012c101826096fb09840ef825e96f706e40a645e38bc6176c2aa87230dbe))) (q (ReplayFast.packedGroup 6 0x29ae1718b049387302c1a28a4d12c6170c0ab8a98935f22b41af82dd14d521b60e9852e852b0d144bc422d845a0a522c7c2bd0bfe0a4a14ac3690b1e338c0068007135e09fc66b829510e22964149828d0bb217fc0fb821112fa073c0ca80d9138620ec43688369387336c4e1881b190e28b24e1cb6b103e319440e49ad993222322c7c00d04fe335c66e8ceb0b1d21b663388388b1f003400389af002617b42ec8cd704fe21b40b689ad052a2364438822d051a163c46f81f713850c7e0828310862f0c7c320831699d71b2c671422d84fe335c0068007135e338c52b8871051a08441164ce98fae169c45b4ce788a63396095848c9717192c31e83188dc72e2c07286d68da71b4c3714ce399ae09fc0068007135e33946738ce319aa3372673c8e516ea3372672ccd704fe003400389af19ba33546524ce38d8e0dbc4744a57848a295a116c22d06de2b324d6c00d14b20b1c4d64ce185260a3466fc5d903ee156255ec7e1157a207a66ec8710525336e3ee87e118ca1f7a66cc6970d690a561098599052927d6109860513e916662f8859899af003403c897c99ab181c2f98012845b0a4c2ff822c8b47084448d45998c0a004a2c7c58f0b46235c2cc88d88b4716542d188de8b1f1f743f0858f0fbd334e2f0855c99a30ecc23e4a3f80aa28fa667c18f032602c404149af82e61a8443c89ae9983064403c89a09973197c22f856b0aca17041e14c4f81e227246278302973703bc5cd4cb781be2c9a5dcc17d16422ee465b830b021e32e43f44cb782fa2c845dc8cc117192ee6188830905de2ee2659ccb310792c6e3f48b1b03a620d45978cb6999b0f044344cbf8c72106c3194b1b96360dbc41f87e9165e1b1441e4b1b8fd22cbc41e874d105e32fc41287e9165e20f458d880701b23334191890e999b2a643f44cbf997e065258dc7e9165e20f43a6882f1636064465fc079197d2c6e3f48b2f107a1d3441781a7163632fe4d08cbe9997089448d4b1b80f22c6c272890b196533262d28cc7874612dc6284cc58bd61ae25c6c2ef1719330e02881509983088c3f44cbf8d8a20fa4e7c9cf071132f6169838890db1a7c4364cbb8bd2159265cc0fd04221d7a65bc6cd107932d613e828c80ef073c03b819499671b3441a4a798bd62cfa53ac03f07120a8c05b8a748deb119453c41318dde1bd40984cb183fe07e436c4caf8cf216142c0854906ea0ddc1264cad8bee17a444a4cab8a2a13342964ca98422088c3d64a5785ee15241058a56994f0c9416d867504720c72652c5ff0bda22525e4cbc90ac505761a5806302b906ee02881ba97d30e445f44443865e110a522c3351489032606f80c898bb117462e4bd18a962f42614c42f086616125accb5b16b12fa63248be88df70cac37d4037806e30a21d0c38d0741328e19388608a0710a428148f18cee23c236dc03b0db52ffe1c88bfe888719dc2214c69867e31a2647c00b14e5309e19f8c8e964b16c459243ad871a0eb25eac679184d27ae1c88bd493b7276c4f54c538662314a587c5b5161d2ed62d98bb4948b0b7452240c985ce032264cc32b193131ce2e08c7293a319ec4e84a178a82285a5e8c2f717a12d262a08b4894c317dc53049c189462702370c03d0dc104f6340813c991b0cdc6464af38b6e2bca61ec5f518792eb60898bac96eb17cc5ba49e38d32278a581c54716052c663fa8b188af7010c2bd4c2b85da30aa406c42110190f6602283d887af01141eb4ca1832a063c03e816f0e5d32564588009192930a6028804b1851327e084821d061931166228142993b02d40374c9b85060d6a035c0b900d52dee1dc8480895304ac2548b7a886f10dc1ee4c998472308a64bc3a7040a156a64ac8b1002600443974c938832113a648c5f30d710a1e1b5835b03ce0a1a630c6530ac92fce124867f17e50b461688c6098d3313463449db8b82276a634c2490b7631a2647cbfb14e52fce2da8bf2991b0cd43e34c8b873a0f72627c1fd189d0f5602283d484db09b4036827099130cd41978806990f1f7440d8325106d32160038025182e00cc13a8569054215041284c8382de064a504c5930a6e2822640c43907c50e861d083a711f931fe3198639083602f42264c7d87120ddc5e94c7b8d8606bc28f4c7988c231dc331830c98ef083410e839898eb200c1af87e698d331a4139806714e531ce0308c71844209d2637c20d043a1cba4bcc2ef12f131b61e983f098d711fc23e8101072931a601f804304e5319e2f08c658a6e163c2ac4c63886610c43614c6180ce09d262fc0ed009a054a62ec4c508fd0c86179824b0641316e0b0802502c915ee2bd83d6878f00a41e34c5989fa2872136c26d016e09c262bc0f301d21e4a09ec2f502792c3e2a08221041e0e5c2c347b38f662c3a2c4c67d0b760f4c2c44b878d3619ec5c3491f885e10c4219867b123e12724b2c21512ed2416178834712c91d062058741072e010433d890498ab119c06684ea92a313444a84a3d877628f2629c20105c203741814c5188ea19242ab4c4f8aaa178c22a8474973b14e45ce4c4d85a229ca625c13312b5312609c8681099224fa61cc32918712a3e5478a92988f0c0c3258a5b9426156224dcc4706c6126a38dc3a314b51c46348864705860ddc38d43ad8da61c441d64c479626215a09bc343026e0592622c167033e) (q (ReplayFast.packedGroup 6 0x32bc366866f04d22fdc4d5883c97ef0dd4134487d8d3221f259bc5fd0ffd2636675856884d319a43bd8a1504d20da442c8a4514861f0a417c45d098e3342134c66904d21f9433783750f910bce36588ba84d309a441782f306ea0ddc3378a9d0e9a145448b852d098a2632458c6cb11b120be17982690cd22374417866905e6237445888be905f19a433688cb098a169c1008641060618f406c8b3709090bce337826905e620bc1ba837906ee2a743a68515122e027c4858bb78d9620ea179c82f04d219a450a8a030cda232c1798bb70cb619a433688cb142a1904262847f01b20da4180835f10b10bce334866d1196280c50a882f04d20bcc5dbc8bf01e22edc3e181d30ef6270c56685b105ae112c48586390c76143c30a85f719292ede3208a8085e719a433688cb1406150450a866708ba13143328acd05ea0bcc2d8872f07822fdc240482f905e19bc4d58cd48a63132c298482f84d22edc334864111ba19b410088cb105e27e445f482f88ba13144174bb78cde2edc66b869119a92f4e1ae87c0976f19a447489a712be20123c8c0110012004c3e7426984d21e445e980f10cde32bc31f8bb697a703c4334863f176e23523c8cc3117a609a4078866f0f220dd441b4c3197a609a425d866d0cd631b4348869b11a623844648c8f111e16bc02b86d118622392647c8d318d2328a636ccd717a709a4078866911d22f4c3c888dc97a719a44d3895f17a509a66478cdb0d2209a445a8aab8d9a22f2134cc8f19b61a74348866b0c8233d4678826918da2acc67b86cd01d22aaa67bc86505fd31b66478cdb0d2233d434e88570f8203a42194269991e336c34c869b19d633d434e869104d21b343dc8a45109d09a633688d311921f042608269008e015c44785b3098e31b267accf5191e336c34e864119ee1b34466884f040233e61af82fe99ef323c66d86910cde3352678ccf111c133d66478cdb0d321a6c348865b0cb219bc67a86cd195d33d667588950906044407f87ad13ea200a679c6d1117533c636688ce96372c6c41d4cef86ea2a7266dcc8f0cde336c6574ced8d962342675c3c1077e338e2078cdd8022004c1ca4cdb8d9a323c66bc66f0d6a33561ba883c9983004400980090e7532be1ba8834995b0dd43d44ca38da22392647c66911aa328c4d38669191d328e33488d50d6a323e36688e8990f15143324c7d877e18142b64c6987a6186c2db8cae98cb186c4e84c31995a30c25bcc69116f1318e2de89a4989b032c08b4c318c3616c452f8631079210d41f04c2d8c3616dc3184c2987761212613c5af0b5a22325edc041008a12625e9c66910092d3e2a0821b0ad109360f2824c968f186c2c14b3b8d22257a587c2f90f9d20366188492845b11744064023804608b22c7c0230b1d29d60118a74960b008c63442bf80460afa547c02319a916660118598950f008c63e4a7f804633024e7c023139d29ce0118c4c94db008c5474a658046323a521c023184d28e60118bd28e23008c38842cb80460b2a4d2c02313490b5601182d4944b008c5a749db80462d1a004c0230011004601180108577008c15d4871804621c2009c0230025270e0118a728177008c05d437f80460dfa4d7c023150d0af601182bc8587008c16149218046248248bc023122d266601189989343008c4d0497d804625f23f7c0230fdd027e011809e876f15042fc89b480c301841db8c6c931b1f2441b8831116303c43c848ad80fe0a340188194913b16d444e48a988fa00cc23f48a588fa11fc4c68bda913b150458789db04d9226605c80bf04e521262718664905f190423f80d90605203626388ec8f23190453f443196c6200c2fc88e4885b0ee42424023886222c41ba882f101a22b41b7884905c61a44631867b113222843c8842d113a1b4401148a1865e289a436c6df0e3110c63638022885b10b421881d90a5d203636580228dfb203414b42078256328a000c0010dfa081a409c0d9121d1fd636d831c8fab0d1c5124433866610be16e8a42881303941804407842a08a4200c46107310f9e084831083c714ec0f1432583da0932134c1b9147109961128a4884c7120c23f855f006a0f9c1e241f184720c5a04dc2171499008e01188a9085a10cc04d86368047101c2048b29004504fe33d8c2c8047008c4568265105e19bc196842f086604fc36288b106de19e44248c6305c60c6432c822f0b1504fe417832d04a604fc417836f14da0b8c424409d865a1cc204dc2cd0fe9024e1928aa0804722a43fa85f91142101c5ba8ca50faa026c2ec809d03e2229413187d51386204c164828d080e024c20484010d8a22c41b7884904d21ecc4bf802304d60d2c522879084d31b3444e842d086221b2131c1f7153d027645487f5080e2dd465287d5013a204c13182658d8a0dd4458426384d208bc4178329153502761648433085a18e42dc826304ca027459d897904a109a6335866f04d1247e062831c84d32294124882e84cb09a41328a64851316fc10f8c0a8137101c2048b29013507c62dc8c28813722b4454809b06de04fa0f3c2e7024a0c7204dc8ad04ee10bc04e8409086621241458289001e07c40f381ed03e6026c452858b0cf204fe36288b0813726bc40989c301360c8c184409b8faa026c184834706721e4409f882f047229ac45887d5105e08e448f84431131) (ReplayFast.packedGroup 6 0x2d7e0088b5e9aeb32a41884d7388522d4a3b0c8970ec12d4e2138b53112d34c616a8d309ae319b45a94d1b821e346a4a1c0d90299219e344864e8ec3219c3b08942891714042454d6f973a156a698c0670181307e5cb8b9d0ab6307c2ab4421884234c25aacb55100135b601187e8931f0d242e1898e9ad720741e9881696ab0d2410b899312ce2d541884b9789de2e5a17ec4b70b4a25ec17e8c509ad320041848d638446259c6b14d678d8a236a3c5c00b00061e2a4c7c069131d359618c831b047a08ec5174ce3915211f41d98ce29ac7005410888009ac30b8c5134935893a24d42754ccb85d6332a392c325090510f637487250879357e2fb85629abb045408087ce9ab71a846754c21825630826a8cd5108fd356608881949aaf03fc08887ce995332a44014d55864a12126a9c93d022a1eb2610cc21144d31ae4548c6a9aa311f445480ff0729353e08a8101002934861d383de9977150c65d4bcd877217044c38d21179935362e182d5133d30a60858c289a970f040858484849715042d88a170ac6092c01ac0350729352622f8ceb090a042c1cc89f500252f4632d869f0d4233ac23e4055809e0152142c10b0029093e1428bd10bae0abc1274d47822a04043c54d17821208a41864d138bca155a57fc16f06b204740188afe99e3066c063813096bf00240098b5e94b7296c58346e381ea1b8a501c4b1140525ee2d2897a8b2b19d42ca4a358b7628d2490c4cd1241328619f8cf0924b0d244924b9d87262e72320c0030c81301622e8c04990b008c6504b358442321257cc003166916562ca8af8997319dc68b420b801a082a200c34908012b6e33d8ada946b133c51a42078cee081a030c5bb00c10bd62018cb882d70bd40b54a79807a29e2601c4d5180534060338d00941319cc5044c9f8692327a534c4c714d12d3e2da8b4e876f16c41db415d83aa05724fac54513e921861348860953709a454d4cd58cf63352618c6791861092e33f824a88631534218431f868e0c7a652c5fd1949168e17785a2864b108468942a7854e0c925c6c2eb17190b8617083009a8b2a5c18d4d438aca2c1c30285f1001135062ec8630951f180458c47178fe22a3c38b4d3f856618ca69ec2231491320e641807f193534b63e080fd1a5908fe0f0823e9a7705bc0c74d3980ae097a64dcc9b0d3e00420b5c13b02d6035a136cc1704d934de0318166843b34dc10b820d043a1c7269bc7c5044608443904d358bda1e424d9c215136534ce01084769a5b34b43e04d31805e0f0a098c03902612d860778b60966b089c59a4d2f8bf218ea696c10f0f5934ae02b85af04c12436155890c9a53087410680149a4f0bc438e4b138d6a1a5c589433b85d60cec4c84b158b52280a394c2ab0c511c3658a86070f010d9e386836689ff1b6439484fe9a4b150c2b2440985c21022691c34912f2259c63783e70e5d101e1dc89d5080e1202690c10b129d347e68f8a6280ab015436d4d1f8e2a0f3a684c2f101f20c322e8c5a50ba124960868401124a34225eecbdd1811077e0ef823e996b03d44e44c618436318215cc2b91969020e210808282f305e41ad49398a920bdc49c4b2781ca2c9a5aac109002905e60d38178921304245aa42f985f2242264dc2f902de326c0084af984722be24cec2111339347604780829a1b080c6864bbb842a2eea68dc223061d346610a82290e75345e11c8a089a2b00e401d83169a2700bc1e24d1190da0f3a687c5870b0207945e247178be6004400487169a1b0eac2ad4d0b8ffa0e8c3f8440180ba00fc086830d041a100423f4d09821a058c1868c9f0082083463b83950901256e4ad810b072d341e03483b90b820fc2682c10708fd34062e18d009a0711442444d0188920fca0fac27703e90eb61dc85bd07d50b1e20a83ac8417082c13582b9058e027a081c10301ee1f3a414c399105133ee36288e099671b143f14b358bf20af414b4aad8d8a22f254ec4f7152129e62138b34941b1b1441043218cfe0c82501c3a3155a2832125c5490495199e080811516bd09a6134866b0cde20e41ba8a0284d319bc1348cfb0cce340468146678cde34043338cb292bf0f7c4df80588ccf257c67d866f0cce340454e87c9106a29e4368883a94f31d34348861b0b72191c16a8cbf19aa29e43194c05827213246248c05072d257e67d837519f6257c33782691a072a743c284cd03b22bd24afc66f12be32cc680c37519f533fe366879e94b700cc2b4495f99f61a44337863d06ea257c41b85a70402296a4afc95f0fd1316e004801318b532ae34c869b0025248628a8495008a24846554cfb942a19a413487a10ef633ec67ec37119b533ee33482690f4228541a0877b13b6201267bcacd11d127161e089c499eb11245494cf1849229cc1394cef8782089c2b54cdb83aa070c04f4cd7886a0f8a61bc5b9186d335634d851b0d8532be123809e98b700443c54737801200440098736817f18c405f863297ef1a6c675424b8496161a320c05d18b6058c05d803104d509a619a82690cde19a4320837519aa32bc337826917ee33bc1ba866919aa19046688a4b0f5133561ba8b85107a0d7c1b7882499a313140e98af4995f2b044184c8f8d221b0a56dc61b15b52e4e25d8b9295b716e456d4c6d8b72186c2c24adb95b62742618c6210a8e162a5fbc2690cde)))) (q (q (ReplayFast.packedGroup 6 0x6bc290840d12d2027c2258ab90c7230d441c833f087a1712533c79b02622074445836b06e226be6bd8a27107125a615886288fbf17d4467811b1172235c098881d11161e6c1b783751af620e41a68969144e231208dc7ff0f3617d44678131103a222c07884bb1b82238456e87bd03a6243c42984690ede1f7c08d48d78f36235c45c84bb02622074078888b1b8226ba4f7c5a7188d26be4708add1b75235e098881d0bea233c6e08d3b1146237c445879b11ae1ef40748a451206214c1b4883891af17d446787ff059a36f2451c6cb1b85046e0ca811b1b51222e3cd8131066a2072439c06919fa04723efc76f1b2d062626a8d0682db01a41a58274823b133c533411b823603340b68189023a0aec0188ace8edb21c41c446f99b261bbe1c482d712f909ae13588e08beb1b3447086c9170914c602e8c708a0f1174264847e887b17e43ff43818bea1ae2135cb2f0ffd04fe2de89b4826304c44678db1027e1acc59b8131119e1b4446f413f9afe1ae430387fe8263370c6db883904d60d141a3879b11ae04c409f88c4837b111426883ac827f148c3ef83230256228c439876f0eda3084450831711e20b9c171823510a60dbc4be88e30142141c53c86ef0db600dc4f786f902a2039c0de413182620dbc6d341319b6e20e442982e3090e235c36588df04d6148c33783450fbe0d1c3cd832311461dbc3b686c511c614c41eb888b070204fc02b88b9174627cc18d8319024a268405081310879235e13586cb11be0d1c3cd84af118a130c445876f0a62369a0ccc129029a066447847f5836e330a39dc12b0cde2ddc32b89ef029e012c39d848d0c9a116c3fa473b879e29e438a82351831195e09481b3029904fe262813e8a6326bc298426b98ee235c68c88b9174a3564135865714361cea135cc7711ae09ac68cc965127a34646d9426b98ee2e9446b8d59117209ac39dc7df1b6e20e419580eb12ca228c439866f09762ddc6e3830905b20bc437d80170e75371e11287fe94b70c44184866114b509ae63b88d712ca35646db88390ede286c10f8bef05b2198c178873b166a00942e083d70cde0cbc450831b06322314091822f093a09ac0d782be9b8b0a643704c7798ee370e4708dc18ffe36fe4fb86b51aff1a543498cc098ef31dc6bf88b89b6736cc1884dbd83a60e2263bcc771b771ef46d3876f06ee28e44e786cb11bd31de6ac84bb1b6e20e445184fd01d636f43ef85a71b76028463b4dbd9ab203ac27e84bb1b6e20e4197866f1b7611cc23b864d07460c64445822f00ce258c3ff4dbb8ede26846d34d598f3635643ff4daf85da286a6acc905132635646d74db18d9a23826bfcd7f127a1cec08a8db09b7304541884ba591ae1ef45d28b211a3136de3b7837511c61b2436388cf11be28941b8891694e729cc1c44db589fa2bea6d9c1150e7535fe4c987fe88f3117c23c8d7e9b630c446ac87fe9b5f0c44084873a974b0c4418482ef174936b632e86b49ab3088c108873a9a7723841b1835f0ffe1ef442981d30046356439d80ff1a75356603e8d589b570d8c4814da99b2606426d3c6c511c533e616e8cf89b4b17a42fb80089b4716645c14d7f8cbe11846bf83989ae30cbc1e58c209ac703bc50741318dc208e40984c07847227fe5c58bda85c319e460340dd81ba0b824adc4a31ae11a062a089fe868701a426483430d0204e4624898512b6058a0d4c4e5035104d62328135093127ae1c481d512f911664008d6306210e8622d845913d60e84689462f934218bc55c4be382aa032c5f14da19af60bfa66ec3bb076633726cfcbcd0b82341c4e9820f072d2f4e6cf8ab317a5367e41083610f4d367632a8b5e83bf09540ef4b31856a097a58ac68b0c9d12a607484a8892312441ea42c7858e156a276c2e317461fd21f7c5a917362c5459880df09d902de05b83ee961303bc5844d398b3e34e26adc69f1ab5366e22486389b33044c0ca41f585c60c641a9822f03e9365e03c897c93971a6c4e54d95850621c41494d9386d628e2669c5a119a52d1e33c8b469a5f18142f880109a23131460446098806103430449c18946114c4e08489025a3442121c1011491082e121820a940716fc69744b1874612c42d28a0f01ca03d42768a029b23360c5b64a518b7229422e4c6790b91311662281628b93161c2c5861b0b91363e33c8d0e9a3b08a46c74bf7831e06546c3802d1a3921f6241887d17ee19926c7c215073136360ce817a9b171a6c34c801102f536264ea821504520e5a0b5c09502d60e52603c699180d361e230845f02f532be10f85bf04e92f6e33683cb0b3615d256dc20104c125a6262851508ba25a433d8bdb17962bd45698529033e0f5c2258caf15b536162fb863a9b0724f410e4d258be234926c0c5e1116d2bd62628af49abf33ac6af4c6d849231b25e5c4c5179530fe1028c3e821f043c07e872e89e70b8c45044ed89e613b42378d6e9aff16642b54c7797362ffc2394b75832602c40c74b29842e2ca463b42d585aa0b24594c00b0006003438e45eb96ea2ca42f58800800308ec0004d7d89c6148262cc0eb18b11c5e3f886070e2d35ee16d82dd104935e6481883a926b118c28d8934984319dc610492f8b4a24bc663443d87be0f841cf843c8a63111428a85309ac3358442b4b7396e613642964b5f881e2d7a6bbc45508e5) (q (ReplayFast.packedGroup 6 0x33f23b6c0030ed91be600186f88ddf000c3774479800611e251cc0031b5128d60018d94944b000c68e4a178006364a4fbc00319b900d6001803493d7000c6cf49e9800627aa4f1c0031aa1277e0018d3093b7000c5e649d5800635224e8c0031a99092e001824a939f000c63544078006101a4e6c00318f120a600188289397000c66d477380061dca333c0030ccd163e001858e8ed7000c3b542bf80060afa4e4c003150d270e0018a7e935f000c4e7476380061d8a4d6c0031485268e0018a388e23000c38849a180062f3a165c003059526660018bea932f000c512498b8006276a0bac00302e921e600188788577000c15d439580060e521cdc0030735102e001840a9303000c4c0439980060e62438c00310e12206001888092fb000c4e140bb800602ea1bfc00306fd0af600182bc854b000c15242c380060b0a4b4c0031331254e00189a092a3000c4be494f8006253a2dac0030b69027e001809e92731b3447249379736025c65b88fc922f360445d4913904a35b43d4490b96361ea2406c4c709251266406849891d70d141c448e394621aba2b7c56f12d11ca62b787288237294408d48e19b1e046a340c68102350b86170811a8b93172408d48df9b12046a46bcb470235233e636811a918b273408d424f8ade093a125c24b023522e65f9811a880f101c08d48a39272046a44ecd0f0235222e534811a86430c8408d485d926e046a429ccf50235210e61b811a8fff265c08d47ef985a046a3decc6902351e2e632811a8ef72d3c08d4777946a046a3b9cca102350186030811a876f0edc08d476f913a046a3b5cb0502351d9e52b811a8b13162408d476394da046a3aac91302351d4e592811a8e932f5408d46278c4e046a3a3cbb502351d0e579811a8e83285c08d473d987a046a323c64702351c46388811a8d07297c08d467f9692046a33ecb89023519e6554811a8c5f217408d462993c6046a312cb030235159e2b3811a8c472a4c08d462193aa046a30ec9e90235186e4c5811a848f091c08d4245848a046a1e9c3d30235185630e811a8af315e408d45c78c46046a2e2c621023516ee30a811a8afb15f408d45498a92046a124c249023516e633c811a8b6f19f408d45b58ade1fba2d9c5b9023516c62da811a8b1716ec08d45878ade17122c2c67f0235160e2d9811a8b0316dc08d457f8ade1d4a2a3c56f0c4909462b782508a83162c08d44ef8b0a046a221c583023510f62c3811a881f160408d43d98ade23aa1ebc61b023505ee2bf811a812b151c08d408d8a82046a022c56f07b1010e2b78628808315bc1eb403f8b62046a006c56f0b8d002e2b78682800702543bb86cb0ee61b343b3800d0006002c362872f008a010c046871d059a00fc618861b09de18dc220840e807f00fc021800b001a000c0bd871d00821d244b18743023602543bb800d0006002c362872f08860dbc3988842811b1d1c04a87770d961dcc3668767001a000c00586c50e5e023439c8443008600fc2f685ff0bf2103c3b5851109de1d0408d80410e92258c3a1823914121d544d184450f1614a42688c590eb1010604a87770d9a1d9c001800b001a023439c844306520d8c020890282f702543bb86cb0ee61b343b3844306460cbc196873d0e86076465e409593561dbc3bd408d801a000c005808d0f9e1b343bb86d10c5d0236006800300161d1c04a817b0e5e1a6c04687730d961ad43bb408d80160254001800d0e8e05ec39785110e82121c0e9852d011a110c59782cd0eee0dbc1c4884306460564171878b087a2dca0bdc6c70d8a1dcc5978776812b1d8c3a381d3012a0034001800b081e27dc03f877703221b140bd836f0e5d1d8e3a381d3011a0364221866f008a010c0068003001632443bb86c50d961cbc3b9869918620b3430b811b06de0e244e8884306461d8c17187ff121e1d22046c08d00061ef420288530eee32445d848538f7a1034006800300161b1439780950016063c1b7817a8f7b110c3378095001a000c00587470f7a210c171818f02d206a40bd88530eee1b1434586cb0e5e1dcc3a082cd09de0e2408d87ff06aa0d7c3a448538e8e063c04a800b0f7a05ec27486b489df19e430d89ca812f13bc6bb404181b2025c04a808d007e010407980e912a61cf4269897090730d7447a481d8352063a3ffc443001a0c8c1a383450f162bbc3a147df883a113a052c25b014a09723dec195031e01fc0b9840e8f37015c575474d80ae0cbc69589df1b8a09722fac0ed139106d61978129036a0532221c5f50e9a110c3b7c6c70c5f1dcc597874688870034001800b088517d63a6800d0006002c3bb86c508870dd4397443d944e1d8c6688ac6870b1e743f088c7135a20ea1bdc3631221033606681a884d708e4221411b8ffe046c6df88e082371b14471876f13421ffc36588df059a1b1447185f5119e046c0ec876f0896242c5458511198217fc317413181e636d208dc11b1146237a08dc5f5119e046c0e987bd06f620e41358131103a0b6c3cd80e911162a021bdc5f5119e046c0e987bd0ede245c098881d0f3629141bd8852823717d4467811b11721f7c4718385098a2f64296850f1982331467d43858f3617d4467811b11722544098881d11161dbc46283851216270c4be89ae870b231453388d7070a1e6c3ef85f5119e04c440e888b0ede) (ReplayFast.packedGroup 6 0x18dc20c826283eb07d442780d9030e04dc4688073038603e43ed87fb113621ac3b282cd0802206408681151aba044c61586fd0f2e15244ce87b9106a190c3508a5f118223bc39d440181f2190406c86d5119907d60fa840111a907d646980730f22206408987b906c21fec6ae8211030e152408a8ab90d16070c33486fd03ea20d2200c0730f2220643fd8d5d0422061c2a48115157204dc46883d70b722d1c3328cab0bfe21c43e7840090e310fc3f7479181b2234c0e1890e8c8704dc46887fb0bda17fc3c84641830e04dc46880730ff617e43aa803f0e8220643ff81f7042600d432088710c8603ec23d88730f2e2f44483884e90e321c4320c7fb026e23440c385f90e82234c3aa8819044e07dc0e18a730c8121c603987fb026e23440c385f90e8200fc3ff88d30eaa20640fb81c310e21ee41b188731ab61902439c0730ff604dc46881870bf21d04109803f0ffe00d423081f70eaa206404686650b0a30e441a48718ff601cc09b88d1030e17e43a08227007e1ffc4388d5b12d121c63fd813711a2061c2fc874111a61d5440c81f703861902385c0a90e160ada200c63708020a5a3e7c13711a20b343fd4773877213544a746d58fb6070c36a46fd80e61fec19c8ac68dab0804182864380e61fec469836306be1ee453c884e8c8333e442744a7825607c21a1c7fb06220c2c1118ab88677045469e4233879210f2105c34712110726438828c80e701cc09b88d080e7061c10580730f721fec0e58bd90b720f5c1b7837912a6270c0e482cf01ee362c0d486c2841722d45528bb1109e061c3fd80730f2e0b343dc80f90fb6226c43589db11aa27241ba8953106a0d34050866f05c61d544668b011551061e4698bb5038603e43ed8375067501ce469807306c22f32039c8b504162064039879711a61b1446a8075868e2c6a039c8d309fa05f43fd80eb0d8a0b3446a823300ea07dc1b7884f0d161abc2ec8073052d01d61a188cd11a613f40e180eb02fa08cc2c68afb118212ec36288d501f21f6c44d886b141e0ea41d583a311121ef40c3864316ee025c2ef86d500e901ce46986c511aa1fec1668073030e16041eb8637080302cc5f541878386234c36288d501f21f6c0c381b1132e0cea1a1c8d303861b1446a87fb01f21f6c112875516da0cee5828834846712ec3fd82cd046608942fc8bc312561bf2119c8d30d8a23543fd82cd01f21f6c44d886b0eca23345808afb118208cc1eb867919aa32fc69a42338cd614dc23b88e3082a17642ef89370c6608cc572420b841622d2120c4bb1451082e46983630386082c47a88348417276c55f41c3864603e43ed87fb066e0cb43cb883503860dcc15d41c394860e2207cc97701f21ee40e18797065e26b441a41c381f22e943dc40f991a62ed41ba80f8826f1b2c46940f9826e03e44bb83230ff6234c41a83291032026c06c810d021222d455c84fd167223345058889131e33b209bc9770f2e04dc1978834826f1fec4bb8797066a0cec40c40f992ee0c8c1298137103203e43cb8aa5065e22d46c8883481f325dc3fd832308020b1404d8963021203e43e7824113960e2209bc49f12ee21cc45a833506521e5c41a86410686129c034820b038604da105c977064601a462587fb041630a43e74641893e19043b984a68c8309242c28977064604e409e89850c821f3a439c46912ee0ca45528873106925de4698ced11a62ec442787fb17122ec44278b750f7225dc1a2834b14fe20624bbcbf301222f645d8884f16ea1ee43fd82c516361e5c5228819059625dc0588c3a97e7254c5ec4beb883a11325ecc9db11a92f562db83d318212f3e41a88d306c61d3c3cb4b7596ea2f364278bb191a60dbc5da4b91843617e42df828f055618ca5bacbb111a62e445ba88189763234c5d887fb058a0a3403c8953176b1b1446a4bb18ff626b441a82e311a61a2c16282770552268c1c4834510320d7c1a94b918ff60d1404d817d13262e425d2c7fb058a2bda5bac1f719f125a63fd802314e61f3c0b78b7512d2063a5c4c1f7042e33e440c413f811a04fa5c3c22f18152dce27e88e2969f0bac19c830c969316f44c34b478cb6117422f8c7a841b0bbc1068345061925de1a28976966f17044f64b1585c62c52200c40100ba2ae2592c1d51a6d2c6e4d78b0f83aa254a582c36f122a0b8c4274b0399aa0f5257fcacf011a19e42b282a10499276e36288d28ee7162c034877283130ee403489db0312083c110804513021174579c0fb09012bbe5c38cea95d715141cd4acf807e023446b48fb91f6141c25341038f72254403c8023039e065451c8b910206355c57f4ac79326357255cc2ef05e21f3a46fc8df0202101a554cb9b0df504d61e98134867b0cf41758d16954f0f5c3614401893e10040348aa711692a4e263861a91a7234c3fd4a8780c605924f5c4d513d5234e46986b511a61a4454388d49517054c0a781b7145d2a1e4698b2f0d8e23421a1c34300823122540c2dd06ba0bfa53fca450f2d29e60118d569167290c53c4873869622cc4398aa694f30d041c482d712f929ce17b8b0e824f049c0a74a6d92c227224f4c76d13d2070c15d4a698212241400a4a6794a2299c52b4179801e09fc011817894cf336442a4a5f88ba16dc3324a57959a2392528c36f10a9000e0018a7290e7000c4394a438006))) (q (q (ReplayFast.packedGroup 6 0x100429f826d110514fe26883b90b7a271c29f864112aa298229fc4e108f909b6200826d0fa616bc1ed81f5115e145444b83d5095614fc341470f884e109409b457787fa0fec1fb8089010e0214334866d0fb622ba136c4010e1e16fc2bb826c8e1f0f6c24f84c509221ee444b457782060d14408426d8206204410f83db0856109c4cc8115021a0404136870f045e0914335859b0aed10064518883020610044084873866e2812435c2150e1d10064518883108e21ac43981f5115e22d43208ba10b7219ec20048b58d36117c29689cf08fe13ac0078113033a0dbc0bb48a3908e21ac2228528913706f4457488988ba2f72439c4410a5121c62258952891312ac2148427084a12241ee8451178d21ae42381930852109c212849f098a134c26888970f1e220c1ea866d0f72227c2d2885f091e06f41f0812b115e015c41688cf0fa5217e2d2853e8f731ee40c988ab0d06101e36288ae80d7160c03543f18d96229a035c4d111be0ee4310840707e20fac10f8229021a01aa427c583011a26d2423c3b1114d02f629680bd0a5120d63ab85fd1621206622984a309111ee62cd853e8ce71ee444941af8d6a06bc6be453f8ce610a4213853e8ff7111431d4401912e166c25586730852100439e47db8a2a1d823e7c427084a10ba0c9c193135622ba0c9c6c70326229a3dcc429084e256a3d8c5290a66068c0ed879b813e0b0c30a86388f2f135c0ec85328f230cac51344ed865613b233bc677138119d633a8d648f1700fc57f4765895a35c2258c1030961167e2cf879a8ec7100c6af418989aa06223abc4d119c51cf63398b8089530cc46004327864e12a239dc08f13bd1bf619c8d908dab0d2c5924135899e04d2001c33f000517f626885fc8a570d3c5e945238b7e29c226dc52309b51136291844c8a3f148c28f40738a5601ca297c52f00e514b629680728a5314a403945338a6601ca0ebc1d700e5076e0ed80728383070403941c5838a01ca0e3c1c700e5143e287807283b3076403944c5898a01ca266c4cd00e5132e265807289af135c03945278a4e01ca225c44b00e5111e2238072888b111403945178a2e01ca28cc51900e5144e28980728a23144403945158a2a01ca220c44100e507360e6807283a3074403944d389a601ca0e9c1d300e5134626880728c8701cc26885fd0d691906009801100121c3a316c335120517f632d86930d2a338a2c9c5b707a610f2081c10307631b1c36586d5115d0dee10d86808207040c03983b10fa6016445385b306f622bc1eb88f912a50dee1bd88a682071b2408188af07621f4c02c85b30d9a22ac16986790bfa1fca217c5a515bd0ec61ed8059084e109413485af026e1e3c21783e107ba011c027839d0762224c1d18d73113e164c03981870e7a040a2c9c33300b2164c39e88a70d8e01642db88af0a2a323c1588921024604e4430882c8b270ccc45581bd115e164c67c86408b271454266833300b209a40fb825904aa164c44081230272291c4164593811a10ac212865b0ad61e2c2ec862d114d0ec61348333073a217c1fb87570852109c2348643115e1bf403984d30b261224247864d08b6048c39d820103f20ec239dc30301b225c237ec643115e1b3436ac9ab1155190e13486430d9201ca321c429084e134c68888971a0611f2217c425084e0ccc09b878f00b2127c25e84ab096e01cc44b88930b6e11742c988af037a341462e87b1124e22a406c870f114610bc4234593912e076457a41378b5e04da1d8cbfd0761158621384250b262b7a29fc4890803192407c405980b201cc36688ab0daa1fca0c3c6cd1155040e36888a680b3061c29b889f0ac2229c02c896d0fe501660c381f5115e15844538643080214fc324864b10be02143ab84290856109c21282690082220c2cd8103112e19ec5e58893096e0bfc2bb8301158210241f0801d0dae095437280588dab07d445781870a6e2cec44f46438fe62cbc455835f0c830dbc423456183ea22bc0c385370fe6227c59d86cb115510060fa88af06520dd441641f583ea0dee0c981bc83eb1b1c453418784d2061c44f859101f1064e59787f2830f09a40c388a70b2e03e20c3c1870fa616fc13480f90b36220c0c989a5037b1b14455419384d222bc0fa81bd0f1e064c44984bb15a635ca0fac8af00e61b345bc88aa83870b243f941bd8b7e135c0348be105a625ac2b0816c832706f41168044830f09a42ce80f8826f130c5c7410389562e0207cc427085615c2039c0730ff604dc46882cd11a6061c3b18bb480e7040c3dc807301f204dc46888d316362ed207cc641119a03e43ed88d3068e0d0440c837b106901ce03981f511f6040c3dc8889149e0e740e187fb0c820c9409b88d1059a01cc07c836912a2064c3b6834d067601c41e284190181070e07c87db0f2e015c3dc8641160207d446981870386213c522881916ca20d433782e313e62e8c1ef86c5144e235437083438142254a0c9c7fb03ea070c1c38369068627a45e7881882071fec09b88d1059a05f40c9838908020d1c1a08819106a1fec09b88d1059a190446680f90fb6234c081891106be213a200c1f50c8201cc2008325149d10060c981f50329064e3fd813711a20b3432081f5030e01cc46981cb1346285c0df861518fe293c19281931b0e11fc26d84010c8633545da4401852e) (ReplayFast.packedGroup 6 0xb3437b858117261e4c1a386eb15311bde33c86f6813701ec2ec858d0e5222ec3aa8759013633a236dc1db12a519d63eb8217058a062c1c4407b80f62c3445e86db0dda212c33a88bb059a026c3eb86cd0d8a22fc03a8793066e0dd441882e30343254c48a844b07ae18da0c5c297051e02c40d0409b859a085c1a2809b052e2a6401580b10316020233acb0d0d9622f203dcb0d117a1b2c03d41a1834219d2394c5ad0b42165c3eb88b7042e1a0203dc8bb161a22f436d876100f618dc366844080f7101437686db0ed201ec3c5828f0eda254c394476d961a1db445e478b961a22f40fb8225116e2a7c3b6c3d70ded1da648682928ec30b3445d47598eb222dc11287411786166c1da88848eb315342d28ce9110a0b2451046db8db622f430385f317ea1b9a3a1c965041624143ac46db85e61b1445f86cd0db61444391c8710dbb1b744a9415782ae0e2237dc4cb0a511bb637d86ec8e3f023433e86e10ad622141ce8b948e1f071c0ed809e8df70dbc37b46ed917a1a5c37646f78d8a22fa37ac6cd03b51bb635a88bc8dd71b340ec46e9889618da195c32b0b3d1b760ed852e8db717fc2f686e68ceb0aa404f46738b861fea338c06704dd19061b1862c8c7b1db40ed895080cb01944be462585b60804546461d83a6265a301c4450b02132c3d8460183b6071c3cd45e7997626322f1c45f11d9176e4a089828afb246446588e7037b11742db83d3101a16040de457791d21586473853f934e25d440245178b722a9a277c08d0f1623841eb85e90bee0f5466a801089db04344ca44e98a0e249c62244e78db20f1a02cc05915150e8602c83a089c701642ed44e180b213b21f7c05907dd12fe02c8c1e8923016447e448f80b235ba244c0590ce9119e02c8cf080ab016402a446380b22e7221fc059189d00de02c8036885f016436d442b80b22ffa214c0590bc5109e02c86f6884b016437d440780b22d62200c0590bcd0ffe02c83fe87fb016437643fb80b21c8a1fbc0590dd5022e02c808a87e7016437443f180b22c2a1eec0590e3d0f1e02c86dc87630164595437f80b219c21b3c059145d0c1e27b8a2a85c321d41b342d5888214ca152c1d90a5904f645c8249027a0f52136c1db12f9064e0c986b883eb1ed4560877c822f05f408b41938d2a1a4c30086031631061e0758337097d040e22383ec81f30d845b9408989c22122043c4e709d21992030c21f12ad01660c380610cd603e44498429084e016440c8896810b071c04f40598326016428a889a80b301840fa8883008201643e9870f02061e3c41684cd159101661fe808501120fdc1fd808701f2224c030866b096e15843b4859b00b2204421584270762229c60a828883eb132c0c980b712a6226a081c0610cd610ac213859d136d02de22381db00e501860c988ab07e2018407c889307fa0fec1fb8089010e021405b849f094612cc25b876111060f4c2c0844502060fcc1e3841f0a5214cc318863b0a2e0a9205bc061113e03e44498427084a02dc2178882816f02dc0c98267115502de13680b705aa07d444142d580c2227c07c87cf112502de16a826d00c2227c07c88930c7a19a405b88af11060f5c2d283a31a82155a16ac061113e03e44498427084a16342c08adf110509b62138425073a09b42c68581173d09b61368639059a1fca136c19311560f5c20342678d9a111205bc58107fa0fec1fb8089010e0214334866d0cde22bc3b0882d07ae0f4c3a18cd50c820dfc21f80b7197d040e2c080f911260ff41fd83f70112021c04284a30966040c3b041f5830e11142c080f9112610a45a981c387a6132c1f5410387a6132c22283ea80c30234030888302062044136882d0b0a0bac1d888a7007e0b5413381c3138e158c2fb864108ce199434d81f5115d070e030888303861f4c2d780f9112612dc213842519150b564418103102203e42b48b0700662d3a136c0611106070c3e985af0206204407c8893096e023421384250cde07d43878187115e1e3c2dc8d7307ba133428a839d0dea099c2b483b1007e229a133c22910d5070e03088830206204407c808d0b62087c583856503ea0ec445788a707ae1a0c5818da480c3099c3e9858307fa0fec1fb8089010e02140e187610b6e0f4c30e8245030e132c0fa88af0c4a1454249846308ca0e64030864084cf064c44d83fd010a022404383f707f6070c3b08253032622ac3de83f0838703e433941a3843e342207cc0f9030f064c0c3417b88ba0b840468aee81f3100407c88110762229c0818883088a01640fa88af0a320b0c31140f984da227c07c858d0762169c2d28591114e1f4c441844502f616ec0e1863882f71114268840102f618e416a82c10a26068c4fb83f482f7099c22284d1080205ec30a857d03460fd44fb84e309c2144c4b98665139e0c1c4e841a389a21004033809f034614ca133c44509a2100468083eb07e60ecc13386150b76027c289864084cf18e413384ee837b1114268850f07a61d0c4fb83ea81f3100429f83b1114e10042bb826d113e064c2148427112e03e424f84d309a212443c7888310be1c3c3e9848f037a04ac45788cf105903e644b84010aee03e42448882857b07640b040f98762229c200857704da227c22281f5115e146407c8623057a1fca07cc53701f109b613688468a7f07d428a88ae84db)) (q (ReplayFast.packedGroup 6 0x17342ec83710fd219bc48081f70ada16342df803f125a1f121d0c4f916b90dc61ba88050d8e1b14401837108620e821b8c375100a1b14401888306e20ce43f383410f0203c419f87c506461ff455189ee86e30dc436487b8910b16bc44248938d9a200a1b8c375100a0dc438783730d8e20041618388910b0cdc5b348838fee0dd4402897d06e60dc440886c710021b24387844b110614cc2628d7d0d69220e3878871889614ba20ac1d30241104620a841107c521b6161863690d7131460448638d96200a42fc6c71001212e32d86930d2a27dc24148498d2e1faa423c5810b250db62c5836c905b15141e2482999b22adc401481d83a6065240cc36f100920463628802901b0b8c3f547fb927a045438e45ef8bde2a3a3f9c1d31812222420c85328e771a5422f88a4857b134c15e43eb89a20faa224c4490e7518264548c4d08fd15be2df844b0c7218ec2e9856e87d7170c22286730c720fac30485d313ed06960d284ea8fb7235c1eb858107aa15020ebc1d70a651f4e22585328f9f1b1c45d47b986ea20123cdc6c910091e3e0ec84d302cd1e2e5218002821722f408587ac806700cc4d0476d8d8e20123b0c6c719ed1d7636886c911cd1d662428c93011e02e40b3815f124e141c1a08142838b075c0e2809e8e0311841cc46f996c61aca2fdc447013d152625b8a288877134c380844f0a510db62a482450b250a161428480850f048c29d428581f60a120f9c52f0a5a111426c41ed868e04141c4818f034e0b0a090c4d1015f1114299408986261aec364848700161cd40578083011231d435c8cc50d6a1a542fd8b18811302bc36481d306261aec243800b01121cd40418b2f09e61e0c1af879e8107074c0898d99031e00bc04185a300fe069c4148d8705e22864133408383a63664017808303a6044c0c7848310d2118448d81a917ee1104297402f822611a4003802d005e21a421d40af86261aec24386c90016048436288568113134c0838927103a14b2005c00b0df2074c1b68951089614bc299852109a605cc1a68113031d002e0e982d306da2544225852f0a4235f42068173031e064407f811100f202bc2058879050e0d6c0f981ed011209bc00585b28e87135c561473983b21ca61a58cbc8e3f1c7c36387be8e3f1b14383c7c1165e1e92382c6cb0f811c0626a88ec8def0d1c1a2877e8443088459b46f5811a15921f9c3f30e0d1bb62d8803f0fc11b9e4c986e68dd71b2403d46e7927a1ce41118db88cfb201c5dc87a88ceb0d7c1b18631900a216401187c28c5317e442140ed83fe03b45164059846201641f880db02a206cc217442b952e351418c812504621b5a1b5c369107d07265bb8b9b085611ca011c02306d610142068c9b0e5e0a0c03e81c9146a17b447385f311d200c464286cf03a515761018b1c8a7709a4523449980a22cc21ffc66305e21262120c0e906c613f412043fb89a214ca1b5c02312a201e41b589a306da0aec51c835902de05cc39788ad19290f162e0898684cf00140078101139e120c26883c4821f043c45f834504cd0cf610f8cba84cf24f44bc8c6f1b721cba087cd230f4212ec1338d230f42237408787c301d6087c1a2892310b20cf42df89a505120b4c47483ff0bb203e219eccf711ba0a4e0c986b484cf0cf41d18b8511d2224436588e704ce348c3d0810f0f86316446586cd0c05099e19e83a311222e1447483fb04ce17642f0896111ce1b3433942678d96239c16982930c16099c31c43fb8b862b32150c2a104a10cf669187a1067a043c3e1433d81d611dc27e82c1970a23a2087c345164225e4637810f062109c625b85a50746155c663855d174e192429d801d01c611c436f84f109f60fea02ec21f0692001c02e8531067a09c4160825083470d240d145cf91fe053a2b9c1d1013d147e19c8b6512ca2eb2281c563083218c226ec4cb010910ee5d6830e87ff159431982af14b90e860c986b286af144428b43538a2e191c28f429d87ae21c431c4085888a145405b8377010a01ca149c5910a6e19ac2b98a9f03ee2e1a13bc5c3137508fe5f2826083c3028424440c78a6e0e84281873c809301243fb409b86f2254c15f81db071101ee4be81db0005012603d85d900921ae445e404980920ce44c586f512f9022e112867c80ab0b244fd404990620bcc166805501160124376884b05c601ec2ec818b15320d1448a87d681170124376884b05c6085c3eb832d12290126024805580f61764191832d0ce90126376884b00f6026c33782e30bb21bac02483610f6a01543158917044a1a04046867d063e1f5c2b588850f2627cc1ce88a11746015c1f1843b0e3d0156376884b00920d843da82e30cde218c03d83190d16176445d8755059a22dc37b85e50bbe16cc3eb89f3046201541ab827704f20a4c382807f07fe137437386c50c5222fa02ac6ed10960b8c33788630eba01ec04d86eb063222ec2ec82cd0dee16cc3eb82310b0222143aa88b70636066c06380550d8a22fc1eb80750c6e1e4c21a88a1026e0f8c1e883a710d90126376884b05c619bc431875d00f6026c375831906361a2c2ec835306aa066c06381e1053a173c58f82790e061c14380808b047e012436588bb0eaa0b3445b86f7040616041308885015a0e9c1f146eb80f617643758917044a19f45c98793068e1d0a375c07b0bb2) (ReplayFast.packedGroup 6 0x1144280873c81df0dc43f4832901b2041c6d587a48187030c28380d9021a041c3f387a506e21fa4194890306c60a4c40140c389920f6c061888881ab075416b80c081870f6c06a8803099203bc061848481df0f6c06a88030992106436686c506ca14a206ac4c908ba0dc43f48d050a0e302444487a501b2043420f87e70652240c1ae88490d6d02fe1ed849f0956130c25e87f90f0202fc4018c0901aa038e444841f0d710356604845d0702064c1df86b10bde143c05e843a817f02fc55a40c386e21fa406c810d020e1f9c3d2836313cd02fe04b87f709561fe42618781097a127c1ed85150cf624a40208515017e171c0e2852c817f117433d8515092e1b0c57e81550a59025e25b801880c31a8c17d806080ef0dc43f484c509a61fe43b2878080bb0dbc3f5868b0d9a03641b887e905b6074c57040198d460dc43f4805d01b200643f382db01e203cc3c087a50d9a1b140e6880506de063c03087eb02d21a2c1aa406198ea1ee200fc95310c2048c0ae40198d8a201400c80970ffa017406c8bbd061e0d1c17782f10f021c7407587a500ee254a00ccab5012e1ff45dd805d01b20064482878101d61e9400f86990d362c6436681d3032a1b2c21180bf1001007e02e80970ffa24143c080eb0f4a00642dc82f101b2007c046866508a2035423884f503a6063a00fc39d012e1ff400c80e31776030c1b887e900c2006404b87fd073a017407180ef042a007c3f687450db21b7c07c872d0e320fe41cf83cf0d8a1b343f887470ff219bc5318677025e142a077c3710fd201843e2832d012e1ff45dd82e503ba006407789050e8e154c3c040f980ba007c1ce80970ffa006403087ed0e8a1b7c38983af07b6038c5dd80ef86e21b1440286cb100200fc27740e3811a15a401f8882812f0dc43f480610f8a0bec02e80d90cde1fb43a2809703ee00740fd80ef08de11b41d485510aaa038c36c8311068e1e0407581f30c9e03e435741f38d0e1a241ee40e381be038c353878081df017404b801d03ee01843e285a70fda1d14052847109f213f425f87a501be0c7c3c040a58c92115c2da409780c21f142d3805d0e8a29ec0528b9708e2334c27c84f509fa20043d280970f0203bc06f848e814b0dc43f480610f8a0cb42d3854d0032342c05286c5100a1b3436585b9100216041eb829d056618ba052c54d1a160e8c1d4805d003e01843e285a706e21fa43378a7b0bc2177c2a78801014a07cc06f80e307421e043d28685068e072c4d7880483e701843e283710fd208c440080190cde1fb43a286df09221c6434483cf0c9e0c543628a63100a1ef43fc40a58032153468585e1100216042ec80610f8a169c1b887e9065a096c1598679156900661b887e900c21f14196805d0cde1fb43a282390b3a122c00c81f30a6e16542da846d0752137463389e1153e02945d485df056e1c241fe8a9710cd16d668984be89bb0dc43f4805d00c21f1419681f701b2245416c830e8033006400e825c89170b9c48f41f38ffa0dc43f4866f00c21f14196823900ba03645de83470f0207cc18e82e3156e1faa1b2c515100907ce2ce83710fd208e419680d9029209740fb830f05da02743f541ed89f214dc2ab8d0d0d4a0e8425f40f986e21fa43f6874505c60b941b24061868a017436286cb100a20044b080f901d601843c040f993921e92030cb1b100901763668883156a1b6c02e87f908d20dc43f480610f02122c0f940618e5203e202ec0f90d460dc43f484dd06ee1c3c0f6805d065e1e044a984cd0896075a02ec7f101f2017423483710fd233243fe85bf12061f9c1a2806114b507b61b789af0fd60d1463a40f980ba1b1440281ed0f4a03e43dc458985ae254a0f6c6c5100a1b3436588010f8a05f40e9836f0fd607b43f389af068e1e041b887e905c60cb433787450b121fc44f98ba310e60d0c213458986e21fa426e8553944e1fe20f6c6c5100a0dbc3f583710fd21f14196890e834704ac29d4097839a07b202ec6cb0bba1e042ec83710fd2200404b85df0ffa068c194832d0fce1f1402e86808347025c2ef87fd100217743c085530b7e16242da8ab480bb16fc4d9805d03461c722c4c0970bbe1ab42a9c3710fd2025c2e685cb0f8a10042ef87fd1002176455a80bf87ae00fc05f8952880319bc2ce892c87430b9c57840978d8a1c8c27a8805100217743c083710fd219bc3f68745012e0e844d88a3315f60f74200839d07460eac2a9854f0c9a115c3fc86f10fe21b641e68589063215d419687770f8916261b887e9045e08c411d87c507ae1622391c7230d4a28c2391c7ed100a025c1d083dd08021c8c3dcc36f0fd51c8e2a685dd0f0217643f687450f721fc46858723146e169450787e708ae30fa3dcc3710fd20b8c400866f088a1fbc29b84dd0c9e114c3fc47238a9a1fc468585a5141e11dc0fb84fd0d4f0c7c3d245dd8bba025c35345dd8bba1ee41ce86c5100a26c4400896f0e461fe2353c6c507421fb440286cb100210042a686cd0d4e2bec23b87f909ba342a441c6cb10011ab61b887e90ffa17642d886810fce0b6c18089010d5a07dc53e468180c21a023dcc5df0ffa177440085cb0b9a0dc43f485d90cde1ee43f38883112e1f14496803f0ffd225e0308a7691071ff42c6856d0ffe01842ce87c48e47145439147b98bbe1ff42ee88010b96))))) (q (q (q (ReplayFast.packedGroup 6 0x27840238165024606ac18d809f0286192c22383d3047d031e2d383710fd21fb43a284b312b213dc1d483ab15f61fe45a584730c92115c2ac86d90922138c2e588010b2a211a02fc78100361fdc0778347061601dc02f80c7027f135c0ec8166818f006c3fb8781018e1764482804d17761ff40fb8a9f01de1b4440087110f35031e1a380c681df24140268bbb0ffa08740fb83470fe212dc2d78d0b12f6283c2ec80d9018f0c2c32e86b6809b0d1c1888309021201da00dc01b009a033c401404d8d9a006e00d87f1009a200406381f310c5031e0638862809b0134225801b0fe208540f7404d80361fc410a8803009a03bc039870f06ee2ad2077c01b0fe203bc3c084c50ff20854115404d86e21fa400d80ef0f020cbc3f8804d098a1fe409587f90a0202fc1b888f10fd1013600d804d0a661fc40ed81c70e1e04fc06381ef90061b144a98804827f1014206888906ee1482026c01b0fe214cc02681c70e1e17a416186188037006c3f38263049e0adc09f82ad04c607bc13b422b90061b14115880484ef20041b887e90ff204ac257832f088a048429481b1038e1c3c16182770a42250c4b9427786e21fa4400844504ee188c13587c483df04fc40082ad088a098c22e81ef100a14a4287883510210d4e0dc84c1065e2f5c18f434988ba2f54520431f865e19bc59983cd08561c5218acbd707610ade3ea8780855b1b2440289ab112504be3f3824f08d204bc48d426389a21b244028263053b26ac40142638d9a134212dc295068a24f438e413f827e1db2127c663010a01da115c3710fd20cbc1b7880d144d04fe4d58862810b0eec08a848080bb0ddc387852d0a6614642fd401b845620144d5822b100a006c40186cd0d96200402e85810b120a7202ec01b10061b34365880104562014042805d0ffa0dc43f4804512221f144b083ea80bb0ee402e88030d9a1b2c268817b100216f44e38085088a2c641d685f7008a04fa02ec6910702200436886b102f617ba00dc22b100a0dc43f4832905b61fc4044880300361e0418080e900ba1e92044c089045708ac362880304771b24321422b8fe21b144018215818e07ce34986b4810b131c04241ef8a2a14a20f4c45d03af131423f41c5896600620bdc4d10bc505d659386d70dc634cc480415d8cb617f40c9872482ab1fdc24289a906e21fa43f3847f08c211745128b29043a00d43fc87fd03ca04bc3f883d51972172455a412f8fee20a43f38113025e200c4b9884b0d6e121423f841f077611846678d8d17ed04be366802d8fce074c01687f709a2044c2428bf108fe0ecc187882917ed00b63f3801909761e04082802c81f303e4083801b15fa1fc408dc6b510061b343658415100103e626a80ef80361fc2016c1cb0fce0c7c1a38967061606540f4802d0e39038e5fd895281a70dc43f482e310521faa02cc151029e0b8c5d189f3063a109c0738058818f2c4c00d8781009a0f6c06987f9019e031a069c3710fd20cbc09589b90111033e3648088818f21ac26280e2818713143f9404d86e21fa400d8781009a20a43f582e3018e201406187f90d9221aa063c04d06e21fa400d878107b626ac40186cd0d9621ac40087f907aa1d94341406f8a8a0bdc332404d99d60134402806f102101de1778d2680df1b1c1c08800809b117c1e0839d06e21fa400d8781017e1a6c03780d908f6013403b8665019e21e438e87eb05de1f9c4d58c750c5901de22f83710fd2006c3c080bf07b619bc046854500821c746088c550ff214040958c32809b0dc43f4832f0cde1fb43a285b90cf6166c3fc812b0796308c11d823d033212340a789bf08b60134273406f878225cc03780c700ee16e2063c3710fd2006c3c08973098a1fe434d845f0a2213ac06381750fd60b8c06140c780361e042a2887d05b2030e1b888a10fd101be34d845f07820e741b8801b017e0f6c26d851b0cf613ac49a83c9008205ec069871d03de2b3c40085ab086d006e00d880110c601bc044c9ab100901be42f801b87b618ac00d83811356201436484d30e7600a62f586b88037200c366874506e21fa406187f9100603bc3fe801b05b602fc2d2832900520bfc362880503fa240c00e80d912221f141ed83d5028a1fb426989a9090a0e7402e811b0f4a0f2c07086d312bd00a640183710fd20d8c03087a50112201200dc0ef0ffa169405f83710fce006c40286c9068e134c1ed810d08fe198c4928485073a13a4023802907c601bc21a81d680371f9c08680ef0ffa169440180c30ff202fc1ed83710fd219bc3f6874501f2055429b8a09079632e4097823d047615c43e289cd09060e742ad855707be26fc2e885e50036031a0aac7e7021a0f540aa811b0cb2197c33083530906327c60641558b721f9c08683710e9205740aa866105de30943ed415d8b7208ac0ae83530cb2196c3ed848303ca00d20aec40308be098a0aac30f0fcd03e608680c30ff20dc43f484d315fa11fc4d486630caa24943e28cb90c8e1f6c15681c50fa6027a077c3db01860f543fc80ef0fce043407c88050d062ef4097c3710fd20c8c1a48c070f8903e608683710fd21b242698d4b124e2bf423f89a9090a25cc38e8bbb0cc60efc58c85e7124a17a401f87c5013a093c3f540ef9006030c1ed83d501de03e43418ab481f3030c3fc80bf0d9a134c0ec847f0a5a) (q (ReplayFast.packedGroup 6 0x1ae211ac6b90e1a1ad2115c5f3000108a62ff8000844b17dc2814223859e000210fc1630ad5086e4c88000842b0b2c000420f8452160c4f641ef8da2132a0f5c2230001079626888ec838b181c00041c3893e14cc09084411112221a0dec993000106be2fc8000835708bc3384199965e00020c0c5bf18c105b62e0821b02d9058e112800082c30edc00041558256306c68f4143825612940a7413f888a1e5a09ec6010c7614bc28982c28117022c000401384260002004c013001200441cb412f8436000205cc639197e113444c8091017204264cf82508067127c26084af102e12ec40a84c3101e04bc116881b021230241ce85fd028a1ac42ec813d006628442db413d8bfa1ac42ec8817045a206c0848c09073a28446b54033981229042fe845d092624fc608850f0c1200cc3ab894513c504be261880f095e205c2608a0d03be208a084c591037a168440f41059576000207cc98b000103be09e82490edd034e2178316814b16a425c83a31736029423840cf886a14ba063c2cd000102fe14a821f14362fbc33082f1166a0e542b440ab888a16040e14097812e1c12051c33506521df43c587a8812f1b1c4d587c281130d2c00082c5161e0e2203bc38900c30b14000405f948a126a029c05307c202ac0a8404d898a24a2016c1c10ae5009e0b08c9d02c50086107882c80332a546448782800300643f8802d000208543fb4001805a1ae42ec82930ffa000400c87f108d200bc01087e68037130c21f802e80031e0400c802d004e000407c87f701de1f9c3f8801b05261ff46858a1305f900be0788cc8805b200c00d802d00c22ad2016c027000200643f880970fee03e43c083710fd21f9c08980d30d9a074c0ca802f00ee246c0aa84c50aa5009e1b887e906520cbc19687e700be1e02000c7a500321fc401387f7012e200c01687e701de1e04075800102861ff436881930df100b601387f70f4a00643f880971006006c1ae87eb0d2e03cc00c87f1012e200c149892f0ff9009e3d280270112200a013c01b06c61f9c01387c5068a25e43fd802c804f006c1b187e706c21fac17687d50f0200643f880bf06e21fa4366802716ee1fd406c812b03d21fe2013c7ed06e21fa400d80190fe202fc1b187e706c21fac17687d50f021b3402b8027029e048c09587f908ba131444085151569009e02b80d901ce0604187815103ee0fc444240198032200c3668026805b094c1a28d831499009e00c8803005a1fac40c881100332e1442f80190ff22e1436480270fce111402687970f0101361b882070fd1009e01383470f0200844d5823b1009009e0268311061601dc01380a30f02033c09f40a3809a021418587c505b20dc43f480190f221fe2042c253068a293418582f1043901360268253052a0d1402f87fb00421e02026c08501b200643fc83db06e21fa43f687450f8a01343c0812b095e0cb425383cf029e1c540258a971141013606c810d009a241408281090fee07dc5dd87a50e3a031c3fe408581b200643fc83710fd21fb404287c501461e0408681050fee1e9457d84f7135606bc26b82a481470cb433784af02560664246814d029e193422d80a30096046e217831c810b00643fc83710fd219bc1298295068a1fec3fb84a308a6017c672878080330214265879b010a131c3fb849f00320a72042c0e31006021455a402d80360d841af802d0f49021604287f701c6200c0e281de81c71ad44d386950d721b1c2f54085810a1ad434986950235021600d8085025e0bec63a87eb01c61a8434f811b905e2c62071c11b010b006c3d28085049e1f9c1b1835d100633643f540858f4a117424383db00360dc43f487ed0e8a20a43f5836106ba200c3f387d50c8602143c0825b0f8a038c4008c6306920d4c3fe40e393561db202fc905043a013200dc01b1022038c02f87e706e21fa40f5891103ca1f12071c6c70037201400d87f703561fe4251801901c506ae40281ab01c7200c0f780e30f8907be1b887e900be1f9c48881eb85261ff2071c01b0fee0dc43f4805f0fce0ca416d830101e603c43d287810696038a0f2c32900361fdc4b088f515621e9457b878083bf132c0ef41ab80361fdc00c81c5093e12ec28a82a50f01017e00d87f700be200c04b8019038a1fc424f84a30ff206ac40281df8a2a02dc4a941ab9022017e00d802100bd050e2a68d0b12b1008606780018fee0a4c3fe86b90bb200043f8897b03ee332406c8dad061d000635c85d905261ff41b887e90fee0f6c0008021024604ac3fc84cb0c060f4c24a88010a2a1db2010c2930ffa1ae42ec80210f8a169c1b887e909762e6c1ed80010fda1d142d3832f0cde10ac18d83170dfe0b6456c823503ee077c2e7402185261ff435c85d907b600041b887e9068a162c01081430b4220044b084450c0223aa0a1c32f0cde0c6c16c8b1715b100861a2814506e21fa4091812b0ff2132c2db83d30c360ffc2328b29061100061b887e9065e0bec33787ed0e8a164429b81430f8a0d1454f855703ee008418482d906360c64092800082870dc43f4832f0b3a12ec3f687451736129c18f405f80361fdc3c08905009a07dc10e8bbb0ffa03bc02f80d9020a04243d2871d018f07740f581e5018e1fdc1b887e90cde2414026821d17761ff42d3832d068e07dc07781d907120acc15184d704c2) (ReplayFast.packedGroup 6 0x132c22280ab07ea0fb42ce85bd079223742ba8b33046e09542338a9f0d5206121b5c36b0cea136a1b5c36b0d9a136e29f88e8897b243c252c02310b110062208d8486d7129446e8335052623a40d387c301d2243c481836b10b1069e14988e9066a0bec0a2802310b2204c0e980c7071220740c78079034e25f404f84010699129619a854d033223a425287c303a6008c42c82dd0d162b8a252c0e9094912e619a890300f620fa255c4c51111068e19a81a2894f134422285bd07720eb40bd822d138e325402285f70cfd129646e833512060c1402f883f040210fc19f87e4892b0b6c485427392a2076c3774031835e04142b18bc90062253a084c10904e5124e0748640891f02243f042278a96089c2eb448d8b7e32ea245c3ab1ac5120643482a9090511e61fe88ec83d704540f58a3c88e3044c154446f8cb60cec0bc870085530a44154830e88b720f422d879e88db04346a3445b9192326444742a983d61c02151c2a905460a3222cc3710ac900d60aa8034855b107c23e4001855a00020c0c181000105b60b680008047008c00044518c52000221fc63d000110ee373800080ab015400044378ed20002211ccef0001106664180008317062c000441592120002105c20b00010cee19d800082f305e40004401972200021bdc37b00010ffe3bd800087fb11e400043f98ece00021f5c75500010f86421800087b334bc0004311862200021e9ca0300010ae615c8000879f349400043cd8a4600021dfcccb00010eee68d8000876f275400043b39a8600021d8caf900010ebe63e800087531d4c000439f8b1e00021c0cca500010dc62cc80008693168c000434399c2000218bc9f500010bf661d800085cb30bc00042c9977e000215dcb3900010a6e15d8000852f29640004291932a0002147c99b00010a064ae800084ff258c000427b92fe000213bc27b0001089e1408000843f17c4000407d80fa0002108c27f000107c6148800080ff01fc00041ed8c0a00020f3c28f0001077e14b8000839317b40004155842200020a1c2270001033e1648000802b00041a389050416264c00a409b813602b63ce8347015a0bbc5348458815b1e741a38d688137026c054c02911c9026e04d883b06ea2b1204dc8bb01121f8419b84bb10ee1dc4337809b0b3a08e41318001019e0f6c2cf8d39001a07dc14d814311b202a41f9812903e102a602b80a9015a21cc1f180d9073a251c50c4143814a0e8c0f640cf8ee221dc04487e1066e19bc11c859d03ce098c25d891517160c5c1728575025604a41e682770e2a0a6c36b8b6116d202a41f9409b8d46295c04487e1066e026c4638155144d026e45d84bb01121f8404d87bf0286223402b8c270d9a074c28a81c9074a033c1f140df81be294a0e4c15501121f843378877068610920aac2e314a1050e33780890fc20cdc25d88770ee20f6c02588c70d9a077a025c12b0f22298c17282e7079e055438a814300961b5a04dc8bb09fa03ac04487e1066e12ec04d88d915ce072204dc8bb011a2b3427e80eb097611dc1ce809b11c6176410f409b86c22942044c09b0f3a0d2c16780888137026c47286c501120e0440f82fd0f7e026c472837106c6239c1be8348870302241b2c34506c90dc60448323066a207c1b2c21712450d2617e87bf01d235e216cc99d00010af60f0895081373364044c09b05b20bf43df8855075e0af4364808911cd0af615e883b0136094c1a486fd103d0d2642a878b0f3a0bf452287be8613161407742bd81360af416cc81f068a0b6215ec09b0612036417e87bf01d21e740ec834b0f1e29d415e43098652215417e87bf06ba0b8c180409b90aa0bf43df88bb06ca0b8c04d83808327133429640bf8ace000204dc19306ca0c4c129834501361bb405f409b96aa1e7445d8309068a23641a4888d0136064c2c5836516aa1e74197830910aa0b8c1b886b50cb21944349862707a6289c463434985fa1efc07584bb0746332423b85d909fa1ae4472409b8136295a184c6c9127226ac47341938692239c1cf83a9103e19741a286c511ca064c46c83d9061214dc66f86b887530d2447386c507510ebe522879c87030e0440f43a98d6a23921d0c2b10a8d0d261a489ab12710e7e45d82fd0f7e21541b282e307030d7407989e48693215417e87bf01121e741a48371868a026a1b2c83b06ea1bac4734349948a207a10bc21700010b664bc893d1a9e0b62188c54b15a10bf617e831103a60d22188c3110eb90d264b0838886230bf4536407980f2000217ec2fd069e299a17ec2fd00532fd401442fd90aa0d1440f833f10760b6c19188e506be288c47280010d9a074c0ca807912a62b3216ccd29062109f613e8000853f0a7c54d41898b820622146c28d0001086610c8000859f27a400042cd8c1e098a132c265000100ce0198782859700041a3890909da0b1648287ac856f1174262867b0a2a125a0b3c77d02561eda0b2c73110ad032e0b280cb02cd084e00082ad04250a1632f8c030ee5084e2b58cef04261c0414242ad8be218145b842a583b20d1c14eca9900010a566d1800085070d1c0868a3b144a12020a5c6cd11b500f62ae81e7007a0f3438a8a970dae0c740fd814b04b909de69c8b6917cd098e200832d0c962452130c2f10202096e50c8000849f0a0c000423f800209b44c5423b838a))) (q (ReplayFast.packedGroup 6 0xa32089c1130039077636687e2804f04cc01341cd877205ec0e141b786ae002a0a3c1cd0039041e083801c80172e140a3800a834304bc3104147858206dc3f281470342208c19482db0cea244417f88dd03ee2b340498134836f2e1447481b71599075e1de877683a70ee44f580fb08c22fb20dbc1b70e71007e26785b7003d06de36688e90a7e1d720a3c83f170a051a0d3c4b301e62d2a005c00b11d106865c288e900160d1c36681d9053a2b320b3c1d30039002e3d0800b1599051e4748acd001622cc3d0410f8f3e358446440c589361f2c1a288088147126c04bc2011501007600e80970f8100760878707028e00743668706803b028c00e87b506ea1ea433780c50f460dbc1bb89530f561c3c171831b0246068415b81668343134c1a58a86818b031c1b787ab018a1a6c34c87b308821afc36e40c586ea1ea417183750f52028c0d0891504520724062416d85de321a086c3b909aa04344c48282824f118451240a381461e9c1918126829f117c2374135835e1d02093c01d08761ed2062c1270a2d00f622e8a92804701840b6401f8b1601a41b681351301007604b87c10d96007c3df801d0f4616cc04b87c105a61c7c3e183d70c72254c366844a803b025c3e0801d065a1ea41ba8146803b008c3d387bf003a00f43dd401d8f7e025c3e086cd0d8a1f0c00f83d706de1eac2d380970f821cfc1ba837912a61ea41618853089619bc17187af0c6e0c6c25b83a30bb22e5c6288bc112f6155c06284f9003a118a01ec01f07d5008e01e87bf012e1f040d7801f018e008c0a3c6c50f85030e3558a84807b0ccc12980970f82219467c87ab007a0bfc16d83690f5101d65ab823106a2078a00fc0970f821b143e1801f012e1b343e0401f803e1e9c04b87c10d961efc03a877d01860dbc4a983750f56076c3d482e3053a24541a287a2824f14443d940c3865e32b200fc01f0f56025c3e086c50185043e36587be803f028c04b87c105f611a429582dd121e07d406c86c50f860dd43d4801f01261e8a051c33301461e8a04bc09703321efa061c36f0f8502961a08a4301f1020e0fc8366809710e44428d2b05320fca01ecab306de1b1433a4035868a086a011c03f0cf1002e29f88e90d9a14fc474802311ba00f43f283370016208c33a8201060a33e40748630801700d4011803d0fca23742d383370362051400587c3009622fc09088911232015c0eb88cb010606c40ee4083824e06dc0d9887f0256053c07380d2809700d429f88e9004600f43f288dd036221fc3bc84fd18b202945d7400b806a14fc4748023007a1f9446e85a7066e06c443f87790c3a285441f800b117e012c1ed83a3014a015c27c8b931736037c25f400b8c3a0484061800b0e6a020a01ec53f11d2043c411807b107e0b6c33a833504d200d418d81470971008e0a28023117e129c01e883f034e1f94169833f12fa15bc18441a7807a20fc29f88e9066e069c3e18237104603a4487836910b108de01a81b1007a07764cb883e824f036c09341a7804600f441f851f034e208a0e1c013052900f61978145004622fc2538919112200d40d881c30fca015c2d781d7119604ac64c814f007e023401e80d90ec6325422f8483073a0f8c21a81af0279075e262886b0a660e7466b41c3821e208c0e181a70f85070e29f88e9021e208c33a832f0e9d008e29f88e90976008c07584fd03ae070c411833515b9075e011853f11d200d40d88c59175d008e3e1853f11d2008c411833501e212f2011c10f0c3a1f9441f802307d5070e08787e50b5e015c25d8b09196e0cdc01a87790c5606cc0db80eb038611cc31f864907d6310c1f941c38ef221fc08787e516fa1b6412f842f078e20fc11b83390b0a2d0201ec5e9007e00f42dd8d3e82030454211866104b500d631585770d9a00d2055c5a7066e0c7c11c855c807b0cdc3a0884f03ee34ac448403586d6208c0558035107e2d945b6811502020554397403586d6208c08787e5015600f401a83370386224402b887302a2036409581e91195070e268818583d605ae38089ce807b19bc19b887f028a18ac25784c3123215f4253803c806b19bc1b58823021e1f9419b816b10b227cc01a87c3015621fc0a2862b000e0774148815501b20c5424f84af098624642be8479007b167411c88dd007a2cca0b5c0c706d6208c08787e5006a02ac0a2833b02d60a4410882d902aa036413d81af03b6112c1fd81c310e622420b5c36b104602ac19d82ed021e1f9419b862b0e021cbc080824304b607dc46e816b030a04ac0a88057112213444e7418583ae232a0b5c145093e12bc2ed857c806b0dac41180ab021e1f9408981e9030a20fc17583bf12360d2423883bb11ba12040fb8035139e05ac2d3839d04ce134416189830ab6100c202841f00fe0e7c1ea85850a6a10644f884370a8106161b58823021e1f94055811303d2232c25783370256054402b889109a211fc5f8847081570dac411810f0fca22fc05587c309760cdc5b081850949012e0e9802309760cdc43f877900962eba0c2c10f0fca22fc30e883f0046285425d833710fe1de417183eb11ba10ac45084250e2a232c1e880510c062bb44484023866e008c398885881570dac411810f0fca18ac2b088e909760cdc07584fd1b6a281c5bb8153029a11cc23b88cb1122011c31f8649073a) (q (ReplayFast.packedGroup 6 0x107a10ac21511b605265fa81f304761cda01bc149006d0c76161891c842b22c43628214856b0f4c2974215842a1e6422c834703aa0a7210ac6c50d9a08541c38339106e0dbc22c885105c6228446182930d9621c446c42a78c16098c1eb411b82260a9c24084d1079501fe03f8194806f014401b811a8413126415a823104110856366831d053a085446c431d8e1e1b141bb425f83b62fe212ec441045218da12bc45906de0dd42258809100e14bc29982e30526134c40b88a10f0506ee36380888253198459e812585e22c8a04ec7e310f60cbc33781bb00ae04940fb8201040607ec04e882107e20d9c12f89f318560c3c12b81b90225049602b8125025204ac197825d075a348421741bb8256232422e812310f61dd444780ab1525027600b887b040207ec410833b06ce27cc42b403d8fc6169c0dd8051024604ac092803d013a097201ec12b024621ec11c839f0e2a00f204ec7e30b4e21ec3ba81f703f6292436f88570e32027401ec8c9007a0f4451f888e85430f1c20183bb052a1502143c40f094e0f5207cc1cb01f1092654e88bc84430ccc05140f9868203e20f7c78b0f3e075e522836910ad06860038c17054214c200fc7e3111e236c00f8023011a1f8c44785c10b262324336879f095e068445e876b09ba20f200fc8db0fc6223c1178249107a007c46480230f3e04ac3cf832f0cde075a00fc8db03de092441e801f0f3e0cbc0468245044219bc117861b0246075e18e853b05c620846d78856834716842cb85ad0b56236c04687e3111e1b440eb879f09b608bc1228249107a0cbc2718821034623242658221050e186a110c46504420e62271c5970b5a1f8c0eb84db048a16ac44785a111b6083c3d6834505e20aea0ebc5ab111e168446d85ad00461f8a00fc1d7003d136e2cb85a111b602342c685ab111e164c46485ad0fc61e7c3b5883d09b612bc336808d09bb339c1e4843d0d8e0f1a26dc1a11179131e4bc8d52898701e44a844bf898a059c6aa8194897b0f2c0bc42a782260a9a25cc3770e1d12b62258458894f0a4c1db800a894b0a4c1db804c88f720f423cc09d10ad11de3cf88db111e03ac6644471972612dc3c6446f8fc6098c41e44678e1e0a72084c2b100860424031c06308b1118e0b3838888b30de41bb809e8877170c2228948887320f41948820886f2bec464442b878e19641df83bb0012103a0d6ca6f0f8e0cb440341a5835a0692213c0c70c65107e1a581cb071102ce059844c883316046cd425988ba13141db829304b222020c8c0790321037606e80f113ba2b040ff864d0dbe11d42848baa87970c940ca431189a6041c23f4227844e15e418843a182221c021adc3cb095a0f7a11ec23d084d05e6083848482e708440bc817306b50c562568a54855b1174156888883a30254201800b0a820a4c1ea406780ce111c03c80c083830e8400540bd8a5a02f40e0809e83930c540ca418d83a214ba0bec1c910d904660be8118823f05f408f408182fa02020bbc17d02ed00760c6801c8323064400e41c1838200720e8c1d1003906fe0df801c80f301e400e407d80fa0072088c1110039073e0e7801c8397072c00e40f781ee007207fc0ff003903f607e801c82e705cc00e417182e200720b7c16f00390e0e35d838280871aec021400b8d86002a204c5190015100e2e2800a86f30de4005437786ee002a1fdc51b00150fd62e3800a86df0dbc005437586ea002a1f7c61f00150fb630b800a87af0f5c00543d38d82002a1bec37d00150f1e2dc800a877f1a6c00543bb8d32002a1dbc67b00150ba634e800a84b3131c499407585d201d212bc25704b10eb62d7874c873f3454215438586662b5a1b6c4b507dd009e68a8d44800b001401340ef8f1603ba0dac4c103690dae23083b68663004c22c40ed866203b2120c33504810d5e261887286ab02241c24351866a26f21a4c3371a550be635082f88553085c154417985ee05e219ec1990135083e046820e831716fc19e40bb8176062a067c0cf07a504ee2a1813a829f0bb40a74181835e0602000c1af00010c7e0448abc80bb130c02e431581661f7a184c6550a4e2f7a182c19905ff026c40f41d3850a074a013c0fb004d04b60968cb085b31c04579402d805a0072160c51100150afe2028762807300e401d853b0e9509660fb8259183a0c3a15bc17b09a20ee422285bd075a271c00487630cbe2762149c5150015066e19486cb052623640cc88db05b621bc1b7885112a60d7c345890f153621841aa80a1081203d40cd842e8553018414642a788fe2fc4154426d88be134c23f42158d461b3c3b086db042906560ca801c831f063c00e419f84da265a09ec3e50c6904ee10f842281af1ffc1e086f5011a18542dd870f19d6117c09e844b013e144c29684c508f60f540cf85851342092c09d808701ad067e44e8651033d0a5615385d680ff01fc00e42838332223a13fc27f00c227c4146405d8506223c02e82938d8a002a141cb93028a221c24f828305262222141c05d00160a0c362888e8507127c5c98145110e117415686b880bb130424f805d0a2a02f44a9405d828a221c260849f00b909ee418883318b21e12133c63b0c6e161c30a42558a1e1bea0cfc513126105060cf8be303d20502121c2d30ce508de0ec88f684330e8c62041f58d96207a0f1c2bf0432) (ReplayFast.packedGroup 6 0xe9c01e40b599521eb403e82a305f902ae171866f066e13042d3887b0eea02d444787910156052a05acb9b13e60e8c1b6805703f6037c640836709c1029e00d8037170a029a058c20b068e06f416240a78f3e0d1c0538ca280ef00dc5c287e300b7085c030834507120dbc22c80bb016202d415485d504fd00de00d814900b611a403b88210eea00dc0ba85a7066608040be84c1037203a40ea417d8f3e2084232883d06820b3c110417580ee00dc410817506de017a0bac07700361f8c3cf86d1091e0d2c0534037829201dc0ba817d097220843cf8c530b4e094c19a831316d603b41a6826910f6097c1b782b30536215c56d819713e600da0bec0770fc605d400d814902fa328c1e387e300c20c6c1eb83e106be16cc1b783db0836095c215844d019a002a0bec82100c21e7c19a825f067e20f416d887b0bea078204ac3c7012a100c221417580b6041c0e5845900f206520a9c093107901de5fa89a70d66080c2f5405b803605241d58077104222f40be879f066a0b1c00d81490fc6016c0f7883c80b721ec3ba84b5066a13dc16d8cb5067606e4079895913f20e8c0fe817502a6195c0d3805a82fb20840be8333058f08040c6417d904203cc3f1878b087220f416d830106ba0dbc0be41d598a60e141818bd70952192c16f82c680ef0eac03b8375003605240ea801903320d8462b821880ef0eac00d807703320d86368881e80ef05240ea8077003608040c6819919e507561b0801a80ef029419181ad00ee075422c43ab803605245c288bd104221ec3ba83d30f3e0cd41f285a704022b544ee89f907560b8616e82e087cb20843cf88bd0fc6018412f833f0da2123c1f2831b06be176401743e5904220f416d88bd0f3e0cd443d89f9040a07860f0845887a71dd411d87e3040203e4258883d111e024c1e5c6d111ca052e1eb80c702950e1e1e5825e86c30664368848e863b0dd4485431b87ae1f8c44782d302950c1e171848884bf0e2412bc1cf08b1009e01383f6814f0de418e845880b71b94395805b0a1a029c292422b93ae21a46ce8482838b0714115422381e20862101c6d10035063625980f3060d025e0c88b4d0329006e5c283750036025c062c25f08b1006e062883d018a025c1a5879f068a20841b7805f08b2031404b834510420b6c1a5879f0036112c45088c90526063200dc38708b2031404b834510420b6c1a5879f06460524337887b0eea022445088c9052614bc223888f0636006c111417d89362022062c0c508b2025c0ed887106f9031622c809704be0dd414983d308b2076c04b836f04a60c8c1a2834b02fa080c06283610d960224225843b0a66136412b8d7b1495080e22c81db06de033603c8191019a06520bec34b07a611640ed86cb07ca02220bbc3bf08be25cc62a817709d5025e1ba809702fa1f8c0a4883d01a219bc19b85a710f60dbc22c88570142127c17188a11192109418d82030916088e09182591179034641e87e3066e140414980d1119105f624c86cb091e05f422c81db10e105f6365848f0582102422c83d30896088c0be8b508933025c365837502920de422c81db093212be41d844b0a5e112c16083d3044605f459f449988b2076c050836f066e169c33784991a2a21c442a82e3174627cc1f98b7f10ee109224cc66f066e169c68a849905c61a2c5d189f307e62dfc5748424893f127c05b805c89331404149884d01a312bc09588f0812f034424c809709730dd441e449986ea1f2204bc0d1012e0dd43c2409782920fc424c836f06ea20940d68097100d12661ba86cb121503460a480d10fc6085424c80bc89430efc1dd8894893308541f8846590420cb41b780a281a303441f8877f0d961e7415384b907cb0de41f2845887e307641a383f081a30344232877f0d96134c247841f83b2107a068c313035a034423287d70f8e1dfc27e80f306c61b2c2a4848f027e1f42232c313035a03440a4837908b2076c3658625103e0a9c225822302fa14bc160875a81ef111c3cb40d18626034407b84650dee0f2c23144818d96026a232c16706f2116414d8463068e1b2c04d82a707cb112c111817d0a5e0b0462d41798d96123a05ec16706de0de422c8377053602f41c440f782ce0c4c1b7837908b20ddc14d8389069a02f603c8195032203dc0ac81a901790506262829304b2050429640d182ce046c068834d07e103460b384d3020e0eb40bc8533031e0f94068442f818e2aba1f0c3d70b6618e21bec6cb01110d7e1eb83e0845708ac5a8432985d2129c30583d706fa11ba0c1c3a30942060c541423587760fb42534219840227ba10ac2350f3d074656c89f8833708042d3821882bf0f1c1dd81d081a314b40af829301a1052e20c84588293052c0cd81491acd066e194819b0f161e641af821510360cfc21f805e865320dc10a881b0652052446d835f06c6240c0cd835f042a206c06c80e901e61e6445b84d30daa11620cdc375106e052446d821510360d7c2498799106e1f740a488db042a206c0cd88b71296134c36588d9083f12b4299435f86be052e0a4814a87e30e241e5c37905350e6606c818e86bf052446d816707320d7c42843ad89a6041c25e435f8d8a052446d821510360d7c34582dd08b224ec0c843998292236c17bc6c506dd05ce17b817283c7001c14581e2867703c450e423b80c2)))) (q (q (ReplayFast.packedGroup 6 0x25ec0ba84d70a5a2dac2728398805f215c0a48003003a057447282a510420804025801b01f2242c347887b0eea059c2d38669027e223c1d1819b0e36036407280f500ea063c36c89f30ab605a43818539014d00760ae804b02ce052400185a7003619a4014821509762e6c02f887b11ca014401780c706d2130c051895112160284212864b068608441ac8d2d0039017e111830480a3052400185a7042a12ec014801b0cd22e6c0ae804b02ce21ec42b88e5005e028c4cb890b08f6043c1cf837f09e6180c38a805107a22bb405d402f829208042d384bb173603c44fe89dd16860b82001c01b0d8a012c0b3805f005205240ae848f0146066406387e3046e085425d80f1014a01ec001802f12a205d403c8448814b03c40cc833b014a23240ba84cb015d000e02580c7046e085407884bb02ce000c00d814900f600bc0ba84450876090c29782b10702144c1c1407b833221ec3ba85d9082e090c44785a507461c6c23a81fd040a115422b84fe80bf006c362804b00f61f8c030834508c5012e00d804b00522ab4014804b00ab006c0cc87ce809702ac0a4805f0b4e094c02a804b0052085425d80eb066e2e6c5bb8b5b0192057404d833d018e067c222883d0cae04441c080d304aa2322069c79102560b9c06941118c7618dc2c0860b08dd0326025821501d612ec0a4805f0b4e0cdc5ad8b7716862e6c05d83a300ae2d140528cc9146e0f8c20881fb0192115c39340c98096085407584bb0292017c2d3833716b62d0c5cd84f101762d1413881fb085102ee4478bf50e2e1ae202fc0ab00bd029625d8a0a80bf015402f807b0fc605741a2848f08ce0ac421d407b97ea1ae46d68035038901de1178a6b10ad017e025821501d60154014814900be05742d2871b091e0cf40fb87e308ee0d142ec80bb0539017e44787d1068a05f202ac0ab0096085402a81490b4e03ac014815d01460e145b5805f0bb21ae41b4883c80ab012c10a80eb014a01dc0ae848f033211143f180550702095421b4077814a00a40ae848f014606643f1844500aa17640cc887b0eea012c0888215029201ec41e82db00ee16443018a27119101de16d84fb09e203ac25d801b0cd2052403b820503fa2ac4628817f08d61544064864f0d1a1242088c215191201ec64640a58096085407584bb029202940ae8a0b02e90296025821501d612ec00d8669029200a427884fb02ba123c051817503320cd41a885a507461f8c3ba887b0e36060c23a807b040a07f43228457107a124436c86570ba21cb426f86bc8097006c0258029054a01fe363809a8097006c362804b04a601fc05281ac80ff012c014801b0d8e01fc05140db8332029441d40a3860a208203fc1490b4e03cc100871b02ea04fc10c88e48097006c024c6c50d8e123c0cc80c7046e1f8a014c01b0d8a006c0148049028e04fc36380a88093006c362815d029a00a40248149044202a401481d909a61f4c4a8404982aa0b2c6d687d48053006c362802880770cdc1968784805300ec0aa815d005223940908215007605540ae807f029a0124129883d11ca215c279804a80ff01740a6833702ea015c03f8049029e0bb466c877510f620f447280a301b2036c073830f08fe07dc2628349110a232414c823102561b6438581508147012466c883d029a0cdc02b8253062a012e02588c880ff059c08d4049867208fa01dc01b0d8a057401d864311ca01240a4814d04a62b2c03f8369014501fe10a815d029a094c17d834d02dd00ee0ae8215029a094c565807f02ea00ec06c80e902ce065403c897c80770524100888500760444181417585062232088c1490b4e0804325855b071a0d244428357192e0a6443a870a80ff053410a815d04a62b2c17d834d02de242c0b38111097e01fc0ba8173919213cc42b416f829203a402f8b6b04e620ea088c1490402036408880ff16d60c0c3af82dd122501f657e8173032a12140c7807d02de0e520a6c14d02bb1b1c00d407f83e6065403f815d064a08aa0becdad043505d6261819482d703fc08887ac82bb05740ca415590422fd45b786b8824313440f58049018e04840b5870f03b6055413b828d03ce08a40404147828e0eb20a6c01b0d8a123c0cc87e30e7206640a688210f3e01ec41e82db02ea05f40cb85b3098a12ac22087b082fb0664410879f107a0b6c43d817d032f2284464417d88ba1314020817d02ce12fc16a852d0a660c24608417d85b6052419a85f5057a017a0bac19900f620f40a68821088a134412183810a52143c10388c8829b02141a284c681571b1400d40a784f22e6204ec6c9003501de19a81d080971314156888905aa11040e3870f0586099a024c167024100f61a281dc806f031c12f401b806e1b3400d40378036052401b8b8500ee029c25c803d009206e405588bd127a027406c8d7480930c4c024403d866e130419c883d009606e45eb80ab117a027406c80db007a02d61b78856813b0cdc26085a704a62cb404e814c815721ec3ba8187143e223c1a983ca80970ce4024403d8cde0cdc26085a704a621ec01e809d09c10126651836f10ae20f433783370982169c129887b01560124089804b0472157401e8306809720f41b78857015601240898291018e18ac19b866f174627cc26085a704a61dd40a5888f00ae02d4178830f03ee0d2402583f307c6) (q (ReplayFast.packedGroup 6 0x69424b4029820a002e21081de8003038c07f8000800b091c0ca4001805201440468001000a134c005813903b2058402c81db00be025400980b305b21eb202cc0c901b62252002c13500030014014800080a7117c17c818f028e102a005c05109a60f1c04681d3032e043c0978169001607540e7810708be0efc160817709d6023c0ce844f00e5002e0468197021e04bc0d983f9039e0be41ca400180a2002c02c86cd09a60764029836306de0584365800102a10586160852c82a3215409c8d7b14de014418080d904da2a040fb805e828b023421e8bc5081d04e61e38051011a13540c1817f012a2274009814308be0e5c035c0fb0371016602c8050800b00a41e38051028a02340028139104e21ec035866f10821a2c57441399016001207fc02906e90146014837500a102b61c6838f10b6017407f4051815a0144071887a80a3038c0148005027202b43cf82fb107a0cbc02881f7025e28b41a680e9070d0146056879f05f601440a0ca45016904e605681358052328c005c3d7034e002a014c0e3005103fe2d78b94815b1b141e380ad104e1e2409a81f702c604bc07f880a826b19bc1c9838d07220e3c046817f026a216c02e88770b562c5442083df00ae1f340cb83f9039e043c17c838a815b1a8c056407d80fa0222056c0ad03ee1b340028029025e04e45db80ff85f60d3454a82db01fd04e6046803f03f60f5c04a842b036d03fe5468386815b1b340028029026a0bec02886cb01fd01460bf83c7011a0e1c0a0834d07aa065c08781b300a210f41228394812b050c009812f078e023444e839702c202b409c83bb08060a5404a410789a60234083831104da198c32d870102a2073c0e8822680a7134c083817d00a5073e06b815b027100a601481bf8d8a013a0c7c6a100dd05c624987c881ff20ec249879c80a303fc0d9819702b604e4030808d021e05c40c781bf039e01b404f824704dd00a60b48050800b00a400281a185d60ce40e140038342000a100c505000500be017820883fb2bac00141298252000a00fc02f003d037601780dc83f70afc001413b8276000a0f9c2b7000507be24680028203040400141ed84c2000a0e9c1d3000500c6018800283d7100400141cd839a000a0b6c16d0005050e0a18002825f04bc00140238046000a0f4c2850005079612d8002821b0434001416382c6000a05fc0bf000506060c0800283b7108c00141d5875e000a000c001000507461b880028397084c00141c78662000a009c013000507160f2800283870aec00141b996f6000a0d9c3ff000503be0778002835f083c001406f80de000a010c021000504d609a80028353089400141a788a2000a0bdc17b0005067e1e280028317062c001408b8116000a0c4c1890005066e5a48002832f16c4001419590ba000a046c08d0005060e2c1800282ff1884001417d885a000a01fc03f000505be0e1800282d30ea4001416187b2000a0afccaf0005033e067800282bb2e0c001415b879e000a0aac3cd000505461b58002829f0ecc001414d8762000a0a4c9b30005051e4e28002827333ac0014133845a000a095c4310005049e1448002824b0bd40014123930e000a090cc730005046e59a8002822b0b9400141138592000a088c02f080d04160828002821f274c00140f59402000a073c28f00050396140800281b7087c00140d78ad2000a06ac5bd0005034e1de8002819307b400140b38abe000a057c3c1000502b62b180028157159400140a78ad6000a052c56d0005028e2a28002813b150c0014091835e000a03ec5bf0005018e1da800280970ee400140118b82000a002c8210052012c002882103ea000c2c2808d007e0afc0b081af0ac60f54211824b1342231407d8133129a021c008404b83ea012c3e38585000600fc0198783011a05840d78135101e1ffc0fb80570b5e0e7444283df045e08ca025c0030b0a1dac19f80ee8053012c03180290f3d01d61f5800280c7018c025807480f72ef4001407580060fac36580ac80d7000c1768265029e19942368d5b0d42070a031c04b0f061b1402c800b03e9017e001808d0ad61bd467582a10af6057a02cc0030b6204bc030834b00c609d202ac3bf07761d6a029c1d909a6041c0c7892700fa06a43ac80728097012c0018821011a058c1308053078e015408a83fd0f5a049433283170941015600182610522096c66687ac80a7000c41083eb009f1b1c472404b8096013c02a86cb00061b34035805d028a00ec12986c500160dbc41d8771184e223442a866f00ae27cc01388c7094a09641e4812300a6016202ac6cd0d96000c08981e904a6023448586c5078e002c02a88c709e6215202ac00305da0ba418781270cc9009e02b812b062a1fd40a880e70366009a028c6c900060adc01f81af018e035c319404f84a607d4362800b8006023401f82bf078e0f5c22c842b0886103c005809105ae106412683d507f6179a025c6cb091e000c0d7837b07d61f1a017c54d000500163c583410992222c09c800506423012014c2cb1041007620e80b28037013c1ef4003813a006c0018029155a00a402a800380060074199804b06460cb411f867c803b006c362804b02ce057400e805111ca00bc13984c312a2112c06a815b0a65014600e815d0096059c00180290292066419e83050d720c7c06d85d90bd6) (ReplayFast.packedGroup 6 0x6c00483f1003600240008011068e008c02f82cd0165004608680270135002600d86c500121b2c00940038002003c0ec84d7000a00441a58002805b003c0ec84d7052614b2009c0050026009c45d881f0262231a004c00f09ae012c0bd81f303d21b2c0e5400380d21d0c0018008804f003c09f402582c62db401740218002062c093843b055e010a00dc6cb00360014010801f05fe09043ce4021801e00b445d4013801e132c009401f801e00b200dc00f09a2006c0e681848037000400d80450d8a003c268804b000a07140be8461022e009408184588037003c36284d100270a4c05b8458801f003c36680b10d9a006c464800510420924366800f1946135402580128037003c36680b10036290c028401b800220841ed8775000a20f421c801b117a12cc27b80f300461f8c2ce8239031a07fc0fc8be908e5006e41e84cf000a11a402581e91482036407d810b00360edc481835d10ae014c0b7401b800206243f1804b059a2394009c0d50061003e009801b0d9a1e7c00781a10fc6232441e826b0001003e00286cd0f3e004c464801b0022085c1a28129061a003c06c88bd09ee2872007c2170042003c32986590cc2199c186401b80260014366879f11922084074801b03ae00d200dc821000a09244108005064e006c41e40138d9a007c0308133004e000423786d10026026a030c011042e0d1416886c908b1007e01380050f3e20840748335107a00d436486d1025e007a01ac001107a0cd4260887b0fc611bc653829f145a03b45968082801f085c0cf4005806a003c00284d700c20dbc0394061801e00b40274035801e001426b86c505ee01ca002c00f00c60014030879f006a01960008337107a00b447282cd06de0592002c005005e01843f1400586722db4002821c80c30184016848080c7018c007802d11ca019c03286c706e9019600087e3107a0d34032406782ce00b4027806680c7003c031825300160f6c01681f500ea1b143658375000216743b8883b0f3a21dc24a8239097627f40ff81f917d2030c06e4075805a01841794065859a0e1a031c00f02f200b606a802c80c3012c26881cd090a0e8423e40518682019408e400f8002003c01180270d9a11bc65180138c16024406380d50c65003e0078012807f0efc0b6400f8d9a003a01ac33916ca06f4696400f810e328c0b1809101aa0524052800f072900be0088035068a044a009c013004f1b241ba401f81120b4c008845903562a6a009c001004e004c00f86cd107a11e43f1401f802204bc00f86cd0f3e2084017815b112900be0788061005e00fc0008007025e05540488181073a03d40f381df024a25bc2bf827700f22324072809f07d20142017c40d005e00fe3688088805f0004097801102aa02440f3857f05160394155813c804f0da4000801309660f6c00c86cd0eea1e7c410883d098603c416d8027069a1f8c23786c9006e27e447281ff03f218440da8b2d0221009e000801100c204bc14b82b904a219c44a8401380262aaa00fc12f0022032403140138d9a007c05180130336328a00fc04b02d6120c32a848310d2197c32d845f0e02076c09d80c916bd006e19f802100220184097812102460b44532839a800b0bc407e830a8003038c00281a1000a0dd400f801b000a1e2c0008a0d0d8a22f43f180f306d210cc42b401f803603e4002401b800a0dd4000800501b6006c1b48a0d0d8a22f410a885705ba00fc4fc401b800a161419180ef0015003e06981430149002e6468acb0f05001607180048013032c08f400580ea20f404a80050016016c3f1832d0cde000400f809b034621ec3ba88bd01620dbc10a885709760b8c5d189f3001e00240758b77111e009c370801b0849003e03a883d012a0014005805b0fc60cb4337836f10ae000445e801f0136068c058821513e62e8c06884bb10f61dd417d816700fe14bc039888f086a136402b8137090e037c1f186e1074a00ba004c001035e002400781190521021e17880fd03c901fe0c18167078e023400482ef038e021c0c884588013022c0648183011a058c06b815b035e0f1c0a2839500120efc5d94075812a00140058001003e1202005c005000201d403f4005812a00140668097001606b405f80b5107902fe00f8bb706c623d4000801f05e5002e04b80cd000a002c41e8439016b000445e88390169002e005837c812f03340028001012a02fc0d686c5117a20f407982db012e0c0c01fc1f7009e000401f80c70053024401440978306025a066c0951042283400086cb01ed01ce0b380cd0a59001607f800500e503de17f801f807e052c00f4073812a059c039836f070e0d3407b80cd0a5a14bc0ac81c8819b059c066845881ef03dc22c40ff81b6000404686c50d8e239401f811480370e9400d40db8306025404bc1bf005b111406380910c75007e00f808d07ae06a4215401f878e02341eb828680170f5c0d34005847602fc00f809506de0014016800100160de422c80db00f2078c04b40bf8d8e05a4044406780c2019c22c401f812a007c0448445019d007e1ed82530d96007a059c1c3082a2e3201ac345006a02140de82f102360e5204ac0e30d921b340398ca280c7018c052408f8d9a2082039c3d7007e02442134005878e0fd4002405f837a2414390821d07cd002e000812f00c2002c05f40518a3a))) (q (q (ReplayFast.packedGroup 5 0x1400486cb000e07641bc8459095e000405e836301260044247841f1512134c3eb401183b201f400d8088800f1b2c00088070006203c40f80070f8e06b411c800b102e133420f400b93fe0002003c1d900fa006a002c00500120dd2002c007000a085400480e302822082003c001001e19ac00480030022001410a801901c620843ba887b111e20f41b78d7b10ae2e8c000845903c20c64050823d18bd0016365800906ea000c0078009000e094c005834d004200040018039003e01041c38363087e35ec6d0830101d2038462b878d0f0a004c25282390a7a2f6c00240218002203c3c1881f100e08e464c82a71a72205c25382b304ba0152008c0010082221c252801080370b4c22c844b056a18e2003c00906ea003c004848f00421dfc00381710035008625680ce800f000424780090006203c3e380330b360dd400780070035002600480210d8a1b1c01180e311ca22cc00080e302a5008600486c50d8e003c01040239042066440f4021800605d412980e311ca031c0108167085e0dcc4be844b00f203040a680708043038c410821504a603a4522835710ae06c41b4842e803f02b43c44009801e012436380088023017423887928013000424780c7001e000c020800900ba221c3c6877f096e01f40c0812f0f2607ac02681ef0a1e316a004c009001e1b14000848f0332000c44787e30b36001e00080c7012201f40aa80cf025e18cc0f5839d086a112c1f1804701ce09bc19f857f055e09440f8800701010026247800f033232cc067844b00fa08ec4be8008801f1b4407186c906ea24e400086c9001e023c00881ad0d9a20f455087e28027000465882630e660a7c30940118002000c1a5807d05a602e41f68108801f1b241ba801108d2000c00f86cd111e1e7c0c3800f03b90046364837500061b24009801f1556023c00880c7004207742548cfe8043024403e812f019e075431980ab089a0fbc10086f2803f1b2449c801b806e0d3403e80098012003a009c00311e5003e001808905a6003a008c48f0f3a12a4446400f825e022403e80288013000416980030122055409781df015e079c03c857f00da09ba001c0e3000500163ca8a451099000e0048013016200040088013001221ec3ba800f000a20841ba883d003622f4016801f000603cc46488e50fc611bc25184530c1a11d4548841309e20f74653812d1201006e0f4817b09ae073402c81db0e0201ac3d640038f16000a009c009001e1e7c00d80130fc60dd40324013804a004a00dc01300121e7c007801b0fc60684032401b8026003c01081ba80270024008879f1042050400240118012007c0274009801e) (ReplayFast.packedGroup 4 0x85c03e812705a608bc05c8c2307de23241008251076e02ac06b820d070208a43a8803e800f1b2c000800b0006001c415878500ae166c004883b063a1b3400a80010f0a000c4158009000a058c0488019106609ec1ad81ed02020e740fe80a6802b00241b7400b800e0024002805b0f91001e36580010012001c01d82390d9a008c00587310012005400f8001065607dc1b780191099008e000800306de1cc4422401f86de1e1a00ac00100120014001835501361e7442a83b708ba0cac17682e900de199c6094007801200142478007001e1dfc00a84f30fb2058c1a780198122031c0f381df0002000c02084a5046a10840ae8377051500561b787ca801f0b4c002834502be00141a2800302ae0212004c6c70d8a002400280b103320052004c6c500320004362800f0d92038c472800908f1006e00180ba801f001424781990fc61e7c1b28127065e01da004c001000a02440b180c703ce09f4127895100861ba2003c0050d4600f42478001000a058c04880c7037a070c03d81e703be0bc42bf802b024e1c82002c00906ea003c00281d90012001c00d81ad0046007c14981928047001c010c0e31079007e00180e30002223c3f18c071191006e0078009000a0d2c0624019907a066441d4013919206644634011891e06643f14007801e)) (q (ReplayFast.packedGroup 3 0x44315800d04c6182c002804108b612942538659077e058c0a740118002094c002801b015232640cc80130652058c00c400f81c6000400480070016003c3158215065e000c002804110f61f8c10b8365068a215c1718011094a0a4c1db8015003a07040f0809d080a174c00b83c3014d00760008009076e001400180410cba196c1dd830d093a151c04c8c0e802b000400483b7052600140018041094e197432d8379061a303c24e4011800a0d940b9400f891e003c008400b800e002c36880a90002098c30580050006058c09580c703be007431b400b8da200040038009000a000c00d848f03321e7c3f1803d065e) (ReplayFast.packedGroup 1 0x140d080090006038c366800101620012001c00507e20006003802101c60004001800f04a60024003800b042a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446918 : (runProg 6 (evenMask 217) (s2446918,get4 s2446918 0) p2446918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h58 h60 h64 h94 h95 h96 h110 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446918 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4013 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z879,(R u101 Z1889 101),Z2796⟩,⟨⟨(R Z295 u69 69),Z4102,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1056,(R Z2167 u122 122),(R u121 Z3041 121)⟩,⟨Z476,(R (R Z1311 u58 58) u154 154),Z2382,Z3501⟩,⟨Z664,(R u95 Z1598 95),Z2641,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,Z906,(R u101 Z1938 101),Z2843⟩,⟨⟨Z334,Z4121,Z334,Z334⟩,(R u71 Z1161 71),Z2225,(R u121 Z3150 121)⟩,⟨Z492,Z1391,Z2434,Z3668⟩,⟨(R u95 (R u71 Z739 71) 95),Z1724,(R u60 Z2658 60),Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4051,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z944,Z2051,(R u57 Z2922 57)⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,Z1215,(R u60 Z2242 60),(R u95 Z3257 95)⟩,⟨Z544,(R u96 Z1426 96),(R u121 Z2516 121),Z3898⟩,⟨Z788,Z1758,Z2689,Z3978⟩⟩,⟨⟨⟨Z183,Z4083,Z183,Z183⟩,(R Z996 u148 148),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨Z446,Z4160,Z446,Z446⟩,(R u57 Z1245 57),(R u101 Z2313 101),Z3328⟩,⟨Z595,Z1510,Z2586,Z3923⟩,⟨(R u1 Z823 1),(R Z1843 u164 164),Z2764,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4018,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z889 u22 22),(R u101 Z1896 101),Z2804⟩,⟨⟨(R u7 Z316 7),Z4107,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1073 u69 69),(R Z2191 u171 171),(R u57 Z3111 57)⟩,⟨Z480,(R (R Z1336 u94 94) u122 122),Z2404,Z3546⟩,⟨Z683,(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2645,Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4037,(R u65 Z65 65),(R u65 Z65 65)⟩,Z910,(R u37 (R u7 Z1973 7) 37),Z2858⟩,⟨⟨(R u7 Z342 7),Z4125,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u95 (R u71 Z1169 71) 95),Z2230,(R u64 Z3173 64)⟩,⟨Z499,(R u60 Z1398 60),(R (R Z2482 u110 110) u128 128),Z3745⟩,⟨(R u71 Z746 71),Z1729,Z2663,Z3963⟩⟩,⟨⟨⟨Z153,Z4055,Z153,Z153⟩,Z952,Z2056,(R u57 Z2926 57)⟩,⟨⟨(R Z410 u137 137),Z4145,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1221,Z2253,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z548,Z1434,(R u121 Z2529 121),Z3904⟩,⟨Z795,Z1765,(R Z2699 u124 124),Z3982⟩⟩,⟨⟨⟨Z187,Z4088,Z187,Z187⟩,Z1005,Z2117,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z452,Z4167,Z452,Z452⟩,(R u57 Z1253 57),(R u101 Z2322 101),Z3382⟩,⟨Z599,(R u96 (R u95 Z1580 95) 96),(R Z2591 u122 122),Z3927⟩,⟨(R u65 Z845 65),Z1859,Z2780,(R Z4000 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,Z895,(R u37 Z1908 37),Z2813⟩,⟨⟨(R u71 Z321 71),Z4113,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1125,Z2201,(R u121 Z3132 121)⟩,⟨Z484,(R (R Z1340 u94 94) u122 122),Z2411,Z3632⟩,⟨(R (R Z702 u94 94) u110 110),(R u37 (R u1 Z1677 1) 37),(R u60 Z2649 60),Z3950⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,Z919,(R u101 (R u71 Z1999 71) 101),(R Z2906 u128 128)⟩,⟨⟨(R u71 Z362 71),Z4131,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u95 (R u71 Z1175 71) 95),Z2234,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z519,Z1408,(R Z2486 u128 128),Z3816⟩,⟨Z758,Z1737,Z2674,Z3969⟩⟩,⟨⟨⟨Z158,Z4059,Z158,Z158⟩,Z969,Z2064,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z424 65),Z4149,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u96 Z1225 96),Z2260,(R u64 (R u60 Z3281 60) 64)⟩,⟨(R Z571 u140 140),Z1456,Z2551,Z3913⟩,⟨Z799,Z1791,(R u37 Z2712 37),Z3987⟩⟩,⟨⟨⟨Z191,Z4092,Z191,Z191⟩,Z1020,(R (R Z2138 u58 58) u170 170),(R u57 Z3012 57)⟩,⟨Z456,(R u121 Z1271 121),Z2336,Z3388⟩,⟨Z632,(R u96 (R u95 Z1584 95) 96),(R Z2615 u179 179),Z3931⟩,⟨(R u65 Z854 65),Z1868,Z2786,(R Z4005 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4027,(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,(R u101 Z1932 101),Z2836⟩,⟨⟨(R u71 Z330 71),Z4117,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1135 7),Z2220,(R u121 Z3142 121)⟩,⟨Z488,(R (R Z1363 u31 31) u155 155),Z2418,Z3651⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1703 65) 101),Z2654,Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4045,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z926,Z2029,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z367 71),Z4135,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,Z2238,(R (R (R (R Z3210 u94 94) u110 110) u122 122) u128 128)⟩,⟨Z529,(R u96 Z1421 96),(R u57 Z2493 57),Z3866⟩,⟨Z771,Z1752,Z2680,Z3973⟩⟩,⟨⟨⟨Z162,Z4064,Z162,Z162⟩,Z982,(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨⟨Z440,Z4154,Z440,Z440⟩,Z1235,(R Z2273 u124 124),Z3321⟩,⟨Z588,(R u95 Z1487 95),(R (R Z2563 u58 58) u178 178),Z3919⟩,⟨(R u96 Z803 96),Z1817,Z2753,Z3991⟩⟩,⟨⟨⟨Z287,Z4096,Z287,Z287⟩,(R (R Z1046 u5 5) u22 22),Z2152,(R u121 Z3036 121)⟩,⟨Z469,(R u121 Z1280 121),Z2346,Z3472⟩,⟨(R Z647 u69 69),(R u96 (R u95 Z1589 95) 96),Z2627,Z3937⟩,⟨Z866,(R u37 Z1875 37),Z2792,(R Z4009 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4015 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,Z880,(R u101 Z1891 101),Z2797⟩,⟨⟨(R Z296 u69 69),Z4103,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1058,(R (R Z2168 u110 110) u122 122),(R Z3050 u124 124)⟩,⟨Z477,(R (R Z1312 u58 58) u154 154),Z2383,Z3521⟩,⟨Z671,(R u95 Z1605 95),Z2642,Z3942⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4033,(R u65 Z62 65),(R u65 Z62 65)⟩,Z907,(R u101 Z1941 101),Z2850⟩,⟨⟨(R u7 Z339 7),Z4122,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u95 (R u71 Z1163 71) 95),(R u60 Z2226 60),Z3158⟩,⟨Z493,Z1394,Z2435,Z3670⟩,⟨(R u71 Z740 71),Z1726,Z2660,Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z945,Z2053,(R u57 Z2923 57)⟩,⟨⟨Z387,Z4141,Z387,Z387⟩,(R u96 Z1217 96),(R u60 Z2243 60),(R Z3258 u128 128)⟩,⟨Z545,Z1428,(R u121 Z2519 121),Z3900⟩,⟨(R u96 Z790 96),Z1760,Z2692,Z3979⟩⟩,⟨⟨⟨Z184,Z4085,Z184,Z184⟩,Z1000,(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨Z447,Z4161,Z447,Z447⟩,(R u57 Z1248 57),(R u101 Z2316 101),Z3351⟩,⟨Z596,Z1519,(R Z2588 u122 122),Z3924⟩,⟨(R Z833 u145 145),(R Z1844 u164 164),Z2765,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z891,(R u101 Z1898 101),Z2806⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4109,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1075 u69 69),(R Z2193 u171 171),(R u57 Z3112 57)⟩,⟨Z481,(R (R Z1337 u94 94) u122 122),Z2406,Z3547⟩,⟨Z689,Z1659,Z2646,Z3947⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4038,(R u65 Z66 65),(R u65 Z66 65)⟩,Z913,(R u37 (R u7 Z1974 7) 37),Z2859⟩,⟨⟨(R u7 Z343 7),Z4128,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1171 71),(R u60 Z2231 60),(R u64 Z3174 64)⟩,⟨Z503,Z1402,(R Z2483 u110 110),Z3752⟩,⟨(R u95 (R u71 Z748 71) 95),Z1732,(R u60 Z2664 60),Z3964⟩⟩,⟨⟨⟨Z155,Z4056,Z155,Z155⟩,Z958,Z2057,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),Z4146,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u96 Z1222 96),Z2254,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z555,(R u96 Z1437 96),(R u121 Z2532 121),Z3905⟩,⟨(R u96 Z796 96),Z1773,(R u37 Z2703 37),Z3983⟩⟩,⟨⟨⟨Z188,Z4089,Z188,Z188⟩,Z1017,Z2122,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z453,(R u121 Z1265 121),(R Z2325 u110 110),Z3384⟩,⟨Z626,(R u96 (R u95 Z1581 95) 96),(R Z2592 u122 122),Z3928⟩,⟨(R u65 Z847 65),Z1865,Z2781,(R Z4001 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4024,(R u65 Z33 65),(R u65 Z33 65)⟩,Z897,(R u37 Z1910 37),Z2830⟩,⟨⟨(R u71 Z322 71),Z4114,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1126 u94 94),Z2217,(R u121 Z3136 121)⟩,⟨Z485,Z1341,Z2412,Z3641⟩,⟨(R (R Z703 u94 94) u110 110),(R u37 (R u1 Z1678 1) 37),Z2650,Z3951⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,(R u101 (R u71 Z2000 71) 101),(R Z2907 u128 128)⟩,⟨⟨(R u71 Z364 71),Z4132,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1182,(R u60 Z2235 60),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z522,(R u60 Z1409 60),(R (R Z2487 u110 110) u128 128),Z3821⟩,⟨Z759,Z1749,Z2676,Z3970⟩⟩,⟨⟨⟨Z159,Z4060,Z159,Z159⟩,Z970,(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z430 65),Z4151,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u96 Z1226 96),Z2262,Z3317⟩,⟨(R Z572 u140 140),(R (R Z1469 u31 31) u157 157),Z2553,Z3914⟩,⟨(R u96 Z800 96),Z1799,(R u101 Z2729 101),Z3988⟩⟩,⟨⟨⟨Z247,Z4093,Z247,Z247⟩,Z1021,(R (R Z2140 u58 58) u170 170),(R u57 Z3013 57)⟩,⟨Z459,(R u121 Z1276 121),Z2340,Z3390⟩,⟨Z635,(R u96 (R u95 Z1585 95) 96),(R Z2616 u179 179),Z3932⟩,⟨(R u65 Z856 65),Z1869,Z2788,(R Z4006 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,(R u101 Z1934 101),Z2837⟩,⟨⟨(R u71 Z331 71),Z4118,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1139 7),Z2221,(R u121 Z3143 121)⟩,⟨Z489,(R (R Z1364 u31 31) u155 155),Z2420,Z3661⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1704 65) 101),(R u60 Z2655 60),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4046,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z932,Z2030,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z368 71),Z4136,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1210 96),(R u60 Z2239 60),Z3211⟩,⟨Z531,Z1422,(R u57 Z2497 57),Z3868⟩,⟨Z776,Z1753,Z2683,Z3974⟩⟩,⟨⟨⟨Z164,Z4079,Z164,Z164⟩,(R Z992 u148 148),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨⟨Z441,Z4156,Z441,Z441⟩,(R u57 Z1239 57),(R Z2274 u124 124),Z3322⟩,⟨Z592,(R Z1498 u94 94),(R (R Z2565 u58 58) u178 178),Z3920⟩,⟨(R u96 Z804 96),Z1818,Z2754,Z3992⟩⟩,⟨⟨⟨Z289,Z4099,Z289,Z289⟩,Z1050,Z2158,(R u121 Z3037 121)⟩,⟨Z470,Z1288,Z2347,Z3488⟩,⟨(R Z651 u69 69),(R u95 Z1590 95),Z2630,Z3938⟩,⟨Z868,(R u37 Z1879 37),Z2793,(R Z4010 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,Z884,(R u101 Z1892 101),Z2798⟩,⟨⟨(R u7 Z306 7),Z4105,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1067,(R (R Z2169 u110 110) u122 122),(R u57 Z3106 57)⟩,⟨Z478,(R (R Z1314 u58 58) u154 154),Z2389,Z3524⟩,⟨(R Z675 u142 142),(R u96 (R u95 Z1637 95) 96),Z2643,Z3943⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,Z908,(R u37 (R u7 Z1962 7) 37),Z2855⟩,⟨⟨(R u7 Z340 7),Z4123,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),Z2227,Z3166⟩,⟨Z496,Z1396,(R Z2457 u176 176),Z3689⟩,⟨(R u71 Z742 71),Z1727,(R u60 Z2661 60),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4053,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z947,Z2054,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z389 1),Z4142,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u96 Z1219 96),Z2250,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z546,(R u96 Z1431 96),(R u121 Z2523 121),(R Z3901 u22 22)⟩,⟨Z791,Z1761,(R Z2697 u124 124),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z185,Z4086,Z185,Z185⟩,Z1001,(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z450,Z4163,Z450,Z450⟩,(R u57 Z1250 57),(R u101 Z2317 101),Z3352⟩,⟨Z597,(R (R Z1521 u22 22) u32 32),(R Z2589 u122 122),Z3925⟩,⟨(R u65 Z840 65),Z1857,Z2770,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4021,(R u65 Z26 65),(R u65 Z26 65)⟩,Z892,(R u101 Z1901 101),Z2807⟩,⟨⟨(R u71 Z319 71),Z4110,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1123 u94 94),(R Z2194 u171 171),(R u57 Z3116 57)⟩,⟨Z482,(R Z1338 u122 122),Z2408,Z3601⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1666 1) 37),Z2647,Z3948⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,Z914,(R u101 (R u71 Z1988 71) 101),(R Z2882 u184 184)⟩,⟨⟨(R u7 Z344 7),Z4129,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u95 (R u71 Z1172 71) 95),Z2232,Z3178⟩,⟨Z509,(R u60 Z1403 60),(R (R Z2484 u110 110) u128 128),Z3753⟩,⟨(R u71 Z749 71),Z1734,(R u60 Z2665 60),Z3967⟩⟩,⟨⟨⟨Z156,Z4057,Z156,Z156⟩,Z964,Z2059,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z418 65),Z4147,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u96 Z1223 96),Z2256,(R u64 (R u60 Z3276 60) 64)⟩,⟨(R Z569 u140 140),(R Z1444 u124 124),Z2541,Z3906⟩,⟨Z797,Z1787,(R u37 Z2706 37),Z3985⟩⟩,⟨⟨⟨Z189,Z4090,Z189,Z189⟩,Z1018,Z2126,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z454,(R u121 Z1268 121),Z2330,Z3385⟩,⟨Z628,(R u96 (R u95 Z1582 95) 96),(R Z2593 u122 122),Z3929⟩,⟨(R u65 Z849 65),Z1866,Z2783,(R Z4003 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4025,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z899,(R u37 Z1911 37),Z2833⟩,⟨⟨(R u71 Z327 71),Z4115,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1127 u94 94),Z2218,(R u121 Z3137 121)⟩,⟨Z486,Z1355,Z2414,Z3644⟩,⟨(R (R Z704 u94 94) u110 110),(R u101 (R u65 Z1692 65) 101),Z2651,Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,Z2011,Z2908⟩,⟨⟨(R u71 Z365 71),Z4133,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1201,Z2236,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u128 128)⟩,⟨Z523,(R u60 Z1410 60),Z2488,Z3823⟩,⟨Z765,Z1750,Z2677,Z3971⟩⟩,⟨⟨⟨Z160,Z4061,Z160,Z160⟩,Z973,(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z431 65),Z4152,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1227,Z2264,Z3318⟩,⟨Z573,(R (R Z1470 u31 31) u157 157),Z2560,Z3916⟩,⟨(R u96 Z801 96),Z1813,(R u101 Z2736 101),Z3989⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4094,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1022,(R (R Z2141 u58 58) u170 170),(R u57 Z3014 57)⟩,⟨Z460,(R u121 Z1277 121),Z2341,Z3427⟩,⟨Z644,(R u96 (R u95 Z1586 95) 96),(R Z2618 u179 179),Z3935⟩,⟨Z859,Z1870,Z2790,(R Z4007 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4029,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,(R u101 Z1935 101),Z2839⟩,⟨⟨(R u71 Z332 71),Z4119,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1141 7),Z2222,(R u121 Z3144 121)⟩,⟨Z490,(R Z1365 u155 155),Z2421,Z3663⟩,⟨(R u71 Z733 71),Z1712,(R u60 Z2656 60),Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4048,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,Z2035,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z369 71),Z4138,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,(R u60 Z2240 60),(R (R Z3237 u31 31) u191 191)⟩,⟨Z535,Z1423,(R u57 Z2499 57),Z3896⟩,⟨(R Z782 u32 32),Z1754,Z2685,Z3975⟩⟩,⟨⟨⟨Z181,Z4080,Z181,Z181⟩,(R Z994 u148 148),(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨Z443,Z4157,Z443,Z443⟩,(R u57 Z1242 57),Z2276,Z3325⟩,⟨Z593,Z1506,(R (R Z2567 u58 58) u178 178),Z3921⟩,⟨Z811,(R Z1839 u164 164),Z2755,Z3993⟩⟩,⟨⟨⟨Z290,Z4100,Z290,Z290⟩,Z1051,(R (R Z2164 u110 110) u122 122),(R u121 Z3039 121)⟩,⟨Z472,Z1305,Z2348,Z3495⟩,⟨Z652,(R u95 Z1592 95),Z2632,Z3939⟩,⟨Z873,(R u37 Z1880 37),Z2794,(R Z4011 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z885 u22 22),(R u101 Z1895 101),Z2799⟩,⟨⟨(R u7 Z315 7),Z4106,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1072 u69 69),Z2170,(R u57 Z3110 57)⟩,⟨Z479,Z1317,Z2401,Z3545⟩,⟨(R Z678 u142 142),(R u96 (R u95 Z1638 95) 96),Z2644,Z3944⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4036,(R u65 Z64 65),(R u65 Z64 65)⟩,Z909,(R u37 (R u7 Z1971 7) 37),Z2856⟩,⟨⟨(R u7 Z341 7),Z4124,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),(R u60 Z2229 60),(R u64 Z3172 64)⟩,⟨Z497,Z1397,Z2466,Z3696⟩,⟨(R u95 (R u71 Z745 71) 95),Z1728,(R u60 Z2662 60),Z3962⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,Z950,Z2055,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z398 1),Z4143,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1220,Z2251,(R u64 (R u60 Z3269 60) 64)⟩,⟨Z547,(R u96 Z1432 96),(R u121 Z2525 121),(R Z3902 u22 22)⟩,⟨(R u96 Z794 96),Z1763,(R Z2698 u124 124),Z3981⟩⟩,⟨⟨⟨Z186,Z4087,Z186,Z186⟩,Z1002,(R u121 Z2109 121),Z2999⟩,⟨⟨Z451,Z4164,Z451,Z451⟩,(R u57 Z1251 57),(R u101 Z2320 101),Z3372⟩,⟨Z598,(R (R Z1524 u22 22) u32 32),Z2590,Z3926⟩,⟨(R u65 Z843 65),Z1858,(R Z2776 u22 22),(R Z3999 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,(R u101 (R Z1904 u69 69) 101),Z2811⟩,⟨⟨(R u71 Z320 71),Z4112,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1124 u94 94),(R Z2195 u171 171),(R u57 Z3118 57)⟩,⟨Z483,(R (R Z1339 u94 94) u122 122),Z2409,Z3613⟩,⟨(R (R Z701 u94 94) u110 110),(R u37 (R u1 Z1672 1) 37),Z2648,Z3949⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,(R u101 (R u71 Z1997 71) 101),Z2888⟩,⟨⟨(R u71 Z361 71),Z4130,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1174 71),(R u60 Z2233 60),(R (R Z3183 u58 58) u190 190)⟩,⟨Z512,(R u60 Z1404 60),(R (R Z2485 u110 110) u128 128),Z3756⟩,⟨(R u95 (R u71 Z751 71) 95),Z1735,(R u60 Z2667 60),Z3968⟩⟩,⟨⟨⟨Z157,Z4058,Z157,Z157⟩,Z968,Z2060,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u65 Z421 65),Z4148,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1224,Z2258,(R u64 Z3278 64)⟩,⟨(R Z570 u140 140),Z1447,Z2547,Z3908⟩,⟨(R u96 Z798 96),Z1788,(R u37 Z2710 37),Z3986⟩⟩,⟨⟨⟨Z190,Z4091,Z190,Z190⟩,Z1019,Z2135,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z455,(R u121 Z1270 121),Z2335,Z3386⟩,⟨Z631,(R u96 (R u95 Z1583 95) 96),Z2594,Z3930⟩,⟨(R u65 Z851 65),Z1867,Z2784,(R Z4004 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4026,Z35,Z35⟩,Z901,(R u37 Z1913 37),Z2834⟩,⟨⟨(R u71 Z328 71),Z4116,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1128 u94 94),Z2219,(R u121 Z3138 121)⟩,⟨Z487,(R (R Z1362 u31 31) u155 155),Z2415,Z3645⟩,⟨Z705,(R u101 (R u65 Z1698 65) 101),(R u60 Z2652 60),Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4044,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z924,Z2028,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z366 71),Z4134,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1206 u22 22) u32 32),(R u60 Z2237 60),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z525,(R u60 Z1414 60),(R u57 Z2490 57),Z3854⟩,⟨Z769,Z1751,Z2679,Z3972⟩⟩,⟨⟨⟨Z161,Z4063,Z161,Z161⟩,Z981,(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨⟨Z436,Z4153,Z436,Z436⟩,(R u96 Z1228 96),Z2267,Z3319⟩,⟨Z583,(R (R Z1473 u31 31) u157 157),(R (R Z2562 u58 58) u178 178),Z3917⟩,⟨Z802,Z1814,Z2748,Z3990⟩⟩,⟨⟨⟨Z284,Z4095,Z284,Z284⟩,Z1023,(R (R Z2143 u58 58) u170 170),(R u57 Z3015 57)⟩,⟨Z467,(R u121 Z1279 121),Z2342,Z3469⟩,⟨(R Z646 u69 69),(R u96 (R u95 Z1588 95) 96),(R Z2619 u179 179),Z3936⟩,⟨Z864,(R u37 Z1873 37),Z2791,(R Z4008 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4030,(R u1 Z44 1),(R u1 Z44 1)⟩,Z905,(R u101 Z1937 101),Z2841⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4120,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1148 7),Z2223,(R u121 Z3149 121)⟩,⟨Z491,(R (R Z1366 u31 31) u155 155),Z2430,Z3665⟩,⟨(R u71 Z736 71),Z1723,Z2657,Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4049,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z940,Z2049,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z370 71),Z4139,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u96 Z1213 96),Z2241,(R u95 Z3253 95)⟩,⟨Z540,(R u96 Z1425 96),(R u57 Z2503 57),Z3897⟩,⟨(R u96 Z787 96),Z1755,Z2686,Z3976⟩⟩,⟨⟨⟨Z182,Z4081,Z182,Z182⟩,(R Z995 u148 148),(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨Z444,Z4158,Z444,Z444⟩,(R u57 Z1244 57),(R u37 Z2278 37),Z3327⟩,⟨Z594,Z1507,Z2583,Z3922⟩,⟨(R u1 Z814 1),(R Z1842 u164 164),Z2758,Z3994⟩⟩,⟨⟨⟨Z293,Z4101,Z293,Z293⟩,Z1054,(R (R Z2166 u110 110) u122 122),(R u121 Z3040 121)⟩,⟨Z473,(R (R Z1310 u58 58) u154 154),Z2353,Z3500⟩,⟨Z662,(R u95 Z1597 95),Z2637,Z3940⟩,⟨Z878,(R u37 (R Z1888 u5 5) 37),Z2795,(R Z4012 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446918 ok2446918)
