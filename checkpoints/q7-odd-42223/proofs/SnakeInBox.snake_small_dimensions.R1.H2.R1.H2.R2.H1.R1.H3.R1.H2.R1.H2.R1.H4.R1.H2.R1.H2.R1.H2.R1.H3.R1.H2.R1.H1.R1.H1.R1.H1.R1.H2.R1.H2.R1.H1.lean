import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2369363 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469212167) (lf 155653) (lf 155653)) (lf 87046201075363972919820312) (lf 105015911309471) (lf 13429734148749316948012)) (node (node (lf 918828891648401540) (lf 117658213859356) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438747504683) (lf 1925325) (lf 8389615723)) (node (node (lf 99516071190675) (lf 12482797626) (lf 99516071190675) (lf 99516071190675)) (lf 62125695639569) (lf 6376054807) (lf 3326211)) (node (node (lf 102814874558611) (lf 123159664394326) (lf 102814874558611) (lf 102814874558611)) (lf 105565532881048) (lf 121510330736797) (lf 3522881))) (node (node (node (lf 872488965) (lf 1597575) (lf 872488965) (lf 872488965)) (lf 123708011454609) (lf 1441187619047604256) (lf 16040943791)) (node (node (lf 927837191354318982) (lf 14362001448) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926403964965) (lf 15906513101) (lf 2072701)) (node (node (lf 7822122132367603810436) (lf 116561118134336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840803) (lf 794709) (lf 3326223)) (node (lf 51129505521677) (lf 9224227823600260169882) (lf 140202699612375) (lf 3424597))) (node (node (node (lf 13221798021) (lf 17046683655) (lf 13221798021) (lf 13221798021)) (lf 24741763391523) (lf 9445602264933327044768) (lf 1007667)) (node (node (lf 14027071633) (lf 123156845821996) (lf 14027071633) (lf 14027071633)) (lf 8707655931444491223180) (lf 1958095) (lf 14093884496544902529118)) (node (node (lf 100615985488019) (lf 15033983072) (lf 100615985488019) (lf 100615985488019)) (lf 11363716796102272647188) (lf 14832853147) (lf 3211559)) (node (lf 990879889489035404) (lf 68723839311901) (lf 1153045214564941984) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1368103) (lf 14295801989) (lf 2023543)) (node (node (lf 12013756563) (lf 138550545711156) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 14430134419) (lf 9408965512754617893054)) (node (node (lf 101715094462601) (lf 14228774996) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091735) (lf 68725718556701) (lf 3424565)) (node (lf 14966579355) (lf 69823216705591) (lf 7449976939) (lf 3539321)))) (node (node (node (node (lf 9518817198302440767492) (lf 11543085063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910169) (lf 140200551833775) (lf 139104127639725)) (node (node (lf 647199) (lf 139648446742556) (lf 647199) (lf 647199)) (lf 102816082665643) (lf 1925315) (lf 8523833435)) (node (node (lf 117110136283283) (lf 13893058618) (lf 117110136283283) (lf 117110136283283)) (lf 105564995961004) (lf 1108007568553951430) (lf 3482023)) (node (node (lf 120409073901723) (lf 15033303136) (lf 120409073901723) (lf 120409073901723)) (lf 94905178115550791936065562) (lf 9298167940976811344028) (lf 3293511))) (node (node (node (lf 4630683653) (lf 1105999) (lf 4630683653) (lf 4630683653)) (lf 8265006124671490523280) (lf 141300197744825) (lf 62129856946225)) (node (node (lf 2214731785) (lf 17046683688) (lf 2214731785) (lf 2214731785)) (lf 90673421238059478307651596) (lf 15906611405) (lf 14020088513050138345532)) (node (node (lf 30238247673875) (lf 138551351017536) (lf 30238247673875) (lf 30238247673875)) (lf 12148170899) (lf 6510157849) (lf 3211543)) (node (lf 121506840682651) (lf 68723839311931) (lf 1843297) (lf 3342687))) (node (node (node (lf 188423) (lf 94568200896536) (lf 188423) (lf 188423)) (lf 24741763391493) (lf 581699) (lf 2023635)) (node (node (lf 1543675923) (lf 100067638165556) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 62127843385361) (lf 14093884494345342271550)) (node (node (lf 7895918115861830975622) (lf 16913031292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973625493) (lf 14698569883) (lf 3424553)) (node (lf 4228128799) (lf 68723570745373) (lf 1594332548849745954) (lf 3457393))) (node (node (node (lf 24740957888517) (lf 10469310492) (lf 24740957888517) (lf 24740957888517)) (lf 10846928735012479320070) (lf 5436416009) (lf 8523800663)) (node (node (lf 29138736029715) (lf 12214362166) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 51132995624981) (lf 141304224555201)) (node (node (lf 720660063086346376) (lf 15034081376) (lf 720660063086346376) (lf 720660063086346376)) (lf 9076653869361651925158) (lf 139103322218715) (lf 3408183)) (node (lf 8191210140627843104918) (lf 69823216672799) (lf 16040960235) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 12214255623) (lf 1597573) (lf 1597573)) (lf 106113677893785) (lf 9371810785588751548574) (lf 139104127393965)) (node (node (lf 1302673) (lf 12482723880) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 6241787981) (lf 16980599003)) (node (node (lf 99516071190661) (lf 12483166266) (lf 99516071190661) (lf 99516071190661)) (lf 1466419) (lf 1108007568553853078) (lf 3178765)) (node (node (lf 981886983818403986) (lf 17046683760) (lf 981886983818403986) (lf 981886983818403986)) (lf 138001528610971) (lf 69825498701911) (lf 3244363))) (node (node (node (lf 10000343173) (lf 14362001415) (lf 10000343173) (lf 10000343173)) (lf 6644080675) (lf 106115288670369) (lf 1657386792661942320)) (node (node (lf 5436088337) (lf 105564659515436) (lf 5436088337) (lf 5436088337)) (lf 95119232770189) (lf 1695823) (lf 141304224653533)) (node (node (lf 47832446984211) (lf 1695811) (lf 47832446984211) (lf 47832446984211)) (lf 12550824099) (lf 6376104027) (lf 3195163)) (node (lf 121506840682645) (lf 33539064438813) (lf 53332555735073) (lf 3228003))) (node (node (node (lf 1237127) (lf 105563317338136) (lf 1237127) (lf 1237127)) (lf 99517413499043) (lf 1630403) (lf 1728691)) (node (node (lf 5570256915) (lf 13087703092) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 114912791199888) (lf 141304358953151)) (node (node (lf 13745439023113) (lf 1695816) (lf 13745439023113) (lf 13745439023113)) (lf 99517749035156) (lf 68725987057755) (lf 3244331)) (node (lf 4228112407) (lf 35738356244511) (lf 15906414757) (lf 3539315))) (node (node (node (lf 86321394720901) (lf 102265050841116) (lf 86321394720901) (lf 86321394720901)) (lf 819750800901554310) (lf 745549) (lf 17114783959)) (node (node (lf 29138736029701) (lf 13893025846) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622125) (lf 121510330785941) (lf 141304157438144)) (node (node (lf 828750302635262088) (lf 16913129596) (lf 828750302635262088) (lf 828750302635262088)) (lf 9076653868811560468630) (lf 139103053766813) (lf 3522875)) (node (lf 53330676293663) (lf 106115691405471) (lf 1126030764565946538) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 12885426183) (lf 1597587) (lf 1597587)) (lf 123708011454621) (lf 1581121) (lf 69826572574767)) (node (node (lf 1433735) (lf 589864) (lf 1433735) (lf 1433735)) (lf 1053937981860438178) (lf 6241755149) (lf 17114816699)) (node (node (lf 117108525670533) (lf 13087801408) (lf 117108525670533) (lf 117108525670533)) (lf 3557187603) (lf 794711) (lf 3211535)) (node (lf 51129505521691) (lf 1126004372998078634) (lf 140202833862875) (lf 3440973))) (node (node (node (lf 11074117765) (lf 917511) (lf 11074117765) (lf 11074117765)) (lf 11476983971) (lf 869299194036617376) (lf 958515)) (node (node (lf 10805715081) (lf 11543371820) (lf 10805715081) (lf 10805715081)) (lf 130304007577765) (lf 909391) (lf 139105000063196)) (node (node (lf 118207768879251) (lf 14228676692) (lf 118207768879251) (lf 118207768879251)) (lf 33538661720085) (lf 6376087579) (lf 3244321)) (node (lf 8117288054694580748428) (lf 35738221977629) (lf 141302345474257) (lf 3309933))) (node (node (node (lf 22541129293829) (lf 10201194520) (lf 22541129293829) (lf 22541129293829)) (lf 12148121765) (lf 11953868503918561476612) (lf 958517)) (node (node (lf 14161191059) (lf 116560312827956) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 14430150867) (lf 9445881521099734106302)) (node (node (lf 2214797333) (lf 917576) (lf 2214797333) (lf 2214797333)) (lf 11437512784544503578662) (lf 68725987057741) (lf 3457325)) (node (lf 12819112095) (lf 69823350956087) (lf 1630375) (lf 3424633))) (node (node (node (lf 95118293049477) (lf 10469572636) (lf 95118293049477) (lf 95118293049477)) (lf 1333088032240467976) (lf 12175328519692063703106) (lf 16577650871)) (node (node (lf 46732801187861) (lf 12214730806) (lf 46732801187861) (lf 46732801187861)) (lf 62125695672361) (lf 120960574963860) (lf 3252619)) (node (node (lf 50031738724379) (lf 123159530176596) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703129) (lf 139103322218701) (lf 3408193)) (node (lf 35736342700049) (lf 140200686117047) (lf 68727060930637) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 10470088732) (lf 286725) (lf 286725)) (lf 88521357631641) (lf 140200551866551) (lf 13429788191944845393964)) (node (node (lf 918828892453707908) (lf 123155772080156) (lf 918828892453707908) (lf 918828892453707908)) (lf 32438613270563) (lf 1794255) (lf 8389615707)) (node (node (lf 117108257235091) (lf 13087752250) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446929) (lf 52232641470487) (lf 3350935)) (node (node (lf 120407060603027) (lf 14362214486) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 1409359877) (lf 589831) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624773784) (lf 1441187618913386528) (lf 140203773485231)) (node (node (lf 1187857) (lf 15033172008) (lf 1187857) (lf 1187857)) (lf 59927477723173) (lf 14027432077) (lf 14020088513050675347548)) (node (node (lf 7822230218758660702340) (lf 117660629778496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12282405043) (lf 696393) (lf 3457297)) (node (lf 51131384602653) (lf 35738222026805) (lf 8265145767599913156766) (lf 3277149))) (node (node (node (lf 7231862348606289805445) (lf 17046757502) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29139809902627) (lf 1153027619828400288) (lf 679987)) (node (node (lf 14027202705) (lf 11543642156) (lf 14027202705) (lf 14027202705)) (lf 1062946280693907596) (lf 1712209) (lf 14093884496544902529086)) (node (node (lf 118209782145171) (lf 917571) (lf 118209782145171) (lf 118209782145171)) (lf 11363716799950764670996) (lf 14967070931) (lf 3227943)) (node (lf 1302559) (lf 33538661785629) (lf 9445746397716005126304) (lf 3375473))) (node (node (node (lf 84122371432581) (lf 10201464856) (lf 84122371432581) (lf 84122371432581)) (lf 30239321546787) (lf 954875284410613892) (lf 1040503)) (node (node (lf 14161240211) (lf 139650057355316) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 14698569875) (lf 141304359002337)) (node (node (lf 101715631349909) (lf 14362001487) (lf 101715631349909) (lf 101715631349909)) (lf 135802505339063) (lf 68725718491165) (lf 3473717)) (node (lf 12819095703) (lf 69823216705583) (lf 7315742819) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 11543830572) (lf 1106053) (lf 1106053)) (lf 123705863954585) (lf 140200551833759) (lf 16980484301)) (node (node (lf 647215) (lf 11543085096) (lf 647215) (lf 647215)) (lf 129204361732267) (lf 1925339) (lf 8523833403)) (node (node (lf 86321931657349) (lf 116560715481146) (lf 86321931657349) (lf 86321931657349)) (lf 97318457409680) (lf 999917328870719638) (lf 3547567)) (node (node (lf 120409073868947) (lf 138553498501216) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124557991190806554) (lf 9298154428528259072156) (lf 3342663))) (node (node (node (lf 4630814725) (lf 1695879) (lf 4630814725) (lf 4630814725)) (lf 1335331) (lf 106115691323553) (lf 62129856716849)) (node (node (lf 3288473609) (lf 98967589650476) (lf 3288473609) (lf 3288473609)) (lf 90673421238059478307602444) (lf 14832738445) (lf 14020088509751603462204)) (node (node (lf 30238650343447) (lf 139650862661696) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 794649) (lf 3227927)) (node (lf 121506572230805) (lf 33539064504365) (lf 6510338141) (lf 3490145))) (node (node (node (lf 319495) (lf 98966247473176) (lf 319495) (lf 319495)) (lf 29139809902597) (lf 680003) (lf 2023603)) (node (node (lf 1812111379) (lf 102266661453876) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 62128917192721) (lf 141304358985967)) (node (node (lf 7896026205551489900678) (lf 17046683715) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101167217918116) (lf 16846119067) (lf 3457321)) (node (lf 6375612447) (lf 1564735) (lf 1941701) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 94568469331996) (lf 42334217805837) (lf 42334217805837)) (lf 100617059360931) (lf 12101424440460528091144) (lf 8523800631)) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 6241820693) (lf 141304291885280)) (node (node (lf 828750302635278484) (lf 917583) (lf 828750302635278484) (lf 828750302635278484)) (lf 9076653869361651925142) (lf 123709890977949) (lf 3522871)) (node (lf 1318945) (lf 96114251522628260181950494) (lf 15906726059) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 12214919222) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 9371810785588751483038) (lf 1135037413930401964)) (node (node (lf 1433745) (lf 12885426216) (lf 1433745) (lf 1433745)) (lf 129205167055019) (lf 7315529805) (lf 16980598971)) (node (node (lf 117108257235077) (lf 138550948364346) (lf 117108257235077) (lf 117108257235077)) (lf 3691421747) (lf 9076798001593970114710) (lf 3244301)) (node (node (lf 981886983952621714) (lf 139654889193596) (lf 981886983952621714) (lf 981886983952621714)) (lf 102816351084699) (lf 69825364418591) (lf 3260747))) (node (node (node (lf 11074084997) (lf 14362402902) (lf 11074084997) (lf 11074084997)) (lf 2886000675) (lf 141300197695665) (lf 1657386792527724592)) (node (node (lf 82209907429036952849055752) (lf 11543273516) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125925) (lf 663631) (lf 1153060609606910172)) (node (node (lf 84023517438318590189256710) (lf 1597519) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824083) (lf 6241869907) (lf 3244315)) (node (lf 121506840682637) (lf 68723570860077) (lf 12986944728738600452128) (lf 3309923))) (node (node (node (lf 1368199) (lf 10201096216) (lf 1368199) (lf 1368199)) (lf 11611185315) (lf 1728707) (lf 137455463973042)) (node (node (lf 10134659219) (lf 12080185396) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 1728595) (lf 140204578693311)) (node (node (lf 1677910037) (lf 14227767368) (lf 1677910037) (lf 1677910037)) (lf 101167217803412) (lf 68725718605909) (lf 3309867)) (node (lf 6375596055) (lf 69823350956091) (lf 15839297700) (lf 3252619))) (node (node (node (lf 95117487743109) (lf 105563585773596) (lf 95117487743109) (lf 95117487743109)) (lf 26940786663461) (lf 745551) (lf 17114783927)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622121) (lf 117112149942421) (lf 3162371)) (node (node (lf 1269787) (lf 17046683727) (lf 1269787) (lf 1269787)) (lf 106115288719541) (lf 123709890928845) (lf 3277119)) (node (lf 35736342732825) (lf 140200686117051) (lf 1941613) (lf 3359103)))) (node (node (node (node (lf 1597603) (lf 12886007872) (lf 1597603) (lf 1597603)) (lf 106113677861009) (lf 35738356162593) (lf 13503521126143666798638)) (node (node (lf 1433759) (lf 647208) (lf 1433759) (lf 1433759)) (lf 1053944579064430763) (lf 100344827939109294114897932) (lf 16846250171)) (node (node (lf 117110136348821) (lf 12885491776) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 712777) (lf 3244303)) (node (lf 18143888187405) (lf 1126004372998078618) (lf 140202833862871) (lf 3244369))) (node (node (node (lf 13221601413) (lf 1106032) (lf 13221601413) (lf 13221601413)) (lf 12013887651) (lf 1153027620231119024) (lf 1007735)) (node (node (lf 11879456905) (lf 13892943916) (lf 11879456905) (lf 11879456905)) (lf 130303739076749) (lf 1712335) (lf 140754468831452)) (node (node (lf 100615985504407) (lf 14362001475) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 14967087323) (lf 3277089)) (node (lf 990879889489084564) (lf 68723839311925) (lf 141302345474209) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 13892780056) (lf 40134925950981) (lf 40134925950981)) (lf 11611185285) (lf 14295867589) (lf 8389566549)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 14698586323) (lf 9445881521099733975230)) (node (node (lf 88520954929301) (lf 16912449608) (lf 88520954929301) (lf 88520954929301)) (lf 11437512784544503578646) (lf 68725987057693) (lf 3522861)) (node (lf 14966595743) (lf 69823350956079) (lf 16040648871) (lf 3449251))) (node (node (node (lf 112710479093893) (lf 10469629980) (lf 112710479093893) (lf 112710479093893)) (lf 1333091880732508168) (lf 1695949) (lf 25233899636)) (node (node (lf 46732801122309) (lf 138550679928886) (lf 46732801122309) (lf 46732801122309)) (lf 62126769446957) (lf 117112082825364) (lf 3285391)) (node (node (lf 10404368998033204142098) (lf 14227996756) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565532897460) (lf 123709890863261) (lf 3440961)) (node (lf 53330676293657) (lf 140200686117039) (lf 68727060930605) (lf 3539327))))) (node (node (node (node (node (lf 548869) (lf 327687) (lf 548869) (lf 548869)) (lf 106113677910173) (lf 140200551866543) (lf 16980484331)) (node (node (lf 385041) (lf 10469900316) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 1925327) (lf 8389615675)) (node (node (lf 99516339626131) (lf 12482838586) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783085) (lf 118211661586583) (lf 3391749)) (node (node (lf 120409073885339) (lf 138552827412566) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665770) (lf 139103053652125) (lf 3227973))) (node (node (node (lf 2483101701) (lf 1105992) (lf 2483101701) (lf 2483101701)) (lf 8265006124671624773776) (lf 106115691389105) (lf 17114718383)) (node (node (lf 1140957193) (lf 917544) (lf 1140957193) (lf 1140957193)) (lf 90671650296583557193433100) (lf 14832738501) (lf 14020088513050675347516)) (node (node (lf 7822230220957683957892) (lf 123158187999296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 696345) (lf 3178773)) (node (lf 88521223397525) (lf 35738222026797) (lf 9371954918371161129118) (lf 3211615))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 29140078338083) (lf 1597507) (lf 111830139851395718072385586)) (node (node (lf 7674638256168252833928) (lf 138550008840236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062944631225090188) (lf 62127843418185) (lf 14093884496544902398014)) (node (node (lf 118209782210711) (lf 1597552) (lf 118209782210711) (lf 118209782210711)) (lf 101716973740197) (lf 16846151899) (lf 3309863)) (node (lf 2214846491) (lf 68723570810925) (lf 1153045214564843680) (lf 3408241))) (node (node (node (lf 79174032212100) (lf 138548666662936) (lf 79174032212100) (lf 79174032212100)) (lf 30239724216359) (lf 12027664488512300269574) (lf 974935)) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 8043744303020015894674) (lf 141304359002305)) (node (node (lf 101715094446217) (lf 14362992726) (lf 101715094446217) (lf 101715094446217)) (lf 105015642841239) (lf 105180088500219139439820828) (lf 3522869)) (node (lf 14966579351) (lf 69823216705567) (lf 7315742763) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 12080021511) (lf 1204357) (lf 1204357)) (lf 123708011454623) (lf 7084410014100092207262) (lf 16980484269)) (node (node (lf 9961593105864873607174) (lf 12080021544) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 1053962173398220994) (lf 17114833147)) (node (node (lf 99516339658901) (lf 117660227125306) (lf 99516339658901) (lf 99516339658901)) (lf 105564995960976) (lf 1108007568553951382) (lf 3178761)) (node (node (lf 837756402579759250) (lf 139653010145376) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276699) (lf 9298167940976408625308) (lf 3490121))) (node (node (node (lf 78582687194285503361908741) (lf 14227767303) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2617548835) (lf 141300197744817) (lf 1657386792662171696)) (node (node (lf 5435957257) (lf 100067101294636) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 15906480269) (lf 141304224768237)) (node (node (lf 47832447000599) (lf 589891) (lf 47832447000599) (lf 47832447000599)) (lf 12282388643) (lf 598041) (lf 3293463)) (node (lf 121506572230797) (lf 33539064504349) (lf 53332690051105) (lf 3514795))) (node (node (node (lf 581639) (lf 100065759117336) (lf 581639) (lf 581639)) (lf 29140078338053) (lf 811075) (lf 2056403)) (node (node (lf 5570207763) (lf 105565196386356) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 101553310987325458780586000) (lf 141304358985951)) (node (node (lf 7896026205551422750854) (lf 17047249022) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101167217918100) (lf 9224371956933029675162) (lf 3522857)) (node (lf 4228112411) (lf 35738356244535) (lf 1941669) (lf 3359091))) (node (node (node (lf 9887797112474236461060) (lf 98966515908636) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12282290339) (lf 647245) (lf 7986667575)) (node (node (lf 46732801122323) (lf 12214403126) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 102762974726246480931749908) (lf 141304291885248)) (node (node (lf 828746454143238280) (lf 1695856) (lf 828746454143238280) (lf 828746454143238280)) (lf 9076626847213796245654) (lf 139103053766869) (lf 3359035)) (node (lf 35736342749213) (lf 106115691405495) (lf 16040943787) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 12482723847) (lf 1335431) (lf 1335431)) (lf 106113677893777) (lf 9371810785588483047582) (lf 1957999)) (node (node (lf 1695889) (lf 548904) (lf 1695889) (lf 1695889)) (lf 129205167022243) (lf 5436448781) (lf 17114816747)) (node (node (lf 117110136316053) (lf 139650460008506) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 6510272597) (lf 3326221)) (node (lf 1286173) (lf 138001260044443) (lf 105784551419033653416149022) (lf 3293515))) (node (node (node (lf 13221568645) (lf 15033171975) (lf 13221568645) (lf 13221568645)) (lf 11208532131) (lf 141300197695649) (lf 974965)) (node (node (lf 9731940489) (lf 13087637548) (lf 9731940489) (lf 9731940489)) (lf 130303739125901) (lf 647239) (lf 140754468946156)) (node (node (lf 87421443301523) (lf 1695939) (lf 87421443301523) (lf 87421443301523)) (lf 6863008549520194945170) (lf 6241869851) (lf 3326235)) (node (lf 121506572181645) (lf 68723570860061) (lf 141302345490653) (lf 3342691))) (node (node (node (lf 1630343) (lf 13087473688) (lf 1630343) (lf 1630343)) (lf 12148056227) (lf 46734412161093) (lf 1024117)) (node (node (lf 10403094675) (lf 12080242740) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 5839167571) (lf 140203773386943)) (node (node (lf 2214797335) (lf 14362001480) (lf 2214797335) (lf 2214797335)) (lf 1499191) (lf 68725718605853) (lf 3326251)) (node (lf 10805829787) (lf 35738356211759) (lf 1958087) (lf 3375481))) (node (node (node (lf 95118293082253) (lf 10469531676) (lf 95118293082253) (lf 95118293082253)) (lf 10920688686960707141640) (lf 876623) (lf 2023639)) (node (node (lf 29139004465157) (lf 117659958689846) (lf 29139004465157) (lf 29139004465157)) (lf 62126769446959) (lf 121510330671253) (lf 3195139)) (node (node (lf 32437673631771) (lf 17047347326) (lf 32437673631771) (lf 32437673631771)) (lf 101717107974297) (lf 139103322218709) (lf 3350935)) (node (lf 35736342732817) (lf 106115691372719) (lf 68727060930667) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 1597447) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863905425) (lf 1441187619047702576) (lf 13503584176538449985582)) (node (node (lf 1695903) (lf 1695784) (lf 1695903) (lf 1695903)) (lf 1053944579064422562) (lf 14027432133) (lf 16846119099)) (node (node (lf 117110136283269) (lf 12885549120) (lf 117110136283269) (lf 117110136283269)) (lf 3691405347) (lf 712729) (lf 3260687)) (node (lf 33537319477269) (lf 1126004372998013082) (lf 123710025162911) (lf 3342673))) (node (node (node (lf 11074183301) (lf 16912449543) (lf 11074183301) (lf 11074183301)) (lf 801734203301724323) (lf 1153027620231119008) (lf 974899)) (node (node (lf 14026940553) (lf 116559775957036) (lf 14026940553) (lf 14026940553)) (lf 792728653582860428) (lf 1695943) (lf 2089087)) (node (node (lf 118208171548823) (lf 14362894422) (lf 118208171548823) (lf 118208171548823)) (lf 11363716799950764785700) (lf 14832853203) (lf 3195173)) (node (lf 990879889489084556) (lf 35738221912093) (lf 1153045214564942032) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 116558433779736) (lf 40134926016521) (lf 40134926016521)) (lf 12148056197) (lf 117111747289221) (lf 8389566517)) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 14295916691) (lf 9445881521099197104318)) (node (node (lf 101715094462613) (lf 17046683720) (lf 101715094462613) (lf 101715094462613)) (lf 11437512780695877238806) (lf 68725718556749) (lf 3375413)) (node (lf 10671579287) (lf 69823350956063) (lf 135255903748262) (lf 3473785))) (node (node (node (lf 112711552966797) (lf 13892812828) (lf 112711552966797) (lf 112711552966797)) (lf 1333091880732491784) (lf 1679555) (lf 2056315)) (node (node (lf 83418980732527781374738436) (lf 139650191573046) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416572945) (lf 990909030104334484) (lf 3293443)) (node (node (lf 87421711769747) (lf 138552693194836) (lf 87421711769747) (lf 87421711769747)) (lf 101717040857240) (lf 139103322218653) (lf 3473729)) (node (lf 53330676293649) (lf 140200686117023) (lf 62129722466349) (lf 10200743943))))) (node (node (node (node (node (lf 286739) (lf 1105960) (lf 286739) (lf 286739)) (lf 123705863954589) (lf 140200551866527) (lf 15906726061)) (node (node (lf 647185) (lf 138548935098396) (lf 647185) (lf 647185)) (lf 96218878664867) (lf 1794243) (lf 8523833451)) (node (node (lf 117108525670547) (lf 12482895930) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766673) (lf 122609976533143) (lf 3449251)) (node (node (lf 102815008776339) (lf 139652339056726) (lf 102815008776339) (lf 102815008776339)) (lf 94905178124558541550665754) (lf 9298167940976811344076) (lf 3227975))) (node (node (node (lf 2483200005) (lf 1695751) (lf 2483200005) (lf 2483200005)) (lf 8265006124671624741008) (lf 106115691389089) (lf 1144045712696787118)) (node (node (lf 2214731789) (lf 16912449576) (lf 2214731789) (lf 2214731789)) (lf 90673421238059478307651620) (lf 13758931085) (lf 14020088513050675216444)) (node (node (lf 1237015) (lf 12885819456) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 794697) (lf 3227925)) (node (lf 88521223397517) (lf 35738222026781) (lf 9371950412022486253726) (lf 3318163))) (node (node (node (lf 73735) (lf 10200875032) (lf 73735) (lf 73735)) (lf 29140078370853) (lf 565315) (lf 2056439)) (node (node (lf 1204243) (lf 139649520484396) (lf 1204243) (lf 1204243)) (lf 1062946280693858444) (lf 62128917192777) (lf 14093884496544365527102)) (node (node (lf 6715326495144419672198) (lf 16912449603) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973740181) (lf 14967070875) (lf 3326247)) (node (lf 2214846487) (lf 68723570810909) (lf 1153045214430625952) (lf 3441009))) (node (node (node (lf 24740957921293) (lf 139648178307096) (lf 24740957921293) (lf 24740957921293)) (lf 10846892702916925472774) (lf 963883583311200390) (lf 974903)) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1744981) (lf 141304358772929)) (node (node (lf 6789122479188201341064) (lf 15033172047) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7010591510958326464662) (lf 123709890978005) (lf 3359031)) (node (lf 14966841503) (lf 69823216672815) (lf 7449960491) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 12080701492) (lf 1335429) (lf 1335429)) (lf 88521223381137) (lf 9371810785588751548590) (lf 15906480301)) (node (node (lf 1187975) (lf 12214255656) (lf 1187975) (lf 1187975)) (lf 129204227498147) (lf 1679437) (lf 16980599019)) (node (node (lf 117108525703317) (lf 123157785346106) (lf 117108525703317) (lf 117108525703317)) (lf 105564995944592) (lf 1108003719927611542) (lf 3227913)) (node (node (lf 981871590655615122) (lf 16912449648) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 1826911) (lf 3195211))) (node (node (node (lf 9463472261) (lf 14228185172) (lf 9463472261) (lf 9463472261)) (lf 2885984291) (lf 141300197744801) (lf 13577312605488510795824)) (node (node (lf 3288604689) (lf 102266124582956) (lf 3288604689) (lf 3288604689)) (lf 97318390292621) (lf 8707854109071898083468) (lf 141304224768221)) (node (node (lf 30238650327059) (lf 1597512) (lf 30238650327059) (lf 30238650327059)) (lf 12282388627) (lf 1794139) (lf 3326231)) (node (lf 88521223348365) (lf 68723570860085) (lf 6510338081) (lf 3195235))) (node (node (node (lf 1122439) (lf 102264782405656) (lf 1122439) (lf 1122439)) (lf 10773132750418740527108) (lf 1614019) (lf 2056371)) (node (node (lf 1812127763) (lf 12080144436) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 123709085556881) (lf 141304358985919)) (node (node (lf 1253401) (lf 647240) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 1810525) (lf 3195179)) (node (lf 6375596059) (lf 35738356244527) (lf 1613989) (lf 3391859))) (node (node (node (lf 9887797121271134789636) (lf 100066027552796) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12282355879) (lf 630851) (lf 2089207)) (node (node (lf 29139004497941) (lf 12214460470) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 121510330785989) (lf 141304291655872)) (node (node (lf 828750302635278472) (lf 16912449615) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076653869361651826838) (lf 121510733455517) (lf 3391803)) (node (lf 35736342749209) (lf 106115691405487) (lf 16846250155) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (lf 123705863938193) (lf 9371806279240076607646) (lf 69826572574827)) (node (node (lf 1302663) (lf 1597480) (lf 1302663) (lf 1302663)) (lf 837765199746654370) (lf 7315628109) (lf 17114816731)) (node (node (lf 99516339626117) (lf 12885450816) (lf 99516339626117) (lf 99516339626117)) (lf 3557187619) (lf 712789) (lf 3162383)) (node (lf 18143888236565) (lf 855786745484361882) (lf 123710025195735) (lf 3342667))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (lf 11476967587) (lf 141300197630113) (lf 1007733)) (node (node (lf 10805715085) (lf 11543314476) (lf 10805715085) (lf 10805715085)) (lf 97318390243469) (lf 778319) (lf 140754468946140)) (node (node (lf 100615582834835) (lf 14227767363) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 6376087635) (lf 3178785)) (node (lf 720662262378037388) (lf 35738221977645) (lf 123710025212065) (lf 3195245))) (node (node (node (lf 1122313) (lf 10201137176) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 46734143692805) (lf 958549)) (node (node (lf 12013707411) (lf 13893009460) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 6107586579) (lf 9445881521099734106334)) (node (node (lf 18143619751945) (lf 15033172040) (lf 18143619751945) (lf 18143619751945)) (lf 11437260579116744491030) (lf 68725987057749) (lf 3391789)) (node (lf 10805829783) (lf 35738356211743) (lf 1958055) (lf 3408249))) (node (node (node (lf 112710479126669) (lf 13087506460) (lf 112710479126669) (lf 112710479126669)) (lf 1333091880732508196) (lf 876635) (lf 2023607)) (node (node (lf 46731190509573) (lf 123157516910646) (lf 46731190509573) (lf 46731190509573)) (lf 35737416605737) (lf 120960574963908) (lf 3227907)) (node (node (lf 32437539397651) (lf 117661971955796) (lf 32437539397651) (lf 32437539397651)) (lf 106115288719513) (lf 123709890928797) (lf 3375425)) (node (lf 53330676293661) (lf 106115691372703) (lf 68726792478765) (lf 3408255)))) (node (node (node (node (lf 1089541) (lf 1105987) (lf 1089541) (lf 1089541)) (lf 123708011454617) (lf 1441187619047702560) (lf 17114718443)) (node (node (lf 1695919) (lf 14227767336) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 14832771277) (lf 9372081034554964132026)) (node (node (lf 6641530511650192507012) (lf 13893107776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405331) (lf 6510256201) (lf 3293455)) (node (lf 51129505521685) (lf 1126002723126591642) (lf 140202833862815) (lf 3391829))) (node (node (node (lf 13221666949) (lf 16912539772) (lf 13221666949) (lf 13221666949)) (lf 1351717) (lf 1153027620231053472) (lf 1007699)) (node (node (lf 11879587985) (lf 117659287601196) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907620) (lf 1827023) (lf 69827243663423)) (node (node (lf 118209782161559) (lf 15033172035) (lf 118209782161559) (lf 118209782161559)) (lf 11363716799950764785684) (lf 16846135515) (lf 3227941)) (node (lf 990878240020267148) (lf 68723839311917) (lf 1013431976714698912) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 117657945423896) (lf 40134926082057) (lf 40134926082057)) (lf 810742502000967812) (lf 13758931077) (lf 7852433461)) (node (node (lf 14161207443) (lf 12080513076) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 14698602707) (lf 9445881518900173848766)) (node (node (lf 101715631349911) (lf 14227767375) (lf 101715631349911) (lf 101715631349911)) (lf 11437512784544503480342) (lf 51132995575837) (lf 3391797)) (node (lf 12819095707) (lf 34638576148527) (lf 1925227) (lf 3506553))) (node (node (node (lf 918820095555379332) (lf 116558702215196) (lf 918820095555379332) (lf 918820095555379332)) (lf 1400875) (lf 1794253) (lf 8523849851)) (node (node (lf 86321931657363) (lf 105565599039546) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446953) (lf 120960574849172) (lf 3318163)) (node (node (lf 102815008792731) (lf 139652204838996) (lf 102815008792731) (lf 102815008792731)) (lf 105565532897432) (lf 139103053717709) (lf 3506497)) (node (lf 87046200935750735069642768) (lf 105015911309487) (lf 68726792233005) (lf 10201653272))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf344cac2fb0839 0x149c4aa4997874a 0x146c4ab49998a32 0x25e24cdc9991302) (w 0x217a4cec9770a32 0x724cfc5190a56 0x8dc14c84898912 0x268e10c843e9343)) (q (w 0x269634a86970919 0x1d7a4d3c38f0585 0x26ae3eb89a98fd6 0x26b63f487eb0fad) (w 0x26c635289af8cf6 0x1d824d9c6850d49 0x122c2c547078e0e 0x26de2ba86b2936b))) (q (q (w 0x11e437b87d30f21 0x1fac3cf49b98012 0x15b42bf848c8f3f 0x26f638587809377) (w 0x144a4dfc313067d 0x1be437b49c189be 0x1c6237cc0090def 0x2404686f50fca)) (q (w 0x1f643ed877a9387 0x271e3fa8766938b 0x138c32949c98eee 0x27364e387d49397) (w 0x1de44e7c7eb0fd1 0x107a4e9c6a713a3 0x8dc14e49d593a2 0xcfa4ebc2c70586)))) (q (q (q (w 0x1c1c3f649d9862a 0x277638587e093b7 0x277e10682210141 0x1c824f0c2470679) (w 0x1e2c381c08d0e06 0x1e2e03a82c68e43 0xd424f1c54f0d45 0x1f3432249e58236)) (q (w 0x27a610e80a093cf 0x13e24f5c5610d4d 0x14224f6c10309ba 0x1c2c3b249ef89b2) (w 0x15ec2b5848c93e3 0x27d63fa877693e7 0x14324fbc5830d71 0xcbc00e49f989b2))) (q (q (w 0x27f608e801c93f7 0x27fe12a825d0039 0x13f2500c1f30845 0x123422d85d30692) (w 0x1a3c34886ad0d5e 0x147442b4a038c9a 0x36c0a34a0592aa 0xc9c00e4a0783ba)) (q (w 0x118400e4a098652 0xd1c194832709fa 0x282e33a8652868f 0x27fc1a88115140a) (w 0x123426d83470d5a 0x1ac44a8860b0c0a 0x24bc412865911a6 0x13f42e88350941b))))) (q (q (q (q (w 0x136c1a38a0d0212 0x1ac432c88d3104a 0x24bc3058605091a 0x195c4a9434792a2) (w 0x28243294347868e 0x28362e9846109de 0x27fc507c4dd0ca5 0x209435c8a0d068a)) (q (w 0x195c4a98a03068e 0x24bc4a8865911a6 0x15d433a899a868b 0xd161a2865712a6) (w 0x1ae2506c7db0fb1 0x254c5018347068a 0x254432c88d30cae 0x1a4c3294345925e))) (q (q (w 0x280e3fa87f2868f 0x1daa508c4610ba5 0x27d43f9470b8e16 0x27d6191834a8ed7) (w 0xd324fec32713f9 0xd4a509c3290212 0x284c4ff834b13fa 0x1964469865712a6)) (q (w 0xd16412892f068a 0x1f123e1ca030f85 0x136428747c5939e 0x1eae3d687aa93fb) (w 0xd161a2865512b5 0x13e24ffc9d10845 0x1a3435a4a158aea 0x28662c186b6942f)))) (q (q (q (w 0x1e3a50dc57709f1 0x11e438c8a1d8fca 0x7840c74a1f811a 0x288e32b867a9443) (w 0x72512c6e31249 0x392513c903102e 0x25840504a2989ba 0x24e400e4a2b905e)) (q (w 0x28b632786b89273 0x1ad2517c9a90ef1 0x4041a64a318c1a 0x1d5a51ac3291467) (w 0x277433d47578fd6 0x19c428647818f02 0x1bfe37f872c93bb 0xd2a396c4db09f1))) (q (q (w 0xfcc1cd4a37864e 0x1d663e587589473 0xd9a51dc7090ec5 0x7640504a3d87ea) (w 0xdba520c2df147f 0x28f41fa836f8c96 0x290e1f880a0947b 0x29161fc86730db1)) (q (w 0x1964523c3130681 0x292e323839a9493 0x1a9a526c5db0dc1 0x1e042114a4f8d0a) (w 0x294e4e2842294a3 0x1aca52ac6990741 0x102c1b54a578d1a 0x9441a54a598ce6)))))) (q (q (q (q (q (w 0x2976128835094b7 0x297e33d89ab1491 0x297a530c9ab0cf5 0x28252fc6590cce) (w 0xcc400e4a6385ca 0xeec4624a658666 0x19744be4a67876e 0xa3415f4a698cbe)) (q (w 0x29b61dd886494d7 0x282537c3ed06d5 0x22ba538c3fb07fa 0x5a2539c3b70746) (w 0x100c1b54a75821e 0xe7c0ec8a6294ef 0x16443624a638736 0x290e1f78a4294f3))) (q (q (w 0x29ee34986991325 0x160c53ec4d909f1 0xe6a540c10f14ff 0x2a0e1e583d914f6) (w 0x282542c28d073d 0xcb44fd4a8782fe 0x166c33886da93f7 0x101420380a09513)) (q (w 0x2a36339836a9517 0x2a3e4c583bf1181 0xe62548c3a51225 0x1e3c23c4a9387fe) (w 0x2a5e0c08a28952b 0x2a1a50bc6e5142d 0xa245494a878512 0x5fc200839a9527)))) (q (q (q (w 0x2a6e54980a11533 0x1a9a54ec59d0141 0xf841ad4a9f8c82 0x1f6c3d04aa18cd6) (w 0x84410989248f43 0x18f432086c49547 0x2a9e3458384954b 0x1b1e364863b0d8d)) (q (w 0x1b260f085470b49 0x2ae05580a90841 0x88e11180910451 0x189c17582e70731) (w 0x1f6c3f642298bd2 0x2aae4ed86a49553 0x1bd2556c67f0d49 0xe8c19e4aaf8fca))) (q (q (w 0x2ace32c8ab1862a 0x19ea55ac52710f1 0x14b443c4ab78cc6 0x2aee29188789573) (w 0x4fc28684d910fe 0x21bc2cd8ab9108a 0x198433286671102 0x21e255ccab71112)) (q (w 0x2afe4408abd8a36 0x220a55ccab90cf5 0x2ae655c8ac1956a 0x13da561c11309f5) (w 0xf6420e4ac589b6 0x2b2611f833c958f 0x1232565c13b0141 0x13dc347869108b6))))) (q (q (q (q (w 0x19d426c8653159b 0x1954443887d157e 0x21dc504865710fe 0x15d432c886d1006) (w 0x195c43f8655110e 0x13f2504cac11572 0x12344dd8ac189b6 0x4742e986050c16)) (q (w 0x21dc504846104ba 0x221c32c886d10fa 0x2ae432b887f0caa 0x2ae622d84f69413) (w 0x72566c64d1599 0x1c92567c25b04a6 0x2407e86f30fc6 0x2b4605f80a08e4b))) (q (q (w 0x1ef43b94ad383b6 0xfae04683eb0e3a 0xde43b9c3250695 0x2b5e2a0818e95ab) (w 0xf1419e4ad981aa 0xfb41cd4adb8cba 0x15b45604add8656 0x2b7e4d5833c9583)) (q (w 0xe5c34e81dd031d 0x12c1ae4ae18732 0x274420e4ae38092 0x2b9e4d5833e95cb) (w 0x27a2574c13f06d9 0xc544f049e98416 0x2bb614882c495d7 0x64a577c3ab15d5)))) (q (q (q (w 0x14b44ae4af183ba 0xb8c11c829c95e7 0x9941ef835895eb 0x2bde03e82c687bf) (w 0x1bee23c86fb0f25 0xe9420e47938f46 0x2be622d85d28f47 0x174a57dc52712b9)) (q (w 0x148c4ae4afd894e 0x702580c68d15ff 0x4fc1b54b038422 0x2bc606d8af0960b) (w 0x143a583c26104ed 0x7cc20f4b09827e 0x2c363c884789617 0x2c2a587c66711f9))) (q (q (w 0x9641a84b11874e 0x1d263ed87489627 0xb12384c7090e95 0x7840c94b1580fa) (w 0x171c24e84f6962f 0x26ac5774b198c9a 0x2c7608d834c9637 0x219a58fc1150699)) (q (w 0x1c640464b218a56 0x2c963bc841e9647 0x2c044bf89bb1599 0x1a344ba868f129a) (w 0xc1c18280a09377 0x4b4336835a959b 0x1a943e286328cdb 0x2ca6130827a964f))))))) (q (q (q (q (q (q (w 0x27623a5ca3b0e95 0x4a44e149d9875e 0xc4c56d41298256 0x28ee02b8b288257) (w 0x72594c64b0695 0x13ea595c10b01fe 0x2cbe1a78b2d8ca2 0x293a598c3a91365)) (q (w 0x1a6c56e4b33875e 0xdac1748a3e966b 0x15b42a64a3f86da 0x2ce61d6833e966f) (w 0xd7259dc58309f1 0xe8c19f4b3d8626 0x9841b84b3f862a 0x2d0e19283509683))) (q (q (w 0x11e254fc639153d 0xeec49547978f2e 0x2d1e2ad86a6968b 0x12ac03f4b498d0a) (w 0x144426f85a49697 0x19bc3294b4d8a1e 0x1c3e3e9870e969f 0x223c2c7d30f09)) (q (w 0x702379c7e30de6 0x1b125a8c075041e 0x17b414c4b538cfe 0x49c2c7850c96ab) (w 0x1d8455486a696af 0x205e40b80a09553 0xcfa5acc1270a19 0x148c4ab4b5b9552)))) (q (q (q (w 0x163423f858896bb 0x16365548aee8b13 0x18ca5afc7d70cf5 0x122c2c34b61898e) (w 0x2d762908b5c96c7 0x1b724dac4811369 0x2cca36ec6df0c8e 0x102c05046df935a)) (q (w 0x145c42f440b8812 0x16344274b658b36 0x2d9436d867d0d32 0x214442386e707f2) (w 0x14941e2854f0cba 0x10f22c6c67316ba 0x1b9c10f837707f2 0x19ec31e89e096cb))) (q (q (w 0x1fac3c187d70eca 0x17ec35587e90fe2 0x2d94449892716cf 0xf142a7865d0b1a) (w 0xc4c4f0458d96ba 0x223c5b388f896cb 0x27825b3c3c50cba 0x199c1e2865d14c2)) (q (w 0x148c44c4b698626 0x16345b38b6916d7 0xfd4050458d8a9e 0x197433d4b6787ee) (w 0x148c4ae866316d3 0x2db63f487eb0fae 0xf1432e85fb0d56 0x25622c6c58d0a9e))))) (q (q (q (q (w 0x16362c68b6f8a46 0x2dc6108821f0b11 0x1432554c67f1551 0x29941cf4b738272) (w 0x12325bac079035a 0x27cc4384b778d36 0xfcc21f49039206 0x210c521891496f3)) (q (w 0x6da5bdc3cb16a6 0x199c47a4b7d80ea 0x15041cd4b7f8cca 0x1e45324b818a7e) (w 0x2e0e2a08b81036e 0x26025c2ca870585 0x21825c3c5210a2e 0x2c3a5c4c5210a4a))) (q (q (w 0x17cc3514b0f8cc6 0xe7432783969717 0xe7636f8b68872f 0x6da36fc7bd0e39) (w 0xe5c14682af1656 0x5a238ec0a102fe 0xfc2e947bd80ae 0x11ec241858a9657)) (q (w 0x1cf63f2873c971b 0xf1c5c7c67f0d4d 0x19745998903122a 0x19242884b918a9e) (w 0xe74472450b8a16 0x2b9c5b445118cba 0x22241e38ae781f2 0x26b43534b938cba)))) (q (q (q (w 0x282407c89d8972b 0x1fac3c187d70eca 0x197459987e90fe2 0x12fc25d85c4972f) (w 0xf1c07c8b5a9733 0x187c36c4b5b8cba 0x24c04884169737 0x640088122973b)) (q (w 0xa4415789f3036e 0x284521817f072e 0x48e18383050432 0x2e7e37383f31511) (w 0x2e8638b87e30e6d 0x2325d1c6750bb9 0x181c1624ba19742 0x2e9e291891a974b))) (q (q (w 0xa4434d8b750585 0x191c2ee4b7593e6 0x2eae1308ba29753 0x1b6a5d6c6750a19) (w 0x181c5ba4baf8cde 0x254449789f3104a 0x290c38e4b758a46 0x25445ba8305060e)) (q (w 0x1c76291892f104a 0x19f433f8b9f12b9 0x153c38e887916b6 0xc4c35084e716e2) (w 0x1c76291851712aa 0x148c38e839d1209 0x2d742a7865d0cce 0x148c476439d974e)))))) (q (q (q (q (q (w 0x215a1cec39d0e3b 0xe745bac5230a4a 0x2e7e2918904873b 0xe745d8c523116d) (w 0xa3400e439d8b1a 0x2adc4d686a29767 0xa441cc4bb58cfe 0x2ee61958bb78d36)) (q (w 0x2e7a5ddc61f0dc1 0x14944274bbd87da 0x2d9c28b8964977f 0x5c40b5804f027e) (w 0x1ffc5b34bc186ee 0x6dc03a8bc110b6 0x27640b980e701e6 0x1e0c3b68765070e))) (q (q (w 0x2ccc3f387f10fea 0x2ef418a8685075e 0xf2c10c854f0cba 0x21545dc89f2977b) (w 0x216a5e0c525109e 0x2adc4334bc38a4a 0x1f5c3b289d901e6 0x1fa43f887eb0f06)) (q (w 0x2f0c5e08bc59666 0x268c21c86e706ee 0x8642a7865d177a 0x205e48488169347) (w 0x13c292816f0ffd 0x2e645b34bbd80a2 0x10962168425177a 0x4ec0f481ab02d5)))) (q (q (q (w 0x1440298366978f 0x2f2640b80a10656 0x25c5e38123177d 0xcdc21e85b51792) (w 0xc14183842509ce 0x2f02091c2191346 0xc1c212812306ee 0x142a091c2191346)) (q (w 0x145c4b28bc1827e 0x2f2e5e184bd097e 0x2f1c05041238246 0xddc21e85b5177a) (w 0x26945444bbd8432 0x2adc332886710be 0x2764079885516d2 0x1fac3c187d70eca))) (q (q (w 0x197459987e90fe2 0x26943738bc4934b 0x15ec2a78bbd0cba 0xc1c21281231796) (w 0x2e9c10c89a3060a 0x248a091c39d16ba 0x1f5c55b49a38a2e 0x1a9c3f487eb134b)) (q (w 0x2e5c5cf4bbd8cfe 0x13c0928166978b 0x2f1e00980510016 0x2f162a783ed1789) (w 0x10e25b6cb6d1721 0x139c5b88377178a 0x19cc1b84b918d42 0x2f2e02880531086))))) (q (q (q (q (w 0x10fc373852510cd 0xb0c1448bcb13be 0x2e042c584a90956 0x139c5c685890656) (w 0x2f365c88bc50d42 0x2f345dfcb97177d 0xd0a5e6cb910a9e 0xf1c07c86a713b6)) (q (w 0xb1c11f8525108a 0x2e042c584a90956 0x139c2a7865d0656 0x19fc5c88bc50d42) (w 0x2e442a78bbf179a 0x12a425582c29723 0x14fc29d86da978b 0x2f3633b836a8a7f))) (q (q (w 0x4ec1bb8bcf8656 0x296432786da97a3 0x162252cc6730b3e 0x1a845c689b516da) (w 0x2f4409d8a5909ce 0x2e341bb8bc70142 0xc145b88307084a 0x139c35085891722)) (q (w 0x3540c849b5866e 0x16d40b581e90a82 0x28409d8bd1136a 0x2dc41bb8bc7084a) (w 0x139c5c68589066e 0x2e4418383050d42 0x10962158424936b 0x171442f87ff1539)))) (q (q (q (w 0x162c24f85170a4a 0x26d4212832b1702 0x2e345c88305060e 0x10ae35084e70b12) (w 0x296633c814506d5 0x2a7628b852510bd 0x10c610684311791 0x10cc5e48a591539)) (q (w 0xe0c19584310856 0xc141838425171a 0x26d435084e70b12 0x2e9c4da8bbf1722) (w 0x48e1ce854f0246 0x1d3c0bd80070509 0x23438c87e50e62 0x179c16981cf0a72))) (q (q (w 0x2a9c1c386c316a6 0x1f9c3fa876d0fe6 0x198c18a83af1666 0x231c45780a30cfe) (w 0xf2c1fc83ed16ce 0x202c45c88090cba 0x148446044259176 0x2dc41bb843c8857)) (q (w 0x1094218c4e70d42 0x212238cc54f032a 0x1c6638c87318a4a 0x1a845b883770871) (w 0x153c0ca842509ce 0x4fc45f44258e62 0x2cd40d5851702d6 0x1f6c3f68b33115e)))))))) (q (q (q (q (q (q (q (w 0x231c3318b690fb2 0x197421589f30dce 0x10dc2a788bb116a 0x1cc438c84250866) (w 0x1fac3eb8b68884b 0x19fc33186a70fd2 0x22ba215c6e7118e 0x109421883ed172e)) (q (w 0x16341ce81231162 0x1494424842b0a9e 0x10944358589078e 0x16341ce81231162) (w 0x139c32e86a10a9e 0x6f41c782bc8247 0x39c11f8a48873b 0x109603a8b51073a))) (q (q (w 0x2d4c215ca030fa9 0x1e3c3f287ba8863 0x103a2c6c4790c36 0x1cca207c4110136) (w 0x10460bd80090dee 0x186e30786070919 0x39237bc28f0479 0x5fc07f813509c6)) (q (w 0x2994050801d091a 0x1e4144828d0522 0x1c6616382bf15ee 0x1c62399c69b0731) (w 0xaf238cc2c700ea 0x2dda3a7c1bd150e 0x29941cb8399030a 0x26d603c82b50fd3)))) (q (q (q (w 0x1d3c03e87190e9e 0x3fc0858bb28e9f 0x27ce03a8b510586 0x1fa2543cb850379) (w 0x2a1c03e80790562 0xe6238cc71913e6 0x7453287e9851a 0x2cca4f9c0ff0216)) (q (w 0x1ed2532c9d909d6 0x242e487010eea 0x2a76130835c950f 0x26d24f3c7f513cd) (w 0x246430d49b580fa 0xa24186461b923e 0x2db6333867a966b 0x1d7e3af87eb0fae))) (q (q (w 0x2762526ca4d06e1 0x2e162758b7194c2 0xdc25c6c14306d5 0x29020afc36902be) (w 0x297c47b4a41817e 0x23ac5674b91847e 0x1f843c18765084a 0x197433d8075073a)) (q (w 0x290c5878b5101fe 0x1fd43b6439d87e6 0x27641c3875d084b 0x243c1898685075e) (w 0x1702567c65d11ee 0x151c2908acf0dce 0x39c07f81730326 0x1d45a88417037a))))) (q (q (q (q (w 0xe741e580930122 0x77c1728416959f 0xafa20bc1bd0586 0x1db45c8838504fe) (w 0x19744ec875d0fea 0x243c1d788f70626 0xe1c3c187708edb 0x6ec59981730fe2)) (q (w 0xebc32e80e709d6 0x1f6c3f686a48ee3 0x27643b687610be6 0xc4c33f83af0ee2) (w 0x148447b898d121e 0x29c41ce83cb0cba 0x1d860918ba7159e 0x1e0c3b2877113b1))) (q (q (w 0x1a141d786a50fe2 0x19123b6c65d062a 0x1e942ca84d50b92 0x1e3c3e987e50f62) (w 0x74c30b84790f22 0xd6c5bd86c304c6 0x1d9c3e687f306b2 0x1f542a9855d0fea)) (q (w 0x19fc4888b69176a 0x240448388910626 0x17cc3b688e5122a 0x2c3c1ce83cb0cba) (w 0x13562d48acf14e2 0x2dec2c784d10b7d 0x2da43ea87f50fe6 0x135420b807d161e)))) (q (q (q (w 0xe761ce8acf14e2 0x1a143b8865d16e1 0x1d841ce8315082f 0xf2c5678a71161e) (w 0x1baa1cecba70246 0x2e9c1ce843f0d42 0x27cc4da81c089ab 0x1d9e29089408ec3)) (q (w 0x1c623b6c6990ec2 0x48c26a876d0ece 0x59406244d5873a 0x29920b2c07516a2) (w 0x1f6c3c187ed0eca 0x199c33d87d90fc2 0x135429088f7121e 0x2ddc3b044d58cba))) (q (q (w 0x6f42508185125e 0x297a0b2c07502ca 0x1d3c0e0823f01ce 0x23b4291892f136a) (w 0x24ba0b2c52302ca 0x5960b287190a46 0x2e7c20b83e112b9 0x105e58783130a46)) (q (w 0x105c4728b850a21 0x13543738b0f02ca 0x19741ce843f0872 0x194a0b2cba70246) (w 0x15244fd839d8cee 0x42c0c984870a96 0x1d45a881bd01fe 0x10e41f683f716ce)))))) (q (q (q (q (q (w 0x2e9c091816506ee 0x16fc290896882cb 0x48c0b284bb097e 0x1dbc3f587f682cb) (w 0x135637a8008882f 0x144623c8a1d0f49 0x1be20b2c16516e9 0x1bd618c83170496)) (q (w 0x1c6633986990dc1 0x1d3e31886150dc1 0x1d8647e83131725 0x23dc1e3831315cd) (w 0x1d845bc86e71106 0x2e9c0b2865d0a42 0x1d9e2b08b5a8ec3 0x18f431d866710de))) (q (q (w 0x2455787288edb 0x1b7c04647298266 0xc4c3b388788dbf 0x148c47685230cfe) (w 0x1d860b2876d0ec2 0x1d841bb83ed0871 0x2e5433d476d974e 0x15845de88668ee3)) (q (w 0x2e2442286e7078e 0x1d841f6843f0a4a 0x2e9c0b2865d0eda 0x13ac3b289d88ec3) (w 0x21c43f08b970f06 0x17023b2c65d1412 0x1e3e373876d8b36 0x1d942b08b971209)))) (q (q (q (w 0x144c4b247658a46 0x5943b087648f23 0x1d860288a0682cb 0x2b62364c4bf0d91) (w 0xb9c5aa47658356 0x119e22884668f4b 0x169a2d1c4bf0b45 0x130431345a7897e)) (q (w 0x139622984e48c4f 0x26722d2c4bf0b49 0x14c13847cd970e 0x52e028814a84e3) (w 0x5320a3c051028d 0x1440a4414d80a2 0x134625d84d08293 0x118a032c04f00c9))) (q (q (w 0xc9c52d4463889e 0x1f6e25f8ad28fb3 0x4ca38cc4030e31 0x12cc26641338092) (w 0x11960268464899b 0x1162030c04700c1 0x12dc2ca4459888e 0x187625c861c8b2b)) (q (w 0x99a2e4c44d0b91 0x12c13442678096 0x1fce18d8aa084d3 0x2a4a3fac32714b9) (w 0x182457647f78656 0x26d632e89d8933b 0x2cda4ecc65d1665 0x242448149f389b6))))) (q (q (q (q (w 0x27ee2b98b189207 0x8a2503c6550cf5 0x12e42c642298982 0x287632a8bb48b1b) (w 0x4a252dc32b1535 0x121c5c141298092 0x1c06380800894bb 0xb2004c6fd0011)) (q (w 0x1c6c046402d8e0a 0x1c1638b808c8dfb 0x2ca046c71f0119 0x1e5423c40b38e46) (w 0x126e3cc849a88f3 0x172238bc7af0b91 0x1ec42e4471b8f6a 0x17263d985c88e3f))) (q (q (w 0x1912391c7cf0c89 0x1f2c3e446458fa2 0x2ce3e580b28f2b 0x1dba3c6c7ad0f19) (w 0x1fac016476f8fd6 0x1c8e3f58722805b 0x1d323adc7830eb5 0x1f8c382474d8f06)) (q (w 0x1e0e3f287b68e0b 0x2a5226ac7e509a9 0x1f9438b47998fca 0x1e1e3e987868e2f) (w 0x1caa393c7d30e4d 0x1f4c39f472b8fa6 0x1d0e3e987428e7f 0x1e2238fc7d30e3d)))) (q (q (q (w 0x1e9c00447898f4e 0x2363d3808c8013 0x1c5223cc7a708f1 0x1dd439747158eea) (w 0x1cd63ba87348e5f 0x1d523a3c7750e8d 0x1dd438047558eea 0x113e227801c8e03)) (q (w 0x7223ec47d0039 0x111400e445388a6 0x1146228801c888b 0x72243c4870039) (w 0x24cc00e4775903a 0x1eb649a801c8f4f 0x723d7c92f0039 0x225c00e47b1916a))) (q (q (w 0x1ed64a6801c8f67 0x723dbc8770039 0x234400e47c9927a 0x1f3e48c801c8f97) (w 0x723e8c8eb0039 0x252400e47d390aa 0x1f964a0801c8fc7 0x123200ec9450039)) (q (w 0x4424640198032 0x6e00d848c8023 0x1192246c8210919 0x1eb2232c4b50892) (w 0x12f423347ad9056 0x111640f844488cf 0x1dd2228c05508a1 0x20a43d34775808a))))))) (q (q (q (q (q (q (w 0x1236415848c8f4f 0x1eba3f5c69113e5 0x202c3d847af904a 0x1ece40387b28f63) (w 0x1eda3dac8430f69 0x20cc3e447b79006 0x200e41789388f93 0x1f3a3e5c80f0f95)) (q (w 0x204c3e847cf9036 0x1f4e3ff87d28fa3 0x1f923f1c83f0fc5 0x20ec00e47e5906e) (w 0x202e01d807e803b 0xa2414687ad0141 0x208622784fc903b 0x2d4a417c6510662))) (q (q (w 0xf2c1f989750b22 0x215600c88028b23 0x258414682910022 0x225e0c5848690ef) (w 0xd6a45ac31306b1 0x194427e48d18626 0x246632684fa91d7 0x2c32497c331073d)) (q (w 0x1a942aa85630d02 0x5fc1cb49338d56 0x39249aca430142 0xccc26e8135030e) (w 0x24e63258a4a826b 0x24f618283071269 0xe624a0c6991471 0xcac20189458d32)))) (q (q (q (w 0x1a7444b839a9293 0x198c13687b4912f 0xc5c18c86f8929b 0x61434e8adc93e7) (w 0xccc19884869473 0xcac2018a549497 0x2996293885694ab 0x14b44ab4a938a56)) (q (w 0x2a6e5498a9590c2 0x281428d852d10bd 0xe3c21682c2940b 0x2abe57988669543) (w 0x2b3e476852d1099 0x1532569c51912c9 0x26a43b44ad98d3a 0x1da618988d1067e))) (q (q (w 0x267c4c0851d10c1 0x1f9429587d2933f 0x1f4c28e87c895cf 0x2544293896895db) (w 0x2b4e569896895e7 0x2c664b4852b10b5 0x2cce1998bb70031 0x2cde14687330035)) (q (w 0x2b345aac13b179d 0x2d6e1f683770872 0x1ea25b8c61f0be1 0x14c42ca80af0e06) (w 0x107c20e86a70396 0x280c4de89cf16a6 0x19fc3ea87e10fae 0xbd42fa8a1e96ef))))) (q (q (q (q (w 0x259c41a89c296f7 0x193427c4b83927e 0x19844fc8b7e970b 0x77406d814c93f3) (w 0x226c44a89c2970f 0x2e4e33583589723 0x2e561d383bd115d 0x2e5443583a510e1)) (q (w 0x12d43908464972b 0x1c861318128896b 0x1c82140c2811385 0x924016472184ca) (w 0x3dc034845700b6 0x3de00d8854805b 0x1aec34786910c22 0x643db44578d6e))) (q (q (w 0x6451348558036 0x1a443088b978036 0x2ece35b86bb0d1e 0x2ed600d80190fa5) (w 0x1ec23d1c2f70f45 0x425dec0190036 0x1aec34786910c22 0x1d4c1424bbf8d6e)) (q (w 0x2f1e2f380098012 0x137c270801b08a5 0x2f26285850d00aa 0x2f3e19481050699) (w 0x1f8a5d9cbbf1765 0x3cc19f4bd1864e 0x26a44f040f38cbe 0x24245d94bd38ef2)))) (q (q (q (w 0x6400887ce9767 0x443e54bd58036 0x2ef25ebc01b0032 0x2efc22b4bbd8022) (w 0x17c13e445792c2 0x2e5e0088b96977f 0x170a334c66914f1 0x18543164a798986)) (q (w 0x2f6e345866897b3 0x6c00880190fa1 0x235c5eb4bdd91e2 0x1a2c1e9866897af) (w 0x182c3028bd697bf 0xf6c1ee86fc97c3 0x2f96517841e97c7 0x2f9242ac01110a9))) (q (q (w 0x2f525f2cb3f07a6 0xfdc5664bd5923e 0x1b625f3c443087a 0xf4c5884be98c2a) (w 0x3de00880f69623 0x1ae25f5ca2f0679 0xc325f6c68f0c0a 0xd2a5f7c09b0122)) (q (w 0x182c35d4bf184b2 0x2fd61f286c497e7 0x2fde1b6842906e1 0x1eca5fcc76b083d) (w 0x2fee008801b0032 0x2f925fec3d30d89 0x95c1a94be58746 0x2fee44e8bfa97ff)))))) (q (q (q (q (q (w 0x1a2c1f186190d85 0x112c22689e69803 0x12e425b86c09807 0x301e134827a980b) (w 0x30260e481cb0d89 0x74e34581d317e9 0x1af45fac5a90ddd 0x303630686b89817)) (q (w 0x303e17983cf0839 0x30460f783d1083d 0x194a609c2591181 0x18344614c1588a6) (w 0x30662668632982f 0x306e25984b90c61 0x30764c886e31311 0x2632512ca251255))) (q (q (w 0xdfa60fc6e50dd2 0x30861a883530646 0x308e19183730699 0x3096601831b11d1) (w 0x1f4a613c3d30f45 0x9ea614c105022e 0x215a012c277004a 0x2bdc00d4c2b8a46)) (q (w 0x7dc20f4c2d84a2 0xe1a618c3a7185f 0x2ed2619c3150746 0x2ed642d868f0d22) (w 0x9dc5a0c3cb1681 0x30de08b8a26986b 0x30e619183730695 0x30ee1f483e71645)))) (q (q (q (w 0x30f617c82ff1161 0x7261fc6671191 0x25b400d80110032 0x3102621c60b1883) (w 0x445da4c458c22 0x2ed6348868f10b6 0x254a07bc96101ed 0xe8c20e4c478a5a)) (q (w 0x2172624c3d305fe 0x31365ba8c4b988e 0x6c00880190fc5 0xfe41b44c4f92e2) (w 0x9f2628c32306e6 0x8b413d4c53847e 0x14944be4c5584fa 0x7e437e4c5790ca))) (q (q (w 0xfe41b9843c98b3 0xd64390835a98b7 0x90413182768e43 0x317e26f865298bb) (w 0x311a630c3f91511 0x2b8c4084c638a4a 0x319619487d095c7 0x1a8a0a8c15104f1)) (q (w 0x31a62ae8c678bf2 0x1b0a2b2c7930ac9 0x7e421147938c2e 0x1ee43004c6b85fa) (w 0xf84361460188f2 0x31be1e98b5298db 0x2332638c52512f5 0x1352639c3a9075e))))) (q (q (q (q (w 0x31de5918c758486 0xd4a63cc26d06d1 0xc9c61b4c7b84ba 0x9641a583530652) (w 0x31f603c81c0986f 0xbce17983db0839 0x31fe4008875143d 0x12c046874504d1)) (q (w 0xf7e18d83de9903 0xe1a641c2cf0b19 0xec23141c5838a 0x1a141da89ea990b) (w 0xb5c1678276990f 0x45c0828802859f 0xf440e2841e9913 0x165439787a8838b))) (q (q (w 0xc1c3c5472f8266 0x138c19486528f17 0x323617f8a009917 0x1f42647c10506a1) (w 0x1ec2648c86f022e 0xc9c12c8c9384ba 0x32561a683530652 0x325e2fd82f9164d)) (q (w 0x17940bd87350f2d 0x21c20bdc385070e 0xf0446588af186e 0x18b239ac3bb077e) (w 0x188c36c47c58f8a 0x32664ff86aa986f 0x2d0a64dc59b13dd 0xc7c26a4c9d822a)))) (q (q (q (w 0xcbc2274c9f863a 0xa5411e4ca1865a 0xc8c1ba836c9947 0xdac1378aca994b) (w 0x2b2e1bb8b6706d2 0xcfa653c6410d85 0x32a607783ad0cb2 0x246648c84a51709)) (q (w 0x32ae2b385990b81 0x13e2656c0dd0299 0x32c62bb8caf821e 0x298419f4cb38ca2) (w 0x32de0eb8146996b 0x29ba63bc24b18ed 0xf641ad4a6f8656 0x8e414c4cb98626))) (q (q (w 0xccc0c0839a9977 0x1fa619887e8997b 0x32ea65fccbd0fc6 0xea439a4cbb85c6) (w 0xeec1d488ca8e6b 0x330e0f8841e9983 0x11842274cc587ae 0xca419385d3198f)) (q (w 0x174435c4cc986a2 0x149c4824ccb89fa 0x333e12e8a26999b 0x2432668c68f0ca5) (w 0x15d427c84d90a36 0x334e4828527121e 0x13e266ac52d109d 0x334c4894cd78ca2))))))))) (q (q (q (q (q (q (q (q (w 0x163c5d64cd38caa 0xc9c6634cd9824e 0x331e1a78b2f0652 0x336e129825b0911) (w 0x334e66986571215 0x196448581151195 0x241466a8cd30cae 0x2c1e3848b0699a7)) (q (w 0x2efa66ac74b177d 0x17a436c4cdd85f2 0x1a442b686b699bf 0x338e517833e99c3) (w 0x13e2672c4c70c61 0xd40b64ce78ada 0x287a674c11309f6 0x136427b4ceb8d12))) (q (q (w 0x33ae3438cea99db 0x1c46382871100d9 0x2d3432881e714b1 0x9f2677c50b0a1e) (w 0x34c0a34cf1848e 0x33ce287850903ca 0xdc267acacd0875 0x33de196867704da)) (q (w 0x33e6129825b144d 0x331a67dc3bf0839 0x22ba67ec11504b2 0x1bd419f4cff99f2) (w 0x185c50f46f58686 0x1a043524d018c32 0xbd45bd8a1f1a07 0x340e2fa8d029a0b)))) (q (q (q (w 0x8541028b6719e9 0x27cc074833e99eb 0x341e59186fd09aa 0xd0c19e80f113e5) (w 0x39c2a784f89a13 0xbf40fe84229a17 0x343e0fe8a1e9a1b 0x10742118cc507aa)) (q (w 0xd64139833c998b 0x125c2a88b0c84e7 0x1a9a688c6a70d4a 0x34562a88d138d06) (w 0x27c438582730839 0xd72139c313137a 0x46c50d470b993e 0xc9c1948a26993f))) (q (q (w 0x346633f86a29a2f 0x1a9a68dc49d08c5 0x270a685c33f1a16 0x1e6268ec26504c6) (w 0x2d4a68fc5510ab2 0x17e45bd45938b26 0x7ec2114b7b8606 0x1a042fb86a49a43)) (q (w 0x34962c28b969a47 0x6ec0db84ab0101 0x349e10280a08957 0x349648485711a49) (w 0xcfa693c2151a4d 0x146c2324d2981d6 0x27cc694446588d6 0x34b607586f89a57))))) (q (q (q (q (w 0x34be31283fb0db1 0x2ab2698ca9f0679 0x19dc5654d33935a 0x15562aa8d129597) (w 0x27f2689c66f1a5d 0x13f2697c13f0cf2 0xcd460a4d358c9a 0xcd600c8011091a)) (q (w 0x34de4568247111d 0x34e600c8011023d 0x34ee27180d50a99 0x270219ac01b0669) (w 0x1f2422880510ce2 0xec41c349c1890e 0xca41bc8a329a7b 0x28de12a8a369467))) (q (q (w 0x317a57ec4ad15f9 0x8f269fc6970ce2 0x313a174c2e505d2 0x2b426a0c6930d3a) (w 0xdbc1b341d583aa 0xdbe17f841c86cf 0x21f442a4ad18776 0x21f6192839a90ab)) (q (w 0x24a26a1c67f168d 0x21726a2c3c70772 0x63a6a3c0f901de 0x122c2f6839f01b6) (w 0x352e19684509a93 0x227c45185151141 0x5ac018816e9a9b 0x3546032816e9a9f)))) (q (q (q (w 0x354e196826d06d9 0x35562cc86970db5 0x270a0a4c1dd0291 0x106c1c2822f0592) (w 0x5041b541dd83fa 0x130425f86d68283 0x2d9c0a080a08837 0x196c6434141865e)) (q (w 0x355e1728298990f 0x13e427b8109089d 0x248417d88bc9ab3 0x248c17d88be9ab7) (w 0x357e349887c9abb 0x2ab20a4c0db0291 0xecc4554d618bf6 0xeac4624d63875e))) (q (q (w 0x1aa26b2cd6311c2 0xd3a354c6ab0c6e 0xed443946ab847e 0x144029836c9acf) (w 0x35ae03881b69ad3 0x35b634c84030db1 0x219442583bb10a1 0x35c601f84629adf)) (q (w 0x35ce1b681e306d1 0x144a6bac181037d 0x1aea6bbc4e10286 0x29640504d798b0a) (w 0x1542334a5996ce 0x35ee30286b488cf 0x35f61f6832b06d1 0x1ae26bfc60d058d)))))) (q (q (q (q (q (w 0x2b5e349839b15ae 0x18be05880af0c5d 0x122c44b8d57073d 0x62c1998017001a) (w 0xcec31c83428317 0xe7c11b82988677 0x6a40c7434387de 0xacc1cd80c5095e)) (q (w 0x340208033055a 0x182435d407380e6 0x225e24e84d08567 0x1ed2658c6491961) (w 0x355e4ba801b0032 0x5ac0b680b900c9 0x159c2b9801a9b03 0xcf407a8c749b07))) (q (q (w 0x182435a4c75867e 0x361e148839e9b0b 0x355a3a5c74b0679 0x1bf26abc9750022) (w 0x107421183cf03fa 0x1e40c087b49b13 0x174a6c5c1c10376 0x202a6c6c03b0072)) (q (w 0xc9468b480b894e 0x350634d8d409a2f 0x2e5a09ac1030269 0x22ec5de4b979212) (w 0x2dc634a8b70977b 0x310a512cc1f1449 0x18246224c1f8c0a 0x30a60868c289887)))) (q (q (q (w 0x35da622c11b1911 0x25345874c898cf2 0x310e62188c2929b 0x323a026c04d0969) (w 0xcc465144b58652 0x2c2633c8b08991f 0x20ba0c5c69d0315 0x196c634482f8666)) (q (w 0x328e18a8ca898d3 0x28fa5a4c3b51691 0xcc459b4a3f9ad2 0x2e464028b90966f) (w 0x50263fc87b18fd 0x1a6c6a441418026 0x34760258d1c9953 0x342a680c4b91a01))) (q (q (w 0xc0c6824d0b8cba 0xc24049830e9a0b 0x1a5434b8b968613 0x136450a430f8d32) (w 0x62e009818a942b 0x6fa56cc18515b1 0x19ac65c4d49830a 0x35de48c8d409973)) (q (w 0xdaa5d0cba103fd 0x90c37c4d8f86ee 0x4341a64d918496 0x36562ac86a89b27) (w 0x34261dd865d1a11 0x2dce2cd84e116e5 0x7026cbc1df0325 0x1cca6ccc21500e2))))) (q (q (q (q (w 0x6141cd47338bd6 0xaf26cec69d1b37 0x1a6c4974d9f8512 0x31961938c64925f) (w 0x6f26d0c25506a1 0xa544974da3830a 0xcf415086a49b4b 0x10944f889cf0712)) (q (w 0xf143ea87e10fae 0x9644f242a1862a 0x36a637c8d109b4f 0x32426d5c46111d5) (w 0x36b61a9834b064e 0x2f3c6d6825d18c9 0x2c0435b4dad832a 0xfbc1cb4b018afa))) (q (q (w 0x25161f989449b5f 0x36b41a68a371921 0x9a26d6c195179e 0x2f726d8c4d50e82) (w 0x1a4c5f686b90c16 0x1a745258a849b67 0x1a4435c4a85830a 0x3d44f94db58c1a)) (q (w 0xcf417e8be31b6f 0xee4211841f0676 0x36ee192834c9b73 0x26a44e78a9f067d) (w 0x12045b14dbd8cba 0x36fe1f08b9296c7 0x6ec0df80b70101 0x18d431d86a49b83)))) (q (q (q (w 0x28b651683509b87 0x371635a84a90d6d 0x371e27b81ab09f5 0x6a6e4c60f0035) (w 0x17c26e5c6110c12 0x105417482eb0576 0x24bc34d81df14b6 0x1d400d8a431516)) (q (w 0x3c542833100fa 0x3722175c28d002a 0x19fc334492f8c0e 0x228c17f89889b93) (w 0x94c3078af89b9b 0x237c17f888c95f3 0x374617f898e9b9f 0x374e129892f0589))) (q (q (w 0x28626eac5770b7d 0x16042574dd78d26 0x37664e2836e895f 0x2b7a699cd33156d) (w 0x2cda56fcb6d0626 0x3c542807d05d6 0xeec47342eb802a 0x376e13987e0966f)) (q (w 0x2a1414682eb1ba5 0x189a175c015001e 0x2d5c3624a8585c2 0x271c5018cb916af) (w 0x377655181c09ba7 0x9b467b815d06d1 0x48c490415d8cee 0x8f416e830c9bbf))))))) (q (q (q (q (q (q (w 0x18f41ab4de1857a 0x28bc4df435786be 0xcec07d89f286bf 0x75416e815e9bc7) (w 0x196c2ab8c9882bf 0xc4c19e41d5877e 0xfcc37286dc8aaf 0x16142b8801a9bcb)) (q (w 0x36fc4e6867a9bcf 0x156c42a49cd8636 0x11ec10f821112d2 0x106a6f4c483090a) (w 0x4743d6441b8cde 0x21526f5c3510212 0xc946f54ded8ac2 0x215410c85c29bd7))) (q (q (w 0x2b1c4e88aac9bdf 0xbdc12382a69be3 0x37d65e189609be7 0x23c26fbc50b12c9) (w 0x19546f84df98e32 0xf3418786e09be3 0xf2c6e44dfb8796 0xc4c1ec8b929b93)) (q (w 0x37f608a8cc69727 0x27ba6ffc0c906b9 0x25944b08e018cf2 0x38161fc86dc9c07) (w 0x19fc5cb871912e9 0x12fc23d84c10d0a 0x1eb2703c483090a 0x34b45864e098302)))) (q (q (q (w 0x382e1dd8aac9a5b 0x2e62706c9f11561 0x2f045694b99843e 0x38462ba85bc9c1f) (w 0x381625f84c11c09 0x14842b08def12d1 0x121425d84bf08f6 0x37d26f7c54f0906)) (q (w 0x384e2de8b990aea 0x383a70ac10d1845 0x380a707c4bd097e 0x12f425f851d0a4a) (w 0x385e12388ba9c07 0x386612882570f59 0xd6270dc11b1845 0x387625e84c11756))) (q (q (w 0x36fa70fc05f12a1 0x13045d44dbf8636 0x9842ee4ba9897a 0x388632384bd0982) (w 0x94412b8e09072d 0x7f43814e09855a 0x38961ba8d929c47 0x142c0938bab06ad)) (q (w 0x2eae25e84bf0982 0x2592713c2591685 0x12fc7004e299912 0x383c58c4e01897a) (w 0x216c71288549c1f 0x121423d81fb03ee 0x2072712c3230906 0x38ae15f82c700f2))))) (q (q (q (q (w 0x38b612d82530f59 0x1aea617c3b9185d 0x19e45824e2f8afa 0x38c640e839e960b) (w 0xc8c719c3750699 0x38de123833a9c6b 0x12fc23d84c11bf5 0x14844f789609bf7)) (q (w 0x25a425e84bf15a6 0xc8c1ba834e9c73 0x38f6506867a9c77 0x32c2fc85351371) (w 0x1a9c681822f0496 0xe14558833f0d4a 0x10944d489cf070e 0x38fe56887770ef2))) (q (q (w 0x390670e866d12c9 0x1772721c23904e1 0x27c260833104e2 0x4341a94271897a) (w 0x391e1928b1c9c8b 0x1772724cd911619 0xd64725c2610cde 0x199c726c4bd0982)) (q (w 0x19bc6fd4e4f8626 0x1f544e38e4f1bf7 0x393e33386590cf6 0x25d41ec8e1d15a5) (w 0x271c18985a91c9e 0x199c32c867b0faa 0x1e408581c09c9f 0x15f4729c7ad1ca3)))) (q (q (q (w 0x22ec42a87e9197a 0xee45cb885b03d6 0x39042108e21076e 0x2e4c5638c49082a) (w 0x121423d86bd07b2 0x1064241809f013a 0x271c189835505fe 0x19ec3f089bd0faa)) (q (w 0x2e4e4b686670cb2 0x1b8c20dc68d0835 0x25a45c989751cab 0x25825c9c9711c9e) (w 0xd2c1bf81150a42 0xc441aa841906a2 0x9da5c9cb9311ae 0x1d345c9823f1c96))) (q (q (w 0x130431c867b0fc2 0x199c4b682ff097a 0x199c72a89691c9a 0x38e25c9cdfb12e2) (w 0x3842725cad30ce2 0x195c4b08e4b0dc6 0x2e4c4e387d50cf6 0x199c4b884bb097e)) (q (w 0x1b1428089649727 0x280c1ad8e119c3a 0x7ac2108777138e 0x195c4b085750b7e) (w 0x12fc33d86370c72 0x199c4b682ff0976 0x2eac4b24e4b87b2 0x16fc2ba89610a2e)))))) (q (q (q (q (q (w 0x10840f584bb097e 0x25b417f87e1137a 0xf6472587d5138e 0x25c45c9897515e6) (w 0x392e33986e09727 0x2f02726c10d1c69 0x2542727c4bd097e 0x216c72789650a36)) (q (w 0x2e4e5c988f11c06 0x38d26dbcdb70675 0x8e42ee4e4f822a 0x1eb272ac4bd0982) (w 0x1ba45cc4e5784aa 0x383c5c9891f12e2 0x106a72cce0310b6 0x2e4c48f89710dca))) (q (q (w 0x280c70887f28837 0x1a2c55b87d5138e 0x199c20d897507c2 0x396447883130cb2) (w 0x2e4c5cc891e8837 0x22ec1e189e09733 0xc4c42a86b50c1a 0x2adc3f089f10d26)) (q (w 0x106c5cb8de512ea 0x12fc242848308f6 0x2e4c48f89710982 0x384632c8e5911e2) (w 0x131c265870d00c1 0x3174319827d0de6 0x183445d82f9048e 0x24c441386b50be6)))) (q (q (q (w 0x1e543f0874d0d26 0x37944ba8ab70fba 0x2e4c48f84c1097e 0x196472c88f112da) (w 0x3ec5cc8969029e 0x38446eb896101da 0x11ec20d8b9712e2 0x385a265c4850906)) (q (w 0x132c35a8a490c1a 0x2adc3f089f10d26 0x106c5cb8de512ea 0x12fc242848308f6) (w 0x2e4c48f89710982 0x132e32c8e5911e2 0xf2c21d8a310615 0x132c42d837d1c82))) (q (q (w 0xcdc333809f012a 0x1f544e386930626 0x2e5c6f28975156e 0x1214241847b0836) (w 0x247c4b884c1097e 0x196472c88f11726 0x9845d18ad28997 0x12f417c824704ee)) (q (w 0x25d455b87e10e9a 0x11ec20d8b971bca 0x130425f84850906 0x132c374865912da) (w 0x1bce4b88b93123e 0x4e41cd8583031d 0x142c32589610796 0x38e42908b191c3a))))) (q (q (q (q (w 0x1bcc45d8c0d15a6 0x271c26586e912d2 0x1a4c4ba8ab70faa 0xc4c20d8b971bca) (w 0x12fc23d84c10cb2 0x12f4241809d090a 0x199c5c9891f12e2 0x2c7a20dce5911e2)) (q (w 0x258432584cb86f2 0x16a42908e391632 0x25a43748e128de7 0x1bce25d84bf0de6) (w 0x63c70c83430735 0xde45198d930ee6 0xc94241809d090a 0x106c37988d68e1b))) (q (q (w 0x106e4b88b93123e 0x1bce45d8e19057d 0x19545b68e0311e1 0x45c71349718836) (w 0x20ac04e8095103a 0x2e4e1e08c8c95a7 0x121411b8e190531 0x388413b4b99813e)) (q (w 0x8fc70c88bb05f2 0x25b455b87e10e9a 0x9ea62ec41b0caa 0x1d345d482611c3e) (w 0x19544ba8ab70fc2 0x17ec3524de58836 0x4ac4d58a069c23 0x25d438c88f10cce)))) (q (q (q (w 0x130412383c51a66 0x384e20d8655097e 0x37da70bc66f0dc1 0x12fc701851d0ec2) (w 0x22ea6fbc85b097a 0xebc1d988d71626 0x198433287909c07 0x223c8c4bd097e)) (q (w 0xcf4013822f05a2 0x26d41c483871a06 0x209c18a83af0542 0x1a144b686551262) (w 0x27c43ea84250836 0xa863eb89cf0fc2 0x23c44ba83751519 0x10741e583cd07a6))) (q (q (w 0x28cc48f82ff0752 0x1f844de82a111ae 0x3840718791140e 0xe0c0c98af1018e) (w 0x25b420d8483013a 0xe623c8cdf702e6 0x8fc5cc82771c42 0x2e5c192818106a2)) (q (w 0x1214241847b0f22 0x1bca546cdf7021a 0x247c18682ff19f6 0x25b420d809f012a) (w 0xd443868e190c26 0x6043508391071e 0x11ec3c88b97064a 0x37dc08684850906)))))))) (q (q (q (q (q (q (q (w 0x106c50387e1137a 0x247c17f8a8c8de7 0x2a363a6896d0e1b 0x10e41a98e090615) (w 0x2a34704c21106f2 0x2e5c04f80950de6 0x1214241847b0f22 0x281c3f08df7021a)) (q (w 0x25470446f38836 0xf2c386810d013e 0x281c3f0874d0de6 0x2e5c6fb841b12da) (w 0x1214241847b0f22 0x199c6fc89748de7 0x1c3625f84c10cc6 0x19c437083cb1755))) (q (q (w 0x1c6418788f1170e 0x1f544e384bf0982 0x1e445cb870d140e 0x106c242848308f6) (w 0x2e5c38686f2951b 0x1214241847b0f22 0x15c08581708de7 0x984136827b0f5a)) (q (w 0x10e4177867706d2 0x6046fb821106ee 0x235c5b487e10e9a 0xcac20d870d0de6) (w 0x120c23d8791172e 0x38b47154bab890a 0x382c2f985fb1176 0x27404a891f061a)))) (q (q (q (w 0x273c32a882b013e 0x106c4b68b690fae 0xfb45d54df98e1a 0x130438c89751bf2) (w 0x1e445cb8181097e 0x235c242848308f6 0x28444b04bab8de6 0x1e408581c10246)) (q (w 0x382610884190836 0x259461d813109a9 0x2544289805d1c3f 0x9413d8359024e) (w 0x19343238e2106ba 0x38243d6822b0fd2 0x12c425f85f31c5a 0x37dc4988827097a))) (q (q (w 0x1d343ea89c70302 0x1c3420d8b690fc2 0x120c23d8791172e 0x2eac4788313090a) (w 0x387a704c6f311ae 0xd6409380ad0a26 0x38841ae802504f6 0x8ac3f4864d0c8e)) (q (w 0x209c25e84b1097e 0x153c729870d1262 0x195470486a30c66 0x1d343ea89c70302) (w 0x1e543eb89cf0fc2 0x1c344b68b690fba 0x120c23d8791172e 0x2eac4788313090a))))) (q (q (q (q (w 0x37dc10886f311ae 0x2582056c41b0cfe 0x10fc0b286eb1baa 0x12ec25f80ad05de) (w 0x235c20d86a11056 0x37dc10884190de6 0x17ec70940ad92ea 0x385a6eac41b12da)) (q (w 0x12fc26080ad061e 0x1bcc46b8dd51176 0x120c23d8791172e 0x39c0b540ad890a) (w 0x25d44df81eb151a 0xdec17f83bb0846 0x1954056891f1bf2 0x27c44de81811bee))) (q (q (w 0x106c4b68b690fc2 0x235c5d588f10e1a 0x11ec3c88b970de6 0x170a056c4850906) (w 0x25840918165085a 0x16444b485dd1962 0x98448f89650422 0xf2c45a8ad11c3a)) (q (w 0xc4c6ea88bb015a 0x280c4de8bab11e2 0x2da43ea87e1138e 0x12fc26086f311ae) (w 0x106c41584bd0976 0x2e5c3868df712da 0x1214241847b0f22 0x158427c8960815b)))) (q (q (q (w 0x106c32a8b8f0a9e 0x24cc2fc8b0c8b23 0x23c4189833d1b22 0x15542c889750e32) (w 0x1f5c4f889cf1a06 0x13045b483c70fc2 0x24c441384b1097e 0x1c344b6841b0caa)) (q (w 0x121442a8791172e 0x38c06a80c708f6 0x164604e8483031e 0xaac21181a10d51) (w 0x8fc48f85fb0792 0xd4451988bb187a 0x26f43ad89cf1626 0x235c50387e10fae))) (q (q (w 0x63c19980d50b22 0x106c04e80ad10aa 0x2e5c3868df712da 0x1214241847b0f22) (w 0x23c43328e28815b 0x68625e84bf0cce 0x287c6c882d504ed 0x24c441384b1161a)) (q (w 0x17e42b186a88b23 0xf2c1b7891e8de7 0x2e5c199839b1282 0x34cc33e868512ea) (w 0x120c242847b1362 0x1f844de80ad0caa 0x106c4b681a1140e 0x15442c888d68f23)))))) (q (q (q (q (q (w 0x23c44b48e2503fa 0x1bb42a78ac70b86 0x19f418786a712ea 0x11ec1c183330736) (w 0x2b435084bb097e 0x1954681874d018e 0x1e442fc87d7139e 0x108c0e481eb0832)) (q (w 0x26f417f841d0796 0x25b40d08a070fc2 0x2acc46b45918836 0xa7415f823f04b2) (w 0x106418685911212 0x5c04f8095090a 0x68450387e113e2 0x1e442fd88bb0be6))) (q (q (w 0xb122c8c41b12da 0x2c4c12c810500fe 0x3404a847b0652 0xcf429a8e4880ff) (w 0x1fc46b83150542 0x242414e86850d4e 0x209c258809f090a 0x27c406380171262)) (q (w 0x273c32a8d030fc2 0x17cc0d08a070fae 0x1e442fd88bb0bf2 0x27ca03fc41b12da) (w 0xcf419d827d0046 0x14c43148b0d1b22 0x209c25886c50d86 0x1f5450180c71262)))) (q (q (q (w 0x340c3f0874d13e2 0x2e3c33f87910bf2 0x2b4199894112ea 0x273c03f8591123e) (w 0x25b40d08a070fae 0x216a150c41b0caa 0x322409b89650a3a 0xc4c07388f101ca)) (q (w 0x12f425f833d0676 0x68450387e113e2 0xe6c326841b0caa 0x1fc19982a10796) (w 0x41c0dd42a1815a 0x25a442a89610432 0x2c3468885550aa6 0x12c4241848508f6))) (q (q (w 0x195468180ad1262 0x2a362a7896d0836 0x24c44138d910541 0x19545c78a8d018e) (w 0xccc4a089750cfe 0x164448f807f015a 0x1f5c4e787910bf2 0x106c4b681a1140e)) (q (w 0x4146f689608543 0xa8446b8b130212 0xccc4a08975171e 0x22ec2c8891f00fe) (w 0x121423d87910bf6 0x273c05686550906 0x25b40d08a070fae 0x14944b0407f8836))))) (q (q (q (q (w 0x4040848df48543 0x6dc213891e8b23 0xa6404083bf072e 0x2c4c5cb834d1176) (w 0x254242847b1c06 0x2b420d8483013e 0x1fc1948017001a 0x389c45d442791ae)) (q (w 0x21541da83c9172e 0x120c242847b084e 0x164446b807f0836 0x41c6fa442791ae) (w 0x109c1e3885501fe 0x1214241847b00fe 0x86457945918836 0x6ec2bb8b188f23))) (q (q (w 0x247c1e388550f22 0x1fc21380ad0776 0x1214241847b0836 0x38841cd47918b22) (w 0xc4c468835d0796 0x49c3c8813711e2 0x1f544e380ad1452 0x2e5c19981a1140e)) (q (w 0x106c03f8427075e 0x1644242848308f6 0x6ec1088bc28343 0x21540d089610246) (w 0x2b41dd891f078e 0x11ec20d807f084e 0x1fe2c884850906 0x174a0d0c25d1cad)))) (q (q (q (w 0xfe4370442788c6 0x1e46569839e8b23 0x235c45d8e191871 0x2b7448483af0766) (w 0x28a603f80ad0836 0x68603f81a11871 0x209c25885551a59 0x2a3620d86551262)) (q (w 0x216c4b480e91b51 0x21540dd8de90432 0x90c125854f151a 0x26d419e89d901ce) (w 0x17e42fa89f1139e 0x281c4d887e10fae 0x12c4241848508f6 0x106c32a8931104e))) (q (q (w 0x2a3618a80ad12da 0x1984331859112e9 0x235c56e8909151a 0x12fc2608a290342) (w 0x68620d8e07015a 0x38044b0852312a1 0x25d22c8c66512ca 0x31241e589519c96)) (q (w 0x281c3f089bd15a2 0x25b425f84c10b22 0x16460d0891f0836 0x26f456883cb0735) (w 0x1c341958a070fc2 0x121423d8591172e 0x247c20d80ad0906 0x25422c8c96d0342))))))) (q (q (q (q (q (q (w 0xf2c43e890907a6 0x281c3f089bd083a 0x106c05684bf0982 0x25b40d0891f05fe) (w 0x216a4a8c59111ae 0x321c4b888551c9a 0x1de43bd89cf141a 0x38041e58961083a)) (q (w 0x25d44b289090dc2 0x198433186650e1a 0x13042c888d712a2 0x120c24284bf08f6) (w 0x68448f82ff0836 0xc943c8459192da 0x21545cb88bb11ae 0xf041d483bf0776))) (q (q (w 0x11ec0d0891f0b22 0x2b420d8483090a 0x379442d41a180fe 0x215418788d71c9a) (w 0x11ec1e083a90776 0x68420d8483090a 0x343a2c8c96d05fe 0x153c2e189690aa2)) (q (w 0xbcc35383dd03d6 0x26f44e7841d0846 0x1f843eb85f90bea 0x25d43768a071362) (w 0x11ec5cb830f0e1a 0x120c24284bb097e 0x1a8449888270962 0x68420d8e070caa)))) (q (q (q (w 0x16444b682ff0832 0xa7401d82c08977 0x174c5d4826d0f5a 0x17cc2fd88bb1c5a) (w 0x381c03f86551362 0x25b404f8419061a 0x12ec1c18591012a 0xb060d0841b090a)) (q (w 0xb04332850912c9 0x191c32684bd097e 0x1b9c70742c18342 0x120c242869f1c0a) (w 0x247c0d0841b0d42 0x317461c44bb8582 0xb0448f81a100fe 0x12fc25d871912ea))) (q (q (w 0x48c4b041a18982 0x106c0db81bd0232 0x8647074591815a 0x22ec40e80790b22) (w 0xe5c0d088d71baa 0x2b4415809d012a 0x247c25d83ed00fe 0x118440e45918582)) (q (w 0x25841cb8e2d0ba6 0x1a9c45d85f30ac2 0x235c1e38dd50d4a 0x273c2c888550342) (w 0x1c341f68a070fae 0x381c160891f0976 0x27404a848508f6 0x106c32a882b0906))))) (q (q (q (q (w 0x17720d0c07f015a 0x22d41e583971c86 0x27c26086471c42 0x1f544e380ad097a) (w 0x23c420d8667140e 0x24e413842c18342 0x9c60d080ad0736 0x98c4988827150d)) (q (w 0x38c225dc1a111e2 0x9842ee801f0c96 0x140c30b89e70976 0x19fc36286c30262) (w 0x3874468897512ca 0x9c41e583f306b2 0x13046ea88bb0582 0x20ac25e809d012a))) (q (q (w 0x271c03f80ad0caa 0x199c50387d51406 0x23c4189841b12da 0xebc54642718342) (w 0x106c13889090d0a 0x9c60d088f10cce 0x1d540bb82850711 0x155458687970df2)) (q (w 0x109449888270962 0x1f544e383df0636 0x1a942fd85f91a06 0x199c50387d7139e) (w 0x1a1432a81a111e2 0x279a160c41b12da 0xe2406884bb8b92 0x1e5c23c8755050a)))) (q (q (q (w 0xc6c21289310962 0x340c3ea89c707be 0x273c35285fb0bf2 0x23c43338a070fae) (w 0x25b434286550342 0x46c66440d18836 0x2c3406886f88a07 0x215428189610aa6)) (q (w 0x120c242847b0582 0x24c441588270962 0x1a9c681827111ae 0x1fc71685f90be6) (w 0x273c35285fb1176 0x23c43338a070fae 0x25b434286550342 0x10cc64a40d18836))) (q (q (w 0x25d41e580370dba 0x27341ac82bf058a 0x8ac13187ad053a 0x27c24284bf0982) (w 0x281c3ea89c70caa 0xc6c13888d70cce 0x17cc0d088f11212 0x17ec45d807f1c5a)) (q (w 0x202a01bc41b12da 0x10cc62689d713ca 0xf2c1f089750dba 0xde42e9885b1c82) (w 0x7c3d68327146e 0x22ec716803701a2 0x130435285f30bf6 0x27c04a8485097e)))))) (q (q (q (q (w 0x1f544e3807f0caa 0x199c50387d7139e 0x1a1413888d712da 0x23c4484831b0836) (w 0x11ec21340378342 0x9c446b807f1c32 0x1e414e82c481a3 0x27c28180d1001e)) (q (w 0x12141da88551056 0x22ec70c847b0906 0x106c48480370766 0x3e03f827111ae) (w 0x45c068c079037d 0xb061bc8c4c853b 0x1eb41938a3713ca 0x17cc351854f053a))) (q (q (w 0x273c0568655001e 0x23c43338a070fae 0xed442a86850342 0x386423d8483090a) (w 0x242401b83b31176 0x1fc13888d70836 0x144c0968964801f 0xd5c1bc812710b6)) (q (w 0x19343238e210696 0x12fc1cb839f0796 0x1f544e380ad097a 0x6844788667140e) (w 0x235c00783250836 0x37ac150403784e2 0x235c70c8037051a 0xa86007807f04e2)))) (q (q (q (w 0x9c446b8e27001d 0x444150885a884f 0x386401b881d084e 0x1fc415809d012a) (w 0x256007827111ae 0x37bc1cd84291651 0xa644b08ba91caa 0x27c01b89e51c86)) (q (w 0x281c3eb89cf0d46 0x17ec4d883c910aa 0x68447886670caa 0xc944a089750cfe) (w 0x3c056827111ae 0x25445d841b12da 0xde23d8483090a 0x2e6462e8343072d))) (q (q (w 0x25044ba8095006e 0x9c446b800f064a 0x3e03f80ad090a 0x12440588683143d) (w 0x340c35283d507ae 0x33ec35486330846 0x209c25885fb077e 0x1f844de86551262)) (w 0x1f743ca87d7139e 0x6844788667140e 0x3c48f82ff0836 0x3792da))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,2150098839976533167854894152990724),(7,13893115945),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,89070240825456),(18,1333091880732508165),(22,126033652970105136648265733),(27,13891903529),(38,387348603703902224),(48,9740205143287027277828),(50,9664798852),(57,22838394147670992534588661047346903572227323732101),(63,13892739113),(70,14942214005766452543494),(85,1441187619047350281),(86,13892804649),(89,128451320029296518781566984),(104,8117346601489736564869),(121,11363577188362316300313),(123,1053962173800874068),(145,995364242830393397),(148,1582191373794443236556237485244420),(149,11363757329598632009764),(153,10256777031044749778962),(154,959369535638675603),(160,609128766129389224053181669520),(163,819742003801809042),(164,117658147291287),(165,963870386419859607),(166,963870386419851410),(168,89462023455653181838778389),(174,7010587004608913285269),(175,40877939517237045188429389879529644166),(178,435807185773713844138603446325),(189,234973840395912376422046390803157348393671558875545618),(197,120409074008211),(208,13893034025),(226,792376530320781445275872280607),(233,14093884494341919203351),(234,309517654397525855717827125280),(238,15768827489706427505415407523157715917190005353995799535599620),(273,1008911880453062808),(276,9372072020758840697010),(307,1324083581899038754),(308,1324087980348203042),(313,8782575547291691768124030245576745),(320,106179065807071620372715647736749119029252),(334,8117382639083049926789),(345,1153060608600146093),(352,116561186070709),(359,1333126515751460900),(372,860285397108031651),(373,927844339186688157),(377,11806488200064943906857),(388,12886352044),(391,140204578537530),(410,5071211538142450168807693183533236),(413,1387141674136010772),(418,17247936584),(419,1139545959749345458),(427,1396149973036613654),(431,11843332145867347370004),(435,855785096552431766),(439,11806425149670295044137),(459,104466155389082),(462,137453047832754),(495,11437512782895236112425),(501,2555776747748960717202868393869318),(517,9408767324130752200838),(519,1144019871287689398),(520,1825580282690812405835944039596036),(523,3137851),(525,13892550697),(530,3383611),(533,3137913),(536,13909417057457074323518),(546,89070240825411),(551,887298196832829572),(552,109412279795844),(553,950348591616016516),(555,9445872497405522714708),(556,1459212463857246212),(561,116561924366468),(562,12102532329817353256968),(563,1753287),(572,14942340130748496445506),(574,923326993851793540),(579,986377388634980484),(580,1058434982672908420),(582,128657491853447),(589,126941195970631135958433804),(597,51989713908682455394680964),(599,71334482607099957166186636),(602,99516809453715),(605,8377635458736473924675754950803490),(613,959372835650158745),(614,12396644407632368042000),(616,14027423888),(618,14499438098204019703812),(626,981902380739747986),(645,122060220711062),(648,12950091770787864870978),(671,9445881518899032973502),(682,14020088509750462349341),(683,11363716799950899028004),(690,2150173130585465956269840052797468),(708,1135030266232471708),(710,33854018603825024037568558),(713,115457101809206638856880159),(714,12913153249393756520478),(721,1008928926708973726),(722,1144037465621479582),(723,1144036915530088606),(740,222108463161378),(768,277331515939624790701357154348),(781,1067472971340554304),(782,1648386740300103726),(787,139654017663150),(791,13577312605488510410769),(802,130568490055422470280331314),(820,14093884496543493054526),(822,11437373172956055093273),(852,1711436585126035516),(853,828761849185075237),(867,1720444884026638398),(868,139653010940059),(878,1153061708313116862),(879,14794640053176776130566),(889,14020088508100255383581),(890,8052879218775196961843489800355846),(891,8670771450496058425507),(892,14647012050793696116740),(893,14794766178158820032578),(894,14610172612439680614406),(895,3318039),(896,15089733908562725355524),(897,15089787958356128956422),(898,14351918195407746891782),(899,3449141),(900,3481897),(901,7971754532725210308949869229817860),(903,3252489),(904,1582216129874555527191914881269764),(906,3350797),(907,216061149208610),(908,1148548761762881719),(909,224307486416930),(910,12214509622),(911,218260172464162),(912,421969742677092898114105378711087295365124),(913,126035018231867610875183154),(914,1703885825068828578298268649308164),(915,3252501),(916,1744450644276205706123557501714436),(917,3252503),(918,120960977641620),(919,237713202851810119553489494034),(920,94568201232428),(921,1067482317055287474),(922,837770694149808189),(926,3219749),(927,3252517),(929,3252519),(931,3350823),(932,3449129),(933,10957888430329154650148),(934,3547433),(935,7464558159130790783854954009985072),(939,3416365),(940,3481901),(941,3547437),(943,20737589303),(944,100065961246871),(946,121506639339669),(947,4612235504314728464413),(948,292188910407785080480013139988),(949,3137857),(950,9445881507354093740192),(951,3416379),(952,4612235522460898525244),(953,102816686710948),(954,89070240825351),(960,21542912116),(961,3219821),(962,3252549),(963,3252551),(964,3318087),(965,8707732492637753811089),(966,3514697),(967,9408852908468738728096),(969,115457101795695841719967806),(970,3481969),(971,15053020595190753755202),(972,14499618272979467206722),(975,3416405),(976,3449173),(977,11806208975238712369193),(978,131403183644834),(979,89070240825423),(981,3514721),(983,89070240825416),(984,774708206148550700),(985,89070240825384),(986,1144003375592931454),(987,729668911339962396),(990,720660063086346249),(993,3137905),(994,1715933587817988144),(996,963859390498111574),(997,810737003167514676),(998,15034138836),(999,864780198695960640),(1000,819744202422255670),(1001,729666712316706840),(1004,101167217877155),(1005,1004400035360940166),(1009,1134996176338190460),(1010,1008895386771816544),(1012,1126004372998037667),(1013,1139532766214004890),(1017,1396185707433091094),(1018,99517413482644),(1019,1126002723462176941),(1025,954852191243370580),(1029,108312365498509),(1035,837765198806908986),(1040,544758000333823975430472908932),(1047,66498779234051551420006532),(1066,1053962173263609884),(1083,65894279507321682803384404),(1086,1126004372998103194),(1099,14027366544),(1114,11437512784544503603238),(1128,11437512784544503603222),(1141,990909029164671124),(1153,8634089657920746111004),(1164,138003005153428),(1175,1067472972280078499),(1177,8032775075259130370905942308388893),(1178,510089633756239082487679156358),(1182,510089633756252594936701231238),(1184,1148524020402372762),(1186,1148524020402372778),(1188,140200283398314),(1190,1144006124372000887),(1226,11806425149670295044141),(1227,11806425149670093676589),(1228,1753185),(1229,1835222),(1230,9335110950025413558412),(1231,15034138776),(1232,52594619603403980974112900),(1233,117660629770304),(1234,27918327924),(1235,71333670855769177309012108),(1236,3416373),(1237,3088693),(1238,3121529),(1239,25569443956),(1240,4612235522460898656316),(1241,14020088509751603200059),(1242,1387177408666705940),(1243,9445872513899808170197),(1244,2150158270771006118228631549427716),(1245,16980598910),(1246,3547457),(1247,11363716799950899027988),(1248,77077212341178725563400278),(1249,1582191371073917402547305542893572),(1250,3088705),(1251,3383607),(1252,2629943),(1253,1126035161471139987),(1255,3416445),(1256,3121473),(1257,11843372712352948125756),(1258,1715907196317302816),(1259,71335257271255916770336908),(1260,1711436584052023349),(1261,3121461),(1262,1148539965200285846),(1263,8301962680807086891142),(1264,93091568025196665124528169),(1265,14020520860264573075564),(1266,959366238378950813),(1267,124826092412252981700476978),(1268,8301962670360853946502),(1269,114852565098911130903347229),(1270,120960574496915),(1271,1108007568553976006),(1272,3547445),(1273,14647012061241271173124),(1274,101167352160420),(1275,1139548160517644445),(1276,999916227479650423),(1277,9445863492955114414240),(1278,1108003720128938134),(1279,1715907196182986784),(1280,11806208974138462412825),(1281,3383679),(1282,1753240),(1283,25233956982),(1284,25234210844),(1285,137453383598258),(1286,3449209),(1287,1126035161068486803),(1288,129756667609221),(1289,117110337872019),(1290,1139534415213011092),(1291,140204713017537),(1292,1153060609606721693),(1293,1013427028240867476),(1294,69827377856604),(1295,2150158270771006118235229424582662),(1296,1004422574141300882),(1297,25233899605),(1298,1157564200911634496),(1299,837758600931737658),(1301,954858789118541908),(1302,9335115471767519658132),(1303,2629941),(1304,140754468946093),(1305,106115020038291),(1306,101167217713299),(1307,12349513891),(1308,986394433817075869),(1309,1333157308116893737),(1310,7121271975400382447766),(1311,609128765797343324377130909840),(1312,927846538478362758),(1313,7600927858112328761478),(1314,9445881521099196866743),(1315,11363716797201985601556),(1316,1387138925356941332),(1317,986391134744920196),(1318,5172633493307947805233211659141270),(1319,14020088509750529458235),(1320,4353954054690383986720),(1321,1697892797673504800),(1322,1148520721598988442),(1323,1153061709319864540),(1324,4361228154418754740303500282036358),(1325,619032286222306828269533659270),(1326,4482954797575102453441908524089478),(1327,30240126828564),(1328,20737605748),(1329,619032286222284303674125713542),(1330,10201341976),(1331,1135001668459929653),(1332,138552693137461),(1333,8707705472689861066915),(1334,9297843596031196307480),(1335,9076667381809868628118),(1336,9408767325230800699526),(1337,837764093053476917),(1338,7859033637662579933320),(1339,77078097640791172657332374),(1340,9445746397716004733009),(1341,138001259675772),(1342,120960709206164),(1343,1139528917520195732),(1344,1139528917520195737),(1345,56523849801496671216459831),(1346,139654017663153),(1348,9445881521098324631742),(1349,9408767324131020636294),(1351,9298167914030587977789),(1352,9297996750854388424749),(1353,1245281),(1354,15033630816),(1355,64382199778489626327679123),(1356,9224214310602354712733),(1357,1835160),(1358,11437733491712570310678),(1359,1711436584052031539),(1360,636372513937346227216120504460),(1361,725165861937872960),(1362,1720444882952634419),(1363,94905362591999278646181930),(1364,11400659863432441069628),(1365,11400650854583919018044),(1366,14020097521899197530172),(1367,17046896766),(1368,11363716802699946532900),(1369,1387144423317872676),(1370,10469777436),(1371,25233973364),(1372,120960574963917),(1373,10469679132),(1374,10469695516),(1375,14362574876),(1376,1139531116543770772),(1377,959382182505422981),(1378,120960977641668),(1379,11806488200064943972400),(1380,11363937507119301304370),(1381,62266800977622452996800646),(1382,7600927850414807957638),(1383,12215058486),(1384,96718677764131257546350633),(1385,62568811062587278950113426),(1386,869297544567750809),(1387,626468993512364701227351769234),(1388,8191345281055680061597),(1389,11363757328498919055396),(1390,1126006022265561242),(1391,522450545815232548),(1392,57430876315712655801376914),(1393,1396215947962236935),(1394,1715907196317302832),(1395,1008895387174584452),(1396,74356870835014338048475289),(1397,93091568025199963860738089),(1398,963859390900879492),(1399,11363716799401008930857),(1400,119859250946199),(1402,128655344099495),(1403,8707786537483153735837),(1404,117111747092643),(1405,17046683745),(1406,13758660749),(1407,17046683733),(1408,9445872500150610411605),(1409,8117436673482216865932),(1410,7932955736791659724953),(1411,1914121654074941476),(1412,968389381894627481),(1413,11806208975238779346969),(1414,14610298737421724516418),(1415,17047142519),(1416,11806488200064876650521),(1417,99517749108884),(1418,8707786535833684967581),(1419,1004422576154566802),(1421,13909367481572927053865),(1422,959367887847833757),(1423,959367887847833753),(1424,139648178307169),(1425,14462598659850004201478),(1426,1873533183275270176),(1427,309521886338996906152115535920),(1429,129753379152005),(1430,117111143162004),(1431,7859195782094451409044),(1432,14020088509751603241019),(1433,65894058146394448495747219),(1434,7084391994753176395920),(1435,7084369448160220069941),(1436,93091568020693065497026580),(1437,1139527817807241364),(1438,11437512780696078565398),(1439,11363716802699946532884),(1440,9076622340863509913639),(1441,102816485245076),(1442,9371810749850529013813),(1443,114852565098911131708653597),(1444,14020088509750864994333),(1445,995381289220677764),(1446,628947897159989211547749826710),(1447,140204511477938),(1448,8117346601489669456017),(1449,14093884498194169839678),(1450,7010605022307299877017),(1451,7748489600081777517864607317213207),(1452,1108007568553951255),(1453,510089633756279616533794332806),(1454,1835093),(1455,27918254196),(1456,13577312604388260913200),(1457,1135036313747824852),(1458,93091568025197764837482537),(1459,7600927858112060326022),(1460,206716575596597),(1461,696360),(1462,25233883191),(1463,917589),(1464,140203572158634),(1465,9408947486809692250259),(1466,1245269),(1467,34438048597090298631148095135720035440374174826502),(1468,9445881489759692783776),(1469,20771479616322655426023469252228661254),(1470,6383294111765882896529),(1471,14362787959),(1472,995415926924337330),(1473,554626153516774707917492453380),(1474,138003474981012),(1475,117659959255191),(1476,15033630805),(1477,14020592917858611003484),(1478,74356870862036485904154771),(1479,14020097521899197399100),(1480,13904122818233013486354436),(1481,96718677764131256136867865),(1482,837764099160416317),(1483,1053962173263855674),(1485,9445881521099734081726),(1486,1144019321196298385),(1487,12482945082),(1488,1947304454500553425822304321011718),(1489,130856313733286),(1490,1058441031597719692),(1491,12885598272),(1494,122060220809366),(1495,1153061709118423230),(1496,11543420972),(1497,9445872497403777884218),(1498,1139548708125474840),(1499,1058450378587521197),(1500,1058450378587562157),(1501,9408965512754416566462),(1502,1053962173263740972),(1503,10920801280799883427865),(1504,999917328065290393),(1506,995408229403304106),(1507,2251510887994791519974630409420804),(1508,609137229680177306967404101764),(1509,855784546460819582),(1510,855785096552530070),(1511,101167217746067),(1512,9297974263098257735804),(1513,97020576938944209942323241),(1514,1053962173263904832),(1515,1053962173263806516),(1516,1657456062096048176),(1517,14093884482798926413883),(1518,1053962173263822902),(1519,14093884482798926438459),(1520,1139541012483833908),(1521,119688341966159519812812806),(1522,38387674710155991842029588),(1523,633887566915096829551097151622),(1524,9445881521099733713007),(1525,11843332145867213127716),(1526,16980467932),(1527,12886352031),(1528,101167217918125),(1529,140754468700365),(1530,141304291393633),(1531,77682560577619534917451926),(1532,1724914395572043808),(1533,128657491853352),(1534,115457101795695840444555323),(1535,828761848849531013),(1536,14093884494345543311407),(1537,15237560108917600051250),(1538,1720444884832141391),(1539,732949361297151356018886983688),(1540,14093884496544901898271),(1541,141300130111585),(1542,139104999932077),(1543,11806208974139200757801),(1544,11806208974139200626713),(1545,1008905833407053868),(1546,75566940325728392431321220),(1547,139104126631980),(1548,7464758664006353824777866634985488),(1549,202317723459632),(1550,1157564200911765600),(1551,139104127500400),(1552,864790645264547988),(1553,106115154485396),(1554,124828306039557326075617339),(1555,11806488200064876781609),(1556,815240603533221912),(1557,10201243672),(1558,4787228088294237820824163638861981),(1559,11806353092076257058845),(1560,11806353092076257107997),(1561,94905178138070439944429594),(1562,6004202364495146816417744036372516),(1563,77380661420849021597499567),(1564,106115154485412),(1565,118479416146543790589607942),(1566,864785694038827049),(1567,100067638698036),(1568,128657491853424),(1569,1139541012483276844),(1570,815240603533221972),(1571,14227767321),(1572,96718751551107552183230505),(1573,14228324436),(1574,1736856),(1575,1135035763589218428),(1576,9408947469215358951590),(1577,1333156202632519688),(1578,1333091880732483592),(1579,138552693424252),(1580,980472087565787576298069237766),(1581,9445881489759424389280),(1583,1126035161471443122),(1584,77380661420837475383255223),(1585,1736729),(1586,819754649997312054),(1587,114852565098911132782657613),(1588,14020088513050473832525),(1589,11806208974137992618001),(1590,115457101795695841518247991),(1591,115457101809206639326666811),(1592,14227996697),(1593,864790092890742843),(1594,534975058430475924070153993122502391513094),(1595,12961311729172319095035640455412973574),(1596,9076653869361651925155),(1597,101167217672325),(1598,8117346603139205333125),(1599,386269332112014665571836854288),(1600,23576045938032255156076560),(1601,33854018603825024037568561),(1602,116561924366477),(1603,1711436583582261277),(1605,1126035161471164563),(1606,96718234826097956214775833),(1607,1058448727910678691),(1608,55012803243485373355442204),(1609,6678496064539347533868),(1610,101167217672236),(1611,309521886338996890757610446889),(1612,309520072655024979795983597600),(1613,9408947486809692741830),(1614,959369537115160729),(1615,1013427028241064093),(1616,887309743919513732),(1617,1387141124380139545),(1618,9076622342513851834518),(1619,14093884494345342009395),(1620,72241988533959734135586967),(1621,9445881507354026614944),(1622,963870387829194903),(1623,990909030104015001),(1625,1013427026160492697),(1626,4353954051941135171604),(1627,819743653069250706),(1628,11437553318590417379350),(1629,128654404575399),(1630,1126004372997906579),(1631,623997344674162589130818617468),(1632,837768495126552637),(1633,11806353092076257116191),(1634,3568263527607189239452275158109090302256349190),(1635,7859141737248514539654),(1637,76473782453571180180054164),(1638,12483043386),(1639,6863004037673089384506),(1640,1139545961427255474),(1641,12483207226),(1642,11400416626716331769881),(1643,120960574709908),(1644,118211593625623),(1645,1058441031262027910),(1646,89464679944430731848351769),(1647,77380661420849021732085950),(1648,140754468692181),(1649,11843332145867213127700),(1650,13577312605487772540976),(1651,1139531116543885460),(1652,7859258832487355433093),(1653,2576170576490284032236265043787782),(1654,120960709206212),(1655,5152341173534631620999168325509270),(1656,10920711208807604494344),(1657,74356870952116174965637269),(1658,5192806948168473227682587933384838),(1659,104465886896278),(1660,837764649520873530),(1661,11806479192865823391789),(1662,7859141737249118560390),(1663,837760250198573100),(1664,2576145827663652890332513010057222),(1665,14020088509751939129404),(1666,34712057841093647893649775689919039503274707501062),(1667,28135200068020461778936980025138510693258976346116),(1668,8052879221495280078494403244793862),(1669,7708078284834882645356282571563058),(1670,11806353092076122742801),(1671,144295842289536806560234485344763241545734),(1672,65804493416524609682464924346641563708),(1673,1153061709118185647),(1674,14020088509750865256508),(1675,99517815881786),(1676,14020097521899197530204),(1677,116562259910788),(1678,1582191373794258791636246970105860),(1679,118781573940590636859768898),(1680,11806353092076122800153),(1681,14020088509751536091181),(1682,9335106465118356217914),(1683,7600927848764735201414),(1684,93091568025196665124397075),(1685,65969186560206413511421861847378214916),(1687,968391031162069145),(1688,940927521757207821935511511076),(1689,572025879938302012),(1690,1130524467044843668),(1691,819749693805731877),(1692,579421832443704357601647198357),(1693,9224371956933029175443),(1694,777463219196379063835288641562),(1695,140202431144114),(1696,138002401026172),(1697,114852638899398225428971549),(1698,1135012663307706397),(1699,954846687443263509),(1700,8117553783565471350924),(1701,896316943174353028),(1702,123159665344552),(1703,828750302635278469),(1704,6789122479188201308292),(1705,1107986675685154966),(1706,9445881518899301408958),(1707,1144042962843959422),(1708,66498779337635443300679812),(1709,7822284272946888998961),(1710,7896071249241727221809),(1711,1139515171880214682),(1712,114852638899398226502713389),(1713,810742499315785787),(1714,1135006073687089211),(1715,7084252354570109820987),(1716,1107986675685277831),(1717,5903665253400882323589),(1718,9445881518900173562039),(1719,9298023803244316696600),(1720,116561924366485),(1721,9076626847213796245663),(1722,8117409651884117090444),(1723,1130520617008922748),(1724,1153060608667132061),(1725,140754468946155),(1726,9076667381809868628134),(1727,1139507474359156876),(1728,828746454143238276),(1729,8634089657922559262883),(1730,1153060609606901933),(1731,9224430485583491866778),(1732,65803276402610448316467349202323881990),(1733,5152276789468475225108085965226110),(1734,15838847109),(1735,74356059205296692592320662),(1736,119988322805682997972582406),(1737,828761849185149081),(1738,14020088505352818630716),(1739,981889734610739346),(1740,8117436673481881297029),(1741,9224358429639325401245),(1742,986392784549593245),(1743,6899875013320668119180),(1744,99517749026964),(1745,8117553783565672751244),(1746,129205166956698),(1747,959366238379024541),(1749,990909028023566469),(1750,828762399142289462),(1751,869297544165146778),(1752,163424407381511107640194809860),(1753,9335043413074372902966),(1754,139102986657965),(1755,8052879203663402824205443363217414),(1756,29233467234261349864004490691507125559590553624582),(1757,102816686710932),(1758,15385147558008749203476),(1759,1396185707433091110),(1760,66498447125092136012382340),(1761,1711436585864364092),(1762,140754468946125),(1763,959382182505455771),(1764,14094172729670302965847),(1765,9335119974269313196195),(1766,123151745294385),(1767,98960409002033),(1768,1134975280180764713),(1769,562187348275498765794091954187457110925365),(1771,1153060607123480733),(1772,13909353974073183928361),(1773,7646760609487198224382984173559849),(1774,66496713045575865652215872),(1775,8154415749262129758261),(1776,475422778667898028170589372556),(1777,8052879209406021859830114367602694),(1779,9335106465119698444445),(1784,38388006945207401595723824),(1785,742796666966704734627153920041),(1789,1148531708795543607),(1790,7859141737248514580614),(1791,93696104699460626340290579),(1797,114852638899398226167210037),(1798,15975402821127334436900),(1800,114852565098911132782395437),(1802,869295345544437913),(1805,959372835784401053),(1809,1012664271464551554390421651462),(1811,102816485318804),(1815,1153060608667295901),(1817,824258249557745812),(1818,100617461899412),(1819,11363464594522804396052),(1821,824258248618221716),(1822,28253798516),(1823,93547250032759477005723297672965122290760894801846278),(1825,100067236470951),(1826,828761848245624985),(1827,959369537316626589),(1828,17614096554156082120614530692296097798),(1830,100617461932185),(1831,117110270763161),(1832,8117346603139205374085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369363,get4 s2369363 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369363 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25d45cb830f10f9 0x107456383cb079a 0x2b4241848508f6 0x199c50387e1137a) (w 0xbfc20d81a111e2 0x2564b6800f123e 0xe5c1cf86990829 0x21545cb8ad3064a)) (q (w 0x11ec04a83c10752 0x106c241809d090a 0x247c0d0807f015a 0xdc45d809f001e) (w 0x2b1c6fd8974806f 0xdc46b83bb15a2 0x26f4007891f05fe 0x23c43338a070fc2))) (q (q (w 0x3e4b6841b0342 0x365201bc5f90d51 0x8b44e1407f8bf2 0x1a9c29a8d04812b) (w 0x273c1c3841d038a 0x227204ec425137a 0xf0c4df400f801e 0x7f41818422813f)) (q (w 0x6861db8994815b 0x1072138c0f9167d 0xd0e1d282a1879a 0x106e1e983a3083d) (w 0x2152213c6ef1431 0x11ee2c1856d0afe 0x221c2c0856f189d 0x183445f448392fa)))) (q (q (q (w 0x12c660688bc890b 0x18f431a8beb0845 0x12fe60b898e897b 0x130627c803f1941) (w 0x3bc1dc8ce31919 0x9f2281c63d0c6a 0x144e31e86350e96 0x164601d8afd08c5)) (q (w 0x144a34fc4df15b1 0x1c3612383ab05f2 0x10d621a842f06d5 0xcf23a5c26d0ded) (w 0x151432947559552 0x13dc01f84f88a8b 0x11ec148886a8f23 0x2d144c947ad8b06))) (q (q (w 0x221c1dd8872903b 0x117427f48279a8a 0xf14458482b8232 0x371a42dca671252) (w 0xf40e0489d89b2 0x22ee03e82bd178a 0xb1a364c6c90a19 0x15040c948d78c1e)) (q (w 0x264a478c1b70382 0x2d3a484c8c7078a 0x23ea48fc6990662 0x32845074931966e) (w 0x28600780a09273 0x296a4a8c00f1485 0x3c5314961801e 0x25a600789de92cb))))) (q (q (q (q (w 0x2d324b6c00f13d1 0x3c51f4971801e 0x26560078a7092eb 0x102a4e1c00f1515) (w 0x3c520440b801e 0x277e0078b66939b 0x6a4f4c00f16b5 0x3c49a401b801e)) (q (w 0x24f6007893c926b 0x2b32507c00f1791 0x3c5994a19801e 0x6600780189453) (w 0x2f9a008c00f0021 0x3c6164a3f801e 0x290e0078aca9483 0x33ba52dc00f1a4d))) (q (q (w 0x3c67a4a63801e 0x29660078a5894e3 0xcd20a0c00f0281 0x3c69c4335801e) (w 0xbae00782ea950f 0x24ba545c00f1b05 0x3c6e5492f801e 0x57e007815e951b)) (q (w 0x2d1a007c00f1bcd 0x8f2554c63b0c6a 0xccc3f145ef8bde 0x2b3619987e49597) (w 0x1eda569c4ef0ba5 0x273c6854af388c2 0x18ec31e89a91633 0x2cce2a784fe9653)))) (q (q (q (w 0x28c259bc57f17a9 0x2d164be88bd0d1a 0x21fa5a6c57101ed 0xd9a5adc9790afa) (w 0x143a5b3c05100a6 0x2aba5ccc05100aa 0x2a6a5d4c14f0cc6 0xe8c4484bab829e)) (q (w 0x2f1611f85d29787 0x29ec5e4c32b0ca5 0xeec1d189311226 0x118408c84fc97cf) (w 0x21e4196832f0f5e 0x6c3d74beb91da 0x2f2634c8bc8982f 0x47a5b8c29116e1))) (q (q (w 0x15d435b4c2d81a6 0x30344564c5d8d1a 0x31763718c5c9913 0x6a53bc32b14ed) (w 0x11443298d3f0d2a 0x33b43c88beb08b6 0x142428188790aee 0x13644ee81430cc2)) (q (w 0x25544ac88ed0b36 0x19945d58ba912a6 0x246c29685250cce 0x14b444c45038a5a) (w 0x20aa281c50317d7 0x2b242e9482b8b02 0x32c630f8a449593 0x15fc52bc60b14ad)))))) (q (q (q (q (q (w 0x338e29389589993 0x123400c801b089d 0x97a677c46108b6 0x6c3f2425f8022) (w 0x33b267ac0190022 0x15d426c86530982 0xf0c51888c68983 0xbe44c84d279376)) (q (w 0x28c446382470a26 0x22244ae805f1a4e 0x26ec260897f1602 0x2c3c4c389930dd2) (w 0x199433186611086 0x349e2be86b69603 0x4400c801b0f91 0xfe43028d551a5b))) (q (q (w 0x25dc5bf8cc9136e 0x34e637386650cc2 0x317454483f911e5 0x34e637386671a72) (w 0x34e447d8c611309 0x318637386670cca 0x313c677857309ed 0x1a3434a869712fa)) (q (w 0x295a630cc610c9a 0x187c6964a578af2 0x2dfc1fc8a451aaa 0x34e637386650cc2) (w 0x34fc2a680e10319 0x187c5ee856909be 0x1b5c1fc83fd07e6 0x295c69c859b1512)))) (q (q (q (w 0x1b9c33386611a4e 0x5142eb83709a4f 0x31826c1c4cf0142 0x2eac2818b010a4a) (w 0x3186292897e9603 0x133c3288bcb0141 0x36a62b985c709ee 0xff40a380dd0ca5)) (q (w 0x27743738a8907f2 0x2f2c4b44dc78b36 0x116c27b8da90ca2 0x34e44bb859f0c4a) (w 0x2a2436d86d916fe 0x199437386630cc2 0x23cc26c8dc69b53 0x36a41fc8b7f1b8f))) (q (q (w 0x1494333814f0cc2 0x36a62818bab1752 0x34e46e5c57312ed 0xfe46e34d398cca) (w 0x36a40918d391512 0x2c0420c814f0cc2 0x140c5d58ba90dce 0x33bc27b4d398cce)) (q (w 0x371e29289769b53 0x1a5c34a864d1b52 0x37563328ba91a72 0x34b46ea81231b95) (w 0x2c045d585030832 0x34e434b86950cca 0x33bc6764dcb9752 0x379600c801c9bab))))) (q (q (q (q (w 0x1a540a78dd51899 0x2ea46e58d390d2e 0x33bc54384fa9bab 0x1712543c5730aee) (w 0x1b7431289691b06 0x23cc5e586e70b36 0x37540918a8701ee 0x53c19b86611b96)) (q (w 0x2eac28184190cc6 0x193432786671602 0x2ea469c86970d2a 0x23cc09185c2950f) (w 0x2844b489fb099e 0xff41fd881317ba 0x1a5c54386d307f2 0x1b9c3338d390d2a))) (q (q (w 0x2eac28184191752 0x1a5465845039602 0x6422889ee950f 0x2c062b98a8b0022) (w 0x1a545d4c61f0dad 0x140c5f54bab9602 0x2fae1978d4a8a07 0x355a658c4e10ca5)) (q (w 0x89a69cc57f0ada 0x6ec0df81d7016e 0x139c23d8482844f 0x100c19583709a97) (w 0x372e2bf8cf49b07 0x174a6eac6950ca5 0xeb44394de78c0a 0x16145ee4de991fe)))) (q (q (q (w 0xe8c4854deb8ae2 0xe8c5134ded9242 0x24841dd897c9bdf 0x37de1d189129beb) (w 0x2f9c4948c7311fd 0xcdc326868d0d32 0x25f41d7890a9bf3 0x26141d7890c9bf7)) (q (w 0xee41d188709c03 0x37dc4944de99bd2 0x31cc1dd88fe9bef 0x17726fbc3371bee) (w 0x2d444b04e038c3e 0x29b653688509c0b 0x33ba703c0ff0f9d 0x1304676868f0d22))) (q (q (w 0x12742e94e098aea 0x2f459384d10be6 0x383e31d86350986 0x9d2641c5e11905) (w 0x339213ac41d1682 0x1f143524b4185fe 0x33962d186e08f8b 0x2820eec1f103b9)) (q (w 0xda41b5826f0276 0x5c2709cd690816 0x38660858e1780c6 0x381270ec10b1829) (w 0x15540ff4e058d32 0x17e436f8a1f0e76 0x1a9468182d50392 0x1dec3f6827715a2))))))) (q (q (q (q (q (q (w 0x1d8c383805d0e12 0x18d419e8513097a 0xbfc281863b0c7a 0x16a437845138776) (w 0x297652e8ad88dbf 0x27fe0fb89ff1551 0x2824e9c54f13a5 0xbd420e4aa9841e)) (q (w 0x643e94e1f87aa 0x38962f0861c9c43 0x38a634b85a10dad 0x282715c13f14dd) (w 0x59a716c21b0412 0x40c2284e3181ce 0x118412d85d29c73 0x392e34c8cbc9c83))) (q (q (w 0x1b82729c46109f5 0x13ea72ac6970b42 0x18942ee4e5799de 0x396e2ec8b089cb3) (w 0x33ba5cdc6951735 0x397627d84f90a7e 0x382472fcaff12fd 0x39863318afa9c13)) (q (w 0x3822731c52312fd 0x261c4218b0f0cc2 0x3826331898d0cca 0x2fac561c4611585) (w 0x34bc2ec83711ccb 0x2574731813f09b2 0x219c33289870cc2 0x399e58786630a06)))) (q (q (q (w 0x39863318e611319 0x13ac4bf84d91651 0x26a44e7833f0d4e 0x20744c9836f0ef2) (w 0x18ec31e86351c12 0x198c4958665130e 0x198c73085a91152 0x198c4c88e670796)) (q (w 0x399e57d898c9c13 0x40c5f5894d06d9 0x2c3c09f86611a5e 0x25363318665130e) (w 0x264a734c6e9147d 0x1c344638e6902ca 0x29bc48a84191086 0x25fc0b780570cc2))) (q (q (w 0x4fc6a7816b129a 0x2c3c1bb8665130e 0x2644331850310ce 0x39840b780650176) (w 0x382409f83771a9e 0x140c4338665130e 0x198c4548b0f0cc6 0x1e440b1894c8e1b)) (q (w 0x136428685b709f2 0x261c587813f0cc2 0x257473186630cca 0x140c433870d1cc2) (w 0x9bc51e470d8cc6 0x21724a6c3771c5a 0x2fac63c4a3d9712 0x181c2e94a6f8fa6))))) (q (q (q (q (w 0x1e4423085671602 0x91c1e5884914de 0x2164289836f047e 0x27bc2d487fd10a6) (w 0x19842cd850d0286 0x2ca43bc8667109a 0x1c3454d8c5d10ca 0x140c332885f09b2)) (q (w 0x136442b8be710c6 0x198c330885d18ba 0xcdc1c08a9b0cce 0x199442f870d10a2) (w 0x140c6154a6f8a06 0x33dc71c4a6f94de 0x1a5436686d31cba 0x34bc2868beb0ca6))) (q (q (w 0x1b3626c8ac3027e 0x199c369c52711d9 0x1c343668b0191ee 0x2f9e53786670cc2) (w 0x25e462ec52712a5 0x2f9e4cd8be718f3 0x18c704c20f02d1 0x32fc4b08e398216)) (q (w 0x209c42d883f0806 0x2d745f34e5d9bee 0x3986293891a97cf 0x3972704c10b1c11) (w 0x34b26fccdf90776 0x100c7178d550c22 0x22fc486857d0566 0x19943308b7f1102)))) (q (q (q (w 0x240c5d942b38dc6 0xe8c1dc840314e6 0x240e34686e31512 0x21bc6f5896d0b81) (w 0x187c31289031026 0xe8c159859b0dae 0x199c33083b9076e 0xace38686e30d1a)) (q (w 0x91c65581eb0979 0x121469689831aba 0x199452b860d0c0a 0x1b8c4db8a6f0566) (w 0xace5f3870d0d1a 0x25dc332852312a9 0xace33282b3090b 0x1db42bc8011141d))) (q (q (w 0x142c26f805512da 0x12f62cd86e313ba 0x1db42b4857917b9 0x12f4028813f12da) (w 0x166c36b861f0c4a 0x198434686e30566 0x2f9c537870d0cce 0x118449c87c88567)) (q (w 0x181c029826d0ba6 0x183c2e944bd9c06 0x27023b6ccef1a5a 0x2b0c329832d065e) (w 0x12f43b6859909b6 0x1a5434b876c897b 0x8fc12388bf097a 0x119c4aa89830a26)))))) (q (q (q (q (q (w 0x2dfc2d4870d0cc2 0x199449d89631062 0x19944c28665090a 0x24c409f8df8890b) (w 0x254c289897a897b 0x25f44af8937105a 0xbfc61a836e8edb 0x1c243bd852312b2)) (q (w 0xcf43b687630e0e 0x1db631e86610c6a 0x17cc0858d1b0ba5 0x130c7078b2702d2) (w 0x18ec31a82130b7e 0x17cc59581249207 0x130c7078b2702d2 0x240c31d86350b7e))) (q (q (w 0x189420486e0824b 0x2b444e981248813 0x18d44be897b05fe 0x256a092c3370c76) (w 0xcfc27585230d4e 0x18d43bc89a9139e 0x2dba31ac63b0c7a 0xf2c092863506de)) (q (w 0x8fc204896d149a 0x194432680550eda 0x4fc36689dd0a16 0x12145b9859b0b52) (w 0x23e2092c6610e1a 0x20442d488ed0a26 0x102633388ef11d2 0x63400d8a8b0a99)))) (q (q (q (w 0x194c3708cb30c3e 0x1a5c00d450b923e 0xf2c1b745138d2a 0x2be4289850b11f2) (w 0x2ca409e87d10ef2 0x166c26c89f91586 0x34dc330870d16e6 0x23ca204c6670812)) (q (w 0x23ec47684090a46 0x2f9c24284bd024a 0x199c3868a6f0566 0x2482092c6610cc6) (w 0x102648d82b38a46 0x166c09f89dd09b2 0x2f9c092892311ce 0x1c34333866514de))) (q (q (w 0x4400d8e20824b 0x37ac1e1886e890b 0x1ad435b8605115a 0x353c5f544bd9462) (w 0x31e2285c13f1a5e 0x363c4a6850b16ba 0xddc5b3899b027e 0x494386866107f2)) (q (w 0x142e3338b011536 0x142c386868d1a4d 0x27ec6264635824a 0x193c3128bcb12d2) (w 0x12142cd8a890dba 0x1b9c54383f910be 0xddc10f843c8c7b 0x1b9c3308d550c7a))))) (q (q (q (q (w 0x140c33186650a16 0x18f6092870d07f2 0x48c4798cab1755 0x23ec2cd821f0f1e) (w 0x140c3308b7f109a 0x142c37384190cce 0x18f431a81250e1a 0x77606581dc824b)) (q (w 0x142e0928503108d 0x18d609286651141 0x19843668521113d 0x49445181250e1a) (w 0x1142285c50b0c6a 0x18d609f8d2f19d2 0x494333850b111d 0x18f629388988a17))) (q (q (w 0x227a366c18101c9 0x277444c84d90a46 0x211c450813f0b36 0x49438686650a06) (w 0x199c092888f0a16 0x42408e8c14824b 0x142e08d8a7e8a07 0x13840a186c901c9)) (q (w 0x1bbc51846c9865e 0x1db600781ba8e1b 0x19dc13783ff06e1 0x1e3c54c80a08f1f) (w 0x2ac45178c269207 0x4dc54b491f848e 0x42c40149398656 0x42c3f1496981fe)))) (q (q (q (w 0x334400849b781fe 0x16140c084e5182a 0x1a4c5a881b70ae2 0x270603a820f05d6) (w 0x25844e080ff1c39 0x1a4c195867705d6 0x274e34986b49383 0x23824fccbc31119)) (q (w 0x1ad24fdccc11bee 0x29363028a0f8dde 0x295e2c2807b0381 0x22aa537cdef0f95) (w 0x29fe53988cb074a 0x2a2644683bb114d 0x299c47083bf1155 0x2a2e33b8d5294cf))) (q (q (w 0x77254bc10f12d1 0x2cfc1c3841d0496 0x1a2c1e9841b1562 0x24dc416890b062a) (w 0x1e44014b0192be 0x1f246e483709653 0x1440058053107e 0x113c22e80109657)) (q (w 0x193434d869d09fa 0xbac5a88b2b12c2 0x24e608789390656 0x244a580cb01113d) (w 0x2d4a595c98517be 0x2dce1e9841b0b5a 0x21c25d5c6ef0d6d 0xcf25d9c88117be)))))))) (q (q (q (q (q (q (q (w 0x378c4f04bc39b6e 0x258c45f86fd048e 0xf746614be79276 0x109e3498426986b) (w 0x1bf263ccd911785 0x2f8a655c1ed03ea 0x3243924cb385fa 0x33a608587ca9983)) (q (w 0x305268dc25d0fc5 0x38d4693c1010222 0xdd41918d690d26 0x355632a8b8e9aa7) (w 0x108a6aec52110fd 0xf045a34d6985ee 0x7d43814b478cfe 0x348c6b4879703da))) (q (q (w 0x363e32a83c10aaa 0x36de1db82f70839 0x372647881df036d 0x21aa6f1c5710375) (w 0x37a44654deb8772 0x7dc618841f1bdf 0x1a4c526800e9bf3 0x2fb403b801a949b)) (q (w 0x194c26f8a4d0382 0x19e41ff80a10d26 0x1de3498a99002a 0x4c0c08b7d0141) (w 0x236c6db88be949b 0x37ce1db8df29c1f 0x2e841e980af0839 0xe8c20d8c0f038a)))) (q (q (q (w 0x2e8270ec68b062a 0xf7413e8e218152 0x36dc1238d6905e6 0x6da717c3b705ee) (w 0x343c6b44e5d8406 0xbf45d04d0f9a46 0x17c2731c41d083e 0x1f6445f4e698522)) (q (w 0x39ae44087c9077a 0x10ae504842b1765 0x2ece7268e4f10fd 0x1f922d6c5ad083d) (w 0x2aa2736c25d04aa 0x114c4104aa98406 0x106c0ee841c9043 0x1f8421289bd070e))) (q (q (w 0xc541e9868b0faa 0x23820eec0270746 0x1f92737c6550cb2 0x35a2738c10b01fe) (w 0x35044b24e73876e 0x19445f58b089ceb 0x1b142d7841e9613 0x1f543f08a03137a)) (q (w 0x2fae17e86fc8b5f 0x39cc13a81eb0f79 0x21fa13ac2f7048e 0x7dc44347bd88f6) (w 0x1f545018b53083e 0x31e273bc7e1137a 0x36e45f1824b1a56 0x350c4b78947107a))))) (q (q (q (q (w 0x7dc20f842305fa 0x24e649c88be9a57 0x2c026dcc3bd1ad1 0x26f43ea84251bda) (w 0x2eaa580c7e113e2 0x39e62c18bab970a 0x5b40b580b912e9 0x1f2205cc679027e)) (q (w 0x25d64b082eb00c6 0x37ba73dc3b71c6d 0x32cc2114def874e 0x32ce1798cab083e) (w 0x31e663c83191a51 0x2ee2659c3b91966 0x33d40318e0906c2 0x29342b885850fca))) (q (q (w 0x1fdc54c820f16a2 0xcac41b869312c2 0xe440af82c286c3 0x1f40df81c1072a) (w 0x191c34d869d19ea 0x17cc2a78b5112c2 0x20dc1dd8e0b171e 0x18c3f2415f8656)) (q (w 0xe461078a4d02e2 0x18c228807719ed 0x154050820f02d2 0x4fc36489710f1e) (w 0xcac3498a990cf2 0x240c4ba8e0880ef 0x25c6195800d0016 0x4c526820f1205)))) (q (q (q (w 0xcac54c89710f92 0x2702481c7f705d6 0x240e349890300a2 0xf741ed81fd17cd) (w 0x22fc70783b71ce6 0x27c44de89771206 0x1f8403b84271062 0x5fc72e44278cb2)) (q (w 0x1e471c80a11207 0x20fc4bac7e312e3 0x1e3c53383bb05d6 0x26f413a49c18656) (w 0xbac4ba42758e9a 0xcac3c7883f118a 0x1e410181c092eb 0xbac5a888031456))) (q (q (w 0x2e3c2a78a7d117a 0x270413a89750a42 0x19e409f86c90f1e 0x1f5c4e787e10656) (w 0x343c49c49758cb2 0xbcc2a78551092e 0xeec7058b8f186a 0x14844c2867712ee)) (q (w 0x25d44b188311276 0x1f844de87d51406 0x109c32c87d7139e 0x1f2c0058970884f) (w 0xcac3c78a6705d6 0x24e62a78a7c8f1f 0x1e3c2908b8f11b2 0x1b2403b8e6f11c2)))))) (q (q (q (q (q (w 0x109c46d8677027e 0x9d2213c7d7139e 0x1a4c3864275876e 0x21fc49c8b8e8d93) (w 0x1b242908827110e 0x196409f827510d6 0x109c43688810cee 0x1f5c4e787e10656)) (q (w 0x196433d42758a32 0x19ea364c275084f 0x1b2446d80771cde 0x1de28c82751412) (w 0x257c41689371965 0xd1a13ac9f1137a 0x1b2633b832b09b2 0x258c418893b1965))) (q (q (w 0x196429082750d92 0x234a13ac9f1137a 0x1f8413a86c98a4e 0x26f41dc8d2a8e1b) (w 0x1f5c4e787e113e2 0x1e3c5a388e08f1f 0x1e3e3eb89cf1cde 0x1c3249cc6591965)) (q (w 0x1b22386c78f0a32 0x1dc3868971884e 0x1c3668788bc80ef 0x1de1958e3300ed) (w 0x25d646c86591601 0x2ac24e0c0770a42 0x19640eecb3f03ba 0x21c443a880110f6)))) (q (q (q (w 0x2c063f089f110da 0x7724e0ca811381 0x2414411894f125a 0x39bc3f089f10a4e) (w 0x232c63788e0968f 0x1364286858f168e 0x4fc4e0852112ea 0x1f5450180770cf2)) (q (w 0x232c5ef88da9383 0x2f9e28c890c968f 0x31be4e08e790f99 0x2cac5c78b7317cd) (w 0x2d1c32c8c6f13f6 0x280c03b8b011382 0x273c3f089bd0faa 0x31e437e49c18fae))) (q (q (w 0x241c40a89011196 0xbcc1e982fd19a6 0x37bc6fc8423186a 0x1dc4e0819503ee) (w 0x38d43f089f1137a 0x2552595c9711383 0x30c43bb8a0317be 0x2ecc33d8cd307a6)) (q (w 0xdd405c85270a42 0x1dc4e08b2b0646 0x1f844f881dc80ef 0x1de03b863c83bb) (w 0x30c24e0c5191141 0x148462e476b8ed6 0x195c32c88d89657 0x2ece3f0867a96e7))))) (q (q (q (q (w 0x37e25efc3cb02b9 0x2f9e3f08b01137a 0x1a2c4658637067d 0x280c4d486c5154a) (w 0x37bc6fc87770ef2 0xd1c5ef8be71412 0x2c24228850d0b1e 0x44c08189fd09b2)) (q (w 0x19e409f8b2b021e 0x1f345efc07701ce 0x146413a88809863 0x146446d4275821e) (w 0x1f84618827518df 0x9d64b88bdf00ee 0x240408789390855 0x2cfc3e68907102a))) (q (q (w 0x26f44f88b470cb2 0x39c3ea87e11406 0x25c613a8bdf00ee 0x10ac5a383d30ed5) (w 0x19ec087865919a6 0x2f7c13a89710f9a 0x1544386427580ee 0xbac1798c35092e)) (q (w 0x25a46fa8aad171e 0x20b449b895f12fa 0x1f844de8e6f0a42 0x2362215c7d7139e) (w 0x3574215870d8a42 0x16b473b442b8f1e 0xeec5c7815d0796 0x40c443886d0f6e)))) (q (q (q (w 0x273c215810f0226 0x1f843eb878f137a 0x39bc33d832b1cde 0x2c0408789748857) (w 0x10ac33d878f0a42 0x9d603b82751cde 0x4fc5318a8b08a1 0x4543e6842b8cee)) (q (w 0x9d41ba81010222 0x13644e0427580ee 0xcb45f28891068e 0x40c43487b303ee) (w 0x148444f810f0226 0x196433b807701ce 0x2c922d6c275111a 0xcb40ae8dbd0796))) (q (q (w 0x21a43d981f70ab6 0x227c08781130206 0x16b44538a890a42 0x9d403b80e7111a) (w 0x4542158d4c82bb 0x5741ba81010222 0xcea03bc07704ea 0xedc1238db7145e)) (q (w 0x26f44f88cb282bb 0x10ae2a484e484eb 0x39e2272c5211241 0x1dc73045ad821e) (w 0x404088845080ef 0x4fc05c8a631516 0x1dae1ba83230cee 0x23023c7c56d166d))))))) (q (q (q (q (q (q (w 0x259c71749699c5e 0x25c649288a3106a 0x258473883610721 0x25c446087f705d6) (w 0x243c19586931532 0x1d3449c88831c3a 0x1f8421289bd13e2 0x24fc4b3814f0faa)) (q (w 0x24944518837106a 0x237432c867b11ba 0x16b4441436180ee 0x1f844de89f11272) (w 0x228c41a893f12ce 0x57c4b44391924a 0x220c70e810f121e 0x27c43a689cf1272))) (q (q (w 0x1f843eb8425137a 0x24fc4b3814f0faa 0x19ec32c88a3106a 0xd844c58b5d12f2) (w 0x1dc49288dd0cb2 0x2c7c3b587cc80ef 0x1de03b832306ea 0x2e3a0afc74904f9)) (q (w 0x43c59d43618fe2 0x5b6027816c8ed7 0x31da4b4c1370f69 0x39ec4634971981e) (w 0x25d659f891505d6 0x298e18b83190e49 0x2c8a03bc0771ccd 0x13843664a999a3e)))) (q (q (q (w 0x2c0632b88f28d9b 0x2c961ec83d311c9 0x60465e864d01c9 0x1ae42568080966f) (w 0x18344e940818382 0x2d1e19283469677 0x2e825efc5cd0d69 0x6146f14c318162)) (q (w 0x31de17b8cfa986b 0x1b32659c1d90829 0x2f4c6db4cd38666 0x4e43664bd3876e) (w 0x343e4de87a28d9b 0x381a366c3330d99 0x3fc3d94d1f8216 0xeec1394d298216))) (q (q (w 0xc9c12e87e49a57 0x357667784fc9a9b 0x1eda6f1c64d0d22 0xd5a6fcc1110fb2) (w 0x2e3a703c0490096 0x7c471149d593aa 0x383e07c89be9c13 0x196c4eac3c113a9)) (q (w 0xbdc1de841c9c47 0x1a4c693834c9c67 0x18245074d27864a 0x15b46e54a0f8d1e) (w 0x1b3607f86cc9b97 0x34272ec10d1c4d 0xeec1b040d18216 0x95c1a843619a56))))) (q (q (q (q (w 0x1f8c63b87b09ce3 0x389c1a8825504ba 0x1b3608686cd064a 0xc443288b5906b5) (w 0x343e68787e096b3 0x107a5acc64b16b1 0x9445354e7786be 0x40408887b294d7)) (q (w 0xc943068b1314d6 0x39f6653835894d7 0x1e412d899d0021 0x1a4c60685710b0a) (w 0x6046c380189cff 0x15c400c4e818666 0x32cc0db81bb00fa 0x32f41cf82910512))) (q (q (w 0x1a4c07f83330302 0x33061318cc09967 0x2d4a6c9c3251b25 0x3a0e1ec8d2b0ff6) (w 0x1eda4e5c3331395 0x4445ff4e8584a2 0x3a1e0ef818e97ff 0x194c1cc839f09be)) (q (w 0xc94693834b046e 0x33ac3614e898d26 0x5c6934ceb9a02 0x9d45d94d279d12) (w 0x23bc43786591d13 0x274a745c81111d2 0x28243068be70dde 0x36025f3c3d910d6)))) (q (q (q (w 0x32e419f812701ce 0x1ddc3bc89c71352 0x2f9c0fb83b9083e 0xf6419b837b17a6) (w 0x1dc5408e8b0626 0x3a2e59584d91586 0x3a2a66cccd90d89 0x256a745c63d0cb2)) (q (w 0x153c1b08e8d8a4e 0x28221b0c3d909f2 0xd8408788271bb6 0xcdc7374ddb87b2) (w 0x35140738e769d1f 0xf646ed836103ee 0xd8626c86d31d1e 0x16be33f83d90b5d))) (q (q (w 0x2cac74583610c79 0x146447a436180ee 0xcdc2d68be691eb 0x23d418983d917a6) (w 0x9cc5d945ad80ee 0x23d41ec85ad0772 0xd84595865900ee 0x2e3a139c3611382)) (q (w 0x3a0c69587f10b56 0x26122d5c3d90776 0x1b4c2d585ad8a32 0xd8413989c11d1e) (w 0x24c20a427380ee 0x16ae193848886c3 0x19d45cc86530652 0x13ec2b68cef0d1e)))))) (q (q (q (q (q (w 0x149c469811509f2 0x2cac13984d91586 0x23141d488ae97cf 0x31dc61389129bb7) (w 0x2c4c25a85aa9cef 0x10722d5cddb04b2 0x39dc2d58b8f1ba2 0x273c33a8b990d9a)) (q (w 0xf643f087d7137a 0x153c5618cef0cf6 0x136427c856f09f6 0x389c43545ab822a) (w 0x16bc1d483bf10e2 0x4542d588871412 0x156c4ea45ab8d92 0x16ac74685af83ee))) (q (q (w 0x3a322d5c6d307b2 0x9cc03b85ab0caa 0x9ce31e8be71656 0x26622d5c519117d) (w 0xf0420f427384e6 0xcc41a346cd83ee 0x2f9e1ec8dd293ab 0xe7a6e8cbed1779)) (q (w 0x21526e9c3991d0e 0x1eb414886b90c22 0x194426d84dd1ba6 0x19fc60147ad8d26) (w 0xa440084e77928e 0x137422983991056 0xbac328864d09b6 0x9ce1398e609057)))) (q (q (q (w 0x3a1e3f68a0d140d 0x271c5018b5711a1 0x1d5632e875496af 0x9cc5aecb5d12f1) (w 0x3a461db89e09d17 0x23dc1c8865916d9 0xe46745827300ee 0x1dec56882f30b19)) (q (w 0x2c342b28c790e0e 0x1b0c2f084970a62 0x1fc43fd8e0b171e 0x19741dd8e831a56) (w 0x259c1c8898b0cfe 0x23dc1ec8835127e 0x9cc49288a300ee 0x243a1c8ce8b09ce))) (q (q (w 0x38cc61388831bae 0x1bbc33d87e1137a 0x1dc47b83d9124a 0x9cc4928e8b1146) (w 0x260426c8bac8b1b 0x1b142c781270a02 0x1ddc4e38a0306b6 0x18e473c88831c66)) (q (w 0x23dc1ec858d0c6e 0x237408a88a300ee 0x9cc4928e8b0722 0x2eac5078dca8b1b) (w 0x237408a858d1182 0x163674582730722 0x243c0558c531939 0x18641e083a91742))))) (q (q (q (q (w 0x1b0c56384210396 0x280c4de874d16a6 0xbfc50387d50fc2 0xf6441a8967029e) (w 0x2ae45189890cfe 0x262a377c5fb1311 0xe4446e858d0156 0x9cc47b89251d16)) (q (w 0x12dc363407780ee 0x77c20a40ab8972 0x77e3f4839f05d2 0x339a139cdbb0e69) (w 0x28d43f242e989b6 0x1636290897e8723 0x27c42118c7917d5 0xb2c04a47fb937a))) (q (q (w 0x107420f88b5015e 0x40408887b4812b 0x283e03b8e668597 0x1ed45d5c11118f5) (w 0x32404a4beb946e 0x357204ac02711a2 0x314e326869d0d36 0xcf251ec52b1479)) (q (w 0x3a043e94ce793e6 0x303473f85850ae2 0x1ae26aec69305d6 0x399e2c28e0b8c22) (w 0xafa6d1c5711b45 0x180273cc6090522 0x1a4c35b4601848e 0x16142b88bd49d07)))) (q (q (q (w 0x3a4e30586b89d17 0x1c4234fc5710d3d 0x45c00e47118042 0x9741a84e95820a) (w 0x3a4e2c28e929d2f 0x3a661758c291625 0x30a274dc67706e1 0x50c2864c2985d6)) (q (w 0x30a44244e9d89c2 0x21141df873504e6 0x1dcc39a42738782 0x10645078b888e6b) (w 0x138c7404e9f8d7a 0x35d4072807d0c9a 0x3692072c181044e 0x9443d941ab8356))) (q (q (w 0x2212113c88b04ae 0x154c35344e38bf6 0x95412e801c9b4b 0x196c1e089ea9d43) (w 0x3a8e1df8d6093d7 0x89a674c0ff19d1 0x1fc44f54227946a 0x1d8a752c67f04ea)) (q (w 0xf2c19d8369160e 0x2c1e17b815d048e 0xbcc20f81cb1cc5 0x3a9e0e380949cc7) (w 0x21bc25a8c911685 0x3a0434d80189923 0x3aa62b5857b1d03 0x1d44b2869d1d01))))))))) (q (q (q (q (q (q (q (q (w 0x3aa46ba81bb00fa 0x1f0c60d4eab8302 0x4c75547c3980a 0x3a545a18257003a) (w 0x3aae01589f29d2b 0x366e6a08d9b189d 0x1f2a756c69d1979 0x7040dd80790302)) (q (w 0xac5c84eaf85d6 0x107419d84ed05ea 0x7b43bc89f10f42 0xc643f887ed03ea) (w 0x388c6de8643062e 0x3e42b0876713d6 0xae1dd867f0cb6 0x18640e583031741))) (q (q (w 0x1b0c5a9841d083e 0x1f9c3f88a03137a 0x8cc13347a18cfe 0x1e400e4233870a) (w 0x99e0dd81c10302 0x1f9e19282eb1d29 0x3162603cc55180d 0x72c5d04c5983de)) (q (w 0x35d403e8e809c47 0xd243e88ea91aeb 0x22b41758c9104ae 0x95c5a14e9590de) (w 0x6ec10b89649d53 0xd2434e81850ad6 0xc941758c911d2a 0x34ac3224c919026)))) (q (q (q (w 0x18c06246458626 0x18242b488549d2b 0x3ace2b484849d63 0x3ad62bc86110d75) (w 0x3ade347869110a9 0x3adc35b8eb10d69 0x305a758cb951d6a 0x2ef260bc0190022)) (q (w 0x181c5eb4eb58c16 0x3a144354eb78c1e 0x393451a834b0222 0xf041df82731c6a) (w 0x19e457442738646 0x3a1671e87f895d3 0x21244278e991089 0x9ce191827306ea))) (q (q (w 0x2fc274cc57b17ad 0x239443783251922 0x230c3f389109923 0x29e23f3c3bf0752) (w 0x29e650e86330a9e 0x93a710c0471c41 0x1d0439e8799000a 0x9ec13e8c5504d2)) (q (w 0x2e3c68185531c42 0x3a8c4f582ff0846 0xf6433f8c690cb6 0x22b2002c3dd07b6) (w 0x3aba39ec2731922 0xcac6748d9d1d32 0x23241758bb90426 0x212c46588ab10da))))) (q (q (q (q (w 0xf4c1ec80050e7a 0x19fc4f585a90796 0x2aea002c65b1d46 0xc945cf473d821a) (w 0x1cd41bf873d06a2 0x9ce1d4841904e6 0x15ec5eb869b1cd1 0xbac6748eaf0ad6)) (q (w 0x212c46588ab10da 0x9f42f9823f04e6 0x7ac6048e2114f2 0x185430c858f0752) (w 0x1b0c362841d0842 0x1e544f58ea3000a 0x280c4de874d139e 0x1f843eb87dd0f86))) (q (q (w 0x16a417f8a070faa 0x1af420c86ed1d3e 0x14945b5867f0cb6 0x4fc28b8982800b) (w 0xc941ba867706d6 0xf4c1ec891111f2 0x196c4d742738796 0x26f473186c48e6b)) (q (w 0x19ec3ea87e11406 0x16a439a89eb0e7b 0x20e433f865b1d3e 0x218c452827312d6) (w 0xf043f3888484e7 0x99a139ce9f04e6 0x1494139426785d6 0x256a002c00511be)))) (q (q (q (w 0x1600282738a46 0x24b2151c2a304f9 0x1e643c4844708ca 0x30c460387410e8a) (w 0x38842a9827b0096 0x1e3421189eb171e 0x17e44de874d139e 0x1f5c3ef87c30bea)) (q (w 0x16a45038d330fc2 0xeec33f865f1d3e 0xbfc1ee83db07b2 0x34a40e047358a4a) (w 0x2ee46ce8bfb00fa 0x7ac434854f05d6 0x222c21189eb171e 0x1f5c2fd89bd139e))) (q (q (w 0x19fc33d89b10fc2 0xf2c1dd865f0656 0xf6444783d31122 0x2e3a3c4c735108e) (w 0x1f5c5bd89cf0aa6 0x1e2433f867b1362 0x20141ee83bb0cbe 0x149439a889b112a)) (q (w 0x1dec5068b688e6b 0x30223c4c3bb06de 0x107420f8d051d0a 0x2e3c63485530f02) (w 0x154e1dd867f0cbe 0xac2a985250f41 0x1e2440288951136 0xeec74f85a90e6a)))))) (q (q (q (q (q (w 0x42c07f801c8057 0x230c2a782eb04ce 0x1d344e78e2f171e 0x19ec3f087d7137a) (w 0x22144b588390776 0x16a4431821310c6 0x20e475288851d3e 0x25ac4a188a50cbe)) (q (w 0x244429280050056 0x99e002802b07a6 0x19fc74f85a90e79 0x229441c8ea50776) (w 0x197c015894312d6 0x9cc2928267000a 0xbec5728ea2800b 0x19dc1b4402b877e))) (q (q (w 0x44408087e284cf 0x26fc75385568aa7 0x26f44f88cb9083e 0x1cd63ea87e1138e) (w 0x1cf65e18eab067d 0x108a3c4c54f1819 0x1f9e18187a183ea 0x51602881450141)) (q (w 0x63a4f5c5791d65 0x44411b848716aa 0xe6451a8b670ee6 0x1a4c6af83751c6a) (w 0x148c0304a798656 0xdc41308c07004a 0x1d3446d813f0cf2 0x195c446867b0fc2)))) (q (q (q (w 0x65453c85170656 0xf645f187430e1e 0x29e446a880d07b6 0x961e581951856) (w 0x1f2c00885791c15 0xe6c05081870312 0x22ac5dc87f70fd2 0x9405181f51b72)) (q (w 0x373c33d87e1137a 0x30ac53c888d101e 0x1474f86930656 0x960ca86570796) (w 0x6261a58a3519f1 0xdd458285171219 0xf4c1e5884f0646 0x961e980251196))) (q (q (w 0x18b431884930999 0x2d563c484ec95cb 0x9d412384471166 0x222a5b3c69301f2) (w 0x1cf412684ed0f12 0x2f8c5b388951722 0xcec34983dd07b6 0xcfc18c83170c86)) (q (w 0x1e261dc80f913e2 0x12c40282ff04f5 0x1f9c3c44b67808e 0xcfc3208c0516ce) (w 0x26f44f8874d0f3e 0x1f543f087d71406 0xee432b80051446 0x22423c4c02501f2))))) (q (q (q (q (w 0x241c48088151d12 0x195c1e980250f12 0x148c1ec88ec804b 0x30c43194025804a) (w 0x1f744de87950846 0x1ae433d85f30fc2 0x2114423857d05fe 0x1e2634985a910b2)) (q (w 0x1ae253cce4d14f1 0x30c43198b7b8be6 0x15f446a86931723 0x29e46e7886d0846) (w 0x1f843ee89bd0f2a 0x3a7c2d487891446 0xf741ed83cb000a 0xcfa3c4c0250cae))) (q (q (w 0x31a60768bc38632 0x13543c1846f0c05 0x185c134824b0e82 0x18cc62a827b04fa) (w 0x38bc6188e210c62 0x11be17f8c1b0846 0x1a4c44d8b910845 0x2ee47338bfa9723)) (q (w 0x6145c882fb1116 0x11bc434857d0736 0xcac34986a10b52 0xf6c1ec878918d2) (w 0x1e544f889bd07ba 0x1f843a68b670fba 0x141e580250cf6 0x12123c4c6571d3e)))) (q (q (q (w 0x367435c87330c16 0x2e4634988450afa 0x36745f0cbe10d71 0x2e4453c886d0afa) (w 0x29e61e586930656 0x21aa5c8c57d1819 0x3a4c6e84c91981a 0x32446ce8c0d1973)) (q (w 0xedc19586930796 0x21ac5dc885499f3 0x33e42be85790ad2 0x29e474f83cb076e) (w 0x9400287891d3e 0x195c634846e8f13 0x8d411c8de088df 0xdc40c98a6f0122))) (q (q (w 0x70457880ff0216 0x1a445cb807d037a 0x393420c86470d1e 0xf4c1e58c0d046b) (w 0xcbc7288a2694df 0x22bc2378a6f065a 0x1d343ca88cb1c5e 0x393410989bd13e2)) (q (w 0x22443f087dd0afa 0x241c40a8a2310e2 0x3a7c2d48789109e 0xf641e980050d42) (w 0x11be01283dd07b6 0x21bc6ce857d1b65 0x42c63e88ac8f13 0xcc446487d11c5e))))))) (q (q (q (q (q (q (w 0x26f43a68789064a 0x23bc2d4867b0fc2 0x2134109857d1022 0x1e264378693197a) (w 0x9423788e5111e 0xf2c1e983d90cae 0x16fa012c0051d3e 0x18cc24284c30b2e)) (q (w 0x1ae42f986110c12 0x374c2da8e9c88df 0x27ac304829113a6 0x217c33c846f0ad2) (w 0x108442481eb0a2e 0x1a4c74f82ff1c66 0x1f844de81950656 0x195c33d87dd0f2a))) (q (q (w 0x1e0420e4a6f908e 0x1dec5068a2294f3 0x33e617d841d18fb 0x34a61ba82270ee5) (w 0x1cf419f864316a9 0x32ac6948dcf01f2 0xbfc17a88951116 0x2ac20e841f16ce)) (q (w 0x26f44f8874d0f3e 0x1f543f087d71406 0x1a4c67c86570cf6 0x19e46934643800a) (w 0x145c3d888bf002a 0xdd471a8a350222 0xef41dc81951156 0x19e428b8e6a8e7b)))) (q (q (q (w 0x28d43ec81111aa6 0x2d560ca83751c6a 0x5a405d80b50585 0xe7c20087650142) (w 0x2f5c30482911772 0x4fc60685790ad2 0x203c4b6851711b6 0xee439e87f716aa)) (q (w 0x143498e9f0c86 0x140128a6f0656 0x2fb462f84848c87 0x19dc28b885f1d26) (w 0x3a7c422857d108a 0x1eda39ec32b0d26 0x38d451a8111146e 0x119a3b2ce4d06ea))) (q (q (w 0x19dc1ce85dd09be 0x33a41cf823912db 0x1ae461a81850452 0xcac34986bd17c2) (w 0x21b417d842103d6 0x8a63b2886d0afa 0x37e211cc7651155 0x39341ba8e35146a)) (q (w 0xbac6748eae94df 0x29bc436857d0426 0x25b2114c2290472 0xffc1cf86271976) (w 0x32e42458d9d030a 0x1a4c35e886b0afa 0x26f411481a10656 0x1cf432b867b0fc2))))) (q (q (q (q (w 0x3a7c00280250c86 0x374c071839c8473 0x15a442a8291073e 0x1a4c1958c910af2) (w 0x68411c86931722 0x19ec3f089bd0452 0x9474f873d0cae 0x3192114c643000a)) (q (w 0xb8c72142398646 0x1cf61bc8e4485c7 0x2e6a4b6c66f1c05 0x19cc53b4b558cde) (w 0x2e6e3398d8294ef 0x39525f0c6711c51 0x15d46e54c5f8ce2 0x27ee20c89fa98cb))) (q (q (w 0x3a7251ec5a91479 0x4945b44ce98cf2 0x22d609288b496d3 0x36d2468c12511a1) (w 0x19cc5e44cf98ae2 0x349e1bb8e2a9793 0x37ba694c6930735 0x197c6344d53832a)) (q (w 0x360e33b8e1298d3 0x27d259bc333166d 0x4943b449f586ea 0x362e1758d8a8ed3) (w 0x27fa31ac4d90c69 0x29438849ff8782 0x12ce2598c308e23 0x26c2618c6551a65)))) (q (q (q (w 0x49469549b18caa 0x1ce04880729a57 0x2d5a5f3c12517cd 0x2ac6754b57824a) (w 0x1fee1dc87fa99d7 0x354a693c6791a4d 0xc945f84d338832 0x11e02387109aa7)) (q (w 0x1302388c65915bd 0x197469544c18cf2 0x1ce23f807295bf 0x388a04ac3390129) (w 0x2be20f841d015e 0xdd419182270695 0x89c1388dce844f 0x89e17f82fb1122))) (q (q (w 0x34cc1ba83230311 0x6260ca83a7172a 0x29e432b8a61044d 0x190c0c480250cae) (w 0x3934434418996ea 0x2e52113c2ff1b9e 0x2f5a138ce4d14de 0x180c5f68cf9091e)) (q (w 0x18cc60387410f06 0x302430b84b31c42 0x2ac5b38c010d86 0x1f74501874d0f2a) (w 0x9433d87d50fc2 0x195c1aa86a10b52 0x232c3458b75044e 0x624436857d0452)))))) (q (q (q (q (q (w 0x29fc61380051d3e 0x108413889f91196 0x2dd40128227083a 0x712113c2290312) (w 0x1a2c18a86c5082e 0x20144488ba1015e 0xdbc18182f51136 0x365a138c41d083e)) (q (w 0x1f40e081bd01fe 0x30345cb864f046a 0x84c2be8bed19f2 0x9c46f48a730746) (w 0x940028419044e 0x6245ba8e9f0b52 0x18c20c4cc7d0452 0xa340ef42278966))) (q (q (w 0x2d0c08081110f66 0x29ac44541df864a 0xbec17f82ef111a 0xbfc4238229800a) (w 0x27aa11ac025083a 0x1f4c23784e119a2 0x217c01e87950cea 0x36ec3b987d90fba)) (q (w 0x10641bf8ab70a2e 0x195c34981891d3e 0x10840f58005064a 0x8d41de8849004a) (w 0xbfc42342719096 0xa545ee427184e2 0x15e42b48dd30fa2 0x2c4c60681010222)))) (q (q (q (w 0x306217ac3250d26 0x11c423b85230c06 0x93c13e43038b2a 0x4cc291800100c2) (w 0x2a941ac835b04c6 0x1e745d882f50606 0x1cac39f87b90f52 0x32ac04687030e1e)) (q (w 0x143508e9f0b52 0x9405581950312 0x1f544e3851703da 0x1d345b387dd0f2a) (w 0x632b8ab70fc2 0x13b42ca84470a21 0x18fc34386890926 0x1b1c361862d0c62))) (q (q (w 0x148c469424f8156 0x93c30c800105eb 0x1f5c3ee879f0f2a 0x3a7c2d48ab70a2e) (w 0x60f680250cae 0x1a4c445825903bd 0x68c00086bd111a 0x1420c8421033a)) (q (w 0x8d41de8189004a 0x8a421081f504e2 0x195c742802504e2 0x27c44df888e8003) (w 0x3e40c48ab70fc2 0xee41b783b90cbe 0x39f2000c0250002 0x280c4e3861904ca))))) (q (q (q (q (w 0x663e8000833b 0x26f420e82ff111d 0x288c47287e1074e 0x68e0008189004a) (w 0x26f420e83a7173d 0x9417f8ab70fc2 0x36fa0efc6570002 0x8a618d868b0466)) (q (w 0x381c0558cab0e86 0x8ce4e384251406 0x8cc11ac7d50cf5 0x77c0d18657004a) (w 0x9420f8e1f1122 0x8ce0ef81a30002 0x4ca127c3a71121 0x1d1437f8387019e))) (q (q (w 0x1fcc600822903a6 0x148c482831b0d16 0x271c2128a030a2e 0x77c12782330eee) (w 0x601280010346 0xaec0bf83610101 0x7041a881bb0072 0x1a4c192810d0d72)) (q (w 0x23240d08c888103 0x1e243f089bd0102 0x213451182130afa 0x139c20c886f1602) (w 0x6240128e9f0d7a 0x20600286930002 0x12cc71082a30c65 0x3024320835a8347)))) (q (q (q (w 0x15f435c41d3838e 0x39a442a41df90d6 0x77c64885790ad2 0x17cc0ef8b910d26) (w 0x68c31886330c2a 0x107421081d30966 0x1d343ca8e070156 0x271c501819d137a)) (q (w 0x2adc3ea87e10fba 0x1434980810cae 0x474f85a9004a 0x8fc516408185fe) (w 0x434319827d0be6 0x72c46484b31c42 0x1b146008e1d0842 0x280c4de874d0f2a))) (q (q (w 0x1f843ee868b084a 0x288c472857d0faa 0x21bc40888ef109a 0x3a7c2d48025000a) (w 0x20417f80010312 0xadc17680a08397 0x7a414380a083bf 0x1edc0c88015047a)) (q (w 0x404088864f0d22 0x2d2a0c8ca2d0d72 0x33c1638411003e 0xa2c1c5830d0a72) (w 0x15a442a85f104fe 0x163c0c885790d5e 0x1a2c3f986c5024e 0x21ac4388eb10636)))))))) (q (q (q (q (q (q (q (w 0x646703841910ea 0x6442be810d1459 0xbd46248b9e8323 0x8fc1308c4d0322) (w 0x315413d86150be6 0x18c431980a304fa 0x12cc5d08e210346 0x107421081eb03a6)) (q (w 0x1d343ca8e070156 0x1094501819d137a 0x1f543f087dd138e 0x103c0e58657156e) (w 0x139c20c82ff0102 0x16a401280050d7a 0x20600081891d3e 0x18ca055c189111e))) (q (q (w 0x1e540e981918966 0x2adc3ea87dd138e 0x72e04088468347 0x74e000808110d1) (w 0x2dec0d186190c59 0x1e5450182fb0842 0x1f544e38e070fba 0x39443d941a3956e)) (q (w 0x68c4458cb305d6 0x195c34985a90832 0x940c480010102 0x72c10980ab0d7a) (w 0x140e98e9f0afa 0x2242055c6570f02 0x68e17d841d074a 0x12d40be827f03bd)))) (q (q (q (w 0x1e40b987b30716 0x7040dd87f516a2 0x2bc30a89f9021a 0x300436286c304c2) (w 0x271c2128a031b7e 0x222c40388051136 0x2244345831b0346 0x1064207888f046a)) (q (w 0x72c109857d0d7a 0x204055865710d2 0x3a7c2d481890002 0x663e8005004a) (w 0x2012c1010f5d 0x50c66940018cc6 0x4400d8c148103 0x50e071842a8157))) (q (q (w 0x6266f3803f06a1 0x20d1c4670bb9 0x329c33640018a4a 0x72e33589c71406) (w 0x74e480868b1849 0x77e4c2813f10c9 0x7a6088825d069d 0x1f4a0bdc49702f5)) (q (w 0x2122114c11d0212 0xea41df884f1c4e 0x16042b78e808467 0x1f4a072c0e5046b) (w 0x31e2127c1070232 0x44c70b4265945e 0xa8e089801c84e3 0x193434d869d1b51))))) (q (q (q (q (w 0x114c57c801a8577 0x136c67784ff0226 0xd86020844e8607 0x1e821c5c11309fd) (w 0x11841c542fd85fa 0x103e3498c0c8717 0x16ba20bc6930d71 0x41c227442b87b2)) (q (w 0x286c237c4f70f22 0x4743db44718aee 0x13b63c88d588927 0x271c3458cd90fe5) (w 0x4643f245119406 0x4640e045af820e 0x11be23784f88c07 0x18661758c451c4d))) (q (q (w 0x18fe6c880e90de9 0x2f426846439a12 0x7cc0778be48cdb 0x19741dd86428d13) (w 0x1abe34e8cee8c87 0x1f92363c69d0ca5 0x1f9237fc11d0212 0x1a6c329473f864e)) (q (w 0x17fc2fb87968e8b 0x1e0e1918da68bef 0x27923c4c5510bed 0x14c4641479f864a) (w 0x14c65568b8f092e 0xd1c3dcc33308a1 0x1a3c3488da8868f 0x44ac49eb8c9a)))) (q (q (q (w 0x17ac1cf49f992a6 0x288e2c78b589437 0x13521a3c9d5068d 0x27542384a2f862e) (w 0xc8c1ba8b0488e3 0x29be0f5842294d7 0x29ce009800b0fa5 0x2b6a53cc1371005)) (q (w 0x91637c89f3048a 0x2a9607d824d0675 0x30a44274b01848a 0xefc1d488451092) (w 0x21946b782330782 0x443142338832 0x163318004960b 0x32124fcc52313f1))) (q (q (w 0xefc5484b59894e 0x1d473a4a919bb6 0x2e460df81bb00fa 0x286a5cac69b1b0d) (w 0xa0c5534a1b8d36 0x19fc4b742838642 0x1a0c6d24321980a 0xde2ae803697cb)) (q (w 0xd425f2c65b17c9 0xbdc4524c05847e 0x17fc3544c0985f6 0x30a62f68cba9833) (w 0x306238ac7150f39 0x20c450f455d8aba 0x45c74b479d9276 0x31f602f88789063)))))) (q (q (q (q (q (w 0x39c2378c6f10db5 0x151c5104c83822e 0x442898de49443 0x1e72642c6950d2e) (w 0x2f944dc479d92c6 0x32462fd8c989913 0x32660f085470b45 0x244a653c25b0f69)) (q (w 0x1a7a659c68d0d32 0x15ec4c5469f8b42 0x640554cd3910e 0x1ad42f48cd9891a) (w 0x1b6435b853f1b8a 0x34ce1e688fa9a57 0x1cce1cc87331975 0xda25d7c699175d))) (q (q (w 0xc544724d878806 0x2dc0dd4d978626 0x24bc2e94da5837e 0xef41db886c9b4f) (w 0x36a46f588aa9b53 0x45c08287b49b67 0x39fc74087b4822f 0x23426dac2eb19f2)) (q (w 0x9124e4c41f1392 0x15926dcc33f01d2 0x27cc6dc44918922 0x2c343418d109b73) (w 0x367465e80aa9b97 0xcac2018e9317da 0x33d2055c68d0ce6 0x26d26edc5810ade)))) (q (q (q (w 0x174a4edc9d913b6 0xcbc5c64de199de 0x379626d8cd8971b 0x3926a4c56f1a91) (w 0xbc467d40e58666 0x93468442f187aa 0x3344f34d099b72 0x107c0a9835e9b73)) (q (w 0x5643b441539392 0x327a0a9c15302aa 0xdcc1b4415589b2 0x38b4507435f8646) (w 0x2743eb4769843a 0x195450387d50fc2 0x194a04ec3a90d0a 0x1a5c2a649c98d2e))) (q (q (w 0x46c71a899e993f 0x14ac2424de98aee 0x15bc2bb869519ea 0x46c71a86530b02) (w 0xc8c3398de909b2 0x37ae12a834e9bd3 0x24a445883b311fd 0x9542294a919522)) (q (w 0x2f244188bcb1bdf 0x100c34c879f197a 0x13fa5e4c3230d7a 0x193426e8c1508c2) (w 0x37a433983230236 0x37544e48cee9bf3 0x46c6fc89c989fa 0x37e66f486730646))))) (q (q (q (q (w 0x273c35285fb0039 0xf2c63b86850ef2 0x206c3d88a270caa 0x2c41f88071796) (w 0xc8c35e8df90026 0x386c3c18bc91522 0x1774173829a9523 0x9b4233823d12da)) (q (w 0x9544e484d90ce6 0x46c3c18bc91522 0x27266f486730646 0x3a4c5f68de51995) (w 0xc8c34689e50236 0x27264e48de90ce6 0x5b24f2c25d1bdd 0x4245a1416d80a2))) (q (q (w 0x39608380e49523 0x374a5e4c57509ed 0x298419d4bcb8d36 0x35406b8b949997) (w 0xe1416986c29bcb 0x2a3416342d387c6 0xa246d743e384a2 0x24f41614a8d94b6)) (q (w 0x7b46824daf8522 0x37a62aa841d083e 0x21726f7c79f1089 0x1b126fcc52313d6) (w 0x73e1f28387039e 0x20844178d9d1451 0x1f403a807912a2 0x72471043e585d6)))) (q (q (q (w 0x361e3398d869c07 0x213a133c32b04cd 0xe8c42488451aba 0x10641db8a6d0772) (w 0x2c16582885c9abb 0x1364329832709d9 0x27ac5028e078cea 0x1964432884b0aea)) (q (w 0x1cd2709c7ff0caa 0x8a4422884b0772 0x1ff450a89d508e2 0x213c33a885910a6) (w 0x2adc3ea84d90a22 0x28145828a9b1c26 0x1ffc331884d07b2 0xf0416b8b7688e3))) (q (q (w 0x554093884506ae 0x2f9c2c7884b175a 0x219433f8b530d86 0x146c33a84d908e2) (w 0x271c5018857140a 0x21341ec8ab70faa 0x16a433188590ffa 0xd5e5828a9b1c26)) (q (w 0x107455686290a61 0x26f44e78b530d86 0x1f543f087d71406 0x19ec238c67f0cc6) (w 0x384c33188530a63 0x18a61e08b051536 0x17fc4de89cf1b1d 0x19ec4d887e10fae))))))) (q (q (w 0x33dc570828d1092 0x214c3fe82290212 0x211c1e0819510b2 0x136450245ff8646) (w 0x213c2ff84f90e6b 0x18a41e583db07a6 0x2a6c70983570cfe 0x1dc22ffcb050cc6)) (w 0x198c1e085ff0a9e 0x2c1433f8a9b1c26 0xbff 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69826572361793),(2,138546988621889),(4,2150098839976533167854894152990724),(7,1139539363417579677),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,89070240825456),(18,6678451021945131532360),(21,38388006981262587229356077),(22,126033652970105136648265733),(27,14020088508100792393788),(35,23576857594766550171230217),(38,387348603703902224),(48,9740205143287027277828),(50,9664798852),(57,340316931007193313763440874919893052563589),(59,9371954901324368175222),(63,14020088508101597700156),(64,7932942225441276723347),(70,14942214005766452543494),(74,29233489522750069109102477161628479718023365828614),(78,170160791865512486071605747762695479115782),(79,93091568002678666652000276),(80,95668115996806),(85,77078356043828641561550982),(86,11806425167262682415121),(87,435577382321772702863963788039392172638214),(89,128451320029296518781566984),(92,7932928714643803938964),(104,8117346601489736605829),(114,554661519984136834711439999123),(121,11363577188362316300313),(123,1053962173800874068),(139,9371761230047985442942),(145,995364242830393397),(146,974901),(148,1582191373794443236556237485244420),(149,11363757329598632009764),(153,10256777031044749778962),(154,959369535638675603),(160,74356059178275094559613072),(161,117661972979867),(162,968374536876777616),(163,819742003801809042),(164,117658147291287),(165,963870386419859607),(166,963870386419851410),(168,89462023455653181838778389),(169,35061247124809994245414937),(170,1013428127954018461),(174,2398355981899217051668),(175,1896041834153803784),(178,435807185773713844138603446325),(182,101165338624135),(189,234973840395916461804332000561300021585519225017171986),(196,9335110946727214219397),(197,120409074008211),(200,500914421643799816345522471678986669981702),(206,1022576860198437413784872411177),(208,11806425149670294986797),(209,135255903879334),(213,8670965112976415367317),(226,792376530320781445275872280607),(229,124826276843648976442286105),(231,7748657933327505630536693407170591),(233,124828453883730841331204163),(234,309517654397525855717827125280),(238,62642445454615232716058976362892271622),(239,9297983254902872915992),(244,828761849185116293),(273,1008911880453062808),(275,500914421684364635552825812526881172553734),(276,7859128216003466666008),(281,1134990673343651864),(282,8154420250116200046739),(284,99517815881782),(290,8052879221495280024446808461721604),(295,7859042644861767557144),(303,70730204146705235658973346),(306,8052911405216218381730637177659398),(307,855786745887121574),(308,1324087980348203042),(312,7859141725702904225925),(313,16912449621),(314,71947041425103900986016088329340297222),(320,106179065807071620372715647736749119029252),(321,94905362591999278646140963),(334,8117382639083049926789),(336,11806208974139200823344),(337,7859042642662542950512),(345,116561118044224),(349,138003474981051),(352,116561186070709),(357,9371761230047717007486),(359,1333126515751460900),(361,7748657933327505630536693407170607),(369,12215214247),(372,139102919499924),(373,102815948365981),(376,11806479192865353621549),(377,11806488200064943906857),(378,12080291892),(382,11806208974137992650769),(385,579422437164900103297067794566),(388,12886352044),(391,140204578537530),(400,1720513604644421711),(410,619044377214654560521313239220),(413,1387141674136010772),(417,11806208973589176516653),(418,17247936584),(419,9335160502267443372164),(427,819738703588499480),(431,9076667383459068944550),(432,887299847174111366),(435,855785096552431766),(439,11806425149670295044137),(453,120960574496901),(456,67706635115478962163187808),(459,104466155389082),(462,137453047832754),(495,11437512782895236112425),(497,76472601686289733853143180),(498,4462657533597673723163984492863622),(501,2555776747748960717202868393869318),(516,14228652096),(517,1148522920622030982),(519,139102986395821),(520,1825580282690812405835944039596036),(523,139104060407995),(525,11806488200064876847136),(530,3383611),(531,25233899573),(533,38388006981253791136276509),(536,13909417057457074323518),(538,77682560577619534917410966),(546,89070240825411),(551,887298196832829572),(552,109412279795844),(553,950348591616016516),(555,9445872497405522714708),(556,1459212463857246212),(561,116561924366468),(562,12102532329817353256968),(563,1753287),(567,8117526774612426465414),(568,933445177628157964022645768252),(572,14942340130748496445506),(573,1139539363417989148),(574,923326993851793540),(577,9298212976966775767068),(578,1053962173263577112),(579,986377388634980484),(580,1058434982672908420),(582,128657491853447),(584,2150173130585465956271489454456860),(585,64381978345502597952192540),(589,126941195970631135958433804),(597,51989713908682455394680964),(599,71334482607099957166186636),(600,9335178522164382564396),(601,237708969987889299084955287558),(602,99516809453715),(605,8377635458736473924675754950803490),(606,77380587633837530709147701),(607,130300450308140),(608,76473782476090278030008454),(613,959372835650158745),(614,12396644407632368042000),(616,14027423888),(618,14499438098204019703812),(625,702630268661768220),(626,116561118240832),(630,8117526774613701574790),(641,619044376439724661944037318790),(645,1139528917520392349),(648,1022603459960732926370852069431),(649,140204578537635),(664,314474553264303602226562580540),(671,9445881518899032973502),(674,1108008118578200754),(681,9297974253752878801020),(682,14020088509750462349341),(683,11363716799950899028004),(686,14020088492707092594733),(690,2150173130585465956269840052797468),(708,1135030266232471708),(710,139652204839009),(712,116561454334093),(713,115457101809206638856880159),(714,12913153249393756520478),(721,1008928926708973726),(722,1144037465621479582),(723,1144036915530088606),(725,117659287691308),(726,138552827412577),(727,8265100700813488201824),(740,222108463161378),(759,9261323968782303264931),(763,123315045777652445849600045),(767,54709501719786254374248472),(768,18611402986106112290205841887171256357),(769,8117526747124300087429),(780,842272647731716180),(781,1067472971340554304),(782,1648386740300103726),(787,139654017663150),(791,13577312605488510410769),(794,64987621946024666032447634),(798,794664),(799,65969186560206413511421868445656096774),(801,8052879221495280078494403580338182),(802,170161456581016516640468544377673107284009),(820,14093884496543493054526),(822,14027423881),(836,38387674710155991842005017),(847,9408979008708549238941),(852,1711436585126035516),(853,828761849185075237),(855,1130532163626246331),(867,1108005918950777010),(868,12080390196),(870,11806479210458210877469),(873,12214607926),(878,1153061708313116862),(879,141304157175905),(887,1008875043323379757),(888,631425591586659707359870845118),(889,14020088508100255383581),(890,8052879218775196961843489800355846),(891,8670771450496058425507),(892,14647012050793696116740),(893,14794766178158820032578),(894,14610172612439680614406),(895,8265100711259184210016),(896,15089733908562725355524),(897,15089787958356128956422),(898,14351918195407746891782),(899,3449141),(900,3481897),(901,7971754532725210308949869229817860),(902,116560312934452),(903,3252489),(904,32989040255012),(906,2760973),(907,216061149208610),(908,1148548761762881719),(909,224307486416930),(910,12214509622),(911,218260172464162),(912,421969742677092898114105378711087295365124),(913,126035018231867610875183154),(914,1703885825068828578298268649308164),(915,3252501),(916,1744450644276205706123557501714436),(917,3252503),(918,120960977641620),(919,237713202851810119553489494034),(920,94568201232428),(921,75566608338392007230980263),(922,14295916696),(926,869294244891959449),(927,8264956594970522845280),(929,3252519),(930,1108014715043799218),(931,3350823),(932,3449129),(933,8670793971243444109475),(934,3547433),(935,7464558159130790783854954009985072),(938,38388006873147058308923428),(939,3416365),(940,3481901),(941,3547437),(943,20737589303),(944,100065961246871),(946,100617461899292),(947,4612235504314728464413),(948,76773209737630265895862390),(949,1139527817807241369),(950,76473191901026502099288212),(951,3416379),(952,4612235522460898525244),(953,102816686710948),(954,89070240825351),(960,21542912116),(961,959367338091978909),(962,3252549),(963,3252551),(964,1010196855010560369844457848877),(965,8707732492637753811089),(966,3514697),(967,9335106465120168443968),(968,120960574963845),(969,115457101795695841719967806),(970,3481969),(971,15053020595190753755202),(972,14499618272979467206722),(974,529870376669163829950157144080),(975,959369537115160733),(976,11806208974138462412817),(977,11806208975238712369193),(978,131403183644834),(979,89070240825423),(981,3514721),(982,626462042963665165456484171804),(983,89070240825416),(984,774708206148550700),(985,89070240825384),(986,1144003375592931454),(987,729668911339962396),(988,896319142197739652),(990,9335106465116342353948),(993,4686022498755535298608),(994,309521886338996907253506211888),(996,963859390498111574),(997,810737003167514676),(998,15034138836),(999,864780198695960640),(1000,819744202422255670),(1001,729666712316706840),(1004,101167217877155),(1005,1004400035360940166),(1009,1134996176338190460),(1010,1008895386771816544),(1011,11806425149670160572433),(1012,1126004372998037667),(1013,1139532766214004890),(1017,1396185707433091094),(1018,99517413482644),(1019,1126002723462176941),(1021,4828269239461442984474525854400767496464605190),(1025,954852191243370580),(1029,108312365498509),(1035,837765198806908986),(1038,9372081002112122069045),(1040,66498779121444518171295876),(1043,1135012669683114037),(1045,64383085276264854132596870),(1047,66498779234051551420006532),(1048,99517748977797),(1066,1053962173263609884),(1069,1135012670756855861),(1083,65894279507321682803384404),(1086,1126004372998103194),(1099,14027366544),(1102,968391031027638427),(1114,1396149973036736550),(1117,61963942288379895728021637),(1128,1396149973036736534),(1131,923334692245373068),(1141,990909029164671124),(1144,56220954281838906400981132),(1146,117659958779958),(1153,6899798442230055862412),(1156,9372080991117005791285),(1164,138003005153428),(1167,38387674710155991842136105),(1175,130306759041187),(1176,9298023804337721360437),(1177,8032775075259130370905942308388893),(1178,58337570662409229239976070),(1180,53175367128014906097874914103143931910),(1182,58337570675921678262050950),(1184,1148524020402372762),(1186,1148524020402372778),(1188,140200283398314),(1190,7121267459704650645638),(1192,869299743993495686),(1200,75564763632451740893315206),(1202,75564763609927145485369478),(1204,76773541783527192697798782),(1206,140203504746662),(1208,29230902565526147120060392506652343340402986844166),(1210,51180429973374496425640058104108621844),(1226,1148524020670529670),(1227,11806425149670093676589),(1228,1753185),(1229,1835222),(1230,9335110950025413558412),(1231,15034138776),(1232,52594619603403980974112900),(1233,117660629770304),(1234,27918327924),(1235,71333670855769177309012108),(1236,3416373),(1237,3088693),(1238,3121529),(1239,25569443956),(1240,563017031550337084),(1241,14020088509751603200059),(1242,1387177408666705940),(1243,9297888682611179692156),(1244,2150158270771006118228631549427716),(1245,16980598910),(1246,3547457),(1247,11363716799950899027988),(1248,14362091560),(1249,1148522920890466438),(1250,3088705),(1251,3383607),(1252,1148535015250239645),(1253,1126035161471213715),(1254,105015240040582),(1255,3416445),(1256,3121473),(1257,140754468831419),(1258,1139545959749345443),(1259,71335257271255916770336908),(1260,1711436584052023349),(1261,563000534916046868),(1262,1148539965200285846),(1263,869299743725060230),(1264,93091568025196665124528169),(1265,14020520860264573075564),(1266,950359038251647110),(1267,124826092412252981700476978),(1268,58337570702943275355152518),(1269,139105067040981),(1270,120960574496915),(1271,1108007568553976006),(1272,3547445),(1273,14647012061241271173124),(1274,100617461989529),(1275,1139548160517644445),(1276,116556756066369),(1277,1135009372758876221),(1278,1108003720128938134),(1279,4612222000113721409565),(1280,11806208974138462412825),(1281,3383679),(1282,1753240),(1283,25233956982),(1284,25234210844),(1285,137453383598258),(1286,3449209),(1287,1144037463540572278),(1288,129756667609221),(1289,117110337872019),(1290,1139534415213011092),(1291,140204713017537),(1292,869292046472691846),(1293,1067482316853887130),(1294,69827377856604),(1295,2150158270771006118235229424582662),(1296,122606016749714),(1297,93699683926294667008131127),(1298,1157564200911634496),(1299,837758600931737658),(1300,8043699254927503499411),(1301,954858789118541908),(1302,9335115471767519658132),(1303,118779396986073865080848388),(1304,140754468946093),(1305,106115020038291),(1306,101167217713299),(1307,12349513891),(1308,986394433817075869),(1309,1333157308116893737),(1310,14228324449),(1311,77378373727311667429376134),(1312,584378428746742609997659922589),(1313,7121267469050499432582),(1314,9445881521099196866743),(1315,11363716797201985601556),(1316,1387138925356941332),(1317,986391134744920196),(1318,463042169349179571497212215443),(1319,14020088509750529458235),(1320,4353954054690383986720),(1321,1697892797673504800),(1322,1148520721598988442),(1323,9334975827192111595653),(1324,532372554352735999789439778950),(1325,869290396399935622),(1326,36890519250726862565056394988616843398),(1327,30240126828564),(1328,20737605748),(1329,1703885830812074789711195846787076),(1330,10201341976),(1331,1135006073687121981),(1332,138552693137461),(1333,968378385771700377),(1334,9298023787845046935576),(1335,1441240395807162416),(1336,633883637574137179581516587142),(1337,89070643503128),(1338,7859033637662579933320),(1339,1148520721666203798),(1340,64079820677573586363383892),(1341,138001259675772),(1342,120960709206164),(1343,837768498280669245),(1344,1139528917520195737),(1345,56523849801496671216459831),(1346,139654017663153),(1347,1153061708111552695),(1348,1135006066506440744),(1349,101167352012950),(1350,58337570657900681810362502),(1351,9298167914030587977789),(1352,959369537115160723),(1353,1245281),(1354,15033630816),(1355,729669461565677652),(1356,20771337609745775615846075549136060422),(1357,1835160),(1358,11437733491712570310678),(1359,1711436584052031539),(1360,636372513937346227216120504460),(1361,725165861937872960),(1362,11363577188362316259333),(1363,94905362591999278646181930),(1364,783714856385847430),(1365,11400650854583919018044),(1366,14020097521899197530172),(1367,17046896766),(1368,11363716802699946532900),(1369,1387144423317872676),(1370,10469777436),(1371,25233973364),(1372,120960574963917),(1373,10469679132),(1374,10469695516),(1375,14362574876),(1376,1139531116543770772),(1377,117112082473093),(1378,120960977641668),(1379,11806488200064943972400),(1380,93095995856298540026732594),(1381,9298001284697095700604),(1382,8264983616569360810080),(1383,12215058486),(1384,96718677764131257546350633),(1385,1062971022390223012),(1386,869297544567750809),(1387,626468993512364701227351769234),(1388,8191345281055680061597),(1389,11363757328498919055396),(1390,1126006022265561242),(1391,130870831952070099880812585),(1393,1396215947962236935),(1394,911225422852347120575190532112),(1395,1008895387174584452),(1396,7932928714643804045465),(1397,93091568025199963860738089),(1398,963859390900879492),(1399,11363716799401008930857),(1400,119859250946199),(1401,7859200273597773004828),(1402,128655344099495),(1403,8707786537483153735837),(1404,117111747092643),(1405,17046683745),(1406,13758660749),(1407,17046683733),(1408,65969186582495076837594343561932980230),(1409,8117436673482216865932),(1410,954846692409614360),(1411,40877493286893088974919079709173424148),(1412,968374537212338308),(1413,11806208975238779346969),(1414,14610298737421724516418),(1415,17047142519),(1416,11806488200064876650521),(1417,99517749108884),(1418,8707786535833684967581),(1419,1004422576154566802),(1420,8458527440169994451042330869145650),(1421,13909367481572927053865),(1422,959367887847833757),(1423,959367887847833753),(1424,139648178307169),(1425,14462598659850004201478),(1426,837769594772398143),(1427,309521886338996906152115535920),(1428,64079451742694310860136532),(1429,1736801),(1430,117111143162004),(1431,7859195782094451409044),(1432,14020088509751603241019),(1433,117111142907997),(1434,7084391994753176395920),(1435,7010605007461678219411),(1436,93091568020693065497026580),(1437,140754468429997),(1438,11437512780696078565398),(1439,11363716802699946532884),(1440,111225344864155832655814697),(1441,102816485245076),(1442,9445881500200824635436),(1443,1139545959749345461),(1444,14020088509750864994333),(1445,995381289220677764),(1446,76473192162263870943240276),(1447,140204511477938),(1448,8117346601489669456017),(1449,14093884498194169839678),(1450,140754603040958),(1451,8377244297794979301006968348926005),(1452,14228693133),(1453,9335047913369357680668),(1454,15034122336),(1455,27918254196),(1456,13577312604388260913200),(1457,1135036313747824852),(1458,93091568025197764837482537),(1459,162735304744967),(1460,25233956917),(1461,696360),(1462,25233883191),(1463,917589),(1464,1148547663123669165),(1465,14228553845),(1466,1245269),(1468,9445881489759692783776),(1469,139104999932013),(1470,6383294111765882896529),(1471,14362787959),(1472,995415926924337330),(1473,554626153516774707917492453380),(1474,138003474981012),(1475,117659959255191),(1476,15033630805),(1477,14020592917858611003484),(1478,9076766462650938220691),(1479,14020097521899197399100),(1480,4462593156181642478941523160383612),(1481,96718677764131256136867865),(1482,1058448728716058778),(1483,1053962173263855674),(1484,135254360342663),(1485,1148520721598955670),(1486,1144019321196298385),(1487,12482945082),(1488,1947304454500553425822304321011718),(1489,130856313733286),(1490,1058441031597719692),(1491,12885598272),(1492,9445881521099734081758),(1493,101167217713285),(1494,122060220809366),(1495,1153061707239112891),(1496,11543420972),(1497,28991996020),(1498,1139548708125474840),(1499,1058450378587521197),(1500,1058450378587562157),(1501,9408965512754416566462),(1502,1053962173263740972),(1503,10920801280799883427865),(1504,999917328065290393),(1505,11363716799950764539923),(1506,15839297573),(1507,2251510887994791519974630409420804),(1508,1139534415078768836),(1509,71032435525046599641432210),(1510,855785096552530070),(1511,101167217746067),(1512,9297974263098257735804),(1513,35061247124806145619107881),(1514,1053962173263904832),(1515,1053962173263806516),(1516,1657456062096048176),(1517,14093884482798926413883),(1518,1053962173263822902),(1519,140754468946085),(1520,1153061708313092311),(1521,119688341966159519812812806),(1522,1711436583985127484),(1524,9445881521099733713007),(1525,9371774751291959558270),(1526,16980467932),(1527,12886352031),(1528,101167217918125),(1529,140754468700365),(1530,141304291393633),(1531,77682560577619534917451926),(1532,1724914395572043808),(1533,128657491853352),(1534,115457101795695840444555323),(1535,828761848849571973),(1536,14093884494345543311407),(1537,15237560108917600051250),(1538,99517748903973),(1539,89471357580218671389024264),(1540,4362477613),(1541,141300130111585),(1542,139104999932077),(1543,11806208974139200757801),(1544,11806208974139200626713),(1545,1008905833407053868),(1546,75566940325728392431321220),(1547,128657491853384),(1548,14020088496555383291949),(1549,202317723459632),(1550,1157564200911765600),(1551,139104127500400),(1552,864790645264547988),(1553,106115154485396),(1554,124828306039557326075617339),(1555,11806488200064876781609),(1556,131403183644839),(1557,10201243672),(1558,6641530511650326749316),(1559,11806353092076257058845),(1560,69827377856572),(1561,94905178138070439944429594),(1562,9335038892430503157908),(1563,77380661420849021597499567),(1564,106115154485412),(1565,118479416146543790589607942),(1566,864785694038827049),(1567,100067638698036),(1568,128657491853424),(1569,1139541012483276844),(1570,815240603533221972),(1571,14227767321),(1572,96718751551107552183230505),(1573,14228324436),(1574,1736856),(1575,1135035763589218428),(1576,9408947469215358951590),(1577,1130524467044769940),(1578,1333091880732483592),(1579,138552693424252),(1580,119686534126683053747281926),(1581,9445881489759424389280),(1582,14227873876),(1583,1148548761561784510),(1584,139652204838937),(1585,1736729),(1586,1139539363417989216),(1587,114852565098911132782657613),(1588,1387155418501259283),(1589,11806208974137992618001),(1590,115457101795695841518247991),(1591,117659824562228),(1592,14227996697),(1593,864790092890742843),(1594,534975058430475924070153993122502391513094),(1595,11806479192865823367209),(1596,8052879218775196961843489800429574),(1597,101167217672325),(1598,702584083737419785),(1599,386269332112014665571836854288),(1600,23576045938032255156076560),(1601,815249400700051589),(1602,140204578537584),(1603,1711436583582261277),(1604,4237311746518274008231582021400836874107404292),(1605,1126035161471164563),(1606,96718234826097956214775833),(1607,1058448727910678691),(1608,2535588436701121909006984100028448),(1609,6678496064539347533868),(1610,101167217672236),(1611,309521886338996890757610446889),(1612,123160269340827),(1613,9408947486809692741830),(1614,959369537115160729),(1615,9408839397670125191322),(1616,887309743919513732),(1617,1387141124380139545),(1618,9076622342513851834518),(1619,9371725202900569440382),(1620,72241988533959734135586967),(1621,119686534126683053747314694),(1622,963870387829194903),(1623,990909030104015001),(1624,1126035161202704531),(1625,140204577882170),(1626,4353954051941135171604),(1627,819743653069250706),(1628,76473782453573926408921132),(1629,128654404575399),(1630,1126004372997906579),(1631,623997344674162589130818617468),(1632,114345842532034600351768466014761019031556),(1633,11806353092076257116191),(1634,3568263527607189239452275158109090302256349190),(1635,7859141737248514539654),(1636,1153061709319676109),(1637,4353954051941135056916),(1638,12483043386),(1639,6863004037673089384506),(1640,1139545961427255474),(1641,9298154421375527026716),(1642,11400416626716331769881),(1643,120960574709908),(1644,9224480051020600803506),(1645,1058441031262027910),(1646,89464679944430731848351769),(1647,77380661420849021732085950),(1648,140754468692181),(1649,917601),(1650,5172633493308538213648956292317342),(1651,8052879218775196961843489464696836),(1652,122060220588179),(1653,4259615215970149929737662445656066197924478982),(1654,120960709206212),(1655,128657491927237),(1656,10920711208807604494344),(1657,74356870952116174965637269),(1658,1053965472738410592),(1659,104465886896278),(1660,139102919172253),(1661,11806479192865823391789),(1662,7859141737249118560390),(1663,837760250198573100),(1664,2576145827663652890332513010057222),(1665,14020088509751939129404),(1666,34712057841093647893649775689919039503274707501062),(1667,28135200068020461778936980025138510693258976346116),(1668,540419576483876421736193055006733065461766),(1669,7708078284834882645356282571563058),(1670,11806353092076122742801),(1671,13909137799641601253417),(1672,65804493416524609682464924346641563708),(1673,1153061709118185647),(1674,14020088509750865256508),(1675,99517815881786),(1676,14020097521899197530204),(1677,9297974255402750197884),(1678,1582191373794258791636246970105860),(1679,7084279393766033498176),(1680,11806353092076122800153),(1681,14020088509751536091181),(1682,9335106465118356217914),(1683,968380035307593881),(1684,1139515171880190106),(1685,77380661434362020241064114),(1686,1053962173935091798),(1687,968391031162069145),(1688,940927521757207821935511511076),(1689,9297978736455878959163),(1690,1130524467044843668),(1691,819749693805731877),(1692,9372085528807870210174),(1693,9224371956933029175443),(1694,777463219196379063835288641562),(1695,140202431144114),(1696,138002401026172),(1697,114852638899398225428971549),(1698,1135012663307706397),(1699,954846687443263509),(1700,8080633273820288024716),(1701,1053963823134769180),(1702,8264956594971798028384),(1703,828750302635278469),(1704,6789122479188201308292),(1705,102816686710957),(1706,1711437685778513980),(1707,1144042962843959422),(1708,66498779337635443300679812),(1709,7822284272946888998961),(1710,684582881582293016),(1711,1139515171880214682),(1712,114852638899398226502713389),(1713,810742499315785787),(1714,1135006073687089211),(1715,7084252354570109820987),(1716,11806208974138261184544),(1717,5903665253400882323589),(1718,9445881518900173562039),(1719,9298023803244316696600),(1720,116561924366485),(1721,9076626847213796245663),(1722,66498963701488990584733843),(1723,1130520617008922748),(1724,1153060608667132061),(1725,140754468946155),(1726,9076667381809868628134),(1727,1139507474359156876),(1728,828746454143238276),(1729,9408668240540568068240),(1730,1153060609606901933),(1731,9408681751889541742758),(1732,65803276402610448316467349202323881990),(1733,628940037776913478527738871934),(1734,15838847109),(1735,4237577169921246848400250581401117624841248774),(1736,119988322805682997972582406),(1737,842274297536028825),(1738,14020088505352818630716),(1739,102266795630643),(1740,8117436673481881297029),(1741,623992509487406483174860234876),(1742,986392784549593245),(1743,6899875013320668119180),(1744,99517749026964),(1745,9335038892430503157900),(1746,990878240020267153),(1747,981892482517467299),(1748,810733699196231725),(1749,990909028023566469),(1750,828762399142289462),(1751,584378730055887329916898869382),(1752,163424407381511107640194809860),(1753,810742501396193341),(1754,76776124516867389558857854),(1755,11806208975238309716009),(1756,1022575349041176426088159682579),(1757,102816686710932),(1758,15385147558008749203476),(1759,1396185707433091110),(1760,66498447125092136012382340),(1761,1711436585864364092),(1762,140754468946125),(1763,117661971955737),(1764,57733070796056225020788876),(1765,65804493416522795924760078086547456060),(1766,123151745294385),(1767,98960409002033),(1768,9335043413075513671724),(1769,75565907348601459046580370),(1770,1148553160681996466),(1771,1153060607123480733),(1772,13909353974073183928361),(1773,8634085154322931490912),(1774,66496713045575865652215872),(1775,8154415749262129758261),(1776,1062978169551364260),(1777,9335183033461129257108),(1778,1058448728380317843),(1779,139103993102500),(1780,34714232176001168765553700334572867265599830728710),(1781,828761849185198228),(1782,7822284280641524047925),(1783,64382199792004273633722392),(1784,38388006945207401595723824),(1785,90673421260580225223573545),(1786,9298113881829370470453),(1787,1135012671696379957),(1788,9335183025759983312920),(1789,9298113878530835587125),(1790,7859141737248514580614),(1791,93696104699460626340290579),(1792,9298122885730224545845),(1793,237708063920772435063622270985),(1794,5172559199072495879951453772742790),(1795,9224362946984592973958),(1796,123616244075262640916799494),(1797,1139548159443837101),(1798,15975402821127334436900),(1799,93091568137790504435097629),(1800,114852565098911132782395437),(1801,1013427024348225560),(1802,869295345544437913),(1804,6789122481387425898629),(1807,11806425149670160785455),(1808,237708063293524588113074257929),(1810,1648386740300128302),(1811,102816485318804),(1814,869290396399902854),(1816,6789122479188201242645),(1817,11806208975237772812317),(1818,100617461899412),(1819,11363464594522804396052),(1820,707149264204210309),(1821,824258248618221716),(1822,28253798516),(1823,93547250032759477005723297672965122290760894801846278),(1824,129756667682949),(1827,959369537316626589),(1828,17614096554156082120614530692296097798),(1829,1148522371134759059),(1830,100617461932185),(1831,117110270763161),(1833,117112082432133),(1835,1053962173868032148),(1836,1148553158198681766),(1837,968389380887863449),(1838,842272647731716249),(1839,17047388286),(1840,12885696576),(1842,7859258840735706144921),(1843,1139548158436941981),(1846,1008905833407463520),(1847,16912908405),(1849,11806208970289970487328),(1851,124830888606245643549696050),(1852,9335110950025614958756),(1853,11363487112520941248532),(1855,1139513521673052293),(1856,8043699253277296402579),(1857,140754468700347),(1859,25569501302),(1861,9335106465118758871104),(1862,16912449633),(1863,16912392245),(1864,93091568047714663261380649),(1865,139104999809181),(1866,62870636594534725597626501),(1867,99517748904069),(1869,855784546461073558),(1872,99516876472432),(1876,842272647731642501),(1878,986392784549421203),(1882,9335119983066211516460),(1883,1067472970535247924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369363 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fc42281551409 0x194a0aacb051536 0x213c19582bb0e6a 0x214c33d847107a6) (w 0x2c1454d8e130cc6 0x5546b783570cee 0x211a2ffc41910ca 0x1a9c42287f104ea)) (q (w 0x35bc2ff854f0aee 0x219433f81551096 0x106442c88530ffa 0x5565828a9b1c26) (w 0x213c2ffc2eb1091 0xe0459f8d5d160e 0x93c08d832d1096 0x27c4582841901ce))) (q (q (w 0x211c331867b0fc2 0x18a650a8a048703 0x5541ab86770702 0xe065828a9b1c26) (w 0x212420e82ef07c5 0x129c1e98c27074e 0x27543488bb5109e 0x281426c8ced0982)) (q (w 0x9d442586290452 0x26f44238381108a 0x5542ba867b0fc2 0x214c3fe83570cee) (w 0x384c33187ff10b2 0x11c20aacb051536 0xd5e1e986550752 0xe062fd83c90d51)))) (q (q (q (w 0x1aba1f1c3230171 0x7646e444a78d36 0x1306123827683b3 0x1442314c68b18d9) (w 0xc0413d46af87c2 0x114c27b473580ba 0x6c0088019089e 0x199446d448d891a)) (q (w 0x98445a4ae1824a 0x203c1dd883e960f 0x1a5461b4b779036 0x2f9e6cb833c976b) (w 0x34e0ad80d3196d 0x1bcc50f8d050f41 0x37a23d0cd030aaa 0x387c37987a107ae))) (q (q (w 0x3241168bc6986f 0x1fcc6df8aa70d86 0x8b6169802707c2 0x179c11780cb0011) (w 0x9c55383870d86 0x744099400985a6 0x292a099c35d06b2 0x6140df8b9100f2)) (q (w 0x4941d18cb483a3 0x353c6a84bc7862a 0x5d40bb828098db 0x5d63458387154e) (w 0x110c21d821b12a1 0x118412e85d28503 0x353e2ad8380996f 0x26e258bc547162d))))) (q (q (q (q (w 0x2c32120c2410492 0x926691855d17ca 0x6ec03c81810f9d 0xbac68f82eb0382) (w 0x19044d8455d90b6 0x37da68fc5fb15b6 0x31a4644455d8aba 0x3a60748bc29913)) (q (w 0x4941e282471a3d 0x347e296891a9787 0xf8a2f1c5e313cd 0x19bc6ea43e386ea) (w 0x72416a8e209aa3 0x26f420e827704fa 0x1e243524d5d8e9a 0x369c22947898d4e))) (q (q (w 0x16c42484d6f89ba 0x26c435486330d06 0x1f5c4e785fb1a06 0x124633d87dd0f2a) (w 0x2fb42308ac10021 0x4341bc834c8b63 0x178a709c64f1b93 0x1f540928c8909d2)) (q (w 0x1f5c4e786a7092e 0x1f844f889b5062a 0x178e54681bc89d3 0x281a301c0790c05) (w 0x6640bd4c898cce 0x26c435380cf0a6a 0xd6c1c381c5083e 0x271c21289bd139e)))) (q (q (q (w 0x19543ea87e10fae 0xea41e6831b0cce 0xee4211417b8d0a 0x13cc6b7419983ee) (w 0x199c4d84d6f89b6 0x386e08e83529c2f 0xe1a708c3b31c21 0xf9c0ce4e1d8766)) (q (w 0xf9e1e5835a833b 0x1f844de83c1186d 0x363a61bc7d7139e 0x4441a84d8f85e2) (w 0x32606487289c43 0xe22394cd0d12e1 0x69c1614389862a 0x25c652d8a8d0512))) (q (q (w 0x34a2711c2350375 0xebc19e4e2982fe 0xc1c4a84e2b862a 0x2a32717c443087a) (w 0x33bc69a41a5834a 0x33e65f68cf9181a 0x16c469ac1851b81 0x391617f81989c87)) (q (w 0xf441e78a9913b1 0x11e411885c89533 0x15642a88d0313ce 0x27641d786851c56) (w 0x8c632c8125062a 0x15461f6832b0731 0xcf4004c68b0011 0x27a43fb8e2c9ca3)))))) (q (q (q (q (q (w 0x28ec1b34e558d26 0xbbc50c813b02ce 0x8b251dc3770872 0xf34568422d8d16) (w 0x39a663c8b0c9cc7 0xe6a708c6851c21 0x39ae00b83311442 0xe641cb83331441)) (q (w 0x1b6436d8e6b0f4a 0x26a47344e6b8d32 0x39a62aa8d030de6 0x2b7c56887f10ef2) (w 0x1bcc5864adf8cba 0x12ca738c5551a06 0x18b431981c905b2 0x26f46ae84229ceb))) (q (q (w 0x13a273eca070fc2 0x1a1471586a50486 0x1f5c4e787e113e2 0x2da44d58bc289d3) (w 0x32d60928cb49d0b 0x26c2744c0d5162d 0x441d4e998d0a 0x5400580131006)) (q (w 0x3a7e33b88129d3b 0x9d43db821314e9 0x201c32c8ab70fc2 0x283c6528e9d101e) (w 0x13c40f8829008a 0xdc41f687cf0cc6 0x54009800b0656 0x1440298b9b1086)))) (q (q (q (w 0x54009800b15da 0x15402889fc94eb 0x3a764fc8802994b 0x4c00587cf194a) (w 0xdc41f68a75002a 0xcac5cd88431d3e 0x23c0298051102e 0x205e4098099012e)) (q (w 0x2c65285251005 0xdb2421c0150026 0x210c3ff83771612 0x2c409805300a2) (w 0x29d62cd8bc09087 0x143da8521106e 0x210c3e785250ffe 0x2c0098ca51006))) (q (q (w 0x210e4098055002a 0x2c26419851b1049 0x87c41b48439086 0x13c028851902de) (w 0x2c0098ae682df 0x20ca652c5a9002a 0x1546528d2f0a32 0x25c2908a2b1026)) (q (w 0x2c22652c08f0132 0x329441b80551936 0x5400580130f6a 0x145c53a88329937) (w 0x326c40185250ffe 0x204c02a8ca5106e 0x5400580130f6a 0x1edc13a87e0906f))))) (q (q (q (q (w 0x2bb43b58ab7100e 0x20a4022805113fa 0x1f3c32c8055103e 0x3a7400a80130016) (w 0xdc43288323101e 0x1f3c41b86bd0826 0x5400580510026 0x204c04c809700a6)) (q (w 0x104e42188170706 0x541bb852514e5 0x2e6428b8832900f 0x200c403836d0ca2) (w 0x5400580510026 0x14e209881300a6 0x53c1b6c9fd15d9 0x5400580510026))) (q (q (w 0x5bc419480780aa 0x15440387ff1a5e 0x5bc1bb836c82df 0x2c028801300a6) (w 0x104c4098055002a 0x2c22029c8130cee 0x1964407811514fa 0x26404b86571456)) (q (w 0x14b4412416f811e 0x104e00a836d94e6 0x160c2ba83790449 0x4540b7816d02d2) (w 0x203c41f8a2b0826 0x14432c86550cae 0x26404b808f009e 0x23c5b68052811f)))) (q (q (q (w 0x1f942938824812f 0x5400580130133 0x1adc374881a82df 0x1edc40789bf0772) (w 0x2a0408a864701ce 0x20cc3ff89fd142a 0x15d4412851b0a5a 0x2c028801302de)) (q (w 0x23c0298055002a 0x15604b87e113e2 0x25e40185231049 0x54005801300aa) (w 0x2c009809680ab 0xf1c65a4097802a 0x5a40738a970f6e 0x2c0288013043e))) (q (q (w 0x20fc047804f002a 0xc4c04b84e700aa 0x39c65a416f80a6 0xd541bd816d044b) (w 0x2ddc0298313011e 0x5be02a880f02de 0x20a40228c371075 0x1f3c0478053103e)) (q (w 0x84c3db816d06f2 0x25c0b7811502d2 0x4c00a804f00a2 0x19ec02a883f0016) (w 0xdb404780530cce 0xc4c65a4045802a 0x4c0228098809f 0xe5a005c0150016))))))) (q (q (q (q (q (q (w 0x71c20f40138352 0x1162648630802b 0x200a028c3251281 0x114c2928ae71792) (w 0x14e00587d3089e 0x26fa02ac663140d 0x25e077808f878e 0x123204cc14f00a5)) (q (w 0x5be2d4816d98ca 0x3a720e3c52d0f5d 0x1af43318a0f02de 0x106423e84870912) (w 0x5be00581c70fa6 0x1f3c1a5837900a5 0x12ba029c64f02de 0x1cc050436d88ba))) (q (q (w 0x269c14483950726 0x6a450c88bb058e 0x127c254807902fe 0xf0c71b41a98016) (w 0x104e32c8cb4872b 0x2fc20bac3b102e9 0x3ac12244af86e6 0x4ac4df8933049a)) (q (w 0x1f843eb89f1139e 0x2c4d0412b8cba 0x28600580a0848b 0x2582126c00b12a1) (w 0x2c4b247ff8016 0x1f6e00587da900f 0x270a407c00b1329 0x2c20548138016)))) (q (q (q (w 0x205e00589cc8817 0x59240dc00b13bd 0x2c4f441658016 0x20960058934903f) (w 0x24f223ec00b08f9 0x2c22948298016 0x1226005848888a7 0x113a243c00b090d)) (q (w 0x2c417444f8016 0x20ce0058a18905f 0x28fa41bc00b1495 0x2c60a483b8016) (w 0x210e0058cc6907f 0x336a49ac00b1485 0x2c650493d8016 0x25460058a5a9283))) (q (q (w 0x29c24b0c00b19f9 0x2c52c49658016 0x26860058d58932b 0x140a4d3c00b1bf9) (w 0x2c4a645038016 0x270e0058e2c929b 0x38124e6c00b14b9 0x2c41049df8016)) (q (w 0x20ae005882a9043 0xc0a276c00b09d9 0x2c23743038016 0x27a60058b9088df) (w 0xa02055c00b0155 0x2c1b042818016 0x28660058aa886c3 0xf92515c00b1c0d))))) (q (q (q (q (w 0x2c54643e58016 0x74600581d0947f 0x36ba4f2c00b13c9 0x2c3b44a438016) (w 0x178e00585e28ed3 0x25c2525c00b1add 0x2c71749718016 0x69600581a494b3)) (q (w 0x28ea52dc00b1ca9 0x15b4620400b8016 0x14b44ac4a3b8afe 0xcc4199801c94bb) (w 0x282e26c8a0a94e3 0x374a539c3c51361 0x29d600b828d05d6 0x2a360888a330039))) (q (q (w 0x296414082091065 0x19741e38d428413 0x2aa608a8a7c8503 0x27c43fd8c791955) (w 0x9945864ae78772 0x340c2aa86f30f42 0xf5c1ea8ae70fe2 0x99632e83b915be)) (q (w 0x357200ac0150129 0xedc4de8423048e 0x2b7e1e58b06812b 0xd9a566c3311599) (w 0xbe42604aed8276 0x2c1e126839a8983 0x2c2632c81250cf5 0xa925bbc659178d)))) (q (q (q (w 0x7b420f4b9185a2 0x74467a4b9987a2 0x1a4c4fb4bc98b5e 0xee41d18883121e) (w 0x326e3398d6c982b 0xc6405480231705 0x9f416a81c9062e 0x39cc74884c10676)) (q (w 0x2e0e1db82470342 0x243c5dc8c65081d 0x3286189831511ee 0x32966328de31819) (w 0x26346078b71121d 0x27dc441893915ce 0x39c3068ca50d1e 0xf2c0e48ca1196a))) (q (q (w 0x24fc4b3836f0846 0x1d345c188c1106a 0x19ec3f089bd13e2 0x228c4c48dcd024a) (w 0xbac5e44ca18cb2 0x243c30486110b06 0xee41d18c151106 0x1d345c188c11942)) (q (w 0x19ec3f089bd13e2 0x262c45189891b9a 0x2e0e5ae8659024a 0x1a445e4c23f1bc1) (w 0x378a60acc650d72 0xc5460a834101ce 0x319420b86b9121e 0xc541d6833c982b)))))) (q (q (q (q (q (w 0x28441838b4a9943 0x1ae44fb82c51cf2 0x21825a5c2910d1e 0x61c65481cb02ce) (w 0x2a844c080b51bca 0xf2c214842f049a 0x2b34514839f1416 0x18545a5825b127a)) (q (w 0xa442a885f111ee 0x122c2408a17131a 0x61e3478d8513ee 0x23dc05189411269) (w 0x8b437e8a111bce 0x32d463c8861047e 0xeb46518ca1039e 0x243c18a868b1802))) (q (q (w 0x1a3c4fb8883030e 0x109450189f1182a 0x2adc3ea87e1138e 0x26243068a17131a) (w 0x49441a893f12ce 0x194a0c3c29f0cb2 0x284633b81cb865a 0x262c5ae81871145)) (q (w 0x37720c3cb83124a 0x1ae444184ad021e 0x19645304a178786 0x181467a4aa1824a) (w 0x220c2c189f7142e 0x278448783c30d26 0x23dc1898aa115de 0x2d745c188a30cb2)))) (q (q (q (w 0x285e0c388c11316 0x99e13083ed04cd 0x1d3457784c1121e 0x49433d87e113e2) (w 0x230449283770cb2 0x2e0c50b89891146 0x19ea50bca9b030e 0x11a43194aa19636)) (q (w 0x1f743a6879504fa 0x1964092867b0fc2 0x1ae42f982f9048e 0x23042b6869112ae) (w 0x25043294b1b9312 0x15b423f8e429697 0x285c58d88a29707 0x61e4c58b5d030e))) (q (q (w 0x61c46e81110721 0x149472389788723 0x285e20c886106fe 0x7a61ba832303d1) (w 0x2d3a58dc1111d2d 0x262c346832909ba 0x30565ae818711ba 0x13645058ac30e7d)) (q (w 0x1a340c388dd1336 0x182c2e9473f9316 0x11845608de719ea 0x262c0c388dd04ba) (w 0x2d7460a873e9947 0x282c4cf473f9536 0x198c03b8a94933f 0x1cfe20c873f131a))))) (q (q (q (q (w 0x388254ac3a70541 0x45454d4c1584ae 0x32a60c388dd194b 0x1adc35a860518c9) (w 0x132c6a68352998f 0x237465483791466 0x336e39f8925030e 0xc9c1948ca30fc9)) (q (w 0x328e0c388dd1952 0x267e6518cdb133d 0x237437f8349146d 0x1a3c6328de3030e) (w 0x2fca37fc98b133e 0x1a3c3488cf518ca 0x37825f9c99f1316 0x1a3c37f8bf30d5a))) (q (q (w 0x1ab64c5899f0d22 0x28dc3f2839118f5 0x61c46e83791466 0x25e439f89251712) (w 0xca43f241878d5a 0x2c744414391864e 0x29aa356c1870792 0xebc4d946ff8796)) (q (w 0x262e09d8c6c8e7f 0x178a39fc65d0e7d 0x20a441982af02fe 0x2c7653e899a933f) (w 0x23044518e851311 0x34fc6774b89830e 0x319608184fa97e7 0x237419183751799)))) (q (q (q (w 0x2a2c3f24bcd9712 0x2e2446e83750202 0x2f341fa89c302d6 0x2e2446e837503d2) (w 0x237408a87cc979b 0x1f365e6813f1712 0xd3a651c21b1269 0xc8c1ba87cd1cda)) (q (w 0x2e2446e8bcd026e 0x30a42458ce48f9b 0x32643784bcd9976 0x29ac09d8bcd14aa) (w 0x19cc2018a771b0e 0x19f43428a0f121e 0xdd40c386a10c76 0x1f345c488dd0646))) (q (q (w 0x260437f8c768c77 0x26c43f88665137a 0x23041df86550d4a 0x2e2446e863b030e) (w 0x61c37787cd124a 0x283a31dc8a31182 0x18ec47b86671b92 0x25e2378cb8911ba)) (q (w 0x61c2a785611552 0x1bc444183c90ee2 0x199c32a88c11336 0x23dc0c3898d0cfe) (w 0x1bc65c488dd0c76 0xca473689a716b9 0x199c50783790de2 0x2e2446e863b11ee)))))))) (q (q (q (q (q (q (q (w 0xc2c5b18d988de3 0xb6c11b8299048a 0x25143568cbd0872 0x2a8c39e810d06f2) (w 0x249434c832507e6 0xf24547890f1106 0x23040c386a10766 0x9163788b8911ba)) (q (w 0xa9c192827f1289 0x1f84342875b121e 0x17ec17c8a071362 0x61c39e823f1312) (w 0x91437886671182 0x2e2446e863b11ee 0x1dec5068c8885b7 0x23dc122890f0542))) (q (q (w 0x230417b81870c76 0x1bfe64481868d5b 0x29c13f8c050549 0xf2c1eb8ba10732) (w 0x1d6c63b8d6905e2 0xc9437f87e1137a 0x249417b86ad0d32 0x259c41a819505b6)) (q (w 0x1bc40a788c1030e 0x18ec47b88a3048a 0x3062053cb8911ba 0x26f44e78d8f0ac6) (w 0x20d437f87e10fae 0x23040c38967127e 0x18ec47b88a3048a 0x1a146dd890e85b7)))) (q (q (q (w 0x1bbc0c386550d4a 0x61c46087d7139e 0xb6c4928379048a 0x2e2446e80a71106) (w 0x199c0c386550cf6 0x2d72053c63b11ee 0x2e2446e80a7022a 0x916136823c814f)) (q (w 0x255c053852d10c1 0x1a141d98e16814f 0x19bc1368c5085b7 0x1ab633f89b08c77) (w 0x1bbe1918373069d 0x1f92378c2911749 0x39605382eb01ca 0x271c4de801506b5))) (q (q (w 0x1c4465a87d50fc2 0x5618981250cf6 0x1bfe6d288070375 0x2b343f28181046a) (w 0xbb23b8c0a705d6 0xd641c2826104fe 0xbb621289c70636 0x32d21acc1811c45)) (q (w 0x196c50384e901f6 0xc541dd84e9824a 0x23061918bf08f9b 0x26a44abc7d716d1) (w 0xebc18a84e892f3 0x20cc1f7843a89d3 0x266e52c820512a2 0x367a156c2ad1051))))) (q (q (q (q (w 0x269e10289511066 0x2da252ac37917fd 0x3ec6734a77941a 0x3922547c6f51b22) (w 0x155c5f280371a06 0x196c4d489cf18d2 0x96c37845578776 0x1f9430180791bb6)) (q (w 0x7ac4c682eb1c96 0x108c563890f0796 0x2d740538e6306de 0x99444183bb1b9a) (w 0x24fc41a88a3030e 0x1bc46ed426592ce 0x1a643b8860300f2 0x1dea551cb5d014e))) (q (q (w 0x9960c3826514ee 0x1dc2566c3a90541 0x285c12b8a0f0d32 0x46c566890f0f3e) (w 0x1f8461b89bd1106 0x237432a866716da 0x24fc41a835504ca 0x2d74053818712ce)) (q (w 0x702132cdcd0832 0x1d42d783bb14de 0x1ffc17588dd1bb6 0x29c0c389c91772) (w 0x283e201869916ba 0x31e43eb89cf1ce1 0x8fc64e88dd16d2 0x7241f582d504ee)))) (q (q (q (w 0x323420e842310c2 0x283c44183c105fa 0x259c49f88350d7a 0x99447b8dcd16ba) (w 0x228c0c386550706 0x180a50bc74d13e2 0x108c5c781eb0a9e 0x237412b879e94df)) (q (w 0x220c0728a6f0776 0x21843eb89cf1726 0x26343318077156e 0x10645ae88a3014e) (w 0x1de0c386551b9a 0x2374072c375163d 0x1f845c98b6910c2 0x1dc5078a171106))) (q (q (w 0x37345ae88a3030e 0x1de13288f70656 0x100c4c08a6b1535 0x19ec46e898d0cca) (w 0x1dec5068b69156e 0x23dc0c3865500ee 0x273c734407784ca 0x1fc43d0479f8cba)) (q (w 0x1de46078b9915ce 0x21861d4865d0f3e 0xdd408a8c13069d 0x23dc19180a7053e) (w 0x237454d8b5d04ca 0x24fc41a888310c2 0x1dc48788a312ce 0x1e0c0534981830e)))))) (q (q (q (q (q (w 0x11c455b478396ba 0x38fa507c3a907a6 0xc5432e83a90d0a 0xa1438f8750942f) (w 0x14d429983890e46 0x1a9412185f90aca 0x273c7158d030d4e 0x29c14f89a90ede)) (q (w 0x1974092819509ce 0xf3c5ae8685062a 0x26043c188dd142e 0x259c451826511ee) (w 0x243c1d48835127e 0x23744ab818700ee 0x99447b89810f06 0x153c58e4077830e))) (q (q (w 0x2da43eb89cf0d4e 0x1a1432e89b501ce 0x61c4bc8b5d030e 0x96c4d38aa284cb) (w 0x16bc34c877100f2 0x14d65ae80a705d6 0x267c1f289710381 0x17cc4e78b8f0a9e)) (q (w 0x19745b48c310fae 0x1dc412d89a68e47 0x16bc1f28c530382 0xf965ae80a705d6) (w 0x61c17585af0e45 0x243c03b8925014e 0x255a2d7cb5d04ca 0x16bc391c8830f3e)))) (q (q (q (w 0x228c4b3893f106a 0x14d439145af830e 0x99448785af131a 0x61c4b3893f106a) (w 0x99603b89251146 0x181c49e8829057d 0xf946ed82350522 0x220c4878b5d014e)) (q (w 0x61c13283c7075e 0x2a42132c077124a 0x2d74053829f1826 0x2a6a1f2c26511ba) (w 0x29c5ae8251193a 0xf943f2826511ba 0xf9608e8ea884a3 0x23745ae80a704a2))) (q (q (w 0x32945ae425184ca 0x2e2a29ac26511ba 0x118447585d30a9e 0x19541a883910b5f) (w 0x273c128890f0d0a 0x23dc3338a070fae 0x1dc49285351846 0x61c13288dd16ba)) (q (w 0xa7c13288dd1826 0x13f203bc989014e 0x19346a0858108ba 0x20ac23740a78232) (w 0x18245b8418785d6 0x9966ad897a84a3 0x10fa1c8c3c51555 0xbfc48e821f0dce))))) (q (q (q (q (w 0xf2c4b58c1b05de 0x49c09f88ef11a2 0x258c26c859b175a 0x1f743ca87d5138e) (w 0x14d609286590cf6 0x275448383151671 0x27b43c880e70f4e 0x1dac2ba8a1510f6)) (q (w 0x27c429a89730642 0x19ec3ea87e11406 0x258c4af867509b2 0x149c28d852300ee) (w 0x49432c852d10b2 0x443d345359136 0x2092391c01b0032 0x1da3a8c09b0122))) (q (q (w 0x86403b46e98dd2 0x1b9e37380768433 0x1da371c6e300ed 0x15f403b45758aea) (w 0x85e10b80768afb 0x1da109c21300ed 0x15e403b45778aee 0x15ee2bd80768af3)) (q (w 0x1da2b9c57300ed 0x166c03b45b58b6a 0x16662cc80768b37 0x1da2cfc59f00ed) (w 0x16dc03b459d8b3a 0x133e26780768b6f 0x1da2dcc5b900ed 0x159c03b421f843e)))) (q (q (q (w 0x16ee2dd80768acf 0x1da2b4c56900ed 0x165c03b456b8ad6 0x83610680768b2f) (w 0x1da105c20b00ed 0x88403b4207840e 0x87610e80768443 0x1da2e3c5c700ed)) (q (w 0x170403b45bd8b7a 0x170e2e180768b83 0x1da2dfc5bf00ed 0x16a42c440778b8a) (w 0x168e2d485a28b13 0x88a2d2c5a90b49 0x16a42c342238b52 0x16a62d486ea8b0f))) (q (q (w 0x2d6a2e2c6a11cdd 0x24c3b446eb8aea 0x1dbe32e8e2a8ed3 0x33e2314c66b0c51) (w 0xa7c3d647718b06 0x676335819c8f07 0x2e0a3cfc47f1a69 0x1a2c0e747718ee2)) (q (w 0xb4e34582d2839f 0x37a2288c66b0a21 0x19ac11647ad8782 0x1f962cd8bc0845b) (w 0x38f2414c2ff1135 0x306c3e187c70c6e 0x1f1e331896b1052 0x14b44af896110b1))))))) (q (q (q (q (q (q (w 0x1f0c17c88b90a46 0x14d446a88ef0cd6 0x1a2c44d896b129e 0xbe433187c2906b) (w 0x20d41918bf11172 0x235444d896b0d16 0x21623e1c94f0a6a 0x1e9c51988358a5a)) (q (w 0x1f0c483877304ba 0x253c29a88d5146e 0x1f0c1bc88348f87 0x24744a7853511aa) (w 0x148c4af47c38f8e 0x1b8a41ac94f0f8f 0x253c3e189730a4e 0x15b4302872290f7))) (q (q (w 0x21ec6e286b50d6e 0x1f0c4b9868d106a 0x21ee296894e906b 0x1aea441c59b0f39) (w 0x3042de489b8af2 0x2a7c1f340c18b82 0xf044e389cf0db6 0x31fc3ea87d70d2a)) (q (w 0x15dc3338b6d0e46 0x23bc2a785730ace 0x216408a813f14fa 0x22c044808710f6) (w 0x195423a847308da 0x2774093883512de 0x253a43dc67109b2 0x21ec46a85358a6a)))) (q (q (q (w 0x1fe45068ab690f7 0x25cc33f86630d82 0x195425b84b910f6 0x15225bc83512de) (w 0x19b225cc7f9141a 0x170403b81710ae6 0x3542336c21f022a 0x159c3d38723064e)) (q (w 0x13dc08e81090ae6 0xde4336472389f6 0x23544a7852d10b2 0x12de25b891d0a6a) (w 0x12dc4b1851b129d 0x19b63e18972896f 0x1f743ca88291835 0x199444189728f4f))) (q (q (w 0x22c04480870cc6 0x1f0e23a847308da 0x20d44b784b90641 0xc842cd89728643) (w 0x224043851b0f3a 0x11d4239846d0116 0xc8625b894f0f86 0x1bb225bc21f02d5)) (q (w 0x20d419087c38d7a 0x25ac3d3891c8ff3 0x20d44b786550cf6 0x13646a88bf28f4f) (w 0x23bc26c83230e46 0x1e9c33286670f3a 0x1fe44b9853511aa 0x11b40458089010e))))) (q (q (q (q (w 0x19b2043c47508e6 0x21e19080870dce 0x1f1c0438527129d 0x166c2de4087929e) (w 0x2fc14380a08113 0x152c0c9408b97de 0xb1403a830c817f 0xc3637b828f05ba)) (q (w 0x6bc163808b0589 0x15242a586528117 0xc862a18544835f 0x6f2236c10d1899) (w 0x290403e8bef0326 0x20ea239c2eb0036 0x1d4126447592ca 0x4429187ae8a6b))) (q (q (w 0x1a3c2a1c0190036 0x6c12f45458d22 0x91c66a839484bf 0x182c60b454b85f2) (w 0x1eba336c68f0d22 0x33bc33685d3007a 0x27aa336c68f0d22 0x1a4400c87238afe)) (q (w 0x1c8c00d479d8d1e 0x1a3c348879d0cda 0x13f42bf8c168cdb 0x1a44677864d0cda) (w 0x15d44f5466d8d1e 0x5ba336c66d0a4e 0x2f5400c801b0022 0x11f23cec60b0e47)))) (q (q (q (w 0x14a3d3c2550212 0x1a3c00c801b0022 0x2e9a029c9bb0d22 0x193c1a547c793f2) (w 0x2a5435787768ff3 0x25dc17f88f310fe 0x146c4bd8375021a 0x198c3268c631bf2)) (q (w 0x24844a9890b1376 0x1fe4349866d0582 0x14c30585d3094a 0x163c5fa85be9053) (w 0xdd40b18b250d8a 0x58e3318525160a 0x31341ba86af11cd 0x145c0b188ff1246))) (q (q (w 0x195c33d87d51406 0x1fe435d82c11052 0x1a34349867d0c9a 0x174c24e84a50cc6) (w 0x26ec33680530c16 0x20a4336889e9053 0x19f40b18892906b 0x1274336868d0d26)) (q (w 0x19ec3ea8a031052 0x129435d88350cae 0x1fe4029860b0ba6 0x1fe416089bb0cc6) (w 0x129451641638cda 0x58c029860b0ba6 0x31244e28ab680a7 0x2364485889f12f6)))))) (q (q (q (q (q (w 0x1a4c0b1cb7313f2 0x19b402989bb0ff3 0x32d2414c66d0812 0x119c6cb813d1c62) (w 0x19462685dd1ae6 0x10dc2198a8515ea 0xb1c1628833060e 0x1a4c323864f0d76)) (q (w 0x14c5b9868d0d1e 0x129457e88290cda 0x20d630585d308be 0x5c242cc06502e1) (w 0x10cc62688590176 0x396c57440bb886e 0x243457788be90b3 0x2e7433488591142))) (q (q (w 0x31d2334c4390796 0x2244438890d0262 0x22d46df835d1876 0x143423385dd04c2) (w 0xddc0b08ae31a6e 0x313406281c10cd2 0x2442d280a3067a 0x3cc4224131810e)) (q (w 0x1da44a88d4710fe 0x39c04986270262 0x242c07c887081e7 0x18a430a82ec8263) (w 0x84469b813107c2 0x10bc51e89c3126a 0x3220b0ca030cc6 0x1fcc1f0828317b6)))) (q (q (q (w 0x2b8c69b81cf045a 0x7040a789350262 0x2ec0798161189a 0x300c4f8833d004e) (w 0x1f844e384251406 0x1aec374867b0faa 0x19f4323864d0c9e 0x1a34348868f0d26)) (q (w 0x14c5b989bb0cc6 0x127457e88290cda 0x182c2e9845f094a 0x10d205dc0e7106a) (w 0x35e40df81c115e2 0x2ec18a8d970262 0x1a4c323864f01ce 0x2bf4414866d0d22))) (q (q (w 0x2ee30585d3094a 0x32d418a8b9f1215 0x14c5b986930176 0x2bbc5fd40bb8cda) (w 0x2e5c55b87e113e2 0x2ef434986910d1e 0x4422785d30c1a 0x1a3c05d80190036)) (q (w 0x14c5b989bb0d22 0x18345de40bb8cda 0x2e5c22783ab0ba6 0x1a4c00c801b0022) (w 0x31b2064c6910d1e 0x31342ee8467027a 0x10dc2198a8515ea 0xb1c1628833060e))))) (q (q (q (q (w 0x147c48240f38c8e 0x147c45b41319216 0x4c41d58161917a 0x129435d86e901e6) (w 0x3243058afd0ba6 0x1a3434786930176 0x236205dc8290cda 0x14c05d80c985ea)) (q (w 0x7ac2e340538cda 0x3ce2e680528177 0x226a098c52d10b9 0x26a44d242ed8dd2) (w 0x133e26785c6893b 0x19b462e852105d9 0x151407b42ed85da 0xbb433686910d1e))) (q (q (w 0x21c1f540f381e6 0x4a6043812885db 0x1bf21f5c0871265 0x21c586451f810e) (w 0x19a604387048a8b 0x2c8a046c0870119 0x21c38146fd810e 0x1c1604387968e07)) (q (w 0x1bea3b4c0870f31 0x21c23c46fb810e 0x1596043856488f3 0x30ea3cbc087143d) (w 0x21c5f14799810e 0x1c8604387209053 0x341a41ac0871989 0x21c68e4859810e)))) (q (q (q (w 0x220e0438d1090f7 0x362244dc0871a09 0x21c5d048a3810e 0x23560438caa9173) (w 0x38220eec08703b9 0x21c13a48dd810e 0x23be043893884eb 0x11a3fdc0870ff5)) (q (w 0x21c3004047810e 0x2be04380ae8c03 0x26e247bc08718b1 0x21c2fb4907810e) (w 0x276043809c8bef 0x1eb2120c0870481 0x21c3d047ad810e 0x243e0438e028f43))) (q (q (w 0x9220bac08702e9 0x21c6404249810e 0x1ca60438728923b 0x39f2492c0871531) (w 0x21c0954933810e 0x124604384908257 0x8c20bdc08702f5 0x21c6ae4231810e)) (q (w 0x24fe0438c369273 0x2523c4c0870f11 0x21c00a4095810e 0x1f3604387cc802b) (w 0x155a274c08709d1 0x21c4304557810e 0x21e0438dca90c3 0x1fe64dd866d0ff1))))))))) (q (q (q (q (q (q (q (q (w 0x25dc71a86af11e5 0x2c143bb851b0202 0x254c45e852d184e 0x193433189f91216) (w 0x96433689bb0d26 0x227a3fcc7f900a6 0x11f433687f913f2 0x1a444dd80f30e46)) (q (w 0x19b415947f98d1e 0xace3fc80f31236 0x1f8446c8e0d1215 0x1024331867b13f2) (w 0x19b4349825d16e6 0x26ec0798053047e 0x227c48f88bc8ff3 0x247e4fc88d91216))) (q (q (w 0x224c24ec49d15dd 0x247c47f88b1119a 0xacc12a825316e6 0x26ec34980f30ff2) (w 0x147a029c0530cda 0x397442e40f38df2 0x19b60bd8c888567 0x1fe649b837511e6)) (q (w 0xa7c159890b192a 0x360a159c85d021a 0x25fc45c83230146 0x2b3461383d111e6) (w 0x26f467d8d69181e 0x20b432a86a70fe2 0x1fe434283bf05ee 0x1fe646c897d10ba)))) (q (q (q (w 0x247e2bb8d9310b9 0xefc1a8823f1265 0x2174086819505ee 0xacc45e4933864a) (w 0x23cc33389330567 0x25f442e891f06ea 0xaca48fc5770afa 0x25f42a781950ff2)) (q (w 0xace2bb88d90afa 0x2364159891f1215 0x6ac62242b38aee 0x1fe628e89768357) (w 0xdfc12a81c70102 0x1064418834d06a2 0x3dc0d58325029e 0x17ec50e408190ba))) (q (q (w 0x1ad44be897b123f 0x2484028842912fe 0x22f41a6854f0102 0x60465e8a1b1626) (w 0x6ac1a882551006 0x3dc34d83251062 0x194c06f81688103 0x161c20a86b50da2)) (q (w 0x12ac15980b50122 0x393450c8921036e 0xb94040814f1466 0x60465e839f1436) (w 0xd4412a889f1006 0x1a6c0d588311626 0x20646c80f7064a 0xace62e8c470565))))) (q (q (q (q (w 0x23cc28e8e4d10b9 0x2acc28b8a0911b2 0x11a1a6c7630fba 0x9f41558633092a) (w 0xd3438487590f2a 0xa84607841d07a2 0x1332023c2f7074a 0x146c28c806d0e2a)) (q (w 0x18cc0528021092a 0x1d243ca82ab04fa 0x1de43bd877d0eae 0x8617b83a5008e) (w 0x11e46c8b73178d 0x1e82036c2ff0845 0x370c316849105b2 0x1f5c3ee89cf0f2a))) (q (q (w 0xefc21181c90bf6 0xd363c28544814b 0x105618d83e11c39 0x14c5f68e930031) (w 0x12ae3388dd4892b 0x152a1cec3230739 0x15455744cd81de 0x151c2d2454b829e)) (q (w 0x1c565878a068da3 0x1e1608a837902d5 0x494471811507c5 0x148c4c3897f140e) (w 0x152c433895d0a36 0x2444c549338e2a 0x1a6c34e80f6929f 0x25862b480f692bf)))) (q (q (q (w 0x258e2b485790e45 0x1bfe34e81850dfd 0x6ec0e081811651 0x320c401496585d6) (w 0xc9462286ff1aea 0x17246dc496785d6 0x25922e4c479120e 0x1a643ff4965952e)) (q (w 0x734065841092d7 0x18042f28389070a 0x1b6a065c0270486 0x2d220e6c6710b36) (w 0x86421f4389935e 0x2c6c51b88028823 0x17961928379146a 0x242c479817b16d9))) (q (q (w 0x180649b83250646 0x1b8c35b8dc512c1 0xca458949618d1a 0x182417282c292df) (w 0xc8c07b840d102e 0x15c42c281d9036e 0x200c14e80791906 0x11b420c87f512de)) (q (w 0x37b41d488d912fa 0x18640ecc4191216 0x10362c280f6853b 0x11b65ca89e90ae2) (w 0xbac1998e7f1005 0x368c20681bc92df 0xa7c0d884b0881b 0x79c69d41b18d26)))))) (q (q (q (q (q (w 0x1f440180a110ee 0x103403c81b500ea 0xe7c23682890362 0x37d4349896f172a) (w 0xbac14e88d90776 0xdfa0d8c41903b2 0x137c3fc41d98832 0x3dc0ec8363168e)) (q (w 0xd2c08684ad10ba 0x3c11b876d082e 0xc941cf82e50532 0x25f434983b711b2) (w 0x22f41d2890b077e 0x20435c41e78362 0xa76240848b1436 0xedc46c832503ce))) (q (q (w 0x242c1df897d0d26 0x79e0d888bd074a 0x1a4c0f380b7100d 0x236419283bf12fa) (w 0x22f41d2890b076e 0xa744be41e78362 0x7642018bf4853b 0x3c11b86b70696)) (q (w 0x286410b829d0532 0x25f41cf80930832 0x6ac0de400f91b2 0x236400781b7081a) (w 0x22f41df83b712fa 0x2c4a007c1e70362 0x704101819301c2 0x11fc086807d037e)))) (q (q (q (w 0x3c4038da281c3 0x6146ce869d03ce 0x6ae3318e86801f 0x28c20d8c3d902a5) (w 0x35451041d99376 0x25ea0f3c6191c4e 0x20b449b8a07127e 0x182407b429d8cce)) (q (w 0x10364be86b51b8a 0x1a6419281e70735 0x1a4c206446d8daa 0x10c42a5440d92fa) (w 0x2fc44bf837910ba 0x19ac1e5858f064a 0x1444bf83ed11e6 0x14ec22b443183ce))) (q (q (w 0x1fe222bc97d081a 0xde4419885d0b3a 0x115c2188a59087e 0x83411080a0895b) (w 0xe5c14484ad041b 0x8860f384570862 0x76c52c83791479 0xe6c34e82210b4a)) (q (w 0xc9402884570862 0xdd451e405183ce 0x280c5a983d911e6 0x248402a86630faa) (w 0x8862c7897f1aa6 0x254a218cc4516f9 0x1eac2d9897b098e 0x1b340fb855b0efe))))) (q (q (q (q (w 0xf2c409843110fe 0x1a641cf887d051a 0x24842c783250442 0x1622256c1e700a2) (w 0x12c622b86a10c32 0x305440181011c4d 0x12b425889670446 0x1a64192839f051a)) (q (w 0x1440f384570442 0x88e3318b528443 0x2de05b825911ad 0x21f440380f7102e) (w 0x79c5ca86990b32 0x88a256c221064a 0x163c256897f17f2 0x259c43f83c103d6))) (q (q (w 0x14449082210b6e 0x1f6c05b44ad88ae 0xe5c4af82890142 0x76c25683cb0736) (w 0x280205bc1e7064a 0x21741e082ef137a 0x27d443f82c70fc2 0x18643078afd00aa)) (q (w 0x25fc1ec88f304b2 0xf2c1cd869912be 0x88a256c921064a 0x115c256897f0972) (w 0x88e2c781e700a2 0x115c49086550539 0x11b464d88f300a2 0x21f4409843110fe)))) (q (q (q (w 0xc94110859914ea 0x79c05b82230d32 0x23cc49f8b6c80a3 0x24dc1f984031242) (w 0x21fc05bc655105a 0x1af40ec861912fa 0x1460288baf12f6 0x1e820f3c3c11615)) (q (w 0x26f44e783db07ba 0x19543f087d708e2 0x21fc4bd80550782 0x25fc41689370c32) (w 0x1a44518405180a2 0x146028897d081a 0x248462583790411 0xdcc23a405180a2))) (q (q (w 0x44413688028413 0xdd457480b90202 0xae422142218646 0x88e1bc873d0422) (w 0x28dc52a8a331005 0x21fc1118c4c853b 0x26c41d483b51242 0x14448586850cce)) (q (w 0xf2c34b8be88447 0xdbc4bf87c50cee 0x26f449b8a0f05fe 0x1a141d486a50fe2) (w 0x248444f82b98caa 0x3dc11188f31872 0x964307860712f6 0x25f2111c0511216))))))) (q (q (q (q (q (q (w 0x1ad2111c2230c1a 0x10c6111840d80a6 0x199442e822112ed 0x2db44798a07191a) (w 0x1fc44de889f0caa 0xed435287ed141a 0x25f4342865512f6 0x115e028890b0862)) (q (w 0x11b633d866711e5 0x230447944ad86e6 0x24842568e170963 0x1a943f68a0d08ae) (w 0x1444858685076a 0x115e218897d0caa 0x88451e857b0111 0x26c44bf866512ee))) (q (q (w 0x82449083a91862 0x25f4028890b0d0a 0x22622b887f0862 0x1a8c2a780e11899) (w 0x1a1433d87d7139e 0x23cc33386551216 0x14422b887f0112 0x2c0a044c43112fa)) (q (w 0x96457b40e1821a 0x1f743ca863305de 0x82447986670cf6 0x25ec218897d0caa) (w 0x82604484c30446 0x2c9c22bc2ff113d 0x1a1410489210752 0x25f432a80511216)))) (q (q (q (w 0x224261897b0862 0xb0c172843a8413 0x115c49084ad13ae 0x2c9c3f682ef141a) (w 0x82443f83b50d4a 0x25ec04484c30946 0x242c34282230902 0x10c44be865500a2)) (q (w 0x12b45b684b08113 0x826218897d0caa 0x313439e82b701c1 0x88e160844281c3) (w 0x864108852b10b9 0x1a8c2a780e10446 0x273c35283b510fe 0x1a1432a82090fae))) (q (q (w 0x144485843112fa 0xf2c5aa80f681c3 0x25fc44f836f0572 0x25ec5b688f30356) (w 0x1fc43f689bd141a 0x38449083a90d4a 0x25f434286550112 0x226028890b0862)) (q (w 0xa72070c59b0a11 0x2484631885d06f2 0x24dc028890b0cda 0x8262c885d28357) (w 0x330a0d5c1ab11e5 0xc842de422387a2 0xa7619180f70a7e 0x119c050826f1cb1))))) (q (q (q (q (w 0x12942de859b0b3e 0x102c5aa8897053a 0x12942c5429d8cee 0x25dc2cd8d3f0182) (w 0x25fc293829d0a36 0x254c12c85d3141e 0x1a8404485f3126e 0x242c0d583230caa)) (q (w 0x11fc239405180a2 0x118c186808b0566 0x174c1638c45113e 0x8244188b13096a) (w 0xcdc490805104b2 0x6ac19180890be6 0x1460d58323095e 0x17cc028840d12f9))) (q (q (w 0x5e448340518112 0x15e4359408982ee 0x15a42bc80f68117 0x6ae126839882ef) (w 0x3112104c5f71b29 0x200a14ecc23146e 0x325a15bca351756 0xae634283b30caa)) (q (w 0x294215bca37056d 0x2db4333893f0922 0xdd449088f3077e 0x1954416893706f2) (w 0xa761b9829c8583 0x1ada186c48b12c1 0x35ec07b432180a6 0x14c19085790ad2)))) (q (q (q (w 0xf24356443198ba 0x198c218897d0bf6 0x25ec43f8051117a 0x242c05b81cc8863) (w 0x17ec4d882db0cfa 0x199c4bd8051117a 0x2de02888bd0792 0x3dc045c60b0115)) (q (w 0x14c18686d70c3e 0x21fc47980b712fa 0x10c44bf866f0b36 0x25da05bc22118ba) (w 0x254c05b82218a36 0x1ada05bc9530262 0xc360ca80530dd6 0x227c270802112ed))) (q (q (w 0xd3c485823f13ca 0x180416086531b26 0x17ec0ca892104ca 0x43432a897b117a) (w 0xb061bc82b68043 0x144296885d0042 0x317405b830d12fa 0x85c05040218cde)) (q (w 0x860108952842f 0xb6c48585e50261 0x10c62fd829d11e6 0x10c449083bf1861) (w 0x25f44bd88bd0bf6 0x14462e80b7061a 0x86010897f12a6 0x227a14ec29d08d9)))))) (q (q (q (q (q (w 0x283414e89210566 0x2044858e110fda 0x22f419b857b0ad6 0x2064be865512f6) (w 0x26f444f80bb1ad1 0x2c9c35284c30fe2 0x17ec4908265077e 0x25f432a897b117a)) (q (w 0xc3404080210cfa 0x1460288c5d016e 0x840288e131899 0x29467d4021816e) (w 0x195450387e1137a 0x2061e6801480a3 0x8bc47b80270df1 0x2acc59f80e90592))) (q (q (w 0x27c41c2841d083e 0x1f543f08425137a 0x22e205bc3a3062a 0x31e40668b450462) (w 0x20b449b851f1b22 0x2ee0108b7311b2 0x1d1c117c71b13cd 0x301c3428d03019a)) (q (w 0x1f9c0548b450e4a 0x294441689370176 0x273c3a687d5008e 0x3a441508c0f0fae) (w 0x26f420e83d1062a 0x90c12582ff0746 0x19ec3f089f11566 0x227c0928b7312f6)))) (q (q (q (w 0x2162023c02111b2 0x92c121804703f2 0x303c20e8ab307a2 0x19ec3f089bd13e2) (w 0x25fc44f82ff14a2 0x24dc1d1897b02c6 0x242c46c8125105a 0x9f2023c02116e6)) (q (w 0x242a02cc30100b2 0xea443f88bd0c32 0x1ed205dc3c1077e 0x1aca0fcc32d065e) (w 0x31a4580429d8aea 0x103c5fa85748567 0x48c4bf42c99676 0x368c2b7830d9326))) (q (q (w 0x16042c2830c87a3 0x45c47183d11aae 0xbac49581b70bc6 0x1ed445d8d56861b) (w 0xc341c78181030a 0xfbc4a883f11066 0xbac495824d00ea 0xf463038a42871f)) (q (w 0x355a1f7c1251679 0x1e414887b51d5a 0xbac57b82c7057e 0x10c620c830c87e3) (w 0xbac0c081a90f69 0xab44b884308353 0x6140d48d56855b 0xe5c15882ac8353))))) (q (q (q (q (w 0xab620c838f0352 0xfc41cb82af0619 0x1064156878b049a 0xc32156c1a9147e) (w 0x6a451f8419036a 0x273429a81b6836b 0x355c29e853b036a 0x6a451f82ad0952)) (q (w 0x60465389a68353 0xbac6c58a3f034e 0x31405041b58352 0xc416382890942) (w 0x5fc3da803d1176 0xbac03e81bd0302 0x1e441b8b068063 0x1a740c285e300ea))) (q (q (w 0x6d40d280311aae 0xf42018c1a9133e 0x122c74087b500f2 0xc617580310902) (w 0xafc2e983071015 0x69614886070de2 0x6a632a83c71a61 0x2f3c08b8c7b0f69)) (q (w 0x3c45234117946e 0xca465841b58496 0x24540188888855b 0x1a841d783c71212) (w 0x23246d6886e861b 0x1edc12b8e1a871f 0x28221e8c7d91426 0xf6423843f194a6)))) (q (q (q (w 0xc9426582c08863 0x11ce6f7885c88db 0x93a248c325163d 0x93e42788450bfe) (w 0x227a250c2eb12c9 0x267c48844a3848e 0x9f2256c8851186 0x2b7c11e44af8046)) (q (w 0x12d62ba89ec8963 0x1d7a151c1030545 0x1bfc6ba44b98cb2 0x293229ac01d046a) (w 0x204c2028407041e 0x14f634c80ff197a 0x20632c83a30101 0x41c12781190131))) (q (q (w 0x160c60f81d1021e 0xbac34986a113ee 0xf5c46a87fa8133 0x19ec00a87e107aa) (w 0x229432c866718f2 0x12e44a18839110a 0x2f459a41d18672 0x183c1b68b1515ee)) (q (w 0x10c6a486f10022 0x14d21b6c46100f2 0x744175836d14e2 0x8fc07388c30832) (w 0x744040891083a3 0x263a0e8c9431072 0xeec48888850132 0xcf455980998772)))))))) (q (q (q (q (q (q (w 0x12e446183130cb2 0xcfc59f809887ab 0xc4c32c83d503a2 0x25ea04cc4b91186) (w 0x26604c81d196de 0x31021eac4d10b79 0x367225cc5790ad2 0xacc12445358806)) (q (w 0x1f843eb89f1139e 0x66c5c888d48493 0x39cc1238e7b18f2 0x20e44528c091c66) (w 0x1d6c4f889bd1286 0xace26e84528337 0x94c0d482a31665 0x6a65b7897b047e))) (q (q (w 0x87610e820b0141 0x14fe32c8b650131 0x2294604819b0129 0x1626129874a8337) (w 0x1cb400e8cef1282 0x43c1c589ed09fe 0x6a42e9458b8aee 0x20e463c83eb0be6)) (q (w 0x6a61dd86591286 0x13bc22985890605 0x2504642865309ba 0x19cc0d4845b08c2) (w 0x162c44282751322 0x14fc47c819b1186 0x1f843eb89f1139e 0x20e40a788a50cf6)))) (q (q (q (w 0x25ec32c81251286 0x218a0cdc3bb16de 0x66e0cd81a994ba 0x38626c867101c1) (w 0x2fd20cdcce30335 0x27dc1958c430a6a 0x244447c8dd70d26 0xedc1d188850132)) (q (w 0x2dbc4bd84190772 0x3ca1f5c19b131e 0xc5c18c802305aa 0x39ec13e827703e2) (w 0x39cc7488db7048e 0x20e44528c091a1a 0x26f41f586591286 0x2c243f0874d13e2))) (q (q (w 0x103c5dc8a3a81e7 0x22943fd82231222 0x66461783cb059a 0x23e44fb888503ee) (w 0x3cc4618099097e 0x14c58487e1137a 0x19644a1883907d6 0x66c4c78b6f12f6)) (q (w 0x15d40298c0c8133 0x25ec0cd898f0132 0x23e2079c8c316de 0x29c43298677009e) (w 0x136c174879101ce 0x2642ba8659183e 0x3cc1db8b6f12f6 0x6660cd898f0d26))))) (q (q (q (q (w 0xa8a166c51b12b1 0x136427c86931422 0xb344c181a90aea 0x24445b7897b11f2) (w 0xa8e04c819b131e 0xa8c1f5c3d90029 0x1a4c0cc829d183a 0x19644a188391222)) (q (w 0x25ec0cd898f0132 0x66607983b716de 0x15d432c822514f9 0x3cc1db819b131e) (w 0x2dbc4bd8199062a 0xb344c140f38132 0xddc0a640f381e6 0x5c40b489ed14fa))) (q (q (w 0x13fc44b8091017a 0x13e32c804e8333 0x1f8a01fc03f1281 0x168a0cdc97d0226) (w 0xa0c0ba42258a76 0xa8e10f817082eb 0x30ca166c3f715d9 0x2cfa1fbc68b07a6)) (q (w 0x196420d83f7032e 0x27c44de87d5084a 0xb4c05741978fc2 0x280c4de81dd0d8a) (w 0x198c3ea87e1084a 0xc541e9868b0cb2 0x2ae2be80aa815f 0x200a0eec781083d)))) (q (q (q (w 0x145c4c343f79516 0x27d412a82cb07c6 0xc8c08a8dea8597 0x25a41b3441b86ea) (w 0xdd413b826103d2 0x26f417b8c770796 0x107e49987e10e9a 0x8fc20f8259118d)) (q (w 0x15d41b084fe883f 0x107c4c98519096a 0x2e41a789870836 0x22a4165897f022a) (w 0x62165c3750646 0x1ada1a7c60b0c0a 0x6bc2a6441b8dc6 0x12fe0e7851e883f))) (q (q (w 0x13e229ac5ef0ca5 0x5d229fc791185a 0x5d603480670636 0x162610985770b81) (w 0x162e55b89331325 0x21244328e851095 0x2b122c8c37706e6 0x181475a45b38ada)) (q (w 0x16f62c1846e8b6f 0x13e427b803f0ca5 0x21222f2c6770bc7 0x1ec472981130a56) (w 0x15b45de8cd1065e 0x19dc2f285750afe 0x19dc3a245e59422 0x17de12a8c928bdf)))))) (q (q (q (q (q (w 0x45405c851b117d 0x22f4455832306ea 0x21222ffc8b71762 0x17fe45b85ff0a5a) (w 0x216c300c60513ed 0x180634d86008d5b 0x182366c6790ca5 0x38945b046d58a4e)) (q (w 0x1f04030890f1682 0x36440ab80eb0e1e 0x2f1c28f87030496 0x1e544f88c0f1566) (w 0x2a41b781c90fba 0x19ec3f089bd00da 0x222c61e8659024a 0x202445988b10bfe))) (q (q (w 0xb6423486308de3 0x1bc417687dd0f2a 0x2a40e483551012 0x30f44de836f00da) (w 0x22c4092867b0fc2 0x22dc2ff888b0cb2 0x178435f84ba88d3 0x1c0668b4116c2)) (q (w 0x7fc4f980fd00c2 0x1bd439b802302ae 0x19a4046870f0e4e 0x9d400082f31052) (w 0x22cc40480a908d2 0x1e544f887d5187a 0xdbc03681c90fba 0x222c33d87e1137a)))) (q (q (q (w 0x22c42ff8659024a 0x119c32485dc80c3 0x18c453e84f90c2a 0x24740fe80b10aee) (w 0x39c075886b04c2 0xc64634833f117a 0x1f743ca89f106aa 0xb5462a806d0392)) (q (w 0x30f43a6806104f6 0x19ec3f089bd06de 0x17fc32c81251116 0x22cc4048db11162) (w 0x9ec16a8c5506aa 0x9f412589bd06de 0x1f843a68c3d00c2 0x196445881250cf6))) (q (q (w 0x2162030c5ff1116 0x136c2f2408d98d6 0x7ec45e86eb1ba2 0x2c60298e930a4a) (w 0x4007810f0ee1 0x2ac2be88c71ba2 0x3e0298e930656 0x43c2c186ff1779)) (q (w 0x14c7498a7f0d5a 0x216c19b88b11b66 0x29fc195800f02c2 0x216c19b88b11b66) (w 0x2ef2007c5ff00c2 0x108435683cb1b3a 0x212439880b1117a 0x14c1958e93001e))))) (q (q (q (w 0xee442d8a7f1b66 0x19ec3f089bd00c2 0x19640928337187a 0x230c44588b10bfe) (w 0x27c45e2876e801f 0x340c2a240618fc2 0x2ae1e3855518f2 0x2da44d885f300c1)) (q (w 0x33bc058c685024a 0x3322066c3371ac6 0x3c06688c50dca 0x3f645e848108fe) (w 0x22da0b0c6e51b89 0xda42c881fb8a5a 0xfe444589491976 0x230c19584810ce6))) (w 0x3c07e88af02c2 0x1fb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69826572361793),(2,138546988621889),(4,34896852981154526327513319979335564975433746391046),(5,6004071144966787321511067671232553),(7,105565398597676),(8,128657491853445),(9,8154316667324569231517),(10,287222038788587850906158407686),(12,128657491853459),(13,128657491853475),(14,89070240825456),(16,140751716917332),(18,6678451021945131532360),(21,38388006981262587229356077),(22,126033652970105136648265733),(24,9371815286988483043454),(27,14020088508100792393788),(31,108314177724565),(34,13577312605486161723409),(35,1153038065322328129),(38,387348603703902224),(39,32989040254996),(40,2535593388460983907129252750139398),(41,2072827),(42,25233973373),(44,10920981420936351850501),(48,13909907988849589968949),(50,9664798852),(54,11806425149670160670752),(57,340316931007193313763440874919893052563589),(59,1153043564357484640),(63,14020088508101597700156),(64,2435262984144724336646),(67,8032775075259130361909189085249596),(68,2150123604822501335320604474130436),(69,1153060609606656096),(70,239480563460346820860504955452900480629422819234594820),(71,93091900318792670742028308),(74,8782521062515716226389001617244184),(75,93091900318792670742028313),(76,61579161247797),(78,20771581038269962315563616968313815046),(79,93091568002678666652000276),(80,11678236816),(82,4204126052124221736865888877753727688366202886),(83,9261224894537699205244),(85,517280375533252620425967817564484735836166),(86,11806425167262682415121),(87,62642445330811556716849713389496369158),(88,882774250468368437),(89,128451320029296518781566984),(91,62642344042557844802971479636636278790),(92,7932928714643803938964),(93,7822234707510518358077),(95,1130505771655848082),(96,1153043565162668128),(100,14228553780),(101,15768827500933592007162986362819335595056123453928662957727750),(102,70730204187233231103811637),(104,8117346601489736605829),(105,100066363891861),(112,1148536116775272544),(114,959367338092019865),(116,11363716799950764580883),(121,7516725301),(123,1053962173800874068),(126,631424985463259178038335021100),(139,1144015472569852030),(145,995364242830393397),(146,974901),(148,163424709612943488351884935172),(149,62642404869979614944917697846445318150),(152,116558433779785),(153,6288235307460345269194200354848786),(154,959369535638675603),(160,74356059178275094559613072),(161,117661972979867),(162,968374536876777616),(163,819742003801809042),(164,117658147291287),(165,963870386419859607),(166,963870386419851410),(168,89462023455653181838778389),(169,35061247124809994245414937),(170,83571407069208),(174,2398355981899217051668),(175,1896041834153803784),(177,954865387664564289),(178,53199119357137852752724021),(182,9335106463470901100640),(183,9334782164709875376193),(186,427415755685924352191426747748844711288838),(187,9335106465120100548692),(189,13909408017818669506615),(195,8117526763618988040349),(196,9335110946727214219397),(197,120409074008211),(200,500914421643799816345522471678986669981702),(203,13909417024467765731357),(204,66498779333138440609013908),(205,76168304069934186304077908),(206,15237582624162864029737),(208,11806425149670294986797),(209,135255903879334),(210,8670839012187520139420),(212,1245296),(213,9224241334399142281360),(215,135254628515995),(216,38387674710156541732233241),(218,93091568002678666383532037),(226,792376530320781445275872280607),(227,89070240825369),(229,1126035160867201187),(230,9445881521097653338208),(231,945881095376874730880709836831),(232,1736816),(233,124828453883730841331204163),(234,309517654397525855717827125280),(236,140754468315262),(238,4353954054690518302752),(239,9297983254902872915992),(243,11806479192865823236121),(244,100617461899397),(252,1144014922679615614),(253,11543085081),(259,88521357631584),(260,8276163990502249358653165312376877),(261,88521357598816),(262,106114550341728),(265,88521223381088),(267,783714856452989024),(268,106113677893728),(270,95668317397088),(271,106113677860960),(272,117661971939401),(273,11806353092076122890271),(274,1004424227301081185),(275,500914421684364635552825812526881172553734),(276,7859128216003466666008),(278,34896853230242714295130581202346624021084325978118),(279,8377645362256788207717954143797282),(280,68629103360654516874478400848651575349),(281,1134990673343651864),(282,8154420250116200046739),(284,99517815881782),(288,2150158270166174178968100162125830),(290,824256599753523363),(292,7646777940648486107484179518562310),(294,106115691405456),(295,64380908375745644525223960),(296,1148557008972505261),(303,8634058123377103962277),(306,954868685662224433),(307,869297544769232935),(308,1324087980348203042),(312,7859141725702904225925),(313,16912449621),(314,8782597830212435811964075500609542),(320,14020097521897922011165),(321,94905362591999278646140963),(334,9445872513899808071776),(336,11806208974139200823344),(337,7121271958905895845984),(342,1126035161202729107),(345,117112149655684),(347,954864288220258388),(348,4612194969169705672745),(349,138003474981051),(352,954869236022583380),(356,9372085517261051748525),(357,9371770247692332023873),(358,7121271975399778410649),(359,1333126515751460900),(361,945881095376874730880709836847),(365,563009331009085485),(369,12215214247),(372,139102919499924),(373,102815948365981),(374,311979932621640291905047756806),(376,11806479192865353621549),(377,11806488200064943906857),(378,12080291892),(382,11806208974137992650769),(385,70730277974230969640755346),(388,12886352044),(390,9371815253450156384309),(391,140204578537530),(400,17181941980),(410,619044377214654560521313239220),(413,1387141674136010772),(417,11806208973589176516653),(418,17247936584),(419,9335160502267443372164),(422,1463728159052103746),(423,139104127500435),(427,13909417057453584425019),(428,64382199755973277928030355),(431,9076667383459068944550),(432,108312969625746),(435,855785096552431766),(438,527420492074774995780810997893),(439,11806425149670295044137),(448,14020088508101261893661),(452,4612217506961602076701),(453,120960574496901),(455,828762390618603548),(456,93394131800751464595759149),(458,11363433064927097757716),(459,104466155389082),(462,137453047832757),(488,7859141737249118584860),(490,9445732885816537120864),(495,11437512782895236112425),(497,968374537346556052),(498,959369537115234437),(499,11437841578103627202582),(501,314471831262518398764924182534),(503,1396146124611698710),(504,5755676917961729507356),(507,64079857665635676354281556),(516,14228652096),(517,140200551833744),(518,17181941996),(519,139102986395821),(520,9445602264932790018144),(521,32988906012692),(522,777464732678227067134158413850),(523,139104060407995),(525,1148557009979408480),(527,75566940523918666772398258),(530,3383611),(531,25233899573),(533,38388006981253791136276509),(536,933445177628157964022645751863),(538,77682560577619534917410966),(546,89070240825411),(551,108312768168068),(552,109412279795844),(553,116009349562500),(555,954825249047191601),(556,1459212463857246212),(561,116561924366468),(562,12102532329817353256968),(563,1753287),(566,869297544567660628),(567,990909030104055965),(568,933445177628157964022645768252),(569,56523960527012504185045016),(570,9445602261634725027997),(572,1824016129241743426),(573,1139539363417989148),(574,112710814679172),(577,9298212976966775767068),(578,1053962173263577112),(579,120407396073604),(580,129203489095812),(582,1053963273715228876),(584,959369537316626585),(585,64381978345502597952192540),(586,1139531666634809491),(589,126941195970631135958433804),(590,4685995444718151245865),(592,544757697253868390576249053268),(593,954809304048050213),(595,138003005087931),(597,1148547112025866418),(598,66498041319215767084171292),(599,10920688686960572801029),(600,767580557132628961328695271477),(601,237708969987889299084955287558),(602,1139527813981954144),(603,7121271958906030162016),(604,1139539363417161824),(606,77380587633837530709147701),(607,539070746208556343841045088328585207480326),(608,10920981427534025793574),(613,959372835650158745),(614,34154847867463557793947673),(615,9445723870367992389728),(616,14027423888),(618,14499438098204019703812),(625,702630268661768220),(626,116561118240832),(628,37782068106719706889920518),(630,990909030104211618),(641,75566940483364826897465493),(645,1139528917520392349),(648,124829523920987902293008439),(649,140204578537635),(655,1783450743219552262),(664,314474553264303602226562580540),(666,74357608821868127157780643),(670,9408681745840482754707),(671,66498779337634893142360215),(673,128657491853397),(674,1783483732595408962),(677,206725232697369),(680,1126006022265561258),(681,9297974253752878801020),(682,14020088509750462349341),(683,69288544861289337321339671366255058950),(686,5111711971771849520910708813307957),(690,262472305979671137239836409884),(691,121510733455456),(692,139103053766752),(693,121510732996704),(697,121510330736736),(698,139103053717600),(699,121510330343520),(700,139103053652064),(701,121509793472608),(702,139103053258848),(707,9298154428528259072097),(708,9445732881965092380768),(709,206725233737844),(710,139652204839009),(713,115457101809206638856880159),(714,12913153249393756520478),(715,122610245099616),(716,140202699612256),(717,140202699579488),(718,122609976205408),(719,140202699120736),(721,1004422578033639521),(722,1144036915529629793),(723,1144036915530088606),(724,141304291885153),(725,117659287691308),(726,138552827412577),(727,7707843065949851959513765580324980),(728,9335043410326734405765),(729,139102919499972),(730,141302211256416),(731,1139541012483768364),(732,141302076940384),(733,141302076547168),(734,1139527817807282333),(735,999920077515260000),(736,1153043565162791008),(737,9445732885816805687392),(738,12080619637),(739,1153042464845856864),(740,37726371519693595086924354624347808387338218815492),(753,9224480043323683913911),(759,1058461373703839922),(763,815246101628207148),(768,1139539912636719261),(769,8117526754271327133829),(780,842272647731716180),(781,1067472971340554304),(782,1648386740300103726),(787,139654017663150),(788,1720444884026351671),(791,13577312605488510410769),(794,64987621946024666032447634),(797,1148524020133961891),(798,794664),(799,65969186560206413511421868445656096774),(801,8052879221495280078494403580338182),(802,170161456581016516640468544377673107284009),(822,562986241667588151),(836,38387674710155991842005017),(847,9408979008708549238941),(852,1711436585126035516),(853,828761849185075237),(855,124829523920987906051104823),(867,1108005918950777010),(868,12080390196),(870,1126018118436970674),(872,1144036911503073377),(873,12214607926),(874,9740317733277711540228),(878,1153061708313116862),(879,141304157175905),(881,141304359002208),(883,141304358510688),(884,141304224292960),(887,869295345544495252),(889,14020088508100255383581),(890,8052879218775196961843489800355846),(891,8670771450496058425507),(892,14647012050793696116740),(893,1806001730732261442),(894,1765436344710070278),(895,8117553783566880710804),(896,15089733908562725355524),(897,1841997538375368710),(898,1837526928123854914),(899,3449141),(900,3481897),(901,7971754532725210308949869229817860),(902,116560312934452),(903,3252489),(904,32989040255012),(906,206725233164413),(907,216061149208610),(908,1148548761762881719),(910,12214509622),(911,218260172464162),(912,51509978324425546537373823031492870148),(913,9335106463470297022591),(914,1703885825068828578298268649308164),(916,3568251272290714497189970348629874694804357126),(917,3252503),(918,120960977641620),(919,237713202851810119553489494034),(921,75566608338392007230980263),(922,10920981438528873611281),(927,1711436585125765173),(929,3252519),(930,1108014715043799218),(932,3449129),(934,3547433),(935,7464558159130790783854954009985072),(936,869297543829512349),(938,38388006873147058308923428),(939,3416365),(940,3481901),(941,3547437),(943,20737589303),(944,100065961246871),(946,100617461899292),(947,4612235504314728464413),(948,1769972933713297474),(949,1139527817807241369),(951,1387177408666705956),(952,9335038906725966258324),(953,102816686710948),(954,89070240825351),(960,21542912116),(961,76472417353963032892637212),(962,7859182269644892479638),(963,3252551),(964,8276163990503171812961436217868333),(966,3514697),(967,9335106465120168443968),(968,120960574963845),(969,115457101795695841719967806),(970,3481969),(971,262470491963644309505084358662),(972,14462819345579271913478),(974,9335119983066211680383),(975,66499000594976588248023172),(976,4237577169922017671572752252058418906726113286),(977,11806208975238712369193),(978,131403183644834),(979,7859236312840756437124),(982,517282369375246297799777173281673635405830),(983,89070240825416),(984,774708206148550700),(985,89070240825384),(986,1144003375592931454),(987,729668911339962396),(988,896319142197739652),(990,9335106465116342353948),(993,141304157175935),(995,116561118486613),(996,963859390498111574),(997,810737003167514676),(998,309510701930274863739333582854),(999,864780198695960640),(1000,819744202422255670),(1001,729666712316706840),(1004,101167217877155),(1009,1134996176338190460),(1010,9408807860375689306208),(1011,11806425149670160572433),(1012,1126004372998037667),(1013,1139532766214004890),(1017,1396185707433091094),(1018,99517413482644),(1019,1126002723462176941),(1020,117661971939353),(1023,9224214310602019152016),(1025,954852191243370580),(1031,140200686117008),(1033,140200551866512),(1037,106115691372688),(1038,9372081002112122069045),(1039,7121285486199130292377),(1040,8117526748223207784580),(1042,7121285481251126616208),(1043,1135012669683114037),(1044,14610393299268996825094),(1045,7859263339387799576733),(1047,8117526761969183522948),(1048,99517748977797),(1049,106114751766686),(1050,435579043897361967101744708191226041860102),(1051,120409074065540),(1053,9445602261634725028000),(1055,9224480020230516654212),(1057,959367887847719060),(1066,1053962173263609884),(1069,1135012670756855861),(1072,2535580994855011665048015061884934),(1083,65894279507321682803384404),(1085,163424709428498568361369796612),(1089,8032775075259351767879019085185084),(1099,14027366544),(1101,4237311748180376940142190052174125113941409798),(1102,968391031027638427),(1105,8032626513990053603891803133820934),(1114,1396149973036736550),(1116,237698391407338813264566026246),(1128,1396149973036736534),(1130,14610114065644726231046),(1134,15089873537195483340806),(1141,990909029164671124),(1143,6491133682618564365657779818700806),(1144,56220954281838906400981132),(1146,117659958779958),(1147,14610114065644726198278),(1153,6899798442230055862412),(1155,262470491963644302907209203716),(1159,29016544167688114276597769),(1164,138003005153428),(1166,1992455546986249306128),(1167,572025879736844333),(1170,517249969057436202079216338123522926837766),(1175,130306759041187),(1176,9298023804337721360437),(1177,206725232705661),(1178,869295345343078544),(1180,71946412544130862946745009702567116824),(1182,129204227448978),(1183,7646777940649519125155056166608902),(1184,108314177724548),(1186,1148524020402372778),(1188,140200283398314),(1190,869295344202227862),(1191,828762947488833689),(1195,27918311477),(1199,1130520068394278996),(1201,9335106465118758625376),(1205,9408681751339114668176),(1206,140203504746662),(1210,51180429973374496425640058104108621844),(1226,64986884076261718724296848),(1227,11806425149670093676589),(1228,1753185),(1229,9445602263284059578525),(1230,9335110950025413558412),(1231,8117436689976502100125),(1232,8117526774613701574788),(1233,117660629770304),(1236,3416373),(1237,3088693),(1238,3121529),(1240,563017031550337084),(1241,14020088509751603200059),(1242,1387177408666705940),(1243,9297888682611179692156),(1245,16980598910),(1246,3547457),(1247,11363716799950899027988),(1248,14362091560),(1249,106114550341785),(1251,3383607),(1252,1148535015250239645),(1253,1126035161471213715),(1255,3416445),(1256,3121473),(1257,140754468831419),(1258,1139545959749345443),(1260,1711436584052023349),(1261,563000534916046868),(1262,1148539965200285846),(1263,631415917855529282220636446868),(1264,93091568025196665124528169),(1265,14020520860264573075564),(1266,116010624786578),(1267,124826092412252981700476978),(1270,120960574496915),(1271,1108007568553976006),(1272,3547445),(1275,1139548160517644445),(1276,116556756066369),(1277,1135009372758876221),(1278,1108003720128938134),(1279,4612222000113721409565),(1281,3383679),(1282,1753240),(1283,25233956982),(1284,25234210844),(1285,137453383622834),(1286,3449209),(1287,4686036008451751551035),(1288,137453047832739),(1289,117110337872019),(1292,95668317429913),(1294,69827377856604),(1297,93699683926294667008131127),(1298,1157564200911634496),(1299,837758600931737658),(1300,8043699254927503499411),(1301,1126020867551830197),(1303,118779396986073865080848388),(1304,140754468946093),(1305,106115020038291),(1306,101167217713299),(1307,12349513891),(1308,986394433817075869),(1314,9445881521099196866743),(1316,1387138925356941332),(1317,7859263330040407040132),(1318,463042169349179571497212215443),(1319,14020088509750529458235),(1320,4353954054690383986720),(1322,869294245495906437),(1323,9334975827192111595653),(1324,9445602263284059578528),(1325,9334921798841735159961),(1327,30240126828564),(1328,20737605748),(1329,1703885830812074789711195846787076),(1330,10201341976),(1331,1135006073687121981),(1332,138552693137461),(1333,968378385771700377),(1334,9298023787845046935576),(1336,102816350765168),(1337,4612235522460361334829),(1338,9224353924389826568355),(1339,28253855797),(1340,64079820677573586363383892),(1341,138001259675772),(1342,120960709206164),(1343,837768498280669245),(1344,1139528917520195737),(1345,56523849801496671216459831),(1347,1153061708111552695),(1348,1135006066506440744),(1349,101167352012950),(1350,7121258453055151710320),(1351,65969186560212156130457498613480308742),(1353,1245281),(1354,11806208973589176516637),(1355,729669461565677652),(1358,11437733491712570310678),(1359,1711436584052031539),(1360,4353954051391379316777),(1362,11363577188362316259333),(1363,94905362591999278646181930),(1364,990910129817165977),(1366,14020097521899197530172),(1367,17046896766),(1368,11363716802699946532900),(1369,1387144423317872676),(1370,10469777436),(1371,25233973364),(1372,120960574963917),(1373,10469679132),(1374,10469695516),(1375,14362574876),(1376,1139531116543770772),(1377,117112082473093),(1379,11806488200064943972400),(1380,93095995856298540026732594),(1381,9298001284697095700604),(1383,12215058486),(1384,96718677764131257546350633),(1385,1062971022390223012),(1386,869297544567750809),(1387,626468993512364701227351769234),(1388,8191345281055680061597),(1389,11363757328498919055396),(1390,1126006022265561242),(1392,14362771575),(1393,1396215947962236935),(1394,911225422852347120575190532112),(1397,93091568025199963860738089),(1399,11363716799401008930857),(1400,119859250946199),(1401,7859200273597773004828),(1404,117111747092643),(1405,17046683745),(1407,17046683733),(1411,9224241334399142150288),(1416,11806488200064876650521),(1417,99517749108884),(1419,122608030015634),(1420,8458527440169994451042330869145650),(1421,99517748945029),(1423,959367887847833753),(1424,139648178307169),(1429,1736801),(1430,117111143162004),(1431,7859195782094451409044),(1432,14020088509751603241019),(1435,7010605007461678219411),(1437,140754468429997),(1439,11363716802699946532884),(1441,102816485245076),(1443,1139545959749345461),(1444,14020088509750864994333),(1445,9224480037825051811972),(1446,76473192162263870943240276),(1447,140204511477938),(1448,8117346601489669456017),(1449,14093884498194169839678),(1450,140754603040958),(1451,8377244297794979301006968348926005),(1452,14228693133),(1455,27918254196),(1456,13577312604388260913200),(1458,93091568025197764837482537),(1459,162735304744967),(1460,25233956917),(1461,696360),(1462,25233883191),(1463,917589),(1465,14228553845),(1466,1245269),(1467,35738087759892),(1468,9445881489759692783776),(1469,139104999932013),(1471,14362787959),(1472,995415926924337330),(1474,138003474981012),(1475,117659959255191),(1478,9076766462650938220691),(1479,14020097521899197399100),(1481,96718677764131256136867865),(1482,1058448728716058778),(1483,1053962173263855674),(1485,1148520721598955670),(1487,12482945082),(1489,130856313733286),(1491,12885598272),(1492,9445881521099734081758),(1494,122060220809366),(1496,11543420972),(1497,28991996020),(1498,9445881518899972260015),(1499,1058450378587521197),(1500,1058450378587562157),(1501,9408965512754416566462),(1502,1053962173263740972),(1503,10920801280799883427865),(1505,11363757361484469215273),(1507,522453294862737428),(1508,1062978169551364133),(1509,71032435525046599641432210),(1512,9297974263098257735804),(1513,35061247124806145619107881),(1514,1053962173263904832),(1515,1053962173263806516),(1516,1657456062096048176),(1518,1053962173263822902),(1519,140754468946085),(1520,1153061708313092311),(1522,1711436583985127484),(1523,93094151118840774288384036),(1525,9371774751291959558270),(1526,16980467932),(1527,12886352031),(1528,101167217918125),(1530,141304291393633),(1531,77682560577619534917451926),(1533,128657491853352),(1534,115457101795695840444555323),(1536,14093884494345543311407),(1537,15237560108917600051250),(1539,89471357580218671389024264),(1540,4362477613),(1541,141300130111585),(1542,139104999932077),(1543,11806208974139200757801),(1544,11806208974139200626713),(1546,815249400700018821),(1547,128657491853384),(1552,864790645264547988),(1553,106115154485396),(1554,124828306039557326075617339),(1555,11806488200064876781609),(1557,10201243672),(1560,69827377856572),(1562,9335038892430503157908),(1564,106115154485412),(1567,100067638698036),(1568,128657491853424),(1570,815240603533221972),(1572,96718751551107552183230505),(1573,14228324436),(1574,1736856),(1575,1135035763589218428),(1577,1130524467044769940),(1579,138552693424252),(1581,9445881489759424389280),(1582,14227873876),(1583,1148548761561784510),(1584,139652204838937),(1585,1736729),(1586,959382182505422995),(1587,114852565098911132782657613),(1588,1387155418501259283),(1589,11806208974137992618001),(1590,828750302635278480),(1591,117659824562228),(1592,14227996697),(1593,864790092890742843),(1594,534975058430475924070153993122502391513094),(1595,11806479192865823367209),(1596,8052879218775196961843489800429574),(1598,702584083737419785),(1603,1711436583582261277),(1605,1126035161471164563),(1607,1058448727910678691),(1608,2535588436701121909006984100028448),(1610,101167217672236),(1614,959369537115160729),(1615,9408839397670125191322),(1616,11363716799401008857117),(1617,869295345343144089),(1622,963870387829194903),(1623,990909030104015001),(1625,140204577882170),(1626,522450545680990228),(1627,129756667748485),(1628,76473782453573926408921132),(1631,623997344674162589130818617468),(1632,114345842532034600351768466014761019031556),(1635,1153060609606721632),(1637,4353954051941135056916),(1638,12483043386),(1639,6863004037673089384506),(1641,9298154421375527026716),(1643,120960574709908),(1644,9224480051020600803506),(1646,89464679944430731848351769),(1647,77380661420849021732085950),(1648,140754468692181),(1652,122060220588179),(1653,4259615215970149929737662445656066197924478982),(1654,120960709206212),(1655,128657491927237),(1656,10920711208807604494344),(1657,74356870952116174965637269),(1659,104465886896278),(1661,11806479192865823391789),(1663,837760250198573100),(1664,2576145827663652890332513010057222),(1665,14020088509751939129404),(1668,540419576483876421736193055006733065461766),(1669,7708078284834882645356282571563058),(1671,13909137799641601253417),(1673,1153061709118185647),(1674,14020088509750865256508),(1675,99517815881786),(1676,14020097521899197530204),(1677,9297974255402750197884),(1679,12885426201),(1680,11806353092076122800153),(1681,14020088509751536091181),(1682,9335106465118356217914),(1683,968380035307593881),(1684,1139515171880190106),(1685,77380661434362020241064114),(1686,1053962173935091798),(1687,968391031162069145),(1689,9297978736455878959163),(1692,9372085528807870210174),(1693,9224371956933029175443),(1694,777463219196379063835288641562),(1695,140202431144114),(1696,138002401026172),(1698,1135012663307706397),(1701,1053963823134769180),(1703,14020088508101597437981),(1706,1711437685778513980),(1707,1144042962843959422),(1711,1139515171880214682),(1712,114852638899398226502713389),(1714,1135006073687089211),(1715,7084252354570109820987),(1716,11806208974138261184544),(1717,5903665253400882323589),(1720,116561924366485),(1722,66498963701488990584733843),(1723,1130520617008922748),(1725,140754468946155),(1726,9076667381809868628134),(1727,1139507474359156876),(1728,828746454143238276),(1733,628940037776913478527738871934),(1734,15838847109),(1736,119988322805682997972582406),(1739,102266795630643),(1740,8117436673481881297029),(1741,623992509487406483174860234876),(1742,986392784549593245),(1744,99517749026964),(1745,9335038892430503157900),(1747,981892482517467299),(1748,810733699196231725),(1749,990909028023566469),(1753,810742501396193341),(1754,76776124516867389558857854),(1755,11806208975238309716009),(1757,102816686710932),(1758,15385147558008749203476),(1759,1396185707433091110),(1760,66498447125092136012382340),(1762,140754468946125),(1763,117661971955737),(1767,98960409002033),(1770,1148553160681996466),(1772,13909353974073183928361),(1775,8154415749262129758261),(1778,1058448728380317843),(1779,139103993102500),(1784,38388006945207401595723824),(1785,90673421260580225223573545),(1787,1135012671696379957),(1789,9298113878530835587125),(1791,93696104699460626340290579),(1792,9298122885730224545845),(1797,1139548159443837101),(1799,93091568137790504435097629),(1800,14020088509751938736173),(1802,869295345544437913),(1804,6789122481387425898629),(1807,11806425149670160785455),(1811,102816485318804),(1812,9334908288042517389469),(1817,11806208975237772812317),(1820,707149264204210309),(1821,824258248618221716),(1824,129756667682949),(1826,96718234970215893875105821),(1831,117110270763161),(1832,2341888177273631366744448228893671688672502506173023559686),(1835,1053962173868032148),(1839,17047388286),(1840,12885696576),(1842,7859258840735706144921),(1843,1139548158436941981),(1845,77380661402803833541066908),(1847,16912908405),(1849,11806208970289970487328),(1850,61146779985815407822151865504033341446),(1851,124830888606245643549696050),(1853,11363487112520941248532),(1855,1139513521673052293),(1856,8043699253277296402579),(1857,140754468700347),(1858,563012079385419817),(1860,122608030015637),(1861,9335106465118758871104),(1862,16912449633),(1863,16912392245),(1864,93091568047714663261380649),(1865,139104999809181),(1866,62870636594534725597626501),(1868,563014831855599675),(1869,855784546461073558),(1872,99516876472432),(1883,1067472970535247924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2369363 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6446280cd115d 0x11fc24080fd0d1a 0x27c458c40cd917a 0x1a145b487e10fae) (w 0xc5419b88c51aca 0x11845a540fd89b6 0x3f42b685e282c3 0x19cc5de84db0d2e)) (q (w 0xfe43728b5481fb 0x8c43734469801e 0x250432984d3150e 0x27c44e780b108c2) (w 0x2da43ea87e10fae 0x1a5423488c51aca 0x3c19b88b301fa 0x2512058c8c30ce6))) (q (q (w 0x78458340fd8656 0x1b8437385a30122 0x136407e85ed148a 0x122c195867307f2) (w 0xcac339800f0ca6 0x22f4058830f115e 0x1b9469540fd819a 0x11a637980aa8463)) (q (w 0x273c51c886b078e 0x1f843eb8bbd13e2 0x8c44628b6901fa 0x2c4457830f0656) (w 0x22f445988091116 0x19cc00783f90cb2 0x2122058c0cd1186 0x1604629810f03f6)))) (q (q (q (w 0x2ef424780ab10d6 0x2024457869d0d36 0x1f844f888c51166 0x222c55b87d7139e) (w 0x359468540cd8cb2 0x27c44e780cd062a 0x231455b87e10fae 0x19f43268659066e)) (q (w 0x13642d540cd80a6 0xcac2ba865301fb 0x25040d78dc083f7 0xd0407384fd0b62) (w 0x136c51c88af062a 0x19642c18e931972 0x6bc2db4231801e 0xcac56e81fb0d72))) (q (q (w 0x8c44358ca1115e 0x7ee066800f0cb2 0x7ea118c6e9198d 0x1cd445b41fb8cee) (w 0xb4c0e786fd04d2 0x1f842128a030e9a 0x2adc12187410faa 0xcfc075888b18ea)) (q (w 0xd544598809075a 0x231c18a8659024a 0xc3e197865285a7 0xb4c560811910d5) (w 0xcac2e988af0b6e 0xc3c3d884610ca6 0x19dc0fd823f0396 0x8c407e88c7019a))))) (q (q (q (q (w 0x2c446380cd001e 0x1ccc45740fd917a 0x21220fdc5f30e7e 0x9e415188b700be) (w 0x174c11f803d0066 0x1ec4230851903f6 0xda4130826d1116 0x22fc32984dd001e)) (q (w 0x1474424403d9416 0x282c45f803d06ee 0x1f843a680cd001e 0x231c33d87d7139e) (w 0x13da01ec1250cb2 0x22bc23089d90a9e 0xcbc196832b0f62 0xf2066c8c50ca2))) (q (q (w 0x273c45e80cd0cee 0x27c407e88c50fae 0x49432c867b0fc2 0x18fc3b7403d8162) (w 0xf601e88c2819b 0x35943b780091369 0xcdc4598809118a 0x280c2128315024a)) (q (w 0x3f63f089f10faa 0x149c2ba86e90181 0x206c09286c50b1e 0x3f43ea8a030d16) (w 0x3c1e583ed115e 0xf433d88b7118e 0x22f409286590162 0x30e450985f6807b)))) (q (q (q (w 0x22ac00788bd06e6 0x194a007cbb1007a 0xfa42ca403d80a6 0x1c82058c6c10d86) (w 0xc7c6ff40fd8f32 0x8c013827883f7 0x8b6116876e84f3 0x15cc48c815b0b81)) (q (w 0x2f8436b8695177a 0x1364338859b0a1a 0x15cc2b38bbc82b7 0x189430f821d0b82) (w 0x32ba0adc59b02b6 0x281c49f886b0aee 0x230c0ad86e71162 0x22b433388b31012))) (q (q (w 0x21242938655001e 0x146c45f84d90a5a 0x12420adc523117a 0xf1c45888ab06f2) (w 0x273c4578b8f0782 0x1543ea87d70d5e 0x136400788ad0cce 0x231443582d38caa)) (q (w 0x149c2a785750aee 0x146c45f852d1092 0x21ac1e3804e863f 0x39c08a810f1156) (w 0x212427c800f115a 0x146c45f84d90a5a 0x36cc02788aa8683 0x29f445880e7022a)))))) (q (q (q (q (q (w 0xd04462876b0dd2 0x2124293800f115a 0x146c45f84d90a5a 0x56c18f88c6801f) (w 0x149c0078575118a 0x56c16988c6801f 0x15d42bb88c510d6 0x146c45f85270a9e)) (q (w 0xd040adc52d1092 0x165c06083d485a7 0x116c14e85b7063f 0xb4c4628ced00a6) (w 0x149c45f800f02b6 0x184c2e9400f8a36 0xb4e198865282b7 0x22da1a0c1e10da1))) (q (q (w 0x17b42ee400f801e 0x30d4085883687ab 0x124626e89e488ff 0x22f220dc57d0835) (w 0x45427f400f801e 0x3e5d8800e8977 0x2d5a269c93f0cf5 0x3f22c7c4d90cea)) (q (w 0x7842d140fd89aa 0x45464a41e18a8e 0x1f5455b454786f2 0x129c329459196ae) (w 0x160c37483208b57 0x178626486328b6f 0x2f5426d85cb09ed 0x3a4c02989f70b06)))) (q (q (q (w 0x160c2db8bed00a6 0x6c22945e38a4e 0x2fb456084fd092a 0x72a24ac5830b62) (w 0x1a3c6bd45b18cf2 0xc847498b4d0bcb 0x149c37445ed80a6 0x178e2f189210bda)) (q (w 0x14ac42b45f792a6 0xba467745ff821e 0x2fb474985ff092a 0x178c48d85b700a6) (w 0x246a174c5f70b06 0x136449184958a36 0xf5411e45b789f2 0x1184244846704da))) (q (q (w 0x136c4f285d319de 0xc8c32484d909ba 0x178e68f885087ab 0x3032103c207042d) (w 0x22210bc0530afa 0xec43458d3d0506 0x7c40fe86fc8113 0x111c1a684588507)) (q (w 0x116626c86ae869b 0x17de382822b0e01 0x10fa2ffc4050731 0x1494425463185de) (w 0x1a641f986d88c7f 0x130e26185c28c93 0x1c2a2e1c57b17ad 0x19ac1f4879910f6))))) (q (q (q (q (w 0x1ab641d800e8cd3 0x1abe34c88130dc1 0x2a9a35fc52d11a5 0x319a368c31b07c2) (w 0x171433d46eb8ab2 0x31dc44646f18cce 0x108c5b081908e0b 0xefc2fd82fb127e)) (q (w 0x26f417887dd0f2a 0x1c141eb88df0fc2 0x171446987e1137a 0x233c46686f1101a) (w 0x29446f4191829e 0x14944468c7705ee 0x233c40681911096 0x1f844de88cd0b8a))) (q (q (w 0x17ec31641918de2 0x313c2be88548de3 0x1c142bc8cd28e0b 0x1c2e13780a08e0b) (w 0x217a38dc0531461 0x82441a47219b8e 0xefc69187890d06 0x4400c84508413)) (q (w 0x94c00747278036 0x35e06b811e84a7 0x47e2fd839115b5 0xd4a1c8c56b0e09) (w 0x28cc51b8ea1151a 0x153c2e0473186f2 0x1cce18983c50eaa 0x1cde34785e90d69)))) (q (q (q (w 0x3a39ec5750d71 0xeec4d84747981a 0x1e723a5c67f0cc6 0xe8c057476b8c0a) (w 0xf6c23840af832e 0x389c00743db8caa 0x1dfe291885c8edb 0x215c332885f01c2)) (q (w 0x1dfa070c66310ce 0x30434b84850ae6 0x1b2c32947898db6 0xdc428281450f12) (w 0x217c33080e10bb6 0x212c19188570cca 0x219c30f8625024a 0x38642b85270cc6))) (q (q (w 0x2e343e982571871 0xae41b9863b001e 0x219c33084c70dbe 0x215c332885f0cc6) (w 0x2194092884b108e 0x15cc22d8cec828b 0x12140a2852310ba 0x317c427868d0d2a)) (q (w 0x38438c86e10dba 0x217c33188670cc2 0x1dfa070c8570cca 0x217c36781459416) (w 0x49442583230cca 0xae6331886710ae 0xbfc4ff85730181 0x34fc6ea8485108e))))))) (q (q (q (q (q (q (w 0x21744e484d9108a 0x217c33082b91856 0x49442583230cca 0x3841fc88510816) (w 0x512070c66310ce 0x219c07088650d1a 0xc8c332885f0cc6 0x38642b81251096)) (q (w 0x174c0a2c259001d 0x166a12cc5f30bf6 0x219c42b80e10a4e 0x218c332885f0cc6) (w 0x15a42bc848481c3 0x32e2ac80ca8573 0xae21b8cd0f0cf5 0x3a15cc3210bca))) (q (q (w 0x166c5d443218c1a 0x554428440b8ce2 0x1b8c3748867090b 0x176e40d843a8ab3) (w 0xbb215cc5590571 0xacc187466185aa 0x19645308aea861f 0x1c6612e87d28d97)) (q (w 0x36823bfc2f9001d 0x7ec3924789864e 0x273c23441fb84f2 0x1e2e2b98c4e84f3) (w 0x28dc08a8cb71041 0x1e761bc82c11466 0x17cc306877f0c59 0x2cbc4f284fa8c1b)))) (q (q (q (w 0x3a3bfc379022a 0x8446c47ab9b4e 0x181c3078c408f63 0x61e2bb81868f83) (w 0x24843e2c1230b81 0x22022c4c5890426 0xe22096c845025a 0x28cc3f143898caa)) (q (w 0x1dfc230844e8fb7 0xde415b8a33146e 0x1afe35f884a8eff 0x210c09c825506c1) (w 0x13ec10f83790f0a 0x3a1b0c11509b2 0x2445834187830e 0x20723c2cb87029a))) (q (q (w 0x1e4a186c6a1061a 0x113c27d46878d0e 0xaf615e800e8f27 0xb5e16b82d91169) (w 0x3a144c289001d 0x127c268471b8e36 0x237a268c0770b82 0x3cc49340998132)) (q (w 0xf1412447fb91be 0x1aec34784b88493 0x4ac33d48078d6a 0x3a095c3c70caa) (w 0x1a4c1cc480997e2 0x1adc30284b89017 0x12e63718053100e 0x249c25c89f91321))))) (q (q (q (q (w 0x31c4431897b0e62 0x29543ec801c8973 0x2db2398c3791466 0x201e32b8c87135a) (w 0x3a183c307001d 0x95c007425b84b6 0xb1e163800e84af 0x3a15fc2bf001d)) (q (w 0x183c00746118c22 0x1f603e800e8c1f 0x3a161c2c3001d 0xa7c14d42c5858a) (w 0xa5e14f82968537 0xc2a14cc29f0531 0xa34007430b853e 0x1e603c800e851b))) (q (q (w 0x3a303c607001d 0xa7c30946098c12 0xa3e147800e8c27 0x20a148c291001d) (w 0xc140074083853e 0xabe157800e860b 0x3a143c287001d 0xad400742b18562)) (q (w 0xa2e145800e856b 0x3a03ac075001d 0x1fd400747ff8ffe 0x1fde3fb800e8feb) (w 0x3a40bc99d001d 0x2ee4007483b96a2 0x1e9614f87a49087 0x3a0b2c165001d)))) (q (q (q (w 0x20cc007481f903e 0x2126514800e9067 0x3a42cc877001d 0x24f4007486b997e) (w 0x62e14f818a90ef 0x3a184c29f0611 0x1cc007487d95f2 0x1fa63f4800e80e7)) (q (w 0x3a445cd8b001d 0x2c4c00748ab925e 0xbae175800e915b 0x216a457c9df001d) (w 0x3a04007485b853e 0x22ce526800e9163 0x3a45bce7f001d 0xa7c53340d181a2))) (q (q (w 0x22f614f8a7e9177 0x3a3c1c783001d 0x399c007482b9056 0x230659d800e917f) (w 0x3a207c40f001d 0x2e5400743038606 0x23166da800e9187 0x3a11ac235001d)) (q (w 0xa7c6e046f78dee 0x186e30d800e918f 0x39aa46bcde5001d 0x2c0074909853e) (w 0x246652c800e8017 0x3a301c603001d 0xa7c3cf492f94b6 0x1f663ec800e8f3f)))))) (q (q (q (q (q (w 0x3a49eca4b001d 0xa7c12f4945976e 0xd661ac800e84bf 0x99223ac475001d) (w 0x29d40074265853e 0xf961f2800e92a3 0x3a4b0ca55001d 0x266c0074965982a)) (q (w 0x25a64cf800e92cf 0x3a128c251001d 0xb24007496b92d6 0xdb61b6800e8593) (w 0x3a4b7cd75001d 0x69400749719c82 0xf461e8800e834b 0x3a0ecc1d9001d))) (q (q (w 0x14f400749739c16 0x1286250800e8a7b 0x3a018c031001d 0x85c00746198c32) (w 0x25e66bf800e842f 0x3a0adc29f02b5 0x1f04007429f9d6e 0x3e398800e8f83)) (q (w 0x25ba1d4c3a91acd 0xb7c15e47318dfe 0x95c15942df85ca 0xb9608a822884af) (w 0x443e9c1c70fa5 0x95c1a8496f8032 0x254415942578fea 0x13f21f2c64d07ca)))) (q (q (q (w 0x174a4c0c8eb04ae 0x17c24c4c1450642 0x6c4b7428f851e 0xbac068848692df) (w 0x82229ec1850a7a 0xefc684420991ba 0xc448a48dd8cba 0x262e19d89b5048e)) (q (w 0x1a144ec80cb0edd 0x35a2065c3150e7e 0x424456498d877e 0x25d43da499b8652) (w 0x46408d810711c6 0x94c3d5497581ce 0x24144b388788f57 0x207c1958ca292cf))) (q (q (w 0x267e0fd89be933b 0x270c1fa83050875 0x1bf21fac3770d5a 0x1e5430646fd981e) (w 0x19d455f49a58fba 0x7c40fe891c934f 0x207e10f881e83e3 0xdc6818a8f0a89)) (q (w 0x20ca48ecc6917ca 0x10cc63649af8b3e 0x21430e862e9373 0x72439d87bf03fe) (w 0x108c29086fb08f2 0x2f9401b8d0319f6 0x17ec32b83bf05f6 0xfcc37389088c5f))))) (q (q (q (q (w 0x1b6c4d78b788df7 0xfcc34c86e7041a 0x195417b80a48e77 0x2963f089bd18ee) (w 0x211408e8a37038d 0xc9458f8a131b76 0x1aaa3dfcabb10fe 0x98413682770a06)) (q (w 0x19dc191868d06d2 0x21bc44388890796 0x265c0528c270f46 0x2aec43f88751002) (w 0x28243f0874d137a 0x140e3df887105ee 0x42408e81c70451 0x140c442411d822a))) (q (q (w 0x21fc1e8886910e6 0x31f460341c79576 0xdd442288f70e86 0x1b41508c0f10de) (w 0x1f843a689bd1002 0x3002114c2ff1412 0x1fd43db42a18cc6 0x26244b8874709ea)) (q (w 0x21fc029899b0642 0x8a41d488871576 0xea643981c710e2 0x4741bf828d0489) (w 0x1db41928349022a 0x71c55d887f0752 0x282a122c869110a 0xc9c55d887f00a6)))) (q (q (q (w 0xe9411488688693 0xd2428e88808453 0x2aec43f8115108a 0x2944344349910e) (w 0x282455d88751002 0xc9c1a48da08753 0x21cc44282450752 0xacc4d386528693)) (q (w 0xd4455d887f04ba 0x1a4c1a48325023a 0x8a443883a9110e 0x21fc4398885048a) (w 0x2da08ec1c71576 0x1964057868b07a6 0x1bdc26d8854815f 0x144c136832d169e))) (q (q (w 0x3124040888910de 0x21f44de88751002 0x8fc55d887f15de 0x28243f089f11562) (w 0x275205bc8850cb2 0x71e55d887f0f06 0x8c18c81570e49 0x39ec7488e730047)) (q (w 0x200411f827d04a6 0x26f432c8abb10ea 0x28243f0874d13e2 0xbfc115811d10da) (w 0x55e4398869110a 0x3a44739802304f9 0x267a011c2471cf6 0x71c43c882700be)))))))) (q (q (q (q (q (q (q (w 0x9b413d886f134e 0x8c146823d04c2 0xcc444282ff02ae 0x8ac43480b710e2) (w 0x49455d88751002 0x26f43ea89c70cb2 0x28243f0874d13e2 0x8e439811d10da)) (q (w 0xdbc0368b611ce9 0x25c42f9888505fe 0xce439280c70f6e 0x2aec43f88751002) (w 0x1f743ca87e1137a 0x17e12582431412 0x1d04042805d180d 0x220c0e484d503fe))) (q (q (w 0xfc432083190e72 0x340c4df833f0dea 0x2004443882706de 0x27c44de865910ea) (w 0x1f5c4e787e10e9a 0x21cc08e886d1412 0x103c12887bc816f 0x55e55d887f0592)) (q (w 0x17c59f8871016e 0x28243f089f10cb2 0x21e412582430046 0x474436888505fe) (w 0x21a443c852d10e6 0x194c4b882b280bf 0x1a942a78c530be6 0xc443208a9f01ce)))) (q (q (q (w 0x221c413833d0676 0x196455d887f02ae 0x269c01187d7139e 0x27c402f8ab310e2) (w 0x21b44398a090fc2 0x138c352405f823a 0xcf432087d7139e 0x28243f089f10cb2)) (q (w 0x7c28e8724816f 0x194c50582b31102 0x2aec43f88751002 0xc5c188833b134e) (w 0x1a4c32c833d0632 0x21c46d480b7110e 0x28243f089f11566 0x91c43440b790da))) (q (q (w 0x21b4011805f016e 0x147a011c873023a 0x1e9a02fc8b911ba 0x153c2e984fd04ba) (w 0x1a9c67788550be6 0x19f434b86950d4a 0x195455d887f0c9a 0x47617d8050816f)) (q (w 0x90c6078c110119 0x1ea2046cab10496 0x136c1f241578e06 0x1bbc24884fa838f) (w 0x21fc08484928453 0xc9c32941099576 0x183c30388548457 0x13743d587b712e2))))) (q (q (q (q (w 0x91655d887f09b6 0x129c0d58307057d 0x6ae2e9828d0662 0x21bc31d81091845) (w 0x198c333886d1112 0x133a128c023024a 0x29f455f427b8ae6 0x26d44ec80e70a9e)) (q (w 0x1f5c4e787e113e2 0xce655d887f1412 0x1bec34c8d130e75 0xce443843498dce) (w 0x14bc4b688548673 0xd742b2845b04c2 0x4b418d8d0304b2 0x119c62d886f110a))) (q (q (w 0x344c515879d041a 0x2dc2a785f3092e 0x271c43a86a70d4a 0x28243eb89cf0faa) (w 0x21c434286e70caa 0x269c1a4833910da 0x2ad455d887f0046 0x13cc11540b784a2)) (q (w 0x25c42e987b70fea 0x21fc4cd8145134e 0x16bc3db412d9576 0x136c11586530212) (w 0x4b4307860710aa 0x195450487d7139e 0xecc4cd81450d0a 0x2aec43f8871016e)))) (q (q (q (w 0x269c1a4833910da 0x422096c023156a 0x1a541a88cef0f56 0x514096864f0d2e) (w 0xce443680b70766 0x21fc011834910e2 0x2de4d38ab51576 0x21fc265852d1089)) (q (w 0x21e4011864f1576 0x21542b982ba825b 0x21b419c869b0d3a 0x2ad455d887f025a) (w 0x17cc4f18cec825b 0x2af44b884611102 0xb4c32983330f6e 0x21fc50487d7139e))) (q (q (w 0x19fc4d386551576 0x2bca128c0b71112 0x136c26e824512a2 0x2aec43f82510ca2) (w 0x138c5564245825a 0x21b419c8245078a 0x195450487d7139e 0x16ba122c0b71112)) (q (w 0xca408487b704ba 0x273c55d887f064e 0x42632a8a090fae 0x9140848a0b157d) (w 0x19fc55d887f025a 0x1ba205bc0b71112 0x2dc443871b156a 0x196457741098046)))))) (q (q (q (q (q (w 0x916374829c825b 0x21fc01182518a4e 0x14c30288791576 0x21e219cc0b7110e) (w 0x1e5417c8633098e 0x4241188a090fba 0x8c35c88850be6 0x2dc443805308f6)) (q (w 0x21a455d887f0672 0x2de1da89b28047 0x25ca084c3b5149d 0x2fd42f243398af2) (w 0x86610c80228693 0x8a1aeca3517d5 0x146c4ae43a9842e 0x15d455483b3930e))) (q (q (w 0x2bec57f897f155e 0xbc417b820887a3 0x1632104c655131a 0x24541048145193a) (w 0x210416588fd02f6 0x273c3f089bd1296 0xf444c989330fae 0xd72178cb211152)) (q (w 0xbc4495835d86f2 0xf96294895c85e3 0x219a178c2f11641 0x385449543f198c2) (w 0x116e55780230596 0xefc17b823f1271 0x24543b68b43131a 0x1f844de894b02f6)))) (q (q (q (w 0xbc41e889931266 0x8c557810d029e 0xbc6454845b11fa 0xbc44958379022d) (w 0x2aba08bc023155e 0x24fc4c842f186ba 0x24cc32a894b1082 0xf444c982f11256)) (q (w 0x2e4c4c8435d822e 0xd7447e82cb10ce 0x26f408b82f11256 0xf444c989330fc2) (w 0x11a44c841179152 0x1f843eb89f1139e 0x252c4208933078e 0xb2e08b88e30cb2))) (q (q (w 0x103c5c083391aad 0xb5448a84c10656 0x1b41e588d5181e 0x1d344de8e4506de) (w 0x27c44a5884118f2 0x1964092867b0fc2 0x264c029811711c6 0x2bec37442f18596)) (q (w 0xce616589930e36 0xb342f9813715ad 0x9fc1bb82a706ce 0x9841f6855110ce) (w 0x130448a80ef0622 0xbe4123839513c2 0x27c40ca833915d6 0x19ec3f0874d0eb6))))) (q (q (q (q (w 0x45c4718659024a 0xb36165899300a6 0xb5448a84c11085 0xbc41e588d5181e) (w 0xb34495836f00da 0x210463c874d137a 0x19ec3f089f11296 0x45c4718659024a)) (q (w 0xf9437442cd91fa 0x245449788670e36 0xee41d683c31256 0x264c08b88e3059a) (w 0xb2e4c888fd0596 0x14c35b85e51a71 0x19744d48278859b 0x17ec5b04279878e))) (q (q (w 0x197406642f185f2 0x1c04299822e819b 0x27642fc82430a8a 0x1a1439f876f019a) (w 0x340c0188915062a 0x3a407889911d0a 0x1964092894b1082 0x262c3eb89cf0faa)) (q (w 0xc3449987e113e2 0xc6011811711c6 0x1942d380bd0b7d 0x15dc27f80350e5a) (w 0x12dc66b80b90276 0x262c07382a30aee 0xc3449987e113e2 0x8441bb811711c6)))) (q (q (q (w 0x2f648e899080cb 0xc3432c894b1082 0x1f844f8811711c6 0x33649987d7139e) (w 0x264474285a908e9 0xddc066897f00ca 0x8c350803110ce 0xba2018c11711c6)) (q (w 0x264c1f8806589ce 0xb2c011892b0062 0x163451240cd91fa 0x196495806507ea) (w 0x4b426082671229 0x1d34066837700ca 0x264433d87e113e2 0x24ac32c80311326))) (q (q (w 0x23f408b88e3024a 0xa0a018c2cb0046 0x2a9413b82d5145e 0xdbc2118e9118d2) (w 0x91c4de89f10e9a 0x2ecc32f82f7076e 0x2644092894b1082 0x19608b88e30cbe)) (q (w 0x49403280951765 0x238c32f82f7029e 0x1961658031022e 0x1944bf8a810765) (w 0x264a032c2cb0046 0x264408b88e31d0a 0x24e43f0406580ca 0x23c2066c67b14a2))))))) (q (q (q (q (q (q (w 0x238c40e80e9916e 0x264a078c00d022e 0x25fc078891d01d2 0x96c031804308c2) (w 0x238c4a58841001a 0x1d41078091022e 0x36440e4851e81d3 0x2acc6078a5106de)) (q (w 0x31c45989150746 0x26f417f894b1082 0x196433d87e113e2 0x3c608b88e3024a) (w 0x3c43da82eb11e1 0x244107807501d2 0x106401180a30126 0x1f5c4e787e113e2))) (q (q (w 0x238c09286590cf6 0xa1c11e40e9822e 0x4ec67b40f184d6 0x3a407880a10277) (w 0x8fc4de836f0796 0x19ec3f089f11566 0x238c09289910cb2 0x85c4c940e9822e)) (q (w 0x31c39287290f9a 0x92c12180e90f6a 0x252c4208ab3178e 0x7e44f8814f0046) (w 0x1f844de836f0392 0x19640928a510cf6 0x264417f811711c6 0x1ed409b8b3681d3)))) (q (q (q (w 0xf2c074891505d6 0x1f844de802306de 0x4944c886590cf6 0x2312074c11711c6) (w 0x207448a8053117e 0x106408b88e30746 0x264c48e897e83f3 0x252c42088b706da)) (q (w 0x8be12d811711c6 0x25fc2f9846100c1 0x252c42084e90e7e 0x1f5c4e7811711c6) (w 0x85e5fa821680c3 0x18448a42678e36 0x25fc08780e9045e 0x273c1338993123a))) (q (q (w 0x19ec3f087d713e2 0x4944a588410cb2 0x264408b88e30832 0x2472030c02303f2) (w 0x19403040e9939e 0x18601882cb11fa 0x19602985830e8d 0x14944bf83e50aed)) (q (w 0x340c03f8086845f 0x1de44d489cf0c86 0xa0e32e82ff1a42 0x108c48a81eb1115) (w 0x1f5c2c54287811a 0x1944c9865d1352 0x45c471852512fe 0x252c42082868547))))) (q (q (q (q (w 0x8bc0fc899105fe 0x1944c9865d12ea 0x14944bf811711c6 0x1dec506858a83f3) (w 0x1944c9865d03f2 0x45c471852512fe 0x7e4151802283f3 0xf2c0ae41f98046)) (q (w 0x25bc3b88d9d01ce 0xcac30089f70c16 0x494365415d80a6 0x14944bf815d122a) (w 0x45c47183b710ce 0x1aa424c856482bb 0x1a043ac87ed0556 0x47c3b187070d06))) (q (q (w 0x47e2fd865d15b6 0x37cc0f782d100bd 0x1d6c0d08e7318d6 0x1a943f889bd13e2) (w 0x17ec141811f0c82 0xedc0ae89930cba 0x264417f81f9048e 0xc403088670a4a)) (q (w 0x252c42082cb0046 0xc647e811711c6 0x22a202fc5770045 0xba401140318062) (w 0x1bdc67740618786 0x13fc3968cd70f6a 0x98429385770716 0x8c39281fb018e)))) (q (q (q (w 0x4944a5884104f2 0x1d343ea89c7029e 0x92c11f8b650fae 0x39c189833d0486) (w 0x1c543f089f1137e 0x1964018830d06aa 0x22a4273811711c6 0x25fa08fc95d1322)) (q (w 0x252c420811f017a 0x27c432c87d7139e 0xc41aa87150fc2 0x45c47188a9061a) (w 0x2041648914817b 0x238c4a588410832 0x24aa08fc031022e 0xc84029811f04a2))) (q (q (w 0x5764ae80bd1326 0x19640ae875f16c9 0x22a4018811711c6 0x1861db80608063) (w 0x9340b880b50585 0x21242178429085a 0x69414888770206 0x15b449583ad122a)) (q (w 0x47c0118d390afe 0x18403283210e8e 0x238c0298031059a 0x2f44c984e7022e) (w 0x5441f740319cbe 0x2f6121826314be 0x2aba08bc0530e8d 0x10416f40318062)))))) (q (q (q (q (q (w 0x1e430184ff040e 0x61c23782b30232 0x1eb2020c57705d6 0x387c37987a107ae) (w 0x5460878022823f 0x5761e282470ea9 0x1066fb8041104d 0xe7c1cb81e31959)) (q (w 0x84c0114187970e 0x7e623c875283df 0x22620fdc40314d5 0x3602103c8a10a36) (w 0x19bc018422f826e 0x2b0c115844e84a3 0xd84423428389f6 0x226428d852d1142))) (q (q (w 0x2f7a143c8990a4e 0x8d439842a380a6 0xaae08d8022846b 0x23e2164c6230d5d) (w 0xb2e47388f30002 0x17c2166c6211431 0x193c16682d18c0a 0x2ed2186ca190526)) (q (w 0x302452843399026 0x198c7378e611176 0x1b7c30383390062 0x83c10981eb0c96) (w 0xa4c32782cd0be2 0xc94108830d1432 0x229c0ea889e859b 0x108c3bc89a913c2)))) (q (q (q (w 0x30fa0eaca691812 0x644470430d824a 0x183c00841919192 0x96c29e82c506bb) (w 0x2b221b0c0790512 0x23ac0ea8a690be6 0x108c3bc89a90622 0x17ec45343679812)) (q (w 0x75453489e1114a 0x1de44d4836708c2 0x22ec60481910846 0x7ac085831106c2) (w 0x84419582cd1432 0x1b620eac213064a 0x75400982e70dbe 0x2864327864b1026))) (q (q (w 0x756109820f0422 0xb9e45d8c091921 0xa2412d82df0025 0x153c0d9848305ce) (w 0x3da009c1eb032a 0xdb416281850c1e 0x1e4144825b01a2 0x11844a940d18216)) (q (w 0x22ec0c883670a4e 0x39bc04c801301a2 0x42c0ea8031000a 0xcac1668a1903d6) (w 0x4e10983250422 0x23cc44f83d917a5 0x84c0098e608133 0x1a7c4d140138422))))) (q (q (q (q (w 0x36ac4908e930022 0x193c7458e8317ea 0x84416682130216 0x2dcc52840d18026) (w 0x30243868125076e 0xc9410981eb116e 0x36aa068c0d10026 0x42c00980d10b06)) (q (w 0xb242da83388027 0x181c00840d18126 0x15041c982c50952 0x42c00981c1036e) (w 0x22742c341b380f2 0x3442f882250d62 0x192c31182c90672 0x24c1c985410c9e))) (q (q (w 0x19ac46440d18902 0x96c0d941d5824a 0x8961c68d6a8367 0xbc449342c59026) (w 0x335a164c91b1252 0x246c29189210aee 0x11ba166c10b1cc2 0x194456142e78aee)) (q (w 0x1484293895305e3 0xb8471c80a08673 0x1b9c0a684110c92 0x192c162859b0b3e) (w 0x4c08583330656 0x5a21b0c339059a 0x7944818367805e 0x33c4453438d8216)))) (q (q (q (w 0x273c68c839591c2 0x19ec3f087d70e9a 0xbbc2f885f30062 0x284208829305c2) (w 0x5a471c8057049a 0x6cc009810b0c9e 0x194419882e716e6 0xcac192803103aa)) (q (w 0x15ec008857d0a9e 0x89412643b38ad6 0x263c091897a844b 0x3b452f43d191be) (w 0x25f41ad82470cd2 0x247c47d88e1114e 0x1f544e38e7715c6 0xc40ea80a30cf6))) (q (q (w 0xb8416e85dc87cb 0x10441e883e50142 0x169c1d981270a0e 0x15f42b585b5071a) (w 0x7c32583110a9e 0xb9c5b9832b0366 0xc9432883310672 0x4c166822506c2)) (q (w 0x271c54e42dd8216 0xe3631087d50bba 0xc40ea88fb0b16 0xf46018891f0767) (w 0x229446f815d131d 0x104a0aec03107a2 0x263c4bd83c509d6 0xe3446443d191be))))))))) (q (q (q (q (q (q (q (q (w 0xe360ea8e85140e 0x17ec1c68a731119 0x5741e883b30cfe 0x5765b9803103aa) (w 0x5741c6c6e91d05 0x440b481270a0e 0x1ec01785a70142 0x6ec0e0817f030a)) (q (w 0xb9c1b082dd1b32 0x192c18882cd0672 0xcc4192832b0ca2 0x5760d980130216) (w 0x15f41a080d10141 0xbc0e081b71206 0x295c008803500c6 0xbe009847f0216))) (q (q (w 0x15f42c18bf50bd9 0xdec0b840d18832 0xc94195802f059b 0x57420c80130216) (w 0x25f42fd8df0805f 0xbec00284190596 0xf640158e8c85bb 0x3cc16e82e70da6)) (q (w 0xc4015c41910b6 0x3a3c198865101e7 0x57420c81b30322 0xb76017832b064a) (w 0x18c17dc6250141 0x1b6420c837b02e2 0xc940ae864f0c96 0x167c0858013058a)))) (q (q (q (w 0x70219cc32b05ba 0x53419c85b506ce 0xccc195859b0b3e 0x53616e80130216) (w 0x174c36f8cdf0c25 0xce603d80390076 0x12a42e980330599 0x70429d858708be)) (q (w 0x193c325814d0672 0x57420c81b3005e 0xb74162832b064a 0xbe178810b0026) (w 0xce16286df0db5 0x26674789f90131 0xbc404c80330061 0x193c32583110322))) (q (q (w 0x4c08583250656 0xce20c802f0366 0x192c04cc2c51775 0x44017814d8c9e) (w 0xcc23f810b14ae 0x4420c83490026 0xcc23f810b14ae 0x2fb400840338026)) (q (w 0x42c23f8a570afa 0xb16019815d8026 0x174c2f486af01e5 0xe401d80710022) (w 0x192c56c81c100f6 0x2dcc01780130216 0x1944198803305ce 0x10640d982c50322))))) (q (q (q (q (w 0xc201cc32b064a 0x193c325802b0132 0x2dcc01780130216 0x644328833105ce) (w 0xcac19281b3058a 0x15ac2bd80110832 0x2092015c0330072 0x10cc06240338c42)) (q (w 0x36642c385b902e2 0x1204085806300e2 0x53437680330916 0x1e940858013005e) (w 0x1da019c3310366 0xc2c6cc80c30b0e 0x1204112843f05c2 0x42c009802f0916))) (q (q (w 0x162201cc0330366 0x233449489210a42 0xc9401980390077 0x25f2019c02f0056) (w 0x36340db403984e6 0x4c32785f10726 0x6ca019c0330216 0xcac19281d514e6)) (q (w 0xcc2f980c90cfe 0x53401883250072 0xce0858013005e 0x91c742873311f1) (w 0x153c261863280e3 0x281c3ee891f0f2a 0xc3403888df0bf6 0x1c41c885c080e3)))) (q (q (q (w 0x1f144534071832a 0xac0d98071111a 0x1b6c0188033064a 0xbbc327864b005e) (w 0x4c0858225087e 0x17ec46f40718656 0x1c6290807080ef 0x26644f8e8512f5)) (q (w 0xdec03888d912fa 0x10f40d983250656 0x42c192803b044a 0xee015802f0026) (w 0x2b640e0807b0021 0x128c3aa40718ca2 0x1ee2a783c50246 0x16a4061c1950721))) (q (q (w 0xac0d9831100f6 0xbc01980710076 0x1ee018810b0026 0x3ce2d4856b0b85) (w 0x5364668ddf1251 0xec192807b01e5 0x4c017803300e2 0x3864412407b8216)) (q (w 0x1b843d2843905c2 0x193c0a683310366 0xcc038864b00f6 0xac0858013005e) (w 0x3a5417d40f3864a 0x4424f80f30866 0x1d441cb8185035a 0xec192802b029a)))))) (q (q (q (q (q (w 0x42c009803300e2 0xbc03d86e10f4a 0xcc40d9864f0c96 0xec112814c8077) (w 0x42c192803300e2 0xbc4015802f0026 0xba2017c15d0027 0x4c017802b0a42)) (q (w 0x200c54b84fa8027 0x4c199844f0ca2 0x25a40b2402b8662 0xce3188bd8805f) (w 0x1cea015c5210055 0x192417087e31d0a 0x1b9c1f9843f0836 0x155c20d87e28077))) (q (q (w 0xec3e7867b0fae 0x197c0928775088a 0x84c327864b003a 0xc943e5832b0fa2) (w 0xac32882e71006 0x1ecc19883330026 0xee19880130666 0x1f8c382838d0e45)) (q (w 0x11f42448487032a 0x1064091802e80e3 0x7474287b2805f 0xb9c4018213005e) (w 0x1c419287cb0ca2 0x4c01d80310056 0x1f3a038c3330662 0xec018807113f2)))) (q (q (q (w 0x4c01582e71006 0x4e32883310666 0x34b2015c57709fd 0x248201dc5690af2) (w 0x145c01d4071808e 0x150c07b403b82ee 0x3ce38e88f280f7 0x75c0698a7d0295)) (q (w 0x52e29287f881a7 0x7e20aec5970b81 0xe141c3828502f2 0x5e61bc843c82ef) (w 0x39c077805f14f9 0x6ce0a78a04835b 0x1b720ebc6950815 0x1704407820d0c4a))) (q (q (w 0x305a060c6e70182 0x75c06085670ae6 0x1b9c0d9859b18c6 0x282a060c52d0a56) (w 0xed435f8905064a 0x3740a341b3878e 0x152a06ec1e306ca 0x4240a3c7ed141a)) (q (w 0x256c32a869b120a 0x2e3a0ebc0c10a5a 0x53c63181b3028e 0x14b406086550062) (w 0x7e61f0851083c7 0x14b44ad81d703c5 0x8c2ba854f03af 0x318c2b38c170aee))))) (q (q (q (q (w 0x24120f1c52d0a56 0x2e3c08481b30d36 0x14d20d9c1470caa 0x1e444d082550bb2) (w 0x84e18a8cb4841b 0x39c1da820d0d7e 0x193c34d8b85120a 0x318c32a867509b2)) (q (w 0x282a106c14f0a5a 0x136453e879101ae 0x53c10680d79456 0x8960ca81e318c6) (w 0x14ac112831f182d 0x84a112c1e30a5a 0x46c35f8213875e 0x256c32a82250046))) (q (q (w 0x39c15d8053120a 0x14b40a781e3170a 0x15cc55c41e398c6 0x136429581e3044b) (w 0x8344ad41e398c6 0x14b429581e30dd2 0xa160fc87d4841b 0x198c61c867b159e)) (q (w 0x14fc4d08255058b 0x83460b85970a1a 0x19d43c882bb120a 0x8940ca83450062) (w 0x14b40a780c103c6 0xb762958c6309b2 0x153c2b381b3182d 0x13640a7822505ba)))) (q (q (q (w 0x256c060803118c6 0x14b429581e30dd2 0x26d40fc875c8367 0xb7415d890485bb) (w 0x2e14073811b0d7e 0x2e12170c4d90aee 0x6cc67989ef0b6a 0x1ba44ad82e10046)) (q (w 0x318c26c852d0a56 0x2b3c06080310c8e 0x75c01141b3829e 0x14c677854f0aee) (w 0x27bc5c284fb0b2e 0x53c0d981e319e6 0x191c63184d90a56 0x46e08d8a7c8367))) (q (q (w 0x318c26c852b0449 0x7320ebc14f140a 0x54c01883cb0dc6 0x19642d88acf0362) (w 0x19435f82e900c2 0x149429585bd0a16 0x318c0a78a0509b2 0x53c06b406580a6)) (q (w 0x281403280530aea 0x1962958c63029e 0x83448286891235 0xc460b86530bde) (w 0x33a44fe859b0b2e 0x1ebc35f853f0046 0x13dc276846f007e 0x13642958a7d0f22))))))) (q (q (q (q (q (q (w 0x256c32a81d718c6 0x53c502867900ca 0x129c1098904839b 0x14ac2d884f7035a) (w 0x53c5028c6309b2 0x1944ad81cd0caa 0x19402a895a83c7 0x2c44162891a841b)) (q (w 0x195410687e1137a 0x72c253890504aa 0x136427b8679039a 0x78c35f811b0046) (w 0x256c631814f140a 0x144c50841cb80ca 0x13640e681cb0062 0x75c0a78a0518c6))) (q (q (w 0x1afc1dd81528397 0x1a545dd8a2b0796 0x246c3b08c9f182e 0x304338859b13ba) (w 0x281463184d90a56 0x1944ad865503ae 0x54e0a781cb159e 0x35a0d8c3bb0361)) (q (w 0x6c448d8a050366 0x72c56781530062 0x1944ad8655029e 0x6b416e40d798c6) (w 0xb4c23741ad89b2 0x6cc26c867501ae 0x6c448d81ad120a 0x2b3c0a980310caa)))) (q (q (q (w 0x53c502806512b6 0x35e631852b0396 0x1afc0e581b31455 0x318c0a78a0501ae) (w 0x7cc1e081dc835b 0x8c0d6891b07b2 0xc406b86bf0236 0x72c567866702a6)) (q (w 0x19540a78a0518c6 0x79a06bc06512b6 0x19541ec8b8f13a2 0x3745dd411b8782) (w 0x166c4ee86950956 0x1d1206ec4d90ce2 0x19e458889050656 0x46c3f888ed137a))) (q (q (w 0x53c06e8031171e 0x28141e0865509b2 0x153c032895b029e 0x8c0eb8567182e) (w 0x14ac63180d70aee 0xf240a281a481bb 0x19540848b8f120a 0x1944ad81470046)) (q (w 0x30401885770a9e 0x159c60b80dd1236 0x75c2958c6301ae 0x23b418886cc8237) (w 0x1a6c4f8808f067e 0x276c5c789050fe2 0x46c35f80ef078e 0x37448d80c10062))))) (q (q (q (q (w 0x159c2bb8c170046 0x256c32a80d70a9e 0x281426c81d700ca 0x1960a7852b18c6) (w 0x146440f8bc312b1 0x215c44c8d2712aa 0x9b437b408f80ca 0x13e44f682b30606)) (q (w 0x3062a7838b19ae 0x8fc06084eb12a5 0x26d43b7812d01ce 0x2264047890513b2) (w 0x1f5c4e787e113e2 0x23e032885700aa 0x87c01784e91209 0x208c3b385210046))) (q (q (w 0xbe0328857125a 0xc4c1d7822d1369 0xe2c0d588208183 0x153c2f980e709ba) (w 0x2e3c55689bf1a16 0x35e189867f0cb2 0x20ac1ac8ac30f5d 0x43c06ec21105d6)) (q (w 0x8fc06b83c70046 0xf1c06e802281af 0x35c52f833d01ce 0xc4c3eb89cf0cb2) (w 0x1f844f880c1120a 0x1f544e384251406 0x35e411892d00aa 0x2d4c2c7850112a9)))) (q (q (q (w 0x254c06b83cb11a2 0x271c33f8125005e 0x215c02a87d51406 0x23c476831300ca) (w 0x35e1e28b64805f 0x1f844f88659005e 0x226404788ed00aa 0xd4596402f91a6)) (q (w 0xddc1388171126a 0xbc449a408f8226 0x5b206ec08f0436 0x46e14e860b0c0a) (w 0x8a0a3c56f0045 0x15dc5c781538782 0xcac36341718a9e 0x6b60618022834b))) (q (q (w 0x36f20d8c5710045 0x6ce07c8561078e 0x17c209cc1391b01 0x181c4b841cb85c6) (w 0x75e05a8166839b 0x38ea0f1c2611d35 0x70401141e7828a 0x8364e7810883e7)) (q (w 0x13e2109c28d073d 0x95a116c4db0ace 0xc212bc4f919ae 0x14b403242c58b36) (w 0xb5616a851e80cb 0x49434283151805 0xbfc4bd42dd8cba 0x85c01142e1883a)))))) (q (q (q (q (q (w 0x106403883a7074a 0x85e4be890b0d7a 0x283433d852d0689 0x1c410b82e10ef6) (w 0x242c1e986630832 0x1cba10bc383113e 0xb2c3f980cf0a02 0xe1c29c82b706ea)) (q (w 0x2ff455b8639039e 0x271c2128a03141a 0x58c20e87770ef6 0x85c2ac889f05fe) (w 0x1a2c4be866312f6 0x10641c1807107a6 0xe0c03886bd17ea 0x3443a340cf8832))) (q (q (w 0xe9c1d2802300a6 0x33e4be86bd019e 0x31140c0857d118d 0x3434986191d26) (w 0x21ec4794017802e 0x31405081c30802 0x9dc033806900ae 0x1d5c3a482a504fa)) (q (w 0xa4c71987790ef6 0x357c1cf83cb04fe 0xef41928693126e 0x1dec02b815e80d3) (w 0x23cc1bf8ac702d2 0x1c82062c2ff0832 0xdd433c82b90a3a 0x36c0718b47018a)))) (q (q (q (w 0xd446dd823f00d2 0x33c485832512fa 0x3161de80c705fe 0x52c3b98ce906fd) (w 0x35415c8069047e 0x16e404180c50202 0x258c2bc85b50b76 0xc240c5834f0d72)) (q (w 0x340e882ff0d26 0x2fd400b8023018e 0x242c01084190d7a 0x258a00bc97d019e) (w 0x5c207876d11ae 0x2fd44be80cf1216 0x5e01084190d7a 0x258c2b482911795))) (q (q (w 0x1a6192840f0c32 0xa54401825d0311 0x258c2b4857d1796 0x2c6c6254083864a) (w 0x316067890b064a 0x904680812f06b5 0x183403580670c72 0x1a1c15382a9156e)) (q (w 0x280c3ab8a0d0f2a 0x1de43bd877d138e 0x198c1ec8ac70eee 0x482033c3bd05fe) (w 0x19c47980c506ea 0x3dc297802304fe 0x1a4c5bd8bed0c16 0x5c0348083082e))))) (q (q (q (q (w 0x242c01086bd17ea 0x25f420c81d1019e 0x1f4a033c82d126e 0xadc1a58a3704ba) (w 0x19c3c4816e80d7 0xc9400b806b018a 0x19e4be80cf1216 0x19d41ad850112ed)) (q (w 0x1b141ce865311e6 0x283455b86370c72 0x1ddc3bd89c71406 0xe7c1e585491c66) (w 0x198c01180671016 0x3dc03483250d26 0x20c5f684170c16 0x8435e8bf5002e))) (q (q (w 0x25f4067890b0832 0xd8c26f81a480cf 0x43415c837f0296 0x19c418879f1b3a) (w 0x2fb430580f700d6 0x5c0348083082e 0x1064010832517ea 0x25f4067890b0d7a)) (q (w 0x2fd40ac8094802f 0x99473d8e730bda 0x27c413a802304ce 0x2dcc33d87e1137a) (w 0x20b420c801711b2 0x1af44be8663126e 0x19e14885f0802f 0x8a00bc017113d)))) (q (q (q (w 0xf740f587a10942 0x153c22b841d14a2 0x17ec4de89cf0d4e 0x26c43f087d707b6) (w 0x1ec402383bb140e 0x24dc41684190dda 0x195435086630d7a 0x5540e880170cfe)) (q (w 0xeec05d88d880d3 0x106437687b080d7 0x20e00b86a10d7a 0x190c47b882903b9) (w 0xf6c4de89f118d6 0x198c35e854b0fc2 0x1a4041889f0caa 0x20b449b801700d6))) (q (q (w 0x20e201884280d3 0x2ee19d8a630679 0x1ec2062c2890bfd 0x78c39a40cf8dc6) (w 0x2340dc88b915e2 0x27c43a6807d0af6 0x7ac0e483cf137a 0x2743f080e70046)) (q (w 0xc545e3886114a2 0x19540928b691d0a 0x29e2068c2ff091e 0x7a41b4836b04da) (w 0x34446c813106ea 0x20b433688f3113e 0x242c327866f126e 0x1ac34a869701ee)))))))) (q (q (q (q (q (q (w 0x744367805312fa 0x1a4018869900e2 0x1c436f89530832 0xc420c80530d32) (w 0x31e416a407180d2 0x36dc13b87e703da 0x26f44f8874d012a 0x19ec528852d0fc2)) (q (w 0x49432c83b7048e 0x1f944bb40d185fe 0x14b433288f310ba 0x1954052805116da) (w 0x3443d886e312fa 0x1a40188937105a 0x33c4be40d585fe 0x199c5b68a070cb2))) (q (q (w 0x21744bb87e511e6 0x1a4018852d0a36 0x47c30a8226819f 0x166c47986e11c3e) (w 0x19bc49b882d0fca 0x195403880690062 0xbfc110885d00d6 0x1f5c4e787dd0f2a)) (q (w 0x1b41b781c90796 0x33c3f089bd00d6 0x254c62e81d1113e 0x11a067c9530a5a) (w 0x25f4371832113a6 0x7444a980d5019e 0x227c034803118ba 0x11c06888c0819f)))) (q (q (q (w 0x24dc41686e30f62 0x1b82023c0690062 0x26f456883cb0baa 0x166c3378b690fc2) (w 0x11c4be80cf08ce 0xc403881d1113e 0x3564a98c5d00d2 0x17645cd811106fd)) (q (w 0x34fc4a885051006 0x1db43b983250ca6 0x35446c8145055a 0x1a4018866f0832) (w 0x356067846700e2 0x2db442e81fb11e5 0x34405288d90a5a 0x119c49b882d01aa))) (q (q (w 0x11c4be8655019e 0x1a401881d1113e 0xfda052c95318ba 0x318c42e837503d2) (w 0x19bc156839d0a0a 0x19b447980cf08ce 0x25f449b80a51216 0x31740e8889f008e)) (q (w 0x254c034803100e2 0xf2c259874e81a3 0x2740e28c0f011a 0x10944de89f10f2a) (w 0x1f543f087dd0bf2 0xc544308a511362 0x34446c812516d2 0x1ac052890b0d0a))))) (q (q (q (q (w 0x166c023897d0caa 0x227c17f80cf08ce 0x20b44a98c5d03a2 0x1a4018866f126e) (w 0xbdc028404780e2 0x1a60d7821280a3 0x11a035c2f70129 0x204c71440718a42)) (q (w 0x22c443b408d8142 0x20ec0464095902e 0x2864459408d818a 0x4dc59b83ff0802) (w 0x236009808c814b 0x12402583ef1021 0x26c14c83a08093 0x26d2025c5a303c2))) (q (q (w 0xc541d781251ca2 0x1ada04dca03084a 0x241a067c6e90d22 0x1f8a068c0f501d6) (w 0x8d206ac119020e 0x96c1b640db8666 0x36c3f184190223 0xeec1758c5701aa)) (q (w 0x8c1db84191bee 0x96c16f40d58772 0x5fc03c89450142 0x1f8c06a80131186) (w 0xeec240848b1162 0xedc20c8df705d6 0xb3206dc3b90046 0x18c1aa83370832)))) (q (q (q (w 0x35406d820f136e 0x120424588b10fc6 0x8c6fb82eb0776 0x36e20c83b70772) (w 0xc40028111002d 0x1f8c06d88fb0106 0x26dc240848b1162 0x3541dd83b705d6)) (q (w 0x10646fb83b90046 0x29c41d87fe8107 0x1f8c00280170906 0x8c17589b7014a) (w 0x1cc2528042802f 0x18c6cd8043893e 0x25ac45789490806 0x1e4009803114f6))) (q (q (w 0xbac4db80a50fc6 0x30a00bc023002e 0x20c0118d4b00e2 0x109a039c3bb0772) (w 0x7ac210877b141a 0x1bfc627807d0382 0xbac4db812500e6 0x8c06a8013076e)) (q (w 0x20c20c8df70772 0x2a241dd898f05fe 0x18c0214073866e 0x21ac50c80a10382) (w 0x5fc03e80c50732 0x2a0c6cd803114f6 0xbac4db83cb07b2 0x5c47d80730026)))))) (w 0x10646fb80d50106 0xee401183bb076e 0x87 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,69826572361793),(2,138546988621889),(4,34896852981154526327513319979335564975433746391046),(5,6004071144966787262960423888322601),(7,869294244153393196),(8,128657491853445),(9,102816350970009),(10,287222038788587850906158407686),(11,5111746632582640769237168798662684),(12,128657491853459),(13,128657491853475),(14,89070240825456),(16,140751716917332),(17,1277980),(18,6678451021945131532360),(21,959374483306741856),(22,126033652970105136648265733),(23,869293692652855368),(24,2080894),(25,911201248984908185018527785068),(27,14020088508100792393788),(28,16913170556),(29,9335106465120235716704),(30,139104731414706),(31,108314177724565),(32,76170185813440947382820908),(33,138542827675701),(34,13577312605486161723409),(35,14227767361),(36,170436516552711),(37,340321251363332320408649928530042668458029),(38,387348603703902224),(39,32989040254996),(40,2535593388460983907129252548780038),(41,2072827),(42,25233973373),(44,10920981420936351850501),(47,121510329843740),(48,1139456889307177005),(50,25),(51,9224444023324234178604),(52,75566940510389723196579884),(53,1072085090639125514267090190360),(54,11806425149670160670752),(56,14227873857),(58,86321394720812),(59,810716659718717485),(60,86321126219820),(61,128657491919052),(62,112710479093804),(63,14020088508101597700156),(64,2435262984144724336646),(67,8032775075259130361909189085249596),(68,3501389877225516240667385718849260093448437764),(69,1153060609606656096),(70,5172640922157035496091855906570284),(71,7859182270744404107397),(74,626468692314004031839193366572),(75,93091900318792670742028313),(76,954831846116859949),(77,562197648007403600637469155256719347384326),(78,20771581038269962315563616968313815046),(79,93091568002678666652000276),(80,11678236816),(85,517280375533252620425967817564484735836166),(86,11806425167262682415121),(87,113945944268946835436380166),(88,63477735956564657585717054817606221879),(89,128451320029296518781566984),(91,14020088509751603191837),(92,7932928714643803938964),(93,419247151556420901194803418602400485785604),(94,93702671740352516409548825),(95,1130505771655848082),(96,4259869779086033852041398323681378021664980998),(98,9408965480314997956652),(100,14228553780),(101,2329628212946681946962449686248549389120516036687793659910),(102,19608465935045667520287566694669582360),(103,1139531666702213216),(104,2150158270166174214993048353546246),(105,8117526759219196526743),(107,93091900318792670742159401),(110,959372835784171653),(112,100615515463704),(114,959367338092019865),(116,567642165837551513018879300861562299162630),(120,6752310067929642459180),(121,14228570166),(123,1053962173800874068),(126,28318010481230595168070396060167121384268617531396),(132,14020088509750529450013),(139,16980344876),(141,9445872513898600112224),(142,309520677302366199600738836486),(145,995364242830393397),(146,974901),(148,163424709612943488351884935172),(149,2535593386949162500278119565598726),(150,1387141124380270633),(153,6288235307460345269194200354848786),(154,959369535638675603),(156,7932928698149116207236),(157,855784545454383257),(160,74356059178275094559613072),(161,117661972979867),(162,12148056108),(163,121510733455388),(164,117658147291287),(166,9298154425228381814848),(168,117108257234972),(169,85770296107069),(170,83571407069208),(171,1580788759987879942),(173,9298212967625759424557),(174,9445723878068264894560),(176,9224480039475191783607),(178,53198639584143957704482860),(182,9335106463470901100640),(184,940901230867307718465444118593),(186,427415755685924352191426747748844711288838),(187,28683330122368432716989370272080975888956438888477),(188,9445602264933125587097),(189,13909408017818669506615),(195,9224335909991585497239),(200,9298023804345707298861),(203,13909417024467765731357),(204,66498779333138440609013908),(205,76168304069934186304077908),(206,15237582624162864029737),(208,11806425149670294986797),(209,135255903879334),(210,1108005918950777015),(212,1245296),(213,71334482539536065003544620),(214,1053963817161850908),(216,139103053766684),(217,1878069769794920477),(218,93091568002678666383532037),(227,7859263337738129522732),(229,9224444023324234137767),(230,129206911541292),(232,1736816),(233,124828453883730841331204163),(234,100067638763639),(235,55616491349509745386070157),(236,140754467930156),(239,9297983254902872915992),(240,122609909063777),(243,824258247879983148),(244,100617461899397),(247,88520954478620),(248,29318849445604010991304737),(249,990879888884989980),(252,15237978994261218517047),(259,1753128),(260,63144820480371001205200203911025467398),(261,88521357598816),(262,15385147571205036269597),(268,106113677393948),(270,95668317397088),(271,106113677860960),(273,11806353092076122890271),(274,117112082899040),(276,7859195787042388091028),(277,1126035160867184803),(278,120410818642016),(279,6789226061979496636548),(280,1139548158973976672),(281,1134990673343651864),(284,99517815881782),(290,9335178530960543588448),(292,933444572833067151792032555014),(294,106115691405456),(295,64380908375745644525223960),(296,2023550),(297,11074297900),(299,990909028157784108),(300,882805041156464749),(301,11074052140),(303,8634058123377103904813),(307,1144053406459207724),(308,1324087980348203042),(312,7859141725702904225925),(313,16912449621),(314,8782597830212435811964075500609542),(316,1032479775865131533801154125830),(317,9445692345170600796256),(320,14020097521897922011165),(321,619044376439855267981894516882),(322,13909813420954130800695),(323,117110941851688),(324,102816082649132),(325,129204361715756),(326,102815814148140),(327,9224444023324233981996),(328,129205167022124),(331,837765199679471661),(333,1053944579064422445),(334,9445872513899808071776),(335,1067472970534256684),(336,1720444884227678255),(337,17181941925),(341,117110136283164),(342,1126035161202729107),(343,97318255829036),(344,94019318292524),(345,117112149655684),(346,130303604662316),(348,139098422247448),(349,138003474981051),(350,792727003912568876),(351,1062946280492531756),(352,954869236022583380),(353,1062946280492335148),(354,122609975935072),(355,1062946280089681964),(356,111230473428303492751401001),(357,954868686333665334),(359,1333126515751460900),(360,1139548160652042410),(361,1126035160867233955),(363,1396176911071617071),(365,563009331009085485),(366,1860055370077528117),(369,12215214247),(370,959366237305085976),(374,311979932621640291905047756806),(377,11806488200064943906857),(378,12080291892),(382,11806208974137992650769),(385,70730277974230968298520620),(386,106114751782956),(387,106114751537196),(389,97318457180205),(390,12215287927),(391,75566940483365925335228548),(400,16980484140),(410,619044377214654560521313239220),(413,1387141674136010772),(417,11806208973589176516653),(419,9335160502267443372164),(422,3911115113777477492740),(427,13909417057453584425019),(430,1067481769178079276),(431,9076667383459068944550),(439,11806425149670295044137),(440,35667591616024725869142057),(448,14020088508101261893661),(452,563014831117393949),(453,120960574496901),(455,828762390618603548),(458,89469808621211814411477000),(459,104466155389082),(462,137453047832757),(468,139094663725084),(490,1062966624209264821),(495,11437512782895236112425),(497,968374537346556052),(499,11437841578103627202582),(501,314471831262518398764924182534),(516,14228652096),(518,17181941996),(519,139102986395692),(521,32988906012692),(522,777464732678227067134158413850),(527,75566940523918666772398258),(530,3383611),(533,38388006981253791136276509),(536,933445177628157964022645751863),(538,77682560577619534917410966),(546,89070240825411),(551,108312768168068),(552,109412279795844),(553,116009349562500),(556,124829523934498704933216311),(561,116561924366468),(562,12102532329817353256968),(563,1753287),(566,869297544567660628),(568,933445177628157964022645768252),(569,56523960527012504185045016),(574,112710814679172),(578,105563317854232),(579,120407396073604),(580,129203489095812),(582,1053963273715228876),(584,117112149811365),(586,12885614656),(589,126941195970631135958433804),(590,4685995444718151245865),(595,138003005087931),(598,66498041319215767084171292),(599,10920688686960572801029),(600,767580557132628961328695271477),(601,237708969987889299084955287558),(602,1139527813981954144),(603,7121271958906030162016),(604,1139527266104901728),(605,990909029164687513),(606,77380587633837530709147701),(607,539070746208556343841045088328585207480326),(608,10920981427534025793574),(613,959372835650158745),(614,34154847867463557793947673),(616,1153043561136128096),(617,2535593389368748182996500254793734),(618,14499438098204019703812),(626,116561118240832),(628,37782068106719706889920518),(655,1783450743219552262),(664,314474553264303602226562580540),(666,74357608821868127157780643),(675,959372835649953836),(681,9297974253752878801020),(682,14020088509750462349341),(683,69288544861289337321339671366255058950),(686,5111711971771849520910708813307957),(691,121510733455456),(692,139103053766752),(693,121510732996704),(697,121510330736736),(698,139103053717600),(699,121510330343520),(700,139103053652064),(701,121509793472608),(702,139103053258848),(712,4990005140188495190074914712772661),(713,115457101809206638856880159),(714,12913153249393756520478),(716,140202699612256),(718,122609976205408),(719,140202699120736),(721,1004422578033639521),(722,1144036915529629793),(723,1144036915530088606),(724,141304291885153),(725,9076757466447672205490),(726,138552827412577),(727,7707843065949851959513765580324980),(729,139102919499972),(731,990909028895981632),(735,999920077515260000),(736,1153043565162791008),(738,12080619637),(739,1153042464845856864),(740,37726371519693595086924354624347808387338218815492),(749,9445602261634725052560),(752,13577312604386650095633),(753,12886147136),(754,17181941995),(763,403600492662010000414735384580),(771,15906725932),(772,139104127639596),(774,13577943179255666819113),(775,15906480172),(776,139104127393836),(781,1067472971339661356),(782,1648386740300103726),(787,139654017663150),(788,1720444884026351671),(791,4237642536536601742835864697843975855964127256),(794,64987621946024666032447634),(798,794664),(799,98966247743540),(802,170161456581016516640468544377673107284009),(816,311979932621640288056757059590),(822,562986241667588151),(835,14093884494345543704638),(852,1711436585126035516),(854,9445602261634724921388),(863,12080840756),(868,12080390196),(872,11585127268431583174698),(873,12214607926),(874,9740317733277711540228),(878,1153061708313116862),(879,141304157175905),(881,141304359002208),(883,141304358510688),(884,141304224292960),(885,114852565098911132782698573),(887,869295345544495252),(888,13577366650333440639021),(889,14020088508100255383581),(891,8670771446647633502252),(892,14647012050793696116740),(894,7951496865903855893324747195416582),(897,1841997538375368710),(900,3481897),(901,100616522416272),(903,3252489),(904,32989040255012),(907,216061149208610),(908,6678464537692017410072),(909,17181941804),(910,12214509622),(911,218260172464162),(913,9335106463470297022591),(915,128657491853511),(917,3252503),(918,120960977641620),(923,140754468856043),(926,1139548160517644384),(929,3252519),(930,1108014715043799218),(931,139104999931948),(933,572025879401078837),(934,3547433),(938,38388006873147058308923428),(946,100617461899292),(948,1769972933713297474),(949,1139541012483932287),(950,102816485113900),(951,1387177408666705956),(953,102816686710948),(954,89070240825351),(959,106115020038228),(960,21542912116),(962,619034704295325005760118841490),(963,3252551),(964,12148039828),(965,76170960707363512788156512),(966,3514697),(967,9335106465120168443968),(968,120960574963845),(969,7859258820392391950468),(970,3481969),(971,262470491963644309505084358662),(972,14462819345579271913478),(976,4237577169922017671572752252058418906726113286),(981,119859922100268),(983,89070240825416),(985,89070240825384),(988,896319142197739652),(992,130306758541356),(993,141304157175935),(995,116561118486613),(996,963859390498111574),(997,810737003167514676),(999,864780198695960640),(1000,819744202422255670),(1001,89070643593348),(1004,101167217795116),(1005,76169447894174693158060156),(1009,1134996176338190460),(1012,1126004372997955628),(1013,1139532766214004890),(1018,99516742271020),(1019,1126002723462176812),(1021,12886376560),(1025,954852191243370580),(1027,562996686625366045),(1028,101167217917996),(1033,140200551866512),(1035,9335110950024809381932),(1037,106115691372688),(1040,8117526748223207784580),(1043,1135012669683114037),(1047,8117526761969183522948),(1049,106114751643692),(1050,435579043897361967101744708191226041860102),(1051,120409074065540),(1053,8117274541696272703532),(1055,9224480020230516654212),(1057,1058450378587562028),(1060,8043699254927503286316),(1068,65894279507321682668453932),(1069,1135012663307706413),(1083,129203690422316),(1086,117111747010604),(1099,14027366544),(1101,4237311748180376940142190052174125113941409798),(1105,8032626513990053603891803133820934),(1109,130306758959148),(1110,99517748903980),(1114,1396149973036736550),(1118,837768491099988013),(1119,1139548158436810796),(1120,140754468429868),(1128,1396149973036736534),(1141,990909029164671124),(1143,6491133682618564365657779818700806),(1146,117659958779958),(1155,262470491963644302907209203716),(1159,29016544167688114276597769),(1164,9445602263284059471916),(1167,572025879736844333),(1170,517249969057436202079216338123522926837766),(1176,9298023804337721360437),(1178,869295345343078544),(1180,71946412544130862946745009702567116824),(1182,7859263325091597942828),(1183,7646777940649519125155056166608902),(1184,108314177724548),(1186,1058450378587521068),(1190,869295344202227862),(1191,828762947488833689),(1192,9224353924389826486316),(1195,27918311477),(1199,1130520068394278996),(1200,869294244153565228),(1201,9335106465118758625376),(1202,815249399357677612),(1203,77378373727250636815564828),(1207,128657491853464),(1208,129756667355180),(1209,1139548159443836972),(1212,1139507473754980396),(1216,8117526766917120065580),(1220,139101375733804),(1226,64986884076261718724296848),(1228,1753185),(1229,117110136266796),(1230,869297544701878316),(1232,8117526774613701574788),(1234,13909984572582438748201),(1236,3416373),(1237,3088693),(1238,3121529),(1240,563017031550337084),(1242,1387177408666705940),(1244,77680605150677481605480592),(1245,16980598910),(1246,3547457),(1247,11363716799950899027988),(1248,14362091560),(1249,106114550341785),(1251,3383607),(1253,1126035161471213715),(1255,3416445),(1257,140754468831419),(1264,93091568025196665124528169),(1266,116010624786578),(1267,124826092412252981700476978),(1270,120960574496915),(1271,1108007568553976006),(1272,3547445),(1275,1139548160517644445),(1276,116556756066369),(1277,1135009372758876221),(1281,3383679),(1282,1753240),(1283,25233956982),(1285,137453383622834),(1286,3449209),(1287,4686036008451751551035),(1288,137453047832739),(1294,69827377856604),(1297,93699683926294667008131127),(1299,837758600931737658),(1305,106115020038291),(1306,101167217713299),(1307,12349513891),(1316,1387138925356941332),(1320,4353954054690383986720),(1327,30240126828564),(1330,10201341976),(1334,9298023787845046935576),(1336,102816350765168),(1339,28253855797),(1342,120960709206164),(1348,1135006066506440744),(1349,101167352012950),(1353,1245281),(1354,11806208973589176516637),(1360,4353954051391379316777),(1364,990910129817165977),(1366,14020097521899197530172),(1368,11363716802699946532900),(1371,25233973364),(1377,117112082473093),(1379,11806488200064943972400),(1381,9298001284697095700604),(1383,12215058486),(1385,1062971022390223012),(1386,869297544567750809),(1392,14362771575),(1393,1396215947962236935),(1394,911225422852347120575190532112),(1399,11363716799401008930857),(1419,122608030015634),(1421,99517748945029),(1429,1736801),(1432,14020088509751603241019),(1441,102816485245076),(1444,14020088509750864994333),(1451,8377244297794979301006968348926005),(1452,14228693133),(1455,27918254196),(1458,93091568025197764837482537),(1459,162735304744967),(1460,25233956917),(1461,696360),(1462,25233883191),(1463,917589),(1465,14228553845),(1466,1245269),(1467,35738087759892),(1471,14362787959),(1474,138003474981012),(1475,117659959255191),(1483,1053962173263855674),(1487,12482945082),(1489,130856313733286),(1491,12885598272),(1494,122060220809366),(1503,10920801280799883427865),(1508,1062978169551364133),(1512,9297974263098257735804),(1514,1053962173263904832),(1515,1053962173263806516),(1518,1053962173263822902),(1522,1711436583985127484),(1523,93094151118840774288384036),(1526,16980467932),(1527,12886352031),(1531,77682560577619534917451926),(1533,128657491853352),(1537,15237560108917600051250),(1539,89471357580218671389024264),(1540,4362477613),(1541,141300130111585),(1543,11806208974139200757801),(1547,128657491853384),(1552,864790645264547988),(1554,124828306039557326075617339),(1560,69827377856572),(1568,128657491853424),(1573,14228324436),(1574,1736856),(1575,1135035763589218428),(1579,138552693424252),(1582,14227873876),(1586,959382182505422995),(1588,1387155418501259283),(1591,117659824562228),(1593,864790092890742843),(1594,534975058430475924070153993122502391513094),(1595,11806479192865823367209),(1596,8052879218775196961843489800429574),(1605,1126035161471164563),(1607,1058448727910678691),(1616,11363716799401008857117),(1625,140204577882170),(1632,114345842532034600351768466014761019031556),(1635,1153060609606721632),(1637,4353954051941135056916),(1638,12483043386),(1639,6863004037673089384506),(1643,120960574709908),(1644,9224480051020600803506),(1646,89464679944430731848351769),(1648,140754468692181),(1653,4259615215970149929737662445656066197924478982),(1654,120960709206212),(1655,128657491927237),(1659,104465886896278),(1663,837760250198573100),(1665,14020088509751939129404),(1669,7708078284834882645356282571563058),(1674,14020088509750865256508),(1675,99517815881786),(1677,9297974255402750197884),(1682,9335106465118356217914),(1683,968380035307593881),(1684,1139515171880190106),(1686,1053962173935091798),(1687,968391031162069145),(1689,9297978736455878959163),(1693,9224371956933029175443),(1696,138002401026172),(1698,1135012663307706397),(1701,1053963823134769180),(1703,14020088508101597437981),(1706,1711437685778513980),(1712,114852638899398226502713389),(1720,116561924366485),(1723,1130520617008922748),(1726,9076667381809868628134),(1736,119988322805682997972582406),(1739,102266795630643),(1745,9335038892430503157900),(1749,990909028023566469),(1757,102816686710932),(1758,15385147558008749203476),(1759,1396185707433091110),(1762,140754468946125),(1767,98960409002033),(1772,13909353974073183928361),(1779,139103993102500),(1787,1135012671696379957),(1789,9298113878530835587125),(1792,9298122885730224545845),(1799,93091568137790504435097629),(1800,14020088509751938736173),(1807,11806425149670160785455),(1817,11806208975237772812317),(1826,96718234970215893875105821),(1831,117110270763161),(1835,1053962173868032148),(1840,12885696576),(1842,7859258840735706144921),(1847,16912908405),(1851,124830888606245643549696050),(1853,11363487112520941248532),(1857,140754468700347),(1858,563012079385419817),(1860,122608030015637),(1862,16912449633),(1863,16912392245),(1868,563014831855599675),(1869,855784546461073558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2369363 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34a4031c81304cd 0x4c02183b70832 0x1c8a039c3b90046 0x314041c031117e) (w 0x1cc0c2817f0142 0x10c34983b70832 0x1ce1dc80230026 0x4c03980631289)) (q (w 0xee401183b70832 0x1b8c01840138086 0x15f44fc86bb00c7 0x18244fb804700e2) (w 0x32cc3a340738d1e 0xedc0398d250776 0xe8c1dc80230026 0xedc20c82670086))) (q (q (w 0x4e02183b90046 0x6f407f80bf0e8d 0x2440398d251076 0x103c039c20f00ea) (w 0xee401180430026 0x15f2052c3b70746 0x8c02180a500e2 0x43c04640a58772)) (q (w 0x1a4c1dd80a51a96 0xee4011801300e6 0x20c02183b70746 0x1cc6d186930832) (w 0xedc03a80430746 0xee40118013041e 0x20c24080948107 0x1d410780731b46)))) (q (q (q (w 0x8c1d183b70026 0xae2009c0430772 0x27dc023852500e2 0xe8c1dd8cb30642) (w 0xedc1dc80230026 0xedc13340138086 0x106402183b90046 0x15fc4b940138026)) (q (w 0x183c303896e8087 0x20e2b38c4e80e7 0x8a046c5990061 0x26a4074402b8056) (w 0xacc63240958cba 0x29e081822e814b 0xcd201dc5750075 0x2fe35989d30af2))) (q (q (w 0x229c44a866d1121 0x15dc0a986a88187 0x11c49040c58a9e 0x36e4fc804681ab) (w 0x33a074c325038d 0x1a3c16840cf8ad2 0x44615989a0821f 0x254208fc2c101a9)) (q (w 0x94c07841218662 0x19e34d806681e3 0xdba097c69d1395 0x4c38841318026) (w 0x54e02984bc8297 0x27820acc65f1c1d 0x94c0d5415f8cb2 0x46e029811a82c7))))) (q (q (q (q (w 0x209a0b7c4dd0605 0x216c02041898aba 0x29e00680a68083 0x228a0c5c65b0491) (w 0x19403541ab8446 0x2c633580b080d7 0x5d20d7c66b08b1 0xf043d041758762)) (q (w 0x2ae32e80aa8373 0xc20e0c6590b21 0x19cc01841c38d32 0x71e3388030838b) (w 0xc20e7c6950061 0x1b9401841dd8d2e 0x7ee201803083c7 0xc2109c3f90061))) (q (q (w 0x1894018421787e6 0x88e2d080308443 0xc2113c3fb0061 0x101c018422f87fa) (w 0x9062028030846b 0xc2124c61f0061 0x167c01842658dce 0x9fe36e803084cf)) (q (w 0xc2149c6d90061 0x1b5c01842958db6 0xc637080308533 0x189a152c6bd0b4d) (w 0x1af42d242a78d7a 0xade35e85a88553 0x8a0c0c1810045 0x69c01141838306)))) (q (q (q (w 0x5f60be8022834f 0x8a0bfc17f0045 0x16140114185830a 0xb362c080228583) (w 0x8a03ec07d0045 0x414011410d821a 0x41e0838022820b 0x8a07fc0ff0045)) (q (w 0x84401142d18b06 0x83e10780228423 0x8a10ac2150045 0x42c01141198232) (w 0x1e603c80228217 0x8a03ac0750045 0x80c0114205840a 0xb562b580228407))) (q (q (w 0x8a16fc57b0045 0x6ec01142e18afa 0x6fe0df80228377 0x8a0dec1bd0045) (w 0x6540c64023836e 0x63e0ca818e831b 0x26a0cacc030b91 0xb14233409b93e2)) (q (w 0x6de12482990bba 0x6ea0a1c1430735 0x50c32942e7830a 0x143c0f282a88287) (w 0x70c0fd803083cb 0x7860f0839a8553 0xa340908185073d 0xb1e2f582c685d3)))))) (q (q (q (q (q (w 0xe82015c1510055 0x51c39642eb831e 0xc84569803c85e3 0x148c06a42fb881e) (w 0xbee33b832b05f6 0xbec47f83150825 0xbee123823f1236 0x153c181c15114f9)) (q (w 0x9e404a8dbd01aa 0xbec4948a070fae 0x248c09289171032 0x19640928ccb092a) (w 0xbec02788e685f7 0x39c2ba85b685f7 0x175c37b430985f6 0x1f3c43b831f851e))) (q (q (w 0x2e141c58cef0c36 0xac17889ed19ae 0x281c3eb827900be 0x206418489291d0a) (w 0xbec0738125122e 0x91c08b43099cc2 0x130416782688673 0x1a4c35c840f0c1a)) (q (w 0xb3e18484e484d3 0x49450380950fad 0x13543a08268812b 0xc5418b831311fe) (w 0x27c43a68795067a 0x206433d87e10fba 0xce432c8125122e 0xb3c04a892905c2)))) (q (q (q (w 0x35407c80fb01da 0x245c40c82fb0612 0x54402f84f881db 0x6f4157839681f7) (w 0x178c076892684d3 0xabe03a81bc81db 0xb3e26c82c51759 0xe2c46d88371415)) (q (w 0x11c2b686bf0a36 0x234c46f86930002 0xc26137829685f7 0xce60e282130529) (w 0x89e11782270141 0x6c00c84530f25 0xcfe2b381150022 0x17721a0c2510525))) (q (q (w 0x146c4c243458e4e 0xb140e389ee8693 0xb140e38298869f 0x554292804686b3) (w 0x3b60768892808f 0x1f820aac4f51ae1 0x6040dd436184ea 0xaac02f825686c7)) (q (w 0xd9613a893884af 0x280c21283e10011 0xd9e14483988013 0xda603c810b03e5) (w 0xdae10982650881 0x77c28a80dd12f9 0x1f8c0a7894d043e 0x77e49a832d065e))))) (q (q (q (q (w 0xa4c22082210615 0x77c04780388617 0x24d4196832f0fc6 0xc1c746836a83bf) (w 0xdb61bb81df0436 0x9240e781cb0bb9 0x288c362436f84a2 0xd6c09382cf0d16)) (q (w 0xcc43e5435b8622 0xb4408b437f8666 0x23e44a1866c870b 0xe366998912870f) (w 0x1e2a15ec2c70579 0xe1c48842c78ace 0xe461628294870f 0xd4a1c9c32917a1))) (q (q (w 0xc3c43b4399821a 0x582187c25312e2 0x714149416189de 0x136c5eb41c58426) (w 0xe8603a80a0873f 0xd9a1d1c17f0735 0xe8a120c1c30482 0x28211ac1c3046a)) (q (w 0x20cc2ed4367842a 0xe8e3568205042a 0x1f6166807d03e5 0x5721d2c08d0671) (w 0xa4a0aec569043e 0xad41cb43a7842e 0x61415781bd049a 0xad619882e8837b)))) (q (q (q (w 0x57a142c4d90509 0x632174cab71356 0x39121d9c5c10416 0x20ca1dbc1250f02) (w 0xee614a843f04ce 0x2da2134c17f04d1 0x20ca1ddc0131bb2 0xef6221843d045e)) (q (w 0xf3e5b482790fad 0x8721e8c13f059d 0x1f84503421d8442 0x7ca1e9c12504ea) (w 0xe8611a82410742 0x70c15a81810f95 0xf760e182b487b7 0xf9657083d10619))) (q (q (w 0x6de12881cf036d 0x2192066c2ff0199 0x119c1b743ef8572 0xed61da88fe87e3) (w 0x331a19fc573067d 0x12d41d943f38386 0x90405043b38aea 0x4c00a4235846a)) (q (w 0x2341d987ea802b 0x184430483f302da 0x5b64dd8063053a 0x5e2120c3770745) (w 0x34c2e04179842e 0x2e12069c2c5059e 0xa7608a81cf067e 0xc2e12882270615))))))) (q (q (q (q (q (q (w 0x87c1bb82130879 0x13740c7433f84ca 0x194c1cd8267011a 0x9940e18325052a) (w 0x159c1248c40831f 0x9fe13f85c10ae6 0x99410f83790779 0x73c12482928737)) (q (w 0x146c4ad429384a2 0x17021d1c2c5130a 0xce2163c3a3058e 0xe8e49a82670c9e) (w 0x15321d9c219087d 0x136c1168d3b031a 0x7ca1dec1dd0ace 0xabe03a82af1d12))) (q (q (w 0xd021c8c1c70721 0x83c11a42218442 0x5e4218016846b 0x19a11ac2350741) (w 0x335c11a40678492 0x384426434182a2 0xfce30480668743 0x80e10782030141)) (q (w 0x8d40df8079106d 0x4441741bf830a 0x6fe0a881bf046a 0x10ec2218215044d) (w 0x89c102843c841f 0xfd60e183a6846b 0xbbc21f820506cd 0xe9c11086150de2)))) (q (q (q (w 0xbbe10b81c304a2 0x23421b3c1b101ed 0x1f6a1d3c8b51982 0xfde4b083790fb2) (w 0x93e07389b5049d 0x8841fa89c30065 0xce12882170386 0xfe608181130f95)) (q (w 0x83c18382351065 0x69e0d38396841f 0x7cc0dd807907b5 0x3e0078862846b) (w 0xa521d0c6670741 0x71e0e381dd0446 0xaac166845d1301 0x2f40da80fc859b))) (q (q (w 0x236a07ec6630626 0x5ae28c816b027e 0x1b4431485e70111 0x223a044c31b07c2) (w 0xf6e44f88471c9e 0x126a044c3b10111 0x1eca1fdc55f098a 0xa1c44f43fd865a)) (q (w 0xa241cb42878a46 0xb041b343ff8142 0x7960f2850886cf 0x1f42142c28500a9) (w 0x33b208cc1070232 0x1f4a01fccd7007e 0x6ec0f9818100f2 0x1e40c0844e8803))))) (q (q (q (q (w 0x100e0f984ff0376 0x232a1dac3c10769 0x10161da825718e6 0x100e5c282b50805) (w 0x4de0818137096d 0x1c2a203c3010bc1 0x10e2205ce9b02fa 0x5fc1be824d1066)) (q (w 0x17c0f981bb00ea 0x132423244118432 0x281c4d68170882f 0x2a2c012441b8cc6) (w 0x5de1318176804b 0xd7a134c2691065 0xc8c40d899504d6 0xde41c7426b8cf2))) (q (q (w 0xc74099435f9192 0x28cc513413384c6 0x1cac09986f884c7 0xa240d382c28267) (w 0x854419824d0142 0x51c5cb41a7840a 0x100c3fb82028513 0x18d2101c151170a)) (q (w 0xddc09f80a71516 0xe3e15d8a0a863b 0x34e02f80d31409 0xe3a0c7c217031d) (w 0x6bc3c888cb06fe 0x7341bf438f89b2 0x232c2b38bd70e8a 0x6bc33a838f044a)))) (q (q (q (w 0x70c505438f89b2 0xb34144441d864a 0x1e2451381cd1b56 0xaac456876d1336) (w 0x153c12c86a28513 0x1a142d78821089e 0x5144cd88ad0512 0x194a12cc2ab0f12)) (q (w 0xc940e183510922 0x17ec1e48aac859b 0x183c2b38b968843 0x345c0e689711b56) (w 0x153c4104423915a 0x108c34281090b5e 0x1e240a2899b115a 0x5141558c208847))) (q (q (w 0x36ac3078082884f 0x22b43f181cd12e2 0x107a041c99b0fea 0x774046856709b6) (w 0x2c5c0cc85be883f 0x17c0dd89ed0806 0x33aa0ccc21f02a2 0x236a201c5630b26)) (q (w 0x281c3ea838f0a36 0xc3446486c911a6 0x7740e78bd6871f 0x10ee2ec81b6885b) (w 0x10f62e98cef06de 0x194c11281cf0031 0x10f412982b30f96 0x94420f829f12e2)))))) (q (q (q (q (q (w 0x234129843c887f 0x153c66b85c107f2 0x232c05b81090be6 0x10fc3288ac306fe) (w 0x66450387d7139e 0xe3c364821f04ca 0x149c017437f861a 0x236c28d88d2871f)) (q (w 0x10fe02f830307f3 0x10fc1e480771861 0xca03bc37f0d92 0xb6c3ee88cb0f2a) (w 0x99446f85fb140e 0x23241bf80770d92 0xad43e54033861a 0xe2c4f683c10576))) (q (q (w 0x19b420d84711196 0x23341ec86c9140e 0x24fc02f834080ef 0x281c33688cb0ff6) (w 0x23340c880770d92 0x23242e2830d0066 0xce032880d1096 0xb94253869d0f55)) (q (w 0xc943b680e90ca6 0x3a61428a0480ef 0xf2c50e84070805 0x1fa442f852f0be6) (w 0x191c33a812102c6 0x213c3b6807705ca 0x273c3ca825901d2 0x1f5c3ee8a03033a)))) (q (q (q (w 0x215c4238a070faa 0x198c32a884d0ffa 0x1c62074c00f0a8e 0x213a0c0c4730302) (w 0x6ec0b98181082a 0xaac02f82190f12 0x218a0b9c67f09ce 0x10944e781730842)) (q (w 0x29945b687d50fae 0x1dfa0b9c84d0caa 0x3a40b9818189ce 0x107a074c03300ca) (w 0x108c21e82e5064e 0x2dc5a485f304ca 0x281c3eb89cf04b2 0x51403b800f109e))) (q (q (w 0x3e32a83a104a2 0xb341558d4f031d 0xb6c3eb884f139e 0x3c43185fb140e) (w 0x1dfc128884d0742 0xcc03284e701d2 0x213c0bd867a801f 0x9441d0885100ee)) (q (w 0x218a05bc655090a 0xe8405b884700a2 0x139c428884d0ffa 0xa241ab867a816f) (w 0x3a633186551cc2 0x1954074842b1cc1 0x239c50788e481d3 0x30c44941738caa))))) (q (q (q (q (w 0xc6c1f081768187 0xf7c6df8d030de6 0x10944e7892711fe 0x1f543eb8431138e) (w 0x95c20280c30cf6 0x4543b6817301d2 0x19fc0198065016e 0x3a600786630caa)) (q (w 0x19541ec83bf0a61 0x5ce3698e610cc6 0x170444b80910549 0x7bc0158aa90b8e) (w 0x5de08a822d00be 0x273c2108431124d 0x198c32a867b0fae 0x204408e42858792))) (q (q (w 0x5dc14288f911ce 0x198c07481730f86 0x19400780b709ce 0x9641c340e98066) (w 0x1b20b9c6551cc2 0xe2447f891103ee 0x26f44e78173076a 0x30c33d87e10fae)) (q (w 0x5ce36986550cce 0x424147854f0221 0x1f5c67789cf0492 0x23fc50389710ba6) (w 0x96632a81450c36 0x24fc3f0874d16cd 0x199c12c8387140e 0x9660b982570caa)))) (q (q (q (w 0x26f44e78c0f0371 0x29443f087d703da 0x6e617f86550cf6 0x2dfc26c82ad0505) (w 0x223c47c88e50372 0x101412c88e71022 0x5cc14e822d04ae 0x3c05b81150eda)) (q (w 0x3a4128803300ca 0x30e16680c282e7 0xb241048b671071 0x26f43a689cf0f2a) (w 0x2db43f087d70fba 0x82636986550186 0x17ec16d82cd11fd 0xe1a12bc251124e))) (q (q (w 0x2d9c0284259859a 0x2db43f0874d04b2 0x139c33380c304ae 0x1142061c65504a2) (w 0x1364156822b1586 0x23e40288b7f069e 0x30c4738811111e 0x4542738209053a)) (q (w 0x172c1b740c384a2 0x2aa467784670413 0x454116805f0056 0x99c17182ea84af) (w 0xf2c30a80310346 0x26f43ca8c770c5a 0x17ec17b87f10fde 0xc9432984dd083a)))))))) (q (q (q (q (q (q (q (w 0x824677403184a2 0x119c01880c50976 0x8b414e85fb083a 0x5ca018c257022a) (w 0x3c05b80e90186 0x2382007c0650066 0xe4c2d540338302 0x6bc4c240b79226)) (q (w 0x244c54a87770a36 0x30e17f895b0eda 0x6bc56180b709f5 0x146c4c284d90cea) (w 0x5dc0618e330eee 0x4543e183d90a4e 0x263c43288a712b6 0x45404140b79252))) (q (q (w 0x174c1b78cee8107 0x256c20e83488187 0x26141ad8a0a81d3 0x1ddc28d89c71406) (w 0x3a4489838d0686 0x2dc293829d0106 0xcc494898f05fe 0x219433388a712b6)) (q (w 0x19400788fb11c2 0xce26d81a4801f 0x20e2a7810900bd 0x33dc410832f0815) (w 0x52403c80751036 0x29f410c81bb03e6 0x9940ee83a4816f 0x1bdc15385dc81d3)))) (q (q (q (w 0x20ca078c26d01e2 0xc741fc4109929e 0x6a0a4c00f0d7e 0x94c136887d191e) (w 0x149c0b889ed0f96 0xcc14f897111a6 0x283c3eb88cb139e 0x1afc33b86630cf6)) (q (w 0x21f45eb4173919a 0x13744b880670f96 0x70c0198653053e 0xa3a0bbc6770656) (w 0xe2c0b787cb0492 0x3ec2f98b8513da 0x6e4598808302a2 0x273c0bb88cb13f6))) (q (q (w 0x149c1f28a070fae 0x20340b988d30ff6 0x23842e286bf111a 0x5ce0078149119a) (w 0x139c33180510ff5 0x5de466888d101a 0x1fec02886c907c9 0x1afc446817302ee)) (q (w 0x20344708149119a 0x173c114405189ce 0x24c14d41498dde 0x8f429a826b0ee6) (w 0x524172825504da 0x19dc0328a0509b2 0x132c19183731012 0x24e00780510646))))) (q (q (q (q (w 0x12120a4c06510c9 0x6e4427417380ca 0x4741198077084e 0xf6c3fe886310a2) (w 0xd54273806501c2 0x38619180e50cee 0x4541ba80b90691 0x24c070895b0292)) (q (w 0x3e00780510646 0x2812028c337071d 0x41c27e409399da 0x24e2a7809281c3) (w 0x19fc2e985f30d46 0x3a3c02a87d7139e 0x2564294886281cb 0x68e0d3891882ef))) (q (q (w 0x223a0d2c52712cd 0x1dbc68180871b22 0x1bac02483af0182 0xadc0bb81a50cfe) (w 0x109419b837d1d1e 0x273c3f089f11406 0x1543ea89c70fae 0x28414582be810f)) (q (w 0x5f403a8cef1066 0x8640dd81f30306 0x31c083808700be 0x39423085cb089e) (w 0x17cc6184075801e 0xf1c61840878ba6 0x211c04b888e81cb 0x35542b181a90156)))) (q (q (q (w 0x271c4f889cf0092 0x1543ea87e10fae 0x3044884097878e 0x27c4501842511f2) (w 0x1f544e380490fc2 0x304032884e8157 0x1f545018425138e 0x2b3c02a87e113e2)) (q (w 0x1f544e3804902c6 0x51c27b417780aa 0x5dc2e588ab09b6 0x3c747809700ea) (w 0x17440498a1c80eb 0xadc0d140938be6 0x7405581070822 0x3f204bc33706fa))) (q (q (w 0x213c5df80c70602 0x259c51388e51122 0x462055c0490346 0x17c27e80e71492) (w 0x1dbc04b80ab056e 0x1f844e389f10e9a 0x24c2e780550faa 0xcdc1be823f1d1e)) (q (w 0x94c12d82b3001e 0xc5c068409380ea 0x12419e833b0aaa 0x1f5c4e389f1139e) (w 0x17d402a87d50fc2 0xf1c07281a90bf2 0x3a3c03a823f0126 0x26c3f04075801e)))))) (q (q (q (q (q (w 0x1a7416940938faa 0x1d603a8148812f 0x6a404dc5fb1861 0x2ae0078075078a) (w 0x256c453824719b9 0x1f843a6898f10ca 0x2ac74781250cf6 0x3a03ac00f00ea)) (q (w 0x177c2fb405180a2 0x342c67785630566 0x8b40248d550aaa 0x3ac4e389f1139e) (w 0x1f843eb80e701ea 0x118402a804f0faa 0x19fc0cc83c7010e 0x35c45240ab8626))) (q (q (w 0x30c43f085fb13e2 0x2ac068c3c500aa 0x3d622784f68157 0xf1c3aa854f13da) (w 0x94c12d82b301f6 0x14405580d1047e 0x1d40078e8f0626 0x223a055c6d300a3)) (q (w 0x1f5c408819904f2 0x3582068c8f900aa 0x1f5c4e780d1078a 0x3ea068c8f900aa) (w 0x96c44782b3079e 0x34207ec81104a6 0x3c74780510156 0x27c0a8405180ea)))) (q (q (q (w 0x2b2c505409f81ce 0x244c6a085cb02c6 0x7e4561822509f6 0x19ec3ea834909b2) (w 0x256c0078e8d024a 0xcc425887e88157 0xeb44898d41051a 0x24f44df819b044a)) (q (w 0x2ac07381130206 0x1f544e3819909ce 0x49433d87e113e2 0x5a2055c00f1d1a) (w 0x9340c382c3016a 0x642e888490522 0x8b46bb8a0b1066 0xccc09a822509f6))) (q (q (w 0x1f8c15980e71226 0x94c12d8a491942 0x1f844f880ab047e 0x87c09281990cf6) (w 0x2ae47d800f1d1a 0xc0c0b48b870375 0xe541e1805700be 0x23ec45382f916ca)) (q (w 0x1f843a689f1043e 0x263c09283370cf6 0x19ec3f089f1013e 0x3a3405588fb024a) (w 0x3c747807500a2 0x10c203ac17300a3 0x3a3c02a8e610026 0x1f5c02a409f801e))))) (q (q (q (q (w 0x14404f40ab9352 0x22ac18f409f8da6 0x194432682b302de 0x54407d805f045a) (w 0x15421880ec816b 0x2d41e9888e81a3 0x239c408808708c2 0x3f43fd408781a2)) (q (w 0x21e0688337010e 0x494273811d0ff5 0x3444738811066e 0x3a3c04f8041010e) (w 0x1d603a800f00a2 0x20f4494801307d5 0x3a3c028807511f6 0x13641f84051801e))) (q (q (w 0x13fc27c8cef0b96 0x21e1e7884680eb 0x244453881c30ca5 0x9941be820e813f) (w 0x3bc3fe8086816b 0x2d41e381a9009e 0xf742004087866e 0x5ec036884f03d6)) (q (w 0x2144536824f108e 0x1f844de89f100ca 0x1fec092805f0cf6 0x3a3c0288a93010e) (w 0x24fa05ac00f066e 0x3b433d80650ffa 0x21c3fd80b51a8a 0x1447478125066e)))) (q (q (q (w 0x34a043ca93001e 0x201409540b584ca 0x2d40d485fb1d0a 0x2a4c0078051024a) (w 0x91c0a540b5810e 0x3b4032884701a3 0x3c04383c5016a 0x214a043c6a1159e)) (q (w 0x21e04380b580ca 0x1ae422784f50fe9 0x34e19080531336 0x3be54980650571) (w 0x3f602982311199 0x2622043c0870291 0x34e190897101a6 0x21a083c1e30e35))) (q (q (w 0x3514076408781de 0x33fc11f876e8233 0x250419585d30257 0x3c42274149865e) (w 0x93a078c6770ba6 0x1f8402f80b713e2 0x218c55b80b7879e 0x5be24288470ffa)) (q (w 0x5bc0b9ce8510c5 0x2a4c0328865108e 0x5be0078e8f010e 0xacc3e5832f0079) (w 0xc844b880d30cee 0x1bdc1cf8a1082ef 0x21f4196826d04a6 0x5de069805302ee))))))) (q (q (q (q (q (q (w 0x5ee02983d50739 0x1ae20b7c0ef02dd 0x5ba0bec05305a2 0x1bdc00d416f816a) (w 0xacc43e826d04a6 0xf3c070401b89b6 0x2e5c40a8a270ae6 0x27c32981c31122)) (q (w 0x25c4159876f0292 0x33bc2e9823f0f56 0x38612f815a813f 0x2a4c43180b7140d) (w 0x1ff40928087108e 0x194c0e7809e816f 0x27c40a4841f0036 0x19dc4b88a070fc2))) (q (q (w 0x27e092816f010e 0x1cc0198e99109d 0x29b4549809f0be6 0x4940438677016e) (w 0x1ce0328865001e 0x21940398173108d 0x19605a800f00ca 0x1ce305860519b1)) (q (w 0x379a032c0ef00c9 0xc843c78161061e 0x139c0768061022e 0x233a043c0530cee) (w 0x39dc18883130996 0x1f5402a409f91d2 0x19543318065013e 0x31dc3b6409f928e)))) (q (q (q (w 0x1f543f081d3137a 0x198c032811500aa 0x2d647483d90caa 0x225405a8645119d) (w 0x19fc04f891707b2 0x23a44a386630caa 0x146028844b089a 0x3c49d851b1259)) (q (w 0x90204fc065063a 0x3c205ac2b70502 0x52405a81370256 0x1f843eb89f1139e) (w 0x267404f837700aa 0x19418e846712e2 0x39412040b580a2 0x3940cc40b7856e))) (q (q (w 0x144032809f016e 0x260a05ac0b50be6 0x270474280b78a32 0x2442072c065063a) (w 0x74096826d1afa 0x1f842fd89f1114a 0xf1433b80551862 0x87c0478377026e)) (q (w 0x27c05a80e500ca 0x31e425f401d80a2 0x662047c315075a 0xa840478241056e) (w 0x1f842128a0313e2 0x244c4c78ab70faa 0x20f47478663133a 0x229c0ef80a3128e))))) (q (q (q (q (w 0x14404f8065003a 0x19418e85ac811f 0x35f424e8912816b 0x4dc13887e304da) (w 0x229c10d808f016a 0x27c747801d03be 0x19402883770cee 0x23e08a81e6803b)) (q (w 0x13e204fc8cf001d 0xa0400d854f02a2 0x27c44e781490d4e 0x19ec4b887e10fae) (w 0x39843a580130be6 0x144047809f0cc6 0x19fc00e865500ca 0x22441258906816b))) (q (q (w 0xc5c18c833b1202 0x342c07381970aaa 0x194c27c82bb01f6 0x5245b381710036) (w 0x1f5c4f8874d139e 0x17d433d89710fc2 0x3b43a585f30bf2 0x19fc05a80410ff6)) (q (w 0x7433186770caa 0x194028808f013e 0x4c41e58016816b 0x26f448988a7076e) (w 0x1fec55b87e1015e 0x251c41e8e6f013e 0x14404780b51252 0x80a00bc01d00ca)))) (q (q (q (w 0x244c453827500be 0x5c55b87e1015e 0x39bc41e89471252 0x194047809f016a) (w 0x24ea00bc01d00a2 0xc8c49680b90a36 0x3c04f8375022a 0x17ec3a540af80ca)) (q (w 0x216c07683370ff6 0x7c41b240b5815e 0x26f43a682f304ee 0xba452887e1062e) (w 0x251c12382f7156e 0x3b405a88a7107a 0x5c0578e8f10b6 0x1441aa801d0cc6))) (q (q (w 0x281a00bc065029e 0x24043428c250faa 0x251c03b86670caa 0x53c007809f11d2) (w 0x7600b825100ca 0x25c4061812f090d 0x156c0df405184a2 0x183c30386a90a9e)) (q (w 0xc4419e40778be6 0x144159823f0ca6 0x85c3f4807712e2 0x14612880650386) (w 0x119c4b887b91415 0x85c3f4805100ee 0x32a028c0650386 0x4944a189110712)))))) (q (q (q (q (q (w 0x6543428ccc816b 0x90c05a8d0300fe 0x365c5f384130496 0x27c42128d1500a2) (w 0x1243eb89cf0fc2 0x49433d87d5138e 0x149c60b40518c7a 0x181c0df8147016b)) (q (w 0xacc1788e568173 0xf7405c897100ce 0x1940a8821100fa 0x1441d783c7199a) (w 0x70c10b83b880a3 0x8fc21e407d84ca 0x2e64f8822d1942 0x26c43f080e70be6))) (q (q (w 0x2244342867b0826 0x30e6cb83c7024a 0x104c3f080e70171 0x24446cb81250cf6) (w 0x2342b385c08173 0x2e63e080b88197 0x1241e782dd1201 0x2e45b487d5138e)) (q (w 0xf1c03e80c30196 0x144132821f0332 0xcf2028c25100ca 0x194c18888371792) (w 0x1dc4b880670566 0x70c128806507ba 0x2e61db863c80ef 0x1f5c4f889cf00ee)))) (q (q (q (w 0x39840098a070fc2 0x14419b87fb024a 0xb74492809c80ef 0x281c3eb89cf0faa) (w 0xbfc41a409d824a 0x27444888e51202 0x2b468a8d0300fe 0x271c4de89cf0092)) (q (w 0x281c3ea87e10fae 0x1dc6cb8df71cc2 0x3a3c02881250ff6 0x1de00e8337002e) (w 0x4bc04b8ac3090d 0x8945ee409789b6 0x1eac11f82b30296 0x25c40338cef0ba6))) (q (q (w 0x30e0328251012e 0x183c30380c50919 0x94404b80c30be6 0x24041e740c580ca) (w 0x20c02f889101df 0x104c073822d00ea 0x273c02480c51b2e 0x281c3ea87d7138e)) (q (w 0x1dc02080ed0ff6 0x49419b801700a2 0x3a34028c01d1d1e 0x1d610f807c80bf) (w 0x1de3078607189d 0x25c03a89290186 0x1f8a03ac06504a2 0x10f412985cf014a))))) (q (q (q (q (w 0x87c065807712e2 0x244c040892904ca 0x251c47d805f00ea 0x5c0328051107a) (w 0x60404f401d803a 0x2d94452405180ca 0x3a1431e405f91f2 0x19ec3f089f100be)) (q (w 0x740288125078a 0x24b2028ce8d0caa 0x47203ac00f0a4e 0x20e4028077912a) (w 0x139c3fd8e851cc2 0x29603a8337024a 0x24a4061c0d1114d 0x14403a80a511f6))) (q (q (w 0xc448b4051803a 0x17ec16d8901031e 0x251c12b88951286 0x194007809f11d2) (w 0x14400e801704a2 0x38413d80a08063 0xa541108cef04ce 0x99410f82170526)) (q (w 0x19412880970386 0x139c742808280eb 0x30c47d4083824a 0x10407687fb0106) (w 0x7400b833700ea 0x9fa03ac03100a2 0xb3c162812707ce 0x1d7428d89c71306)))) (q (q (q (w 0x17e092895900be 0x3a142fd8e991121 0x23e2050c3c5024a 0x365c1e280a100be) (w 0x17e032821f04ca 0x1c242608261036d 0x244c5778763058e 0x99402f898f114e)) (q (w 0x3a3c00e8065043e 0x5c02880750062 0xcdc04187fa80bf 0xe3400a408381da) (w 0x20c41e894711f6 0x1d402f804101da 0x7402880311d1e 0x3c28c893a803b))) (q (q (w 0x3e00e8065063a 0x9e410881510015 0xc644888151202 0x1a1468586510035) (w 0x273c06e8031062a 0x1f843eb89f10e9a 0x267405b81250cf6 0xc61098065063a)) (q (w 0xc7401885191c01 0x3c7478065133a 0x1941b6801d002e 0x3a018c01d002e) (w 0x16b400e803101ca 0xcfc00e8065063a 0x3e00e801700ca 0x6c0e6835d12e1))))))))) (q (q (q (q (q (q (q (q (w 0xcac01981c30ca6 0xc5404e403184a2 0x2d9c681807f199a 0x26f43a689cf015a) (w 0x49450387e10fae 0xc46fb80ed1d1e 0x19404787fb013e 0x1060078017003a)) (q (w 0x1d0c01386d5180d 0x303c0d58ab10e1e 0x7f44de89f10e9a 0x19ec5bb8a510fc2) (w 0x20f4453891305fe 0xd540a787fb0082 0x37dc0768e8f024a 0x27c00780170062))) (q (q (w 0x9e00e8065011e 0x3ec23089410035 0x3ba00dc0650056 0x832015c891102a) (w 0x2ddc52887d7033e 0xac10382ff140e 0x31d437e402b824a 0x7d40f689bd13e2)) (q (w 0xc5452887e101d6 0x244c17f867b16ee 0xac41e8947114e 0x37dc07681250ff6) (w 0x9c1e8801b013e 0x23c04f8e8f0062 0x3c00e801700ca 0x9e057801c8037)))) (q (q (q (w 0xa542d1813b0095 0x70c50586df0526 0x194195803303f6 0x3c00e801704a2) (w 0x2a84489402b8036 0xcdc3fd80a1114e 0x3a3c0158031824a 0xae00d8027001e)) (q (w 0xce0928e8500ed 0x1ac17e86610981 0x2d9c0e48033114e 0x1f844de874d0342) (w 0xc41c1867b14a2 0x4941aa84e70ff6 0x216c07683371812 0x6c0138e8f0056))) (q (q (w 0x3e00b801d001e 0xc8402986c90489 0xd1c0f2401781a6 0x61c0eb401b8cea) (w 0x10a421782910586 0x212400c8833049a 0x1f2200ec103026a 0xacc00d801d0a32)) (q (w 0x41c4b8806502c6 0xc8402982450e36 0x7608b857f0ada 0x104c66680090da5) (w 0x1243f089f117ce 0x19ec3ea81d3138e 0x3332004cd970cb2 0x91400e8009075a))))) (q (q (q (q (w 0x754190817d00a6 0x3c00b80d3020e 0x2304605873c8013 0x5e007832100a6) (w 0x240078c0b0e35 0x1ddc0d788da803b 0x232c6e78ac70a36 0x1cf2013c8c911a6)) (q (w 0x3c1908053003a 0x1cf42b680b4803b 0x14c1f9840f0086 0xae0078321003a) (w 0x223c44980811121 0xeb447f4031912a 0x1240188e4501da 0x1f543f089c7137a))) (q (q (w 0x1fec36486590cf6 0x5b40698385061a 0x194004801d0056 0x34b2004c00f070a) (w 0x174c187801d8a32 0x9142b6857f02c2 0x14c032831d022e 0x3c19080090cee)) (q (w 0x224448088ee8057 0x26f41c28017032e 0x1f843a68b6713e2 0x1fec09286590cf6) (w 0x5dc015808701a6 0x5b200bc009001e 0x1fec32c80170172 0x21c069838500ca)))) (q (q (q (w 0x3c00481770056 0x25c561801a8013 0x5e032867509b2 0x1f844f88b6511e9) (w 0x2403086630cf6 0x139c2368c6f0cb2 0x8c400b89c100ca 0x224200bc00f00a6)) (q (w 0x27c40af888f03f2 0x196433d87d50fc2 0xc440c086c900c2 0x19427384d91416) (w 0x5c331800900a6 0x365c174401b801e 0x31bc03086590057 0x139c00d89c10302))) (q (q (w 0x5c007800900ca 0x6e2e585b2802f 0x3c02980170461 0x1cdc6e280b4802f) (w 0x78c128809707ea 0x5c007805300ca 0xce206800e8063 0xc0c3f5822f0319)) (q (w 0x15b411181c713da 0xcc3058605066a 0x14c03281810062 0x3c00b81e304a2) (w 0x33846e2801c8063 0x78c02983f50e6e 0x181400d8334803b 0x78c02980330c16)))))) (q (q (q (q (q (w 0x5c1288031003a 0xa8c1a9401b801e 0x19400d811506f2 0x6e007801703c6) (w 0x6c10f80cb0235 0x3c032801703c6 0x1964174863c802f 0x2427386c900c2)) (q (w 0x3c0298a0b0622 0xab419387928037 0x282c561801b022a 0x14c032867509b2) (w 0x63200dc999001e 0x3f200ec50d027a 0xd84447403185f6 0x3b433d881111d2))) (q (q (w 0x198c0308659009e 0xc445e80268067 0x3ec0738033119a 0x2427384db045a) (w 0x5c007801b00ca 0xc63b5873c804f 0x6c00b8053004e 0x1e240884027801e)) (q (w 0x15d41c58027022a 0x6e00780650036 0xc0c4f6801d0fd5 0x13642b68223012e) (w 0x9e29387ae803b 0x33ba019c3310666 0x4e2020cced17da 0x8ec1bd84510206)))) (q (q (q (w 0x181412485f106de 0xcc020857f066a 0x2b0c0298a0b002e 0x6c128801d09b2) (w 0x1e4a00bc065001e 0x5c08a82ad0456 0x14c03284d91586 0x5e00d8251001e)) (q (w 0x266200ec1131b55 0x182c66c4017802e 0xce02986b917da 0x7ba020c60506dd) (w 0x23404b820b077a 0x5c031811b0196 0x3c032801b04a2 0xcbc00e8486802f))) (q (q (w 0x136c2b68a11007a 0x6e33b805300ca 0x23aa01fc03f1415 0x10e5f6803319de) (w 0xca025c05300e5 0x3c00b86770036 0xcbc00e80f48067 0x1940198651065a)) (q (w 0x3284486401d802e 0x19ec3f089f10a32 0x35f40b586590cc6 0x13c4244823f04da) (w 0x86c05380dd15a6 0x24d401e804b19b2 0x19dc00e82d10afe 0xddc00780530036))))) (q (q (q (q (w 0xce0328017063a 0xcb41978ac3004d 0x5c03280330ca2 0x196405c80868067) (w 0x7401987fb05a2 0x76364800f002e 0x168c0ed80910615 0xddc18e81e30672)) (q (w 0x6c004805300ca 0x5440214033801e 0x7dc33b801b00ca 0x19640438c0914a2) (w 0xfc57086c900c2 0xcc007805309ce 0xce00b8009003a 0x34bc26c8e651415))) (q (q (w 0x784154403f80ca 0x8dc137829703f6 0x2b4c12485f10bba 0x2401e804b19b2) (w 0x14c01f801b0cee 0x1772021c00f0afe 0x181412485f10612 0xcbc19580270022)) (q (w 0x119c2bf8043065a 0x19dc004801d0066 0x14c00b803f0036 0x12c0bd4009801e) (w 0x3c00d86770646 0x1ba40188062803b 0x6c00e80090236 0x260078053002e)))) (q (q (q (w 0x854102824d07fd 0x322007c185037a 0x14844be40178012 0x760048b2a8037) (w 0x12447980c11215 0xc62908098804f 0x3982019c13d02cd 0x10e004803f80e2)) (q (w 0x3172028c0051251 0xcc419405f8012 0x25e401a8433086e 0x2d64252846302aa) (w 0x1ad435c80090ba6 0xac4087403380a6 0x69c00787c080cb 0x48c48884ad02ca))) (q (q (w 0x346c1a9406b8832 0x1ce519810d146e 0x4a2007c2d5001d 0x234436180a305ae) (w 0x11203ac3cb049a 0x1eec44d87970c3a 0x340c00a876907ae 0xb7c42c8396802b)) (q (w 0x20cc134817f05aa 0x3c07b40458872 0x9a2007c60f0c0e 0x11203bc307049a) (w 0x21740da80bd00ea 0x8645b9830d06fa 0x11644f88f3126e 0xad42a783691005))))))) (q (q (q (q (q (q (w 0x123c2fc895f143a 0x2c41f4815680eb 0x17d430b8687080e 0x114a03fc67f08ee) (w 0x20632684e1056a 0x18ac36085370b29 0x1c5c23587a913ce 0xfa43cc804d0e06)) (q (w 0x164014808116ae 0x16c125827d1492 0x280c189801f0006 0x174a001c675033a) (w 0x8fc0858169006a 0x234452f8081024e 0x7e0a783a70382 0x101c05985f900dd))) (q (q (w 0x80402e84c90602 0x1e5438987390a3e 0x1e5c02e84168053 0x31c26b8075069a) (w 0x24dc38f86f913ce 0x1f5433f8009105a 0x1e1c02a87df0f1a 0xd40038132806b)) (q (w 0xc00f83e90052 0x24dc4bb867500fe 0x19fc1898009105a 0x1d344f88a03138e) (w 0x1e543ef878d0fc2 0x1543ea819d0fba 0x3c022851b029e 0x27c43a6802712f6)))) (q (q (q (w 0x1f844e384251406 0x254c33f80550faa 0x24dc479897d113e 0x10640048b73061a) (w 0xe00b801d0432 0x167409e89b909a1 0x1c28b8e00800f 0x1dc4488c4d012a)) (q (w 0x27c457180c100d6 0x271c2128a031cee 0x20cc02a87d50fc2 0x240918165060e) (w 0x9cc18982190832 0x245b980170006 0x2392003c01d061a 0x48c274816500ee))) (q (q (w 0x204447488fb111e 0x86420c8003000e 0x35a001c017003a 0x23cc4be889f0156) (w 0x9cc291802e800f 0x2dcc00b8003000e 0x1446640038012 0x352002c00901aa)) (q (w 0x2400180078f8e 0x3e0e581b68007 0xa7c2168bd70492 0xeca00fc2d505be) (w 0x99c1578833044e 0x9e2e0821904ca 0x994128807d003e 0xbba00fc01d0432))))) (q (q (q (q (w 0xb6c3ee88cb0f2a 0x7c0e885fb140e 0xc3400e800904ca 0x3fc3e5401f9192) (w 0xa61ee823506d2 0xb7c14f806717ad 0x19b4465802905aa 0x23340c8863f03de)) (q (w 0x232446788e1003e 0xc00e800911b2 0x73c303800e803f 0x48c07b400f8492) (w 0x9c16a82df035a 0x944004807d001e 0x7410c82650832 0x2dac7428b6e804f))) (q (q (w 0x9c014c0390132 0x9e00f80030012 0x622017c18901d9 0x25201ac0ed029a) (w 0x52022c8e91262 0x2a2470f803717ca 0x224c44a888f1132 0x102200ac00901aa)) (q (w 0x12cc23540378012 0x1124223892d121e 0x155c0368e1f07ae 0xdc29280130776) (w 0x54022800901aa 0x273c3c687950092 0x1f7c3ee89c7137a 0x19ec3ea87e10fae)))) (q (q (q (w 0x240e880d5061a 0x9c00480d504e6 0x2dcc00e8003003e 0xf3c4bd40038012) (w 0x5649b882d113e 0x2400a81b312ad 0x5c00180090072 0x7e00480388007)) (q (w 0x9e004811f1895 0x51401bc3790731 0xde01b8c4c808b 0x2262024c10506c5) (w 0x1145ba404d850e 0xde0048036808b 0xde40b386470f09 0x1f4c1a28ba3021a))) (q (q (w 0x11f4244848708a2 0x98c62640598092 0x345c02b826100b2 0x95412e827d04ee) (w 0x18b430a8037047e 0x17ec70882f90a9e 0x1e540268045123e 0x1f5c3ee874d139e)) (q (w 0x2402a81d10fc2 0xde10c80270caa 0x9c01b80090f8d 0x289a01bc01d0006) (w 0x28cc4b08a37100e 0x2dd40a2837915aa 0x26c0e84027804e 0xdc01380458792)))))) (q (q (q (q (q (w 0x3ca013c0090006 0x36c20480270012 0x14941f740278012 0x1ca01bc00912fa) (w 0x17f41fd404d86f2 0xf84044817508aa 0x36ec51b855280af 0x256c01680571226)) (q (w 0x1f5c50684251406 0x1340e88ab70faa 0x20f401b83f706f2 0x244be8657128e) (w 0x25f402888fb114e 0xc00e8009004e 0xca408288ac804f 0x9945ba8020806f))) (q (q (w 0x352028c009009b 0x9c028805996ea 0x146004801d0006 0x28dc1a982db199d) (w 0xcdc086835f1466 0x1c7202dc5fb06f2 0xe043f68a0d16da 0x5e402d856100bb)) (q (w 0x99410f839b0042 0x8600481d10caa 0x345c222866d0f9d 0x445f782bc80b7) (w 0x8c16a82df0326 0x460f7807906d2 0x1fd4008805b0471 0x5143b68037115a)))) (q (q (q (w 0x24043174011821a 0x26f44e7879511fe 0xb7c1b78018806f 0xab4645804908ce) (w 0x2c6c1a8883f0b9a 0x7bc12881c3064a 0x1f72024c10d0f12 0xb6c3f087d7006e)) (q (w 0x3540a78667140e 0x14401080110bf6 0xc00e802703a2 0x8406a871d0012) (w 0xc00e802700a2 0x9c02880490012 0x482008c01d0006 0x2594080845300d2))) (q (q (w 0x70c1928b430ca6 0x20542694037828a 0x199c40388ff1202 0x94401b871d0caa) (w 0x4400480d503a2 0xc01380510042 0x442b0805d003a 0x1954028802101aa)) (q (w 0xc00e802703a2 0x1c6a001c01f0012 0x2d6440b40118dd2 0x45c47f85d312c6) (w 0x3e452f83ad047e 0x74400088cd01da 0xea400880d50596 0x1ada00fc0090642))))) (q (q (q (q (w 0x1ba4010c05305c2 0x3e41e1804e804f 0x15a403d40379196 0xc4c17440498c0a) (w 0x14646c889f00c2 0x12202dc3c302b1 0x14c4e98e831b8a 0xb402b40498dd2)) (q (w 0x2b8c0ac888d11a6 0x109450181d313e2 0x283418d83b1138e 0xdc3ea87e10fae) (w 0x14402481d1156e 0xaa016c027061a 0x232444781530092 0x245b986e9005a))) (q (q (w 0xae00e8003003e 0x1ae40f782e70ed5 0xb8447f80e707de 0xf0c1d58a5f0a4a) (w 0x233444980ed048e 0x35416581d10002 0x14c350801f0056 0x7e004801d0006)) (q (w 0xa54149808d0669 0xae031825100a6 0x3a0c2f283910075 0xb60318053042e) (w 0x22a01bc15d0669 0x92419a403b80a6 0xfbc4bb815d06b2 0x25ec4a984cd0a36)))) (q (q (q (w 0x14c3508009113e 0x9c031803b04a2 0xdc4aa4049820e 0x98442b8517036e) (w 0x271c45a85230a4a 0x5c024805b0eba 0x9c083825100a6 0x18c01d802b0796)) (q (w 0x7c004802d01e6 0x3a0a016c01d0006 0x23466c403785c2 0x352024c2950526) (w 0x39ea028c00905ea 0x13c3f0888f13e2 0xf0c07c80ed0cf6 0xc34460803700a2))) (q (q (w 0xde00480d500c6 0x3c3598569017d 0x18c12880530642 0x23341b888ca801f) (w 0x18c010404f911a 0x3e42094021803a 0x13c6cb80210786 0xdc01583cb001e)) (q (w 0x18c01d802d01aa 0x241868b73003e 0x1ea007c01d0006 0x1ba4067803b0bca) (w 0x15a4025401f8012 0x2e9a010c3251d06 0x7c06a84b90002 0x74001800f0012)))))))) (q (q (q (q (q (q (w 0x86010840c8003 0xa6433d86151349 0x14c2b4808d0d66 0x2f5433380630cae) (w 0x18c01d88e71126 0x170410e82988057 0x9440298569011a 0x10ec020402d80c6)) (q (w 0xf341b8403780c6 0x2fec5ee8b970cce 0xac29283ef005a 0x76401d8021006e) (w 0x195c000825100c6 0x3c25c801f01aa 0x7400480030d42 0xe0048c4c8003))) (q (q (w 0x1d341e580e70015 0x2e3f080930826 0xc1c49a814107f9 0x106433b8165060a) (w 0x48c108836906ee 0xc54005400f8832 0x227c6fd890b16d2 0x13a2005c937105a)) (q (w 0xcb45138e770eea 0x24d40a087d50622 0xda4182830700aa 0x2c091800f02ca) (w 0x106433b8009133a 0x2e331821106ee 0x15441c89430315 0x2c04c8b6b1d0a)))) (q (q (q (w 0x2dcc00b80390012 0x2e00180010012 0x8441bb81090871 0x6a007c0010426) (w 0x24364800f0062 0x5a007c0030016 0x3c13282410052 0x400180090016)) (q (w 0x355453b87ec8017 0x3e1e180990ac2 0x2400a810902c9 0x3c10f83770832) (w 0x7401c80170012 0x2c00180010012 0xc1c1d18832801f 0x1484132821f06d6))) (q (q (w 0x561bb8009002a 0x2400a8031067d 0x148419f4015802e 0x2c007801512fa) (w 0x2e00180090002 0x5340178e6103dd 0x2c004800501b6 0x36c46640058006)) (q (w 0x3c06d8118801f 0x160058009000a 0x24b2007c0090069 0x4c5b580950a46) (w 0x281c3f0874d16ce 0x2a46034015824a 0x1ce43a081ff010a 0x31a40e48d9109aa))))) (q (q (q (q (w 0x26f44f8874d0262 0x1f84528824b0486 0x229c33d82ff019a 0x4c00a883d128e) (w 0xfc0f781d1001e 0x2dcc1aa8051024a 0x2400580d5029e 0x2d7a007c0010006)) (q (w 0x2b92009c1250366 0xbb43cd82d90a46 0x7d40f6813118f2 0x29444de89f10f2a) (w 0xbfc5bb87e10fba 0x20f44a388a70cf6 0x3b403881d10026 0x14409280f91a8a))) (q (q (w 0x2c06a8005001e 0x41aa800916e6 0x143b28002800b 0x24022400b8002) (w 0x315c1b983231012 0x2402385e30012 0x24549804c801f 0x2c0048059001e)) (q (w 0x47a005c001000a 0x941f1400f8012 0x148c28b8955027e 0x2c007837503d2) (w 0x192002c001000a 0x2fdc21a80230bae 0x379c06f80e301b2 0xcbc00c8463007a)))) (q (q (q (w 0x1c6c33b8009001a 0x2e08b82c10362 0x1d3419d84af0175 0xbe433d87e113e2) (w 0x1844bd8125048e 0x24dc41688d9113e 0xcc4bb400d829e 0x241b3851910ee)) (q (w 0x148408b8321004e 0xc00280270016 0x1484006400b8002 0x245b980270016) (w 0x50a005c0050006 0x241958d2707da 0xba2006c0530cee 0x3e44f890b062a))) (q (q (w 0x44290805f0021 0xc541748b6a8023 0x3e1e1800f173e 0x71412480e900f5) (w 0x1ba401d8017001e 0x2c00680111656 0x245b9800500a6 0x1a005c0010006)) (q (w 0x18c38d40078012 0x2c0028043000e 0x24005803e801b 0x1c03186b6801f) (w 0x14029800f05c2 0x7ec02440078016 0x2ddc01d8311173e 0x3b406d80630826)))))) (q (w 0x1441e180f9001e 0x2c06a800d000e 0x14c00086770012 0x28d44f24007800a) (w 0xe7400183750696 0x1402980070646 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h84 h94 h100 h116 h120 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2369363 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3897,(R u1 Z5 1),(R u1 Z5 1)⟩,Z781,Z1591,(R Z2776 u50 50)⟩,⟨⟨(R Z296 u69 69),Z3972,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1025,(R u101 Z1892 101),(R u57 Z3110 57)⟩,⟨⟨Z469,Z4051,Z469,Z469⟩,Z1201,(R u44 Z2177 44),Z3327⟩,⟨⟨Z631,Z4140,Z631,Z631⟩,(R (R Z1446 u84 84) u124 124),Z2373,Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3914,(R u1 Z36 1),(R u1 Z36 1)⟩,Z804,(R (R Z1631 u28 28) u64 64),(R u115 Z2845 115)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3991 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1083,(R u101 Z1934 101),Z3158⟩,⟨⟨Z488,Z4070,Z488,Z488⟩,(R u57 Z1253 57),(R u60 (R u44 Z2235 44) 60),Z3390⟩,⟨Z667,Z1499,Z2420,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3937,(R u65 Z71 65),(R u65 Z71 65)⟩,Z865,Z1657,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z369 71),Z4010,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1125,(R u101 (R u71 Z2000 71) 101),(R Z3232 u64 64)⟩,⟨⟨Z531,Z4090,Z531,Z531⟩,(R Z1312 u28 28),(R u101 Z2311 101),Z3500⟩,⟨(R Z704 u94 94),Z1516,(R Z2484 u108 108),Z3825⟩⟩,⟨⟨⟨Z163,Z3953,Z163,Z163⟩,Z917,(R u114 Z1758 114),Z2999⟩,⟨⟨(R u65 Z430 65),Z4032,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1165 71),(R u121 Z2106 121),Z3263⟩,⟨⟨Z580,Z4115,Z580,Z580⟩,Z1373,Z2348,Z3566⟩,⟨(R u71 Z746 71),Z1566,(R u37 Z2703 37),Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z790,Z1597,Z2788⟩,⟨⟨(R u7 Z315 7),Z3979,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1051,(R u101 Z1899 101),(R u57 Z3117 57)⟩,⟨⟨Z476,Z4055,Z476,Z476⟩,(R (R Z1230 u84 84) u120 120),(R Z2217 u108 108),Z3335⟩,⟨⟨Z641,(R Z4149 u120 120),Z641,Z641⟩,Z1472,Z2378,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3919,(R u1 Z44 1),(R u1 Z44 1)⟩,Z810,Z1639,Z2863⟩,⟨⟨(R u7 Z339 7),(R Z3998 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1100,(R u101 Z1939 101),(R Z3182 u64 64)⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,(R u121 Z1271 121),(R u44 Z2241 44),Z3424⟩,⟨Z682,Z1504,Z2435,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3941,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z876,(R u37 (R u1 Z1672 1) 37),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z389 1),Z4017,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1132 7),Z2030,(R Z3236 u64 64)⟩,⟨⟨Z541,Z4100,Z541,Z541⟩,Z1328,(R u101 Z2320 101),Z3510⟩,⟨(R u7 Z713 7),Z1520,(R (R Z2511 u50 50) u51 51),Z3829⟩⟩,⟨⟨⟨Z264,(R Z3960 u84 84),Z264,Z264⟩,(R Z943 u51 51),(R u44 Z1836 44),(R u57 Z3011 57)⟩,⟨⟨Z443,Z4036,Z443,Z443⟩,(R u71 Z1172 71),Z2124,Z3306⟩,⟨⟨(R Z594 u108 108),Z4119,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1389,Z2358,Z3574⟩,⟨Z754,Z1572,(R u101 Z2729 101),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,Z796,Z1602,Z2799⟩,⟨⟨(R u71 Z320 71),(R Z3983 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,(R u37 Z1907 37),(R u121 Z3137 121)⟩,⟨⟨Z480,(R Z4061 u120 120),Z480,Z480⟩,Z1235,(R Z2221 u108 108),Z3372⟩,⟨⟨(R Z650 u69 69),(R Z4164 u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1489,Z2388,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3923,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z821 1),Z1649,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4002,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1108,Z1958,Z3198⟩,⟨⟨Z509,Z4082,Z509,Z509⟩,(R u121 Z1279 121),(R u37 Z2278 37),Z3443⟩,⟨Z691,Z1508,Z2450,Z3769⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3945,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z895,(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z405 1),Z4021,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1143 7),(R (R Z2060 u100 100) u120 120),Z3244⟩,⟨⟨Z548,(R Z4104 u100 100),Z548,Z548⟩,(R (R Z1339 u94 94) u122 122),Z2332,Z3521⟩,⟨(R u7 Z722 7),Z1556,(R u114 Z2586 114),Z3841⟩⟩,⟨⟨⟨Z284,Z3964,Z284,Z284⟩,(R Z964 u84 84),(R u37 Z1875 37),(R u121 Z3037 121)⟩,⟨⟨Z454,Z4040,Z454,Z454⟩,Z1184,Z2150,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z598 u108 108),Z4129,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1393,Z2365,Z3596⟩,⟨Z768,Z1582,(R Z2748 u113 113),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3909,(R u65 Z32 65),(R u65 Z32 65)⟩,Z800,Z1606,Z2815⟩,⟨⟨(R u71 Z328 71),(R (R Z3987 u84 84) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1072 u69 69),(R u37 Z1914 37),(R u121 Z3144 121)⟩,⟨⟨Z484,Z4066,Z484,Z484⟩,(R u57 Z1245 57),(R u60 (R u44 Z2229 44) 60),Z3384⟩,⟨Z656,(R Z1495 u94 94),Z2411,Z3674⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3931 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z849 65),(R Z1653 u94 94),(R u57 Z2918 57)⟩,⟨⟨(R u71 Z365 71),Z4006,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1115,(R u37 (R u7 Z1974 7) 37),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z523,Z4086,Z523,Z523⟩,Z1305,(R u37 Z2291 37),Z3471⟩,⟨Z700,Z1512,Z2475,Z3816⟩⟩,⟨⟨⟨Z153,Z3949,Z153,Z153⟩,(R u114 Z908 114),(R Z1737 u50 50),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u65 Z422 65),Z4025,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1149 7),(R u121 Z2093 121),Z3259⟩,⟨⟨(R u44 Z559 44),(R (R Z4110 u100 100) u120 120),(R u44 Z559 44),(R u44 Z559 44)⟩,(R Z1363 u28 28),Z2343,Z3531⟩,⟨(R u71 Z739 71),Z1560,(R u116 (R u115 Z2630 115) 116),Z3860⟩⟩,⟨⟨⟨Z290,(R Z3968 u100 100),Z290,Z290⟩,(R (R Z994 u28 28) u52 52),(R u37 (R Z1888 u5 5) 37),(R u121 Z3041 121)⟩,⟨⟨Z459,(R Z4046 u120 120),Z459,Z459⟩,Z1195,(R (R Z2166 u108 108) u122 122),Z3322⟩,⟨⟨Z609,Z4133,Z609,Z609⟩,Z1432,Z2369,Z3615⟩,⟨Z775,Z1586,Z2767,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3898,(R u1 Z6 1),(R u1 Z6 1)⟩,Z785,Z1592,(R Z2778 u50 50)⟩,⟨⟨(R Z298 u69 69),Z3973,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1028,(R u101 Z1895 101),(R u57 Z3111 57)⟩,⟨⟨Z470,Z4052,Z470,Z470⟩,Z1202,Z2183,Z3328⟩,⟨⟨Z632,(R Z4143 u120 120),Z632,Z632⟩,Z1447,Z2374,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3915 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,Z807,(R (R Z1632 u28 28) u64 64),Z2847⟩,⟨⟨Z334,(R Z3992 u84 84),Z334,Z334⟩,Z1094,(R u101 Z1935 101),(R Z3179 u64 64)⟩,⟨⟨Z490,Z4071,Z490,Z490⟩,(R u121 Z1265 121),(R u60 (R u44 Z2237 44) 60),Z3395⟩,⟨Z668,Z1501,Z2430,Z3746⟩⟩,⟨⟨⟨Z87,Z3938,Z87,Z87⟩,Z866,(R Z1658 u94 94),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z370 71),(R Z4013 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1126 u94 94),Z2011,(R Z3233 u64 64)⟩,⟨⟨Z535,(R Z4095 u120 120),Z535,Z535⟩,(R Z1314 u28 28),(R u101 Z2313 101),Z3501⟩,⟨Z705,Z1517,Z2485,Z3826⟩⟩,⟨⟨⟨Z178,(R Z3956 u120 120),Z178,Z178⟩,Z919,(R Z1760 u100 100),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u65 Z431 65),Z4033,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1167 71),(R u121 Z2109 121),Z3293⟩,⟨⟨Z584,Z4116,Z584,Z584⟩,Z1374,Z2349,Z3568⟩,⟨(R u71 Z748 71),Z1568,(R u37 Z2706 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3902,(R u65 Z19 65),(R u65 Z19 65)⟩,Z791,Z1598,(R u114 Z2796 114)⟩,⟨⟨(R u7 Z316 7),(R Z3980 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1053,(R u101 Z1901 101),(R u57 Z3118 57)⟩,⟨⟨Z477,Z4056,Z477,Z477⟩,(R (R Z1231 u84 84) u120 120),(R Z2218 u108 108),Z3339⟩,⟨⟨Z644,Z4151,Z644,Z644⟩,Z1473,Z2380,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3920,(R u1 Z45 1),(R u1 Z45 1)⟩,Z811,Z1640,Z2869⟩,⟨⟨(R u7 Z340 7),Z3999,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1102,(R u101 Z1940 101),(R Z3184 u64 64)⟩,⟨⟨Z499,Z4078,Z499,Z499⟩,(R u121 Z1274 121),(R u60 (R u44 Z2242 44) 60),Z3425⟩,⟨Z685,Z1505,(R u44 Z2436 44),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3942,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z878,(R u37 (R u1 Z1677 1) 37),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z392 1),Z4018,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1135 7),Z2031,Z3239⟩,⟨⟨Z544,Z4101,Z544,Z544⟩,(R (R Z1336 u94 94) u122 122),(R u101 Z2322 101),Z3512⟩,⟨(R u7 Z714 7),Z1553,(R u116 (R u114 Z2579 114) 116),Z3830⟩⟩,⟨⟨⟨Z267,Z3961,Z267,Z267⟩,Z954,(R Z1841 u52 52),(R u57 Z3012 57)⟩,⟨⟨Z446,Z4037,Z446,Z446⟩,(R u71 Z1175 71),(R u44 Z2130 44),(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R Z595 u108 108),(R Z4124 u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,Z1390,Z2359,Z3579⟩,⟨Z758,Z1579,(R u101 Z2736 101),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,Z797,Z1603,(R Z2803 u120 120)⟩,⟨⟨(R u71 Z321 71),(R Z3984 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1064,(R u37 Z1908 37),(R u121 Z3138 121)⟩,⟨⟨Z481,Z4063,Z481,Z481⟩,(R u57 Z1239 57),Z2222,Z3375⟩,⟨⟨(R Z651 u69 69),Z4167,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1490,Z2401,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3924,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z823 1),Z1650,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z360,Z4003,Z360,Z360⟩,Z1109,(R u37 (R u7 Z1962 7) 37),(R Z3205 u122 122)⟩,⟨⟨Z515,Z4083,Z515,Z515⟩,(R u121 Z1280 121),(R u37 Z2281 37),Z3445⟩,⟨Z693,Z1509,(R Z2459 u64 64),Z3773⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3946,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u114 Z897 114),(R u101 (R u65 Z1703 65) 101),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u65 Z415 65),(R Z4022 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1145 7),Z2064,Z3253⟩,⟨⟨(R u44 Z550 44),(R Z4105 u100 100),(R u44 Z550 44),(R u44 Z550 44)⟩,(R (R Z1340 u94 94) u122 122),Z2335,Z3524⟩,⟨(R u7 Z723 7),Z1557,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3854⟩⟩,⟨⟨⟨Z285,Z3965,Z285,Z285⟩,Z971,(R u37 Z1879 37),(R u121 Z3038 121)⟩,⟨⟨Z456,Z4041,Z456,Z456⟩,Z1187,Z2152,Z3317⟩,⟨⟨Z599,Z4130,Z599,Z599⟩,Z1421,Z2366,Z3610⟩,⟨Z770,Z1583,Z2753,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3910,(R u65 Z33 65),(R u65 Z33 65)⟩,Z801,Z1614,(R Z2829 u51 51)⟩,⟨⟨(R u71 Z330 71),(R Z3988 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1073 u69 69),Z1931,(R u121 Z3149 121)⟩,⟨⟨Z485,(R Z4067 u100 100),Z485,Z485⟩,(R u57 Z1248 57),(R u60 (R u44 Z2231 44) 60),Z3385⟩,⟨Z663,(R Z1496 u94 94),Z2414,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3932 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z854 65),(R Z1654 u94 94),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z366 71),Z4007,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1121,(R u101 (R u71 Z1988 71) 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z525,Z4087,Z525,Z525⟩,(R Z1309 u28 28),(R u101 Z2304 101),Z3472⟩,⟨(R Z701 u94 94),Z1513,Z2477,Z3820⟩⟩,⟨⟨⟨Z157,Z3950,Z157,Z157⟩,(R u114 Z909 114),(R u114 Z1755 114),(R u57 Z2952 57)⟩,⟨⟨(R u65 Z424 65),Z4026,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),(R u121 Z2096 121),Z3260⟩,⟨⟨Z573,(R Z4112 u100 100),Z573,Z573⟩,(R Z1364 u28 28),Z2345,Z3534⟩,⟨(R u71 Z740 71),Z1562,(R u115 Z2639 115),Z3861⟩⟩,⟨⟨⟨Z291,Z3969,Z291,Z291⟩,(R (R Z995 u28 28) u52 52),(R u101 Z1889 101),(R (R u60 (R (R Z3074 u28 28) u52 52) 60) u64 64)⟩,⟨⟨Z460,Z4048,Z460,Z460⟩,Z1197,(R (R Z2167 u108 108) u122 122),Z3324⟩,⟨⟨(R Z621 u5 5),(R Z4136 u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1442 u84 84) u124 124),Z2370,Z3616⟩,⟨Z777,Z1588,Z2768,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3899 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,Z787,Z1594,(R u114 Z2784 114)⟩,⟨⟨(R u7 Z305 7),(R Z3976 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1046 u5 5),(R u101 Z1896 101),(R u57 Z3112 57)⟩,⟨⟨Z472,(R Z4053 u100 100),Z472,Z472⟩,Z1210,Z2211,Z3330⟩,⟨⟨Z635,Z4145,Z635,Z635⟩,Z1469,Z2375,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3916 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,Z808,Z1637,(R u115 Z2850 115)⟩,⟨⟨(R u7 Z335 7),(R (R Z3995 u84 84) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1097,(R u101 Z1936 101),(R Z3180 u64 64)⟩,⟨⟨Z491,Z4072,Z491,Z491⟩,(R u121 Z1268 121),(R u60 (R u44 Z2239 44) 60),Z3412⟩,⟨Z679,Z1502,Z2432,Z3752⟩⟩,⟨⟨⟨Z88,Z3939,Z88,Z88⟩,Z869,Z1659,(R u57 Z2929 57)⟩,⟨⟨Z386,Z4015,Z386,Z386⟩,(R Z1127 u94 94),Z2023,(R Z3234 u64 64)⟩,⟨⟨Z538,(R Z4096 u120 120),Z538,Z538⟩,Z1316,(R u101 Z2316 101),Z3505⟩,⟨(R u7 Z707 7),Z1518,(R Z2486 u108 108),Z3827⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3958,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z922,(R Z1791 u51 51),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z436,Z4034,Z436,Z436⟩,(R u71 Z1169 71),Z2112,Z3294⟩,⟨⟨Z586,Z4117,Z586,Z586⟩,Z1379,Z2351,Z3570⟩,⟨(R u71 Z749 71),Z1569,(R u37 Z2710 37),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3903,(R u65 Z21 65),(R u65 Z21 65)⟩,Z794,Z1600,(R u114 Z2797 114)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3981 u84 84),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121)⟩,⟨⟨Z478,Z4057,Z478,Z478⟩,(R (R Z1233 u84 84) u120 120),(R Z2219 u108 108),Z3351⟩,⟨⟨(R Z646 u69 69),Z4152,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1485,Z2381,Z3658⟩⟩,⟨⟨⟨Z61,Z3921,Z61,Z61⟩,(R u1 Z814 1),Z1641,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4000,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,(R u101 Z1941 101),Z3186⟩,⟨⟨Z503,(R Z4079 u100 100),Z503,Z503⟩,(R u121 Z1276 121),(R u60 (R u44 Z2243 44) 60),Z3428⟩,⟨Z687,Z1506,Z2439,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3943,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z881,(R u37 (R u1 Z1678 1) 37),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z396 1),Z4019,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1137 7),Z2033,Z3240⟩,⟨⟨Z545,Z4102,Z545,Z545⟩,(R (R Z1337 u94 94) u122 122),Z2325,Z3515⟩,⟨(R u7 Z719 7),Z1554,(R u116 (R u114 Z2580 114) 116),Z3833⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3962,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u115 Z958 115),(R u37 Z1873 37),(R u57 Z3015 57)⟩,⟨⟨Z450,(R Z4038 u100 100),Z450,Z450⟩,Z1177,Z2142,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R Z596 u108 108),(R Z4125 u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,Z1391,Z2361,Z3589⟩,⟨Z761,Z1580,(R u101 Z2742 101),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3907,(R u65 Z26 65),(R u65 Z26 65)⟩,Z798,Z1604,Z2806⟩,⟨⟨(R u71 Z322 71),(R Z3985 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1067,(R u37 Z1909 37),(R u121 Z3142 121)⟩,⟨⟨Z482,Z4064,Z482,Z482⟩,(R u57 Z1242 57),(R u44 Z2224 44),Z3380⟩,⟨Z652,Z1493,Z2404,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3925,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z840 65),Z1651,(R u57 Z2914 57)⟩,⟨⟨(R u71 Z361 71),Z4004,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1112,(R u37 (R u7 Z1971 7) 37),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z520,Z4084,Z520,Z520⟩,Z1282,(R u37 Z2285 37),Z3449⟩,⟨Z696,Z1510,Z2464,Z3774⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u114 Z899 114),Z1723,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u65 Z418 65),Z4023,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1146 7),(R u57 Z2067 57),Z3257⟩,⟨⟨(R u44 Z553 44),(R Z4106 u100 100),(R u44 Z553 44),(R u44 Z553 44)⟩,Z1341,Z2339,Z3525⟩,⟨(R u71 Z733 71),Z1558,(R u116 (R u115 Z2626 115) 116),Z3858⟩⟩,⟨⟨⟨Z287,Z3966,Z287,Z287⟩,(R Z991 u28 28),(R u37 Z1880 37),(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨Z457,Z4042,Z457,Z457⟩,Z1191,Z2161,Z3319⟩,⟨⟨Z602,Z4131,Z602,Z602⟩,Z1423,Z2367,Z3613⟩,⟨Z772,Z1584,Z2755,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3912,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z802,(R (R Z1628 u28 28) u64 64),(R Z2832 u51 51)⟩,⟨⟨(R u71 Z331 71),(R Z3989 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1075 u69 69),(R u101 Z1932 101),(R u121 Z3150 121)⟩,⟨⟨Z486,Z4068,Z486,Z486⟩,(R u57 Z1250 57),(R u60 (R u44 Z2233 44) 60),Z3386⟩,⟨Z664,(R Z1497 u94 94),Z2415,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3935,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z859 u113 113),(R Z1655 u94 94),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z367 71),Z4008,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1123 u94 94),(R u101 (R u71 Z1997 71) 101),Z3211⟩,⟨⟨Z526,Z4088,Z526,Z526⟩,(R Z1310 u28 28),(R u101 Z2307 101),Z3489⟩,⟨(R Z702 u94 94),Z1514,(R Z2482 u108 108),Z3823⟩⟩,⟨⟨⟨Z160,Z3951,Z160,Z160⟩,(R u114 Z910 114),Z1756,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z427 65),Z4027,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1161 71),(R u121 Z2100 121),Z3261⟩,⟨⟨Z575,(R Z4113 u100 100),Z575,Z575⟩,(R Z1365 u28 28),Z2346,Z3563⟩,⟨(R u71 Z742 71),Z1563,(R u115 (R Z2646 u113 113) 115),Z3862⟩⟩,⟨⟨⟨Z293,Z3970,Z293,Z293⟩,(R (R Z996 u28 28) u52 52),(R u101 Z1890 101),Z3105⟩,⟨⟨Z462,Z4049,Z462,Z462⟩,Z1199,(R Z2168 u122 122),Z3325⟩,⟨⟨Z626,Z4138,Z626,Z626⟩,(R (R Z1444 u84 84) u124 124),Z2371,Z3617⟩,⟨Z778,Z1589,Z2769,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3900 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,Z788,Z1595,(R u114 Z2786 114)⟩,⟨⟨(R u7 Z306 7),Z3978,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1050,(R u101 Z1898 101),(R u57 Z3116 57)⟩,⟨⟨Z473,Z4054,Z473,Z473⟩,Z1222,Z2214,Z3333⟩,⟨⟨Z637,Z4146,Z637,Z637⟩,Z1470,Z2376,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3918,(R u1 Z43 1),(R u1 Z43 1)⟩,Z809,Z1638,(R Z2856 u120 120)⟩,⟨⟨(R u7 Z336 7),(R Z3997 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1098,(R u101 Z1938 101),(R Z3181 u64 64)⟩,⟨⟨Z493,(R Z4075 u120 120),Z493,Z493⟩,(R u121 Z1270 121),(R u60 (R u44 Z2240 44) 60),Z3415⟩,⟨Z680,Z1503,Z2434,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3940 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z875,(R u37 (R u1 Z1666 1) 37),(R u121 Z2935 121)⟩,⟨⟨Z387,Z4016,Z387,Z387⟩,(R Z1128 u94 94),Z2028,(R Z3235 u64 64)⟩,⟨⟨Z540,Z4099,Z540,Z540⟩,Z1317,(R u101 Z2317 101),Z3506⟩,⟨(R u7 Z710 7),Z1519,(R Z2487 u108 108),Z3828⟩⟩,⟨⟨⟨Z261,Z3959,Z261,Z261⟩,(R Z940 u51 51),(R Z1813 u100 100),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z440,Z4035,Z440,Z440⟩,(R u71 Z1171 71),Z2117,Z3300⟩,⟨⟨Z593,Z4118,Z593,Z593⟩,Z1388,Z2356,Z3572⟩,⟨(R u71 Z751 71),Z1571,(R u37 Z2716 37),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3904,(R u65 Z22 65),(R u65 Z22 65)⟩,Z795,Z1601,(R u114 Z2798 114)⟩,⟨⟨(R u71 Z319 71),(R Z3982 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1056,Z1905,(R u121 Z3136 121)⟩,⟨⟨Z479,Z4058,Z479,Z479⟩,(R (R Z1234 u84 84) u120 120),(R Z2220 u108 108),Z3353⟩,⟨⟨(R Z647 u69 69),(R Z4163 u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1487,Z2382,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3922,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z817 1),Z1642,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z342 7),Z4001,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1105,Z1957,Z3187⟩,⟨⟨Z505,(R Z4080 u100 100),Z505,Z505⟩,(R u121 Z1277 121),Z2276,Z3430⟩,⟨Z689,Z1507,(R u44 Z2442 44),Z3767⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3944,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z889 u50 50),(R u101 (R u65 Z1692 65) 101),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z398 1),Z4020,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1139 7),Z2052,Z3241⟩,⟨⟨Z546,(R Z4103 u100 100),Z546,Z546⟩,(R Z1338 u122 122),Z2329,Z3519⟩,⟨(R u7 Z720 7),Z1555,(R u116 (R u114 Z2583 114) 116),Z3835⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3963,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u115 Z961 115),(R u37 Z1874 37),(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨Z452,Z4039,Z452,Z452⟩,Z1182,Z2148,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R Z597 u108 108),Z4128,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1392,Z2362,Z3591⟩,⟨Z764,Z1581,(R u101 Z2746 101),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,Z799,Z1605,Z2808⟩,⟨⟨(R u71 Z327 71),(R Z3986 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1070 u69 69),(R u37 Z1913 37),(R u121 Z3143 121)⟩,⟨⟨Z483,Z4065,Z483,Z483⟩,(R u57 Z1244 57),(R u60 (R u44 Z2226 44) 60),Z3382⟩,⟨Z653,(R Z1494 u94 94),Z2409,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z843 65),Z1652,(R u57 Z2915 57)⟩,⟨⟨(R u71 Z362 71),(R Z4005 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1114,(R u37 (R u7 Z1973 7) 37),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z522,Z4085,Z522,Z522⟩,Z1288,(R u37 Z2287 37),Z3469⟩,⟨(R Z699 u94 94),Z1511,Z2465,Z3811⟩⟩,⟨⟨⟨Z141,(R Z3948 u100 100),Z141,Z141⟩,Z907,Z1727,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u65 Z421 65),Z4024,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1148 7),(R u57 Z2083 57),Z3258⟩,⟨⟨Z557,(R Z4107 u100 100),Z557,Z557⟩,(R Z1362 u28 28),Z2341,Z3528⟩,⟨(R u71 Z736 71),Z1559,(R u116 (R u115 Z2627 115) 116),Z3859⟩⟩,⟨⟨⟨Z288,Z3967,Z288,Z288⟩,(R (R Z992 u28 28) u52 52),(R u37 Z1885 37),(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨Z458,Z4043,Z458,Z458⟩,Z1193,(R (R Z2164 u108 108) u122 122),Z3321⟩,⟨⟨Z605,Z4132,Z605,Z605⟩,Z1426,Z2368,Z3614⟩,⟨Z774,Z1585,Z2762,Z3882⟩⟩⟩,⟨⟨⟨⟨Z35,Z3913,Z35,Z35⟩,Z803,(R (R Z1629 u28 28) u64 64),(R u115 Z2843 115)⟩,⟨⟨(R u71 Z332 71),(R Z3990 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1076,(R u101 Z1933 101),Z3155⟩,⟨⟨Z487,Z4069,Z487,Z487⟩,(R u57 Z1251 57),(R u44 Z2234 44),Z3388⟩,⟨Z665,(R Z1498 u94 94),Z2418,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3936,(R u65 Z70 65),(R u65 Z70 65)⟩,Z864,(R Z1656 u94 94),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z368 71),Z4009,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1124 u94 94),(R u101 (R u71 Z1999 71) 101),Z3226⟩,⟨⟨Z529,Z4089,Z529,Z529⟩,(R Z1311 u28 28),(R u101 Z2310 101),Z3491⟩,⟨(R Z703 u94 94),Z1515,(R Z2483 u108 108),Z3824⟩⟩,⟨⟨⟨Z161,Z3952,Z161,Z161⟩,(R Z911 u84 84),(R u114 Z1757 114),(R u57 Z2956 57)⟩,⟨⟨(R u65 Z428 65),(R Z4030 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1163 71),(R u121 Z2102 121),Z3262⟩,⟨⟨Z578,Z4114,Z578,Z578⟩,(R Z1366 u28 28),Z2347,Z3564⟩,⟨(R u71 Z745 71),Z1564,Z2700,Z3863⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3971,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1023,(R u101 Z1891 101),(R u57 Z3106 57)⟩,⟨⟨Z467,Z4050,Z467,Z467⟩,Z1200,(R (R Z2169 u108 108) u122 122),Z3326⟩,⟨⟨Z628,Z4139,Z628,Z628⟩,(R (R Z1445 u84 84) u124 124),Z2372,Z3618⟩,⟨Z780,Z1590,Z2773,Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
