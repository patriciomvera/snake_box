import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2296177 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 123156845821996) (lf 548869) (lf 548869)) (lf 12148056197) (lf 15906513101) (lf 2072801)) (node (node (lf 1433735) (lf 14362001475) (lf 1433735) (lf 1433735)) (lf 11879702701) (lf 48934106603545) (lf 3522869)) (node (lf 84023517546408279781031942) (lf 102816351084699) (lf 53332690018385) (lf 3473761)) (node (lf 86441664369572614550798358) (lf 35738356162593) (lf 7315529777) (lf 1597575))) (node (node (node (lf 4630814725) (lf 12080414772) (lf 4630814725) (lf 4630814725)) (lf 1351817) (lf 6510223437) (lf 3547567)) (node (node (lf 1543675923) (lf 15033172040) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 14967070931) (lf 3350935)) (node (lf 31338296188949) (lf 8389091357) (lf 59930162520101) (lf 3391851)) (node (lf 53330676293661) (lf 1613893) (lf 13651140118577370775602) (lf 17046683655))) (node (node (node (lf 1368199) (lf 138550679928886) (lf 1368199) (lf 1368199)) (lf 130304007577771) (lf 14430134419) (lf 3277079)) (node (node (lf 46730922074117) (lf 16913129596) (lf 46730922074117) (lf 46730922074117)) (lf 11363446580124630417428) (lf 105181121517887267174711324) (lf 3457353)) (node (lf 87971199090824) (lf 35738356211759) (lf 15906726115) (lf 3187075)) (node (lf 106113677861009) (lf 98531217821735768159698950) (lf 8389615707) (lf 10201366552))) (node (node (node (lf 95118293049477) (lf 13087801408) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 120960574963860) (lf 3309861)) (node (node (lf 99516339626117) (lf 138553498501216) (lf 99516339626117) (lf 99516339626117)) (lf 855784546461073558) (lf 1826911) (lf 3408215)) (node (lf 121506572230797) (lf 106115691372703) (lf 139104127393965) (lf 10200743943)) (node (lf 11476983971) (lf 1794253) (lf 1711436586065690716) (lf 123155772080156)))) (node (node (node (node (lf 1204357) (lf 139649520484396) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 15906611405) (lf 3162371)) (node (node (lf 927837191354318982) (lf 819267) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686289) (lf 53332287332425) (lf 3473719)) (node (lf 100615985504407) (lf 1126004372998078618) (lf 12986944728738600517712) (lf 3375461)) (node (lf 14966595743) (lf 12953575585) (lf 202317522141232) (lf 14227767303))) (node (node (node (lf 13221601413) (lf 102266795671606) (lf 13221601413) (lf 13221601413)) (lf 102816082665643) (lf 6510223377) (lf 3227913)) (node (node (lf 12013707411) (lf 17046683720) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 1810525) (lf 3473729)) (node (lf 84628054252200188107210772) (lf 4362444829) (lf 1603340847750594596) (lf 3441009)) (node (lf 53330676293649) (lf 46734143692805) (lf 1859795) (lf 98966247473176))) (node (node (node (lf 40133852274697) (lf 13087752250) (lf 40133852274697) (lf 40133852274697)) (lf 792728653582860428) (lf 48933972369477) (lf 3424537)) (node (node (lf 86321931657363) (lf 123159530176596) (lf 86321931657363) (lf 86321931657363)) (lf 99517749035156) (lf 139103053766813) (lf 3244363)) (node (lf 102815008792731) (lf 69823350956063) (lf 1941613) (lf 3416479)) (node (lf 8265006124671624773776) (lf 44535120437257) (lf 8523833403) (lf 94568469331996))) (node (node (node (lf 139271) (lf 116561118134336) (lf 139271) (lf 139271)) (lf 11745452199) (lf 1761367) (lf 3195179)) (node (node (lf 7822122132367603810436) (lf 17046683748) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465886920854) (lf 53332690001951) (lf 3359067)) (node (lf 990879889489084564) (lf 140200551866543) (lf 7449960551) (lf 11543085063)) (node (lf 55528357404707) (lf 1794243) (lf 69826438225983) (lf 139648446742556)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (lf 12282290339) (lf 663631) (lf 3252619)) (node (node (lf 5435957257) (lf 16912449603) (lf 5435957257) (lf 5435957257)) (lf 3691421747) (lf 1794139) (lf 3391803)) (node (lf 118209782210711) (lf 4362559541) (lf 12986944727638820388896) (lf 3506533)) (node (lf 12819095703) (lf 565315) (lf 974931) (lf 15033171975))) (node (node (node (lf 7231862348606289805445) (lf 12214403126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167022243) (lf 5839167571) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 14362992726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824099) (lf 53332555767885) (lf 3178821)) (node (lf 88520954929301) (lf 8389042221) (lf 61029808365639) (lf 3539313)) (node (lf 123705863954589) (lf 97926090784102505085681668) (lf 8523800663) (lf 10201096216))) (node (node (node (lf 10268778629) (lf 116560715481146) (lf 10268778629) (lf 10268778629)) (lf 1062946280693858444) (lf 51133264076869) (lf 3195163)) (node (node (lf 117108525670547) (lf 139652204838996) (lf 117108525670547) (lf 117108525670547)) (lf 93694038668630720082395158) (lf 121510330736797) (lf 3277139)) (node (lf 120409073868947) (lf 69823216672815) (lf 8389501029) (lf 3539325)) (node (lf 2885984291) (lf 12101460473106039095304) (lf 16980598971) (lf 105563585773596))) (node (node (node (lf 647199) (lf 12885737536) (lf 647199) (lf 647199)) (lf 8781505959783715651750) (lf 103367511432038939215052822) (lf 3457327)) (node (lf 30238247673875) (lf 35737953558553) (lf 140202699612375) (lf 3211615)) (node (lf 1302559) (lf 9371810785588751483038) (lf 8523735087) (lf 12214255623)) (node (lf 10773132750418740527108) (lf 1679437) (lf 14093884496544365527102) (lf 105564659515436)))) (node (node (node (node (lf 873787397950718084) (lf 13893009460) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368229) (lf 1712335) (lf 3350935)) (node (node (lf 10805715081) (lf 647240) (lf 10805715081) (lf 10805715081)) (lf 3959873587) (lf 14967087323) (lf 3277117)) (node (lf 7896026205551422750854) (lf 3959857197) (lf 7181475939) (lf 3457383)) (node (lf 35736342749209) (lf 1614019) (lf 1007667) (lf 835591))) (node (node (node (lf 319495) (lf 117659958689846) (lf 319495) (lf 319495)) (lf 26941055131685) (lf 14430150867) (lf 3358995)) (node (node (lf 46732801122323) (lf 1695844) (lf 46732801122323) (lf 46732801122323)) (lf 3825639461) (lf 53332555702301) (lf 3342663)) (node (lf 720660063086346376) (lf 11658900732827557789724) (lf 13208400238163494748198) (lf 3473779)) (node (lf 106113677893785) (lf 112163408068740) (lf 7986667575) (lf 13892780056))) (node (node (node (lf 86321394720901) (lf 12483084346) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 12544182333624451366932) (lf 3211553)) (node (node (lf 117108525703317) (lf 138552827412566) (lf 117108525703317) (lf 117108525703317)) (lf 93696104730989123407757334) (lf 8265136760400524181660) (lf 3473749)) (node (lf 88521223397525) (lf 106115691405487) (lf 8389500973) (lf 3441023)) (node (lf 87650737709102135901454371) (lf 876623) (lf 16846119099) (lf 10469629980))) (node (node (node (lf 1302673) (lf 1597512) (lf 1302673) (lf 1302673)) (lf 4362477613) (lf 122060220711062) (lf 3391797)) (node (lf 47832447000599) (lf 4228341787) (lf 1843297) (lf 3342687)) (node (lf 6375596059) (lf 4362592305) (lf 139654017433774) (lf 12885426183)) (node (lf 12148056227) (lf 6241755205) (lf 1148555359906676926) (lf 11543371820))))) (node (node (node (node (node (lf 548883) (lf 11543543852) (lf 548883) (lf 548883)) (lf 99517413499013) (lf 14832738501) (lf 2072769)) (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 53332287348809) (lf 3359031)) (node (lf 87421443301523) (lf 138001260044443) (lf 53332689952801) (lf 3490145)) (node (lf 10805829787) (lf 4362543153) (lf 202317522370640) (lf 589831))) (node (node (node (lf 10000343173) (lf 12080431156) (lf 10000343173) (lf 10000343173)) (lf 96768164659336) (lf 6510223433) (lf 3383707)) (node (node (lf 82814444134824463330082835) (lf 819272) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282405043) (lf 14967070875) (lf 3375425)) (node (lf 31337759285257) (lf 4362510381) (lf 55531981545509) (lf 3285391)) (node (lf 35736342700049) (lf 46734412161093) (lf 2056419) (lf 17046757502))) (node (node (node (lf 1630343) (lf 139650191573046) (lf 1630343) (lf 1630343)) (lf 130303739125925) (lf 14698569875) (lf 3326231)) (node (node (lf 46732801155093) (lf 17046683727) (lf 46732801155093) (lf 46732801155093)) (lf 12148162724) (lf 123709890977949) (lf 3490121)) (node (lf 1269787) (lf 35738356211743) (lf 15906726059) (lf 3219847)) (node (lf 123705863905425) (lf 113263053914246) (lf 8389615675) (lf 10201382936))) (node (node (node (lf 112711552966797) (lf 12885491776) (lf 112711552966797) (lf 112711552966797)) (lf 91277957943850287122169894) (lf 117112082825364) (lf 3227943)) (node (node (lf 117108525670533) (lf 139653010145376) (lf 117108525670533) (lf 117108525670533)) (lf 104465887019174) (lf 53332690034775) (lf 3424599)) (node (lf 88521223348365) (lf 105015911309487) (lf 138554371817676) (lf 10201653272)) (node (lf 15235113123) (lf 1925325) (lf 139105000063196) (lf 10469802012)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 10846928735012479320070) (lf 14832738445) (lf 3187075)) (node (node (lf 1187857) (lf 1597540) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 53332287332377) (lf 3506487)) (node (lf 118208171548823) (lf 1126004372998013082) (lf 12986944728738600517664) (lf 3391845)) (node (lf 10671579287) (lf 12953460897) (lf 202317387923504) (lf 14228185172))) (node (node (node (lf 11074183301) (lf 105565330604086) (lf 11074183301) (lf 11074183301)) (lf 102815948431523) (lf 123709085556881) (lf 3260685)) (node (node (lf 14161191059) (lf 14227767375) (lf 14161191059) (lf 14161191059)) (lf 12550856883) (lf 53332555817045) (lf 3506497)) (node (lf 84628054252196339615170568) (lf 8389140525) (lf 1603336999258325028) (lf 3457393)) (node (lf 87045020344130017658339344) (lf 55530236715013) (lf 1728691) (lf 100065759117336))) (node (node (node (lf 9740205138888510980100) (lf 12482838586) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1062946280693907620) (lf 51132995625029) (lf 3473689)) (node (node (lf 99516071190675) (lf 14227898452) (lf 99516071190675) (lf 99516071190675)) (lf 12148048020) (lf 123709890928797) (lf 3260747)) (node (lf 102814874558611) (lf 69823216705591) (lf 7315742821) (lf 3441021)) (node (lf 8265006124671624741008) (lf 12101460473106039095364) (lf 17114833147) (lf 98966515908636))) (node (node (node (lf 253969) (lf 117660629778496) (lf 253969) (lf 253969)) (lf 12819226795) (lf 103367511432038939215151174) (lf 3244331)) (node (node (lf 7822230218758660702340) (lf 16912449638) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 855784546461073558) (lf 69825498701855) (lf 3178845)) (node (lf 990879889489084556) (lf 140200551866527) (lf 8523735147) (lf 11543830572)) (node (lf 55528894275619) (lf 1925315) (lf 14093884496544902529118) (lf 98967589650476)))) (node (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (lf 12282355879) (lf 647239) (lf 3285391)) (node (node (lf 5436088337) (lf 16913031292) (lf 5436088337) (lf 5436088337)) (lf 3959857203) (lf 6376104027) (lf 3506491)) (node (lf 6715326495144419672198) (lf 4362559533) (lf 15101321377) (lf 3359079)) (node (lf 14966579351) (lf 581699) (lf 974899) (lf 15033491552))) (node (node (node (lf 1105927) (lf 12214460470) (lf 1105927) (lf 1105927)) (lf 1053937981860438178) (lf 6107603027) (lf 3260687)) (node (node (lf 1220629) (lf 15033172047) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 68725987057749) (lf 3195205)) (node (lf 84122774184073) (lf 8389042205) (lf 61029808136231) (lf 3359091)) (node (lf 106113677910169) (lf 97926681079912863791333380) (lf 8523800631) (lf 13087473688))) (node (node (node (lf 10268844169) (lf 117660227125306) (lf 10268844169) (lf 10268844169)) (lf 1433647) (lf 51132995510293) (lf 3326235)) (node (node (lf 117110136283283) (lf 123159664394326) (lf 117110136283283) (lf 117110136283283)) (lf 93696104730989123407855654) (lf 139103053717661) (lf 3375445)) (node (lf 981871590655615122) (lf 69823216672799) (lf 7315693645) (lf 3359103)) (node (lf 2886000675) (lf 12101460473106039078920) (lf 17114816731) (lf 10469531676))) (node (node (node (lf 647215) (lf 138551351017536) (lf 647215) (lf 647215)) (lf 1450033) (lf 122060220809414) (lf 3178801)) (node (lf 47830433718291) (lf 35737953542169) (lf 122610245099679) (lf 3244383)) (node (lf 4228128799) (lf 9371810785588483047582) (lf 69826438324271) (lf 12214919222)) (node (lf 10773348923200854310916) (lf 5436448837) (lf 14093884494345342271550) (lf 11543273516)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 11879637129) (lf 1695943) (lf 3416479)) (node (node (lf 11879587985) (lf 1695816) (lf 11879587985) (lf 11879587985)) (lf 3691405347) (lf 14832853203) (lf 3309885)) (node (lf 1253401) (lf 3959857181) (lf 6778806307) (lf 3506535)) (node (lf 53328528793625) (lf 1630403) (lf 811091) (lf 1106022))) (node (node (node (lf 581639) (lf 123157516910646) (lf 581639) (lf 581639)) (lf 3288703013) (lf 14698586323) (lf 3391763)) (node (node (lf 29139004497941) (lf 835663) (lf 29139004497941) (lf 29139004497941)) (lf 3825639445) (lf 68725987057693) (lf 3375433)) (node (lf 87971199107220) (lf 1564735) (lf 13208400242012120989734) (lf 3506547)) (node (lf 123705863938201) (lf 1630279) (lf 2056315) (lf 116558433779736))) (node (node (node (lf 95117487743109) (lf 138550948364346) (lf 95117487743109) (lf 95117487743109)) (lf 4228243499) (lf 12544200348022960848916) (lf 3359011)) (node (node (lf 99516071190661) (lf 139652339056726) (lf 99516071190661) (lf 99516071190661)) (lf 105015642841255) (lf 9298167940976811344028) (lf 3490133)) (node (lf 88521223397517) (lf 106115691405471) (lf 7315497005) (lf 3473791)) (node (lf 11208532131) (lf 12175328519692063703106) (lf 9372081034554964132026) (lf 13892812828))) (node (node (node (lf 1433745) (lf 1695939) (lf 1433745) (lf 1433745)) (lf 3288702993) (lf 999917328870719638) (lf 3424565)) (node (lf 47832446984211) (lf 94905178124557991190806554) (lf 53332690051161) (lf 3375457)) (node (lf 4228112407) (lf 4362592289) (lf 7449976913) (lf 12886007872)) (node (lf 99517413499043) (lf 7315628109) (lf 2089213) (lf 13892943916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543560236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 15906480325) (lf 1843393)) (node (node (lf 1695903) (lf 15033172035) (lf 1695903) (lf 1695903)) (lf 12953460911) (lf 53332287348761) (lf 3408183)) (node (lf 100615582834835) (lf 855786745484361882) (lf 53332555800657) (lf 3514795)) (node (lf 10805829783) (lf 4362477601) (lf 202317522370608) (lf 1105992))) (node (node (node (lf 11074084997) (lf 138550545711156) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 53331750363153) (lf 3178761)) (node (node (lf 10134659219) (lf 835656) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 14698569883) (lf 3408193)) (node (lf 31338296188937) (lf 4362510365) (lf 59930162274341) (lf 3375473)) (node (lf 53328528744465) (lf 55530505183301) (lf 2056403) (lf 85772107743256))) (node (node (node (lf 1122313) (lf 105565599039546) (lf 1122313) (lf 1122313)) (lf 130303739125901) (lf 8043744303020015894674) (lf 3375385)) (node (node (lf 46732801187861) (lf 17047347326) (lf 46732801187861) (lf 46732801187861)) (lf 12148162708) (lf 139103053766869) (lf 3162443)) (node (lf 10404368998033204142098) (lf 69823350956087) (lf 15772442795) (lf 3375485)) (node (lf 123708011454617) (lf 44535120453701) (lf 8523833451) (lf 138548666662936))) (node (node (node (lf 918828891648401540) (lf 12885549120) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702699) (lf 990909030104334484) (lf 3309863)) (node (node (lf 117110136348821) (lf 835684) (lf 117110136348821) (lf 117110136348821)) (lf 104465887019158) (lf 69825498701915) (lf 3490135)) (node (lf 720662262378037388) (lf 105015911309471) (lf 130307833036972) (lf 10469212167)) (node (lf 8338730055520019054755) (lf 1794255) (lf 2089087) (lf 10469818396)))) (node (node (node (node (lf 1597573) (lf 102266661453876) (lf 1597573) (lf 1597573)) (lf 10847144907794593103878) (lf 15906480269) (lf 3195139)) (node (node (lf 2214731785) (lf 835651) (lf 2214731785) (lf 2214731785)) (lf 12953460881) (lf 48933972287513) (lf 3522871)) (node (lf 118209782161559) (lf 1126002723126591642) (lf 12986944728738600452128) (lf 3424613)) (node (lf 12819095707) (lf 106115624206496) (lf 1007735) (lf 14362001415))) (node (node (node (lf 13221666949) (lf 12214362166) (lf 13221666949) (lf 13221666949)) (lf 129205167038635) (lf 123159329751244) (lf 3162383)) (node (node (lf 10403111059) (lf 14228774996) (lf 10403111059) (lf 10403111059)) (lf 12282388643) (lf 68725987057755) (lf 3522881)) (node (lf 84628054252200188107210760) (lf 8389140509) (lf 13134568224772871192612) (lf 3482023)) (node (lf 88521357631641) (lf 55531042086981) (lf 137454121795762) (lf 102264782405656))) (node (node (node (lf 84122371432581) (lf 12482895930) (lf 84122371432581) (lf 84122371432581)) (lf 1062946280693907596) (lf 51132995624981) (lf 3490073)) (node (node (lf 117108257235091) (lf 14227914836) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 123709890863261) (lf 3342667)) (node (lf 120409073885339) (lf 69823216705583) (lf 8389501035) (lf 3473789)) (node (lf 1335331) (lf 99135164195684672269221896) (lf 16980599019) (lf 100066027552796))) (node (node (node (lf 385041) (lf 123158187999296) (lf 385041) (lf 385041)) (lf 12819226791) (lf 103367511432038939215151126) (lf 3260715)) (node (node (lf 1237015) (lf 17046683750) (lf 1237015) (lf 1237015)) (lf 35737953558581) (lf 105785658223678075989245982) (lf 3277149)) (node (lf 990878240020267148) (lf 140200551833775) (lf 8523735143) (lf 12080021511)) (node (lf 55528894341157) (lf 1925339) (lf 14093884496544902529086) (lf 100067101294636)))) (node (node (node (node (lf 1597587) (lf 12080185396) (lf 1597587) (lf 1597587)) (lf 819750800901554310) (lf 778319) (lf 3293443)) (node (node (lf 5436219409) (lf 17046683715) (lf 5436219409) (lf 5436219409)) (lf 3557187619) (lf 6241869907) (lf 3195197)) (node (lf 7895918115861830975622) (lf 4362559517) (lf 15101304993) (lf 3408231)) (node (lf 14966841503) (lf 680003) (lf 1007715) (lf 819207))) (node (node (node (lf 73735) (lf 13893025846) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 5704933395) (lf 3293455)) (node (node (lf 29138736029715) (lf 15034081376) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 53332555767837) (lf 3211591)) (node (lf 88520954929289) (lf 8388976669) (lf 13208400242012121219142) (lf 3391859)) (node (lf 123705863954585) (lf 117111747289221) (lf 7986798679) (lf 10201137176))) (node (node (node (lf 684626317392527492) (lf 123157785346106) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288719399) (lf 12544200349672429731908) (lf 3522847)) (node (node (lf 86321931657349) (lf 14362116182) (lf 86321931657349) (lf 86321931657349)) (lf 93696104730989123407855638) (lf 139103053652125) (lf 3391829)) (node (lf 981886983952621714) (lf 96111964126363120197550110) (lf 7315693613) (lf 3383707)) (node (lf 6644097059) (lf 647245) (lf 17114816699) (lf 13087506460))) (node (node (node (lf 9961593105864873607174) (lf 139650862661696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719405) (lf 122060220809366) (lf 3211569)) (node (lf 30238650343447) (lf 1531963) (lf 8265145767599913156766) (lf 3277151)) (node (lf 6375612447) (lf 1581121) (lf 139654017663182) (lf 12482723847)) (node (lf 10773348927599370608644) (lf 6241787981) (lf 17114816735) (lf 13087637548)))) (node (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 1450151) (lf 1827023) (lf 3449251)) (node (node (lf 14027071633) (lf 14227767368) (lf 14027071633) (lf 14027071633)) (lf 3691405331) (lf 16846135515) (lf 3326269)) (node (lf 31337759301653) (lf 8389091381) (lf 15772442787) (lf 3539303)) (node (lf 53330676293663) (lf 1728707) (lf 811059) (lf 16912449543))) (node (node (node (lf 1122439) (lf 12214632502) (lf 1122439) (lf 1122439)) (lf 97318390292645) (lf 14295916691) (lf 3211543)) (node (node (lf 46731190542357) (lf 1695846) (lf 46731190542357) (lf 46731190542357)) (lf 31339638464533) (lf 68725718556701) (lf 3408201)) (node (lf 84122707067016) (lf 35738356244535) (lf 1925227) (lf 3252619)) (node (lf 106113677893777) (lf 56630687899719) (lf 8523849851) (lf 117657945423896))) (node (node (node (lf 95118293082253) (lf 139650460008506) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 12544200349672429617172) (lf 3178789)) (node (node (lf 117108257235077) (lf 15033204832) (lf 117108257235077) (lf 117108257235077)) (lf 100617327796375) (lf 9298167940976811278492) (lf 3539285)) (node (lf 121506840682651) (lf 140200686117051) (lf 68726792429645) (lf 3506559)) (node (lf 11476967587) (lf 1695949) (lf 2072701) (lf 116558702215196))) (node (node (node (lf 1695889) (lf 14227767363) (lf 1695889) (lf 1695889)) (lf 4362477585) (lf 53332287348821) (lf 3473717)) (node (lf 47832447049751) (lf 105015911211163) (lf 53332690051153) (lf 3408225)) (node (lf 6375596055) (lf 35738356228145) (lf 7449976881) (lf 1597447)) (node (lf 12148121765) (lf 100344827939109294114897932) (lf 2089185) (lf 116559775957036))))) (node (node (node (node (node (lf 1106053) (lf 138550008840236) (lf 1106053) (lf 1106053)) (lf 56628540137507) (lf 13758931085) (lf 139654889996480)) (node (node (lf 1695919) (lf 15033983072) (lf 1695919) (lf 1695919)) (lf 12953460909) (lf 48934106505241) (lf 3424567)) (node (lf 118207768879251) (lf 1126004372998078634) (lf 53332555735073) (lf 3539297)) (node (lf 12819112095) (lf 11806208975238511067168) (lf 1657385143260282928) (lf 1695879))) (node (node (node (lf 13221568645) (lf 139650057355316) (lf 13221568645) (lf 13221568645)) (lf 10994520702001000833058) (lf 5436416017) (lf 3211529)) (node (node (lf 10403094675) (lf 16912449608) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 9224371956933029675162) (lf 3440961)) (node (lf 84628054144109948558278664) (lf 8389140533) (lf 1603340847750594628) (lf 3408241)) (node (lf 53330676293657) (lf 55531042054213) (lf 2056371) (lf 94568200896536))) (node (node (node (lf 40133852209157) (lf 12482797626) (lf 40133852209157) (lf 40133852209157)) (lf 130303739076749) (lf 1744981) (lf 3408153)) (node (node (lf 46732801122309) (lf 117661971955796) (lf 46732801122309) (lf 46732801122309)) (lf 99517749035156) (lf 121510733455517) (lf 3195211)) (node (lf 10404369013426501156891) (lf 69823350956079) (lf 9224444023324234498218) (lf 3391869)) (node (lf 8264866511433774596240) (lf 40136939708425) (lf 8523833435) (lf 139648178307096))) (node (node (node (lf 918828892453707908) (lf 13893107776) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 120960574849172) (lf 3326247)) (node (node (lf 117110136283269) (lf 16912449636) (lf 117110136283269) (lf 117110136283269)) (lf 100617260679318) (lf 69825498701911) (lf 3539287)) (node (lf 8117288054694580748428) (lf 140200551866551) (lf 1957999) (lf 10470088732)) (node (lf 1351717) (lf 1925327) (lf 69827243663455) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 11745419427) (lf 8707854109071898083468) (lf 3227907)) (node (node (lf 3288473609) (lf 1597542) (lf 3288473609) (lf 3288473609)) (lf 1466419) (lf 53332287234073) (lf 3359035)) (node (lf 118209782145171) (lf 9224227823600260169882) (lf 12986944728738332016672) (lf 3457381)) (node (lf 14966579355) (lf 1597507) (lf 974947) (lf 14362402902))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (lf 102816082649251) (lf 1728595) (lf 3211535)) (node (node (lf 14161240211) (lf 14362001487) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 53332555816989) (lf 3547567)) (node (lf 84628054252200188107194376) (lf 3557138461) (lf 1603340847750348836) (lf 3506545)) (node (lf 106113677910173) (lf 55531042021381) (lf 8523800679) (lf 105563317338136))) (node (node (node (lf 9731907717) (lf 13893058618) (lf 9731907717) (lf 9731907717)) (lf 1062944631225090188) (lf 46734814781461) (lf 3522841)) (node (node (lf 99516339626131) (lf 138552693194836) (lf 99516339626131) (lf 99516339626131)) (lf 34638307581975) (lf 139103053717709) (lf 3457357)) (node (lf 102815008776339) (lf 69823216705567) (lf 7315742765) (lf 3506557)) (node (lf 2617548835) (lf 12101460469257547055112) (lf 16980599003) (lf 102265050841116))) (node (node (node (lf 647185) (lf 12885721152) (lf 647185) (lf 647185)) (lf 16040583343) (lf 103367511405016791359471638) (lf 3309867)) (node (node (lf 17044108140563) (lf 139654889193596) (lf 17044108140563) (lf 17044108140563)) (lf 31339772813337) (lf 123710025195735) (lf 3342685)) (node (lf 990879889489035404) (lf 140200551833759) (lf 7449927727) (lf 12080701492)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 14093884496544902398014) (lf 102266124582956)))) (node (node (node (node (lf 1597603) (lf 12080242740) (lf 1597603) (lf 1597603)) (lf 11208532105) (lf 909391) (lf 3326211)) (node (node (lf 10805715085) (lf 17047249022) (lf 10805715085) (lf 10805715085)) (lf 3557187603) (lf 104576584825608357357961242) (lf 3244349)) (node (lf 7896026205551489900678) (lf 8389140539) (lf 6913040483) (lf 3424615)) (node (lf 1318945) (lf 811075) (lf 1007699) (lf 1106020))) (node (node (node (lf 188423) (lf 116560447045686) (lf 188423) (lf 188423)) (lf 1417261) (lf 102157552558725185994768402) (lf 3326223)) (node (node (lf 46730922074131) (lf 819279) (lf 46730922074131) (lf 46730922074131)) (lf 3557187621) (lf 68725987057741) (lf 3227975)) (node (lf 88520954912905) (lf 11658900736126495326236) (lf 13208400242012121219110) (lf 3424627)) (node (lf 88521223381137) (lf 116561924366530) (lf 7986798647) (lf 10201194520))) (node (node (node (lf 9887652997286160605188) (lf 12483067962) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4228259887) (lf 12544200349672429731860) (lf 3178785)) (node (node (lf 99516339658901) (lf 14362132566) (lf 99516339658901) (lf 99516339658901)) (lf 93696104703966975552176150) (lf 9298167940976811344076) (lf 3424597)) (node (lf 1286173) (lf 106115691405495) (lf 8389501005) (lf 3408255)) (node (lf 6644129827) (lf 745551) (lf 16846250171) (lf 10469572636))) (node (node (node (lf 1187975) (lf 589891) (lf 1187975) (lf 1187975)) (lf 4362477615) (lf 118211594469526) (lf 3375413)) (node (lf 47830836387863) (lf 4228341803) (lf 9371954918371161129118) (lf 3318163)) (node (lf 2080595991) (lf 4362592313) (lf 131407344681134) (lf 12483354682)) (node (lf 11611185315) (lf 7315529805) (lf 17114587327) (lf 11543314476)))) (node (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 1368201) (lf 1958095) (lf 3514795)) (node (node (lf 7674638256168252833928) (lf 14362001480) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840803) (lf 14832853147) (lf 3211583)) (node (lf 31338296188951) (lf 8389091373) (lf 128658095751330) (lf 3359083)) (node (lf 53328528777241) (lf 1859779) (lf 679987) (lf 16912539772))) (node (node (node (lf 1237127) (lf 12214648886) (lf 1237127) (lf 1237127)) (lf 97318390292621) (lf 14698602707) (lf 3227927)) (node (node (lf 29138736029701) (lf 16912449615) (lf 29138736029701) (lf 29138736029701)) (lf 3557072917) (lf 105181121531399715726917660) (lf 3424585)) (node (lf 87971199107208) (lf 69823350956091) (lf 109412288176133265261609002) (lf 3449251)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 8389615723) (lf 123155503644696))) (node (node (node (lf 112711552868493) (lf 12885450816) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 120960574963908) (lf 3227941)) (node (node (lf 117110136316053) (lf 15033221216) (lf 117110136316053) (lf 117110136316053)) (lf 105015642742935) (lf 9298167940976408625308) (lf 3359063)) (node (lf 121506572230805) (lf 106115691372719) (lf 139104127639725) (lf 3539327)) (node (lf 15235063971) (lf 1679555) (lf 8389615725) (lf 117658213859356))) (node (node (node (lf 1302663) (lf 14228676692) (lf 1302663) (lf 1302663)) (lf 11215908654132681342992) (lf 48934106603593) (lf 3506485)) (node (lf 84022336846697872777953286) (lf 138001528610971) (lf 53332690051105) (lf 3440993)) (node (lf 6375858207) (lf 35738356228129) (lf 7449747505) (lf 1105987)) (node (lf 11611185285) (lf 14832771277) (lf 2089153) (lf 117659287601196))))))
set_option maxRecDepth 524288 in
private def p2296177 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7cc30487410cb9247e3aa891e94c308ac1834a5f8bae0c1a52ec2fd0491296e270847294b30444172440b8812102c1264a5783fe088a52ac10d08f1294e51b808905560b8601f804105c128de4278a3694a30aac527c5d7045a0c1a526c333063a1f3a525c4331209113e2278454878b14241e2846a8caf01d40d5862d0e82195a319c54304910c2e3918632860b0c2c2d38304893b127424f83089493215442e84e710a5291e02e8164948b0324081813a948701840ff824e889f166c227852a948310c422b499785ca0b8c084899692ef084c171449b89361264239436186c20d7c044436f851a25da1b6c36d06de022251fc053013d28f62cb8454947710c42374a3987da135a26fc4230b15136e26f83e109b528de3bb8088946b07dc115824894671d2c2f04a318b7a17ba517c05d036e05ba516c7410c120012515c25505a518a639e86288dc7142c30ec61d0dc528a623b8479087e13da513c8430b6e23b2366c32710e90f6e36683da944b0a941644a2385220b5a510c4d308c125e617382e504da25e250fc2e1042e0b1a4e5c5d71395287616385ab08c5286e02281e704452866218847f074e116450bc97f0a4d285625984569427165c22b4a1181ea03c43084a0f85220b02506c20505cd1cce1d3873294170b042cf8456941308444a74a0781f216e416a4a05877a14e2501c28b050602224c3c5510a4d240e13f890300e91c3e387852692771784387c9870e1d193e24789e28c47169c3d188970c36188c49d88d08c931cfc32446218c42193a500c2f310e918be317807493ff0ef44fec5170a6927ee07282c493f3018c127461b8b9622a42e5861b11d1252e4a5851093ef180447149e388461442364c6c907b5186e31185d10b9621742d38601058a0b0c30d88e291f725a44f2461b891223143d188970b76169c2d288fb0432029447683c305ce11dc42188db0532186a4b2c1e705851cce28b85268c47172c2e8885d13c6209a30dc5b5077a10c41d3851712ca1ccc39a86230c361aec36986e10796115427e846a93eb043423b49f3874e14ba4f8c48b034e04a24eac0ad13a927be06289ed896a27924f5c5170aaa14a24f4c52b0b3611624f2c48913c9279e1d3897093cb0e9c22e49e38622180c43a49e186760b8a4efc10d05c92776061845893b709cc1c64135826a088a365c21105c5184e1ed86130d952766031825093af09a40f0823493ab062c0aa464d8e0a1932486c90d0c912486116824e836b06d449049d3821a0b9a4e8c5270a5e145c0f68804939f00dc01c82d6939b16d42b684e70b1211ac39286df8eaa1b7a4e5c2ab06ae0c224e4c0a7093e054a4e3c2a505851b1604d808889df13bc21f84728c17182c36283da938b15b427385f09387145c29449c18e8618324dfc27d0852162a251c08f011a0e1a105c1cf0415063e0c784a309ed17ce218846c8be317cc2c685f0937b164c2cc85ee93771d2c36bc73f0dad26a614389a8937316cc1a582d4936f26bc04489b582920d9418449af845226ba4d9c56d0b0526c64ba858a8d8f1b1c1ed49af86c60c1a4d6c31310b51b5630d86d508b126ae1b4836b011126a60fb8222934f08ac18649a58ba2175447746198c860f6c30c86cc93030d644c049a389ce17ba4c6c309061a061c4c649a1850202224cfc36705c92676109836305c1266e3a9874492af12cc288471392ae1c4a4ccc35705c9265e1098088932b249422c4993864e1f124c8c0d90279263e1918327100d26361358088931707ec161430f8baa0c3a4c4c9130a71261e396874c930b084415682e69307083c111498186b602224bfc70f0e5a1b624bec21306be0ba24bdc26712f3061c0444977850a02224bac7270e171d24385497383f20b0a30ec61d0dfd25c6218845892df145c43846518e8619424b6c2a912d7032c16249698a2225264a486d492cf033409e46698e8619a243fc87f0031259621885a092c71e2c456808892c310f4058495f90f21e1447d470d8e7e1c32424c8490eee0062336c7230cd9257640786031049256e2f589598ea61bea4abc7550e49255609486838d061d5432249538ade15a44a8c07507b618bc3a186c6929f0b8c173819102292536265846092971aac381c7050e051d1e3a389498e921bf24a3c43908ed251648a8726928717ac4a0c7530e4924fe15480d305891c5e39f87168d1b188434647538eaa1d4a49ec56d114924ee16182c501a623ea49cc7170e7e1d6249bc2a305c924d62e885ac9267134c2f149318eb21a1e39f8686925f11b4496c75912571cfc3714929887616b2340c6210d01249e21c8472924b187c33f4923819a10f423049218386022248fc7330b41247603a804b0c5a1d04312491b81ca0b2248cc05d04a1245e35c863780ea186431b49098976142a10ac1e104291b6e48484568c3f187c36d49158e921d1a489c70912231d54389490f8eaa1a0a486c73f0d4d184600280750c1a1d0c317460f800a1844307490b8e5a1c3a356c6210d59242635289078e921b52482c00507b6183c39e86c88cf7187433d46798e9219e2481c62d0e8219ca480c1fd058523fe17e824c91fb06fc0d8808891f707e4100801891f3212c42b8851074e11521f5c3eb003123de104856f0a6d23d607e84e9068623ce236859f05a912e621084b90a2123c617682f10f51) (q (ReplayFast.packedGroup 6 0x2bbc3764afd819e03843964ae395c60a644164afb8956142a57cc037006a04b257bc2a305892bd620884170b110fd61fa83f308b92bce1ce839f0b591a6e002869a95e3104420a850e95df115c1fc84588ddb184c37684be95db0e541c8845895d706640be8128892710cc249845695d3139c0804497886612ac272849695cf10c421a89c1020105d60b981750bdd2b9620b84150bd52b8e1ca8397123d2afe2e484eb157d2a362c5858508422a32570c5c9069a15c42f64adf93161a0c4f8463b8c761d6256ec0e115b7080c1654ad98aa61b2256bc33f15312a3e0cf84b508462a3a56acaa10b112b4e21188fa95a30a8c1898315152e0b1440387e7159f080c0fd80cf0e692b362b685af0bd52b2e287857f0be12b262a585190a512b1e0768128958b10cc25584569587162428185f0958315ac2a58584957f0d3c2f74abd928216123a0c00d0e812aee19d8a98957303b41754a7d90ce29f2534c00d14d12ade01b803502552a965528476956b13ac0804ab3868e0d2430a4ab18e161af2557c5c9067e268a53fc81914fd2ab63fb87d7085a033c3504835906a005c00680150e552aae36f864495531c2c2944aa792ea1612552c111154713dc2394a8f951e1622550c7030e5d2a7e0678722953b122c05e84b508ad2a6e2e489a2953317245454a9785460b0a54ac9a310712a4e2f5892d08d52a4625584b107b52a3e39787030a212a362b586b2934716c44d14a8b8b5e15b42f64a898d7e1d62543c4e509d62542051c43501e2028a542c43508ad2a0e3018a818bf621d253fc017002a00343904a7d802e0054006872294f712c42884a798aaa27ca53bc65b0c9529d600c8a738552033c1624a7188422542537c5490b1529a600b80150ded1d0600b874094cf180c300886c87530ea422e43c18826245c1e04a5384f2162a527ca4f0f920c4c3e74a4f862a0ca43f74a458b660b4a4cec18b015a04624b0c05d0491225e2d28460912723740f5888f910a22cc3c88610911709dc2a689508df318dc37c488785120a045294883855607dc10882e705c604241b1808900a60a241114103819a04140818139133a014c044487f850e0e3243dc02f0ac6094243cc22b14be005a430c2b3149e0052417c6790d09204e2ec84a6861f0aac1b3830e8feb0acc15883e88fab0a5414b860e8f67087c171478f85560d9c2ea83068f17013c04f428385060a2c3c0414f85662582081c2b3087a040c0a780b08f032604044814906091dfe24f85d902a305443bec2b106191dae2d284628ecf0a4416a475585220b4a0a8c5d907d205443a4c2b3061905460a883e88e8722b4115822d001a1d0600a871e8e7f16ac158873d8732119239dc22904561b1c044473990ce08b40068867045608b400a87228e6f16e452240198f26006239ac79f0e691cb63b1872c8e571dcc39547238ef61c8a390c76f0e411c7e3c5887e8e331e3c38f47058f361c6237bc7670e091ba63cb86f68dcb1e8c37446d18ed61b92350c7850da10fbe3c383ee806700cc350439b80860e6a1c7c77f071d085602082148787106c1e146c78f0e1b1a1e0c41307810efe20983be87830e4c1e043bf87260efa1f7c78107dd005e00b83ee801b00341f74015802a0fba00cc88700311cd644980188e5b1ecc00c472b905e0062391c86100311c8640980188e3f220c00c4719911e0062382c7d500311bde44580188dd3225c00c46e58fea0062368c87900311b1e43d80188d431df400c43e987d200621cdc39b00310e3e1c78018873b0e7400c43df87be00621ccc39900310e7e1cf80188c2f1a8430b469d8d421a72333c6a10ccd194e35086528c871a8432140758dee01d2002c6f7000918ae391862a8cc71cf4331465f8e7a197a31fc73d0c7d1ade39e86b68d671d0c363460d8e861832357c7430d651a563a186948c5b1d0431641818d5e060231dc73f0c751afe39f86be8c731d2431c46358e9218d2318c7490c611a463a486908d9f1c1437246c38e0a1b0a1fec72d07f9098e39682628d831cb439546718e5a1c6232dc72d0d8114fe3aa853e892f1d5424b41d98eaa0762051c7550145168639c85a08cab1cec2d0463b8e6e168231cc7350b4114fe38f853e8c6b1c8429f44978dd2125a21bc6d1086d0ff636783fc84c719c413141d98cb607620c0c6550301028e31c80a28c6318ec05140758c6a01d2316c62d00e918563188074800b185400246178c2e00121e2c4830789284601b8a10936f0aac4db48f58b7223d248ec035123929162408a6891ef16dc47b49b9835a2912105c035041524862af8920935f0aac4d7499d855626724c5c299137103fe01b80fe841b00e41064437872a10da1d9c391076513b620a84ec87630e441d8404b806a012a1e0c03b07810efe01d83be820300dc080457786ce299a216c2a71315015601e8054883310642164115807e045208cc03f0231044e01f8112822f00fc08b421584d2085220fc41f0aed13de20e84f6888b0e7422243b787320eda1dcc399077115d620f85748af3107c2bc451f873e147a27ac41d09e90f0e1cd83c28c47172c31149c982be27220c7c41d031d29b62b68a6b8a2e14da534c43101f211b2185c30b00e9270600289c10c79299e2ea85f88c1b18340024a65809e088a531c4e10bf11a3e3aa868e92f7026c4bd4609800a) (ReplayFast.packedGroup 6 0x11dc2398193014a044a4e6ca8b0b2a14d24b5c57f14e217142f6437d8d161a1c36787591705044608885fb10ba180c422860110aa1ddc42c884b0786108c1be89cd10520bc41a282ed0f5a203442b8b230fde07f4216896b05960aa406d8848964715b413c85550b121c9439387530e1617c439984e1124e21424e6c6010c0621142fd811110b2212c1be87770786213c1bf810d021e1eb4179880d16d22a5a1bfc47908ee28a42d5819514b10df6429885d0b5e2154591848306fe2154211885d0b5e15b44298b87077a2d641be859b13992d2e17182e7067603b449785f092d70b0c101842d12d62122591c85310aa120c5c34ad9870e2d842c34ad59292115247cc5c517292136218846a908f0f2c29a89110d751dd61a38277070d0446088884a8703152c56c411190b217ec42e8603108a23e41a3833b170220a43008b4b10aa213c3bb8775108e21342b685af07860e042708a49124e11e42398851022216ac17182050426215c0448b970a2e0e9c0458a870a6e152c38a870b16450e062d7856d08460d1c1a48775108e21341c085eb0b8a171c56a8951172e215a56ac1a904fa2b521c0c75d0eb61c0c360850f0702162247cc5fb0c02180c4228b4b10ba21543bb8775108e213442c83c31096215c2b685af0a2e108c5c388f904fa09dc5cb8b990eba1d6c38186710d8214dc2c182050a962e4c54383a1074e142442884a90872117a5ccc56d151617c42e28a86972f108c28b8553074a26cc4ba852691f3212c211856d0b121c9439887270ea61ab44838a8b0be20e1c2cb84e109fe249c47c4b958b8e25425c5c4e7150e0f041d283ca8d2b18bc34a8338970317ec42e88590ada180c42283450b6618045a588550eee212c1e18423170e2e545c58b81124e1eb427081a70be225642874b958ada16cc38e87170d1a1d6454585f10b32138416a80ed08f12e2e428884b08462e2c2b683450b661dd4423884d11ee14dc1028857074e2e4c54585f10b32165c2e284e108f203b416a86850d12243c483865b0d4623e41e984b109462a1a5c9c7570eba1d6c38586c30d8214ac1e9858903ce2e3e022827304452e2e28b8856970f21742b6885510a629244e283bd0eba1d6c367867108d6166c29a4b4b8c02180c42285fb10ba21545c38b8f169620a442c856d1716212c24784890f5a21445c0c5fb10ba16cc3008439128e249c076810b09c213dc2f884c50ebe118434680df17012e4606e8463004e04f25a5c601170e2d2c42a4b8f90ba21541a2882916971ddc1e18b4a971b171c2f54b4b9096123c24487ad169621425c5c77707852e26247884a970f21544298483109529c62148a70970b03e42428a070b3e11b2296c59b0a592e0e236859713452e063b3880c8a1b06842864b7f8e26162256acad50a1d2df62aa858496f7241c22b4b798ada26cc389c7130a692dde29a871b0e2e1b3c3ac846b16eb165c5a24b73891e108c47dc0bd033e12d447d4b718afa14a234dc69b066d2dbe48386e0955711b4555812896db172c2d64b6b957a2d125b4c20103f221225b3c51115432a842c54b65864e0c5c4064a8d862e2a325b1c58b16c31b043544ad195a20c444124a9f908a0c8458d831f0fa22a7c3f842698c1a1ad41df41e184d207824cac0bf132a04bc3238679120e0b0401089dc96bf07bc1604995803a007c4ca4b5d96b61cd4530c2b114c12d6e159814b06112d065038b410e6d07860f0823296b316bc1de84e70a6a143c381871a96af0a441a282d492e30e9c28b848d0b6a0ef450c89710da61b64488865b0a6a15ec1e54969914e239c1d388eb0a2e25a430285fd10e623bc2b68b57100e155413c8aa70a4d2d5e1928315104a216c5aac1fd138d2d4e0fe8a9693330aac4cc4995932a0b025a8c3bf0d6e1b2248bc917077d25a647084b5033e02f424588a711ce108c4b489e5114d2d3e3388688969b00b41dc4b4b821a251a07bc2ad055e0e62079c0f701e61842357c29b053a18321d8c3b10d5e189a371c48b0dc61cda5a4c5eb128325042c14b478c921bfa57fc6c10b152a36193832b065a20343f787cf151a080c0fd884915fe0aa41624b458b62139c2f54b438912117456283a312a12d06367868a92b7256c2844b3f8c0a237a59ec7c914e61b42595c7e501c22caa59dc7cd01c21caa4b8c48112e12cb624584b3165a178259cc2a3058d2cde32d86d8948312045204b35891610a40d2895692a7162c2c284290842254a498c34b05322a6c4988a06966312cc2f0874b0dae1c345984b338966108c2f083d30d7e1d2a54fc2a3152e0b1401581fb153d2cc61518a97058a079c05985290b362852597c48b14292cb63a586d708b92cae3f280cf0e090a2e1458918965310d422c4b2781c2033c38f4b25853e146c31c42a1854210d431c4b238a32149a590c6c90a36183a58fc7650fa62542546c2c305960aa41538a8c963b0aa43964b1b862e0c744074b19869617b258bc7e1019e038400c41d7923e075c17d4b158aae1782589c2a90e552c461ca839108a92c3e55b8aed12a12c3645b88890f2a2542585c049025d2c262a9854b0a4a0f6c30b8435016e1162583c8c1002e003400a8734960b13842f74741915a1d02506c0ed14192c0e2af8a7e96030d4c1a8862e95ff033c546c0e110911bb62c58a8d085218ba249c49308ae))) (q (ReplayFast.packedGroup 6 0x1e06155835705ca0b8c1098211181e0a1c14680890f02062c4e58232985716bc2b685511846161419d872505c62444614c20514d5309e41082f310dd2dae2b68b6a984b15242c34b69834212d45b44c238b7a154455e4b1d85960b140fc8201163915ee23e84b309ce16f43a586ff0eb21784284857b168930864e38a8c983f170c088411d8b62047260ec1f904021b924b9c2a712e504860708120823b139c08e4c1b92ea14a25b7c6e9019e1f8a520c5d1054a0c2208fc7cd14e6047c153872b1676048610082ca823f1f3453982c3058a07e459d411d88620474090811f16de285208ec4850966142c37d86fd0dbe241c2f9811d1481306643582790ffd271621889c49697201c2fd8808938b16d427389c50ada08145a54c1790d209e43fe4c1590e209e44024c1390de09e44014c118aa22fdc388870d0c3e1d2c5e64c0f94920e324e2c56d0b6229ac5ba871701da1d64172833b13892dbe5b785f2981b209c1778842981721a4604c603119d301e230845f01a60e62602ca6711c12f761788bdc980721d4178884298031514135823297ff0aa419a82c5019e1f425fec83705de206a5fdc2f310d12fe6388861f05752fde2a889c2960316cc580862f17eb13ac2f74b6996d2142a15dc2bb142923c647887aa97e716f42738bf3168a15fc2be874697e71d5c3ae89150e0617842c0850897cb15442de8be497e316bc5364a019402209a5f7c2f310e52fb641c82ef10392f962f085af17c92fae154872297d32064179886697c32f7c5f0882a97bf0bcc5ef4be78e420bcc3914be58ada1d144888a6a96eb139c2b68a6b0e361c5c367875916ea11b25f1cbe317ca232424288c697cb122c24088d297c71eec3df847d0f792f8640782ef0f5d2f7e478880a97bb09e43f6445b872a0e4422d453f94e215fc29f4115831604525edc0bf008e04ba5ecc4fb0a0a2d22280c74d0d821d143a9856d136614042f54bd78276008c09f4bd5855a0e6a5bbc333064a21ca582c3a70b121c9c483870b13d129a63ed8a6895ab2b542844a93877a16c424184e716ee16542cd8a928d8b060c36244a7885e165c58284a697a717442ec8b0697a309ac13681e4979f110c05384a6979b284c2f04bcb88b2166c29345258a4a2c242198458895f12bc272850a9793108c2844b218a322c825e3c28d050a0d84044810905d12f1625784e50a112e760a0818502792e6e12b85110a1602540bf8614972b096412a853696f307ac3074a49837a06bc0444777811e02442c543d18122023428741118222216c5cd8b9d10b2212c5ca8b7902360f44088885b0eee181442a8a490846214c4a28bc1096621425cdc11110b621745468b9a978710e42304939927227fa5e0c5ff07862eda445c27d0aae222a5dfc19302252ef607683bb08ed2eee2cf846e977317bc4ac850a976f10e449389471646064c230849909ed2ed62db80f9077a28ea5d9c0e512992ec63ab870b0a4d2eb605b80c10c192af6545856d15792de65bc884a970f03642334b7996f21eb2558c52715620f2a5bccb79170e2e6e2ff884496f321745bc811110b62a344228bad173a044442d85bd173617825d6c74d0d822ec25cdc11110b62a344228b9b0c0a21525cdc4a90222216c546884507a212cc25d8b9b10a21f3c06f8baf037226740b44b79975a211442e811110b6216442b85510c0a21542118b7910a62e6c4a24bb190b2181442a8423173a26ca5d7c1b901b204ea5d6c11116ca216a4a2c5bd0bc225144d94b9b8966214421c8b9a8c3b18742844bab89d2138c4a84ba98ce21b625d3c51f12512e96113853e87a3044442d83d110aa18145caca8d10890f465c3884507a2292642c85b509f211a4088885b0bfe217452485bd0ada2e542f54ba38ae215ac4a84b798222216c2a885b110b2212c28b8423077a2de25cac75b0d822e544258b7b884626ca59bc1ff00c209441248543046924260cf890892871d143a98a8a87a3250c1e8885096672cdc1e94b31884612cc2de85e10e961d343a786d70d821c0c2c18b350a2215c42b5812103362d0a091c551074e2cb40918b329287044442d8853170e21142ff885d0b7a181442a87771096108c42b8859078615442b685af124e26cc270894287a3212c088885b170e211430288550bfe21742de83d10f5a2cc442b4b6996f61bf2598cb690222216c2a883a7165a2cc4061880c97431544211873312ae1c0c38843d187a218145c3884496ff0ef42b78b7e81ff028407f43c58e060f1422a4b9f821a27d423c85ab0bee0b921e8c3d110b11d1e2f087470a110f4642a811110b62a3442285ff109621742de83d08c3b18742354b9d82222e5442d4b9b895212ec23080d90f9d27f62d7856d13f92da65b48b8782222a3442d49ff8b6215b44ff4b69908a181442a85ff170e1eb4425848316d2214a5c3c11110b62a345c38844972b154442b4b878c0a2e1a5c4c4e1124d2e1e5c4885496d3213c3bb810d16d10f4627c85ff07a221742d7856d01da04344298a49077a120c5a2892d08e12e0615382c2943b037c50e43d18222216c427877707a207040dc89790546293440643d19702214c42583bd0222216c09f86050bfe011442a885d0906108c2b685bd07a22a245a24b83843e04fa5c0c84f0eee18142ff8b6987860dfa5acc4230a1d25564aa87669647) (q (ReplayFast.packedGroup 6 0x304453587150e362444483870b0d861c944d989e9169a30224f4c51701860e9c576884707a627a401d841318ad3166092878511e2010410282f30846123c27c85e510be1de443289cb0b5e15b46148a6b169a1c5438d8869120e1c2c36180c3074e1ccc1e989e918af011c62ac1eb0a4930e60928785084630e44e582b9184d30ee21188cd0572232a61cc1250b7a23c43c28041078608441098423091e13e42f28c2902462d342d7856d0572232c45c88890f2a22dc2598b3112b615242ac84e1100631c414386e903fe30e452c805b04a130e62d582dd08f5048e614878511e213e42f2879b13962d3446688e5024630da614c12505e61e144788c2910d6299c4e54c29982230a261bc60311d530ce19787e4985322f43cd860311d60ccc3f28781063a0442608c42314ce235415c860311b1300e18d811097fb1554484897513650ae62a889b30e4e0ae43858bf6929f30d44a74a5986c2296404441259042208c28b85af0ada049429b820511e21e1460188190ede1db440888170846123c27c85e5169a206c09183a7172e20945c98603101e069c56b8111055617441b182e317c20cec0448a8b0be2022c2e28a8704ee16243938bfd0e1615243994125904615b441088f10f0a300c3b7876d1022205c211848f09f2179438d89110d861c0c39289b30b1215442a58553104a2d3440d83a707a60124092860316b2203c13b8a8686c70aac109836305c5300e40e8a6710452ff63978bed8e06144425485e297d7038c3904bdf8e221c0c5ac4bc189ce2d6257fc54915fd2ede1718b958b5611ca3c2c8f1186620543c289eb8c06229a484c1ed13d51e162f284f90f0a242444f8b4d113a030c24588a5114612cc15c8c10969b10e41e18927154a0f8424c893d97862d3422f49098b7a12142738909127a2d12484c78511361d743818909063a1f5c3c0811091e323c463242bb896616f4211848f0b5e15b4545894512b61d5c3ae875b0a9a155c48387030ce21b0415d8b350b12166c5ca8a8691e3046c47884f918c6299c5f68bdf05de1dcc41e8bc117fa048c3018bb697bf318c5338bed02362f7c47884f90ede20845e08bfd024625725c9c5170eb62e4c3388c288247123c2de8122976f31ac4124a678ada2a4a3b1cc6d11e22fac53387630221299e10089c68ec7319c3b183c3186e2fac3d98c0311e2299c4158ad70eba1d6c381867118ea27fc4208c590c02047c62b8bb7033e123c2118c55096a1442533c7b31806172463385170ada16bc3b183c3186e2fac47882f106962a2c3ad867113fe29ac62c820518ea21cc3008a67176e123c2118c55074e2e4a5f5c8f10f66300c61b8c7710562fac61c8c6d0aa230ec088834b12e61c8c1548c6715321d5c3ac870b18c2079c5fb4c3b987223c463e8b55187531861638c3d01a631cc62a848d18c12fae4788c7717d61fc463d8c7d92e61c8a63dcc3714ce23c4636855505520b141618a73127e02cc0f38c7318aa27b44bf89f297d710b45f5890098f313844ad4c7785e2047c63b83290fd931de2168b13120131d6100812118e60c8416182a5022131ce3e682f10fa128260098a0898e31104087847a884b10940d4851098df052c0b64a058a2e28123b1c77b0ee60bc43b14be185ce06441714bdd97ba1d8a478cbe111e21eba636c86f05e220f2635c7c505de2102634c7e301c22dba633c87105e220fa632c83105de2052631c82305de20fa630c70d0dae0e9c05e8bca98bf04843634c5d81ca316e0fe82ca98b321ac178883898af20ec178886c96670e9c2118b3313c9315641b82f110d1314e3998a3b0d9e1c42628c043078531161d386d70e1a2f2c15e89f28e271c4c2c147b38bf617fc3d987c50f5e3114627ca8d06562d543d34c4d887a31242d582c6989307e4100839c988b1ecc2ff87af0bf62fe63e28be9864e1ea20a7c14b029d286626884c700191ece2fe85ff0bf628645f48be1186230cc61389cb17ba2fbc5fc8bfb188a312462782f301c62a7c19885d506ce0aac3c783090fe21ecc0a689b703fe01746268738989f28642ff85fd186230cc2fd8bef184e272c5fc8bfb188a31240718bdd17c22fa44078a8d065617541b382ab06121fac52887b3029a26dc0ff805d14fe31361da8030989331244078c4b865a1f2a622ca190bfe17f46188c330bf62fbc61389cb17f22fec5f08c45055e10f462380a505ca0d9c58d811098930bcc19987d0988f118c2308403077131162fd85ff14322fbc5ee83c3186617f461889cb184e2f845f382ad04221b2c4a785f7124e2fe45fd4bef97de20925eec00f000e00445f34a1997ba286261ac03f00820b9a5eeca97054617fc2fd821903f208040fe82e7186a02941624a198bfa17fc2fd8c3917ba308461b877b10de21c41e185510a2e0b2c4b982c3016616ac1548b230e4621ac0738a1910d1310e19087d098830b2c61fc973167530f615480cf058d2f760fe820103f2079c61b8bdd0e4630ee5ff87f097bb0bc45ee883b107a20fc211855113622fda61cc84105e221ca61bc86305e220c261ac7230e6a0cac3684bf9891615440918ba10e66165c0d38bf9101d30ce43182f3102928261568a088d970ab43654c31903e0bcc436411d890a0472617cc2d104a0c644034c2d863a0c7c3f54115815a04525fdcbfb1035272e41182f310e1) (ReplayFast.packedGroup 6 0x321c139827b04ea083c19d822f173210845fe88e6845f32243ab420f85620044607820f045e0c1c13885d70ae9321e2b68973104a201c64385850e4e3226385890911cd321e2aa88e6990b10845cc4c8397c20d8c0444c7593e61c3439489a78846160a4d0c17b0251164e46580c30f810b661d388a4848f164c008822b048e0b6451a897b03ee2684127814918e90b66115824705b20c122c9c0110016269c1158247002e1df416cc14913410b4616c859305a132063ab85ec98ff030c259848b0bc21d443a586810dae282a63dc5b1103931ce1238c73146931de48780ed16ad31ce008822b048e31cc15889a102920c14186897b14ca31d6204816a98e708ac12381f7049d296e488875313fa2b341dd8a5a958728b431249c18d4e1ca4561838681ff270407f4879864e20aa123c0110016269c031824710f126860088a35051226820efc22b056200440ef85a90b4a0c1c1868247031a07dc51a828917a20222636cc6310d5268e2de89a297f32fe41c34c678522281a5fcc1a717f1091e11580110016269c158806300ba005c4c089ab0a3a1df42eb818d136e0dcc5e8826f048e151a632ca6711d5318e436886310ea31865338870923707ec48d4c599516208a54aca951075077e62c822b0022002c4d38c4703be117c268815f0efa005a0efc22b0562004400583b9080a100c20389f9049a077c4bd816b05fe16b262cc22b0022002c4d3887909a2117c20281f713f1315e43a85fd10d929161a58a4498ab001c00886a094730f8c51c4c3b854a0b124d3c14d0bb21fd44d34c3981862d7c62a82c09853030c22b4c27816e2a12608c35906092ffe0a6816a97bb01841284b13854e2c4a5e9c5ef04c217aa5e6c907122a2f325dac90714151df62eb877c975708a41244ba98bb2297e0a683088a87150c52f4641861619040804ba391d20d1441e4b9b97c20b8c0f2826b06e1176e57983eb07d2176a5cbca7312e6048439a4b9183f6080c39a4a1988c228646234683825a1a0c16c4b238872249c5918193188e00240894b578b662d5a5a1c14d02d9204e0a688129667014c09c496b882225aa4e2c47d1389124e57684928a0316bc280487b876a21ea57ac4891665040e007810285730e4c15c4ae7872a2b9a441c0111105028e05b80a28a7f104429f445b88b62d0a4a9caf512a5124e20a849296eb16d45ba4b8b95e22e6a547c48d151d21ee014887a88df16d423744a78b22129a5c2c417174529c62088a7092ab0bbc4aa4b7f882a2eaa479c5b911e52d462dc8b84966f16d45bf40f3806e03ca56fc2f115bd2a1e20a8a868573105415c4b3186562ffa47dc48d11f52c9e0058b3695cf00dc5734b1f8fb22c7a43cc2b110f125e661a897894130044504429d88fe2ed2051c29d01451cfe159873e86ab0a241aa476382361d8a54fca8d153d125e2e3849695a30c5c56843c180760f02582c0e5164d2bf606b8afc94cb175c5e94a1b82de05a4030814b0dc91e5e462800d0f2d27a65d484588e23065c09d446f88fe0ef42188517074e14ac38487110dbe1b0c30f846f079e11640768045016604f24f0c0db04020b1a4a0c0511722245e5ce8118921b08b418643cb88460f2a478c90d02510eae1d581ef0a551e5e4628017002a1b923c2c81514ce207234fc8a30b03299c46a453f8b0214fa339ca7312e60484372464380b600240178025047a090c184809f081e05740a944a1832a128427b453b89ce2d02292c35705560b8a1e1c9410be10d560ff8a64824f15b44848bfd0e121c3421489110e5227f409389168573139c2728b50824f155413a8584824b108c24785bd0aa217843a3874b0e9a1d3c27586bf0d821c0c2c185110ad615c40d28b8a8247048c61c81250f0a23c427c85e507860ae4608812705772d3401f8787008601fc514412785e6049c61d8c0a824f00e4533856d0b5e0bcc211848f059a030c2928aed0576145c5cb83a70a7627945c98459108e26cc2c48597086a104c2a582550bd62a4454384eb09fe190c024810107a629dc09342bb81860b3445b8c290b2e316424780c315da2b1401c856d0b5e0bcc21184b305762cc42a6855712b6097435984eb0d3e0c741aa4525807215b4211848f0db21b5c32d890b0d821bfc4d9858904e6095429288b70f2e066c0d2862d0ce6180c13f855911cd1e5e4ab8c588a4b145c1d389e085730f0c01c878514ce15b42d78c39024a0bcc211848f11e213e42f2811b17ba217c4328c2710d60ae428b8873169a21a406183a717261494139853b136615243cb86d90cb6242c4f0c3d3143614aa3cbc3a713ca116425485970bc62a2c2d389e08a771c9c39489070e161afc4f48c448a4b030c2c48b050e4e1ca40f781eb120e149462243c38f0a30e409288f10a760bcc1e1856d0b5e00fc3bd879705d22664535833b0222302638b875915310f0e53382f30786299c2b685af05e6108c24784f90bca0ae46048a6b10d61c5438d8b4d0e161b0c43489e90e650f0e1e184f90bca23544378b4d0ada16bc46580c3185210bc2cb859b0a6e1c5c3ac8a5b0bd530a65978c588a7715b42d78c3911e21b4c48887530a7614dc1dd85950bd617b4270833b05c616ac2398c28987330e409282f318ae21bc62cc60311cd315e0918c3911e21e140208205024a3164604c423091e13e42f285af0ada)))) (q (q (ReplayFast.packedGroup 6 0x40e03e8102940701f4501488780fa221a441c07d11050a0e03e8282802f01f400b436180fa0d824bdc07d12f50db603e836c935701f44d5499780fa265a4bcc07d12f128a603e8a28836b01f40da498d80fa26324dbc07d136d260603e8980811301f404448fd80fa23f2552c2b50b96175454fc11106222c6c4394a8f91d60c9c43847b98b22163c2a48409118a1ee4467487990f22102534c82b0b6e21c250bc55f0f2d25d6404833111dd102e0318249081600ac0b7493b931e21cc19887f0924b044454f831110e5231607183b508cd22f65bb87e7064e1f42366c6cd11dd22e660187d0893b0c4408882ab0bba26941708a610bba0c8c19283110222269418488b9093a22f45a588c180fa2944430800d15e522f62fd84d50fd122e62ee89a50bc617ec5a5855f0ac21fa40a68796916b030c17989f09163117c0168460915b16cc2d7883e9137242c29348198a4a0442363c5b30b5e20fc36385af0b22163c46688e5103218044758551114a12343dc486789661544427c93b165d206603e85af11be0ad409186c7119a122c06188e50b62235c2f285910b1e229462883a7010e0dfc36e86d901da188448589f10a4e21c42a88c368ff7122c3edc48d11411ee604383a7142d1b1e2d785b3107e16bc363860510e2180419388ea8d8f17942d785b10576235a26cc43f1025107649282c088370c943ef43e5864a1f921eec5d10bc50df646787e709a2131c58341f189a613142678a6882c323645e188ce82270aac1734087874e277203ec07d154e16bc45e407d83e2230426c807d11790216273837c80fb01f460a8aa680fb2a9c60b88670bca07c4460841b07ca021c042841d07ba22c449388ad02262b4c1b9847908e6226c30088b9076e041c2d585a5116a0e9c45e8423091215b45c98ad7109e0f9c2a485550ff6298418485e30d8e054c0b0807d03fe014401843e78e6625d42c14113883610744588927115a2a9c0f888c1022622f444d83e709b3180445a43e78ada152421185830e4e1c2c39988b8822707c446088b10c0222d43dc841b083a249c4568aa7182e219c44d88bd0ada044c63883e702460a8c48087fb04f22a3c3ed897318bd0f9e0f888c10c0222d444d84230f72106c20e8927115a122c0d38aa707ce136413985890efa1cbc4628bec87cf108c0d3808707ce1fec13c877d0676231419f86cb109e08cc28ec2ab060d136620e841b18e207c44608601124e2a9c2f283e5154a07c446083e507ba16ac2d2890110320c4442785e30a3a151c26c4113822631123bec77d070d311620d841d08e5305e0f886031181303e13e82770a962f762a98a86954f07c455388c0918b07c446085cb0ba2231419f884e97a3007448e4945837221fa330c201137507c65e888670cc207c430288b49227244c399466197a2219c2ff88c483e322f460b841b083a249c45685bd117a226c0f888b8841f108c259894483e315441074005800a19840f84bd1951a0c9c195881916aa1fea02ac05504452d8606b8af695a7106c20e8a54950310f41ce4a4581662ce24e4c2a513f526ee06d82ca93130e9c2a88455127726ec2f047878b16311439441d98a360762089c41b010a1074089477d96c2162239dc55307b5044e23c8441022515e608282e680fb1e1c042807d01aa03244e4873b0619151e0ff8bdc8a3b1e1c042807d0d8e1cec0fb824a84f70a6452242718e161cca137c517077a2624399420f896624ec39941e580920f4a093c20f03ca049c3018866824f180c54089730022180c407885f10ca1de412387f110e2180443682b10ada049c1088c830d96022c19d886f121208bc5fe870904ea15e2093c60310e215b4300886d12e6203c42f88650ef2091c3f8882b04e211a41378c0f07e221bc484822f17fa1c2413d827508461d4c0938353173109be438856d0bca217c43287790ba20ac428e82310efa0c1c0a4833b04de0dcc2a3825317a215240f3886f138608bc3848bfd04f615e63a98c8484e3180c2f2860118d9079610781e504e115d6264881283cb17942e8860112e60ac40f285e30952134c26a8575181e1474118854704de0c1a2bac5e506ea0ac40428087103222f445a88ad117215d41b9832314c21fea2bac211138a22c44e987b91136069c24580c315a515964a489e483cb18042ba88bd0ba2180445a8087010a0f9c1ee85e506ea07941b98a610ac907961ee83e70af2106c20e82b10422159411581e50b5211cc60bc8b1182b299c44d457983ee1592137c26f0af115d660a8c0f0562174428e85ad0a92091c2ba4c15848e17444b984d50c02178c2a484050aea117c60a457592e615d421c8c15982a200c1918820982b0dd460a856d191609e460b87f70e661c343948b7b1001322e2c287270e16322c11787fd0e661fda645c81b0e66205260ac8051046305446688df114a07b44f989b1884626c22bac69f0aea30662b68c19103e2004644c279045d30662b68785183208bc643cc870ffd30661ba82791832321e53387f68d3f239434f88dc981f091c2e88017099215942f14271841e2a9c1238270954f17ec4624575900a0c8c4114271841e25cc2fd882706462022117c555045d083e138820f10e509c64b988251182091c1918806845f2a9c484420f9182091c40388eb112222fc3ce8973104a18142ff88e111de) (q (ReplayFast.packedGroup 6 0x84c1b18a570222139c4978aae86e3315c6568d0f021203b46858d13011206dc0a080d51a22339c38286cb064e049c1b84ce799ce084467c83231a0d344e109836302220cfc52b847189ce2abc54d875d119a1b3c2384a5791ae339467c828114ae1c62238c5f308e1344608488d71976084467c8ce49a1f342c09e898501aa343665d8ce70e0932063c98b9d028206dc188808906c6215207bc0d9027a04ec640805112f216ac07b8462991315b46444a2181b22882238c471077a227262bc03f008201fc0408c5702260dc2685c105019204f2684c7851045341e64388049a031f7468087e498c73144631837f10d5225e06c88969a0b1f9453387d69a07299c4634d01938a1f8a1bfc10d06fd11b60bd846c888b12942224cff901a2abc40e4cd98292336244bc4d3112e178a57dc4e515f52f562d58bd513e933f6532898c99f723a41d383ca99f307dc111828119ef0a2404449e988620e9c4f489fe8dab10c467a88dd0e2a0e9c36a4cf593fe23722d0c51713fe19c42d04ce781aa03246734cf399de330e5338cc299e30abc10f82e699df299c44e4ced896a1b1c4f74cbf8e421c6438f8cbf0ded33ae19287dc9983208466088ca8837106c40e4ce98e32339e53386a099cb306446a4ce383f2080400c4ce181aa33820d6cc8103593386064801899bf07e4100872299bb07e4100871e99b707e41008718835b06b4044473d873a1cf2640c053036e04e2639c1ad18e52f4e3ab85170c71195e2ca85e70a6d142631c8c8081272f4c285850902ea024c32b4cd9835a059266bc4d50f2d291e007814b148e022266ac4c902d1334e101801899a3032c06d8af2999f03543904ccd86aa1b92426c4e71099332e030871e9973036465c4cc9931e209419587ea90932124390444f874e1c2c483844f13c906760ce850a998f2d9445c8824998b108c56a4a9b89ce2a6c49685f29987227c65f87d6998323543f18cbf89ce2a7a1e2c4310eae1d7448386cf078932f606480d50e6932ee06480d50e3132e606480d50e3d2a7e2188a9e996f10ec4094cb5858e08046234cb3898e134453f4ca981a6039c5794c7b817631ec4134c15829602c254fc0c516d129a62b082509183003400b8cb28b630fbc460449d8806135a0d9c1c10366022205dc49d017618142ff8a9f0b6232b4513449d893a32a453485fb064e3052659c0150e5931ce0db808897db003400a80170dd12f1e2118ab0970f134c5c34bbf8baa31ca24ecca9093a2efc6288b9e977f17ec05d8992893b2fb41938bbf0bca0c8c1888bc7093a04421b6cc3506da265a658ccb108fa122444f4cb1918e120c44e4ca99952289e4568a26995f01445eb813d12f600ac1114ca9995e32a428985b0970731444fa4513821a31444fa84790b56144c5c189d2995f16c46548cad821a32ae628837e995302ec54f4ca7811e2a1a652c0c90e45264e4c987ae994721c4192832306221f944028111036e17444db4ca18aaa2ac264fc7a310ea188c192832306221fa4404885d193b03642698c73945e26da2d8cc730b5e16c446b4a9f8f8e16bc3e148b9856a2a7a3e7c8b9064a0c443e74c9b801e001c3824851919e0c744284c99801e001c008879f064e1c8a64bc869192b0c9c467484986222122649c86906222142648c4c909aa20d23c0c78100821492647c36705560baa0f8c44703e20df20c2c16902da061404b81ca97ab0abc5ea431b86361f9a646c00d002a005c38c4c8b802a003400b8018990b005400b800d0e09231626888c4933f0aac4cf4c838baa0aac2d6484f8966213a638c03f008611da62bc03f18ad1bc630686f109d9315e02082e892ff1ccc4bf8c02969b232460188dc8f73237439988de8d8f1b5c37f89e2893b0d9c24e40bb8d8e02ec3dc8924954b31c462b492594d217fc51340bb8176177436385910b1a2d342ff87b918ae320c43480c3091612cc50a831d066222f44928aa50dae1fc41558367048e2d6c184874b186a1c8c0a485e1136e07fc44385491231320e2ff858d18a2218c5f6848f084610e4493894709c217dc437810f0d9615443918747095222c25a6c0bb0d8e1e8c3dc8875063a044419987810fd11ee619380bb81762d3405d86c7144d02ee36389f70176305c2458c830bf617fc439879f06462d2c45388bd124a2a941b38b5d136e29440ff82891232239c3dc856299071b1c4fb859111de22a4541842311da23a40d3848b18061b6436b890b0dfe0c4439985110222152425483dc81771b1c05d8a27169b17ec60a40bb8d8e2d342fd80bb0bfe21ca05dc6c7169a17ec47585b511b210e462889270bee1b2c4a3810f0e6a22c447380ed09c2229c4fb848f088e0dd417981a716b21c1c37e86210e1604a448480bb16960df45288924969b27dc27c87a3169a31ce46d85b511d931c630285ff11c527de63889f711dd31c62fd8c5f8bfa2382622c1150611305e46885fb119d305647585b71081300e246808697db21ac2da8870977f2efc46c4bc78ffe16d44024bbf8b6a23aa591c439164611da5c9cbbf08e52c6e26985e31162117c2b083b880fb01f4641424780fa091a50cc07d14310dbe03e836e95a701f463941df80fa077a362c07d0d892a9e03e8bc68f0301f43c04a5980fa29621bfc07d06fd292603e8a48801b01f4006401580fa0052430c07d10c1) (ReplayFast.packedGroup 6 0x1a1c33887030eb223dc2128b98970f11dc23c842f09c22b521bfc5d118a20bb41488345094203b43b38aa306461da41bf4aa398a21284085803f152a17745698a69073a0fa45514a6983fe29a21bfc6870eb227843428907121e0dfc401880501722a2c2cb8b868943174423b84790b56063c250830896eb0c44088478d99861f9236ac34505da295c07d84e70f1a10c414886d50fee200c1bf8b75170f1fcc33b86d30e12031c22a84a9096212ac2f18b210a92149a5bac6df109a0ef44024b69839e0832594c387165214420cec4eb03392d861c3851104b225aa594c25512d506a60d48387012a1442063c0c716bd2abe4b9896d0e3e33744dd4a9b92e625b433087229533336c16540b981722ca24f0c417082a17c24dcc07d105626e440589e1023e29e618a8110937301f44158837137229e43f6422f8ada08ba53cc831107a07b44d8c55504f226c453c49b980fa20dc415883d13721f340d084b5106227bc4a48984952b11040838c5108ed26e603e883d106e20ac3b985dd13722a54534872b039a049c088825305261724419882d0ee220c4211883f0ada2a6428b83e70eae0a842a585530e16292e31c83ab149529a602880d500c22e740a08031036e02241408a69076d2a560ff81f70e5526e603e882b137222bc064811104a617245578839152a139c23e8a9b0eba03b4381813b032e2d644184aaf820e31445144a9f907220c4533883e95130a045d549e1854a25cc16289e101961caa542c7cd14e63102510c7e1162e29cc66982ca83bf077c2d585a5087610f41ce8307118a08b4006418d860e06341864897970e174426985e3080a288421d88970abe0fba44bca21112e077c457843b073a15842af800c8fdf201c18b87ee81ff15b407f4a8189122f2252bc0850ecd0ee625a81a11772165c1dc4a05970a23e42f649cf8be217bc2e38b84938b2b2c1c349a381722a124c2c48913c506360c6815292cf077439548af8ba20324159814b16b60c34116822906e605940b48063099200523c6c413082e22bc426892d0be11b5636a878c926b0acc0a5890d002924be06b8c3a91371724088488184060b223dcc0910a2115be064856e8e370a942e88cd105890ee62e48b69022202cc61d402980520ee236ac037010a273a2d4c0d5194915be1598107043d0dce0c38372893b053466a4471854a24d2235c4e709660f144d143e58db2165444d43cf80c205bc0b28031093e12721bfc803074e1fda1b8c5a50161094e1a2833f1051087e2208c1480fb01f405080cd104e327c303420b988e00bc23141c984a60222050c07d11c6234447488ed0a2e028441382a31152314424483a706fe236c4808423077a328440440a180fa22a403e88d1195a236c21888e308fa23b44748517118622543d082cd01420ef423783a719f6108c35d86bd1562211c48889070a9615bc50284551522199c105407d80fa0a8c0668c5106fe1a7c4808b610392237c46488a111a6200467a85550e2a1c2c3dc41c9854632c468381c909ce340410f88cd114a10c425a83a71989087e67782a31389072646b88c7113e15b4211855507cd0336151817d019a04ca0bec051007a037c16381f91502311a099c0df027a0b1c4f0803f03f231241cc846281ff24443a985370b2a2b3207bc1c9027d03360658105027901f66318c57019a237c65688d301ee014c450821f19ea1c5c3ac8ad710aa0aac03e40a1877a046c218847f074e11bc1e781eb03de1aec35e86df120e28ec235845902fa028407f40f7819a32b4469881f11ba237c62b80f71142181c67a8c190e2e1d6456b8855110604cc1b88019020a259a1b8c0dd173a1c6a099c5d1193903de46488a1195a234c46f847f0daa02cc64080c50fc103360668cad1a11033662b80cd00a2014c628837f01ee087c1108371020a04240998089188e0d8c2d485ab17360e721b8c985155e0b9a07bc0cd18a20dfc029805101ee315c6588cc106e203b40828109197e02243658363067604442388cf3153623321b8ccb100a226146788cbe819b03dc62b837107ca32b434f80cd020a04244408483114a306438d892f0d41220634f88d719ca295c38dc56d0a2e03740ff81410392026c04b8355006208141d08a6b0e2a1c2c293854904a10f966568cb086e303dc62b8371195a1a7c30380cd01da0414084871b11020f945338b7518321a841028cf891031a7c066810502121c6c07680dd028207246518b75183208141aa471b8d3e1f7c457878d1102235c44f8ce50e36295e38c892f842233e238dc4230ada145c0d080dd03fe05040e4808b012e0d540188205074229ac38a871b12221c2c38187250a4e2d6425c8bc50b12152c275827712a1033609e8985019a037452b437181ee32b4660837108e31f7c463889f034233b21b8c4e719e6233454f87e481ef32b41b8804500a2014c07b8cb108e103de029805118ae036407b8c47043e088408285a90b560e7403e8b9a88e332b462b892f01da0424044836302220cfc34f847111ae231c44f83a708462b5c54483d2925f2614497813b12f22abe1578a5799d21c12497c0c91a190dc66568c571a160dc465880d9173a050434f8607036e2884044842f04260d8c52b8111090617241498aaf17a622921b8cd0b195a315c1b880d901ee2e740a080ed0c0e06dc5108089085e))) (q (ReplayFast.packedGroup 6 0x250619187a7064a1e940598531115f17442f185610abe23042b7c14d093a05b402e82450396061c18243c980fa0c8c3d383110222174419287a5055626d42b784a90bc60f243e085610abe02cc460814d06120c341218241048a05ac0e5809904460b7c62887c309421ed44f487bc8adf1d843d8856f0e861a9437e87570eea0e1c57d8897833a25ac28847438cf22ed22b7c3250f4a0c8c3d380b30a620f262e889af055626d42ee8ad30bc615bc2b0855f0396230402e8b4281230074061845d0a220f24048891c8dab030c56281a705e630a40ce859709251b0e251812e8ae717141a285730bda1d7c356868d14560e1a358c3450cee19fc33d890f0ea6193435382d3025e0e1c12a84a3140918f632286490ea61a9c37f89c481df07bc24580c3034e0bcc09780ef0d461d4c25386c281df069c24582f3018604bc4f881ef03d60e1c3ba863d0eba1c0c5ac891d009603bc561463d83de122c2538acb0d861bea249cb610bd90f1e2cb85c509250ebe0978b8f070d0a561d782948767007414bc1cf14210a562cf8295052e277400f860d145a18f435883b307920f1c287884d15691b0e04389dd0096148c313891f0b8a1aca1d7c59f052a0a5c04389dd075e1834313863d009601ac57483d08d130674594468789aa13243a087430abe09322b7ca4702de018439645318bba2b4c2e884d5099224d4460872d0abe14be1168a42872b0e541c8887d13ba1ec21fcc3f907f614ba049c0370f1222d43b0407d812614c4413807d11de21d4196837101ae1fa2298c07d01261b3203ec09300fa209c1e7c97312da30744dd86e4878b032c06d86e480fb01f404983c510ea0c9419183110fd2202444b885c878b024c03e88750bba1e8c192832306221fa4404885d15a622bc53486e48127024c1e2809310da0f3c295c32711c10f3e049807d079e14ac40f80c502661e4c06f8c4d05520a9c4a080188a570f3c049886d00fa031446f88d311420c8c40088dd13fe0c9438b87e10eb2225c56b885488d715b4488875313990f3e04983c5012621b41e7831110a90f3e049807d0bba1e4c436832506461f844008127115e29a400c43c5903e0a664b9866112da0062049c607053231b40628092876f0dc4165893f12e6080439a437198762a3214cc60701260a640628d0902fb037c09985ab04160b2a099c0df02fa04cc21e8cb48533024c03e80c5056a0c9419183111a0e044444b8d05083503166288439124e251c0c984f707c2131449e4093812603140d6caaf103503160498869018a3252049c1ad01262a6c4074093835a0a6406281ad00fa20ac1488873096616f408d83b716ee21ac21884e70ef2219443183c5168a0dc404943b7818a2ddc0d68863035a1f44062886f12760edc45c856f048e1c8a1dbc87300a203540ff83cf032e2e8443843718df61b7c48f884d0a6221c20d6c0c5035a12241b88425065a1b0c1db878d10290dc62448327114d06b606281ad084a0cb406281ad084a1a241a286c30daa14ac2358a8d0d0e0dc236ac1ad018a1b0c1db84250daa2a323c6c0d718b51b562128b550ade091c40a88210e42014406a81ff079e065c5d08822876f0edc361c7cb12e619844b686f6876f10941b8ca8d125e33220d6c325064e031434482ed056a0d143f383b7062223640888a5701da33243cf8ad3197a04f409d8051035a1cd411482b302960dc418643b7818a1f9c4c788b90f3e15bc5698cbd0e6a014403081ff079e2e7401881b701120edc140840513b11a2603e868910f2202a344c9730cc225b4395452d8e1a1b5c29684548d0f2d5440a452b903a25cc330896d0e31109641289730cc225b439a40c5818a21a4557881b064a03144668aaf084a33bc4634425818a1f74466881b113a232c2118bfd0ffa2a8c64942998912218a062c2991536203c14c8c6d053221c42b6877910be26e4431886f08460f9c28b8bfd0a96154c3f884250fa212d406289ef15ea1b4c36c86d712221b0437f88f70b12329c540442590e221bc28b8863152a0a443bd877910be21945518a69108a1c8c2e4834b039a2a2c3ab870b0542292a1dccd050fbd0dfe2aa842314a50a6614c848906fe0c9440a897312da1984350437f89121f5c1bf84891962205419187f715462dd214cc9b9068a0a644b9896d0cc20e6c1bf86f7077213842738719172a11e423982c3007e31221bfc96d12e6035c09082cb0d42079c0fe86d113621ba214cc9b9068a0a640d084b5064a205441089e3074e1bec37e8753120e28f462c429993720dfc41187cb1a1215b440b88110eda1dbc54a88151042108c1f383a70a2e15542a585530fd62a8c53481110e42172414c8ad7039a1d5c3ae870b054218e4361852b08660f4c1ed801d0c2d0dfe1bf8687084a2dd2343c78d0fbd10964dc807d0646174417683450bba1a1c342868b120e1c0c21284e714ae1b540768ad3115e1a245c344258bba1ffc2128127115e00fc53487188d0f174417685dd16ae03b421286d515a622bc3438b878d423154534468789ce1a1c36986fb0d131a2405980d513ce1ba2344c13b032e2d62343c6df109a0ef464d8a690e0910962ee87ff024e22bc65d871900a204f21bfcb7518a226e4176834506fe1d943ec87d30fae1f8c3f284230ada0e9c28b83e70a92154c1ee84a9170e03b43b386890d16) (q (ReplayFast.packedGroup 6 0x79c4908c91106a0534184816b0b56072c0c4881284c7241c56286790ba21d0c16084a909620a3c2cc859d0faa178c18386c90a920894079c56b0c69024648385d101860bcc3f682ab060e024425485e30a8607841714091834e122c22b8511085e1c1c2d686210a8a27c40f08ab880db0c44088833b0ba22d6c24580c3120e2b141a38349068a0bcc0368247012203bc395801b174607ac4198907068e0d242458ab30c5e19a458482270c1e26e42588c2681df17444a0824705562944184814d0b6102464838ac50cf217443a182c1095212c414785990b3a178c5c2830715ca1524112863512a101b618881110ba2241c06185dd0ff21fb431b82ab060e049c1b182330a7a2a4422d87f68003058c0d3848b01860bcc19280010eca1f4c036875f0eae1d6c35686810c4219c41c3827d01de079c1d787e5040a15b453587e280db069c3e987d90eca122c179806d0d4a1bf41c38afb04fa1b0a036c1a70916030c179806d04fa0e1c3538649025e01243eb406d8916030c4838ac50fa61f643b281a705e61f942b68a8b0be2165c2e287d709d62bbc4a8842304ee1df2000c163034e0c4408885d100da250424580c305e601f416c826300021d7c3ab875d0eb61ab434086210d1a241c3818775070e27c4097839515e2023c07782b7003a024414b82d28123069c24582f3018604bc00e8af1158a27c413185d1012212a425883dd107a157c0f5883501e605343a4883881df030c1798a0f052900060b1848b034e0b6418881110ba201b44a082f3000209f421483870d521aac36087030a2212a453783dc80032784061848b034e098c00080ee84c700dc4aa87708003069c24580c305e60e4c0008391105a2bb44aa80f50dba1b6435686210cb61dd409783cb123903be4f081a709160bcc36789e1034e122c06182f30cf2241c30882b701de255407880f504c61a8c35386ab121e192438182d3025e073c00e860d0c2e2844313857300962a444c242638916030c56289e1034e0bcc3ba898f079903be24580c3158a27842e881a705e618f435386a90d56192438189f1025e024425484b107ba20f42a4855f112e20d427580ee8123007424580c30d1202440e881cf04ee15c4131463d8916030c56289e10ba2069c1798775079a12a425883dd140a20f42af84eb0c7a20d2077c14d01dd0f360d382f30eea278424580c30daa115c22e87070b2e008431085ed0bde04bc2b584eb08b6247216cc163034e0c4408885d100da091c24580c305e601f416682ab079a190416c875f0eae1d743568621120e1c0c3ba89f1025e0e5457880ed052a007404884a907ba157c28f8c510b5a1284217869f010e07ac079889e8e9303bc21f84e1102502460d3848b15e2067404846418556022c61a89b685b3278416681a70916030c17982d90726000c57686d30dba1b5c36f86ad0c421bfc4268775070e27c456584eb0c810b664f081a709160bcc16c86cf8d4a1bf436746c38f6e199e25884210a210b6633c890705b10f3601d80350126192c32d878308460f341d3879485b3122c06189e1034e0c4408882ab00da091c2e882f30c22079c62b89b700ba0a2448c89210a92147c2d6842f1852277457788af05b2239231ec14d0c7a03ba036c3230ff21fcc0d383110222122c06182f311821fb414889550cce19e403682c10ebe1ab4310868d07671dd41c3812f05a6023c1d94667834e122c35286470d861d22036c0c30916069c4aa82f3052203d43fc87690fe619e448382c1158a1e1c25484b107ba152444b806d04fa10a41c38ad90d4615b42b5890f15220b4c3338b68912f2e145028897139d1e1e245878691831da43f981a7062204442e8848b01860bcc16682ab136a315c1b1808901161d24483829503ce20142b688c10ebe1d6c35686210ce20e1c1d7820514d6304a460c7f90ed21fcc0d3848b0f0e12a425883dd0a9222be2b68b990be2225e13b84fd15b11ede3ba8387140a13ac565478788ae165c54588048e931fe43b487f30d4a1bf43ab86cf8eea0e1c57d8acb09d628144b58a7a852b069c24580c305e619e4483874305821844258875f0eba1884367870313e20a540974689833a2b9c22b4611958a0b045058599137a12c4298c5ed079313ac5c241638bba01f4192832306221e943d3811115a617444a0816306760d145ad87ab0e5a0aac5288a5f0019058e03e83250f4a0c8c3d38311022217444a087870f820f2415f85310bc622bc3a485490abe058c0ac88c10d1212440cb81ef03d6079c3d387610f621edc30884b1112e09cc13e8277049208944d187570eba1c0c4dc84eb16b21ed24dcc8f912a22e1428c8634934709dc13e87610f621edc5cc87c2912f065c1c386a30d4a1d4c48384a708b20e9c3da461193721dd41c3827d112e1d5c3ae89070e06268c0ce8610912f124425384570dae1bfc44b49b98d461a943a98907094e115a4a0c4d50ac2178a3c3c3250f4a0c8c3d3831102221f042e883830a621ed42f18489084615243c343c980fa0c943d283230f4e0c4408883c9032e14c43a4c5d10bba2b4c2f185610abe23040a6816b00c209143a4872c879301f41e4868989121ed21e4c07d062204443b087b10f6e0f243d582911282283c33b867f0cf6243c3a9861f0e061a9c1698ac50eea0e1c13e8acb0d1213ac4c7c4b11409) (ReplayFast.packedGroup 6 0x1fc4490893500c21c8a010c07d0f5e21b424580c308ba309c010818f0eba1c0c0e4821f8fa2067c0f9c5110846218a0e4c2f50bba1de442f815710de07ac0f6869a831f122c0c7419989aa132453e418f88ae165c05a41638f5e0ad40914087800221a403e87af10da058c33b867f0c3e1d4c24580b50b2e21bc043886282c701f43d7886d0916030c16085990526211405a87570e161d0c25483dd0a9221bc05fc9c310e102d65458870800717b41e485ee8003000c0008c9681270cb43f04003800222e4000852b0002000c19d834501260c9c42082ab11ce0b9417188eb01da08142b688b514d619c4325409380fa1efc3e287ab09660aac3e082e30f8608145f24003800214ac45e807d0002264c06182f3064e122c0d38891117e000c43c829112aa024c3af86ad0d02188434683b3141d024e1798327052214ec06181a70916255407a80f1117e1e744488093141e239c5af81eb0c1a183c30b86b511d62a2c05a85c50b8e0efc3648a9108d6108437d8510816b108c2b68a8b0efa165c2e285c704ee09f44a884b10d8e2bba049c0c3034e122c4aa80f505220bcc33f867b0c3e1c0c3538ac50daa12c4358400380fa264c49d82f319320c9c06182ab11ce2a3c2b6851700061d7c3ad86210ce227c4506853680070bcc19388e7117e1e7444881a70916030c54585bb0b2e19044db82890006079c4b08919045a15242b183f1173222bc36d877480072a2c2cc856d058219ec05f8277138100060008ceb0002000c049833b068a0cfc41b80ef0221024e5ba8001119201f43dd82b517f6024c41b80b517c6231c0a9c0f914ad02d600080b5113905460a6849d02da01740e540bf8ada2a2c5cc842102a502d6000807d0f760ad45fd8093106e23240a8827d04ee11a40d388ab10fa1e2424788cb016a255405f81eb03de284205fc48f12aa03c450781630cee19fc3a9864d17b6063a05ac48f04fa09dc0d382bf017e02d40b1818f0eae1d74385870315922d644f183f9150d063e211818f0bde17b458084e509d615ac2be860d0d660f0428d83a51561063e211859502a615f42f38bdf0a51054e2e285950be22f740a94163884615b428b81530a92154c2a583dd17322a1c254875d0e062f220a9cc1b0b05054646481a7070e1aa435586c10e0622742e881a7091e108c4f184a914de178a049c0030ba2250400088c9055603bc4d789b512c6017414486870bc6157c3a0814d01e60c3404c82430446314446682df113a1284681400380020c8c3fe40018002000c19d8345067e20ec088832506461f840778800800701f400087bf064a0c8c18888010222000c35286850e2a191c3ab87db0fc217444a082f30f26024c41d8b5701e203d40b1819702a613240a680f302a2178a0b1c2910ba2030c1798791110a22cc3ba838704fa054c24884c9029a129c5028aef132a224c36e8681141d054e2e882470f26054a049c7e10ba2250412380c305e61e4c15589b700ba024c0cb80f302a7322c49a815303fe0faa001c00100fa1efc3ed800282a717441238793191624d4490806107d502462af822d0495000e483867900020c8c40083250fc20c4408885d1128201f43df80c305e61e4c44288b3012220ec1488a0f00061d7c3ad86ad0c421a343608a0716ae0b4c46980f101ea073c0a9819703460e140b184a90bc6157c46e8c8b03de03cc21f8813111e017427981c882c71e4444288b308ae11742198021145a223c32e857103e62c242c241538eea0e1c097827d003a2842001c2f3018619e450789070fc217444a087930f222214459800312aa2d5c0cb81a303321a2c326812b02a612a42f1855f19160534079815180c209140a84153803a030c22b845d0b2e10cc2f68571170a0e8c48e4003818619e450789070fc217444a08791110a177407680f901e2234c00184a90bc6157c46e8c8b03d612440a684a715de12fc0f786170ddd000e48385d1048e115c001859700c217bc00c84e1056624d410f84c9179d0246000832310020c943f08311022217444a0807d0f7e030c1798793055626dc02e80910ebe1d6c31086710126065c0798c8b0abe24841ee81e709521d0a079c4c917fd024e09480ed05ce081446f856d14d62372048c32310020c943f08793062204442e889b700ba241c4a080c305e6000c25485e30abe322c0a684a7169a2282001c9070e86115c0f3842f0b2e24842f78c8b09c215d2000c00102c6069c24580c305e601f4001875f0eae1d743ad8621120e1c0c360809313e204bc1ca80ed068a0cec1888111064a0c8c1bc809080db03cc364400380020de4191832506920d1419d8163034e0c4408885d10916030c179807d00da1b8432386fd0e4e024c4f8812f15e203b40a98ab30c7e000c048c18f01221f32001c39300062134080418f8676174424581a702a62bc457d834706920d140c780ef04c62e8a0a9c42907a2054c28842638c6e1bb4560873a831f1fb4048c2ab05c901b60008323064a0d1419d83110222174403e806d0f9a0aac184818f0121054e25485e9184a178a048c31102221744155830905ca04540c580ad02a63144252847280db00041a2833b06220444036877101de1da2036c16306220444000833b0ba22d6c03e848b120e0e541a280c305e601b4037808b08520244123894101de1cac00d806104c6))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc08885d1054a29041838c3b014e06a45aa87ec83532a5c62b802b03ba2bca035c06d031206a40f9826500d31724035806f00d212d40d3848b04fa0e1c35186a70ea619242f6856b03ae04bc02482d283af1a3c25584b1096a02cc06080b7089a2bdc5718a910d92183c329829f028a075a132c111095217442f18549034e09f42148b63070d07ce0368189035212ac25884b503e6099401ac5c90916098c01a86a30d4a1a9c3a989070c92278455f85ed15c215ac58740358b92069c245838704e60adc4b9811f006a0a5c001875f0c421a34097827b008a0814111802b03fa2cf214bc7d3019e03841c7426582220a9425a8263048b25cc5aa8297058507ce13281888353069c24581f304ca0a54251824503510a5635386ab0c921c0c3dc812e84b309f4214894b070d07ce0f98111034e122c18a82590ed200d43b2877115ee10b453980e1006509660f98111034e0a541c3848b0b922ee427584e5082a099416c86fb0e0e1bf43a98621120e17b4097845d04b2185431482f78722007c5c283a300950b660f98111034e0c54245851108460b4e13187d702422ab215bc26312e62a5c5a9829780562cf214ac6ab0e060794132c0b304c725cc16582c5040207f415486d084b717245dc84e50cce2c440014245968e04ba11ac4eb033a2ee437e821f920e284a0f9c2a50ba20b144b98b55058600ac36880a7015629041868c0108e10796245851115f61a8c35286a70ea6241c32481e4806b00dc01a80390d0507962458af908ba284c1fa8391000507262e485c50b8e0ce434e83da831f0fcc1fb852c8313000440f806d03120cec1a2833f1016044440a8423031e1f2c47d8820831f205407787eb136220820c4c001103e01b409181a7091620443b681890f9602f425a81630df61c1c37e87530d5a241c1c3845d04fa208454e8ac5075a165c0014163896a058a0c4c001103e01b409181a7102e20443b68189096212ac0c786fb0e0e1bf43a986ad0e160e1c3ba827d140a000c27585950be22dc4410418f80022054000881f00da062425584b10952048c0d3848b102e20443b6842316b2138427584e7103a20841d389b10fd6063c08885c903921a8c35387530d7e079400141c9870e1dd405a827d12a21d5c3858ac8831f17441ee808f12822c0a0c4c48b02c61bf440a844f1041058e0d3848b13c6205205fc1a7070e1dd413c8694816b0e1c13e87b6811f132426c408780f6072a036c00100fa1ea43df8b1d016601b43d287b5034212d44c286fd120e27b43e0406d963a00864b98afc8003000403e87af10da21a401088730b7a030c4378551165a0e9c431405784ba14da010c087004201f4000886d016a1f3c422834b02c60d341a782930b92079c3d7886909161de442f8865056a21bc0f687f100ae12a425884ab046a152404782f700d9023e25584b103de07ac24580c30ef2217c43286470eae02fc094808f15ce1b4c4b7891e817f069427f8b850bd5023e393864703de07ac24580c3025204bc5738c03123a023c376406d83de07ac2e48907048a183c590806c80af07b40f781eb069e0d3414985c90916030c3bc885f10ca015c36986d9120e1b040c481a50c5e240c3068435123e148417c84970dd902d643681630f5e21a4245877910be219417a80b50fa2067c25a886f03d607bc0f681890cf20adc05f41898dfa07ca05fc48b0186241c562845708ba309c61c85970b360eb4307866b0d9215ac31a825b044d02d62e882f510da0cec2ee81630f5e21a424580c30ef2217c432815716b6049c437818f0e4607ac0f781ed07ba1fc42af856101de018453e882b09220534079829106a60d4418481970b56204c0c481cb011618bc50886510c1a04a40a384350c62191a043c00110d201f44368163010e12d43e884a900420cec3d780c3056a21bc05a884505260d2c18c82c110561fc433e890b0392152405f41c98d96178c11a85a70b9e07fc172872313aa02940c240b58bba1ebc061812707ba152405a867d121602fa05ac5d10582283c147882b060e150c07783630465021e000802100fa21b40b188690f5e030c24587430dfa087c0b187af0676030c4378087108a0a4c160867f0c3e015a043c1630f5e21bc0ab80c30bba1de442f82f50ba22d6c09387230036015c36e86d90d02242c16087d50d2e0cdc484887080430004436807d02c6021c43487af056e00840e488450b9221bc05a8757120e17240f581ef016a1d5c38584ab0962122c3bc885f10ca2c241228b210c72112c29342458542148c05c42358ef6178c2e785cd14fa018c4fc89d904ca08d4009800b01d605bc362816c839321b401084b5095612c415b85dd0ef2217c43282f510de07ac0f781ed066e1a5c34c860f0c2610d42e285190ad61422010c86d00fa1ebc01088450b920724369875301690726061886f00af2794431402180fa1ebc43681630916030c3bc885f10ca008436986dd0dae1d4c31086ff00ae1f440cf84af025e144425c801d0852108c0ccc00300961714305862480af187c2e882f5056e21b42ee877910be219403e87af02ae049c0c783dd0a9221bc0f581ef03da1fc419b89410abe1a5c34c869d14fa183c3158057092210d41ed85c50a32195202bc6d70dfe1b642458421075a14441fe81a500ad063e2e881e709aa13240cc886f03da) (q (ReplayFast.packedGroup 6 0x27a2035c2010ded00d60fe81f904021b42001c0030bca0dd42238001103e00d404888e100d6079c11b81a9138e293a048c0030bca0dd42238001103e06a40494069880a00c201ac5e506ea111c0008003103e20044b981f3144100860a5818518de02c403185a5088624d2001c3750bca01f4223800100420e543d4848b034e205c408876d052a20940c780ad006a01a435186a70d561d4c324870315f6199c13d80b5012204bc00e800300922052001c003112e1714275860b16b2189402540b58aaa2082048c3750bca01f4223800100421ea406080b7034e0e5414a818f104a02b401a80690d561c0c13d86a90d8209e440b88110eda024421485870ad62a4441081e90c2d02461ba85e500fa111c00080210f52069c2458395052a063c41280ad006a01a435186ab0e0609ec3338afb0ea6205c408876d028a225a01ac0210bca0dd4223800100fa0a5441287a9031e02b41ca848b034e205c408876d012202d408885c9006a12ac2588821017e1a8c35387530c9220545858002817f17240d3881710221db41c3877504fa000c3af875d0eb6188438186c1025e007405f814589d62d6440a40bf92a22e1448e854b134d00d624581a7046a00d205ac091004217941ba844700021fac0c7807d0f520e5414a8825015a058c3e5848b034e205c408876d05ea17444a080b5095212ac25883dd0a92157c4108a7f029a02fc35186a50d4e1aa43a989070c921b04253812f08b200741d389bf033102fe0d383870eea0ce40e4827d0d32000c33686130eae15ac28c863503a2089a05ac48b034e08d40eb8259017d024601085e506ea111c00087eb031e01f43d48395052a209405681630916069c40b88110eda02cc05b80c1012204442e48145095612c42268821000a2c9435286fd0eae02d20a2c48b034e09640a286a30d4a1aac3a989070e06096a0a2c5c90916069c5dc84e509d6096405b87750c5e19445d68145053e074417d86930d221c0c3ab8188812300842f28375088e00040c7807d0f520e5414a8825015a058c3e585d11282024425483dd0abe15bc53f4091852a17941ba844700020084412818f00fa1ea41ca80ad02c61f2c2e889410916069c0f3825901221aac0a8c70304f5024617a87cb072a1ea40d388170eda20941ba8387017e09cc0b8809114fe13240a841638916069c40b88110eda02f425a8163046a1bf410f8034815b0d14405833f101a0aac19d88230ada0b9436583630ba20d241a387a9034e205c408876f0eda0c24183818b0112022c40a8ab30c6e108c32f80ad046e09e411985890a7a1cbc5488703130902b621186cb05560b942e88309015a1c8400d87eb03ea03bc47d87ca83af122c0d3826480d3069c11d8386806b122c0d3825903ae1dd431686251772139401a86fb0e0e1bf43a98621120e17b409782f708b900d60d3848b04b2075c3ba89850cce02d43af862117a204ba010c3a3031e079c1ba85e500fa0d3408885c9079200840d3848b062a0b0c54b82cb0b560aa41538a8501660a5c56f80ed006a03841cd871908f6138435085ef12b22d6201ac3c906ea179403e83a3069a04440108315031e079c16580b305860a9c0d387d7062631a41e68069095612c401a43cd8aca26121e5c7e7187a0b2c4b981dc8793063c0f3837507922a5c3b143c9869a04441ba85e500fa008658e802107670c543d241dd83ba1f9a1a6c34d031d0e8e0c7833f02220d361528964852b0d342f28375088e000425985bd00fa1ea40d3848b07462ee427284eb0bba20541ba85e500fa0e543d481a7052a278a1d1c5e506ea111c000834d067e20341a2880b05560cec1718823040a12cc5f28820872b048c3d4434d831e079c61042d9868a21020c7c5e506ea111c03582d90002063c1a682a9054a0a9c0888735062a04843f3434d8bca0dd4223806b05b200040c7839502220c543f3834d0626201a1cac5e506ea111c03582d90002063c1a7cb55100e2e5c19487e6869b0b0c56782c485f30a8c122c32b065a0dc41228a8c85b30cb42f28375088e0004035818f06560c5c08882a5048a0dc2169cb55056f25cc59e429789ce14ec39b819d925a26f20c7c07d0f52048c41284b3031e0cec1a2833f1016044415582e3104208145f28822831f209425985bd00fa1ea40d3848b10221db45dc84e509d60a542888821031e067214ac8250b7a205c408876d0e0e1bf4356891517f2222c2f0427b930a2052136c441021e11d20eec0e10e6906762de8bb909ca09642a88003133617820c7c55d031e28ca0c4c19d092501ae0c4806b03ba0ca40f9c80116aa0c5442a41dd80d606243f081a992e6048453a406d91e20e1a035c06d031201f4035876315ee2a5c01581a902ae03a453c8af7014a24dc15182e704da02ac05380130ba20c34238854516aa08ca0d4c2f10ec606a40f98c3b054a0b0c01585d118ae25cc5798b6f019e26c43eb41a9856e047a035c06d031201ac0ee833b068a0cfc0888329054a17441838a411876029c0d48c3e83bb0ca40ee4265852a075a0eec1dd03e70c4c08841dd987617440d3848b04f20e1c0ee8259085212a42f1854915b215b40f2c973165507760d3848b01661a9c32486ab0e06199c57c86a30ea627842e881d70952178c2a48973052e22bc59541d78d561c0c0d381e480d70624035833b068a) (ReplayFast.packedGroup 6 0x24a1e5c1df07950aee06880e30031024e08180a102360f74412809306e210e42f282bb17661f9c1948a97127e2e4440343f592e60fd2049c3dd104a236445388e711d60ef42b689fd12221c5c392875901262b5c4038b5502210fd649f80e70e690fce5dd8a0687bb040c2f28375062e0cb408881f519921f2c30383db848e1dbc26583c7087a077c39080e303fe01840e883cd82da25ec52e43cb848e0f1a1e4c8b1180d0f1e265894d075f117c45880d107310dc66288b2285f30a8c4fd41c9891e121c469410386ea040c05d8003192d06d60fe816185960b0c1538b048207040c2d783831199040e001881b119e0cac3fe80dd83fa308205bc02f073102861ba85e501420be405b80bb00fa0dc406e860111cd03761b880a105f20ebc05b80bb0bca0dd403e860111d603744208291017617941ba807d0646201c081844701b2132c0e4894d02c2044421788a70b921682081c3250fcd037605d85e506ea01f42898c570c02229c46c88eb13fe322438b88070eb22b5c0888363110606d408180dd0e690dc605082f9064e02da06ec05101ba050205bc3750bca0dc403e80b70c02209205bc5dd016d0ebe17c83af0176000c1ba85e500fa0c9c30088ce875f02841d1c38310350be605087a917d21f1405d80030f76179430083a30f6904ce06880e30e59008601080cd89a2131c05640a1875e028406685e506ea04cc513807c8267037c09985ab08c20b6428a814085b30144623425384a60b62066c383155e0eba050c3af07060dd417c80cd0bca233c30088cd0b5e02821d7c3830bca1eec3da8c4f0f8a18041d1c7bf018a1f0c53387bc870b1ef453387b485a700ec01c853881d7052c17e80eb0056258207fc753122208144118c5905a603fa1c1c199070602ec001438380060dc62d78822869b052c38242d58a8a078c28f41998332179451380028333000c2d7819902ae079457b41998fca2d4c0cc425386760d141298a41054a17444e38c3b060e00ac0538966815f02bc2224179801a005c57941778ea6243c0bc8177137a0b521a3c3e1068d09be2da826e86932784502434780f2190a07fc5af01fd0ce60038cae85f7091c50d42f781762552176c48917410b4e2c68656857b004467c429f855626d214bc5d106110a56456892484e30704599426d81761d9a134c0bb0ea905c606b817084cb0dd4663425b854e246a014c407005109661518b128347068c13e8386848b2a2c28b8bb084772a5c4b68034831f1c2c4e841858a82147a023c2a306760cfc17181110432271a001c0030c02011a0a2cbbd13f902de0a28a8c808f063c1ba8cc7031e011c0c288e6808f08ec1228825008e23aa048c679120e30e2023c0b7018622fc448879d0122000c2b68c89100e0964420829104b609945a085f10ebe1d6c02386810d1a19c41608b5f05aa27f40f580f104d109962cb8091000613e4270826511b2229c6288c0308f231dc36942658522030c2408a07064a1a1448383c684b722fc448879d1516011c45342598ada030c3cf88bf11221e7427c88a7091a25c446c89690fce091c0238a8b0be216ec27083c7136e09b4369873512220d541028a6c808f0e9c24680c30ebe1d5c34089070e16300c0238bca816f22fc448879d01220cec1a2884105560b8c10288eb14da1c7438a8681120e1c2c453848d18061ccc023c59f1871001624683a713e60f4c2938bcb008e146c05b8004848b08ec0c585510b7a024428b8327048a308c62c83850ebe1d5c3ad86ad0c421c2c48a867117ee149c2f08a6d03ce114c2288205075d0916193834506f2202c1558c2a8477000c1ba823b0f8a20944758c89100e22f40e4c247197a06ec0a0805103921cd211dc145000508d623f89e6828b0c9c1968cc90f521f2c12381bb02e205040e88051028a1c820c7c18f046a2a344734235846a2a344754235822215b456b875b0d820c540498a8d100e087e0fe83ca831f063c47581f5854a09120c7c2a516aa063c0ab8b9706560484169418f831e0914453418f831e07ce3f3832b0f91063e0c788e70656200a0c7c56d031e0cb440341e992722a2a0eec2031449075e3f380cf03b90746123816f02d201840a587208393052c0a28168831317645ad414589861334056c9350bae0052048c09100060dd40a280ad0c022fba056c14501220dd43b180ad05562d920b1c551104102b61ba8091028a272c1798763015a20820a2c0030c0202441ba87630546091405fc969172e1f9a048c18901220ddc0a280bf10460bb441f40bf86ee02440c481450006072405f860102c5072641082ed1079058e41282ed10810516001814502c618044754199865220120b1c16306e1063e049855504e21c9a0a2c0030c020ad421280bf065a0cac0a2418986ee000c3e186010f8a02fc3e040b580a60502049c27916f902461bb80030122180445188a7017e2292048c0b50126000c30085130312209447388eb012223620c4c0b50312062e1938822831302d41bb80bf030b0c9c41041718192333a05ac0b500060a8c300824511d5058e06b832d0fc902fe2a880be828b1f8c3c68802817f16f41c18abc816b024c00186010a260be447388d9114e11bc23f81e7148a27a2058c393072e14d2056c3831855024e00180ad0f520c9c04940ad8006313c049c6010f89024623f846f057a))) (q (ReplayFast.packedGroup 6 0x22c30a862f0ca2051c05181eb141e19dc33f81d90c9a0b3c45a40a38002225446187a10c1e2844051864511690786000802d00d223bc0af861b0676078418a832910ba202415283070486271a0f0c001005a01a4477861b06761fa40bd8001005a01a4477861b0676210c19e885d16b630744e3417b859a0a8c54b8af705c629cc0ed81e882bf01a4000802d11de186c19d815f104e0c9419183110bc61fa4404885d09aa13245ad8a610f2e14bc372415f80d2000446d833b02be0a8c49b8a9715ee0b8c08781e082bf00b4000806911de0cec30d85e310860cf442e80bf02871fa4194812d96aa202205fc2a50c3629045ad815f183a0b22034c5fb005a02fc0348311025901a6000802d017e030c179833b06ea09ec034837906f622e41558841028603e4094823313ed050e01680bf000201a41ba88b90556210462f834306820dec147827b117e1e7406182f302860b0433f864d0c3e1c0c0978ac5114e2d64024817a82870dd405f88b9127622f4016833b16ba01a4155884118be0d0400d837b06f209ec06182f3028608ce45386490dfe192c36084230465050e094812f114e224445f804904a62842034c02d0f3e02fc19d8375117a22e4188893b17520c1c1848b5d045a08a40a48b070112050c02fc05f02b201a20a1c02d0f3e02fc1ba88bd11720cec184814912760c1c114808901162d740a1837b04f622fc3ce82f310820d041a1862f04f2090213dc48b18bd09e600d884111221e7406186450c8e028c33c82790c1909060458b5d0036210444888bf018604a450882410e0e1a0413cca0f04a707ac473424198be08b4114841f0bf213845ac88a682a3069c33f87030c3e193433b80c305e600040a842338b12143c2b38a62810f021c11940bf8bf602fa0bdc6f909d905ce28f85ac817f00b405f8824810f021c0b7415186161bd4562812f15da13b42878b59123a007c22c85970b3614fa096c5cb0baa216a016c00106ea17740fa802d0d9a209a016c1f50bba00b42ea82648203046c3d9402d864e0c5c0fa802d08d2054419d811b04a62032016c3270059017e02f88870a8e10043c5402d82361ecc18b81f5005a207c25981a702a209ec0fa832d0f96044419d82ab061205243b785dd199226bc044814d14a229fc1f8814b14c21c8424581a71022205c16687070dfa18840968101016601a602e804f00d1040624584b3120e309c4f88ac5179a04042a68618825b3324088833b05560c240a4876f135e022402e814b14c21c840a68a5114fe05ec0b1812d01660114034c88703fe01a44ec402d864e00b20b1c173134100b60a881f506761dbc2ee832d16ca33243c787cb0baa0aac4d789b714a2091c02e8b5b175223f453f8721099a10ac0e8802d0046103c120809e82a307d42fe827906820d0c1bc837b064e1db4408881f091612cc0a885bf0b82177c5388b6682a30c9c40f84b302c612cc0a8416382c617820a8c1510e9d09e6193880a83ab2eb435781d50c7107d60fa8a8c84db038444041e981c22cec1708af283c300ac0ed86e483ab163c0ea82d6839304843e4419d8bae24320c7c16d02d2018c02e8cfc82a731bc03180ac80b30cb402c40ff8fde028619589ac8127091c3f64085848e1c1202cc3251049000e07c848509ce000a023c43d0e69000e0428a07033a2d42000c0930bca000417281e90002000c04980a10746016408883110392205440f81a719fe25640234059868a1a7c02c833f01fe072440a889f02a6228207fc345039203fc07c818f02a634220c7c81f11be09b45a789fe81ff1744469881d11ae108c191856d064a1ffc3ef894109a6178c2a4855f078632342708cb680b31a7c2e88345023617941ba83630556315c5048383052e134c0f085e306ca15240c28089075e24a421e839d129e038c462805902de119c00681970742157c1f98279070e1a8c352818f01fd0e0e1c183251a110e0e192881e868b046c1ba82f3072a30c20f4c0010126179430080c501260004300800301420dd41a2811103d2227c450838316a60c4c3fb43838ec624c441841e98c02172434f838303fa10b449f82cb01ce1c640f4870487070c4c1f9434596aa25cc4e489c7127e080403583290da100060498001000602841d18345088604442e4838311961e2443e88c9034e123c46684230ada2a2c3ae875b0e061b045ac8b7b181e1622221cb5512e630ec1c187fd160a0ca43ee43a38c02024a1a2c38311390cfe54f883a808f20745e0881e8007024c050833f02221794023800300020b9630080c4800317941ba83a301760002001c5d1068a0cec08d80031062094e1558c4505c9000e02385d1068a0cec08d800304a60de41bd83250c02072414b84d303c2178c41c883b084615242738aa10a1d0fce6838800852f1f7c68287e084a73424300881e800717940238c7b00060dd440d80018c020002023c5dd008e094a0f0c0ef0556174426982970bc60c1c08a854303c20baa1eec815091e207a0e4c1c911420724242889e879b03e448786df07e50f2e1ba8762878f02ec000409381260f1a0a9c0bb02a50f1e2f283750c0d040e63288a681270f74049810316ea0dd419287e709961e7c49d83cb048e0f1c21e873501c607fc03083cd02dd10961028bf0875f0ebc23043fd81c605ba1fcc4e107ef314449343dd864e) (q (ReplayFast.packedGroup 6 0x12cc2d985bd09ce10c400180f90dc61cdc1a98351034a1b9c370862f0d1a241c59780c103a9050e38785e0804f009c06e413d848e1e9a096c24700c6017403089810e7a1cfc5d48860824f08b4141824c822f29241148c10822b08c418341138002234400287c68153086417340a78226203c01580a70fe20c64198832f108a1f4406881270e45029e089880f005607dc39180a70152034445e87cf0ba20c3412185e3098a133c39c411381a6337a087c9110ea62fc44fe8a8b159a08141dd833b09c22eda080c5eb0be2095c47c40ff98c2218a010c0d1004103ce10882bc81df000430187f081bb245c09e40bf81fe21cc3f8831f1089025e1518c3515e5011e1b3835711de0004439402d8bf6006e1ba801b1172037402385fd005a046c2ea82ab06ce0d8c4cf86cb012e0454187822d083e15dc0c98ba709e9025e1b386cb0872320c528851e808f006c1ba88b900360dd402388bc80430acc010406d898e2d0a023c02d048e01b400d80dd0bfa14ac0d380bf064e2364242879f048e17544538047001207fc46280ef0b5610ec0ef809702f103be030842308c6118450c8027095208b401889e3049e09cc57f8700808f011c6234097935608b404b403180c200c443d822d049102fe07180d1064e1cd2036c11b06e2037200dc0dd005a01b400d80bf15a2044205fc11b01dd006e2fe843918e23144493894709c217d42fb810f0d9602fc4128815103e0f74410872108461544458832d09521f2c3a3801b183d01b606e806d01e6099405983b681e701b405980dd005a046c5aa88250202312c3b785d5048e006c1b589ab022e0a2402e80f3049207fc0a7872081e708b417e8cb300bd01b606e802d022603cc546833b005a046c5aa836906d6202c3b6881710221dbc044808b06e22074036881f07b6312a036c0f90b72069c242806d02521914323864b121e1b7c1e689150d82281c47988f505a2166414d84e304aa185444586630bc2083427e85330b05044e002882516aa06d408883150fcd03ce0798a8c8203046c1b840f381ba00b42ea8b551896006e3b7824716b603cc080801b0e7a07440ff8061151205b418086c5049104063b7824716b632cc1f5822d03fe018418282491512052467b40f3848e2d6c5f540dd800a233c0168375192e0372077c5d505560d9c622899e81bb001406e881a818f154446540bf854632a465a402d8bf600b40f9832d0652201a051c551100500b62fd802c8123073c304402d81fe001466482a514e605844fd8cdc800b0dd40008005005a28041e58a9715ee25cc0fe80af10120ca43f4405983de2de2016c001000a0dd405188270d9a0c943f4860111c60c8c40481a706222174061802d00b2210c04886dd0d5a0e1c002800106ea028c41386cd0c360c8c404805910860c4442e83250fd2180447180c301221b7431088b501da044c47686d31222081405d88e914d615a436b86ff0f4626dc045848b034e225446187a104ee15fc288850f15222bac31b409191d2024446d823511510246077861b0f4626dc1238091021e0b7c66640918c0232aa02cc00500020dd405188270d9a23a430088e30916069c06188950f4200b414882f700b203c407a8091070e1a9435386ab0cf2241c3248703141e031c562812f03d603cc3078a2d0de6189427683d10095024600280010146209c1ba86cd0c02238c24580c3034e00b417b80f500b20a44191831111d2225446187a104fa09dc05f80750cde089c0f581d301220b02051c001000a028c42e83150ce61fa2051c0050002028c0a140af81c2033c37240a3800219cc002c1010009025e144896080bf05b404b8168800b17ec002405981f20bda00dc2470ede2d6c1838ba906121c84114822d14fe052403080890512151c20084050f1605640274005815e0014664826500b21f9c41280c3005a17f447081a70916017c42082f701f2006c46c405f8f3e175417a82ab06ce26dc14f8ba914a22d74184805f160d006e23488a7005a00042fe88e10916069c41280c300b21f9c3ce8891117e332408d82f701ea03c4051801b03fe01840798bf9034609cc1248225017e239a079c6a30d4a1aac4878679120e1c0c1348a0f158a2d640e786f08147332413280590fce091c2ea80a30e6902fe0d3848b018600b417b80f101ea0a4413b81510c2a283c0638b78800b02bc19385fd103e001440a40a38566028a002c4b3034e0c9c408876d199208dc21189850dfa1bfc483870b0d7e20842a88004815f07d41a780ff02220c5410f40a3848e052c220819d02e5013e02781ff006102464178268811f0d9c1714069806a0b0a016c00100d200b4043c315064a0ca442e812d104d00b61bd837906ee023c240843108d20004016806911de225446187a10676046c3f4860111c6021c4138c7b01860c8c188880910ba03bc42180f9052223a445a8aab0c8e192c48380910d8230a427e858a810f1fa4477861b067605ec477861b0c021e8c19d844706ea210c19e885d16b6290415280af029a05241838471017e15140f1839f0bc61e5c070826d081a021a047c0690002236c01688ef0c36230c3d0833b06ea046c0af81e1104e280406189f70c020c94191831111d21fa4404885d14c2157c2b08b5b01de1b943cb884300360184248808f029a03cc1a08343052213cc18281cb044a) (ReplayFast.packedGroup 6 0x24fc00c8ce303c5089e029813e844b16ac0d981c106be020210fc07b06110836084807683eb27dc0008c0483e70bcc016418d877a16d4629415998a2251a009c0130456091c0c64007800e056209bc007026d068e00381a2802f001c00b4117800e045a0f7c00718e502de00380b683d7001c1d741e5800e0f220efc00703bd07860038c4c83b3001c39e41d5800e1c6a0e7c007177d06ce00381b28397001c65441c7800e0dba0dac0070bb506660038aa6832f001c624418f800e29620bcc007149105d600387f482e7001c501415d800e0e620a1c00707d104b600383ea824f001c1ce4125800e1dfa04bc0070505024e00383de8113001c1b04085800e26aa040c007132d01fe003898c80f7001c4c04077800e0222021cbd5021a2f5a020c00707fe1024030814902ba280c205825111fe08a41818301068e022201fc82901261f3201ec4eb02ea142a00dc01b000200b4372401b800e006c39a8375073a0e7c1788be704b200045b686e48037046c00086e50f661774000801b0dc900465c98476801f12cc1d38551012e165c2cd8142800f003c0038011007a1cb40208723008603da01ec011000e003c35086e9004a01ec00c808100fe01dc01e803f027e065c02186e50bfe17ec042873505da258a021c011000e003c350802500f6006403f8043007e17945338a290e3103de2ff86e4812f0e9c24484b313120f9422a408580fe01dc01e803f132203da020c011000e003c00086e500820b341e5802c80f70044003800f0c0a1c8c00085fd0dc90106020860300f501060088007001e1c8c0008011000e003c372807b0b96001c008800f0ee6025c02082f510921c8a03dc79f008201ec18e876e80f71dcc0038259186901063b9808100fe01dc0208011000e00fc0078a370556323c3d182eb06ae0004391404d809a0502012c02511be18142fe81d4804b04943e1812d00f6208c3cd817311d62a3c199831d066202143f28859100a06e4123818f02ca336424f814b14061c140128409190a08b40e340258f36280c0c7812d09f2049c126825109ae08a401283ff013e02220b9c1250f8613e403d8823017605e2092c12d02e6180c096817311d617fc476812d095222ec4468799024905ce03d882310e205cc547418b86ae14720b9c005064a233426987e4825b073c475818b0f8606d403d8823117622343cc81730bfe23b4199831d06621f9442c8805025a072c466418f848e1e6c0c7412d848e1e6c0cc812d0716292463782290e0a071e0ff824882e7062c0e387c302e621c20c5c07b1046062c47580bb09f205e20c5c1b5031601ec411879b06660c7419887e510b220140dc8a2f02d226040a48a030719062e03d8823017613e40c5817911d5062e438807b0315074e0ff8a8883a318544a88059159105660ac8116836b06d403d8823017613e40bc88eb010b01ec411831d06620ccc42c88050fca032406a8084836b06d446688bb111a1e643e1800510e2180c2ff88eb11da072e2598125914a049447241798c0605e20dac1b510b201ec4118311063a30dc43841c78f8601ec09187b311d906d603d8823036a20140e3833111d5071e0e387c300f6180c0e541c7836a201403d882301b230ca0dac1b50fca071c47581cf8c0607620e5c871139605ca0e3c07b0666208a0dac0e301a20212093c2470f36033426884c70e0a321403081268333091c0b481a70699063e02e806100c62604382818f16b504de52481170452056c126407b80f621c409b81eb119a00143e182a5125e073c3f24137826e01ec438800111da17ec475413780f621c418b88588153170425685e080f7239403d88050c0623ac19a81d080f704dc03d833b06ea02a44468799036a071c46680bd03de180c4758199097a17fc14a86050aa223b446f8bcd165a067c37e8757075a2ee459a84af0a61071e49f81cb085a074c16541998b8616f442c835d11d904de3e1896d12e61984382407b83c21e6c03d8a490fca04dc4028603066a23aa09bc1e10f3601ec52487e50c062d54475832110b101ee0cc82cb026e07ac46681e100f6055c0f24199826e07ac46681e1040207e43828a7300f7020c03d8199038d04de0f0879b03660a1409b820103f225b438241378596036c065813713061c120f7c48b167d06d60da87e483d724fc4b9870503d308040f1c0e7059507861c6860311d607441438335100907463f28a73024207420e9c0e70e0902a615182c503ca0a8c16181d302ae078415182c3058a00ac07480a50151078615182c3058a00ac49f81d0833317f430288ed033221c20ecc871000217ec47641d591da000443841d3858a25b401581d192e61c120e7c329058625b440281cb840607ec38241b594e610b45958adb0e09069e03083fc8347045c0b5418f8bb2175c642417b8c0618040bcc5fb00f905ce000802d11d904ae3d9802c811b22e449d82470b52091c0b7816900c2052c3914075817610fc23984ef09e201f200ec0f901860a4405d86d30dba243c36f86810c42319c16b8a3b058204ac094816304ba0074046891d00ea0ef43328b68820f11040838476804f311c2318009004d005e0a6816d031e01843fa4015802a293418d4015904a0c843e5400d87de005c006801507320e7422f415f8b922c620a8c6010bf6053a060c0c10751053e1e38874828f)))) (q (q (ReplayFast.packedGroup 6 0x3cc38c407f808621ac00088da80cf01440298719055a0db2021c04300ce01fc40a86030432229c292831d109501fe03380430196257a033c067021a03da033c0f70086079c012807f00ce07141128131041617fc3018081118e235400788d88103022423780808113299c474407f8442010a033c0f70212071c03380890719019e0ee8043028200942ff82190a4a044403380d70c0601fc0fb8c2e80cf03dc08481c7008600ac082811f03fa07e40498066823f0444301801480cf094c0338a3e801b04b40a1809304da003207bc97d036604fc021821700a60224174408194ce234203fc2df14ce32ea021c5ff0102084410980f706ea010c54183c511de001c413404383ba180c04082050422084c07b80430366047c099802500fe04de53388a680ff16f404082050422084c07b80430366047c09984e7004a299c566875b0ce201fa099c025197617fc30181dd0fbe236c46c88d509762f9208fc10d044e0b8207bc1b3016a083409d40818332088c02980890086020203fc8a317e222a2021c04301ee088c03f82dd027d03de10e81988087010c10d8198808701fc15782ad00a203dc15782ad00a21a84012811f00861c6208fc56d1526077208bc43d024d03262ea80c916b602141b4836b036e291a075c0b500f502f612382bc812f1eb43d2813d0265021e388850a8083047c405402191de27dc5418041012e202401080870fd102be13b8b3680eb251c493807503a1025e09c882706fe1554393870b04650086311802108762c6a020c139104e02ec541817b0225001e2ee831d066625d442e87e9048e001c1f183ed045a02b4372806103fe025a003c041046202bc00380bd0f2e17640a681a300ba01840ba821e817b091c031816b02960524372802b0816008c12882290802027c03b40af8082091c17d811702b6052c07581ff0dc9010602084090f2e0b94168404180820a2c03d828703110106020811705e22344254824703ce02f403d835700ba210c0b280b3015e00ac41386e501921f1c6068a0f0cfe187c1798797026e08d2179c4a9047a04de45489e511d101060a680410f2d02f605e813707190106123814b00821b92178c4d1098e1e5a0c4c24713b209441258061045a1b940c4879685db122c25980c318fe166420e8a1285d702ec51142e78b560aa400842e58992335a170c08912ee063a09cc13911a224fc4b98c1d03c61b9209cc8e9079e1f1c0028139150623ba09cc139001e22a209cc3cf0f8e00140ee88748197032c082813885bf035406486e4837f06fc03b42d795160092168c3e107da158a140c4c105021baa160c869000223442fd8c96857b32e4123816902de052c665405f8bb2053402f41d18216090a025c3b10095005e00b81d0823b005c08e401d802e007215dc0170701040600b81008537005c4824299802e30e214bc01712050a5600b8a90851f005c5cc4285802e116a141c01712a10a0600b860a84fb005c359427b802e18da0a8c0170615053e00b86c8828f005c30a40c58c060542039c4e7159901c603880cf01c231f2038c0d7000a038406789730e5901be3d380050fe1005e0a388bf029e03142c88899028e22fc00b88ab07b20f5c1ea807300e201bc20a84110966122456a83a71619009e06f802704162ce200bc017028e053c45f4017804a005c40b8147117e0f641eb83d500e601c403785b70b5e20cc46182f90bfe2c7c1968864818b07740e980c484f310e449e4147828e180c4324147800217ec461411d823a051a00ec2ef0039000e2d9800282ef16cc0bb414f829e0092095c11b0255057e2d9815e802b0bd400a427189f2181a136c4f909b9097627c84d684a713e420c424389f213da0e1c4f909b500660e18018836306c400c423d898600620e2c1c5003108d6266801883eb132c00c41bb837600620dfc1bf00310776302801883a717f400c4017804a005c05d814f882e104c20888b70aa2145c38940c5918600044324017917e005c03ec6010031005e45f84f90c0617ec00b40219266250450b4017817601f4062811300020c9c1918311064a1b345a581110fd2174449984d31282091c010855f0f2e1b94071801681ff091c0ef81ea818b181c00c8875029e03fc062886a82c7058c5fa417981c6169453284d1076a119209ac0e703b9025e04b824881d706bc0bc8173175502f611e809681570a24140807680ff06cc109813512f9006611a80190fc20ccc0fa401981d602f4436828702ae01fc42a801901560e3200cc0eb048e05e408b814b02b6074c00c407f846a0c740fa405f80be01fc0b440bd817a207c19381f4848304144cf423f855e15e2075c0eb046b02f440f41c1829201da05ac1c1016904e6151897d04e206cc0448a1f027103ae0758800846707b44e1802481d70cc40fa40ab8fc201ec0de835b06b2091c02e80ab02ca291c17e801903fe2582055c0eb0fc2091c0fa835d11c601ec1ab883b0676177458b8ce10576207c3df8a3901560a2c204856281570bbc14880b303ea16cc0f3802b0582006433b80a50156243c3a98a071462234c270847481d71f8403d805d048e06f40b781a3162e338415d80ea8463025c0b9823f0292068a05ec0bd05321efa0d4c051028102f601288dd046223240d487e1017a07d425e851711421fec1d3845d0db2242c4c3423192e6) (q (ReplayFast.packedGroup 6 0x16c0154199845a00aa030c0610055065e115802a832b0a1c0154065846e01920c4c24f0055061e126802a80c7018c0154181849600aa0bbc251005505d60ff802a82e307dc015416183f600aa0abc20300550556144802a829f07f4015414396aa00aa0a0cc0917e104fe114802a827b097c13082688277092401540078bba001c36640ff805607d407f4137826e17ec3e341378002180c3d74133885a00aa053c2c3014e0b12098cc3b02210496474800110dd04860dd88b9011a091c11e8235015a1c8a013c0270055047e00287c0822b07742ff813711dd042628b863b159903be2a880ee820b1f0400787b4804f07f40848105022204ac62e83b301be287462881e10806009c13684f1124d04260fe800d10e609c40828111064231743e84105854a289409a85d5039608ac092801281272a6c3d7403582fa24fc396801b0e45003611b842d03ba024c49f8035127e111c16581610019024e21681c314e62b74049400d81ce0032049c09302860972064c4e908d901fe25b8b14809b12cc2f04019809a00643d4404d8bfe04ac407402380fe205441080c900321ea4011880f0bfe0132011c0c90bba0dd409582708033008c0828019101d04160218023804601fe0ee81d300fd008e41088150192177401181050bfe203c08484e10bea099441080250a2e2054007881b084615442ee81150dfa1c9c26f837f04e600ac08f87cb01b2077c62382d9041600c208fc4bb0a190456007881b0e16261c1d085dd065a332453087cb03be05c42314109820a17fc407881510420324007881b08461544011880b004a314428b85b7124e20741de84830e260cb455885670f960e842fc80d90ed5041640a8821009a0322065c24307c2126413c407f80fe203a011c821102a008c064c8250bf6257400080208047208440a8023101e17fc0ee804d904e16f42a8800f1036009440a8b7b0f0a0106392843914b5008e00088270bba2d941968cc906d202143e58247019207bc0b8804d0e4100561b483068013177400a8157063a0dd418f810900560a1c0ee802303ce00242a885c3104e01043928b7b1029010641385af0ada0774488875313fa2fc40208ae1168a2afc065820500860152011c55117ee0c74384870d1022209c48887530e522dec0824009822a047c004800b00450106413815f0081008e0908023063e00ac143806103fe18cc2a340238242177417a8c2d050e01840ff8547164e092416885630106275c20481550446008c0b64121863a1c8208fc115024229cc4b986e903ba180c39a85ff027200942a8856d063e170c015826316a602cc5828afd1676213c59684b30892057c5e68756822b077408a86030fce047c035c97300d5047e3f187dd001e1f5a08ac109021b180c3f34109863a1f2a035c93f00d6078c37b41058b5e145c1698abf0b9215b457089fd01ee2d1403783bf0d6e0aea07bc4e5171903d6255845480af098402b40f3836206fa052c0a50c06218a04ac56d077e1ae435b80f31366161404a842104f60d4c14740f38a9e156c15c8b8d029d029605285dd1815032e04581bd051a0f0455d838c814b180c03e802b014a203c4378a83015f108c5fe8024814b27ec07282a919be0b2a051c5d705620452047c4fd0b0502060cd8353010102260cb82c2810303d40bb84eb030101be2c28583012a0a5a034c025084a0b8a033c20514d60092016c96d00d100ae044802b0bfe019a015c02b005a0adc01581c9005b00b404480af033e023c40384bb0e9e1c0c32787f6805b02bc0478807097620242de80a30bc100ae3f5806f00561fb404482ef011e02bc3f8802d04e101be0158089015e046c07987fd004a0dc4040402b811e201c044811b01961ff4037802b0fd630b407b402b85460b0c0158a73006900ae15180890236032c3fe806f05862bdc015808f100e1f240748321014a266408840cb811e201c08282a305862bdc4fd80cb0f92076c196832110321fc2082c08f100e1fac616893b01ef0ccc08887810f9103ce3fb808f100e02bc007880281df16f45f98b6a811f177404740cb927e039c36840af83ba02ba00ec01d180502be044806780ce1fc2044c0890f4d023e40380ef169502263fb8803011220242ff81d3169617ec3f8800f0ffa05f46644089804a200c62880010fe207742b685af0fee108c6438603100e154400785bd0ffa2e245a440818bfe321c4044067800204ac40440198002209c0e980670eda204400c8025000216d44108815104e145c24183bd084617ec05788250aa22ac4196871307420e943e5856901b2119c23184a90b5610bc30e836d01162dfa033c001104e208440d8815001e17ec412401980ce023c040808900ce061c00c8c5113ea10fc5cf824281130204033810d027e2f5c0298bd513a6084c06540198102019c086808917aa274c1098019019701dc0ca808f98a2295200cc053003204fa044c067010204345eb833900320b6c4bc408180ce277c2d58b8280ff00044134067808621ac033808110a601fc191832b103a075446c407f80fe010c435808110a6267c084806704821c64155836d0baa0d9c3ff823b14a2221c02d81ff0836094465d8a5f039e1024646408186220c54189881d0fbe1e343ff406780fe010c43582ad0422023c033885306261ffa033c07f047e019c1b68be106aa) (ReplayFast.packedGroup 6 0x241c38580f7017202ce1d5829a811b065402180b302ea023411140b3832a010c39a81710336023610a8180805707740038009008202340398023000222f40dd802b012b03540d4408d8082001c046800900e6023e1988022811b001c00081dd10e501ce000811b012601cc0ee4087847213ac29f4073801a155404385bd009a1d34360874500e6003c012889f0f0621dc3a989110b5e145c08789fd1516015c04a8830810f00342aa88a70846009403ac56d07cd01ce081800d063e0cd403a81108083001c020800100e307744374041824a00940048071000e31440208073114501d6497801880e715b42d784b30b7a000408d8489041e108c2ac85570a9a256c00684e109d61394011847900e6042c03a817312ae222413e8659005a0ccc1c681110356022c03d40418b02010203ac56d0b7a1bec38087530d822a2c2c4833b13b501ce0dc8333003101062238cb10b5e12cc44f857b0862139c02086d7125628543ae85f301661c0c076808680e3239c301812480cb229c53388d880130024003800118160024003800100ca01c4439802518a2218c03e8a6700ea21aa038c603004a00240ee811511b205641fb810b019501960be80228013177400380010012019454d8869101e01c40fa81bb011901c600380011536203c2ee88bc80df05fc037402f917200bc45e406583ba00262ee800704e201940048111000206b402188370f1216f446580c700e21d143a5874d12221d4c38686c1004a15b428b8acd121223dc275806e80e316f419985e10662006425481b90179002603281ad00ca177413882b5004a002446540658bba09c4003802500e601940388559001a023c01140a587ee2352047c333063a006408881db01b203aa038c5bd0bc200943a686c116f6228a032c043095212ec0388923003203640dc8baf178602d406e8119133a01440c8816703b6101c03240738ada16bc2de85510a2e01cc29387090e1a1d4c3a587290bd6023c2f0407380e6145c2a8856d0b5e16f41d0839100e217845f287450e9a1d3c280803912221d4c360870301de00f429a85eb151603dc2c18953077e140c35b8b8a80e7145c2a885bd16f61c9c3858915130e17841d08071895212ec23380d9003100be0fa81c901fe07ac08b80e300c2069c23380f3005e054a018c0e3006101ae0d28777025d0086191832f014a0062003c0070bba22a401088e8800f04e4413800711dd016609e858504aa095c13440418b7a01ca019c059028d006601987d100021fa4020807100d60062038c0330fa200043f485fb117901063f180330fa2010400087e90fba1f5c00785fb0fcd010601987d10002074c3f4403383ba043401985ff0fd100ce3eb87e3001e1f742a885bd004a0ee40208b7a805b0c7418f800d004500763e28005119d00462438431003900360068011005a00cc006801100e2074441b40718c0600440e88841024220f40078830806707444158837000a1eaa016c01104c6036c12c802c802307840088263001a00cc04981610bf6037c3dd87c500e202da06fc0110066024c006826301ae037c18a87dc81bf098c06b80110066024c0b085fb038e098c06b80b302421f9c25a81a111ce229c4c2894913d900ce019801104c6180c0998afd01be25b439a83210ded037e131813315fa1f1405bc3210f4900ce0088263001a048406d87bb026e04143e24011806600440ab89c70222037c05b800504c600cc00880e1024203a43e88b7310c503a606f8121016e122c13180330022002c05985ff0c06044c25985c30aa2003c0748b2d179a21dc3c188a90b2210cc1d686fd0eae0d2c59a803d15c20d22089c005006a2dcc0eb40e98b86219a06fc033002202dc00281570016098c634886f0c06271c06f88e6816f00341318033002203843ee8157016e0dd44e38c0b01bf0c8408840b7823621a40958112806b27ac4314033855206fa008c11b059a098c006812101d204cc582838f00660e6c09380710bfe180c3728735023a004438c4027823e232a006c26301a6039c0138c7d0bfe003409980b700690036301814f02862e0406f800d058616ac0f240df9702009c0908093022221d454d80df0546077c415893106e221aa06fc0df058d009e00080270271037e07380d30369009e01382a7055205f400d80b782ae078a013c1210bf6009c09a80df03ee248c05b8466826b27ec0e581fb026a044409583b2826b17542d685a5026a004c08b41fb8ba624a20e5c2630b4604cc0e5401b80361cb20fbc0df058d054e13582670275047e08f886e8243074c090405f80be054a090c12103c3050c088412182c201f40ee88731536098c0f081130242071a0f0c32100e21f420efc7630125071e18b8c4282c3000409c40b782c202da090c12103ea03940e385ab087a119c05b82c88227044c434412183ea0394230402b824200aa006c00d0055029611b80a4817b02f4015415382a600aa09ac1350055004e009802a815702ac01541a7834e00aa0edc945005502fe11b80be806300c4015404f809e00aa0eaca8900550336066802a83a32d4c015419d833a00aa056c0ad0055073e11b893a8393091c01541c784b600aa0e2ca610055070e1a3802a837f240401541b38e7200aa0d8c87f005505ce0b9802a834728d4015419f945e00aa0cdc9a90055017602e802a80b7))) (q (ReplayFast.packedGroup 6 0x5cc1c64003809e21bc06687c10126007419d835b000601e4052407b80be068c374404f80fe239c00e8093119621bc0138821019a1f04091831d0222013c1c4838b019e035403b813f060a023409d8095030d013e0d88027104203342c987c11196007403f88e711121e5419d807b06ae20f445184b30246122c2de80bb011615c42f6875f0eae1a34483874304d2309c02780908117122c0458025084616f4259856d1516083c4ad87570a9a13ac4838284812b15240f382ec8127032c4374083863a215a037c06f00e3030406986e8807301ec03882ff007101be06b80c7010a01ba038c05d0072031c04d808501a6004c374401d803a01c203fc60310de009c0048820803b009c410801d012a1f02039c09d00c6031a037c0610dd1009e01388e712e601bc03986e9138e0b2c42b832101a101be006802711ce0aa416283350159009e013860310dd009e006832906ea009c03782c480e708040fc86e880df0034152831310ad009e04f8045004d005603782a500020054050800c80df0074011406d80ba018403d81c50e6a0acc042821e80b3021439a40538c06014a01cc05d01b1002e012800b10dd00be2a885e100fe02a418e83310a2e160c21485050a0e00bc322870917ee007e29382bf003e04ba017c5850a2e02ec487891100b229ac13f82070cea19a45d2827c802315b43a2874d12221d4c36088f7159a01bc545400b80e6218c049880f00a60044015802f16ee22e40e7808300da002c01c80a7832e004c04d830c807300440158723022e0304623400b8846014c43985510a2e0044015800b01a601840ba81d5014e16b4494843910d60ef42418ab10742119c01c809d00ee29f404c819c814f0b540c2818880e7024c4078053002200ac2d5802f16ee22e40e7808305620acc39188b100c202f404e81b3015601cc04c83048127014c0068093054a02fa049c011014e00aa03ec31f066a01140984053804a2a0c029807c811315b40af875f0eb61a3433881451315014e008802b10c6299c43583f702b2064c03c83e1098a09e2019c477032601e2008c86310de0224407844701b61ebc2238089101e218c43780dd10de009428b801110c60e9c044880f088e2a9406288730aa2261c2de897f0e1210bc52d40118126218c4378089101e217c3bc886b00221ebc06f88730aa2009423f846f077a014c13780b701f603f410484270065024e049882a81b7036c007809481270224407886310de111c04980e1067603141d388730aa216f4122802481c30224407809310c621bc06f88730aa222e41558025122601a206fc089101e111c06240dd801e036e062887281130094044809390c621bc552800f150621ca044cc5110c6024c0068a9b01b620ac43785550e661c2438686df0e520a745bd886b05ce01f443985bd14b62cc404440db90c615b4006886f0aaa1ccc1f387090846244403e89ff10e621ac2de810e8033059400c40d982d6006206bc169003103560d7801880bb017400c406180c20062069c0e3003103460708018819f06f400c40c181a20062056c0cf0031027e06b801880c7018c00c409d89a2006204dc14d003102660a48018811b056c00c408582960062041c5e504e101e62f28242800f074c003407386d6001a036c5d5000d016e2d78108805f073c017404b886603d200fc01f0095014e23f818c80270ac4009404f891a030201cc05b009d00c60698c0a8057034c434401d800207cc00340158bf6001a004c08d0bf60c9400c832706460dd445c801d005600c4039800100122694042801503820c22018c1c9197a0174029819f036e05540b2809f029a0ffc583402b86ea22e41928019003a01cc193832303920f8c1f68199033a02b40a4806c803b0c9400c832306ea22e40e48327003a111c01c802b0e6a01840bc803106fa066404c808300f2052414f830502ca02141b9409986460dd445c8327003a111c192803106fa066400c81c9007200ac036c73500c202aa018c323064a00641ba88b903920c9c00e803900561cd403081a702da060c06a8099013a026c05581c9007200ac39a817900c201b40cc830105fa2c1c0e1803081ab072400e803900561cd4030816d034e060c02f807680570acc015403981c6034439a4037806e00e4175877081a70004069832b182d005609f801481a70dd400682c10045033602b80cb8bfe001a063c16f003102f626380188173034c0738718816f145c1d38ab080e701cc04ac1d3001101ce15982b100e616ac00480950d4202dc2fd8734816f003c374409582ba1c7c65c846280e701cc04a40b5817616cc40540ab815605d409d407383de01cc15281b9016a073c01140b583720a9405a880f017605ea05ac5fb011b0004003407380c2017e0ba81d480af1794004404581ca0062015c0cd00bd0026003802b0012000408d80450046180c0494045888e0004062404184ae1612015c0410012001c0008073004602ec01580450b7a154402687450e961d3448887530e1a1b0401285170ada24241698acd151626cc2c284eb00a3015c2148296808b001c0158009008201140128073004607b42aa856d18ea229a022c007000221cc448879d005600240208073004602ec01285170ada314445380650912108c1d383e7020e15242a58553011a011402883d30e6a1aec35e81cd0ea6) (q (ReplayFast.packedGroup 6 0x400180070c0622442a88003019a1ec41cb8391072600ac43b848f178d001e30180330012001c006802301760044002802b0062233c00580250222229c032856d0b92123c2118c7907ed00460048007001a008c00880bb000a00ac01888cf0016044445385c9084600942b6806507f22d22008c003001200c4003800d0046001401583fb0a960a042e384e5092a000c0028031119e002c088829300b60092003c02b000a16f400183750012003401180bb0aa2001c2f087450e9a1d3c48887530d821c0c01285170ada140454589b305a6161401e8050800f000c0038551001200ac0068023017600142de8033004a15b45ec80050ada000c28b802b096e002400681230aa2008c05d85bd006200445668b490ebe1d5c214850708461884385801f0a51004600280090056003409180030aa2008c27e84ff0b060084398802d022218845638998800f00cc08d802b001200140018027001a008c003884118d6009400581111262236421c8088801700240ca80130346007400580d5019e0e2403b813f00be0164182400b801206540d1800b071a00640f8835b010a0bf4055812c800f0024013800d0046001c0128011063a20a2008c009032a0bd401f801b00220354067838900ee04fc182808d010a017c39540118006154400285bd00160e34254833b12861782003c005001200cc0068023016a0dd401280030a2e0bbc0038037169e0b4a003c0050ada000c2a8851705de00ac2de80310012001c00885e1005e1c94398872712221d4c310870b17e22a2c5668bf7059e13ec27f82bf0251002e00480d7018e0214030802903b2002c2324033806600d40218136806b00cc01280350f8a00ac00285bd000615443da8a6716f61ef40878724806b010c019c033004a0dd401380cd0f8a1eac01580050b7a000c3b085170012003401185510022178418e84a9012e2f0c1c24033819a04da018c447004f003c015401380c6009a005c5a50876004a000c0010015009e532806c803b0304069873480370304069872a802f126c00ac03308e5003e0078015000a00040058009001a008c00b801d106e006c01280030176154400285dd0ada2dec39288511222019c292401d800a002400680150002003c01180170f76048c3c4801d000e0092010c5510b061c9c15f8aa8800f123c2118003052202ec2a880050b7a002428b856d16f600445a487250e621c9c2f080a909d6244448f86210e1613fc47b8bf7057e001a00ec009001a005400780230037227400bc0bb00061544004800d000a16f4082804d0916048c06187450ea21d2c3a68b2d109e1d4c310870d0d820e441d68433086a2adc0b1806b170a005c02085ec801f00940028001002a00e446787c512d2002400680230f8a030c0028123091622443ce856d0006002c0ca88a7074e108c1f380650aa6152c0078841003a006c088804706c60aac0d880cf031d006e24580bb000a000c1498021157e2b8400d401d80920694018400f8846000c002856d07ce1524061848b00120b3400e800f004e079c01a4039800a000402940358006002463a83370a961a7414a4031825e29dc1e9402181861d7c3ab8681120e1c2c14c8bca801f00141a5800e803b000c002856d08460f9c2a58553074e145c24585b308ba2bd436986dd009224443a9808111ee006e07b8282802b015c002400f8006145c1d380bb000a15b42118847072600ec1f3854b0aa617240a0815f040e1d5c483870b0542012c0594009800a000400581dd0012005403e80030012006c0078015063e0cd400e401b800a00242de80150006155444e804d0e8a24443a9801b10620a8c034833b05ad006e0018555000a00242de804d10ee1e0c00d802480130014000800b03ba00940028001001600540108031000615545bd80350e4a10e43018a5b0012226a01ac03114ce25cc49f80b9153100c64b9893f03d21a82010c005000200c401a8423004a000c2aa80750009005604780050002002c0ee80050046000c00a80af114d005600a84470042008a00ac0150057001400081dd001500560118015000602bc0024015802a009200ec1110262271c0568cdc803700142d9874d0d821d2c38687450ea624442de80030aaa15b428b8bf7159a23dc2c2858301ee021a00ac003004607b405d80050aaa2ff42b68517138608bc21484210e1209d436f89110ea627f416980b101ee0a3c00a83bf09ce2d140808597019211f401840158d6a1ae413e827b0b8a13ac566400987ea30ea003c12f0252012407c80f102a210da002c0cb00160014194801c800b0074003800b001200e400d80050056011400a401b963a25cc00d40398016000c04f817d12e60b2c01581e7040200e2004c0090015005658e8015058900e64d8896d0d41009e0bb818100ba018410a8054803702b400d401d80160034004c0090045006e068801a8007009c410807f11ce0ccc013882100fe239c19880271042002400e802710de024c00180cd02461f02001c07f11ce009c410808310de000c1c4838b019e035403b813f060a0214046807a8007013c437803900de02f404e8bed0bae06640c5883d00e2000a01cc04f10de0ac405385d90bae2fb4031809d01b200e403c4003809e21bc039800300de00e406b80a301362fb2001c86f009e01cc05e8bed0332000c18280798132) (ReplayFast.packedGroup 1 0xac0078009001a008c000802500720ccc015800518a2019421c8017002a0f8413c4001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296177 : (runProg 6 (evenMask 217) (s2296177,get4 s2296177 0) p2296177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h30 h56 h58 h64 h84 h92 h116 h122 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u128 (R u124 (R u116 Z3083 116) 124) 128)
  have u108 := (R u128 (R u124 (R u116 Z3095 116) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296177 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4010,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z904 84),(R u101 Z1934 101),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u71 Z328 71),Z4087,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1209 84),Z2227,Z3570⟩,⟨Z519,Z1490,Z2440,Z3761⟩,⟨Z728,Z1614,(R u56 Z2875 56),Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u116 (R u84 Z1012 84) 116),(R u56 Z2025 56),Z3339⟩,⟨⟨(R u1 Z389 1),(R Z4107 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1254 57),(R u101 Z2313 101),Z3613⟩,⟨Z558,(R u30 Z1510 30),Z2548,Z3803⟩,⟨Z774,Z1712,(R (R u57 Z2929 57) u58 58),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4048,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1106,(R u121 Z2106 121),Z3427⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,(R Z1312 u58 58),Z2354,Z3656⟩,⟨(R (R Z598 u92 92) u108 108),Z1558,(R u101 Z2732 101),Z3866⟩,⟨Z801,Z1791,(R u57 Z3111 57),(R Z3954 u114 114)⟩⟩,⟨⟨⟨Z290,Z4066,Z290,Z290⟩,(R u7 Z1149 7),(R (R Z2166 u108 108) u122 122),Z3495⟩,⟨⟨Z483,Z4151,Z483,Z483⟩,(R Z1388 u92 92),Z2382,Z3718⟩,⟨Z687,Z1585,Z2799,Z3895⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4016,(R u65 Z21 65),(R u65 Z21 65)⟩,Z935,(R u101 Z1939 101),Z3317⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4091 u114 114),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1220 84),Z2234,Z3577⟩,⟨Z525,(R Z1496 u94 94),(R Z2456 u64 64),Z3775⟩,⟨(R u71 Z740 71),(R u128 Z1642 128),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3921⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4034,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1051,(R u56 Z2031 56),Z3353⟩,⟨⟨(R u65 Z421 65),(R Z4113 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1271 121),Z2329,Z3617⟩,⟨Z569,(R u30 Z1514 30),(R (R Z2563 u52 52) u58 58),Z3828⟩,⟨Z778,Z1727,(R u121 Z2942 121),Z3942⟩⟩,⟨⟨⟨Z159,Z4052,Z159,Z159⟩,(R Z1123 u94 94),Z2119,Z3434⟩,⟨⟨Z467,Z4133,Z467,Z467⟩,(R (R Z1339 u94 94) u122 122),Z2365,Z3665⟩,⟨Z628,Z1563,Z2753,Z3875⟩,⟨Z808,Z1831,(R u57 Z3118 57),Z3961⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4070,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1167 71),Z2170,Z3519⟩,⟨⟨Z488,(R Z4157 u114 114),Z488,Z488⟩,(R (R Z1392 u92 92) u123 123),Z2389,Z3733⟩,⟨(R Z701 u94 94),Z1594,(R u56 Z2807 56),Z3901⟩,⟨Z871,(R u101 Z1898 101),Z3231,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z945 84),(R u37 (R u7 Z1962 7) 37),Z3322⟩,⟨⟨(R u7 Z341 7),Z4099,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1239 57),Z2276,Z3591⟩,⟨Z538,(R u30 Z1501 30),(R Z2461 u64 64),Z3782⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),(R u57 Z2921 57),Z3925⟩⟩,⟨⟨⟨Z87,(R Z4038 u100 100),Z87,Z87⟩,Z1067,(R u57 Z2067 57),Z3385⟩,⟨⟨Z436,Z4117,Z436,Z436⟩,(R u121 Z1279 121),Z2340,Z3632⟩,⟨Z573,(R u30 Z1518 30),Z2606,Z3832⟩,⟨Z788,Z1734,(R u57 Z3011 57),Z3946⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4056,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1128 u94 94),Z2128,Z3443⟩,⟨⟨Z473,Z4139,Z473,Z473⟩,Z1362,Z2373,Z3703⟩,⟨Z644,Z1571,(R u56 Z2764 56),Z3879⟩,⟨(R u1 Z817 1),(R Z1843 u52 52),(R u121 Z3138 121),Z3965⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4074 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1177,Z2195,Z3540⟩,⟨Z496,Z1400,Z2420,Z3752⟩,⟨Z705,Z1603,(R u56 Z2815 56),Z3905⟩,⟨(R Z885 u20 20),Z1905,(R Z3235 u64 64),Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u116 (R u84 Z1000 84) 116),(R u101 (R u71 Z1988 71) 101),Z3328⟩,⟨⟨(R u71 Z365 71),(R Z4103 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1248 57),(R u101 Z2304 101),Z3602⟩,⟨Z545,(R u30 Z1505 30),(R u57 Z2493 57),Z3789⟩,⟨Z764,(R u101 (R u65 Z1692 65) 101),(R u57 Z2925 57),(R Z3929 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1077,(R u121 Z2093 121),Z3401⟩,⟨⟨Z450,(R Z4121 u114 114),Z450,Z450⟩,(R u30 Z1299 30),Z2344,Z3651⟩,⟨(R Z593 u92 92),(R u30 Z1525 30),(R Z2618 u52 52),Z3839⟩,⟨Z796,(R (R Z1761 u100 100) u114 114),(R u57 Z3015 57),Z3950⟩⟩,⟨⟨⟨Z284,(R Z4060 u115 115),Z284,Z284⟩,(R u7 Z1139 7),(R Z2141 u58 58),Z3470⟩,⟨⟨Z479,Z4145,Z479,Z479⟩,Z1366,Z2377,Z3712⟩,⟨Z679,Z1581,(R u56 Z2768 56),Z3883⟩,⟨Z833,(R u37 Z1880 37),(R u121 Z3150 121),Z3969⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4080 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u56 Z1197 56),(R (R Z2221 u108 108) u123 123),Z3564⟩,⟨Z503,(R u30 Z1450 30),Z2435,Z3757⟩,⟨(R u7 Z720 7),(R u30 Z1608 30),(R (R Z2857 u115 115) u120 120),Z3909⟩,⟨(R u84 Z892 84),(R u37 Z1910 37),(R Z3263 u123 123),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4011 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,Z907,(R u101 Z1936 101),(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1210,Z2228,Z3572⟩,⟨Z520,Z1493,Z2444,Z3762⟩,⟨(R u71 Z733 71),(R u30 Z1617 30),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4029 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u84 Z1017 84) u92 92),(R u56 Z2028 56),Z3341⟩,⟨⟨Z410,(R (R Z4108 u100 100) u114 114),Z410,Z410⟩,(R u121 Z1265 121),(R u101 Z2317 101),Z3614⟩,⟨Z560,(R u30 Z1511 30),Z2551,Z3823⟩,⟨Z775,Z1723,(R u121 Z2939 121),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1109,(R u121 Z2109 121),Z3430⟩,⟨⟨Z456,Z4130,Z456,Z456⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2359,Z3658⟩,⟨Z599,Z1559,(R u101 Z2736 101),Z3868⟩,⟨Z802,(R (R Z1814 u100 100) u115 115),(R u57 Z3112 57),(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z293,(R Z4067 u100 100),Z293,Z293⟩,Z1151,(R (R Z2167 u108 108) u122 122),Z3501⟩,⟨⟨Z484,Z4152,Z484,Z484⟩,(R (R Z1389 u92 92) u123 123),Z2383,Z3719⟩,⟨Z689,Z1590,(R (R Z2800 u114 114) u120 120),Z3896⟩,⟨(R u65 Z856 65),(R u101 Z1892 101),(R (R Z3209 u94 94) u122 122),(R Z3974 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z938 u20 20),(R u101 Z1940 101),Z3318⟩,⟨⟨Z334,(R Z4092 u114 114),Z334,Z334⟩,Z1222,Z2236,Z3578⟩,⟨Z526,(R Z1497 u94 94),(R Z2458 u64 64),Z3776⟩,⟨(R u71 Z742 71),(R u128 Z1652 128),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3922⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1054,Z2052,Z3376⟩,⟨⟨(R u65 Z422 65),Z4114,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1274 121),Z2330,Z3618⟩,⟨Z570,(R u30 Z1515 30),(R (R Z2565 u52 52) u58 58),Z3829⟩,⟨Z779,Z1728,(R u121 Z2944 121),Z3943⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4053 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1124 u94 94),Z2122,Z3436⟩,⟨⟨Z469,(R Z4134 u114 114),Z469,Z469⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2368,Z3666⟩,⟨Z631,Z1566,(R u56 Z2754 56),Z3876⟩,⟨Z809,(R Z1839 u52 52),(R u121 Z3132 121),Z3962⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4071,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1169 71),Z2191,Z3521⟩,⟨⟨Z490,(R Z4160 u115 115),Z490,Z490⟩,(R Z1393 u123 123),Z2392,Z3742⟩,⟨(R Z702 u94 94),Z1595,(R u56 Z2808 56),Z3902⟩,⟨Z873,(R u101 Z1899 101),(R Z3232 u64 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z948 84),(R u37 (R u7 Z1971 7) 37),Z3324⟩,⟨⟨(R u7 Z343 7),Z4100,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3595⟩,⟨Z540,(R u30 Z1502 30),(R u128 Z2471 128),Z3784⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),(R u57 Z2922 57),Z3926⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R Z1072 u69 69),(R u57 Z2070 57),Z3386⟩,⟨⟨Z440,Z4118,Z440,Z440⟩,(R u121 Z1280 121),Z2341,Z3633⟩,⟨Z574,(R u30 Z1519 30),Z2613,Z3833⟩,⟨Z790,Z1735,(R u57 Z3012 57),Z3947⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4057,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1129,Z2135,Z3449⟩,⟨⟨Z476,Z4140,Z476,Z476⟩,Z1363,Z2374,Z3707⟩,⟨(R Z647 u69 69),Z1572,(R u56 Z2765 56),Z3880⟩,⟨(R u1 Z823 1),(R Z1844 u52 52),(R u121 Z3143 121),Z3966⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4077,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,(R (R Z2217 u108 108) u123 123),Z3545⟩,⟨Z497,Z1406,Z2421,Z3753⟩,⟨(R u7 Z713 7),Z1604,Z2821,Z3906⟩,⟨(R Z887 u20 20),(R u37 Z1906 37),(R Z3236 u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨Z35,Z4025,Z35,Z35⟩,(R u84 Z1002 84),(R u101 (R u71 Z1997 71) 101),Z3331⟩,⟨⟨(R u71 Z368 71),(R Z4104 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1250 57),(R u101 Z2307 101),Z3603⟩,⟨Z546,(R u30 Z1506 30),(R u57 Z2497 57),Z3791⟩,⟨Z765,(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57),(R Z3930 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4043,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u30 Z1087 30),(R u121 Z2096 121),Z3403⟩,⟨⟨Z452,(R Z4122 u115 115),Z452,Z452⟩,(R u30 Z1300 30),Z2345,Z3652⟩,⟨(R (R Z595 u92 92) u108 108),Z1553,(R Z2619 u52 52),Z3840⟩,⟨Z797,Z1765,Z3105,Z3951⟩⟩,⟨⟨⟨Z285,Z4063,Z285,Z285⟩,(R u7 Z1143 7),(R Z2142 u58 58),Z3477⟩,⟨⟨Z480,Z4146,Z480,Z480⟩,Z1378,Z2378,Z3713⟩,⟨Z680,Z1582,(R u56 Z2769 56),Z3884⟩,⟨(R u65 Z840 65),(R u37 (R Z1888 u5 5) 37),Z3155,Z3970⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4084,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u56 Z1198 56),(R Z2222 u123 123),Z3566⟩,⟨Z509,Z1473,Z2436,Z3758⟩,⟨(R u7 Z722 7),(R u30 Z1609 30),(R u56 Z2862 56),Z3910⟩,⟨Z895,(R u37 Z1913 37),(R u128 (R u124 Z3291 124) 128),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4012 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,(R u101 Z1937 101),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u71 Z331 71),Z4089,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1213 84),Z2230,Z3574⟩,⟨Z522,(R Z1494 u94 94),Z2446,Z3763⟩,⟨(R u71 Z736 71),(R u30 Z1620 30),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,Z2029,Z3351⟩,⟨⟨(R u65 Z415 65),(R (R Z4109 u100 100) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3615⟩,⟨Z563,(R u30 Z1512 30),Z2560,Z3826⟩,⟨Z776,Z1724,(R u121 Z2940 121),Z3939⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,Z1112,Z2112,Z3432⟩,⟨⟨Z459,Z4131,Z459,Z459⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2361,Z3661⟩,⟨(R Z621 u5 5),Z1560,(R u101 Z2745 101),Z3873⟩,⟨Z803,Z1819,(R u57 Z3116 57),Z3958⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4068,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1158 71),(R Z2168 u122 122),Z3505⟩,⟨⟨Z485,(R (R Z4153 u114 114) u115 115),Z485,Z485⟩,(R (R Z1390 u92 92) u123 123),Z2385,Z3722⟩,⟨(R Z699 u94 94),Z1591,(R (R Z2802 u114 114) u120 120),Z3897⟩,⟨Z859,(R u101 Z1895 101),Z3211,(R Z3975 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4018,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z940 u20 20),(R u101 Z1941 101),Z3319⟩,⟨⟨(R u7 Z339 7),(R Z4093 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1225 84),Z2238,Z3579⟩,⟨Z529,(R Z1498 u94 94),(R Z2459 u64 64),Z3778⟩,⟨(R u71 Z745 71),(R (R Z1653 u92 92) u94 94),(R u57 Z2919 57),Z3923⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1058,(R (R Z2058 u100 100) u120 120),Z3382⟩,⟨⟨(R u65 Z424 65),Z4115,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1276 121),Z2332,Z3619⟩,⟨Z571,(R u30 Z1516 30),(R Z2566 u58 58),Z3830⟩,⟨Z785,Z1729,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3944⟩⟩,⟨⟨⟨Z178,Z4054,Z178,Z178⟩,(R Z1126 u94 94),Z2124,Z3437⟩,⟨⟨Z470,(R Z4135 u115 115),Z470,Z470⟩,Z1341,Z2370,Z3670⟩,⟨Z635,Z1568,(R u56 Z2755 56),Z3877⟩,⟨Z811,Z1840,(R u121 Z3136 121),Z3963⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4072,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1172 71),Z2193,Z3522⟩,⟨⟨Z493,(R Z4161 u115 115),Z493,Z493⟩,Z1395,Z2408,Z3746⟩,⟨(R Z703 u94 94),Z1597,(R u56 Z2811 56),Z3903⟩,⟨Z882,(R u101 Z1901 101),(R Z3233 u64 64),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4022 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z969 u115 115),(R u37 (R u7 Z1973 7) 37),Z3325⟩,⟨⟨(R u7 Z344 7),Z4101,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1244 57),(R u37 Z2281 37),Z3599⟩,⟨Z541,(R u30 Z1503 30),(R u128 Z2477 128),Z3786⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),(R u57 Z2923 57),(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4040,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1075 u69 69),(R u57 Z2074 57),Z3388⟩,⟨⟨Z443,Z4119,Z443,Z443⟩,Z1288,Z2342,Z3644⟩,⟨Z577,(R u30 Z1520 30),(R Z2615 u52 52),Z3835⟩,⟨Z791,Z1756,(R u57 Z3013 57),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4058,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1135 7),(R Z2138 u58 58),Z3467⟩,⟨⟨Z477,(R Z4141 u114 114),Z477,Z477⟩,Z1364,Z2375,Z3708⟩,⟨(R Z651 u69 69),Z1574,(R u56 Z2766 56),Z3881⟩,⟨(R u1 Z827 1),(R u37 Z1873 37),(R u121 Z3144 121),Z3967⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4078,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 Z1186 56),(R (R Z2219 u108 108) u123 123),Z3546⟩,⟨Z499,Z1447,Z2430,Z3754⟩,⟨(R u7 Z714 7),Z1606,(R (R Z2853 u115 115) u120 120),Z3907⟩,⟨(R Z890 u20 20),(R u37 Z1907 37),(R u128 Z3240 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4026,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u116 (R u84 Z1003 84) 116),(R u101 (R u71 Z1999 71) 101),Z3333⟩,⟨⟨(R u71 Z369 71),(R Z4105 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1251 57),(R u101 Z2310 101),Z3604⟩,⟨Z549,(R u30 Z1507 30),(R u121 Z2532 121),Z3792⟩,⟨Z768,(R u101 (R u65 Z1703 65) 101),(R u57 Z2927 57),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4044 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1103,(R u121 Z2100 121),Z3424⟩,⟨⟨Z453,(R Z4123 u115 115),Z453,Z453⟩,Z1302,Z2348,Z3653⟩,⟨(R (R Z596 u92 92) u108 108),Z1554,Z2700,Z3854⟩,⟨Z798,Z1773,(R u57 Z3106 57),Z3952⟩⟩,⟨⟨⟨Z287,Z4064,Z287,Z287⟩,(R u7 Z1146 7),(R Z2143 u58 58),Z3488⟩,⟨⟨Z481,(R Z4147 u114 114),Z481,Z481⟩,Z1381,Z2379,Z3715⟩,⟨Z682,Z1583,Z2770,Z3885⟩,⟨(R u65 Z843 65),(R u101 Z1889 101),Z3158,Z3971⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4085,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u56 Z1202 56),Z2224,Z3568⟩,⟨Z512,Z1487,Z2437,Z3759⟩,⟨(R u7 Z723 7),Z1611,(R u56 Z2863 56),Z3912⟩,⟨(R u84 Z901 84),Z1931,(R u128 (R u124 Z3296 124) 128),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4015,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,(R u101 Z1938 101),(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u71 Z332 71),Z4090,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1219 84),Z2232,Z3575⟩,⟨Z523,(R Z1495 u94 94),Z2450,Z3764⟩,⟨(R u71 Z739 71),(R Z1631 u64 64),(R (R u56 Z2883 56) u64 64),Z3920⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4033,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1044 u5 5),(R u56 Z2030 56),Z3352⟩,⟨⟨(R u65 Z418 65),(R Z4112 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1270 121),Z2325,Z3616⟩,⟨Z568,(R u30 Z1513 30),(R (R Z2562 u52 52) u58 58),Z3827⟩,⟨Z777,Z1726,(R u121 Z2941 121),Z3941⟩⟩,⟨⟨⟨Z156,Z4051,Z156,Z156⟩,Z1121,Z2117,Z3433⟩,⟨⟨Z460,Z4132,Z460,Z460⟩,(R (R Z1338 u92 92) u122 122),Z2362,Z3663⟩,⟨(R Z623 u5 5),Z1562,Z2748,Z3874⟩,⟨Z806,Z1822,(R u57 Z3117 57),Z3959⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4069,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1163 71),(R (R Z2169 u108 108) u122 122),Z3506⟩,⟨⟨Z486,(R Z4156 u114 114),Z486,Z486⟩,(R (R Z1391 u92 92) u123 123),Z2388,Z3724⟩,⟨Z700,Z1592,Z2806,Z3898⟩,⟨Z864,(R u101 Z1896 101),Z3225,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4019,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z944 84),Z1957,Z3321⟩,⟨⟨(R u7 Z340 7),(R Z4094 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1235,Z2241,Z3589⟩,⟨Z535,Z1499,(R Z2460 u64 64),Z3780⟩,⟨(R u71 Z746 71),Z1659,(R u57 Z2920 57),Z3924⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1060,Z2064,Z3384⟩,⟨⟨(R u65 Z431 65),Z4116,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1277 121),Z2333,Z3620⟩,⟨Z572,(R u30 Z1517 30),(R (R Z2567 u52 52) u58 58),Z3831⟩,⟨Z787,Z1732,(R u57 Z3010 57),Z3945⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4055,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1127 u94 94),Z2126,Z3439⟩,⟨⟨Z472,Z4138,Z472,Z472⟩,Z1358,Z2372,Z3675⟩,⟨Z637,Z1569,(R u56 Z2757 56),Z3878⟩,⟨(R u1 Z814 1),(R Z1842 u52 52),(R u121 Z3137 121),Z3964⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4073 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1175 71),Z2194,Z3524⟩,⟨⟨Z494,Z4167,Z494,Z494⟩,Z1397,Z2409,Z3749⟩,⟨(R Z704 u94 94),Z1598,(R u56 Z2813 56),Z3904⟩,⟨Z884,(R u101 (R Z1904 u69 69) 101),(R Z3234 u64 64),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4023,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z999 84),(R u37 (R u7 Z1974 7) 37),Z3327⟩,⟨⟨(R u71 Z362 71),Z4102,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1245 57),Z2299,Z3601⟩,⟨Z544,(R u30 Z1504 30),(R u57 Z2490 57),Z3787⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),(R u57 Z2924 57),(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4041,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,Z2086,Z3390⟩,⟨⟨Z444,(R Z4120 u114 114),Z444,Z444⟩,(R u30 Z1293 30),Z2343,Z3645⟩,⟨Z583,(R u30 Z1524 30),(R Z2616 u52 52),Z3837⟩,⟨Z795,(R (R Z1759 u100 100) u114 114),(R u57 Z3014 57),Z3949⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z4059 u114 114),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u7 Z1137 7),(R Z2140 u58 58),Z3469⟩,⟨⟨Z478,(R Z4142 u115 115),Z478,Z478⟩,Z1365,Z2376,Z3710⟩,⟨Z652,Z1580,(R u56 Z2767 56),Z3882⟩,⟨(R u1 Z830 1),(R u37 Z1879 37),(R u121 Z3149 121),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4079 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u56 Z1191 56),(R (R Z2220 u108 108) u123 123),Z3563⟩,⟨Z500,(R u30 Z1449 30),Z2432,Z3756⟩,⟨(R u7 Z716 7),(R u30 Z1607 30),(R (R Z2855 u115 115) u120 120),Z3908⟩,⟨(R u84 Z891 84),(R u37 Z1908 37),(R u128 Z3247 128),(R Z4005 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4027,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u116 (R u84 Z1006 84) 116),(R u101 (R u71 Z2000 71) 101),Z3337⟩,⟨⟨Z386,(R Z4106 u100 100),Z386,Z386⟩,(R u57 Z1253 57),(R u101 Z2311 101),Z3608⟩,⟨Z552,(R u30 Z1509 30),(R (R Z2537 u114 114) u115 115),Z3801⟩,⟨Z771,(R u101 (R u65 Z1704 65) 101),(R u57 Z2928 57),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4045 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,(R u121 Z2102 121),Z3425⟩,⟨⟨Z454,Z4128,Z454,Z454⟩,(R u30 Z1305 30),Z2353,Z3654⟩,⟨(R (R Z597 u92 92) u108 108),Z1557,Z2722,Z3861⟩,⟨Z799,Z1787,(R u57 Z3110 57),Z3953⟩⟩,⟨⟨⟨Z289,Z4065,Z289,Z289⟩,(R u7 Z1148 7),(R (R Z2164 u108 108) u122 122),Z3491⟩,⟨⟨Z482,(R Z4148 u115 115),Z482,Z482⟩,Z1384,Z2381,Z3716⟩,⟨Z685,Z1584,Z2788,Z3886⟩,⟨(R u65 Z847 65),(R u101 Z1890 101),(R u30 Z3167 30),Z3972⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4086,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1203 u20 20),Z2225,Z3569⟩,⟨Z514,Z1489,Z2439,Z3760⟩,⟨(R u7 Z725 7),Z1612,(R u56 Z2869 56),Z3913⟩,⟨(R u84 Z902 84),(R u101 Z1933 101),(R u128 (R u124 Z3297 124) 128),Z4009⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296177 ok2296177)
