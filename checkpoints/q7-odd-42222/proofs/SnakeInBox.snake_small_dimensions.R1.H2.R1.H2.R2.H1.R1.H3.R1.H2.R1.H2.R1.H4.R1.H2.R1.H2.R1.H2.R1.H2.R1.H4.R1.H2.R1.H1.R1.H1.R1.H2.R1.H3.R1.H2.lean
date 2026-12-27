import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2482633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885549120) (lf 57349) (lf 57349)) (lf 11208532131) (lf 5436448837) (lf 8523735087)) (node (node (lf 1946263557) (lf 138553498501216) (lf 1946263557) (lf 1946263557)) (lf 7315218469) (lf 122610110881943) (lf 141304224555201)) (node (lf 7822122132367603810436) (lf 12282290327) (lf 53332690034719) (lf 3342673)) (node (lf 414347110381682700) (lf 565315) (lf 57731273498697) (lf 125354526933016))) (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 15369314469) (lf 1695823) (lf 60480387940400)) (node (lf 2214731789) (lf 11879702699) (lf 6376104027) (lf 3227913)) (node (lf 100615985504407) (lf 2072769) (lf 1843297) (lf 3187075)) (node (lf 10805829783) (lf 97926681115943859833552900) (lf 7047028777) (lf 125354795368476))) (node (node (node (lf 73735) (lf 123158724870216) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 6510223377) (lf 139653413519542)) (node (lf 1812111379) (lf 4362477609) (lf 51133398294557) (lf 3195163)) (node (lf 88520954929289) (lf 69823216705583) (lf 9445746397716005126304) (lf 1597575)) (node (lf 35736342732825) (lf 8486430125394151096454) (lf 15906726059) (lf 138549740404776))) (node (node (node (lf 40133852274697) (lf 16913129596) (lf 40133852274697) (lf 40133852274697)) (lf 128104447402121) (lf 414377900465750036) (lf 17249050861)) (node (lf 10182981046450943836164) (lf 3691405331) (lf 139103322218715) (lf 3293509)) (node (lf 10404224882845128286226) (lf 9371810785588751483038) (lf 129757943210180) (lf 16912449543)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 68726792429645) (lf 105565599039546)))) (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 2751766563) (lf 7315497029) (lf 110621361574202983892762670)) (node (node (lf 253969) (lf 139653278580836) (lf 253969) (lf 253969)) (lf 59376849469452) (lf 123709622509781) (lf 3162371)) (node (lf 47830433718291) (lf 279255615845777434) (lf 69825364451415) (lf 3162463)) (node (lf 1302559) (lf 1614019) (lf 7047274537) (lf 92369446043676))) (node (node (node (lf 2483200005) (lf 15301640259) (lf 2483200005) (lf 2483200005)) (lf 30239321546787) (lf 909391) (lf 1007699)) (node (lf 5435957257) (lf 12819226795) (lf 8255168603) (lf 3211535)) (node (lf 7896026205551489900678) (lf 35738356244535) (lf 53332622934096) (lf 10469212167)) (node (lf 12819095707) (lf 125907571875973) (lf 128108474212521) (lf 100066832859176))) (node (node (node (lf 1122439) (lf 139651399532616) (lf 1122439) (lf 1122439)) (lf 6715398561535624495238) (lf 941365585509941392) (lf 8389615675)) (node (lf 10403111059) (lf 532529) (lf 53332555767837) (lf 3277089)) (node (lf 119307280490633) (lf 96111964126363120197550110) (lf 7181475939) (lf 1105999)) (node (lf 53330676293661) (lf 40136939708425) (lf 7315742821) (lf 12214362166))) (node (node (node (lf 79791760533807327459983364) (lf 123159530176596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1044928033423917192) (lf 121510330671253) (lf 2089087)) (node (lf 10537312403) (lf 1343636) (lf 139103322218709) (lf 3293511)) (node (lf 102815008776339) (lf 4362584112) (lf 1892455) (lf 85772107743256)) (node (lf 123705863905425) (lf 12175328519692063703106) (lf 139104127639781) (lf 12482895930)))) (node (node (node (node (lf 1204359) (lf 139650862661696) (lf 1204359) (lf 1204359)) (lf 6778331173) (lf 14027432133) (lf 1144045712696787118)) (node (lf 1187975) (lf 3288719399) (lf 123709622509721) (lf 3227907)) (node (lf 47832446984211) (lf 549471593488007194) (lf 105785658223678075989245982) (lf 3293535)) (node (lf 6375612447) (lf 55530505183301) (lf 860261) (lf 10469531676))) (node (node (node (lf 10000343173) (lf 16912449603) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 1958095) (lf 679987)) (node (lf 2951695242168969035784) (lf 16040583343) (lf 14967087323) (lf 3326223)) (node (lf 13745439023113) (lf 35738356211759) (lf 123710025212065) (lf 12214255623)) (node (lf 1318945) (lf 8412670172895966150788) (lf 1925227) (lf 13087604776))) (node (node (node (lf 1122313) (lf 14362992726) (lf 1122313) (lf 1122313)) (lf 216195324652584968) (lf 5704933395) (lf 8255266875)) (node (lf 46730922074131) (lf 3288670225) (lf 68725718556749) (lf 3326247)) (node (lf 972861642219094152) (lf 106115691372719) (lf 106993846205060452603936802) (lf 14362001415)) (node (lf 53330676293649) (lf 468418346611163204) (lf 7315742821) (lf 13893025846))) (node (node (node (lf 110512261111941) (lf 139652204838996) (lf 110512261111941) (lf 110512261111941)) (lf 3959808043) (lf 120960574849172) (lf 69827176546366)) (node (lf 10537345173) (lf 30239992635415) (lf 139103053717709) (lf 3244363)) (node (lf 1286173) (lf 4362469408) (lf 495453140528414758) (lf 105563317338136)) (node (lf 8264866511433774596240) (lf 1925325) (lf 138554371817676) (lf 123157785346106)))) (node (node (node (node (lf 1597603) (lf 1597519) (lf 1597603) (lf 1597603)) (lf 11342749859) (lf 15906480325) (lf 7315529777)) (node (lf 1433735) (lf 7449468971) (lf 119311307448473) (lf 3326211)) (node (lf 84023517546408279781031942) (lf 12953542813) (lf 123710025162911) (lf 3342691)) (node (lf 6375596055) (lf 55531042086981) (lf 7047258153) (lf 13892812828))) (node (node (node (lf 11074183301) (lf 13422420040) (lf 11074183301) (lf 11074183301)) (lf 88859811084653856798556166) (lf 6510223437) (lf 2089143)) (node (lf 14027071633) (lf 401455) (lf 53332555817045) (lf 3326229)) (node (lf 17593863946248) (lf 69823350956063) (lf 141302345474209) (lf 12885426183)) (node (lf 35736342749209) (lf 98531217785703672605851654) (lf 8255299691) (lf 117659019165736))) (node (node (node (lf 22541666164741) (lf 15302516836) (lf 22541666164741) (lf 22541666164741)) (lf 468400752277356552) (lf 46734814781461) (lf 8389607532)) (node (lf 46730922074117) (lf 97318457376912) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 17044376608787) (lf 140200686117023) (lf 468429893160960036) (lf 15301640199)) (node (lf 106113677910169) (lf 110514274869385) (lf 893029) (lf 125356540198966))) (node (node (node (lf 6198790635083801870468) (lf 138552827412566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128654538793122) (lf 51682885648454) (lf 1153061708313116862)) (node (lf 14295441557) (lf 30239925518358) (lf 9298154428528259072156) (lf 3178833)) (node (lf 51129505521677) (lf 12953460897) (lf 1071984270166769830) (lf 13892780056)) (node (lf 2885984291) (lf 1925315) (lf 8523735147) (lf 139650460008506))))) (node (node (node (node (node (lf 155653) (lf 13893107776) (lf 155653) (lf 155653)) (lf 11476983971) (lf 6241787981) (lf 69826438324327)) (node (node (lf 5167620109) (lf 139653010145376) (lf 5167620109) (lf 5167620109)) (lf 3288637453) (lf 122609976533143) (lf 141304291885280)) (node (lf 1237015) (lf 104465886920854) (lf 69825498701911) (lf 3178845)) (node (lf 414348759850450956) (lf 581699) (lf 57731273498665) (lf 126454038577176))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 663631) (lf 60480119504944)) (node (lf 5435957261) (lf 11879702695) (lf 6241869907) (lf 3326217)) (node (lf 118208171548823) (lf 2072733) (lf 53332690051105) (lf 3219847)) (node (lf 12819112095) (lf 117111747322053) (lf 128108608659657) (lf 126454307012636))) (node (node (node (lf 188423) (lf 125357748158536) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 101553310987325458780586000) (lf 8523849851)) (node (lf 1812127763) (lf 3288670225) (lf 68725718605853) (lf 3277083)) (node (lf 119307817394327) (lf 69823216705567) (lf 9445746397715736690848) (lf 13422362631)) (node (lf 53328528777241) (lf 8486466157489704943750) (lf 16040943787) (lf 139649252048936))) (node (node (node (lf 40134926016521) (lf 17046683727) (lf 40134926016521) (lf 40134926016521)) (lf 128104447385737) (lf 50583239688212) (lf 17249050845)) (node (lf 86321931657363) (lf 3959840803) (lf 139103053766869) (lf 3342661)) (node (lf 10404368998033204142098) (lf 1581121) (lf 129757943210148) (lf 16912539772)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 8389501029) (lf 12482797626)))) (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (lf 55528088969251) (lf 7315628109) (lf 140203773485231)) (node (node (lf 385041) (lf 138553901154406) (lf 385041) (lf 385041)) (lf 59376446767116) (lf 119311441764553) (lf 3187075)) (node (lf 30238650343447) (lf 549473243359494186) (lf 69825364418591) (lf 3211615)) (node (lf 2214846491) (lf 1630403) (lf 7047274569) (lf 100066027552796))) (node (node (node (lf 4630683653) (lf 15302418532) (lf 4630683653) (lf 4630683653)) (lf 56627600613411) (lf 1712335) (lf 1007667)) (node (lf 3288604689) (lf 16040452267) (lf 6376087579) (lf 3244303)) (node (lf 7896026205551422750854) (lf 35738356244527) (lf 53332622934048) (lf 10470088732)) (node (lf 14966579355) (lf 125908377182341) (lf 128108541542600) (lf 102265856147496))) (node (node (node (lf 1237127) (lf 14227767375) (lf 1237127) (lf 1237127)) (lf 8486285992611741450374) (lf 1008921229322190992) (lf 8523833451)) (node (lf 84672462880915) (lf 401425) (lf 68725987057741) (lf 3326245)) (node (lf 720660063086346376) (lf 96114251522628260181950494) (lf 6778806307) (lf 1695879)) (node (lf 35736342700049) (lf 44535120453641) (lf 8389501035) (lf 13087719478))) (node (node (node (lf 79791760605864921497911300) (lf 125358553464916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1044931881915957384) (lf 120960776315076) (lf 69827243532351)) (node (lf 117108525670547) (lf 1499191) (lf 123709890928797) (lf 3342663)) (node (lf 837756402579759250) (lf 4362584096) (lf 61029808365639) (lf 92369177608216)) (node (lf 123708011454617) (lf 1695949) (lf 139104127590605) (lf 13893058618)))) (node (node (node (node (lf 1335431) (lf 13422362691) (lf 1335431) (lf 1335431)) (lf 55528088969221) (lf 14832771277) (lf 7449976913)) (node (lf 1302673) (lf 4228259887) (lf 119311441666201) (lf 3252619)) (node (lf 47832447049751) (lf 12819325099) (lf 123710025195735) (lf 3318163)) (node (lf 2080595991) (lf 55531042054213) (lf 7047258185) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 16913031292) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 1712209) (lf 67076786634802)) (node (lf 10805715081) (lf 1450033) (lf 14967070875) (lf 3178773)) (node (lf 18143619768329) (lf 35738356211743) (lf 123710025179297) (lf 12214919222)) (node (lf 18144022470681) (lf 1630279) (lf 7449976939) (lf 109962437656616))) (node (node (node (lf 13745036271621) (lf 15033172047) (lf 13745036271621) (lf 13745036271621)) (lf 468400752277372964) (lf 6107619411) (lf 8255135803)) (node (lf 46731190509587) (lf 4362477585) (lf 51132995575837) (lf 3195179)) (node (lf 972865490711134344) (lf 106115691372703) (lf 1876069) (lf 14362402902)) (node (lf 87046200935750735069642768) (lf 468414498119122952) (lf 8389501035) (lf 116560447045686))) (node (node (node (lf 92919001391241) (lf 123159664394326) (lf 92919001391241) (lf 92919001391241)) (lf 3959775267) (lf 990910679573102740) (lf 69827176415294)) (node (lf 117108525703317) (lf 34638307581975) (lf 121510330736797) (lf 3260747)) (node (lf 18143888236565) (lf 12953575601) (lf 468430992672604198) (lf 10201096216)) (node (lf 8265006124671624773776) (lf 1794255) (lf 138554371768524) (lf 125356808634426)))) (node (node (node (node (lf 873787397950718084) (lf 1695939) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130211) (lf 13758931085) (lf 60480388137040)) (node (lf 1433759) (lf 4228243495) (lf 123709622395033) (lf 3350935)) (node (lf 87421443301523) (lf 1532061) (lf 140202833862815) (lf 3285391)) (node (lf 6375858207) (lf 55531042021381) (lf 860233) (lf 116558702215196))) (node (node (node (lf 13221666949) (lf 13893173320) (lf 13221666949) (lf 13221666949)) (lf 96218610196643) (lf 6510223433) (lf 1892567)) (node (lf 7674638256168252833928) (lf 35737416622121) (lf 68725987057755) (lf 3211543)) (node (lf 17593863929864) (lf 34638576148527) (lf 9445746397716005191888) (lf 12886007872)) (node (lf 53328528793625) (lf 98531217821735768159698950) (lf 7449960491) (lf 123156577386536))) (node (node (node (lf 40133852209157) (lf 15435874383) (lf 40133852209157) (lf 40133852209157)) (lf 92919941079177) (lf 50583239802948) (lf 8389607516)) (node (lf 46731190509573) (lf 105564995960976) (lf 105181121531399715726917660) (lf 3178821)) (node (lf 32437673631771) (lf 105015911309487) (lf 486445941139210276) (lf 15301927012)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 8389501005) (lf 126456051843126))) (node (node (node (lf 7379382255801213173892) (lf 139652339056726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128655344124075) (lf 51682885648406) (lf 141304359002337)) (node (lf 10537312389) (lf 34088551759894) (lf 1826911) (lf 3211601)) (node (lf 144131132739452940) (lf 17248559281) (lf 1908841) (lf 116558433779736)) (node (lf 2886000675) (lf 1925339) (lf 7449960495) (lf 12885450816))))) (node (node (node (node (node (lf 286725) (lf 116561118134336) (lf 286725) (lf 286725)) (lf 93469629776035) (lf 7315529805) (lf 69826438324271)) (node (node (lf 9887797112474236461060) (lf 126459138850916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26391097933836) (lf 14430036119) (lf 141304291885248)) (node (lf 17044108140563) (lf 1531963) (lf 53332690001951) (lf 3244381)) (node (lf 10805813403) (lf 680003) (lf 860263) (lf 138548666662936))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 15369281669) (lf 647239) (lf 59380607877168)) (node (lf 2214731785) (lf 12819243183) (lf 8255152219) (lf 3326221)) (node (lf 118209782161559) (lf 138551351525532) (lf 53332689952801) (lf 10200743943)) (node (lf 14966595743) (lf 125907840344261) (lf 128108608659625) (lf 138548935098396))) (node (node (node (lf 319495) (lf 126457259802696) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 123709085556937) (lf 8389615723)) (node (lf 3422740499) (lf 401449) (lf 53332555767885) (lf 3326235)) (node (lf 119307280507017) (lf 69823216672815) (lf 9445746396616225063072) (lf 13422878792)) (node (lf 35736342732817) (lf 1646665) (lf 130857723322538) (lf 102266795671606))) (node (node (node (lf 40134926082057) (lf 17047347326) (lf 40134926082057) (lf 40134926082057)) (lf 792726454291169416) (lf 121510599237829) (lf 16980484317)) (node (lf 10268876947) (lf 3959840787) (lf 121510733455517) (lf 3211591)) (node (lf 10404369013426501148690) (lf 35738356162593) (lf 127558718357668) (lf 17046683655)) (node (lf 123708011454621) (lf 745549) (lf 7315693645) (lf 13087752250)))) (node (node (node (node (lf 1335429) (lf 126456722931776) (lf 1335429) (lf 1335429)) (lf 6778298403) (lf 6241755149) (lf 140203773452463)) (node (node (lf 385055) (lf 139653412798566) (lf 385055) (lf 385055)) (lf 59376849420300) (lf 119311441764505) (lf 3195139)) (node (lf 47830836387863) (lf 549473243359494170) (lf 105784551419033653416149022) (lf 3244383)) (node (lf 2214846487) (lf 1613893) (lf 7047274537) (lf 102265050841116))) (node (node (node (lf 4630814725) (lf 15435874371) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 1695943) (lf 811091)) (node (lf 5436088337) (lf 12819226791) (lf 6107586587) (lf 3260687)) (node (lf 1253401) (lf 35738356244511) (lf 53332622835744) (lf 11274616839)) (node (lf 12819095703) (lf 7822338331541218279556) (lf 128108541542568) (lf 105564391079976))) (node (node (node (lf 1368199) (lf 14228774996) (lf 1368199) (lf 1368199)) (lf 8486322024707295297670) (lf 5839167571) (lf 8523833435)) (node (lf 1220629) (lf 35737416572945) (lf 53332555702301) (lf 3227943)) (node (lf 7969714099905612644488) (lf 106115691405495) (lf 7181492323) (lf 14227767303)) (node (lf 53328528744465) (lf 57729796874309) (lf 893035) (lf 109963377180726))) (node (node (node (lf 92919001325701) (lf 126458065109076) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915941000) (lf 120960776315028) (lf 69826438225983)) (node (lf 14295408787) (lf 34638307680295) (lf 139103322218701) (lf 3162443)) (node (lf 981871590655615122) (lf 35738289045536) (lf 61029808136231) (lf 100065759117336)) (node (lf 123708011454609) (lf 1679555) (lf 138554371817700) (lf 116560715481146)))) (node (node (node (node (lf 1335443) (lf 13423370312) (lf 1335443) (lf 1335443)) (lf 6778298373) (lf 15906513101) (lf 7449976881)) (node (lf 1433745) (lf 7449485359) (lf 123709622493385) (lf 3260675)) (node (lf 84022336846697872777953286) (lf 104466155389082) (lf 140202833862875) (lf 3342687)) (node (lf 6375596059) (lf 46734143692805) (lf 7047258153) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 17046683715) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 53331750395977) (lf 2089191)) (node (lf 11879456905) (lf 3288719401) (lf 122060556427418) (lf 3195157)) (node (lf 17593863946260) (lf 69823350956087) (lf 123710025113761) (lf 12482723847)) (node (lf 35736342749213) (lf 56630687899719) (lf 7315742763) (lf 13892911144))) (node (node (node (lf 22541129293829) (lf 15034081376) (lf 22541129293829) (lf 22541129293829)) (lf 468396903785332744) (lf 5839151123) (lf 2072701)) (node (lf 15944596496389) (lf 106114751783081) (lf 68725718556701) (lf 3309867)) (node (lf 972865490711117960) (lf 140200686117047) (lf 486445941139456068) (lf 15033171975)) (node (lf 87046201075363972919820304) (lf 468418346611163144) (lf 8389501029) (lf 117659958689846))) (node (node (node (lf 110511187435657) (lf 125358687682646) (lf 110511187435657) (lf 110511187435657)) (lf 7181131819) (lf 1761367) (lf 69826371108926)) (node (lf 10268876933) (lf 34088551858214) (lf 139103053717661) (lf 3293515)) (node (lf 51129505521691) (lf 17248559295) (lf 495453140528185382) (lf 13087473688)) (node (lf 1335331) (lf 1925327) (lf 1957999) (lf 126456320278586)))) (node (node (node (node (lf 1089541) (lf 14227767363) (lf 1089541) (lf 1089541)) (lf 15369281699) (lf 15906611405) (lf 60480388137008)) (node (lf 927837191354318982) (lf 7449468967) (lf 1008925627905638600) (lf 3178761)) (node (lf 100615582834835) (lf 2072763) (lf 9371954918371161129118) (lf 3309935)) (node (lf 3468267126628559306774) (lf 97926090784102505085681668) (lf 860201) (lf 117658213859356))) (node (node (node (lf 13221798021) (lf 116561655005256) (lf 13221798021) (lf 13221798021)) (lf 100616656707747) (lf 53331750363153) (lf 1892535)) (node (lf 1204243) (lf 3288719401) (lf 53332555816989) (lf 3227927)) (node (lf 84122774184073) (lf 34638576148511) (lf 8302034753247350751392) (lf 1597447)) (node (lf 53330676293663) (lf 127008023060679) (lf 4501501009324950700074) (lf 125355600674856))) (node (node (node (lf 40134925950981) (lf 15436734566) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824393) (lf 50583239802900) (lf 68727664902236)) (node (lf 10182728842672787832836) (lf 3959873587) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 32437539397651) (lf 105015911309471) (lf 130307766132933) (lf 15435874311)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 1024109) (lf 138550679928886))) (node (node (node (lf 7379454313395251101828) (lf 125359358771296) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288686629) (lf 47834259308566) (lf 141304359002305)) (node (lf 14295474325) (lf 279253416822489110) (lf 53332690034775) (lf 3244369)) (node (lf 414348759850500116) (lf 1153027620231053472) (lf 7047274597) (lf 117657945423896)) (node (lf 6644097059) (lf 1053962173398220994) (lf 8523735143) (lf 13087801408))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117660629778496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 6241755205) (lf 69826438291503)) (node (node (lf 112160656171140) (lf 138553766936676) (lf 112160656171140) (lf 112160656171140)) (lf 59376849469476) (lf 999917878962077846) (lf 141304291655872)) (node (lf 30238247673875) (lf 67624193450011) (lf 69825498701855) (lf 3277149)) (node (lf 14832378013) (lf 811075) (lf 7047274569) (lf 139648178307096))) (node (node (node (lf 2483134469) (lf 15033983072) (lf 2483134469) (lf 2483134469)) (lf 1368103) (lf 778319) (lf 1007715)) (node (lf 3288473609) (lf 16040468655) (lf 6241869851) (lf 3162383)) (node (lf 6715326495144419672198) (lf 1564735) (lf 53332555735073) (lf 10201653272)) (node (lf 10671579287) (lf 125908377215173) (lf 128108608430249) (lf 139648446742556))) (node (node (node (lf 581639) (lf 138551887888456) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 123709085524113) (lf 8389615707)) (node (lf 10134659219) (lf 4362477585) (lf 68725987057749) (lf 3178785)) (node (lf 88520954912905) (lf 69823216672799) (lf 6913040483) (lf 1695751)) (node (lf 53328528777233) (lf 44535120453701) (lf 1941613) (lf 105565330604086))) (node (node (node (lf 79790579942186610048679940) (lf 117661971955796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1044931881915957412) (lf 119311307415701) (lf 140754468831452)) (node (lf 117108257235091) (lf 1351829) (lf 123709890928845) (lf 3227975)) (node (lf 102814874558611) (lf 35738289045536) (lf 129757741613220) (lf 17046757502)) (node (lf 106113677861009) (lf 876621) (lf 8389501005) (lf 109963645616186)))) (node (node (node (node (lf 1597573) (lf 138551351017536) (lf 1597573) (lf 1597573)) (lf 2751766533) (lf 3984911095072614285324) (lf 1076488969238724782)) (node (node (lf 9961593105864873607174) (lf 139654889193596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 123709622509769) (lf 3219847)) (node (lf 47832447000599) (lf 549473243359428634) (lf 105785658228184424664121374) (lf 3277151)) (node (lf 4228128799) (lf 46734412161093) (lf 57731273269289) (lf 105563585773596))) (node (node (node (lf 2508919334607006007301) (lf 15436636262) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 56628003282983) (lf 1827023) (lf 811059)) (node (lf 5436219409) (lf 16040452263) (lf 4501428942933745877018) (lf 3293455)) (node (lf 18143619768341) (lf 69823350956091) (lf 53332488618016) (lf 11275395112)) (node (lf 14966579351) (lf 8412634141899923931268) (lf 128108541313192) (lf 11274838056))) (node (node (node (lf 1630343) (lf 14362001487) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 6107603027) (lf 8523833403)) (node (lf 15944596496403) (lf 4362477609) (lf 68725987057693) (lf 3309863)) (node (lf 972865490711134356) (lf 140200686117051) (lf 6913024035) (lf 14228185172)) (node (lf 53330676293657) (lf 44535120437257) (lf 68726792478821) (lf 12214460470))) (node (node (node (lf 110511187370117) (lf 138552693194836) (lf 110511187370117) (lf 110511187370117)) (lf 1400875) (lf 118761551593620) (lf 69827176546398)) (node (lf 86321931657349) (lf 34638307680279) (lf 139103322218653) (lf 3195211)) (node (lf 981886983952629915) (lf 35738289045536) (lf 495453140528414790) (lf 102264782405656)) (node (lf 7084274890716363292816) (lf 1794253) (lf 130307833233612) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 1695811) (lf 1597587) (lf 1597587)) (lf 10773348921001831055364) (lf 14832738501) (lf 7449747505)) (node (lf 1302663) (lf 4228243499) (lf 123709622493337) (lf 3285391)) (node (lf 84023517438318590189256710) (lf 1581243) (lf 140202833862871) (lf 3195235)) (node (lf 4228112407) (lf 55530236715013) (lf 7047258185) (lf 10469629980))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (lf 88858040197222780681601030) (lf 5436448841) (lf 2089175)) (node (lf 14026940553) (lf 4362477615) (lf 1810525) (lf 3277077)) (node (lf 13745371906056) (lf 69823350956079) (lf 123709890896033) (lf 12483354682)) (node (lf 53328528793629) (lf 98530627489893313900199942) (lf 7449960547) (lf 116559507521576))) (node (node (node (lf 40133315338245) (lf 15301640271) (lf 40133315338245) (lf 40133315338245)) (lf 468400752277372936) (lf 1744981) (lf 68727664902236)) (node (lf 46731190542357) (lf 106114751733905) (lf 68725718491165) (lf 3277119)) (node (lf 1269787) (lf 140200686117039) (lf 486445941139456036) (lf 15033491552)) (node (lf 88521357631641) (lf 468418346611146760) (lf 7315693645) (lf 123157516910646))) (node (node (node (lf 110512261243017) (lf 126458199326806) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318601250) (lf 52232641372183) (lf 17114587327)) (node (lf 117108257235077) (lf 34088551858198) (lf 9298167940976811278492) (lf 3342667)) (node (lf 18143888187405) (lf 141300197744817) (lf 15503777959) (lf 109961363914776)) (node (lf 2617548835) (lf 1794243) (lf 7449960551) (lf 138550948364346)))) (node (node (node (node (lf 872488965) (lf 14228676692) (lf 872488965) (lf 872488965)) (lf 11342749829) (lf 14832738445) (lf 495455339618631728)) (node (lf 1187857) (lf 7449600047) (lf 1008925627905540248) (lf 3211529)) (node (lf 118207768879251) (lf 1581213) (lf 9371950412022486253726) (lf 3252619)) (node (lf 10805829787) (lf 97926681079912863791333380) (lf 7047028777) (lf 123155772080156))) (node (node (node (lf 1105927) (lf 117661166649416) (lf 1105927) (lf 1105927)) (lf 127004935774371) (lf 5436416017) (lf 1761463)) (node (lf 1543675923) (lf 4362477615) (lf 68725718605909) (lf 3277079)) (node (lf 119307280507029) (lf 69823216705591) (lf 9445746397716005191840) (lf 1105987)) (node (lf 18143888220177) (lf 7896134315035445444742) (lf 16040960235) (lf 126455112319016))) (node (node (node (lf 22541666230281) (lf 16912449615) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289447) (lf 46734747664404) (lf 8389492828)) (node (lf 10182981044251920580612) (lf 3691405347) (lf 123709890978005) (lf 3227973)) (node (lf 50031738724379) (lf 140200551866543) (lf 130307497435301) (lf 15436144742)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 893005) (lf 139650191573046))) (node (node (node (lf 1946296333) (lf 126458870415456) (lf 1946296333) (lf 1946296333)) (lf 7315267627) (lf 51682885550102) (lf 141304358772929)) (node (lf 14295408773) (lf 105015642742935) (lf 69825498701915) (lf 3293521)) (node (lf 414348759850500108) (lf 1597507) (lf 7047274597) (lf 123155503644696)) (node (lf 3615787041520735256611) (lf 1679437) (lf 7449927727) (lf 109964048269376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11aa448c2c906d1 0x13f42954893874e 0x13342974895897a 0x18c417b48978872) (w 0x1414199889988f6 0x17fc2b8489b8226 0x43c23e489d846a 0x228631782f4913f)) (q (w 0x6a451c2310ae2 0x87c00d43f987f2 0x192432c48a58432 0x1a4438f86f0914f) (w 0x1a42454c00707d2 0x1aa2348c0070d26 0x1c047868d0e46 0x22ae0e7836a8d27))) (q (q (w 0xda2456c38d08bd 0x22be185865904fe 0x1ac2458c4cf0a55 0x1bac34dc08f0d36) (w 0x15c431782f88d63 0x1a9c390869c9167 0x27245ac08f00d6 0x7a404e48b783b2)) (q (w 0x22ee20c83ac9173 0x158a45ec4d50cb5 0x3e407a85651176 0x39c23648bb902a) (w 0x23062e38658917f 0x19ba461c2310ae1 0x7041b848c589f6 0x14aa464c2c1118f)))) (q (q (q (w 0x32409348cb8a06 0x72429540c9834e 0x11b20d3c4c9024f 0x1c8c37748cd89d6) (w 0x23c1f486a9119f 0x234e19f867291a3 0x23562d4822104d1 0x235e07c849902a1)) (q (w 0x23663d681eb0f75 0x236e24d81eb02a5 0x237640581eb10f9 0x237446fc49b02a5) (w 0x236446f48dd90fa 0x237446a88d98f76 0x238633d880891bf 0x1f963f287370035))) (q (q (w 0x272471c5d90519 0x210a472c74f109a 0x207c00d48e78442 0x1b4e39186d2903f) (w 0x156a474c8d71009 0x32a475c5d90b22 0x1c8c36048ed81da 0x23c6264846291df)) (q (w 0xec2479c44d08bd 0x23d61f183e10822 0x235c46e88f110d5 0x158c2e3828c91bb) (w 0xa3247bc5a90442 0x23ac46e48f98bc6 0x9400f805111ee 0x40c05380230042))))) (q (q (q (q (w 0x23ae16a809c91bb 0x210c47388bb05d1 0x22ee190884711f2 0x22ec2bd85dd0c49) (w 0x22ee3ff8321108e 0x15c011801f11ba 0xf8a46ec0a9014e 0xc0a473c42b085a)) (q (w 0x112c1ee48f786a2 0xe241c583ed1036 0x23ee11e83028897 0xf8247bc24111ed) (w 0x156247ec3890716 0x99247fc5470afe 0xe9c2b24901847a 0x1e142ee828c9207))) (q (q (w 0xb9c06549058642 0x24143b84907914a 0x8c00f88dd120b 0x196a46ec0a700a6) (w 0x23cc43949098c92 0x29c05283709217 0x243e2f18658921b 0xca41b349118c86)) (q (w 0x241e48382e886cf 0x243446e491381f2 0x10b41d883dc91bb 0x21a248ac3eb0856) (w 0x242e24d84931216 0x245e20c84170ccd 0x24662e384b70ccd 0x235c46c88f10f6d)))) (q (q (q (w 0x840128051121a 0x1dac02b87b30206 0x237602a805311ba 0x118248dc21b04d1) (w 0x1b040b184ad094e 0x23cc08b86bb0d1e 0x8401280030002 0x646e80530112)) (q (w 0x1a3e3c788db0f3d 0x1e5446b80010f35 0x14402b810311ba 0x41b888e88d83) (w 0x52c0f080a5014e 0x40c02886c101e2 0x2476193836c8d83 0x1d1448980011079))) (q (q (w 0x40c02b86c1102a 0x3f448346c182ae 0x1d14000877a8e8b 0x23743b487270eea) (w 0x14c360810302ae 0xa342da82768003 0x178c32f46c1850a 0x1eb40f0814a8e8b)) (q (w 0x1e243b5890d01e2 0x14c02888dd0002 0xc0a000c10300aa 0xc0a1adc24106b6) (w 0x140c33948158482 0x239c2d4891491bb 0x3cc27a846c91cf 0x245626384629227)))))) (q (q (q (q (q (w 0x112a48fc33f1021 0x1e82225c7fd11b6 0x238e11d88d511c6 0xba240dc81b11cd) (w 0x5ec34748e78442 0x8ec46f468f8a42 0x764440809d11f2 0x206c0a988090642)) (q (w 0x544072801b11ae 0x238c45b48df8896 0x6c46f88f10f1e 0x54c0a8881b01ca) (w 0x1e92225c8d70896 0x23c43c789150642 0x235c347844b1216 0x112c0bd879a8897))) (q (q (w 0x236c3ab444b91ae 0x1cac39d874f11e2 0x112e45d88d70896 0x2454347c323101d) (w 0x78c3ff88e91012 0x112c078814b03c2 0x7c028801d121a 0x27c0118021004a)) (q (w 0x29c052805500ae 0x112e00081030152 0x32a377c6ef07d1 0x17f430d416782ce) (w 0x29c48689049037 0x14c225801f0046 0x22de1d385608897 0x4225817b0f11)))) (q (q (q (w 0x7c0108055014a 0xdc446c40018646 0x1f0446b87b7122a 0x112c3d9876b0002) (w 0x8401280510206 0x29402a805700a6 0xcfc17b4001814e 0x14e3158672803f)) (q (w 0x11ea02bc64f0615 0x12cc28e444b889a 0x16dc2aa41ab8356 0x6a40b544b38b66) (w 0x236632186589177 0xb4c46dc4410c49 0x238e391868c91bf 0x19d2474c5470aad))) (q (q (w 0xfa247cc5fd0a06 0x158a345c68b0dda 0xcd41b446ed8436 0x88c1d58564920b) (w 0xe9c2d185649217 0x88e1118268921b 0x2456356871b0dad 0xdf2490c08f0696)) (q (w 0x11c2491c1e705ae 0x8c4129492589c6 0x189c32c49278b06 0x11417c49298aae) (w 0x1694133492b8086 0x24be2ee88a6925b 0x22e2498c23105e9 0x169437648b983b6))))) (q (q (q (q (w 0x24ce31385568ddb 0x2d404e465d8cba 0x22941348267054a 0x24de1d48564926b) (w 0xbd249cc065026d 0x1bca49dc22d0676 0x1c1c34bc3e90d2e 0x24f610782588de7)) (q (w 0x158a0a0c14104c9 0x19409d493f8b4a 0x250e16483709283 0x23ca4a2c39308c5) (w 0x18b422f49478726 0x17642ab49498ab2 0x13244a2494b8a8e 0x25360288258928b))) (q (q (w 0x253e1c985930ab5 0x15524a8c5230269 0x7041b549538a8e 0x1e1c4abc32912ab) (w 0x1bc637883e892b3 0x22424adc1a902dd 0x10ec297495d8652 0xb74194893092bf)) (q (w 0xd9e164836692c3 0xb041b849638fbe 0x259e160825892cb 0x11724b4c32906d1) (w 0x25b643d896b889a 0xdc24b7c57f1295 0xa8413d49718392 0x25d60e0894292e7)))) (q (q (q (w 0x20444bbc3230f4e 0x1a9a4bcc7870642 0x25ee04786f90e42 0x20424bec2c112e1) (w 0x151c2b7497f8642 0x260e16489709303 0x4d2354c6a9011d 0x261e0e18985821e)) (q (w 0x15ca4c4c1c30a5d 0x43c17b498b876a 0x254e1c98952931b 0x263e08581070d25) (w 0x11724c8c62908b9 0x153c4544993898e 0x1dc1f049958a9a 0x266601982e8932f))) (q (q (w 0x1e2131c26305d1 0x1d9c05982631332 0x266e066813a84c7 0x6c4028878704c6) (w 0x1444cd878684c7 0x96c174499b8362 0x2740d1899d8606 0x268605988f7133f)) (q (w 0x7bc49a81850195 0x267c04d88150482 0x229240ac0b31342 0x67c48349358196) (w 0xba40c28934920f 0x40c48381ef126b 0x7be3b380b3106e 0x21c40b784df08d9))))))) (q (q (q (q (q (q (w 0x7c406b848f0196 0x24d418b88a50f4e 0x21ec48381ef05d2 0x219440a87df021e) (w 0x2cc3c38767106e 0x1e409d81390206 0x1443c3876700f6 0x266c13180b30362)) (q (w 0x7c6324890e83df 0x7ba131c1b11285 0xf520f7c99b1332 0x138c25a4815887a) (w 0x220c4be8810914b 0x22e40ec87c30f4e 0x21940f7807703ae 0x11b245cc09b0ece))) (q (q (w 0x9e418a49078916 0x1bde37b83e884f3 0x196a49ac1db03dd 0x266e3248999899e) (w 0x1f0a4cfc1d903dd 0x1fe24d0c06d12fa 0x96c18e830312c6 0x96e447881105d2)) (q (w 0x191421a843d11a1 0x196c29782930c8e 0x96c267837106d6 0x75c3d389a100fa) (w 0x267c40881ef028e 0x218c3b389351106 0x2cc0d88765106a 0x21240d181a10312)))) (q (q (q (w 0x1c7c35041479172 0x7be38f86de8313 0x96e3908689000d 0x11e2344c6430ce5) (w 0x272350c45309fa 0x190c32d46df8e6e 0x88e03882228e6f 0x116a45cc44d08f9)) (q (w 0x258e32d89358c52 0x23aa05dc0730175 0x163442248eb85ae 0x162c3df48458f66) (w 0x272422c8450b42 0x52a1a8c35306a2 0x11642ac4353823a 0x113422d44598c5a))) (q (q (w 0x268608182f8933f 0xec227cc17109f1 0x140c3f743b18712 0x1ab24d1c7f10ff2) (w 0x245404746ad8e36 0x2696081814e922b 0x269e217842b0a85 0x1b1e35387210d8d)) (q (w 0x121a4d4c0cd0299 0x23a4d5c75309f6 0x142446846c78d8e 0xd3c33c49ad8a16) (w 0x26c63218656935f 0x1b7a4d9c07702a9 0x1b6438c46df8fd6 0x1c6600385510d32))))) (q (q (q (q (w 0x26d6081822705f1 0x9524dbc4c70cad 0xe4c1e949b98462 0x1a3634680069377) (w 0x233e1f488cf0e15 0xd224dec10f05f1 0x238c35d4349922a 0x1ab404748e3800e)) (q (w 0x24561de89968d5b 0x265e226810f08f5 0x15c24dfc9910cb5 0x270e2fe89c18a8e) (w 0x6aa064c04b0191 0xe2c1e041ab885e 0xefe1c583be8783 0x147a1e1c38b0785))) (q (q (w 0x10c4308451f885e 0xebe1c483ae8c23 0x93228ec42f0a39 0x134124424d809a) (w 0x183e218860e8493 0x4a2125c04d0495 0x12c09541298096 0x112621584488257)) (q (w 0x1e203dc04900f5 0x12403e40798092 0xeb61c483ac80fb 0x46208bc043022d) (w 0x108c22141198086 0xede02383b68887 0xeea1dcc0470771 0x10403343bb808e)))) (q (q (q (w 0x1a6020806880cf 0xe72035c04100d5 0xe041d0439d8702 0x143e213850e8743) (w 0x1442286c4270a19 0x10a43044511884e 0xe7e1c0839e8c13 0x8e22a8c3870aa1)) (q (w 0x10c08a4239808a 0x8de0228236822b 0x7a46ac07711a9 0x15fc474401f85ba) (w 0x22d602088b491d3 0x265247ac8fd11e9 0x10c4c748fd870e 0x1a6634c8006931f))) (q (q (w 0x23a003c695000d 0x1a9c04746958d56 0x23e357808e8d4f 0x15421f4c6f507d1) (w 0x1c8438445518e2e 0x1a9e39086a68d57 0x1b72357c7230d69 0x1c8c34646b58e46)) (q (w 0x1b7639186ee8d1b 0x1b9a2a8c7230aa1 0x1c7c35e46e78e3e 0x1b3638f86cc8d7b) (w 0x1ba2003c71b000d 0x1c4c38846e98e26 0x1bd638986fe8ddf 0x23a370c7130dc1)))))) (q (q (q (q (q (w 0x1c4c1f4408f8e26 0x1a8e36c86a287d3 0x1ae2352c6d90d49 0x1b6436246b98db2) (w 0x1b2e36c86ca8d8b 0x1a62368c6d90da1 0xe2400d46998db2 0xfb61f6801a8713)) (q (w 0x6a1bfc37f0035 0xfdc00d438b8716 0x1b6639e801a87ef 0x6a37fc8190035) (w 0x20dc00d47098f62 0x1c4e415801a8e23 0x6a38bc7930035 0x208c00d471b905e))) (q (q (w 0x1c863fe801a8e3f 0x6a391c7cb0035 0x20cc00d473d8eea 0x6e413801a8eeb) (w 0xff200bc01707f9 0x641fe400f801e 0xff63a083fc8033 0xee21dbc383076d)) (q (w 0xe0c1dd43b98706 0xede21283b68777 0xeea1dcc4250771 0x10b41e043bb884a) (w 0xefe21683be8783 0xdfa1e1c42d0785 0x13c1c5437f8e7e 0x1b6601f86d88717)))) (q (q (q (w 0xff237fc7490dfd 0x1cbc38443fd8e96 0x1c463b387108e13 0x1c5a389c75b0e25) (w 0x1d7c38d47178e56 0x1c7e3a9871e8e37 0x1c82395c74f103d 0x1ccc39147218e76)) (q (w 0x1cf6393873c8e47 0x6a3a0c7630ee9 0xe24238401b8eae 0x1d3e00b872a8e97) (w 0x130c26b86450de1 0x32a3adc65f0cb2 0x18ca0b4c11b02d2 0x1524319475f8a96))) (q (q (w 0x121c31d83c08eeb 0xd6c039809c8783 0x39c08e81690296 0xafc2e588d08f27) (w 0x1f2e2ec86248f63 0x15942b184190759 0x206616486248ffb 0xeee21286b10775)) (q (w 0x207e114820904a9 0x1a4a411c2c50c49 0x1c3c286482784e2 0x174107802e9057) (w 0x20be06d8081072a 0x1c5a3a7c0190e9d 0x1f92419c019002e 0xda241bc019002e))))) (q (q (q (q (w 0x10e446849958582 0x271e2ec894e938b 0x6400b800f0e41 0x272e16882589393) (w 0x7fe139854f03fd 0x2736032859f04b1 0x73602f81cd0275 0x273e27f850711a1)) (q (w 0x15ca41bc00f106d 0x1b9c1dc49d18a8e 0x17f433849d38d2a 0x13240e4852e93ab) (w 0x10f421a89ce93af 0x276e197836893b3 0x277625c84c50ded 0x27524efc8dd0fa9))) (q (q (w 0x193c46e49e18c9e 0x2796264845c93c7 0x7043cf49e781ae 0x16fc30749e9839e) (w 0x27b6108855693d7 0x27be327832f11b9 0x27c619b83390d29 0x27ce0218041026d)) (q (w 0x279a419c00f1065 0x200c4e449f5889a 0x27de19789549393 0x4ea3a7c00f0e9d) (w 0x13ec25a49f980a2 0x168c2b049fb82ae 0xd0c33949fd874a 0x113c25c845c93ff)))) (q (q (q (w 0x17242a485569403 0x110c37a86ce9407 0x28162fe866e8deb 0x1bc2503c32f13c1) (w 0xe6436e4a098bae 0x19c2505ca030ab6 0x193c1a08a0d8c02 0x28461048258941f)) (q (w 0x284e327850713fd 0x28561c283870c65 0x285e21484270cdd 0x19ca0eac6c703a9) (w 0xe7a50cc18f0322 0x114422e845f080e 0x1a9c35486db0d1a 0x193c0cc89fe9437))) (q (q (w 0x1144471811893ff 0x13fc2574119889a 0x1172471c44f0972 0x4d250ec44f0942) (w 0x287e3278a1913fe 0x288615d832b06d1 0x288e0dc832d06d5 0x28961c2838108bd)) (q (w 0x57c2608a1d095d 0x101c26d44af889e 0x143422688f308ba 0x1a9c35687030e1e) (w 0x101c22f44db943a 0xb1430e470388ba 0x10e42628528944f 0x28ae16282569453)))))))) (q (q (q (q (q (q (q (w 0x28b602c802d04b1 0x1872517c21104a5 0x73c4b24a318bb2 0x108c213852c9467) (w 0xb8c3af839e946b 0x1a2c34c86db146f 0x8445014a398dee 0x100c20084629477)) (q (w 0x108c2148622947b 0x23864708810947f 0x290633e86811105 0xc84521c3230f1d) (w 0x10c0208138948b 0x29262a78572948f 0x285650a82dd0f91 0x1bc2525c32f1329))) (q (q (w 0x1a3434886a90bf6 0x3a407d873c8bf7 0x94c0118256949b 0x293e0e4836a8047) (w 0x14ba528c3210ee1 0x65c09a4a53838e 0x82e105855694ab 0x1aa252bc3210fc1)) (q (w 0xdc252cc347068a 0x6fc09d4a5b839e 0x21343a74a5d80be 0xc8452588048e9f) (w 0x3c00b874094bf 0x110a530c8610032 0x189414e897b92f6 0x41409a4a638c3a)))) (q (q (q (w 0x175c36e410581a2 0xbda2ebca031416 0x8bc2b84a0b867a 0x299e0dc836a94cb) (w 0x94a534c1cb0d29 0x24f2535c2090452 0xb4c1b8493d80b2 0x29be2fb856e94db)) (q (w 0x250a538c32f1121 0x3344564a73839e 0x27cc51288d094eb 0x29de2ee865893e7) (w 0x186a105c54b0415 0x1cc253cc4230852 0x28b41cf492b9256 0xe141c0845a945b))) (q (q (w 0x108c213852894f7 0x29fe056862494fb 0x1344540c5db0cad 0x1bce37984d89507) (w 0xf4a542c5f90ce1 0x72c1b84a8780ca 0x2342545c2cd1513 0x2342546c755104a)) (q (w 0x19c2547c765106a 0x113c22d46058c0a 0x2a4e19f86709523 0x25261cd82131291) (w 0x2a5615d833706d1 0x234254bc2e10c65 0x283636e8a59141a 0x234254cc2f304ad))))) (q (q (q (q (w 0x1a4254dc7290f22 0x15ca54ec6f10a96 0x42c5054a9f8c5a 0xb7449d4a0b85ba) (w 0x2a862a485549277 0xc32551c18d026d 0x192445e418b8316 0xa7414a8252954b)) (q (w 0xb942288632954f 0x1d7e171875e9553 0x3a607d80e90e55 0x3ee196818b06d5) (w 0x62e0c681990a55 0x2a32555c4d5137d 0x131c32d4a8d90a6 0x2abe26a8736955b))) (q (q (w 0xcee19e833b0d29 0x2ac616e833f1261 0x1bda2dbc5b70c65 0xc342da81630d8a) (w 0x18b422d41638616 0x178c4f646c58aaa 0x28041c788d09567 0x140c3374ab588c6)) (q (w 0x2ae618f878c956f 0x1a7a55dc10f05f5 0x1a3255ec39d0d6a 0x249a55fc2df05c2) (w 0x1a4a493c211058a 0x22a2560c10d0212 0x19c2561c45308aa 0x35409d4ac58c56)))) (q (q (q (w 0xec1d74ac780b2 0x1ac41db4ac988da 0x1ac62b8856f045e 0x2b2e1db86e70de1) (w 0x1fda566c61307a1 0x1b941db4acf8c9e 0x45a569c68d15a3 0xbd400381970d7e)) (q (w 0x6f41b54ad585f2 0x1f7256cc33315af 0x11ba56dc7c50c92 0x13ec1e04add8932) (w 0x22744c74adf8206 0x2b8e0e7836e95c3 0x167e21d859f0c45 0x11ea572c3b50add))) (q (q (w 0x2b9e087898d0c62 0x19ba4e2c4411389 0x18b42b74ae98c9a 0x144159826495d7) (w 0x2bbe081848695db 0x273a578c64d11a1 0x17f44ea86750c96 0x95c028815295e7)) (q (w 0x17262e48a0895eb 0x2bc2504c44d08f1 0x3e42364af18c96 0x554063812a95ef) (w 0x2754313856e95f3 0x2bf621d852c95f7 0x15942b185eb0759 0x24760d8891c95ff)))))) (q (q (q (q (q (w 0xba2580c38d0aa9 0x14144904b0381f2 0x189c32b4b058a06 0x2c26066846c960f) (w 0x26024e1c57d1385 0xf524c0c57d0bfa 0x452585c587076a 0xcdc4ea4b0d817e)) (q (w 0x2c461138574961f 0x206a589c1c31161 0x9a258ac43b0b0e 0x234201cc0310072) (w 0x196258bc6010bf2 0x1ec44688b198c8a 0x172c58c4b1b857e 0x2c662848a048b97))) (q (q (w 0x234258ec6270aa9 0xdc258fc50509fa 0x2682590c2cd03a2 0x7444684b23957e) (w 0xdc456c8331164b 0x148c32d4b2786d2 0x2cae323865a9653 0x10044684b2d8976)) (q (w 0x2cc621f88d0965f 0x1a3254cca990271 0x4dc599c0d101b2 0x233607e88cc966b) (w 0x2cde08783b51171 0x1aa259cc63108f9 0x18c417c4b3b957e 0x2cf608783b508fa)))) (q (q (q (w 0x8a611682290d25 0x1a4e25d84cb0db9 0x1ec259fc70b0a1d 0x6c41be47b18bb6) (w 0x197c32387b09683 0x132c58d47b18cb6 0x1ec619987b10976 0x14b25a1ca9f08f1)) (q (w 0x19625a2c0a9014a 0x2a43124b47963a 0x6840a84b49814e 0x1b6c1ce41a182aa) (w 0x13fc2944b4b84b6 0x130c5954b4d897a 0x2d3e2fe85709657 0x14a254ec5491539))) (q (q (w 0x13fc2954b518876 0x18b42aa44bd897a 0x173c32c4b5388be 0x264432b45cf8c8a) (w 0x264c3148aac96ab 0x92431e824a9327 0x2d5e19a86728493 0x140c2b786270cdd)) (q (w 0x1e644194b59876a 0x2d6e32189989067 0x2d7613380b504d1 0xc60a7803102a5) (w 0x11861c2838108c1 0xbf616e833f05f9 0x296435485070ce5 0x2d862ea88e896bf))))) (q (q (q (q (w 0x11b423580ed0711 0x2d9619f89e096c7 0x201a5b3c2c91009 0xc8c3c54b698592) (w 0x86410f871096d7 0x14a43098ab696db 0x131c28186430cae 0x2dc6264852a96df)) (q (w 0xf7a5b9c5dd11b1 0x11f2038c0710752 0x81c17443df953e 0x11b420b83ae953f) (w 0x2c042374b7588de 0x2de625b865e96ef 0x2dee2fb82750b79 0x19ba5bec1031171))) (q (q (w 0xec1d64b7f8c86 0x237431484789703 0xe5c4544b838a06 0x151c4c54b858722) (w 0x10f4296498b8b02 0x10f40e8852e970f 0x27462c089d0887b 0x17c25c4c03b0ac9)) (q (w 0x17f45ac4b8b8b7e 0x1ec1344b8d8b0e 0x13c1df407b96ba 0x18b44568564877f) (w 0x2d762ea8656915b 0x2e3e1d385a90ac1 0x2e462ec82b90c39 0x2b2a111c5a90445)))) (q (q (q (w 0x11f2565c50309fe 0x2ac3104aeb95d6 0xed45754b93815a 0x12041ee4b958b0e) (w 0x16042ab44818906 0x4ac0a944838a8e 0x2cf25cbc09300e6 0x18a432c4b998462)) (q (w 0x10ec2c383d09737 0x51e0a381f2973b 0x1e25cfc3a708dd 0x2cc03e4079816e) (w 0x2e8e0d0812a9743 0x2e9607a821f05d1 0x2cee02f80591675 0x29ba5d3c2cf04a5))) (q (q (w 0x1a6437586f7076e 0x1a52537c44f08a2 0xda41b8832b03a2 0xaa415885c49753) (w 0xf0e02783c28563 0x20da0b4c0e702d1 0x290447045c58fd6 0x23860788a4c906f)) (q (w 0xeea074c0fd01d1 0x193447143bb808e 0x1c62d4807091c7 0x7fa2c0c58112a5) (w 0x2cc0a341ff85c6 0x51e3cb8a9a8167 0x4624a9c863151d 0xe1456141198086))))))) (q (q (q (q (q (q (w 0x29363268b189483 0x2d2a547c00d15fd 0x109c5654a9b8702 0x273e21389ce9587) (w 0x26b2257c653095d 0x10c56049ad884e 0x8a602282289583 0x2712565c427163d)) (q (w 0x10a458b49c58846 0x2c162138b0495ff 0x2e124ecc42713b1 0x10459d4b178702) (w 0x17ee21485fa9633 0x298a26dc42709b5 0x118455a4a3f947e 0x283650b8a0c88c3))) (q (q (w 0x2c6a50dca251435 0xe0451c4a6385a6 0x17b41f885f29473 0x17ce26387368bdb) (w 0x2b0a08cc3850231 0x443c94ab58706 0x2b0e03088148f27 0x52a51fc045147d)) (q (w 0x1b1c0e94b1b80e6 0x19cc14f866e8d8f 0x2cee1c98b52963f 0x3644a44b4b8b2e) (w 0x252619f82f481b3 0x1f5a40ac0631029 0x190c46e49df93be 0x2eae16787ba970b)))) (q (q (q (w 0x18425d6c5090ce5 0x113444f4baf854e 0x2ece09982569763 0x41e170810705f1) (w 0x26be2178431135d 0xf6a0f2c1e50a81 0xb1c3544bb5874e 0x23425dbc6dd056e)) (q (w 0x2fc17c4bb9858e 0x2ef61aa86789777 0x190c5dfc63910c9 0x269e0f589a69783) (w 0x2ef621784311779 0x1b725e1c3930ab5 0xb744a44bc58c06 0x2f1e11882fa9293))) (q (q (w 0x95a5e4c329149d 0x2ccc3544bcb845e 0x2f36081847e9667 0x69a5e7c4a10cb5) (w 0x18a45024bd18a06 0x171618e85c497a7 0xfd41f983eb05ba 0x18d442e4bd590c2)) (q (w 0x17125eacbd51262 0xfd41f58bd50652 0x24125eac86107e6 0x2f544328bd7859e) (w 0xfac19785c497ab 0x18e443283f507e6 0x21845ea87d1132a 0x2f560e1852a87e7))))) (q (q (q (q (w 0x21825ecc2c504a5 0xfcc4018bdb8642 0x35c26a8b5487e7 0x2f7649787ea96ab) (w 0x197a5efc02d0d21 0x29da5f0c5db09ae 0x2f8e1f98bc19782 0x2f761f9831717b9)) (q (w 0x2b45f2c64711a1 0x196419883330806 0x197c31283710b96 0x1d1c21085dd06d2) (w 0x2f8c3e8859d102e 0x2f7440182cf07e6 0x2f762ed865e87e7 0x23425f1c3b508f1))) (q (q (w 0x63416982bf080e 0xda41b58b470cbe 0x1d1c210859105ee 0x17545e087d1102e) (w 0x196c2538a6297cf 0x2fa6186836901f6 0x2cc21f9c3f30f69 0x189444e818f0806)) (q (w 0x191c1b483710cbe 0x217441d86270c8a 0x15ec2d285a90cb2 0x17c42ee82c90ac6) (w 0xfac5e087d10442 0x205c3a3842107ea 0xdc21f5c65507e6 0xccc53188d114fe)))) (q (q (q (w 0x2f9c32f84070662 0x189c32286470aaa 0x10842c886590c56 0x21642ea88170e8e) (w 0xfae5e087d107d6 0xbcc19383030fa1 0x15d44ea8103044e 0x161432183b5172a)) (q (w 0x177432b42f38bfa 0x125429d84b707eb 0x10ac2178ab710aa 0xbcc41d85fd0c86) (w 0x1d1e11083f28843 0x16943a388c10ac5 0x21623a3c64307e6 0x21743a387b59222))) (q (q (w 0x1d1c42e44218842 0x190c19f89d5102f 0xfac40183170fd6 0x230431f87d09183) (w 0x214448888591183 0x1e62210c84d0842 0x200c18f8421155e 0xbcc40b442187d6)) (q (w 0x122424a88511076 0x19a432a84210d06 0x230442844218f6a 0x1ed43a3885d05e6) (w 0x10ac2d48bb485e7 0x20ea1f9c3f3085a 0x1ed421083f305e6 0x135418f879885e7)))))) (q (q (q (q (q (w 0x200c179884d0e6e 0x19fc0f242f387d6 0x10bc25b84c710aa 0x21941f588030856) (w 0x2a943cc83f505e6 0xc5c3f541e58c92 0xfac40181e507e7 0x263431b885083cb)) (q (w 0x10bc2188679064e 0x1fac5de87d105ba 0x21941f58803135e 0x125c4d343f585e6) (w 0x200c33f83f50ef2 0x2134179886507d6 0x266c1f941e583ca 0x21541f588030f32))) (q (q (w 0xc643f541e583ca 0x24bc0f283eb1006 0xc0a179cbdb03cb 0xfae11383198206) (w 0x188a1f9c44114a5 0x17e42de43f58152 0x79418e88608843 0x281c31e885c8857)) (q (w 0xc145df87eb1006 0x10b418e87ea885b 0x1faa0f2c1e510c2 0x7943e8842b12ba) (w 0x20ca0f2c2f31006 0xbce27a84e309e2 0x1e9427984e514c1 0x100c296442b90de)))) (q (q (q (w 0xe9c239442d8a56 0x10c62ca8556885f 0x9b2272c48b1125 0xec23644f38566) (w 0x79404e44f588d6 0xd460f28350813b 0x1e4a00cc1e50031 0x79400b45bd83ca)) (q (w 0x3e0f2800e802f 0x14420f2c1e511d5 0x27223a3c52f0942 0xc9c181477989e2) (w 0x40c3ccc2270f27 0x21a4277879a8f6b 0x12c02683028fa3 0x13c42f586668fd7))) (q (q (w 0x5c00c83889007 0x6400d481787fa 0x27241dc017001e 0xbcc215484d8482) (w 0x1644421442b88ae 0x101c1e848518b36 0x13c6278883a90ab 0x27241dc5e90acd)) (q (w 0x13ec33c485980ea 0x7ca42ec3270bea 0x8f448d4861812a 0xcc415f836890cb) (w 0x48c039809c9183 0x1592475c14f02aa 0x76404e43a5874a 0x87c5ba491b83ce))))) (q (q (q (q (w 0x81c4b349a785d2 0x59e08e8166935f 0x1eda529c32f149d 0xcc03e4a618be6) (w 0x24c0d1814b0067 0x2cc60de852a94ff 0x2ed643c89ef0fed 0x1e325dec5970aad)) (q (w 0x1e925dfc79d13de 0x22e43a84bc18be6 0x274a5edc043008e 0x140c50449d3884a) (w 0x2b5e19c8ad697cf 0x14ac21684b90db9 0x1ba637486ce97d7 0x2fb60da81c50d29))) (q (q (w 0x1fba5c3c1c7170d 0x19245564bef9496 0x2fce52587f097e3 0x292c3fb4bf58636) (w 0x1fca5fbc7370f82 0x2ed4488887513de 0x2e14556886697f3 0x81c5d34bfb8c86)) (q (w 0x2ff642485a105d2 0xc8c40785f31009 0x29fe53f82e897ff 0x30063e08b5b0f11) (w 0x300e3dc89ef0f55 0x30165df81c912ca 0x112a603c3271329 0x25f43d34c098a06)))) (q (q (q (w 0x2fce18e8bf29817 0x1bdc0da81c50d35 0x303659585cb12ca 0x3d43904c0f8816) (w 0x2d6c4074c1181ca 0x74435e89f09827 0x25ac225852b161a 0x27c653e83390a06)) (q (w 0x11fa42cc04910b1 0x1e5253ec043008e 0x305e3d18c15876a 0x306635686bf0229) (w 0x172c592cb2512c9 0x208428184789837 0x276a60ec383070a 0x294c3f749db9756))) (q (q (w 0x25f43ce4bab8f3a 0x2efa60fc3230c7e 0x11d418e8c2192fa 0x21e260fc323183e) (w 0x307c2f98c238c7e 0x2e1447c888a984b 0x27c426487a4984f 0x309c2f98bb50636)) (q (w 0x11d4175812d17b6 0x27c631e8c1f184a 0xc8c246897d0f35 0x2eae191831d1756) (w 0x307e191831d177d 0x2eae5d5847512fa 0x306a612c52306d5 0x1cdc56b84cb0976))))))))) (q (q (q (q (q (q (q (q (w 0x208443b8643161e 0x18fc43c8751109e 0x306e31e89f11756 0x180c26584bb1649) (w 0x21bc4258b7f0e6e 0x20544684b2590da 0x172c2f38c278976 0x190c39b8659076a)) (q (w 0x1fdc3f487f50fce 0x309a614c9ef0636 0x1cdc1da86030996 0x1e8c3cb879516fe) (w 0x30a44be85030f4a 0x2b5c5928499108a 0x11d460e8a7d152a 0x27c45d58c1b0a06))) (q (q (w 0x232c3dc49f18c7a 0x1e240e484c90c7e 0x1f02592c9f10646 0x27c422b8b2514c2) (w 0x2c9618d8c0094c3 0x1ee44f787ab063a 0x29843db848d1757 0x135c60649f193e2)) (q (w 0x2fd4530c79f0e6e 0x2fcc4408643161e 0x2094429863d10fe 0x27c64f887bb0eaa) (w 0x1b74356864b163d 0x100435d86bf11c6 0x62c58681c702e6 0x14ac294845d08b6)))) (q (q (q (w 0x201c281844d0896 0xc8c3c784c90c7e 0x1fec40082eb025a 0x17cc4074c018e72) (w 0x27c44048c011837 0x205422a8c189803 0x284c60cc47908fe 0x1ce440082eb025a)) (q (w 0x2d643038503076a 0x304c3c746078b1a 0x309e18d831d16b3 0x201c3ff86070fc2) (w 0x3004402848d0932 0x27c440688090f5a 0xc8c60549f18c7a 0xc6c48487f89803))) (q (q (w 0xb345824c29911e 0x22c41b583710526 0x30a43d381c91336 0x21ec600888f098e) (w 0x220c3b282eb0c7e 0xb364f887c31022 0xcb460c8b2912c9 0x2ff43fc822f0c92)) (q (w 0x1d9409689950636 0x3e42c6888310c6 0x21ec24c8849076a 0xaec5824b29891a) (w 0x25c44588b0586d6 0x2ca43d381c91336 0xed440a8c01111e 0x123424c887b1092))))) (q (q (q (q (w 0xbac2c682cd10e2 0x1f0c40888830eca 0xb3631e89f1111a 0xc0a4f8c5fd0ce9) (w 0x268a426c7eb109a 0x77c0a549a3940e 0xed41e941df80e6 0x2ca61da8b8287a7)) (q (w 0x19cc32787e70fde 0x1c5c25b81269707 0x180c37b41278e96 0x2bc434d84bd0cde) (w 0x10b451a87510f3a 0x52c0eb809c97fb 0x3be03680ef03be 0x15ca60cc2270605))) (q (q (w 0x18a431686730f32 0xc743fa479988f2 0x1fb2615c88b1853 0x3d41744c2d863a) (w 0xc8c18d8bf8985f 0x211c594887897f3 0x2bc45024b298d12 0x10b404f8bfd14fa)) (q (w 0x5a40d881f3146a 0xcdc3f581270b7a 0xc7459483270672 0x8845fc821f0432) (w 0xb3424e80f905d2 0x262a04fc63f183a 0x1fbc3f387f3044e 0x2e0c193832f0606)))) (q (q (q (w 0x3e41748221013e 0x27e166863f093a 0x30aa0b4c31d1115 0x21dc44289ef1222) (w 0x1ae406f817c885b 0x174423886f7096e 0x120c1c68391072e 0x32c0e4815711fe)) (q (w 0x1c7c43a879d017a 0x13fc2818821107e 0x2fe4216809f084e 0x81c10c821f0442) (w 0x127422b80f905d2 0x18fc166863d025a 0x219c0d3879c813f 0x120e0d38bc081bf))) (q (q (w 0x120c4378b5b0f35 0x21322dec31b063a 0x2ed40eb8689064e 0x3c419181df0296) (w 0x27bc0d387ec8d73 0x16f435c80df177e 0x16f606682e881bf 0x1ae603b849901bd)) (q (w 0x132418e873710f1 0x1264433831b0f3a 0x18fc35c85031346 0x140c06f46b9859a) (w 0x126403b86b910ee 0xb3431e863f013e 0x2fe42818126813f 0x86410f82210e3e)))))) (q (q (q (q (q (w 0x1c7a06fc49d05d2 0xba4093c219043e 0x86410f872a8d73 0x126435c8c0905d2) (w 0x49408e813f01be 0xb3404f81030096 0x89c3c98672813f 0x202c23c89d10c52)) (q (w 0xed407c82e90442 0x37e40387ff093a 0x75c426832713e1 0x75e03b814b03be) (w 0x6c40eb8b710f1d 0x201403b85030296 0x27943c741d78932 0x11340eb80cd01e2))) (q (q (w 0x140c06f8499100a 0x2034166863f100e 0x1c8206fc09f0c7a 0xba40ebc219043e) (w 0x27c06f811d027e 0xd7447d409f859a 0x1cc00d809d01bf 0x1d5e1ad875700da)) (q (w 0xda405582b70d8d 0x24944ad49a386d6 0x22041818323063a 0x23fc4888227071a) (w 0x6c43e80cb13a2 0x81c10c821f0442 0x12741da80f905d2 0x21fc420863f10e6)))) (q (q (q (w 0x86410f801a92b7 0xcbc5d68a3893a3 0x220418e87f10c9e 0x244420485d10736) (w 0x21f405e88e911fe 0xba4103822113a2 0xf143aa885310fe 0x21cc24c8869089a)) (q (w 0xb34404895b0926 0x19c24adc09f0c7a 0x2ca62fe87f10c9e 0x23ec19382050626) (w 0x3d44e8801b047a 0x21fc166895b01ca 0xba2189c09f0c7a 0xc4c08e813f13a2))) (q (q (w 0xd8204fc2cd013e 0x222209fc1a310c2 0xba410382211296 0x212424e858b01f2) (w 0x8844b788888627 0x18f444682e9040e 0xba21b0c2cd013e 0x27943d3486196da)) (q (w 0x11341b080cd01e2 0x220c189849910e2 0xb3431f887b111a 0x14b204fc09f0c7a) (w 0x7441b882cd815e 0x2dfc56b860311a2 0x1cdc26584bb161e 0x3012189c6430a06))))) (q (q (q (q (w 0x120a1b0c3230c7e 0x30824a5c5030636 0x2d6c3ce495b8646 0x1e5c18949e590f2) (w 0x140c53e897d0f4a 0x18fc18d8c1d13ca 0x2aca53ec31d164a 0xd82559c5470b06)) (q (w 0xc4c3fb436194fa 0x27bc3f487350fc6 0xd8431f8c0317de 0x2d6c3c7431394fa) (w 0x29f61898c2686c3 0x4540d88beb0d75 0x40c3018aa9029e 0x2f9c2258ab70ad6))) (q (q (w 0x140c327812d1426 0x23fc1c6846e8c07 0x81c3ff8b9f1016 0x180c40282e90c0e) (w 0x29f43f0863f100e 0x1fec400809f05d6 0x25aa301c3130f5a 0x1e3c40286078992)) (q (w 0x29f606680f101f2 0xc4c301863f100e 0x196460787368627 0x190c587831b0f3e) (w 0x2094429831d1102 0x1fc2301c7bb0eaa 0xc4c404860313b6 0x132c0e881468627)))) (q (q (q (w 0x1cdc4b285cb0976 0x2b5c54a831b0f4a 0x5c44f24603863a 0x180e4be860293b7) (w 0x11b45fd832f0fd9 0x2ed42f98737096e 0x180c04f863f12b6 0x256e18d87888c07)) (q (w 0x180e301863f1755 0x1e8c4f2ca530fe9 0x222a529c31d0c7a 0x294c31e886d0be6) (w 0x180c18980f101f2 0x294e0cb847a8c07 0x1de2137c26f0409 0x18f4406477989c6))) (q (q (w 0x1e7a189c3130c06 0x2fcc3dd4603955e 0x2fd454a8a609553 0x22043aa882510a6) (w 0xc4c3dd88091552 0x1e8c5c687948627 0x1e665e6879894c3 0x38e08e80e302a1)) (q (w 0x2aa61da85030f31 0x2aa209fc13f0605 0x1240a84aa98b16 0x305c2c58798956f) (w 0x16a41f04ad78f2a 0x1e62592c077074e 0x11ea3ccc58b076a 0x2aa44214b7197a6))))))) (q (q (q (q (q (q (w 0x38c35c4b7f90ea 0x4740a840e381e2 0xc8c4454b8381ca 0xc6c56b4bab8f46) (w 0x20f44f781a70fce 0x275c3ce4ad78a06 0x219c41f843b01c6 0x2b5e5c68ad693af)) (q (w 0x21b45b781a71755 0x18fc4eb850315ae 0xc7409f815293af 0x8f423e88810206) (w 0x3d43cf801b155e 0x11341da82e901e2 0x21a4420887313a2 0x2e0c31f89d710fe))) (q (q (w 0x29ba09fc09f0626 0x117429784010736 0x132438f846303ea 0x1e7406680f50392) (w 0x151c2bf80e30d72 0x208443b886710ea 0xf145c1884f0ea2 0x15c43138a0481c7)) (q (w 0x9941598a308d73 0xea402683888ea3 0xf8447a88d510ca 0xc743c643a99706) (w 0x544078848310ef 0x140c22581a70206 0xc9c18c448393de 0x1cac47c8b71047a)))) (q (q (q (w 0xc662818b830906 0x38c18c848310d9 0xf0c5d283a90b52 0x8f42fe875081c7) (w 0x6c43e887f13a2 0xea42bd85a901c6 0x4fc31f83c3174a 0x38e04f83131706)) (q (w 0x12c10c838908dd 0x3e40a882e9174a 0x3c44a2879c827f 0x18f40714319819a) (w 0xc4c04f8b83027e 0x120e5bf888481c7 0x21f42bf83b51375 0x21fc434884110e6))) (q (q (w 0x23e6264895e8ea3 0x219c41f879d0392 0x21b40d387a2928b 0x25164a2850315ae) (w 0x251443f87571651 0x3c409e8303064e 0x8843fe82e904c2 0x1d5e31f807700da)) (q (w 0x20fc093831905d1 0x2b5c216431990ce 0x1d5c3a884830632 0xc6631f807700a2) (w 0x53c0cf818503e5 0xc64072811d0196 0xc4c0718073013e 0xba41108b74830b))))) (q (q (q (q (w 0xc6603b806d01f2 0x38c18c863d0309 0xba2071c313013e 0x201c390821914fa) (w 0x27c5c1863f174a 0x61607188090626 0x2aa4216c63f100d 0x20340c280770ffe)) (q (w 0x18f407188090626 0xc645c1813e81c7 0xc4e08e8710830b 0xed421983dd1091) (w 0x40c0d8847d0a5e 0x2f92241c15102aa 0x196c2e581bd0bce 0xa6c4b28b210cbe))) (q (q (w 0x144160836904ae 0x11344cf838d0906 0x223c43d83c3098e 0x1d9407883230c7e) (w 0x16344418863106a 0x25c2241c7c3111a 0x223c4cd8b21160a 0x69c31f887b1802)) (q (w 0xbac24187a70392 0x18f444187c30eca 0x120e0718811013e 0x3c43a8cb8310c1) (w 0x37435786ba8eaf 0x66405f802b161a 0x11f423c845d08b6 0x2232430c44d076a)))) (q (q (q (w 0x212443089458c7a 0x21ec263875700ee 0x5c4191863f111e 0x1d423abc2eb025a) (w 0x1d460718483013e 0x11343a880cd08b9 0x1e9c264863f10f6 0x120c04f88830eae)) (q (w 0x3344d2475181c6 0x11341da845d1172 0x21244a2863f10f6 0x13243a880770166) (w 0x27c24187570f4e 0x38c43880e31106 0x196c34986a88167 0x6f451084838b96))) (q (q (w 0x19241608b2106e2 0xc8c18d888f0ff2 0x302c43188350eca 0x38c40887c31106) (w 0x2dd401e846e81c7 0x2cc0c280e28d27 0x8c45d3409f813e 0x38e1c988fe8167)) (q (w 0xcbc3a8c31b0f89 0x1f123abc995066a 0x2654430c335065e 0x26961128722928b) (w 0x1c26112821d0e11 0x1edc2f983230f81 0x1f723abc09f0eae 0x2ffa4ddc7d30be6)))))) (q (q (q (q (q (w 0x193c5ab47578eae 0x275e18d87e093a3 0x15e22acc39b0ab1 0x8a253ec5f5044e) (w 0x2aa617a82f70222 0xb3256bca451835 0x2b5c40242cd8156 0x1eec5eb880895af)) (q (w 0x2c3605686c6960b 0xe644cf840b0ab5 0x2c1658287d69653 0x1d5e3ab8b6f813e) (w 0x2dfe00386b701b9 0x1f825c6c64316ad 0x8744d24ba7863a 0x1f544f78750934b))) (q (q (w 0x2e323a8cbd7091a 0x1ea43dc87c10a06 0x123404f83230ea2 0xcfc4eb47518eae) (w 0x201c191880f170a 0x123404f87510f8e 0x1d4604f8b050eae 0x27c3abc97d0f15)) (q (w 0x11417d49d797ae 0x24d43384b8d8086 0x275e3a889d6926b 0x1ea45d5c33506d5) (w 0x275c3c481c9175b 0x1ffa4ebc751013e 0x2bfa5dac80511f2 0xb142cf86250bbe)))) (q (q (q (w 0x13fc5e0c7390ff6 0x14943ff85a116a2 0x2ed40e381b716a2 0x20143c784c90ffe) (w 0x71c0db8aa8976b 0x14ac029845d0056 0x201c281844d133e 0x1fec4008bb50926)) (q (w 0x20143c784c90f8e 0x13245a84aa9813e 0x1e3a5dac8050f1e 0x2f0247cc80511f2) (w 0x13fc47c81c70a4a 0xd1c3c785a1176a 0x149604f87c71552 0x274c4718bc50cdd))) (q (q (w 0x71c0b98af114b2 0x14ac294845d0802 0x140c226899f17ce 0x14943ff8493100e) (w 0x20045548347068a 0x13243e387390ff6 0x1eb404f88050f1e 0x14965b7875113ae)) (q (w 0xbd414e84cd15e1 0x14c33a8b510226 0x140c5c3889911ba 0x1f8418e8c1291f3) (w 0x1ffc47c8a59867e 0x1ce43e3878f100e 0x27c4eb88010ff6 0x149424684990ea2))))) (q (q (q (q (w 0x13c627184f08a4b 0x149604f85251609 0x27c4dd809f16d5 0x23e614e82f48ea3) (w 0x26ee10e82250e35 0x1a244ebcacf16ad 0xdac2918aa9866a 0x2b3e19a831b17ee)) (q (w 0x2b3a582c02300d1 0x1562567c7510646 0xf41f042138426 0xecc2b9455991ea) (w 0xdba5c3c103090e 0x1e225dac1d1058e 0x1d46567875117ae 0x2b1417a4acf92fa))) (q (q (w 0x7245678bac9783 0x2b5c3a8c09f0ea2 0x270611889c0959f 0x6dc22d822d165d) (w 0x192c32682f5038e 0x14c29585290c52 0x2e1a56bc4c90ce6 0x8c42c68bc71142)) (q (w 0x2e1e31d880c965f 0x13ec2818807165e 0x1ce43fd880115ae 0x2964402809f0f8e) (w 0x2bba52cc09f0f8e 0x16342ba88b30766 0x29645674ad78462 0x1d4629287510f5a)))) (q (q (q (w 0x29662268451022d 0x19cc3008a2915e1 0x2bc43384a298cea 0x17f435c4acf95fe) (w 0x2bbe25b87368d73 0x30945ab4b2f88da 0x2eb632183350e6e 0x14945eb89130ead)) (q (w 0x1e223abc09f0ea2 0x1ea419a8913149e 0x1d44292809f0eae 0x244e07c8b2e8eaf) (w 0x24444454bc58fba 0x27c5eb8bc4978f 0x2f163ab87510a4a 0x1d5c5e289130f81))) (q (q (w 0x1f123abc7510a4a 0x1f544f78913863a 0x14b414e89c4978b 0x193417a889b0cea) (w 0xcd45ab862b0c96 0x5c45224bcd8a06 0x203c0798b2e97a7 0x1d5c3a8852517a6)) (q (w 0xb744988b86965f 0x27c3e3831d0fc2 0x2b7e56f8672970f 0x2e1c5e9c33f174d) (w 0x1d5c3d6809f0f8e 0x8b44e28528970f 0x192c32682f5096e 0x2374029846d0226)))))))) (q (q (q (q (q (q (q (w 0x140c39c87fb1132 0x2e1c40380f917a6 0x1eb43e387510a4a 0x2cbc5ac809f0eae) (w 0xed45a145258eae 0x14945b747518b1e 0x21845278b6a8a4b 0x1dc1e04757863a)) (q (w 0x47e072811f02a2 0x2cbe04f87570f8d 0x2d0e21484270ce9 0x62c5af864b13b9) (w 0x1afc08b808d0112 0x1e34c80070d1a 0x37414e802b1269 0x1aec35f86af0d5a))) (q (q (w 0x1abe5a180bf022e 0x19c435f829d0d59 0x1abc22e862914b2 0xac00346af9686) (w 0xb7c170845b08ba 0x2ed435782f50c62 0x2d0c5c68a7b0316 0x148c4e84007866a)) (q (w 0xdac0e4878d000e 0x7243c64007863a 0xcd400f831d06d6 0xcd40968323000e) (w 0x293c3cd400788ea 0x14ba49ac3350646 0x7441b789d1815e 0x226c0e88a2893bb)))) (q (q (q (w 0x2d0c5c68503179a 0x141c59841d1866a 0xbd435782f69453 0x7441c0899e8d5f) (w 0x277452786ae83a3 0xcd45c681d11452 0x7240038bbe83a3 0xc74191833506d6)) (q (w 0x27544064007965e 0x201c19f864f0c76 0xcfc4f1831d0fc2 0x2cbc003831d0fc2) (w 0x201449a8b2e800f 0x10ec40c4007800e 0x7422c9c5930bb2 0x1fdc55482dd0a46))) (q (q (w 0xdac0e487a50636 0x4b42f987dd066a 0x746003809f1836 0x1f4c4028bad10dd) (w 0x1e04f800703a2 0x307a0e8cac908d5 0x2eaa357c007091a 0x2f1435789358392)) (q (w 0x1abe003809f091a 0x267e07c831902a9 0x269e1748221134d 0x47a0d2c1a50a39) (w 0xc6409f411f8022 0x69408fc11f027f 0x3e423684e3133e 0xc8c49a8bbe834b))))) (q (q (q (q (w 0x1abc0d2809f0eae 0xc660038525063a 0x269a271ca610f39 0x12c408f46af81f2) (w 0x267c20b818709ee 0x3e4246846f08da 0xc6c43089de823f 0x1f7432189990f16)) (q (w 0x1e9418d89d6882f 0x21e42818bcd0392 0x105c5d688310ec2 0x149404f8319023e) (w 0x16942b24319800e 0x12c62cb84b2882f 0x1234259c9e3100d 0x13dc0d284b289ef))) (q (q (w 0x1f1c18e87e1067e 0x14940038319013e 0x1f8418d8360834b 0x47c4038b85067e) (w 0xc643e381a5101e 0x1e292809f000e 0x2bea0d2c0e505d1 0x25743f843198bfa)) (q (w 0x1c3eb8809063a 0x28643634361813e 0x24141b580ab052a 0x214c0968aaf0ce2) (w 0x220432183350eaa 0x202404f87d710d2 0x2a32259c00706c2 0x2ac14a840b0b66)))) (q (q (q (w 0x1cdc482836b11b2 0x19c42858509066a 0x190c3eb83350d12 0x2204259811f10e6) (w 0x1494003880906c2 0x18c1144007813e 0x39407a87108157 0xd865e487f8823f)) (q (w 0x12ce191831d0f4e 0x27c3ef88111106 0x2ee459344f7800e 0xadc292cad90b96) (w 0x191c2f38b270d13 0x1d9432d865f0c8a 0x1f7c4418863106a 0x204427b888f013e))) (q (q (w 0x1a244b44757800e 0x20d43b2831b0ff2 0x132c25d87a710c6 0x27c3ef8757099e) (w 0x220c40884f7111e 0x2edc5934007800e 0x2bb41b7409f95b2 0x7bc1ce44f78276)) (q (w 0x1d5e35187008d13 0x1dba49ac29b0ae1 0x2244197899f863a 0xdaa4eec00713af) (w 0x277e0e7878d065e 0x21845e8863f0fdd 0xc744ef8a4f065e 0x1fc2430c9dd0646)))))) (q (q (q (q (q (w 0xc8c18e879f13ee 0x1e12430c86113ba 0x1e924eec8ab0be6 0x252c43c49df8636) (w 0x17cc3ee87f70c7e 0x21844ee8335065e 0x21863348363000e 0xc7418d86031101)) (q (w 0x277610e85629297 0xdaa4f1c1cb0d51 0x252c3f84a2993d2 0x288c531494b865e) (w 0x1cdc26884bf06d2 0x214c301831b0fe2 0x1dfc4a588250eaa 0x21841b18669000e))) (q (q (w 0xc8c4a58a288c07 0x180c44080070efe 0x180e430866906c6 0x12b6256845102c9) (w 0x21862a3858313d9 0x1eaa384c2210e11 0x8444b7494b92b6 0xed4336857492b7)) (q (w 0x23423ccc7990b16 0x15bc202843f0a9a 0x161c52686230c3a 0x196a514c3b50bfa) (w 0x11345f14a4d897e 0xe0c1c3856e94c3 0x134c1cc845a951b 0x2abe10c87409553)))) (q (q (q (w 0x1fba564c31d0fcd 0x81c4b74ad9863a 0x1dc2d483a895db 0xb2451843a98936) (w 0x2bee03981549463 0x1ea597c12302a5 0x16c01740398072 0xec2598c081042a)) (q (w 0x11412b4917922e 0x1944bd4b598082 0x1c54286497b80be 0x2e1e032825696df) (w 0x15525d5c0bd0d21 0x8e25d6c381070e 0x29a25dac30b03f6 0x1d5c2214a698372))) (q (q (w 0x6e44f14bb780d2 0x21e4248854293c7 0x2344502850909f6 0x7140d88a9515e2) (w 0x1e944b285cd036a 0x1fdc21984050636 0x17f450386230c3a 0x217c3c28589059e)) (q (w 0x2dcc3e087611062 0x19a41b186850c06 0x232459984da952b 0xce44bd8a111516) (w 0x10144ea8a05161e 0x1624167861d0c46 0x278c1b844db8bfa 0x19342b886dd045e))))) (q (q (q (q (w 0x101426d86270c96 0xb3c2fe86230c3a 0x1d84418885f0b12 0x148454a8b730f82) (w 0x18f43ee44db8c06 0xda44bdc88b066a 0x2dcc3e082cf09b6 0x10cc03883a889b7)) (q (w 0x28a43118887108e 0x20c43b082c91462 0x18fc1e1887910be 0x1c631e888b0bfa) (w 0x19ac2b883eb16e1 0xea62fe83270c4e 0x18f4445858500e1 0xcd419b83390fba))) (q (q (w 0x1c63c2860308ae 0xfae07a80e50e81 0x136c5b980711121 0x9447e856e80e3) (w 0x4ec381810908ee 0x70406b88f3026a 0x19bc28489df089a 0x17f42c28c230752)) (q (w 0x1fdc3ee863d1116 0x217c3b0832f066a 0x70406b81348753 0x1c41d4889089b7) (w 0x2afc17b43a996e6 0x2a562e3861c91fb 0xb4c55fc1c506e1 0x134c04181809667)))) (q (q (q (w 0x2dc618e83a88303 0x187431184050885 0x1be42fe8a291773 0x16141b881c50d4e) (w 0x18f43f787f50592 0x1fa43f187350c7e 0xea43018521063a 0xcde19c8337065e)) (q (w 0xb3c301c59d04ad 0x28a602080450e5a 0xcdc19a832f1225 0xc8c3c643378752) (w 0xcdc19783a916e2 0x2dc60398264866f 0x13c219bc3371121 0x93c42244f189d2))) (q (q (w 0x2c6e0f38b1a977f 0x274a075c0eb02cd 0x124c48a4167808e 0x160e2c189c0922b) (w 0x2dea077c00901dd 0xe1c54e49c18ca2 0x2a762118b0c93a7 0x2cc20d6c1ad14fd)) (q (w 0x2d0c5674397872e 0x24562d3891494ff 0xe5a4e0c5cd1381 0x113453740d581aa) (w 0x20c13b8288872f 0xbda1f3c3e70bbe 0x64e0ca819300a6 0x8b6300822d1781))))))) (q (q (q (q (q (q (w 0xb743278bb51291 0x2b16562898c94df 0x2aba567c4b712d5 0x8941744aaf843e) (w 0x102c0b14b0d81ea 0x3fc076873c82c7 0x1dc0368b749663 0x2ae02e80aa96eb)) (q (w 0x11ca5bdc03d0711 0x240a5dac3ab01ee 0x29f417d4bc18b52 0x11e253ec10f158a) (w 0x2d8a562c4a108a6 0x2ce44c64bc589ea 0x193c56f801e9673 0x11c02083d495bf))) (q (q (w 0x2ce60878b38979b 0x161e2c385890f65 0x2c025e8c54d0add 0x174c37b4b018a8e) (w 0x102c3794bd38bce 0x2f9e16e898c97cb 0x56c28380530619 0x17f45184beb8c9e)) (q (w 0x11ac1d1881697df 0x140c57343a389ea 0x16a4110856489eb 0x15f45f74817874e) (w 0x2fbe038886e95cf 0x2fba038c07110d5 0x30b2038c0711222 0x1c61978071066e)))) (q (q (q (w 0x2fbe00880090e79 0x2242548c4bf1521 0x9cc02b407180e2 0x190c42f427385c6) (w 0x191c52642e3942e 0x29362688bdc942f 0x29ec32284090d2d 0x285c32d865f12c6)) (q (w 0x17862f0865e97e7 0x285c2e788d109a2 0x7f60fe82f897eb 0x110a5fbc5dd0cbd) (w 0xa7c310861d079a 0x9c04243cd8116 0x51a013c289050e 0x285c2e58a4d0636))) (q (q (w 0x72c0dc81c10662 0x1a9401342879286 0x285c2e58a4d0dee 0x1ca42ee8921052e) (w 0xcdc143831b0f22 0x72c0dc81c1060a 0x1882013c94306ca 0x10a421182c90bba)) (q (w 0x2a244684027804e 0x285c2e58a4d0592 0x1f8c3f48735050f 0x9c3e283310666) (w 0x23445318a88852f 0xa5e49782968c43 0x1872544c5cb0c41 0x18e414b4bf98bba))))) (q (q (q (q (w 0x218c3b28286852f 0xcac1968337106a 0x9c19b82970ff2 0x7f60fe8632804f) (w 0xa1e32386450c41 0x5f214bc18f14a9 0x2da41b846218992 0x9c31b887894ab)) (q (w 0x82411581fe96d3 0x28be2ca8a2e83ff 0x29525fdc44f08b9 0x18dc191879d0382) (w 0x277a52ac36316d2 0xca43fb810f09b6 0x29b25b4c0270fba 0x18e45b44a6d8396))) (q (q (w 0x25d43c54b6994aa 0x170c155860e97fb 0x43c26d88768557 0x136e1918bfd0652) (w 0x136a2e1c9e91285 0x136e52a8b690c72 0x27a63f883290fad 0x15c2188c4a70621)) (q (w 0x25dc4474a558b0a 0x136c19b802712ef 0x136e2908686804f 0x143a013c0271121) (w 0x1c3c28746878332 0x2cec48c846296d3 0x9da48cc5970726 0x1034144828d03f2)))) (q (q (q (w 0x177432f8659050e 0x100c37941f98b96 0x204c5ce882c850f 0x21e2144c3830702) (w 0x1ec4455440d821e 0x1ec60e78371058e 0xcc44f186d303f1 0x24bc4a181b91122)) (q (w 0xd8c3e98b6703f3 0x21bc40e874d1096 0x24bc3f64b9d804e 0x2e7631c8b9c97fb) (w 0x11ea241ca230905 0x1e5c08786ad16d2 0x2f3c23d4a238f3a 0x51c087864708a6))) (q (q (w 0x2e6c51141478f3a 0x172c0a383e50bce 0x143c23d41478e52 0x11ea511c6290c8e) (w 0x19645e984530942 0x1a6c3878a230cb6 0xca445744538d5a 0x2632457c64905ba)) (q (w 0x7e2511c2dd0652 0x1f8c39a87e90592 0x230418d814683f3 0x148433488af03f2) (w 0x51e0e581b90382 0x177418d8adb0cb1 0x250c0e081470f16 0xe0c1c2847c828f)))))) (q (q (q (q (q (w 0x1094213847e8397 0x21cc08781f988a6 0x2082229c8250eaa 0x1ec41c18385113e) (w 0xe160e78a35148e 0x114a3f4c33314cd 0x1fa44608a6d070a 0x22c418d878a870b)) (q (w 0x19a418289210336 0x120a229c7cf0e62 0x1f2422987c515b6 0xb1c0e787cf0e62) (w 0x114e4558a5b056e 0x18dc33481470709 0x114e22987d6870b 0xb2446688c70f15))) (q (q (w 0xe1422981470912 0x10fc53f4147973a 0x162c2b94385886e 0x246c003443f876a) (w 0x125c0aa445383d2 0x19245f4448381f2 0x16d42538be49043 0x1964185830d0cb6)) (q (w 0x23fc3f945b58c92 0x23fc44548738fea 0x7c4405489f910e 0xe2a457c80f0fc2) (w 0x22c6486821d044a 0x196c32487450fe5 0x299e4ca87c0919b 0x84453fc5e31251)))) (q (q (q (w 0x26525cdc59916d3 0x3f42384b9d8652 0x1745d58ba8979f 0x26943e687db0456) (w 0xcb43e487310f9e 0x25a4129825913d2 0x269610382c1132a 0x26943e280b30fe9)) (q (w 0x1f02059c207177e 0x2ea63d589a5925e 0x1eb2059c2210166 0x23425d5c221063e) (w 0x179c16182b50226 0x94c17c86a10ba6 0xb7411883b50cb2 0x1ffc404880d0c92))) (q (q (w 0x203c3e387e1100e 0xc7c3fd88010e72 0xc6c42280b31756 0x884103848d092e) (w 0x2ce31c86350646 0x1f643ac8857013d 0x172c25d8a150bc6 0x227c46686490cb2)) (q (w 0xb742da484590e6 0x2094429888113d2 0x21cc45788450fae 0xc8c18f8635040e) (w 0xf405983af07fe 0x5c422b8bcf071a 0xf624b831b0c72 0x2ce40582110f59))))) (q (q (q (q (w 0xf607e803d05d1 0x5421d7c04b156d 0xf423643ff9746 0xbac0a3403d81fa) (w 0x179c0cd892112a6 0x197c2e58b13146a 0x1954523899b1656 0x73c14984cf0e6e)) (q (w 0x72a422ca5b058e 0x1924468834b021e 0x197c32d84050c8a 0x14bc28886ad0dae) (w 0x28d452386ad0e1e 0x72e0e7852b0336 0x19bc33a829315e1 0x1b5e1628a2e8697))) (q (q (w 0x11ec23c811302cd 0xfbc1fd85ee90e7 0x227e4c3880687df 0xd0418582990ce1) (w 0x22be06b89868533 0xda41b581b514c5 0x17dc5e848cd9656 0x285618d876893d3)) (q (w 0x187431285ff1539 0xc340ca8672945f 0x89c13746738686 0x9be16e82f50616) (w 0x19c41b4861511b1 0x1bf251ac32f0c86 0x7a403e4ab783de 0xba40a78151044a)))) (q (q (q (w 0xb4415e88d09627 0x2eae18d878e9747 0x2ce4575885d08fd 0x163c5c3485d821e) (w 0x2efe282847e970f 0x2a4a5e8c1111171 0xcfc56f4a938c9e 0x2f96168825695bf)) (q (w 0x2fa62ff822f0ae9 0x3c00b838908d5 0x20321fec3fd0032 0x202c3e387ad124e) (w 0x242c10d838a97ff 0xe2e5e085a9164a 0x2f844688a63157d 0x233255fc5cb1656))) (q (q (w 0x23045f08abf0666 0x269e07689a6919b 0xbe417a8197022d 0x56c0ae8826822f) (w 0x209e327830d00ae 0x10d4346805d07a9 0x205640a88d10d52 0xec2592c4cf17ed)) (q (w 0x108201bc0370836 0x22a21d8c64f04ea 0x1bc2104c209041e 0x106e2e58a4d142e) (w 0x108603b85a704d1 0xbe414f81111029 0x18bc2a7854d1142 0x10fc35085750a0a)))))))))) (q (q (q (q (w 0x168411883b50ea2 0xc6c49787e08d43 0xed442e4751901e 0x2e6c44248158b16) (w 0x191c293828690bb 0x172c32c865f0c4a 0x9c3c142878bba 0x300607e80f110da)) (q (w 0x30c253817502c5 0x3ec1b586590cb6 0xca416e82f7061a 0xd0c5f541638c92) (w 0xd0e42e888a82eb 0x2232253c845149d 0xc744f248458c72 0x203442283230f46))) (q (q (w 0x21745b9888a90bb 0xce45444845908a 0x2cac46c840b0526 0x70439b837106d6) (w 0x28d43fa831b0f46 0x223442d882d0eba 0x27dc6144339901a 0x217419187a290bb)) (q (w 0x203444683391116 0x2da45258c2a8673 0x26ec3df88850b32 0x1e0c24b82e9030a) (w 0x2234422887f0672 0x23243df4339901a 0x3e43c18c010f46 0x13da4ddc80d0672)))) (q (q (w 0x4d40818303064e 0x26ec10c823d0f06 0x1c6c3d187830382 0x33407f8c0101f2) (w 0x21b219cc80d0672 0x203419c84f7866e 0x2e7c5894339911a 0x203447384f7092e)) (q (w 0x394446884510fe 0x13de19c8783023a 0x22fc3df84e90685 0x13dc0388497030a) (w 0x211443f880d0f06 0x222a1a1c339111a 0xc6c19187f5146a 0x27bc80d111a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(3,139653010686105),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(15,69822948237334),(17,468400752277372933),(19,5704785945),(24,972865490711134341),(25,900812295524974729),(27,125358554259597),(28,70125076996477583451422869),(30,9408830386621304250521),(41,69825297104947),(43,571991241496346666),(51,9740061028098951421956),(52,9740205143287027277828),(53,9740205152083120300036),(56,1026937271796375576),(60,941344691298836612),(61,70125076996477583451422852),(62,900812294115631236),(71,14942214005766452543494),(78,95668115996806),(79,2150175605558407404426254113759238),(85,1582208708279871308746537518120969),(89,1026926279431553061),(93,62870636635070971071570060),(100,100065961246871),(106,454903696485195781),(108,3837377677625947004933),(111,6899906535218853699734),(113,463926292661215268),(116,89070979162196),(117,7859155249146438557843),(119,6420228132309881241733),(125,549474892626935839),(130,382823562593116179),(131,30239120105491),(138,10256632915856673923090),(139,84023517550922875531362322),(140,25692736069540179337207812),(143,1144003376062832766),(147,963863240063991894),(148,963870386419859607),(149,963870386419851410),(159,972894628843036818),(160,53198971810228306418278551),(163,9408974484761915957273),(177,4612037335486569078839),(179,3763460089245669244944),(180,126456387567718),(186,572010482949677085),(192,382848301470531604),(194,972894629782691993),(196,3252489),(197,53332488216599),(201,571991241227755547),(208,972864940955304072),(210,11007107219),(211,436900846606229533),(213,139653010940059),(214,7379557909382296707220),(229,20937876475001057692959566288476381200),(230,436871705521192977),(232,8412706208291128705224),(234,1947304459941199242945950717706246),(235,864784048261840960),(239,6235706646178032681105),(242,869292046204256390),(247,3252549),(248,8389435451),(252,20937876472523665571584985377678688262),(254,4501374879394500468758),(255,56628808589347),(260,2150158270771006118232481115291654),(261,486445941138989091),(265,3837377684775725506565),(273,1031434826929193093),(276,1582191373794258791636246970105860),(278,571991241227886633),(283,10846928735012546469922),(284,10847144907794660253730),(292,95668787273890),(293,1035923583082487970),(294,1035927981531652258),(301,14351864145614343290884),(305,1318977),(311,6051266209990364848183),(313,69823149596707),(316,8633932013241286017178),(323,309516444992059370524568199196),(324,126457259761731),(331,34636696854548),(332,572024226845179951),(341,16040902827),(344,129758144225455),(358,53332622581777),(369,16912474191),(377,1139539363417989148),(382,571989591960371222),(392,4501424438782214946858),(393,76773541783527192697798782),(396,572014334193483838),(411,8523522113),(412,9371981922924145819750),(413,119686534117683002794442758),(417,9371981922924145459224),(420,1582186424452580546205703156662278),(421,21103725730898245409430911948840632326),(424,869299743725060230),(425,6752228991040648011912),(429,842273747377660054),(432,76773652301831256272199709),(435,35738087776288),(447,89070240825411),(450,2576088873354274881393448492187654),(452,887298196832829572),(453,69218973125754595669385362),(459,1159778962943530988709957474658654256957014020),(462,11953868503918762827780),(463,11953940561512800755716),(464,11953940565911115702276),(465,8634067138275356352713),(466,1044961021390299300),(468,138546988621889),(470,954875284611965060),(471,118757524668551),(472,572016533485404219),(475,179226167279687),(476,179227241021511),(477,3763523139640452431888),(479,14362935495),(480,8191327264457475932294),(481,15436792007),(486,831928350939022313381222023215),(489,3837386685926861209608),(495,3837386685926659637270),(499,90067814621112394540400669),(500,14942340130748496445506),(501,1134996176808091772),(502,923326993851793540),(503,15906668763),(505,53332488200209),(506,495453136836763657),(507,986377388634980484),(508,1058434982672908420),(510,8634067138275356352716),(511,65289890285392777876488328),(518,9298122851643283415063),(523,1040457421158686884),(525,1783494177620344898),(528,8523301078498788278425),(533,1053963823134769180),(534,105565397893184),(535,8449599696438547783828),(536,486444291670220836),(542,436899746289295377),(543,463924643527991334),(545,12396644407632368042000),(548,114912656949392),(549,51682885672982),(553,9371729704300569567366),(556,3837377677628765667349),(560,144295842330118957532808900163662967341062),(576,67405547480326508163293320),(577,1013427024885391496),(595,563003284097572889),(598,10404346509174138716187),(599,409874299294556180),(600,499958389288804420),(601,9372085469425919598647),(606,572010485097168925),(621,141304291393633),(625,69521130735110421138382876),(626,1031445275377049801),(632,1139539363417989216),(633,1044928033289470001),(634,4685909891718998056985),(635,1144040762075488358),(636,9298154428528259072029),(646,12913153249393756520478),(647,12913288357932669026334),(648,12913288357382577635358),(654,1144037465621479582),(655,1144036915530088606),(658,20771155050723648655206415468081823750),(680,14499618279578013556770),(684,574473094970082794893888233608),(704,486445391383535689),(705,495452590638030889),(707,109962437927015),(713,55531847360577),(719,495449290224042025),(730,2535538910334321797260562628231196),(731,549500184615862322),(734,1343509),(737,123155771826201),(738,1139539363216588858),(740,14610312254268725903426),(741,1024107),(743,8389484645),(747,973052306676266550019525984292),(752,68726255485005),(758,16913375460),(761,69827377766485),(765,18444864046566870888793636277804122116),(769,26391030841352),(770,572024230066503727),(771,436896998315237396),(772,13503584176538450182190),(775,131407344877742),(776,139654017663150),(784,3579051173862111920148),(814,4612172464368527310884),(825,572024226845179935),(835,12913288357932669026327),(836,14647093138680357363716),(837,14352044320389790793794),(838,14499438098204019703812),(839,105563653374016),(840,14647012050793696116740),(841,8412688192242479046804),(842,14610172612439680614406),(843,14794766178158820032578),(844,15089733908562725355524),(845,15089787958356128956422),(848,2089328375840758014932640925556742),(849,3350793),(850,3350797),(851,14351918195407746891782),(852,14462598659850004201478),(853,3187039),(854,14794640053176776130566),(855,972894630923542681),(856,149741523498488979248837703033949887004678),(858,3219781),(860,572014334193680422),(862,3252503),(864,90067113599800497121017868),(866,3984965149814021595204),(867,1947304454500553425822304321011718),(869,3350821),(870,3252519),(872,3350823),(873,3219755),(875,6778331174),(876,89070240825351),(878,14499618272979467206722),(879,837765198806908986),(880,3318085),(883,3252551),(884,2679079),(886,1062976521021759651),(887,3318111),(888,14610298737421724516418),(889,2150173130585465956269840052797468),(890,10884011393588184809488),(891,15053020595190753755202),(895,89070240825423),(897,46734747738132),(900,125905155538984),(904,1144003375592931454),(905,1026909785281298532),(907,729668911339962396),(908,2150187987981889525463080228667396),(911,963859390498111574),(912,864780198695960640),(913,819744202422255670),(917,954852191243370580),(923,8523849820),(926,729666712316706840),(928,1134996176338190460),(930,8389435484),(931,866596112242180292797012377630),(933,66498779121444518171295876),(935,1053962173800874068),(936,138551351287872),(939,2760969),(941,14610384315710249123869),(943,549494685379813411),(954,549497985189953586),(956,9335106465120168443968),(969,100616455241791),(972,55313042184282602243350566),(984,309514329150460072294183280646),(986,100609542119447),(997,57181383295024),(1000,9335047913369357680668),(1010,837758600931737658),(1012,35737819144217),(1013,12752183431),(1022,8560320691077555454084),(1025,1153060608197435597),(1034,77380660758732454326886425),(1035,125908377215145),(1036,59380607877185),(1037,572016533284118608),(1039,468404600568045576),(1040,2535494342074613157980039253737478),(1041,59380607877161),(1043,172876403707588198608537414690264666128388),(1045,14757827656764711682078),(1047,382846103252606981),(1049,1053962173263609884),(1051,1157564200911634496),(1053,1139539913710534820),(1062,7010586999660775391376),(1064,15302459497),(1066,3837341646082565283910),(1068,905319193217540233),(1070,76473044164912433825292313),(1072,59380540940329),(1074,8560320675132556468360),(1081,252568180981081323446043262992),(1083,139098690371612),(1096,532542),(1097,1031445275444158665),(1098,436899197472735261),(1099,53331481591837),(1100,423386197889835030),(1101,436896996973273119),(1102,468430992672481327),(1103,529896368832440870771531915284),(1104,54429986775078),(1105,4058752127206357917737),(1106,1139532766214004890),(1107,8389492795),(1108,2150158270771006118228631549427716),(1109,53330676531225),(1110,8560320664682497744916),(1111,3579060210200169652249),(1112,8523427203479959560338),(1113,4058752127205888016406),(1114,193140408490553001469529890820),(1115,1062977070777934025),(1116,47834460635158),(1117,860289793879400594),(1118,68727664713757),(1119,990910679572750483),(1120,4362526767),(1121,4058752127208773836841),(1122,122604070322286),(1123,35737349365785),(1124,35736879603737),(1125,572010485164728352),(1126,37781809852305973625200646),(1127,12950091770787864870978),(1128,2150158270771006118235229424582662),(1129,572024229194063927),(1130,1031434826929193113),(1131,959377231817392264),(1132,8523849836),(1133,486445940870610961),(1134,572024229395619902),(1135,486445940870750225),(1136,89070979162136),(1137,572010485097603098),(1138,954858789118541908),(1139,15369314452),(1140,59380540940324),(1141,534855083154316699033710788742),(1142,117108324352147),(1143,3219739),(1144,436895897662758932),(1145,47834460618772),(1146,574473094970082794893887996036),(1147,869295345141883030),(1148,499933647189983279),(1149,855784545857069206),(1150,118779397026608461018873860),(1151,56631627382820),(1152,6752301057431852834952),(1153,1044961021927170212),(1154,69823350890544),(1155,990910129817329812),(1156,8389361723),(1157,1044961021926908037),(1158,1040457422299799716),(1159,8389607525),(1160,8523849829),(1161,139100435202102),(1162,8523364146487770816665),(1163,9445872501803569422468),(1164,9445872431976057217044),(1165,869290396399902854),(1166,105014165512240),(1167,9371810715761507786807),(1168,2555776747748960717202868393869318),(1169,9445602264932320223377),(1170,1139531116543770772),(1171,56631627276329),(1172,563009334029361188),(1173,12214222855),(1174,8523427183136846692516),(1175,1024059),(1176,463904850171019305),(1177,554002134774620196),(1178,4058752127208773902383),(1179,1044961021121560709),(1180,328785314464317460),(1181,32439284391977),(1182,468400752277266437),(1183,1062976521021759652),(1184,328785314934104084),(1185,532512),(1186,837769594772398121),(1187,454911396825079828),(1188,69822948237350),(1189,92362869375004),(1190,617050326775963684),(1191,486444290798067748),(1192,3579096243393221804052),(1193,628911625031406149845175746576),(1194,35738288889881),(1195,292766415063326745),(1196,76772397923216651433992221),(1197,6913040425),(1198,4362559543),(1199,53332488560672),(1200,463906499706937385),(1201,68725651447876),(1202,4362412064),(1203,468410098126192648),(1204,35738087776304),(1205,50583374045204),(1206,9371909829040116768788),(1207,6913040420),(1208,53330676416541),(1209,128655344148651),(1210,4362313753),(1211,1143983582906687513),(1212,139654956515454),(1213,9297731038478856626239),(1214,53330676359197),(1215,139654956302400),(1216,69825901404230),(1217,6510092317),(1218,391843406298685460),(1219,3579060193705750372372),(1220,436899746758762521),(1221,463926292795432998),(1222,391847256133091353),(1223,1582191373794443236556237485244420),(1224,67626139820052),(1225,68725986992148),(1226,4362584105),(1227,423386199433338905),(1228,68727664812061),(1229,68725986779165),(1230,7010586999660238504073),(1231,139098421936152),(1232,83016819294246),(1233,237708063994631467303230963718),(1234,138549739872296),(1235,972894630923542675),(1236,7969714099905612546069),(1237,7969885235041178214486),(1238,2576128491667288936085706539925510),(1239,743151117483188232),(1240,69827377856604),(1241,7969898756287098986644),(1242,91819354808370),(1243,563017030879158357),(1244,3837386668332527419400),(1246,391843407506751513),(1247,68725651447828),(1248,58830785101883),(1249,69825901404198),(1250,262472608100405034160608231430),(1251,55531042054180),(1252,1053962173263904832),(1253,468396903650959368),(1254,328789163828871193),(1255,2576128492272046993798200480104454),(1256,436899744678412305),(1257,250093812170447533423001124868),(1258,69827176489022),(1259,1139494277131804696),(1260,2576128492272047016320048250077190),(1261,9298122853295369928733),(1262,129757943210147),(1263,138551015473180),(1264,69825901084731),(1265,118477608307068424572575750),(1267,436895898602283033),(1268,58830852251718),(1269,131407546204334),(1270,486445941139456041),(1271,572010484829003835),(1272,69825901346878),(1273,17614096571487847502423012084151386128),(1274,436896998315237401),(1275,571992890763616281),(1276,75318694191124),(1277,120960976674843),(1278,1062976521022054601),(1279,69822948040727),(1280,53332421550100),(1281,58830852235300),(1282,69827176489054),(1283,69825901109307),(1284,51682885673030),(1285,32439284260889),(1286,21103969149527676949783973099494047750),(1287,8523309103),(1288,468400752277348360),(1289,69825498406943),(1290,102814537973784),(1291,8389353557),(1292,69827175915551),(1293,136127071398036826470888273034426607255556),(1294,52232909922324),(1295,571989590349651988),(1296,35738087710761),(1297,391848905669009433),(1298,5704802324),(1299,60480388137001),(1300,11274821639),(1301,57177356419080),(1302,6571758233337262296218131197403161),(1303,17946687568739808141420639915704778758),(1304,60480119676993),(1305,53330676359193),(1306,69827377504315),(1307,6571802793738510381642197017845764),(1308,1360489751789420792851608668341622488193613828),(1309,58830852235305),(1310,46734680629268),(1311,2190757757739575665019350268755984),(1312,262469585527588075253608267780),(1313,139101106339868),(1314,16979066908),(1315,2147688455),(1316,468430990793293859),(1317,69823350923305),(1318,8389304397),(1320,139098421985304),(1321,423386199232077855),(1322,60480052543526),(1323,139100703686714),(1324,10256772556582583205911),(1325,53330676416537),(1326,184663529318678545),(1327,9335007334242661654569),(1328,463922444504834121),(1329,2535524053240387856300673834663942),(1330,4058752127208773771305),(1331,1134999473396129854),(1332,119686534126683053747281926),(1333,468404601037856803),(1334,4362280977),(1335,727947130257991412769911849000),(1336,8523358267),(1337,6510092313),(1338,108311895253074),(1339,1024122),(1340,7248609359),(1341,6174711875),(1342,574474000999981850562608422937),(1343,68726456885284),(1344,68727664771149),(1345,68727664713805),(1346,69827176521790),(1347,3837251568591855493145),(1348,20771013044145257318815118404299726854),(1349,35736879570961),(1350,60480119693379),(1351,76473118411316372855619747),(1352,68725584339012),(1353,69826370822199),(1354,130299510718512),(1355,549493036112338963),(1356,257510570782376071020819980296),(1357,207996898847158477818741964804),(1358,237708969987889299084955287558),(1359,1212453),(1360,486447590608248900),(1361,148635831811342344),(1362,68725181472797),(1363,499956736397221924),(1364,454910297112158237),(1365,68725181227028),(1366,68727664812117),(1367,1135000025904070780),(1368,572013781484757033),(1369,68726389776425),(1370,38387305919409498479984711),(1371,2761029),(1372,106115354804252),(1373,391847256132993049),(1374,9777152703221035737092),(1375,309508586310090530989908664326),(1376,1764762774112797123438590556241924),(1377,3837359656632313913361),(1378,51133398310982),(1379,184665178854596613),(1380,139101643276346),(1381,2150175607069896720337866078683142),(1382,4095668133902408007748),(1383,121501874036756),(1384,215510050996295),(1385,212947450041573385342862540804),(1386,14290539729910203940206604704790134788),(1387,67103352950386161659338793),(1388,139102582915130),(1389,1135009372893569078),(1390,959377234703098004),(1391,65289927259935271817797687),(1392,141574580437425411345925012702853777719300),(1393,436884902143983641),(1394,4058752127208774099017),(1395,69825901404225),(1396,69826371108955),(1397,4058752127208035762198),(1398,11073806437),(1399,14832099453),(1400,2576170576490284032236265043787782),(1401,21103583761458660083450233115375697926),(1402,534838459649448147600464486438),(1403,120960776315033),(1404,534854781217969167059612000392),(1405,7969754636150751002769),(1406,53332622778400),(1407,314470320990737138909272211462),(1408,887268507200053349),(1409,14295531673),(1410,5354813648654648176182131672875017),(1411,68726725304412),(1412,120960776314901),(1413,463918595744276488),(1414,15369183365),(1415,572024229798092847),(1416,752161617890566214),(1418,572016533216960585),(1419,2150185509078721673959301611405318),(1420,1582191373794627758048966672064521),(1421,7121204404911619604625),(1422,554002134774620228),(1423,69827176415279),(1424,53330676359185),(1425,118782532991115391225872388),(1426,8389402653),(1427,17614238560734473457059873699916021766),(1428,3837377678728411848740),(1429,8389353501),(1430,8389402715),(1431,7969961801734012739720),(1432,959355791273533464),(1433,4362313745),(1434,973046562987099060803037364230),(1435,3800421139085892444185),(1436,391851654649405465),(1437,3984965149813551734804),(1438,3800421132487614578713),(1439,14462814860124271362078),(1440,1153027620231053345),(1441,8523472958),(1442,53332622319625),(1443,563009334029361220),(1444,59380607361033),(1445,486444290798067732),(1446,572010485097562141),(1447,572014334193713190),(1448,53332622934089),(1449,3984965149813551693844),(1450,563009332753702937),(1451,572024229194113079),(1452,57177826205703),(1453,69827377766429),(1454,68727664844892),(1455,7951019038277249810684646955024390),(1456,68726389776420),(1457,8117540287060575830148),(1458,69825901060151),(1459,116561118134321),(1460,68726456885289),(1461,139100435169308),(1462,1144007225158811774),(1463,15052975561944064507934),(1464,6494015113553259995281),(1465,1040509),(1466,68916741670833345115881609),(1467,65289853238757501162004578),(1468,14832083052),(1469,887299847174111366),(1470,83018967064646),(1471,163418362088262686699541282820),(1472,954875284611965077),(1473,972878135094829192),(1474,572025878663061566),(1475,3800358068347996520473),(1476,1044961018638409861),(1477,138554506059980),(1478,4161200135),(1479,1062975420436652201),(1480,60480119676975),(1481,60480387555345),(1482,495452589698654230),(1483,534854781218009700555769921681),(1484,3800421132487614603289),(1485,8389435433),(1486,35738087776297),(1487,1031443076219478164),(1488,900812295256481924),(1489,2150158270771006118236879430336518),(1490,11342651525),(1491,139101106339898),(1492,138550948724776),(1493,105565666148380),(1494,59380608049219),(1495,139654017663153),(1496,391859901523484697),(1497,31433842382079912317231127),(1498,8449599696438547390597),(1499,237708971094869580593655521284),(1500,101553827599752209413570576),(1501,247725469846380563),(1502,486444291670482980),(1503,436896997308620822),(1504,1031441426146468004),(1505,3984965149813551734820),(1506,990910679572824198),(1507,1135033558458220645),(1508,436884901942714397),(1509,3837386664484639416328),(1510,57179973951495),(1511,120960574849181),(1512,391859901523484691),(1513,15053106174029839581250),(1514,436900847075696665),(1515,69823350890537),(1516,57177356419108),(1517,14361993223),(1518,8389361741),(1519,119988433544692036161126406),(1520,8389238813),(1521,463922444504809545),(1522,468396903785177096),(1523,391847256401567769),(1524,468430990793367593),(1526,119686534126683053747314694),(1527,89070643503128),(1528,68725986992187),(1529,1806012176227016782),(1530,2535551290036946105958170873692166),(1531,1024092),(1532,68726859563056),(1533,50583642480660),(1534,116560715817044),(1535,8486529200186765672512),(1539,12818325545),(1542,2535494342074613157971241952583686),(1544,864780199165861952),(1546,7379400247656378327068),(1548,104465886789671),(1550,117656267792451),(1556,139103656788026),(1559,11007107205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482633,get4 s2482633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8c42e8bc71109 0x20341a1888d09ee 0x22345258c2889ef 0x3b427b88e70f7e) (w 0xd0c013886d0672 0xc6c3d1471b901a 0x1fd44b281c10f07 0x222c3df880d146a)) (q (w 0x3b427b88e70e36 0xce41a1802710da 0xce631c880d111a 0xf721a1c0e506a5) (w 0x2d1a1a9c0f5122e 0xc8444544f78bc6 0x1fd238dc92f0672 0xce619c871b062e))) (q (q (w 0x14aa38dc4c91311 0x18045c847a3836e 0x211626a8bf68f7f 0x1a2c28883450c09) (w 0xe7c36d86ab0d4e 0x2a408580250802 0x2644295871b079e 0x4ec09a88f11402)) (q (w 0x1fd2302c4c901ae 0x222c2ee8317114e 0x6cc09a46ab8642 0x193c46941b38216) (w 0x8b61a2822c8db7 0x208a38dc2c51279 0x12ec32b48238bba 0x25743fa44bb8c8e)))) (q (q (q (w 0x1aac40683390fb6 0x1d7446687830feb 0xce43ed885b105a 0x259219cc6ab101a) (w 0x230460646ab850e 0x1fd419c81688ebb 0xce6246846c82d3 0xd2e57f834b0c39)) (q (w 0x23da3c1c4c90f45 0x9920a1c91b0286 0xccc54e47a380a2 0x5a44f887668fb7) (w 0x1cca3fac63b0c6e 0xcdc39547eb8fd6 0x20b607c83ae901b 0xc8c38b485b892e))) (q (q (w 0x4c4aa8bee90bb 0x21b442d880c90db 0x24008831b0e2e 0x2e1400d486d8026) (w 0x1c8418e876310da 0x1d4c3f58327069a 0x4c00480110c7e 0x26436f86390ece)) (q (w 0xd3639980970122 0x193c31e89d502d1 0xc9c1a686390ece 0x1ccc025804d0606) (w 0x1d2401f88cc869b 0x3e419c47338e7e 0x7cc07883ae8fd7 0x1d4a436c0970122))))) (q (q (q (q (w 0x132427d896b090e 0x3340788717034e 0x12c390886d029a 0x1cac00d804f0092) (w 0x4c0088009105a 0x25ac4d5852a90db 0x1c5c264804f0096 0xebc0d881e1019a)) (q (w 0x124025886d02a6 0x24416872b0036 0x25421d7c0130022 0x11b2416c997021e) (w 0x20b438b88e501d2 0x4c0048011130e 0xd3404c80970122 0xc9c13c482d896e))) (q (q (w 0x1b7c3fa80990026 0x14740d586db07f6 0x25c04886370ece 0x121c27d834d0132) (w 0x1d8a0d5c04f0096 0x22bc26387170646 0xc743b142798e56 0x33423682788a3b)) (q (w 0x12dc0d58753105a 0x2fbc00480110036 0x9e61a68013075e 0x1f943b1899b0e2d) (w 0x4418b8321063e 0x6c3fac0130012 0x20b600980090022 0x72c28e486d8e76)))) (q (q (q (w 0x24419483310dbe 0x72e1a68099012e 0x23f41b782910d51 0x13f405481cb05f6) (w 0x4e4295852f0042 0x73c44d88cb026a 0x1d2401f810f10da 0x24008801b0e7e)) (q (w 0xd3400983af17de 0x1fd439d41cb84f2 0x6ac3a94279839e 0xb42aa41ab8396) (w 0x1ba411c41cb91d2 0xc843b142fb8772 0x4c13c801a875f 0x4c5f780090022))) (q (q (w 0x147603289b884f3 0xc7438b84a70ec5 0xdac19486df0636 0x24400980090022) (w 0x6c1a68099012e 0x24390827917de 0x9e641680130022 0x52c0f981870079)) (q (w 0x25c04880490096 0x1c0d5849901f2 0x95201ec82d04f2 0x52a053c253014e) (w 0x784024804b01e2 0x78618e86de8357 0x4c004801110b9 0x116c0158b7e8dd3)))))) (q (q (q (q (q (w 0x18c416f82e108ba 0xb7e1a6873f007e 0x2fc06e8bf30d6d 0x26fc3b1812d0e92) (w 0x1d8a06ec763098e 0x131c4b146b7937e 0x1d8c3fac03d0e56 0x24008801b0dd2)) (q (w 0xac35b485d8026 0xb7c17b885d01ba 0x1cac2638279025a 0x6c3748763007a) (w 0xd3400980090022 0x443fa801a81bb 0x274216fc0130012 0x102459388d106ca))) (q (q (w 0x2ab450b865f0c8a 0x374198833305be 0x1cfc3a4803f0e42 0x1ba43b184c7069a) (w 0x4400d803d0e56 0x1c5c0d580130012 0x4c008800904f2 0x113431b875281bb)) (q (w 0x1174066814a8357 0x12c00381f30356 0x9e404b80910092 0x6c06e84c902e2) (w 0x44004803d0e56 0x52a01ec82d0026 0x6c4397826505ce 0x25a41b589950566)))) (q (q (q (w 0x4418e87e50652 0x12400980090096 0x1d8a026c34d009a 0x9c393804d0e66) (w 0x78c0a5404d869a 0x1c9c026871711c2 0x240258011004e 0x13601e80490026)) (q (w 0x1f943b18aa50e2d 0x1cec18b8321063e 0x4c0048011009a 0x37618b86de809b) (w 0x190c32781e10ec5 0x121c27d834d16ae 0x18dc3b3804f0096 0x25c02688e50912))) (q (q (w 0x6ae01e80910132 0x6ac39d86db01b9 0x121c31b84fb0ece 0xd34027804b0912) (w 0x25c02688e5007a 0x120a025c0910132 0x18a453b404f83d6 0x13c5f7810f08f6)) (q (w 0x26404b804d11ca 0x4c024803d0122 0x3760258753069a 0x196c28784d7119d) (w 0x192450585cb1656 0xc7c3f28717003e 0x4c0048011062e 0x3741a6873f0e92))))) (q (q (q (q (w 0x13c5f7810f0a42 0x25c02688e50e76 0x12401e80910132 0x12c3a9834d0026) (w 0x7e2024c73b075e 0x2304536836b066a 0xc6c3f487170382 0x288c36f831d0ec6)) (q (w 0x4c0048011021e 0xf4290873f007e 0x1d4c0488099012e 0x261a680490096) (w 0xf4004885b0e4d 0x26404b804d11ca 0x12fc5fd40098122 0x4e2b486408023))) (q (q (w 0x16aa01ec5690b5d 0x15a42d6403f8ad2 0x12e2b483c28093 0x932026c57902d1) (w 0x15a4307404f8ad2 0x25e2b4824a8123 0x5a204cc5a302d1 0x169c0b440dd8c7a)) (q (w 0x7862d281688357 0x5a20fcc63b02d1 0x15dc0b4424b8c6a 0x9161228168849b) (w 0x5a213cc60d02d1 0x8fc0b442df877a 0x90e1218168847f 0x5a21a6c92d02d1)))) (q (q (q (w 0x1bb40b44365921a 0xef64fe8168875f 0x138a1e1c91502d1 0x105c0b444838ad2) (w 0x121e53e8168882f 0x27aa144c5690511 0x22c40b444e38ad2 0x108621081688aef)) (q (w 0x5a22bcc56917fd 0x15a41554169927e 0x13c439b87408557 0x14841fc8bc5096e) (w 0x2424486370e22 0x40c3c983188ad3 0xed42c585fd172a 0x1c8c511871e8b47))) (q (q (w 0xff22d2c6390c6e 0x169e290849709e2 0x1cf401380fd0e55 0x1c8c4c2871e8b57) (w 0x1c5c0e086390c6e 0x1cf406687110b56 0xa4c0868a888b57 0x231c595813506d6)) (q (w 0x33407487170382 0x236425b840b0e96 0x1bfc36c837f0e6e 0xdfe00480270e56) (w 0x1c5c07e8aef0e95 0x1cac2b4801b094e 0x1d041bf871f004e 0x27dc2e2401b8012))))))) (q (q (q (q (q (q (w 0x1d2c1bfc0e90e2e 0xfb41fb83f9096e 0x129e00480270e56 0xfb41fb83f906fd) (w 0x1c8a1bfc009004e 0x232c19a871f0c7e 0x1d2c27881cf1156 0x1cac1fc84a706fe)) (q (w 0x6e004801b004e 0x1cac09685ab0e95 0x5921bfc009004e 0x4d406184ab0b4a) (w 0x1aa447782f302fa 0xdc4149852f015e 0x1c441b5819b0db2 0x13c40e784b70a56))) (q (q (w 0x9c395801b06fe 0x30e00486ff07f2 0xbcc31c8bc90e45 0xfe4013872b09e2) (w 0xfe43a585c50012 0x9c39583ed07ee 0x33406141658012 0x1d02061c71102ca)) (q (w 0x30c3888639028e 0x169c406401b8036 0x1c1f683f707f2 0xd8c00d873d0cd2) (w 0x286429540c38012 0x8fc02641478a0e 0xbce1db8a4882cb 0x197a1bfc4cf0cbd)))) (q (q (q (w 0x2404e43ed898e 0xd460048350813b 0xfda1e0c0090781 0x241c443f78012) (w 0xfe60048b628713 0x23aa0f2c00903c9 0x2448d44a78012 0x16960048bc48ad3)) (q (w 0x2b7a2d3c00916f5 0x2422945ab8012 0x26004814288a7 0x7a05dc2d70175) (w 0x48404e4143821e 0xed458885a28b5b 0xc0a2d1c5fd0b0a 0xddc0f285af8242))) (q (q (w 0x17161a8837c86ef 0xcb619681b506d5 0xe8a1c5c4990715 0x122c23543a389e2) (w 0x13c619088808917 0xafe15f833106dd 0x1dfc2e183231101 0x1f5a1b7c4f11012)) (q (w 0x18e4003460d92ba 0x1fc4306836f09e2 0x22042788809063a 0x15dc0768b9e800f) (w 0x13c626a8b5c86df 0x197a2bbc33f13a9 0x26740a5460d89aa 0x23dc58d856906a2))))) (q (q (q (q (w 0x18e45b988828c1f 0xc5c3f84635800e 0x25a43f8463b8c92 0xc6c16086350fae) (w 0x18f63dd831f1012 0x20943aa8be10eb9 0x1f5c3dd800710a6 0x18ec32c46358c6a)) (q (w 0x1c2ee80070c77 0x18f43cf86351012 0x18f624c8b9e8c6b 0x19060038b7908d9) (w 0x2ef235bc65f000d 0x12641748841040e 0x135443486410c4e 0x19243f8831b0f3e))) (q (q (w 0x1c35b8659000e 0x1ade0f38afa8c83 0x18d236cc5a9126d 0x178c320463591ce) (w 0x18d6003863510fa 0x21a407888450f3d 0x18d631a800701f2 0x1a22320ca5d0885)) (q (w 0x2f843ad802d09aa 0x189c2aa85570cbe 0x1fc2344c5910cb2 0x1b7e32c86490636) (w 0xb142ce80270d55 0x1b7e36f80068d57 0x5c42e1863b1011 0x1c2ee86350efe)))) (q (q (q (w 0x170c36f879e8b87 0x110a003c0070bba 0x170e200839d156e 0x23da31ac21905d1) (w 0x5062b482410282 0x2b2a137c33f04dd 0x18ee297852b015e 0xef236fc3351685)) (q (w 0x125400343bd8bd6 0x1a063408006892b 0x1a33fc67f000d 0x13a4003467b8cf6) (w 0x125e24b800689d3 0x1a277c4ef000d 0x13ac00341e383c6 0x1116222800689d7))) (q (q (w 0x1a276c4ed000d 0x145c00344e789ce 0x145628a80068a2f 0x1a28dc51b000d) (w 0x14c400345198a32 0x111e22380068a63 0x1a29ac535000d 0x126c00345378a6e)) (q (w 0x123e24780068937 0x1a248c491000d 0x14cc00344898912 0x7ae0f580068a67) (w 0x1a26fc4df000d 0x138400345398a72 0x144e289800689c3 0x1a0eec1dd000d)))))) (q (q (q (q (q (w 0x7b400341db83b6 0x7a60f4800683db 0x1a2a2c545000d 0x14fc003453b8a76) (w 0x15062a080068a7f 0x1a29ec53d000d 0x148424f40078a86 0x7ce29081f2893f)) (q (w 0x1a0a24ec5210939 0x13a43e845218a42 0x114e04a84528a87 0x2fa205dc1e70175) (w 0x12541d146838b12 0x14762c7851c8747 0xa622c7c64f0ce5 0xa4c1e642998c9e))) (q (q (w 0x19ce19f8a6e879b 0x1812344c5d50d11 0x29e41a546058386 0x109c2128a088697) (w 0x1b7c3e746e9909e 0x200412580dd10c6 0x13a43f546df8642 0x1bfe2ec861a8ddb)) (q (w 0x108c2c282c90c45 0x1b7c19088010852 0x14fc05c853a8dbf 0x1c8e04c88b68173) (w 0x88411280f900f1 0xd945cf83e107b6 0x1e624a836f074e 0x1e41b7c59b1071)))) (q (q (q (w 0x215a1edc5850af6 0x186a1edc3db0b22 0x217c21484230bba 0x1e21edc3db0dbe) (w 0x19a434240798132 0x17542c8861a8d0b 0x1b7c42f84290846 0xf441d3836e8853)) (q (w 0x108c1c683a71072 0x2f3c3cb436f884a 0x108c29484b7099e 0x1b7c42f83db084e) (w 0x10a442b436f86de 0xb8c431436f86de 0xf6e11081a485c7 0xb8e36f863705c5))) (q (q (w 0x54c1be812303c9 0x108e247807703d6 0xdbc42582e30dd1 0x1b741db89e885c7) (w 0xb8c386870b0dce 0x17fc15c862286df 0x18940518084884b 0xe541648217051a)) (q (w 0x18a418b845f0f1e 0x177449786590f1a 0x293437b86cb0d4a 0xb8c2e58a250022) (w 0x154c12789bf09aa 0x46066859b03ea 0x126c042c44707b9 0x25ac47984c9071a))))) (q (q (q (q (w 0x18bc17885728147 0x6400780c2842f 0x25a061c9c9002e 0xb8c45a40978402) (w 0xbc617189208403 0x1a52213c2e3131d 0xb8c378442985c6 0x1a9617186a68d2b)) (q (w 0x1aa2047c2e3011d 0xb8c35646a785c6 0x1a6e171869a8d53 0x1b72356c2e30ded) (w 0xb8c34b46cb85c6 0x1a2e171868a8d2f 0x27ca1f4c2e307d1 0xb8c2eb46dd85c6))) (q (q (w 0x1b7e17186f28baf 0x2342374c2e31471 0xb8c50d46f185c6 0x75617181d48de7) (w 0x1ac219dc2e30675 0xb8c57046b185c6 0x1c9e1718ac08def 0x2902230c2e308c1)) (q (w 0xb8c114472f85c6 0x1cce1718af28453 0x2d7a39bc2e314c5 0xb8c58b473b85c6) (w 0x1cfe1718b188e7b 0x1b1a1cbc2e3072d 0xb8c5f646c785c6 0xd2617183488e93)))) (q (q (q (w 0x2bc23a5c2e313a5 0xb8c606475385c6 0x1d6e17189a28eab 0x27a292c2e30a49) (w 0xb8c534409f85c6 0x1d8e17189e28ebb 0x2fd2055c2e30155 0xb8c454476785c6)) (q (w 0x1e4e1718bd28eff 0x20823cbc2e30f61 0xb8c104479f85c6 0x1ec61718abe8413) (w 0x16d23ddc2e3104d 0xb8c5d145b585c6 0x172617185c88f9f 0x1a8220dc2e30835))) (q (q (w 0xb8c14346a185c6 0x58e1718162850f 0x2332302c2e30c09 0xb8c34447d185c6) (w 0xb8e17186aa8d13 0xcdc355ca4b0fd9 0x1f9634884288faf 0x11fc02d84550a0a)) (q (w 0xed421d8b0b08fa 0xce445f83fe8fd3 0xa1c14f87b08fd7 0xdc40c785dd0c3a) (w 0x1ae55e806a8f63 0x1fc61ce81ef0d29 0xba23fac4df1125 0x53a400c0f90d26)))))))) (q (q (q (q (q (q (q (w 0x13b4061480981f2 0x190c4ea44e189c2 0xad41618426901b 0x14745c3881f041e) (w 0x21ba15ac23100ca 0x43c433481f8642 0x7b404e4821826a 0x23a406e482583ba)) (q (w 0x20b60d7853e904f 0x170a41cc2071251 0x18945a48025079e 0x84416282590ab6) (w 0x1dfa1e7c5910bb2 0x14320aec15d02be 0xc3436784ab0dde 0x12ae16e864f0ce6))) (q (q (w 0xda419486390fa5 0x20145b38a7110e2 0xc84497886e8a1b 0x2012286c50d0ce7) (w 0x1bbe4ae892f103e 0x244440fc63910e1 0x1fb4435831d10de 0x1ad439d48418a1a)) (q (w 0x11040128627073a 0x27b42ad843b0872 0xf3c116862504b2 0xb1410885910bb2) (w 0xe74370871c9097 0x10ec21c80250c12 0x9645538a3b0ab6 0x17641e786250c3a)))) (q (q (q (w 0x249c16282110b22 0x1f4440246e19096 0xc6c18b886f0f36 0x1f4c3a6881d063a) (w 0x143628687ed1082 0x191c39e811108f9 0x155432c85cf0c52 0xed42bf85470bc6)) (q (w 0x13b627686668b9f 0x7760ee8519000d 0x1caa28cc1e302a9 0x1b6421081a5047e) (w 0xc5c3f646d98442 0xc6c5fe886e9083 0x21c2427c3231097 0x19cc3f648538496))) (q (q (w 0x13cc3124673862e 0xf1421d87fd006a 0x5a42e381e10aca 0x70c41040358442) (w 0x1f4c074879b03f2 0x3343bd8245047e 0x16fc5d7834c81d3 0x9a41ec804d0496)) (q (w 0x15940b482e901d2 0x3a611086d903c2 0xd364028b6714b5 0xd601a80e91079) (w 0x1b643bd83210699 0x1bbc420880481d3 0x21bc06e87d30f2e 0x20f436c877b01d2))))) (q (q (q (q (w 0x1d3440e80350b36 0xa1c1b840358a1a 0x25c43cd40e98fa2 0xb141908323100a) (w 0x212c01ac0350f6e 0xa1c592879a850f 0x182201ac03510de 0x1be438e84430116)) (q (w 0x2f8446c868b07d2 0x208c30e8b2b0b96 0x167416283c5103a 0x297c3f64035806a) (w 0x21bc4298287863a 0xd63cd8035069b 0xd601a85dd0699 0xc844028b67118d))) (q (q (w 0x171c46c886e869b 0x1dec1258871069a 0x1edc11086d902d2 0xd63cd850d006a) (w 0x105c3fe803b11cd 0x143401a822103c2 0xd414387b6806b 0xd45b9886e806b)) (q (w 0x1f4a01ac84f10a6 0x1edc4b08a4b103e 0x1fb43398805006a 0x4f44264287863a) (w 0x99404a809b0552 0x20ea13dc97304f6 0x81413d83f1075a 0x1cac11e88d504f7)))) (q (q (q (w 0x69418e88e7161a 0x25a43e942a98442 0xc743f682870552 0x19cc4028b670a1a) (w 0xc8c463879a850f 0x2014143877b16ce 0x1ec41b442878ce6 0x2d9c143886f0553)) (q (w 0xd42c28673100a 0x2b9201ac74d103a 0x15412c42878b16 0x1ed42ba405585a2) (w 0xc662fe8aeb0632 0xd361f1841107c1 0x183a1f1c4e90ccd 0x2dc2208c0e5023a))) (q (q (w 0x23ec11e835105ae 0x2db430780f50e22 0x240438842d78822 0xba45b680f5027a) (w 0x2db416b812103ca 0x257440842d78822 0xc743fc87df0642 0x13ce1108b02882f)) (q (w 0x1c44547807710c9 0x8842798417161a 0x8f413d441787b6 0x204416489690fbe) (w 0x223c18e83210ff2 0x3417480f10022 0x16a442484570442 0x346178710801b)))))) (q (q (q (q (q (w 0x2042006c3db0442 0xc6c18b87a70fa2 0x20d43b2892f0ff2 0x3420b40118fbe) (w 0x219403b87fc84f7 0x223c0088b0d0e22 0x88422b800d04f6 0x2c0c438400d87b6)) (q (w 0x1fe2006c221001a 0x223c18b801183e2 0x9ee00688890642 0x7cc27487d1111d) (w 0x5540c384530f4e 0x235c24c811b117e 0x3e441a876500ee 0x9ec4088b0316da))) (q (q (w 0x12cc447411b8fbe 0x1a4c2cb849714fe 0x9ec408811b1092 0x2c0c10380f90fbe) (w 0x212208dc00d1112 0x204424b84990b26 0x222408d8411030a 0x46e5818b6d001a)) (q (w 0xe4c27885e31639 0x3444481878b2e 0x4213dc11b10e2 0x222413d87a70636) (w 0x34c3a54011801a 0x1dfa13dc55501b6 0x114406d8459041a 0x105e22d8463089e)))) (q (q (q (w 0x1a6426084d30d59 0x152c01480d308b6 0x2cec2ad8aa10c5a 0x11662cb83930aaa) (w 0x223c19187a70bb2 0x176444440118022 0xc8c4474463801a 0x12ce00688890bc6)) (q (w 0x13c600685911111 0xc8418e83611021 0x143618d87f886c3 0xc8c44789b70c92) (w 0x12ce08d88710966 0x14622a5c97f111d 0x6544e2451981e2 0x5f4297852b17f6))) (q (q (w 0x54c0a881b1019a 0x7e41d9848513d2 0x1d9c2a541958992 0x14bc0c881c9038e) (w 0x222441a87650a52 0x46c43884c9001a 0xe342318554890b 0x654242843307ba)) (q (w 0x1d9425987a7113a 0x1dc08d8871106a 0x151c31f87df09e2 0x6560fc800d1112) (w 0xc74408895d0ff1 0x183444744858642 0x14643d38463090a 0x21c431f87df032a))))) (q (q (q (q (w 0xb6a0cac0770236 0x8143d382a10146 0x8f406680f104ca 0x2e0c5b6871105d2) (w 0x2e94025801305ae 0x21c40ca887b00ee 0xdc440840a38236 0x6840aa81e50362)) (q (w 0x108413582e70566 0x28c0d588f5049a 0x1dc5d2800d0236 0x197c1b0888e8147) (w 0x118c25987a70992 0x28c24d811b10e2 0x209a0cac0dd0fbe 0x68617482070bb2))) (q (q (w 0x1e9c264896b019a 0x21ec0ca80130966 0x21c4051849b0926 0x28e00688890236) (w 0xe4c2b78acd0b01 0x21220cac3b50a8e 0x46c43880a30022 0x20d43b2800d1112)) (q (w 0x4618f8810801b 0x25fa051c321111d 0x2114447411b804e 0x204418f87a70236) (w 0x46e0068787004e 0x1e9c00689750f0d 0x22ac4ac85b484d7 0xb741948787106a)))) (q (q (q (w 0xc8c4ab87a685af 0xb5e3c382d7111e 0xb5c3fc831b04d5 0x46c3ef800d1022) (w 0x9ae11089028237 0xb5e18b892f0ff1 0x46e08d80a30236 0x25fc16bc2d7111d)) (q (w 0x27e413243619022 0x70411e88c70566 0x3fc07687a70036 0x21c417480cd01fa) (w 0x343c38361004e 0x209c08d41c18236 0x88444485e3040e 0x343c389770382))) (q (q (w 0x191431d400d86c2 0x17c5f2411b8cb6 0x109c59a86a68383 0x109c37382f286c3) (w 0xbce087810b0852 0x1c3a210c2c5170d 0x1a5c41544638d2e 0xb3628182cc890b)) (q (w 0x1b94365840b0c49 0x11e44e283b90a52 0xb34314864d0c96 0x140c23a8c1d11ba) (w 0x2b429440898112 0x7dc0fd82848967 0x1c1c26e83950d22 0xf5c20386970d2a))))))) (q (q (q (q (q (q (w 0xb345a281c70142 0x15ec0888b850112 0x89c2fa83b3009a 0x15b44e285290a5a) (w 0xbd414e862908f2 0x192c44c811300a6 0x2e3423a8c1d0cea 0x22628188dd0c9a)) (q (w 0x2ac03380050471 0x1a74367840707ae 0x1a9404788730ea6 0x27142bd85290112) (w 0xa741d9856d009a 0x17d417a8479044e 0x444314864d0c96 0x237433a80530226))) (q (q (w 0x11d45c68c1d1132 0x1fda002c4f50a06 0x2264078053862e 0x28603b849902a9) (w 0x2ae321864f0111 0x11ea0fbc31d14ad 0x202a0fdc63105de 0x14aa142c7ad03c2)) (q (w 0xcd40fb42cd8966 0x224a177c005067e 0x5941fb44b38932 0x15a20b2c1e11216) (w 0x2ae43f044f185aa 0x13d418b8baa89eb 0x1419f833509eb 0xcfc19a80888a33)))) (q (q (q (w 0x14645ad82ef000a 0x2264ef87f6800b 0x1dba177c7510f1d 0x44423d4519942a) (w 0x2dcc3d2454b88aa 0x18c624d89b28b6b 0x22fa31dc3210b69 0x3ea339c49709d2)) (q (w 0x1e343ad864f05ba 0xcd40968729063a 0x142da863b0f1e 0x16d60ed809c81f7) (w 0x10141e8463b83d2 0x1cc2e2468b8812 0x21e2356c2650282 0x223c42386d98b46))) (q (q (w 0x190c3cc89d48ddf 0x21c4437883d10ce 0xc0c2908227092e 0x99237cc63f0c72) (w 0x1be4383c1450602 0xdd41bd80dd0cc2 0x1c1e1bd87068ea3 0x1a040a584670939)) (q (w 0xc0c37c856704c2 0x2406e87510e0e 0x183a004c3750c7e 0x2413681450292) (w 0x270c424400986f6 0x3e430741499086 0x127434086f884c3 0xdd431f80dd04c2))))) (q (q (q (q (w 0x51401f826c84c3 0xdec06e800904c2 0x22e438586868013 0xed452685cb0d96) (w 0x285c43d883514c2 0x18fc06e86ef16e6 0x21245b98846828b 0x127433f8681028a)) (q (w 0x2631f800908ae 0x14820a2c9c310e9 0x17541bf42618642 0x126c31c826086eb) (w 0x51443d40098012 0x9865c487fc828b 0xd44181813d05d1 0xdde1bb826500e6))) (q (q (w 0x15a435b85ad029d 0x1c5c45e872a8a43 0xc7c07c80ab0e82 0x8f41b184110642) (w 0x15a400480310a42 0xddc18083770482 0x8f431c811e8063 0x241bb82410a42)) (q (w 0x13c40a040098062 0x47c28186b88063 0x9740a580ab8b0a 0x48447d8303044e) (w 0x18e406e81e506e6 0x2ac58d41418062 0x89c11e835105fe 0x3740a086ad06fa)))) (q (q (q (w 0x2ae01886390012 0x48417f89230139 0x7941b985ae8283 0x50217fc0090d5a) (w 0x50617f82410012 0x90603b849b02a5 0x24039825d0b89 0x52212ec2ff0062)) (q (w 0x168c44441499316 0x97c13081491086 0x15c20a4c22706fa 0xc062fe89d50c4e) (w 0x15ec1938227001a 0x125c0a4837304da 0x18e417f814b02a6 0x90412e800901ba))) (q (q (w 0x2ae01881410156 0x320a4c2730f75 0x3dc38f43518c72 0x97c13040f781ce) (w 0xc04193837d028a 0xf142c5863f01ee 0x8f411386390012 0xc412e814b05fe)) (q (w 0xd4406e80ab0282 0x264c19088788013 0x20fc07b849b10ce 0x3340a982ff047a) (w 0xc40a0825d0296 0xc02004c0090156 0x18fc00440318b0a 0x2ae24187a68013)))))) (q (q (q (q (q (w 0x5520a0c2190011 0x220a2c1eb092e 0x12640c24219843e 0x1c245768712843f) (w 0x3740048219049e 0x1272004c1410822 0xcdc43341418c7e 0x27406f871e8433)) (q (w 0x3ac07981df01de 0x2b644ed40df86b6 0x1e7431c887b060a 0x1cc2da40df81be) (w 0x37c24b8151029e 0x37c24b40eb86b6 0x274039845302a6 0x3ac07b88fb06ba))) (q (q (w 0x86206fc63906b6 0x2440388e701f2 0xdb413f88e881d7 0x1fbc327832f061e) (w 0x32c06f80dd02ae 0x81c09381c9023a 0x3e40c282e9092e 0x4b4075807110ea)) (q (w 0x37e004880710f6 0xc8c43a891110f1 0x37c3ce887b01d6 0x17642aa40df8c72) (w 0x37e31f80de81d7 0x3be184862b061d 0x3ce0af815b0de1 0x287407bc6cb167d)))) (q (q (q (w 0x6a418141278e06 0x5404d82490196 0x1f0a00ac12101ca 0x55e31c80cb980e) (w 0x54c2b2849b0079 0x95c10880511112 0x13240ed82c104a6 0x117c4b587a7071a)) (q (w 0x25c17480cd01e2 0x89c06e844d0b1a 0x55c31f830310f6 0x18e43e181210136) (w 0xc0c04b80dc82af 0x3e417480cb012f 0x48404d815710e2 0x87439540cb8c72))) (q (q (w 0x1bc24c833700e2 0xba40d6814b029e 0x32c00a8121025a 0x1aac3db40158346) (w 0x32c00a80f9066e 0x2c3c3aa401586ba 0x21bc32188d90bce 0x1edc3cd87d7063a)) (q (w 0x3e419b881d0e9a 0x25c06e82e901e2 0x48404d80cb002a 0xf1422b8140802b) (w 0x81c07180dc80df 0x32e22981f2812f 0xb9c0a88051135d 0x122071c7c30b32))))) (q (q (q (q (w 0x1442ac80dd0aa6 0x21ec45c89af0766 0x115c0718103024a 0x25c42485990aa6) (w 0x1444b340e38f86 0xc8c559888e8243 0xb9c0a5845303e6 0x1a942d98a64824b)) (q (w 0x1a434f869d0d96 0x26bc28284fd1642 0x48409281030896 0x3742a388e90426) (w 0x126c249887b1652 0x81c04b884901c6 0x1d9400a812d06c6 0x25e3e18599106a))) (q (q (w 0x152434e821300d1 0x1a62828acb0d4a 0x69c3d380f105d1 0x1a414d836881c7) (w 0x94c12c8b2101c6 0x20d43b2812d1652 0x126c249887b0582 0x1a610885991092)) (q (w 0x65406e406f80de 0x1a4037849110f6 0x16f447940698b32 0x38e31f887a80df) (w 0x2df2090c39300de 0x7a404281530766 0xba2042c09d10b2 0x1241f04125823e)))) (q (q (q (w 0xecc06e82e9027a 0x492024c1031172 0x301c0248303048e 0x21ec037838d010a) (w 0x154c09088490c7e 0x543e1809700d2 0x1a64b887a68093 0x12416082e901e2)) (q (w 0x25b2024c7c3012e 0x3c43d384c90c7e 0x942037c2e9019a 0xda402883271832) (w 0x4741b881b10296 0x87408f87110582 0x2c343e1806f040e 0x962037c0491112))) (q (q (w 0x2e0c02880dd0b1a 0x22e40cc87e4812f 0x8bc115805d00c6 0x37412c83b514c2) (w 0x126c42485a104a6 0x2f431f887b012e 0x81c10e87110582 0x17658688350eca)) (q (w 0x288419685f712a5 0x1fe4160861d1666 0x223c2b3831d0b8e 0x101c26a84c1071a) (w 0x3342c6896b08be 0x374071844d05d2 0x17417480f10f4e 0x1f0c024888900de))))))))) (q (q (q (q (q (q (q (q (w 0x11cc1c688fe8093 0x1a202ec49709d2 0x2d84447805d0646 0x37407c82e9040e) (w 0xba410e88890582 0xc4c181405d81f2 0x94c4448227161a 0x18f4424406396d2)) (q (w 0x3e42cc85a11112 0x2654193806280d3 0x11ca031c2070582 0x125c33984e90b4e) (w 0x1e9c160897100df 0x1a4031888f0646 0x21c407c82e900ba 0x9b2024c7c30092))) (q (q (w 0xb740a4405d8b52 0x2cfa031c08100fe 0x11f45f186cb021a 0x8da034c3b5158a) (w 0x25e2b78573053a 0x186a071c48908d5 0x17f44c08555078e 0x65c3a9410d8a8e)) (q (w 0x21453a8154823f 0x113424d809500ea 0x2162c688c280eb 0x1dc12089b504d1) (w 0xb845dd40958b52 0x8401482548243 0x191432386948043 0x49627d8be28053)))) (q (q (q (w 0x144c45280c90781 0xf140098b150912 0x4f633d88028193 0xf44030856d0775) (w 0x165c25889d907ae 0x109c09a4141853a 0x2a4a0a4c1cf11be 0x50636d89490282)) (q (w 0x55e35c84fb15ad 0x172038c02700e1 0x3e4050405d80ee 0x19642ed879e8143) (w 0x616324832905ba 0x6720d1c22106c9 0x64e08581930a0e 0xbda0cecb050c05))) (q (q (w 0xcc445041a78666 0x1dfa0d4c89d046a 0xcc447c41ad93d2 0x77e2dc85b683b7) (w 0x11b20f4c4950fe9 0x16445a341f38912 0x7ec17c42138baa 0x7ac0aa41fb9576)) (q (w 0x27ec36d42198936 0xb7419f864f061a 0x6ec1a38192848f 0x17f411881568327) (w 0x8a417c41578b3a 0x8a612182648377 0x1f4a121c2c50f95 0x186a124c867000a))))) (q (q (q (q (w 0x2ba434a42518bbe 0x9762e685df156a 0x10e434d83470e65 0x97440d861d015e) (w 0x17f41db86eb0dce 0x1362df804c84bb 0x170a12fc2cb11b5 0x187430d82cb078e)) (q (w 0x19a42fe898109b6 0x72c37b42618bb2 0x18e43e3824b0a8e 0x70c09d81351692) (w 0x7d43fd8811106e 0x12aa136c5910bb2 0x282c36d89e1131a 0x9fe507833f05ba))) (q (q (w 0x151c0e582610aa9 0xf3c13f87c701ba 0x1644136866909b6 0x1dc4191878f0bb2) (w 0x3e407680ff0e42 0x502130c1f7019a 0x11c43b8838d0326 0x201c48383390ffe)) (q (w 0x5063fd8739000a 0x18920c9c24b1021 0x9f40af87ff070a 0x15c14c830d092a) (w 0x64c19f81410b1e 0x156c2aa86270a8e 0xb742368471071a 0x17642c881a10f8e)))) (q (q (q (w 0x1fec39c81f704c2 0x50633183230f1e 0x92a0c9c8e70f59 0xf4431b8807076a) (w 0x1ffc1c684db0876 0x201a0d0c471074e 0x122419f8771131a 0x11b40d08837092e)) (q (w 0x9ba0d0c2dd0b3a 0x6840c942618c9e 0x1bc4e687708343 0x27742b184db040e) (w 0x93c06e803d0c72 0x1f1c23883a70ffe 0x1be0c982c50342 0x204441b8637113d))) (q (q (w 0x168c403419384c2 0x37431c863f1022 0xe9c3ff81930f8e 0xb9c3b887210ace) (w 0x33407c80ed01fe 0x198433181f700de 0xc8c3c781411016 0x50631b880680df)) (q (w 0x64e333846905d1 0x6860a78ba102a1 0x9b63d682311342 0x1ffc136851d0ee1) (w 0x7dc11082dd0f5a 0x201a136c2070756 0x2044002826f83f2 0x64c136827f8496)))))) (q (q (q (q (q (w 0x199c1f1846508d2 0x88401e827e8327 0xf8c0c985670ac2 0xb9c2af84708327) (w 0x20441da814084db 0xe340fb824707a2 0xa6e2cd843b08e2 0x2cf43d6822700f5)) (q (w 0x125c40387711732 0x11b43ff829b0912 0x92c00f881080f7 0x1224403810f03ee) (w 0x1ec13f84970ee2 0x11c423683ab0aba 0x1ee2f485eb1392 0xfe412582611021))) (q (q (w 0x324408427f83ee 0x89c01c40c985d6 0x201c5cc8b3d0f5a 0x3e43b880c90c6e) (w 0x119c01d855d04fe 0x9b403d87ff0b8e 0x19942f485eb1392 0x81415586788073)) (q (w 0x2cf425a82271176 0xa1201dc24b0a2a 0x43c01d80131272 0xbac2a98807093e) (w 0x322009c7710ffe 0x159400981f90c6e 0x3e407680ff0e42 0xc8c33085c7063a)))) (q (q (q (w 0x9b403d80cd0ffe 0x17ac4e4803908d6 0x261a009c6650bd2 0x24944038771019a) (w 0xe9c27281e90966 0xc8c4e4878f0026 0x4e33285e90bd6 0x115c01cc06f0ccd)) (q (w 0x1ee1188bd88077 0x2e3c41d87ad040e 0xe9c2c2803b0ef2 0x64a01dc0130e46) (w 0xe401d80130cc6 0x116a009c01308ae 0x57201cc44f0982 0xee327830d04e6))) (q (q (w 0x105a064c4890b55 0x17442cb839314f6 0xa7c49a41938bca 0x9fe5b587dc84db) (w 0x14b2142c4b908b5 0x13fc574429b8942 0x12a42528528853b 0xa6e14d852e853f)) (q (w 0xaae3bd84890ef9 0x3ae2cb854701d5 0xe5a170c3631489 0xbfe2a383930732) (w 0x1fa2180c6e70851 0x2cf40878233046a 0x109a119c3b51586 0x8c446188b30a9e))))) (q (q (q (q (w 0x344268874a846b 0x153c1158b4e8613 0x2c7c16686a6861f 0xb7419f80568627) (w 0xcb62658a8080af 0x230429284cb17b9 0x2cb404f432f965a 0x27e1f685e70ba6)) (q (w 0x189419980271539 0x1f444a183690552 0x23042ee82c90b36 0xd462828a528673) (w 0xd6e0f5867f06f9 0x1bc21aec54d1381 0x9c433436d912e 0x2ad434143778efa))) (q (q (w 0x141c358854d139e 0x10ec22084390a06 0x2b421d5c5890bfa 0x1d4c2b786cb06a2) (w 0x8bc31386290c96 0xeac35c86750cde 0x10ec2208439053a 0x186a1d5c5890bfa)) (q (w 0x1e1214ac625052a 0x128436f43bb96e6 0xf4624a88928783 0x24da1ddc9d70775) (w 0xe9204cc2250132 0xeec3b843a58442 0x104616e863287f3 0x1db21ddc3bb14a1)))) (q (q (q (w 0x1dbc164863912d2 0x1e1c1908771063a 0x193c50243bb8776 0x227412e44178a06) (w 0x289a12ec5471302 0x189c32d44398b8e 0x119618f876888a7 0x1e140428453099e)) (q (w 0x102458344538642 0x48434c86e3073e 0x1dcc22e845b0042 0x10261e2862d0e4a) (w 0x4443bf87cf0045 0x134436586e5076e 0x1dcc1e28409097e 0x102631782f90e4a))) (q (q (w 0x95c14982c30de1 0x45c05f845f0792 0x12fc26886cb0d76 0x24c411882f9032e) (w 0x2b5205fc3b50b1a 0x2fc22e80210242 0x2fe2c68231076a 0x1dcc05f84090eed)) (q (w 0x15342a7862d0e4a 0x24c411882f9032e 0x1c0205fc58d0c5e 0xa4c08bc4430d36) (w 0x186c30e8403015e 0x1c941e285dd160e 0x2b5c4628786815f 0xed43be82ab0c6e))))))) (q (q (q (q (q (q (w 0x114c05f80af0eee 0x24c417c8575032e 0x160c042862f0c4e 0x8c42c683210f0a) (w 0x102c3aa8518815f 0x189c198865b0cb2 0x16340c280851146 0x2bc3b887250ee6)) (q (w 0x1e144b0899e817f 0x2be0578771017e 0x8454c8293084d 0x2b4a05fc131025e) (w 0xb14090cb870046 0x163408382f9021e 0x18bc3ac88290462 0x8c42c685750a9e))) (q (q (w 0x8d2097c927010a 0x6a454681c10046 0x732098c2cf0462 0x1bac346869b0042) (w 0x4bc05741858dca 0x1c0c26086dc825f 0x73606b8a5d08ba 0x2122155c2310841)) (q (w 0x20fc31b848902ae 0x55e27482ab07a2 0xedc08582bd0601 0x22cc2a780470242) (w 0x41c54680850aea 0x11e2c682310382 0x81c3fe801d0469 0x2e1c28e803d057a)))) (q (q (q (w 0x55c0238a8d078a 0x8c40e0812f049e 0x22ca00ec58d015e 0x2bc1188047056a) (w 0x7600e88310b1a 0x186437884c30cad 0x8d401683d7086e 0x2fc09d82bd03aa)) (q (w 0x15340328b870a3a 0x10c08586270a9e 0x21445181c1008e 0x163409888b3151a) (w 0x76057801d0462 0x8c42c6810f1165 0x61415a83b6805b 0x42c2a781210526))) (q (q (w 0x2142ba88a30086 0x163408388b3151a 0x2bc016801d0462 0xb618e87f2803b) (w 0x160c190880b0652 0x1bc201ec58d1146 0x2cb432d8b210816 0x10c54683310cb2)) (q (w 0x189c11888b3032e 0x163445180850a9a 0x11e2c1803d110e 0x202c4cc831f0f41) (w 0x160c01e8887008e 0x29a01ec0850c4e 0x1a342b386a7040e 0x860698021071a))))) (q (q (q (q (w 0x132422e845b1276 0x10e440281f7148a 0x10c54683210026 0x228c11888b3032e) (w 0x2142a7862d0b1a 0x163421c4047807a 0x1174010845a814f 0x14451540218992)) (q (w 0x21e4350884711ae 0x29c010886f0c6e 0x1fdc558893b111e 0x203c18f83170f4a) (w 0x10c546801d008e 0x8c445981970206 0x153c316858d1146 0x189c53b803d010a))) (q (q (w 0x1a8c0ce4021810a 0x188c1db84410dd6 0x1d1c296403d8b3e 0x4b4160803c808f) (w 0x841188575003a 0x2d14214403d8b1a 0xb3c01182570d22 0xcc401e811108ee)) (q (w 0x10c0cb854f0042 0x2a3404285751146 0x86118858d1166 0xfd201ec0f908dd) (w 0x1d5c5dc404385a2 0x10c31183cb033a 0x8c42c682c50aea 0x28ac010801d025a)))) (q (q (q (w 0x55200ec2310b1a 0x247a010c153018e 0xc7c3d340858652 0x1da4087879c814f) (w 0x7ac24b8808815f 0x4c2bc40bf806a 0xbac05f8805101e 0x19fc40740bf849e)) (q (w 0xacc57a4107906e 0x2984423835b0936 0x16340f5832110f2 0xbe408180bf09f6) (w 0x24bc08386790a2e 0x17d44b082311292 0xb744988327003a 0x1444d481808217))) (q (q (w 0x48612982570412 0x6c404184d302fd 0xb1412981210412 0x126c3198653060e) (w 0x77c50487ff0ad6 0x201c088844d14c2 0x2fc28b810b0ff6 0x1634083867909f6)) (q (w 0x25244b0801d0bea 0x24c419382eb1256 0x8c416e82f90206 0x28c04240bf925e) (w 0x24c41188949017e 0x1e3a05fc92f05ba 0x2fc08581218d1e 0x4840518961125e)))))) (q (q (q (q (q (w 0x8c44a48961017e 0x10343c240bf925e 0x21408781408217 0xc84085412f8ee2) (w 0x252408386790a2e 0x4bc05182dd05f2 0x742fa892f017e 0x8c417c894912c2)) (q (w 0x28e16e8931064e 0xbcc378843b0535 0x8c42fb81c1112e 0x2fe0e18ac70386) (w 0x7419087851062 0x24ac11882f91276 0xb74498833d05d6 0x41e2c680a31336))) (q (q (w 0x41c3b887fb017d 0x24ec4b0801d0b1a 0xbac495823105f2 0x28c16e8931067a) (w 0x41e01182f2817f 0x7042968afd0c2e 0x4cc515410b8462 0xe0c1c38572825f)) (q (w 0x18545d980468263 0x1b2c38784bb0c26 0x192435386a9065a 0x19f443c85f70382) (w 0x7431b858d100e 0x24ac4a4893b12c2 0x4c4498833d05d6 0xb7417c810f0b1a)))) (q (q (q (w 0x42a099c0a30462 0x13ec09782310262 0x742fa81330cf2 0xbac49582f91276) (w 0x28c16e8931064e 0x1e12085c58d0462 0x11943b841338642 0x2fe05f89610216)) (q (w 0x4c430b843b020d 0x11a083c2310382 0x1aa43878107025e 0x24ac49d801d0382) (w 0x1634498833d05d6 0x1e1c16e82f9021e 0x28c1188949017e 0x25244cd80a6817f))) (q (q (w 0x24c404282310146 0x144416640a785ba 0x1afc35e86a90e1a 0x25ac500845d14b2) (w 0x24c41908084820f 0x2524053888f05ba 0x2a7c03d40a78462 0x266c43780f900f7)) (q (w 0x4c059410b8b1a 0x163412782c504a6 0x258419088050462 0x2ce05180bf0216) (w 0x132408380cd00f5 0x28c05f812d0166 0xbac4958931067a 0x24ec4a482dd05f2))))) (q (q (q (q (w 0xbba03dc2310b1a 0x258403d80b39486 0x14454f8254820f 0x1e74350879511ae) (w 0x24ac3cd80f90c6e 0xb7417c810305d6 0xc7c2c682310262 0x2fc053807b020e)) (q (w 0x2fc43d240a78146 0x41c19080a7063e 0x2a1203dc0a300f6 0x17f400e40a38c96) (w 0x1a4451b8160814f 0x23bc01581730182 0xb3429584290d6a 0xc4c500828516a2))) (q (q (w 0x19bc30088e3028e 0x113c27f864d07ca 0x3061c4846e817f 0x9941338077007d) (w 0x26c0ec84a6807f 0x14fc20984488137 0x25aa085c007020f 0xecc243412f81ae)) (q (w 0x17c4e541319672 0xa0445382768283 0x106420e846a828f 0x55e1cd82fe82a7) (w 0x58622880d308b9 0x18c41c6853707b9 0x1ffc22d849b00ee 0x11344b580cd032a)))) (q (q (q (w 0x5ce25b84750096 0x5fe3c2802710dd 0x69a0c0c0df0fa9 0x33c09a41858226) (w 0x66428841098212 0x69e45384f4832b 0x7063d283630bba 0x66407b41d585c2)) (q (w 0xcdc31b87a683bf 0x3da104c1d50f1e 0x285c0cc84d10c8a 0x298445c865f0cb2) (w 0x17743c88795182a 0x6660ea878f066e 0x1e3c19b86390f4d 0x294301423583aa))) (q (q (w 0x76c35382cf12ca 0xdc2052c01d0462 0x1e2412081b10e6e 0x3dc2258103014a) (w 0x18ac32281850d96 0x197c32c8a1709a2 0x8d43c580fb0332 0x1e4439482090f3a)) (q (w 0x7543c780270ed2 0x17741f640a58bba 0x24c03a40a5814a 0x3de15d8bca80eb) (w 0x1e9c07dc6390f15 0x6160ea878f066e 0x1b1a0ccc31d0f49 0xbdc1b582d3031a)))))))) (q (q (q (q (q (q (w 0x1ca419482dd12d2 0x1e340528198831b 0x7543c7818512ba 0x6163288774814b) (w 0x29419b824b0f4d 0x1b40aa4199948a 0xea427a406d81ea 0x76e0cc87a5125e)) (q (w 0x2e4a0e0c1990381 0x1c740e9808b0c12 0x1a5c1f4818f0d92 0x172c1b4837107da) (w 0x17741648a17149a 0x22c0e0878e8117 0x1e94052879103b6 0x9c27a408b8332))) (q (q (w 0x6643d2892f0116 0x1e8413587948117 0x1e6c2bd85910b36 0x3743c540a58116) (w 0x666164878d12d2 0x7063c787a5063a 0xb2406e80e90f15 0x22c3c787910e52)) (q (w 0x1ec2052c1c1014a 0x1e944ca82c10b3a 0x22c3c88729063a 0x6c59840e98332) (w 0x6e07c80ed01fe 0x2943c480e90f1d 0x73c15f8148814b 0x52633d83e281d3)))) (q (q (q (w 0x1e2c46088150319 0x1e5431b879d0c72 0x20cc18e81e90f1a 0x52409e867b0bd2) (w 0x294045878f0f36 0x1e9c5038876827b 0x4f63c780a5027a 0x2b1436f840310a9)) (q (w 0x6360ef847c8293 0x16140ccc2c90551 0x22c3c887290383 0x1e3c09e87a5014a) (w 0xd0c00a80ca827b 0x38414b40cb8c72 0x1a4412d84290d66 0x1da40a08ae3127a))) (q (q (w 0x8ac02880bd0196 0x94c12c8717045e 0x1ca4103821d044a 0x163409e808b0f22) (w 0x1e3c3c482c1014a 0x1e3a05ec8e705d2 0x1e6c07c87691466 0x2aa065c13d0116)) (q (w 0x1e245e086390c7e 0x2f400d821d0196 0x4f4052808b0f36 0x6a421340ab8f1e) (w 0x1e542c5805b00c2 0x73c5e0813b026a 0x1da40fa821d0f12 0x33407c801b0196))))) (q (q (q (q (w 0x294045879b0f22 0x2ac3c5878f027a 0xc740e087a48037 0x1e4439489610f1a) (w 0x1e2c3c7808b014a 0x239c3c4405b8156 0x1b7a00dc01b00b6 0x83454d405b880e)) (q (w 0x1862ab8555042a 0x2f8c23d80c50bb2 0x15fc04587290f3a 0x151c31984a107ca) (w 0x1294052801b0f42 0x1e82055c6370946 0x137205ec01b0bb2 0x1fc40f787050b96))) (q (q (w 0x854062c407073a 0x1e442c985570aaa 0x151c2bf878f0116 0x32e00d87a1014a) (w 0x25c2dc8455152d 0x305414386cd0d22 0x13641e2879d0e0a 0x101c06280e30dbe)) (q (w 0x15540e5820d071a 0x1e4439488610aae 0x151c2bf808b0f36 0x12dc00d87a1014a) (w 0x25e05580bd0196 0x19ec40a8b030ed1 0x18e43c585cf0f4a 0x2f42ab8207041a)))) (q (q (q (w 0x1e742a3857f0e52 0x294045879b0c6e 0x1da2055c01b0f42 0x1e3407c878b1446) (w 0x125418e84730c72 0x1e742aa8795071a 0x150c31b80bd0156 0x22c3cd87450f4a)) (q (w 0x2942a3857f0f1e 0x2ae04b801b0f42 0x33407c80e90ed1 0x22c3cd879108e6) (w 0xe342ab820d042a 0x2ac2a3857f0aaa 0x1e3c00d87a1014a 0x1004054806a817b))) (q (q (w 0x2bc0e781390a5e 0x1e6c05e84990ed2 0x155443080970116 0x151c2bf8557042a) (w 0x1e8405285930f2a 0x3ec055878f0036 0x1e6c2c987950916 0x2ac2aa838d0116)) (q (w 0x2942a3857f0f1e 0x1fc2054c01b0f42 0x14bc295840109fa 0x73c0508768815f) (w 0x2f6045879b0362 0x2f405786370f39 0x854054842b0b62 0x21842ab85550f12)))))) (q (q (q (q (q (w 0x1e542a3857f0f22 0x2ac3a280a50b26 0x1e3c00d87a1012e 0x1e842ec808b0f36) (w 0x2b9c052408b8036 0x6c3d0808b0f4e 0x126401e401b8f1e 0x75400d403d874e)) (q (w 0x21e45f387f68037 0xc8416b408b8f0a 0x178c26a865c812f 0x2144ca40a58b32) (w 0x1f7c3e1831d0ff2 0x3419088110092 0xb8c408408592f2 0x1e1c00687c3106a))) (q (q (w 0x6c18f8085111e 0x3402480108153 0x1432054c0a90036 0x214447883502c6) (w 0x4405487df0036 0x1d943e840118036 0x223c04b8811106a 0x1e1a042c011010a)) (q (w 0x2143ef80491192 0x1f0c00880971022 0xed40a4400d801a 0x126275801a8023) (w 0xe9c1c580e715b9 0x1cc0108b96810b 0x25e0f1801a80e7 0xba2054c0050f71)))) (q (q (q (w 0x18e400640ab8e12 0x25ac264801a815f 0x116205ec0cd01e2 0x211400d40c58326) (w 0x1eb4190831f0f82 0x2114497894a8197 0x257431c87a881c3 0x1eac0658337001a)) (q (w 0x32e07087c1063a 0x6c4a583231349 0xc92073c98301c3 0xd8c07080e982e2) (w 0x25d43b540fb860a 0x32c3db8497027b 0x1daa0a4c0e701c2 0x524274897515ee))) (q (q (w 0x1edc07080e701f6 0x20e417440e78196 0x32c3db80fb81f2 0x1eac18e87c10bc6) (w 0x38409e859701ce 0x2ac08e81a08293 0x25d43b580f9161a 0x32c3db81490f7a)) (q (w 0xce208ec7b301c2 0x1f0439687af065e 0x1ecc07387ab063a 0x1e208ec11d0f52) (w 0x1a420a4c7bd0382 0x4f40704163841a 0x189c3f88554827b 0x29fc32c84d7042a))))) (q (q (q (q (w 0x2cac2e585e30e8a 0x1edc39687af0292 0xc743e080e10196 0x4741e280e70f56) (w 0x16445cf87bc8293 0x4f407c811d0292 0x38459280cb0f6e 0x39c3d5831d0f82)) (q (w 0xadc2f3811a823b 0x133c3dc897106fe 0x1dac24b848d0392 0xc743e0811d12ea) (w 0x1cb43d780e70f56 0x32e07080cb0f6e 0x1eb419083171751 0x6a065c0cb01c3))) (q (q (w 0xcdc3e940e781fa 0xddc40340fd8f8e 0x13a424b83fc8237 0x4f61598b40823b) (w 0xc2c186827101e5 0x52606b84ae81e7 0xe4c1cc839b0dd1 0x686269840e8327)) (q (w 0x1c6405807110d5 0x155c06a845502c5 0x5fc40741638c66 0x11141fe874e82ff) (w 0x17a408e41cf8a76 0x1f7208ec3e30bd6 0x6a0e9c879000a 0x137c23641d5863e)))) (q (q (w 0x12e405f41db892e 0x77e28b800c817f 0x78e20084050ab5 0x6a104c5230781) (w 0x92c006422b8646 0x826104847a846b 0x6a125c31b0035 0x2cba129c0f112e2)) (q (w 0x5720ecc1e503b2 0x2060be81830102 0x320bec67b0019 0xe6408b42558a2a) (w 0x16042aa8625036a 0x151c2ec82c91286 0x4af 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12645524643845),(2,69825498636343),(3,9445732883617782431840),(4,106115154387097),(6,2080894),(7,128657491853445),(8,17614380569793580833644878854206537756),(9,9335083942722574745655),(10,824251101457096769),(11,128657491853459),(12,128657491853475),(13,1277980),(14,60480052191273),(15,69822948237334),(16,972865490711109768),(17,468400752277372933),(19,5704785945),(20,1783494180170465346),(22,139103522553914),(24,69825901084710),(25,900812295524974729),(26,1736788),(27,125358554259597),(28,50033483874333),(29,21103644556690362094476323664372482052),(30,125908377215129),(31,68915265733147416218247271),(33,495453136367001609),(35,105785658232683075817701406),(36,121510329843740),(37,14362927207),(38,8744815164407397269606),(39,819750800901554279),(41,138551418126394),(42,468396903650959365),(43,69822948237354),(45,262472305979671137239366647836),(46,8449514106052442095769),(48,2190757759251544650335470863138822),(49,314456719542172238962275491846),(51,9740061028098951421956),(52,171519927288423037495257033114416967073817),(53,207996898847158481117142654980),(54,972870438983245957),(55,9482765981703308214336),(56,1026937276158959716),(57,65289890285401574774874257),(58,60754426082869167109365845),(60,1031441426145919072),(61,56628808704041),(62,900812294115631236),(64,17614137114020506693924830541072465926),(66,1031441426146467993),(68,138546787074076),(69,76170222679938287591211063),(71,1823983139865886726),(72,131407344418919),(74,4645169502215192381388748818407474),(75,88520954478620),(76,125907571351654),(77,65289927228429318027944084),(78,11678236816),(79,37782510914149717935316998),(80,959377232891216025),(81,8523702334),(82,4612140928721748262941),(83,69825901027369),(84,7895963138110584709160),(85,125904014688296),(87,1499262),(89,12885426204),(92,9445732885817342435424),(93,7674714822310257369228),(94,689132663114227797),(95,4685909893919564906502),(96,7969952795633531371652),(97,9335106463470297022591),(98,30528771529025054149156870),(100,64987622018051469314842679),(101,1376296),(106,454903696485195781),(108,3837377677625947004933),(110,1499238),(111,100616656592982),(112,11274813480),(113,990910129817288800),(115,14295408668),(116,138551351525405),(117,56631627423812),(119,34088820228122),(121,20272877059324789673911444251697348614),(123,3837386673830488252424),(125,7859002094869982019685),(126,954868686333665334),(130,382823562593116179),(131,633892403467038114794095902816),(132,391830761713639443),(133,77379443782592475635515488),(134,4685959440663499808841),(138,10256632915856673923090),(139,237708971094869592689223008262),(140,25692736069540179337207812),(141,963886881375977558),(142,77380587539281739945025632),(143,2576170575885452174036676913528838),(144,105561438289948),(146,1004359347591594057),(147,2555846082366163909011790016790548),(148,963870386419859607),(149,963870386419851410),(151,414379000178384921),(152,70122383470058209267867673),(153,106113073643544),(158,1153027620230012961),(159,972894628843036818),(160,468396903651024913),(161,572004985391734809),(162,7859182254250924245088),(163,90069585724715153058209826),(164,409874299294556185),(169,130306625151181),(171,2109625644956379778025767290814470),(174,2150123604822501335320604474130436),(176,50583239368723),(177,36264869868749403548497216226461729748136098996230),(178,589328677783647228240642326630),(179,3763460089245669244944),(180,1062975417483559014),(185,300841517258114503787598266526221898260544),(186,572010482949677085),(190,141304223744096),(191,1135023667216056444),(192,963863239258193974),(194,481940690969255986),(195,563005484463366173),(196,3252489),(197,53332488216599),(198,20937491106743614927114551351960977474),(201,20272877121229046041751966401144438790),(202,12913288357382577635351),(204,4612154438972552519686),(206,653663775470538107444107870224),(208,32644133436417824291790860),(209,1031441426146467942),(210,11007107219),(211,68726725017628),(212,468430990457888815),(213,128106594902118),(214,17282053256245261714585712374338076676),(217,247715023881969684),(221,1338775222358417153127751012712452),(224,4612149935372925149190),(229,3984965150914137309189),(230,262468981027640645361804222489),(231,5192876281576713724406980030496852),(232,8412706208291128705224),(233,9298122883533953269857),(234,1581084),(235,864784048261840960),(236,65289927228433716745543816),(237,986405426651365472),(238,77379222417164391754752096),(239,122609975935072),(240,128108473950310),(241,468429892020183076),(242,106114751733918),(244,1031444725486919776),(245,106113677860960),(246,106113677795424),(247,3252549),(248,8389435451),(249,990910129816895584),(251,16979066938),(252,1761382),(253,3468379729264097042454),(254,4501374879394500468758),(255,56628808589347),(256,21762362033678585266511876),(260,17614157423670232224801283634345771030),(261,486445941138989091),(265,8389435460),(267,3837386676579804274711),(268,7416460396481895006304),(271,959377233830813849),(273,1031434826929193093),(276,6494042136800291520614),(277,2072604),(278,69822679736361),(281,2109625643747527700349786674896902),(282,1032294),(283,10846928735012546469922),(284,10847144907794660253730),(287,92919941062758),(288,7416352313939464470624),(289,57181383295017),(290,100616656707686),(291,990912323068059703),(292,7896161326732772384852),(293,1531932),(294,13356032102),(296,60480119504973),(297,689132663114047536),(298,122610244370528),(299,17282053283485987761359976777459564550),(302,21103604058730496304861333066420248582),(303,59380608016401),(304,738679957609734199),(305,1318977),(310,468430992672546863),(311,105559962075200),(313,69823149596707),(316,140203772993638),(317,17946687563786235960802434001617985542),(319,100063880069148),(324,109958075785283),(330,59380607877167),(332,69822948196399),(333,53332421509152),(334,69826371133531),(335,67626475413584),(344,129758144225455),(367,118210990497894),(375,138551350525980),(376,311979932621640291905047756806),(381,30830265051100523125858338),(382,571989591960371222),(388,20771236202649517957442891528949252100),(391,572014334193246243),(392,4501424438782214946858),(396,6752080345311889514566),(407,4612122903879489085446),(411,8523522113),(413,14610105065593773359110),(420,158475367750253137817556353030),(421,21103685190842675111630007475009355782),(422,8560262140434176327816),(424,436896998114189343),(425,348491185187331928361271512289538183700616),(430,7181492283),(432,115706971999730732094931335204995917201412),(434,1031441426146426982),(435,35738087776288),(438,17614238560730845572643243759289630726),(439,869065343450081583772459401282),(442,68726255525917),(450,2576088873354274881393448492187654),(459,141574580437442747645184675799298725691396),(463,11953940561512800755716),(464,11953940565911115702276),(465,9335106463470901076064),(466,1044961021390299305),(468,138546988621889),(469,38387195238937358969937926),(470,954875284611965060),(471,1062975417483550822),(472,572016533485404219),(475,179226167279687),(476,179227241021511),(477,16979787800),(478,1139536613565079654),(479,14362935495),(481,7933005282983690838118),(486,101553753776736122238918703),(487,55531780341801),(488,1031445275242733664),(489,3837386685926861209608),(493,125905424031891),(495,3837386685926659637270),(497,1153060608667197536),(499,90067814621112394540400669),(501,1134996176808091772),(502,68726725288021),(503,15906668763),(505,53332488200209),(507,120407396073604),(508,105563317854232),(510,8634067138275356352716),(511,65289890285392777876488328),(520,549493036112371767),(523,572013784035156027),(525,217711691604034),(529,633890287293379403890761605216),(530,57181517512751),(532,1783450743219552262),(534,105565397893184),(535,8449599696438547783828),(536,486444291670220836),(540,130299510718505),(542,436899746289295377),(543,463924643527991334),(545,12396644407632368042000),(546,114912724066400),(547,114912455172192),(548,114912656949392),(549,51682885672982),(556,32644723754743981976821766),(560,17614238565688349123615164721960976390),(561,1580821749363736642),(576,67405547480326508163293320),(578,262472306053458114634186244126),(579,574464024742419781414476505113),(580,119311441764448),(583,119311441666144),(584,119311441272928),(586,119311307448416),(587,119311307055200),(589,119310501748832),(590,977398781112287329),(598,10404346509174138716187),(599,409874299294556180),(606,572010485097168925),(623,121510733455456),(624,9335106465118758625376),(625,131407545745511),(627,121510330736736),(628,139103053717600),(630,1153060608667132000),(631,139103053258848),(633,125908376952985),(634,4295442460),(635,68726456885316),(636,9298154428528259072029),(647,12913288357932669026334),(648,12913288357382577635358),(652,83566776254488),(653,140202699120736),(655,1144036915530088606),(664,122610378874976),(665,122610110439520),(666,122609573568608),(668,141302076547168),(669,9445732885817342951520),(670,8191345279406278180960),(671,9445732885817342558304),(672,9445732885816805687392),(674,9445723876418527690848),(677,51682885427219),(680,14499618279578013556770),(692,106114550341785),(699,572024229798043703),(704,486445391383535689),(707,109962437927015),(721,824228557710090313),(722,120960776315042),(723,108312969625746),(734,1343509),(737,29017319088586640263872516),(740,1783485382601162818),(741,1024107),(747,118780799154817694094082084),(752,68726255485005),(758,16913375460),(761,69827377766485),(765,18444864046566870888793636277804122116),(769,26391030841352),(770,2028481146727829771642927361236998),(771,436896998315237396),(774,68726725189661),(776,139654017663150),(784,3579051173862111920148),(792,7416352313939464454240),(794,11342733460),(797,95668317397088),(800,6815127335798056132036216809005076),(825,1139527813981954144),(831,141304358510688),(834,141304157175935),(836,563005483590893597),(837,490949539156009030),(838,14499438098204019703812),(840,14647012050793696116740),(841,8412688192242479046804),(842,1783483732595408962),(845,1841997538375368710),(851,1765436344710070278),(852,1805968741356404742),(855,972894630923542681),(862,3252503),(864,90067113599800497121017868),(866,3984965149814021595204),(869,1769972933713297474),(870,3252519),(872,3350823),(873,3219755),(875,6778331174),(876,76170222666413744814088265),(878,2150158272886626212480041504374800),(880,454909745544110086),(886,1139528917520162912),(888,262470491963644309505084358662),(889,16617074130405028361817667588107321348),(890,10884011393588184809488),(891,17282053276049279475056317852958195716),(895,60480119677008),(897,46734747738132),(908,2150187987981889525463080228667396),(909,57177356312581),(913,1062975420436652134),(915,215421515808933400127878594564),(919,32039744327097051387052036),(921,2576121064631110260203554825437190),(925,970583378695953333385852747782),(926,262473817026188621641226010630),(927,163424709797464981081071755273),(928,1134996176338190460),(930,8389435484),(932,14610114065644726231046),(933,30529029805961730265759748),(942,14610114065644726198278),(943,549494685379813411),(945,14462540113055049785350),(959,262470491963644302907209203716),(961,436900846605951005),(969,1837537374759501890),(977,792726454291169289),(991,69825968513071),(1000,4611983291740613484550),(1005,15952378985548133978257422431836897286),(1013,66498890031611233592049800),(1022,8560320691077555454084),(1024,1026939476592099481),(1030,69827377815614),(1035,125908377215145),(1036,59380607877185),(1041,68726456713257),(1042,106114550341728),(1046,77379369995594190497701984),(1047,382846103252606981),(1058,8389304349),(1064,15302459497),(1072,59380540940329),(1096,532542),(1098,436899197472735261),(1099,53331481591837),(1102,468430992672481327),(1107,8389492795),(1110,8560320664682497744916),(1111,3579060210200169652249),(1116,47834460635158),(1120,4362526767),(1130,1031434826929193113),(1132,8523849836),(1134,572024229395619902),(1139,15369314452),(1140,59380540940324),(1142,117108324352147),(1144,436895897662758932),(1145,47834460618772),(1146,574473094970082794893887996036),(1150,118779397026608461018873860),(1154,69823350890544),(1156,8389361723),(1159,8389607525),(1160,8523849829),(1161,139100435202102),(1164,9445872431976057217044),(1166,105014165512240),(1169,9445602264932320223377),(1171,56631627276329),(1172,563009334029361188),(1173,12214222855),(1175,1024059),(1176,463904850171019305),(1177,554002134774620196),(1180,328785314464317460),(1182,468400752277266437),(1184,328785314934104084),(1185,532512),(1186,837769594772398121),(1187,454911396825079828),(1190,617050326775963684),(1191,486444290798067748),(1197,6913040425),(1198,4362559543),(1199,53332488560672),(1201,68725651447876),(1202,4362412064),(1204,35738087776304),(1205,50583374045204),(1207,6913040420),(1208,53330676416541),(1210,4362313753),(1213,9297731038478856626239),(1214,53330676359197),(1217,6510092317),(1221,463926292795432998),(1222,391847256133091353),(1226,4362584105),(1227,423386199433338905),(1235,972894630923542675),(1238,2576128491667288936085706539925510),(1240,69827377856604),(1246,391843407506751513),(1247,68725651447828),(1249,69825901404198),(1251,55531042054180),(1252,1053962173263904832),(1254,328789163828871193),(1255,2576128492272046993798200480104454),(1258,69827176489022),(1262,129757943210147),(1264,69825901084731),(1267,436895898602283033),(1268,58830852251718),(1271,572010484829003835),(1274,436896998315237401),(1279,69822948040727),(1280,53332421550100),(1281,58830852235300),(1282,69827176489054),(1284,51682885673030),(1285,32439284260889),(1286,21103969149527676949783973099494047750),(1287,8523309103),(1288,468400752277348360),(1289,69825498406943),(1292,69827175915551),(1295,571989590349651988),(1296,35738087710761),(1298,5704802324),(1300,11274821639),(1302,6571758233337262296218131197403161),(1303,17946687568739808141420639915704778758),(1304,60480119676993),(1310,46734680629268),(1311,2190757757739575665019350268755984),(1314,16979066908),(1315,2147688455),(1317,69823350923305),(1318,8389304397),(1322,60480052543526),(1326,184663529318678545),(1328,463922444504834121),(1331,1134999473396129854),(1333,468404601037856803),(1336,8523358267),(1337,6510092313),(1345,68727664713805),(1347,3837251568591855493145),(1349,35736879570961),(1350,60480119693379),(1352,68725584339012),(1353,69826370822199),(1354,130299510718512),(1359,1212453),(1361,148635831811342344),(1364,454910297112158237),(1365,68725181227028),(1366,68727664812117),(1367,1135000025904070780),(1380,139101643276346),(1383,121501874036756),(1389,1135009372893569078),(1395,69825901404225),(1403,120960776315033),(1404,534854781217969167059612000392),(1406,53332622778400),(1408,887268507200053349),(1409,14295531673),(1412,120960776314901),(1418,572016533216960585),(1421,7121204404911619604625),(1425,118782532991115391225872388),(1426,8389402653),(1429,8389353501),(1433,4362313745),(1435,3800421139085892444185),(1444,59380607361033),(1445,486444290798067732),(1446,572010485097562141),(1449,3984965149813551693844),(1450,563009332753702937),(1452,57177826205703),(1458,69825901060151),(1463,15052975561944064507934),(1465,1040509),(1466,68916741670833345115881609),(1467,65289853238757501162004578),(1468,14832083052),(1472,954875284611965077),(1475,3800358068347996520473),(1477,138554506059980),(1478,4161200135),(1480,60480119676975),(1482,495452589698654230),(1485,8389435433),(1486,35738087776297),(1491,139101106339898),(1494,59380608049219),(1496,391859901523484697),(1498,8449599696438547390597),(1499,237708971094869580593655521284),(1500,101553827599752209413570576),(1503,436896997308620822),(1505,3984965149813551734820),(1508,436884901942714397),(1510,57179973951495),(1512,391859901523484691),(1514,436900847075696665),(1515,69823350890537),(1517,14361993223),(1519,119988433544692036161126406),(1520,8389238813),(1521,463922444504809545),(1523,391847256401567769),(1531,1024092),(1532,68726859563056),(1544,864780199165861952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2482633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe920fdc10f03f5 0xcdc01a425b8b52 0x176110805c84cb 0x19c2135c5cd0761) (w 0x9403542778c86 0x90e2ca824280d7 0x1c62037c45700dd 0x2e3447e4281870e)) (q (w 0x72e2a381ca850b 0x672093ca25024d 0x18b41cb419d8b3a 0xa5e31b800c850f) (w 0x32154c67d0019 0xd5400642ab8cee 0xade1a7800c856b 0x3213cc2790019))) (q (q (w 0xd6400642bb86ae 0xafe1af800c857b 0x32161c60b0019 0x146c00642cd8cfe) (w 0x3633c800c85a3 0x1842169c6690a3d 0x3c400d42d78cd2 0x6e277801a81e3)) (q (w 0x5ba0b5c17102d5 0x5c40b6416f82e2 0x21e0b8808682db 0x1a2080c1710201) (w 0x201a034c3b513d2 0x5c61d982df1762 0xb7e226816708f9 0xb860328aa31281)))) (q (q (q (w 0x1a420a9c15303a1 0x28fc37e8a19020a 0x24cc10581e30886 0x271c16286d70486) (w 0x16640a080d90bb2 0x18ac48740d98422 0xe4c1094105931a 0x18720e8c80b0283)) (q (w 0x201c28485c90596 0x1b3c366863f011e 0x28144e1819b046e 0x1fec39c85fd13c2) (w 0xbac2c88a0f0c9e 0x20c1c8840e8417 0x272041c5e5099a 0x1f7215dc2bd0576))) (q (q (w 0x302171c7c1003a 0x3e40078019002e 0x2f8a007c4df092e 0x191c1da8391031a) (w 0xd200bc6290c8a 0x14410c4019804e 0x63606e87dc8183 0xb241b48ae712f5)) (q (w 0x25f41254219910e 0x18fc43c89ef0fee 0xbde22b83ce85e7 0xb2448280dd1225) (w 0x1fca17fca7115ce 0xbfe17f831d14e2 0x3e403b867307fd 0xbfc10c4301892a))))) (q (q (q (q (w 0x54e24481528433 0x21ba17fc8af0c09 0x2643a043078346 0x1411a431387b6) (w 0x7e443c80dd0fba 0x1342f8431b8b0a 0x15942b1826907b2 0x16743e0822104b6)) (q (w 0x221c2bd859b108e 0xc4a026c5850b22 0x161446a8269847e 0x16743e08591110e) (w 0x121a189c59b108e 0x8d41268879067e 0x5fc18b87f703f2 0x1644443857b00f2))) (q (q (w 0x1e1418d859b108e 0xc4c02682450fba 0x1362c2859d0f82 0x5fc17c82dd00a5) (w 0x43c183824d88ae 0x7e443c82690f0a 0x211c11382450fba 0x7f2122c8870f82)) (q (w 0xd14335823905da 0x1bac11a86d1090e 0x265c45c83b30772 0x3743ee810f049a) (w 0x1e140d1886f089a 0x211c2d481f910f2 0x221c12288d50f82 0x1f020d1c7c1108e)))) (q (q (q (w 0x5b20fec88711aa 0xfec19383150126 0x17c41b480e905b6 0x3c410189dd04b6) (w 0x18ec03686310e82 0xf6c40785a90936 0x5b602e82a30566 0xacc0b6825305d1)) (q (w 0x1f040fe805d0442 0x9020b6c80f110e 0x13e4478849b105a 0x7541bd80cd07f6) (w 0x158c31a838d0be2 0x15a4027825b0aca 0x88446a82a303ca 0x2404285a900ba))) (q (q (w 0x214437816d009f 0x372042c7c1110e 0xca4407416d8b46 0x20a0fec08b0fee) (w 0x1b0c2564083886a 0xb1c354862108ba 0xd9c1b883330662 0x21bc0e484c906d6)) (q (w 0x1d8406680f901e2 0x1f7405e80de8393 0x72607c886f0392 0x143c360854b17bd) (w 0x23c214870f0daa 0x7140bc83310d52 0x25a41b88369036a 0x23e4b588f30982)))))) (q (q (q (q (q (w 0x23c0bcc29710f1 0x7d443788310ec2 0x33413282c90e82 0x72407a80af0fba) (w 0x3e4078826501ca 0x1fdc1308296811f 0x2abc07a8741062e 0x203c00487dd01ca)) (q (w 0x120429e41c9811e 0x2ec0438037083e 0xfc11d809d088e 0x7e4091804f03ca) (w 0x12440f580770482 0x17ec2e6861a806f 0xe3c1ca81b70efe 0x13e264895f0876))) (q (q (w 0x211c0fc81570109 0x11740b083f3009e 0x23c44b588791402 0x7d441887610992) (w 0x212027c04d049e 0xb340d585fd0dfe 0x14f429f83e10866 0x4ac45c81af0766)) (q (w 0x126c03b82410206 0x7ac0268009049e 0x2f443bf408590f2 0x1ff40f0835d076a) (w 0xe5444383170fee 0xe340428847128e 0x117c25b84070982 0x72443c844d12d6)))) (q (q (q (w 0x3344188761009e 0x7d407c886f01e2 0x39455780f50e82 0x23c40780090fba) (w 0x21e49787f2809f 0x23e11588870496 0x25d43c0409d9306 0x39625b8bf68177)) (q (w 0x27604e84e9110e 0x1fca091cb730431 0xcbc443831d1792 0x11b424b80af0fb2) (w 0x48c04788290eb2 0x23c05d809d01f2 0x27403880ae813b 0x2f4174407186c6))) (q (q (w 0x1c44ae87d8813b 0x1f443ec402d805a 0x23c016888700e2 0x21a016c7591052) (w 0x1c6016880b062e 0x2fe2043cb2503a9 0x6ea047c5850bfa 0xca02fc05f0e7e)) (q (w 0xeac3114033816a 0x1c41908886816b 0x1e12016c02d1016 0x218411a40718776) (w 0x1d1205dc02d0bb2 0x11142f7412389aa 0x3e273800e835f 0x1bc20dbc4d70bc1))))) (q (q (q (q (w 0x32a0ddc7e30e6a 0x3c431840bb8176 0x7443ff81c9812e 0x1354062868883a3) (w 0x1fec39c802d03a2 0xd4a0e8c0bb018b 0x40c12081510a6a 0x13ec504847b0766)) (q (w 0x54622680770936 0x5ce2c881730469 0xab44748207007d 0x16fc0068235054a) (w 0x14ec31d84150bde 0x5440b9853f0cce 0x1ffc24d8297100e 0x203c2ec822b08b2))) (q (q (w 0xb43fd873903a2 0x203a0b9c0350176 0x5cc05d817d018a 0x75c58140c5806a) (w 0x201a0b9c0c50176 0x269c0b941d1852e 0x5ce06284970176 0x14c415f82c30019)) (q (w 0x1fac074863b001e 0x125c07c83010142 0x203a0fac1c900ee 0x7240fa817d0d12) (w 0x5cc1e281d108ea 0x31405d87fb005a 0x85418440c5815e 0x253c5a586c50aaa)))) (q (q (q (w 0xe4c2cb85e31522 0x246406b822a82e7 0x1ce40b9880f02fa 0x203c2f181a682e7) (w 0x74611581a7805a 0x7d60b987fb0d11 0x16c433381af0a81 0x13ec09384b70362)) (q (w 0x11344cb896b026a 0x1ffc14b8807021e 0x35c3e381b302e6 0x5f401680c50ee2) (w 0xb40e881f5101e 0x5ce01a80c50ee2 0x5c4de83cd0471 0x1b3440386fb020a))) (q (q (w 0x12dc07186cb041a 0x191c32289330052 0x6dc32f838d0c56 0x16443448213121e) (w 0x5e40785e30ff6 0x1dc405d824f005a 0x7440b980c50f8e 0xb2c0df80b08053)) (q (w 0xcec1e483c700fe 0x18a431681630aaa 0xb74087847b08fe 0x4165ca82348163) (w 0x2c427d800d0bea 0x43c16e898d064e 0x1ffc0a9880703ee 0x3143b887fb0e72))))))) (q (q (q (q (q (q (w 0x171c27481d10f8e 0xa42c8817307c6 0x170410240b1805a 0x23b41d185a503ae) (w 0x13a4168812902de 0x16fc0e74129892a 0xc9c1138129001a 0x7dc16e898d137a)) (q (w 0x1f1c3b88807063a 0x12541f184e908ae 0xf8c1f780b1052e 0x5cc06280bb0052) (w 0x5f400b402983a2 0x1f1c0b981d10052 0x1dc405d824f005a 0x90200bc0af018a))) (q (q (w 0xa603b849b15f2 0xdc440c83310fb5 0x5043e687431122 0x48c04b80f10c62) (w 0x178c01382c90b22 0x5c05d802d015e 0x257422c80888163 0x31641887610bb2)) (q (w 0x31442382630c61 0x2c405787dd009e 0xd401680170176 0x48c32485188163) (w 0xd40138071121e 0x2c600b80b1005a 0x251c01c8aa904f5 0xffa01cc393089a)))) (q (q (q (w 0x8d2005c00b01ea 0x2574564839301d6 0x2ccc12b8234818b 0x1512075c5911182) (w 0x2f6c07580970036 0x189421980c50936 0x176401383bb02fa 0x1f3200dc5910592)) (q (w 0x25e057827f0072 0x126c003891d0019 0x10cc2fa809702a2 0x6045ed86251462) (w 0xeec0be86550036 0xb242ec8035004e 0x2c40168591002e 0xac200dc2970176))) (q (q (w 0x14c4161800d0bda 0x554007863b0a72 0x2ec07c8b7508da 0x662007c01b092e) (w 0x115c00b80278b22 0x1dcc3c2802d0036 0x9a007c00f0e4a 0xb42f18851175a)) (q (w 0x2eb402d84f6804f 0x196432387450b96 0x24ac013405b8bc6 0xbac22b86590c56) (w 0x6c00b802d0bc6 0x11cc1c68212804f 0x1240738027092a 0x3c4ba801b005a))))) (q (q (q (q (w 0x92c0fe4027802e 0x4b402480e703e6 0x25d400d800f004e 0x16a013c017001e) (w 0x6c22b802d0b22 0x3e00b800f12ea 0x3c02dc0af0fb9 0x125c09f400f804e)) (q (w 0x25d41dd40278ce6 0x6c007822b004e 0x265a007c0bb002e 0x7540074017824e) (w 0x84405280348037 0x9e00d802d05ee 0x9c18b81f10f55 0x8d2013c00f005a))) (q (q (w 0x9c01687c1124e 0x32c5cd802c804f 0x41a013c02700b6 0x248c24881dd0846) (w 0x125c039409783d6 0x24bc3b740a583da 0x178c3068035014a 0x2b6c4c687ee8163)) (q (w 0x2c4487862b0c92 0xb40ef801b0163 0x9c15a82b7064e 0x2e2062c00f0576) (w 0x2c401640b996f2 0x2d540c387768163 0x12442478489006a 0x9c16680b10172)))) (q (q (q (w 0xaec15a82b7064e 0xb42f180c5001e 0x17d45fc401b8036 0xacc0f282d1001a) (w 0x9c00782cd06fa 0x6e01685910036 0x1dbc3f781090efd 0x83410a87e30e6a)) (q (w 0x191c324864509ae 0x164448787451266 0x6c40f582970baa 0xb40ea83170036) (w 0x176401c401b801e 0x21e443785910ec2 0x1c401480a5108e 0x7b41938879131a))) (q (q (w 0x1f7415b87f705ba 0xa5c15d81d5057a 0xb400780270036 0x125c01c886e814b) (w 0x16443b088470216 0x33456740398bb2 0x126c318886f0a7e 0x25c43c80390142)) (q (w 0x248c1be81e505a2 0xe60ea82cd03d6 0x112c09a8b0910dd 0xdf40d885310a66) (w 0xb3427d82d103ca 0x12540828846812f 0x150425b812f10de 0x176430f8433000e)))))) (q (q (q (q (q (w 0x17d41be82b30b22 0xb340878097001a 0x81c3d181388163 0x9e415785d911d2) (w 0x2c40d8882506f2 0xb340878097001a 0x75401c878502f2 0x9c00d87dd014a)) (q (w 0x6e057802d001e 0x3a013c5910059 0xd2007c01b0642 0x39c174401b87da) (w 0x25e1cc86c48073 0x2960c585050895 0x222058c5d90035 0x2c6058805b12ba))) (q (q (w 0x2e6016859101f5 0x92c3fb896900b5 0xb2405880b9018b 0x3c01685d9034e) (w 0x24a410380388163 0x6e2c885d90036 0x69c00d8a730f09 0x8ac016800f0162)) (q (w 0xe610083608037 0x2c600d8983001d 0x20634880d30101 0xa2c081828f05bd) (w 0x71c0bb814b051a 0x16f422e40b98362 0x81c10686c502ae 0x16442ec84c911d2)))) (q (q (q (w 0x3e424c8b7681d7 0x1fec39c80eb006a 0x3ae2a385910bb2 0x4ea07dc15713cd) (w 0x3ec030806b019e 0x8342aa889704be 0x16442ec81c311d2 0x3ac3b840618a8e)) (q (w 0x1fec39c824f00c2 0x22543a5406b878a 0x132405285570172 0x25ac0668a9f019a) (w 0xe641cd83c3100e 0x13243628161071a 0x2e603b83c50e72 0x3c016806b0469))) (q (q (w 0x2ee058801b0176 0x1bc4067815902f5 0x1dc40e1829b0e7a 0xd42fb82831606) (w 0x97c30d8625052a 0x83404185550b02 0x1ce42a388e9040e 0xb42ec85970ff6)) (q (w 0x2ec11a87ff0876 0x6e007801b0162 0x1ce00481e700e5 0x6b2058c3210035) (w 0x1e0c0528501076e 0xfcc34686e50d4e 0x1b1444e81610732 0x8543b088310fba))))) (q (q (q (q (w 0x13244748375041a 0x2962be85d90a8e 0x81c1ba8b0310dd 0x75405880a512de) (w 0xb400d800f0012 0x176443080cb078a 0x123440040a5805a 0x33e0ea801a8177)) (q (w 0x2c4052884706ea 0x21e2075c00f005a 0x7541ba886f0176 0xacc01f82271316) (w 0x23a410385810c4a 0x3c2ec80eb0876 0x15fc058801b014a 0xb44ad80cb005a))) (q (q (w 0x1bc40cd80ee807f 0x1fdc2fb827d02ba 0x97c30d8625052a 0x20c18b8afd0536) (w 0x23a421d80d5041a 0x1e1441881c300c2 0x1862ec857f0ec2 0x6c00780cf06ea)) (q (w 0x256c01680b1007e 0x8a42b4400f805a 0x2dd404d815503ca 0x21e200dc48d0d26) (w 0x3c11a403f83f2 0x13142f28096801f 0xee2dd803a812f 0x26e00789110059)))) (q (q (q (w 0xcfc02b803b1525 0x6c43c403b85ba 0x1ec3fb401b800a 0x29618b83210196) (w 0x3a058c64f0821 0x9c417d40bb93c2 0xbf402b827308fa 0x85416585c280af)) (q (w 0xcfc05d40cf8aaa 0x68407940bb801e 0x57c1c286250596 0x9d4138830d02b6) (w 0x103a06ac64f0616 0x211a075c4d3086e 0x23439d40ef8642 0x24cc50185d7141a))) (q (q (w 0x2eb405f825f012e 0xb42ec8027001e 0x11e41a88166811b 0x9aa079c25f0c5a) (w 0x3ee007802d0a92 0xb4108808d0dc1 0x23740798430811b 0x140c499866f0c02)) (q (w 0x256c10880270bb2 0x2eda079c02d001e 0xa12012cb49004a 0x1bdc01c86fb068e) (w 0x83416584010886 0x227430e861b0aaa 0x17f42a388e90396 0x3c01680270bb2)))))))) (q (q (q (q (q (q (q (w 0x1874067861a8073 0x17642fe854711d2 0x33e007802d004e 0x9642ad81e30049) (w 0x176437080d90486 0xb4108800f004e 0x3440334025858a 0x1a543bf83d70312)) (q (w 0xe4c5a5820d042a 0x97c5e180bf012e 0x176430d85f90486 0x3c013843b005a) (w 0x25e12e81f880cf 0xb43fd8739100e 0x3c0028219004e 0x25c43c40bf8642))) (q (q (w 0x1405f87611062 0x25e0078027005a 0xd4522806b0171 0xdb2035c5d9043e) (w 0x5d407d8a0f097a 0x97c52281f70386 0x1eb43e3806b07f2 0x17643fd87390ffe)) (q (w 0x3c10c8027005a 0x752035c321012e 0x1f7406e800900c2 0x25c035880f0f82) (w 0x1860078219005a 0x3c4ad821904dd 0x1ae03080f3005a 0x23402080450c05)))) (q (q (q (w 0xc840c64041858a 0x1844ad806b0082 0x40174041805a 0x26b40c9821501b6) (w 0x444554815f02ba 0xc3414c80631412 0xecc02b81850ebe 0x201c005844d11ea)) (q (w 0x115c05d81ab03f2 0xbac39c87fb005a 0x1dc020849b0392 0xcfc16e864f0ffe) (w 0x86440787ad03ee 0x3e43f54001801e 0x1dc000803509d2 0x1eb43ff80410936))) (q (q (w 0xbac0078219101e 0x187416581668003 0x142c33688b9068a 0x265c08784870017) (w 0x6ac0b881f9100e 0x1ce43fd85d90072 0x1c410c87ad0ffe 0x3c01380010082)) (q (w 0x2c040fc402f805a 0x50c0fb405781c6 0xd42748057100e 0x17640008071005e) (w 0x203c0208027005a 0x7da000c00f0432 0x1764474820d0416 0x3c10c880f005a))))) (q (q (q (q (w 0x86400087c701ba 0xbe1908001801e 0x25ac1c684b70109 0x2abc01b887916a6) (w 0x18c401080cd07d6 0x72424d807700da 0x8622b85d903d6 0x43c4cb800b0261)) (q (w 0xe40d581f910f2 0xb42ec802100e2 0x4020800f004e 0x211c3e088310ec2) (w 0x7ac050400b805e 0x26344ea803e8043 0xb7419f802100e2 0x21bc18b87f70c9e))) (q (q (w 0xbc3e088470016 0x60008041001e 0x8dc1cc82cb0de9 0x155430e861b1722) (w 0x1764474820d1386 0x151c00785fd004e 0x1f7406e80cf005a 0x60008041005e)) (q (w 0x1fec01280dd0f8d 0x256c10c80410e72 0x2e016800f0002 0x1d8441880250319) (w 0x44ad80410642 0xd2a000c00b005a 0x20c5a68175139e 0x1fec4078a4503ee)))) (q (q (q (w 0xa5412f82190e72 0xb42ec861b0bf2 0x3c01380010876 0xd424b86ae8017) (w 0x1fec1e28a4508b2 0x116411540218e72 0x176440787390ff6 0x3c01680010432)) (q (w 0xb42ec810c804b 0x201a017c00f004e 0xb201bc1430192 0xe600780270f7e) (w 0xf143e38037174d 0x840388025006a 0x1eb400585d9101e 0x3c01680010432))) (q (q (w 0x2e000802f01ba 0x3e400d40218642 0x19c00480350fba 0x2eb401087610f82) (w 0x9c01685d9005e 0x2c00083c5001e 0x9622c81d48037 0x9443784971001)) (q (w 0x6c01087611062 0x41e2802d0bb2 0x20c378401b8016 0x17e412f8039169a) (w 0xb42ec843b0c36 0x284c0ea800f004e 0x1d8400583170fee 0x3c00080211062)))))) (q (q (q (q (q (w 0xcfc064808a804f 0xc5c0c680378fee 0xbc013802510de 0x6c01087611062) (w 0x3c01685d90016 0x90a005c001078a 0x8444e383cf0876 0x26c01680010016)) (q (w 0x2e01b87dc8003 0x2007c4490a81 0x2dcc11a401b8aa6 0x17c22a847c8043) (w 0x24e409b83b900b2 0x1401f4025821e 0x2a016c7dd004f 0x403c812d062e))) (q (q (w 0x121a005c235005a 0xd940fc8879077e 0x203c19a81e10442 0xcd453380010fba) (w 0x2c11a880f0fba 0xc5c3b7400b8042 0xbe2798000805b 0x253201bc03d0001)) (q (w 0x9c5818145040e 0xdc42385a101f2 0xb1411a802f0f82 0x9e01787c10fba) (w 0x1e140178bd70f81 0x1e140138235101e 0x2e00580210fba 0x2010c5a90001)))) (q (q (q (w 0x8840004027874e 0xf62b380008073 0x2020c5630001 0x17ac00040578ac2) (w 0x17e00d83a080b3 0x2030c01b073d 0x8940004067843a 0x1b610d800080d7)) (q (w 0x203cc5650001 0x235400040838bd2 0x22e00d8550810b 0x28b2046c01b0de5) (w 0x22b400040978036 0x2865da80008137 0x205cc8170001 0x10bc00040bb91ce))) (q (q (w 0x32600d8604817f 0x2067c3af0001 0x78400040d182d2 0x38e1de800081b3) (w 0x2079c3db0001 0x7a400040fb82ca 0x4e0098000820b 0x2083c7230001)) (q (w 0x254000405d80ba 0x26604c8000812b 0xa02084c3d10001 0x2ac000410b8036) (w 0x43608e80008157 0x208ec01b05fd 0x6c0d140018446 0x25d452580888037))))) (q (q (q (q (w 0x2e06e800a8247 0x1f1a094c5a1150d 0x20c1fe40138026 0x41c082849501c6) (w 0x25d400940e389d2 0x2c1dd83210456 0xe0c0948812820b 0x37408241078702)) (q (w 0x2a605487a8820b 0x4a616b82a704cd 0x4a097c3210015 0x30a098c22b12e2) (w 0x4c2061c0590106 0x7e401780a9058a 0x2a6097800b020a 0x4c608286ed0015))) (q (q (w 0x3ec11f806d0251 0x1b606c83fb07ee 0x34406785a700ad 0x19cc06c806d0186) (w 0x41427484970142 0xc744a280ca80af 0x3e40ed810d00de 0x38c09883bf00ae)) (q (w 0x4bc00581050152 0x342005c0dd046a 0x17cc0e940578072 0x1b60fc800b0492) (w 0x1b2050c265101d 0xcdc137406d8642 0x1b401a80fd000a 0x7bc03040058016)))) (q (q (q (w 0x1b61c6803c80c3 0x2362002c0050469 0x282054c0570b8e 0x352067c00b03aa) (w 0xcfc00d804d00c6 0x93c18b87f705ba 0x1e41c680570b8e 0x2c437803901b2)) (q (w 0x33c3ee88310ec2 0x6c1d4880e8037 0x6e00580a910de 0x1a6c3758025007d) (w 0x35c1168a5d0366 0x20c43b0807103aa 0x1f743e0800b10de 0x1fdc1308740804b))) (q (q (w 0x30201fc317034a 0x81c033825907d6 0x3aa01fc099007e 0xec031838f0bbe) (w 0x211c4178053067e 0x75402682c5007e 0x21bc4188761004a 0x2843ee87c10016)) (q (w 0x14005801b16e6 0xd442281d48037 0x6e00d8234804b 0x30a01dc05909d9) (w 0x15c04184e1048e 0xd419b81f701fa 0x6c00580050642 0x83c02a4005846a))))))) (q (q (q (q (q (q (w 0x27fc085808b0d4e 0x7c05880a30222 0x113418e87e1067e 0x7e41628a6b100e) (w 0x3f4116859d0e72 0x2c01a83370f5a 0x8d400d8321000a 0xb9c036845e800b)) (q (w 0x374002400b819a 0xd1c1658116800b 0x23c541861b068a 0x6e321880d0bfa) (w 0x2fa00fcb650009 0xfe24a804901ce 0x142ee85850035 0x2e4064886e8037))) (q (q (w 0x11d40ea863f0fba 0xa5a026c8310ec2 0x1431f87dd014e 0x21c3c2804d0f82) (w 0x140c1d5852c809b 0x14e00288310ec2 0x2e4066860710dd 0x13443c803905d2)) (q (w 0x1cfa02ac1d5010e 0xbe428281390bfe 0x7540e1883103f6 0xb8c002810f0462) (w 0x143e088790fba 0x2bc0e1805280af 0x21e402a87c100ae 0x75402680870f0a)))) (q (q (q (w 0x1dc0ec805c809b 0x2943ee40538926 0x21c029863f00ab 0x23c2029c005009a) (w 0x2ac03c80cd071a 0x1f04010803901e6 0x13401b886f03aa 0x93c02a404d810e)) (q (w 0x105c0024055800a 0x1fdc0268055015e 0x14c0438879062e 0x1340728108809b) (w 0x2934030841a80a7 0x14e029802480ab 0x1d040338a950079 0x11bc16280ff01da))) (q (q (w 0x2e43e085fd0b0a 0x14c0268027092a 0x31c0804027800a 0x295411383030002) (w 0xc9c19f87dd0136 0xba42fe864f13aa 0x8401c83170fee 0x9c43781d501ae)) (q (w 0x600280530f0a 0xa1c0f7809708bd 0x18745dc85df0dfa 0x17f4162830f0e36) (w 0x43e0858d14ba 0xf14013886f01ae 0x20c43b0804d03aa 0x600280530f0a))))) (q (q (q (q (w 0x43c3fb82dd05f1 0x2bc3ee83170462 0xa5c05c88790f82 0x1400080530f0a) (w 0x5e2268016804f 0x1f74505829710f2 0x2bc3c2886f01ae 0x9c0ea804d06ba)) (q (w 0x402983170fee 0x15dc3ee4001800a 0xc5c3fb864f0012 0x9e00280530002) (w 0x12dc0c180db0101 0x1a5429e80ad00fe 0x188c2ef8433135a 0x14240ff835d0c3a))) (q (q (w 0x2754337834109f6 0xb8c162863f10f2 0x161432780270f82 0x21bc18b87f70bfa) (w 0x20c43b081d5006e 0x40f5849b00a6 0x32013c005009a 0xdcc16880411716)) (q (w 0x1dc02e8029069a 0x126c00480210072 0x12c02682cd03d6 0x140008027052e) (w 0xfac17382048013 0x13ec2258103029e 0xa9c15182a1001a 0x1d415d837d05b2)))) (q (q (q (w 0x21bc14b88790012 0x7ac01382cd006e 0x13402980010936 0x2a3452380b48003) (w 0x142c285fd0386 0x619080008013 0xc2013ca3d04a1 0xa600282910526)) (q (w 0x1bc44e7818f15f9 0x177c2e682cb0e66 0x2c545e68623084a 0x142fe829d0876) (w 0x225c09e86248063 0x1421d85850d16 0x1360898bbe8097 0x66c250869b16dd))) (q (q (w 0x28144d882b90596 0x1774321808f13aa 0x41c3b94053800a 0x16614b87ee80af) (w 0xc9c31681250019 0xf7c10b82f5087e 0x176002858b076a 0x144238b9510f1)) (q (w 0x17d4118805c80c3 0x211c17187c110f2 0x40774063800a 0xc5c00f87f680db) (w 0x1f9a03acb730642 0x1f7203bc001062e 0x1d45b980798642 0x1de497807680eb)))))) (q (q (q (q (q (w 0x2f84314806900b1 0x7545fb85dd0cb2 0x1dc2c283170fc6 0x24bc043802d000a) (w 0x118c023402d80ea 0x7540e1829b112e 0xc5c3fb8a0b06ba 0x2f34144823300ea)) (q (w 0x1614016806d0876 0x4cc19080050002 0x93c0524047805a 0x3427d847e80b3) (w 0x17d40304077859a 0x43c5f3832700ee 0x1fdc0008879076a 0x1c414b8005062e))) (q (q (w 0x1d4016804700da 0xb601680790642 0x153c227829f0c65 0x36c38a86910a22) (w 0x644230869b0852 0xfcc294852f084a 0xd4264835d02c2 0xe42c284751606)) (q (w 0x32a023c0050876 0x27401a4061805e 0xb74023887900c2 0x211c3b088310fee) (w 0xc5c03a80010552 0xb4065803903aa 0x1094378406d810e 0xaec27e804b07e6)))) (q (q (q (w 0x127426480730a52 0xd740268061006a 0xb740238879076a 0x1d8441887f70876) (w 0xc5c2c28001108e 0xc8400280cb03aa 0xb403a808700da 0xe45818024808f)) (q (w 0x2e02025c02d0196 0x244174803d07e2 0xb54168800d09c6 0x7ac000837d03ca) (w 0x32c01c8b03059a 0x13c58d400d800a 0x3415e82bb0256 0x32c190829701e6))) (q (q (w 0x11c0258075005a 0xc8402587dc801b 0x21c02c400d801a 0x21c03c8005001a) (w 0xdf41558006808f 0x1ac019807d016e 0x3e45818497028a 0x9416681eb0002)) (q (w 0x11c016800d049e 0xa5c031402580ea 0xb3412780250002 0xc840068075008e) (w 0x2bc006c02500f2 0x18fc006402596e6 0x419088470db2 0x2bc0028025001a))))) (q (q (q (q (w 0x39c05d4001801a 0x1ecc00887b8801b 0x6a008c0050f5e 0xb2c2858349166e) (w 0x9dc497866f0052 0x190c2f9808f00a6 0x400287390bfa 0x6c115817e8037)) (q (w 0x41fc800d006a 0x940068018804b 0x12012c00107f2 0xb140908029811e) (w 0x1f02016c0010f5a 0xb2411580290246 0x41fc8025005a 0x2dcc009880e804b))) (q (q (w 0x168c21640298002 0x405c87ff0052 0x18fc08d4029800a 0x1fec08e89f50f8e) (w 0xa401a80250e72 0x7da016c00107f2 0xfe400d817f003e 0xce0008029006a)) (q (w 0x6fc18c84770269 0xd7450286dd090a 0x193c0a48a0f143e 0xb401987c703ee) (w 0x9c00d817f0ff6 0xd41fc802501ae 0x142fe85850052 0x1bc1f1401b8002)))) (q (q (q (w 0x16142fe84390002 0x13043654029800a 0x110c14386fb08ba 0x8bc0e6402d800a) (w 0x24e41708b870232 0x187401385cd005a 0xc3c52e871b0c46 0x24014803501ae)) (q (w 0x2dcc16280a7101e 0x17f42c2801b0f5a 0x941fc87fb0e72 0x944ba8001000a) (w 0x1a004c00107f2 0x405940078362 0x2bc00080128037 0x9600d8b25101e))) (q (q (w 0x2f52013c0010012 0x280409a836f032a 0x27d444b84c912be 0xd400d81c301ae) (w 0x1dc43fd8009004e 0x9e00080050b0a 0x400480af0025 0xa5c03488068027)) (q (w 0x42c287fb0ffe 0x19044114029800a 0x2e405f87ad019a 0x1bec01483c5092a) (w 0x191c25b84d70d96 0x196432f86290c8a 0x24009880f0bba 0x9c2c287710ff6))))))))) (q (q (q (q (q (q (w 0x4e00280010036 0x1f1c08d81b3002d 0x7dc1ae80af052e 0x2aac40780270012) (w 0x4c01a801b01ae 0x4e00280010ee2 0x2ec3e0401794e6 0x9e00989650037)) (q (w 0x189c324826d05e1 0x115c0e04029800a 0x1c943b98013005b 0x1e12019c005002e) (w 0x5e00b80330456 0x5e00b89830025 0x161c00889090f55 0x1c9c1044011800a))) (q (q (w 0x7fc32d85e70e5e 0x20fc32488a71442 0x25942e587430fce 0x1e4a019c0051516) (w 0x229c32d81470622 0xbc401486d305ca 0x1d743b1869b0d22 0x3dc50880450462)) (q (w 0xcc03289cd170e 0x265449e8a8b0372 0x4402b82c112ca 0x115c2e5800d0b0e) (w 0x2401f80e703e6 0x4c00b80490496 0x100402f400d800a 0x7bc49e83d307aa)))) (q (q (q (w 0x1d840138a210eba 0x4c16083b50b16 0x2ec3e0800500ca 0x3442387f710f2) (w 0xfc125822b03e6 0x5c22b80e70092 0xb2006c01312ea 0x3403887250ee6)) (q (w 0xa2006c0050026 0x1dac4b28995037a 0x1542c5843d0176 0x26fc066802b013e) (w 0x242638aad12c6 0x643928773006a 0x260028013001a 0x250c1b4818f145d))) (q (q (w 0x142c282c90bba 0x4c00680190e4a 0x3401a88450012 0x34009801900e2) (w 0x2062006c12d0013 0x161432f83710a4e 0xbbc00282c90bba 0x4659280010caa)) (q (w 0x14008807b0111 0x4417980ae8027 0x5c00987dc802f 0xdc00440138022) (w 0x3e4009801a802f 0x4008822b101e 0xbc00440138012 0x9e05787c68033))))) (q (q (q (q (w 0x1fec2c280310049 0x400280170ffe 0xb244b88012802f 0x640654013802e) (w 0x24c40cb82f8802f 0x19645f0862b0de2 0x180c5a4824b1656 0x18742fb85ff0462)) (q (w 0x5c16285850bba 0x24bc3f08027000a 0x45b987390ff6 0x2bda012c001101e) (w 0x125c2ee865f096e 0x2592013c0090026 0x18fc21982d3000e 0x1a143ee8623002a))) (q (q (w 0x76c24b80a70bfa 0x642c2801301f2 0x940138017059e 0x1e00080050012) (w 0x6c43538b230299 0x92c5998965036a 0x180c01187f700a2 0x125c118807b0352)) (q (w 0xb3c2c280f90026 0x9c4188761002e 0x16c0028009004a 0x2bda003c027000e) (w 0x4c24b800709d2 0x4e01a80078012 0x2814225811f0ce9 0x18742ef85cd135a)))) (q (q (q (w 0xb142c285fd0086 0x1ffa00ac0050026 0x440740178002 0x9600087c68033) (w 0x12013c4d50025 0x8c400240298b0a 0xb600088068057 0x4a017c45d0025)) (q (w 0x36c009403181a6 0x1e00383ac8067 0x1ce201ac0f50011 0x43fd40378002) (w 0x10e0068114807f 0x12022c5fd0009 0x17dc00240478bfe 0x12e22680128093))) (q (q (w 0x4a026c4510025 0x21400440518982 0x156479801280a7 0x4a02bc96b0025) (w 0x44e440598e06 0x17e257801280b7 0x12030c08d0025 0x2984009406386ba)) (q (w 0xcdc0094065800a 0x34517800480d3 0x1b6079800880d7 0x1be00480011821) (w 0x4a038c0950011 0x340ce4073824e 0x1d606f8008801b 0x1200ec01d0009)))))) (q (q (q (q (q (w 0x2f4004407780f6 0x7fc00240798026 0x1f6078800880f7 0x22000c00101d1) (w 0xb8c0024009809e 0x2e0058012800b 0x4e27a80270cbd 0x4a013c02717ed)) (q (w 0x4e00c85dd125e 0x6603e80110035 0x1aa00dc07d0175 0x6c51487c10bba) (w 0xdc41b4818f0032 0x6600982c90052 0x1f0401380090175 0x1aa004c019004e))) (q (q (w 0xda40088965031e 0xa40048b590bba 0x312008c0130592 0x4400982c900d2) (w 0x1b2c028802e8023 0x1a341f3804d0062 0x29ac35380230da6 0x1f7402380490056)) (q (w 0xa45ac824f000a 0x9c4188b330592 0x440048965036a 0x1a418280af0026) (w 0x600880010026 0xa5c01640058456 0x7dc00f80ab00f2 0x94070806d0002)))) (q (q (q (w 0x4603680aa8013 0x1c4007401381c2 0x12d40b5819f0126 0x199c041805b04aa) (w 0xe4036831d000a 0x5f401d82dd01c2 0x2401281f7003e 0x84003400f8002)) (q (w 0x3c3328041007a 0x5f401d8013006a 0xe400081f7003e 0x1e004802501c2) (w 0x14c00b816d015d 0x2ec03a806f047a 0x7da003c0e1000e 0x26003800100ee))) (q (q (w 0xb4507801504b1 0xba431f81f7040e 0xdc01f80010052 0x240128007058a) (w 0x15431f802c801f 0x1bc033803d071a 0x11421c800f019a 0x2401280070052)) (q (w 0x240578024800f 0x12430e4007800e 0x2c02885c70376 0x1fbc025805700b2) (w 0x7140da895d1182 0xa4164829706e2 0x3340038069000a 0x16402f86f08013))))) (q (q (q (w 0x1f54031832b0096 0x2439887c91226 0x7140da8011019a 0xc741b4829706e2) (w 0x1416480690196 0x1a40578001000e 0x6240064009800e 0x17d43f7874900ba)) (q (w 0x740158b9d1182 0x5f414b8371038a 0x1a400289710002 0xb24014800916b2) (w 0x1cc032400b800e 0x12c348803100c2 0x10c039847a801b 0x1af400680030066))) (q (q (w 0x1ec0318a210e92 0x1f243ea87c50096 0xdc40e281b50016 0x1a40028971052e) (w 0xb24014800916b2 0x1a418e80af000e 0x1000e 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h22 h28 h44 h56 h58 h60 h64 h89 h90 h92 h94 h122 h123 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u60 Z3052 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4068,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u65 Z840 65),(R u37 Z1906 37),(R u56 Z2815 56)⟩,⟨⟨(R u22 Z264 22),Z4151,(R u22 Z264 22),(R u22 Z264 22)⟩,(R u22 Z1083 22),Z2203,Z3306⟩,⟨Z488,(R u123 Z1387 123),Z2386,Z3696⟩,⟨(R (R Z677 u30 30) u142 142),(R u37 (R u1 Z1666 1) 37),Z2650,Z3954⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4087,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u90 Z905 90),Z1958,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u7 Z336 7),(R u71 Z1158 71),(R u37 Z2278 37),Z3353⟩,⟨Z525,(R u94 (R u90 Z1539 90) 94),Z2435,Z3866⟩,⟨(R u71 Z736 71),Z1737,(R u60 Z2667 60),Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4107,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,(R u56 Z2031 56),(R (R u123 Z3050 123) u124 124)⟩,⟨(R u1 Z392 1),(R u22 Z1193 22),Z2336,Z3443⟩,⟨Z577,Z1568,Z2485,Z3914⟩,⟨Z770,Z1814,(R u101 Z2736 101),Z3997⟩⟩,⟨⟨⟨Z159,Z4129,Z159,Z159⟩,Z1006,(R (R Z2142 u58 58) u170 170),(R u94 Z3199 94)⟩,⟨(R Z465 u26 26),(R u57 Z1251 57),Z2358,Z3639⟩,⟨(R Z620 u5 5),Z1603,(R (R Z2588 u113 113) u122 122),Z3935⟩,⟨Z796,Z1868,Z2770,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4072,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u22 Z865 22),(R u37 Z1911 37),Z2832⟩,⟨⟨(R u7 Z304 7),Z4157,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R u22 Z1100 22) u30 30) u150 150),Z2250,Z3317⟩,⟨Z497,(R (R Z1468 u30 30) u157 157),Z2394,Z3750⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),(R u56 Z2654 56),Z3960⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,Z919,(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57)⟩,⟨(R u7 Z341 7),(R u71 Z1169 71),(R u37 Z2290 37),Z3384⟩,⟨Z544,Z1554,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3897⟩,⟨(R u71 Z745 71),Z1754,Z2689,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4113,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z964,(R Z2060 u120 120),(R u57 Z3112 57)⟩,⟨(R u65 Z424 65),(R u56 (R u22 Z1197 22) 56),Z2342,Z3472⟩,⟨Z587,Z1574,(R u57 Z2493 57),Z3919⟩,⟨Z774,Z1822,(R u56 Z2754 56),Z4036⟩⟩,⟨⟨⟨Z163,Z4133,Z163,Z163⟩,(R Z1020 u92 92),Z2161,Z3211⟩,⟨(R u90 Z472 90),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2367,Z3649⟩,⟨Z637,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2594,Z3939⟩,⟨Z802,(R u37 (R Z1888 u5 5) 37),Z2784,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u22 Z877 22),(R u101 Z1932 101),(R Z2856 u120 120)⟩,⟨(R u71 Z319 71),(R u7 Z1135 7),Z2256,Z3321⟩,⟨Z509,(R (R Z1472 u30 30) u157 157),Z2408,Z3755⟩,⟨(R u7 Z714 7),Z1724,(R u60 (R u56 Z2658 56) 60),Z3966⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57)⟩,⟨(R Z360 u136 136),(R u71 Z1175 71),(R u101 Z2304 101),Z3390⟩,⟨Z548,Z1558,Z2465,Z3905⟩,⟨Z758,Z1763,Z2700,Z3986⟩⟩,⟨⟨⟨Z141,Z4117,Z141,Z141⟩,(R (R Z991 u28 28) u148 148),(R u57 Z2074 57),(R u57 Z3123 57)⟩,⟨Z444,(R u56 Z1201 56),Z2346,Z3506⟩,⟨(R Z596 u92 92),Z1584,Z2511,Z3923⟩,⟨Z778,(R (R Z1839 u44 44) u164 164),(R u22 Z2760 22),Z4040⟩⟩,⟨⟨⟨Z183,Z4139,Z183,Z183⟩,(R u22 Z1025 22),(R (R Z2168 u105 105) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u90 Z478 90),Z1355,Z2372,Z3665⟩,⟨Z652,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3945⟩,⟨Z806,(R u101 Z1892 101),(R (R Z2803 u86 86) u120 120),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4083,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u90 Z892 90),(R u101 Z1937 101),(R u56 Z2875 56)⟩,⟨(R u71 Z328 71),(R u7 Z1145 7),Z2264,Z3327⟩,⟨Z519,(R u94 Z1529 94),Z2415,Z3774⟩,⟨(R u7 Z723 7),Z1729,(R u60 Z2662 60),Z3970⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4103,(R u65 Z69 65),(R u65 Z69 65)⟩,Z940,(R u56 Z2025 56),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R u71 Z369 71),(R u56 (R u22 Z1186 22) 56),Z2330,Z3420⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1563,Z2477,Z3909⟩,⟨Z764,Z1788,(R u37 Z2714 37),Z3991⟩⟩,⟨⟨⟨Z155,Z4121,Z155,Z155⟩,(R (R Z996 u28 28) u148 148),Z2126,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z455,(R (R Z1231 u86 86) u120 120),Z2351,Z3613⟩,⟨Z600,Z1589,(R (R Z2565 u58 58) u178 178),Z3927⟩,⟨Z790,Z1848,(R u56 (R u22 Z2766 22) 56),Z4044⟩⟩,⟨⟨⟨Z188,Z4145,Z188,Z188⟩,(R (R Z1072 u69 69) u86 86),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3261 u125 125)⟩,⟨(R u90 Z482 90),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2380,Z3689⟩,⟨Z667,(R u94 Z1646 94),(R Z2643 u113 113),Z3950⟩,⟨(R u1 Z817 1),(R u101 Z1899 101),(R u56 Z2808 56),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4069,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z849 65),(R u37 Z1907 37),Z2817⟩,⟨⟨(R u22 Z267 22),Z4152,(R u22 Z267 22),(R u22 Z267 22)⟩,(R u22 Z1088 22),Z2214,(R (R Z3311 u120 120) u124 124)⟩,⟨Z493,(R (R Z1388 u89 89) u92 92),Z2388,Z3742⟩,⟨(R (R Z678 u30 30) u142 142),(R u37 (R u1 Z1672 1) 37),Z2651,Z3955⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,Z906,(R u37 (R u7 Z1962 7) 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u7 Z338 7),(R u71 Z1161 71),(R u37 Z2281 37),Z3359⟩,⟨Z526,(R u94 (R u90 Z1545 90) 94),Z2439,Z3868⟩,⟨(R u71 Z739 71),Z1749,Z2676,Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4108,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,Z2033,(R u57 Z3106 57)⟩,⟨(R u1 Z398 1),(R u22 Z1194 22),Z2339,Z3446⟩,⟨Z579,Z1569,Z2486,Z3915⟩,⟨Z771,Z1817,(R u101 Z2742 101),Z3998⟩⟩,⟨⟨⟨Z160,Z4130,Z160,Z160⟩,Z1012,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u94 Z3200 94)⟩,⟨Z467,(R u57 Z1253 57),Z2361,Z3641⟩,⟨(R Z621 u5 5),Z1606,(R (R Z2589 u113 113) u122 122),Z3936⟩,⟨Z797,Z1869,(R u22 Z2771 22),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4073,(R u65 Z21 65),(R u65 Z21 65)⟩,Z868,(R u37 Z1913 37),Z2847⟩,⟨⟨(R u7 Z305 7),Z4160,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R u22 Z1101 22) u30 30) u150 150),Z2251,Z3318⟩,⟨Z499,(R (R Z1469 u30 30) u157 157),Z2401,Z3752⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1698 65) 101),(R u60 Z2655 60),Z3963⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57)⟩,⟨(R u7 Z342 7),(R u71 Z1171 71),(R u37 Z2291 37),Z3385⟩,⟨Z545,Z1555,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3898⟩,⟨(R u71 Z746 71),Z1758,(R (R Z2694 u120 120) u124 124),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z966,(R Z2061 u120 120),(R u57 Z3116 57)⟩,⟨(R (R Z436 u89 89) u105 105),(R u56 (R u22 Z1198 22) 56),Z2343,Z3496⟩,⟨(R Z593 u92 92),Z1579,(R u57 Z2497 57),Z3920⟩,⟨Z775,Z1825,(R u56 Z2755 56),Z4037⟩⟩,⟨⟨⟨Z164,Z4134,Z164,Z164⟩,(R Z1021 u92 92),(R (R Z2164 u105 105) u122 122),Z3227⟩,⟨Z473,Z1341,Z2368,Z3651⟩,⟨(R Z646 u69 69),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2606,Z3940⟩,⟨Z803,(R u101 Z1889 101),Z2796,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,Z880,(R u101 Z1933 101),(R u56 Z2862 56)⟩,⟨(R u71 Z320 71),(R u7 Z1137 7),Z2258,Z3322⟩,⟨Z512,(R u94 Z1475 94),Z2409,Z3756⟩,⟨(R u7 Z716 7),Z1726,(R u56 Z2659 56),Z3967⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z365 71),Z1182,(R u101 Z2317 101),Z3412⟩,⟨Z551,Z1559,Z2468,Z3906⟩,⟨Z759,Z1765,(R u37 Z2703 37),Z3987⟩⟩,⟨⟨⟨Z152,Z4118,Z152,Z152⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨Z447,(R u56 Z1202 56),Z2347,Z3519⟩,⟨(R Z597 u92 92),Z1585,Z2541,Z3924⟩,⟨Z780,(R (R Z1842 u44 44) u164 164),(R u22 Z2762 22),Z4041⟩⟩,⟨⟨⟨Z184,Z4140,Z184,Z184⟩,(R u22 Z1028 22),(R Z2169 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z479,Z1358,Z2373,Z3666⟩,⟨Z653,(R u94 Z1634 94),(R (R Z2618 u59 59) u179 179),Z3946⟩,⟨Z808,(R u101 Z1895 101),(R (R Z2805 u86 86) u120 120),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,(R u101 Z1938 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u71 Z330 71),(R u7 Z1146 7),Z2267,Z3328⟩,⟨Z520,(R u94 (R u90 Z1532 90) 94),Z2418,Z3823⟩,⟨(R u7 Z725 7),Z1732,(R u60 (R u56 Z2664 56) 60),Z3971⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R u65 Z70 65),(R u65 Z70 65)⟩,Z944,(R u56 Z2028 56),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z386,Z1187,Z2332,Z3424⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1564,Z2482,Z3910⟩,⟨Z765,Z1791,(R u37 Z2716 37),Z3992⟩⟩,⟨⟨⟨Z156,Z4122,Z156,Z156⟩,Z999,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z458,(R (R Z1232 u86 86) u120 120),Z2353,Z3632⟩,⟨Z602,Z1590,(R (R Z2567 u58 58) u178 178),Z3928⟩,⟨Z791,Z1865,(R u56 Z2767 56),Z4045⟩⟩,⟨⟨⟨Z189,Z4146,Z189,Z189⟩,(R (R Z1073 u69 69) u86 86),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3293⟩,⟨(R u90 Z483 90),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2382,Z3690⟩,⟨(R (R Z673 u30 30) u142 142),(R u94 Z1647 94),Z2647,Z3951⟩,⟨(R u1 Z823 1),(R u101 Z1901 101),(R u56 Z2810 56),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4070,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z859 u89 89) u113 113),(R u37 Z1908 37),Z2821⟩,⟨⟨(R Z269 u5 5),Z4153,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R u22 Z1097 22) u30 30) u150 150),(R u123 Z2216 123),(R (R Z3312 u120 120) u124 124)⟩,⟨Z494,Z1447,Z2389,Z3745⟩,⟨(R u94 Z681 94),(R u37 (R u1 Z1677 1) 37),(R u60 (R u56 Z2652 56) 60),Z3958⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4089,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u90 Z910 90),(R u37 (R u7 Z1971 7) 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u7 Z339 7),(R u71 Z1163 71),(R u37 Z2284 37),Z3380⟩,⟨Z529,(R u94 (R Z1550 u86 86) 94),Z2444,Z3895⟩,⟨(R u71 Z740 71),Z1750,Z2677,Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4109,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,Z2048,(R u57 Z3110 57)⟩,⟨(R u1 Z401 1),(R u56 (R u22 Z1195 22) 56),Z2340,Z3449⟩,⟨Z581,Z1571,Z2487,Z3916⟩,⟨Z772,Z1818,(R (R Z2748 u113 113) u125 125),Z4034⟩⟩,⟨⟨⟨Z161,Z4131,Z161,Z161⟩,(R Z1017 u92 92),Z2154,(R u94 Z3204 94)⟩,⟨(R u90 Z469 90),(R u57 Z1254 57),Z2362,Z3644⟩,⟨(R Z625 u5 5),Z1614,(R (R Z2591 u113 113) u122 122),Z3937⟩,⟨Z800,(R u37 Z1875 37),(R u22 Z2772 22),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4074,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u22 Z871 22),(R u37 Z1914 37),Z2850⟩,⟨⟨(R u7 Z314 7),Z4161,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R u22 Z1102 22) u30 30) u150 150),Z2253,Z3319⟩,⟨Z500,(R (R Z1470 u30 30) u157 157),Z2404,Z3753⟩,⟨(R u7 Z710 7),Z1712,(R u60 Z2656 60),Z3964⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4093,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57)⟩,⟨(R u7 Z343 7),(R u71 Z1172 71),(R u37 Z2294 37),Z3386⟩,⟨Z546,Z1556,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3899⟩,⟨(R u71 Z748 71),Z1760,(R (R Z2695 u120 120) u124 124),Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z969,(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨Z440,Z1199,Z2344,Z3501⟩,⟨Z594,Z1580,(R u57 Z2499 57),Z3921⟩,⟨Z776,Z1830,(R u56 (R u22 Z2757 22) 56),Z4038⟩⟩,⟨⟨⟨Z181,Z4135,Z181,Z181⟩,(R Z1022 u92 92),(R (R Z2166 u105 105) u122 122),Z3231⟩,⟨(R u90 Z476 90),Z1352,Z2369,Z3661⟩,⟨(R Z647 u69 69),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2613,Z3943⟩,⟨Z804,(R u101 Z1890 101),(R (R Z2801 u86 86) u120 120),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z883 22),(R u101 Z1934 101),(R u56 Z2863 56)⟩,⟨(R u71 Z321 71),(R u7 Z1139 7),Z2260,Z3323⟩,⟨Z514,(R (R Z1499 u89 89) u125 125),Z2411,Z3757⟩,⟨(R u7 Z720 7),Z1727,(R u56 Z2660 56),Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4101,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,Z2022,(R u123 (R u121 Z3036 121) 123)⟩,⟨(R u71 Z366 71),(R u22 Z1183 22),(R (R Z2325 u105 105) u125 125),Z3413⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1560,Z2470,Z3907⟩,⟨Z761,Z1773,(R u37 Z2710 37),Z3989⟩⟩,⟨⟨⟨Z153,Z4119,Z153,Z153⟩,(R (R Z994 u28 28) u148 148),(R u57 Z2080 57),Z3158⟩,⟨Z451,Z1213,Z2348,Z3524⟩,⟨(R Z598 u92 92),Z1586,(R (R Z2562 u58 58) u178 178),Z3925⟩,⟨Z782,(R (R Z1843 u44 44) u164 164),(R u56 Z2764 56),Z4042⟩⟩,⟨⟨⟨Z185,Z4141,Z185,Z185⟩,(R u22 Z1032 22),Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u90 Z480 90),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2374,Z3668⟩,⟨Z656,(R u94 Z1636 94),(R (R Z2619 u59 59) u179 179),Z3947⟩,⟨Z811,(R u101 Z1896 101),Z2806,Z4060⟩⟩⟩,⟨⟨⟨⟨Z35,Z4085,Z35,Z35⟩,(R u90 Z899 90),(R u101 Z1939 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1148 7),(R Z2270 u124 124),Z3351⟩,⟨Z522,(R u94 (R u90 Z1533 90) 94),Z2432,Z3824⟩,⟨(R Z728 u143 143),Z1734,(R u60 (R u56 Z2665 56) 60),Z3972⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4105,(R u65 Z71 65),(R u65 Z71 65)⟩,Z945,Z2029,(R u123 (R u121 Z3040 121) 123)⟩,⟨Z387,(R u56 Z1189 56),Z2333,Z3425⟩,⟨Z574,Z1565,Z2483,Z3912⟩,⟨Z768,Z1799,(R Z2722 u181 181),Z3993⟩⟩,⟨⟨⟨Z157,Z4123,Z157,Z157⟩,Z1002,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z461 u26 26),(R u57 Z1248 57),Z2354,Z3633⟩,⟨Z605,Z1591,Z2579,Z3929⟩,⟨Z794,Z1866,(R u56 (R u22 Z2768 22) 56),Z4048⟩⟩,⟨⟨⟨Z190,Z4147,Z190,Z190⟩,(R u22 Z1077 22),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3294⟩,⟨(R u90 Z485 90),(R (R Z1367 u59 59) u155 155),Z2383,Z3691⟩,⟨(R (R Z675 u30 30) u142 142),(R Z1657 u92 92),(R u56 Z2648 56),Z3952⟩,⟨(R u1 Z827 1),(R u101 (R Z1904 u69 69) 101),(R u56 Z2811 56),Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4071,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z864,(R u37 Z1910 37),Z2824⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4156,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R (R (R u22 Z1098 22) u30 30) u150 150),(R Z2218 u105 105),(R (R Z3315 u120 120) u124 124)⟩,⟨Z496,Z1463,Z2392,Z3746⟩,⟨(R u94 Z694 94),(R u37 (R u1 Z1678 1) 37),(R u56 Z2653 56),Z3959⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4090,(R u1 Z41 1),(R u1 Z41 1)⟩,Z917,(R u37 (R u7 Z1973 7) 37),(R u57 Z2923 57)⟩,⟨(R u7 Z340 7),(R u71 Z1165 71),(R u37 Z2285 37),Z3382⟩,⟨Z540,Z1553,Z2450,Z3896⟩,⟨(R u71 Z742 71),Z1752,Z2683,Z3979⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4112,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,Z2055,(R u57 Z3111 57)⟩,⟨(R u65 Z415 65),(R u22 Z1196 22),Z2341,Z3469⟩,⟨Z583,Z1572,(R u57 Z2490 57),Z3918⟩,⟨Z773,Z1819,Z2753,Z4035⟩⟩,⟨⟨⟨Z162,Z4132,Z162,Z162⟩,(R Z1018 u92 92),Z2158,(R (R Z3205 u122 122) u125 125)⟩,⟨Z470,(R u94 (R u90 Z1331 90) 94),Z2366,Z3645⟩,⟨Z631,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2592 u113 113) u122 122),Z3938⟩,⟨Z801,(R u37 Z1876 37),(R u22 Z2773 22),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4077,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u22 Z876 22),(R Z1931 u166 166),(R Z2855 u120 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4167,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1132 7),Z2254,Z3320⟩,⟨Z503,(R (R Z1471 u30 30) u157 157),Z2406,Z3754⟩,⟨(R u7 Z713 7),Z1723,Z2657,Z3965⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4094,(R Z61 u130 130),(R Z61 u130 130)⟩,Z924,(R u101 (R u71 Z1999 71) 101),(R u57 Z2927 57)⟩,⟨(R u7 Z344 7),(R u71 Z1174 71),(R Z2299 u173 173),Z3388⟩,⟨Z547,Z1557,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3900⟩,⟨(R u71 Z749 71),Z1761,(R (R Z2698 u120 120) u124 124),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z970,(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨Z441,(R u56 Z1200 56),Z2345,Z3505⟩,⟨(R Z595 u92 92),Z1583,(R u57 Z2503 57),Z3922⟩,⟨Z777,Z1831,Z2758,Z4039⟩⟩,⟨⟨⟨Z182,Z4138,Z182,Z182⟩,Z1023,(R (R Z2167 u105 105) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z477,Z1353,Z2371,Z3663⟩,⟨(R Z649 u69 69),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3944⟩,⟨Z805,(R u101 Z1891 101),(R (R Z2802 u86 86) u120 120),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z888 u26 26),(R u101 Z1936 101),(R u56 Z2869 56)⟩,⟨(R u71 Z327 71),(R u7 Z1143 7),Z2262,Z3324⟩,⟨Z515,(R u94 (R u90 Z1527 90) 94),Z2414,Z3767⟩,⟨(R u7 Z722 7),Z1728,(R u60 Z2661 60),Z3969⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R u65 Z68 65),(R u65 Z68 65)⟩,Z938,(R u56 Z2023 56),(R u123 (R u121 Z3037 121) 123)⟩,⟨(R u71 Z367 71),(R u22 Z1184 22),Z2329,Z3417⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1562,Z2476,Z3908⟩,⟨Z762,Z1787,(R u37 Z2712 37),Z3990⟩⟩,⟨⟨⟨Z154,Z4120,Z154,Z154⟩,(R (R Z995 u28 28) u148 148),Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z453,Z1225,Z2349,Z3610⟩,⟨Z599,Z1588,(R (R Z2563 u58 58) u178 178),Z3926⟩,⟨Z785,(R (R Z1844 u44 44) u164 164),(R u56 Z2765 56),Z4043⟩⟩,⟨⟨⟨Z187,Z4142,Z187,Z187⟩,(R Z1049 u5 5),Z2188,(R u123 Z3256 123)⟩,⟨Z481,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2379,Z3670⟩,⟨Z663,Z1641,(R u123 Z2640 123),Z3948⟩,⟨(R u1 Z814 1),(R u101 Z1898 101),(R u56 Z2807 56),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4086,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u90 Z904 90),(R u101 Z1940 101),(R (R u56 Z2882 56) u184 184)⟩,⟨Z334,(R u7 Z1149 7),(R Z2274 u124 124),Z3352⟩,⟨Z523,(R u94 (R u90 Z1538 90) 94),Z2434,Z3854⟩,⟨(R u71 Z733 71),Z1735,(R u56 Z2666 56),Z3973⟩⟩,⟨⟨⟨Z88,Z4106,Z88,Z88⟩,Z947,(R u56 Z2030 56),(R u123 (R u121 Z3041 121) 123)⟩,⟨(R u1 Z389 1),(R u56 Z1191 56),Z2335,Z3427⟩,⟨Z576,Z1566,Z2484,Z3913⟩,⟨Z769,Z1813,(R u101 Z2729 101),Z3994⟩⟩,⟨⟨⟨Z158,Z4128,Z158,Z158⟩,Z1003,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z464 u26 26),(R u57 Z1250 57),Z2356,Z3635⟩,⟨Z609,Z1594,Z2586,Z3930⟩,⟨Z795,Z1867,(R u56 (R u22 Z2769 22) 56),Z4049⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4148,(R u22 Z261 22),(R u22 Z261 22)⟩,(R u22 Z1080 22),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3300⟩,⟨(R u90 Z486 90),Z1384,Z2385,Z3694⟩,⟨(R (R Z676 u30 30) u142 142),Z1659,(R u60 Z2649 60),Z3953⟩,⟨(R Z833 u145 145),Z1905,(R u56 Z2813 56),Z4067⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
