import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2395781 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 93696104703966975552176150) (lf 108203214782563847118798918) (lf 3375445)) (node (lf 1204243) (lf 1044953874766020804) (lf 69826438324327) (lf 14227767303)) (node (lf 8191210140627843104918) (lf 12544200349672429731860) (lf 16443547861) (lf 15435874383)) (node (lf 97318121824421) (lf 121510666338508) (lf 3260675) (lf 97318121824421))) (node (node (lf 11074084997) (lf 69823216705583) (lf 1621357445551800420) (lf 3440993)) (node (lf 117108257235077) (lf 1679437) (lf 62129856946257) (lf 131951596797976)) (node (lf 15235063971) (lf 1108007568621060246) (lf 2023607) (lf 139652204838996)) (node (lf 1351139265060618276) (lf 9371954918371161129118) (lf 3211543) (lf 1351139265060618276))) (node (node (lf 22541666230281) (lf 2105535) (lf 16175145129) (lf 3457387)) (node (lf 6715326495144419672198) (lf 909391) (lf 9445818464106941382832) (lf 13087719478)) (node (lf 15369281669) (lf 16711885013) (lf 8255135803) (lf 16644964464)) (node (lf 1450033) (lf 9445746397716005126304) (lf 3244331) (lf 1450033))) (node (node (lf 9961593105864873607174) (lf 11953868503918561476612) (lf 62129722662989) (lf 3391869)) (node (lf 14631026843) (lf 15101206673) (lf 2007251) (lf 17046683706)) (node (lf 127005875364007) (lf 9224371956933029675162) (lf 9445881521099734106302) (lf 127005875364007)) (node (lf 3959873587) (lf 1876069) (lf 3227973) (lf 3959873587)))) (node (node (node (lf 1204359) (lf 1107989974220161174) (lf 131407143526567) (lf 3490133)) (node (lf 7748434236364146507923) (lf 1044953874766020744) (lf 132507192090855) (lf 15435874311)) (node (lf 10625756950164884619280) (lf 121510599237843) (lf 8523800679) (lf 2031695)) (node (lf 1044931881915957412) (lf 53332690034719) (lf 3482023) (lf 1044931881915957412))) (node (node (lf 13221798021) (lf 11732412989545260630046) (lf 128108608659625) (lf 3375461)) (node (lf 1237015) (lf 100344827939109294114897932) (lf 13577312605488510992432) (lf 13087604776)) (node (lf 1351717) (lf 1777753) (lf 1153058410315284696) (lf 16644833376)) (node (lf 4228243499) (lf 53332689952801) (lf 3490073) (lf 4228243499))) (node (node (lf 92919001325701) (lf 565315) (lf 109412288176133265261609002) (lf 3342703)) (node (lf 84628054252200188107210772) (lf 1958095) (lf 974931) (lf 126456051843126)) (node (lf 56628003282983) (lf 15101272217) (lf 1711436586065690716) (lf 17047683198)) (node (lf 3288670225) (lf 6913040483) (lf 3522861) (lf 3288670225))) (node (node (lf 1302663) (lf 15369674949) (lf 7315693645) (lf 3506557)) (node (lf 1279072873855795212) (lf 1728595) (lf 2023635) (lf 15435874371)) (node (lf 8486322024707295297670) (lf 8389369947) (lf 17249067257) (lf 8486322024707295297670)) (node (lf 1466531) (lf 13134550210374361710628) (lf 3342663) (lf 1466531)))) (node (node (node (lf 1597603) (lf 31339772715033) (lf 8781695141208057757862) (lf 3162463)) (node (lf 5704425491) (lf 1679555) (lf 132507192058031) (lf 2031623)) (node (lf 10805780625) (lf 8117540287063797563540) (lf 16712130791) (lf 17046683727)) (node (lf 3959808043) (lf 15101321435) (lf 3227913) (lf 3959808043))) (node (node (lf 319495) (lf 17114325175) (lf 136904835915945) (lf 3506533)) (node (lf 10268893331) (lf 14832738501) (lf 141303419363565) (lf 123156577386536)) (node (lf 2751766533) (lf 14564368537) (lf 2056315) (lf 131956697071716)) (node (lf 11879702695) (lf 12986944728738332016672) (lf 3359011) (lf 11879702695))) (node (node (lf 11342585993) (lf 1614019) (lf 15906726059) (lf 3457393)) (node (lf 972861642219094152) (lf 62127843418129) (lf 1007667) (lf 647226)) (node (lf 88858040197222780681601030) (lf 104576584825608357357961242) (lf 208915598770268) (lf 88858040197222780681601030)) (node (lf 11879702697) (lf 6913024035) (lf 3359035) (lf 11879702697))) (node (node (lf 1187857) (lf 125908377182341) (lf 131957302051020) (lf 3408255)) (node (lf 6375596059) (lf 1745107) (lf 2056371) (lf 2031811)) (node (lf 31339370061863) (lf 6510321741) (lf 141303956250849) (lf 31339370061863)) (node (lf 1466517) (lf 128108474179749) (lf 3293515) (lf 1466517)))) (node (node (node (lf 4630683653) (lf 1564735) (lf 62129454243941) (lf 3318163)) (node (lf 5704425477) (lf 1925327) (lf 8855513644349823500462) (lf 92369177608216)) (node (lf 1008894837821472912) (lf 9003002018649834291348) (lf 2089207) (lf 126458065109076)) (node (lf 10994736881380318601250) (lf 15101321375) (lf 3260687) (lf 10994736881380318601250))) (node (node (lf 1368199) (lf 140200551833759) (lf 132506789388457) (lf 3506535)) (node (lf 100615985488019) (lf 15906480269) (lf 132507057856689) (lf 16644374568)) (node (lf 11342749859) (lf 1777817) (lf 8389615675) (lf 131956831289446)) (node (lf 12819226791) (lf 123709890896033) (lf 3408169) (lf 12819226791))) (node (node (lf 139277) (lf 1613893) (lf 68727060930667) (lf 3449251)) (node (lf 3959676955) (lf 15101206733) (lf 13651140118577370775602) (lf 15435874362)) (node (lf 127005338443943) (lf 14967070931) (lf 14093884496544902529086) (lf 127005338443943)) (node (lf 16174686377) (lf 15772475619) (lf 3326271) (lf 16174686377))) (node (node (lf 10805715081) (lf 1892551) (lf 69826572574827) (lf 12214919222)) (node (lf 14966595743) (lf 1728659) (lf 9224480056518695862450) (lf 15033172047)) (node (lf 57728186064937) (lf 123709890978005) (lf 3187075) (lf 57728186064937)) (node (lf 1499191) (lf 9003056068993060733092) (lf 3244369) (lf 1499191))))) (node (node (node (node (lf 1106053) (lf 93696104730988573316399126) (lf 108203214782563847118798886) (lf 3391829)) (node (lf 5570207763) (lf 972891882010476680) (lf 69826438291503) (lf 15033171975)) (node (lf 2214846489) (lf 12544182333624451366932) (lf 2007269) (lf 15436734566)) (node (lf 92919941079177) (lf 123160135106764) (lf 3326211) (lf 92919941079177))) (node (node (lf 13221568645) (lf 69823216705567) (lf 132506789404901) (lf 3473761)) (node (lf 14295441557) (lf 5436448837) (lf 62129856716849) (lf 16644243480)) (node (lf 12013854883) (lf 1108004269683425430) (lf 141303956185305) (lf 125359358771296)) (node (lf 1351139264657915916) (lf 1843297) (lf 3277079) (lf 1351139264657915916))) (node (node (lf 9739988966106397196292) (lf 1450145) (lf 16712016041) (lf 3211631)) (node (lf 1253401) (lf 1712335) (lf 9445818463007429755056) (lf 13893025846)) (node (lf 1368103) (lf 14564368537) (lf 17114816747) (lf 16107143280)) (node (lf 3288719401) (lf 9445746397715736690848) (lf 3309867) (lf 3288719401))) (node (node (lf 1187975) (lf 11953940561512599404548) (lf 7584194661) (lf 3416479)) (node (lf 2214813709) (lf 16174948497) (lf 2007219) (lf 14227767363)) (node (lf 6715398561535624495238) (lf 1810525) (lf 9445881521099733975230) (lf 6715398561535624495238)) (node (lf 3691405331) (lf 59930430971973) (lf 3342661) (lf 3691405331)))) (node (node (node (lf 1335431) (lf 1107986125593821334) (lf 135805726941351) (lf 3539285)) (node (lf 1220629) (lf 1044953874766004360) (lf 140203907735787) (lf 15436144742)) (node (lf 10805829785) (lf 121510330785989) (lf 8523800631) (lf 2031823)) (node (lf 1044928033423917192) (lf 69825498701855) (lf 3490053) (lf 1044928033423917192))) (node (node (lf 7231862348606289805445) (lf 11732696719070564040734) (lf 16175145191) (lf 3391845)) (node (lf 30238247673875) (lf 14027432133) (lf 13577312605488242360368) (lf 11274936360)) (node (lf 2751766563) (lf 53332287332377) (lf 1121531563521933528) (lf 15033401440)) (node (lf 7449468971) (lf 12986944728738600517712) (lf 3522841) (lf 7449468971))) (node (node (lf 10268778629) (lf 581699) (lf 16040960235) (lf 3375473)) (node (lf 84628054252200188107194376) (lf 1712209) (lf 974899) (lf 131953610063926)) (node (lf 56628540153895) (lf 136904298930329) (lf 208915598884972) (lf 17046683772)) (node (lf 7583703081) (lf 7181475939) (lf 3359031) (lf 7583703081))) (node (node (lf 1433735) (lf 14295801989) (lf 8389501005) (lf 3539325)) (node (lf 1279072873855746060) (lf 6107603027) (lf 2023603) (lf 16107044931)) (node (lf 1384489) (lf 53332555767885) (lf 141304358904033) (lf 1384489)) (node (lf 1466515) (lf 13134568224772871192612) (lf 3162443) (lf 1466515)))) (node (node (node (lf 873787397950718084) (lf 11585104751532957909034) (lf 9076843046387410583718) (lf 3211615)) (node (lf 1677893637) (lf 1794253) (lf 140203907735727) (lf 2031751)) (node (lf 123705863905425) (lf 9003002018649834406036) (lf 2040055) (lf 17047347326)) (node (lf 3959775267) (lf 140202833862875) (lf 3162383) (lf 3959775267))) (node (node (lf 581639) (lf 17114325167) (lf 15638257833) (lf 3359079)) (node (lf 100615985504407) (lf 15906480325) (lf 132507192107217) (lf 125355600674856)) (node (lf 6778331173) (lf 1843417) (lf 8523849851) (lf 16644866148)) (node (lf 12819243183) (lf 12986944727638820388896) (lf 3457315) (lf 12819243183))) (node (node (lf 11342651529) (lf 1630403) (lf 16846282987) (lf 3482023)) (node (lf 972865490711134344) (lf 62128917192721) (lf 811091) (lf 14227767354)) (node (lf 100616656707747) (lf 14967087323) (lf 2089087) (lf 100616656707747)) (node (lf 132503030849705) (lf 15504023779) (lf 3391803) (lf 132503030849705))) (node (node (lf 5435957261) (lf 8412670172895966150788) (lf 130307833233612) (lf 3441023)) (node (lf 6375858207) (lf 14698586323) (lf 1859795) (lf 1015875)) (node (lf 57727649128487) (lf 8389402717) (lf 17249018097) (lf 57727649128487)) (node (lf 1351829) (lf 9003074085041039229124) (lf 3342667) (lf 1351829)))) (node (node (node (lf 4630814725) (lf 34638576148527) (lf 57731273498665) (lf 3342687)) (node (lf 10268876947) (lf 1925315) (lf 9372026984762365821102) (lf 10201022488)) (node (lf 1335331) (lf 14564352151) (lf 17114783927) (lf 131955623329876)) (node (lf 3288686629) (lf 17114587355) (lf 3293455) (lf 3288686629))) (node (node (lf 1630343) (lf 1144019320927797406) (lf 16712016101) (lf 3539303)) (node (lf 10671546515) (lf 663631) (lf 9445818464107210014928) (lf 11275305000)) (node (lf 15369281699) (lf 15101272277) (lf 8523833435) (lf 16644882534)) (node (lf 16040452263) (lf 9445746397716005191888) (lf 3457321) (lf 16040452263))) (node (node (lf 106501) (lf 55531042086981) (lf 7315742821) (lf 3187075)) (node (lf 3959644179) (lf 16174948557) (lf 2023669) (lf 16107044922)) (node (lf 127005875314855) (lf 16846151899) (lf 14093884496544902398014) (lf 127005875314855)) (node (lf 132503030800529) (lf 15504007331) (lf 3350935) (lf 132503030800529))) (node (node (lf 14026940553) (lf 14564335815) (lf 69826572574823) (lf 475143)) (node (lf 12819095703) (lf 14698569875) (lf 16712114405) (lf 15034081376)) (node (lf 89464347826477860678582308) (lf 123709890928845) (lf 3195139) (lf 89464347826477860678582308)) (node (lf 34638441930791) (lf 9003074083391570215076) (lf 3293521) (lf 34638441930791))))) (node (node (node (node (lf 1335429) (lf 855784546461073558) (lf 108203214755541699262988326) (lf 3424597)) (node (lf 82814444134824463330082835) (lf 1044949476048404616) (lf 110620845065368920025317422) (lf 15301640199)) (node (lf 2214797329) (lf 12544200348022960848916) (lf 2007253) (lf 16107044943)) (node (lf 128104447402149) (lf 1826911) (lf 3350935) (lf 128104447402149))) (node (node (lf 13221601413) (lf 69823216672815) (lf 136904835916005) (lf 3490145)) (node (lf 14295408773) (lf 6241787981) (lf 62129722499121) (lf 10201563160)) (node (lf 15235080355) (lf 1108007568620961942) (lf 9445854497302812360920) (lf 126458870415456)) (node (lf 1351139265060569100) (lf 53332690051153) (lf 3326231) (lf 1351139265060569100))) (node (node (lf 92918464454789) (lf 2105505) (lf 1925227) (lf 3244399)) (node (lf 48930482233353) (lf 1695943) (lf 1007735) (lf 116560447045686)) (node (lf 30239321546787) (lf 136903762026649) (lf 17114816731) (lf 139654083887216)) (node (lf 7583703087) (lf 9445746396616225063072) (lf 3326251) (lf 7583703087))) (node (node (lf 1302673) (lf 14295867589) (lf 8389533805) (lf 3441021)) (node (lf 1812111373) (lf 132506252353681) (lf 2056439) (lf 15301640259)) (node (lf 8486285992611741450374) (lf 53332555817045) (lf 9445881521099197104318) (lf 8486285992611741450374)) (node (lf 3959840803) (lf 13134568226422340206660) (lf 3211591) (lf 3959840803)))) (node (node (node (lf 1335443) (lf 1107989974220062870) (lf 9076870068535266394310) (lf 3359067)) (node (lf 1677893651) (lf 12175328519692063703106) (lf 132507192090799) (lf 16107044871)) (node (lf 123705863954585) (lf 121510330785941) (lf 7986798647) (lf 1015887)) (node (lf 1044931881915957384) (lf 12913153249393756454942) (lf 3514795) (lf 1044931881915957384))) (node (node (lf 73735) (lf 12819292335) (lf 132506789404841) (lf 3424613)) (node (lf 30238650343447) (lf 14832771277) (lf 13577312604388730732592) (lf 13892911144)) (node (lf 55528088969251) (lf 1777877) (lf 1153058410315186392) (lf 139653010145376)) (node (lf 4228243495) (lf 106389051217826615441096736) (lf 3522845) (lf 4228243495))) (node (node (lf 11342520453) (lf 680003) (lf 15906726115) (lf 3408241)) (node (lf 88520954929301) (lf 62128917192781) (lf 1007715) (lf 16644489270)) (node (lf 30239724199971) (lf 16711884953) (lf 208915598884956) (lf 30239724199971)) (node (lf 7583703057) (lf 6778806307) (lf 3408183) (lf 7583703057))) (node (node (lf 1695919) (lf 15369543813) (lf 132507057873125) (lf 3359103)) (node (lf 4228128799) (lf 5704933395) (lf 2056419) (lf 16107724912)) (node (lf 26940786663461) (lf 68725987057749) (lf 17249067249) (lf 26940786663461)) (node (lf 12282388643) (lf 13134568226422339960868) (lf 3195211) (lf 12282388643)))) (node (node (node (lf 1089541) (lf 11585104751532957909018) (lf 9076870068535266164902) (lf 3244383)) (node (lf 5704458261) (lf 1925325) (lf 140203773485287) (lf 1015815)) (node (lf 15100813465) (lf 9002984002601856041108) (lf 16712130743) (lf 123159530176596)) (node (lf 7181000739) (lf 123710025195679) (lf 3211535) (lf 7181000739))) (node (node (lf 1122439) (lf 17114325151) (lf 136905372803301) (lf 3408231)) (node (lf 10671562903) (lf 13758931085) (lf 132507192107185) (lf 126455112319016)) (node (lf 55528088969221) (lf 16711950553) (lf 8389615723) (lf 15301836900)) (node (lf 16040468655) (lf 123710025212065) (lf 3522851) (lf 16040468655))) (node (node (lf 6198790635083801870468) (lf 1728707) (lf 1941613) (lf 3359091)) (node (lf 972865490711117960) (lf 12396644407632502292496) (lf 811059) (lf 15033172026)) (node (lf 127004935774371) (lf 14832853203) (lf 69826438225983) (lf 127004935774371)) (node (lf 16174686383) (lf 15772459235) (lf 3440955) (lf 16174686383))) (node (node (lf 5436088337) (lf 1630279) (lf 1957999) (lf 10201653272)) (node (lf 10805829783) (lf 14295916691) (lf 1859763) (lf 17047249022)) (node (lf 57728185999399) (lf 8389369941) (lf 17249018081) (lf 57728185999399)) (node (lf 2007205) (lf 9003074085041039229092) (lf 3490125) (lf 2007205)))) (node (node (node (lf 78582687194285503361908741) (lf 34638576148511) (lf 62129454243881) (lf 3375457)) (node (lf 14295408787) (lf 1925339) (lf 9372022478413690945710) (lf 13087473688)) (node (lf 87650737709102135901454371) (lf 1108007568621060294) (lf 2023655) (lf 16644735060)) (node (lf 7315267627) (lf 14967070879) (lf 3326223) (lf 7315267627))) (node (node (lf 1122313) (lf 1564849) (lf 15638241449) (lf 3211625)) (node (lf 12282159251) (lf 647239) (lf 9445818464107210014896) (lf 139649252048936)) (node (lf 11342749829) (lf 136904298930389) (lf 8523833403) (lf 15436054630)) (node (lf 16040583343) (lf 8302034753247350751392) (lf 3522857) (lf 16040583343))) (node (node (lf 630797) (lf 55530505150469) (lf 8389501035) (lf 3219847)) (node (lf 6107389979) (lf 132506252353741) (lf 2056437) (lf 2031674)) (node (lf 127005338427555) (lf 14698569883) (lf 115457101795695841518534718) (lf 127005338427555)) (node (lf 16174686353) (lf 15772442787) (lf 3547567) (lf 16174686353))) (node (node (lf 14027071633) (lf 14564237449) (lf 62129856897071) (lf 1597575)) (node (lf 14966579351) (lf 1744981) (lf 16712114389) (lf 15301640271)) (node (lf 89464347790445215167578120) (lf 123160135155924) (lf 3227907) (lf 89464347790445215167578120)) (node (lf 93696104730989123407855654) (lf 9003074085041038983332) (lf 3342673) (lf 93696104730989123407855654))))) (node (node (node (node (lf 1597573) (lf 1107989974220161190) (lf 108203214782563847118569510) (lf 3473749)) (node (lf 10134659219) (lf 1044953874094915720) (lf 110621361574202983892762670) (lf 15301927012)) (node (lf 6509830169) (lf 12544200349672429617172) (lf 2023543) (lf 16107823216)) (node (lf 792726454291169416) (lf 69825498701915) (lf 3424517) (lf 792726454291169416))) (node (node (lf 13221666949) (lf 69823216672799) (lf 15638257893) (lf 3514795)) (node (lf 954846693886673028) (lf 5167947789) (lf 13577312605488510992464) (lf 11274764328)) (node (lf 8338730055520019054755) (lf 1108007568218308758) (lf 1153058410315284712) (lf 131956428636256)) (node (lf 4228259887) (lf 53332690018385) (lf 3375385) (lf 4228259887))) (node (node (lf 9731907717) (lf 140750240481440) (lf 7449960491) (lf 3285391)) (node (lf 84628054144109948558278664) (lf 1827023) (lf 974947) (lf 125356540198966)) (node (lf 56627600613411) (lf 16711950553) (lf 139654822969562) (lf 2031740)) (node (lf 62125695688745) (lf 1859683) (lf 3457325) (lf 62125695688745))) (node (node (lf 1433745) (lf 15369609413) (lf 8389501029) (lf 3473789)) (node (lf 1279072873855795220) (lf 8855446076609906966672) (lf 2023651) (lf 15302418532)) (node (lf 8486322024707362447494) (lf 68725718605909) (lf 9445881518900173848766) (lf 8486322024707362447494)) (node (lf 1499315) (lf 13134568226422340206628) (lf 3227975) (lf 1499315)))) (node (node (node (lf 1597587) (lf 9076653868811560468630) (lf 9076870068535266394278) (lf 3490139)) (node (lf 46730922074131) (lf 1695949) (lf 140203907735783) (lf 16107233392)) (node (lf 15100813471) (lf 9003002018649834406084) (lf 17114800375) (lf 1695868)) (node (lf 1044931881915941000) (lf 12913288357382577569822) (lf 3547567) (lf 1044931881915941000))) (node (node (lf 188423) (lf 12819292319) (lf 16712016103) (lf 3457381)) (node (lf 10256524826167014998022) (lf 15906513101) (lf 132507192107241) (lf 116559507521576)) (node (lf 6778298403) (lf 16711885013) (lf 1153058410180968664) (lf 126459138850916)) (node (lf 7449600047) (lf 12986944728738600517664) (lf 3277089) (lf 7449600047))) (node (node (lf 10268844169) (lf 811075) (lf 16846266603) (lf 3441009)) (node (lf 972865490711134356) (lf 53331750395921) (lf 1007699) (lf 12214829110)) (node (lf 56628540203047) (lf 1794139) (lf 1711436586065690716) (lf 56628540203047)) (node (lf 62125695639569) (lf 7181492323) (lf 3473719) (lf 62125695639569))) (node (node (lf 927837191354318982) (lf 125908377247941) (lf 132507057823949) (lf 3383707)) (node (lf 6375612447) (lf 12470404363979179180050) (lf 2056403) (lf 2031683)) (node (lf 22542605918217) (lf 6510321749) (lf 17249067233) (lf 22542605918217)) (node (lf 12282388627) (lf 130307766132963) (lf 3244363) (lf 12282388627)))) (node (node (node (lf 4630618117) (lf 11585104749883086422042) (lf 1908841) (lf 3277151)) (node (lf 46730922074117) (lf 1794255) (lf 140203773452463) (lf 17046757502)) (node (lf 15100813457) (lf 9003002017000365523092) (lf 17114783975) (lf 125358553464916)) (node (lf 7181131819) (lf 17114603743) (lf 3244303) (lf 7181131819))) (node (node (lf 1237127) (lf 140200551833775) (lf 16175145189) (lf 3424615)) (node (lf 12282175639) (lf 15906611405) (lf 132507057856721) (lf 131952670539816)) (node (lf 6778298373) (lf 2040025) (lf 8389615707) (lf 139653278580836)) (node (lf 12819226795) (lf 123709890961617) (lf 3227943) (lf 12819226795))) (node (node (lf 1155085) (lf 1859779) (lf 62129722712165) (lf 3252619)) (node (lf 1269787) (lf 12396716465226540220432) (lf 679987) (lf 15301640250)) (node (lf 100617059377319) (lf 16846135515) (lf 14093884496544902529118) (lf 100617059377319)) (node (lf 11879653521) (lf 15369789603) (lf 3277119) (lf 11879653521))) (node (node (lf 5436219409) (lf 1468216364241534982) (lf 62129856929895) (lf 11275395112)) (node (lf 12819112095) (lf 1794259) (lf 1728691) (lf 14227767375)) (node (lf 57728185999397) (lf 8389369933) (lf 17248952545) (lf 57728185999397)) (node (lf 134152365310100) (lf 8707908163813707907236) (lf 3178833) (lf 134152365310100)))) (node (node (node (lf 10000343173) (lf 69823216705591) (lf 62129454227497) (lf 3408225)) (node (lf 10268876933) (lf 1053962173398220994) (lf 1974385) (lf 10201194520)) (node (lf 11208532131) (lf 999917878626533526) (lf 16577781943) (lf 14228095060)) (node (lf 7315218469) (lf 17114587295) (lf 3358995) (lf 7315218469))) (node (node (lf 13745036271621) (lf 1564833) (lf 16712081641) (lf 3359083)) (node (lf 12282224791) (lf 778319) (lf 9445818464107209818288) (lf 12214288438)) (node (lf 15369314469) (lf 123709622493337) (lf 8255266875) (lf 139653412798566)) (node (lf 8781505959783715651750) (lf 9445746397716005191840) (lf 3195179) (lf 8781505959783715651750))) (node (node (lf 13691363460) (lf 55531042021381) (lf 68727060930661) (lf 3375485)) (node (lf 50029859659795) (lf 16175079633) (lf 2007267) (lf 1015866)) (node (lf 127005875298467) (lf 16846119067) (lf 9445881521099734106334) (lf 127005875298467)) (node (lf 1080961229026295952) (lf 8634112179769926238370) (lf 3178821) (lf 1080961229026295952))) (node (node (lf 7674638256168252833928) (lf 15637979273) (lf 69826572574767) (lf 1695879)) (node (lf 14966841503) (lf 12544200349672429731908) (lf 2040053) (lf 15302516836)) (node (lf 89464347826477860678565896) (lf 123160135155916) (lf 3252619) (lf 89464347826477860678565896)) (node (lf 93696104730989123407855638) (lf 1892455) (lf 3277139) (lf 93696104730989123407855638))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeca3a6c269061d 0x100a1b8c2cd06e2 0xe020a7c14f08fa 0x1d46239874f853a) (w 0xa342be86570bdd 0x198c30147538002 0x1d56329862e8c07 0x15fe000857f0af9)) (q (w 0x1842bd865d0b29 0x36c06c87578002 0x1d6607580e700b6 0x172a090c12107bd) (w 0x19bc319475b8cde 0xf9c20186290ebb 0x14341e481330296 0xd1427e85288ebf))) (q (q (w 0x1d8e33186608ec3 0x4022c6c58d0c11 0xdcc1d7410181ae 0x1842c2859c8ecb) (w 0x8022cec5e90b0b 0x1d9e286840309aa 0x153226cc65509b1 0x19bc32f465586ea)) (q (w 0x1dae178831c8ed3 0x155a3b6c2f10641 0x11ec254476f870a 0x1dce0f382088ee3) (w 0x18da336c66f0cd9 0x19b432546378cb2 0x1dde25485570eeb 0xc8a3bcc7630c99)))) (q (q (q (w 0x198c30f477b85e2 0x1df61d786618cc2 0xc523bfc3450a55 0x18921f8c52307e2) (w 0x143c29345238c4e 0x165432e85ec8c4b 0x11dc3c0c061051a 0x19bc2d3478388fa)) (q (w 0x156a2d3c0c90b96 0x19bc32545cb843e 0x144c19785288f0b 0x2a42d382008f0f) (w 0x1e2628a85288b4f 0x62a3c5c1d90981 0x3423c6c43d027e 0x18b23c7c0a30686))) (q (q (w 0xbd4044462d8cb2 0xd341a1871c8f23 0x16fe32e85be8f27 0x104a3c8c09d0f21) (w 0x26c044479584f2 0xa1c15582728113 0x198c31542ab8512 0x1ba3cbc64d0c57)) (q (w 0x194c2e3479983a2 0x163c2d645c78cce 0xb0c16282888b5b 0x1e7611682048f37) (w 0x19a207bc0f700dd 0x7b4102479f8c4e 0x13ac10647a182a6 0x55c3ce822d041b))))) (q (q (q (q (w 0x94412982868f3b 0x34a3d2c0130f47 0xb9a3d3c1150696 0x1ea6144828704ca) (w 0x1eae280826907f1 0x152a3d6c6530ccd 0xaaa2e3c1a50b8e 0x14e42a647a98f52)) (q (w 0x1ec617a83148f5f 0x1ece29984670a95 0x1ed613c851d0645 0xa1c144826705cd) (w 0x13ec29547b78f36 0x1eee1e983f28f73 0x14b629684db0a5d 0x1454295452f869a))) (q (q (w 0x18ce3c286328f7b 0x63a3c2c36d0765 0x197a3dfc18d023e 0x1f0e2ad87c18cda) (w 0xc823e2c4430a5d 0x17b414647c789de 0x1f2e1eb83f48f93 0x8223e6c279064d)) (q (w 0x11ec25347cf8a42 0x142c10f81fe8fa3 0x181632c860483ff 0x13442ad47d38cca) (w 0x14f410944cb8996 0x1f5e299854a8fab 0xa323ecc2d30959 0x1ba2bcc5790bd6)))) (q (q (q (w 0x75403745eb85c6 0xf541f947db83ba 0x74c03747dd88da 0x1f7e3ad865e83a7) (w 0x1ba3b4c7690ba1 0x109c1fc47e18166 0xc3a3f1c3d304d2 0x191c2eb47e584de)) (q (w 0x15cc29345d78b32 0x5ea21ac4fb086a 0x152a3f3c41b0296 0x152a3f4c3e7099a) (w 0x14e410f850b0f86 0x14340a581fc8f87 0x9e421384128fd7 0x82a3f6c3d30a3a))) (q (q (w 0x13341f347ef816e 0x9b41fc47f18a9e 0x16a631385a88fe7 0x130a3fac153040d) (w 0x10a41fa47f78882 0x1fe621d85248853 0xeb23fdc0b70411 0x134c18143ad870a)) (q (w 0xd34295430387d2 0x1ffe05b83228ffb 0x16e2400c4ef09ca 0x17bc14648038c56) (w 0x201605e820a8bdf 0x16ea403c15b040d 0x10bc29245898b12 0x16ee10c82468a4b)))))) (q (q (q (q (q (w 0x182404c3c90801 0x163c2d545958b2a 0x16ae22f854a8b1f 0x1524317c7ad0c5d) (w 0x202e08383b28f5b 0x152c406c7790959 0x1f4e3e98300901f 0x23400048118a9e)) (q (w 0xc022bec6570afa 0xd1c2964813899e 0xc0240bc43f102b 0x11dc3a9481986da) (w 0x207602982869037 0x13542a7862f07cd 0x138418c481f89a2 0x13dc18a43118622))) (q (q (w 0x3da18cc50503ee 0x3de10582090372 0x106c3f3880307cd 0x13ec3fc44e18792) (w 0x17ce2f9828c8fcf 0x14e43fcc3730a99 0x145c247840c9007 0x164632b85909043)) (q (w 0x1782411c0530319 0x14cc2ad45e18cae 0x209e028818c904b 0x148427c482983b6) (w 0xf4c1ea849c9057 0x2a41c2832087ab 0x20be0548320905b 0xdf61c1829306f9)))) (q (q (q (w 0x10321c1c43707e5 0x1194398483187a6 0x137c1fb483388ce 0x1e7c2a843f787fa) (w 0xb0c26043fd8c12 0xa543a746098592 0x159c27285648e9f 0x159e05b80d28acb)) (q (w 0x8de11b823900dd 0x1e623cfc4f70415 0x94c140479983ae 0x8b4037483584a2) (w 0x11d43b74837845e 0xac415682808edf 0xd541a9831c8563 0xadc225829e9073))) (q (q (w 0xc8241dc4c10986 0x123c260483d8162 0x944139483f8856 0x20d641a883a84e7) (w 0x1822ccc6470b31 0x14cc2a645d78bae 0xc7c27483249077 0x48e09184f8863f)) (q (w 0x822192c7d30a99 0xc72420c521017e 0x19743214843870a 0x17b614684850bda) (w 0x82226cc66f09b1 0x19bc2e84845817a 0x15ee2bd80008ba3 0x3cc0e785d70451))))) (q (q (q (q (w 0x12a40e385570952 0x166403041c78ab2 0x8a613c881c839f 0x166628e82790819) (w 0x100a2ebc8130a99 0x211e23d881d8792 0xf7a24ec2c90939 0x95c09043df84ae)) (q (w 0x126e164849a8243 0x5a2163c2c70741 0xe40b141698072 0xe86164849882c7) (w 0x59a0b2c03902c9 0xdc06041678072 0xb9e16182e68183 0x1e1a02ac03500a9))) (q (q (w 0x14043f1449989fa 0x1dce28a87728fc7 0xf522b8c571102d 0x13f43bf43d58592) (w 0x205e27f85268eff 0xb52017c02f015d 0xcc13b40af8576 0x10e016804284ef)) (q (w 0xe32130c24904c1 0xafc1c742d5857e 0xe3e1608486871b 0x98a242c2c10909) (w 0xaec16b42638492 0xbbe12682ee85af 0x1e320a8c03102a1 0x7840ff448780a6)))) (q (q (q (w 0x1e36220882883ff 0xfc20a7c50d029d 0x106c3af43f189fa 0xaae3d182aa8ebf) (w 0x20d22f6c2c10bd9 0x1e8c3d446098c12 0x160e2c180008f47 0x72000c5810001)) (q (w 0x161c00e45818b16 0x161e2cb8060803b 0x1822c5c59300c1 0x167c04240618b36) (w 0x164e2d9811c810b 0x4722cbc5b10239 0x17c4146411d8b6a 0xaa62fa82a8851b))) (q (q (w 0xd42177c5ff05dd 0x18341a8459b8c1e 0x167e320844886a3 0x212224c63f0891) (w 0x19bc2cb40858cde 0xd4633783508b2f 0x1942224c66f0891 0x194c2c945b18ca6)) (q (w 0x167e329859e8b27 0xaa22c0c6270b01 0x189c2cd42a98c4e 0x16ce33185d28b37) (w 0x172200ec6590039 0x17742de45b58bba 0x4762ee811c8b7b 0x162a2e4c65b0c21))))))) (q (q (q (q (q (q (w 0x19742bd458b8cb6 0x174e32e87c88af7 0x16da2eec6570bcd 0x191c00045b78cae) (w 0x179e30c85fa8003 0xa32030c61900c1 0x176c2d2428d8c32 0x17162ed85c48b4b)) (q (w 0x160a2ecc5db0bb1 0x95c00945838bb6 0x946128801284af 0x4a148c2910025) (w 0xa6c009425584aa 0x94e12980128537 0x4a2edc6a90025 0x1b9c00945f18dea))) (q (q (w 0x17ee36080128beb 0x4a2ffc6f10025 0x1bb4009460d8d3a 0x3e007829e8027) (w 0xa7a003c007053d 0x19f414f40118022 0xaf41258276853f 0x94e01d825284ef)) (q (w 0x176a14fc67f053d 0x1a5c2f845db8cee 0x17d634385f48be3 0x17fa2fdc6790bf5) (w 0x19d430645ff8d26 0x4e34780128c1b 0x1052307c7b70f45 0x352208c41109ce)))) (q (q (q (w 0xacc18b44158662 0x14043a64317856e 0x13c171807e8c23 0x137427783128c33) (w 0x145c24a840c8c4f 0x7f628581fc8c7f 0x17fa320c1910ead 0xc72323c011001e)) (q (w 0x194613c840d09e6 0xc02329c2cd0f01 0x1640d2465785da 0x2ac04241c98392) (w 0xf442cb408585da 0xe2c3c040ab8326 0x1c32343d1870e 0x1966217840e8c8f))) (q (q (w 0x105c32dc3370a55 0x198e28985288cbb 0x10fc293466f868e 0xcdc294467d8a26) (w 0x1a7619b87e68cff 0x52c20d83c90809 0x11ec2ac46a98a1a 0x6ec24d46c18a12)) (q (w 0x1b02373c40d0826 0xdbc18046ed8a7a 0x12a2378c32b012a 0x4cc1f346f58f2e) (w 0xb5c2bc85f68e9b 0x1d5e3ba84a88af3 0xd8606b838506c1 0x1dd620e847b0eed))))) (q (q (q (q (w 0x156a1c1c2670705 0xd9418047778446 0xf2c1f3479785d6 0x14242ab47a388ae) (w 0xcdc3dc47a988f6 0x10bc32d47b78876 0x1f9e2b4874a8f93 0x19fa414c43b0e69)) (q (w 0x103a41ac4ff0a2a 0x964015484988ea 0xae075830700ae 0x1e8c1f6825b0ba5) (w 0x14f41c5877680af 0xb0415f85568eef 0x3b4077855a9097 0xd941c3835081db))) (q (q (w 0xafc1d840ef85d6 0x95c27c43b18576 0xa8c183484d84aa 0xb0425542a5854a) (w 0xd941d7484f8576 0x214609683e686cb 0x89611382250b29 0x10602081050195)) (q (w 0x146c0f382310411 0x15c23085d2844f 0x17241c640578f46 0xf5c1fd45c98bbe) (w 0x214e23b84008bbf 0xfd23e6c51d0f99 0x214242ac3d3084e 0xb042534851879a)))) (q (q (q (w 0x7ac2fd48578576 0xaec15f83aa8bf7 0x216e232854a90b3 0xc0a42ec21f0ab1) (w 0x18ac301825f026a 0xf6c0af840e8607 0x15fa42fc42b0a3e 0x1952430c5ef079a)) (q (w 0x190c24246558a72 0x21961e5874c90c7 0x219e332860505fd 0x21a63328605060d) (w 0x13e2435c0dd01dd 0x161a17dc2fb03d6 0x100a436c21d0436 0x11ec28484a902da))) (q (q (w 0x18962b4862482db 0x12a416982cd0f05 0x40c0734783895a 0x7a42ff410381b2) (w 0x79c0fb486f83d6 0xdb4434854890e3 0xbe43da48738656 0x144c3db4875817a)) (q (w 0x11940e5880e8f6f 0x205621d8814901f 0x21de1f284d305fd 0x1d3243cc1bb02c5) (w 0x21a432a487b88ce 0x129a434c09506ea 0x152a43ec54b0ef2 0x119c43fc7550cce)))))) (q (q (q (q (q (w 0x1de4254488190f6 0xf9a442c7d71107 0x1d7431685b102da 0x152432f86650cce) (w 0x1b5c36c845f0792 0x14cc20b843b085e 0x15d437086d506da 0x13bc18e416d8ad2)) (q (w 0x137c2798314910f 0x2226280826907f2 0x4cc0e5846309c1 0x219622d886489c3) (w 0x81c10481610fc1 0x3d406047e1906e 0x223622186ba9117 0x167413b488f8422))) (q (q (w 0x32402080ad0b3b 0x1d742c7814f080a 0x52c28686010c16 0x2b627f85288083) (w 0x101431c8523075d 0xc8c1908275070a 0x144c0a5850d0792 0x1bc417484d70b4e)) (q (w 0xf24286814b0082 0x10fc21787430e7a 0x1c3434a84430d76 0xcdc447832b082e) (w 0x254395810706de 0x20b41d740419052 0x169e2d485230192 0x10436785150159)))) (q (q (q (w 0x51c40d45a9866e 0x15a40dc4050802 0x9dc2f2857b025a 0xf2412f825b1036) (w 0x118422b875280af 0xfa41f28135025a 0x169c31c863100ae 0xba426482eb05da)) (q (w 0xcac38686f30d2a 0x1284201412d8792 0xf241f483e502de 0xc840a1879e82df) (w 0x9641418275080a 0xb2c01e83c902de 0x5bc28487e682df 0x1d54300875d0b52))) (q (q (w 0x2a41d980cb0c0e 0xe14305858f0192 0x1bc43028621075e 0xdbc04a8515025a) (w 0x10bc39e81070656 0x10ec39a843f0e86 0x1cac19b80410d9e 0x12aa064c88d082e)) (q (w 0x1d742d8840302e2 0x105c1d9861d0c46 0x1e5c17680568197 0x180c31583070de2) (w 0x25430e861f0eba 0x167202bc36f0656 0x4b620184010292 0x160c0a481a90239))))) (q (q (q (q (w 0xbb42f983d10d82 0x1bc43d184d7099e 0x180c31583030ce6 0x4b431d86350c6e) (w 0x15c1d783870716 0x142406582cd05a6 0x15a4099874b08f6 0x110c35d84ff0a52)) (q (w 0x1c3437986950792 0x41c1958095082e 0x145419b872b06de 0x20a406480410d9e) (w 0x15c217873c80af 0x13fc2b9852880af 0x1b3c28a80570e86 0x17ba020c3370082))) (q (q (w 0x19ba02bc2770bba 0x81a064c04109fe 0x15d406440cb83ce 0x76c0e940418082) (w 0x15ec2f282768193 0x5be26482ed080a 0x2541ba87d30ca9 0x6a6221852a82e3)) (q (w 0xc520e9c27104a1 0x7a40e9430384d2 0x74e0fb831903d6 0x149222bc6330801) (w 0x12a2230c5110682 0x10c429344a188c6 0x6d41ea44cf8a22 0x12721eac4c30976)))) (q (q (q (w 0x6d626184bb036a 0x194a292c4d307d5 0x14ec2ab459d85a6 0xc5401180d08b4f) (w 0xbc418740a18142 0x17be04380c08b53 0x181e191831d01fa 0x1b7a305c04f01a5)) (q (w 0x28c18c462190f6 0x18de27f87fc8c47 0x202231cc419108d 0x194e20c850908f6) (w 0x5b636f816d0cb5 0x19be28a84310cb5 0x96419b84430501 0x1f441f282750596))) (q (q (w 0x1b6420c83c90ca6 0x1edc36b845f0cde 0x1994316865f0eba 0x5b435386670b62) (w 0x15a437085330a9a 0x1b7c2ba86d506da 0xcdc0d4416d8a2a 0x19b432781c68cdf)) (q (w 0x142431086290c5a 0x1b6422f83c908f6 0x19bc21786d70d4e 0x7e433d86d10f6e) (w 0x105c36f85330a2a 0x1b8428a832f0a56 0x5b436941c78ad2 0x15cc36d416d838e)))))))) (q (q (q (q (q (q (q (w 0x41c3b2416d82da 0x8c014818a838f 0x19ce3be854c8c43 0x19ee23f84790f01) (w 0x110c34ac3410a55 0x5b627f816c8da3 0x154236ac43f0db5 0x5b441a46f3901a)) (q (w 0x143c2b4876082db 0x144421287b88eab 0x1df627483148ecb 0x5a23cfc5130a55) (w 0x14b23e9c3d307ae 0x144c33747e78aea 0x202628986368ffb 0x206e34d880d8886))) (q (q (w 0x152a414c8090d35 0xf2420186350ec6 0x1b6422f814b08f6 0x10ec21786db0dae) (w 0x142c4148417087e 0x5b435f86df0a66 0x2b236dc81b0d4e 0x1b8440dc50f0ad2)) (q (w 0x1a6e34d834d0db6 0x1b6e360847b0ead 0x25e04780970af5 0xeba370c7570ab1) (w 0x10d23abc32b06da 0x13fc3cf44358a26 0x1a6c10884e08f3f 0x10ec36b816d0d7e)))) (q (q (q (w 0x5b619b879f0daa 0x1b64270c5110f91 0x3f4060416d82da 0x5b627f816c8183) (w 0x1a6e27e85130da1 0x1a9c337c4ff0cdd 0x1b6a0b6c51302da 0xd1c3f346a78832)) (q (w 0xcbc18946bf8886 0x205a36ac4fd05e2 0x144c33746d78886 0x1f260ab80ca8f3f) (w 0x145c2af80ff0ac1 0x20fc2f587e7891e 0x1fb443c85988bd7 0x7640c4482987a6))) (q (q (w 0x12241ec8598905b 0x16de2db8586906b 0xebc03b80f30b0d 0x34203bc1a70766) (w 0x158207ac0d501ea 0x1f820d3c4970466 0x145c0d347e18a3e 0x1484198877a834f)) (q (w 0xf2c430483f816e 0x204e4098548908f 0x6de0db81b9024d 0x2012102c20d0409) (w 0x14cc3fc420d83de 0x20160f682528ff3 0x34a430c02304e5 0x82a446c0cf003e))))) (q (q (q (q (w 0x155a447c1ed02be 0x106423d87d1074e 0x199c2d8865f0cda 0x167425184489123) (w 0x224e028818e8947 0x82244ac053031d 0x106420148978172 0x117c3eb48998792)) (q (w 0x78410f82029137 0x197c3ae8898913b 0x112c24e489f88f6 0x20dc44b806e9143) (w 0x1b4627e86d0912f 0x152444fc509113d 0x225e0f788969147 0x1c9a452c5730e35))) (q (q (w 0x142431c48a78ae6 0x117c29988a28c73 0xf2420c83e69147 0x205a455c45f1153) (w 0x124c2b048178ad2 0xe40c648ad8466 0x19943d948af806a 0x942458c8ab0c5a)) (q (w 0x22ce189830f013a 0x1d0a45ac5730e71 0xdd419248b78ae6 0xff418048b9812a) (w 0x22121fec09506ea 0x11ec20c88bb88be 0x14cc22f86a6917b 0x16643b7831c8d4f)))) (q (q (q (w 0x1de42a4476f84f2 0x1d740a188988ef3 0x12a410c864b040e 0x11ec22f84190d4e) (w 0x14441b464b8a12 0x1a9e4578207031a 0x1fd2319c6330951 0x840c647f583da)) (q (w 0x21fc45548998312 0x19842a8487f88be 0x198608383730766 0x22be01b80390415) (w 0x129a45fc53902d9 0x18b443b445788ae 0x21de2a786650c0a 0x3ee10580fb040d))) (q (q (w 0xc9a105c4fd0d29 0x1122193c2f9017a 0x23062408695832e 0x1bb2461c5130415) (w 0x1140c747c18f82 0x21c12b48c583ae 0x231e1878313004e 0x232641b884100dd)) (q (w 0x21ce12c845510e5 0x12a2465c4f51191 0x1a9a466c463038a 0x13d4273815b0866) (w 0x15e1c380568d4f 0x56c21986a70f29 0x75c0e888ca8d4f 0x56c13c86a70826)))))) (q (q (q (q (q (w 0x224a353c4330a3e 0x138c3f941d783ae 0x225c46485ff09ea 0x1c2c349843d03ae) (w 0x7bc2ff47958a42 0x232e178871c912f 0x214a251c4a50945 0x160c2f485f304ee)) (q (w 0x1b72252c2eb05da 0x1c2c32346dd82da 0x18fe1ec863e8c8f 0x1ef234ec5130d39) (w 0x13f4230485389fe 0x20d6215883488c3 0xc9a453c575114d 0x148410643278a42))) (q (q (w 0xe0e2378382841b 0x6a2077c53b01dd 0x14843ff41a989fe 0x22b62b688ac8fff) (w 0x21244ec50b1139 0x794055408583c6 0x15062a0886a8157 0x3da414c4271051)) (q (w 0x14040e940f7915e 0x21ae28288b283a7 0x15a459c4f3118d 0x1e6c3074057857e) (w 0xafe15f83d08c1f 0x16721e8c5090ee9 0xb0433d459d8576 0x1de1d880768cf7)))) (q (q (q (w 0x1e0a0b7c4d302dd 0x14743b743b1909e 0x128e15d84a28edf 0x1dd616282c90821) (w 0x22ca042c08f0109 0x92c02b478389be 0x1e6e284889080af 0x21220b7c24d02dd)) (q (w 0x10fc105424d8286 0x20f617c883c9093 0x213e2ad81af0aad 0x171a2fdc1e90bf5) (w 0xc1a2e3c4670266 0xabc25e489186da 0x11ec37a42af8982 0x23e04786568deb))) (q (q (w 0x133a0fec21f03f9 0x117c1f644cf89fe 0x1adc20c86b48caf 0x107c39c48b38d66) (w 0x107439848c78836 0x22ce45988c70e5e 0x194c3d482751085 0x196213ac75d0cda)) (q (w 0x97c32b46598a22 0x22a232bc41f026a 0x144441846f58dea 0x58a418c2c50592) (w 0x1444206877507b6 0x1dd6162806d0592 0xa6414783e108e5 0xf5c18d84f8851f))))) (q (q (q (q (w 0x79c3b9820702ca 0x20c427d806d10a6 0x10d437f406d8a2a 0xa3e3858707051e) (w 0x1fea0fec1e103f9 0x1484103431b8a42 0x15cc21f84ba886b 0x1c2c16482c3051e)) (q (w 0x1094418428f8e0e 0xcdc27f86628587 0x72c2328884884b 0xa3c383c47b083a) (w 0x10942b487130e1e 0x1c0c21787748ee7 0x1dce0fc816b0ee6 0x1b438184170ee1))) (q (q (w 0x1032036c28f0586 0x220438183c7085e 0x1b437f841f0c96 0xdcc2a886670b62) (w 0x72c23282410a8e 0xb1414b82990592 0x1bec289816b051e 0x1c4c38785330aea)) (q (w 0x1b0c0f384250ad2 0xbd412a406d8ee6 0xfc4147c13b0282 0x28c1a2877f03a6) (w 0xa5e29c885a83a7 0x1b6356806d0e15 0xa6623283730aa1 0x1b2161c6710ec6)))) (q (q (q (w 0x1b638585130cde 0x1cca162c4790b3d 0x1d32164c73b0fda 0xf9a1f8c463083e) (w 0x131c1f84547883e 0x131e21f852c87e3 0x82a325c32d0c21 0xd6c27c466f885e)) (q (w 0xac41a986468d5b 0x20d421582790ed6 0xc3c01383128d87 0x1be036806e8df7) (w 0x3da37fc06d0fb5 0x1b411b40f780da 0x1c0e0368836846f 0x3a008c06d0021))) (q (q (w 0x1b4003400f80da 0x32603680c8800f 0x17aa385c06d0fc1 0x1b446445eb80da) (w 0x1c4e03687988e1f 0x192a036c06d0d4d 0x30418e464b85e2 0x1a9e247840e8183)) (q (w 0x1cb23b8c11f02c5 0x225a3b9c5750ad2 0x10ac41041ed83da 0x123c21584ba8eeb) (w 0x77417186088eff 0xe0e1c186468f33 0x9423edc3d709f1 0xa7c3f0c00f0022))))))) (q (q (q (q (q (q (w 0x9be138826f053f 0x13e2138c1ef1009 0x226413847fb85f2 0x13d627a815b0826) (w 0x20160f688450bfd 0x2086284850b0d91 0x1ba418c8830a95 0x2cc0374837809e)) (q (w 0x8dc103820902c2 0x8dc4204843915e 0x57c209423780de 0x225e13383f890b7) (w 0x191a44cc0b101a1 0x1ba463c46f08da 0x81a085c1110216 0x81e0f685ff02be))) (q (q (w 0xa12464c1dd0985 0x216a467c0210052 0x4f42ff485b87b6 0x27c2ff48d18272) (w 0x147c44748d38136 0x20de01a8836911f 0x1ffa46ac481057d 0xd9227bc4f704e2)) (q (w 0x14041814365870e 0x33c03c80f68607 0x1e629080b701a2 0x34613484370501) (w 0x1ffe1e4841b10f5 0x2dc03c888f11a5 0xb8c144407983ce 0xfa612f83e891af)))) (q (q (q (w 0x104c206811f10f1 0x4ec0a085fe90f3 0x4d609a83e891b3 0x20721f4c14b03f9) (w 0x10bc31b481d8296 0x236e09488a88c6f 0x161246ec26d07ed 0x12142f68649059e)) (q (w 0x149417f42cf8b3a 0x7da17fc62d0c0a 0xc5204dc1eb0136 0xa3e13487e3051e) (w 0x121629d83870ab5 0xece1b582cd0765 0x1ef2292c25b060d 0xbb426c453b8886))) (q (q (w 0x6b60d684028bdb 0x9cc02a807b0501 0xfac37247bd8556 0x1f2a46fc24f0492) (w 0x9342ac47cb8276 0x9363ad866d03fa 0x1d32403c51f100d 0x1ae2470c3c90836)) (q (w 0x118c37a48e391a2 0x11ec44246f58266 0x1002473c46511cb 0x20da125c24b049e) (w 0x34a059c0d50166 0x147432848e9816a 0x23ae13982828ca3 0x23b629087f51009))))) (q (q (q (q (w 0x1104064889300dd 0x224c0ab81889127 0xf92064c4410192 0x14aa449c249049e) (w 0xf7a218c5110862 0x14843f748ef889a 0xc1626983048fdf 0x216a2fdc1e70bf5)) (q (w 0x140c3e5485b8a3e 0x1e0e01b87828f97 0x13d2114c3390451 0x147c42144f589d6) (w 0x207620d881c9087 0x2012103c51f040d 0x93c42348058a42 0xa3e280828e849f))) (q (q (w 0x1bd2361c51d0d85 0xb0416746f58836 0x129626484a4859f 0x2072114c4330451) (w 0xcb4361481d8a1a 0x1bd60e586f48d87 0x10122cdc2eb0b35 0x942019c0330062)) (q (w 0x1bec43540298052 0x936285824c880b 0x10023bdc5130ef5 0x11bc1f94847879e) (w 0xd9c175832491e3 0x11ac22e85f291e7 0x29404e85fe88bb 0xfde23783f688d7)))) (q (q (q (w 0x3641c584cb0429 0x7c44444cb8a7a 0xa0403d80550042 0xa7a2f9c269050e) (w 0xa7e37d830f04ca 0x1f2c46c88dd0bfd 0x1bee04e88d8861f 0xc6a361c6c30e75)) (q (w 0x1104260488983ce 0xfde13383f691bb 0x23d60f281930fa9 0x212e42585330e19) (w 0x166e29b83670b35 0x39a3e7c0bd0f9d 0x51c05548f786de 0x4cc0bd412b8256))) (q (q (w 0xbac1804147883e 0x11bc21b84ba91f3 0xdae1b5852488df 0x1d1a292c2e30fed) (w 0x140c39947f789fe 0x13342a348fb89fe 0xadc23848fd8a92 0x9be13788f091ff)) (q (w 0x235a0f7c1ef1089 0x10e40c74845886e 0x5041294439827e 0x952478c7e30276) (w 0x1fa2480c1410276 0x79c3e747e988ce 0x51e0e581468f9f 0x240e149829d08e5)))))) (q (q (q (q (q (w 0x70e0c881c30341 0x16b42da81c90eb2 0x119c29c854f0cd6 0x1a9a482c10706e6) (w 0x6ac2ac46a78a2e 0x211a110c2210426 0x3c42ad484788ee 0x13022adc223042a)) (q (w 0x1d8c2eb490785c6 0x17842fc45d78c06 0x242e23285509213 0x1ffa31bc5110c6d) (w 0x14e426c462f8c5e 0x217629e885c89b3 0x52623e8149080d 0x11a40d282a707d9))) (q (q (w 0x13cc1ee829e854f 0x6642e285e2853f 0x9943f043dd84c2 0x21c445440784d6) (w 0x22943e240cd819a 0x119c3d644698d36 0x1b541b1847d8ffe 0x22dc39885330146)) (q (w 0x1adc39c84990f6e 0x19ba2e2c7550e8a 0x171638d85c50a22 0x17142b9843f0a5d) (w 0x36c320446988d2 0x14f410a87d501b2 0xbe405883228b8b 0x10b427a88068bc7)))) (q (q (q (w 0x9415a827289eb 0x14f40cb82c4804b 0xb161e98428856b 0x10a631587630fe1) (w 0x1d8c31581330fd1 0x8543b4854a8c83 0x19be06e83508a97 0x1b5628a88490e71)) (q (w 0xafc3c084d30cdd 0x11e443d83f10eee 0x1cfc16982cd08fe 0x206c25684a90e5e) (w 0x82c1a084170876 0x199c336862d0b62 0xa64232865f0cca 0x1ba434486d50396))) (q (q (w 0xdcc29c85150e02 0x1b4439e86b50db2 0x88c26544ad8a2a 0x19b42a0859d0447) (w 0x11fc32f84790ba2 0x72c232880f1062 0x22d420b873f0caa 0xcdc3c488531036)) (q (w 0x13fc37486890d6a 0x13fc29d44798a72 0x1b6439e8479066e 0x1c9223cc4ad0e32) (w 0x15d42948479066a 0x11e439284ff0a2a 0x11e60998904866b 0x202a19ac3350e75))))) (q (q (q (q (w 0x64c2cb44ad86de 0x3aa0a2c3cd028a 0x144c33f4105820a 0x13fc2b9867c8a2b) (w 0x6922cec73b0a77 0x73416882a90036 0x174c0e7805b06ee 0x185c30d81970b06)) (q (w 0x1f5447a82210c26 0x174433685b505aa 0x19a406c80db01ba 0x1f0c2a5865f0cd6) (w 0x119429c81e10fae 0x1c043748689043e 0x22cc40786b48037 0x13fc39c87b70ffa))) (q (q (w 0x65c06e82cf0e76 0x1f5411082150ab2 0x197c2e8866d0996 0x208410f801b0532) (w 0x1b240f086e90d12 0x1ce436c8539066a 0x145200dc73d0b3a 0x1cec154c4ff0ad2)) (q (w 0x206a00dc01b0e7e 0x36c04242cf8682 0xb4629e85ca810b 0x1d8216ac1eb0f21) (w 0x228429241d383a6 0xb8c03384410982 0x132e29b88f2866b 0x1eba292c3390acd)))) (q (q (q (w 0x18c447e453786da 0x1e7408545678cd2 0x167602980b70a4a 0x22ba0dec1bd0939) (w 0x172e33c80030bf6 0x172a2fdc3851049 0x23e22e5c6790a42 0x11b425d436786ce)) (q (w 0xd421f82888c2f 0xb6c19b86930076 0xcdc143461b8d26 0xec349803504ce) (w 0x18ec2de81468c63 0x51e2e5814b0c72 0x19d43c7834d0555 0x18c434381470422))) (q (q (w 0x172c01a8003006e 0x6c34b868f0d26 0x126c01d80390822 0xe6035861b052a) (w 0x8440a3843b0d0d 0x1ae34b86930b96 0x1e9c163834d063d 0xd401b806b0cea)) (q (w 0x1a634980690076 0xe4034842f0d15 0x186c34782930d26 0x1a640d86928073) (w 0xe601c82a90d25 0x19dc035c6bf0d25 0xcdc30742a98072 0xec01a80030886))))))))) (q (q (q (q (q (q (q (q (w 0xaa430d869300c6 0x205a01cc0390cee 0x28c18842a98a1e 0x1046211801a8623) (w 0x6a211c3ff0939 0xf6400d43d387a6 0xf7e1ff83de87b3 0x6a090c3ff0241)) (q (w 0x102c00d44098812 0x123e247801a8817 0x6a206c40d0035 0x103c00d44138826) (w 0x5a61ff8168881f 0x5921d0c3ff0741 0xffc0b3416587fe 0x10ae215801a82cf))) (q (q (w 0x6a213c4270035 0x147c00d442f885e 0x10ce219801a893b 0x6a216c42d0035) (w 0x147400d450f8a22 0x145e28b801a8a23 0x6a0adc15b0035 0x122400d43db87b6)) (q (w 0x125624a801a8913 0x6a24bc4970035 0x9e400d44918922 0x57e0af801a84f3) (w 0x6a0aac1550035 0x58400d415982b2 0x5760ae801a82c3 0x6a28ec7b50035)))) (q (q (q (w 0x1f8c00d451f8fda 0x18c631f801a8c37 0x6a31dc85f0035 0x21d400d463f90aa) (w 0x19d6385801a8cdf 0x6a33bc7650035 0x118400d46798fce 0x19f641a801a88c3)) (q (w 0x6a33fc8290035 0x1b9c00d44e189c2 0x16662cc801a8d0f 0x6d22f5c5eb0035) (w 0x69c00d41b587fe 0x1a263b7801a834f 0x6a267c4cf0035 0x1b400d468b8f9a))) (q (q (w 0x1a3e1ff88b280db 0x6a32cc6590035 0x216c00d42298452 0x1ad63ba801a8d2f) (w 0x6a103c2070035 0x1eec00d46bf8efe 0x1b46421801a8d93 0x6a03cc0790035)) (q (w 0x21e400d46d5911e 0xa3e147801a8db3 0x23ba218c4310035 0x194400d46e787fe) (w 0x936126801a8ca3 0x6a353c6a70035 0x13d400d46e991e2 0xb16162801a89eb))))) (q (q (q (q (w 0xcd200dc6370035 0xffc0de433587fe 0x18341088146837b 0x1a4c01b80350f4e) (w 0x172c00580090006 0x1a4c2ba8814828f 0x10bc23087bc87ff 0x17c41ff85f5028e)) (q (w 0x176c01c803b00d2 0x1e9c001800b0012 0x1a4c2ba8037006a 0x1a42b8801280d3) (w 0x2c00180090d26 0x26349834700d6 0x14b4141843f05cd 0xe4031803b006a))) (q (q (w 0x1a4c19b80090d26 0x1a74001803904e6 0x10ec475400b8d26 0xec01a80030c1e) (w 0x2403182e70d26 0x1a4c2b983370072 0xcbc3bd40038016 0xc349803b006e)) (q (w 0x134426b88108007 0x2e06083228013 0xeba009c32d0639 0x223201ac38b01da) (w 0x58a01bc4f7016e 0xc03740398362 0x18e00186fe8077 0xa42034c0030e05)))) (q (q (q (w 0xc12a406b8006 0x306001829a80df 0x95a076c0030f49 0xc12841478006) (w 0x956001884c84a3 0x17aa12bc0030ce9 0xc38742738006 0xa46001886a8507)) (q (w 0x1b214dc0030e25 0xc085406d8006 0x8de00182368217 0x322147c003051d) (w 0xc20240c98006 0xa6001802885cf 0x2402191c003080d 0xc0e9432f8006))) (q (q (w 0xe001859c83a7 0xffe178851109f1 0xea202c0a3019d 0x137c270440782b2) (w 0xcdc13a842f0d12 0x171227bc66d0a26 0xcb428e457191ea 0x172e247855e8b3b)) (q (w 0xa3a2edc2790bc5 0x10c2147c6e9013a 0x10bc295443189fe 0x14ae1a0850f09fe) (w 0x131e39388a7098d 0x1ea40a880f30b6d 0x19b431c86c110ba 0x71432f812f0eba)))))) (q (q (q (q (q (w 0x1f5c43f816d039a 0x14cc34186f9117a 0x11ec395845f0a12 0x206c39684c70dea) (w 0xd0429587b70e46 0x5b63cf86b082a3 0x13820e2c42f0a4d 0xdd423e44c789fe)) (q (w 0x54438a872b117e 0xfa20a8c4c702da 0x1edc391416d8422 0x10ec3dc415182a2) (w 0x11ec37044c7869a 0x14cc20e84650396 0xa601483148b6f 0x13d22f1c3d7028d))) (q (q (w 0x56c0ec878d00d2 0x9ce031827289eb 0x13622f5c8ad0cf2 0x23a414d44d983c2) (w 0x54439445f18486 0x104e13c841282a3 0xa8c1308909015d 0x554216882c8beb)) (q (w 0x10dc3d5460d8272 0x180c1ba88128c1f 0x4bc08e46038ec6 0x97c335816f0326) (w 0x20442a780090c6a 0x14e41ba860310ee 0x9ca08ec3c908ce 0x22520b7c679034e)))) (q (q (q (w 0x9e430341a78882 0x136c3be42738a22 0x181e16d86be8c07 0x1b22126c21f0499) (w 0x18de20686870896 0x115a31cc5750e11 0x19b442544578792 0x21642b4861d0e22)) (q (w 0xcac31c815106da 0xd1e1a381508c3b 0x187631c861d02a1 0x542209c5110825) (w 0xcf40a8433b8676 0x15be2b78150867b 0x5422bac57502a1 0xcfc0a8434b8696))) (q (q (w 0x15de2bb8150867f 0x5422b5c56b02a1 0xdec0a842d985b2 0xb7616e815086f7) (w 0x5421cbc39702a1 0xe540a843938726 0xe661cc8150872b 0x5421dac3b502a1)) (q (w 0xb840a842df85be 0xb96172815085c3 0x5421dbc3b702a1 0xd240a843b98772) (w 0xcce19981508693 0x54208ac11502a1 0xe440a8437986f2 0x43e08781508723))))) (q (q (q (q (w 0x542086c10d02a1 0x44c0a84117822e 0xf161e281508227 0x5421ddc3bb02a1) (w 0xf040a843bf877e 0xef61de81508783 0xdf20a8c3c302a1 0xe8c163437d8746)) (q (w 0xdfe1d1837e858f 0x1d2208cc3a30231 0x19c08543a38a12 0x11be16d846e8787) (w 0x2172168c50b05a1 0xce42ed46398a16 0x52620e81488bb7 0x9ba2dbc5090b6d))) (q (q (w 0x4bc0a2426f8526 0x156e29e855a828b 0x152a110c53d0441 0x117c2b3454b8a72) (w 0xd2408a83c48acf 0x18c24884c08ceb 0x3e408b86838076 0x130a07cc3bb078a)) (q (w 0xd1c294468985be 0x9e400946938a26 0xaec22f84568d63 0xaee38682c1057a) (w 0x18220c5c1550315 0xf1407e837900c6 0xb7c0518115019e 0x19f41918280819f)))) (q (q (q (w 0xb7c19d839104f2 0x13f419e8662857b 0xcf62ba87088583 0xb3c388850909c1) (w 0x1c2222bc70909fa 0x1edc38446bf8a56 0xaec42487048dc3 0x1afc37086fd0836)) (q (w 0xd0428981a90d56 0x74a0d4c4570e12 0x28c1a082690c06 0x13143bc885683a7) (w 0x1c1437e82bb08be 0x105c21f843b085e 0x1c34212833d06da 0x196a15dc1a90dee))) (q (q (w 0xcf615d84ff0a0e 0xcf430e88090d3d 0x1bdc38684250576 0xb8414441a98352) (w 0xce41cc803b106e 0x140c09f809a8577 0x9e419982808137 0xa6c02881868503)) (q (w 0x54c3fa80fb00d2 0x54219ec1e70272 0x1f22212c2e1022e 0xa6a21fc28300d2) (w 0x4540698247016a 0x1c2222bc33300a6 0x9dc42341a98352 0x185430985dd0ba6))))))) (q (q (q (q (q (q (w 0x175a1c6c38d0352 0xd7c27c44c586ea 0xd64356435d86ba 0xd7e1ca83bc86b3) (w 0xe5609d809d00d5 0x59216ec2dd0789 0x6a43ac411f823e 0x141e0d48586877b)) (q (w 0x1822c3c1a90b15 0x6a42ca40618352 0x73e0d481ce8b17 0x174a2c2c1a90b09) (w 0x6a414645958352 0x174e0d48780851b 0x21b2112c1a90449 0x6a409645d78352))) (q (q (w 0x12960d484a4825b 0x1d4a127c1a9049d 0x6a422e46138352 0x15e60d4857888bb) (w 0x11e22e2c1a90b89 0x6a42b844798352 0x2b61a580ac8353 0x15c628882f10d61)) (q (w 0x145c2e54615870a 0x185e24486168b97 0x18760f3849d09f1 0x23606d808d01cd) (w 0x9e4009842b0579 0x1842009c2f10a22 0x1a0a15ec2f306f2 0x18462bb8117021e)))) (q (q (q (w 0xf1414482b110c1 0xccc13c86110502 0xd7a158c2df0856 0x4441b8839021a) (w 0x19fc144826702ba 0x144413c82810a3e 0x10ac1a482df0cfa 0x57629c847c821b)) (q (w 0xa0602780690635 0x9e418f81610575 0x4341a480b70a3e 0xaee2208688821b) (w 0xea18fc2e502a1 0x1d9a1afc10f022e 0xeea28fc75b0eba 0x9e441c465b8666))) (q (q (w 0x37430946838a22 0x4cc43f468981b6 0x1c5c221842f0d5e 0x13fc31288bf0e36) (w 0x15541a8469f8e3a 0x19ec2e2868906d2 0x134c03980170ab6 0xa9c1f6888509aa)) (q (w 0x171c1f8886510a2 0x72c20f880f1102 0x174429984630266 0x15c2fa40178cda) (w 0x21f409b81cd0546 0x194c3d483e5056a 0x106423d88b111ca 0x5c35784cf0792))))) (q (q (q (q (w 0x1d7433685b50c5a 0x197c33586650cce 0x1c8429986d3052e 0x118c34086e30d3e) (w 0xad638e87170e36 0x110e22183470a59 0xad629d82b50e3d 0xab61df82ad02a1)) (q (w 0xcd215ac2b50e39 0xe640a8433583b6 0xe4c2e54399821e 0x8bc05c820489ab) (w 0x1c7434e82b48173 0x15562258598856b 0x3d406a83c30075 0x2dc1e180f68ab7))) (q (q (w 0x1e7c3a440f78a4a 0x171616f86088787 0x1a4a21fc521087d 0x1d242e5c4ff0ee6) (w 0x194e21e87aa8c13 0x26412f83050269 0x4d60f587fa8133 0x1fc26182b900bd)) (q (w 0xc1627b865e8573 0x1ae04e80a500d5 0x174a03ac0750755 0x10521d5c1970322) (w 0x1d41d7441580a6 0xebe16f84ba80eb 0xcec27bc2df0789 0xf6c0aa84128cf7)))) (q (q (q (w 0x44c17081508d3b 0x1a7e17a806e85c3 0x352355c5770e81 0x21c2356c115067e) (w 0x3642e946b18a0a 0x9c06a46bf81ba 0x1b4e00186b8804f 0x8bc034829b104d)) (q (w 0x1b603686b88dc3 0xa6a358c46b0d61 0x22f43a046e9817e 0x1e5439946f78e8e) (w 0x8140c086f70df3 0x7440e086e90f42 0x60614d822f03b2 0x1d2414d80bf044d))) (q (q (w 0x2fe03686b90302 0xcf20c0c05100d1 0xea0e8c6b90a42 0x2e4043879d00a2) (w 0x7e358801f014e 0x7dc26d81810195 0x1b4c0c381d1003e 0x7e0f386b9017e)) (q (w 0x7e00f820d11c5 0x15dc3a488b10e81 0x1bb43a440518ade 0xa5a05cc2190462) (w 0x227c44d41818f82 0x1a41208334830f 0x8161af824683a3 0x15bc102420d8aee)))))) (q (q (q (q (q (w 0x89e21e818e840b 0xcac04a81070055 0x1994302866b0b5a 0xdc4078838c8057) (w 0x41c0e384c911ee 0xac045881911f2 0x1d742d686050a46 0x197c33586650cd2)) (q (w 0x3c61b6832b0dde 0x1d0407885370db9 0x3c63a386b10e3a 0x7c0ab81e7046d) (w 0x10e439942378d72 0x1b7404a80f1023a 0x81419585530d22 0x8c43a386b10e3a))) (q (q (w 0x238c02288c5082e 0x8c411b87cf11da 0x2fc03686d30d46 0x7c0a981570286) (w 0x235420140f18d72 0x135c26982a50442 0x22c19281c7095a 0x114462802b082e)) (q (w 0x14f403886910dde 0x19b43ae85d10656 0x148c33286050cbe 0xae1b6883b0cd2) (w 0x2e4022c0c90e81 0x197c336802b11da 0x1ac438e836d1076 0xae0f3843f00ca)))) (q (q (q (w 0x141c2e9825d0afd 0xfac1c384830902 0x18b43bb88250ab2 0x197c332866d0156) (w 0x1ecc1e484670432 0x238c39980810f9e 0x1bbc0158129027e 0x50c36986a30d22)) (q (w 0x1b41d1801f02a6 0x79c35c843f00e2 0x3c43a486dd0a7a 0x61c022402b8e8e) (w 0x10fc03287490df2 0x50c036874703ce 0x7c0ab80f102a6 0xb9415c40458d72))) (q (q (w 0x22c4123874100d2 0x4f4399874700a2 0x4a40c18185027e 0x1d24015835f008a) (w 0x2fc00f815701e2 0x1b7200fc6b900da 0x7840d4402b843e 0x14602d8059008b)) (q (w 0x19942da862d002d 0x5e44d865f0cd6 0x3dc0dc80ff106d 0xc84138831b0fde) (w 0x20fc29082f10142 0x20c2032c0b70662 0xb1a036c53508ee 0x9e428e876b01fa))))) (q (q (q (q (w 0x286219869c8103 0x57c1ed842b0825 0x2e619d85a88157 0x206178832d0101) (w 0x1b8205fc5770575 0xa2078c15b0866 0xa6178852103de 0x11c208ec1e30bd9)) (q (w 0xf4c1fc83fb0822 0x55e029822682a7 0x186a0adc2df02a1 0xcec15e4183827e) (w 0xbc419d8312830b 0x2062888080830f 0x6e613484270d91 0x141413580a50629))) (q (q (w 0x28c027855a814b 0x8161b9880a83c7 0x14f410a836105a1 0x129a113c1e1043e) (w 0x5644114237874a 0x9ae3cb861282b3 0x1f62138c01f0d99 0x23d43444297839a)) (q (w 0x6b215cc53d042a 0xe1c2d341ad835e 0xaf619d876a835f 0xb1e1e4825b0949) (w 0x1582112c57b0449 0x6ce24984c10366 0x9a189c6331039 0xa24155828700fa)))) (q (q (q (w 0x1f61b68548804f 0x162a143c3d30c6d 0x1f5203ac84f00ea 0x1a2155c1e1043e) (w 0x138c10480f7009e 0x5a2104c0b709b6 0x72c47341698f7e 0xc4e20f83128637)) (q (w 0x1ccc154c4170551 0xcc620b8624864b 0xc9420f856d0e81 0x1a9c276816f0552) (w 0x50c20b841f0e82 0x5be154814b064a 0x5bc1f0814b0591 0xf8416442a98286))) (q (q (w 0xa4e1498470864b 0x44003800f04a5 0xaa427d833084a7 0x50c192416f82de) (w 0x1440d242a98296 0x197c33585d10b6a 0x932192c21f0aa2 0x1b0c3c1424d8a22)) (q (w 0xf6c279832d0b3a 0x14cc233854e8663 0xcf62448646866b 0x9341c284f30d15) (w 0x19b4299850b104a 0x7fe3ad81ff0152 0x197a126c2df0ce9 0x1ecc36e802b03fe)))))))) (q (q (q (q (q (q (q (w 0x1d2415487330e8e 0x52c20b817502de 0x5d610f855c82df 0x19720ffc6390db9) (w 0x5bc0a5850f09fe 0xaa646b803a82df 0xd86126835302a1 0xdc628b856d0bd5)) (q (w 0x1b5412a438789da 0xdc2ed88010096 0x9e42928209016e 0x52201bc49d0672) (w 0x4b41e782bf00ae 0x11ec16982cd0716 0x16bc084404b883a 0x13c1454057839e))) (q (q (w 0x139c1ff40b785c6 0x1fca084c4e509d6 0x1662096c141084e 0x4fc44b41498856) (w 0x74407842098a06 0xb7c215861081e3 0x9560e584a083a3 0x17f21c6c2790d0d)) (q (w 0x10dc2f943a38b0a 0xc641978314874b 0x130a18cc5010146 0x3521e7c2df086e) (w 0x5ea043c0d3010e 0x84c2a7819f033a 0x173c2d987630b12 0x7840a587eb0b9a)))) (q (q (q (w 0x94418a40d38a72 0x6763cf874082f7 0x11c20cfc5750885 0x15d434943eb8566) (w 0xffe3a083fb89fe 0x67435b847d085d 0x13fc21d86248807 0x100c39844398e82)) (q (w 0x13fc31288bf0872 0x1d0c1ff836d0e82 0x11f427044038e36 0xdb427f819d0d6e) (w 0x1edc39887410a66 0x1d0c1ff84030e8a 0xb1a201c7410e36 0x15cc20142c784be))) (q (q (w 0xbb404883008873 0x11de0ce86b685db 0x632041c08305dd 0x8841d1416982d2) (w 0x636075807305ae 0x164a177c58508b9 0x119c214414d829a 0xe6403143a38266)) (q (w 0x27c02480d48853 0x2842ed80ec8093 0xe5204fc43300a6 0xd0c31140ed8282) (w 0x78e03381e2872b 0xc6217ac2f5065d 0x14041a180a30f62 0x7a43ed431984d2))))) (q (q (q (q (w 0xcbe220890683d3 0x1edc27087ff0e6d 0xf0e27f83c30d7a 0xf0a056c5750159) (w 0x1d2c14c86650c5a 0x1d241e1c53b0e8a 0x74427b44818c12 0xee426044838676)) (q (w 0xea42ee80768773 0x6bc25383b104ee 0xd420085570d82 0x1d7433685b10a46) (w 0x199c334879b0062 0xdcc2a488a30cbe 0x11ec28485330492 0xc620c83c908be))) (q (q (w 0x193c2ab82370a91 0x18a4316866d0cca 0xf2420c803107ca 0x11ec284853308be) (w 0x16c402584aa8063 0x142432f86670eba 0x16da025c41d08f6 0x19435986c70056)) (q (w 0x230c234842f098e 0x1a6c27e84810a26 0x1204018852a8057 0x11f429540318056) (w 0xdcc015803108ee 0xae29d84810a66 0x1b1423d82c30c71 0xa62018c0030862)))) (q (q (q (w 0x1c5c33b83d10096 0xc435781cb002e 0x1b8c340853308ca 0x1b74240802b114a) (w 0xac24c82b50057 0x1ab413f86028057 0x14b415a87610146 0xae1a6802b0aea)) (q (w 0x14c06a82450f89 0xac1a280a30d76 0x1c7a018c02b0e3e 0x222436740658056) (w 0x11ec36d83130432 0x14f4231841f0a56 0x14ec3a181cb0dba 0x1dc0e9873480ef))) (q (q (w 0x1204015803100ca 0xc629d84028057 0x14ba032c2fd0805 0x14ec398843b0872) (w 0x12c1e8407785fa 0x72c299846500fa 0x1b9435987350097 0x6c03b880d0d0a)) (q (w 0x74e240802b0f6e 0x110c35984170635 0x15d4297842f0876 0x14bc21d873500ee) (w 0xac24081d30aea 0x6c37a86ba80ef 0xe2c25141d3901a 0x6bc25482378336)))))) (q (q (q (q (q (w 0x1b04019824b035a 0x11ec45487d10f52 0x6c34785090792 0x19b431685b1101a) (w 0x197c33286670eba 0x14ec0e9853300fa 0x60200dc46307c2 0x22ec36e81c10b76)) (q (w 0x11ec2ba852d082e 0x1d7c3e286ba835b 0x143c23d81ad0d9e 0x4542ba80ad0f12) (w 0x13fc231801b0696 0x2b614080f68037 0x1dc015801b0901 0x6c032802a8037))) (q (q (w 0x1354240401b8a76 0x6c1a6881a8057 0x1acc13a83c280cb 0xcdc3db84e11036) (w 0xcac45c82e90a26 0x1b7429c80650d32 0xdb42a8865f09fe 0x14ec35d847708ca)) (q (w 0x1de35c83fb0d72 0x64406e80d905dd 0x199410982150a9e 0x2b207bc5390baa) (w 0xc0a056c1e70a42 0xb7a0d6c2f1065a 0xa3c1d241d386fe 0xc1435942458632)))) (q (q (q (w 0xfec3db82f10532 0xb3c29584810a12 0x1abc35d86dd0a72 0x1ae429d847700ee) (w 0x1ae429d847680ef 0x8540c886be8493 0x116c1f342758426 0x3340c342818796)) (q (w 0x64c0cb8612819b 0xa3e1c8865a830f 0xb0e280837b0fc9 0xf1402a86830f31) (w 0x9e4199810d0512 0x43616f81d10aee 0xeaa167c5110719 0xbbe0d281a100ba))) (q (q (w 0x82e28984170415 0x13a419686fb0605 0x106c39984e70f56 0x422181c20b082e) (w 0x21ba084c30309b6 0x13e2181c3d3025a 0xf4c280830305ea 0x107c39981090c36)) (q (w 0xc5a17ac20b0e82 0xa4c280864701da 0x6e417a84ef089e 0x107c39985010c36) (w 0x17fa0dcc20b0e82 0x2ae13c800b0156 0x2ac006866f02c5 0xec1718289008e))))) (q (q (q (q (w 0x1664209839d0922 0x9e419685710662 0x105c0b5808105e6 0x11e0dc81090416) (w 0xe7424888370551 0x9e42b883310b32 0x6e410584170686 0x6e2023c081008e)) (q (w 0x120a023c0470026 0x4ec3d540818aee 0x11ac0d640ab87ae 0x11c20d87330156) (w 0x222023c4170416 0x85405486a301ae 0x78410f889d02da 0x2322044c4e909d6))) (q (q (w 0x174404440d785c6 0x14cc29b865f0eb6 0x2263a3830f0dba 0x5dc0bc81c905dd) (w 0x16d436e83e90eee 0x197c335875b0cda 0x1154463807d069e 0x1424366816f0112)) (q (w 0x11c38e86910dde 0x1d043a384170a66 0x2262908481083a 0x1b742a787df07d1) (w 0x4541b186a30422 0x231c1c881510776 0xe6403183cf08aa 0xb7c29086cd0666)))) (q (q (q (w 0x1d1c29980890aee 0x226240841d0e82 0x8443ad83e90db9 0x32c2a786cd0cbe) (w 0x115423681bd0376 0x18c1e784c106ea 0x454087835f0d46 0x15dc24087470a66)) (q (w 0xe440a8410985be 0xb7c46381638666 0x1b343ad816c8373 0x254183820f0c02) (w 0xca407e80ff0dba 0x9341e283c10d46 0x75408f82590e9e 0xfcc0da81eb00c6))) (q (q (w 0xc3c1e783d507ea 0x12040b583750372 0x15dc3a383e111f6 0x3f638e810905be) (w 0x12f423a85bb0ab1 0xe1408082148213 0x1b34168821f03c2 0x59411e86dd01f6)) (q (w 0x42403181d50176 0x1fe432f85d10cda 0x1d1c299850902d6 0xc3c24081eb0f96) (w 0x19b431c86cc8177 0x153436e865f03de 0x14cc25e8475047e 0x1c7405d824306da))))))) (q (q (q (q (q (q (w 0x1d1c023808901fa 0xc3c240841d0e82 0xce441e40bb882e 0xb440b683850d46) (w 0x7bc3ad866d0d9a 0x9042a686dd0cbe 0xdb4299830f0176 0x11c04480fd0e3a)) (q (w 0x10743a08747082e 0x23042bc40bb8902 0x3ac15284d300e6 0x41c04a88b9095a) (w 0x16b432f836d0dba 0x148c33286050cd6 0xcac299807d0cd2 0x22741ad882e81f7))) (q (q (w 0x2b4366816f044e 0xdf436e86a30672 0x174433682f701f6 0x1f41a7865f0eb6) (w 0x3f405d8455118e 0x1d043a385330112 0x11c20b86ef0e3a 0x1074018841d0902)) (q (w 0x13ec2704031808e 0x12cc467407d8062 0x9b414386c907f2 0x2261e9859904f2) (w 0xd642298383059d 0x7b417c832709f2 0x166434b80890bfe 0xc424e83d304f2)))) (q (q (q (w 0x1872044c07d082e 0x140c04440bb87a6 0xc3c43983f88113 0x43404b853311f6) (w 0x34002811b0e8e 0x144413c867f0db2 0xf4c1f0848102d6 0x105c35186910dde)) (q (w 0x1f404480470e3a 0xf8424f84210c7a 0x211401d400d8062 0xbdc28e80b5106e) (w 0x6ec3b883f70c8e 0xce413c85990cfa 0x105c0b5800d0592 0x22401883d307c2))) (q (q (w 0x5dc192400d80fa 0x197c3ad86dd03fa 0x11941ba890b0396 0x1a4437784810e8e) (w 0x1b340b780470e3a 0x1f400687410112 0x14ec34784e0801b 0xc627f816b001a)) (q (w 0xac203ec45b0d29 0x106c02380898aee 0xc4399841f0e82 0xe2c0c64097801a) (w 0x174433685ad0cc2 0x13241f1825b0ce6 0x25432f866b09ae 0x200c0b88869020e))))) (q (q (q (q (w 0xdbc3a3832b0a7a 0x1a4424086dd012e 0x1ccc20f80470e3a 0x69204bc00d0062) (w 0x16d40fe805102f2 0x197c335875b0ba2 0x87c0998467066a 0x1d1c1ba86910dde)) (q (w 0x1c74240800d0e66 0x2d60b780470062 0x77430c80250509 0x95c1718111009e) (w 0x105c05a86cd03ce 0x1a8c36e841b008e 0x1ccc20f8741012e 0x106c13c8031001a))) (q (q (w 0x36018800d0e66 0x4b428b85db0bfd 0x9639988fb07a6 0x99c23882790c61) (w 0x9409d87cb07f2 0x1ccc1e9800d082e 0x963a0841f11f6 0x123c20b83db0b31)) (q (w 0x181a018c00d004a 0x150c2a286470566 0xdc2023c3710ada 0xaba04bc00d0a8a) (w 0x1a9c12b86470072 0xdc427684f10a86 0x2dc04b856d091e 0x5ac0068031008e)))) (q (q (q (w 0xea023c025082e 0x25e28b86790366 0x13c435386d10071 0x123c260809709da) (w 0x15b424784c103ba 0x9420b816b04f6 0xc60238031001a 0x9401883870d69)) (q (w 0x44c06a400d801a 0x32012c349009e 0x5cc0d0400d8836 0x64c0f288510b2e) (w 0x1882018c133079a 0x3d4013809f080e 0x234c02983390452 0x28413c85110866))) (q (q (w 0x14408281a8804f 0xe5c240404783c2 0x9bc27982c2809f 0x10dc06887dd04a6) (w 0x61419d826905be 0x15ac24040978a02 0xb7c08a8360813f 0x3aa05ac5770692)) (q (w 0x171205bc095020e 0x34628282e706f2 0x39c075805b0d11 0x1bbc29d86ea81cf) (w 0x1a8c29d86a081f7 0x4061c9848081fb 0x416348853b0d19 0xc5a084c33f0621)))))) (q (q (q (q (q (w 0x10f4104411f80d6 0x6e3aa801a82db 0xa420b7c53b118d 0x141417341738d3e) (w 0x5e6208861682ef 0x2fa0c6c34905c1 0x4fc0ab40bf83b2 0x4b61e9812c82af)) (q (w 0x7a20d4c1db065d 0x141408f41b38a06 0x6d626f829e823f 0x5120dcc32b0959) (w 0x8c4078414583ca 0x6f620f825481e3 0x22203ec53f00f9 0xdbc05b40138026))) (q (q (w 0x1b622c806c8113 0x129205bc343019d 0xd403a40cf89a6 0x76e196876c80eb) (w 0x12020f2c51b0901 0x150c24041e98a32 0x7b62a2848083d7 0x12020f7c5170901)) (q (w 0x15b424042098ad2 0x83e24784808417 0x1202113c48b0901 0x8c424042298926) (w 0x90624b84808463 0x1202121c39f0901 0x8e4240424d8736 0x8ce11984808473)))) (q (q (q (w 0x120211ac2350901 0x15bc2404255892a 0x9b62b2848084cf 0x1202137c5610901) (w 0x157c24042878ac6 0xa462a9849a8513 0x8ea149c5530845 0x87c0c0423b8aa6)) (q (w 0xa7e1b183a28303 0x76a154c42b075d 0x241a0edc1e9009e 0x15ec43142b18856) (w 0xaac47a8639032e 0x87c2e8866d0442 0x48e1ed8122859f 0x7ac168c2530819))) (q (q (w 0xb860f784ed03da 0x1b620e9c1d30981 0x91430d83d304f6 0xa7426084bd08e6) (w 0x130416f837d03a6 0x1b7406986b883a7 0x10ac14540d38e8e 0x7dc010824585be)) (q (w 0xc24186869f0616 0x11f4010c61d0c76 0x1b340f386dd0a72 0x1ae407e85050422) (w 0xd8c24f87470e66 0x112c227846d0a76 0xadc3238381089a 0x8c4143427b8a76))))) (q (q (q (q (w 0xa4c26042e383ca 0x1a4116823d05ca 0x8f629d86a2845b 0x18c0dd83b9048d) (w 0x8b4065884102ca 0x6cc27c83d307de 0xb8c48185210a06 0x1ae410886cd03ce)) (q (w 0xd5c1aa823d0aee 0x14ec13d829d06a6 0xe0419f815a8367 0x4542bb82b7016a) (w 0x1ccc23e8012816b 0x14e405a835302de 0x1d1c0d983630dba 0x2ea05ac53b0d72))) (q (q (w 0x15dc46e40bb8a06 0xedc068415b83b2 0xbc409c815b096e 0x2d422581d90aee) (w 0x34615b829d0702 0x34409cc13f08e5 0x9b2068c0b5056e 0x8341da815b8452)) (q (w 0x6ce2bb8231048e 0x15dc123810f0191 0x34405a80f103b2 0xac0f782d08193) (w 0x1e2a015c09f05c2 0x34622082df0aee 0x3c611a82330075 0x191a106c0d10169)))) (q (q (q (w 0x8c128423386f2 0x11cc281815305f6 0xa4c306840b0812 0x4e40c481bb031e) (w 0x112c32384af096a 0x9f41fc40238a76 0xd4c0a887d30a06 0x14ec119835f0702)) (q (w 0x6ec239818f0312 0x12d425981390312 0x83425784b10896 0x2d615b80b50192) (w 0xa4c11681bb0869 0x12bc0f380bb0366 0xd541ab8473096a 0xadc22586470962))) (q (q (w 0x50c16440bb8a76 0x87c0fe86b90fd6 0x112c23983e10046 0x153c32f875b03c2) (w 0x115429d87470a72 0x8a41af81628047 0x191c25984b10046 0xd8c29d86dd0896)) (q (w 0x112c3238357016a 0x14ec05d86cd056e 0x3c037817a8047 0x28c28280070022) (w 0x2a05dc379067e 0x94c05d833b0a22 0x44003800f00de 0x1032005c2b706f2)))))))))) (q (q (q (q (q (w 0x2c24e84730822 0x94c008800f028e 0xde401182b7000e 0x8c0f38020800f) (w 0x1c226844f0a0a 0x3e01c81d28017 0xc2c12280b700a9 0x3c3cc80050246)) (q (w 0x744068833b02a2 0xadc215840f05be 0x14141bc85770046 0x2c003844d089e) (w 0xf4c2cc40078a22 0xadc3a8842b0046 0x34c3664007800e 0x9fc03f800b80d2))) (q (q (w 0x864282853b062a 0xb7c1cc8063048e 0x3e20b85770676 0x49c0db852102cd) (w 0x2740f880c109f2 0x91c260800f03e6 0xb7c2bb839900c6 0xcec052850501a2)) (q (w 0x17c227844d08a2 0x2d41b183b508e6 0x25c15b8023000e 0x20aa007c33b014a) (w 0x11f4399401183ce 0x7f436740218a66 0x18a43ad82f10022 0x8439a86df11c2)))) (q (q (q (w 0x6fc136814300ee 0x8628285770a76 0x114401082190015 0x14ec239844f089a) (w 0x45c25c841708aa 0xadc1b183b506be 0x8c0688007016a 0xbc40074007812e)) (q (w 0xb7c2bb800702a2 0x10a426040078676 0x1c19d82df0aee 0x58c1c040078046) (w 0x10dc26081d506be 0x15dc15b82df000e 0x56c1af400b8046 0x1d42007c577076a))) (q (q (w 0x2e15b80070016 0x8602781e90579 0xe602781e90511 0x87c022825d04e9) (w 0x1560ac810a808b 0x17e107820b04dd 0x9bc123824103bd 0xd74070406980be)) (q (w 0x1fe027828680df 0x86c2eb857d0779 0x2940da8172816b 0x17a05bc2f1065a) (w 0x7bc10780f105c2 0x34e0f582868193 0x12a423d82090cc5 0x3861a0852b083a))))) (q (q (q (w 0x1454270804b0411 0x199c2d880e10e2e 0x13fc37286850532 0x1e7c35981cb1066) (w 0xfec39a853b0e62 0x31e01e80c68097 0x78a025c04b0e65 0x3c414340e18686)) (q (w 0x45e22685548217 0xa1a091c2670581 0x2c07c41278f8e 0x3e616f842b0552) (w 0x32209cc00b0775 0x82c21582b1055e 0x36006804a828f 0x210205dc37b0175))) (q (q (w 0x4e415d41538472 0x44c18f413985be 0x566433854e8227 0xef20adc1eb0c8d) (w 0x86c02b857f0122 0x15e0a2821d0bae 0x95c0af88d30049 0x15c36681e70196)) (q (w 0xfb412d82750432 0x18b40e480990502 0x17442d685b50c0a 0x197c335866503de) (w 0x1b7429c854f08fa 0x4cc233800d103e 0x1a44377804b0d46 0x2586ea))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(1,12282306713),(3,1085497817156984928),(4,37782916774056632907096084),(5,132507057758304),(6,1117018062181965865),(7,8892326043510062956640),(8,1126034062429536439),(9,132506452803680),(11,314474553079768607494653681670),(13,16711852185),(14,127241951433774327643832325),(15,16644497448),(16,117111276945504),(17,1085498917742420064),(18,614087172906409159523414908952),(19,9150611997834553270374),(20,604180029024693524072064368788),(21,4888650044669473167813821923639392),(23,1252017190694215698),(24,1022646077916202697578009403427),(25,13208400238713586335751),(26,7748752016770491319457928920629279),(27,100616052613222),(28,1153058959533260896),(29,11678236816),(32,1121524408642084889),(33,1188963496839159812),(34,3501389879884580791183245643225492403089702918),(35,3501603578041490597511503311224510935558307844),(36,972870438983245957),(37,1867876),(39,14966308960),(40,777464730501241050458788831238),(42,8560081976655187484774),(47,9224480054867011813478),(48,1823983139865886726),(49,16174686366),(50,2039961),(52,5192915902910418744408357758550118),(53,117111747002517),(54,4612194984016133021744),(55,9076897086830938407067),(58,533626229108552894575460383807830131146758),(59,1376296),(60,1117011467125858406),(62,15237506059673751273531),(63,9445859000898814984288),(64,1085488470770368608),(65,1801489334609272853),(66,15237393443291700338707),(67,972865490711109768),(68,1279075626191626252),(70,10478164997470484111379),(71,12544200349672429264915),(75,132506520821856),(77,125905424031891),(79,141303418437728),(80,11342733414),(82,118761551708293),(85,127558718496931),(86,1499289),(87,1513262256791060496),(89,65288746551235259491606676),(90,3166831053069784294576761143482018683238268932),(91,124809335488725),(92,1098999269653250144),(93,1053963823135006816),(95,132506990223456),(96,129203489095812),(99,84629862177234599719125012),(100,8892375590801404575846),(101,135252682399910),(102,73752592523251598853595232),(103,487303126885849981736859885181125485707268),(104,132507124441184),(105,9445840980455139557502),(107,1153054011597586577),(112,14295441553),(115,47189744013586439819468686385867816966),(118,1031441426414870677),(119,15237582615369187237914),(120,12818972798),(122,972864940955304072),(123,8518921546351252023736386845802502),(124,9445818464105866772576),(125,917571),(126,10201464856),(128,122610244370528),(129,10478164997470417002516),(130,917511),(132,990909029164458080),(133,9445859000900962615422),(134,72846340952448291511779424),(135,10805829728),(137,77380144785897669985968224),(138,10805780576),(139,130307900375142),(140,725166411626971233),(142,124826092412243085223190547),(143,1067470223769706658),(144,1053967672365326439),(145,136903492878432),(147,77380329253338409564553342),(149,1860043274912604195),(150,134155787608166),(154,1126035163149254803),(156,77380144785897671529668704),(163,1085498363892187238),(164,132507124908134),(166,1052278654104520846009797214243),(167,108203030288100962167349295),(168,9445732883617782431840),(169,100617260621950),(170,92919941062758),(171,125905893925017),(172,309521886043754414385807376452),(173,1130539860543242366),(174,4612149944720518766633),(175,100616522457190),(176,100617059360870),(178,783718705347706983),(180,70124412945220525681082471),(182,125909249663145),(183,132507057823962),(184,4612082381929344098329),(186,945824577910340333719836385335),(187,990910679573217442),(188,9445818462457472614502),(192,4686036006804967088183),(193,125908376952934),(194,125908779966560),(195,222852179097177081184545456132),(197,8560050448709150900326),(198,1153043560666374240),(206,16107511920),(207,16711491680),(211,1085464278562275481),(212,1153054011731288209),(214,15369674900),(215,14093884494345342296155),(218,8375812721243422630051),(220,1585320400853270553),(222,1657386792662114345),(225,11068532865424234455076),(226,1153058410315284582),(227,12987070831177568550937),(228,1351139264590807057),(231,1805968741356404742),(232,132501956509792),(235,127554691563665),(237,117108055720032),(242,16577388670),(244,2023550),(245,16846250110),(246,16846119038),(247,16576921702),(255,210015244632119),(258,12987070831177165832217),(259,9150440845104250912870),(260,17249017982),(261,17248952446),(263,132507191197798),(272,115464000900497403604779055),(273,14094726672422590177311),(274,2576029446791558767948389159059460),(275,132507192090750),(276,132507191599230),(280,12819292286),(282,12819095678),(283,309054892253189002538818474886963226591087818417938438),(285,860287596064129151),(289,14966579326),(292,11275206696),(293,13208400242012188368963),(294,14967070846),(295,30529029805961730265759748),(296,108312768168068),(297,128657491853511),(298,131407411134566),(299,824256598612508774),(304,1459212463857246212),(305,1459221259950268420),(307,17248010336),(309,3791270979592454923379585587350416290236907524),(310,1153052361390276734),(311,9445859000902036734078),(312,16643440680),(313,7969939295830033997926),(314,52174673550995853869588918259100549126),(315,2670663),(316,1630310),(320,1603340298196131876),(321,100617260744848),(323,9445859000900962992254),(326,1824016129241743426),(327,1153042465584447584),(328,1080995317913337983),(331,13577312604388730871825),(332,208915598811233),(333,11879653534),(335,15385579921717871812649),(338,12544182333624384331796),(339,107605466460576114031329316),(341,1414200105942573098),(342,9445732883617581105248),(343,9445818464106941358256),(346,17181605972),(348,52174774963043872127941037995356897284),(351,2576128492272046993798200480104454),(353,8449581680390569566304),(354,9003074083387744747622),(355,487303126885849986572636982142785829486598),(356,136350582751332),(359,4605276766547354335729400797225841847550656516),(362,117108324352147),(363,1513271052884082704),(364,14027432032),(366,77380144776890474221011040),(367,16174948448),(368,9261337509270549151846),(374,1531274456747122707),(383,1042378157802076468892043608100),(391,1117022465531093138),(395,9003078578194030895252),(396,15369674905),(401,128657491927237),(403,122059079737491),(409,1777760),(413,14564368480),(414,9150670559476404813926),(415,119311307055200),(419,16711884896),(420,14563876960),(424,124826092304153396034289690),(431,11678261344),(434,106390158035981287140532256),(435,12544348970109601751060),(437,102762421346443917250895892),(444,121510733455456),(445,121510330736736),(447,121510666272865),(455,13503584176538450182190),(456,14967070816),(458,117111143039129),(460,1153040265822593120),(464,1080995317913337959),(470,106393699810843989130215456),(472,500914421643819640010762882085025894088710),(473,106389641527145573804253216),(477,9445732885817342951520),(478,47189459995473967980527260616219557894),(479,9445732885817342558304),(480,9445732885816805687392),(489,15369789542),(492,15772442726),(494,2150143414885813493418787967614980),(495,1053967672365301863),(501,131957302051013),(504,1603346895869878313),(509,2039904),(510,4612172455571360464921),(511,16107044960),(513,16107864176),(514,972894628239057046),(521,127558516785254),(522,959359640101134484),(530,1153043564894232672),(531,15638241382),(533,16175145062),(534,132506788896870),(535,16712015974),(537,15637749862),(543,100617260703888),(548,124826092376219787239112746),(555,1153025969554137184),(558,1837537374759501890),(560,140754200207462),(565,136353737359509),(567,1153054011731779789),(571,16107044904),(572,20771236197689596407122685676897861638),(574,4612235514213554683945),(578,14093884494344469831742),(579,125905424138393),(584,132507191599206),(590,16577388646),(610,1878069769996509204),(613,562999987106652180),(615,140754199847014),(620,124826203092707527279206455),(624,16712106086),(634,132503433453670),(643,1783450743219552262),(648,2023526),(655,1022571721747150178252203802646),(657,3514721),(661,16711852134),(669,2040049),(672,15237582615369187237947),(675,107598567396306946577735716),(677,4612172441275964211226),(691,129359674893746038485884964),(696,14899912806),(698,17249017952),(699,17248952416),(700,33853834064321745101799440),(701,14499438098204019703812),(703,14647012050793696116740),(704,129659803073003585993244677),(705,15089733908562725355524),(707,1751925545827958790),(709,1765436344710070278),(710,3514709),(711,3547417),(712,3252489),(714,1769972933713297474),(716,130857454813286),(717,15827869416879370706970),(719,128452869835063674763231274),(722,3350807),(725,1711436586065731685),(726,3547421),(728,3481969),(730,3547437),(734,3547433),(735,3219755),(739,4612235513110485868556),(740,1463739154504040478),(741,16711139424),(744,3383611),(745,262470491963644309505084358662),(747,14610105065593773359110),(748,3350847),(751,9003074083389556687011),(752,3252549),(753,125909316288644),(755,3318097),(759,819742003801809045),(760,972874837633736840),(762,3542153209055784599556),(765,14094316844858378993726),(767,136350314676356),(770,3449173),(773,972865490711134353),(775,1085493419446018212),(778,14295023711),(787,1130524467246309524),(789,3416421),(790,3449189),(791,1715940184417935401),(796,1720444884026351671),(799,1099008066819752038),(800,1878069771070382121),(803,136355147104460),(805,15369732309),(808,1071984269562937446),(809,1031448573777354916),(810,208915598581819),(811,107599010140682712871411717),(812,1121527164266922086),(822,3383679),(823,118759537926246),(825,37783433305411993916342304),(829,9445818454210061271136),(831,1031424381501587558),(837,122059884773478),(852,13208332683067693391913),(853,141303888085088),(864,14093884496544566927422),(875,140754200477865),(876,609136625364764877852272533606),(878,58),(883,1067478471247413351),(888,1531277205324840985),(889,37783101313563760603562032),(890,572019281996062761),(899,572025879736934441),(934,13134568226422340206633),(939,106390084249006641368006681),(941,3383607),(942,3383655),(962,106390084249003342833516576),(963,140754200461525),(969,14563876948),(977,13134590746069945851940),(980,14093884496544566927454),(985,208915733127269),(987,2040037),(991,1044931881915932808),(993,4686036004055584038967),(994,140754199847065),(999,12752183443),(1019,2007164),(1020,208915733127265),(1022,16712106153),(1023,1603350193733673001),(1026,1116997173474771076),(1031,4612235519711314051113),(1039,37782916828106975730884644),(1042,14093884498194169839678),(1046,1085495064887869604),(1053,208915733127260),(1064,13134568226422339739683),(1074,1603340298196131881),(1076,4612082381928404574233),(1079,16644464772),(1080,134152700854420),(1085,13134644787616005505065),(1086,37783433377478385121165392),(1087,4612235519711247114276),(1088,4612235514763310546985),(1089,14056927951404959334448),(1091,1130538761300148422),(1096,102763306790159455309299732),(1097,1603340847951945795),(1100,972861642084868232),(1102,11437553315291882373142),(1108,13134590746619634556964),(1109,13134644792563942072356),(1118,4686036006804967432240),(1125,16644726868),(1126,13577312605488242532399),(1128,136350784594066),(1129,136350314733717),(1132,136354811125906),(1133,13134824936549372452965),(1135,1603406818917769252),(1137,136350516002856),(1146,1414200106143932451),(1151,131957302051037),(1153,15906668763),(1156,2761029),(1157,208915598811228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395781,get4 s2395781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1aa41438279110d 0x17a4212827701e2 0x195c42885830666 0x1a443778267083e) (w 0x3a02bc04f03d2 0x10940a883bb01e2 0x15c3a0833305be 0x13c3ae80850c5a)) (q (w 0x99c2a7865f0cca 0x1b7429c871d06ea 0x1094141400f88ce 0x11f40b0804f0666) (w 0x79c06586dd0a72 0x3c36681e50462 0x1d1c38e8375004a 0x99c02585cb0d72))) (q (q (w 0x76c06683be801f 0x48c0074025809e 0x7ac12a803880af 0x941bd83790c8e) (w 0x2a40ed40398676 0xfb412c81088133 0x119c099862b053e 0x3c40278112819b)) (q (w 0x7040e582470e82 0x189a084c11504ce 0x28c19f81eb0176 0x7bc07880688177) (w 0x5f405d80e10296 0xf406685b90212 0x99c051800d01aa 0x45402586b90266)))) (q (q (q (w 0x2ca034c6a3067e 0x32c20280a30362 0x1b340f28231048e 0x1a8c08a833f00d2) (w 0x15c3a3800f04ce 0x7e4282803880d3 0x1344440403984ce 0x106c314875b0402)) (q (w 0xf2428687ff0296 0x1ae410880990072 0xcec01440398096 0x14140af846b10e2) (w 0xa611881e50196 0xa41e4841b1101 0xe436686dd0a72 0x15c35c874700d2))) (q (q (w 0xb72007c04b001e 0x954137402986f6 0x1a8a01cc1ef03d6 0x13c0cf8267031a) (w 0x160202bc0f1001e 0x15ec1838137018a 0x9d42c580e304b6 0x64c0cb8191077a)) (q (w 0x16b410982150206 0x19ac33485d1010a 0x3dc2a786050cbe 0x78429c809506ea) (w 0xcec212406988ce 0x1bbc13380690e3a 0x5ac0cf82710d22 0x3c402b80710dba))))) (q (q (q (q (w 0x3c025804f0432 0x99c22b86a280af 0x1c602b800f033e 0x92042c1d90271) (w 0x7da012c33b06f6 0x17bc13c819d11b6 0xc8418e80850732 0x199419982d90c5a)) (q (w 0x9438e83750a9e 0x7b40f5864708ce 0x13c426e84ef0a62 0x7c13381e9050e) (w 0x5ac025804f033e 0x1c40618057001e 0x15e0cf8746804b 0x15a038c1e900fd))) (q (q (w 0x1b2a007c00f004a 0x522012c6cd0a76 0xce403c4057841e 0x15fc04880e680f3) (w 0x68c072821680ff 0x24605480c6810b 0x4d204cc2090f89 0x11cc0f580c103d2)) (q (w 0xabc373813d03ea 0x5a43df8229097a 0x7641058441034e 0x1b72059c0530006) (w 0xe5438e82c709b2 0xf94094812f04b2 0x19943ae862d1152 0x14343a382990cbe)))) (q (q (q (w 0xf2436686ef0d22 0x118c00780990006 0x5ac05984770832 0xdcc0ae40038096) (w 0x1ae436e87470133 0xc032800f0096 0x19604c86dc8007 0xdbc04a82ed04d5)) (q (w 0x2ce3c387408133 0x4841ef81251059 0xa741bf80b68177 0x21bc27c80bb052a) (w 0xca422080a503d2 0x2de282853b001e 0x46c045807d01cd 0x1f608f831708ea))) (q (q (w 0x3c416583ad04d9 0x82c22081a90982 0x86c2e940c183b2 0x61c03484750892) (w 0x40c12f80590182 0xd9c448808906d6 0x41407d832b012a 0x1994302865f093e)) (q (w 0x16b404686690a46 0x119c29c854f0cd6 0x13e2062c373020e 0x2ec026886f03d2) (w 0x304114822702d2 0x41c29d801f0882 0x1414007807703b2 0xba43348523016e)))))) (q (q (q (q (q (w 0x153c286865f09b2 0x1c741b984670a72 0x1d1c03b8271018a 0xf24001849f01fa) (w 0x13629d804b001e 0xb6c157807d0985 0x191c15085050882 0x1c7402681ed03d6)) (q (w 0x13642d682e9018a 0x14e42a7865f0cd6 0x119c08280fb0792 0x41c138850d0096) (w 0xdcc001849f01fa 0x3c105807703b2 0x19436e853b0e8e 0x3c025853b0e8e))) (q (q (w 0x19628986d6809b 0x3642c5407d8d46 0xa5c05a857b0a96 0x4bc09b814f011a) (w 0x21fc3ae85ad0b62 0x78432f866b0cce 0x9c414c83730a72 0xf2437786910e8e)) (q (w 0x2d6083841908c6 0x1dc03e86dd00ca 0x1a8c05a86dc80cb 0x19623b80650412) (w 0x1d0420184ff0165 0x2ce317829880fb 0x14a402083410569 0x1d1c3fb85130a4e)))) (q (q (q (w 0x19403e80b30d4a 0x12c0078003009a 0x1d1c05987408083 0x13403280410412) (w 0xe001800f0096 0x105407a829b00a9 0x10602984330f26 0x63c0fa813511c5)) (q (w 0x11cc064807b07b2 0x12f415784c105c2 0x82c107842d03b2 0x1dc00181ef0a76) (w 0xc17e8026809b 0x1c74051804080ab 0xc267804180aa 0x824020405580ee))) (q (q (w 0x10603b800300aa 0xc540bb826506fd 0x15c4050824d04e6 0x1c7428283291196) (w 0x1a2c048828480ab 0xb2c1c2825904f2 0x1e143ab830705d2 0xdcc04a832b07fa)) (q (w 0x18540e34065820e 0x10cc032871d00aa 0x19a42c786050a46 0x1a8c14c866b0cca) (w 0x133c02ac01f0e8e 0x15203dc07708c6 0x118c020807b0412 0x12c03b804d08ee))))) (q (q (q (q (w 0x1d0a020c003001e 0x15a026c7470a76 0x1994316874d078e 0x119c1b985390a9e) (w 0x3c29d800d0dba 0x15602580410006 0x6e3a0801b0805 0x26202ac04d00aa)) (q (w 0xc412f825b032e 0x181431682ff0342 0x19ac33281c10b6a 0xcac2a781470cbe) (w 0x14e4233813306de 0x11e202bc20f0dba 0xc5c08f808b0236 0x17c16d84ef0976))) (q (q (w 0x18c0ee82350192 0x3c0258417028e 0x83c105804103de 0x93a02fc5050006) (w 0x3a4079805d06a2 0x64428380d9042a 0x134c04980850afe 0x724018874d08f2)) (q (w 0x16b42da862d011a 0x197c33586650ba2 0xdcc083854f103e 0x14e402b871d00be) (w 0xc007853b0dba 0x41407d80410266 0x134233805501fa 0x82423040558096)))) (q (q (q (w 0xc02a87410806 0x8d4121826c80ab 0x83c105814700c6 0x176104874680af) (w 0xc0f781c50e8d 0x8aa02ec05d0fee 0xe240bf817d03f6 0x1bc410a83510086)) (q (w 0x1764130819901ba 0x17842c885bf0b2a 0xe3c32286430c92 0x6ac02d84cd09a6) (w 0x151c3d183ed10a2 0x6f40d081a51126 0x16342e885b50c5a 0x16e432682d3059a))) (q (q (w 0x159c32f866b0cca 0xa64320881f0de6 0xc007805d06e6 0x12c20f84630266) (w 0xe02080550396 0xa1a007c2290979 0x1060f481ed049a 0xae2021c1ed02b5)) (q (w 0x234c44c4055888e 0x14c0d387bf11c6 0x76429d83390882 0x114025405d8492) (w 0x207c14086dd0006 0x4cc00681c907da 0x14ec08280fb00ba 0x16d432f85d108ce))))))) (q (q (q (q (q (q (w 0x1534332862d0cd6 0xc02583730a66 0x44401b400d809a 0x9423e81e704ae) (w 0x14cc1b9800d04e2 0xc025853b009a 0x784167400d8036 0x142c08280fb0dba)) (q (w 0x4bc0ca814c8037 0x17e42fb857f0b0e 0x16c02c82d70af2 0xd4004836b09a6) (w 0x2240dc8365011e 0x3ec195809507fa 0x41c2998467020a 0x199c1b9800d01fa))) (q (q (w 0x19ac2d6865f0cda 0x19a429186650c0a 0x142c025804d0f66 0x20c26c40098006) (w 0x24c00d80010792 0x121402888f501d6 0x2436e821f011a 0x41407d82710a16)) (q (w 0x3f41b981070a76 0x197c33685d1001a 0x1343d9866b0b5a 0x162a000c04b0006) (w 0x11e4049857b0386 0x41c0188223011a 0x197c33685d106e6 0x724332862d0b5a)))) (q (q (q (w 0x19ac2da84670266 0x1b7402580030f66 0x3ec02680010013 0x600680fd020a) (w 0x423b80090099 0x3ec082800d01fa 0xaac02a86388003 0x8ea004c1e1043e)) (q (w 0x8c24883c101fe 0x34405f84f5048e 0x7642bb82df03a2 0x112c19180b8801b) (w 0x34405f80071206 0x5d436e40078002 0x4e4068838508ea 0x18c336824904e2))) (q (q (w 0xe6432f850908fa 0xdd42a780130666 0x134299804b08ce 0xb7c2bb853b0006) (w 0x1aa401240138002 0x179422782770022 0x11142468595097e 0xe440bb8323036a)) (q (w 0x141407d82f10172 0x18c16f833b0776 0x19ec3ae810f06be 0xd8c1b483770c52) (w 0x14cc025847d0ffe 0x1c03b85770006 0x14ec009871d0a0a 0xcf2003c04d0002))))) (q (q (q (q (w 0x20407c802906f2 0x1c7419d800703a2 0x42bb853b0026 0x1c00083fe800f) (w 0x104c0dd82908003 0x8da003c599022e 0x53c25484a7035e 0xf2420c88ab0f52)) (q (w 0x14cc025846308f6 0x197c336875d0002 0x199c2d886650c5a 0x1a8a009c0030a16) (w 0x4c2198065004e 0x163c34886ef08c6 0x148c33286050cd6 0x402585ab0cd2))) (q (q (w 0x1c743a380030a66 0x89200dc2710d72 0x4740978137039a 0xf2443f88bd0d82) (w 0x12c2d5865f0cda 0xc28585330002 0x17fc468818a8047 0xd240298049010e)) (q (w 0x72012c433022a 0x14409b825f007e 0x199410f804700d2 0x19ac2d6865f0ba2) (w 0x14cc000804b0b56 0x7604a83750006 0x15641c284750ca1 0x1b72013c533104a)))) (q (q (q (w 0x8c01286a3003a 0x1bbc35c82710036 0x6e3a3871d0d22 0xa3406f80ef015d) (w 0x170c2bf85e700c2 0xa0423f81990b82 0x21440de81a1054e 0x5c40781c90cae)) (q (w 0x6c09981cb083e 0x1a4437784630e3a 0x18b433585b50cbe 0x16ac33385b10cca) (w 0xc29980010096 0x18543e1401b8e8e 0x1bbc23180130dba 0x402585ab0d22))) (q (q (w 0x6c3a380030a66 0x7342fa401384e2 0x22f443e83e5026e 0x11ec1e4841910fe) (w 0x16ac332862d08c6 0xc29980010096 0x1b7410f8026803b 0x4c19d801d0866)) (q (w 0x19b435c82710a16 0x402585ab0cbe 0xbf43a380030a66 0x16c1ee40138036) (w 0x21941f682a708fe 0x21440de85c70342 0x4cc0e5841f002e 0x16c400d82fd0026)))))) (q (q (q (q (q (w 0x199433385b50c5a 0x1d1c29985ab0cd6 0x118c00186ef0d22 0x1da009c04b0002) (w 0x4c3fb801b8ffa 0x1bd43fb84e0803b 0xc000801d0096 0xafc0cf401d8026)) (q (w 0x66c151859f00ee 0x92c46683e5039a 0x22f43d4803310fa 0x106428487ff10fe) (w 0x4c231847b0792 0x18b432f866d0eba 0x16ac33385b10cca 0xc29980010096))) (q (q (w 0x4c27f801a8047 0xdcc15f80748037 0x66419483470b7e 0xb401e80170516) (w 0x96432c814302fa 0xb2c1e3847508fe 0x68446f82a707da 0x21ec4288865037a)) (q (w 0x107c40781c907e2 0x10bc00d81330396 0x18b42d885230046 0x19a433685b50b7a) (w 0x197c33586650cce 0xc00e85330b56 0x4c025800108c6 0xe0eb843e8003)))) (q (q (q (w 0x1f3c19382190bf5 0x5e2ba86aa8027 0x19fa00dc3e10001 0x200ec4270156) (w 0x7400040238306 0xc64000401d8046 0xb54117806e8047 0x50446c8805017a)) (q (w 0x79c280846b10e2 0x10f400040258002 0xa61348000804f 0x2016c5030001) (w 0x6c1314031827e 0xd621b80008067 0x201bc13b0001 0x121c000403d87f2))) (q (q (w 0x1163db8000807f 0x200dc01b0591 0x236400040478c96 0x12e18780008093) (w 0x2026c5df0001 0x19fc000405188de 0x166213800080ab 0x202ec63f0001)) (q (w 0xb14000405f87a6 0x196076800080c3 0x2034c60f0001 0x5e4000406f8136) (w 0x1ee329800080eb 0x203ec1850001 0x4b4000408182ae 0x2160b680008107))))) (q (q (q (q (w 0x2043c16f0001 0x2ac000408b835a 0x23e0868000811b 0x2048c0970001) (w 0x178c00040938586 0x9402c808c8003 0x7600e849d00be 0x72003c059000d)) (q (w 0x1b6402e401d8a56 0x144402f805904f2 0x1e02f8006804b 0x176016803100c1) (w 0x55401e808304a1 0x17c01f806f0062 0x1c012403f805a 0x1994302889080c3))) (q (q (w 0x1a8c2a7832b012a 0xfc22a82590a72 0xc402e803d0dba 0xdb402f8433005a) (w 0xfe00e871d0e8e 0x1642cc847503fd 0x20ec32f866d00be 0x7438e836d0d9a)) (q (w 0xfac01e406f8e8e 0x1664012803704aa 0x164016805f00aa 0xfc0378057004b) (w 0x154002808e806f 0xe60788038807f 0xaa01fc059007d 0x27c16f805100ea)))) (q (q (q (w 0xae02f820f0856 0x17401b800d000d 0xdc01f8060801b 0x11c2006c00d005a) (w 0xac13381d70072 0x17c018803d0566 0x3402e802d0866 0xac0124039806e)) (q (w 0x3601b800d0072 0x7b4080818d0215 0x2424019402584ce 0x1324009402b85ae) (w 0x57c35185ff0de2 0x19b4302807904f2 0x1fe432f86650036 0xb4041801d0e3a))) (q (q (w 0x1f3c1034013801a 0x34009801b8462 0x4e3a3802d0106 0x7c0b5808f0e81) (w 0x20c00680590026 0x19bc025401d805a 0x7424f8333000e 0x6c00680590026)) (q (w 0x1140168083001a 0x18c007803a800f 0x7a41218126801b 0xc403d400f8672) (w 0xdfc14e88fe8027 0x124034804d056e 0x29404e800108d6 0xbc4023808b065a)))))))) (q (q (q (q (q (w 0xca00dc02d0052 0xa8c02d80090b92 0x16b40dc80890206 0x19ac30f86710ba2) (w 0x19cc26584c50cbe 0x41c1b9865510d2 0x1b7429c80950656 0x1bbc35186cd0e3a)) (q (w 0x132004c01b0d22 0xdfc03582b700ca 0x274000801106ae 0x11c045832d014a) (w 0x46016802905e2 0x79c01380310005 0x16c039802a8007 0x8140448307054a))) (q (q (w 0x199430f85ad0c0a 0x1c1c3fc84c50cd6 0x1c04a832b06e6 0xecc09580ce8037) (w 0x18d430f865f083a 0x131432a81710e82 0x6c408c82470416 0x1400a816500ce)) (q (w 0x12443886dd014e 0x8c40a980cb0f9e 0x1c7419580950036 0x41c34886ef04e2) (w 0x79c29081f9005a 0x4400186a3000e 0x202001c7470012 0x1619c80530be2)))) (q (q (q (w 0x722004c0d70019 0x15ec0e7845d0262 0xbc2d085a30b4a 0x88c10a822101b6) (w 0x4ac2a085b5113a 0x19ac3ad85d10cda 0xdcc41d821f0cbe 0x7840a5850d0a72)) (q (w 0x21c004400d800e 0xd41058041001e 0x86402080868013 0x2a405882030096) (w 0x3e00380350a1a 0x24078823f0c15 0x52c19c820b001e 0x1b740f0800500ee))) (q (q (w 0x6403f4009800e 0xe9c1d481590602 0xec417580dd0b36 0xb3413a821d0bae) (w 0x72c407829700da 0x243a0841d08ca 0x4ac2d686050b62 0x199c334875b0ba2)) (q (w 0x195432f866b0cca 0x340f0853906e6 0x1c7400280770dba 0x30c34886ef0046) (w 0x1b32002c003000e 0x1d1c0018005015a 0x3c40694003808a 0x13c0f4842504a6))))) (q (q (q (q (w 0x24c03e82670042 0x1d02002c33b05e2 0x72c44140098122 0x11ec20e84651216) (w 0x400980770012 0xd8c00280a5013a 0xcec17880470116 0x21a000c0070006)) (q (w 0x18c261800b051e 0xd416f83330732 0x40018403002e 0x9c40c086dc800b) (w 0x1b32004c0070e0e 0x24002400b8422 0x197c0a5851e8013 0x32c20e854f0d9a))) (q (q (w 0x2a40dd86b908ca 0x11d419083a1010a 0x13b427781eb0086 0x1b74038826d0a72) (w 0x13c0f4842501e2 0x99c15a83750666 0x127c00080090006 0x2a000c007000a)) (q (w 0x2140dd86b90196 0x13b40f580430742 0x1094078807104da 0xccc02781e90002) (w 0x24351800304ce 0x60038005093e 0xefc15680250701 0x4541a4804f03d2)))) (q (w 0x8c004800304ce 0xc1fd87470002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h22 h58 h60 h64 h92 h93 h94 h100 h107 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2395781 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1365,Z2615,Z3707⟩,⟨Z387,(R u100 Z1865 100),Z2817,Z3921⟩,⟨Z754,(R Z2140 u58 58),(R u121 Z2980 121),Z4122⟩,⟨Z997,(R (R Z2380 u78 78) u126 126),Z3323,Z997⟩⟩,⟨⟨(R u65 Z64 65),Z1568,(R (R Z2668 u36 36) u60 60),Z3760⟩,⟨Z481,Z1905,Z2862,Z3956⟩,⟨(R u65 Z847 65),(R u107 Z2219 107),(R u121 (R u107 Z3041 107) 121),Z4139⟩,⟨(R (R u22 Z1098 22) u30 30),Z2432,Z3424,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨Z158,(R u96 (R u94 Z1636 94) 96),(R u100 Z2692 100),Z3806⟩,⟨Z540,(R u37 (R u7 Z1974 7) 37),Z2910,Z4037⟩,⟨(R u90 Z910 90),(R u100 Z2263 100),(R u57 Z3124 57),(R Z4162 u60 60)⟩,⟨Z1182,Z2485,Z3521,Z1182⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1734 u36 36),Z2765,Z3874⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u100 Z2055 100),(R u121 Z2933 121),(R Z4064 u93 93)⟩,⟨Z961,Z2325,Z3259,Z961⟩,⟨(R u57 Z1248 57),Z2541,Z3635,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1390 u92 92),Z2633,Z3713⟩,⟨Z436,(R u100 Z1869 100),Z2833,Z3929⟩,⟨(R Z783 u32 32),Z2144,(R u57 Z3010 57),(R Z4126 u60 60)⟩,⟨(R Z1018 u92 92),Z2386,Z3335,(R Z1018 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1574 u32 32),Z2677,Z3775⟩,⟨Z493,Z1931,(R Z2881 u64 64),Z3986⟩,⟨Z864,Z2223,(R Z3101 u92 92),(R Z4150 u60 60)⟩,⟨(R u7 Z1143 7),Z2444,Z3437,(R u7 Z1143 7)⟩⟩,⟨⟨Z181,(R u37 (R u1 Z1666 1) 37),Z2722,Z3825⟩,⟨Z569,(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57),Z4045⟩,⟨Z924,(R u100 Z2267 100),(R (R Z3179 u58 58) u64 64),(R Z4166 u60 60)⟩,⟨(R u22 Z1194 22),(R u57 Z2490 57),Z3534,(R u22 Z1194 22)⟩⟩,⟨⟨(R u71 Z327 71),(R u100 Z1752 100),(R u22 Z2772 22),Z3878⟩,⟨(R (R u14 Z676 14) u30 30),Z2064,(R u121 Z2937 121),Z4093⟩,⟨Z969,(R u14 Z2339 14),(R u96 Z3297 96),Z969⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z2565 u58 58),Z3651,(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1402,Z2643,Z3750⟩,⟨(R u14 Z447 14),(R u101 Z1890 101),Z2839,(R Z3933 u60 60)⟩,⟨(R u96 Z801 96),Z2165,(R u121 Z3027 121),Z4130⟩,⟨(R u22 Z1025 22),(R u107 Z2409 107),Z3353,(R u22 Z1025 22)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z1586 96),Z2682,Z3782⟩,⟨(R u107 Z523 107),(R u101 Z1936 101),Z2887,Z3992⟩,⟨(R u22 Z876 22),(R u107 Z2253 107),Z3105,Z4154⟩,⟨(R u71 Z1161 71),(R Z2460 u64 64),Z3477,(R u71 Z1161 71)⟩⟩,⟨⟨(R u100 Z186 100),(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101),Z3829⟩,⟨(R Z596 u92 92),Z2027,(R u57 Z2925 57),(R Z4054 u93 93)⟩,⟨Z938,Z2299,(R (R (R Z3184 u30 30) u58 58) u64 64),Z938⟩,⟨(R u96 Z1213 96),(R u57 Z2503 57),Z3589,(R u96 Z1213 96)⟩⟩,⟨⟨Z334,Z1758,(R (R Z2803 u86 86) u126 126),Z3882⟩,⟨(R u7 Z720 7),(R u121 (R u107 Z2093 107) 121),(R u121 Z2941 121),(R Z4098 u60 60)⟩,⟨Z975,(R u14 Z2344 14),Z3307,Z975⟩,⟨(R u94 (R u90 Z1320 90) 94),Z2583,Z3668,(R u94 (R u90 Z1320 90) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1553,Z2648,Z3756⟩,⟨(R u14 Z458 14),(R u101 Z1896 101),Z2855,Z3940⟩,⟨(R Z806 u78 78),Z2169,(R u121 (R u107 Z3037 107) 121),Z4135⟩,⟨(R Z1049 u5 5),(R u107 Z2415 107),Z3386,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1598,Z2686,Z3791⟩,⟨Z531,(R u101 Z1941 101),Z2898,(R Z3996 u60 60)⟩,⟨(R u90 Z892 90),(R u107 (R u100 Z2258 100) 107),(R u57 Z3112 57),Z4158⟩,⟨(R u71 Z1172 71),Z2476,Z3509,(R u71 Z1172 71)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z1712,Z2755,Z3861⟩,⟨(R u14 Z602 14),(R u100 Z2048 100),(R (R u57 Z2929 57) u58 58),(R Z4060 u93 93)⟩,⟨Z950,(R u101 Z2313 101),(R Z3233 u64 64),Z950⟩,⟨(R u96 Z1226 96),(R u121 Z2525 121),Z3612,(R u96 Z1226 96)⟩⟩,⟨⟨(R u71 Z365 71),(R u107 (R u100 Z1799 100) 107),Z2808,Z3906⟩,⟨(R u71 Z740 71),(R u121 (R u107 Z2106 107) 121),(R u121 Z2945 121),Z4118⟩,⟨Z988,Z2356,Z3318,Z988⟩,⟨Z1341,Z2591,Z3691,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1367,Z2616,Z3708⟩,⟨(R u1 Z396 1),(R u100 Z1866 100),Z2824,Z3925⟩,⟨(R u14 Z759 14),(R Z2141 u58 58),(R u121 (R u90 Z2981 90) 121),Z4123⟩,⟨Z999,(R (R Z2381 u78 78) u126 126),Z3327,Z999⟩⟩,⟨⟨(R u65 Z65 65),Z1569,Z2674,Z3761⟩,⟨(R u90 Z482 90),(R u37 Z1906 37),Z2869,(R Z3957 u60 60)⟩,⟨(R u65 Z851 65),(R u107 Z2220 107),Z3095,Z4147⟩,⟨(R (R u22 Z1101 22) u30 30),Z2435,Z3427,(R (R u22 Z1101 22) u30 30)⟩⟩,⟨⟨(R Z163 u36 36),(R u96 (R u94 Z1646 94) 96),(R u100 Z2693 100),Z3820⟩,⟨Z546,(R u101 (R u71 Z1988 71) 101),Z2911,Z4040⟩,⟨Z917,(R u100 Z2264 100),(R u121 Z3142 121),(R Z4163 u126 126)⟩,⟨(R u22 Z1183 22),Z2486,Z3524,(R u22 Z1183 22)⟩⟩,⟨⟨(R u71 Z319 71),(R Z1735 u36 36),(R u22 Z2766 22),Z3875⟩,⟨(R u14 Z654 14),(R u100 Z2056 100),(R u121 Z2934 121),Z4085⟩,⟨Z964,Z2329,Z3260,Z964⟩,⟨(R u57 Z1251 57),Z2553,Z3641,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1391 u92 92),Z2638,Z3715⟩,⟨Z440,(R u100 Z1870 100),Z2834,Z3930⟩,⟨(R u96 Z790 96),Z2148,(R u57 Z3012 57),(R Z4127 u60 60)⟩,⟨(R Z1020 u92 92),Z2392,Z3336,(R Z1020 u92 92)⟩⟩,⟨⟨Z87,(R Z1578 u32 32),(R u100 Z2679 100),Z3776⟩,⟨Z496,(R u101 Z1932 101),(R Z2884 u64 64),Z3988⟩,⟨(R u22 Z865 22),Z2236,(R Z3102 u92 92),(R Z4151 u126 126)⟩,⟨(R u7 Z1145 7),(R Z2456 u64 64),Z3439,(R u7 Z1145 7)⟩⟩,⟨⟨(R u100 Z182 100),(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101),Z3826⟩,⟨Z572,Z2011,(R u57 Z2922 57),Z4046⟩,⟨Z926,Z2268,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4167 u126 126)⟩,⟨(R u22 Z1195 22),(R u57 Z2493 57),Z3572,(R u22 Z1195 22)⟩⟩,⟨⟨(R u71 Z328 71),(R u100 Z1753 100),(R u22 Z2773 22),Z3879⟩,⟨(R (R u14 Z678 14) u30 30),(R u57 Z2070 57),(R u121 Z2938 121),Z4095⟩,⟨Z970,Z2340,Z3298,Z970⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z2566 u58 58),Z3661,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1469 u30 30),Z2644,Z3752⟩,⟨(R u14 Z451 14),(R u101 Z1891 101),Z2841,(R Z3934 u60 60)⟩,⟨Z802,Z2166,(R u121 (R u107 Z3028 107) 121),Z4131⟩,⟨(R u22 Z1028 22),Z2411,Z3382,(R u22 Z1028 22)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1588 96),(R u100 Z2683 100),Z3784⟩,⟨Z525,(R u101 Z1937 101),Z2888,Z3993⟩,⟨(R u22 Z877 22),(R u107 (R u100 Z2254 100) 107),(R u57 Z3106 57),(R Z4155 u60 60)⟩,⟨(R u71 Z1163 71),(R Z2461 u64 64),Z3483,(R u71 Z1163 71)⟩⟩,⟨⟨(R u100 Z187 100),(R u101 (R u65 Z1698 65) 101),(R u101 Z2740 101),Z3830⟩,⟨(R Z597 u92 92),Z2031,(R u57 Z2926 57),(R Z4056 u93 93)⟩,⟨Z945,(R u101 Z2304 101),Z3211,Z945⟩,⟨Z1215,(R u121 Z2516 121),Z3591,Z1215⟩⟩,⟨⟨(R u7 Z338 7),Z1763,(R (R Z2804 u86 86) u126 126),Z3883⟩,⟨(R u7 Z725 7),(R u121 Z2096 121),(R u121 Z2942 121),(R Z4099 u126 126)⟩,⟨Z977,(R u14 Z2345 14),(R u96 Z3308 96),Z977⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2588,Z3670,(R u94 (R u90 Z1331 90) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1564,Z2651,Z3757⟩,⟨(R u90 Z469 90),(R u101 Z1899 101),Z2856,(R Z3944 u93 93)⟩,⟨Z811,(R u107 Z2200 107),(R u121 Z3038 121),Z4136⟩,⟨(R u22 Z1077 22),(R u107 Z2420 107),Z3388,(R u22 Z1077 22)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1605 u93 93),(R u100 Z2687 100),Z3792⟩,⟨(R u107 Z532 107),(R u37 (R u7 Z1962 7) 37),Z2906,(R Z3997 u126 126)⟩,⟨(R u90 Z899 90),(R u100 Z2260 100),(R u57 Z3117 57),(R Z4159 u60 60)⟩,⟨(R u71 Z1174 71),Z2482,Z3512,(R u71 Z1174 71)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z1729,(R u22 Z2760 22),Z3866⟩,⟨(R u14 Z605 14),(R u100 Z2049 100),(R u121 Z2930 121),(R Z4061 u93 93)⟩,⟨Z952,(R u101 Z2316 101),(R Z3234 u64 64),Z952⟩,⟨Z1227,(R u121 Z2529 121),Z3613,Z1227⟩⟩,⟨⟨(R u71 Z367 71),(R u100 Z1849 100),Z2811,(R Z3907 u93 93)⟩,⟨(R u71 Z748 71),(R u121 Z2109 121),(R u121 Z2974 121),Z4119⟩,⟨Z992,Z2366,Z3319,Z992⟩,⟨Z1346,Z2592,Z3694,Z1346⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1388 u92 92),Z2618,Z3710⟩,⟨Z410,(R u100 Z1867 100),Z2829,Z3927⟩,⟨(R u14 Z769 14),(R Z2142 u58 58),(R u121 (R u90 Z2982 90) 121),Z4124⟩,⟨Z1000,Z2382,Z3328,Z1000⟩⟩,⟨⟨(R u65 Z68 65),Z1571,Z2675,Z3762⟩,⟨(R u90 Z486 90),(R u37 Z1907 37),Z2875,(R Z3958 u126 126)⟩,⟨(R u65 Z853 65),(R u107 Z2221 107),Z3099,Z4148⟩,⟨(R (R u22 Z1102 22) u30 30),Z2437,Z3430,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨Z179,(R u96 (R u94 Z1648 94) 96),Z2700,Z3821⟩,⟨Z564,(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57),Z4041⟩,⟨Z919,Z2265,(R u121 Z3143 121),Z4164⟩,⟨(R u22 Z1186 22),Z2487,Z3525,(R u22 Z1186 22)⟩⟩,⟨⟨(R u71 Z320 71),(R u100 Z1749 100),(R u22 Z2768 22),Z3876⟩,⟨(R u14 Z657 14),Z2057,(R u121 Z2935 121),Z4091⟩,⟨Z966,Z2330,Z3261,Z966⟩,⟨(R u57 Z1253 57),(R Z2562 u58 58),Z3644,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1392 u92 92),Z2641,Z3733⟩,⟨(R u14 Z441 14),(R u37 (R Z1888 u5 5) 37),Z2836,Z3931⟩,⟨Z791,Z2150,(R u57 Z3014 57),(R Z4128 u126 126)⟩,⟨(R Z1021 u92 92),(R Z2404 u43 43),Z3337,(R Z1021 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1584 96),Z2680,Z3778⟩,⟨Z499,(R u101 Z1933 101),(R Z2885 u64 64),Z3989⟩,⟨Z868,(R u107 (R u100 Z2251 100) 107),(R Z3103 u92 92),Z4152⟩,⟨(R u7 Z1146 7),Z2457,Z3458,(R u7 Z1146 7)⟩⟩,⟨⟨(R u100 Z183 100),(R u37 (R u1 Z1677 1) 37),(R u101 Z2732 101),Z3827⟩,⟨Z573,Z2025,(R u57 Z2923 57),(R Z4047 u60 60)⟩,⟨Z928,(R u100 Z2269 100),(R (R (R Z3181 u30 30) u58 58) u64 64),Z928⟩,⟨(R u22 Z1198 22),(R u57 Z2497 57),Z3574,(R u22 Z1198 22)⟩⟩,⟨⟨(R u71 Z332 71),(R u100 Z1754 100),Z2780,Z3880⟩,⟨(R u7 Z713 7),(R u57 Z2074 57),(R u121 Z2939 121),Z4096⟩,⟨Z971,Z2341,(R u96 Z3299 96),Z971⟩,⟨(R u121 Z1276 121),(R Z2567 u58 58),Z3663,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1470 u30 30),Z2645,Z3753⟩,⟨(R u14 Z453 14),(R u101 Z1892 101),Z2843,(R Z3935 u126 126)⟩,⟨(R u96 Z803 96),Z2167,(R u121 Z3029 121),Z4133⟩,⟨(R u22 Z1030 22),Z2412,Z3384,(R u22 Z1030 22)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1589 96),Z2684,Z3786⟩,⟨(R u107 Z526 107),(R u101 Z1938 101),Z2889,Z3994⟩,⟨Z880,(R u107 Z2255 107),(R u57 Z3110 57),(R Z4156 u126 126)⟩,⟨(R u71 Z1165 71),Z2465,Z3486,(R u71 Z1165 71)⟩⟩,⟨⟨Z188,(R u101 (R u65 Z1703 65) 101),Z2753,Z3833⟩,⟨(R Z598 u92 92),(R Z2033 u36 36),(R u57 Z2927 57),(R Z4058 u93 93)⟩,⟨Z947,(R u101 Z2307 101),Z3231,Z947⟩,⟨(R u96 Z1217 96),(R u121 Z2519 121),Z3593,(R u96 Z1217 96)⟩⟩,⟨⟨(R u7 Z343 7),Z1765,Z2806,Z3896⟩,⟨(R u71 Z736 71),(R u121 Z2100 121),(R u121 Z2943 121),Z4102⟩,⟨Z979,(R u14 Z2348 14),(R u96 Z3309 96),Z979⟩,⟨(R u94 (R u90 Z1332 90) 94),Z2589,Z3677,(R u94 (R u90 Z1332 90) 94)⟩⟩⟩,⟨⟨⟨Z61,Z1565,Z2654,Z3758⟩,⟨(R u90 Z476 90),(R u101 Z1901 101),Z2858,Z3947⟩,⟨Z833,(R u107 Z2217 107),(R u121 (R u107 Z3039 107) 121),(R Z4137 u60 60)⟩,⟨(R u22 Z1080 22),(R u107 Z2421 107),Z3390,(R u22 Z1080 22)⟩⟩,⟨⟨Z141,(R u96 (R u94 Z1634 94) 96),(R u100 Z2689 100),Z3794⟩,⟨(R u107 Z535 107),(R u37 (R u7 Z1971 7) 37),Z2907,Z3998⟩,⟨(R u90 Z904 90),Z2261,(R u57 Z3118 57),(R Z4160 u126 126)⟩,⟨(R u71 Z1175 71),Z2483,Z3515,(R u71 Z1175 71)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z1731,(R u22 Z2762 22),Z3868⟩,⟨(R u14 Z609 14),Z2051,(R u121 Z2931 121),(R (R Z4062 u60 60) u93 93)⟩,⟨Z956,(R u101 Z2320 101),Z3237,Z956⟩,⟨(R u96 Z1228 96),(R u121 Z2532 121),Z3620,(R u96 Z1228 96)⟩⟩,⟨⟨(R u71 Z369 71),(R u100 Z1859 100),Z2813,Z3914⟩,⟨(R u71 Z749 71),Z2117,(R u121 Z2975 121),Z4120⟩,⟨Z993,(R (R Z2378 u78 78) u126 126),Z3321,Z993⟩,⟨Z1363,Z2593,Z3696,Z1363⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1389 u92 92),Z2619,Z3712⟩,⟨(R u65 Z415 65),(R u100 Z1868 100),Z2832,Z3928⟩,⟨(R u14 Z771 14),(R Z2143 u58 58),Z2999,Z4125⟩,⟨(R Z1017 u92 92),Z2385,Z3332,(R Z1017 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),Z1572,(R u100 Z2676 100),Z3763⟩,⟨(R Z488 u78 78),(R u37 Z1912 37),(R Z2880 u64 64),(R Z3983 u93 93)⟩,⟨Z859,(R u107 Z2222 107),(R Z3100 u92 92),Z4149⟩,⟨(R u7 Z1137 7),Z2440,Z3432,(R u7 Z1137 7)⟩⟩,⟨⟨(R u100 Z180 100),(R u96 (R Z1657 u92 92) 96),(R u37 Z2716 37),Z3823⟩,⟨Z568,(R u101 (R u71 Z1999 71) 101),(R u57 Z2920 57),Z4044⟩,⟨Z921,(R u100 Z2266 100),(R (R Z3155 u93 93) u126 126),(R (R Z4165 u60 60) u126 126)⟩,⟨Z1189,Z2488,Z3531,Z1189⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z1750 100),(R u22 Z2771 22),Z3877⟩,⟨(R (R u14 Z675 14) u30 30),Z2061,(R u121 Z2936 121),Z4092⟩,⟨Z968,Z2335,Z3262,Z968⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z2563 u58 58),Z3645,(R u121 (R u90 Z1265 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1393,Z2642,Z3739⟩,⟨Z444,(R u101 Z1889 101),Z2837,Z3932⟩,⟨(R u96 Z794 96),Z2164,(R u121 Z3026 121),(R Z4129 u126 126)⟩,⟨(R Z1022 u92 92),(R Z2408 u43 43),Z3339,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1585 96),(R u100 Z2681 100),Z3780⟩,⟨(R Z515 u43 43),(R u101 Z1934 101),Z2886,Z3990⟩,⟨(R u22 Z871 22),(R u107 Z2252 107),(R Z3104 u92 92),Z4153⟩,⟨(R u7 Z1149 7),(R Z2458 u64 64),Z3472,(R u7 Z1149 7)⟩⟩,⟨⟨(R u100 Z185 100),(R u37 (R u1 Z1678 1) 37),(R u101 Z2734 101),Z3828⟩,⟨(R Z595 u92 92),Z2026,(R u57 Z2924 57),(R Z4048 u126 126)⟩,⟨Z935,Z2276,(R (R Z3183 u30 30) u58 58),Z935⟩,⟨Z1201,(R u57 Z2499 57),Z3577,Z1201⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1755,Z2791,Z3881⟩,⟨(R u7 Z714 7),(R Z2086 u43 43),(R u121 Z2940 121),(R Z4097 u60 60)⟩,⟨Z973,(R u14 Z2342 14),(R u96 Z3300 96),Z973⟩,⟨(R u121 Z1277 121),Z2568,Z3665,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1472 u30 30),Z2647,Z3754⟩,⟨Z455,(R u101 Z1895 101),Z2850,Z3938⟩,⟨(R u96 Z804 96),Z2168,(R u121 Z3036 121),Z4134⟩,⟨(R u22 Z1032 22),(R u107 Z2414 107),Z3385,(R u22 Z1032 22)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1597,(R u100 Z2685 100),Z3787⟩,⟨(R u107 Z529 107),(R u101 Z1939 101),Z2897,Z3995⟩,⟨(R u22 Z883 22),(R u107 (R u100 Z2257 100) 107),(R u57 Z3111 57),Z4157⟩,⟨(R u71 Z1169 71),Z2472,Z3501,(R u71 Z1169 71)⟩⟩,⟨⟨Z247,(R u101 (R u65 Z1704 65) 101),Z2754,Z3854⟩,⟨Z599,(R Z2034 u36 36),(R u57 Z2928 57),(R Z4059 u93 93)⟩,⟨Z948,(R u101 Z2310 101),(R Z3232 u64 64),Z948⟩,⟨(R u96 Z1225 96),(R u121 Z2523 121),Z3610,(R u96 Z1225 96)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1787 u36 36) u43 43),Z2807,Z3900⟩,⟨(R u71 Z739 71),(R u121 (R u107 Z2102 107) 121),(R u121 Z2944 121),Z4114⟩,⟨Z985,(R u14 Z2349 14),(R u96 Z3310 96),Z985⟩,⟨(R (R u90 Z1338 90) u92 92),Z2590,Z3689,(R (R u90 Z1338 90) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1566,Z2660,Z3759⟩,⟨(R u90 Z480 90),(R u101 (R Z1904 u69 69) 101),Z2859,Z3949⟩,⟨(R u65 Z840 65),(R u107 Z2218 107),(R u121 Z3040 121),(R Z4138 u126 126)⟩,⟨(R u22 Z1083 22),(R u107 Z2427 107),Z3401,(R u22 Z1083 22)⟩⟩,⟨⟨Z152,(R u96 (R u94 Z1635 94) 96),(R u100 Z2690 100),Z3801⟩,⟨(R u107 Z538 107),(R u37 (R u7 Z1973 7) 37),Z2909,(R Z4034 u93 93)⟩,⟨(R u90 Z905 90),Z2262,(R u57 Z3123 57),Z4161⟩,⟨Z1177,Z2484,Z3519,Z1177⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z1732,Z2764,Z3873⟩,⟨Z612,(R u100 Z2054 100),(R u121 Z2932 121),(R (R Z4063 u93 93) u126 126)⟩,⟨Z958,(R u101 Z2322 101),Z3258,Z958⟩,⟨(R Z1231 u86 86),Z2537,Z3632,(R Z1231 u86 86)⟩⟩,⟨⟨Z386,(R u100 Z1860 100),Z2815,Z3920⟩,⟨(R u71 Z751 71),(R Z2138 u58 58),(R u121 (R u90 Z2976 90) 121),Z4121⟩,⟨Z996,(R (R Z2379 u78 78) u126 126),Z3322,Z996⟩,⟨Z1364,Z2594,Z3703,Z1364⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
