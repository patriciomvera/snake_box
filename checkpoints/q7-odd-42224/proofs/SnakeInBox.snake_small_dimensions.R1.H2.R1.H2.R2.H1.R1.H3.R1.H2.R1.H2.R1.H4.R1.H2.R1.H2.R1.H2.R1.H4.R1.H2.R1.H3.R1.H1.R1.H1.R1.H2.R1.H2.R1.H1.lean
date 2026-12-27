import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2459767 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651620) (lf 14228774996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 98530627489893313900199942) (lf 132506789404901)) (node (node (lf 3288473609) (lf 3244381) (lf 3288473609) (lf 3288473609)) (lf 132504104607889) (lf 132505178579145) (lf 1957999)) (node (node (lf 2214846487) (lf 11543830572) (lf 2214846487) (lf 2214846487)) (lf 105016045559979) (lf 14698569883) (lf 2056403)) (node (node (lf 125905424130181) (lf 131952670539816) (lf 125905424130181) (lf 125905424130181)) (lf 140200551866551) (lf 1013431976714698912) (lf 1153060609606779068))) (node (node (node (lf 4630814725) (lf 3506473) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 139652339056726) (lf 4228259887) (lf 4228259887)) (lf 1044945627757707400) (lf 7449960547)) (node (node (lf 1812127763) (lf 3539303) (lf 1812127763) (lf 1812127763)) (lf 12282388643) (lf 14698569875) (lf 140203907735727)) (node (node (lf 14966841503) (lf 16107233392) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 121510733455517) (lf 974903)) (node (node (lf 127005338443943) (lf 117659958689846) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568160) (lf 15772442787) (lf 9445881521099734106302))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 6241787981) (lf 59930565189677)) (node (node (lf 30238247673875) (lf 3359091) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091751) (lf 1108007568553951382) (lf 13577312605488242360368)) (node (node (lf 2617548835) (lf 15033171992) (lf 2617548835) (lf 2617548835)) (lf 16980091053) (lf 9298167940976408625308) (lf 8523849851)) (node (node (lf 89464347826477860678582280) (lf 109964048269376) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933595545776) (lf 1892455) (lf 1157564759124345024))) (node (node (node (lf 918820095555379332) (lf 3293509) (lf 918820095555379332) (lf 918820095555379332)) (lf 91882494582086001678942224) (lf 8707854109071898083468) (lf 130307900350637)) (node (node (lf 1270064574955216914) (lf 3441021) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 3825655833) (lf 794649) (lf 1007733)) (node (node (lf 55528357404707) (lf 14228357204) (lf 55528357404707) (lf 55528357404707)) (lf 69823216705591) (lf 140202699579551) (lf 16846119099)) (node (node (lf 102816082665643) (lf 15033983072) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 57731273498665) (lf 3211529)))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 1335429) (lf 1335429)) (node (lf 130303739125901) (lf 16912449615) (lf 130303739125901) (lf 130303739125901)) (lf 8486430125394151096454) (lf 132506789404841)) (node (node (lf 5436219409) (lf 3318163) (lf 5436219409) (lf 5436219409)) (lf 8855301943827497287824) (lf 132506252353737) (lf 69826572574823)) (node (node (lf 6375596059) (lf 12886007872) (lf 6375596059) (lf 6375596059)) (lf 9224227824150620029082) (lf 68725987057755) (lf 1728691)) (node (node (lf 8412490009117514285188) (lf 102266124582956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833759) (lf 1153045214430625952) (lf 69827243663455))) (node (node (node (lf 1155205) (lf 3326251) (lf 1155205) (lf 1155205)) (node (lf 7449468967) (lf 139653010145376) (lf 7449468967) (lf 7449468967)) (lf 876621) (lf 15906726115)) (node (node (lf 1269907) (lf 3309933) (lf 1269907) (lf 1269907)) (lf 1515699) (lf 51132995625029) (lf 9372026984762365821102)) (node (node (lf 35736342700049) (lf 11274616856) (lf 35736342700049) (lf 35736342700049)) (lf 12685107357) (lf 123709890928797) (lf 7986798679)) (node (node (lf 127005875364007) (lf 138550679928886) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421873) (lf 107598678076773038304280612) (lf 9408965512754617893054))) (node (node (node (lf 22541666230281) (lf 3277117) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688745) (lf 5167947789) (lf 62129722662957)) (node (node (lf 100615985488019) (lf 3252619) (lf 100615985488019) (lf 100615985488019)) (lf 135802505322663) (lf 712789) (lf 132507192107217)) (node (node (lf 11208532131) (lf 16912449560) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 69825498701855) (lf 8523833451)) (node (node (lf 6789194545579406164104) (lf 123158187999296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602263833815416992) (lf 108203214755541699262988326) (lf 3162371))) (node (node (node (lf 9961593105864873607174) (lf 3490121) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 909391) (lf 132507057823917)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (lf 3825541145) (lf 6376104027) (lf 974947)) (node (node (lf 55528357404677) (lf 15436316774) (lf 55528357404677) (lf 55528357404677)) (lf 69823216672799) (lf 1843297) (lf 14020088513050675347548)) (node (node (lf 129205167022243) (lf 15436636262) (lf 129205167022243) (lf 129205167022243)) (lf 125907840344261) (lf 7047274537) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 125358553464916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 44535120437257) (lf 128108474212521)) (node (node (lf 14026940557) (lf 3391845) (lf 14026940557) (lf 14026940557)) (lf 3691405331) (lf 8855378520966094717072) (lf 69826438291503)) (node (node (lf 10805829783) (lf 14227767303) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 68725718556749) (lf 958549)) (node (node (lf 56628540153895) (lf 116559775957036) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751483038) (lf 6778806307) (lf 14093884496544365527102))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 1794253) (lf 16040943787)) (node (node (lf 1286291) (lf 3309935) (lf 1286291) (lf 1286291)) (lf 1548453) (lf 120960574963908) (lf 62129856946257)) (node (node (lf 106113677910173) (lf 12885426200) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021021) (lf 139103053717709) (lf 17114783959)) (node (node (lf 8486322024707295297670) (lf 109963645616186) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691389089) (lf 130307766132963) (lf 141304358904033))) (node (node (node (lf 110512261177481) (lf 3408193) (lf 110512261177481) (lf 110512261177481)) (lf 62125695672361) (lf 15906513101) (lf 68726792429613)) (node (node (lf 819742003734659206) (lf 3449251) (lf 819742003734659206) (lf 819742003734659206)) (lf 9076626847213796245654) (lf 712729) (lf 132507057856689)) (node (node (lf 11476983971) (lf 12215091254) (lf 11476983971) (lf 11476983971)) (lf 69823350956091) (lf 123710025195735) (lf 17114833147)) (node (node (lf 8560118009301034123400) (lf 138551351017536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 811075) (lf 8781695141208057757862) (lf 3285391))) (node (node (node (lf 1302663) (lf 3293515) (lf 1302663) (lf 1302663)) (lf 97318390276241) (lf 1958095) (lf 139104127590605)) (node (node (lf 981886983952621714) (lf 3539327) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953526441) (lf 6376087635) (lf 1007667)) (node (node (lf 125905424130211) (lf 100066832859176) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117051) (lf 53332555735073) (lf 114852565098911132447113276)) (node (node (lf 1053944579064422562) (lf 17046683715) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 62129454227497) (lf 3293455)))) (node (node (node (node (lf 1089541) (lf 3375401) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 139652204838996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 110514274869385) (lf 1080992018976014504)) (node (node (lf 11879587985) (lf 3359079) (lf 11879587985) (lf 11879587985)) (lf 1532083) (lf 14698586323) (lf 132507192090855)) (node (node (lf 12819095707) (lf 15033491552) (lf 12819095707) (lf 12819095707)) (lf 68723839311917) (lf 123709890978005) (lf 2023543)) (node (node (lf 88859811120685952352403462) (lf 13087719478) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356260921) (lf 15772459235) (lf 141304358756543))) (node (node (node (lf 581639) (lf 3506487) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 138554572243056) (lf 16040452267) (lf 16040452267)) (lf 1925339) (lf 62129722712165)) (node (node (lf 1745029) (lf 3441009) (lf 1745029) (lf 1745029)) (lf 93696104730989123407855654) (lf 122609976631495) (lf 13577312605488510992464)) (node (node (lf 123705863938193) (lf 647192) (lf 123705863938193) (lf 123705863938193)) (lf 106115557073053) (lf 9298167940976811344076) (lf 16577650871)) (node (node (lf 31339370061861) (lf 125356808634426) (lf 31339370061861) (lf 31339370061861)) (lf 106115288670369) (lf 1062977070778040484) (lf 141304224686273))) (node (node (node (lf 1207006482650996740) (lf 3547567) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 62126769446953) (lf 13758931085) (lf 132507057873125)) (node (node (lf 1677910025) (lf 3219847) (lf 1677910025) (lf 1677910025)) (lf 35737953558569) (lf 5704851481) (lf 9445818464107209818288)) (node (node (lf 8338730055520019054755) (lf 1597596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956079) (lf 123710025162911) (lf 17114816747)) (node (node (lf 10994520702001000833058) (lf 14227767363) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1859779) (lf 1908841) (lf 3482023))) (node (node (node (lf 927837191354318982) (lf 3244369) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833297) (lf 62127843385361) (lf 9298240007368016167116)) (node (node (lf 14832345229) (lf 1278087) (lf 14832345229) (lf 14832345229)) (lf 94905178124558541550665770) (lf 14832853147) (lf 2023651)) (node (node (lf 11611218085) (lf 13892911144) (lf 11611218085) (lf 11611218085)) (lf 140200686117039) (lf 141302345490641) (lf 141304224653533)) (node (node (lf 33538393350181) (lf 131954818023496) (lf 33538393350181) (lf 33538393350181)) (lf 8412634141899923931268) (lf 7584161865) (lf 3490067))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 90673421184014633310388236) (lf 15033172047) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 98531217821735768159698950) (lf 128108608659657)) (node (node (lf 5435957257) (lf 3277149) (lf 5435957257) (lf 5435957257)) (lf 7084346957107568115856) (lf 114912724066449) (lf 62129856929895)) (node (node (lf 4228128799) (lf 12214255623) (lf 4228128799) (lf 4228128799)) (lf 138001528627387) (lf 16846119067) (lf 2056371)) (node (node (lf 15369347237) (lf 138549740404776) (lf 15369347237) (lf 15369347237)) (lf 140200551866543) (lf 1153045214564941984) (lf 1139548160517701820))) (node (node (node (lf 1122437) (lf 3522857) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 125359358771296) (lf 7449485359) (lf 7449485359)) (lf 1044949476249747592) (lf 7449960491)) (node (node (lf 5570224147) (lf 3359083) (lf 5570224147) (lf 5570224147)) (lf 12282388627) (lf 8043744303020015894674) (lf 140203773485287)) (node (node (lf 1318945) (lf 16912449543) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 139103053766813) (lf 8523800679)) (node (node (lf 127005875314855) (lf 123157516910646) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238511067168) (lf 8634112179769926238370) (lf 9445881521099733975230))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (lf 26941189365801) (lf 7315529805) (lf 68726792478765)) (node (node (lf 30238650343447) (lf 3391859) (lf 30238650343447) (lf 30238650343447)) (lf 105015777091735) (lf 1108003719927611542) (lf 13577312604388730732592)) (node (node (lf 2885984291) (lf 15301640216) (lf 2885984291) (lf 2885984291)) (lf 16980091037) (lf 1826911) (lf 8389615723)) (node (node (lf 89464347826477860678565896) (lf 13893107776) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933595545760) (lf 61029942616103) (lf 1157564759124213952))) (node (node (node (lf 918828891648401540) (lf 3211591) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524526761) (lf 663631) (lf 139104127639725)) (node (node (lf 102815008792731) (lf 3473789) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 598041) (lf 958563)) (node (node (lf 24741763391493) (lf 14362574934) (lf 24741763391493) (lf 24741763391493)) (lf 69823216705583) (lf 8265145767599913156766) (lf 9372081034554964132026)) (node (node (lf 102815948431523) (lf 15301640259) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021381) (lf 7584161895) (lf 3227913)))) (node (node (node (node (lf 1597573) (lf 3326241) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 16913129596) (lf 130304007577765) (lf 130304007577765)) (lf 8486466157489704943750) (lf 128108608430249)) (node (node (lf 9731940489) (lf 3342687) (lf 9731940489) (lf 9731940489)) (lf 1466419) (lf 123709085524113) (lf 62129856897071)) (node (node (lf 6375596055) (lf 1597575) (lf 6375596055) (lf 6375596055)) (lf 9224227824150619963546) (lf 68725718605909) (lf 1126035161941164210)) (node (node (lf 1368103) (lf 13087637548) (lf 1368103) (lf 1368103)) (lf 7084410014100092207262) (lf 1859683) (lf 14093884496544902529118))) (node (node (node (lf 13221601413) (lf 3457325) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 126459138850916) (lf 7449600047) (lf 7449600047)) (lf 745539) (lf 16846266603)) (node (node (lf 1728659) (lf 3211631) (lf 1728659) (lf 1728659)) (lf 12685041829) (lf 6241820741) (lf 9372022478413690945710)) (node (node (lf 53330676293657) (lf 11543085080) (lf 53330676293657) (lf 53330676293657)) (lf 16980091067) (lf 139103322218701) (lf 7986798647)) (node (node (lf 6715398561535624495238) (lf 139650191573046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421857) (lf 107598382910851810972958756) (lf 141304359002353))) (node (node (node (lf 40134926082057) (lf 3326269) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446959) (lf 7315628109) (lf 68727060930637)) (node (node (lf 118208171532435) (lf 3375481) (lf 118208171532435) (lf 118208171532435)) (lf 7010591510958326464662) (lf 5839167513) (lf 132507192107185)) (node (node (lf 11476967587) (lf 17046683672) (lf 11476967587) (lf 11476967587)) (lf 35738356244535) (lf 69825364451415) (lf 8523833435)) (node (node (lf 8560118009301034123428) (lf 125357211287616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 565315) (lf 108203214782563847118569510) (lf 3195139))) (node (node (node (lf 1187975) (lf 3195211) (lf 1187975) (lf 1187975)) (lf 132503030849705) (lf 1712335) (lf 139104396091597)) (node (node (lf 102815008776339) (lf 3408255) (lf 102815008776339) (lf 102815008776339)) (lf 12953526455) (lf 6241869907) (lf 974899)) (node (node (lf 10773096719422698307588) (lf 16107405424) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115691405495) (lf 6510338141) (lf 14020088513050675347516)) (node (node (lf 837765199746654370) (lf 16107724912) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 57731273269289) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 126458065109076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436416009) (lf 132506789159081)) (node (node (lf 10805715081) (lf 3424613) (lf 10805715081) (lf 10805715081)) (lf 3959840803) (lf 5704933395) (lf 110620845065368920025317422)) (node (node (lf 12819112095) (lf 14228185172) (lf 12819112095) (lf 12819112095)) (lf 35738222026797) (lf 12839366271999406669900) (lf 8389566565)) (node (node (lf 56628540137507) (lf 117659287601196) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588483047582) (lf 7181492323) (lf 14093884494345342271550))) (node (node (node (lf 73735) (lf 3408183) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (lf 1925325) (lf 15772442795)) (node (node (lf 1745043) (lf 3342703) (lf 1745043) (lf 1745043)) (lf 103366442500260) (lf 1761367) (lf 62129856946225)) (node (node (lf 123705863954589) (lf 548888) (lf 123705863954589) (lf 123705863954589)) (lf 12953559213) (lf 121510330736797) (lf 17114783927)) (node (node (lf 1384489) (lf 13893058618) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 130307766132901) (lf 141304358904001))) (node (node (node (lf 756683911430455428) (lf 3440961) (lf 756683911430455428) (lf 756683911430455428)) (lf 62126769446957) (lf 14027432077) (lf 59930162339885)) (node (node (lf 963857191810515078) (lf 3473785) (lf 963857191810515078) (lf 963857191810515078)) (lf 9076653869361651826838) (lf 794709) (lf 9445818464107210014928)) (node (node (lf 15235080355) (lf 12483526714) (lf 15235080355) (lf 15235080355)) (lf 35738356211759) (lf 140202833862875) (lf 16980599019)) (node (node (lf 8560118009301034107016) (lf 139650862661696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1614019) (lf 9076843046387410583718) (lf 3293443))) (node (node (node (lf 1433735) (lf 3342667) (lf 1433735) (lf 1433735)) (lf 132503030833321) (lf 1712209) (lf 139104127590573)) (node (node (lf 10805813403) (lf 196615) (lf 10805813403) (lf 10805813403)) (lf 105565532897448) (lf 14967087323) (lf 811059)) (node (node (lf 11611185315) (lf 105564391079976) (lf 11611185315) (lf 11611185315)) (lf 106115691372719) (lf 123710025212113) (lf 14020088509751603462204)) (node (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (lf 125907840311429) (lf 7047258185) (lf 3326223)))) (node (node (node (node (lf 2483101701) (lf 3408169) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 125358687682646) (lf 1433647) (lf 1433647)) (lf 1044949476249747652) (lf 1925227)) (node (node (lf 14027202705) (lf 3408231) (lf 14027202705) (lf 14027202705)) (lf 1466531) (lf 14295916691) (lf 140203907735787)) (node (node (lf 14966579355) (lf 15301640199) (lf 14966579355) (lf 14966579355)) (lf 1423172670715281452) (lf 139103322218715) (lf 1040503)) (node (node (lf 100616656707747) (lf 109963377180726) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260913) (lf 15369789603) (lf 140204578824415))) (node (node (node (lf 1122439) (lf 3522871) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 139654083887216) (lf 12819226791) (lf 12819226791)) (lf 1053962173398220994) (lf 68727060930667)) (node (node (lf 116558702723204) (lf 3457393) (lf 116558702723204) (lf 116558702723204)) (lf 93696104730989123407855638) (lf 122609976533143) (lf 13577312605488510992432)) (node (node (lf 123708011454621) (lf 1695768) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472877) (lf 8265136760400524181660) (lf 974905)) (node (node (lf 89464347826477860678582308) (lf 126456320278586) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197695665) (lf 1044961022799544484) (lf 141304224555201))) (node (node (node (lf 95118293082253) (lf 3178821) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 15906611405) (lf 139104396091627)) (node (node (lf 2214797321) (lf 3375485) (lf 2214797321) (lf 2214797321)) (lf 4362543159) (lf 696345) (lf 9445818464106941382832)) (node (node (lf 1351717) (lf 13423050824) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 140202833862815) (lf 17114816731)) (node (node (lf 10994736874783114616866) (lf 14228676692) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 62129454243941) (lf 3547567))) (node (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 62128917192721) (lf 8855504637150434525356)) (node (node (lf 8117414157133615939724) (lf 11274616839) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 94905178124558541550665754) (lf 14967070931) (lf 2023635)) (node (node (lf 125905692598437) (lf 116559507521576) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117023) (lf 123710025113761) (lf 139104127525053)) (node (node (lf 59926672416805) (lf 138551887888456) (lf 59926672416805) (lf 59926672416805)) (lf 8412670172895966150788) (lf 7584161833) (lf 3277079))))) (node (node (node (node (node (lf 1106053) (lf 3178785) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 15302516836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 127008023060679) (lf 128108608659625)) (node (node (lf 3288604689) (lf 3211615) (lf 3288604689) (lf 3288604689)) (lf 8855234388183685070992) (lf 132506252353741) (lf 69826572574827)) (node (node (lf 6375612447) (lf 12214919222) (lf 6375612447) (lf 6375612447)) (lf 7010609527555859234970) (lf 9224371956933029675162) (lf 1859795)) (node (node (lf 125905692565637) (lf 139649252048936) (lf 125905692565637) (lf 125905692565637)) (lf 140200551866527) (lf 9445746397716005126304) (lf 1153060608667254972))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 126458870415456) (lf 7449468971) (lf 7449468971)) (lf 1044949476249731208) (lf 109412288176133265261609002)) (node (node (lf 10109185075051814371347) (lf 3391851) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 12550824099) (lf 1744981) (lf 140203773452463)) (node (node (lf 35736342749209) (lf 16912539772) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472891) (lf 123709890928845) (lf 8523800663)) (node (node (lf 100617059360931) (lf 125356540198966) (lf 100617059360931) (lf 100617059360931)) (lf 11806208974138999439392) (lf 1876069) (lf 9445881521099197104318))) (node (node (node (lf 22541666164741) (lf 3195197) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622125) (lf 5436448781) (lf 68727060930661)) (node (node (lf 47832447000599) (lf 3424627) (lf 47832447000599) (lf 47832447000599)) (lf 135802505339063) (lf 1108007568553853078) (lf 132507192107241)) (node (node (lf 2886000675) (lf 15435874328) (lf 2886000675) (lf 2886000675)) (lf 139100905906333) (lf 69825498701915) (lf 8389615707)) (node (node (lf 97318121824393) (lf 116561118134336) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595480224) (lf 108203214782563847118798918) (lf 1157564758318907584))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (lf 106114751783085) (lf 647239) (lf 139104396091621)) (node (node (lf 120407194837147) (lf 3539325) (lf 120407194837147) (lf 120407194837147)) (lf 4362543145) (lf 12691792315561036808216) (lf 958515)) (node (node (lf 55528357437477) (lf 15033663584) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 9371954918371161129118) (lf 2072701)) (node (node (lf 129204227498147) (lf 15302418532) (lf 129204227498147) (lf 129204227498147)) (lf 97926090784102505085681668) (lf 62129454243881) (lf 3326217)))) (node (node (node (node (lf 1204359) (lf 3391779) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 117661971955796) (lf 130304812916909) (lf 130304812916909)) (lf 1646665) (lf 132506789388489)) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (lf 3959873587) (lf 132505178546321) (lf 69826572574767)) (node (node (lf 6375858207) (lf 13422878792) (lf 6375858207) (lf 6375858207)) (lf 9224218816401005428890) (lf 68725987057749) (lf 1024117)) (node (node (lf 30239321546787) (lf 11543371820) (lf 30239321546787) (lf 30239321546787)) (lf 9371810785588751548590) (lf 6913040483) (lf 14093884496544902529086))) (node (node (node (lf 1351813) (lf 3522861) (lf 1351813) (lf 1351813)) (node (lf 11879702699) (lf 131956697071716) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063703106) (lf 15906726059)) (node (node (lf 10403111059) (lf 3260783) (lf 10403111059) (lf 10403111059)) (lf 1548473) (lf 14295916741) (lf 1974385)) (node (node (lf 53330676293649) (lf 12214255640) (lf 53330676293649) (lf 53330676293649)) (lf 103916399599773) (lf 123709890863261) (lf 7986667575)) (node (node (lf 8486285992611741450374) (lf 105565599039546) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744829) (lf 107598678058756990325784612) (lf 141304359002337))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416605737) (lf 14027432133) (lf 68727060930605)) (node (node (lf 118209782145171) (lf 3408249) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651925158) (lf 794711) (lf 132507192074417)) (node (node (lf 12013838499) (lf 11275567144) (lf 12013838499) (lf 12013838499)) (lf 35738356244527) (lf 69825364418591) (lf 8523833403)) (node (node (lf 8560081976655523119240) (lf 126456722931776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 581699) (lf 9076870068535266394310) (lf 3227907))) (node (node (node (lf 1302673) (lf 3244363) (lf 1302673) (lf 1302673)) (lf 132504104607919) (lf 1695943) (lf 139104396091565)) (node (node (lf 120409073868947) (lf 3441023) (lf 120409073868947) (lf 120409073868947)) (lf 12416639145) (lf 8255152219) (lf 1007715)) (node (node (lf 95119098552483) (lf 16912711804) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 53332689952801) (lf 14020088513050675216444)) (node (node (lf 1053937981860438178) (lf 16912449603) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111478853765) (lf 7584161893) (lf 3244303)))) (node (node (node (node (lf 1597603) (lf 3309863) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 131955623329876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 99135754491495030974873608) (lf 1049465172316979368)) (node (node (lf 11879456905) (lf 3457381) (lf 11879456905) (lf 11879456905)) (lf 3959840787) (lf 6107586579) (lf 110621361578709332567638062)) (node (node (lf 14966595743) (lf 14362402902) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 12839492372788973043788) (lf 8389566549)) (node (node (lf 56628540203047) (lf 105565330604086) (lf 56628540203047) (lf 56628540203047)) (lf 9371806279240076607646) (lf 6913024035) (lf 141304358985967))) (node (node (node (lf 188423) (lf 3424567) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 138553901154406) (lf 11745452199) (lf 11745452199)) (lf 1794243) (lf 9224444023324234498218)) (node (node (lf 1286277) (lf 3375473) (lf 1286277) (lf 1286277)) (lf 1499191) (lf 5839052823) (lf 62129856913457)) (node (node (lf 123708011454623) (lf 1597464) (lf 123708011454623) (lf 123708011454623)) (lf 12953559197) (lf 139103053717661) (lf 16577781975)) (node (node (lf 57727649128487) (lf 116560715481146) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744817) (lf 130307497435301) (lf 141304358772929))) (node (node (node (lf 900799099506311300) (lf 3473729) (lf 900799099506311300) (lf 900799099506311300)) (lf 62125695672337) (lf 14832738501) (lf 68726792233005)) (node (node (lf 18143619768329) (lf 3539321) (lf 18143619768329) (lf 18143619768329)) (lf 9076653868811560468630) (lf 6510256153) (lf 9445818464107210014896)) (node (node (lf 12013887651) (lf 12886179904) (lf 12013887651) (lf 12013887651)) (lf 35738356211743) (lf 123710025195679) (lf 16980599003)) (node (node (lf 1400875) (lf 13422362691) (lf 1400875) (lf 1400875)) (lf 1630403) (lf 9076870068535266164902) (lf 3326211))) (node (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (lf 106114751766673) (lf 62128917192781) (lf 130307497500845)) (node (node (lf 14832345243) (lf 1105944) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 14832853203) (lf 111830139851395718072385586)) (node (node (lf 125905692565667) (lf 13087604776) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372703) (lf 141302345490653) (lf 139105067180253)) (node (node (lf 59926672416811) (lf 117661166649416) (lf 59926672416811) (lf 59926672416811)) (lf 125908377182341) (lf 7047258153) (lf 3358995)))) (node (node (node (node (lf 4630585349) (lf 3424553) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 131955757547606) (lf 3288719403) (lf 3288719403)) (lf 936859236700815496) (lf 7449976939)) (node (node (lf 7674638256168252833928) (lf 3424615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466515) (lf 14698602707) (lf 140203907735783)) (node (node (lf 12819095703) (lf 15301927012) (lf 12819095703) (lf 12819095703)) (lf 1423205656064114732) (lf 123709890977949) (lf 974951)) (node (node (lf 127004935774371) (lf 13893025846) (lf 127004935774371) (lf 127004935774371)) (lf 35738356228145) (lf 15772475619) (lf 140203773386943))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 139654889193596) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 62129722712109)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (lf 93696104703966975552176150) (lf 1108007568553951430) (lf 111225344864161882050265136)) (node (node (lf 123708011454609) (lf 14227767320) (lf 123708011454609) (lf 123708011454609)) (lf 139101174472861) (lf 9298167940976811344028) (lf 1693418338862825528)) (node (node (lf 89464347790445215167578120) (lf 138550948364346) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197695649) (lf 1062975421309026468) (lf 141303419248833))) (node (node (node (lf 95118293049477) (lf 3195205) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446929) (lf 14832738445) (lf 132507057873069)) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 794697) (lf 9445818463007429755056)) (node (node (lf 24741763391523) (lf 1278031) (lf 24741763391523) (lf 24741763391523)) (lf 34638576148527) (lf 140202699612375) (lf 17114816699)) (node (node (lf 10994736881380318601250) (lf 14362894422) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 55531042054213) (lf 7047274597) (lf 3383707))) (node (node (node (lf 5435957261) (lf 3277145) (lf 5435957261) (lf 5435957261)) (lf 132504104607913) (lf 101553310987325458780586000) (lf 9298240007368015970476)) (node (node (lf 1302559) (lf 11275395112) (lf 1302559) (lf 1302559)) (lf 94905178124558541550600218) (lf 16846151899) (lf 2023603)) (node (node (lf 11342749829) (lf 125355600674856) (lf 11342749829) (lf 11342749829)) (lf 105015911309487) (lf 141302345490593) (lf 1153060609606910172)) (node (node (lf 59927477755949) (lf 139651399532616) (lf 59927477755949) (lf 59927477755949)) (lf 1630279) (lf 62129453998121) (lf 3162395))))) (node (node (node (node (node (lf 1204357) (lf 3244321) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 16107823216) (lf 97318390292645) (lf 97318390292645)) (lf 7896134315035445444742) (lf 132506789404873)) (node (node (lf 5436088337) (lf 3277151) (lf 5436088337) (lf 5436088337)) (lf 8855301943827497320592) (lf 132505178579089) (lf 62129856929839)) (node (node (lf 2080595991) (lf 12483354682) (lf 2080595991) (lf 2080595991)) (lf 9224227824150620029098) (lf 1810525) (lf 1859763)) (node (node (lf 15369281669) (lf 100067101294636) (lf 15369281669) (lf 15369281669)) (lf 140200551833775) (lf 1153045214564843680) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3260715) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 131956428636256) (lf 4228243495) (lf 4228243495)) (lf 745549) (lf 16040960235)) (node (node (lf 1237139) (lf 3441003) (lf 1237139) (lf 1237139)) (lf 12550824083) (lf 5704933445) (lf 8855513644349823500462)) (node (node (lf 53330676293663) (lf 1277976) (lf 53330676293663) (lf 53330676293663)) (lf 12685107373) (lf 139103322218709) (lf 8523800631)) (node (node (lf 127005875298467) (lf 131953610063926) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421881) (lf 107598678076773038304280644) (lf 9445881518900173848766))) (node (node (node (lf 40134925950981) (lf 3244349) (lf 40134925950981) (lf 40134925950981)) (lf 35737416622121) (lf 6241755205) (lf 62129722662989)) (node (node (lf 84023517438318590189256710) (lf 3539315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015642742935) (lf 9076798001593970114710) (lf 141303419363565)) (node (node (lf 87650737709102135901454371) (lf 16107044888) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401632412) (lf 69825498701911) (lf 8389615675)) (node (node (lf 128105521225897) (lf 117660629778496) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933327044768) (lf 108203214782563847118798886) (lf 1157563658807279808))) (node (node (node (lf 385055) (lf 3342663) (lf 385055) (lf 385055)) (lf 132503030849709) (lf 778319) (lf 132507057823949)) (node (node (lf 102814874558611) (lf 3359103) (lf 102814874558611) (lf 102814874558611)) (lf 4362543129) (lf 1794139) (lf 1007735)) (node (node (lf 55528088969221) (lf 15302099044) (lf 55528088969221) (lf 55528088969221)) (lf 69823216672815) (lf 9371950412022486253726) (lf 68727731888189)) (node (node (lf 129205167038635) (lf 15435874371) (lf 129205167038635) (lf 129205167038635)) (lf 117111747322053) (lf 7047274569) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 123159530176596) (lf 130303739076749) (lf 130303739076749)) (lf 5436416069) (lf 132506789388457)) (node (node (lf 11879456909) (lf 3375461) (lf 11879456909) (lf 11879456909)) (lf 3691405347) (lf 132506252353681) (lf 69826438324271)) (node (node (lf 10805829787) (lf 1695879) (lf 10805829787) (lf 10805829787)) (lf 9224227823600260169882) (lf 68725987057741) (lf 958565)) (node (node (lf 30239724216359) (lf 13892943916) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548574) (lf 7181475939) (lf 14093884496544902398014))) (node (node (node (lf 1613957) (lf 3178801) (lf 1613957) (lf 1613957)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 1679555) (lf 16846282987)) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (lf 1515685) (lf 14832804037) (lf 62129856946281)) (node (node (lf 10625756950164884619280) (lf 12482723864) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 139100906021037) (lf 139103322218653) (lf 17114783975)) (node (node (lf 8486322024707362447494) (lf 13087752250) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691389105) (lf 107598678076773038304034852) (lf 141304359002305))) (node (node (node (lf 110512261111941) (lf 3375425) (lf 110512261111941) (lf 110512261111941)) (lf 26941055115281) (lf 14832771277) (lf 68726792429645)) (node (node (lf 118209782210711) (lf 3424633) (lf 118209782210711) (lf 118209782210711)) (lf 9076653869361651925142) (lf 712777) (lf 132507057856721)) (node (node (lf 15235063971) (lf 11544002604) (lf 15235063971) (lf 15235063971)) (lf 35738356244511) (lf 105784551419033653416149022) (lf 8255266875)) (node (node (lf 8560118005452542083208) (lf 131954281152576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 680003) (lf 9076870068535266394278) (lf 3252619))) (node (node (node (lf 1433745) (lf 3260747) (lf 1433745) (lf 1433745)) (lf 106114751766697) (lf 1827023) (lf 132507057627309)) (node (node (lf 981871590655615122) (lf 3473791) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719529) (lf 6241869851) (lf 1007699)) (node (node (lf 11342749859) (lf 17046929534) (lf 11342749859) (lf 11342749859)) (lf 106115691405471) (lf 6510321697) (lf 14020088513050138345532)) (node (node (lf 1053944579064430763) (lf 16913031292) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907571875973) (lf 62129454227529) (lf 3260687)))) (node (node (node (node (lf 873787397950718084) (lf 3326247) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8707709974640019669132) (lf 138552693194836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 114912455614661) (lf 1080992019110232232)) (node (node (lf 14026940553) (lf 3539301) (lf 14026940553) (lf 14026940553)) (lf 1499315) (lf 14430150867) (lf 110621361574202983892762670)) (node (node (lf 10671579287) (lf 15033171975) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 12839492374438441812044) (lf 7852564565)) (node (node (lf 88859811084653856798556166) (lf 12214362166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1581121) (lf 15504023779) (lf 141304358887615))) (node (node (node (lf 319495) (lf 3473719) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 139653412798566) (lf 12819226795) (lf 12819226795)) (lf 1925315) (lf 1941613)) (node (node (lf 1745053) (lf 3408241) (lf 1745053) (lf 1745053)) (lf 93694038668630720082395158) (lf 52232641372183) (lf 62129722695729)) (node (node (lf 106113677893777) (lf 13422362648) (lf 106113677893777) (lf 106113677893777)) (lf 16980123837) (lf 139103053652125) (lf 16577781943)) (node (node (lf 57728185999399) (lf 117660227125306) (lf 57728185999399) (lf 57728185999399)) (lf 106115557171377) (lf 1062977070778040516) (lf 141304224686305))) (node (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (lf 35737416572945) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 2214797335) (lf 3187075) (lf 2214797335) (lf 2214797335)) (lf 1515577) (lf 696393) (lf 8892402629997261095088)) (node (node (lf 15235113123) (lf 1278019) (lf 15235113123) (lf 15235113123)) (lf 69823350956087) (lf 140202833862871) (lf 16980598971)) (node (node (lf 58827831877675) (lf 13423370312) (lf 58827831877675) (lf 58827831877675)) (lf 1728707) (lf 9076870067985174806694) (lf 3350935))) (node (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 62128917192777) (lf 139104127393965)) (node (node (lf 10805813389) (lf 1277959) (lf 10805813389) (lf 10805813389)) (lf 34638710399019) (lf 16846135515) (lf 2056439)) (node (node (lf 15369281699) (lf 109962437656616) (lf 15369281699) (lf 15369281699)) (lf 140200686117047) (lf 123710025212065) (lf 139105067180221)) (node (node (lf 59926403964965) (lf 125357748158536) (lf 59926403964965) (lf 59926403964965)) (lf 7822338331541218279556) (lf 57731139051561) (lf 3424531)))) (node (node (node (node (lf 4630618117) (lf 3457321) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 138552827412566) (lf 3288719399) (lf 3288719399)) (lf 8560226109437932765320) (lf 7315742763)) (node (node (lf 1204243) (lf 3457383) (lf 1204243) (lf 1204243)) (lf 12550856883) (lf 14430134419) (lf 132507192058031)) (node (node (lf 14966579351) (lf 15436144742) (lf 14966579351) (lf 14966579351)) (lf 12953559227) (lf 139103053766869) (lf 974935)) (node (node (lf 100617059377319) (lf 116560447045686) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238779568176) (lf 15504007331) (lf 9445881521099734106334))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 5436448837) (lf 68726792478821)) (node (node (lf 17044108140563) (lf 3539313) (lf 17044108140563) (lf 17044108140563)) (lf 93696104730989123407757334) (lf 999917328870719638) (lf 13577312605488510795824)) (node (node (lf 1335331) (lf 14362001432) (lf 1335331) (lf 1335331)) (lf 12684992669) (lf 9298167940976811278492) (lf 2056315)) (node (node (lf 89464347826474012186542088) (lf 13087801408) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7121298999747529801888) (lf 1062977070777794724) (lf 1157564759124345056))) (node (node (node (lf 112711552966797) (lf 3227973) (lf 112711552966797) (lf 112711552966797)) (lf 91880723694654925561987088) (lf 15906480269) (lf 139104127639781)) (node (node (lf 32437673615379) (lf 3416479) (lf 32437673615379) (lf 32437673615379)) (lf 3825655849) (lf 6510157849) (lf 974965)) (node (node (lf 55528088969251) (lf 1695900) (lf 55528088969251) (lf 55528088969251)) (lf 34638576148511) (lf 140202699612319) (lf 16846250171)) (node (node (lf 96218878664867) (lf 15033172035) (lf 96218878664867) (lf 96218878664867)) (lf 55530236715013) (lf 57731273498697) (lf 3178761))) (node (node (node (lf 2214731785) (lf 3178845) (lf 2214731785) (lf 2214731785)) (lf 132503030800529) (lf 123709085556937) (lf 9298226494919463764140)) (node (node (lf 2214846491) (lf 11543085063) (lf 2214846491) (lf 2214846491)) (lf 94905178124557991190806554) (lf 14967070875) (lf 2056419)) (node (node (lf 15369314469) (lf 126455112319016) (lf 15369314469) (lf 15369314469)) (lf 105015911309471) (lf 1153045214564942032) (lf 1153060609606910140)) (node (node (lf 59927477723173) (lf 14227767375) (lf 59927477723173) (lf 59927477723173)) (lf 56630687899719) (lf 7047028777) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2459767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4621687d110dd2eae02f821886bb063c1ae82b896e31c045b84a5b8dfe166452d877c97530fbc2dd4ba7971606040e785b90b76115c01383f6974b165c39a84050c06174a5d1c72b03220ae25d0c2530c9a2e725cfc60503952e763a3834b0ed629dc1cf4b9b806a00dc15e4b998b521bb43b54b038e262c0a5cbc5e1032206ea597c307060a1d8408b80ee948f291c3bf8455165d2e560958ab90ed52e4e05484f901dd2e4618f829905652e3e526876a952706040e74a7b822a026403c4a5d92b223e453d870f0e22259c4b08a9314ba29ec38889610e1e259c550c3eb16d1297653d871112c21c3c4b3895911f2297455085bc94bb29ec38889610e1e259c386896d12be256432f8671087629745bf4abb866e2aea5c6c59707d6180c2dd4b8b83020fd42dd4a7b94f62da64ad84e3124d29ee5b48b6314f52e1633586d296fb196c3694a7b92ca17644af895914f62e0c4b184050e6a2e144b5848908362e1c5be843b17131a642ce85cc96fb0f9c5be4b878aa2127425e4b858e6a10142ec85ed12ce2df424b8a8f07d612c42b9841a970713444934b8186ae0e7a5bfc499096129ee4b285d912be256447c89690bc617744b58967091229ec4b1840b0992106c1f5896094f725942f1896b0bba259c2ec895f12b229ec5bec96116f7136c4934b799062236a135c26b00f129ee24b83eb096229ec5bbc65916eb16642db4b738cca294a5b4cb6916c62592585c75116152da65b4873c897712ec20e4b7187ce12c25b7c28104da01e25b6c48d00f12da65b3896f0e321c7438f896912c6155c5b4892696d7135c4ad4b6989c6136c4ad8961080a2a3a5b3c71b0e792d9604c823300f12d8e270892696c31c3c2c685a896bf1d043b54b2d8c4e1aa411f8239060d291e3c287810cb619ac59647938e4e0d5c34485e5148d188630e86210b4d1e463c986e70f212d763a682f896b71bac378878e96b328543db8a0e96af1a8413586da966f09bc59b4b558e4e0d8415d4ae18f6e2b825a0cb4100f2038c1bf8308968307845a04b5387d616da5a8c739059d2aee3d78aba969f10142634b4d866a249a5a5c52f124d2d2649e8b47816e249a5a2c59b0b712d0e435842c96830df41834b3f8e660b3a59ec383070a01e259dc5570e621e8a59cc36113a52cde0b681c8966b1c04260436f83c60c321b6c36d06dd2cce2a3878e9663043c591c309061a044c59148e784c601e23eec7dd11ce1e3a23fc47f0b112cbe3a98b2d8eaa10ea595c535067a1e0255fc96512da25bc4a787ad157d2ca655988da964f0de41bd8078964b078c1094b23846e01e2590c4970e62130a58fc5970b6d2c760c18b1b8ce616e258cc173161d2c5e31b86d6962b19942dc4b1388ae11543be4b118e3a1c7c4a28405127d2c3e1a082b2961b1d443be4b0b8d3a1e82584c8950e7a1f64469430f8eba0c3a583c4050e6a130a582ca6707492c0e3a086510ed52c0642b83a495ff1d1c3b64abf8ea22afa57ec2cf15f71bdc184482b840a20ac3b54af9917a238a57bc3eb0b752bd62c685dd0b592bce1bb87330f412bc600b83d307aa10821b7c36f00f1292e525837305a71bf41694aef8462044c03c4a4b86e60b2a415c8e3117a20aa448ca4b11212bb6134807895d722dc574c8df11212b9e0b782b295cb0dc41844ae385360aca570c66d0efd2b7e38785ed0e7a2a1653383a290af215c542873c95bb10142e947ff91b21ffa56dc26f02f20bc40e44ad98ce61dfa412c8d910492b5e38785dd0e79276e4ed801695ab12242114ad38bc61cf2568c913140201e24d7c4890b11224e4688892920f26bc4838016959f1eb44e44827915e209a566c27d0db52b2e41888189593046c0774ac786c21e3a562c68b0d062b0e034842d0fd623644354ac1859a0b4408e80d2957f1dfc3c0866314b92af629a878095771d443bf4ab994ee0e9255bc49709852ad646e88b695472acc45a4a9381662a8a44eca9311cd20ee468889c8fb71f6c41d4ab391d2239a558c2e307452abe44e8aad91a223b2555c7570e152aa646888ce954f165c30285ce94e729cc38889f2954b045c05680d0954705dc0c380169543166c05980b9002d2a7e2a1878a953b125c2604a9b91da20d6468883495330a5c0d182cd0ba617542ce823f0d512a5e37186df152b06442e34a9391d2213a548c66904f2086404886dc951f125c25e48c191821bd2546c93709a227d2545c72b0b8e1bcc15e4a8980b608623f9c8670faf01a43eb87f2950f1c3439e4a858fb62352541c2f90ed607d41cf4a818cd2060c2dc4a7f8086027253ec219042a052c0f84a7b8a32149421d4a79874229de42888dd91be237253ac48f0b0929ce05b895a94e320c44654a6f85e20f0244cc8e9113129b615c884f106323a44184a6b802e06b405382d094d3001c008818894cf233c532c8d110a5298e00180690f9623643f547cf80061f363e787cc94c322f444a4a5f8fb6215a52ec51f0a6210ea52dc51b0a5610ea52cc06d00de0e2a52bc003085a1f34464886c94ab13244f94a53866e1dfa528c7470ed51f5600187d70fa9293e3b5873d149b2374525c8df119909860348261105f1fa446b882e949304e40998078886f10dc00b4a4783220b642e386f3057129160ca868b0b8d290e26684e1127d290626684dd13ea283451fc3eb0961) (ReplayFast.packedGroup 6 0x11b4205440788da101a204c46d0811100e2328402880311942004403879a100a200c3cd080110ee485843a802b005421d400b801610ea009c0130875005e4f58016918f278400b48c593de005a461c935002d22f64cc8016917726fc00b48af93ba005a456c9e9002d229e4ac8016914b279400b48a392ea005a444c98b002d21364eb8016886b10d400b43d587aa005a1ebc3d7002d10be217801687a70f4c00b43d987b2005a425c84d109520a64268828902f213440b480b909a202a401c84d10051f9642687e4885b22242164069911201a2001c889000521864448860911b22bc45648139192204a407c8c9101d2196464886490bb23645a147cb91b21f2a42cc8d910b9211646c88448fd3235c3f447fd91ae1ff2411c859104520b642c882c901b234440647f191a21fc23fcc8df0ff11fd646f87f4828f237c0a3483f91be20fa3f6c88d0fd921a64468868913f22f445d4871917a227a3fbc8e90fed029647480a48deb231c37a480d918a1bd23fcc8c30de9189645386248fef228c31247f5914a1892216c8710859051e4068146814b1fd405247f18fee02923f6c7f9014901a63f880688fd31fa403447d38fda01a2001c7d300052a661768a988a9b302c2a64be5981a304a535c01314d52e9e01a8be49743002c5d34b41853e2d0255fc959157d2cb63868c4090d711a44354a4787a6291a238c47116592cc618c8ba080ef01dc5984a4189a62902616c70d181117be38b85ee94b70f6452d4afd853e2bf256bc71d15ad29163958a44981709dc6164bfb8c262fea602c72f18152d862ee8b6096ab0a345aa4af58e1e2bd20ccc0370331065e01b81968d2b11a434a469388d21a4a34bc4690d2d153e233854e87cb0f2c1f2404d80660132201c0390805100601c840088fb118c23e40c7806a031a5b2c47118092c661c08c6894f711c45b2446f88de29ea248c29b16310fde1e983f680a700ec029405580760152235c46b0921034e01e80d281a300f406841af807e06ba0d6c03f03591a9e23886a6835700fc0d541b1807e06c22b2c46f0ac9128e1eb84a287f30f4c1fc46a988e21aa22d1c3d90b45159e23785668ac711bc2b1440b87aa102a203c3d5080d1aae23886aa88130f542044c01847230025c9c0f517252a9601e8aa498e71a24638c58d0b8d31be3da8c6d8aae160a635c735080a17323f7c7ef00d130b63d98c2c98d31ccc3ae87a88f971f2c0014aad907e237c47548cf919e2ab43c64c67832206fa632c5f50bf628b2631c6b90d861a1412d8ac298c30794109484390b2210a62fca71057120f6474883c95df02645774c5d8b36056262dc6ff0b9d316606682ce8fbb150c3ee4c578aae12242bf48c191d2230262ac27904ce01e2629c1e3060d20063af83068f9b07940ac438f81c2000c3e68800871b0e3c03a838c90d710b4349886b11b222aa628cab31195313e26484db127d313639c80cf059d312e38187a29893116c22e8214988f17ec5b34c45853e1d7c0f3830698871a6c3d04c418e8230fe5b38a4d0ed1113e227845b0db130ae33485be8a9b0c8c61f8c2a8a9715342a58ac2987f1d741b8832304da1ecc5b780e3060a0c2437e82a518021e8261ec7b30d3a1b52402c0690fd2235c4024c3b8e6a2a9a61cc66902f616fa262c6a30f4112fe25f86fb098930de3a0876c986b1cd420284c48fdf22bc3f7430b8f521a9403c430586161c0c1824c338c6e1da24d5c71b135530c626984db128130be27b84f90611308633786d89827304c61043fb87a60fea616c32118570dc41e24c298c0e1a7436d4c278d36197436c4c25964e01e413283c4966b2cd43d14c238316072a610c6db0dba116c313843a983f1a043c64c1d89ea13cc25e4c1b83462e944a14bb98e362ee260cc455089e106a60bc681153d30561ba837300f1304e1e983d508352bb613d8aec98231ccc3d287a308e21c0c31782cd03461a9a607c387071201e23d3c48b0b0d1e963d386f70f493036238846b0db5301e4a28c07126d302e0d086a50b9d30262fd873c8a8318342db453d8a8210c429e4a93809e2a4a603c1a317492fce2cb8bf2980b165c2cc86aa98071ce43854c018c6207b25ffc16d03c608425fec1e302b12fee13f8bf980a207425fbc7410f1d1f2646b87c90005217e464885e97eb233c46888b88fc723243f14bf38e5e1a742e64bbd8e5e167c385487390e610b25cbc58d0bc22e5c5de85a897e318dc3c14bef8df612c25f6c31514a12fae37b82cc97d322542d44be786520aca5f2c0c30182298a5cec31517392eee1ee8bba97c71dac5f0cab50d852be60cd8ac08e5b031439682ba905f09d4132807884bf097c4178068912b2be444a4bdf86660aca5eec71317b719143b547eb8fd601a25ecc58d0b892f5e3a88bcb17ab286405b896e903f214c41a8ba28fb31f6440f4bd380d221d446b87e897a3120436e4bcf83460b32535c7030dee00440538a6b05a208ec1674bcd88a2113c3c24bcb8ea22f2626d894a903b234440e4bc78e062f160bf82f105652f0e22c85bc978318042dc4a658746299440e4bbf819a0b424d5c721135521b6436842c977b2ba440d4bbb8b1a169a2f7c3dd0bde16ba5dcc71d146d2ede30285b8976b0d2412083be9767184c36e4bb183360b325d7c3f10b792eb60b181c291070c4c1cf486f9106)) (q (ReplayFast.packedGroup 6 0x208c574889f196e26444cb8165138a0d8c2d787bb0f72283c50a8cd304a21b0c6428ce108ea11ec1f28cf790be1f4a65bcc81143218dc3368a15196e33c64e287bb179529ae4ff89d902b6059c5358cff133d23e650088f8996f1c6c174870f0e7a232c55988d3113e1d341cb835104b21f14643c78f0d86150c239858099031eb45e5c4e1141d023e67884db011e17d42ff85e90bf6342c4a18937128a251c37f8afb0cd632f2047c92f1796023c686871b0e221cf446a8a5f066e0d044988b41932e24aa047c92f179624ec47a878516820b5c17282df126224b41e483c3052e32041ba8c150f020acc047875515f600b43388189002232da5a0c7850e3624ec388873d119623544698ab314be208c44f8781168224ac4cb893115f610f43358671128e250c12881651982321a57dc7550ea624ec0058afa990f24ec5a0892b06c61e043a986f70e061e1431b874d127223cc49986ad04a219ec36181c319ee2f34041878f0a86321c2c289409797324c5e54d0d85ca0cdc4984d0b8bea17ec4a18d09128d31b66188c6d189d2f2e5e587809a1319943be4a05940e2812641c4850b090d8e3a6836304861e3411481ba940f19943388017940e00540058013002d28165168a050cd600540058c829a0f12242c24d0592d619944b34d0384820f12678ccf119f10da61b483670fd534060af85a899ff0a5c17582b299fb02c467dc0b5120d33e626d892e99e3136c6788cf895f724ec3a9875515f533e649887bb186133de1a48361125a0bac16682b30316056c0dd4c978d86325c23d87ea99eb0d241b0892d052e0bac1598ced02b605cc0bb81491256250c166864916c21cdc4a24cf199e2251c3db8c3099e705cc5d5801499e333c41a882e5072e1d3438d87870e221ab42fd82590f8a1cf446588d511a62acc52f889f19921e3c1cf89450a860c4426b8c4f0b0224dc202873508e612f4361870117e133c64a587ad1861006e0dd801b038133be09f8ced816202d44614ceb8f961f3c3f5868710d9265e1a88882879f0f3c146899699d31ebc3dd8a28959f2b3c4e94ce788c611a43604ce586820d0c4a74ce387ae0f643854ce1808a00840e14c998e6a180c64c4cdf824a0d3c1d0434d848e0d341cf4cdd8ce61e0a66dc8850a9d336612b8129074532fe3a6810b197d335e08181050f1d335623484670f150f3e1e783d11181334e3a68549197d325e36186bb08ea325a668c74d06c61a343c64ccb8c7216bc1f0885c92f325e46654ccf8d02173a666c3510f1d332e005801500262222664c3511939320619d8c80998f0dd45b74cc586920efa661c6890e461e2a31cc6390b1e16a2660c6850c721aea65fc3650f1d15061f48540997b0fa430185b6997701d4036828895472a8c35d4cb98ea6197c3c14cb781e203ec05d48f9801623e265ac6810f4132ce1a1878099630d0c4b04c8187920f0c1ba882e9387270c6404a9980162a62657c35906b61f4a651c337194532b63a68351166532ae0b285a89953189c3534ca7859a0b4408e8ca5814e034a4cec99d002a002c00988bc95d72bac35d4ca386862552650c74d1665327e26a8a24993b1d346484c9b8b9a174c11e86a8993310142cb8ba50b9a08f435481ab0c4e05242dc489d8e9a0d441cf889d1921325e342885c96671c945994c958566324e1a1892699231c8c344878c98f331e44934c8f8e5606442f0858d0b912afe0058abe991b1ebc645c3370f0132263368784990f15142a48ac2990b012c2fe81c2988301140df40a5892603040524a8d98822a32609c00b1825320e00988a299030054009800b117531fe32485ee98fb0a6c63dc173056531e605888c2968331045a04491892231de05888ae98eb11d45614c69897e1304020849d093e00541eb4c418f021e143a987550cee002a609c013002a2132606c4050b9a302e38284bc910709344414b4395661e32535c3610e4e0a3416e8b5514d60ae25a0c7810f0a1d4c3aa867715f7005400988c295cb101420e4abf802a004c4834a99802a004c4524a8d8f021e143a987550cee23e600a88f894d7063c0c68ba68fe709443614465831a05740df440388ca1fcc20149ef8626254a4f5c5bb0b72115c1fb49e982ca070a4f2c7270571278639786a30b992776125863b1585276e3a088cb11aa23345598a5f11ba2fdc1d0839f0eda0414274854f010a1f5c44549d78d46167431a47998b121e642c049bf83c6200400a499991861344456498b918e138446149759296256627189fc926b2a3426784e3127d249625f84c10e6a1022490c5990e150c3e14f8381061d12ee25d8580923f160c2c084890f81247615382a5086924063b0890106110dfe071837f0609246614f8381122b1d74183490f8eba2b92486c32104ca09d4482490b8dfa2bea482c36d00f2038c18244f989f21d844828909854a0c32482c761086a2404153830c8ba3174437c85d4920303b421a48f9802622ba474c6690cba005445148df8056018246cc737153115363d9854c91af003453548d1865a2d02464c95f157d01de0388076802f248400b48c79232231a462c9251189230e47a88c2917b241445e48bb921222ea457c91313b522b648a88ae914f247c45648a591f2229a451c91d1149222647e88a2909b2404444446d921a213221dc90f08750f5602083d48817) (ReplayFast.packedGroup 6 0x33b40b981b90c6e19144a38277198e0efa0dcc2df125a0c4418b8b9b1286249c469889f119a237457487470e1a1da428689410f7a251c16f892d09ae313c25589370e72169c2d7858b0b1a06e44a286bb080a33b434081a70bad037e06f894703b71ef461840df919a237457488cb156620f449c89330e8e1c3468580df0ed61db432686450c7614342858d251286249c4a088730f6a20a45cd894b135624b46768cd119ea0a3409f81db05f1037e4668ae911962acc3a38311062e24ac49380df0c6e19144a1818309ae30c449b87b51a46252c4a28cf51921037e65b8927062e0c443868747119a23743b4850d12821ed44a58cef127224cc3868747119a237468587690a1621cc4658ab30e36334442e850d128224ac418893b11e623d406f87d505fe03f41b28cbf105e1e3c5aa84d70a8624b449b858105d6122c69642ff91a6227c46a8823127223cc4998c630fd6022404184790d76006c0e189370d12062c0b38945128613245d2893e81bf1c343a388cd11ba342c3b4850b10e620a44658ab30e3633440ed885d110a205c28688d3113e2354411883d01be132463187eb0a9e02240418bf70f1607041b086890331037e14a836501be0bfa65bc9270622233446e8ae911962acc3a3870d0c761da428689410f6a252c38d868519ea1e32588c70d12620b9465b830b927623d439e84d71862313c38c871b0e421c7449b894b125a25145888557097a160425f87010916033c607830a996f24c418a82e5127223cc49987470e1a232c46a88cd1566297c46e834d0ed61db4286844b0a16250469589470f62252c38d8351196e0e841cf861d19ae095c5614d2b92620c543a3870d119a23743b689270a161dac22582e511aa297c1a68823127624e4479893311ea1d94356863b04b2193432287c110ba0e941cf892b12860d241a5834f030624b43f582970e6601ec03f8ced0382166c0c582d502b213240ef893f019e01e217bc08f05ee136c50a8d2b0f7a2f2a697c28d174534b660a83be9a571c341748d2b119a237446a8a5f11962acc4ff89d912221d1c4e28315069a337c694876b0eda1f5c2258d2d10e614242748a0f0f62286438d835117ed34b64e283150e8e1c3469588cd11ba1dac4658ab30c3a32dc50c87b1179534ae39e84e10e36283c3d88a1893bf0d843c648a986c20bfa32bc657085a22a248bc91713be2b0a694c2571a4f04a41d24cb78e360d443c642f7811e32dc26d89c505ee1d1c38682e91a4e233446e876b0c9a26443228a11066618ec325876d11962acc4ff89d91736267c39084e1141e1fd43da84e914320d845fb4d2796ce138450c87b5141d0bde17b8a1105d2271418b83111736267c3908c2d11962acc418828d09c2283c3da8a1916aa0d840628c9d05722834509818b174a29ae27189f285ef0c5c4c88311138a27fc4ec82e90e8e1c3432284e1141e1ed450c871b16ce2cb446588cd11a620c45598ae9113e0bdc2688a0d1a4e1e3c2a184e90b021fd423984470d8616bc12d8a6a9a4f244c500834906c2267c175829710df0efc626882e8feb21bc28942f78b1e1a143fa82f70f192cfe1bb8b3e9a4b0cd4199894e9a171444325876897370bac14b82b3109b061c0c18177109a02c44a749039736240a680c5911a0132de35682e90e8e1c343b2839704b20c543e387c109b624444ec89ff09c613444f98a0d0e62155c2c0847317c618dc32686450c9618ec4c88a110306348c509871d185a23544698a5f113e0e941cf8d0b069a1b04094834915861a044b087a909ce1d6419f8cb69a47165c30185b8811f023c68e4d2194ce0e7a68fc49d0e1534764bd8d1b89b624a25a7c735169d331e5448c14975b0bac1e48cc7078505760ae87cf008a2eb20aec15d031a06ea68cc28d0575345e09487d29a2b166c2de4d138c1a0fda688c04502ce070a047c08f1a1f2524686c4db142d05060e181410381342e1a78125074533de0cc81c08d0f1a1c35d4ccb86be0aea656c6391996191c42e4bd38e662a3614b82eb06ee0b32505c2950f9d0d8e35d86c304522f4c23e400b9416005400580131189023e04789b5127a0d8c54685f50bfe17a42fd8a1113e6284c50a8d090cca165c3a98755197a23e2546ccb11519321e27089f3135e283a5e6c5430f1d2a363c28a8d142a19ac32d88f90eaa1e02546c93d190e1d3438d87850c6e0ba44ff8a0112221e0454687530eaa264447c8251087a2f343388a110e1e05942708b67141e232c46a88cd0b0a2acc4118ae90a8633440e18c850b5e1e3c022804907ca0d9467b4c8797ae1e021b1c2e9136a0d8c2ec85f50bfe17a42fd8a1113e6284c50a8b590cca165c65e87b90f56271450c835102561c6c3a68c8706220e844278ab3195a1e345068cf18d0231aa643ccb90f061d5447c436399620d8a640c12b07410d8e4da8c8106c6321c670c4e116b1321e3c187530eaa23e437f89b51a16264467882510d5a28641748313190e22743248a131422138c6704d0b8f061d4c3aa8cf10d5a0e5c65b896099c332f44f94cb791f2280402f80fb016202d407888af00ea01b41448cf286c7320450c82e90c6e0d8c50886730cca264450a8cf1190f09443a6871b072e0d444cb87c5109e2154559889f190d0d8e31b8c8114321c6c17489ff12221c3c39e88cb11aa23344698ab314be))) (q (q (ReplayFast.packedGroup 6 0x36e63978db89b7b1a6c579485b8f92216c1f24dbb949a2d7a6dcc6a506f21e826dbc35717ed36d640987d296171eac3978b0a9b67180458f4cb78c0232da6d8c219042219740f84da7826e369a6d7c6990b3a31aa6d2c27d1b4936b634c859d0b9d36ae1398baa9b532e944db4da7826201e26d2c2f10395368e24486da9853165c5d28b9b18d52db66148d9f16d9020604080830d85312e1bb873307860f046258a7a97e718045f94da18aae1ec43cf4d9f8d3a1cbc3cf81210f41367638e85e90e79039607285049b372e8c0c886f30b8d366613986d49b2f1d0c321876a9b2b176c6c940d18aae12f425f8701093e034408e87a2920f0a6c14e890695472a8c3c64d498c8a35226c9cc910d122a8a6c8c8dd1035363e28487450ed936363b6876b089614244364d8b89d221aa6a9c39f074a354c1a9812d1585362612b812d0749361e37685a6990f321c4d64c4b822204546254d6d826e04c460a8d6c97c32f843b94d858b4e1bb43b44d8386b20d6c5614d818c7636024eec24b13ba2b0c6c0c7430ed535fe3468685158535f65598bf69af7008c01681ce9af3125c51f4d778bb61c8c3448bd898e7176c6394d7585b61cf26b9c33319fd312e62582ce9ae30c641cf4d6f85421cdc0d382d49adb20bc1e04d698f061bfc2dc44c3898635a425e4d6b88aa0fea6b4c11f014e03426b3cc910dda17126afc179161d1f9e6af85b680b31fa43f380589acb125c2584d63817a12fa63ac47b18e9358636e86d304661aaa6afc03107ed357632486ba956304ac5584d5b826e09ec1e44c8585360bb457c4a478cca1dfc52386ff0b6d2afe1718259190926ce4d9865f0ce22afa6acc5970ba5355e05e8543124935563078b149aa70d546a8c127074106e618a81b89a9f08ec11e87a09a9b1f2c43184009a9708d46a54c53854a314a073c2a701ce0c226a5c15103d909ae13f826a9a932bac2d34d4782f20a6419382b29a8b00b405d4d43880221944364d41891210921fcc02f07f131b6378878c8c8319046364d3f83d2056269ec2a105460f4a69dc16504a219245cb4d39851e0a443e54c2184f2121c6104d378ed21d0c3a2887295732ae43b94d358e0212f2699cb5f156b2ad435d4d318322070267ec74106ae1c9c3c741b986220c644c48953037205cc67e4d2d84ee0ce41e24d2b979a1944530ca6111c61daa683c76b156a1ae267dc27706660f225e6c65119552e6e11e81aa958b060c6154a9b8b362a02401c2f905f6187c070880310e5280e326825117c50c2e199830a935f34945cd48a792d202d4453491f92a202d445e44bb819a127c58344a18d861aec23d847515890a0e146836117462a6c64e40df81be12ea0edc4a1053a1c2a06fc08f0e8e037c2fd85e90bfe17d42ec876503b624f450889f314262854174859715021384507848905061ef42c44283932227141418a190e36265c1a8884f15662f3448f42838f620a0c68386670cb2154c47c41db81be17ec2ff8a0309b624dc4a381db09a626bc4a04cf5882e1b4a501c0df0bf617a42ff85f50bb2023c26d8943126e25144a38597150224ac50189af186133be1a487a4940724c417287470eca280c4a587c30e36265c1a88489109e1f742c04a038f6230c2141c72f0b2e1a742e786d30daa123c1178282922f280c48b4ccb945226bc4fe48a792d202c44534cb78b2e2a02643c33512a531de2a7878e951309d454440df81be12ea636c58f195511fe2a18bf686170f0c1e48275164d037e047874701be1c3423f88f5127a24ec63b84d71862313c63685890b0624dc4a585430ab2122c03c830b125a0bac14b8739182a0b3411783c686171c6c16f8361061631443c74c77927a1d1c386893105ca0c5418588cb119a2acc46e876d0a1a250463685831296150c38d8ccc972b0d3c65b83a088ff037c04784db172a11fc63b4c6f866a258223fc2e90e8e1c3427184e109a227cc5078a0d08fe16242c18c6f0916150c2ac855114322b4447c871b16ce232c559878b17ee1a0434483611426267c39b859d080a06a42eb4b9589b6037c04789c5172a31de50a84e3190d1fe605a8c7685270a4c2c887f8972b0c54174874704b2332c5088b950c6e19344c8818309c6138426889f3141e283469185830aae284c44e8a18972b1c345ca4ccb8e1a19145cacb9517c6283c2398588998f08a411181ba996f03fc17d4c7b844621aa631c58f0b4d2f7e4fc8a1d174a28ca1aec28d06b92d3614680c319951a1e124868696231a6c3ac879e905321b42c887ce8e7723dc4ab8ac281bf037c25dc92f09b626d223cc24d05ff04ac1d24247848e0d641cf42f78e6e167c0d385ce83730acc14e829b19f5037e04782f7127a2c443a3870d01be0c2c16b82df125a0a5c0ed894705fe06e4322864d128624ac0c18bde83731c3418582df125a2d34386876b11c6227c46d8ab303b6251c14b830b05ae24ec47a84d718621cec62789370f6a1ce44a581b9077e0b3c166886f048208bc0668be30d760a142398689012a251425d81a7005e0f4a17fc3110e1a037c18582df125a0a5c16b83171256249c63d8cec83730d2460a878f0916150c2c040df8e8e1c3446688dd01be0b7c49681b90ed61db4286892712820cd43de89470c8a19345cd89428373037c16f892d05ae24ec47a8311062e24ac4938b9b1286) (ReplayFast.packedGroup 6 0x208c44f86c30d761a343448a350b3e05640c581a70382006c4d4808306ae0ae415f8adf1a7204043f54e6f9cd20cb4007800906de078c10789d11cdb21a4735c173042d39a6196800f03c6083c733c90d1ccb05cc108420f801e00241b7832d00be083c4df4bfd833a2ff26ddcdbb16cd239e0078bff04e2239a731c1011cb52af63ab8abc9cc325f44c089851b2a25fa5d7c1751042085a468c1750cea2eba410c6611041083e0f1800f00120dbc19682a500be016c00a836d167a1684484875f023223441c9823b047e083c31a48698cee198c00a48218cea00522fbc2310bed1ac635888211456179451648218bc217c451946b192fa26042ed897e8bfb078c19682a5001e08ec10885f7921a0e4a20ac4150be217f44fb4415945a17dc4fc43df8c8a16ba023c167008e0f7c0e1881b10422ba443485af0d62105272fc77f08b61e0272ec6df0dce1daa72dc4690fd601a43e588b10036096434a49e586c2279248ec3450ce61d543c1436f865a03a43b0891d06dd396638284990b7a16e472bc61107ed39561de80de9ca717ec4498aa90b521ba4616491586e22452575c68915d5247e48f82b29ca31c0c6d94e4f81ee0842726c75d1b65392e36d84510da939261a48bf69c8f07a44844e4581d203ea415c7130ca205944154e438f1e08ac3c54e4180d222c2621c7591885344e2de85b908aa344a71fc0b71c7b267c26d892c92131d7c4844e3b8cb216e271cc76101d20c22400c62d100138de32d877e9c6b28c41ab89a49afb35f44274e338c9e38c6287876e9c5f1d045dd8b5f0eda193c2848ac29c5b338c21b84350ec52016402812e9c0719d42de44cb8996285a5fec2a50b3e05b45fe49e98bee27a2532ca65038137fe35086d4999f062c6674ddf8cde19740054dbf83ce197434c863486c700dc1b14d9b85de366a2a3c3cd0a8d2e860078ba081db00340764d3f8b4234fa4eec25d13b90d8e6738362982f1cd460b44a199ce12826cdc7331bbd057616e815c99d711a46754cad8e2e32b26b6c3391ad935fe2348d7e98eb118c63a4d2b8e56366a2a5c4670a9533ce3898d2a990b0cfc6794add85de2b722a3c4670a8d29863898a6090b70f2c42d4ba18022321239dc95d0e7523a633788e8920b0c8c48249bf854a26fa549ca93174105c6302817095f3003c57c4d758e4235d26d5c66f1b5530a63018c28979b1c4c5e64d0b8e2a342a66cc2e319b134a61718d28814b0a4405248d7800e235a630c66118c103b63b080ec97771c4c6df45df8bbe2eea6eec6111bfd36ce3d98ddc9b5f1ccc7014da18e6236825e0c597178134fe1528d3e997b165c65e45418cce1502544c3391511100e01c840280ef01b403b4a998e722a62674c6071b5d304e3328db28ff302dc3fc4a078cbe281a567cce9159d275e3ac89d693c316744f0498f931e304a483c299120d237e22c88de88170104205440980821022630c17518c138ae19b8a469c53179412c81ba9bcf025c02949018cc61dfa076c0ed054e004400384391202379c1864e27810e021435f4e258df216e270fc1a30e6e35626f2c36b053e0b326a1c73901592b7630587370346101456e85d304f609a470f4add8346182c6f28adc8a8f151c2a28d42952718445494de58e0e1be40d1860b1bc9388e46e876896eb0fac3088b749ab318146ac4e218cbe1dfa70fc7071c392b067038ac0880f01042034e1d982a313403c41cf977e01540e74e1b853e067c1be82cc867b0cf429b87849c330b3470bc709097938561e083c304d2369a6bdc009004635ec01781d30b7608bc2cb81b09c27167c0ce85ce95f3004457c4d8d8e2636fc6c64dcd9b9a2522708c2d1023a0b32707c0b9114938363ae83810f41075e34181d70c49257e05b895e9c170f241e083791b4d382605980b911852eee38b8bba9c0f00f401f82d09c0b284405b8966850f072c5df82869c07067c1c382cc94c319145308dda9763072c01281d095f30a8457c477385422ec23b7c7730dc21dba700c1a305a1045e3268b5e815b02b408b4de59bca0b340e880511829372e39186890c8a176c6ca86bb069222d416688990316372a60bc40518d6305c25e46918e460d64348878c9bff013c0c081d29bfb324c6fdcae71bdd36563a086451b2937e63fc89609bef176c6fa4ae785362b9a6fac7130c8a34ca6f9c75705320cac1844df192a20d0c0588df1123f0a6c48f4df192a202c4159816f123d37be6768926962b05fc58a4ded86322c0a489c961122602c464287f887f7115c1fd4deb938a094c4c84de9896202cc1e94de7846e07b26f2c03b007e07426f1c36b0781378632289429bbf0ddc16683c7033e369a6eec3790d421e826edc7130c8a375a6ecc72706d21fac2a4878e9baf16342ed85a89bab1c8c6394dd3915e02c44b04dd18c4e1aaa6e7c9c5016e25526e6c8dd1605372e2c685db0b8d032606482ce9b9301440e94117822e034a594cb2917ed2d0e3a087230d122d7c69988db073a2d0a6e3c02707f5371615083d4977f072c04a81ce95330a8c5df41718b2e06040b883d50ba50b4e4af8a9885970b4c16545d58e6a182c20285d4847708dc11d81589b871d6c3988d1e9787117c5e14ae382ee2b8a009c43b002600541eb83d5115a155c39884bc9b8319746304dbf8e8618fc3b548298b1e20a25f4cbe91605)) (q (ReplayFast.packedGroup 6 0x2ba42d383cb014a20c444c8ba3056e34ac5228291006a04042348a62814b16343898ae90b4e0f2c46e82d9073e0e8c39581911b2a206445a81c119ce1aec361803308221a0c34581af10721f6c1608415017e15c405287670fea125437a40bf80661da469b86ef0fca1f5c3f680bf009910561e5871310b61f540528d3685830f2c38986f105221da4052885a835f064416c8ba3056e0a4473140d5845e06ba023c32d03c6083c735820f03c60cb400781730422243415281e3001e00241b780150b4205cc0ac832d137e083c10882411212038c473804701aa2ebc49189cb0582100e17982b28593136c49842c1854a24640d382c10592274c6e589cc81ab011c007800906de005432e832d041e078c73389ce808f003c004836f002a197431b832d041e078c48480e311ce16844918baf054a011c51689810e2603541728c6502e608440ac8241031606ec40d87d915d2234c2d486e90e79035619682a502b6035415fc2d705650356007832d00120dbc4df81e3041e056c1088aef054a00542d0890901c6239c1cb865d0216026c0ac8baf008e248c5168713130202dc50a83490eca035448c81a714761f0451987410e362e4c2698d9d144e232c3ee858481ab0a9419681e3041e003c004836f002a168448480e311ce19740ad8159031626fc108824104762ebc0238923145a1c4c4c0862706921d7c05b8011134e17f40d7894701aa176420a8c6b057d03566ba88cb11aa20c452f882301a9011e007800906de0054196820f03c6242407188e7016e011c68e43fb919620c415b42bf89462ef2105c1730692078c152821102b208ec12081af12323982023c047001e00241b78015065a083c0f1890901c6239c4df81e3065a1684152817302b208ec0d782c10565011e007800906de0cb44df8349124623a43568e6917fa167c196800f00120dbc0f1820f175e0a940b982170216011c10583fa81ab0e8c15b80d503810296286851105b2191412c85f1014a223c44b88931062208c45c81c100361b0c201847c814b1434285851105b2191412c85f10e26104c15f8a650382206440e883111720adc36186bb006a040423e8ceb10f60294405812e882717c4389816707c60f7a15fc033057e22fc361847d10f221dc20187e30f9e34e441c804d092603043f642bf8066297c3ed83a31412169c254840308fa1b0c45a88b908261f243ef804d01aa0ade15f86eb056d104e14880a50fe2013408087e3100e04ba201c03310f221dc3f187cf1a72013406082b684170b6403d864504b217c4389813f0e4235d456f88cb11aa233446981231062208c57488dd113e29fc36186bb04160564737818b02ce317c50482bf03821bc414885a7006a04043b483cb087e104473c885a87f7003c15281e3065a1d741838b3d070a0c3410780b71cea267c0b982110132026c26989a317261e62023ce6917fa167c10781e3065a0a940238173021708440ac822f0511011e004832d001e0dbc0f1820f175e02dc1fd892311d239d47348bfd054a01bc036839318a626fc182873f087a116c22880dd1cca01ec2cf813f0022082c04c809502b2062c02382f3123d011e32282590be21c4c16c8047106620dc41c8831106a23743ec889f109e23b43b481c100361b0c35d83a30ae200cc085840319821c9c346878f19ae150c2748581122d100e4f88a190a16252c0928ceb0522124c3f6410b81aa040409788070fc6104c026404785b2191412c85f10e26170421589d9143227fc3938aa3057e1a3449e810b018a2e9c506840315ca011c4f9442b85b210ac37587271afa0ada215c2d91412191412c85f10e260ae415f80351afa2a8c08589ed08d21a341e5842b0fde169c443888f12662acc06284d518ed35f64a580c514422b9426c89fc93db00d416c8259154611a4346810b1afe1fac3eb850b1a7234dc6c8801a821704040858d7d074523a673a8e6917fa167c49180b7065a003c004836f03c6083c5d782a50022278c48d8a11134a05cc16c8211042e0564120863707f623a40c5822f145a32ec144807b012a026c73b85fd146238d44df8727087a39ec4f682be9cf71d0438a8833106220d446e884f11da1da41d1878d0a16335c6bf49ed928603144f68a1a9cef078c0b98009065a085c1fd8e769cf3142c6754e77854a1d74007800906de00445de84a313db2b944f64c5f85b231943908c5f1ae939d615281e30b3e069c739c17302b139c64bd85f5142139b622d80fa946b026c2124a098de61ba415c49ed928627dc26c8a109247003c004836f124627b44348ddf147127b619681e3041e39aa491c32d001e00241b781e3041e2ebc4918e6d145d248e0078a09054a078c196875d060e2cf4107838511ce0d2448c891500120dbc73685ed0e1e078c4e8898313520b9412c87211aea2b7c46588d5119a234c091883114be208c574889f073e29fc73589ed1246078c0f982a505ea04fc31b820b1cde059c18e88470f9e0a445d182b9146a062c2cf81589cdf06ec2d4818b0b16056253fc215042218dc0ad86c3038611cc53f4a09865a078c1078e65048205cc73780b7065a003c004836f03c6083c5d782a5042e18dc4348a17145e28f438b85ed0e3628244c188e717fa038c51a8305061a1a241a4873f1545282638d85ed13da282449182e50e7a232c46a88d31062) (ReplayFast.packedGroup 6 0x69c2e94d5980f2289c6264ab5956a1daa549c605152515e636a85790dad31ee30e8c7a9a8b15743d14d438c26368a62dc69d18b534de26d8a6a98b7182462d4ceb8c121a742e84c5b98b63682605c60b080a302c2e94ce78d4616742eb4cc187022cea64fc65f0b792ec638381a30ba62ec462a4b8b8c0a165c5c58c770e1532163d58780918f14c44634c77834631546ac4533894a14d42994c7387e216ea634c3310611317e24f870a98ab0a8c6e24bdb8eb22f6a068c40501a1312e40587d5002a22b2463c7d5101600544634c258bfe17d44fb4c15974a00fc20286030b2e127424f83d711f20fbc65e84510b76009420f43f187ea0fc4607c43b17ff1f5400a83d297eb14c43388b0c97b71a8c5794bc387d6165c3018c1316a6287450384970a3e28fa5dcc7af16552ebe2cd870a975b0a042468be4971f2e3c509404188361b74369804114f52b060d38ac097271a7430386d2971f283450a840517e52db63ae8b6c96df00542364b6d853e1c2a59ec34519b92c9e2ff85fb13f12c8e37386df17b52c266258af295df00f401f82ca95db283c2978960945328a4297896e95d71e04331852311f12b960a481aa8e531ca450644038d3a173a107c403041d037620180dc81ab100c06a40478806011a56ec40315b92afe2018aec957b100c7154869880621a2410c403104129fe2018e0a8027100c0094a7788063872538c4031b3529b62018d6c94cb100c5b64a638806369a185c4030615291e2018a4684d7100c1354a5b88063212437c40310dd29262018bac905f100c4174a37880631a2482c4031209005620180149467100c60a4a2b88062bba513c403181d28962018c249447100c59e4a0188062c9a2a6c4030a9927c62018c5493db100c5b749e78806296a4f2c40316450db6201836c91b3100c46c4079880601e24e9c403149127362cb866916a527260b88b9e839f18140e749bf86622af24d1c02f0961073e2cb81711526073a4c2c5971972326a0e8c097013607424c0c4fd0e1525fe2ce875f1b7d24ee37486df127500ae0158bc307ed257e2f885a8927719242f88caa9247181c244841a8a67285c4b685330a42002a29ac5350a3e14c4169491f853e0b4248bc32f0f0524361298909862623a616d834b073d239e432840090230b843964003800620440b5440392be100a443c83d14be237417d839f172a1db427789dc90ab17b46ba48398e3a293a40cc64b0edd202e05a82d2900f09641cf47f18c9a1daa3f6c19118e51f7e1668d4305951f766da81988fab02c416947c982a206aa3ccc31919e51d9e554873c8deb0cac3bf46ef9816175a096c12d0fad1bae14689e48d630cdc6a28cfe81a31cc4068437f849a0c6416c835706fe2e043728a6c8bfb29dc6b845f78e1e17745848b6089ab0b9c1cf44a98c1e05fc6d2449585da0aca201ca0109b624ea1bfcb8114ee2d7a1b7c29101820af2196c28d13ca29c439e42c185ca2e3c6ce420f8a6e148c00a41af85e22b9a06ec3231ab60db470a40d59c22386c03c40bf863235c453b8b02808f011c73a8e6917fa0cb415280a582e6100a023c32d001e00241b781e3041e2ebc05b89230416011c21e82a5014a24641bf88e701ba1ac406a8e690692314c37f873f017e09040b982b3042e042c0ac82d70c6e01ec0c582c1035e10ae50a841589b6251a0d7c20b035e235446688d31046237444f81c10ed21aec01984150d12273450989e706b6142c6bf441597922862160c98512fe26043448b6717ea1aea105c7150e2628420d7cd9d16ce28da079caeb1bad037662a866f04290356196820f03c602941bf88e71232011c4918765016e003c004836f175e1ac473481730422085c12080d50c6e116c22887c101ba03cc1728a2d142a28cc51d87130e461cf426988d5144e297c2c4814f82460e8a079c0f3146228641728bb915be048c2c48c3081e71d046c98a2b14260b945dc8adf09a6048c2c48a2481bb272c4e689d31b2a273a052c32d001e078c1078e67008e248c196800f00120dbc0f1820f175e029406e80f315de053c0b688e7042e038c736414f801e0374196820f00120dbc0f18baf1246011c052814f0cde39aa0a7c32d054a082c0a7840281e7078c5ff8215042219bc0a7820a81bb0294491832d001e00241b781e3041e2ebc62983050eba038c473897312e226141ab8e6501ab090462a8e60814b078c19682a5036602fc06a80a518a61bfc73940bf865a078c1078e64814b003c0528047016e0cb40f1820f1cd62bbc0d9845b0cde114450a8cbb128e17dc26a8799144d02960d98047087a248c05b832d001e00241b781e3041e2ebc152813f0d5a05cc1088217048232ec31b845b08a203540ac86ff05660c1c18680f30bee2cf406e807b05ae162c0528931138a1e6426a89c8814b0d240d986ad0d6202fc38980a50b52225c4498a5f104622e41d181bb05822ac40d742c1928a2e5c49641af957e04941b140bf9286284426a879914450296052894514261e6464f40a582ce0d24052892d133e13543cc89a2814b163438982d903220294427885110a621544188ae911ba207444f8ba3056e169c0e08ce70d860a4401a841108290296395819105b236542c683a3014a20cc44d881b17460adc69585c9148a0a4401a81010d060f3472d40a585b20e8c0c8858d0e26)))) (q (q (q (ReplayFast.packedGroup 6 0x22b268bc105100933de0928d168283050467b40db81b6070a761c8db11ca2acc52f824717ed38b617c8145828a065a1e5c3cb07a2169a6e4c74111b623945598a5f0f1a2fdc1cf83a10d1a041412e88049a83012c0e04247848e0e840828e5a994b0a647614c9585ce013a60fc61304d630340cf81ca981b184c1358dc900f117260bf85c896871a7c03c4af58e6a30322e4c7b70b91013e0278ad585b624b24f3c2531ab923663ab8e790f121404186483b8992287a1e6c61315a9045e18c811685a30f341e885c4809f0b5c3c3839705ca24a4027894511b203ce39b829703463844168803f0c123b5c652404f9686252414b82e5125230c407989470f6e013c4a1817f0b9319944f38d54809f30c45a18949052e03cc4a387b705ae0b944948711057e1e1c1cb85dd0b1a135c49b86130912313c39c803f1dae062c0cd819f009e108c6a083fd07b6172444d883b15d223b457a85a702b618dc7658c1f0da503ce16b82e5125225246af892b0e220afc2f180f3128605fc64a40f384a60b5c3248d9301e61d340ad8eca96870b9449482d70f0e0e5c5a189450e6e068c01f8e2d128e182476cced7189d38b63c386ad11b3135c49b860b11b210146274b4385ca24a416b8b431db2251a027c04f00a238b44614ed98f0e0e5c6278739007e135c49b86131dae066c6f74ed78e720a5c7088a9904d63a8c0e54e2d80f2156475f4b43852e1c4416b8787072e178c6278739007e1d9416b878703722d0c32686451256250c4938ec31c5937de285876c87331a246fb42bf86ae24b41cc835106920a5c15f8ed3925e252419587571be600b418380a90296230a15fc39906a20afa763c1650c9203ca15fc92f12920cac15f4bcf9606194444a8b6082fb25340be88a4911305fc44447df8b1a178465543999da60d444978ec707310e7639b8bce87330d44497829906ae24b41cc839d06920b5c15f815b05ca24a40bf89431606194447288e1105a224c1008b6103aa251418281a30fbd0afe14c82be9dab0c9c194894e9da70b5c1a8892f12560b946a389289da3056c73647eb82521faa723c0f51c8d333e4188ab30dd6333c3c64b4582ee2d126fec2d71bf93b3e07c8523041e21a40f282169d9b03a44bc4ecb9d9239b4173892e9d930b9c4a44e6d853239b2763c329124d38b619f82b3016200b40b98e2c9d8b2b8c6764ec3864e060c1594ec1808e2a0405a80b107b106e649383191d5e06e275fc49f019a130258bc681162d3af6495892f1d5a249a75dc04b0bfe070a75cc3191d6f3abc4934eb5924e3ace4978eb186323abe4958ead808e33b2624cc4908ba113c755c23914f921ee29b887a9d530a641834749852e0bb46af431d8e9a1d243a5831d109621ca4f4c24d13d13a9e1a18ae719d93a9633587849d4705bc0be88c29d43089c2e34e9f8d021b5a43dc6710f051f963f2887a8927124c4604e838eae0cc47414e9d90be0f9270ecd091c3a304a722c5231c893a6e3ab8e9501d2364274cc5370a46364274bc5990b713a5629b8e938cee1e0a748c73703462a9a2a2c74b0a8a1e3a747c447089616aa746c4e11d1730c449e4d678d1222645598d669d13062c5d24c9f8b32327a5ecc6050b752c563048b1487f30fe46b24b158b2e2c523c9c5dd17b11b8e195895288cf11a423387908bcb1c3c39e45af85b20d5c2f287928b5716ac37185ae9aaf355c3c74e2f8e2638ba3c4c3070f120c32743c4570cf53a1628f83f0955f0fbc2df40738d1201ca3c4c11901dd17963c485e50de22e8a2f2c6890bca32443c48aaf1a553a0e3c08e5f0efe148c477c65b11f11e2641a88ed106e21c40c885e50f1232423c9c3570d121e4447888ef0fb621c43c94d63832217a42e58a8b07fa358a70bc19118e131b663682b8964b05cc59245ad82ce16b2377cab31062101461a80bd0ddd2d6e11482b88ddf1cd415b82bb03161bc45ad878d0a861a043774b1d8dfa385a463c51f118d04b630185971639049e093812c917b05dc45e4e81849a02fa73fc73f0f1939f61268d709cf7174c2e681491735021e04388049cf30a6455545ad87c616b2444c18702ee222245ec18711790f761ee8af4923f1c443878a1080e7226455985c70dda330a038c6131cf100fe01e803f00e201cc577891f072139e624684229cef096444e4e758a02128a739c58d0bc22f32737c3eb0c1a106a736c32b056539ae2668a0c9cd314d44b04e6791561a520b6c16d0392098c13880789ccb0e841cf8085048a2012731c16f02fa22ba730c70d0e1e28ba3c4c6ed0f12171a6bec7571af9396e1cf83a104ae201203fc07f10090ffe1ff895a9c87199430685b8983f1d3460f4e2b85ca09341d248ad800a22b270ec4551c39017602e88ae9c3b304c33283f700622f0270dc7570efd35b6721886b0f15107e2cf8d6c804b0094018841e8e4b28643928a0c958300445604da3816602e46714c779b461e8a549c70703462a4c63b4e158a623642705c02f0b75375e19d8ad89b23202c00a8d909b971d643ad80149b8b1a941c387a89b7f17ec0dd47dd806e1f726d3c6610b7935163ad8d44898b1d642624da38ac201e26cdc3f5030a16f26ccc6091b3136563ad855d0f3d2c6e0bd8b1a9b231f544614d7f86a6092c1cf41e783ce275a6bec32f0efd004e405801281371b4c04d86d49adb) (ReplayFast.packedGroup 6 0x42f185ed128a0df44a14001818e24bc01b892d0e223254356874b00660c746188569124e0cc4495892911e6033c2978b671196234c4188ab3113e1bac5aa8cd11992062c65f894506fa250c000825d0746119c31b87830dfe1bdc04340cf86220d141cf83a1131a262447f898704ba092c146874d100a033c197433184a60e7c189892e818f23ec3c38c9518621ab43a58711124e14bc19880c710a62aa439e885509ae313c2ec85e3128624dc4a28cb9080a165c39a8c9a818f249c5a58eae80032acc2f6893911e601a43eb87ef102a222c3fd84b7032e000426480c6810f23cc04386c10d02173c3058c1b89ae24da5a5c6ad0e96249c1988c310a5e23cc47d8787192a00cc38887570ad2094c1d182990f0618dc2388b4b16ce232c469889f0d762acc3468466969717642f185ed0bf225144a189370b2e31ac58dc4c9127d119e5b388cb11a620c444f8b1b010e1b0a18ecc310d5a00cc3a58c95094a096418e87110bf62d9c46a8a5f0746048c5a580de863b096401b8c310d5a00cc3a58c95072e23ec38885fb16ce232c46a88cd11a62acc35b8a5f10462ba444f8467073e0e8c2b4831c9637040466b86f105750c7618881b312660bcc4938e6d19da056c57181c3128601fc18e8cd6955b0a343a68e2d0dd523ee01b892c8d6f2acc418868d031e31b225bc8310d1212dc648437d8c0a23ea197c467131223fc3a6837d0f1d053e198832f129d033e5568b94806f30c42b486ad00661d2c64a84a50e22033c493852f006e1cf42f185ed0d6e0d8a01bc92f0e9a24e44798765119623545598a5f19a21e3c0a7837d062600da1bec3a1073e021468b414f9252023c12c814e819f1ab43a58c310f0e249c2978331163617642f185ed06c6033c60d894306fa32e43544b1b8d5a1d2c493803318d22c6a18ec5f1063930563958d6291b30cac46c45e184a217825c5c49718290cb6386832c8c7b19145c540d5853e03520ebc63d03ad16be39185ae9b771cac6ef4ac18e6e2b0255ec7b915792ee63a88bb8863b1d0418e46ef8e4e1bba6b1c2df1ac5236614c88d88bc317847634a4f8e1a293a196c727065920e638688389af71c346dd4b99836639525c5c70d1ca521be3898b9888c72bbc437408788c6021a570c7b71d8120a63db8ae080e71c8c03943d187a220a23a7c7371715035670380d486ff1c9c1bf42c18e1a0b020ebc74f03ad06060c08d7a81bf06cc06f4e17868a3b3a4dfc9bf1d0516b638b85ac9bbf178470b416d801e05b2560c2a115812ec637e8bb098171cd46054c5b8e62316a42ac70f10a917de38e85f68fdb1c8c3f64dc9886239621efc71307bd37161a28e949b2b0cc47224bd98b2e2f62038c05100e12c961938b24990b1d446424a938dfa2a4a6b4c7331b892db63998b6c939b18044e6491d8a462472468c59b11a1359e39c8ebe9a7f15a474648c78a4e231a68fc7311b29131639784c499cf1cbc673441f8e6e107a0d7c337035d31fe3368dde8f9308d43e44c6985da3a9a58dc29f0eae32546188569124e24a4388852f0662096439e88cb11aa23344698ab314be2ba444f839f07461c444938939126623cc3b287830c6e1aec36186890d1a021c4a28cd70e6e0c742648943127e21ec65c85971a3e364247dc59716350d8e2fd8928806f1d24495403386ae24b40198351125d00ce01980370e95033e14f8757124e251460d89430a5e0cc407381a30e6e11c40b88d68806f0d241a880ce80670d44497871106921d2c64a8c31053e23ec39e88d5119a234c4118ae9113e00cc1cd8349053e0c441ad8757061215a449389290a5e38e43c1863710021b0c74d8d91125610f4338894302ca06ec0e18c7f01060d8a019cc950e2230c43a58349053e23ec39e88d5104600cc01b48fb8eae17ec2f6894d12fa14bc634833110f632e476640378e220d6c1ac874b192a30c43ab85691272249c494832b0a5e09642fd87830e7a18dc46a88d314be227c1d280870d8500ce019803711f609642fd81c08f231aec360844308f9033e14f82ed0f2100f601e80cf00f11e463b28ed31cd91d2e26d86478c8e252225bc7911ace1bc43a582bb096e153a4edc74111962acc3c688d514be1c5464a8c310ad213241cf822313b5191e32384149a17098c03c4c1b928a3a444a1464789b6191a3b3c12904ba0e8a357c7370599191e6188569192a1c543b3874111e624cc49c8647125e0c546e48c371a161abc3b546478c8e249c60d85d90bc617b42fc8945128624dc2cb817f1a4616ec67683e9033a2ff469f867c9837249c64a87150e7a233446e81171d5d1d9e323835106ae1d9c2f185ed0d6e24b23b3c715192a1cf446688dd022e3af235bc4d7128a313c60d89368d5f142c357839f0742277435b876719ad1abe427885315662aa43c686af0e79191e26d8edb12910c7676f86470c920c7276fc6ed19561b0c2d3843f06393b6e76d8414848f232c46a8ab314be091c3c74edb89b624a438a8c9504b230b446a88cd14be237408b8edb073e3b7618a8ebc9db71c5408b83511d7901fe019807e9cef0c5473b4ed78e2a144432787688ecf1d9c47647eb824a1faa3f2c04d0fca11f25b7c7d510162dba765c7530eaa0b4a760c75706561dfc3c08e5f0cb6146c6c84ae1868219b45708785132714ac57d48ad92c6264c7608a9b0162)) (q (ReplayFast.packedGroup 6 0x5940dd4279890e09e461844798e8a1d0c23c46c193a614b453a44799586277469342e385c611e227fc4ff1591172628885c88c8f1d7471c80e70f420c1c2518c0102ae1c2a319cc010f41186e3188d4a8b9319543b74579963e2d14453447f879a2eec56185110c9e1dba1e6c71507990f762888818879b1d146fb42bf83be393a0fdc65b05a503f61768c1e81e71f9c2dc404f800200ec7458947009e0c4403386650f6e1e144c9877e80cf1b044a4404f8002251c38d804f00763a2c03380fd03f624a415f80f311aa297c1cf824d105224aa15fc7550a36205a0fdc067007600044a385c91d1503f603380011ad9019e0008947127223cc388871b009e00ec745894903f63a0c62784d7126e019c4948d9d128a1cd42028ce9170e248c1f48d9080cf00ec000894700ce24ac3348e8b0e361c440278939126623cc4a481fb1d06135c49b8489189e1cf42ec87410b4a05ec1398c2b079a1b5c1f48a5f0d020e843c6812311d623745af8c370a0e142c28885810cae154430d8d9080cf1c6c388804f1d1615a449c893311e625240fd8e8309921d0400080fd12523b0c73e8d9d16be30dc6cb884f0caa142c2168ab319aa22c43c680670d2503f67458001128e1c6c388804f127223cc4a481fb1d06135c49b8489189e1cf42ec874111ea00ec15f80fd04d60f3452f83a10246335c0bf88eb11fe23745af8c370c6e141c2df858107d215446c843cd8e8223944788b5f162e1e3215fce8b0002251c38d8711009e15a449c88f3129207ec26b89370912313c26489270076399452f82be83f7249c01d835106ae24bc49681fb17ce24a215fc60f0e8223d449c89330ad223944788b5f186e365c15f86370caa141c285885d0b022214099854f04d63a7c3c542bf8c1e150c2a885590f1609ac34085790cce19646c8424787d238020fdc351125e0d5c496829f0692249c4a48001128e1c4438d804f00760ca471c80f3119a23745af863719da2d143068c1a81e71c4439e8d9d0bfe313c4a289370b2e33a42a08d90807700ec49e403f8e1e1c6c2f682531a421cf201dc943007e0afc0008e8b125a251c079803b0f6e249c2978343196601c632387848077252438d88f31272249c494803b0c66276a01dc001128e1c4438d804f0e7a17642ee85f3189e251449b873519d210142448071170e248c1e68d91007614b422b824703f6213c559847f0ddd091e1888319125605e46d541fb87420e7c09182410b021b5c2ac8b4281e700044a387110e36013c74585f50e7a235452f80f315c220a45a0892e81e71c4438d804f0bea1cf449c88f31d1615a44a487411d023b74123403f807e0afc74589430002251c3db87110e36013c3c3839715c220a4497892b0e9a0c4c66d873d119623544668ab314be2ba43c6839f132e1a04120892901e625140fd8d43126d07ee2ef81fb07b9336e2ee85f5128a24a4079c2ed01e500fe4a18949127223cc388871b009e0afc66d892f062a3a0c39e85dd007d3a0e38d89da99b7250c49389491d62336a6e6c00d000a230a66dc2b50e221c6c0278cda857f24f400082bf1adb0d44745892f15c2251a15fc9431cc20afc1a8892f12923ae449e835706a224bc66dceb712921d04496871b0ca23734527803f807e17d4176892899ab335442e8cdb1ad9373638d85dd0e7a37344664e75899e27ca0c9c2b9057606540c98ba69cb31d5c1958782981f144432b49a3934612c41f38c0e9cab1c142cf8b50812f0fac210841b012e02e40294e538d12279a722c33f12c138ee3a08bdc9c5b13dc3a988f90a6e25824f5c9eb12f51d2e38087530eaa1d2a644c3411911383e2638aa50a09380633385be98f72d7c61b844b09d231ea6f4c5090c852f9e14f817f05da2f9a6efcb5f186e365c22587f48c87195432188729b531d7c4904b5d96ba285a6b1c6670b6d355e3b0870a9a2f1d841f84ccf8e4e333a4a7c0b7129d33c6194896099c72a6c3fc4c69930e2642618c66f0db92fa655988310e9a355c5aa48c5816602e44624b5d816e25b25a8c9a31bd12d2e05988a495df02cc70749eb816e25324b4c0b712d1092e1258cf693770acc14d87f8931b1c4c3288be8931326d44c3c961122f011c3fc48ff8b3238ea47dc757122d22ce0d282ca902f1edc68447fb80620f4a3f7c7010ebe1d843a5c3f10961191e3358afa8373112c401403f8e36191c3c38397128a252439b803f037224a430481a31db106e63a0893911e61c6c6188569192a1c44493874b128618042cb8cb7037224ac7628329125e0d444cb8247109e2a1c55985ff189e1e3467889368e97249c3a0893911e615a438d85f50e7a233446e8ded12563ab44978351062a091a360c3151d6918ce18a8eb28b470a34418883d15661bac5ae878d0452188c5568693096f205c459446782c216442d4433185da0e72197c2ed0e6e380212ec2ed04ba1ce41598ae715de03340168ce2863b18cc0ab85a2819f1d5c1958299060e37cc17680cf05662b9c577802d015210da12ec2ed16a1033e3a482ed1a960b2a063c02f193d02be0578e74810f202c00a8ce28003136c00040339c1627aa000c71b192a031c000884f10a620c455487110e7a23ec42a85e3006500de4dd89b91b5226c2019c4d7125e313c4a18937128a3a243754001992a1ab43a58033063a031c19889291256) (ReplayFast.packedGroup 6 0x31da6b1c48d00de184c36d8dd1168135662b88e2a9a9f1eac5864ac78e8a14243b446b78c9a1fca1b3c3670d6d1fc63a68ac684070c5c3f8405780ae080a48ac2991229350e16f8c2c8b471c843a38361181e17d42d188db160535061598707006534be14c8bc49a4f1cc43d04d1384da0f02509c72105c2293a116c207045a07b24b4c3c907860dd455f4945928a25a426d8a12981f19445274bb3893212b45d941b98e8e0c541a5828d05b61c8438688cb11aa2334418883d14be051446e82bb05f62e54527876d014213bc0dc41018e1a1d1c18a82db0e422a1c0a288e50ed61db4225834b051a0aec06b884f107a0bec08380a109de200a06bc34b051a0b6c39082b905761c343a383150eda23a41d0821f010a035c080856f100905161a5828d05b61c8452f87db108623a41d082b905f22e5410f8085036a36d40a2404f89b6013a2b8c73d11a6227c46688dd0c9a3604527876f0d861d142b88c0e995f1964333880a97671c1424d8bb307ad2ffe3b68de90ed5089e4118a5f073e06ec0e18103044e01fa125c8dd15d205944374193995e0e84125839e800717742c687210bee1cf446588cd10622ba42d380210006064a526ca4d0edd2ede2cb8bb6955f18445574bb18c122ec41ce43ed801205dc68943e787da0f9c5ff46538e0a16844d1444989a2258a21dc43b002a202c3ea83d307ae12c2102c653040a11242d5425b84b607025f4c36117d1277e3a689de948f18345234d178bd6350226cc4d91261342e194895499831d7c68b4c7b84b609245614c5b8e8618fc3b44c5990be21e2608c75d060e205c3d04c0b891a1b6a5e5c3510e1a0c54359c7410e36232c46a88cd1566297c46e8bf70f1a0e7c5af86b318f52e2e39a84970e160a6c5a84b87968e1abe027893c86cb0a7c357410986ca0bec084878e9677135c3a5893c96630c9470d4b1f8a3e3852434c34102e621a410c4301860208dc0f54b198bda1cf2575c60908071cbc2014ad18cea19843ea4ac98f0a1e043aa88688cf710c421c867a95071d5c3c04a798be2224c554893b0e7929d63af878893a710c421c867e9327149c25846ef84a21bba489c899156637546bb8c911986062c1fe83490a8638620b6c19b02d921be328886e91fb1d444c94887869634ba3d3c18702ee0f5a396cb8d02ee061c1ea46c18222034a35fc6a712e60ba449846a785ce0b9449446958e8e20e2319c3150e8e1c3454388cb11aa221c46645fd8e8e2a1c52788cb11aa20f452f82f9172a0e7c10e81f504c105360a4814d059911e614b82eb059911a62348e410d290916146834b102103be1a982451ae1004e26d8a17002603bc5e5430f968a1fe2077c4db061e267c3d8806b09b6155c4c88a150c9a0e5c6f587330e1a0c6414b82ed11fa359c6d78d5900da11e43b5873f0e8e26d41c08b1906621dcc3538c01087203ba23cc2970e1a23944708a5f155235c41a483311426110638e8ad2861f136c4c8839709c2283c3d88a151bd6134450684db0e1a2cc44da82990eba193418c87310aae0c3c3d483491ae234dc4298aa91aea17642f18af514250c3e38684db13b224444ff8681061e235446688d314be237444f8d7f074a1dac3b786bf024a110423c430f8aae1cc426d8d7510aa34dc2f18a111426165c60586a3033a2e2c385401389b6004c03542a38e661d74319830e81a3199c36e401380261ccc26d88fd1796136c50b82ed052e36bc6ac806d054626d43a3870d13220c641cb855701a228546088deb0c9a0d242fe876a85470a5c399875d07021e8c3d082a3059a157430d80ee81a31ccc26d839712260a5c1768daf0e66155c6ac8b1101a21b041a38d671cc60aca360c1390d82316453a40d18eba3302009c4db142e1c344c88319072e267c2708a0f002637ac59889b5053203440918961065201ac3ae84db0e62155c59d8b87070a2b443d38d3681a3136c4cf83a510a6134469b8aa9141a03446ba85e31425004e26d8a0f133e1c8450b870d13220c6450a8013136a1d1c146834b15061cb415c8a0d03161cc42ab8c5b16222b241d089610246274c53c88f908121d6c28e8b1e95931c3442888dd0eda141c5648d368027136c50a8a0f002601ae2688a0c802712cc3ae84db0aae2cec6d08383070a2b44035801312c10d164b083451b8a2bac3bf4ced818a287a675c499010d336e3308e9699ab03144b14c598a3a23e2151c2a318b1320e3228a1098af2efc68581ca98630fc46b14c2b834633aa607c4410fe92a0e3a38319106620c441f88dd109e2a0a53ec0b71429157e53e805b00f103962af80e484bb0a3440840cf853e0c2412e80ad019d2f9e18a8952976720842de40038522000a5c3c383060e08e43d44b438d0236ea077c30f060e0ca40774b41891a2eca58fc49d0aba383a58bca07140a196c5164b1382260e2a570c55f0f452b263d88c5694f31ec424485570b0d279e1e687150dda16342c9876d181e1daa14ac29501c12776333860d0da5276e53c876a892b0a5c0bc849491fb0a5c70382ed11f9274e2968c828027274c53a851d0d821a6c009499386861e0a491cb130ce22c7a47ac66b05a5229e45c89e6905305a42d447e78e661e8c3f382d49033397c3bf8627010d205e31882390d4d021e21d80868fcf353c0d6801102a61c2c27d84a2810f1f5404346ef8be2))) (q (q (ReplayFast.packedGroup 6 0x15f44a0455b8ab625022aac5551281154e2a989408aaf155c4a045758aea2502242c4851281149629289408a5b14b44a0452b8a5625023d8c7b1128114a62948940827304e44a0452f8a5e25023dec7bd1281149e29389408f6f1edc4a047ad8f5a25023dac7b5128104ee09d89408f771eec4a04b7d8d322df275bc65f16a53ad63388cbc9d671c043a98755118d3ac639a84050ba537ae6f58a14999f0d846674b9389022e4a73bc31506a239dc3598c469d5f0c544744ead8bd20644196426384e2098c03c4a6f84de0ccc53749a38eb6268a57ec111021e2bf2261c735080a130a11cc17b0cd2183c10982390da90afe19c82bf14c5304614f83810e6630420d8c23d03613a9e3a0871d0bba303a74fc7371bc939360c58da482bb05740e080490fa515363d98e4d0a9a13fa74dc60d15ed35663a08a4e95d7167c0ce8aea951b1cbc0d38a8c98b310fc1f28c5908f9283e34085d692cb0ba461688d514be09442fd870d0632136c6ac494192ca250405b84db141d3a5e0d381589d2b18445d44a6593da2992748ce890b2e30f42dc822f15c9305e3058c168a9b298c2a64e8d83d210da745c1a305de09f45fd8a3317613a26300859708053a0e397869d0f4139ee2cb870a9ccb0d846484e558ca21da2396c0b30e59393e3008abc9c83385c05d4e3f8cca2f0270fc69d0f3d383638782e5121a29e44294ae194ce21524d1ca0115c201e2463c8c71345054e37c81530599272639b81a30e9e126c4e44b758cbe2dd25b6c59f0e6e0a84385438b8e66383218ec919063a2db2118c7a10f3e1b5404d8121144608c4513838a9c3b0db41844c518cbe2c320ffc1ff03f21aea569cc5115a5386e1e1822f0222026403c47898022078c023878892d3125c39a870a800b00144b44d13800a344a6b6c0051ad931de0028c76976700145d947a7800a1e9a5c5c00517150f9e00283e697d300145f447fb800a1fea2afc0050abd315e0028c5681fb001407e4e0f800a383a606c00518192d460028b50983f001460f4b09800a2c226d1c0051b45037600280dc95bb001456e4abf800a2afa53fc00514fd29de0028a7694e300145384a6d800a29b2532c00514c9298e0028a629a7b001469e430b800a0c2a135c00504d529260028a48905f001441743d3800a0f4a1ecc00507b110d6002843495e300145784437800a10da1ebc00507ad13e600284f8885f00142174905800a2412492c005124928ce0028a32945700145154a27800a289a512c0051449288e0028a2294030014500454d800a15324f8c00513e129ee0028a7a93db00144f6446f800a11ba4f2c00513c90db6002836c80f3001403c41ab845e06aa70cc8170e5d320e6418a149c2b38fc4a84da19b422292709c32b1505368646184db016e22ba4c9c71b150d262e00288c307a60f5c26d898b132622ba6b1c6a106f21e922e0c5c11b4125162e08d62863b170418e48178b82205a1b2c36512892ede5db894497172e2c4a24c118b8230425d8cbb112891cb6396894495d72bac4a2440388062512654c5c119511f9e2e087e6985730ac4a249239246251261dcc3b1289333e66789449c1f39544a24b899712251257acaf51289381e7098944865f0cbc4a24331866225121cec39d1289380670f894486fb0df44a24bd997b225126ffce1d12892c5658a89449bef39ec4a2412d825a2512560cac112892a9e553894495272a4c4a24bc3978625120f3c1e7128936666cc89449ad335a44a244c5898a25125edcbdb12892e4e5c9894499cf339c4a2474f8e9e251220fc41f128930d661a8944939327244a24985930a25124e6c9cd1289073e0e7894495bb2b744a2497f92fe25125a7cb4f12892ff65fe8944982f305c4a245d58baa25120b8c171128936e66dc8944996f32dc4a24d618b823582532ca65128931ae63589449937326c4a24d6f9ade2512614cc29128933a667489449b5b36b44a24bc197822512585cb0b1289304e60989449b3f367c4a24bf397e6251225dc4bb128932f665e89449a47348c4a24c3d987a251217bc2f71289275e4eb894493c327844a24c9999322512602cc0512892ef65de894491af170446b4b8d971a25125cfcb9f12892e965d28944960f2c1c4a241a9835225120d0c1a1128906760ce8944834f069c4a24405880a251234fc69f12891a9635289448d471a8c4a246998d3225122cfc59f1289068e0d189448e5f1cbc4a247358e6a2512304c6091289181630289448c17182c4a246158b82185239bc7371289180e30189448c0f181c4a241ad8b8206b20d8c5c10361175e2eb89448ba317444a245cf8b9e25122e9c5d3128917362e689448d3b1a744a2459d8b3a25122cbc5971289102e2e0840a8d57170435544098b821022300c6011289185e2e08616801b136c006490f85320c7c4874de98cb21b4a6eac8490635319e0258c669b9b060c2cc8da6801f17dc01085a6801b1fe44524005801e001400688a5001e373426d87f89ba300540f84dc58bc620e244ac89517b912de25b86969b6b191452744ff8eba1e843d18dab18020c1c18282a709fd36ae00882a509fe0c22133c2671bfd080e3a382029b4308fc3554d7f8e661d441bb87af0f45240619d890095ff143457f4cdd86763372689c3231ada04dc531836d1a2535b61e183c905020db263bc7311402) (ReplayFast.packedGroup 6 0x24e402c48d79272354a401c939100522fe49c8c9686d324e41b448bd92722b0a32bc9390cad1fd649c87f4917724e4656442d927210b23e8c9390fa1217649c885c90e724e443947d792721f5a034c93900d11fa649c87e890db24e443647d392721f4a402c939174d1f8e2ac85848eef12142c44775999e232a2d9ce0103462a64203442183462a9a0dec42109ae06f220ac13d146506f621081bd055a05fc68d8337055a05dc0c380430e2a2f5c3aa87530eae10543dc860d0f0a11b43ea8d3f0a5510560bb818702fe105426d892f118624dc30185b50b6624b22dac2df050510860de82ad02ee061c0bf871517ae1d5c4da897b115e24f4174842113e6180c3068a150506267c2d9c2eb11ad108638a898a837b0ab40bb80430e2a1d543a986ff0b6e1fec3ea83e901622dac5364043855a056c38a8bd70ea21d543a987570e7e1bdc2d286370ce21ddc3328a050b6626cc33987750b6a23e43ea80151016263c00088bb07aa261434487e308da178c44482511b261aec210834906c222fc02188bd104606f40c584788fc71d4c3aa86710e2a135c47c4773824616221dec33719fd0ab63b986ff0ce216f422a87150eae1d9447e82ad0f0a1f8c5e383bd011d1f8e5eb871b11fa0b5c37f87730ce216e42ec88050e221cf44658ab30fc61c543ab873f009e25cc4d68d55176e0bb44e78e65132929b64f9898b89c624f247ec7e30dfe1dcc338871517ae1d5c38182b3161e0c4419b88fd136a25ec4e28d55176e28546f5889d13030b9c49e48fd8e060acc19b86ff0ee619c42de83e90e2a23f45eb47e397ae1c543b986710dfe16f41f484550eae1f8c15687851732201447ec04f09b313644e048058ee61bfc33885bd08aa0fa438a89f31a6e2cea3f1c70305660d0c4b0804f19451dce3aa87530faa0054405898a8e9705dc3b947158e2a1d4c3aa83f10dfe16f401681770e961dce059842e8e971d543a987d513151c563ba874a8b5b1f5400a880b1b41157e245841c857f298c13282be8a0729b4280c3c307920dd44174047808e0cfc00a8a5b00be32ec07880fa89f705cc19f8dc114b50b563b2808e821703dc099813900f2077c085428989f6260210fc5010a061c2a0b6c0f7043205b410b41e5867e318452d41c78f9a0794117821700b60a220b6ccbb0132157a052c0a5059103e63078a9a814b24ac05880b5094a136c35788c3129605cc05289490ea2385c65980e59a7e1eb2052c93901ca18dc26d80b50162230c023892f053605cc25286af129623cc19f8715062a1d1c07c8929014a0ad439982e505821dac2cf81a711ca23843e6815914be208c4498aa903aa077c1a6816d06920d3c16a81c70dd21c7c49f8dc3007a20846e8807b128619bc3e985f5128e1f8c40984d70b5a09640268140838f30b454389470bb2100a0b6c939062a1c543a3876b11ca297c1a688db107a136c4ed82fd01fe134c72d40f992721d1c18a871509b61294357894b11e61dac46d88e5106220f452f80f9125a1c8416d834b051a3abc26982b913b62e54042821f100903e614d82ed0e66066c3b98e11144e05b426b8051126d039626d80b50162230c023892f094a1abc4a5833f01ca23f44a4871501f209cc4a3824118fa0b5c24a81c7125a2d146f08b9c81f3136c05a80b111861294357894b11fa252419f80f9014923f60b98e1711f903e626d84a50d5e252c49482e501ca090405a80b11186011c497829b02e60cfc18a8aff074a048c06f80f9042e07940ab84c9127e370c6c88d3f0a592bfe26d8047125e1d1c18a8711094a214442988dd15521db457f8d9d0a0e167c0d380df02b20264099855f83be01e2052c29b0149039626d80b50162230c0238173094a1abc4a5833f042608645d581df03ca03e46e88dcb0abe039424e8c4e9257136c495446f85e20cdc3d78abb07820f0c13e826908de32a43d24edb83162f4a76cc13500f13b4e44c88cb0e793b3e53b8a33033e11e2766c48b027a161a0b7c2ed052e05bc0cd87731c2228cc55f805103913b1e1728a869d8b155c2bf49ff880a106a4aec48908350ea614b860502fe2f1419881a30752072a49cc95d13fe136c49c4ec38b2e05fc30285b892bb02dc4ae4ec18db607142e84ebf891215442028ce907ce106a6f3c6030e5a0fac5c68421083605fc0c38de69d7b101425e48c7918e3acc32d877c95931e043c28ac90ea61d2c7434eb989121b72584c2eb16113a467598d638a4e1e0264ac57f0b12045409e864780f227b434f86da8bfb0c542fe44ff8c8e13fa556c3611559319e3008e90981f1d0460741098e9a04222f5c5eb18cd0d9e3938366986310c4618454d86e21532151c38105450b8e18c82e295fb044c57e49df8e4e277a3f8c7270fe10016177800498b71c4c62d49dd8902277261cc7b31ac52bb63078c389283149c57647bf8e3632522b4c5690f7d1f0e2b487c28a7f15a429f453b8ad214ea29cc5690a711f162b487c48f8f15a43e345658ad215922b1c5690ac514f62b4853c8b0f161c4a045818b0225022c2c5851281160e2c189408aff15fc4a045898b12250209ec13d128104ce0998940826b04d44a045518aa2250228ec51d1281146e28d89408a3314644a0448f891e25022bdc57b1281122e2458940891312244a045778aee25022b9c573128115662ac89408afb)) (q (ReplayFast.packedGroup 6 0x32e443d88f88217055c188810b13220c6450b820f03be207407d420f9a7e04e20abc3110216264418989b50632285c3ab8299061a055c0f487f882af0c440858991062626d418c8a170eae0a64186823703da083c004814b02ae3964159845f127a018c47c806d05aa0b1473c849d00d50b563ab83971dca0e4a0efcd9501f614dc47c410b922e0c441cb89b5062a285c05a87f9092205cc70b829b071a0bb416a8a2b022603dc108821910d2077c0ab866d0722370c521810a871b0e5c1c687511dcb34fc7704ee38f5626fa770c7ad0fb93b7e3a887ad0f02397c6504ed38b4a1c3458c8a1504fa39c439e4b198e1a2c622d1ca0114660db450c899f136a3a9c2d14e8d8ca217da2f5ca110e1e17a438e82df0d023b4c6dd4465866e285a121c191009617ac68b846502c6090c127880481cf0d241b089b5064638e407383071d1a23e276ec3231d7f04ec1e24acb83220a3416e85eb15960ae275ece8112c13ae624785869d0304ec28e85849ccb1ef4500857b1a5a2582613c66f0cba23e22bdc2770f7a04d403c86a11872154c2bd8c270db219bc47c4e5d891e161c2ab8e5b9c5e28322fec28d0e422a1c1a588cb11aa06e44188a5f17463abc1d080850bf9391e3d28733144e1e7c5888c210eb623e2364c23700f11a563d886c9091e1e7c3d287331402288c4cf89c5136a0b6c18a86949c87184c75c4e1f8e62155c3d14dd18cb2199c47c44218e6e10824c4c9c5062a26225c2c44b0c3a195a569c7410e1a27a65698c90924732c43bf47dd92821e02357c997138a0b9438d86af12462844387873d11aa23344118ae911ba27a41ab835106b20d6c4cf89b50e6e2e144c88ded02ca093450b8ebb0376070c3ab89f3031601243038dad0fba377c6808bf186562fc25c2c9e9138a0d444c449e9938a0b9438d899712462844387873d13b227a450b8e8117962df64c4899093d32714172871b132e248c508870f0e7a235441187b716fa27cc02589e9132225046444b7d8f6e2714172871b132e248c508870f0e7a235452f88cb156612243038b7d1bbe374439f87550f1a16b43408b849bbf146c29585ac9ba31df43c0866d0622264412684d492470b943008dd114d6122449189d90e361c345438dd90d6537466e88d369247285c02187b71246377a6e8c4891ba2165c2a088f919d201aa6e8c35b06b21804172891113b21c6c21884e71bbe285c3a08a871bb223545278a5f1a5237424cbc9c505ca24444ec8787036617642f485fb0bfe39c450a89f30b2e15044cb84891bbe285c3868dd91c3e23e427386af0c5e235446686b314be23741ac835b1a522d7c6e8c7d70c86374270fc5fb142a17a42ff89f319d2387c5064e2f89a224f270fc9c51c0313445c34ddf80861edc6848b7d1943146c47c49978bd206cc73885970bfe27cc2fd8a150a8217644e282e50e36377c50b86651c8615e40968991168a1fec6f089b506a2265c3a6884f156632843c68de9941a1a046354de186563964076889d0a75377e0d98e710bd22714172891113b21e1c3868dd90d5e18bc6e08dd09bb30c646e8ccb7132137063a088d5119a1acc52f88dd06b20d6c6c487d71535364e3af876111f122b645689b69b1b18bc4a543ed8b360fb26c1c17707a9355619a813b1491354e2448607080a191c4ff8589084630646e34cf7835211e2323c7bd027a04d4323462f85d21c3427084db09a218bc67b8a191a6e283462389931b3a28542ec8735080a122467489ff07d223e424e8551097933de17480b714b933be2948a5c98e723fc6394cbb8932146451f462f89b60ba438681b3195a36743174cad943239c44c9462f85d218bc61684d109c232b44c985f518ca30946548a1a995b25d45108a3b1953125c39a8405195212f2317c4d109b6138438c871b135625d450c8a21092e101425e8551195a2d4459d8e0f1aca069c1f3862f0bad32b6294896e9953181c75f4b7380862dca64bc2970e6e1c2a646c6991bd131ee09e8281078931463978e1e97ff1cc43ac8920974f1cd424b8ebc973b0f9442f886c97171d44646410597ee0e7c1d084e9020a095c45e4b6b8f6209044f8839f0ab633ba59dce0f17152c3e18c83a50c9a233446e8e5d0ae12bfe12c83a48e2b1c5457f8a168e2b141c172870d161e1474296871511f2138c4f9860300d627642028ce913c2285473b8a18961f0c5438687470eda238455489d91222236c4188101133e133426e8a0d13e62e940d387f895ff34fc297489d91f220761948e470ff11c56294893c837b31440434043808606f438a82ad85922712021c7530eaa2f5c2d682ad02b61c543ab86ff15860b9402185e90306013c4da8991049a0c4c4cb889d10a6285440e8541038627cc02586ae958705fc027897a80871d4c3aa85ad008632f438a8bd7009e27cc27186ae927313744f940d79272035a0aec93902b9259649c8964953724e45ff4145927205120c9c9390325089e49c8226820324e408040039272000a0dcc939037115c649c85708fbb24e43ee4a57927231ea2fec9390bf918ce49c863293cf24e44f346439272190a502c93914ad11fe49c847e936724e46ef49ad9272360a3f5c9390fd5263e49c8cf680ff24e403f4261927209821e8c93907a1049e49c812684bf24e412f4985927238ba4b9c9391b1923f649c8dd880b3) (ReplayFast.packedGroup 6 0x1c8444889c500be0b8449e405f80be0cfc2d8870d136a1d1c39e88cd15d223743b4850708c20f6c1ef8bab04ca09bc53180df12f50f7e0ad818307be2842448c721051a24444ec8981069618ca435c961014608542d8830b142e261c4da8747071e271418a89811af6293c50c871f141a34fc2968ec48ffb1c8416f8a4e8df30b5c175873d0d931c844cf411382261b2233cc737052e05e417681a31c22315c3058a6c8b6317ec2f685e312f628440bc8bb6842b391450a830b142e028c4c389b50cf217642d882150db2114c3fe8218842b10cc4c380a3042a017c4b046cf85be267a33cca1508660c2c50b80a3130e26d41a285b10daa1b7422982159d5608522d8ca150e1a1d1c139827712f6271418a82e505821dac52788e50e36297c50c869d1a7e2daa1a2c3451422060c5e08ac50bce0fa44f943458b4a17cc73889f304e62f42185c3410146082e3bf8e2d0f09028e0518a170cee198c1a288f88147261c4da87470146060c33486750cc2285447c820b133e0a5c6b989c5062a0c2c2d8897b0bf60afa2d8c1831ae627143348a1505da125410681cb034626046e2430b8e1a1d1c18a876b11b62acc2ec85b1057e25ec308860513e633242678a191b86283215fc70d0e8e0c543b588e514be27641728e7704b20b044038a19156a1cdc1a4875b1969082e0518669142a1c340c18987136a1d1c390820b0bb20c2c33c82bf12f519e63a3893d14260c544e2896105e226ea185c72106220ccc52782db1389082e0518669142a060c4c389b50e8e082c4f985f9061625ec33c8683942624f233cc311062a3504250c2f113890c2e4f985f90e421c340c189b50e8e0afe16f8c2d057e293a105c0a30cd2285433a866111f2261c105893d0e1a060c4da874705c20c2c4bd845109421dac2688dc511b628342cb8ccf1b862862250c311062a2f144e244518e0e0a7414d8e95115d0c2e17087210e1a060c4da87470bf630b450982bf919a0c5446e89c512c21da428380df057e1fe2105c0a30cea198447c86f90dfa082c50c8dc31cb5082e4c389b5014619a450a8361127a1c841708ad30e6a01aa051c93d1422028c50a8451138a082c4c3830b02b605e44bd82e90a26141c06f845f92c234fc09d430b92c21b3c50880a3142a17b422889c50666082c4c389b5071e267c39082e10e7a232c46688d31062226446e889f169a117c1858a7f026220ba22fc20b014628544c389b50e8e1da42838451138a0e3c4cf86cf142217b4199876501fe24444ec82f112f6037c531813b077204c41d88ac70a1e1284262886b0cf208d422f8210894336ec250868314ad21ae3978db90d4a1bfc3d285cf0bae158c30cc4050c311b3e50880a3142a17b422889c5130e26d450c8961071e267c49e82e1165a141c367886b05e225ec06f84e1027521ae19989ba8d9f17b4170899311962acc4ef86850fe213a44668ae913b2056c74784e10fe91a5616b8a1905c218bc2688d37133e25ec5068add0c431ce44894451814628545088987136a1d1c18a845114321c6c01d85ed05ce293a228c62108b611447178a0d1a7e3b12310c20b130e26d418a8747014628543b588e115521d9407f8a1111f2189c3ac8855133e1ccc3cf8e5b0a07210c2ab40ff886210e433c40a38146267c61384e71422261c4da874701fe28643ad8621138a0c544b089810a0625ec3fc8aeb0bba20e2281c5f50a0518861998b088a070b04527869d0e3e347c50640ff930e26d40f98961071e271418a803b05ce0d4407f438f867e0bac28140a3984e139c356820b1422261c4da87471222276434a897b05be1c842fa85fd138a1b3c50c8cad1d5a0cb446588cd031e06344188ab315d223744b08b5513be1da465f8507014621ac287813b01bd028e41e828d0b1e188c31088c10b5222a401080a3071d1b3e4ec8911130e26d435682df0bfa271469f8c270aa639942478ebc8d2b28443678a191a7e309c3ad86ad130e26d448889d90aa631442ee8695127a0b842fe8ebd138917f618a85fc8d9f24f461388430e42082c50882e10d9e1cf42688d37061e1774506887f8e6a101460e46cf930e26d41b08179184e232c466883115662374375866b16be062c4c48da512c21b3c740484389c224f21a2c755068920763ae87a3060e38643d247fd82e637e2392c9c50e36265c76346b58e362fda335c5430aa6154450c872517ed15ae4f886d88a6f04d409e80788a27191431e88e10ed21b9c3768b191122257a248c55714190e363ad869d18a2347c735855285ab285c16a8cb312c10c3e2688d3709c2283424482fd8aa215fa16aca170eaa08dc6588784852b010c68442378cd623ba107c397132e0b9438d8d59181e18dc3268a11142a24f40efcd370c1a0c3a07fc7410e36271438689d902ae2d7c3b6844b01fe213c5598bf70f1a18742b587f481ff112c3a0871b122227641d0839f010a03fc3c68cd70c3a088c45e40ff889623c4421856f0a261fd443f861f0ffa0bf417c80ff0529055e3a0871b138a244446d88e511c22acc52f8aa90f1a0e841cf8a8719ae021411189970d6a0982085c0e91c721d840ab810b13ca365207aca1516b21dfc3c08e5f0cb63282037c06d00de0e5c1c9810b01d21d744cf872105b60c441a48397127a03d448b89910632285c7718ee1142a37ac0958adf1422))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa44c886490506060c19b82f1142e1d1c10188db11c2224c55480f9057e267c14b83310b1a376c2d3816902c2027c12083c7026a04f449e80791b5e1a5204fc5ed0e1e24445f18ab5073210fc20786811432216c3d28557167e027c2ad80d2857f1d1c2f6868281f317b43248a4f01f21b220c1c05d142a28440148991138a26040238182850701741888a15142200a44c8834918de271401f8183943224f44bd802905ce32c4009403f80760b9c01f405d80ba060c4bd82f1042a258213aca33027a001210ac9bb0162398a0c1ca11142a210c02e820b005226440c185ed0c9207c450c8377133e084c50b8bd71dc1071e2f6870f038e1cf2109c3170e8e1ff20c1c70f005226440f2897b02ca082c0c182030c7a2382105c2e91279060e50b81e512f61c3c014899103e228645eb8abb1dbe060c3138af3133d07c62f6870f16ce071e53c88d5119a22e44118ae9038d079617883c1078604d455f41c78c92059412881c30b561b0c040801d082231620c1c02913223b7c2628d3b08de25ea02fc2eb19fe0f041e1813b026a1ac455f8a6880bb210c508870f142a00a44c889c51bd60c4c49e82e7008e017c48684d5133e0d2407c88e10406017450b40f9852e17b43878aa914f21cf44bd871d0661017e014899105ce011c50c870f10a629e44bd801300bb2f5c3ee4047862600ae1a8803e8053017c31b8029142e0d04105402980520e3c014829700be18dc4c389b5138a01744b0833f01f2060c65b8597005602d40898bb7016216f410c87f912f60fdc0e3816d0e2a10c402340f980be18dc4e2805d00521cdc6418987136a023407c8a6d028b1a743038b9304621d6c3ac88f88227060c69140f992f60b944ec8a19179632b207bc69f0d3a0e42046c17905da068c3048273039501765368961130e26d438e8e4500ba25ec2f4805f062a1d1c3868ec7119a23743b6844b01ee141c46a8a5f0c6e0234508863f0ff226d4172834d1222276449e80df19be34a409188bd074a139c12084fa81ef26d418a87470e1a17a438e8ec7119a23743b6850711aa297c1728a1515fe048c06f408d8c1a338a030c34f1aa1017624a80299c8a267c0a280290e42261c4da828d00be18dc0308a15190616c431d864b011a25ec16f82830322044c6168a19138a232c46a883110462e8c1ae82bd06920d7c05e80f709ce25844dd8a89016224f40628a0d01f20ee410c81e500b903e63988a250ac22cd207bc91113b2295c45e81c1009224f2046c5b1133e258444884a1137501860a2802900be18dc03085e90bce17744bd89f3142209cc5a08aed01f208643fc88de80c31ab44c389b51222276403089c505b617f2030c061011a00a44c389b514de25ec07b8ead1431018613b808d028a00a44c389b500be18dc0308cfb05e225ec49e8ead143228042708e5c828b00a43908987136a0a3402f8637122227640ad818302f22844641897b1ce2191416f85fd1d5a271450c833304ee24f407b834914022b2c5d189f3106e12344388b430db100a602f8987136a24444ec8145138a0ccc046802906920d8450c81f10306320c07bcd3f01ed07c6262872f14de25ec199805f0c6e261c109826504ee09d44d18c8311f2165c01585bd042e0fcc22a81f1087a004405d4213898a017c31b82190056320c741869d0eb61b6422988f88057165c691802b0b790236199805f0c6e0b5c16f808c805327644888987136a017c0a289c50e42017c31b80291906060c6918a6c805300a44c389b50e8e017c31b82770426181c53642138daa30f43408a19119e264a014c05f0c6e17642d88a15196e0d140148e70828b1c84146870d0e8e0b6c18a834b03721cf40808145106620c4472883f109e1db417c82fb0742112c277861f0ade1fd2089c315051a0d2c16c881f100d028e2ab84bc811b25ec0bc8a6f04de01841e4405f8146261c4da81f30616285c3a3870d00be02344e283150ed623944708a5f1552044c50a85b11aea267c4c08dc502ae19e450c897b100e0afc1a484c511f1044e04689c51302044c4bd8987136a0c2c50b87470e1a02344e283150ed6028c0f98157042628620abc9c5062a0d440ab421384e6084c41c85e713e634fc72142138d3a3662089c987136a0c2c50b87470e1a02344e283150ed6238455488db106224444ec81b305820b943928cb702022864738899f0d3a293c723871f0a06283207bc277078a31ec2bd408d8146017c10a8a15005225ec13b83330616285c3868987136a1d1c22f83c914920f1406f82d7133e0d24283893d051a1da446d88e110622aa45d186f90c5e176461e40618432084c0468112805309dc199817905e2086467d8029011a03dc03042158666028c4b0821512f605e41788a6f04de356c1098113079108564c389b50616285c3a3870d042a233446e89610ed2141c06f8843027510f61328a6301bd085605185b10616285c386821504de25ec1ef899f071f0e3c4b043df8e420b7c39e42158616285c38680a30b621be4199845f0791017e4b0805f08e6028c10a85b10616285c21e870d130e26d43a383df138a0c544c088911b8a2f8c4cf82590cf225ea1efc05f08e6028c10a85b10616285c21984310e1a0e3c4cf8721127a0b8439e88d3113e1b0c1208a5b0ff1017e05182150b6210f41858a17130e26d44b0886b133e) (ReplayFast.packedGroup 6 0x2d402e80cd0a82364c073878d166637a2066c0470052264402b89c5045e165c30080cc80bb011c014899112c20c5c4da80b500ae271411782eb133e165c300805d019b0abc019405d8532011c2cb86010a8212246c98c8d01ce23e43358e8080b325ec31788cd11ba28643a0870d008e18043b58637168a37e202bc70d008e00a44c8891113b20e5c6ec8057143218bc6e086ae80af29ac3978397008e165c0a285410cb20e3447c404780522644508804700ba01643b28057138a26040668a19127a063c4bd824d1a7e134469b82051419063e0d98012819b0c64508871b007637b43a08c0f11b6176473885f3156627cc270848909a2283420289ff08463b046e3868118321e2c2a1857e80af016402e8a11008e00a44c880cd127a08dc50c871b00ae303c2f989f309c2354c035405780522644023805d00b2033411b8a1900ae1d0449e8a110ca21c3c35689d9062e08bc4b089b505d60bc44cf897b1ce232b40b288cb119a20c45598ae911ba2f3432087690de63a3c0c7834909c23b720c7c7410e360ae43c68bf7031e362a02bc7410e362844328870f048227b413e826d05023b4c4bd8e7111aa23340b28c0f105a23741888317045e1da44b089b50772141c48280e303aa015c07d4237819a016402e804700522644397869d046e26d418b827f13da0dec3d28d3f0ab509fe34e872f127a1ab450889911a7e01ac2ab8d1f16221e9447c85a3090e113c09e8584846f0c7c2a6422f862e258468989b482131c6c60740cd80ba011c49e82e105d2267c4bd82971d160cbc0d1860913e6369473180cd01f3133c50640dd8d9e25ea02cca17008e03e402c8bd70ea61d5401d88f9046e03744e2405981f2285c0238109143200ec4e2833719161dfc02c82368213285c02e80471962042207cca17008e1ab427080f882131d446428c510efe13cc11b40dd867a258202ecd3f0052264406e805d138a093449e82e91422262c4f980470212286403582058912155c39885870afe2c440918507040a285c28d852b11f10816387865106322ae202ec93d01ba0ba40148991142205944c589f3008e134469f8a0d091207944f68e8d00b9079609a85590b0d060e24485571d9a30e476c858680bb011c4c589f31a7e122406e86ad142e017419b899f01ea1d542f582370db1037649e897b01ba060c0f289c5040a0b844cf829714e22582102c1e5138a060c023898b13e625ec3098a110bba163438e870f0e7a232c44c82050dba1b6c31b86810bee171c0ad8e4c840b25ec0f289c505e2060c06e898b13e6011c2468a0118de0f020f2cd3f01ba1e1c49e802912f60b9c0098bd70306011c4c589f30d5a122472180f5046e1dec2a9857e830703744bd893d131627cc50885dd0e3a1c3c023802913220904135827d138a0b9c00981e51602048c09584890ab625042c240dd92f624f44c589f3008e284450c810f01ba267c1708183048209f44e2835702122b5c0958a84830724f44bd84e1030507964b08313137e26d20c1c93d008e262c4f9810f01ba267c1708a190c2628442ee871d0052264424481091c861b6c4e286270b8207941888337181e285a087c27f128903761768a19131627cc50885dd0b1a011c0148991108604244e2827d146607941e380dd026a056c07e4109927a28442ee871d0e1e011c356802913220b9c39e88cd11ba37b450b80f985aa32c46ef875301e903761888337131a285a05fc61304fa2f9202fc31714a101760238029142e0cdc524841500bd01662918960803f2acc41e83170e8219240b282510be2280c679882b127608142d586f300fa334400f810900b1011e50880291322285402389b500ba267c39080f912f633c40c18a1901ba27146f5835705b600ec05f8adf142e04ac3ab87dc81bb0bc406e896080ef0bc414c83c107862afc03b810f0ebe0c145c88ae70459060e50a899f19e203e44bd82990bda1c3c01489910c92060c11789c5121e0dc4178881d0782046c55f422f942a1d744cf8299005226441298d7511aa234c52f889f00de1aec4b0881d06121a0471c811b1a4e158a0c1ca150eba267c07c897b0bda1c3c0148183138a37ac6ba88d514be08bc037c99f05b60d24511839f00de2582117ce1f1cb5060e18f837103c903e601489911222027e04c870f05be34ec12881650e4217b432483df14f2071c46a88cd1172208c57486c30d76070c66386410b5611dc23a801d0d2e0f9443088b081330b7c12881650bda1c3c32481f116ce29e446588d5119a22e4476836710462ba436181c3195616ac23b847508f6007437683e510b223f202ec047136a28443878a150052264402e809f06d60bac6f183c315fa026453d8abf050a0e2c4bd822f143217841b2409f808e26d450a8a110bda1c3c01489910c9227146f5809f12f60b9453c88b90d761a041c58a19007613840f8409f942a27140148deb00ba011c4da8299142217b438789910c920bb404f8a1900760b9c5b388cd11a6237444f8ded0d76285c3448e6d065e029c731409f85320e04608833080bb011c67889b4808f285450885ed0e1e00a44c8864900ba027c0b2825101f2267c63789c505ca17dc0238a790e6e286442988e11172220c10186bb0692285c3408bd70f4103e62f686491c1a084c23289c4813f34fc4bd805d0622285450885ed0e1e)) (q (ReplayFast.packedGroup 6 0x4c50a80ad0bc61c7402089c51bd6026c50b898100ad026e0238d3f014e258202bc70d0632026a020c0470082285c02183371cbe015c3bf4041808e1c340098a15015a178c014899101f225ec0bf82f1172226d410188e1155201044b040f98026285401489910c9a02b438e85e31a7e03e408889b50e8e0c5c1058a4e8223141c3268299063e24f41748b2d14320dc461789610a5a227207cc0f90276258207cc961005226440098a150e1a02b42f180470082234c44f86b708e61622056c013008e00a44218961014e04ac0568111066a04ec5e3897b01be1d7407c41118052011c009884312c2029c09580ad0e7e044450b870d142a264432689c51bd60c6455a8be30ed61a0423988e511c2297c5548d75133e10844bd87731c5504ae50b870d142a2644326852d0a3a22744da8747062e080c08888e511c2297c5548041138a37ac7578715156a267c4bd86810841010619a80410df2267c05889bb07be2222056c0ad01f328645368029008e004c4218961014e285c0888a151322193407c897b04a204ac34086bb1172082c55489928257011c301859718d6396a07cc6030b2e03e2088ca150b2e17642fd85f912f627cc07cc17f176e16ec49e84570cfa189c635806a815b011c4218961014e165c0098a1500521cbc4c589f30c0602b42fd897b02fe30145db85bb08ae19f431389e10f3e105c2ad8589017704e403c40ad808e262c4f98603108625840538a170e1a004c50a8029132219342cb89d9127a02b44e28deb05ce063c18c897b12ca1b9c38f8de9156902b64b08843127a04ec26884910b05029e0218941196501061758040813715c458040578cbe23e44b085231965010619a8ae30ff1004e05389c51302011c0568665014e271404d8a1900ae00a402085e90025010605389c5008e02b43328a170052264418c863700ae044404d8a190082267c399829710721d1c4da838119e213fa056c111141a011c056860d1ce902b602380ad0176285a056c047014e2714020899f1302026c50c80f90e6608c434d8b4500521d94056801392f6004c49e40ad814e2714386802913220c6407c805702221ca404d8a190082267c3998297036609342f48d9d160223540918a5f1cfa0d243d187e7127a02b409582a30aa6258406f852d11f103e602386ff013628643ac875b11f215044f9811101f104562db844d0da5044604d8a190a06011c05d8041133e029c4e2809b1432015c0148991142e04444bd893d05ce063a088c70d06321c74399824d0bd20b946ce8b0111aa23340918a5f11ba39f41a487a30e7e1d74037c76d00bb141c06f4041814e271404d8a1900ae1ab40238029132224444ec82b50e5638bc5068731019a285c421855705b601042ec860f0bfa2a1c4bd89b511aa09343ae8a5f00de1e8a020c057013628647178a0d1086011c39885571622045425e84c1081212242c3857f022201746e888f908aa010208ac705093a127c6e887a70b7103b63218e30819b011c05dc6650086248a053c93d14da026c50c84d1141a34fc0c1409b808e026c3068a6c8137011c04d818702ee374a04dc09b00ae029c4bd85e9008e2dcc50b8723005223fc05d826d13da0334076863704163562076c97b0b7238945a286ff0e0e06b40f680ed076e0c7c70889b5133e0b7c75640ed99fe0acc4cf82d7075e3ab418389b4819b0a04136804716e6285c014899106220c5c1178961136a0ebc48282991c7207b46e88b448177011c47f809b00ae029c4bd85e916e6285c3c38029132229b449e82e90c5e232c46688991566237405d8311062e25844da82990ff22d143338dd11b2603a471c8e1d0b8234fc24786da817710343a0870d0e4635646cb86370caa16e436a86dd0b161a0424485c50a8e1e2a053ca6d01da011c3c3817f0c1e026c254827d019a37441788b7300ae043c2288ddd127a2f141708335017602a4055899f014e28cc07e83c7059e04d408a86f70a7a1412076c04701362dcc50b870d00522644178822f0f0e05fc30784a904fa033431b8b5f11b620c45c889b50316015c3918d590bce27cc375893d133e34fc26880fd0912079450640cd8b721b5411e8b648137011c536809b142e32c4523409b938a03344da8351130200a44c8809b0e4a299c73e409b938a026c0238a6d0c1a015c3c38ac311fe35844218488819b011c04d8145142e2714014899114da18345a280570f0e03344bd817f155e23fc2df88af1ac2113447c8cf101d9033618c80cc828b010c37a40cd841e258204dc0471ba224f469f830f00bb14744b040598aa6314202bc93d008e015c02c82d705ce0b844e283a9133d0166023805702fe2edc6e88b150052016450c8bf30d3a063c68f89c5019a101a02cc04700ae2c5450b870d02fe2edc6e886370052264402c89c509520bc40c581a3172208bc4cf89b516be2de437540598e821c6c38685971bb22d7c46d8ab309a234dc1878a0d09ea305a02bc04712f60ba402b8a170cca393c0218dff00ba286469f86ae80af25ec023860100ae271402c8bf30d3a03342038d1f1ba230f4633809b04da0a5c073c2eb14ed033602385970a82017432c88f90eb6367c6dc8a6480bb1a745f9860119ea15e202cc97b00ae271402385970c0200a44c88a190c5e1c6c3a088cb1566016418b822f12c226d41758299133e) (ReplayFast.packedGroup 6 0xc7c26383088dab062c0c885ff0bf617645ef8abd09b61b52394c2810dad141632c84d318961ef424489630a0a3a0236ac1910bfe1b5439a89f51bce283236ac1910bf617fc0c58bdf0b2e17d434586c9036e17642e98dad0e5227cc4fa89fb18621d0431788cb199e00dc14c896919821d842bc8caf002a1b52394c5970ba63ac43968a0c850b0a143c647158f7a191c36e85850aaa27b237cc5970866323424480f28deb247430c4113822618620bac1750c311bce00a880b0dab1f541ea447f91ba11fa107c1910b2e1d041ab81b5036e1764107878d11e2297c6b886cf95021862345c5ff0bb21a2c4fb8a1b18ca101434e85d08d9328845188ba513f91a2e7448bde81db0c646cb80ec89f3167c1ec40ed95361d1407688d685bb24fc26d8a0c82cf06442f882dd02ce012438986451a022014124868b0d750e2e0218ad882f705ec30c4327864e02e4059838b03c613e429f845b08ba085a217c42f086a14e2360c64d0d751af663a86b883af164c0eb46b791960f7a17ec48905fa231a358c5271aca1cc42ab87ad151e105c2bf46af864a17122d9c0431bfd073e2d981a3039d1a560b286188d070644395883111322a545458595100919ee13b861882d70c8430c4143828605aa33ccd7d0c31175651382cc84f309e430c453b90ca1f4a1b4c8e70fa50cee3e5836882fb2b9c577416f86761862049c967012625b40be853b02de254229dc2f10e8e19142f6892714260c5c30c827f09b625820bec09312da1d1c4b386450bda0c440b789511426249a0b7c92709a2136c271896312c2256c39c816f15dd024e1cb8ca302fa254430b8a5d11962acc418828d0e421ab42ea896f0ea21ebc0d78b8b1576397c57782f10cf21a0c1e0834914020ae409e8093031614ec56d867a8d0709bc55f867b0a7604d233cc3c307920dec55f46558f02240429a461785c2249a2eac17d12a22e0c4b18361051a1c8464e89df0d02249c1708a5d119620c415c818b0baa15be271895a846f125c5f4417d872e06cc0d783bd194605f4059823712c107f6328805e83f307f40fc8b60845708ac750449b808614bc59e40bb826602ea1fac2970e0a1bec24b849b09321e9c2dc85bd07e20fac1fa8437080e185c0d3856f18b9192e02187370c06165c64d8c5519d639ea321c7531c4101063dd8040898f2a94263463b8e9a333a039c899106217ec344819100e518ce24580510845187e2ab8e1f1d9a280230cc94f125626422fec489197635e43068be48bd7125c26145c58f763a422e1c3eb0c0615e22e0c1870e9513be3868b190c8a17b44668a4f15d2361a17dc35316b5065644c8831148a06541a98a08820f28ac2c340a185b61c841a5828d109e20c415d885111ba20f43868747062a0bec3b5876d020e0284277844b100516de3a3834b051a0b6c39085fd149e192c319457b8bea15ea2d8c4890b0d168e26d803a87a314bc1e8457b85be1c8427a8a868adf18c42eb45638f761e12039c0730a8630522a6cc5b0ed2193c43945478f5a2fd229ec59b054a1c2a282c5431c9238e2281c5a718c6163434b44ff9ac61e1438087531d0e12c227dc7430e8a21b227ac8cb10620b7c44381b881131aec04486b88973150c2c044938e4217a454a42918522124a254c0430f0112863de83c309420f02251ce1b0781128609a89ec892301b402a42f785ee18642eb43f78346182c1fb4301892e0c0212fc7bd027614a419940898112097a23dc2a1175d11d63dd8d6288df1ecc3cd855b13da1b62232c7b30eb236f2230c18b18e2068a22fc75d06c9114e24b86fb052e0bb457c8da288a32db46d1444d834e167c3038eb0867b182c19e420b8b36082a21cc4891bce102c73743658f623a0a180c405160e2a3c08f856482ab147c5bf41518ef61d4c21c872f098a1a8c4eb879f02420c040aa8011177a054467384b906ca149c251443d988e363451e401f862e1c4c71d88db11ca23844168893003d0eb63da83ac88631ef41d6c537078d043e51983ad021d104638486fb0936125c36082ce881f1cdc0d1860b08f20fde177837514662afc5fc43f3843e14121e8c7ad0f010ee6338865f0fa90ede672896c8753100c34e8607080e175a1c8c85707410e3e2ed858d0e2619143a388950b4d0e360278a0c871710dc21a842f0a7e10ea1b3c4d313e50d9627985628147125c39880a2868b126c1eb433d8b3e0674758420f8316176434085c30e6a083a199c4890b110cc61ab86b2861f1224369430b990e0c7c68542d5864a2a0c5988c2f162d0b0649882f112510afe2cb85b8854f187434942a38f722dca147c0b9118624c40d78928850f19943c142858d021742141cb0514b909fe63e8aee84eb0b9c493425b84ae34c211bc94d09a6001617787bb000a09d409a8abf078108ce177827d04661ef41e042338f7a09d2118c2f501bd08be14e8c5e831b1a5c35e40eb854e38740758078828f1f3c1e8815f051e06340a3416782ce3102107c5970b9d0126024825a8417184457b41718e6e068c3a784210c0a27245498e11093608cc135826302e20a1a102c7391d9d07b6328876e83cb05fc47f41d582fe0fac2cb85ba835b2f245ea41458c12068c6d6412b90ba399a088c5270ef903e63898d48815b0c6418a8b7c814f06cc73889971d12286204dc61312b900a64ec80291322))) (q (q (ReplayFast.packedGroup 6 0x297c41188dd092636ec69586ed12860d541a98067194a1db430c824d1c5607045a4850d00fd01ce36489430312252438685e905be1c8403984dd148634fc39e8937092e232c4668a3f07d6226446e85071c12124c0bb86ed18663452039c189129206442f482df0e4210744a38c2d119620c444c8a8b0b9612d449f8073182a155c4a5441d8d92250c0c489490bd20b7c39086d5083a252c3a08993119620c444c8ab3153e305236acc4f126a10e449e441d8f7a060c49b840908391b260c489490d6f1c342f486b39b76226435b4695880a1cd42e98c6b03161a0463645ef90622acc375878d0316283a2d9c7490c310d8e1288d5c85ef19243f9428f99ba18620c4c02d020f249c045c0b71a7d01c65c3894b124e1d441a185b2805b324c0168bd706c6252a016c69f00e22e1c49883370116041c1de82eb000a00b40c48501026a04f44178a330781062649482eb12861c3c4a385ed0e36186453481890c9209442f084f91582069c39b84791bca0d24497874d15461a0417b4107925a041c16f8dfd1251041e34f8b8712620cdc04589430e3601c44a38107127a358c2938afb0f0a19dc0598619038e0a3a083c071128e1c6c34f8b8712620cdc04589430e1e17b439e88cd15d2232c5598831099224fc34a81071916384c3c286ff0dee24bc31b86eb13be17bc2fb818b0d0224dc20285d68d2b2e1c083815b0d3e24c419b808b1286322c3c2870315f60acc33b869505811a7e3d687bb1296190e5c38930843b15442c1408b8952190c04540718f6e08744a58b8712621a7c03843f78912181c323410f821e0fda038cc8b066e01c234fc21d12962e1c49887b70a56022c57d865b14a508760838c931909041e297892681af155c0838e1e81430a341a582db062a1d1c05083a111d2021406b82f9172a087413040d7908220f441a88db01ad1a2e18a85b683a7014451a81d28cd3068c3058bbe8117146c04541158cce0452045c52b1b21009638e871b129600944a3869d0e3e24fc5a3893d0116107c60d45d598421862241c7b10aae1e9220fc60718d502560d38095118500965a480251835107605183d189ae24f21b1c3d1124d022e38e808a8683061c3018ba8804b009404ac0091bdd022e2cf8dee804b1c6438e871b12961c7c49f80251252101414b83630dbe12ec46184f9151a107c0d385d712621afc301868104b2250c0e88619012a1aec04588b6812b230c0b984f90c6e19144a4875106821e0c4b48e4081171b7c1b187190e3a1c6c4a5871f127e009449484bb11862a3449886bf080a069c27c85d70d02107c301894303a2186414b817302b2078c49782590dd22ba446e8483083a014c04580950baa25246e188688bab0c54591448392860f6c07c85a7129218dc3a883410f0625a46b5441d8e36252c38e87190e3e24fc20281a70bae1a946738297083a17546b7803d0906370c6c845d5880a289c3ce855f174e34fa0e8ca79114d0096202829705da068c19e860b0baa074454c8bbf004a230a1b1c71f127e1c7433489470bda0d8c2fc8c07128519a638f893f0e36252c38e869d0cd2101449b85f30bfe250c21089288cd31c6c4a5871d17e630ac4a185f5125116ce64287ab1c6e3a621acc8cb15661c343a0869106b21aca291c7b71a11147e6448618813724d42058a430135132e29383211d2618dc33185ad0b4e0f6c0aa44c78cd21862201ca910c310c86293878285ab24c45c8892e852b1c743c940a7945e28b43dc829905a900de05380370bea13444a140a7806e17ec0c880a7164e379c26341b7996e1862053c0a7032200dc6f38e2f099200da053c1910b2e062c2ec8403014e00dc25985ff036e101c2e885d30dfa1bdc14a427784ee0c841e2429593fa133434f85970d020a144e085370f7a1d043908a81052a1e344ef834913620c7c1e283070d962d14600429591da2aa43178936850b1d0439083570f1a23c452f8e7d0d9d029e0c88037096617fc2ec818b014e2c9c4fd84070ba21a6426687b70509029e0c880370bf617640538a39052a131e2648a14852b165c5a98a07036b133465d40a7832200dc0c581b5052a13343de8de709b6029a14ac1b5032200dc14a8de709950a560c885d9052a00da0dac1910bb200dc0da8949052b304c1f582950cca133437c8dde836b252401b84cd0f6d00de01b81b5041d0aae2cb8735174a174c4fd80431c7e304c018822f1b050a1660985230529083e2fa8942836b00dc49f81910bfe062c01b8ba5126d00de0c581910bea17ec34585ff0e420ad401b82ab0c5e232c5598285036a27045d289c6836b06442fd85ff03160ad43908037036a0aac2fa868b0c5e232c559828517be235452f86c9036e176410783571d5e39f445642858bfe17d42fd868b0d921d042ec89cb098e38d414242ab8bea06cc1558c251436136c2f58e70855717fc2fd85d90b2e2f7c2d98735174a36b44fd84db008638fc60980a707e225a428f82ab050d16ce5ef89f5143e136c5e180a68a473a142d944c78bea30942028a1a806f062c0c885f50bf6176436a8c65184a286c39a8eb1080a1bfc38385d1006e28bc3dc833719161dfc40c85231a0900de0c585d903221b5461285f5143610142e886811d621c1c38286ff0e6a17fc2fd868b0d921c8415a87410c5e232c55989df0f1a1e2c01b83490a86) (ReplayFast.packedGroup 6 0x5e430c41c1867e18620dfc4db142906f61c0839c832b2c9430c415d82ba25aa0b3c5a10f99058e2ab858282bb251c26d8a7c82570e2c30c41078086375a06cc1e10c310336108861880ff1a2400b40198f5a2d643448a18801717a416f80390e421cf43888b490bd20b7c01c87210e7a002c386871109c2138c26880cd00fe070450b8cef00310336387870d0e22272c7308a1105fa27dc50d85af0329002e16f85e90e4200e439e870f0e22002c4a18e611422138427183370b8a27da005c5e905be1c8439e870d001602960c4894880170e5c16f85e90e421cf43868711002e138427184d100fe1a240668a1713f6287c00c8a3d19761494052800b0eb2187a066c7bb037a00a2053c0b9114500e601c810709c200e614682df119620c45d183490e42064415e86eb110e0bd400b8681036600d40538349126200e44e880c5014a1d4470f89c6814f029c05287a50aae030c0668ced1291033609d852f1772023a053ca3d12de1eec5eb8a2902762cac04740a5959e1ed44e84035806a1c8415a874711961c341e7828d05be20c45d1834903220af437588d3113e233457488d51046005c2f480a5129600e450c896f018a28842f482df0a52029c51d8167146235e44ac40a782761ef46658d2d04861862052c2b50e8e232c1e78191051a20c415e80bd17460d7c1a489030dd60d7444388cd11ba2354411868101b2029c1b780c5014a033430c83171b2e05741278468814f24c44a387b50f4a156c4f680a7124d036634082030c320364066893081b3080c30c80bd018a0334052c9c5138e01ce24b87310aae130201ac721056a1d1c465870d079e0a3416f883117460d240c882bd0dd60d7444388cd11ba005c3408035040618645e480cd00e302944aa403591ba1c341a480730c3201c401c896f147604ec01a40718d02033403889ce819b1ed43d285570ab620bc06183391d7d030e66a892680e70c5c2e48d97079a04aa038c681090613244e34049862e1d1c1468191174620cc41b883f11ba1f6417c877103ee07d40dd403986962ce201ac7bd1a59006e244860d0db9006650f89fb1af2285a00bc07109a213842f482df0e420124386873d00e2012401c801b032217a416f81b30e42232c46a883111322acc411836f15160b4424985cb1a5600d405e80c30b161bb42ca83fd06a6088427180d9080206fc431886702b61f2c3eb801902c601ec30c8053019a01cc1f58e03002d01ce49a8497124a2c842a1878b12e9005e1f58cbb00e6373400b40cd89b634dc50a84890c1a108a01cc2df0e4230b446588d51046138c01c404980e203342718049119623544118038809301c426d84e3019a006c02481c1837a070450c85af008227120e0c7ad005106f60218527038224d41aa83eb197628fc5108bef0e121eb42a381bc8383149c16f8d790812028c4ba8a73188d012603884db09c6033400d81910bd20b7c3908a1f13f6285c1f58cbb1af2125c292800b009207044508a970b9610f41fe80a2838316643ed8823057a03640e081bf04a2056c6d3861880931b941458bff087900e616f85e903220124390883111320dbc16884930b962a2c2ca803906a6100406182490a750d562d785b5138e1abc4db40cd803601fc03840a782760cd41e2407f89c6136c03f8a15142e1edc066407f814e149c021852300fd029e4fd8a1f147218341f58cbb1af22ddc292800a80ff28746bc89f8803701c42f482df0e4201fc00d84e1014e232c26d84e309a2179417eca2d145e28444fb8a1b0f6e149c24b82fc814f01c40c885e905be1c8415a8831113234ac5458dbb0b9602f406283fd1436029c26d8e3516422842053c07100fe138444c8dbb145e006c51687b703220b7c2f488311a560d2424989cb06d21bac05389b8832b1ac4518401b89c217a416f872106aa136c2d7801b10aa138c5178a11146227dc26886b11435006e12c81911196235444c819510460b44024801b0d050d562f483550e1e1aca1aac6ad145e272c3dd84db1422149c2688a1b092e359419b8ac916a101fe03881910bd20b7c390807f185a232c46a88311132208c1b782d1092636ec54585cb0092165448d80c501860d4c12487d310ca138c200407f80e20d5418881910bd20b7c39086b713c6246c03f88cb11aa20c444c882306de124c6958a8b0b9616540628353073613844e5872105be01fc46588310bd22264695819111aa208c1b789e30926165448d8a8b018a172c1a98241069228b43de83c50276259a03fca2d0bd218bc2708ec70f6201fa20ec0d9037d01fe03f8a2c86d316345168a3100ff01fc4e543558e1a06442f482df0e421cf446588d5119a20c444c8ab3104623741b782d1092636ec6958a8b0b961bb42ca85931236031406183fd0eda1ff450d835304420d5420e8243049e0da220ec44b0b261bb44f386571422142427480a30f1628c21aac44b1236295c1e68e0486a7345c00d8d4c80ff138c26889f70306286a039c60d012d01c62f482df03660ad4039893105e62e1c4a5807f129200b40388751128e137449b835310aa35d42698943152e24f452188a10e62125c6bc87db01722c7c443890712410d4e0c888cb11aa20c441188871c523b44497407f83660ad403982f3126223cc49981910bd20b7c39087650e1a1a2c543892f1196235446688311132)) (q (ReplayFast.packedGroup 6 0x234c44f88cd15d223544118a5f16f6258447b8aff11d20e7c1a68351069e249c17f8d290fd6263c03487e910b2204c45888750282012c022895b0f22379c34b89670852187438783e50a0500365bd896112aa255c47b808d129a0b9452e88d5119a297c46e800d04fe0edc76a83110e1a254c3a38bed09ea1db431b89510a0e1cdc14b806112d6201c5ee834912ce0b341fa81a716a101864ab82e514ba2f2c4b788f709ea254438688cd11ba2fb431b88d514be0d340db869d12ce2eec077839f04ae018433f87b10712289c247856a80c31c3452e88cd11ba1d1c3b68bed0896235452f80611b1e1cea077c95705ca29745e5896f0e1a233446e87470eda2fb422588d514be0d3447b8349069e19fc6c78d8911790036046894d12aa00344a989ef01ee0d241a8834b12de2544397829701de0b3207bc24d05ca348452e40ef96f625840d384b0801b09341728a5d11aa208c5bd896112ae23dc14c80ef01660acc49380b902b6003427c8ebb15c605240a5895b12ce03dc4b5809f01da25444b6873711b103de3038eb10cf903be14c824d05ca297446a8a5f16f625844ab8311065625b473e834901aa254439b82cd0316069c076896b01de17d42ff896712b6165c2e185410682196416988a50ec2076a077c29914ba235441188cd16f6258412581bb12ce056c2cb86010b7631cc66084af095a0a241f940ed85ca235452f870d049a17ec58740d585ca297446a8a5f1cfa0d24337870d049a233446e8b7b12ae23dc3908b8101de25bc3ae80ed06ca25ac2fd8570811b2dec4b0895512ae05f4188812f12d603dc14c832b12da1c34046895105b619d452e833112de1d745758da2811b25545bd896102fa03dc195896d053204bc046896b0c120c4439b81bd073a068c4b7830301aa05c4229870b17f62efc4b3858b12b6056c2f9898c81ef25545bd896102fa04bc046896b0c12254c1248765041a254439b8297073a068c1978145023a03dc2998e0f0b9d0f3624b8b06841b1c8416d834b051a29744658831057602f45bd8961124e030c24b8b070add02364b581b312ae23dc1db808d1daa25440508952825f2dec4b0817d12aa08344b3870f079a19140978ed512a62fb44708aa907bb09d452e412f879a1d940ea8b7b12c205f44aa89570492094c09789510e420b6c02b43cd841a259c4aa8b7b12c205f4188896d076e0cac1298953079a254414b839d06920f7442984d503110f764aa8aa914ba0b9c0c443cd95c223a2106c95516f625840be831102fe08344b683b71cda010c129895302e2254416d88e914ce2972106c17f16f6258430282bf03aa05f44aa895711ee1d941e68ed5041a254c5cf868b034625421e6c17f0c0a165c5bd89610b760afc22b86ad02fa092417c8299095a19d46d441d596f625842ec85ed0bf2259c0ea895a825f2dec4b0817d05320e74181845082071934388831904a60f341ee8d811ae20e9426987d1085a040c40488b1025e019434b8e26898b3a0c262875b05a519fe3d8869d1d0613143d2875b05a6156c11084850ad519f65c189628cef127c73d467597061cd44b14673929a0ef617489268157165c02183bd192e02ac3d346179706258c39a874d129a185c0498a5d0b2e18143ba41fb8f563144642877f1cbe13cc0fd45318636212c439451f8632092a22ec1e3114910ce185817c864f0884169412b82560ba452e412b919a237428384330a66149409587130a62116c22e876d0ed20c44322827f12d60abc18883270432254c33d843c8257233446e87131ca9011e0c48ce50256147c26d80468a3f0844672877f0ea614d428f436985e20da2337c3191c55034624280d08cdb0db409e8d6c89f725cc71984fa824f2d9436b40ed824e03b2331c93709b627ca30cc60f11fd114639b829708a6114227fc5dd0bda023421543458e023b5405c861b068912c670480b90166003222cc2d11cd10f5e38280ab1c160f5a21ec31512a910ee21e85b8842f1c042588b5108761d8c22b84591daa078c10b4107820e1862265c4cb0c3109de13b8618864f0c9c30c41f383e613fa0a8c1f302a1126e24d86188cab195430c4661989218622b5c56b0c3119760f98de08caf245c30c427f84fe186230fcd9b0c3102360468618831f07cc0c7416d82da186230dc7890c3117960f98dea84c7098c30c45018a02186211cc2390c31172e5d986188b9331f430c45b597fa18622d7c9010c31099e133861883cf079c30c45a192fe1862096c12d0c3116564e686188b2723ec30c453b83e6274a286cad10c31059e0b38618892b125430c450999b6186225acaed0c31124e0f9861a86fb0df430c4483994a1862231cc7f0c3110f641086188803318430c43cf98a618621cdc8d10c310e2e6b9861886d3357c30c435f9b6218621aec1f31a950d566a3861886a7118c30c4347905e186219fc9f10c310ce6622861885fb2cdc30c405b80b61862104c2090c31081e103861884cb099430c42f983e619f2106c20d0c310b463318618857b198430c427383e619fa0f1c1e30c3109be137861880c707cc03141eb83e607aa0f7c1f303dd085e10b861884e319d430c424f8cee186210cc2190c3109260f983468487197430c42218cde1862108c66d0c3107de339861882e705cc30c4185830a18620fac2710c310786139861882f3) (ReplayFast.packedGroup 6 0x259c31b86511a9e25b2030c963099e1334276842709ce141c001804512ce1c3c006858d0bba25545bd895700c225ac324827514ba17dc07788cd02d2145c57488811d3a169a030c003001a01144b385dd0e3a25543d8804b12da0c643288275149d012e586865b11e900ae38781fc800701144b3870f001a177438e895516f625844ab88f704ea297446588d5119a22645598a5f11ba2d8c015896d00060c4476a8bbb12a62fb434587470c6e191432789510eda25ac28387f509d2139c666896f0f621ccc025812307420a0c1a4824118860b4c24286d90d020a541fe80f7124d012e3d88163066601844b14003805625b45b1804512ce249c02580ed12a21e1c3a08297092a253408b810512a6000c1a4833916f6258408c87610a320f3c5a8411996f6258413f82d302562d4415782170c35000e5bd8961020a254c05c81170096254424a894d12aa00ac4b6827514ba232c559892701da00343a08691052e01144b380030c9e18fc13f88d514be1c744ab88f719b21e3c2a1854b12c61ce42608d670586117459741058096254424a894d12aa00ac4b6827514ba232c559892701da00343a08691008a259c001864f0c7e233446e88d514be1c3c38e895711ee10f41a88105186d045e5bd8961124e125c22440ed92de00ac4b6804512ce000c31f864512aa2d8c13a8a5d11aa297c465889916f6258400688f70096254424a894d01da254c5f38d2919be0d34234829507fa03de051844881db0a5c18e84990689012e015896d008a259c001864512d618dc5bd896104fe00342ee895512ae23dc15a868b05e6254c0f081950961000e5bd896104fe2554015896d04ea297446688dd008a259c387800d12ae23dc5f68953124e12c409f81e3009625bc3ae8919079e25441798349144606cc03d800280972dec4b08955005625b413a804512ce00343878a5d119a2374493858d0bba2ba42d383db0e821da42838d65089100ae5b1895504ea29744658ab3001a2dec4b0876519ca2324025821112d600ac664895280971d945b18b7b12c23394464894112aa09d452e88cb156600342c9878512a61edc664896a80572dec0a7802b0eae3b845bd8961119a2ba402289670e1e00342c685dd0f8a132a022c045009607dc4b6870d16f6258413882bd05a6126431b8955109a09d42588a5d0536166c46588cd106223745f689530ec2120c76a81e30a7a0f3c186815906920b1411d8119031625441c982b716f6258405c84b10186172c14d859b0736372c398870a809701145bd89610096213455085bc81af1c345af87410f1a1ad42748b8480972dec4b0859b096101165b1895504ea2554022896d06321c34006871d16f6255c52e88cb119a2acc46e80ef12d6035c61b89b3009613a46db895081af233446e8b7b12c225bc07687b1011a028c204848901ae17f2077c71d0bc6094c02b40ed8e1a2dec4b086ff0e7e1d6c3ac876b07e20b4c31b85c10b79012e46688dd11962acc4aa804512da0c643868b7b12c2003438e8957022e30dc4d9896b0a0e13a45fb835112a602343f7804a811b2dec4b0896308720186267895a808b25540068b7b00862504291896b0bc6094c022896f0d1209d452e88cb11a62acc44f8cc90d762fc44a9404b892e1ce423d84b0808b00340218b7b12c201142a3865f05a632ec4ad84090146011e2678962808b1eb4088402b829e2dec33c8459150500364aa8b7b12c2003416b8a5d11962acc01580d50b3e0a6c022894d05da18245758951135625bc33a83571706381c4b186811cfe25a2022c04701aa0a6c2cf802b001a0b5c52e88cd11ba2dec4b08955008a012c4b6875712d219f2025c6ad05ae297446688dd11aa297c5bd895711ee1c3418c8e7d1b2e0d2449382e31a52117c4b789b3084e03b2022c95313de011407b896d011a0d443868bed12a225bc32881a71d12259a023c0d50536167c015800d05ae29744658ab316f625844aa81730096253449382f3034e059c0ac81e312a601844b683b70a6608440238c850f061edc4b7873f09be0d44077895a8097167c16b8a5d11962dec4b082ed00961824575895112a625bc33a863a80c3254c5f3806081db233446e88cb15661d0438d8359186e0d6c4d6806909d222c4349878a81ab2dec2588960811b0c641a580d512a501164a989ef01ee0d241a88b0b12dd00ae5bd896109622554006896b008a0b5c015825314ba235452f8b7b12ae1c34076894d03aa2c3a015c96d12aa00344b58045124e0b5c224829b0b3e2dec4b08735092e25a4555804317ae254c4f7802b12cd01164aa800d05ae2974465883116f625844ab88f7008a2534176892712a21c8433a804b12a606e41a5828d048a25b415d8963017a125c58382a9016602e427c870b046e2f5a025c5b5096101164b5800d16f625840d9804501720a6415780b309620bcc27c81e31d2d01164a98955001a011421e896d04b217ec16b8a5d11a6227c46a8a5f11962acc5bd804b0746048c08e86c308e6023438d874d0f1e150c2b689410b01047631b8955001a0b5c52e8953008a10f44b6831111962acc046874d16d203be38d878f0a862dec4b08ba712c62ccc7598320811b255412c800d05ae297446a8a5f12a6011421e831116f625844648ab1124d012e1888b7b12c20d445b188c8808b09642fd82d714ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1d744a9870300061ecc3988c43022e0b4c046894d00c2259c0078a5d119a2ba45bd8961007239cc4a8822101da185413c826701cd03b6110867b16e23494330408d8e62000c3d98b7b12c20234082871d01da04444ad8c43022e0b4c083848100ea01b405f8b7118ed045e3988d44820b0234001827d0e621ecc34e86091a3e041472581a3098a25443908111801e2974465883100060d241b8837712a634644a840ed89ba01ca046c73116f6258424b80bd0982000c3d98731017a0234621827d16f625842ae856105a6041c076869d0c12392a083c61307ce12045ab842500a201e2076c731017a2dec0838960811b000c13e87310f66003c52e88cb10622dec4b0834906e228041bb895312a20a3439082b9031602342ae879d01da0414083c409156d0416001827d0c12392c6d682d281db184c605409185e205f2046c731153901ce0078a5d119620c40018b7b12c202444a88721011a0d241b88953051a0aec05e807301850236493808d0147155c224408d80061ecc0308967001e2974465889916f6258461c87a50a6e1a0434e8295011a258c2d883fe8123000c04880ed01462532076c73306ee0bbc2188e511b5d028e001846501da154c16984850aae1ccc03089670e1e003c52e88cd15d2028c6d986ff08de18dc11087df03520ea2051c00301220ddc05140ed8122000c1bb8c3901470bac1d6409180060ddc3d9806112ce003c52e88cd15d219ec13e89ed129a156c6bf87a512da39cc34e408d8146060c204406180060e5c046896d194603b44a9808d12da2dec4b080610a6a024402185a5001e2974469889f11962acc554800312ae23dc23a84a90f061ebc31b86711a0a25bc169871b19a633442738107020a09442fd88be820f178c34481d70d7904164a68b7b12c20184046896d008614d43c1867105a6126400184a90f5e25bc2d28d0501da254c30b874f12a103b6046896d16f6258403085350086000c19284751706258c6bc84dd12b50186048808d12da2dec4b0800f14ba2354411865f022218c4030896b020e256c1f58b750b86327c4a685e302b609440dd80ed0209041e5bd8961000602344b680430cbe041a088c08d12da010c32f81170222256a08bc599011a25b4021865f0c6a1a045bd896116ea170c4a68017020b04144a8411196f62584001810789ba1eec088410580060bac19b8ae301a90246046896d00062dec4b0810702de02441dd827e812302344b681f716f625840218003051e14cc2cc861f02de10045a5408d80062d8c0468127020a25ac3de867b098e045c0bd82390121045e08b810512d6049c001800f14ba25340958953007226bc4a8412b898e000c33d8b7b12c202e4059819511490416093808d022e003c52e800316f625840828953135e09fc4a882f100722532082c127011a045c001812b1a5e2544001894d00fe04144b7412b824e26bc0014127811a045c5b1870d001e2974469889f119a2374001812700be254c030896b0bc60a64697894d04a21aec344896f0f6a1d741b8881d1b560352093c64d00c225aa08ec00f14ba232c559800306920dc45fb896e82331ef433684a0811b2d8c3868b7b12c2003c52e88cd11ba000c1cb83111a4a0c2c3a382030eda25ac283808d1af22da208bcb7b12c2379c5b4409184de086425a860f11be100c2dc80910f66049a082c75d06e203de1e780d481db062c0c886750b2e180c2e7406196f6258449380d50b3605dc74d856e808b0a6c5d7400f8ce6003c5bd896100060b5c1cb84330126249c4b582e112a2000c13e8b7b12c20b5c0be80b301720ac4452819b0396138c309895a801f2dec4b083bd129a05fc49380b301722294105856e801b349413f400392aa09d44aa804512ce003c4b7800301ee233446e8ded12da2d8c00685dd11a6227c729896b0f6e03b44658ab30e3a2dec4b080610f1e1cfc3a686e31ac50186006800f12de2d8c030812312aa01144b3800301ee233446e8ded12da1774469889f1ca625ac3db8b7b1282150c2c140ed92aa01144b3800f12de000c07b88cd11ba37b44b6835112a61d5c1ab895106922dec5b1894115d21c3c006832b01d901864aa80f711aa297c03083a30506003c4b7895506ae25441a48b7b008a259c00180f7119a23746f6896d16c62504574870f001a0c444f7875701db396431b80cf0fbe2532030cb7b12aa01144b3800f12de000c07b88cd11ba37b44b68b6312822ba4387800d0bba1c740fc8253072225ac1a887b71c26254a007cb63001d011e2668962801f003c001804512ce1c3c006895516f6258407b88cb119a20c457488dd008e25b44a087511dc2045c07689630fbe2534195810512a625441228926808f0c640f6400f8a0e01840768507000601144b3870f001a16342ee895516f625844ab80f7119a2ba446e82750b4e003c1ed81191aca011a08cc44707ca2e7442f88810a2a0c646cb41058e662e8425840ed800601144b3864901da25aa07bc3dd12a901864aa806111960f72030c0f712d604144b6875116f625840228967001a13ac27684e70a0e1c3c2c6871d11820a2c03084970e621c2c08b84dd12b6194c5a8411781461ac4204410592aa00340018b7b12ae09d407740f789da139c2838003001a01144b385dd12aa03b4025896d063209d441c404b8f56012a076c003008a) (ReplayFast.packedGroup 6 0xbc09580310bf617a42ff81b3014e32644fc40a7835a17a42cb802f025600c439a80370bf617fc2ec81b30276029c2028df71719029e0d680a7025f13845c340a793aa12942cb8735035a0b940d9808d13f61c34097828506621a0431785cf09ca21f4446813f06fe18dc15382bf04362b92018c0370bf617d42f485ff0bb227d450d838d0b2e28745e18b530b2a287c31b837e805f06b42fd85f50bd217fc2ec802f13ea287450d8597071a0fac5a9803116ee199c6258cbb14821484001403187d6150424c8b77189500be0d685e90e6e17ec2fa85ff072e17640538765005e010c0a78b270556304c71f814900621fec69e8676829f17a42fd83971786265c0a0c4db031100be39b81ad01c227dc516808d089a0c0425d8155005e10d2053c1ad0bd217ec2fa85ff072e050407089f7145a113425d80a6828306b42f485d9036604ec0a08097880a025a0a0c1ad0276125c2f485970e6e17fc17285d9164e27544fd8c97052e05040a3c9b1179618bc5c341419b5230c43b08b6e827f165c367413b872e013a097c3190d9d04ae0d685f50bd217fc1cb85d90366266c4d089a50e6a10142cb8df715ee013e0278996824f00c4021859707d605dc6d0829d12d213344fa4119863e046208ec6fb0e0a1d342f7411785de0812088c0351a6d043612f8002820f17b46da41058a5e14a4687406b89b601aa07bca0d018a267a076c36104b9039e0ce815881c3272c2d18a1081ab17742f4897c817702ec00140c38a5e000a05bc27111f102c64ca899f0002269a051c28d0a9e22143ff885d01c2188c4544099816a000a049c0b1000502363db808c812324a426d89ea80b301640d6408d8006062426d80b700250226115810d011101ce19a800280c314a4001405f8686000a025c3f7066500e609d8002806b02dc001400f9aaa000a006c64902ca2354466882315d21bbc66386411a0212dc0cc400391ee2dec4b08003001e297446688d311ba227c03089670e1e00d44b585ed00e625bc025896d0c8a017c4a6800d16c625443da8721013e349413f808d12a61d1c01c87690a0e024404981110762058c06140938f6a1e9434086a50d7614dc681409180e625bc5b180a3124d02363da8299122a0dc440e80d90ab614dc1a383c480bf2dec4b0803512d60184001839701260bc4219400d80e625bc01a896b00c2259c0078a5d11aa208c0018b7b12c20bac5e9818b0dde0032025c07312de2dec4b0803512d601844b3870f001e29744668ae900060e5c47b87651946012c3d78b8b00be1924299894d0fbe027c5ed895080e72dec4b0800300e6349413f82eb12a22e0c4b1849700c2259c02f894d006a25ac0078a5d119622643f68927098615ba039c03512d601844b3870f001e297446688dd000619240398311066e2d7c4b6407380c2259c01a896b0c922dec2f6870f001e2974469889f119a2ba446a8823000623dc02f894d0dde02640f885e106c60bdc655818b12a219d434084770b160bac14b85d712b61014653404b82de1d443d78654808f1ef429b8276806b023401a805f129900d6023896f011a01cc01a89530e36000c02580e701aa0d241b683b30762047403d85431d721524023896f0e36003c52e88cb1566023403985450e821e344a8806112ce17d404880350e1e233446e88d5104620c4001839712ae23dc49380ed063613ec7198985044608a41128d1106de051a076c84b108a1d042a288fd0a9a088c1148cc70d1e143c688836f02be2812073cb7b12c20244046827e81ab2dec4b08091006a254c02580b901ce03dc04680ed16f62584048803512a602e414c85a1000619ec05980d509f2065410f832681ef2dec4b089511706258c0308967001e29744658899191e0ff407b8aa5156d03de5bd8961012200d44a980b9011a03b618281e31695039e048808d006a254c37b80f680970244046800316f6012c4b04091801e29744668ae900c2259c5bd8961011a01cc46e804712de017c4a685f50ca205942d583db0e1e1d043b48507170635944b1408d806a254c023896f00c2259c0078a5d119a23740018311064a05ac581896c806b000c1cb803512da328c039c00312da1ee45bd896100e61dfc3c0865b0a6501ce001896d0f722dec4b087531d9614cc752405f80062dec0488960806b011c4b7871b001e2974465800316f625845b1805f06220c5c13f82eb05e225444a68b83006a258c654823680bf255c0078a5d119a237403089670e9a1c3c4658ab300062dec4b08c370ed62eec581844b0fea349413f84e905d61fc44a8404b85d609fa023c073008e01cc00187b3001e2974465883116f6258424b808d129a039c1a4837106ee254c4a88721051a04445d180bd0d3a2c1c68f80ed00be0b4c082896d009616bc0a881fa820b01845bd89610eca14fc1fc405f80061ecc00780e706920ddc4a8808d129a2974465883106e2254c1468ba30d3a347c1bd89ed140201844b3870f119a237424385d5089e1b64025863700be25b2076c0030f66003c073834906ee2544046894d14ba232c418837112a60a345d1869d1a3e280403089670e1e233446e87510eb225b416981fd0ba9039e073806112ce02344a685f50e62000c3d9800f14ba232c44c8e830f421634340871d152a171c76d895081cf1bfc073869d083e2da2073c75112da)) (q (ReplayFast.packedGroup 6 0xa43e080ad170e0b9c3a0871b0c1e00fc5278637168a1fe4001403f872e00643b2878700521f0430781e502fe1f0c5c3803f133e0d5c03485e713e6122412388f900da18dc5a28aaf0b7e38946e488af091201ac2a88a37097a032c20c826b039a06c436b406d803202b45c382e70e821c343b589db11b6048c55980030cd614742c04069872e1d943c387c10b2e2f043638d37083e01aa01fc17f072e00643b2878700521f0401f8bc10d8e108201fc39700321d943c380290f82183c0f2817f0f86179c4f980fd048e01d403688f90aaa38045068739093a00f42604019942e04bc046842b027600fc4bd8019136a1d5c38d878706560a640458b87016a28440bf80691cda39641768471133e023c427885310622acc55480b10dc21b946488811057228340c58c3a81631c6c39e84410bb234dc03585970d29023e50b8019136a0cac05a8a11072e00fc4bd812f00d232e472c86710b5a2e1c14c808d011e17940588002816b285c00c89b5065600fc4bd8b87011604bc0468397011e1794215813b0e362764488870f0bda192456f873d11962334469800310622ba444f82150d76394c176868d133e1fac4c78813016a119c0cb40b5857228244148d38816300644da8a17021638e41a484d48117285c00c89b5065600fc4bd87570115023e00c8b7c81170d241ab80cf133d01a60bf80291bbe14ac3bc808b0b32327c2dc80071cad00fe50b8019136a0b9401f8a110eae0cac03480f503e204aa034c03f09c200ea027c43f088616aa01fca17036600644da8787072e00a41958299007e1f14034808b1cb232e433888f9011e000c05a8e391b42166c01682f300d60b1424e804e811f0acc57181871b41022e14c832b1bbe146c2978a7503d222bc0c380c680d3000c00887f8807f00644da8a1706561d5c0468665050e0fb404c8da10006195c43d865c80332e1c01f8313000626041cb82f5062200a41a8874d142e1c6c3c38911003225ec2d98179133e023c508891f011606fc3e289e910aa232c46a88cd10622acc52f8b4d048a1bac6668cd10ece1f5c034888b102a153c0cb84f10525022e045808c811f1e1c021849b0dea21ec3e286190b5900fe0978029142e1a7c50b808d072e0bd40148b5906a21d3438d891105ce00644bd808f1422247c01f85ed13d20e4439e812911962354418883d1566297c66881930b66204c55680b0811f00a45ac8351011e23c452f84d50006094c24d408f85ce02341cb802916b20d443a6871b0f1a3324340837d0c0a165c210825301620e7c4278831199e2d5439a80f680330b9c50b89b506a21d3438d87870052004c04780d7109e214c5598aa9199a1e3439e84e30a861a0448f8a7309c201ac00c860315e9023e0d982e7142e26d41a8871b0f0e0e5c01483130006049435682590f8a041424d808f1422048c56f4125942e338401440d785ce1354640825916b102164da83510e9a1c6c1cb870d062a04ec0ab876d0a0e021450880d70bea037c091839081af2e1c1cb80290f0e1d943e086ad136a0c5438683510e362764488897b0142267c27f8a87072223541ac8129024a297c13084d4810b1d9409d8b87072e00a438689b50e9a0c540ab876d0f0e1f0435687c306a21c6c4ec89110b4a035c47888ed14be2aa466f84d507422a1c3928241010a34dc2ec82610912086c36b8b650d9d04ee1738b8682631c341cb8637098e2fb401d82e702ad04ae32b8002824f1ec40d640f38aae06b2075c70317d503460f1830c8193070400140c58f7a354a025c131000500de2a88586801f1ef4007403185d61ef45248415094100be3de804a802700d401782ad0bd200c42fd85ff0bb210ac0098367006e03245a285e90062165c1a080c48193165c26980290d8e107c73540c5812610d201bc5970a820a8c29c80370cb2134c47c40378b2e15041a086cf03662d142bc83d3053a1f5434c80370dee1d7c6d68b89082e323436b8b99076a27b406481aa806f1a640628635006e07ac18f80ea818b1234394403784da08d436b84170ba1004e01885fb085617642f485970bfe004c01b89f501a2031405380390f7a0872068c7bd0cce0344242857913da191c22a87e2818b03cc32c8b6e802717ec21587bd002600c415185e90b2e17640d9834100a620ec0d985970682014c3de8489191a0fdc2a08013035a1c6c01b8c4b127e18bc4658ab3014e037c38a831f05321412053c51d0005014e24483f70f7a1014211858900a621fc5d640378f7a132400940318bf617d42f485ff005e06cc4fb8a2d139600c43de80371ce2354c2648a1a806f0434516403189c2083a017c5f5005e06b41cb803501c100be01881ad0bf617a42ff85d90b2e00bc09d803713f228e41a08eb51d6e192a01bc1ad005e04ec2f48de70bd217fc4fd80371826049c71f402f835a04ec0d685e90b2e00c439b802f096617fc17285d91bce2c9c4ea8407171230c45b78499028e013e14f8d56806300bc0d685fb0bd217fc05385970062266c4d3813b0b86150432c81b5133900c6053802f035a00c426680370bd20e5c6f3804e806f17fc593808d13f500c60d68357005e00dc1728030814f00bc0d685fb0bea0b9451689a51c6a00dc266808d145e00c65c3862f018a0fea017c1ad0bea17a42ff8397005e04ac01880a701c217ac4fb40a7835a) (ReplayFast.packedGroup 6 0x15605385ac800f07a438e80d1011a001c0f882d708b618dc283811f0bba01542d6827309ee14640f0808501361a0436286c70396067c230818f113604a457481750bbe054c60f86628137021409e808f059101562c685dd011a015438686370c56189c3148297027a1d043b488e11126169c0f683db010a026c0588c02827b049c0f5411f92860b9c4e540d1800e07a416b845b0aea13cc2b985ad015e189c09e86db04d6048408f85590596102c0e2842301a104f60f480070c26034649a81110c8603ca05ac099086d015676489d0800f07c40f482d70a0e023413e8233062207dc003834901a201542a1871b0222252459480b4822f18240d181ca80ab07a411982d703e2001c1d58a33091e1ef42c3400784fa1ef40df83c7086204f409a8577033e292c60f81c90812015400380d3163a045a0fbc7bd02960f1c2188577029305240b841f183d207c4158823283e725245e7894283e301840f4845b011a02140bc817f04e618ac31381ed024e04a40bd80f3189d07b63df82c883d704a40bd41e983c61afc0078e1483cf0ba404841e592f20ba46c841e385be0b8449441df8f7a313c01441d7814e005440587d51331075626b84db126d074626d8942839b04c437f812f025a070637985cc83270f340c98ba6837f0bbc13e8bb0837b273c04689d08373016c00140bd8a8602f45a741b58dba1614099833e8363181c18740979262044426d84d10c06021404b89c681973b540f180cb01d20c320d6c035010906ae092813b02f9064e08f819283530144245805b013903ee121856a800703ec00141338266000a09cc1390005069e296800280b7016c0014137826e000a0ccc323000503a6074800281c7038c00141978f0e15a20cac7870729064e3c38564831f1e1c35541858f0e1aa20c1c7870acd05f63d481ac82f71e7c0d641758f4606b20b9c7a1035905c63d281ac82df156c0d6416d8f6a06b20b5c6a30359059e1c181ac82c70e140d6415f86f606b20abc379035905561c381ac82a70e240d641518d4a06b20a7c3710359052e1bb81ac82931a840d641478d3606b20a2c69d035904fe3ce81ac82770e040d641318e5e06b2097c75b035904b63ac81ac82571cc40d641298e6606b2092c75d0359004e1728012821f1c4c6c2410b895207ca082c72313d104062fd821281ef0b6412d40f58e1e29e2062cca9018903be2f882f681cb05d421d40d7862a0e3a068c377021d033e3a0878c81970a9430d40c78b2e0d0203bc31f00ed02de3008c8c816b1c3461b403b8a3600ea058c70108a502be39b8144815b0a840a9407585ce01d2047c5a30019022e0a5822c810b00344e2407585c22652036c08d085501a62a981ac80af13f45d340458f5a06b201fc2eb052e11e425182ce80771eec3aa8c8a804f115c17c4019944606b2009c71d0bd20934580400d9086003400c8013035a276401487b10f5a10ac50b898101de04aa006c013035a00a43d887ad142e2604001800d015a0e5c38689b50e8e006438e842b0bc61cf446688dd0eda141c41c863712222764077884d0d16267c0e0849512f61fe40b680de803300640068597002606b43978a6d068200fc14c870b004e00ec4cf8381008a2e94117806c808b0a640578309007b0ca400140278b2e1cbc14c870b0c06213476a802707ae087c068403b8e42004c0d6800d003229b4014803f008a285c4c089d9007625ec02b803d0855015e12685fb00ad00ee00981ad001a00645368029007e01144c0803a808b165c39782990e16180c0968eb5065601140578df3061a1e5c1c085cf06ba1f2432f8ec2807f00a45368019001a004c0d6803f142e3ad43d68e6b008b165c1a086030e5e101411789e1115e23e424e8044807f00fc21589b5001a165c536834100322764488870d015a01a446d88e110622aa4080899f1c5e325c506849f174a01b60d388ae80d31d1c3b582030c6e044a01fc02914da003400981ad0d5a00f63d884cd171d009e013818502ea22bc2868cbd03ce23e2013c6031a46142405b4019801a165c00981ad072e010c3ac875b005223e400c87c70a8224e200cc013035a0e5c3ae80290f2a00340218a170e1a1d643ad88f9136a165c39787b10856262c4f98603197a0fa42e7863704e216ec0c58bed0bca056c4728a5f104624244cf842112f60b946df400d802606b4006842b005234fc3d8400d803200344bd80271302004c0d6803b831e24f2013c0271279003600c8a110c9217b43878013035a2444172809f03a205942fb800d18121b9c37487990052039450b4019927a006450b8027802606b401484e10f5900661738a110e1e004c0d689d912220e5c3b28029003210ac64187c70bda04ac4da8747062a2fb42db81071b8a2384471899f0e321ba42718d3700d6224c44f85a90b4e10142ab8c3500420f6c25e87011ad200f403d855f18b20144361825912f500660148013035a13843d84013872e1e1c00c876500521f040098c6900d204c44da4013872e00643b28787002600ec50880290f821f0c173871b063237b46078ea711b6176473885f3156627cc244806b0e6a27fc202833d0846009c457849f097612f44cf854319f9004e00c80ad170e0b9c3a087650e361e1c1cb80290f8200fc4bd8013149e18dc0ef800280d300646348084807f0e5c00c87650f0e))) (q (q (ReplayFast.packedGroup 6 0x6fc0348d90808f17d46168645020e037c466850703f100f618f81251d5100ae692816d029e0a640708537008e0f140f48194804703c407f8218800f00d4042800709b600b2003c0f7010a136c011818f0092135c3318129025603cc003829705da359c05480db1d4601e407e807b091619a40ae82530b1a177414b84db004a027426b83190ca223cc4998717017600f42c0892f0a0e00ac3a380d717c2238453083e107c6129c23e8161101a282c43c400789b6027418c86510e2e24b403a808302ba049c24480070b0e15fc12081230a0e2ae2041c72106321c5c08784ab09dd012607b80850046063c0948049010605740bc829705da036c0548c0d0279020e07b808509b6063c011812900921ab40bc829705da036c054826300f2032405d805b0432033404c809301fe18b44618d9103fa069c07881b88093021426d809d11e624cc0d9892d010605740508127125e012409c81fb0279020e26d892d11e624cc04e85ed0d1604f4041892e800f12240038e42825300dc16e4083810604e40fa81a8821f17b4322812081b7054c62640a9825202a200cc0f302560494239848b0d721a0400c817c809303cc09581250092058c0ba40a9833e0552041c299021d01961688978809b1f84455804d00ca020c0c640238d7e024407b818f0046036c054809c81b709342fa816503ee147c428881b01b619ba07bc0a91261032e26d80848153136c0d6409d805a2522011c18f041606b42fa870f094a136c016893311e6343c07b8947025a03240118123026604e403c821b01c224bc2bd83151c7a00945438391160223341a7825708fd008e06480df053204940658157021e0cfc02d848f0372027405480231b4104b626d80f7128e049c05381a70b5a04b40a38049189d03de25284db005a343c38786450192083446688dd17da24bc14c810f027203dc09280cb037202a409dc0991b4103de26d84a5005a343c3878645041a233446e8bed125e234c44f8ae911aa208c4658831019217d428380a7034e16b40ea840d0ed21b9c09d80f71c7908362fa8ec710aa009471e420b80e206b2102c8dd03f21dba02fcbd7008a030c02f878083ef0c640b2824d03ee225c472886e83f7049c24485870b1205bc03481a7001e16b40a3856a821f03240fd40f784b2191436186bb0e260f2c0878c5b0ed20f84378874505f6217443b88ab08fa1a5c04080f683fb049406541fb81c2055c03c41f991ba2ba4389810f0ed2316c1f087450e8e14c20fbca5f044e0e920b1c23f02c601e2003c0070afd06c624486070362001c64a41f18e0a3ac209dc13b067107b61e1815f068d07ae13782ef077d07a60b7834683c318a43138c6a81970a9406541df81d206e4001836d04120c120b9c14f02e5075e058817483a3030c645417b8a0210540bd41c9806a34fa02ac0550b1106fe2c280070db106ae3408017028906560928171060e05d440b813081c30a6407041919c3a038c03c418f83a238120c1c1950c16124201fc14b025200fa0bdc3c10786099429b4167807201cc1e1415582aa0b3201ec03d024a04ec0d5830709260b320abc12502c6055a070c12502ce03820abced501c60c220a4c0f302e904fe3818ce50f01047e2e68049080d0466094814b00e600fa070c0d9060d035618f8ae7118902fe59d887f0325018601a808e80ab003c2c386d909e6060c09f4015811a00540308a16802b023426d8948801f02340038949000e02340308d0c800f0184003800f0e1a18dc28387410ed2238455489930bb2029c22d80550f7a03842448015017e03540df40e188b6003c05380070c6e141c38687410ed223845548993031e015604284d7099201544e08b6f0cb2023a02ac5d90912005404780e11386271c2ee8ce8802b196400a400d89b60032007c055024e116c00780490e0204bc0968118801f003c03082dc815f05c40b789ec801f02bc2448127001e1b6c08f828113da02c40b781708243293439e400f801e047e030803789920212007c6d1015e049c0078037023d005665786f3002a1f541e9841a82331bcc079812b097902be03080af024e116c08c8055009229544fa4119825e04b45b740af80c204441e8404981e604ac0bd40378f7a15dc0a48536801f1ef42448055001e183436d89ed14560482007c055015e06fc00780d500aa02bc01b809106921ef4024867b0135012608c87bd00c200a40df8007011a14ec0248190806f01841a487bd0052015405783af07620e9c01b814f0162055c68d82eb037e001c04681c9014e06420e4c7bd05d6018401481bf000e116c0248243014e005402d82af06bd012648f85071c2a012467c403785d6018402a80af091206fc3de80070c6e141c04681df039200dc0e081918c6e25245178463135239840b287df0322223c44b88311046107415b41c98382260a0e2c297180507063a08e61187d06fe0c78061037e03140ef41bf8c0e015422d86590b2e31ac0eb418f8f7a0184014813d9a6e306a090c1210b0d03463de82f101a1047e03983c4822f136c321405588b6189c02a4007800e07a416b80750f7a034613e809b8072026a058c15f02ae01e2057c61309121ef4566407580ea2b54498409b80e60f2202cc127039a016409881c0800f07a416b845b011a07c400380af022e0784365842104e5001e22d80070cb2) (ReplayFast.packedGroup 6 0x8c0dc403b85ae00140648e1505c237ec0f14021800e00d404780810042135c26d892911e624dc00f840e8043001c01a808f01021d0438d818f020e001438785ed0c8a264c465803b0382142c28888cd15d2008418d83cb156620f4418805705e20b044b880ed169a2d543f889df0182028a02bc0070e821c6c0c78107000a1c3c2f686451326232c2858511119a2ba4010831b05ea015c70a4021831e0f2c0028007108e212440787d10b1e18e463186850fee00840a14057831e17b4003800509ae136c49488f3125e24dc1378179003e0cb43058c228077030c69287bb0076158c09f836900c901261b6827680630ba416f892c803f063c003871b1632234c44f88cb156622642f686450e8200142c6868915a60224661401d8d02033a00ac07901b20c12008c19d05f9001600886ad0106001400a81b301e2063c38780070bc21c6c00e84a5006202440e382d705be190c49688f30e6e007c49782d506d605347044031803a063c3878011000e00542f084dd09c2290c49b819300ae02fa00ec015000a004435680070e36063c0598091127a313c26b800700221ab40c780050166027c01883170e1e00542f0893711e624bc00e892d05d612ec04a8e9e8063004400a8251031e059400380050e821ab4041870f0c9235ec5ee882b140633cc69982e911ca111403e858f0b221a34479882d08fa007c1008877104a077200ac03109c60052018c0350162347400380110d5a063c3248083000a02cc3a082f1009227cc49e8031081e267c50982e106220c5c4c989b511960a6455980390c161c6c0358735080a029405c8cc48063012449e82f1000e0044356818f000a02cc3a08031015a22645598311062e01ac6bb8cc3192200e44da862107fa150c1a48299097e0efc552890b0171012600380110d5a0014059813d05e200140248311062e00e403b860b00720bc426d8c4f125e1cd4202829901720efc319836c817309ec55f82690ab234d40c84077800e00143a080110d5a020c0c7870f0c921a242c68031156632441a483bf04821b0407c88b70956388a024c2f1000e00143a080110e36063c5ee88db09b6313c55980490c16103c39a8405014a24b41a48361125e0c7c03b80b90a6e15f40d081f1097902e600380050022063c3a08bdd11b62acc38d860b014a0d2405c83bf0d022afc2ac8af48093001c0028741031e004426d88f31266313c5ee88db0092188449640b9831e001c002874100222f7446d8ab30d5a020c38d8df5176a033a059c76509a6065c01440b1806a027e003804f8196190a002c005009e138c04e404f89ba001600880070e36063c0278005013a024617484db038d0016048804f000a018604e84db16b9001603082f1013e013c19b80051be1027e030804f0022001c35680830e36063c387809f130627ec07e8a1701aa26f43a68361013a0b84268873d020a02f450f409f80c2013c19b87bb01fa00a42e280b312ed0186003806101fa373a040c4db0139013e05884e1031100760088251031e059435680830c92027c16f80e109b603d446a88cd1172208c57480ef038616ac0278081003a1f92059c9fb035e02cc05c846c815b001c3a08011031e2f7447088930e261924344858d0bb629841cc8d070b4e05a412a8c58814b1d045fb878d0a861a0457a4049800e1c9c3a08011031e2f7446d8ab30e261634530839919220a440b0816904aa0cea018c18f0022176c00386890e26192444788b511b6376c0ff8b5e805f31ac0f08eb1047a0612008c15d002204440e4802f0f7a0044086807a805f06b426d8011802224dc00ac4d71691004600a81c9019a1ef400883f7005e00a419981b10092146434c8d90805f07240668015018a313a00ac18f002a24a40b28011000e03343288765039207cc2fb831105be00c470a40158392034406640118392001c03081bd002210ac51c8527066e1eec0854011800e072403081bd014a0054008802f0221004605281110392001c03081bd01fa035c05280fb03ce02344c180150f7a122419981350a6e27b407f89a905d60dcc2088b51002222cc05681a501a603ac0e240ff831e059400b86810db218dc2fb40fd89b6029207dc1c9000e018406881bc81e3001c0c786a706320422070c70f0bea0f7a06bc0290f72285a06ac2f101a902f64658405156620c41b087f116aa047405e40cd8c86001e01a8d3f000d02d60928172816313844a440af812602d2050c1fd0135019612780648137024c09d4083831e17b40ae404782560522003c0470106001c0b68166808f001c17880468107011c003816d02be2afc178809a808f011c003816d006a01ee26d8028808f011c003816d023224b202ac039009b34941e24047813a24a40c78047000e015401a89330072059416f86510e421c3c0b6893d09ae01cc1e28241172e01344a381ab015d01360b285f50ca21c3c61685130c7a2354466850b1172208c57488bb03861904209804c80ab001c01c818f0ca205b40a7815f016224bc08089470356123c4f681bf01e60152023c047013901262928776808f001c0b68397031e00e401a8d25008e0b040f6809a808f00ac0b680291a4a00e4390839705be01241e2867b126624bc2158747008d012616f802b02da00a401c8721072e057c0588347126624bc3a38047085606ac24785d501f6)) (q (ReplayFast.packedGroup 6 0x8c04780890e0e01f2002c093009202641ec40018002001401a80ab02820212002c027000200440028035027a0212002c035000200bc01380111a3a07246878053085617ec04286bf000e001426d8067004a24cc5278c2d0e8e235446688d3125e297c46e889f02060282002c001005e0012008c03505d601cc008814b19fe00fc04883bf00ee024c057816d01160254217803d01bd009e0008035004e013a017c2970e6e068c04b82ed0166329a013c03505d601cc04880930132008646184db115d001e31b864d019900060e4800700be07240038021006a0054042806d0002023426c8035010a000406189c7006a00da010c1c9000e005404680430182035c011804b015a015404080b102620114062802703de00bc01983d3018e202c28d806902ea296458980208067010c0ed80d0805f008c060829b01cd009e14c8e130a36021a00ac7bb00860742003c0350392001c00a802f010a04f401a81c9000e014c00a802f0066009c042403385e603242e4809a805f00d40b68029027a00d40b6802900a600bc013c027189d00be05e8073007205b409880c1005e0a6c06a821f025e01a405381b903ad00be0668057017a030406c807d013e031c09880e107a61bcc09781da802b0724003804b01960304011807d08ae014c098801505f205ac70380ae802b031405d804b01960304011807d08ae04c404f85ad025e029c0ed8015013210d200ac0c90096008c060829b033a034a003c1c900c2001c70a400989b6267a003c1c90162017408b81e300ba001c05e81d4800f017438d8035002a0024215864d1a36350c2fd8251119623544698b2d1566208c44f85070d821a04003815b00e201dc0dd818b0ba2024c1ea400780721c6c01a80c1009a01f422b82f901be03040268073007200d414c8801000e00ca00ec0930129002602e800900e201dc26d8c78801301740608035006600246274015807200d4060801d01b2027c215804d00fa18dc22b8d1b0bf62cb428380df002a00bc0194015802a1324625405d806a03744bd893d00ba02f469b405d8e3600d404280290f7a10ac6a188d3113e17ec49e80c100ba0944360868100d631ac088405d806a021401487bd085617ec01c80c101b2013431b808300ba2cb2058c0230182032c03e808f00b300d40274053818205140588127017e122405180b700b1002605e80b90012014a041c0570106005447c40cf8f7a122433d803b0db902fe05f80c1028a049c06781cc817f04c40608145024e047a00ac199014e0052013c0bd018202e463580bf00e205ac013807c805f007401780cc811f01cc178808901220a7404783d2818b04c40a880c4818700bc05f404b8046030a00ac0e903be04dc025836d002900be06080bd005d02fe39a80c1017a10146fb80be810f010c04340c583420312070c0c10ba62e6c2e6408780aa020404340d382b2087c1048002812f1cdc17680d2800b025c00240ab8156001206cc84d0009035e1be80048037006c00240d581ca0012069c1cf0009031e063800481a30ee4002404380860012067c115000902de05b8004819b044c00240cb8c0a0012062caa70009030e5db80048183165c00240bf9a46001205ec603000902e6614800481672e9400240b18c020012056cbd900090296657800481472774002409f8a120012019c03300090256444800481232b8c002408f83020012044cbc50009020e15e80048103197c002407d8b76001203bc187000901c60bb800480cb1834002405b87de001202bc271000901563388004809b16e400240498b360012020c6cf000900ee2638004804705fc002401f8c22001200ec1b70009004639b804b026e28cc67b8078800b00d469f8004800f0d241b68bf7091612e2002c01d002200141748b48800b00d400e800518d2063c00885f5006a00740428039000e007c50b80df0a0e00a40e087bd1905007e04280390186037a008c01d169200d400e8085000a25ec692801105c212544cf4011806a00744bd8011000a00d400e808505e20d52008c035003a25ec020803b142e0214002826f007234944888007011e03441788179142a020c0498099077e007c0e084f9115e0674283829b002208ec0e580230305010600e80350076285c0428c830f7a00a201dc035003a0104042402188d6161200ec01d0076001a00ec021000a349401c804905ae0b7c70a801d06d60efc1a380e3060a081c1c5401d806a008402480051a4a0b5c16f8e1502f61ef4215818f05d2027432280070e8200e42fa81b30e361c3c04780df1266141c0d380a70aea0a5c3b4820503ca236c475813d189e1ce43108c3506a6167420282c7069200742eb404980aa015c0c780210bea001c040899311962acc01a842b000e00e438d80050cf61ef402680490692123c0678bf70d02150c0df405580ae0204003818f004217d44c988cb156600e4002871b006a037c215800f0cf61ef402a8349019e1a0436c84890279015e04080070e82063c01085f51326233446e8ed711a6227c5748aa90eca00e438d870f006a023c322810703820f2c68085070a1608c40028dd5000a001c0c788270fa2163c34286250d0e0762010c007004200ee0028035011e01c2010c02102ba034468d402180420014064803b09b612544944023800a0324137817903d6024c519837500b6) (q (ReplayFast.packedGroup 4 0x28ac01180088023000c0008005002a00d40068d3f005a019c04e800b010a313c07980070e221c742f182530c9a11045808121149e234c09185070e8e227c2c08019125d00160018001002a00d40068d3f005a019c04e8007010a1c4438e800b01420014008892f1252251c2f48ec704b2233458088dd0246000c00a800d0eca019c042871105ea1d1c0374005802a003400580a1125e03244798933000a12542ec868b1c7900160008015001a23cc499800b019200140508495128e24bc71e85e30d15004600581270076122400880650da6029c0d381471b21005600180f68023049c01d80650912006c0da816f067d001600280408017000c02c400981e6011c0b886ff0d9a1b2c0264003806a000c003c111027a24f2001c00303920052001c1c9006a343c01a807300060bac67f8093012201dc010400380021c3400385e90e3a00d403980310012000c2158c2d0c9a094446688d311ba227c10186bb0d021a240b6802909b624bc05a812b1635000e000803909121ef40328e15002e1a0405186d30db6003c4f682810b0a046c2aa8003014a018a004c001000e00d4008842b001224b403f800b005624ba004c007006a0044215800902da01ea004c00100fe0022003c00700e6007467f4007806a34740398006802301940674007803e) (ReplayFast.packedGroup 2 0xc005800105ae1afc03a8023052e02a401a80850392313c00380f301b6007c6b3807903a62efc028805b03362bc2000c001000600540058035010a00343888d3f189e001c01680f300ce00140088947024e12242c3857f0246003c009801b1a3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459767 : (runProg 6 (evenMask 217) (s2459767,get4 s2459767 0) p2459767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  intro h14 h44 h60 h64 h74 h76 h90 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459767 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1098,Z4115,Z1098,Z1098⟩,Z1787,Z2674⟩,⟨⟨(R u7 Z340 7),Z3745,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1228,Z2049,Z2806⟩,⟨⟨(R u7 Z710 7),Z3902,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1475,(R u101 Z2320 101),(R u121 Z2940 121)⟩,⟨⟨Z906,Z3995,Z906,Z906⟩,Z1592,(R Z2483 u108 108),(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3514,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),Z4146,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z1868 u108 108),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z398 1),Z3792,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1276 121),(R u121 Z2109 121),Z2841⟩,⟨⟨(R u71 Z751 71),Z3932,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1528,Z2362,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z950,Z4042,Z950,Z950⟩,(R Z1629 u64 64),(R u121 Z2532 121),Z3259⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,(R u37 Z1907 37),Z2760⟩,⟨⟨Z496,Z3833,Z496,Z496⟩,Z1372,(R Z2219 u108 108),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z814 1),(R Z3953 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u90 Z1544 90),Z2381,(R u57 Z3106 57)⟩,⟨⟨Z995,Z4067,Z995,Z995⟩,Z1654,Z2594,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3639,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1205,Z1957,Z2786⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z3876,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u60 Z1404 60),(R u60 (R u44 Z2242 44) 60),(R u57 Z2915 57)⟩,⟨⟨Z871,(R Z3971 u14 14),Z871,Z871⟩,Z1566,Z2427,(R u121 Z3150 121)⟩,⟨⟨Z1051,Z4090,Z1051,Z1051⟩,Z1729,Z2651,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1112,Z4128,Z1112,Z1112⟩,Z1814,Z2680⟩,⟨⟨(R u7 Z344 7),Z3756,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1233,Z2054,Z2811⟩,⟨⟨(R u7 Z720 7),Z3910,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1496,Z2332,(R u121 Z2944 121)⟩,⟨⟨Z913,Z4001,Z913,Z913⟩,Z1598,(R Z2487 u108 108),Z3225⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3525,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1148 7),Z4152,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u37 Z1876 37),(R u101 Z2732 101)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3816,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u90 (R u74 Z1317 74) 90),Z2122,Z2856⟩,⟨⟨Z775,(R Z3940 u76 76),Z775,Z775⟩,(R u90 Z1532 90),Z2368,(R u57 Z3013 57)⟩,⟨⟨Z961,Z4048,Z961,Z961⟩,Z1634,Z2563,Z3263⟩⟩,⟨⟨⟨Z158,Z3602,Z158,Z158⟩,Z1189,(R u37 Z1912 37),Z2766⟩,⟨⟨Z531,Z3854,Z531,Z531⟩,Z1385,(R u60 (R u44 Z2226 44) 60),Z2888⟩,⟨⟨(R u65 Z840 65),(R Z3958 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1553,Z2392,(R u57 Z3116 57)⟩,⟨⟨Z1017,Z4072,Z1017,Z1017⟩,Z1658,Z2618,Z3317⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3658,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1213,(R u37 (R u7 Z1974 7) 37),Z2792⟩,⟨⟨Z635,Z3881,Z635,Z635⟩,(R u60 Z1414 60),(R u37 Z2278 37),(R u57 Z2920 57)⟩,⟨⟨Z883,(R Z3975 u14 14),Z883,Z883⟩,Z1572,Z2435,(R Z3179 u64 64)⟩,⟨⟨Z1067,Z4094,Z1067,Z1067⟩,Z1750,(R u60 Z2656 60),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,Z4134,Z1123,Z1123⟩,Z1831,Z2689⟩,⟨⟨(R u71 Z364 71),Z3776,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1251 57),Z2060,Z2824⟩,⟨⟨(R u71 Z736 71),Z3921,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1500,Z2346,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z926,Z4008,Z926,Z926⟩,Z1603,(R u57 Z2497 57),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),Z4157,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u101 Z1891 101),(R u101 Z2742 101)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3824,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u90 (R u74 Z1331 74) 90),(R (R Z2164 u108 108) u122 122),Z2862⟩,⟨⟨Z787,(R Z3945 u76 76),Z787,Z787⟩,Z1536,Z2372,(R u121 Z3037 121)⟩,⟨⟨Z969,Z4053,Z969,Z969⟩,Z1638,Z2568,Z3298⟩⟩,⟨⟨⟨Z186,Z3615,Z186,Z186⟩,Z1195,(R u101 Z1934 101),Z2771⟩,⟨⟨(R Z540 u76 76),Z3861,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1391,(R u60 (R u44 Z2233 44) 60),Z2898⟩,⟨⟨(R u65 Z849 65),(R Z3963 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1557,Z2409,(R u121 Z3132 121)⟩,⟨⟨Z1021,Z4077,Z1021,Z1021⟩,(R u37 (R u1 Z1678 1) 37),Z2643,Z3324⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3668,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1220,(R u101 (R u71 Z2000 71) 101),Z2796⟩,⟨⟨(R Z651 u69 69),Z3886,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u90 Z1431 90),(R u37 Z2287 37),(R u57 Z2925 57)⟩,⟨⟨Z894,Z3982,Z894,Z894⟩,Z1583,Z2450,Z3183⟩,⟨⟨(R Z1075 u69 69),Z4101,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1755,Z2660,Z3388⟩⟩⟩,⟨⟨⟨⟨Z35,Z3508,Z35,Z35⟩,⟨Z1128,Z4139,Z1128,Z1128⟩,Z1848,(R Z2699 u124 124)⟩,⟨⟨(R u71 Z368 71),Z3784,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 (R u90 Z1268 90) 121),(R u121 Z2096 121),Z2833⟩,⟨⟨(R u71 Z745 71),Z3926,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1515,Z2356,Z2999⟩,⟨⟨Z943,Z4037,Z943,Z943⟩,Z1607,(R u121 Z2519 121),Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3578,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),Z4163,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u101 Z1901 101),Z2754⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3828,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1363,Z2207,(R Z2880 u64 64)⟩,⟨⟨Z799,(R Z3949 u76 76),Z799,Z799⟩,Z1540,Z2376,(R u121 Z3041 121)⟩,⟨⟨Z981,Z4059,Z981,Z981⟩,Z1649,(R Z2589 u122 122),Z3305⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3620,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1200,(R u101 Z1938 101),Z2780⟩,⟨⟨(R u44 Z555 44),Z3868,(R u44 Z555 44),(R u44 Z555 44)⟩,Z1399,(R u44 Z2238 44),Z2909⟩,⟨⟨Z859,(R Z3967 u14 14),Z859,Z859⟩,Z1562,Z2415,(R u121 Z3142 121)⟩,⟨⟨(R Z1044 u5 5),Z4085,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u101 (R u65 Z1704 65) 101),Z2647,Z3335⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3691,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1224,Z2030,Z2800⟩,⟨⟨(R u74 Z696 74),(R Z3898 u14 14),(R u74 Z696 74),(R u74 Z696 74)⟩,Z1469,(R u101 Z2311 101),(R u121 Z2936 121)⟩,⟨⟨(R u90 Z901 90),Z3989,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1588,Z2469,Z3198⟩,⟨⟨Z1087,Z4110,Z1087,Z1087⟩,Z1761,(R u60 Z2664 60),Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3449,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1099,Z4118,Z1099,Z1099⟩,Z1791,Z2676⟩,⟨⟨(R u7 Z341 7),Z3746,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1229,Z2050,Z2807⟩,⟨⟨(R u7 Z713 7),Z3905,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1477,(R u101 Z2322 101),(R u121 Z2941 121)⟩,⟨⟨(R u90 Z908 90),Z3997,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1594,(R Z2484 u108 108),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3515,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1139 7),Z4147,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z1869 u108 108),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z402 1),Z3801,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 Z1277 121),Z2112,Z2843⟩,⟨⟨Z758,Z3935,Z758,Z758⟩,Z1529,Z2365,(R u57 Z3010 57)⟩,⟨⟨Z952,Z4043,Z952,Z952⟩,(R Z1631 u64 64),Z2537,Z3260⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,Z1183,(R u37 Z1908 37),Z2762⟩,⟨⟨Z499,Z3835,Z499,Z499⟩,Z1373,(R Z2220 u108 108),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z817 1),(R Z3954 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u90 Z1545 90),Z2382,(R u57 Z3110 57)⟩,⟨⟨Z996,Z4069,Z996,Z996⟩,Z1655,Z2601,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3644,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1209,(R u37 (R u7 Z1962 7) 37),Z2788⟩,⟨⟨Z628,Z3877,Z628,Z628⟩,Z1411,(R u60 (R u44 Z2243 44) 60),(R u57 Z2916 57)⟩,⟨⟨Z876,(R Z3972 u14 14),Z876,Z876⟩,Z1568,Z2430,Z3155⟩,⟨⟨Z1054,Z4091,Z1054,Z1054⟩,Z1732,(R u60 Z2652 60),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3475,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,Z4129,Z1115,Z1115⟩,Z1817,Z2683⟩,⟨⟨(R u71 Z361 71),Z3757,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1235,Z2055,Z2813⟩,⟨⟨(R u7 Z723 7),Z3914,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1497,Z2335,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z917,Z4004,Z917,Z917⟩,Z1600,Z2488,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),Z4153,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u37 Z1882 37),(R u101 Z2734 101)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3820,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u90 Z1319 90),(R u44 Z2128 44),Z2858⟩,⟨⟨Z777,(R Z3941 u76 76),Z777,Z777⟩,(R u90 Z1533 90),Z2369,(R u57 Z3014 57)⟩,⟨⟨Z964,Z4049,Z964,Z964⟩,Z1635,Z2564,Z3292⟩⟩,⟨⟨⟨Z161,Z3604,Z161,Z161⟩,Z1191,(R u37 Z1913 37),Z2767⟩,⟨⟨Z532,Z3858,Z532,Z532⟩,Z1388,(R u44 Z2227 44),Z2889⟩,⟨⟨(R u65 Z843 65),(R Z3959 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1554,Z2394,(R u57 Z3117 57)⟩,⟨⟨Z1018,Z4073,Z1018,Z1018⟩,(R u37 (R u1 Z1666 1) 37),Z2619,Z3319⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3663,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1215,(R u101 (R u71 Z1988 71) 101),Z2793⟩,⟨⟨Z637,Z3882,Z637,Z637⟩,(R u90 Z1421 90),(R u37 Z2281 37),(R u57 Z2922 57)⟩,⟨⟨(R Z885 u26 26),(R Z3976 u14 14),(R Z885 u26 26),(R Z885 u26 26)⟩,Z1580,(R u44 Z2436 44),(R Z3180 u64 64)⟩,⟨⟨(R Z1070 u69 69),Z4096,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1752,Z2657,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,Z4135,Z1124,Z1124⟩,(R u44 Z1836 44),Z2692⟩,⟨⟨(R u71 Z365 71),Z3778,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1253 57),(R u57 Z2074 57),Z2829⟩,⟨⟨(R u71 Z739 71),Z3922,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1502,(R Z2351 u14 14),(R u57 Z2951 57)⟩,⟨⟨Z932,Z4009,Z932,Z932⟩,Z1604,(R u57 Z2499 57),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3574,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),Z4158,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u101 Z1892 101),(R u101 Z2745 101)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3825,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R (R u90 Z1336 90) u122 122),Z2170,Z2863⟩,⟨⟨Z788,(R Z3946 u76 76),Z788,Z788⟩,(R u90 Z1537 90),Z2373,(R u121 Z3038 121)⟩,⟨⟨Z970,Z4055,Z970,Z970⟩,Z1639,Z2580,Z3299⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3616,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1197,(R u101 Z1935 101),Z2772⟩,⟨⟨(R Z541 u76 76),Z3862,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1392,(R u60 (R u44 Z2235 44) 60),Z2906⟩,⟨⟨(R u65 Z853 65),(R Z3964 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1558,Z2411,(R u121 Z3136 121)⟩,⟨⟨Z1022,Z4078,Z1022,Z1022⟩,(R u101 (R u65 Z1692 65) 101),Z2644,Z3325⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3670,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1221,Z2011,Z2797⟩,⟨⟨(R u74 Z679 74),(R Z3895 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,(R (R Z1445 u76 76) u124 124),(R u101 Z2304 101),(R u57 Z2927 57)⟩,⟨⟨(R u90 Z895 90),Z3984,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1584,Z2463,(R Z3184 u64 64)⟩,⟨⟨Z1076,Z4105,Z1076,Z1076⟩,Z1757,(R u60 Z2661 60),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3509,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z4141,Z1129,Z1129⟩,(R Z1865 u108 108),Z2700⟩,⟨⟨(R u71 Z370 71),Z3786,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 (R u90 Z1270 90) 121),(R u121 Z2100 121),Z2834⟩,⟨⟨(R u71 Z746 71),Z3927,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1521 u14 14) u26 26),Z2358,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z945,Z4038,Z945,Z945⟩,Z1608,(R u121 Z2523 121),Z3251⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3579,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),Z4164,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u101 (R Z1904 u69 69) 101),Z2755⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z3829,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,Z1364,Z2214,(R Z2881 u64 64)⟩,⟨⟨Z800,(R Z3950 u76 76),Z800,Z800⟩,Z1541,Z2377,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z992,Z4060,Z992,Z992⟩,Z1650,(R Z2591 u122 122),Z3306⟩⟩,⟨⟨⟨Z287,Z3632,Z287,Z287⟩,Z1201,(R u101 Z1939 101),Z2781⟩,⟨⟨(R u44 Z564 44),Z3873,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u60 Z1401 60),(R u60 (R u44 Z2239 44) 60),Z2910⟩,⟨⟨Z864,(R Z3968 u14 14),Z864,Z864⟩,Z1563,Z2418,(R u121 Z3143 121)⟩,⟨⟨(R Z1046 u5 5),Z4086,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1712,Z2648,Z3339⟩⟩,⟨⟨⟨Z334,Z3696,Z334,Z334⟩,Z1225,Z2031,Z2802⟩,⟨⟨Z702,Z3899,Z702,Z702⟩,Z1470,(R u101 Z2313 101),(R u121 Z2937 121)⟩,⟨⟨Z903,Z3990,Z903,Z903⟩,Z1589,Z2470,Z3204⟩,⟨⟨Z1089,Z4112,Z1089,Z1089⟩,Z1763,(R u60 Z2665 60),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3469,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,Z4121,Z1102,Z1102⟩,Z1799,Z2677⟩,⟨⟨(R u7 Z342 7),Z3752,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1231,Z2051,Z2808⟩,⟨⟨(R u7 Z714 7),Z3906,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1494,Z2325,(R u121 Z2942 121)⟩,⟨⟨Z909,Z3998,Z909,Z909⟩,Z1595,Z2485,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),Z4148,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z1870 u108 108),Z2722⟩,⟨⟨(R Z410 u10 10),Z3803,(R Z410 u10 10),(R Z410 u10 10)⟩,(R u121 Z1279 121),Z2117,Z2850⟩,⟨⟨Z764,Z3936,Z764,Z764⟩,Z1530,Z2366,(R u57 Z3011 57)⟩,⟨⟨Z954,Z4044,Z954,Z954⟩,(R Z1632 u64 64),Z2541,Z3261⟩⟩,⟨⟨⟨Z155,Z3599,Z155,Z155⟩,Z1184,(R u37 Z1909 37),Z2764⟩,⟨⟨Z503,Z3837,Z503,Z503⟩,Z1374,(R Z2221 u108 108),Z2886⟩,⟨⟨(R u1 Z823 1),(R Z3955 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1546,Z2385,(R u57 Z3111 57)⟩,⟨⟨Z1002,Z4070,Z1002,Z1002⟩,Z1656,Z2615,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3645,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1210,(R u37 (R u7 Z1971 7) 37),Z2790⟩,⟨⟨Z629,Z3879,Z629,Z629⟩,(R u60 Z1412 60),(R u44 Z2245 44),(R u57 Z2918 57)⟩,⟨⟨Z877,(R Z3973 u14 14),Z877,Z877⟩,Z1569,Z2432,Z3158⟩,⟨⟨Z1056,Z4092,Z1056,Z1056⟩,Z1734,Z2654,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3479,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1117,Z4132,Z1117,Z1117⟩,Z1818,Z2685⟩,⟨⟨(R u71 Z362 71),Z3763,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1248 57),Z2056,Z2815⟩,⟨⟨(R u7 Z725 7),Z3916,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1498,Z2341,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z919,Z4006,Z919,Z919⟩,Z1601,(R u57 Z2490 57),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3534,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u71 Z1158 71),Z4154,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z424 65),Z3822,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u90 (R u74 Z1326 74) 90),(R u74 Z2152 74),Z2859⟩,⟨⟨Z778,(R Z3943 u76 76),Z778,Z778⟩,Z1534,Z2370,(R u57 Z3015 57)⟩,⟨⟨Z966,Z4050,Z966,Z966⟩,Z1636,Z2565,Z3293⟩⟩,⟨⟨⟨Z163,Z3613,Z163,Z163⟩,Z1193,(R u101 Z1932 101),Z2768⟩,⟨⟨Z535,Z3859,Z535,Z535⟩,Z1389,(R u60 (R u44 Z2229 44) 60),Z2892⟩,⟨⟨(R u65 Z845 65),(R Z3960 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1555,Z2401,(R u57 Z3118 57)⟩,⟨⟨Z1019,Z4074,Z1019,Z1019⟩,(R u37 (R u1 Z1672 1) 37),Z2641,Z3321⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3665,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1217,(R u101 (R u71 Z1997 71) 101),Z2794⟩,⟨⟨Z644,Z3883,Z644,Z644⟩,(R u90 Z1422 90),(R u37 Z2284 37),(R u57 Z2923 57)⟩,⟨⟨Z891,(R Z3978 u14 14),Z891,Z891⟩,Z1581,Z2444,(R Z3181 u64 64)⟩,⟨⟨(R Z1072 u69 69),Z4099,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1753,(R u60 Z2658 60),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3505,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,Z4136,Z1126,Z1126⟩,Z1841,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z366 71),Z3780,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1254 57),(R u57 Z2083 57),Z2830⟩,⟨⟨(R u71 Z740 71),Z3924,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1504,(R Z2354 u14 14),(R u57 Z2952 57)⟩,⟨⟨Z935,Z4035,Z935,Z935⟩,Z1605,(R u57 Z2503 57),Z3239⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3575,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),Z4160,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u101 Z1898 101),Z2748⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3826,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1341,(R u44 Z2179 44),Z2866⟩,⟨⟨Z794,(R Z3947 u76 76),Z794,Z794⟩,(R u90 Z1538 90),Z2374,(R u121 Z3039 121)⟩,⟨⟨Z977,Z4056,Z977,Z977⟩,Z1641,Z2586,Z3300⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3617,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1198,(R u101 Z1936 101),Z2773⟩,⟨⟨Z551,Z3864,Z551,Z551⟩,Z1393,(R u44 Z2236 44),Z2907⟩,⟨⟨(R u65 Z854 65),(R Z3965 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1559,Z2412,(R u121 Z3137 121)⟩,⟨⟨Z1023,Z4079,Z1023,Z1023⟩,(R u101 (R u65 Z1698 65) 101),Z2645,Z3327⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3689,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1222,Z2025,Z2798⟩,⟨⟨(R u74 Z685 74),(R Z3896 u76 76),(R u74 Z685 74),(R u74 Z685 74)⟩,Z1447,(R u101 Z2307 101),(R u57 Z2929 57)⟩,⟨⟨Z897,Z3986,Z897,Z897⟩,Z1585,Z2464,Z3192⟩,⟨⟨Z1080,Z4106,Z1080,Z1080⟩,Z1758,(R u60 Z2662 60),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3510,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),Z4143,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z1866 u108 108),(R u37 Z2703 37)⟩,⟨⟨Z386,Z3787,Z386,Z386⟩,(R u121 (R u90 Z1271 90) 121),(R u121 Z2102 121),Z2837⟩,⟨⟨(R u71 Z748 71),Z3928,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1525 u14 14) u26 26),Z2359,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z947,Z4040,Z947,Z947⟩,Z1611,(R u121 Z2525 121),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),Z4167,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z1905,Z2757⟩,⟨⟨Z493,Z3830,Z493,Z493⟩,Z1365,(R Z2217 u108 108),Z2882⟩,⟨⟨Z804,(R Z3951 u76 76),Z804,Z804⟩,Z1542,Z2378,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z993,Z4063,Z993,Z993⟩,Z1651,(R Z2592 u122 122),Z3310⟩⟩,⟨⟨⟨Z290,Z3633,Z290,Z290⟩,Z1202,(R u101 Z1940 101),Z2783⟩,⟨⟨Z599,Z3874,Z599,Z599⟩,Z1402,(R u60 (R u44 Z2240 44) 60),Z2911⟩,⟨⟨Z865,(R Z3969 u14 14),Z865,Z865⟩,Z1564,Z2420,(R u121 Z3144 121)⟩,⟨⟨(R Z1049 u5 5),Z4088,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1726,(R u60 Z2649 60),Z3341⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3729,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1226,Z2033,Z2803⟩,⟨⟨Z705,Z3900,Z705,Z705⟩,Z1471,(R u101 Z2316 101),(R u121 Z2938 121)⟩,⟨⟨(R u90 Z904 90),Z3993,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1590,Z2471,(R Z3205 u122 122)⟩,⟨⟨Z1091,Z4113,Z1091,Z1091⟩,Z1765,Z2666,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3471,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,Z4125,Z1103,Z1103⟩,Z1813,Z2679⟩,⟨⟨(R u7 Z343 7),Z3754,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1232,Z2053,Z2810⟩,⟨⟨(R u7 Z716 7),Z3908,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1495,Z2329,(R u121 Z2943 121)⟩,⟨⟨(R u90 Z910 90),Z4000,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1597,(R Z2486 u108 108),Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3522,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z4149,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u37 Z1875 37),(R u101 Z2729 101)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3805,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u121 Z1280 121),(R u44 Z2119 44),Z2855⟩,⟨⟨Z768,(R (R Z3939 u14 14) u76 76),Z768,Z768⟩,(R u90 Z1531 90),Z2367,(R u57 Z3012 57)⟩,⟨⟨Z958,Z4046,Z958,Z958⟩,Z1633,Z2562,Z3262⟩⟩,⟨⟨⟨Z157,Z3601,Z157,Z157⟩,Z1187,(R u37 Z1910 37),Z2765⟩,⟨⟨Z515,Z3841,Z515,Z515⟩,Z1384,Z2222,Z2887⟩,⟨⟨Z833,(R Z3956 u76 76),Z833,Z833⟩,Z1550,Z2388,(R u57 Z3112 57)⟩,⟨⟨Z1014,Z4071,Z1014,Z1014⟩,Z1657,Z2616,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3651,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1212,(R u37 (R u7 Z1973 7) 37),Z2791⟩,⟨⟨Z631,Z3880,Z631,Z631⟩,(R u60 Z1413 60),Z2276,(R u57 Z2919 57)⟩,⟨⟨Z880,(R Z3974 u14 14),Z880,Z880⟩,Z1571,Z2434,Z3168⟩,⟨⟨Z1058,Z4093,Z1058,Z1058⟩,Z1749,(R u60 Z2655 60),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,Z4133,Z1121,Z1121⟩,(R u44 Z1829 44),Z2686⟩,⟨⟨(R u71 Z363 71),Z3775,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1250 57),Z2057,Z2821⟩,⟨⟨(R u71 Z733 71),Z3920,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1499,Z2343,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z922,Z4007,Z922,Z922⟩,Z1602,(R u57 Z2493 57),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3545,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1161 71),Z4156,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u101 Z1890 101),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z431 65),Z3823,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u90 (R u74 Z1328 74) 90),(R u74 Z2161 74),Z2860⟩,⟨⟨(R Z780 u14 14),(R Z3944 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,Z1535,Z2371,(R u121 Z3036 121)⟩,⟨⟨Z968,Z4052,Z968,Z968⟩,Z1637,Z2567,Z3294⟩⟩,⟨⟨⟨Z183,Z3614,Z183,Z183⟩,Z1194,(R u101 Z1933 101),Z2770⟩,⟨⟨Z538,Z3860,Z538,Z538⟩,Z1390,(R u60 (R u44 Z2231 44) 60),Z2897⟩,⟨⟨(R u65 Z847 65),(R Z3961 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1556,Z2404,(R u57 Z3123 57)⟩,⟨⟨Z1020,Z4075,Z1020,Z1020⟩,(R u37 (R u1 Z1677 1) 37),Z2642,Z3322⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3666,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1219,(R u101 (R u71 Z1999 71) 101),Z2795⟩,⟨⟨(R Z647 u69 69),Z3884,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1425,(R u37 Z2285 37),(R u57 Z2924 57)⟩,⟨⟨(R u90 Z892 90),(R Z3979 u14 14),(R u90 Z892 90),(R u90 Z892 90)⟩,Z1582,(R u44 Z2448 44),(R Z3182 u64 64)⟩,⟨⟨(R Z1073 u69 69),Z4100,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1754,Z2659,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3506,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1127,Z4138,Z1127,Z1127⟩,Z1845,(R Z2698 u124 124)⟩,⟨⟨(R u71 Z367 71),Z3783,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 (R u90 Z1265 90) 121),(R u121 Z2093 121),Z2832⟩,⟨⟨(R u71 Z742 71),Z3925,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1509,(R Z2355 u14 14),(R u57 Z2954 57)⟩,⟨⟨Z940,Z4036,Z940,Z940⟩,Z1606,(R u121 Z2516 121),Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3577,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),Z4161,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u101 Z1899 101),Z2753⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3827,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1362,Z2188,Z2872⟩,⟨⟨Z798,(R Z3948 u76 76),Z798,Z798⟩,(R u90 Z1539 90),Z2375,(R u121 Z3040 121)⟩,⟨⟨Z979,Z4057,Z979,Z979⟩,Z1643,(R Z2588 u122 122),Z3304⟩⟩,⟨⟨⟨Z247,Z3619,Z247,Z247⟩,Z1199,(R u101 Z1937 101),Z2776⟩,⟨⟨(R u44 Z553 44),Z3866,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1394,(R u60 (R u44 Z2237 44) 60),Z2908⟩,⟨⟨(R u65 Z856 65),(R Z3966 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1560,Z2414,(R u121 Z3138 121)⟩,⟨⟨Z1032,Z4080,Z1032,Z1032⟩,(R u101 (R u65 Z1703 65) 101),Z2646,Z3328⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3690,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1223,Z2028,Z2799⟩,⟨⟨(R u74 Z689 74),(R Z3897 u14 14),(R u74 Z689 74),(R u74 Z689 74)⟩,Z1449,(R u101 Z2310 101),(R u121 Z2935 121)⟩,⟨⟨(R u90 Z899 90),Z3987,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1586,Z2465,Z3193⟩,⟨⟨Z1083,Z4108,Z1083,Z1083⟩,Z1760,Z2663,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3512,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),Z4145,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1867,(R u37 Z2710 37)⟩,⟨⟨Z387,Z3789,Z387,Z387⟩,(R u121 Z1274 121),(R u121 Z2106 121),Z2839⟩,⟨⟨(R u71 Z749 71),Z3930,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u90 Z1527 90),Z2361,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z948,Z4041,Z948,Z948⟩,(R Z1628 u64 64),(R u121 Z2529 121),Z3258⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1175 71),(R u37 Z1906 37),Z2758⟩,⟨⟨Z494,Z3832,Z494,Z494⟩,Z1366,(R Z2218 u108 108),(R Z2883 u64 64)⟩,⟨⟨Z811,(R Z3952 u76 76),Z811,Z811⟩,(R u90 Z1543 90),Z2379,Z3105⟩,⟨⟨Z994,Z4066,Z994,Z994⟩,Z1653,(R Z2593 u122 122),(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z293,Z3635,Z293,Z293⟩,Z1203,(R u101 Z1941 101),Z2784⟩,⟨⟨Z611,Z3875,Z611,Z611⟩,(R u60 Z1403 60),(R u44 Z2241 44),(R u57 Z2914 57)⟩,⟨⟨Z868,(R Z3970 u14 14),Z868,Z868⟩,Z1565,Z2424,(R u121 Z3149 121)⟩,⟨⟨Z1050,Z4089,Z1050,Z1050⟩,Z1728,Z2650,Z3351⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3742,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1227,Z2048,Z2804⟩,⟨⟨(R u7 Z707 7),Z3901,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1473,(R u101 Z2317 101),(R u121 Z2939 121)⟩,⟨⟨(R u90 Z905 90),Z3994,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1591,(R Z2482 u108 108),(R Z3206 u122 122)⟩,⟨⟨Z1094,Z4114,Z1094,Z1094⟩,Z1773,(R u60 Z2667 60),Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459767 ok2459767)
