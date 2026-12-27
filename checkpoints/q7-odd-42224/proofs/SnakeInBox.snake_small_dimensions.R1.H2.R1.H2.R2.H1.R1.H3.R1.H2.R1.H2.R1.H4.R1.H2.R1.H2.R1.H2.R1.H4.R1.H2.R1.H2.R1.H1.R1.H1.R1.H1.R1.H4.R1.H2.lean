import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2304844 : Store4 := (node (node (node (node (node (lf 286725) (lf 140200551866527) (lf 7449960491) (lf 3408241)) (node (lf 116558702772370) (lf 1925325) (lf 9445818463007429755056) (lf 85772107743256)) (node (lf 123708011454621) (lf 6510288969) (lf 141304359002353) (lf 105565599039546)) (node (lf 106114751783085) (lf 1843297) (lf 3506487) (lf 15435874383))) (node (node (lf 1368199) (lf 1597507) (lf 139104127639781) (lf 3416479)) (node (lf 10805780617) (lf 14832738445) (lf 2040039) (lf 138548666662936)) (node (lf 125355869667490) (lf 6376104027) (lf 141303956250817) (lf 109964048269376)) (node (lf 483379) (lf 7181475939) (lf 3178821) (lf 139652204838996))) (node (node (lf 647185) (lf 125908377215173) (lf 69826572574823) (lf 11274616839)) (node (lf 14832378013) (lf 62128917192721) (lf 114852675792889672658419772) (lf 138548935098396)) (node (lf 89464347826477860678582280) (lf 68725718556701) (lf 3383707) (lf 14227767363)) (node (lf 94905178124558541550665770) (lf 13208364209916567142438) (lf 3490133) (lf 16644964464))) (node (node (lf 3288604689) (lf 119311039013001) (lf 62129856946257) (lf 14227767303)) (node (lf 53330676293663) (lf 102762974726248130400632900) (lf 14093889002892771967038) (lf 138549740404776)) (node (lf 7449600047) (lf 9298167940976811344028) (lf 3440925) (lf 13422420040)) (node (lf 4362592287) (lf 132506789404873) (lf 3514795) (lf 4362592287)))) (node (node (node (lf 1335431) (lf 96716463925156082222497824) (lf 16040943787) (lf 3506545)) (node (lf 204823) (lf 1925315) (lf 958515) (lf 105563317338136)) (node (lf 123708011454609) (lf 53332287332377) (lf 141304358969569) (lf 12482895930)) (node (lf 106114751766697) (lf 106390194929471083827036192) (lf 3178813) (lf 2031695))) (node (node (lf 40133852209157) (lf 811075) (lf 132507057823917) (lf 3539325)) (node (lf 50029725442067) (lf 909391) (lf 16712016089) (lf 102265050841116)) (node (lf 56628003282983) (lf 14832853147) (lf 9482770504547611443392) (lf 123158187999296)) (node (lf 3825524759) (lf 1876069) (lf 3408201) (lf 16644833376))) (node (node (lf 1187975) (lf 1630279) (lf 69826438291503) (lf 12482723847)) (node (lf 4228112407) (lf 132506252353737) (lf 114852675792886373586534460) (lf 105564391079976)) (node (lf 1342130966160039970) (lf 139103322218715) (lf 3260687) (lf 15301640259)) (node (lf 12752216218) (lf 57731273498697) (lf 3424599) (lf 17047683198))) (node (node (lf 14026940553) (lf 8560226109437932765320) (lf 62129722499121) (lf 15301640199)) (node (lf 53330676293661) (lf 12544308438262711230532) (lf 2105473) (lf 1409091)) (node (lf 16040452267) (lf 1826911) (lf 3375401) (lf 125357748158536)) (node (lf 4228341807) (lf 136905372803301) (lf 3457381) (lf 4228341807)))) (node (node (node (lf 106663500726406) (lf 96718788228421268019740704) (lf 68727060930667) (lf 3506547)) (node (lf 1253401) (lf 6241787981) (lf 811091) (lf 10201194520)) (node (lf 1400995) (lf 136904298930389) (lf 141304358772929) (lf 125356808634426)) (node (lf 132503030833297) (lf 123709890896033) (lf 3350935) (lf 17046683727))) (node (node (lf 40134926016521) (lf 46734412161093) (lf 139104127590605) (lf 3441023)) (node (lf 102815008792731) (lf 1958095) (lf 8389615707) (lf 10469629980)) (node (lf 88859811084653856798556166) (lf 68725718605909) (lf 3285391) (lf 16644571200)) (node (lf 1396146674166186006) (lf 13134604257418583777348) (lf 3260747) (lf 131956697071716))) (node (node (lf 1302663) (lf 1035941177349128326) (lf 132507192090799) (lf 1597447)) (node (lf 12819095707) (lf 8265082710607389065360) (lf 16980476124) (lf 11274936360)) (node (lf 129205167022243) (lf 139103322218709) (lf 3408153) (lf 16107044931)) (node (lf 68723839311931) (lf 57731273269289) (lf 3490139) (lf 68723839311931))) (node (node (lf 10537345171) (lf 647245) (lf 111225898279994892218925104) (lf 16107044871)) (node (lf 53330676293649) (lf 1540282755513466950) (lf 70927023743073) (lf 14228488276)) (node (lf 1450033) (lf 6510338079) (lf 3506473) (lf 138551887888456)) (node (lf 8523341855) (lf 136905372803273) (lf 3424615) (lf 8523341855)))) (node (node (node (lf 319495) (lf 140750441922720) (lf 68727060930637) (lf 3187075)) (node (lf 10330573028833030774806) (lf 15906513101) (lf 8389566565) (lf 125354526933016)) (node (lf 1417385) (lf 136904298930329) (lf 141304224686305) (lf 138550948364346)) (node (lf 132504104607889) (lf 9445746397716005126304) (lf 3473729) (lf 126458065109076))) (node (node (lf 756688309946753158) (lf 55531042021381) (lf 8855504637150434525356) (lf 10200743943)) (node (lf 1286173) (lf 62128917192781) (lf 8523833403) (lf 125354795368476)) (node (lf 26940786663433) (lf 53332555767837) (lf 3449251) (lf 13423370312)) (node (lf 4362543129) (lf 57731273252903) (lf 3375445) (lf 131956831289446))) (node (node (lf 1695919) (lf 99135754527527676485877828) (lf 8855513644349823500462) (lf 13422878792)) (node (lf 1318945) (lf 5704933395) (lf 69826438225983) (lf 125355600674856)) (node (lf 1062946280693907596) (lf 139103053717661) (lf 3522841) (lf 16912449603)) (node (lf 1564735) (lf 62129453998121) (lf 3375457) (lf 1564735))) (node (node (lf 1286297) (lf 12175328519692063703106) (lf 9445818464107210014896) (lf 16912449543)) (node (lf 123708011454623) (lf 1777753) (lf 70926889525313) (lf 16107536496)) (node (lf 35737416572945) (lf 8523603999) (lf 3359031) (lf 15033172047)) (node (lf 140200686117051) (lf 8855486620552901755048) (lf 3211631) (lf 140200686117051))))) (node (node (node (node (lf 286739) (lf 1144019871287591070) (lf 7181459499) (lf 3441009)) (node (lf 1237015) (lf 1794255) (lf 1007733) (lf 92369177608216)) (node (lf 106113677861009) (lf 6510288921) (lf 141304359002337) (lf 12482797626)) (node (lf 132503030849709) (lf 53332690051153) (lf 3522871) (lf 15436734566))) (node (node (lf 1630343) (lf 565315) (lf 139104127639725) (lf 3441021)) (node (lf 972865490711134344) (lf 663631) (lf 2089191) (lf 139648178307096)) (node (lf 1368103) (lf 6376087579) (lf 141303956119745) (lf 12885549120)) (node (lf 417827) (lf 6778806307) (lf 3227975) (lf 125359358771296))) (node (node (lf 647199) (lf 954875284611965122) (lf 62129856897071) (lf 11275395112)) (node (lf 4228128799) (lf 101553310987325458780586000) (lf 114852675792889672658288700) (lf 139648446742556)) (node (lf 10920940896786848227336) (lf 68725718491165) (lf 3162383) (lf 14228676692)) (node (lf 94905178124558541550665754) (lf 1071984270166769830) (lf 3539285) (lf 138554572243056))) (node (node (lf 5436088337) (lf 128107132035209) (lf 62129856946225) (lf 14228185172)) (node (lf 35736342732825) (lf 12544200349672429731908) (lf 14093884496544365527102) (lf 139649252048936)) (node (lf 12819243183) (lf 9298167940976811278492) (lf 3178785) (lf 13893173320)) (node (lf 8523358271) (lf 136904835915977) (lf 3375461) (lf 8523358271)))) (node (node (node (lf 1335443) (lf 96718788228421268288241712) (lf 130857723322538) (lf 3359091)) (node (lf 188435) (lf 1925339) (lf 1007715) (lf 10201096216)) (node (lf 8264866511433774596240) (lf 48933972287513) (lf 141304358969537) (lf 13893058618)) (node (lf 132503030833321) (lf 106390194929469984315408416) (lf 3195197) (lf 2031823))) (node (node (lf 40134925950981) (lf 1614019) (lf 139104396091597) (lf 3359103)) (node (lf 50031738724379) (lf 1712335) (lf 140754200363224) (lf 105563585773596)) (node (lf 6912548903) (lf 1810525) (lf 3195139) (lf 125357211287616)) (node (lf 3422871575) (lf 107598678076773038304280644) (lf 3457353) (lf 138553498501216))) (node (node (lf 1302673) (lf 6912811079) (lf 110620845065368920025317422) (lf 12483354682)) (node (lf 6375858207) (lf 123709085524113) (lf 140754468831452) (lf 11274838056)) (node (lf 102816082665643) (lf 123709890977949) (lf 3293455) (lf 15302418532)) (node (lf 104466155389082) (lf 57731273498665) (lf 3473751) (lf 139654889193596))) (node (node (lf 14027071633) (lf 8560262138234951729288) (lf 111225898279995991999184976) (lf 15301927012)) (node (lf 35736342700049) (lf 14832836821) (lf 70927023841393) (lf 1597612)) (node (lf 12819226791) (lf 6510338139) (lf 3408169) (lf 126457259802696)) (node (lf 8523341883) (lf 132506789388489) (lf 3506533) (lf 8523341883)))) (node (node (node (lf 1105927) (lf 96718788228420168508112928) (lf 68726792478821) (lf 3539315)) (node (lf 31338296188951) (lf 6241755205) (lf 811059) (lf 13892780056)) (node (lf 1384611) (lf 136903762026697) (lf 141304224751857) (lf 126456320278586)) (node (lf 106114751733905) (lf 123709622460577) (lf 3375425) (lf 17047347326))) (node (node (lf 40134926082057) (lf 55531042054213) (lf 139104127590573) (lf 3473791)) (node (lf 102814874558611) (lf 1712209) (lf 8389615675) (lf 13892812828)) (node (lf 127004935774371) (lf 68725718605853) (lf 3293443) (lf 138551351017536)) (node (lf 1396149973103722518) (lf 15906709733) (lf 3293515) (lf 16644866148))) (node (node (lf 1433735) (lf 1646665) (lf 140203907735783) (lf 1105987)) (node (lf 12819095703) (lf 8855446076609906966672) (lf 140754468831452) (lf 13892911144)) (node (lf 1053937981860438178) (lf 139103322218701) (lf 3424537) (lf 16107724912)) (node (lf 68723570860061) (lf 62129454227529) (lf 3277149) (lf 68723570860061))) (node (node (lf 1253523) (lf 745549) (lf 141303419363565) (lf 16107233392)) (node (lf 87046200935750735069642768) (lf 1540282755513466902) (lf 70927023743041) (lf 15033794656)) (node (lf 35737416622121) (lf 69825498701855) (lf 3522857) (lf 139651399532616)) (node (lf 96114251527134608856825886) (lf 136905372803241) (lf 3457383) (lf 96114251527134608856825886)))) (node (node (node (lf 581639) (lf 1153027620231053472) (lf 68726792429645) (lf 3219847)) (node (lf 10330573028832560988168) (lf 14832738501) (lf 8389566549) (lf 126454038577176)) (node (lf 15369347241) (lf 136903761928345) (lf 141304224686273) (lf 139650460008506)) (node (lf 7084346957107568115856) (lf 9445746397715736690848) (lf 3506497) (lf 131955623329876))) (node (node (lf 900803498022609030) (lf 97926681079912863791333380) (lf 1957999) (lf 10201653272)) (node (lf 10478164998020239958042) (lf 62127843418129) (lf 2072701) (lf 126454307012636)) (node (lf 10920724719606218145800) (lf 53332555702301) (lf 3482023) (lf 647235)) (node (lf 3825541145) (lf 13208364209916567371846) (lf 3391829) (lf 16644882534))) (node (node (lf 927837191354318982) (lf 99135754527523827993837576) (lf 9372026984762365821102) (lf 647175)) (node (lf 18144022470681) (lf 745555) (lf 14093889002893577404510) (lf 126455112319016)) (node (lf 3154468903) (lf 139103053652125) (lf 3277083) (lf 16913031292)) (node (lf 4362592315) (lf 136904835916005) (lf 3408225) (lf 4362592315))) (node (node (lf 14295474329) (lf 1695949) (lf 8892402629997261095088) (lf 16912539772)) (node (lf 106113677893785) (lf 6510288981) (lf 70926889394241) (lf 2031788)) (node (lf 62126769446953) (lf 105785658228184424664121374) (lf 3408183) (lf 15034081376)) (node (lf 140200686117039) (lf 9150634525732254580904) (lf 3285391) (lf 140200686117039))))) (node (node (node (node (lf 9518817198302440767492) (lf 1144019321196232862) (lf 16040960235) (lf 3457393)) (node (lf 1677910035) (lf 1925327) (lf 958563) (lf 11543969816)) (node (lf 123705863905425) (lf 5973286937) (lf 141304359002305) (lf 13087752250)) (node (lf 106114751783081) (lf 106390194929471084095537232) (lf 3359035) (lf 16107044943))) (node (node (lf 1122313) (lf 581699) (lf 139104396091621) (lf 3473789)) (node (lf 1269787) (lf 647239) (lf 17249018089) (lf 92369446043676)) (node (lf 2751782947) (lf 104576584825608357357961242) (lf 141303419248833) (lf 13893107776)) (node (lf 417811) (lf 7181492323) (lf 3342663) (lf 126458870415456))) (node (node (lf 647215) (lf 1026932878649893058) (lf 69826572574767) (lf 1409031)) (node (lf 6375612447) (lf 101553901283135817486237712) (lf 114852675792889672121417788) (lf 11544100904)) (node (lf 15637815465) (lf 105181121531399715726917660) (lf 3211535) (lf 15033172035)) (node (lf 94905178124557991190806554) (lf 1908841) (lf 3359063) (lf 139654083887216))) (node (node (lf 10805715081) (lf 8560262142083443769540) (lf 70926084202545) (lf 15033171975)) (node (lf 53328528777241) (lf 12544308438262711230546) (lf 17114718399) (lf 12483657786)) (node (lf 16040468655) (lf 9298154428528259072156) (lf 3227943) (lf 116561655005256)) (node (lf 69823350956079) (lf 136904835915945) (lf 3391845) (lf 69823350956079)))) (node (node (node (lf 1597587) (lf 96718788228421268288241696) (lf 1941613) (lf 3391859)) (node (lf 253975) (lf 1053962173398220994) (lf 1007699) (lf 13087473688)) (node (lf 2886000675) (lf 53332287234073) (lf 141304358904033) (lf 116560715481146)) (node (lf 106114751766673) (lf 123710025212065) (lf 3277117) (lf 16912449615))) (node (node (lf 22541666230281) (lf 1630403) (lf 139104396091565) (lf 3383707)) (node (lf 10404368998033204142098) (lf 1695943) (lf 8523849851) (lf 13087506460)) (node (lf 6912532515) (lf 53332555817045) (lf 3227907) (lf 126456722931776)) (node (lf 1396149973103820838) (lf 13134604257418583777378) (lf 3195211) (lf 139653010145376))) (node (node (lf 1433745) (lf 98531217785703672605851654) (lf 110621361578709332567638062) (lf 12885426183)) (node (lf 10805829787) (lf 132505178546321) (lf 17181941996) (lf 13087604776)) (node (lf 102815948431523) (lf 139103053766869) (lf 3326223) (lf 15435874371)) (node (lf 12550750362) (lf 62129454243913) (lf 3490135) (lf 12550750362))) (node (node (lf 1812127763) (lf 8560262142083443769480) (lf 111225898279995991999184944) (lf 15435874311)) (node (lf 53328528744465) (lf 120960776315076) (lf 70927023841377) (lf 13423181896)) (node (lf 16040452263) (lf 69825498701915) (lf 3424553) (lf 131954818023496)) (node (lf 69823216705583) (lf 136904835899593) (lf 3359079) (lf 69823216705583)))) (node (node (node (lf 73735) (lf 106115624206496) (lf 68727060930661) (lf 3252619)) (node (lf 48930482233367) (lf 7315628109) (lf 679987) (lf 116558433779736)) (node (lf 1417379) (lf 136903762026649) (lf 141304224751841) (lf 131953878499386)) (node (lf 132504104607913) (lf 9445746397716005191888) (lf 3408193) (lf 123159530176596))) (node (node (lf 110512261177481) (lf 46734143692805) (lf 139104127393965) (lf 3506559)) (node (lf 120409073885339) (lf 53331750395977) (lf 8523833451) (lf 116558702215196)) (node (lf 1035923583015338118) (lf 53332555767885) (lf 3326211) (lf 139650862661696)) (node (lf 1396149972701069334) (lf 129757943210180) (lf 3342667) (lf 138553766936676))) (node (node (lf 1433759) (lf 44535120453701) (lf 132507192058031) (lf 1597575)) (node (lf 14966579351) (lf 696403) (lf 2089087) (lf 116559507521576)) (node (lf 15906218155) (lf 139103322218653) (lf 3473689) (lf 2031683)) (node (lf 68723839311901) (lf 62129454227497) (lf 3211615) (lf 68723839311901))) (node (node (lf 1286291) (lf 745551) (lf 132506789224625) (lf 2031623)) (node (lf 106113677910173) (lf 1540279456575832086) (lf 70927023611969) (lf 15302230116)) (node (lf 62125695688745) (lf 8523604059) (lf 3309867) (lf 14227767375)) (node (lf 106115691405487) (lf 132506789159081) (lf 3506535) (lf 106115691405487)))) (node (node (node (lf 1122439) (lf 1153027620231053472) (lf 139104396091627) (lf 3375485)) (node (lf 84628054252200188107210760) (lf 15906480325) (lf 7852564565) (lf 131951596797976)) (node (lf 1876137) (lf 1008925627771322520) (lf 141304224555201) (lf 12885450816)) (node (lf 8855234388183685070992) (lf 9445746396616225063072) (lf 3522881) (lf 16644735060))) (node (node (lf 900812294115631238) (lf 117111747322053) (lf 62129856929895) (lf 10469212167)) (node (lf 10478164998020239958028) (lf 62128917192777) (lf 68726792364093) (lf 131951865233436)) (node (lf 10920940896786848227366) (lf 68725987057693) (lf 3514795) (lf 1597519)) (node (lf 35737953443865) (lf 13208364209916567371814) (lf 3424597) (lf 138553901154406))) (node (node (lf 1187857) (lf 99135754527527676485877768) (lf 9372022478413690945710) (lf 1105999)) (node (lf 35736342749209) (lf 679955) (lf 14093889002893577404478) (lf 131952670539816)) (node (lf 7449468971) (lf 9298167940976811344076) (lf 3326235) (lf 17046683715)) (node (lf 69823350956091) (lf 128108608659625) (lf 3440993) (lf 69823350956091))) (node (node (lf 1745049) (lf 1679555) (lf 9445818464107209818288) (lf 17046683655)) (node (lf 123705863938201) (lf 5973385289) (lf 70926084087873) (lf 16912842876)) (node (lf 62125695639569) (lf 140202833862815) (lf 3424567) (lf 15301640271)) (node (lf 140200686117023) (lf 9150666052578913616040) (lf 3309935) (lf 140200686117023))))) (node (node (node (node (lf 1204359) (lf 1581121) (lf 15906726059) (lf 3482023)) (node (lf 2080579607) (lf 1794243) (lf 958547) (lf 102264782405656)) (node (lf 123708011454617) (lf 53332287332425) (lf 141304358969585) (lf 109963645616186)) (node (lf 132504104607919) (lf 106390194929471084095537184) (lf 3391803) (lf 16107823216))) (node (node (lf 22541666164741) (lf 680003) (lf 132507057823949) (lf 3506557)) (node (lf 32437673631771) (lf 778319) (lf 17249018073) (lf 11544002588)) (node (lf 3154452519) (lf 14967087323) (lf 9482770506746634698944) (lf 116561118134336)) (node (lf 3825623079) (lf 6913024035) (lf 3375433) (lf 131956428636256))) (node (node (lf 9961593105864873607174) (lf 1026937276964839618) (lf 69826438324327) (lf 1409159)) (node (lf 6375596059) (lf 132505178579145) (lf 114852565098911132447113276) (lf 102265856147496)) (node (lf 1044931881915957384) (lf 123709890978005) (lf 3244303) (lf 15033983072)) (node (lf 12752216234) (lf 62129454243941) (lf 3408215) (lf 16913465468))) (node (node (lf 11879456905) (lf 7969930299079227113608) (lf 62129856716849) (lf 15033491552)) (node (lf 35736342732817) (lf 12544308436063486623812) (lf 1153061708313116862) (lf 12886310976)) (node (lf 12819226795) (lf 9298167940976408625308) (lf 3260711) (lf 123158724870216)) (node (lf 69823350956063) (lf 128108608430249) (lf 3424613) (lf 69823350956063)))) (node (node (node (lf 1597603) (lf 96718788228421268288176160) (lf 62129722712165) (lf 3473779)) (node (lf 86871553228934) (lf 5436448837) (lf 1007667) (lf 109961363914776)) (node (lf 1368227) (lf 123709622493385) (lf 141304358904001) (lf 123157785346106)) (node (lf 132504104607917) (lf 123709890961569) (lf 3277119) (lf 16913129596))) (node (node (lf 40133852274697) (lf 1613893) (lf 132507057627309) (lf 3408255)) (node (lf 10404369013426501148690) (lf 1827023) (lf 8389615723) (lf 109961632350236)) (node (lf 6912598055) (lf 53332555816989) (lf 3252619) (lf 131954281152576)) (node (lf 1396149973103820822) (lf 13134604255219359170628) (lf 3244363) (lf 126459138850916))) (node (node (lf 1695889) (lf 927851487757353094) (lf 132507192090855) (lf 12886007872)) (node (lf 12819112095) (lf 132506252353681) (lf 17181941980) (lf 109962437656616)) (node (lf 129205167038635) (lf 139103053766813) (lf 3375385) (lf 15436636262)) (node (lf 35738222026781) (lf 62129454243881) (lf 3539287) (lf 35738222026781))) (node (node (lf 1269907) (lf 8560262142083443753096) (lf 111225898279995991730552880) (lf 15436144742)) (node (lf 53330676293657) (lf 6375923735) (lf 70927023841345) (lf 1695916)) (node (lf 16040583343) (lf 8523620447) (lf 3457321) (lf 16644636744)) (node (lf 8523341871) (lf 136904835899561) (lf 3408231) (lf 8523341871)))) (node (node (node (lf 188423) (lf 140750441922736) (lf 62129722662989) (lf 3449251)) (node (lf 48930482233353) (lf 14027432133) (lf 13651140117477859147826) (lf 123155503644696)) (node (lf 1876131) (lf 136904298930377) (lf 141304224751809) (lf 16644522042)) (node (lf 132503030800529) (lf 9445746397716005191840) (lf 3440961) (lf 125358553464916))) (node (node (lf 110512261243017) (lf 55531042086981) (lf 9298240007368016167116) (lf 3539327)) (node (lf 981871590655615122) (lf 62127843418185) (lf 8523833435) (lf 123155772080156)) (node (lf 1384489) (lf 68725987057749) (lf 3350935) (lf 13422362691)) (node (lf 4362543145) (lf 1892455) (lf 3178833) (lf 139653278580836))) (node (node (lf 1695903) (lf 44535120453641) (lf 140203907735727) (lf 13422362631)) (node (lf 14966841503) (lf 6107603027) (lf 69827243663455) (lf 123156577386536)) (node (lf 15906250925) (lf 139103053717709) (lf 3490073) (lf 2031811)) (node (lf 1423205656265465884) (lf 57731139051561) (lf 3318163) (lf 1423205656265465884))) (node (node (lf 1745043) (lf 876623) (lf 9445818464107210014928) (lf 2031751)) (node (lf 106113677910169) (lf 1540282755513368598) (lf 70926889525345) (lf 15436447846)) (node (lf 62126769446959) (lf 6376087583) (lf 3326251) (lf 14228774996)) (node (lf 106115691405471) (lf 136904835670185) (lf 3539303) (lf 106115691405471)))) (node (node (node (lf 1237127) (lf 140750441808032) (lf 132507057873069) (lf 3391869)) (node (lf 10330573028833030774792) (lf 15906611405) (lf 2089209) (lf 16644243480)) (node (lf 1876141) (lf 1117012018828214424) (lf 141303956250849) (lf 13087801408)) (node (lf 8855301943827497320592) (lf 6913040483) (lf 3547567) (lf 138552693194836))) (node (node (lf 112160656195725) (lf 125907840344261) (lf 69826572574827) (lf 10470088732)) (node (lf 14832345243) (lf 62127843385361) (lf 114852675792889672658419804) (lf 16644276252)) (node (lf 10920940896786378440712) (lf 68725718556749) (lf 3547567) (lf 1695939)) (node (lf 1531963) (lf 13208337187768711561254) (lf 3473749) (lf 139653412798566))) (node (node (lf 5435957261) (lf 99135754527527676485861384) (lf 1974385) (lf 1695879)) (node (lf 53328528793625) (lf 1744981) (lf 14093889002893577273406) (lf 16644374568)) (node (lf 7449468967) (lf 8265136760400524181660) (lf 3391773) (lf 17047249022)) (node (lf 4362592303) (lf 136905372803303) (lf 3490145) (lf 4362592303))) (node (node (lf 1745053) (lf 1794253) (lf 9445818464106941382832) (lf 17046757502)) (node (lf 106113677893777) (lf 5973385241) (lf 141304359002361) (lf 17047060606)) (node (lf 62126769446929) (lf 1144036915530023070) (lf 3473719) (lf 15302516836)) (node (lf 140200551866543) (lf 7449976939) (lf 3375473) (lf 140200551866543))))))
set_option maxRecDepth 524288 in
private def p2304844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8b4127445d85621172050c01d014102fe05f888c91ff1104316c39f0779182e16a808905e515262a480468a5714ac00245f9825604fa2d6c46b08e210fc0be88208b0b18b42c241918c5a182a0c1c1910306016a2bbc14d038d112e13c844b0b5a186c2fc453784f214dc2bb4003815a000c0a442a1853e0a840ac48c39186130a47ec37906ea20822b1c563008d09561c2825505e1158e2a186190ac523ee21d847891f3013402582048bf70abc155839a8b1f12b4261417582ea05f40f9c1f30b1e011a2a4c5fb0a9123de20684be91eb0ca40e448f38e1e0dbc38d48f18212087a476c4ad09bd239e47388ec848f08ac12348ef85aa0b92476c47f09020a7c202828c91d703ec083819691d3076444b48e7845608b4132436785620aac23f436185aa0bd20cbc36704fe0d8201ac197006a051a16dc2db06d60bc2472c4ad09da137a471c089013523862e285a68b93022407282f3070e14e629c85c881430194050803891bf062410b48dd8af2027246dc7e70c3920de1f988368b6b16d413c4871891221c246cc09d0fc2084a448c39f079622442b583ac91af17741c548d585aa0bf411982e710960eaa469c31b07ee00dc13548d1874a0e9c3ec48cf89360cdc17242098372076c0d082090fcb1f9446048cd87e2232e18b84aa9193123417248c7810e021429748b5916a1eda455c2331155231624d84c7118721dc17248c1811206ba45fc24b077d22f60c6818100b521562f483aa8c2f12fc2f4c8550bd11566186889a8aa7185c2a9453f8a7e15622a2c545008d1f56125839f077515062a080890fa915be2cb857d112d14ee29d856e9177011c2db86190a8522e608a86fe916f046437f456d8c2e15b245ac11f0dfd22ce40e838a91630af41c548af839e22ba2d7c5af04f122be071820c915b05ec0de80330286027c3fbc56f0c0e15522ddc7f70b7515ae2f2856a91570e7c1d548a984660f4c1d848a7861203bc04c48a58672227a451c3af09220b9a44fc307113d2286119883e913f08cc171489b81ca226a44ec30b113700cc04f45b18a2e134a298c2790a6216c20f4c12703d206b22abc5e10aad1f863f0855291330f6415e825c912f04ac0d64895809a0634102821c9127126c256836f066e137c43284c291230f2c095813c900f123c403488f83c613cc10545c58c5a1712446c06f065202da2c7c5490bf6163a445c1e3041522263f1861c910f06640c3805a910b11041b784e0910712b42604881880a116c0b78169038d0ba60f18441079e0ba243fc2d505e521f625c81c090f7123c26f487982da05940a348778c4616f630b85bc90eb07ac0d748738a32210a438c48f098521be220846a90db047434c486b8b5a09e2434c1eb0e6914de29b85b4909b07d4426485f86de137a066c0cd03920734067885e90cf0fdc430485390a61ca2432c8170c39218e0fd81fd00b5043e0878146904713dc19b838a8bdb208c2f64861863612aa42fc16700b5157e0118856899718842af429b853a0a6c265485d863220d242dc84904d609b411f82d28fd31fa41df4859891a130a42bc4a104a108f611e884090ab181c312423d84da09ac11e82d290a720d43994851820e0c64051484f845608b4135484d83ee016a425c5e90c0e16fa424c2ab055a09b2423c31b1065211630085e58c421792421c42d09992106136826b052e091a29cc5390bb920fe16a82e6907b10cc266483b82321bd241cc31307ee20de28984aa8e871d0c00848358a2a12aa419c517095520c6331877700b5179e30b85e68e0b1c143258010905f06540a3482d8f2a1e84284879c9057065423f45678bf6159a403c807041520a61f784aa904b136c408c8170bb11fee3fd88250eca12743b4849b0ee2204426648278fc615a2412c0770cb21ce400881150dd9208e31685fe8af315e4316854e9043011c13c85450c3616b240fc359099d1fee3fd877109321fe43b4481d8b36177e2f085de90370e1c30fc61f0c42176a404c7eb0c01200e40b85fe8ff71fec40d87208ff720743b784e910061a3c28a87fb0ecd201e31584dc8ff70dbc403462b8ff618aa2f8c6170be1200e40186590e7201cc404481d8ee613fc3b7481b8a2e1dba2c1c53f0b05206619c80e9070d205e316862a902b06f410848078912120c40348038ed21dbc28b87210a2a1d9c27f87730a261db424e876509d2121c241807d0d1e12843b5844106060dbc04481e310061372409c5f10c2e18c2408c4330dd9203e2a085c505e520361b783869017038c1094809822e0042403c1b903c6022426f81af100b18c42bec6170af9200e17988018c621ffe30b85c88ffb121409583bc8ff718b42c947f9823e1bb23fbc6210aa11fd61a084c28c17182c24b47f3877a124c0d847f1865612fa2a6c0470a6e15322e0c0f90212016a29ec53d0b811fbe10687ed8b2a1fae310861e8fbb1f7426647e98bc61f9e31685ec8fcb164c3f1c62d0af11f8630b85968a5f0014023852b0c361512296c0050a5e14b23efc6070bd11f7621686ec8b3b14fc2ce47db8c4216ea3ecc00504f214b430a85ae8faf0b3c0cb847e8fab15e40d747d38e0e1c44386823305c11f46088815305130a2400842e9825606dc1de849303590b8e171848705d11f3e097844307790236046837103c21f361798495035d0cee15c833b0715) (ReplayFast.packedGroup 6 0x1ecc2a0832c87071bec2d086be865b17fc2f185b90ad20f5424e81a1037612e444d83090c9a0ec41d6857d046e124431882e509be0cb41b983830b59037e00080df0dd51cf637786f90856240a38ec309070206ec07288c68c9b06ec1ea83b1044608e442d802d02fa050a2c6c51709fe1cd22c5c00f001a186209dc5170dcd037e26780df0a2e13fc43440df899e145c39381bb0a2e1d5c27f85130e3a1c8c18487350e5e12e42c580df0e7a06840dd84b911361c8c38e864d0e8e12e418481a10af616042be88d50b0e155c318855b0386137c06383230275037e0d081bb0972226c391864d01ca037c0768549008e156c2ba8747000712e42bd857d0b0e18c40e1887d09be137419184010005162e0d081bb0a2e13fc39a85130e5e12e444d875706121c8c38e864d0b1616340eb873d8e7a1f9419c874b004a009c016885b0fc615f43a9863107c61374220872c8b1b06840dd84b911360c24391871d0c9a16343a388d58b0215f42ef863109be13741b9836d087e152429882c1066a0e2a2c5c0e501be03b40eb858b0a89226e0938445035a201426e46eb8d1a1a22000c0010df6000437585a1822a0ade03a861a8003000438c82b70df9153624f87ca856f076c0d086a10e3e0adc36686c0856f01d408a865080031c7c47886eb00021a1c267851509fe144c387871b0e2a03bc0f1817b0422164c3f187e705d209ce25087128003000411dc115038b01d431040018e3e133c28984ff0a2a226c0ed857b0afe16043f1857d0b0e1f6c29d85ab0b9a164c318890700021eb446a87c48003076c25c84dd09be0dbc000413b815a021404c4001855212e40ed86650e8a1e9c0bd8445088210fc10880dd01d6150c023854d0b4215d42d280010b6a0bfc16a808905ea089401983d904620adc12f4001834209cc1908323038a05240008125027604f4019809707aa08ec17149078f2a23543cd490585722082002c0050aea0522481c00d001e181a478c6850e3e133c28a851311e21b92480c4a10ded23c60ed88f10b261f8c44d48f18de61be446ac0ef02f6084244dc1db034223023f2c51709fe1cd43ab833905f21f9239cc0e506720c2439c889a90d7225c413813c90b707ac0d081bb10d621d2375c71f10b6235434f87170dd61afa46ac71f11aa1a84343868103b6073c267851509fe144c34b86a30d3a12e40bd888f0b26205c42f48d58e3e2354354871901c6133c28a84ff0a261c3c38d871506120ce40f1817b0422166c2ef88f3070d239e007800d0e09235638f81a103b6235436084cf0a2a144c35b86bd01de05ec10885930fc6225c25086ba91af003c006861291ab076c0d0871f0d99231e04f8099004e00b4463833907160b8c151822310d5231e3a2877910d71d3c0d6485b8e1a1a543ce86b50342076c45785930fc6215e44b884f89421e6232ac00f0ca91d3e093874e8fcb0b541b785c88ebf1c0434687188e7f00cc39f475b801e003430d47578a2e145439447538b721764171838b045e0acc137474f824a231a3a5c1eb0342027c2a787e30e8f225c3a1c4a10e591cfe04d857910e91cf628b85150a261c84394872f067203942ac8739857a154c46b471f836e06e434146ad8d5a1a9a375c1a103b61b363f288ae8d5b073c372468d8a2e133a333c04b033902ce05981c88cc70ca40e64655801a18fa0a6c14b029a093402d423d90b608f2066c051019908b6156822c802319cc00846538cce1a32328c67b0ca1188631d86208c3719dc30d46198c9e186231fc6630e85185633786148c2718fc30946118cd61842307c67f0c1d1836321860c8c0f191c30346058cb21812146c65f0519175e32e85d68b23004c2c842218ca608822f0c2ad10ad09461568250849f0ab4127424d8cbe1782112c2a5044a0932146c6550519003e007828c801b003414640118ea60042346c747002119463ad80108c431a34008461b8eae004230cc71f002118563a780108c271ab400846118e960042307c75f0021183636680108c0f1bac00846058e7200422f0c73f0021175e39e80108b2319440084287850e0042110c221002109f613e8010845708ac00845358b2214d22aec5910ab909e62eb8278808f175c02340058bae00122b2c6150ac9168e30a85a28b3f186c435452b8c3614aa2c5c61b0b15150e30c85428ae7167c2b945478c42151a2c3c6210b0d0c962f083248b9b17842e645f38c0e18122e8c6070be516ae30385aa892f183c24b45b38c22125a2a5c613092d151e3068496864b174419242798b6609e2023c54b008d150e2a180468a67151c02340058a66001229ac535000909561808254847b213c11e417582f605d21b3c36711cd231e00b88c6915b0f64456489580962252451c49d114523460c688f088970aa422548cd8452234244dc307113522a624e88d491030ac444040cd80ae0332420c84f1081182e17f860a91271274454488589e222122afc4ed112508b6116855e806b0fd401a4875834221d2098c01902611136154844c858b0a8c162423b844608ea1bdc2a706f5093600d824c85870a8c161488d8a3e233242bc22d10ad090e1158242807b007401e4039803a00e201dc01d00750b4615582d085a70aac169408f803e023a22cc2b108b104d60108134848b08ac122445b8562116a1bfc2af06fd09461168250849f)) (q (ReplayFast.packedGroup 6 0x15542a985f30b2e1774237821109b20e22304c2f312120262242c6090d8e1224242849f09421c6c38981bb0112266e1e7812b088206c44c083bc91e301dc478460993361c4424e870d00ee1822492c70b069a24924cdc11f0dc926660728098932f092c4bc4995884a13324c2c975079e05ec2208984932717342fa499186a21fde28a84ce8287050c3fb809c931f24644b6460982261c121c5c38b0c1211c24c6c1190dc9262e0f189748dd706f40bd86ea9313127c479495f8e16108421888e6924b0d5c47341d183a224924aac6ab12aa1b9a497c8c112be182a3fec4f5125d11961e287fd0f86119437083f707ca0fbc3b887bd0f6a261e119849d073e0c2c12588a9107e16e42df87e70b560eec230825888cb129423249858256078c4c24983930608424c2c211077a260e2e885988ab3092c044836088cb11942a6c5590f6911960eb83a9026e1ff43e18465078a0edc1cf83f9062e04ac4c183bd088215324c1c1bb093a17dc2f785f50a7e1f6c2e682ff011223bc305809906560da406c83968ffb0f141ef83f107d21ef43b887b5073e08cc24e83af109620fa2acc11f0df911963d58339078a15643fe87b507b60fa41f683ef0f7a1f0c3b884650dc11ff63d580e506721564184849d11de1ce62e1853f011202622acc309078a06ec37083f307ee0f941f787c30ee21ef43da82bd113e08cc2df85ab04960962232c12b0e7200cc2ac854f0aa215543f387db0a76050423287fd077a124443449818ba215fa4bfc027013d25f624784dc86ef0bd417b82dd0a5a16bc1bb853292f7068c0d2852a92f30f444bc84930922225c4af82f092f304ac0db83bf0bee17d42c185cd112e12541784977882a2386372811f0e21200e26d880308d50e761cb839d06d20acc17888e104b925d624f871a92e7154c2ee492583aa1b943548115124925c6290896692df1f7c31284c092db0dbc26d496b8376255a4b4c31d0955259e0c7821e92cb0b9c2dd809a92c708cc1eb83ab09220b824b0c51f05920c5c1ce455d8aba16d244ec1bd01c62272465c3ed1195257e2e68580904b20941c2495d8d4e256e03a8606907f0bfc41f495189360c2419b8951097d25662d585be901705ec40548ef85fe23ba411c309058203b4411495783d6068442d88051181255608a88c692a70c2446747e5834207ac44b88050fc9254631185bd05c5253e311894d8b7a0b824a5c6bb00ea18524a4c219043e0634431494780ea18fa4a2c4b303a61fd20f4c1a103d1250e24883be928316bc1d1852c80bf167c493805f104124fe0b981e50415228e2f287db0472228a49ec2d705c1084e0bc80eb042524ee35b893980ea194a49bc33f083212fa49ac3a3075924ce3be87490cd220823a7c1ad0e9e06ba45dc02702850b0e45d82c292631e3c007800d0ca124be077820c8cab1ddc32a492d885a10d4495c787001e0034008490b885a242a494c6f9084a1bd2493c1f103de1512492c0750e09248e01680eb013d037e23880df058215121a2c1cf01d20832190c32105ca0a4e149834492431bcc08f87a285230a4414782e2921710cc3d845d385460a9c1c4459b8526167a298c2b9066a0e12149c2e505260b9a1a2c5310ba60d1219dc22704460b9a190c2d706420b920f6c2a9054e136a06fc47108da0ae406f415f897207b402fc44509b9000600086c70daa1b8436f805f099d02f6369892280bf1a0c36586410da2145c28a84ff0a261b2436b86e30dba1c7c2b384b901de0c240ed81a1039e0ce445785930b2a166c3f18585102e132c2ef81ad10fa137c26e80bd06760e2c0af840100be1d1a2b3c6a50d8a0454492455b81120dbc48540ad8972076c0d0820d0b261f8c2c2881710ea06b443e81c31242137c26e8085010e057c0868323015a04c42b3855a924b01d43064923801e0034306492183ba1f9248fc44109b5103e20783a10759247621f840f08d9246e21684d09233200c236491783ba22ba48ac9150f49162e392858a8a930c2c2a4491585aa21a2489c5e50b51244625c81dd10bd243e07780e30d6d24363ed886892170b5418488a705e624262e2854e920f1f6c17148f18e0a235608a86e4908b211423646098bbe1822463c0750c3121a6184833905c9216e25c885e8fcb12e4001475f89b62004178432d89720774105862b0005037e21f859e8007110426e40018002037c3cf86a10e321f1c001832c8e7f14cc2d182248e3b04ac326c39f077d15261eb823311450cb6399832d0f9619ec3c7821f0432218c0c686fc865b1c640f584b903420cb43d585490b1315f4318885e8a9306ec460432d83d612e4196839706d2137c400860a865b06ec17c83170ee2022439f40038f8e1ccc29187ab0a161f2c0f585210f8606840dd878d0eb219e4001889703af12843de4003834206ec0f584b911360c242c087e30afa155c32686310e3a137c1b98543008e15242c485750ab6075c00140df8002037c3af871681bf000406f8731065a07ac3e487538a0a133a196c32d099d1d2e21684d2865b1e74196869e8e8f0db41b988208e3b00b4076809e8dd700cc1ec8142865b0cb4268464d867203940dd889b0612153c2dc85d90e3a0cec1c3838b0afa0db431884dd087e0dcc2d6c2c110410cb637d87310a0a1f2428d87c10a3a1ea40dd87890cea1d540d0840d0866) (q (ReplayFast.packedGroup 6 0x1c24380849f0e3613bc4c686c700621c1c34381d110c2035403d888d0e291c264ba898d0d8e00c438381ab0e3212b438483c507e20fb41f187150e221c4c2758415025611041cf83b9877a1f9c2f885ff0c6211b40b883b88e131a1c018870710c22634363870389421c4c09585210e2a0f3c22084e90a461c3c0d58719095a25b431985d1077a0e7c470455f902e25b203dc71b0e1e06ac38c87010a4e07440f1807b0abe1c32354c817000501ee1c081ab0e32121418a84ab093e13a4290807b0e3623cc38084ad03c60744261886511c900c601889b48c930eac48982588adf14842554443890a0b921b5c4b1098501c62f787db05c100c6343827312ea0dac018870104960f4409581ab0e32121425684ef00e20c642218711073e0efc2f787eb03a2130a221c1ab0e3213bc0e880d50e2a0e7628f837187d212aa1b5c0310e0206dc12583d1025606ac38c832b00fa1c3417e833706821c3c354831901fa127c38d84ad09de078c4bc8369072e147c38a82bd8882241206ac1e3036e15bc220817b100d01c60f184d5036e092c38788f3060225e2018c03100fa1c32018c2bd04960f4409581ab0e320b5417e80310e1e148c083836b06560d041ce83970d520094428807101aa023a1b5c4ab05fa0b541258253090a1f4c38883e90e2a127c38d8441078226c42f7403185fa0b5412583d10256094c0d58719090a0e0419b87d30e22271401842bd85f20c6438783150e1a0b540d5871907a2094c095824b066e1f4c38889c5090a00c61708231045e00c42e589c280631c3c12583d1025606ac38c84850c921c0c38485ab0ba20efc1e0848b074a00c438a83e9093e0ed438d88f3081a13b417884bf0fd6171a018c24b09ee0af444c844300620dac473838486d70dc41b58820938b0b5412585b90b8a270e4c482f08fa70ea41cf87d3077e27062e885be937f122c25f49bd87e21c520f3c1e503ce20824ddc445087e208240dc81b098526e640b88e4936f08343f0809c92ef06ac4bb8718936b2634363495992b2097a4cec9b10bb52616117832b05d924160018813078123fe1e6824b04b9187e25f861f0709239e29c82f080f70cf403d47d5878e23fa382c4410fa90ee61dc896d0e1d0ee6291821703b213721c4c88303c61fba14ac99305ed038615e838881bf165c2ee86030c620844270885f01c203c4222843f096e208406f83b9052a0e120f8c5810afa173431888e6835707c438081ab03721c14343424384860ed23e6c4b50f99234e16a82f08fef09641dd87e70b4d1f3625b8820871712441dd41ab8fee07c4380838b0a2613fc0d543b9858224120d5c71b0e2a13a438784850c9612842f084a5094e1c4c47981e3110a18dc31786350c66160c2f285cd0ba20ba436389630d0e06ac17d83010e1a1c1c469822f04821c441e3839f075d06ae3878715110a18dc2c186350b9a258c34386330be6174422087cd035606b41dc82f109220b541dd870d079a0f1c38387110482234a1dcc12304960ee4383803704da051c159817108dd06ae38a8441092606ac1de83c7023a1c424b1c08912bf0c0c460849505e50e2e372838b10861c5214bc3e9076a0a5c0b2c48108ee059422e48f1860613d43fe85930b8a205c473c2f3091a217a437c62b1029207624a874e8e170fc4430460187d210941da829b04850e2e1c586c703e21c043fb870f093e128438d871311e6078c44286350b9a180438587068c03128438987f70e1e0af41e686008e170fdc43384ab0d0e0c4c305870c8c031fdc38784a10e26127c38d81f10e02078c44286330be616b44374433903a084203dc07b0d510e2e1c5899d0e190e2e0f88701036e1fdc38784fd099a0e2c38386010d5203a437284330e221c2c1f18713073e2612385c1b7090a0b544308687011221a42dd88a68c03133447886e50e16133c21a88e68717133420681f10e0205ec3fb870f09fa121415e83d907160c1c23886a90c02257c3ed85e50e22258c4d9c32b099d26c63ed82e4902b03bc40a49af8bda0eea4d6c4a107f126962e385e5075d07c64d283c50fee1c3c24f84a10e3623cc38981f10d8e0fbc1f983f70e221c54383839f09e211041258301124b24941dd41f1934a0f143fb870f025607c438883ed07d21c1c38a824b060213c422083c1124b17d42f885cd0c620bc4298c48d12d907c609589a5078a145c1cf81f10e2a0fc4383824b077e17bc2f285310b5b10342664531890a0eb20f8c39f025626941e285170fee1c3c32487030e1213c422083bd0dca17d43f385f1124a177c2ff8631099a1c34442896d081a0bec0f781f1096a12dc43785310b5921be278886e935703fc4d4c193043d257e267834f12be13324d3c2d505ca268c17849a58a2e1fdc2428833093e0be426784a106561c4c47982eb0e1a0b5417285b90b8a182c178868704960c6c38349a38fb6171a473c34f11cd268629e858091ab212c17047f78fee235438583530692239c478c4230dc9235628a84cc911f038c17285bb01311f4e16a82df090a1c1c17e87d28adf05ec0f1856f111d121638286870e2e23c4242470591aa01cc38248f18e2e23c4386849b093a1c64388899f8a262652484c1bd12110e2e19c82bd060e13f4074838a933b1b94492c4cd099e108c4924485890a1c52484c0ef02f600cc15e83d9013e) (ReplayFast.packedGroup 6 0x46408e84cd053e10e4089828b0c1e01d41af45c98b9222da4f1c49f0e6922de24f88b691cb044c30745c98b92239242dc3f710b5249635a879501ca2492472c11902261bc4463c0770c0d17262e484d503720fdc16f88e513c6024c2508729062e12ac08e88c693c70fdc0dc82df11ca216c049898893c31adc03a81130ca5262608c86f281270dbc049490585aa24122e4c0350372117c1fb85c91312244c419831707ee145c2678833023a1334189811302320a7c4a389dd93b610e24c4c1190df917260dc83f70b921ccc4c487ab10b70c5c139485383d6216a2e4c3f703720b7c47280350b92214c25545c989420c5c25385c90f4a275e267811d065613343d1840d093a275c42588ee8b9326cc2e449db85160d7a2e4c08905aa0dbc17985c70ffe1f6c31885c911de120c26d81130882252a221c49908852766089895c93af04744ba87a2938b0d04461461f8c2201d435c403593ae0fdc4e284ab062e0c4c01a89d90c3e276c39487330e4e0dbc30585c70fb6277424e89df936623ba4eec11d0e55276e1fb84ab062e0c4c4ed87c30f4e1e6c1b784cf023a182c19587b10b8e127429749d98d3a276c344461f938a00d41fb84ab062e0c4c4ec89db0e52187c39349db87ee17a624f84ab094217a24ecc3f709560c5c18987a70f36187e276861e806b0fdc24f84ab094200d22f4c195022617a40a3826108fe1204202845d02de085a30fc3f7093e12ac17c84a101260dbc01ac7350f8a1e4c33f8195042e187c089884d03ea04d401a49d382321bc24e2c9d713b21484489409385aa274c04989c5119d276608c86f893af06e446b49d5867a1a024e9c30309360cdc4e948c38936230a4e9c38713a314bc2ed49cf8dfa13fc37f49cd882a26042f585e70a7a188c38c4443882a110c4c049cb9396148428b87c293971cbc289873292bf257c39a85070e5d272628f85230e5d271e3dc85210e5927164d1887e93871c9c28b879e937b1864290801093170bb403b822a918f126c139851f0e5626d4396872f05aa12b41cf89810882178c3f38191034e239a429c2df11ca231c1c0827310a5231e16f89bd118e1ccc285898a918f0b5427485170b1a0dbc46389050d5526f63ab87aa936b06e439a49b1822604644ae495b822604644ad499d803a00840a3498d899e030410f48c78226231a4c5c7cb0f3e1eac4c4c2d506de182c2e38113023a1f6c32887b5093a21a403a86c09303126420a897492f3249c2a2897786e6137a4bac39f078e0eb230fc217043e23e4067805b02d605bc0a3826108fd11a64ce838688cf051c087813488c713dc256836f08d225b423384630c3d11a631786350fd6177c25f8469070923ce20a84ad11e5258603f868092bf142c29087c4928b1ca429087a692831c9c290879a924b1e543cf86b506de0cf43434919893625122c4c08903d616240da48db91b612fa479c8f3097d244e08c86e682db120423f816d080a1172482c3390b9123ce220861d0fce239a298c36f0882239c2fa85f10b9a18c429882f2836b06840f581b491cf0e7c1e383bc91cb0be447082730e4e0bfc34448e191c20bfc181879491c31a5417d8696855b09ec15582ad048e099246bc1190d09226627a885e807b00f405148918daa0bec36b488b868223ba432c7ad0f5613ac3d3481b867a206a359c6b311ad21662f886310bea1734178848d09b52076125830106de249424584910ebd0cb6279832c8e371e2c215841d0eb51c6646484be86db12bc20984c0865f0cbc1b6838686d70e844a0433386660daa38bc35b08561342388c0ff01ea016a387c0310e2d1c1e4a182f08e07225c095849307791c0624788c08bd304d40b582168adf13bc445452f8fb623ba221c5e911050ee63f587db066e13ec42c8952806300c44da42738a4612aa0d5c24b05ed01ee09381250a5d00c6139803103561c64383807b05f20c5c189870f0e1a0b5419b8089088616e42e2898905e501ee03d870107720f141e7856f0e290ee6383849f0e361c0c4de870707da1c441cf81ab0e3212b4095807b0e0225dc22084eb07711c0e03d87010e0612aa383c12b006206ec383864b87a2125604483050496192c17a8495092206c44c083be8c97173c2e585830ba206c424983be80f706ac38c807b09de25d203dc98b0c96178403d480783762072402c0ef06120cdc1c3407b80f625d23e9c97b0a8901ee01880890fa61c1c03d81bb026e02440d58719095a20141b3871504e61216095848500050d9e18b851f059209b401c806500ce25841cd832706cd20160d58719095a135401880890e1e23cc42f86370c6a160c2e6895e8fa700c40dd86e50112262c250871302560f4412581b30afe047c2e8864d0e211c26077885f013a14fc31b46c7892a0bd2343c4df10220e1a242c8050365074648c84dc80f709cc1e28031037604ac03d871507e21c1c01981d10ae604fa0e8c3c500f61c541f8870707d21c441cf812b0bee22fa03dc12b078a00c40dd817b00f61c1c01981410ad21f8c0e88493011206c20e8c031037605ec1e2812b00f61c1c01981410ad21f9c45f407b82f600c40dd81ab0e3212141f68711082a2242018c1ab0e3200c4383898d0d8e1c24380849f0e3612b427781e300f60f141f883ed07c61c54388871302f6000c2208415123101ee13981ab0e32)))) (q (q (ReplayFast.packedGroup 6 0x107c498414f829e107c227840a86770c644da40df89e6037a190c33b064102b60dc80ac870f127440442c589e214c214bc427052d09560db899682c30c34402406389d61d7200bc337093613b425684c30c3a205c4b682fb0b8a0b541b782f10c4616f417086270bbe095442f816110fe03241548017070e0e1403185330b46089414785430b6e110416240df86de037a39cc1bb0e71017e0f6805e86430a9c19040ad89e602b23a7c1bb0e9d223e24d888e901313dc40448b5893a2732453c36f11e1009e00a8026852b0c1414a444989e2112241fc30912091c6624d8718900f0aa44dd438989de0e2203dc01900f5089e1138806900b13f448447d3854e23f23a3c2a70e8d08f6424823c8ee712644a14467860a119a3aec49911e5162625c85888773126c1dc475b8a16252239ec3cd130d156e0dc855a888713ac2214705878e1c1206ac4f301a9156617e85588cfb13ec402436787e20d9a325c49b126d084e0de82128bc306ec325436d89320db22abc3c913c9155627a89108a77077c39e40cd80960332128c9c91289078603f8946838b01e40e241df884624b20bac90b125104fe377890281971e2c3ad403580460942012c49f01961b8c4f487a113fe0bfc04884a10f7e009401a877308ce27ea012c49f004a1cd406586e313d21e844ff84a10f7e0bfc16a88e5023a1b0c3db849d08ce1dcc42d87ad133216ec43440cb893e032c36180751171032e24f867d0f2227a43d089ff09421efc09581bb027e0f3c06582d5004a1cd4325877302ea21a447787ad06560d0429184cf0f9505d60448489093a126c0d887b70f9616041f688b70aae26643d640cb837602242dc85c30fc617142b981b10366182c09e81a1019605d209fc49f13d21e84012873513fe06ec25087bf02561f144af864b0ee60fc409f867f0bc204dc04883670f5a0bfc16a81df119e23bc4d987ca83bf02242dc85c30fc614fc0d9809903b2036410c413f893a126c3db89950f95009624f89e90f42009424e89f2804b127c4f487a113fe02240dc84a10f7e243409582ff0f2219f43ae8025036206cc0ef81e10fa6155429d8027027e0f2c45a4027805a009a3e9c1b90136248c013c0270fa5009624f84a10f7e27fc0dc890d0c961dcc4f487a105fe022433f85e10af616043ed85570b9a20fc47780990136229c305822f0656036401287ad06d20c5c1cb84a504d5243624f86e313fe06e424f89e90f420bfc04482d509421efc08e87b7093a119c3b983f711ca1b0c44780e30f96026445b8551121a1eb2504c8c10b06152a447c341111d281e2898842915708cc26684cf081a0cac46a88aa93e727cc3db49c1873e127416a824b05fa08cc1df89c105cd281601b884094070bf416a849d073e0f2411983af0bd614f41734a0180e6183a4ffc49f0d4601cc45c49fd8322178a4fdc11d0f6d27e61f984aa93ef053c0e649f580ea183a4f9c11f13db127c37f49eb884613324ccc089060626623f0c7e1013127a624f8077117322e430749b587e6147c255464b8256192a047c08f014526863c9800f001a183a4c7c9a1118125be2cb821091cb01d4472480b837a202a4acc39f07920eb20a9c1f5039a04440a9491386de24ba1c5c5c50fce0e2c17a424f8046093a44fc95905c11aa60ec86a8830b085c10c81850e2121e61e6844109e220720b6c1b9122500ee24f89d708be05b401d85130a3e21e44b789b5131e27ac4fa89e9023a192444f811313da01d44f9811903aa1b9a44fc4e9066e126c25684c30c4616f444f49f5822601dc4f649f383721aaa4f6c1b9137919361e4864c934b1fac26348bf87920e7c45f487990f223ee250869a90f321b44eb849f0d4605b4344803b0a261a84256851f0d2e1a3c1cf83c903c60c041b78899049618d431985cd0ba20bdc0d483be807705b44eb803b0316044c08e868507e61284255896f13da192417c81b90c32119c03b89e888cf0e7c1e48233093a26942ac42d1846612741d7403b89420fcc24f89d705a20acc08e803a85a3120443c847e80770fcc255803b06220be40b689d705a225bc4f489ed08ce19260dc872a88cf08cc24e824b07920e7c32487f7081a23ea168c68f0d2a1a6434d82d1093a08cc12583c9073e10ec324840d08f10b4634786950d321a6c119824b07920e7c3fb403b87e6127c4eb803a82db0fcc24f89d70a42065425584a102da00ee01d847908fe0a64168804d08cd00ee43c84810076117414082d108cf01a42334879880a117401dc04d007621e24f8c4ad09da136a3ebc47908fe0a6403582d082db06540b68147007601343eb82cf08ba1014240416d832a05b41c982cf043a05ac09a803b021d27be089894a93db06e439646478232191a462c2d5068223124f5c1b90e5127a60dc872693b70a044ed49e78b9a17aa14ac24b01120a541dd49af935e11aa4f2c49d1155263e0dc873292df06e43904943882a25bc4c044c992860bd2262c4c9090613122f6c5ed08d9024e18184ed0125202620a833708da202425f4449878e11044c741e583ca112426e49d7806a235a234c0e9067211a245bc3171069118617d833709360dbc25686230bba18c425f838508c225b22e4c2d5138900d601a845f07ee172427484ab09420c4c18b849f116e13c43ca87a513ae219245bc4e908be1eb427b87cb099e) (ReplayFast.packedGroup 6 0x205c2274887910e1e72494c5a904b5228624e88a0923721fc48d40fd81fa0bca48dc2f704961d92481c2fb10310cb60bd832c91ab1bb443c86f8917b045432942ad855a1ad224bc7050ba2125a26bc1190df50ef624584d7077922c61cf823311aa0eba456c0790d7d221e24e87b2910b045437d4877841608340bc80f290c71aec12586ae903703a40ea881a909b0dbc469473f854a1cfa294c4cf09a210b4294462b80e6186a1a2c3450c5615523f4c1130c351f461ab878b801e1e2a3c9c10301ee016a217c6fb085e107c065477f8efe1afa3c7c1db0e1d1e2e00686208f0f003400786108f07108c065477f869e0d6c065476386ae1d8a3bdc34f099d1dde1ab834d13411d8e006800f0ca51d6e006800f0c291ce62678423069e1952392c4fd11611c463ee87708ddf0c143b546d38da61b3c1e486da8da70f5c1e5876a809f013c4814185809e0612349c04f0e21197e02789488c9b013c3ad400d809e00322fdc04f1179003e027800e8b93013c4314183809e060a2e0c04f110d169602785c08adf013c426405b809e016a1d8c3b10df513161a6835701950a6e176829b048912963ef83aa88f70fc4255447787aa0eb21d8c4cf06a60d244f580ca85770c2c3b742af8f3a1afc1ac87c6855b0d641a683570d650a163e386fb12361f02141c7bb07e61ee20f8c36f03e1067e0a38119033d09ee28b84cc84ab047408c8438849b14d42d2404f809e24a2101c24b05e1066e20c84c4809f013c3c5418b857611c20a9c1530391053609587d481fb123448f405985aa0dbc234405785fe1722027c0fd09d2062c25080250f061104095804f0e4a145c291878f0ef612b44b686330ba2239c12a404f89421e0c07e849f004a13a40c5865f00b2015c0278207036e080c3f2870f0392071c037814d0fa103f60c5828300b2015c142827b0336093439280fd0d66009426a84f3040612843c180d50fca075423b40fd81fa1dec0c5824d0e4a13f40bd819b004a0dbc0f182ab00f21a4a155c8150b261f8c2e2896281fb093439282ab055e0ab407e869307621d8c18b80c107290ec606c818b060a22b2156c24d0e4a0aac15785fb07320c5c188831906aa1d8c3bb86930f1e126c0c5832b0dd60ec4477424d855a1a4c12685e10fd10936156869308f61ddc12682ff05560abc3b1831711960e6c1ca877f01b20cac24e873911dd11ee12682ad0d26062c15582af06220e54250802506560d443c1878f0bc204ac031876311961dfa126c2ad0d2604dc0c5845f00b2015c027877b004a11ec3bb807700fe0934085819d043d11ee09b818b08be0a0c02c804f050a09ec278836f107e182c35987ff00ea1184126878f033a2632156c073049a1bba0cdc19b03761a4a0cdc2ad0ef6066c0db8724855b062c02b81bb0d260ab43b1886107da0f8c3bf8783004a110409588e706de17c4318888513e207640f584778f1e1c3c26780bf03910ab6156802484ab09543bf440b893608cc20a82e1056321dc25f42ad831621e43f44255823e1bba000c0d90001066e18c840a83171e1c3c582b105560ab40c587250a4211f40c786ee83171e2c156878705560ac40c583f31285062e0c589450f1d062e0c5878b055a1e1c15582b10336147c283877b0f2612b40f186ef04aa129423d889902e218dc2ce856e84ab0a0c142827b03aa1acc03a824c83371b4c0c5878b055a1e1c15582b108ee0f7c3c1812b04aa1dec49887870f160ac415582ad08ee0fc43b183df0f0611f40b8819b0efe0abc01284a909de0e6c12580d91306193212ac7870f160ac415582ad08ee0fc43b183df0f0600940f1836f060209524a2c78b055a1e1c28984cc83171e1c3c5818b07e606dc369418b8f0e0ac415582ad08f606dc0c586d28337013c156878705560ac43c583e908f6016423b8521128a047c0cd49458f0e1e2c15882ab055a0fa44a1c47b0317062c377493783c615e2498c2af056207640f187930a1a139a424c12b036506ae1b781aa90130684404424d822a0932156c2ad0f15102e08385fa855b1e1c156877f08521bba156c6ef12521e1c14181df08160ab43f4c4a10f050ab6206849907960e7c09582ad0fd21d8c12583bf0bde17944ac47e9826e0fc403e8848855b0ea42068777094e0ab43b144a7873e092c3f48556855b0aac15883f1055a129c0ab847e9093013c1898039109124b624c83370c2e155a107c179041d24a636981190ddd08260718208924715bc3f68882922314543fe40c981920262486c49b09321e5a402c80512e923c62f087208ae317843b443b18a7a15c211cc3d5093208e41d8486591e21f1425d84f710c9242e3d987c1082a1f1a137c26f04ce0f8c01a49098dae05ec3d34905895a217a481c4350846003a422c6d70d9e211436d48f391e623f43d783cf0f6123f61e583d50f7123ce36c86dd078e1b6a478c4ed10c90ec620a83b091cb133414f84ce91731f243d4850d0f81211636e88790dc520260f581ac900b110442247fd86aa133a2fec0ed005a0272023c0470bf91d7618c84aa8e331f6c3f587188b6f065410f40b5816a07222d1c1e30f6d15e63fe89b90b25158e1a082d505fa230a079c56301e515ae2bc81ae8643137421f83208a8715ac4494531873e04ac1e583bf0bee17c42c18631089f21ec44b42e7893a170c173440b885e)) (q (ReplayFast.packedGroup 6 0x69e0dc81a6850713bc27987c2834f069c4c3869e8353091c13341a7834e13cc0d484e901be0c6425584f3094218ac19d8867023a0a0c455876c8c57037c250831909e62854507888d073a286450e41a98e3e00ec34e41a7834e06a44e0862b040e260a4e0c4a1034d253e039885e8353128434f41a7834e06a426b483585aa0bf44a741a98352069c08e883490830fdc01b822d108120d641a80df11cf0c6416f803513820fdc5024835906a046437b48ab94061ec241ac11d140601cc4e848058c46179c2ab41a9834e078c06f869b0d3e00ec4eb869d0d1e0f3416a82fd049606a424184ad0d42145408e88ab0d31069e0f182070e3e260c06f8a151426287440282d5034d20164468a0f090612b425c8a110062217428a8079078a0fb403984cd099e285c2068349100a02dc0bd81110c19069e06f8a150632284c50e888d141e000c31787eb034e0fb441a8a110fea01e450d41a7942a283c00186330ba218bc2208a17093a0e7c47381a70a8d28760db86ce9427284c50a4a1b836e1a92509c0df05aa0bf45098483095a284442e8515078a22ac26683b3142d284e06f83191426283c1ce8a199406285e0db86d894270f345094a15836e1b6a509c2fd049606a600182bd0c6a17340d48360942306dc3704a0f836e1b72506c33f0fa527ee08a861a929f126c1a0894f0fe927460898610938301cc08986049327133c26683490e35263608c86ec841f106c3e940e781ce083a456c7eb115a1fd624d81d50fe9080e16a82fd040524ee02d816f08fd12f625e8556920f0f244e048b385fa092c1b089930781217e42f81190226181a42fc6c5022a183206fc01713f6005c26a820705be037c3d580590d2e06f40f1898d017224ec00b81150de5204648385508a53204407040e991ae1a0a049c2b70d7d005e26a820705be037c00b809306721b0403a80d18ca2045437e409389aa081c16f80df002e016435084f503c60c2404985d90bb6205c3ed852910bd024e26a820705be037c00b805901d21a8200bc4d5040e016404989f3002d024e04980d08cfb075445940d189aa081c16f80d10cfa0cdc24d89d08cfb0dbc33e4a0b900221ea068c1e301a127ce0ea846881a3016406f86a109360344234c4690d0126c626585508ab704540e242e98b421bea06fc05901be156c4d889f303c60ba40de89fb93121b5a174c9890de6038c50589fb09e60ba2505ca07121127ee47080890fc127ce2ad89968fc31f841084997932e1bca4d8c55b0f510a4e1498528932f045449d496f80ea0042464c55312dd156e2ad80de916726c42b3486d82fe0b0445982108e9f25ec3a7471789ae1b7a294c48311910ef629486fa81d313d407783091019037e02c869701be1a7c38b8683007627cc4eb869d0d021a3c0748339077a176c3ed88a510d91c5e0db80de88d327ec0e240df80b21a5c06f869d132e078c38b868111c211a24ffc1130c41037e02c869703c6037c19c8681038a01644fdc1150d09037e02c88e100b21a5c06f868313e611a434049f38226071206fc0590d2e27cc34c849d07aa1a44345863902f60b5406f85bd05c927ce02c89e9823e1a124cbc0590d3d263627786b7121e25b61a08996900f08dc171437389ba0dcc40347178a261c5c26784cd069e10743c5492386b610d4268405980b2224601287c880b3224402c811300e6194a448c07d1122240c02c48919246224402c492385f6078c02c811300e601e4309846986de11a2481c113117b01cc31f4891822601cc30c462b822618aa270c2a9054e1382438c49909de06dc0bd84151245016602c88578de601cc45e47ef89e61bcc174ca070f4d01b60db81e300da0ba2383c6350c6617342e887068f9b0dbc2768905089e18dc30e858310e2225a383c30107a2092c38340b7838e02dc0e6472581d20754106405980fa01621a2c4f50689034607484f5067a1fba03dc1a500f501664dc805901a20dbc36a81e3112211a619c80e909ea11a20b9c8070f9a1372068c05900f21a9202cc4f502e6206407481e3036e0164068879f03aa0cf410685930b2a1f8c3f5887110ad03460db81e301d213d419c899703ae0dbc27a81e3036e113c068405986de01621dec3070e4901660db81e309ea01644c68593089e213a02cc1e309ea0ef440b84df09060bec02c43bd89ea03462ec8902816f034405b406d80da0ef42478896903301e43538073022a184a381c51308f50ef622083cf000601b4409870280db15f4318857f0ba204ac1e783bd0005001603680048c5b1bdc50387b885d3078c22084e10c6e18cc2c185d105d105ce0b98730889704ac3164433825620220b9c1730dbd09364be81ac82e722b4074824d12da078c3aa879d13ca1ecc443836f05f6240c219817b02e60ce40f180e910321a1c2ec85db091a12d425b8817089e1f6c27082e1046e112a481c36f1205279608f86fa939b045c30a4763869a1d8a4e4c12b117d26ee0bd843301c126e637380731343045430c446985aa1a1c2418468932f126c3f7c1d50fdd2636074821102f61bc4503879a80b313d402c47ef8fde163a4c3c6fb022a18aa25ec4bd05c1260e36f896d836e1cc2126c4f50e6108961268224929312b43258806928f0ecc26649458846003430244a58b7e122c25249438876048c1e149318dea08cc376444f8fc6) (q (ReplayFast.packedGroup 6 0x252030c0e30fc1001600280610002037c23382c31319018606f8001000a0b0c501806085870fdc45b4061876e239c347400581be0004002833b05861a643a486690f6a04dc250888d0f5e1da433e80608587037c000800505860cec35084a1111a1ef423387708587001419682c3095a13bc00080df026e128444686ef0cfa0b544e289ee865b001416184ef0002037c0d3888d03c61c7c23386af022601d430242c38002037c19d88d68523212c2ab40b78b72124c2a040ad85fa2282027c441082a12b4441861d102e078c26e4005800a013c000409580020464480405789421daa027c283023204dc4ad86fd095a19f402b86a6800b000406f82df0232001418b88410d09001608c82830d0a01e425086f90dee1bb435386f50dfa12b43fa8415100900060008005012a037c28a883d0d89000606f80950a2a0a4400280df012a145402780310002073c48886a48003037c04a8515000a013c01881dd0dba13cc05b81a705be068436684f3012212ec35280ad06aa0002086c00310261c12027c7fd009e133426788e5069204fa05bc005129e1a0a027c4cd08d2108c26783490179001606f80950a2a0b0c04a80df0a2a013c25080b7012203cc47982df097a00c41ff81dd097212840d384d3093a00143dc839f0342225c2bd82d50a8d00160ee84b909e605ec196820b0cda1d342c985970b3206843f185850ada17cc44d887d0386202443a88bb123a043400244d38f5e0cb43d844bd8a2a1ff426784cd11ca0d2409f842306cf003404040b7812a037c28a804f1196037c027888d012a037c0d380b7006214541ff803109420d9c223832d089e1a72223c69b08630454039861486cf1be419686f6816f14543fe84cf099a23941a4813f084600340aa80b6827f10e420381cd00de02da027c0df012a0b9c0274131886204fa027c13101be025402783670a2a1f721b3c0df06ce02521ffc1cf12220a5a1b3c51506ce111c48888730d4d0a4643984cf099a23941a4841d001e0482027c0df012a145414884cf099a23941a486ed009e2512148c13101be025428a8291099e133447283490f0e108c37a429181be025428a823307fe037c04a851505210a5e3568469099e0a5c266446986a610d42694291899a10341484447913a15443ed85e50a910ffe18587fd099e1af41958811113904c609880df012a145416f8601012a128422f862d01be145425d871101be280c28a8367899a133c472841d06921e1a14bc42306921aca098c0950262128414b81e485cf1454161c83d099a133c4728421069204fa14bc0df063214544a384aa83cb1a74036869a8263037c04a813109420fe442e406d89e601b2098c0df0a2a133426788e506921e2c2118684812b037c315809502621a8437080f303af1dc42f081d68263025406f862b0446128444687b50f7a280c3b840c585020a5a04ac62b012a031206ec5330fc6159446081b3034604c2030c1e3095a13bc24d81a70ab2173c2e387ff0b3a1fac318820b041a220c2c788ed09ba079403083ff141903160d384ef01be12b4062868303c60372062c223111a1b643678079046620d435240958942031404880df0c560254079c22d06cd025606280f3012a07543f685e10ff1025645584ef0bc20252079c0c503c603cc2b887ae81e7069c277871f095a126c16f86d305861fb41cf80f30ec21cdc32b812b01120b5417f81b30af615fc2c085831146151c2e885cd05ce068c0d2844b123608dc22340f3861600cc07942c389de0b0c3b580958ec21cdc32b809485870bfc16a849b034e00cc119808912c903ce119849b05aa092c12d85a90fb6179425e40c58c56031406f822313d10316250862b01be223406281d5103211a2062c62b03c6031416180f310410b0e06f851f018a01e418c84ab078a13bc0d3838101e61aec31e86b110c60bbc38e853081e712b427780f300e604542b1860481e724c441a86ec818b12b427781a701be0e0434d86390d221a6434783cb05de08cc125820b041a24fc41a853102f20314079422386320e720e8c6c100ea194206ec71f0acd00560e88211088a0374075801512920cc425f401982f60f5424d84ad03a2111400a84bf0662192c21f81a70a8616ba00ac3d502f6069c06f83810c52188c312859d0ae616f42f385f3042211c406e801502820064161822304520eaa2a1c3d50936164c2ca87e30bca08e449a852d010a06940d742c38c3a18a43f1859d0ae6084445d80dd01d61d3c2a242918a861baa04bc6f5022a187a00ac015012e0a44161462b894218aa410c0790d7102560f184ad0936069c508893f041a084c06e8095141e187444184c3067e20841ff84dd0c6e160c502409589360cc416b84c30c3a1f8c4248095118528462c98a0f8fc628160448848858700b401982c28c570a0c31586e10f8601b43de462b850612b431586dd0db6078c001862f0fd61fd42b349d180ea217a315c2830c56069c0f188770e3e270635e89838df214d603a853490ef1a74405c44f0df11c7649f820d018a21da227c0730a690bbe0f185930fc61f9c227884905de1c72315c4ad00da202c34d862b0fd9252e08a894a9017202c438896d8f5e22ae08f86f69017075403c86ba8fdb252c08a86f68e3f038c4b6462b83aa202c2dac7ed0fe914d608a8010888f14d422383750b69) (ReplayFast.packedGroup 6 0x243a0f2c0e10dba00cc04481e481c303bc044836f03e2258c29c80e084930ddc26a8845068603bc1b789ba82f31b5c1888351053500a601489e502f105de182824902ee092c3dd439d80ee186a1cbc0770fd10ade071807f0d7d05e60bc802909ad05e6014876f01ce1b7c01987b30f8e0c14044809501ce1e2433a875502f20e0a0ebc0010f3d00a6014811d056e039c0eb86e082730dbc09c8898871301dc3294377860a0c0c3b343438ece17843d24333874a0eea177c2ef0db60f643b542ef879a0f3c36742b78052047415b42498112092215bc2b70052039c19981d5064212843f685e105dd0cce0dc84ef0942047c03f83330d9e1b6c35281e3060a022412580e3041a164c124c7e30b8a0922199c6f705eb178437642ef823e1b1204bc0e3012d0ade01480e7023a05fa149c0010da9025e2c9820c805300a40db82930dc2044c04b42938052075c07341e583ca07c4380409d9192027204bc0770ca100a601481b7012e19f407381b7012e1b6414987a306de135410385a30c9215e2149c769060a12b427784d5040e0c444da84a10f621ebc12585a30c92022400186370c6a160c2e682498d8e230204bc24903aa025a124c76901ce00cc18284ef09aa092403f86b8849306f407185a300af02244db40298052015c33e413983e220044b14057805206dc02b80e6825f07940f882ab027206ca096c1bd0d5e1adc01981e480af075419085e109421fb2014c057036e039c014812d02be04bc25086ee82bf1b5c1b781b9126d04b60af820702da0c4424c89b509421ee420a838901c60bba014c0e7005204b43678767060604ba096c0e7060a04bc09641e783c60224453412f81ce04bc0f1820702da088c4f0412f893209244c4412d8dae03bc1994029809e0c4401486cf136a1db2014c311009e00a40718311005e26d417a402f80fe1a92014c04f040e0ccc0b689b5073e0f240f3849909de0adc3a88671005200bc18280890496078c1c48495041a106c209812d025e0a4a199c39f0792079c24c84ef0c821b2c1828089049606e40f18389092a26dc106841b082604b40978029005e0a4e2c985c506ed084e03b801080af084c1498056864301fc35742938426039c14981b685eb01fc35e429385261284177c07f0d750a4e01984a105250926256824885271d3414942b783c6022418289b685271bbc3368781011205e2124c36f09a5084e07381bd093212b427782490e6e195c0f18089109215ec3f1857d0fd6164c31884c106da083e109893f041e23b2124c5e101cd079e15482a7052905e607181bd093212b427789b711b202740bc85510fd6079c260422386de15e20f3c36d0666106c0f341e583c602242a341b7836e00044e941b781ce05fe00087650daa1784427417781121f8c2b28943036505ce22084ad0fce17c42ff863108da11bc48f841108320afc3e941338a2a0d44161829a81cf0a4c09980e700fa1e720afc4a10db5039e099807d052604cc07389030da9039e26a820700b2039c3cf84a10f3201b43cd88730de1039e42784ad09de06dc26a820700b2078c3a0866100da1e6c111888d0f2e24343b283cb05de01e44e4824b0d6a17bc29881d501ce1fac49f836d09860d0c3e9413385261a5434f81330d0601dc4ff413391f604cc35083b703ca281c342413391f627cc0998697036e078c3e6833d12c104ce47d8311095a13bc0db81e3076e04ac0f2851f111a0e74255868f0d320f1412588bf0a62126417785ef06d208343f580d909860cac1cb404f893213bc027411b80ee1882075c0df01bb001405bc4bd0f81018620d83aa80370cac4774019837215ac10540058002037c1c081e3052606e42a486df0f121d5433a800509e60bfc0448567076e018435f835500321c3c0d08875125e15ec2c087e30afa0dd41bc85e50b9a164c318836101d61bec0af811b02e6006c3d984171125006625d845f09aa134420688810d7e022416a82ff0f121d5415b8133016e0f9c1e1824905ea173c2e387ff0b061f6c31888c10032137c2448320816f1dbc12783c3078a0f743d988a9016e02b2030c29301120b5417f81e3037213cc0718061041618240bf81770a9e0de406e456780020a4c0dc808905fe13cc0f187bb088215942a7820b070515963f1881712fa23022a4c00109e60a4c0bd81bd03c60bfc04480610705120e06589230df5001622f8004849b205c3f18445024e0932192c2d706490a4e1498001130d006624180188a8f13d42a440f181e2151a2a1c3c90a85158e17d884c89c3146c4ca417389c205ca00cc4ad003115261818708855706e4155454789fa21b22a2c1e30f59150e24e88b08a8313bc38f44fb863621021b5c22906d5134e27d881a894f0f2425344bd8a32264a25bc4fb0e490d160ee834488970f2c2254209839e0822230c4eb08c1006e00d873e896b14842db449389da2412233c3510ec50ffe25d8864865b148c3ae429380021a7a105c0e3013103ae075817f04210016002800109ad006625a84b7091a0a4a002c0010f8e000400287c0802b07544e0400580021b7c00280150002279200ac17b095a126c1418001034e1d5433a87890f66242c1ea81e300320052002c0010dbe0a0c0bd80010d3e078c002809583aa0e0a002c001095a069c10588ad0b290006000811d000a20ec0004005800a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec05981c882a31ea428183b0816f02dc3d440c9802e009417440b58a02133c266834f0e3502ce03789fa8127024c05940a5881205a422c409385fe0764044817709fe140c3d481db0e1e07240e380a501921afc05a817902a2024a0bcc4830d7d0326077820b136203220bbc1d9093e076c38781c711ca133c26688f5080e032a059c0b3002e057e01287c6829f140c3fe413985ae0b92064c3390175030e06180c8825b268c10140b381661e3a088c0df0f1102ce09680b303b2072403781d50d4e07642bb8612816702cc00b80250b4102ce0ec81c7022202cc303412f802e039a096c12d01c60382096c1d901c20d0424d81c9014a02ec2b081238b7a23ba086c341093614ba073c0250df503861c180df802e009206ec4b106620c9206ac33f033502760f684ad0f19025e04b836b075d025e198893c809f001c310402983c600a407340178002039c0f18039009e005c1a887a9005313d40dc8014802f000401c84d5040e0ef4027801700020c3c014406d8606203202bc4cf13d61312027c0010f3a037c000879d000a1f0425e803980021bec01c807713f500e6000879d00021f1c00081a701ce078c2a08382802b0224181805680031284000812d00290006000801701ce024400a89d70f32078c0448039009e104447084f500af0dbc06e404f802e0b0c00a40398002078c0738091002a075c27784ad0072238408981e1124900e60008015026e005c446829b0cfa013c08e8796802b015c07381b90072128400a40398dae13d4181836f0219005602b8015007213d43f74039812e0054070809700fe039c0488017012e00d401781b900ae243c04e81e300721ee4181808903e2212201cc17b00da20543c0874d0cda00e43d7409d89aa06e433287450ef215143d389090f4600e4108402f862600ba04bc0e7002a0a4c02b841109ea00041b781e3055605ec1ec829a80af005400b80e7012203cc2508991013a0a4a00ac4a1002e04bc189801501ce06e4048803501aa025c017805681ab1eac37087bd09ea0c0c09581e3011207c40d9409781ce13bc25681d503c6022404b83030271025e03f86b680af039c0a780e702be015c09187a280af13bc073849903c602240f386650e8a1e94424857b0fc615f43f585930c620db41078882802b128400a403987aa164c2cb85990fc6205c2b2824d0ada17cc460843f1176068c43d81a50a5a0dd41bc85330b5e105c0c5401581ce024400b81b9111a04bc1898035002a025c017c3ed048209ac13280690071005602b84ad0506039c0ea87ed03c6022400a8485005d025e02b80970db21b6c02786dc812f025c073405780ae1f0a04bc28301aa1ee409581e301121be40d985350fc6025c35e40d581aa21c43d7412f81ce02440eb84ef095a06e400086d503c602240bb88e108220dbc0974177802e223414d80010daa01b4427409d800202720b0c80f0bb1053e0f387aa824713542d1822281d70c4c25540578dc201b43de40298cee22144c54017802e015c4f2401781d6015c01487a9002e0e5c3ce410d83c6022406ec1f11182282c4b14029805203ac02b8396805300a402b80dd0f3903ae0738057021a1ea401484d501d60b7c36f81bd0976081c091870f068a0abc1de412380ae04343d4802901ce03ac09187c109761bec14284c5029e1dbc36f85e10f75048e07380570dbe05843b7410d8052015c0758351021a14643a586fa821b048c38784b903ba015c07587b30ede1b7c1eb80e7006606f412787c107fa13cc0bd810d0f7605dc15b821082ef164c2cb88170ada13744a18140824700a426a805701d60d443d9876f0dbe0f5c0738033037a093c25e84cf09a222043e083fd09d210340bd81790f760f0c09181410ad2078c0bb41798e0a11042f640eb80ae00a4075879c80af015c0db812d8232044c463410d89e6043204fc407039902763cc806d0f35015e0f1802901ce015c26a809d00021b544cf89910942211204ec99f05ce05fc04e876d0ece0dbc0bd82aa813b267c173817f037a128412485e10f71015e0f1802901ce027438781e500ae1b3c0de809f0eda04b43b38345064104b628983510e961bb204fc4f302f6027c3b3886f0aa9027e48882090d5d015e0f284b9013e0ddc0bc851300ae1b5c07784f506de1a1c195874b0d89015e096805709ea281c379412d8a26207a02bc033037a0ddc25c890f00ae04b20bcc09f06ee05fc0bc86dd0dae0dbc2aa80ef0a5105e604f837703ca01fc01981bd02fe243c1ee817b12120d1435e409f83ca0e0428a83510372244404f84f3052e12843a581790bc21bda14bc6dd0d7a00cc182808901c6237443a409f922206e404e83e70066128414b80e3060a027a14bc5e10d75027e28a809f041a22bc14b43e78d4a245c04485930fc621d21eec211013f165c2a9809e83cb0f740f283e709ea1046000879487cf000436a8795037a255a1eec0010ec907960f284f3053600041ecca070de10a6e000879a83cb000436a8033060a244436a81bd0d6a038c02bc1cf00ad05fe27a84f30f4d02760bf809d01c3117c28984cd099e10741a6853a813b05fc4c8809d0d9e1db43b3817b06de13cc155409d82fe26440dc8377013a207c47284cd099e0d3409f842303be119c27980e0813b05fc4c881b906ee13a40f286d7121200cc044809d00fe) (ReplayFast.packedGroup 6 0x18ea0c9c4a10ced057e33b81530cee056c003845f001219fc00b89bd076e059432c864f032606040af864282cb0a041f8816483270314335418d8c7e0c6c00c804e831700240c3c5e1009d060633b83f300420074417415b893e19da0a9c4a10cdd053e1a7835b0519050e00c82e5119e193c195867b0012001c3a9860e81db00cc2fc40138cba004c0f980ed0131043e28d884281bb053c3e940c78376031a06dc1030432064c2b740bf82de117205bc6270bd602da054c21f043206342b740938432087c0cc856e80cb0fd40ca8217043e01940878093028d0196067806504c224ea047c31509550016002818b0e59013602680550215021e04380db013100164b686f70f76023c00281d9040e1d34336894b02861e6417f81530f7a02a41a080bf09d2271c2858523082a1efc3d2871912a203942ed862f046e1a1c411832f06e502fe0a187991296054c3de8341000a02a424e808f03b21e043a6866f01ba02fc3df88d101120b54042856f0b7216f438987e30b0a171431181a103a606d430581910382131c1ba83a30742056c0a4841b0a6d037624e80dd0f75054e3dd808f02861e6424e894b0a2e054c06ec7a5122a16e42e2849f01ba182a0a9c469099e13341a484230eb502fe0fd85a50cbd027e0fb80bf013e054a0a1c077033502a625984ad0e2607e43df408f8d3610c437b40678096019c047400583021ebc002869b00e62732002c7bb0302069c3cc87af0152036433782ff036e1e9400288cb0112085c0c3876b023a05c43dc86db05de06ec0198142836f069c3cc818105fe1ebc05480d901120b54012811d06de1b6c0d5c1bb0c11060637b81190dee111c3dd86f712961b6c0dd80910dee069c3cc849d015219bc05c81810b4a06ac3d24181834e1e64054804d00aa06040858005042d06ae1c089150b76266206ec36f0f7d02a60d3896d0f32086410a81ab0f7a1fb43dd817109d2081c0028521138e142c3d287bf01521b6c0c486f68153105424d8341095a12fc31285f30c46179c30e88170c4e1e043a6866d11fa08e449a8387123a11c422282c1057225e43a3852b0b3e02a406e41ab8a2e1eea0b4c5bd02d1061e10b8219030e16920d3c077034d001628485230a3e1efc39680050f71069e37b819b822a18520c5c0df0f75040e10f8217020615ba0bfc17f0316148403e86d50e161d940cd879709420fa43cc832d093e00943ca80c502560dbc1218707084a124c3cf419b8daa14842508799093e1e843858765139217c4318819b020e1e5424981a587b21e7a0d1c18f0de1066e4b886f0831701f43cd417f80fa081c4a0879b10ce06541f9833b133a085c10f879302de1f5a0bec9a50af505ee146800f001a08ac17640fd8b8a205c07e414182fa0502079c39f025603ca0bcc2d5011226642a785510fc61f6c0d8848910d10596163816482db0c4c18b89da81e7152c2c181b080b305e439780590e420fc407984aa82d3177403640f380b21c841898727062e1ca418d868905f21cbc0bc808901e61cac0b482d510fe171c3ed88cf132a1cca079c0590e420c6c344817906261c9c18b872905f2127407985b90b8a182c0b4c36f13c503ce16a88cf11de26cc399405980b202b64dc816d0d11016608680f300b203cc056872b04a605e439783e912d102b6079872913721a2418680ad01121c9c03f86ab1332153c2e284a1004a06ac39640f3937205a439380f3015a1caa0b4c72f062205a2079c72f1372047407940ad93721a2405685b90b8a15643a140af815e26620bcc9cb04a2257c4dc8689021a1c9c0bbc36f05aa182c2e387db12a505b60b681bb0d9105860b0806c82d7215425f4169936a03ca02cc49f00b1057e095890682a30d343e8414f887a0cca09dc0170f420064351413580de27da086c0770c32045437340f38d921a2425080f311e21cb2078c7570999038e3f387e308820f3c09587f281c3005c09d86fa808f0aa4023844c81ab248c39c84cc819310543cb40bb886a1e0a05ac4d50049006600b889103720062049c16b0269006606f801880f7077c29d841d0df1006606a801901261b7c03d86bf01c61bec05d81510f820c2419c817b09fa03c410885930b2a165c3f187db0aa625fc36f878905be089c08f888705c901ee06a86df0eaa1e2400c8093029e02d43d480c90f8203bc0bd84fd0422164c2cb87e30b8a154c4bf807a81ab037c26b40bb8a02210a04ac9bf0759006600b815f0032005c0128094816f12fc2458476816710ec2254019802e006406f87c88033005c0128018815f04342a840858936222a00cc0e1003213a40718093037208342ca85970aa602bc3e080850a0626643d440af8a02143405d40198372038405780190f52024c3e380bb0b2a12da057c0e1016e021400cc09305fe022400c820b091215443ed89de810b038c04987890eaa1f1c1a084f9041a05a42c98595091e12bc25884b30fc6132c3f581af0166035404380850aba02ba05bc381016e1f1c07082ff05aa022444741698b6a0832046c335100d01ee04488c1011a06cc2fe807a818f126c25982ff05aa02240d081af125e28242bd82a70452161c3ed81c303820c8c063840306f6166c2ea40c986121ea205dc7c707721ea2049c017004a024c00b87c88167038c05d40938372005c04981d9004a032435f81cf0e1e)) (q (ReplayFast.packedGroup 6 0x56c06f872882b7215c0b2815b0f521eac28b869702d6127c25587ad02a61334472840d07661e8c0c186d7106e044c08c838913b9060e1cf80890f521eac0dd81ed0e061e9c071899b0bc612244ba416b8f521eac28b816b107a1bca0b5c7ab0f5205940ad869702d6276c0c181850dae1e543d181650656127447785b90fce17143f187a9093e1eb40a980890376182c22584d91091061628b815300ca13344728254830705ac18e418181ae08620b5c2eb02cb1ea434687aa82b702e44cb414f88a2004a0a3c24b06c2279c2ab41438b8a1f9c26440f78152040c07b805281b70d5c1a6892a800b001406d40a9800a02a2049c005012501960028064820700140814133800a262a090c005030903260028692816b001432f405b800a1932029c0050bf501460028286809f00141444049800a09f2011c0050b9100860028182803f00142e0401d800a15ba009c00500b50046064879a8013005c012861a800f0cdc27b849b07a608cc20a81d7091a12440b540058cee002400381bd0012001c008867700260fdc30280050326007c0da40138012001c0098011004200740a381890c0d004e0088181033d004633b81530012001c0f880170c32007c329801306de19dc0288605062618340248023003a04ac008804f0a2e14842208651047a27c41f686330c2217443ea40118012001c306812b03e2004c33b80510c0a0c4c00f8653004601f42558621005e0fc404483030c220b140084051800e002400986770c1a01f40f98620809f19dc0048007002226f428380170c1d004e00480070026013c302819b0cee002400382070a1626f43078009000e007c32988790009013e024805300a220c40048007003e194c33b81210c32142c28b85210c1e1944027831b02ee1882027c04f003e012416986770046007405a823c8243012402980511062007c33b804f004600740048007002e006430786210a0e0c6c0c682d3016b0fb40d4401383360024003804900a6014441880130c4202d430281210c2200140048007003e194c03c86130672092c33b8009000e007c3298307004a21e41b78011134e138424d865082430024003801f0ca601240298051106202d430283070cee0b5403c86130672150c0a940b58cee013c18d886102660fb412340138012001c024805300a220c430681bb003e194c33b801302a604ac012817902ee184c32884cd099e10840a740138012001c05a86050092014c02888310c1a007c3298677009e008c00e8611048e004c134802505a605dc3288a070241004e33b80070012007c329849d05aa022400c830903760f141f881b9002204ac1cf82c5028616e42e187e30fce14fc0d881b30f9e068406180128267007c33b804f0092008c00e84ab04ce0fc416940b58012001c05a401f8cee0024003801f062e0c6430286210c8e02d60ee860c803f00240038165003e064c33b804f0012001c42d82730c0a0fbc0ea8611048a061c05a81330c1e19441768705082a126425684eb0656236a00fc009000e066c33b815b00222234302801f003a214431081db0c19056e00480070cee007c00e819b10a21884306815b0c0a07ce2f08152834f26b4255415b8cee066c00480070c1a056c30781f30c22069c0a941f38cee066c29188ca834f04ac00480070cee007c00e88510c4206ec0d3814d081a17dc2f785830bca02244ba8489036107c601286768327060433940058326001205fc3b7017d01961db8064814b0edc05241ed876e0d0a062c3b70189079e22a800483cb0edc1fc41e387b600120efc4a3000907561f28004839f0edc1fd41b987c600120dbc3e10009062e2298004806b0edc01a415f87be00120a9c4a10009013e0af81d50012054c33b8319009e062c0ee865882bf19dc0048007039e014413f815302be0a6414f86770a460e540ad837e8317054c0af8299053a19dc011801d062e099a0a9c15f05320a7433b8023003a054c32c8267095209a20a9c009000e194c0c586730cee054c004800710f206e20c5c677036e02440c086430316054a0eec67703b717840a941d78466127418384f7066e102c25282e0836f18ec33b8009000e194c03e863f03ae19640cd815f081a056c33f81b70ce610ac21384a10cf619ac00284ad09da24b20dbc15b0cb206dc33b41d782be0a6414e86770046007418d8266833f014c0248021003a067a0c6c6770092008c00e8009000e08f4189818c836f06dc0a9415f82be07563238642839f073c30c41878012001c31f8677003a007c0c3864f10a2216c139804f0cb20f941f780050e7a19aa0e7c017037b127c307415f8012001c0af81648373056c307419b8012001c0b2418781be19da0afc677093e057c3398677030e054c33f8677003a002400f8007088204ac0dc863b10a206dc329865907da19ac3ea85f106de18c44f8819a837319fc33b81a70cd60fb42f08658833709ec33d418782be19cc029828108b6008c0108009078600140cd8659030e06de33f8677003a002400f800710a206d643c86528337014c0af828108b6008c01083c3000a19fc339819b0cd6069e09587d50bde179433b827b130219ea0cdc23f076906060048007030205960ad8619002e19fa0afc45f0cee014c02880490012001c0ad867f002e193c4de81810c86057c4188193000a059432c85e100fa) (q (ReplayFast.packedGroup 6 0x6290845f093e1e840f5817f0d2a12ac0a9812b0002162427681a4830f14842558153093e1e8422f843b0326067c36a80ef0e1a07ac0bf81870d2903be0498217019a007a000c00103b603bc34a419f8a42066e0ca8216832710ec29084ab093e1e840a9845f03b202fc0bf84050d2a02240c386d5032a00ec24081930eca0474134824b0f2e09241cf83c9003a0eec38685f70b0621d20c9c5210bd1061e04482f90bc206ec42487650b0215f40ed85cd0c620dbc179848d09c505160b3801280030854255820f105a000439341118152085c084801c8073097411b803881df17843b2409d804a1e7204bc2d505fa0b92014c029012d01e601487d8804f00a401340678052249a02ac02904f1011601488cc808706840f5812b037621aa020c0550ccd00e600b858a806b01d403c8035134201e401a8079003208ea01ac68500321b9a017c11d107500a63c48029006a1d82014c041005e1dd4014878d054e0aa4151804300720cdc01284ad05f62092021c04100860f141f883ed03721e14033877c808700bc3ba82d5008200a43c682a705520a940a2802505f212b43af404180521e34274802509d613b43c280350ec2076c23d403582a600bc3ba82a705520a9417e8203006a172c36885d107a204ac1e04035805e1dd40a9811d03ad00be014878d013a1e2401784ed004900be3c4809d04ee09d413880450086010415382a9054a00bc3b0802502a60c0442c881d03520f44144402f836a1e2413b827504e201140218041012203bc4998153023a00d401740ef8f12054c04e83030f120c4c01482a7054a022417b85cb01de17440a283c50221027604e803980521e2410781f500710276014878d013a1df43c4820b028a061c1e28785082a00a43c681bd0049061e0a989f90da20fc403e87610bc21a420a2c4ab0f1104461cf8192813b04443c2809d0f1100e639180390f2104463c4820b06e21e2204ec11100520aa4152820b1052054c368812b078217c43188145013a088a0a2c0290f1a13ac111411182221df41e3828482230a141e787890da2082c414406780521e3415482a5054610540e64029850a0a9c1528067028a00a43be839f032617d42e6819f0eea044424682f1060606d2088c28500ce0514014877d073e064c3c485f10c6204443c2873b04ee09c4020865b0552127c3c884f1030d00a601481110f0a1e24033828507da1d8443c802480530a140a2806703ba1a44181819b0bb204443c28789054e0a8c24f8791005213c439183850a2e26ca0eec1110f0a1e240338285093e1e4401488790e46211c3b041118f1204440ee4223893e1e420eec78900ce088c1f8876106020772111c7890a26077417c84aa83bb0a1403381450efa0e7c0c985f50b9a067c3ba82a7054a0bdc04481b580fa1a420cfc2a7054a0bec46941458f120a140cf81b50f0a144c0a2877d07920f2c3b086d110ce127c41b813b00ca1c8a0a2c1b5028a1e120dac28504ee09d41388045008601040da419f850a09dc13a8271008a010c020819f0f0a06d61e383cf0511067e3c48285028a1df41e483cb0ec220e436841458f120446033802509c200a439140678f1208fc088872303e2067c348821500e6041c255804d043e0864033816308ea03c40ee8145084606720cfc28504ee09d413880450086010411182f903b6082c3b08775033e06d4144c6d1023a24ca111c72303e20a9c15284ab01e2133c1d9832b04461df43ba849d05fe269a11fc2890f221e2400b82090e460606267825d047e06041bf428989aa00943c4419b854e0a940cd428782e2036410f428582a61e220eec4cf11ca09740ee42838446133a04bc499012d05ce2758172816f105405b40ed87a203b2140c5210e1509fe1c0852682170e04085427d87020d8a139c38106bd09ae1c0835c84d30e0418e41978702065a026c39b0099099e1cc804c84cb0e540264105820a0132084c109009903e607c804c84c30d2c026425d8692013212ac347009909461c7804c820f041c026424f87220132126c39300990926167804c848b0b2c02642418592013211fc38d009908f61be804c846f0d4c026422b86aa0132114c5250099089e28f804c84470d44026421586320132108c5190099083e291804c841b1444026420b86220132080c1010099082628a804c83eb142402641f18a3a01320f6c30f00990776007800d0bad040e28d81950205076e18b804c837b0a9c15482a3095a13ac40140ef837a013427485c50ffe176431885d3013a03bc3c8850b0e45075e0da877c839b0e7c4d741bd8f1214242918791002e1c8a0dac2a9054a0a8c1cf83c904661fda0d4c39f0792064a0cfc2a7054a0a8c01983d104ba169c0cdc5c50fce0bc42488193854a0aa41dd40c3818625da0c3c4dd09b607bc3e94165860a23fa064c0a901ea032402981f5042d013602687a882b70e7c4fe8958809b013442b8696809b24840b287950032056c01284ad009a13a412884150de6061c0b586b6809b05943ca815b02a6009425686f3030e1adc1a084d5093601343d383ff026b105430b8980809b05943ca80190e52054c01286f3022a194c037818709aa02444b3818f009a085c067801300d6081409a80bf08fa06360aa81cc830f045449c4183837610ca0b5c49b06820ac404241658de604541c4415b8f52) (ReplayFast.packedGroup 6 0x1bc417f81470dda1c0c41980cd0df20f14362814d037604ac07185f70bde266c2b48583114625ec01680670365027e03486fd0df601141078282811f011437d80690dfa083c045807104ba133a045c0690dfa1bec022820701e101c6210813080d31bec022820f00d201c4255808b0dda0fdc1f681b90d8a1bd410780e081171bec022820f00e212ac1e28069000a020c36283ef03aa1bd424c8415073e009425684eb08821c1412589af052a17bc15983690fd61fc413240838df607cc00240718df6054c04186c5095201c2041c11d00d21bd437d820b0de2076c37680050e7a054a034c6f90df6011410780690d8a0fcc06686ed0106054c37d8045041e12ac10586f10ab20012041c6fb07e6011410784ab04161bc400285c70fb602143538101096901a637c86fb02a601a4038c6fb008a083c00284ab0bc2076c3764069800a1bec0af83f105e9011611186fa800b1bec00281cd000a00bc37c8037011e1bc437d812f008a1bd40a986e70a161bfc19b849b09d201a420681f7066e126c1f683b505aa0bec230822f129901a622084ad097e157c30e4045800a00dc37d812f0dce142c37f84ad011e1bc419b849b005e1be42748415008312fc31185e71302054a002c6fb004a01a437d8045011e1a1400284d5002e1b9c020815300e223541f6886080e3054c38580c480831bc44d982fb0d8a1bd424e804100f2054c385807080f31a3413d829f0165010626a80fb0432087c0b184cf099a0d3c03d845f0082027c10240698d0a1bec02280690df2054c04786f1000a1b1409580e7002e1b9c14084cd0dda1034253817480d31bec01286850df60854022808f0de2001436280170dce041c2558153078a110409580790dea0fb4376824b11660f0404185f5007a028c2e680690396080a03cc685020e135422f83a903ca060410f8219020a05fa022c6fb02a6022c37a80450dfa1a1400286c50df601e410a80e18df627b4031c12b082a0f5425684eb029a018c3f385f1065617fc318819281171a1437d8079042a011437e80050d8a1ba43228153079e04bc373810709560fb4012812b01c21bb203cc6fb00f21bd409683ed008a078c22f808a825b1bec022845f0d0a2184081c1530117235401240798df6054c34280450dfa023c37883370dfa001436286fb0256018c01240458df61a14081831b0dda1bf404786f1042a0cdc17c86f90936001436286e90c8a0774095824b07a201c4015822f046a08c4022861d00f20fa424f86ff095a23dc1da407989da27b2022c5c50fce050c16d83bf01160112015c3d1049604ac16a82e10b7216fc2e287e7028616ac16d83bf0116096412d83a7074a0ad4015807880e30b5437686f5126201c44e441038df21bec04786f10d0a0014362822302a604ac14084ab0dda0fa448386f481c3110427584ad04960f0415e81d903de08740b88172811f01f434240378df61bf407089ce805f075c37d40058df627b40ee86fb005e0fbc37a83f70dda0fcc37c80170dce2354083820f00fa1bc424e839f000a1b940d084b905aa125a017c1dd0df607d4017849f0dfe038400b886709561b9c376831511aa040c12586f105aa031437285630dea068425c85cd073e12742d9402f8df607d40ee86fd005e04bc373849f0dfe13b4256812d0de2023c18a822d0a4207dc37c836f006e105422083c710060acc136412d893e1bfc24c83a9066e04d437c82810dda24c418382d506de04b41704135866e12b427684990269088e06f86e683ef148428588d50dfd07d637d8215095607360fa820f039907760a986fa83af141c29081cd8dfe005c37340c5884a0fa4062824283970da402641bd846e097400641b5866e22d20d6c39f07920b420bdc04f00a2012413e817a835308a43e04105820a091402641a585ba022c17941a380ee01220cfc20f0221066e0cb80f90212014c00e801302960a840e5832906c905062c689eb0eee133a016c02d0281065611489668327110448f846b031b0da4159826482ff058c0ce40cd87ee076c255405b80b61bc2059c439051609ca04ec5d1016611f202dc0d50f3a033404e872700021e6c0bf87a1099a016c3cf84f701f204240298023042d05fe275817e828b1f940a940cd83261e8400b87270f3a0454000879b01aa0334386811f0c7e01d435a814502ff13343cf41458f2e12e40e9877302a503b6067814481ab03b43cf84350846195406a86b5099e0974195842d0f360334386879d02fe063434a8115117905fe278817e831b03940c685d900da05fa0c6c81710a605fe24f87a081db047c08a863f0f3a03b43cd8797019a1c3403a86b503a6127c3d0844302a503b63ce8001093e05fa066c09d0e4e0334000879c819b1e6c04e872701ee1a5404e8727019a07640fb805301da064c3d084eb013a1c9c08c86d5022206ec00a40cd813a1c9c0548217019a014a076c79f01da133426783290319064e24f879c8043008423e418781f20424009417f8e4e005c3d040ed8f3e133447284230ca9027600b809c800300041f8876507e61b54290815308be068c10b81d902fe178434a406b825606840dd80ed104e06b2000c521030e064c000870d003a024c0cc806b08fd0006290845f032607640bf81870956054c00086d5032a11fc25a806504d209320c9c52101de1c34000819b0da9)))) (q (q (ReplayFast.packedGroup 6 0x1b740dd8912800b028c00240038006001207cc14100090086010800481ef044400240d581aa001207ac0f7000903be46f800481db043c002405780ae001205dc0bb000903ae503800481cf259c00240e192e20012029c0530009037644a800481a7055c002409b88460012043c41f000901be3cd87c3004e01bc3e28005089e05dc34e406f893e1f02013c7c1093e1f04050879b006e1b743a8880b0d3a0bfc04481bb01a61c3c4c186bd0102021403785b90b8607243f1853f03b206bc0d9809b010e049c01340d3806e1b740dd820f01121f140df88750af61f6c04286bd020200b410c816311f214d40ce402f83e200ba03dc77b00f61332064c14b0009031e08380c5832a001203cc07904f61a3421a81550cc609ca061c83d000902ce34f8209099e082405980c193d6001205ac42d000902ce12e82370f1502be08a8004815310a400240a3831e086a04dc08905fe026a000c0010f3502863e2801700b1027e3db80170e55023e0ec8216811b158c0d282248117097411b80ca8107006434c407182561f9c3ea802480d703240024069823e0012021c41500e100fe4dc8688806301dc004861880070454001820f006201dc024805100fe09f2018c11500d1000e19580030086016c47580c1032e066c07c8109030e093c128803100a6085c0a9802503b2059c08f84b9054204640508247007e09bc0ac840d00d61a8434c868f09360b540d0815a80d701ac36786d905aa0bfc2a1406b830601ac2bd87fb0a5d010e03f80030086085c0ec807700fa045408d82eb0346020c02784ab0212067c0a980ed007e00c408f815910be10dc03583f10c09010e03b811500a603e407a80828007045410f80a902e200c4001807d00ee01fc045820b0956054c01283c510be010c08d408b80ee0454041c2eb02f5000e08a800300d3065c03a804900a209aa001c00300b6045410f8189043207640548031016a259c03480b913a206ec4b789f501060742034c03103420cac03487c30d7a1b740dd898f010901a601880690d4a1b0436181bb010713ac0a240698062068404186790eb21b843e5846503760224255892f02a6076c0348770810700c40e9808309d6031c37140838062126c48c81230c45000e2ad8197022a071405480b50076225410f81890432014c06b803d0d42259c34e86a309d600c43418681028a016c10c821f00a6035c0c480a9016a225401d80b9032e00f400181bb0d41000e05480b50076225410f81890432014c06b803d03b200c4195849b037612cc0e986a309d6163c30e88170006054a01ec215014600f40268263095501a6019824b06160f34220838b06c222cc2d385cb0252059412d85d1051e0afc06e406787ae0c2c11987db0bca228c033402980660f5c1858233113e097c2d487db0bca228c014406780520b82030c18f0009017e25686230c0618c425f846b09b60cac0c640458a4211ea01dc219043e23e40698163002500b6107802c806f0464002402f8456133a014c49105b20184014402d8202087a011c2290432085c07c801e802b07c41414005802a1bec002850b0089001637d8015005e00dc0168005012209fc01d81bb0d8a275c011403b806e00b437e803b0d4e017c19b807f0de1017e01b86fd002a00bc37c802d0076019c37a841509321a9c37f84ad09d200143748645097e187431486230c4e205c29f85bd0bce177c4ae811300fe1b1437883d50612023409c8823081e030c02f4067822e257201dc6ff002a00dc01684e90dfa001419e80e500ce00ec243830301120dbc0b040238046054a033c005005a039401b86fd067a005437f84e90c4e177c036403b805a00dc37e833d002a00bc37f84ad0df213a400284bf082a1bd408b88c702ee1bc2011c0150df607dc016401580d2008c37c80370dfa00b400280910df6019c362812f00761b9c01284ed12ae005438781d901dd019e37880230df21bec04186ed07e203aa011c0670dda1bec01186f507da12ac18980690de101c625684630891008e01186c5005a001437d830302a60094044812b058901a601b86fd005a001437d81770049008e03386ed025e1b9c00280910df60fdc4eb84ab06261bc403486a7006e1bf40168005024226ac01181770dfd01a601b86fd005a02bc00240678df6094c22f8103005900de02284bb006e1bec01680670dea01a435380710d8a054c08988c70de2022c37683f7106606140b684ce811722942df87df0b5a155a038c0690df6019c25d8037005a001403884cd099e2394045849f06260d3437f8703027e01ec37284f112d5022e25d8037000a019c03484cf06561a9c37a802d0de2127447785c30a7e06ec4cc4071826e01a437d8067097600dc01686ed00e2117c0d384cd099e239421c828b05d609ca038c0690d4e1bec03386f5097600dc0168153099a133c206807b069a1bc414888a480d301c403486c480e302e44ec4069800a12ec01b86fb011200b418180670dea054c01284cd0ef604ac162807a80cf047437d84bb006e019c353802d000a1b140dd84cf02a613340958071069a05e43784067899a133c1a78070805b1bec0a986fb00d21bf4022820701e2103437d802d04161bc40ed86ed05f2001404485e1028e1b1408e86f4805b1bec03486fd008a083c00286e90c8a0094044808b081a023c37a839f013e) (ReplayFast.packedGroup 6 0x12040e7818a8083077c448403f898e2224219403d80021dbc1eb87b2803707040e181490156006a01dc00108be08a401688b880730004240847d039e079a01ac001019500c60008730801f0844007402f80321cc2016c0170e6100ae03f8010803b000436f401b80aa15d200ac1010023000435f40058452061c002400d84520034011400f816a1332006c01d0212024a005c15d008d000e007800c80030054001800100b602bc00881c500360ea424e800b00e6184c17d82d506720b942dc87e70056181427d81530e160094306814d101500ae001800100b600540058073015e00440e2861306720bec2c882210036127411981530056253a005c01b015e00440e280030002016c00a868100161a3c45285bf0fbe06b40a9400b8022002c05780370d06000c000805b002a071434083390036127417d82d505ca16e42df87e70fbe00940a9839f0796112c0a683ad08761a74206806107e211e200dc011015e01a434c80730c210046008801b00020094057800300b6005403480310c3e06ec19c80388023002c0008011004a0054001805b061213b427880a302a6039c02280d901d60194370836f05aa02240d5401b875200940058001000600540168035003612e4387806b00f1006e01a801500060004012802d005e006c001800100b612740058153099a0e7c1e380d3075a085c35485e2806b00540018001004a00b4017801b00b612741848153073e0f1c01b83ad036a178c03886e0805f00bc02d402d80160004008802509aa024400a815300c2039c1f8802d042e021c06780bf08fe0b3400e810b0e1e25ac4e8401b804a000c000805b002a103400d802d005f01ec037402d8022009426a800b0002054c03080e707e2085c2408479019e0b340a780be8037105420680030002016c24e8025001602bc00a836f107e182c0e885c70b621f6c00d40118006000402d8011093a0ea401280150122002c0578269006e12ac0d380ed01ce023c06c833709da001a008c15300d215c4018400b804a037c00a800b0e6600fc001800100b600d402c84f709361aac0728339000d002e001800100b6037c00a8059007e030c395849d006a1aac0728339004a13c4003c16911dd00062748003002a000401b8069015e071406f803f0a16148428b806f000e280403988bd0ca21844256803a800f1a5431c868b0d461a843418699005e126c25683d5082a001c05b84bf0b9a187431187e70bce053411c893505f60dbc0464001807a13a4001801500ea002c35a80690f2e00b4103850b0a4200044e187a1002200dc486833d095a12fc36a861d0fce05340a9402d8122127c05c400b8122002c020802d0a2e1532020c00b01220104016c0690059010600a800b0a1601a40bb87b680170054184801909d2000c00584bb066e010445a81528017005400c807509d2002c05686ab0e660ce401c858c8017002c27480150a16145c3e581d1006e0ce437081bb0071010602c852100dd00f60488003002a020405781e1006a142c28b860f02ee194201dc337093a105427b8040806301a401b86d88007127c00180af0061000e00180df01f201f416f80150a2e0304076803b09e200f41958359055a0544072836f060601b42ec8153011203f201ec68d000500ee06d84ce8007037c00a8069015e00ec001807d00ee04cc068885f0c22183c0288049009e188403f82f9093212b427686b301ca0cf41b7806d0d0e177c0ec80b7137a084c0308216807701a406f80150e6a00fc399809f00760cf44aa403b8606126402c804302a500e6072806d12e62662004c0af00ee0022017c9d50d4100360068008802b127c00a402d81061caa00ac0a1007200dc00a802f020e03d410c803b043e037402980d7007900560168039015e00540018132805f00b401c8063008a02842558025015e02f402d802f00de017c047c6a108ca0742017c0c1099e2394017825d06cd018e01c80a1005a00dc05e8153073e009405783a901c2069c03080ed01ee023c001870f00c612e40d0805b093a02cc34786cf03760b54504402d804a02bc05080bd0416076c10a805b012e1a3c30280e300ea1dc435784ad005a026c01340978416085404b40e3814203040de84ce805b00e4050806101ee1c3c0d0802d017a054c1cf8025095a082c02d849d042a076c16a809703221a3c35780cd8b72021202fc415093213ac25583c502a6110402f85e71301018e10581328073037c01c80370d9100e605080df017a1cd401c873300c61c840f9803e80c7016406681db02a6018c36440bd817a02bc05080e9019a076c0a9804509560f141f680250db21ec4095861100ee01cc02d869905fe06ec04480e30a9e15a404c8287027903a6050803700d21b643b480e103e61a62070c215020e03840d340bd80d2027a04bc0a100b6025c074803713a21a9405e81530dc215644d18084817b028406084cf04ba08dc05e40b39406016a04bc0af0142016c0f980b30d42071424d86810682025c2dc87e701e201a434c40f19392054a04dc4eb082a05aa01cc4cf0072026c07840a1841e037c050810d0e4d0286104820f01be1ccc39a84ad007e089c05084e900d2027c01a841502d61aaa05cc13b0e4d028e3e080250f821f0c00b89cb00f7028c03d86bc81470b7c3e084d5014202e406180790e2a06840f58877006e)) (q (ReplayFast.packedGroup 5 0x943e386df001e004c0048075002206ec002870f0342022400c840d12160104030812b002a06c4120809d0afd00660448009000a1c3c25981d303421b7c0dd8011093201041cf812b079600540d881ed0af617943f583ab130a131a00ac5e10edd003e00980010dbe1f1c3ce802d01220d040048075002206ec002870f0342003c20684151216018400a8241090211f40db843b00ce112c0c385f70436160c47440158012018403a802900420acc0378039030e086a007c4b303a601443ce400580ea01ac0078187000a086c0118014802700ac00087c7005a002403a805b00261c3c0d084b30dbe06ec443801105aa02240798040802701ac0094009806200240188043003200b60248046804701dc029401580f2071c05280408027003c00a8053002601f410d401f821226a200ac0710029003e039800e802b01ec0e4401180021eca007c0c9038d000e0258001000600b4007808680070c9c01d800300f2000412a879d064e0194008800f018e0132008c049005d003e00780010f8e08a40478003007e00d400a805b012e126c36f804b081a0cac1938329002201e40e484ad00450056114803500b60904001801507d611fc0cc806f003e023200ac32b081a000c04b801d001a00d40008887045200fc00780c700c2024c00a806d0f8e12b4023870f0306074c0be4087818e08a4043803500b5021e0548081007e103419580010f661dbc2ab82330bd614f4171403f810e0a7c00080cb007e0042040c0010576011a019c0010f8e19d402386df0f661dbc02c8233006624a201fc00f018e0104114803500b600340404029800200a201ac087053e095401a40238e1e074c01f400380921014239829f0046024c001825500b600be000802f008d008e000816f00ce008c016408f806e023a026c229000201e4036806f030e092418f804c802b005410f406f80de01b4009409787ea0904114882a8127061c06240038006162a047c0490002011c0dd86de803f0034114800f05be023c00f821f11d60202047c0230452033c073408d845200540734081881a00043e3870f03a60202041c2ff008d02063e38047095a0142014c6750f661dbc36f8029008d01fe18288e280230984008407d81fe004203dc0b1002101e6273889080ef08f44484075841a2242039c1ff112101c6100889080df07f4448406d83f62242035c1f91121019e22b889080cb139444840638a1e224202fc505112100a624e802880b312640334055895a026a028c2ff1189013e0008382808b0974022404b800210ba024c001130d011e000869e808b07c4267404380021e72010c7c10096224445c82490042) (q (ReplayFast.packedGroup 4 0x341148003003a09040418085011216e42e185c50a7e182c04c836901b2099a006c01b0d3d0026009869f000a005c0188011001a0154004400d802a004c00c869f001a001400b80310022127400d8061003a090400784810bde0f140db85e5073e0eb200ec69f0cea006409b8013068212ec0088029010200f43b7803304ae01642a8807e80370014005801100aa009a006c0050976005c018800d12150056387801303a6001425c802d00a21c3c00980190022104c20d8001005a074c3aa80cd034200140f584b90fc616140f48809024a006a009c005002e00c400087c703e2030404584ce801f090423e84810876112c0db400b800202bc1ce4009841e06a2002c005005a013c0078009002200640dd833d07aa13dc20a8999002a1542004c00900021f0403180610022003c01680190026085c00081bb0cea0764035806f0e1e01740e984b30082068444b857b0afe161c2e881c10386112c20080a70015004e00087c10012018c0308012802b1fac2f284990129003e00087c70032002402f84cd00020014007802d002a035402081bb025605e200cc03700390056060877f099d004e10b821f00fa01ba007c00100ad0016002800900ea011400080bb099900160098005001e0022009c005001201d400f806e801f01d40774005805a) (ReplayFast.packedGroup 2 0x1a4000800b0085000600080030012001400b80310f8e00341c1802d0022000c00280e506721274003400d89e203b43e040098002012434f8003000a13b41c183370022127407280068007002c02180010e2e012434f81bb0092013c000869f0026001400b80310012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2304844 : (runProg 6 (evenMask 217) (s2304844,get4 s2304844 0) p2304844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  intro h22 h27 h43 h60 h90 h92 h94 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2304844 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1595,(R u37 Z2716 37),Z3827⟩,⟨(R u74 (R Z488 u66 66) 74),(R u101 Z1892 101),Z2911,Z3939⟩,⟨Z800,(R u43 Z2228 43),Z3292,Z4050⟩,⟨Z1210,Z2435,Z3578,Z4122⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1659,Z2784,Z3875⟩,⟨(R u74 Z583 74),(R u101 Z1940 101),(R u123 (R u121 Z3027 121) 123),Z3958⟩,⟨(R u82 (R Z913 u66 66) 82),(R u37 Z2278 37),Z3308,Z4067⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u57 Z2493 57),Z3632,Z4139⟩⟩,⟨⟨(R u7 Z306 7),Z1752,Z2811,Z3899⟩,⟨(R u74 Z691 74),Z2031,Z3180,Z3978⟩,⟨Z995,Z2348,Z3341,Z4085⟩,⟨Z1469,(R Z2619 u59 59),Z3713,(R Z4162 u60 60)⟩⟩,⟨⟨(R u7 Z342 7),Z1862,Z2862,Z3921⟩,⟨Z768,Z2138,(R Z3236 u59 59),Z3997⟩,⟨(R u7 Z1149 7),Z2378,Z3454,Z4103⟩,⟨(R u27 Z1559 27),Z2679,Z3763,(R u27 Z1559 27)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1627,(R u101 Z2742 101),Z3831⟩,⟨(R u43 (R u27 Z503 27) 43),(R u101 Z1899 101),(R u57 Z2918 57),Z3945⟩,⟨Z804,Z2236,Z3296,Z4054⟩,⟨Z1219,Z2460,Z3598,(R Z4126 u60 60)⟩⟩,⟨⟨Z156,(R u37 (R u1 Z1678 1) 37),Z2792,Z3879⟩,⟨Z606,(R u37 (R u7 Z1974 7) 37),(R u123 Z3086 123),Z3964⟩,⟨Z924,(R u101 Z2311 101),Z3315,Z4072⟩,⟨(R u27 Z1349 27),Z2541,Z3653,(R Z4150 u60 60)⟩⟩,⟨⟨(R u71 Z319 71),Z1765,Z2824,Z3907⟩,⟨(R u7 Z722 7),Z2054,Z3184,Z3984⟩,⟨(R (R Z1046 u5 5) u22 22),Z2358,Z3386,Z4091⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z2650,Z3719,(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 Z367 71),Z1867,Z2875,Z3927⟩,⟨Z774,(R Z2143 u10 10),Z3264,(R Z4003 u22 22)⟩,⟨(R u71 Z1171 71),Z2382,Z3508,Z4108⟩,⟨(R u27 Z1564 27),Z2684,Z3780,(R u27 Z1564 27)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1631,Z2755,Z3840⟩,⟨Z546,(R u37 Z1907 37),(R u57 Z2926 57),Z3949⟩,⟨(R u82 (R u65 Z843 65) 82),Z2261,Z3300,Z4059⟩,⟨Z1224,Z2476,Z3613,Z4130⟩⟩,⟨⟨Z160,Z1723,Z2796,Z3883⟩,⟨Z628,(R u101 (R u71 Z2000 71) 101),(R u57 Z3111 57),Z3969⟩,⟨Z940,Z2335,Z3324,(R Z4076 u60 60)⟩,⟨(R (R u27 Z1365 27) u59 59),(R Z2567 u18 18),Z3666,Z4154⟩⟩,⟨⟨(R u71 Z327 71),(R Z1817 u107 107),Z2836,Z3912⟩,⟨(R u71 Z745 71),Z2059,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3988⟩,⟨Z1067,Z2367,Z3433,Z4095⟩,⟨Z1504,Z2657,Z3739,Z1504⟩⟩,⟨⟨(R u74 Z467 74),(R u37 Z1873 37),Z2885,Z3931⟩,⟨Z778,(R (R u43 Z2191 43) u59 59),Z3272,(R Z4008 u22 22)⟩,⟨Z1182,(R u43 Z2389 43),Z3514,Z4112⟩,⟨(R u27 Z1572 27),Z2690,Z3787,(R u27 Z1572 27)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1655 u92 92) u94 94),Z2767,Z3866⟩,⟨(R Z569 u10 10),(R u101 Z1934 101),(R u57 Z2951 57),Z3954⟩,⟨(R u90 (R u82 Z901 82) 90),Z2268,Z3304,Z4063⟩,⟨Z1228,Z2485,Z3617,Z4135⟩⟩,⟨⟨(R Z188 u66 66),Z1732,Z2802,Z3895⟩,⟨Z652,Z2025,(R u57 Z3118 57),Z3974⟩,⟨Z976,Z2342,Z3333,Z4080⟩,⟨(R u27 Z1400 27),Z2604,Z3707,Z4158⟩⟩,⟨⟨(R u71 Z332 71),Z1839,Z2855,Z3916⟩,⟨Z758,(R u57 Z2074 57),Z3231,Z3993⟩,⟨(R Z1126 u94 94),Z2374,Z3439,Z4099⟩,⟨Z1553,Z2666,Z3758,Z1553⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R u37 (R Z1888 u5 5) 37),Z2907,Z3935⟩,⟨Z794,Z2223,Z3279,(R Z4013 u22 22)⟩,⟨Z1199,(R u43 Z2401 43),Z3572,Z4118⟩,⟨Z1583,Z2696,Z3820,Z1583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1604 u91 91),(R u37 Z2719 37),Z3828⟩,⟨Z493,(R u101 Z1895 101),(R u57 Z2915 57),Z3940⟩,⟨Z801,(R u43 Z2230 43),Z3293,Z4051⟩,⟨Z1212,Z2437,Z3579,Z4123⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u1 Z1666 1) 37),Z2788,Z3876⟩,⟨(R Z597 u92 92),(R u37 (R u7 Z1962 7) 37),(R u123 (R u121 Z3036 121) 123),Z3959⟩,⟨Z917,(R u37 Z2291 37),Z3309,Z4068⟩,⟨(R u57 (R u27 Z1250 27) 57),(R u57 Z2497 57),Z3645,Z4147⟩⟩,⟨⟨(R u7 Z315 7),(R Z1760 u66 66),Z2813,Z3900⟩,⟨(R u7 Z713 7),Z2033,Z3181,Z3979⟩,⟨(R Z996 u18 18),Z2349,Z3382,Z4086⟩,⟨Z1470,(R Z2643 u113 113),Z3715,Z4163⟩⟩,⟨⟨(R u7 Z343 7),Z1863,Z2863,Z3922⟩,⟨Z770,(R Z2139 u10 10),(R Z3237 u59 59),Z3998⟩,⟨(R u71 Z1163 71),Z2379,Z3469,Z4104⟩,⟨(R u27 Z1560 27),Z2681,Z3775,(R u27 Z1560 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1628,(R (R Z2748 u113 113) u125 125),Z3833⟩,⟨(R u43 (R u27 Z509 27) 43),(R u101 Z1901 101),(R u57 Z2923 57),Z3946⟩,⟨Z806,Z2238,Z3297,Z4055⟩,⟨Z1221,Z2461,Z3599,(R Z4127 u60 60)⟩⟩,⟨⟨Z157,(R u101 (R u65 Z1692 65) 101),Z2793,Z3880⟩,⟨Z609,(R u101 (R u71 Z1988 71) 101),(R (R Z3104 u92 92) u122 122),Z3965⟩,⟨(R u27 Z926 27),Z2329,Z3319,Z4073⟩,⟨(R u27 Z1355 27),Z2562,Z3656,Z4151⟩⟩,⟨⟨(R u71 Z320 71),(R u43 Z1773 43),Z2829,Z3908⟩,⟨(R u7 Z725 7),Z2055,(R (R Z3205 u122 122) u125 125),Z3985⟩,⟨Z1051,Z2359,Z3388,Z4092⟩,⟨(R (R Z1497 u94 94) u125 125),Z2651,Z3721,Z4167⟩⟩,⟨⟨(R u71 Z369 71),Z1868,Z2880,Z3928⟩,⟨Z775,(R u74 Z2156 74),Z3266,(R Z4004 u22 22)⟩,⟨(R u71 Z1172 71),(R u43 Z2383 43),Z3509,Z4109⟩,⟨(R u27 Z1566 27),Z2685,Z3782,(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨Z88,Z1632,Z2758,Z3841⟩,⟨Z552,(R u37 Z1910 37),(R u57 Z2927 57),Z3950⟩,⟨(R u90 (R u82 Z892 82) 90),Z2263,Z3301,Z4060⟩,⟨Z1225,Z2479,Z3614,Z4131⟩⟩,⟨⟨Z161,Z1726,Z2797,Z3884⟩,⟨Z631,Z2011,(R u57 Z3112 57),Z3970⟩,⟨Z947,Z2339,Z3325,Z4077⟩,⟨(R (R u27 Z1366 27) u59 59),(R u82 Z2580 82),Z3668,(R Z4155 u60 60)⟩⟩,⟨⟨(R u71 Z328 71),Z1818,Z2837,Z3913⟩,⟨(R u71 Z748 71),Z2061,(R (R Z3210 u94 94) u122 122),Z3989⟩,⟨(R Z1072 u69 69),Z2369,Z3434,Z4096⟩,⟨Z1510,Z2659,Z3746,Z1510⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R u37 Z1875 37),Z2887,Z3932⟩,⟨Z780,(R (R u43 Z2193 43) u59 59),Z3273,(R Z4010 u22 22)⟩,⟨Z1187,Z2392,Z3515,Z4113⟩,⟨Z1577,Z2691,Z3789,Z1577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1656 u94 94),Z2770,Z3868⟩,⟨(R Z570 u10 10),(R u101 Z1936 101),(R u57 Z2952 57),Z3955⟩,⟨(R u82 Z903 82),Z2269,Z3305,Z4064⟩,⟨Z1229,Z2486,Z3618,Z4136⟩⟩,⟨⟨(R Z189 u66 66),Z1735,Z2806,Z3896⟩,⟨(R Z675 u10 10),Z2027,Z3158,Z3975⟩,⟨(R Z991 u18 18),Z2344,Z3335,Z4081⟩,⟨(R u27 Z1402 27),(R Z2615 u59 59),Z3708,(R Z4159 u60 60)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1842,Z2856,Z3917⟩,⟨Z759,(R u57 (R u43 Z2076 43) 57),(R Z3232 u59 59),Z3994⟩,⟨(R u7 Z1141 7),Z2375,Z3446,Z4100⟩,⟨(R u27 Z1554 27),Z2675,Z3759,(R u27 Z1554 27)⟩⟩,⟨⟨(R u74 Z479 74),(R u101 Z1889 101),Z2908,Z3936⟩,⟨Z796,(R u43 Z2224 43),Z3280,(R (R Z4014 u22 22) u60 60)⟩,⟨Z1200,Z2406,Z3574,Z4119⟩,⟨Z1588,Z2697,Z3823,Z1588⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1605 u91 91),(R u101 Z2729 101),Z3829⟩,⟨(R u27 Z496 27),(R u101 Z1896 101),(R u57 Z2916 57),(R Z3941 u22 22)⟩,⟨Z802,(R u43 Z2232 43),Z3294,Z4052⟩,⟨Z1213,Z2456,Z3589,Z4124⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1672 1) 37),Z2790,Z3877⟩,⟨Z599,(R u37 (R u7 Z1971 7) 37),(R u123 Z3083 123),Z3960⟩,⟨(R u27 Z919 27),Z2299,Z3310,Z4069⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u57 Z2499 57),Z3651,Z4148⟩⟩,⟨⟨(R u7 Z316 7),(R Z1761 u66 66),Z2815,(R Z3901 u22 22)⟩,⟨(R u7 Z714 7),Z2034,Z3182,(R Z3980 u22 22)⟩,⟨(R u82 Z1009 82),Z2353,Z3384,Z4089⟩,⟨Z1473,Z2647,Z3716,Z4164⟩⟩,⟨⟨(R u71 Z365 71),Z1865,Z2868,Z3925⟩,⟨Z771,(R Z2140 u10 10),(R u123 Z3255 123),(R Z4001 u22 22)⟩,⟨(R u71 Z1165 71),Z2380,Z3501,Z4105⟩,⟨Z1562,Z2682,Z3776,Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1629,Z2753,Z3835⟩,⟨(R u43 (R u27 Z512 27) 43),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z3947⟩,⟨(R u1 Z823 1),Z2241,Z3298,Z4056⟩,⟨Z1222,Z2465,Z3602,Z4128⟩⟩,⟨⟨Z158,(R u101 (R u65 Z1698 65) 101),Z2794,Z3881⟩,⟨(R Z621 u5 5),(R u101 (R u71 Z1997 71) 101),(R u57 Z3106 57),Z3967⟩,⟨(R u27 Z932 27),Z2330,Z3321,Z4074⟩,⟨(R (R u27 Z1363 27) u59 59),(R Z2563 u18 18),Z3663,Z4152⟩⟩,⟨⟨(R u71 Z321 71),Z1788,Z2830,Z3909⟩,⟨(R u71 Z733 71),Z2056,(R (R (R Z3206 u94 94) u122 122) u125 125),Z3986⟩,⟨Z1054,Z2361,Z3390,Z4093⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z2653,Z3722,(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z1869,Z2881,Z3929⟩,⟨Z776,(R (R Z2164 u105 105) u122 122),Z3267,(R Z4005 u22 22)⟩,⟨(R u71 Z1174 71),Z2385,Z3510,Z4110⟩,⟨Z1568,Z2687,Z3784,Z1568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1653 u92 92) u94 94),Z2764,Z3854⟩,⟨Z553,(R u37 Z1913 37),(R u57 Z2928 57),Z3951⟩,⟨(R u90 (R u82 Z895 82) 90),Z2265,Z3302,Z4061⟩,⟨Z1226,Z2482,Z3615,Z4133⟩⟩,⟨⟨Z186,Z1727,Z2799,Z3885⟩,⟨Z635,Z2022,(R u57 Z3116 57),Z3971⟩,⟨(R Z969 u91 91),Z2340,Z3327,Z4078⟩,⟨(R (R u27 Z1367 27) u59 59),(R (R Z2588 u113 113) u122 122),Z3670,Z4156⟩⟩,⟨⟨(R u71 Z330 71),Z1819,Z2839,Z3914⟩,⟨(R u71 Z749 71),(R u57 (R u43 Z2067 43) 57),Z3211,Z3990⟩,⟨(R u82 Z1109 82),Z2371,Z3436,(R Z4097 u60 60)⟩,⟨Z1516,Z2660,Z3752,Z1516⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R u37 Z1879 37),Z2904,(R Z3933 u60 60)⟩,⟨Z787,(R (R u43 Z2194 43) u59 59),Z3274,(R Z4011 u22 22)⟩,⟨Z1189,(R u43 Z2394 43),Z3524,Z4114⟩,⟨Z1581,Z2692,Z3791,Z1581⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1657 u92 92),Z2781,Z3873⟩,⟨Z571,(R u101 Z1937 101),(R u57 Z2954 57),Z3956⟩,⟨(R u90 (R u82 Z905 82) 90),(R Z2271 u107 107),Z3306,Z4065⟩,⟨Z1231,Z2487,Z3619,(R Z4137 u60 60)⟩⟩,⟨⟨(R Z190 u66 66),Z1749,Z2807,Z3897⟩,⟨(R Z678 u10 10),Z2028,Z3178,Z3976⟩,⟨(R Z992 u18 18),Z2345,Z3337,Z4083⟩,⟨Z1411,(R Z2616 u59 59),Z3710,Z4160⟩⟩,⟨⟨Z334,Z1843,Z2858,Z3919⟩,⟨Z764,(R u57 (R u43 Z2080 43) 57),(R Z3233 u59 59),Z3995⟩,⟨(R u7 Z1145 7),Z2376,Z3449,Z4101⟩,⟨Z1557,Z2677,Z3760,Z1557⟩⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R u101 Z1890 101),Z2909,Z3937⟩,⟨Z797,(R u43 Z2225 43),Z3284,(R Z4015 u22 22)⟩,⟨Z1201,Z2418,Z3575,Z4120⟩,⟨Z1589,Z2699,Z3824,Z1589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1606,(R u101 Z2736 101),Z3830⟩,⟨(R u27 Z499 27),(R u101 Z1898 101),(R u57 Z2917 57),Z3944⟩,⟨Z803,Z2234,Z3295,Z4053⟩,⟨Z1217,Z2458,Z3591,Z4125⟩⟩,⟨⟨Z155,(R u37 (R u1 Z1677 1) 37),Z2791,Z3878⟩,⟨Z602,(R u37 (R u7 Z1973 7) 37),(R u123 Z3084 123),(R Z3961 u22 22)⟩,⟨(R u27 Z922 27),(R u101 Z2304 101),Z3314,Z4070⟩,⟨(R u27 Z1343 27),(R u57 Z2503 57),Z3652,Z4149⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1763 u66 66),Z2817,(R Z3902 u22 22)⟩,⟨(R u7 Z720 7),Z2049,Z3183,Z3983⟩,⟨(R Z1021 u92 92),Z2356,Z3385,Z4090⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z2648,Z3718,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 Z366 71),Z1866,Z2869,Z3926⟩,⟨Z772,(R Z2141 u10 10),(R Z3261 u125 125),(R Z4002 u22 22)⟩,⟨(R u71 Z1169 71),Z2381,Z3503,Z4107⟩,⟨Z1563,Z2683,Z3778,Z1563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1630,Z2754,Z3839⟩,⟨(R (R Z545 u91 91) u107 107),(R u37 Z1906 37),(R u57 Z2925 57),Z3948⟩,⟨(R u82 (R u65 Z840 65) 82),Z2260,Z3299,Z4058⟩,⟨Z1223,Z2474,Z3610,Z4129⟩⟩,⟨⟨Z159,Z1712,Z2795,Z3882⟩,⟨(R Z625 u5 5),(R u101 (R u71 Z1999 71) 101),(R u57 Z3110 57),Z3968⟩,⟨(R u27 Z935 27),Z2333,Z3322,Z4075⟩,⟨(R (R u27 Z1364 27) u59 59),(R Z2565 u18 18),Z3665,Z4153⟩⟩,⟨⟨(R u71 Z322 71),(R Z1813 u107 107),Z2833,Z3910⟩,⟨(R u71 Z739 71),Z2057,(R (R (R Z3207 u94 94) u122 122) u125 125),Z3987⟩,⟨Z1058,Z2365,Z3432,Z4094⟩,⟨Z1503,Z2654,Z3724,Z1503⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1870,Z2884,Z3930⟩,⟨Z777,(R u43 Z2188 43),Z3268,(R Z4007 u22 22)⟩,⟨(R u71 Z1175 71),(R u43 Z2388 43),Z3512,(R Z4111 u60 60)⟩,⟨(R u27 Z1571 27),Z2688,Z3786,(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1654 u92 92) u94 94),Z2765,Z3861⟩,⟨Z564,(R u101 Z1932 101),(R (R u57 Z2929 57) u59 59),Z3953⟩,⟨(R u90 (R u82 Z899 82) 90),Z2266,Z3303,(R Z4062 u60 60)⟩,⟨Z1227,Z2484,Z3616,Z4134⟩⟩,⟨⟨Z187,Z1729,Z2800,Z3886⟩,⟨(R Z647 u69 69),Z2023,(R u57 Z3117 57),Z3973⟩,⟨Z970,Z2341,Z3328,Z4079⟩,⟨(R u27 Z1399 27),Z2594,Z3689,Z4157⟩⟩,⟨⟨(R u71 Z331 71),Z1825,Z2841,Z3915⟩,⟨(R u71 Z751 71),(R u57 Z2070 57),Z3225,Z3992⟩,⟨(R u82 Z1115 82),Z2372,Z3437,(R Z4098 u60 60)⟩,⟨(R (R Z1526 u22 22) u26 26),Z2663,Z3756,(R (R Z1526 u22 22) u26 26)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R u37 Z1880 37),Z2906,(R Z3934 u60 60)⟩,⟨Z790,(R (R u43 Z2195 43) u59 59),Z3278,(R Z4012 u22 22)⟩,⟨Z1191,(R u43 Z2395 43),Z3525,Z4115⟩,⟨Z1582,Z2693,Z3792,Z1582⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1658 u92 92) u94 94),Z2783,Z3874⟩,⟨(R Z572 u10 10),(R u101 Z1939 101),(R u123 (R u121 Z3026 121) 123),(R Z3957 u60 60)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z2273 u107 107),Z3307,Z4066⟩,⟨Z1232,(R u57 Z2490 57),Z3620,Z4138⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1750,Z2808,Z3898⟩,⟨(R u74 Z685 74),Z2030,Z3179,(R Z3977 u60 60)⟩,⟨(R Z994 u18 18),Z2346,Z3339,Z4084⟩,⟨Z1447,(R Z2618 u59 59),Z3712,Z4161⟩⟩,⟨⟨(R u7 Z338 7),Z1844,Z2859,Z3920⟩,⟨Z765,Z2117,(R Z3234 u59 59),(R Z3996 u60 60)⟩,⟨(R u7 Z1148 7),Z2377,Z3452,Z4102⟩,⟨(R u27 Z1558 27),Z2678,Z3762,(R u27 Z1558 27)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R u101 Z1891 101),Z2910,Z3938⟩,⟨Z798,(R u43 Z2227 43),Z3291,(R Z4016 u22 22)⟩,⟨Z1202,(R Z2434 u107 107),Z3577,Z4121⟩,⟨Z1594,(R u37 Z2703 37),Z3826,Z1594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2304844 ok2304844)
